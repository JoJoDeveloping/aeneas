/-
  One-Way DAG Backward-Closure Composition (`Aeneas.IrisWP.OwnStateDagCompose`, Seam 2).

  Companion to `OwnStateDagComposeCore` implementing `SymExecEnv.composeBacks` soundness
  across `StateRelStepWithEnv.{mergeAbs, mergeParentChild}` and `MergeAbs`:
  - **Section 3**: Merged wand construction (`back₂` once → `back₁` once → `mergeEdgeOut`) and
      waiting-child / surviving-parent / untouched-abstraction updates.
  - **Section 4**: Main exports `InterpAbsDag_merge_aux`, `InterpAbsDag_mergeAbs`, and
      `InterpAbsDag_mergeParentChild`.
  - **Section 5**: Silent kernel sanity canaries (`0` banned tokens).
-/
import Proofs.Aeneas.IrisWP.OwnStateDagComposeCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId
  FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy
  UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp
  BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator
  RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.MiniRust.LLBC.Reg (Crate FunDecl)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section DagComposeHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-! ## Section 3: Merged Wand Construction & Waiting-Child / Surviving-Parent Adapters -/

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagCompose_projMaskMatch_R_eq {τ₁ τ₂ : SymTy} {R₁ R₂ : List RegionVar}
    (h : projMaskMatch τ₁ R₁ τ₂ R₂ = true) :
    ∀ r, R₁.contains r = R₂.contains r := by
  simp only [projMaskMatch, Bool.and_eq_true, List.all_eq_true] at h
  intro r
  cases h1 : R₁.contains r with
  | true => exact (h.1.1.2 r (List.contains_iff_mem.mp h1)).symm
  | false =>
    cases h2 : R₂.contains r with
    | false => rfl
    | true =>
      have hmem := h.1.2 r (List.contains_iff_mem.mp h2)
      rw [h1] at hmem; cases hmem

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagCompose_mergeAbs_entries_sub :
    ∀ {B₁ A₂ A_merged : RegionAbs}, MergeAbs B₁ A₂ A_merged →
      ∀ e ∈ A_merged.entries, e ∈ B₁.entries ∨ e ∈ A₂.entries
  | _, _, _, .union _ _ _ _ _ _ => fun _ he => List.mem_append.mp he
  | _, _, _, .mutCancel hes₁ hes₂ _ hrest => fun e he => by
    rcases dagCompose_mergeAbs_entries_sub hrest e he with h1 | h2
    · rw [hes₁]; simp only [List.mem_append] at h1 ⊢; exact Or.inl (h1.elim (fun a => Or.inl (Or.inl a)) Or.inr)
    · rw [hes₂]; simp only [List.mem_append] at h2 ⊢; exact Or.inr (h2.elim (fun a => Or.inl (Or.inl a)) Or.inr)
  | _, _, _, .shrCancel _ hes₂ hrest => fun e he => by
    rcases dagCompose_mergeAbs_entries_sub hrest e he with h1 | h2
    · exact Or.inl h1
    · rw [hes₂]; simp only [List.mem_append] at h2 ⊢; exact Or.inr (h2.elim (fun a => Or.inl (Or.inl a)) Or.inr)
  | _, _, _, .projCancel hes₁ hes₂ _ hrest => fun e he => by
    rcases dagCompose_mergeAbs_entries_sub hrest e he with h1 | h2
    · rw [hes₁]; simp only [List.mem_append] at h1 ⊢; exact Or.inl (h1.elim (fun a => Or.inl (Or.inl a)) Or.inr)
    · rw [hes₂]; simp only [List.mem_append] at h2 ⊢; exact Or.inr (h2.elim (fun a => Or.inl (Or.inl a)) Or.inr)

private theorem dagCompose_proj_compat_of_coh {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd)
    (bridge : HiCarrierBridge env ctx) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF) (U : LLBC.Loan → Option Nat)
    (m : SlotValMap ctx) (σ : SymId) :
    ∀ (R₁ R₂ : List RegionVar) (τ₁ τ₂ : SymTy),
      R₁.Nodup → (∀ r ∈ R₁, r ∈ R₂) →
      (∀ r ∈ R₁, τ₂.giveBackSlotTy? [r] = τ₁.giveBackSlotTy? [r]) →
      ([∗list] r ∈ R₂, match τ₂.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m | none => iprop(emp)) ⊢@{IProp GF}
      ([∗list] r ∈ R₁, match τ₁.giveBackSlotTy? [r] with
        | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m | none => iprop(emp))
  | [], _, _, _, _, _, _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | r :: rs, R₂, τ₁, τ₂, hnd, hsub, hagree => by
    rw [List.nodup_cons] at hnd
    obtain ⟨pre, suf, rfl⟩ := List.append_of_mem (hsub r (.head _))
    have hsplit : ([∗list] r' ∈ pre ++ r :: suf, match τ₂.giveBackSlotTy? [r'] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r') τ_s m | none => iprop(emp)) ⊢@{IProp GF}
        (match τ₂.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m | none => iprop(emp)) ∗
        ([∗list] r' ∈ pre ++ suf, match τ₂.giveBackSlotTy? [r'] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r') τ_s m | none => iprop(emp)) := by
      iintro H
      icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ H with ⟨Hpre, Hmid⟩
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hmid with ⟨Hr, Hsuf⟩
      isplitl [Hr]; · iexact Hr
      · iapply (BigSepL.bigSepL_append (PROP := IProp GF)).2; iframe Hpre Hsuf
    have ih := dagCompose_proj_compat_of_coh env ctx bridge L γt slotRes U m σ rs (pre ++ suf) τ₁ τ₂ hnd.2
      (fun r' hr' => by
        have hm := hsub r' (.tail _ hr')
        simp only [List.mem_append, List.mem_cons] at hm ⊢
        rcases hm with h | rfl | h
        · exact Or.inl h
        · exact absurd hr' hnd.1
        · exact Or.inr h)
      (fun r' hr' => hagree r' (.tail _ hr'))
    refine hsplit.trans ?_
    iintro ⟨Hr, Hrest⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    isplitl [Hr]; · rw [← hagree r (.head _)]; iexact Hr
    · iapply ih; iexact Hrest

omit [LLBCBaseGS GF] in
private theorem dagCompose_outputKeyDom_merged {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {ectx : EdgeResCtx ctx GF}
    {Ω : SymState} {A₁ A₂ B₁ A_merged : RegionAbs}
    {m_out₁ m_out₂ : SlotValMap ctx}
    (hcoh : ProjSlotTyCoherent Ω)
    (hA₁_mem : A₁ ∈ Ω.abs) (hA₂_mem : A₂ ∈ Ω.abs)
    (hB₁_id : B₁.id = A₁.id) (hB₁_ent : B₁.entries = A₁.entries)
    (hmerge : MergeAbs B₁ A₂ A_merged)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true →
      A_merged.containsLoanMut ℓ = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false →
      A_merged.containsLoan ℓ = false)
    (hbor_proj_eq : ∀ σ r τ₁ τ₂,
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₁ R ∨ e = .symProj σ τ₁ R false) ∧ r ∈ R) →
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₂ R ∨ e = .symProj σ τ₂ R false) ∧ r ∈ R) →
      τ₁.eqUpToRegions τ₂ = true)
    (hret_absKey_not_mem : ∀ P ∈ Ω.abs, ∀ k, ((∃ ℓ, k = .loan ℓ) ∨ (∃ σ r, k = .proj σ r)) →
      k ∉ ectx.retiredWires P.id)
    (hdom₁ : OutputKeyDom A₁ (ectx.outWiresOf A₁.id) (ectx.retiredWires A₁.id) m_out₁)
    (hdom₂ : OutputKeyDom A₂ (ectx.outWiresOf A₂.id) (ectx.retiredWires A₂.id) m_out₂) :
    let ectx' := dagCompose_ectx ectx B₁ A₂ A_merged.id
    OutputKeyDom A_merged (ectx'.outWiresOf A_merged.id) (ectx'.retiredWires A_merged.id)
      (SlotValMap.mergeEdgeOut A₁.id A₂.id A_merged.id m_out₁ m_out₂ (keepMergedNonEdge A_merged)) := by
  intro ectx'
  let newId := A_merged.id
  refine OutputKeyDom_mergeEdgeOut (keepMergedNonEdge A_merged) rfl hdom₁ hdom₂ fun k hk hkeep hor => ?_
  have hsrc_abs : ∀ (A : RegionAbs) (σ : SymId) (r : RegionVar),
      A ∈ Ω.abs →
      (.proj σ r) ∈ (absOutKeys A ++ ectx.outWiresOf A.id).map Prod.fst ++ ectx.retiredWires A.id →
      ∃ τ_s, (.proj σ r, τ_s) ∈ absOutKeys A := fun A σ r hA hmem => by
    simp only [List.mem_append, List.map_append, List.mem_map] at hmem
    rcases hmem with (⟨p, hp, hpk⟩ | ⟨p, hp, hpk⟩) | hret
    · exact ⟨p.2, hpk ▸ (by rcases p with ⟨pk, pv⟩; exact hp)⟩
    · simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
      rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hpk
    · exact absurd hret (hret_absKey_not_mem A hA _ (Or.inr ⟨σ, r, rfl⟩))
  have hmem_out_new : ∀ x ∈ ectx.innerOut A₁.id, (BackSlotKey.loanInner x.1 x.2.1) ∈ (ectx'.outWiresOf newId).map Prod.fst :=
    fun x hx => List.mem_map.mpr ⟨(.loanInner x.1 x.2.1, x.2.2), by
      simp only [ectx', dagCompose_ectx, EdgeResCtx.outWiresOf, newId, beq_self_eq_true, ↓reduceIte, hB₁_id]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_append_left _ hx, rfl⟩), rfl⟩
  have hmem_pipe_new : ∀ x ∈ ectx.outerPipeOut A₁.id, (BackSlotKey.outerToPipe x.1 x.2.1) ∈ (ectx'.outWiresOf newId).map Prod.fst :=
    fun x hx => List.mem_map.mpr ⟨(.outerToPipe x.1 x.2.1, x.2.2), by
      simp only [ectx', dagCompose_ectx, EdgeResCtx.outWiresOf, newId, beq_self_eq_true, ↓reduceIte, hB₁_id]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨x, List.mem_append_left _ hx, rfl⟩), rfl⟩
  cases k with
  | edge p c i => exact absurd rfl (hk p c i)
  | loan ℓ =>
    simp only [keepMergedNonEdge, List.any_eq_true] at hkeep
    obtain ⟨e, he, hbe⟩ := hkeep
    cases e with
    | borrowMut ℓ' v =>
      have hℓ : ℓ' = ℓ := beq_iff_eq.mp hbe; subst hℓ
      have hsrc_loan : ∃ τ_s, (.loan ℓ', τ_s) ∈ absOutKeys A₁ ∨ (.loan ℓ', τ_s) ∈ absOutKeys A₂ := by
        rcases hor with h1 | h2
        · simp only [List.mem_append, List.map_append, List.mem_map] at h1
          rcases h1 with (⟨p, hp, hpk⟩ | ⟨p, hp, hpk⟩) | hret
          · exact ⟨p.2, Or.inl (hpk ▸ (by rcases p with ⟨pk, pv⟩; exact hp))⟩
          · simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
            rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hpk
          · exact absurd hret (hret_absKey_not_mem A₁ hA₁_mem _ (Or.inl ⟨ℓ', rfl⟩))
        · simp only [List.mem_append, List.map_append, List.mem_map] at h2
          rcases h2 with (⟨p, hp, hpk⟩ | ⟨p, hp, hpk⟩) | hret
          · exact ⟨p.2, Or.inr (hpk ▸ (by rcases p with ⟨pk, pv⟩; exact hp))⟩
          · simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
            rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩ <;> cases hpk
          · exact absurd hret (hret_absKey_not_mem A₂ hA₂_mem _ (Or.inl ⟨ℓ', rfl⟩))
      obtain ⟨τ_s, hτ_s⟩ := hsrc_loan
      have hmem_m : (.loan ℓ', τ_s) ∈ absOutKeys A_merged := by
        have hex : ∃ v_s, (.borrowMut ℓ' v_s ∈ A₁.entries ∨ .borrowMut ℓ' v_s ∈ A₂.entries) ∧
            v_s.absBorrowMutPointeeTy? = some τ_s := by
          rcases hτ_s with hm | hm <;> obtain ⟨e_s, he_s, hpe_s⟩ := List.mem_flatMap.mp hm <;> cases e_s with
            | borrowMut ℓ_s v_s =>
              simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe_s
              rcases hpe_s with ⟨τ', hτ', hk'⟩
              injection hk' with hkey hτ_eq; injection hkey with hℓ_eq; subst hℓ_eq; subst hτ_eq
              exact ⟨v_s, by first | exact Or.inl he_s | exact Or.inr he_s, hτ'⟩
            | projBorrows _ _ _ =>
              simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe_s
              rcases hpe_s with ⟨_, _, _, _, h⟩; cases h
            | symProj _ _ _ isLoan =>
              cases isLoan
              · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe_s
                rcases hpe_s with ⟨_, _, _, _, h⟩; cases h
              · simp [absOutKeysOfEntry] at hpe_s
            | _ => simp [absOutKeysOfEntry] at hpe_s
        obtain ⟨v_s, hvs, hτ_vs⟩ := hex
        rcases hvs with h1 | h2
        · exact List.mem_flatMap.mpr ⟨.borrowMut ℓ' v_s,
            dagCompose_B1_borrowMut_mem_merged hmerge (hB₁_ent ▸ h1), by simp [absOutKeysOfEntry, hτ_vs]⟩
        · rcases dagCompose_A2_borrowMut_mem_or_cancelled hmerge h2 with hm | ⟨hB1_lm, hA2_bm⟩
          · exact List.mem_flatMap.mpr ⟨.borrowMut ℓ' v_s, hm, by simp [absOutKeysOfEntry, hτ_vs]⟩
          · have hA1_lm : A₁.containsLoanMut ℓ' = true := by
              dsimp only [RegionAbs.containsLoanMut] at hB1_lm ⊢; rw [← hB₁_ent]; exact hB1_lm
            have hno_lm : A_merged.containsLoanMut ℓ' = false := hnoUncancMut ℓ' hA1_lm hA2_bm
            have hno_l : A_merged.containsLoan ℓ' = false := hnoDupMut ℓ' hA1_lm hno_lm
            have hc_l : A_merged.containsLoan ℓ' = true :=
              List.any_eq_true.mpr ⟨.borrowMut ℓ' v, he, by simp [AbsProjEntry.containsLoan]⟩
            rw [hno_l] at hc_l; cases hc_l
      refine List.mem_append_left _ ?_
      rw [List.map_append]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨(BackSlotKey.loan ℓ', τ_s), hmem_m, rfl⟩)
    | _ => simp at hbe
  | proj σ r =>
    have hsrc : ∃ (A_src : RegionAbs), A_src ∈ Ω.abs ∧ A_src ∈ [A₁, A₂] ∧ ∃ (τ_s : SymTy),
        (.proj σ r, τ_s) ∈ absOutKeys A_src := by
      rcases hor with h1 | h2
      · obtain ⟨τ_s, hτ⟩ := hsrc_abs A₁ σ r hA₁_mem h1
        exact ⟨A₁, hA₁_mem, List.mem_cons_self, τ_s, hτ⟩
      · obtain ⟨τ_s, hτ⟩ := hsrc_abs A₂ σ r hA₂_mem h2
        exact ⟨A₂, hA₂_mem, .tail _ List.mem_cons_self, τ_s, hτ⟩
    obtain ⟨A_src, hA_src, hA_src_12, τ_s, hτ_src⟩ := hsrc
    have hcoh_src : ∃ τ_src, SymStateProjTyAt Ω σ r τ_src ∧ τ_src.giveBackSlotTy? [r] = some τ_s ∧
        (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
          ∃ R, (e = .projBorrows σ τ_src R ∨ e = .symProj σ τ_src R false) ∧ r ∈ R) := by
      obtain ⟨e_s, he_s, hpe_s⟩ := List.mem_flatMap.mp hτ_src
      cases e_s with
      | borrowMut _ v =>
        simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe_s
        rcases hpe_s with ⟨_, _, h⟩; cases h
      | projBorrows σ' τ_src rs =>
        simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe_s
        rcases hpe_s with ⟨r', hr', ⟨τ', hτ', hk'⟩⟩
        injection hk' with h1 h2; injection h1 with hσ hr; subst h2
        exact ⟨τ_src, Or.inl ⟨A_src, hA_src, .projBorrows σ' τ_src rs, he_s, hσ, hr ▸ hr', rfl⟩,
          hr ▸ hτ', ⟨A_src, hA_src_12, .projBorrows σ' τ_src rs, he_s, rs, Or.inl (by rw [hσ]), hr ▸ hr'⟩⟩
      | symProj σ' τ_src rs isLoan =>
        cases isLoan
        · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe_s
          rcases hpe_s with ⟨r', hr', ⟨τ', hτ', hk'⟩⟩
          injection hk' with h1 h2; injection h1 with hσ hr; subst h2
          exact ⟨τ_src, Or.inl ⟨A_src, hA_src, .symProj σ' τ_src rs false, he_s, hσ, hr ▸ hr', rfl⟩,
            hr ▸ hτ', ⟨A_src, hA_src_12, .symProj σ' τ_src rs false, he_s, rs, Or.inr (by rw [hσ]), hr ▸ hr'⟩⟩
        · simp [absOutKeysOfEntry] at hpe_s
      | _ => simp [absOutKeysOfEntry] at hpe_s
    obtain ⟨τ_src, hty_src, hgb_src, hsrc_bor⟩ := hcoh_src
    simp only [keepMergedNonEdge, List.any_eq_true] at hkeep
    obtain ⟨e_m, he_m, hbm⟩ := hkeep
    have hsub_em : e_m ∈ A₁.entries ∨ e_m ∈ A₂.entries := by
      rcases dagCompose_mergeAbs_entries_sub hmerge _ he_m with h | h
      · exact Or.inl (hB₁_ent ▸ h)
      · exact Or.inr h
    have hmk_proj : ∀ (τ_m : SymTy) (R_m : List RegionVar),
        SymStateProjTyAt Ω σ r τ_m →
        (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
          ∃ R, (e = .projBorrows σ τ_m R ∨ e = .symProj σ τ_m R false) ∧ r ∈ R) →
        (∀ hgb : τ_m.giveBackSlotTy? [r] = some τ_s,
          (.proj σ r, τ_s) ∈ absOutKeysOfEntry e_m) →
        (.proj σ r) ∈ (absOutKeys A_merged ++ ectx'.outWiresOf newId).map Prod.fst ++ ectx'.retiredWires newId :=
      fun τ_m _ hty_m hm_bor hmem_m => by
        have heq_ty : τ_m.eqUpToRegions τ_src = true := hbor_proj_eq σ r τ_m τ_src hm_bor hsrc_bor
        have hgb_m : τ_m.giveBackSlotTy? [r] = some τ_s := (hcoh σ r τ_m τ_src hty_m hty_src heq_ty).trans hgb_src
        refine List.mem_append_left _ ?_
        rw [List.map_append]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨(BackSlotKey.proj σ r, τ_s),
          List.mem_flatMap.mpr ⟨e_m, he_m, hmem_m hgb_m⟩, rfl⟩)
    cases e_m with
    | projBorrows σ' τ_m R_m =>
      simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hbm
      rcases hbm with ⟨rfl, hr_m⟩
      have hty_m : SymStateProjTyAt Ω σ' r τ_m := hsub_em.elim
        (fun h => Or.inl ⟨A₁, hA₁_mem, _, h, rfl, hr_m, rfl⟩)
        (fun h => Or.inl ⟨A₂, hA₂_mem, _, h, rfl, hr_m, rfl⟩)
      have hm_bor : ∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
          ∃ R, (e = .projBorrows σ' τ_m R ∨ e = .symProj σ' τ_m R false) ∧ r ∈ R :=
        hsub_em.elim
          (fun h => ⟨A₁, List.mem_cons_self, _, h, R_m, Or.inl rfl, hr_m⟩)
          (fun h => ⟨A₂, .tail _ List.mem_cons_self, _, h, R_m, Or.inl rfl, hr_m⟩)
      exact hmk_proj τ_m R_m hty_m hm_bor fun hgb => by
        simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff]
        exact ⟨r, hr_m, τ_s, hgb, rfl⟩
    | symProj σ' τ_m R_m isLoan =>
      cases isLoan
      · simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hbm
        rcases hbm with ⟨rfl, hr_m⟩
        have hty_m : SymStateProjTyAt Ω σ' r τ_m := hsub_em.elim
          (fun h => Or.inl ⟨A₁, hA₁_mem, _, h, rfl, hr_m, rfl⟩)
          (fun h => Or.inl ⟨A₂, hA₂_mem, _, h, rfl, hr_m, rfl⟩)
        have hm_bor : ∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
            ∃ R, (e = .projBorrows σ' τ_m R ∨ e = .symProj σ' τ_m R false) ∧ r ∈ R :=
          hsub_em.elim
            (fun h => ⟨A₁, List.mem_cons_self, _, h, R_m, Or.inr rfl, hr_m⟩)
            (fun h => ⟨A₂, .tail _ List.mem_cons_self, _, h, R_m, Or.inr rfl, hr_m⟩)
        exact hmk_proj τ_m R_m hty_m hm_bor fun hgb => by
          simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff]
          exact ⟨r, hr_m, τ_s, hgb, rfl⟩
      · simp at hbm
    | _ => simp at hbm
  | loanInner o r =>
    rcases hor with h1 | h2
    · simp only [List.mem_append, List.map_append, List.mem_map] at h1
      rcases h1 with (⟨p, hp, hpk⟩ | ⟨p, hp, hpk⟩) | hret
      · rcases dagCompose_absOut_isLoanOrProj hp with ⟨_, h⟩ | ⟨_, _, h⟩ <;>
          rw [h] at hpk <;> cases hpk
      · simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨x, hx, rfl⟩ | ⟨x, _, rfl⟩
        · dsimp only [BackSlotKey.loanInner.injEq] at hpk; rcases hpk with ⟨rfl, rfl⟩
          exact List.mem_append_left _ (by rw [List.map_append]; exact List.mem_append_right _ (hmem_out_new x hx))
        · cases hpk
      · refine List.mem_append_right _ ?_
        simp only [ectx', dagCompose_ectx, beq_self_eq_true, ↓reduceIte, hB₁_id]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hret))
    · simp only [List.mem_append, List.map_append, List.mem_map] at h2
      rcases h2 with (⟨p, hp, hpk⟩ | ⟨p, hp, hpk⟩) | hret
      · rcases dagCompose_absOut_isLoanOrProj hp with ⟨_, h⟩ | ⟨_, _, h⟩ <;>
          rw [h] at hpk <;> cases hpk
      · simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨x, hx, rfl⟩ | ⟨x, _, rfl⟩
        · dsimp only [BackSlotKey.loanInner.injEq] at hpk; rcases hpk with ⟨rfl, rfl⟩
          by_cases hc : (ectx.innerIn B₁.id).contains x
          · refine List.mem_append_right _ ?_
            simp only [ectx', dagCompose_ectx, beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_map, List.mem_filter]
            exact Or.inl (Or.inr ⟨x, ⟨hx, hc⟩, rfl⟩)
          · refine List.mem_append_left _ ?_
            rw [List.map_append]
            refine List.mem_append_right _ (List.mem_map.mpr ⟨(BackSlotKey.loanInner x.1 x.2.1, x.2.2), ?_, rfl⟩)
            simp only [ectx', dagCompose_ectx, EdgeResCtx.outWiresOf, beq_self_eq_true, ↓reduceIte]
            exact List.mem_append_left _ (List.mem_map.mpr ⟨x, List.mem_append_right _
              (List.mem_filter.mpr ⟨hx, by simpa using fun h => hc (List.contains_iff_mem.mpr h)⟩), rfl⟩)
        · cases hpk
      · refine List.mem_append_right _ ?_
        simp only [ectx', dagCompose_ectx, beq_self_eq_true, ↓reduceIte]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hret))
  | outerToPipe o r =>
    rcases hor with h1 | h2
    · simp only [List.mem_append, List.map_append, List.mem_map] at h1
      rcases h1 with (⟨p, hp, hpk⟩ | ⟨p, hp, hpk⟩) | hret
      · rcases dagCompose_absOut_isLoanOrProj hp with ⟨_, h⟩ | ⟨_, _, h⟩ <;>
          rw [h] at hpk <;> cases hpk
      · simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨x, _, rfl⟩ | ⟨x, hx, rfl⟩
        · cases hpk
        · dsimp only [BackSlotKey.outerToPipe.injEq] at hpk; rcases hpk with ⟨rfl, rfl⟩
          exact List.mem_append_left _ (by rw [List.map_append]; exact List.mem_append_right _ (hmem_pipe_new x hx))
      · refine List.mem_append_right _ ?_
        simp only [ectx', dagCompose_ectx, beq_self_eq_true, ↓reduceIte, hB₁_id]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hret))
    · simp only [List.mem_append, List.map_append, List.mem_map] at h2
      rcases h2 with (⟨p, hp, hpk⟩ | ⟨p, hp, hpk⟩) | hret
      · rcases dagCompose_absOut_isLoanOrProj hp with ⟨_, h⟩ | ⟨_, _, h⟩ <;>
          rw [h] at hpk <;> cases hpk
      · simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp
        rcases hp with ⟨x, _, rfl⟩ | ⟨x, hx, rfl⟩
        · cases hpk
        · dsimp only [BackSlotKey.outerToPipe.injEq] at hpk; rcases hpk with ⟨rfl, rfl⟩
          by_cases hc : (ectx.outerPipeIn B₁.id).contains x
          · refine List.mem_append_right _ ?_
            simp only [ectx', dagCompose_ectx, beq_self_eq_true, ↓reduceIte, List.mem_append, List.mem_map, List.mem_filter]
            exact Or.inr ⟨x, ⟨hx, hc⟩, rfl⟩
          · refine List.mem_append_left _ ?_
            rw [List.map_append]
            refine List.mem_append_right _ (List.mem_map.mpr ⟨(BackSlotKey.outerToPipe x.1 x.2.1, x.2.2), ?_, rfl⟩)
            simp only [ectx', dagCompose_ectx, EdgeResCtx.outWiresOf, beq_self_eq_true, ↓reduceIte]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨x, List.mem_append_right _
              (List.mem_filter.mpr ⟨hx, by simpa using fun h => hc (List.contains_iff_mem.mpr h)⟩), rfl⟩)
      · refine List.mem_append_right _ ?_
        simp only [ectx', dagCompose_ectx, beq_self_eq_true, ↓reduceIte]
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hret))

omit [LLBCBaseGS GF] in
private theorem dagCompose_consumers_merged {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {ectx : EdgeResCtx ctx GF}
    {Ω : SymState} {A₁ A₂ B₁ A_merged : RegionAbs}
    {m_out₁ m_out₂ : SlotValMap ctx}
    (hwf_c : EdgeResCtxWF Ω ectx)
    (hA₁_mem : A₁ ∈ Ω.abs) (hA₂_mem : A₂ ∈ Ω.abs) (hne : A₁.id ≠ A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hB₁_id : B₁.id = A₁.id)
    (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents) :
    let ectx' := dagCompose_ectx ectx B₁ A₂ A_merged.id
    let m_out := SlotValMap.mergeEdgeOut A₁.id A₂.id A_merged.id m_out₁ m_out₂ (keepMergedNonEdge A_merged)
    ([∗list] cid ∈ (ectx.consumers A₁.id).filter (· != A₂.id), ectx.edgeRes A₁.id cid m_out₁) ∗
      ([∗list] cid ∈ (ectx.consumers A₂.id).filter (· != A₁.id), ectx.edgeRes A₂.id cid m_out₂) ⊢@{IProp GF}
      ([∗list] cid ∈ ectx'.consumers A_merged.id, ectx'.edgeRes A_merged.id cid m_out) := by
  intro ectx' m_out
  let newId := A_merged.id
  let cs := ectx'.consumers newId
  have hcs_nd : cs.Nodup := by
    dsimp only [cs, ectx', dagCompose_ectx, newId]
    simp only [beq_self_eq_true, ↓reduceIte]
    exact cntNoDup_eraseDups _ _ (Nat.le_refl _)
  have hnd_c1 : ((ectx.consumers A₁.id).filter (· != A₂.id)).Nodup := (hwf_c.2.2.1 A₁ hA₁_mem).1.filter _
  have hnd_c2 : ((ectx.consumers A₂.id).filter (· != A₁.id)).Nodup := (hwf_c.2.2.1 A₂ hA₂_mem).1.filter _
  have hcs_mem_c1 : ∀ cid ∈ (ectx.consumers A₁.id).filter (· != A₂.id), cid ∈ cs := fun cid hc => by
    simp only [List.mem_filter, bne_iff_ne] at hc
    obtain ⟨C, hC, hCid, hcpar⟩ := ((hwf_c.2.2.1 A₁ hA₁_mem).2 cid).mp hc.1
    have hc1 : cid ≠ A₁.id := fun h => by
      have hCA := hwf_c.abs_unique hC hA₁_mem (hCid.trans h)
      exact hno_self A₁ hA₁_mem (by rw [← hCA]; exact hCid ▸ h ▸ hcpar)
    have hc_rem : C ∈ ((Ω.removeAbs A₁.id).removeAbs A₂.id).abs :=
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr (hCid ▸ hc1)⟩, bne_iff_ne.mpr (hCid ▸ hc.2)⟩
    have hcn : cid ≠ newId := fun h => hfresh ⟨C, hc_rem, hCid.trans h⟩
    dsimp only [cs, ectx', dagCompose_ectx, newId]
    simp only [beq_self_eq_true, ↓reduceIte, List.mem_eraseDups, List.mem_filter, List.mem_append,
      Bool.and_eq_true, bne_iff_ne, hB₁_id]
    exact ⟨Or.inl hc.1, ⟨hc1, hc.2⟩, hcn⟩
  have hcs_mem_c2 : ∀ cid ∈ (ectx.consumers A₂.id).filter (· != A₁.id), cid ∈ cs := fun cid hc => by
    simp only [List.mem_filter, bne_iff_ne] at hc
    obtain ⟨C, hC, hCid, hcpar⟩ := ((hwf_c.2.2.1 A₂ hA₂_mem).2 cid).mp hc.1
    have hc2 : cid ≠ A₂.id := fun h => by
      have hCA := hwf_c.abs_unique hC hA₂_mem (hCid.trans h)
      exact hno_self A₂ hA₂_mem (by rw [← hCA]; exact hCid ▸ h ▸ hcpar)
    have hc_rem : C ∈ ((Ω.removeAbs A₁.id).removeAbs A₂.id).abs :=
      List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr (hCid ▸ hc.2)⟩, bne_iff_ne.mpr (hCid ▸ hc2)⟩
    have hcn : cid ≠ newId := fun h => hfresh ⟨C, hc_rem, hCid.trans h⟩
    dsimp only [cs, ectx', dagCompose_ectx, newId]
    simp only [beq_self_eq_true, ↓reduceIte, List.mem_eraseDups, List.mem_filter, List.mem_append,
      Bool.and_eq_true, bne_iff_ne, hB₁_id]
    exact ⟨Or.inr hc.1, ⟨hc.2, hc2⟩, hcn⟩
  have hcs_sub : ∀ cid ∈ cs, cid ≠ A₁.id ∧ cid ≠ A₂.id ∧ cid ≠ newId ∧
      (cid ∈ (ectx.consumers A₁.id).filter (· != A₂.id) ∨ cid ∈ (ectx.consumers A₂.id).filter (· != A₁.id)) := by
    intro cid hc
    dsimp only [cs, ectx', dagCompose_ectx, newId] at hc
    simp only [beq_self_eq_true, ↓reduceIte, List.mem_eraseDups, List.mem_filter, List.mem_append,
      Bool.and_eq_true, bne_iff_ne, hB₁_id] at hc
    refine ⟨hc.2.1.1, hc.2.1.2, hc.2.2, ?_⟩
    rcases hc.1 with h | h
    · exact Or.inl (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr hc.2.1.2⟩)
    · exact Or.inr (List.mem_filter.mpr ⟨h, bne_iff_ne.mpr hc.2.1.1⟩)
  have h1_trans := dagCompose_bigSepL_ite_merge (ectx.consumers A₁.id).contains
    (fun cid => ectx.edgeRes A₁.id cid (m_out.remapChildEdgeIn A₁.id A₂.id newId cid))
    hcs_nd hnd_c1 (fun x => ⟨fun hx => ⟨hcs_mem_c1 x hx, List.contains_iff_mem.mpr (List.mem_filter.mp hx).1⟩,
      fun ⟨h1, h2⟩ => List.mem_filter.mpr ⟨List.contains_iff_mem.mp h2, bne_iff_ne.mpr (hcs_sub x h1).2.1⟩⟩)
  have h2_trans := dagCompose_bigSepL_ite_merge (ectx.consumers A₂.id).contains
    (fun cid => ectx.edgeRes A₂.id cid (m_out.remapChildEdgeIn A₁.id A₂.id newId cid))
    hcs_nd hnd_c2 (fun x => ⟨fun hx => ⟨hcs_mem_c2 x hx, List.contains_iff_mem.mpr (List.mem_filter.mp hx).1⟩,
      fun ⟨h1, h2⟩ => List.mem_filter.mpr ⟨List.contains_iff_mem.mp h2, bne_iff_ne.mpr (hcs_sub x h1).1⟩⟩)
  iintro ⟨H1, H2⟩
  have h1_c := (dagCompose_bigSepL_congr fun cid hc => by
    have hne_all := hcs_sub cid (hcs_mem_c1 cid hc)
    exact hwf_c.2.1 A₁.id cid m_out₁ (m_out.remapChildEdgeIn A₁.id A₂.id newId cid) fun k v hv => by
      dsimp only [m_out]
      rw [SlotValMap.remapChildEdgeIn_left,
        SlotValMap.mergeEdgeOut_even _ _ _ _ _ _ _ hne_all.1 hne_all.2.1 hne_all.2.2.1 (keepMergedNonEdge A_merged)]
      exact hv).trans h1_trans
  have h2_c := (dagCompose_bigSepL_congr fun cid hc => by
    have hne_all := hcs_sub cid (hcs_mem_c2 cid hc)
    exact hwf_c.2.1 A₂.id cid m_out₂ (m_out.remapChildEdgeIn A₁.id A₂.id newId cid) fun k v hv => by
      dsimp only [m_out]
      rw [SlotValMap.remapChildEdgeIn_right _ _ _ _ _ _ hne,
        SlotValMap.mergeEdgeOut_odd _ _ _ _ _ _ _ hne_all.1 hne_all.2.1 hne_all.2.2.1 (keepMergedNonEdge A_merged)]
      exact hv).trans h2_trans
  ihave H1t := h1_c $$ H1
  ihave H2t := h2_c $$ H2
  iapply (dagCompose_bigSepL_congr fun cid _ => by
    dsimp only [ectx', dagCompose_ectx, newId]; simp only [beq_self_eq_true, ↓reduceIte, hB₁_id]; exact .rfl)
  iapply (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)).2
  iframe H1t H2t

private theorem dagCompose_backMerged_entry {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)}
    {Ω : SymState} {env_exec env' : SymExecEnv ctx}
    {A₁ A₂ B₁ A_merged : RegionAbs} {fs₁ fs₂ fs_m : List AbsEntryFrac}
    (hwf_c : EdgeResCtxWF Ω ectx)
    (hwf_e : HandoffEdgesWF Ω edges)
    (hEnv : HiEnvEraseCoherent env ctx bridge)
    (hcoh : ProjSlotTyCoherent Ω)
    (hmut : MutLoanSlotTyCoherent env L U Ω)
    (hsr : SlotResEraseCoherent ctx slotRes L U (· ∈ Ω.allLoans))
    (hA₁_mem : A₁ ∈ Ω.abs) (hA₂_mem : A₂ ∈ Ω.abs)
    (hne : A₁.id ≠ A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hB₁_id : B₁.id = A₁.id)
    (hB₁_ent : B₁.entries = A₁.entries)
    (hB₁_par : B₁.parents = A₁.parents ∨ B₁.parents = A₁.parents.filter (· != A₂.id))
    (hmerge : MergeAbs B₁ A₂ A_merged)
    (hlen_m : A_merged.entries.length = fs_m.length)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup)
    (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hback_m : env'.backs A_merged.id = fun m_in => do
      let m_out₂ ← env_exec.backs A₂.id (m_in.remapMergedIn A₁.id A₂.id A_merged.id false)
      let m_out₁ ← env_exec.backs A₁.id (m_out₂.union (m_in.remapMergedIn A₁.id A₂.id A_merged.id true))
      pure (SlotValMap.mergeEdgeOut A₁.id A₂.id A_merged.id m_out₁ m_out₂ (keepMergedNonEdge A_merged)))
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true →
      A_merged.containsLoanMut ℓ = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false →
      A_merged.containsLoan ℓ = false)
    (hdisj_in1_out2 : ∀ k ∈ (absInKeys A₁).map Prod.fst, k ∈ (absInKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₂).map Prod.fst)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hbor_proj_eq : ∀ σ r τ₁ τ₂,
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₁ R ∨ e = .symProj σ τ₁ R false) ∧ r ∈ R) →
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₂ R ∨ e = .symProj σ τ₂ R false) ∧ r ∈ R) →
      τ₁.eqUpToRegions τ₂ = true) :
    let ectx' := dagCompose_ectx ectx B₁ A₂ A_merged.id
    let edges' := dagCompose_edges A₁.id A₂.id A_merged.id edges
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A₁ fs₁ ∗
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges A₂ fs₂ ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env' edges' A_merged fs_m := by
  intro ectx' edges'
  let newId := A_merged.id
  have hm := dagCompose_mergeAbs_props hmerge
  have hno21 : A₂.id ∉ B₁.parents := hm.2.2.2.2.2.1
  have hno12 : B₁.id ∉ A₂.parents := hm.2.2.2.2.1
  have hp_all := dagCompose_perm_abs_split hwf_c.1 hA₁_mem hA₂_mem hne
  let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
  have hin_12_nd : ((ectx.inWiresOf A₁.id).map Prod.fst ++ (ectx.inWiresOf A₂.id).map Prod.fst).Nodup := by
    have hperm : (Ω.abs.flatMap fun A => ectx.inWiresOf A.id).Perm
        (ectx.inWiresOf A₁.id ++ ectx.inWiresOf A₂.id ++ Ω_rem.abs.flatMap fun A => ectx.inWiresOf A.id) := by
      have hp := dagCompose_perm_flatMap (fun A => ectx.inWiresOf A.id) hp_all
      simp only [List.flatMap_cons, ← List.append_assoc] at hp; exact hp
    have hnd : (((ectx.inWiresOf A₁.id).map Prod.fst ++ (ectx.inWiresOf A₂.id).map Prod.fst) ++
        (Ω_rem.abs.flatMap fun A => ectx.inWiresOf A.id).map Prod.fst).Nodup := by
      simpa [List.map_append] using (hperm.map Prod.fst).nodup_iff.mp hwf_c.2.2.2.2.1
    exact (List.nodup_append.mp hnd).1
  have hout_12_nd : ((ectx.outWiresOf A₁.id).map Prod.fst ++ (ectx.outWiresOf A₂.id).map Prod.fst).Nodup := by
    have hperm : (Ω.abs.flatMap fun A => ectx.outWiresOf A.id).Perm
        (ectx.outWiresOf A₁.id ++ ectx.outWiresOf A₂.id ++ Ω_rem.abs.flatMap fun A => ectx.outWiresOf A.id) := by
      have hp := dagCompose_perm_flatMap (fun A => ectx.outWiresOf A.id) hp_all
      simp only [List.flatMap_cons, ← List.append_assoc] at hp; exact hp
    have hnd : (((ectx.outWiresOf A₁.id).map Prod.fst ++ (ectx.outWiresOf A₂.id).map Prod.fst) ++
        (Ω_rem.abs.flatMap fun A => ectx.outWiresOf A.id).map Prod.fst).Nodup := by
      simpa [List.map_append] using (hperm.map Prod.fst).nodup_iff.mp hwf_c.2.2.2.2.2.1
    exact (List.nodup_append.mp hnd).1
  have hin_1_nd : ((ectx.inWiresOf A₁.id).map Prod.fst).Nodup := (List.nodup_append.mp hin_12_nd).1
  have hout_2_nd : ((ectx.outWiresOf A₂.id).map Prod.fst).Nodup := (List.nodup_append.mp hout_12_nd).2.1
  have hout_12_disj : ∀ k₁ ∈ (ectx.outWiresOf A₁.id).map Prod.fst,
      ∀ k₂ ∈ (ectx.outWiresOf A₂.id).map Prod.fst, k₁ ≠ k₂ := (List.nodup_append.mp hout_12_nd).2.2
  have h_in1_wire_nd : (ectx.innerIn A₁.id).Nodup ∧ (ectx.outerPipeIn A₁.id).Nodup := by
    have hnd := List.nodup_append.mp (dagCompose_nodup_of_map_nodup Prod.fst hin_1_nd)
    exact ⟨dagCompose_nodup_of_map_nodup (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ)) hnd.1,
           dagCompose_nodup_of_map_nodup (fun (o, r, τ) => (BackSlotKey.outerToPipe o r, τ)) hnd.2.1⟩
  have h_out2_wire_nd : (ectx.innerOut A₂.id).Nodup ∧ (ectx.outerPipeOut A₂.id).Nodup := by
    have hnd := List.nodup_append.mp (dagCompose_nodup_of_map_nodup Prod.fst hout_2_nd)
    exact ⟨dagCompose_nodup_of_map_nodup (fun (o, r, τ) => (BackSlotKey.loanInner o r, τ)) hnd.1,
           dagCompose_nodup_of_map_nodup (fun (o, r, τ) => (BackSlotKey.outerToPipe o r, τ)) hnd.2.1⟩
  have hnoUncancMut_B : ∀ ℓ, B₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true →
      A_merged.containsLoanMut ℓ = false := by
    intro ℓ h1 h2; apply hnoUncancMut ℓ _ h2
    dsimp only [RegionAbs.containsLoanMut] at h1 ⊢; rw [← hB₁_ent]; exact h1
  have hmut_B : ∀ ℓ ty v, .loanMut ℓ ty ∈ B₁.entries → .borrowMut ℓ v ∈ A₂.entries →
      v.hasNoLoansOrBorrows = true → A_merged.containsLoanMut ℓ = false →
      ∃ τ₂, v.absBorrowMutPointeeTy? = some τ₂ ∧
        ∀ m : SlotValMap ctx, SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) τ₂ m ⊢@{IProp GF}
          SlotResEntry env ctx bridge L γt slotRes U (.loan ℓ) ty m := by
    intro ℓ ty v h1 h2 hv _
    have hloan : hasLoanMutAt Ω ℓ ty :=
      Or.inr (Or.inr ⟨A₁, hA₁_mem, .loanMut ℓ ty, hB₁_ent ▸ h1, Or.inl rfl⟩)
    obtain ⟨τ₂, hτ₂, _⟩ :=
      MutLoanSlotTyCoherent_slotResEntry_compat hEnv hsr hmut hA₂_mem h2 hv hloan (γt := γt) (m := SlotValMap.empty ctx)
    refine ⟨τ₂, hτ₂, fun m => ?_⟩
    obtain ⟨τ₂', hτ₂', hwand⟩ :=
      MutLoanSlotTyCoherent_slotResEntry_compat hEnv hsr hmut hA₂_mem h2 hv hloan (γt := γt) (m := m)
    rw [hτ₂] at hτ₂'; cases hτ₂'; exact hwand
  have hproj_B : ∀ σ τ₁ R₁ τ₂ R₂, .projLoans σ τ₁ R₁ ∈ B₁.entries → .projBorrows σ τ₂ R₂ ∈ A₂.entries →
      projMaskMatch τ₁ R₁ τ₂ R₂ = true →
      ∀ m : SlotValMap ctx,
        ([∗list] r ∈ R₂, match τ₂.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m | none => iprop(emp)) ⊢@{IProp GF}
        ([∗list] r ∈ R₁, match τ₁.giveBackSlotTy? [r] with
          | some τ_s => SlotResEntry env ctx bridge L γt slotRes U (.proj σ r) τ_s m | none => iprop(emp)) := by
    intro σ τ₁ R₁ τ₂ R₂ h1 h2 hmatch m
    have h1' : .projLoans σ τ₁ R₁ ∈ A₁.entries := hB₁_ent ▸ h1
    exact dagCompose_proj_compat_of_coh env ctx bridge L γt slotRes U m σ R₁ R₂ τ₁ τ₂
      (hproj_nd A₁ hA₁_mem σ τ₁ R₁ h1')
      (fun r hr => List.contains_iff_mem.mp (by rw [← dagCompose_projMaskMatch_R_eq hmatch r]; exact List.contains_iff_mem.mpr hr))
      (fun r hr => by
        have hr2 := List.contains_iff_mem.mp (by rw [← dagCompose_projMaskMatch_R_eq hmatch r]; exact List.contains_iff_mem.mpr hr)
        have heq_ty : τ₁.eqUpToRegions τ₂ = true := by
          simp only [projMaskMatch, Bool.and_eq_true] at hmatch; exact hmatch.1.1.1
        exact (hcoh σ r τ₁ τ₂
          (Or.inl ⟨A₁, hA₁_mem, .projLoans σ τ₁ R₁, h1', rfl, hr, rfl⟩)
          (Or.inl ⟨A₂, hA₂_mem, .projBorrows σ τ₂ R₂, h2, rfl, hr2, rfl⟩)
          heq_ty).symm)
  obtain ⟨surv₁, surv₂, hm_eq, h1in, h1out, h2in, h2out, h_in2, h_step, h_out1⟩ :=
    dagCompose_mergeAbs_entries env ctx bridge L γt slotRes U hmerge hnoUncancMut_B hmut_B hproj_B
  have hlen_m' : surv₁.length + surv₂.length = fs_m.length := by
    rw [← List.length_append, ← hm_eq]; exact hlen_m
  let fs_m₁ := fs_m.take surv₁.length
  let fs_m₂ := fs_m.drop surv₁.length
  have hlen_m1 : surv₁.length = fs_m₁.length := (List.length_take_of_le (by omega)).symm
  have hlen_m2 : surv₂.length = fs_m₂.length := by simp [fs_m₂]; omega
  unfold OwnAbsDagEntry InterpAbsDagWand
  iintro ⟨⟨%held₁, Hh₁, %hl₁, Hw₁⟩, ⟨%held₂, Hh₂, %hl₂, Hw₂⟩⟩
  iexists iprop(held₁ ∗ held₂)
  isplitl [Hh₁ Hh₂]; · iframe Hh₁ Hh₂
  isplitr; · ipureintro; exact hlen_m
  iintro %m_in %TermPost %Ψ ⟨Hh₁', Hh₂'⟩ Hpool Hin Hwin Hpar HexIn Hwp
  -- Step 1: Split `Hin` along `A_merged.entries = surv₁ ++ surv₂`
  irevert Hin; rw [hm_eq]; unfold InterpAbsInEntries
  iintro Hin_all
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).1 $$ Hin_all with ⟨Hin₁_raw, Hin₂_raw⟩
  have h_in2_rm : InterpAbsInEntries env ctx bridge L γt slotRes U m_in surv₂ ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U (m_in.remapMergedIn A₁.id A₂.id newId false) A₂.entries := by
    refine (h_in2 m_in).trans ?_
    refine (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in A₂.entries).1.trans ?_
    refine .trans ?_ (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes
      (m_in.remapMergedIn A₁.id A₂.id newId false) A₂.entries).2
    refine (WireSlotBag_congr_map fun p hp => ?_).1
    symm; refine SlotValMap.remapMergedIn_false_other A₁.id A₂.id newId m_in p.1 fun pa idx _ => ?_
    exact dagCompose_absIn_nonEdge A₂.entries p pa A₂.id idx hp
  unfold InterpAbsInEntries at h_in2_rm
  ihave Hin₂ := h_in2_rm $$ Hin₂_raw
  -- Step 2: Split `Hwin` (`ectx'.inWiresOf newId`)
  have hwin_new : ectx'.inWiresOf newId =
      ((ectx.innerIn A₂.id).map (fun (ℓ, r, τ) => (.loanInner ℓ r, τ)) ++
       ((ectx.innerIn A₁.id).filter (fun x => !(ectx.innerOut A₂.id).contains x)).map
         (fun (ℓ, r, τ) => (.loanInner ℓ r, τ))) ++
      ((ectx.outerPipeIn A₂.id).map (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ)) ++
       ((ectx.outerPipeIn A₁.id).filter (fun x => !(ectx.outerPipeOut A₂.id).contains x)).map
         (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) := by
    simp only [ectx', dagCompose_ectx, EdgeResCtx.inWiresOf, hB₁_id, newId, beq_self_eq_true,
      ↓reduceIte, List.map_append]
  irevert Hwin; rw [hwin_new]; iintro Hwin
  icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_in).1 $$ Hwin with ⟨Hw_inners, Hw_pipes⟩
  icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_in).1 $$ Hw_inners with ⟨Hw_i2, Hw_i1_surv⟩
  icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_in).1 $$ Hw_pipes with ⟨Hw_p2, Hw_p1_surv⟩
  have hrm_nonEdge : ∀ (ks : List (BackSlotKey × SymTy)) (b : Bool) (m₀ : SlotValMap ctx),
      (∀ p ∈ ks, ∀ pa ca ia, p.1 ≠ .edge pa ca ia) →
      WireSlotBag env ctx bridge L γt slotRes U ks m₀ ⊢@{IProp GF}
        WireSlotBag env ctx bridge L γt slotRes U ks (m₀.remapMergedIn A₁.id A₂.id newId b) := by
    intro ks b m₀ hne_k
    refine (WireSlotBag_congr_map fun p hp => ?_).1
    symm; cases b
    · exact SlotValMap.remapMergedIn_false_other A₁.id A₂.id newId m₀ p.1 fun pa idx _ => hne_k p hp pa A₂.id idx
    · exact SlotValMap.remapMergedIn_true_other A₁.id A₂.id newId m₀ p.1 fun pa idx _ => hne_k p hp pa A₁.id idx
  ihave Hw_i2' := hrm_nonEdge _ false m_in (fun p hp _ _ _ h => by
    simp only [List.mem_map] at hp; rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩; cases h) $$ Hw_i2
  ihave Hw_p2' := hrm_nonEdge _ false m_in (fun p hp _ _ _ h => by
    simp only [List.mem_map] at hp; rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩; cases h) $$ Hw_p2
  ihave Hwin₂_raw := (WireSlotBag_append env ctx bridge L γt slotRes _ _ _).2 $$ [Hw_i2' Hw_p2']
  · iframe Hw_i2' Hw_p2'
  have hwin₂_fold : WireSlotBag env ctx bridge L γt slotRes U
      ((ectx.innerIn A₂.id).map (fun (ℓ, r, τ) => (.loanInner ℓ r, τ)) ++
       (ectx.outerPipeIn A₂.id).map (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ)))
      (m_in.remapMergedIn A₁.id A₂.id newId false) =
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A₂.id)
        (m_in.remapMergedIn A₁.id A₂.id newId false) := rfl
  irevert Hwin₂_raw; rw [hwin₂_fold]; iintro Hwin₂
  -- Step 3: Split `Hpar` (`A_merged.parents`) into `B₁.parents` and `A₂.parents`
  have hpar_nd_m : A_merged.parents.Nodup := hm.2.2.2.2.2.2.1
  have hpar_nd_B1 : B₁.parents.Nodup := by
    rcases hB₁_par with hb | hb
    · rw [hb]; exact hpar_nd A₁ hA₁_mem
    · rw [hb]; exact (hpar_nd A₁ hA₁_mem).filter _
  have hpar_nd_A2 : A₂.parents.Nodup := hpar_nd A₂ hA₂_mem
  have h_in_m_of_B1 : ∀ pid ∈ B₁.parents, pid ∈ A_merged.parents := fun pid hp => by
    have hne1 : pid ≠ B₁.id := fun h => by
      rcases hB₁_par with hb | hb
      · exact hno_self A₁ hA₁_mem (hB₁_id ▸ hb ▸ h ▸ hp)
      · exact hno_self A₁ hA₁_mem (hB₁_id ▸ h ▸ (List.mem_filter.mp (hb ▸ hp)).1)
    have hne2 : pid ≠ A₂.id := fun h => hno21 (h ▸ hp)
    have hnen : pid ≠ newId := fun h => by
      have horig : pid ∈ A₁.parents := by
        rcases hB₁_par with hb | hb
        · exact hb ▸ hp
        · exact (List.mem_filter.mp (hb ▸ hp)).1
      obtain ⟨P, hP, hPid⟩ := hpar_wf A₁ hA₁_mem pid horig
      exact hfresh ⟨P, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr (hPid ▸ hB₁_id ▸ hne1)⟩,
        bne_iff_ne.mpr (hPid ▸ hne2)⟩, hPid.trans h⟩
    rw [hm.2.1, List.mem_eraseDups, List.mem_filter, List.mem_append]
    exact ⟨Or.inl hp, by simp [bne, hne1, hne2, hnen, newId]⟩
  have h_in_m_of_A2 : ∀ pid ∈ A₂.parents, pid ∈ A_merged.parents := fun pid hp => by
    have hne1 : pid ≠ B₁.id := fun h => hno12 (h ▸ hp)
    have hne2 : pid ≠ A₂.id := fun h => hno_self A₂ hA₂_mem (h ▸ hp)
    have hnen : pid ≠ newId := fun h => by
      obtain ⟨P, hP, hPid⟩ := hpar_wf A₂ hA₂_mem pid hp
      exact hfresh ⟨P, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr (hPid ▸ hB₁_id ▸ hne1)⟩,
        bne_iff_ne.mpr (hPid ▸ hne2)⟩, hPid.trans h⟩
    rw [hm.2.1, List.mem_eraseDups, List.mem_filter, List.mem_append]
    exact ⟨Or.inr hp, by simp [bne, hne1, hne2, hnen, newId]⟩
  have hpar_split : ([∗list] pid ∈ A_merged.parents, ectx'.edgeRes pid newId m_in) ⊢@{IProp GF}
      ([∗list] pid ∈ B₁.parents, ectx.edgeRes pid A₁.id (m_in.remapMergedIn A₁.id A₂.id newId true)) ∗
      ([∗list] pid ∈ A₂.parents, ectx.edgeRes pid A₂.id (m_in.remapMergedIn A₁.id A₂.id newId false)) := by
    have hsep_split : ([∗list] pid ∈ A_merged.parents, ectx'.edgeRes pid newId m_in) ⊢@{IProp GF}
        ([∗list] pid ∈ A_merged.parents,
          if B₁.parents.contains pid then
            ectx.edgeRes pid A₁.id (m_in.remapMergedIn A₁.id A₂.id newId true) else iprop(emp)) ∗
        ([∗list] pid ∈ A_merged.parents,
          if A₂.parents.contains pid then
            ectx.edgeRes pid A₂.id (m_in.remapMergedIn A₁.id A₂.id newId false) else iprop(emp)) := by
      have hsep_congr : ([∗list] pid ∈ A_merged.parents, ectx'.edgeRes pid newId m_in) ⊢@{IProp GF}
          ([∗list] pid ∈ A_merged.parents, iprop(
            (if B₁.parents.contains pid then
               ectx.edgeRes pid A₁.id (m_in.remapMergedIn A₁.id A₂.id newId true) else emp) ∗
            (if A₂.parents.contains pid then
               ectx.edgeRes pid A₂.id (m_in.remapMergedIn A₁.id A₂.id newId false) else emp))) :=
        dagCompose_bigSepL_congr fun pid hpid => by
          have hne_new : (pid == A_merged.id) = false :=
            beq_false_of_ne fun h => hm.2.2.2.2.2.2.2 (h ▸ hpid)
          dsimp only [ectx', dagCompose_ectx, newId]
          simp only [hne_new, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hB₁_id]
          exact .rfl
      exact hsep_congr.trans
        (BigSepL.bigSepL_sep_eqv (PROP := IProp GF)
          (Φ := fun _ pid => if B₁.parents.contains pid then
            ectx.edgeRes pid A₁.id (m_in.remapMergedIn A₁.id A₂.id newId true) else iprop(emp))
          (Ψ := fun _ pid => if A₂.parents.contains pid then
            ectx.edgeRes pid A₂.id (m_in.remapMergedIn A₁.id A₂.id newId false) else iprop(emp))).1
    refine hsep_split.trans (BI.sep_mono ?_ ?_)
    · exact dagCompose_bigSepL_ite_split (α := AbsId) (GF := GF) B₁.parents.contains
        (fun pid => (ectx.edgeRes pid A₁.id (m_in.remapMergedIn A₁.id A₂.id newId true) : IProp GF))
        hpar_nd_m hpar_nd_B1 fun x =>
          ⟨fun hx => ⟨h_in_m_of_B1 x hx, List.contains_iff_mem.mpr hx⟩,
           fun ⟨_, hx⟩ => List.contains_iff_mem.mp hx⟩
    · exact dagCompose_bigSepL_ite_split (α := AbsId) (GF := GF) A₂.parents.contains
        (fun pid => (ectx.edgeRes pid A₂.id (m_in.remapMergedIn A₁.id A₂.id newId false) : IProp GF))
        hpar_nd_m hpar_nd_A2 fun x =>
          ⟨fun hx => ⟨h_in_m_of_A2 x hx, List.contains_iff_mem.mpr hx⟩,
           fun ⟨_, hx⟩ => List.contains_iff_mem.mp hx⟩
  ihave Hpar_sp := hpar_split $$ Hpar
  icases Hpar_sp with ⟨Hpar₁_raw, Hpar₂⟩
  -- Step 4: Split `HexIn` along `dagCompose_edgesExtraIn_newId_wf`
  have hexIn_sp := dagCompose_edgesExtraIn_newId_wf A₁.id A₂.id newId hne m_in
    hno_self hfresh edges hwf_e
  icases hexIn_sp $$ HexIn with ⟨HexIn₁_raw, HexIn₂_filt⟩
  have hno_ex2_1 : ∀ q ∈ edgesExtraIn edges A₂.id, (q.1 != A₁.id) = true := fun q hq => by
    simp only [edgesExtraIn, List.mem_map, List.mem_filter, beq_iff_eq] at hq
    rcases hq with ⟨e, ⟨he, hce⟩, rfl⟩
    obtain ⟨_, ⟨P, hP, hPid⟩, ⟨C, hC, hCid, hcpar⟩⟩ := hwf_e e he
    have hC2 : C = A₂ := hwf_c.abs_unique hC hA₂_mem (hCid.trans hce)
    rw [hC2] at hcpar
    exact bne_iff_ne.mpr fun h => hno12 (hB₁_id ▸ h ▸ hcpar)
  have h_ex2_eq := List.filter_eq_self.mpr hno_ex2_1
  irevert HexIn₂_filt; rw [h_ex2_eq]; iintro HexIn₂
  -- Step 5: Execute `back₂` (`Hw₂`)!
  irevert Hwp
  rw [hback_m, _root_.Aeneas.ITree.wpWith_bind_eq]
  iintro Hwp
  imod Hw₂ $$ %(m_in.remapMergedIn A₁.id A₂.id newId false) %TermPost
      %(fun m_out₂ => Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
        (do let m_out₁ ← env_exec.backs A₁.id (m_out₂.union (m_in.remapMergedIn A₁.id A₂.id newId true))
            pure (SlotValMap.mergeEdgeOut A₁.id A₂.id newId m_out₁ m_out₂ (keepMergedNonEdge A_merged))) Ψ)
      Hh₂' Hpool Hin₂ Hwin₂ Hpar₂ HexIn₂ Hwp with
    ⟨%m_out₂, %hdom₂, Hpool', Hout₂_raw, Hwout₂, Hcons₂, HexOut₂, Hwp₁⟩
  -- Step 6: Prepare all inputs for `back₁` (`m_in₁ := m_out₂.union (m_in.remapMergedIn ... true)`)
  let m_in₁ := m_out₂.union (m_in.remapMergedIn A₁.id A₂.id newId true)
  have hret_absKey_not_mem : ∀ P ∈ Ω.abs, ∀ k, ((∃ ℓ, k = .loan ℓ) ∨ (∃ σ r, k = .proj σ r)) →
      k ∉ ectx.retiredWires P.id := fun P hP k hk hmem => by
    obtain ⟨o, r, ho | ho⟩ := (hwf_c.2.2.2.1 P hP k hmem).1 <;>
      rcases hk with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [h] at ho <;> cases ho
  have hdisj_surv1 : ∀ p ∈ surv₁.flatMap absInKeysOfEntry, m_out₂ p.1 = none := fun p hp => by
    have hm1 : p.1 ∈ (absInKeys A₁).map Prod.fst := by
      refine List.mem_map.mpr ⟨p, ?_, rfl⟩
      unfold absInKeys; rw [← hB₁_ent]; exact h1in p hp
    have hm_m : p.1 ∈ (absInKeys A_merged).map Prod.fst := by
      refine List.mem_map.mpr ⟨p, ?_, rfl⟩
      unfold absInKeys; rw [hm_eq, List.flatMap_append]
      exact List.mem_append_left _ hp
    have hnot2 := hdisj_in1_out2 p.1 hm1 hm_m
    have hlp := dagCompose_absIn_isLoanOrProj hp
    exact dagCompose_nonEdge_key_disj_outWires hdom₂ (fun _ _ _ => dagCompose_absIn_nonEdge surv₁ p _ _ _ hp) hnot2
      (dagCompose_absKey_not_mem_outWires ectx A₂.id hlp)
      (hret_absKey_not_mem A₂ hA₂_mem p.1 hlp)
  ihave Hout₂_bag := (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes
    m_out₂ A₂.entries fs₂ hl₂).1 $$ Hout₂_raw
  have h_in1_rm : InterpAbsInEntries env ctx bridge L γt slotRes U m_in surv₁ ⊢@{IProp GF}
      InterpAbsInEntries env ctx bridge L γt slotRes U (m_in.remapMergedIn A₁.id A₂.id newId true) surv₁ := by
    refine (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes m_in surv₁).1.trans ?_
    refine .trans ?_ (InterpAbsInEntries_equiv_wireSlotBag env ctx bridge L γt slotRes
      (m_in.remapMergedIn A₁.id A₂.id newId true) surv₁).2
    refine (WireSlotBag_congr_map fun p hp => ?_).1
    symm; exact SlotValMap.remapMergedIn_true_other A₁.id A₂.id newId m_in p.1 fun pa idx _ =>
      dagCompose_absIn_nonEdge surv₁ p pa A₁.id idx hp
  unfold InterpAbsInEntries at h_in1_rm h_step
  unfold absOutKeys at h_step
  ihave Hin₁_rm := h_in1_rm $$ Hin₁_raw
  icases h_step m_out₂ (m_in.remapMergedIn A₁.id A₂.id newId true) hdisj_surv1 $$
    [Hin₁_rm Hout₂_bag] with ⟨Hin₁_B1, Hsurv₂_bag⟩
  · iframe Hin₁_rm Hout₂_bag
  irevert Hin₁_B1; rw [hB₁_ent]; iintro Hin₁
  -- Split `Hwout₂` (`outWiresOf A₂`)
  have hwout₂_eq : ectx.outWiresOf A₂.id =
      (ectx.innerOut A₂.id).map (fun (ℓ, r, τ) => (.loanInner ℓ r, τ)) ++
      (ectx.outerPipeOut A₂.id).map (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ)) := rfl
  irevert Hwout₂; rw [hwout₂_eq]; iintro Hwout₂
  icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_out₂).1 $$ Hwout₂ with ⟨Hw_io2, Hw_po2⟩
  let predInnerIn1 : (LLBC.Loan × RegionVar × SymTy) → Bool := fun x => (ectx.innerIn A₁.id).contains x
  have hio2_split : WireSlotBag env ctx bridge L γt slotRes U
      ((ectx.innerOut A₂.id).map (fun (ℓ, r, τ) => (.loanInner ℓ r, τ))) m_out₂ ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.innerOut A₂.id).filter predInnerIn1).map (fun (ℓ, r, τ) => (.loanInner ℓ r, τ))) m_out₂ ∗
      WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.innerOut A₂.id).filter (fun x => !predInnerIn1 x)).map (fun (ℓ, r, τ) => (.loanInner ℓ r, τ))) m_out₂ := by
    unfold WireSlotBag
    rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map, BigSepL.bigSepL_map]
    exact dagCompose_bigSepL_split_pred predInnerIn1 _ _
  icases hio2_split $$ Hw_io2 with ⟨Hw_io2_cons, Hw_io2_surv⟩
  let predPipeIn1 : (LLBC.Loan × RegionVar × SymTy) → Bool := fun x => (ectx.outerPipeIn A₁.id).contains x
  have hpo2_split : WireSlotBag env ctx bridge L γt slotRes U
      ((ectx.outerPipeOut A₂.id).map (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out₂ ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.outerPipeOut A₂.id).filter predPipeIn1).map (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out₂ ∗
      WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.outerPipeOut A₂.id).filter (fun x => !predPipeIn1 x)).map (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out₂ := by
    unfold WireSlotBag
    rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map, BigSepL.bigSepL_map]
    exact dagCompose_bigSepL_split_pred predPipeIn1 _ _
  icases hpo2_split $$ Hw_po2 with ⟨Hw_po2_cons, Hw_po2_surv⟩
  have hrm_i1_disj : ∀ p ∈ ((ectx.innerIn A₁.id).filter (fun x => !(ectx.innerOut A₂.id).contains x)).map
      (fun (ℓ, r, τ) => (BackSlotKey.loanInner ℓ r, τ)), m_out₂ p.1 = none := fun p hp => by
    simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨ℓ, r, τ⟩, ⟨hm_in, hnot_c⟩, rfl⟩
    have hp_in : (BackSlotKey.loanInner ℓ r, τ) ∈ ectx.inWiresOf A₁.id :=
      List.mem_append_left _ (List.mem_map.mpr ⟨_, hm_in, rfl⟩)
    refine dagCompose_nonEdge_key_disj_outWires hdom₂ (fun _ _ _ h => by cases h)
      (dagCompose_wire_key_not_mem_absOut (Or.inl ⟨_, _, rfl⟩) A₂)
      (fun hmem => by
        obtain ⟨p₂, hp₂, heq⟩ := List.mem_map.mp hmem
        have hτ : τ = p₂.2 := hwf_c.wireTyAgree A₁ hA₁_mem A₂ hA₂_mem _ hp_in p₂ hp₂ heq.symm
        simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp₂
        rcases hp₂ with ⟨⟨_, _, _⟩, hm_out, rfl⟩ | ⟨⟨_, _, _⟩, _, rfl⟩
        · dsimp only [BackSlotKey.loanInner.injEq] at heq hτ
          rcases heq with ⟨rfl, rfl⟩; subst hτ; simp [hm_out] at hnot_c
        · cases heq)
      (fun hret => (hwf_c.2.2.2.1 A₂ hA₂_mem _ hret).2.1 A₁ hA₁_mem _ hp_in rfl)
  have hrm_p1_disj : ∀ p ∈ ((ectx.outerPipeIn A₁.id).filter (fun x => !(ectx.outerPipeOut A₂.id).contains x)).map
      (fun (ℓ, r, τ) => (BackSlotKey.outerToPipe ℓ r, τ)), m_out₂ p.1 = none := fun p hp => by
    simp only [List.mem_map, List.mem_filter, Bool.not_eq_true'] at hp
    rcases hp with ⟨⟨ℓ, r, τ⟩, ⟨hm_in, hnot_c⟩, rfl⟩
    have hp_in : (BackSlotKey.outerToPipe ℓ r, τ) ∈ ectx.inWiresOf A₁.id :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_, hm_in, rfl⟩)
    refine dagCompose_nonEdge_key_disj_outWires hdom₂ (fun _ _ _ h => by cases h)
      (dagCompose_wire_key_not_mem_absOut (Or.inr ⟨_, _, rfl⟩) A₂)
      (fun hmem => by
        obtain ⟨p₂, hp₂, heq⟩ := List.mem_map.mp hmem
        have hτ : τ = p₂.2 := hwf_c.wireTyAgree A₁ hA₁_mem A₂ hA₂_mem _ hp_in p₂ hp₂ heq.symm
        simp only [EdgeResCtx.outWiresOf, List.mem_append, List.mem_map] at hp₂
        rcases hp₂ with ⟨⟨_, _, _⟩, _, rfl⟩ | ⟨⟨_, _, _⟩, hm_out, rfl⟩
        · cases heq
        · dsimp only [BackSlotKey.outerToPipe.injEq] at heq hτ
          rcases heq with ⟨rfl, rfl⟩; subst hτ; simp [hm_out] at hnot_c)
      (fun hret => (hwf_c.2.2.2.1 A₂ hA₂_mem _ hret).2.1 A₁ hA₁_mem _ hp_in rfl)
  have hii1_merge : WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.innerOut A₂.id).filter predInnerIn1).map (fun (ℓ, r, τ) => (.loanInner ℓ r, τ))) m_out₂ ∗
      WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.innerIn A₁.id).filter (fun x => !(ectx.innerOut A₂.id).contains x)).map
          (fun (ℓ, r, τ) => (.loanInner ℓ r, τ))) m_in ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U
        ((ectx.innerIn A₁.id).map (fun (ℓ, r, τ) => (.loanInner ℓ r, τ))) m_in₁ := by
    iintro ⟨Hleft, Hright⟩
    ihave Hleft' := WireSlotBag_union_left (m₁ := m_out₂) (m₂ := m_in.remapMergedIn A₁.id A₂.id newId true) $$ Hleft
    have hright_pf := (hrm_nonEdge _ true m_in (fun p hp _ _ _ h => by
      simp only [List.mem_map] at hp; rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩; cases h)).trans
      (WireSlotBag_union_right hrm_i1_disj)
    ihave Hright' := hright_pf $$ Hright
    have hp_swap : ((ectx.innerOut A₂.id).filter predInnerIn1).Perm
        ((ectx.innerIn A₁.id).filter (fun x => (ectx.innerOut A₂.id).contains x)) :=
      dagCompose_perm_of_nodup_iff (h_out2_wire_nd.1.filter _) (h_in1_wire_nd.1.filter _) fun x => by
        simp only [List.mem_filter, predInnerIn1, List.contains_iff_mem, _root_.and_comm]
    have hleft_sw := (BigSepL.bigSepL_perm (PROP := IProp GF)
      (Φ := fun (p : BackSlotKey × SymTy) => SlotResEntry env ctx bridge L γt slotRes U p.1 p.2
        (m_out₂.union (m_in.remapMergedIn A₁.id A₂.id newId true)))
      (hp_swap.map (fun (ℓ, r, τ) => (BackSlotKey.loanInner ℓ r, τ)))).1
    irevert Hleft'; unfold WireSlotBag; iintro Hleft'
    ihave Hleft'' := hleft_sw $$ Hleft'
    have hmerge : ([∗list] p ∈ ((ectx.innerIn A₁.id).filter (fun x => (ectx.innerOut A₂.id).contains x)).map
            (fun (ℓ, r, τ) => (BackSlotKey.loanInner ℓ r, τ)),
          SlotResEntry env ctx bridge L γt slotRes U p.1 p.2 m_in₁) ∗
        ([∗list] p ∈ ((ectx.innerIn A₁.id).filter (fun x => !(ectx.innerOut A₂.id).contains x)).map
            (fun (ℓ, r, τ) => (BackSlotKey.loanInner ℓ r, τ)),
          SlotResEntry env ctx bridge L γt slotRes U p.1 p.2 m_in₁) ⊢@{IProp GF}
        ([∗list] p ∈ (ectx.innerIn A₁.id).map (fun (ℓ, r, τ) => (BackSlotKey.loanInner ℓ r, τ)),
          SlotResEntry env ctx bridge L γt slotRes U p.1 p.2 m_in₁) := by
      rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map, BigSepL.bigSepL_map]
      exact dagCompose_bigSepL_merge_pred (fun x => (ectx.innerOut A₂.id).contains x) _ _
    iapply hmerge
    iframe Hleft'' Hright'
  ihave Hw_i1' := hii1_merge $$ [Hw_io2_cons Hw_i1_surv]; · iframe Hw_io2_cons Hw_i1_surv
  have hpi1_merge : WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.outerPipeOut A₂.id).filter predPipeIn1).map (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_out₂ ∗
      WireSlotBag env ctx bridge L γt slotRes U
        (((ectx.outerPipeIn A₁.id).filter (fun x => !(ectx.outerPipeOut A₂.id).contains x)).map
          (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_in ⊢@{IProp GF}
      WireSlotBag env ctx bridge L γt slotRes U
        ((ectx.outerPipeIn A₁.id).map (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_in₁ := by
    iintro ⟨Hleft, Hright⟩
    ihave Hleft' := WireSlotBag_union_left (m₁ := m_out₂) (m₂ := m_in.remapMergedIn A₁.id A₂.id newId true) $$ Hleft
    have hright_pf := (hrm_nonEdge _ true m_in (fun p hp _ _ _ h => by
      simp only [List.mem_map] at hp; rcases hp with ⟨⟨_, _, _⟩, _, rfl⟩; cases h)).trans
      (WireSlotBag_union_right hrm_p1_disj)
    ihave Hright' := hright_pf $$ Hright
    have hp_swap : ((ectx.outerPipeOut A₂.id).filter predPipeIn1).Perm
        ((ectx.outerPipeIn A₁.id).filter (fun x => (ectx.outerPipeOut A₂.id).contains x)) :=
      dagCompose_perm_of_nodup_iff (h_out2_wire_nd.2.filter _) (h_in1_wire_nd.2.filter _) fun x => by
        simp only [List.mem_filter, predPipeIn1, List.contains_iff_mem, _root_.and_comm]
    have hleft_sw := (BigSepL.bigSepL_perm (PROP := IProp GF)
      (Φ := fun (p : BackSlotKey × SymTy) => SlotResEntry env ctx bridge L γt slotRes U p.1 p.2
        (m_out₂.union (m_in.remapMergedIn A₁.id A₂.id newId true)))
      (hp_swap.map (fun (ℓ, r, τ) => (BackSlotKey.outerToPipe ℓ r, τ)))).1
    irevert Hleft'; unfold WireSlotBag; iintro Hleft'
    ihave Hleft'' := hleft_sw $$ Hleft'
    have hmerge : ([∗list] p ∈ ((ectx.outerPipeIn A₁.id).filter (fun x => (ectx.outerPipeOut A₂.id).contains x)).map
            (fun (ℓ, r, τ) => (BackSlotKey.outerToPipe ℓ r, τ)),
          SlotResEntry env ctx bridge L γt slotRes U p.1 p.2 m_in₁) ∗
        ([∗list] p ∈ ((ectx.outerPipeIn A₁.id).filter (fun x => !(ectx.outerPipeOut A₂.id).contains x)).map
            (fun (ℓ, r, τ) => (BackSlotKey.outerToPipe ℓ r, τ)),
          SlotResEntry env ctx bridge L γt slotRes U p.1 p.2 m_in₁) ⊢@{IProp GF}
        ([∗list] p ∈ (ectx.outerPipeIn A₁.id).map (fun (ℓ, r, τ) => (BackSlotKey.outerToPipe ℓ r, τ)),
          SlotResEntry env ctx bridge L γt slotRes U p.1 p.2 m_in₁) := by
      rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map, BigSepL.bigSepL_map]
      exact dagCompose_bigSepL_merge_pred (fun x => (ectx.outerPipeOut A₂.id).contains x) _ _
    iapply hmerge
    iframe Hleft'' Hright'
  ihave Hw_p1' := hpi1_merge $$ [Hw_po2_cons Hw_p1_surv]; · iframe Hw_po2_cons Hw_p1_surv
  ihave Hwin₁_raw := (WireSlotBag_append env ctx bridge L γt slotRes _ _ _).2 $$ [Hw_i1' Hw_p1']
  · iframe Hw_i1' Hw_p1'
  have hwin₁_fold : WireSlotBag env ctx bridge L γt slotRes U
      ((ectx.innerIn A₁.id).map (fun (ℓ, r, τ) => (.loanInner ℓ r, τ)) ++
       (ectx.outerPipeIn A₁.id).map (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ))) m_in₁ =
      WireSlotBag env ctx bridge L γt slotRes U (ectx.inWiresOf A₁.id) m_in₁ := rfl
  irevert Hwin₁_raw; rw [hwin₁_fold]; iintro Hwin₁
  -- Assemble `Hpar₁ : [∗list] pid ∈ A₁.parents, ectx.edgeRes pid A₁.id m_in₁` and `HexIn₁`
  have hcons₂_split : ([∗list] cid ∈ ectx.consumers A₂.id, ectx.edgeRes A₂.id cid m_out₂) ⊢@{IProp GF}
      (if A₂.id ∈ A₁.parents then ectx.edgeRes A₂.id A₁.id m_out₂ else iprop(emp)) ∗
      ([∗list] cid ∈ (ectx.consumers A₂.id).filter (· != A₁.id), ectx.edgeRes A₂.id cid m_out₂) := by
    by_cases hpar21 : A₂.id ∈ A₁.parents
    · simp only [hpar21, ↓reduceIte]
      have hmem_c : A₁.id ∈ ectx.consumers A₂.id := ((hwf_c.2.2.1 A₂ hA₂_mem).2 A₁.id).mpr ⟨A₁, hA₁_mem, rfl, hpar21⟩
      have hnd_c := (hwf_c.2.2.1 A₂ hA₂_mem).1
      have hp_c : (ectx.consumers A₂.id).Perm (A₁.id :: (ectx.consumers A₂.id).filter (· != A₁.id)) :=
        dagCompose_perm_of_nodup_iff hnd_c
          (List.nodup_cons.mpr ⟨fun h => by have := (List.mem_filter.mp h).2; simp at this, hnd_c.filter _⟩)
          fun x => by
            simp only [List.mem_cons, List.mem_filter, bne_iff_ne]
            constructor
            · intro hx
              by_cases h : x = A₁.id
              · exact Or.inl h
              · exact Or.inr ⟨hx, h⟩
            · rintro (rfl | ⟨hx, _⟩)
              · exact hmem_c
              · exact hx
      refine (BigSepL.bigSepL_perm (PROP := IProp GF) hp_c).1.trans (BigSepL.bigSepL_cons (PROP := IProp GF)).1
    · simp only [hpar21, ↓reduceIte]
      have hnot_c : ∀ cid ∈ ectx.consumers A₂.id, (cid != A₁.id) = true := fun cid hc => by
        obtain ⟨C, hC, rfl, hcpar⟩ := ((hwf_c.2.2.1 A₂ hA₂_mem).2 cid).mp hc
        exact bne_iff_ne.mpr fun heq => hpar21 ((hwf_c.abs_unique hC hA₁_mem heq) ▸ hcpar)
      rw [List.filter_eq_self.mpr hnot_c]
      iintro H
      isplitl []
      · itrivial
      · iexact H
  icases hcons₂_split $$ Hcons₂ with ⟨Hedge_21, Hcons₂_surv⟩
  have hpar₁_ext : ∀ pid ∈ B₁.parents,
      ectx.edgeRes pid A₁.id (m_in.remapMergedIn A₁.id A₂.id newId true) ⊢@{IProp GF}
        ectx.edgeRes pid A₁.id m_in₁ := fun pid hp => by
    refine hwf_c.2.1 pid A₁.id _ _ fun k v hv => ?_
    have hp_ne2 : pid ≠ A₂.id := fun h => hno21 (h ▸ hp)
    rw [← hv]; exact SlotValMap.union_eq_right (OutputKeyDom_edge_none_of_ne hdom₂ hp_ne2)
  ihave Hpar₁_surv := (dagCompose_bigSepL_congr hpar₁_ext) $$ Hpar₁_raw
  have hm_ext : SlotMapExtends m_out₂ m_in₁ := fun k v hv => by simp [m_in₁, SlotValMap.union, hv]
  have hpar₁_pf : ([∗list] pid ∈ B₁.parents, ectx.edgeRes pid A₁.id m_in₁) ∗
      (if A₂.id ∈ A₁.parents then ectx.edgeRes A₂.id A₁.id m_out₂ else iprop(emp)) ⊢@{IProp GF}
      ([∗list] pid ∈ A₁.parents, ectx.edgeRes pid A₁.id m_in₁) := by
    iintro ⟨Hps, He⟩
    rcases hB₁_par with hb | hb
    · rw [← hb]; iexact Hps
    · have hp_nd1 := hpar_nd A₁ hA₁_mem
      by_cases h21 : A₂.id ∈ A₁.parents
      · irevert He; simp only [h21, ↓reduceIte]; iintro He
        have hp_a1 : A₁.parents.Perm (A₂.id :: A₁.parents.filter (· != A₂.id)) :=
          dagCompose_perm_of_nodup_iff hp_nd1
            (List.nodup_cons.mpr ⟨fun h => by have := (List.mem_filter.mp h).2; simp at this, hp_nd1.filter _⟩)
            fun x => by
              simp only [List.mem_cons, List.mem_filter, bne_iff_ne]
              exact ⟨fun hx => if h : x = A₂.id then Or.inl h else Or.inr ⟨hx, h⟩,
                fun h => by rcases h with rfl | ⟨hx, _⟩; exact h21; exact hx⟩
        iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hp_a1).2
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [He]
        · iapply (hwf_c.2.1 A₂.id A₁.id m_out₂ m_in₁ fun k v hv => hm_ext _ _ hv); iexact He
        · irevert Hps; rw [← hb]; iintro Hps; iexact Hps
      · have hfilt : A₁.parents.filter (· != A₂.id) = A₁.parents :=
          List.filter_eq_self.mpr fun p hp => bne_iff_ne.mpr fun heq => h21 (heq ▸ hp)
        irevert Hps; rw [hb, hfilt]; iintro Hps; iexact Hps
  ihave Hpar₁ := hpar₁_pf $$ [Hpar₁_surv Hedge_21]; · iframe Hpar₁_surv Hedge_21
  -- Split `HexOut₂` into `A₂ → A₁` internal handoffs and surviving `A₂ → cid` handoffs
  have hexOut₂_sp : ([∗list] p ∈ edgesExtraOut edges A₂.id, p.2 m_out₂) ⊢@{IProp GF}
      ([∗list] p ∈ (edgesExtraOut edges A₂.id).filter (fun q => q.1 == A₁.id), p.2 m_out₂) ∗
      ([∗list] p ∈ (edgesExtraOut edges A₂.id).filter (fun q => q.1 != A₁.id), p.2 m_out₂) := by
    have h := dagCompose_bigSepL_split_pred (fun q : AbsId × (SlotValMap ctx → IProp GF) => q.1 == A₁.id)
      (fun p => p.2 m_out₂) (edgesExtraOut edges A₂.id)
    simpa [bne] using h
  icases hexOut₂_sp $$ HexOut₂ with ⟨HexOut₂_int, HexOut₂_surv⟩
  have hexIn₁_ext : ([∗list] p ∈ (edgesExtraIn edges A₁.id).filter (fun q => q.1 != A₂.id),
        p.2 (m_in.remapMergedIn A₁.id A₂.id newId true)) ⊢@{IProp GF}
      ([∗list] p ∈ (edgesExtraIn edges A₁.id).filter (fun q => q.1 != A₂.id), p.2 m_in₁) := by
    refine dagCompose_bigSepL_congr fun q hq => ?_
    simp only [List.mem_filter, bne_iff_ne, edgesExtraIn, List.mem_map, beq_iff_eq] at hq
    rcases hq with ⟨⟨e, ⟨he, hce⟩, rfl⟩, hne2⟩
    refine (hwf_e e he).1 _ _ fun k v hv => ?_
    rw [← hv]; exact SlotValMap.union_eq_right (OutputKeyDom_edge_none_of_ne hdom₂ hne2)
  ihave HexIn₁_surv := hexIn₁_ext $$ HexIn₁_raw
  have hhe_21 : ([∗list] p ∈ (edgesExtraOut edges A₂.id).filter (fun q => q.1 == A₁.id), p.2 m_out₂) ⊢@{IProp GF}
      ([∗list] p ∈ (edgesExtraIn edges A₁.id).filter (fun q => q.1 == A₂.id), p.2 m_in₁) :=
    dagCompose_hhe_internal hwf_e m_out₂ m_in₁ hm_ext edges fun _ h => h
  have hexIn₁_pf : ([∗list] p ∈ (edgesExtraOut edges A₂.id).filter (fun q => q.1 == A₁.id), p.2 m_out₂) ∗
      ([∗list] p ∈ (edgesExtraIn edges A₁.id).filter (fun q => q.1 != A₂.id), p.2 m_in₁) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraIn edges A₁.id, p.2 m_in₁) := by
    iintro ⟨Hint, Hsurv⟩
    ihave HexIn₁_int := hhe_21 $$ Hint
    iapply (dagCompose_bigSepL_merge_pred (fun q : AbsId × (SlotValMap ctx → IProp GF) => q.1 == A₂.id)
      (fun p => p.2 m_in₁) (edgesExtraIn edges A₁.id))
    isplitl [HexIn₁_int]
    · iexact HexIn₁_int
    · irevert Hsurv; simp only [bne]; iintro Hsurv; iexact Hsurv
  ihave HexIn₁ := hexIn₁_pf $$ [HexOut₂_int HexIn₁_surv]; · iframe HexOut₂_int HexIn₁_surv
  -- Step 7: Execute `back₁` (`Hw₁`)!
  irevert Hwp₁
  dsimp only
  rw [_root_.Aeneas.ITree.wpWith_bind_eq]
  iintro Hwp₁
  imod Hw₁ $$ %m_in₁ %TermPost
      %(fun m_out₁ => Aeneas.ITree.wpWith (MSpecs γt) ⊤ TermPost
        (Pure.pure (SlotValMap.mergeEdgeOut A₁.id A₂.id newId m_out₁ m_out₂ (keepMergedNonEdge A_merged))) Ψ)
      Hh₁' Hpool' Hin₁ Hwin₁ Hpar₁ HexIn₁ Hwp₁ with
    ⟨%m_out₁, %hdom₁, Hpool'', Hout₁_raw, Hwout₁, Hcons₁, HexOut₁, Hwp_m⟩
  irevert Hwp_m; dsimp only; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp_m
  imod Hwp_m with Hψ
  -- Step 8: Package outputs on `m_out := SlotValMap.mergeEdgeOut A₁.id A₂.id newId m_out₁ m_out₂ (keepMergedNonEdge A_merged)`!
  let m_out := SlotValMap.mergeEdgeOut A₁.id A₂.id newId m_out₁ m_out₂ (keepMergedNonEdge A_merged)
  imodintro; iexists m_out
  isplitr
  · ipureintro
    exact dagCompose_outputKeyDom_merged hcoh hA₁_mem hA₂_mem hB₁_id hB₁_ent hmerge
      hnoUncancMut hnoDupMut hbor_proj_eq hret_absKey_not_mem hdom₁ hdom₂
  iframe Hpool'' Hψ
  ihave Hout₁_bag := (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes
    m_out₁ A₁.entries fs₁ hl₁).1 $$ Hout₁_raw
  unfold absOutKeys at h_out1
  irevert Hout₁_bag; rw [← hB₁_ent]; iintro Hout₁_bag
  ihave Hsurv₁_bag := h_out1 m_out₁ $$ Hout₁_bag
  have hsurv2_disj1 : ∀ p ∈ surv₂.flatMap absOutKeysOfEntry, m_out₁ p.1 = none := fun p hp => by
    have hm2 : p.1 ∈ (absOutKeys A₂).map Prod.fst := List.mem_map.mpr ⟨p, h2out p hp, rfl⟩
    have hm_m : p.1 ∈ (absOutKeys A_merged).map Prod.fst := by
      refine List.mem_map.mpr ⟨p, ?_, rfl⟩
      unfold absOutKeys; rw [hm_eq, List.flatMap_append]
      exact List.mem_append_right _ hp
    have hnot1 := hdisj_out1_out2 p.1 hm2 hm_m
    have hlp := dagCompose_absOut_isLoanOrProj hp
    exact dagCompose_nonEdge_key_disj_outWires hdom₁ (fun _ _ _ => dagCompose_absOut_nonEdge surv₂ p _ _ _ hp) hnot1
      (dagCompose_absKey_not_mem_outWires ectx A₁.id hlp)
      (hret_absKey_not_mem A₁ hA₁_mem p.1 hlp)
  have hkeep_surv : ∀ p ∈ A_merged.entries.flatMap absOutKeysOfEntry, keepMergedNonEdge A_merged p.1 = true :=
    fun p hp => by
      obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
      cases e with
      | borrowMut ℓ v =>
        simp only [absOutKeysOfEntry, List.mem_map, Option.mem_toList] at hpe
        rcases hpe with ⟨_, _, h⟩; rw [← h]
        exact List.any_eq_true.mpr ⟨.borrowMut ℓ v, he, beq_self_eq_true ℓ⟩
      | projBorrows σ τ rs =>
        simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
        rcases hpe with ⟨r, hr, _, _, h⟩; rw [← h]
        exact List.any_eq_true.mpr ⟨.projBorrows σ τ rs, he, by simp [hr]⟩
      | symProj σ τ rs isLoan =>
        cases isLoan
        · simp only [absOutKeysOfEntry, List.mem_filterMap, Option.map_eq_some_iff] at hpe
          rcases hpe with ⟨r, hr, _, _, h⟩; rw [← h]
          exact List.any_eq_true.mpr ⟨.symProj σ τ rs false, he, by simp [hr]⟩
        · simp [absOutKeysOfEntry] at hpe
      | _ => simp [absOutKeysOfEntry] at hpe
  isplitl [Hsurv₁_bag Hsurv₂_bag]
  · have hfm : fs_m = fs_m₁ ++ fs_m₂ := (List.take_append_drop surv₁.length fs_m).symm
    try rw [hm_eq]
    rw [hfm]
    iapply (InterpAbsOutEntries_append env ctx bridge L Γ Γ_symB S γt slotRes m_out surv₁ surv₂ fs_m₁ fs_m₂ hlen_m1).mpr
    isplitl [Hsurv₁_bag]
    · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out surv₁ fs_m₁ hlen_m1).2
      iapply (WireSlotBag_congr_map (m₁ := m_out₁.union m_out₂) (m₂ := m_out) fun p hp => by
        have hk : keepMergedNonEdge A_merged p.1 = true := hkeep_surv p (by
          rw [hm_eq, List.flatMap_append]; exact List.mem_append_left _ hp)
        dsimp only [m_out]
        symm; rw [SlotValMap.mergeEdgeOut_nonEdge A₁.id A₂.id newId m_out₁ m_out₂ p.1
          (dagCompose_absOut_nonEdge surv₁ p · · · hp) (keepMergedNonEdge A_merged), hk]; rfl).1
      iapply WireSlotBag_union_left; iexact Hsurv₁_bag
    · iapply (InterpAbsOutEntries_equiv_wireSlotBag env ctx bridge L Γ Γ_symB S γt slotRes m_out surv₂ fs_m₂ hlen_m2).2
      iapply (WireSlotBag_congr_map (m₁ := m_out₁.union m_out₂) (m₂ := m_out) fun p hp => by
        have hk : keepMergedNonEdge A_merged p.1 = true := hkeep_surv p (by
          rw [hm_eq, List.flatMap_append]; exact List.mem_append_right _ hp)
        dsimp only [m_out]
        symm; rw [SlotValMap.mergeEdgeOut_nonEdge A₁.id A₂.id newId m_out₁ m_out₂ p.1
          (dagCompose_absOut_nonEdge surv₂ p · · · hp) (keepMergedNonEdge A_merged), hk]; rfl).1
      iapply (WireSlotBag_union_right hsurv2_disj1); iexact Hsurv₂_bag
  -- 8b: `WireSlotBag ... (ectx'.outWiresOf newId) m_out`
  have hwout₁_eq : ectx.outWiresOf A₁.id =
      (ectx.innerOut A₁.id).map (fun (ℓ, r, τ) => (.loanInner ℓ r, τ)) ++
      (ectx.outerPipeOut A₁.id).map (fun (ℓ, r, τ) => (.outerToPipe ℓ r, τ)) := rfl
  irevert Hwout₁; rw [hwout₁_eq]; iintro Hwout₁
  icases (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_out₁).1 $$ Hwout₁ with ⟨Hw_io1, Hw_po1⟩
  have hwout_new : ectx'.outWiresOf newId =
      ((ectx.innerOut A₁.id).map (fun (ℓ, r, τ) => (BackSlotKey.loanInner ℓ r, τ)) ++
       ((ectx.innerOut A₂.id).filter (fun x => !(ectx.innerIn A₁.id).contains x)).map
         (fun (ℓ, r, τ) => (BackSlotKey.loanInner ℓ r, τ))) ++
      ((ectx.outerPipeOut A₁.id).map (fun (ℓ, r, τ) => (BackSlotKey.outerToPipe ℓ r, τ)) ++
       ((ectx.outerPipeOut A₂.id).filter (fun x => !(ectx.outerPipeIn A₁.id).contains x)).map
         (fun (ℓ, r, τ) => (BackSlotKey.outerToPipe ℓ r, τ))) := by
    dsimp only [ectx', dagCompose_ectx, EdgeResCtx.outWiresOf, newId]
    simp only [hB₁_id, beq_self_eq_true, ↓reduceIte, List.map_append]
  have hdisj_io2 : ∀ p ∈ ((ectx.innerOut A₂.id).filter (fun x => !(ectx.innerIn A₁.id).contains x)).map
      (fun (ℓ, r, τ) => (BackSlotKey.loanInner ℓ r, τ)), m_out₁ p.1 = none := fun p hp => by
    simp only [List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨⟨ℓ, r, τ⟩, ⟨hmem, _⟩, rfl⟩
    have hp_out2 : (BackSlotKey.loanInner ℓ r, τ) ∈ ectx.outWiresOf A₂.id :=
      List.mem_append_left _ (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    refine dagCompose_nonEdge_key_disj_outWires hdom₁ (fun _ _ _ h => by cases h)
      (dagCompose_wire_key_not_mem_absOut (Or.inl ⟨_, _, rfl⟩) A₁)
      (fun h1 => hout_12_disj _ h1 _ (List.mem_map.mpr ⟨_, hp_out2, rfl⟩) rfl)
      (fun hret => (hwf_c.2.2.2.1 A₁ hA₁_mem _ hret).2.2 A₂ hA₂_mem _ hp_out2 rfl)
  have hdisj_po2 : ∀ p ∈ ((ectx.outerPipeOut A₂.id).filter (fun x => !(ectx.outerPipeIn A₁.id).contains x)).map
      (fun (ℓ, r, τ) => (BackSlotKey.outerToPipe ℓ r, τ)), m_out₁ p.1 = none := fun p hp => by
    simp only [List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨⟨ℓ, r, τ⟩, ⟨hm_out, _⟩, rfl⟩
    have hp_out2 : (BackSlotKey.outerToPipe ℓ r, τ) ∈ ectx.outWiresOf A₂.id :=
      List.mem_append_right _ (List.mem_map.mpr ⟨_, hm_out, rfl⟩)
    refine dagCompose_nonEdge_key_disj_outWires hdom₁ (fun _ _ _ h => by cases h)
      (dagCompose_wire_key_not_mem_absOut (Or.inr ⟨_, _, rfl⟩) A₁)
      (fun h1 => hout_12_disj _ h1 _ (List.mem_map.mpr ⟨_, hp_out2, rfl⟩) rfl)
      (fun hret => (hwf_c.2.2.2.1 A₁ hA₁_mem _ hret).2.2 A₂ hA₂_mem _ hp_out2 rfl)
  have hwire_nonEdge : ∀ (ks : List (BackSlotKey × SymTy)),
      (∀ p ∈ ks, ∀ pa ca ia, p.1 ≠ .edge pa ca ia) →
      (∀ p ∈ ks, keepMergedNonEdge A_merged p.1 = true) →
      (WireSlotBag env ctx bridge L γt slotRes U ks m_out₁ ⊢@{IProp GF} WireSlotBag env ctx bridge L γt slotRes U ks m_out) ∧
      (∀ (hdisj : ∀ p ∈ ks, m_out₁ p.1 = none),
        WireSlotBag env ctx bridge L γt slotRes U ks m_out₂ ⊢@{IProp GF} WireSlotBag env ctx bridge L γt slotRes U ks m_out) := fun ks hk hkeep =>
    ⟨(WireSlotBag_union_left (m₁ := m_out₁) (m₂ := m_out₂)).trans
      (WireSlotBag_congr_map fun p hp => by
        dsimp only [m_out]
        symm; rw [SlotValMap.mergeEdgeOut_nonEdge A₁.id A₂.id newId m_out₁ m_out₂ p.1 (hk p hp) (keepMergedNonEdge A_merged), hkeep p hp]; rfl).1,
     fun hdisj => (WireSlotBag_union_right hdisj).trans
      (WireSlotBag_congr_map fun p hp => by
        dsimp only [m_out]
        symm; rw [SlotValMap.mergeEdgeOut_nonEdge A₁.id A₂.id newId m_out₁ m_out₂ p.1 (hk p hp) (keepMergedNonEdge A_merged), hkeep p hp]; rfl).1⟩
  have hmk_nonEdge : ∀ (f : (LLBC.Loan × RegionVar × SymTy) → BackSlotKey × SymTy)
      (hf : ∀ x pa ca ia, (f x).1 ≠ .edge pa ca ia) (xs : List (LLBC.Loan × RegionVar × SymTy))
      p, p ∈ xs.map f → ∀ pa ca ia, p.1 ≠ .edge pa ca ia := fun f hf xs p hp => by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp; exact hf x
  have hmk_keep_li : ∀ (xs : List (LLBC.Loan × RegionVar × SymTy)) p,
      p ∈ xs.map (fun (ℓ, r, τ) => (BackSlotKey.loanInner ℓ r, τ)) → keepMergedNonEdge A_merged p.1 = true := by
    intro xs p hp; obtain ⟨⟨_, _, _⟩, _, rfl⟩ := List.mem_map.mp hp; rfl
  have hmk_keep_op : ∀ (xs : List (LLBC.Loan × RegionVar × SymTy)) p,
      p ∈ xs.map (fun (ℓ, r, τ) => (BackSlotKey.outerToPipe ℓ r, τ)) → keepMergedNonEdge A_merged p.1 = true := by
    intro xs p hp; obtain ⟨⟨_, _, _⟩, _, rfl⟩ := List.mem_map.mp hp; rfl
  isplitl [Hw_io1 Hw_io2_surv Hw_po1 Hw_po2_surv]
  · rw [hwout_new]
    iapply (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_out).mpr
    isplitl [Hw_io1 Hw_io2_surv]
    · iapply (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_out).mpr
      isplitl [Hw_io1]
      · iapply (hwire_nonEdge _ (hmk_nonEdge _ (fun ⟨_, _, _⟩ _ _ _ h => by cases h) _) (hmk_keep_li _)).1; iexact Hw_io1
      · iapply (hwire_nonEdge _ (hmk_nonEdge _ (fun ⟨_, _, _⟩ _ _ _ h => by cases h) _) (hmk_keep_li _)).2 hdisj_io2
        irevert Hw_io2_surv; simp only [predInnerIn1]; iintro H; iexact H
    · iapply (WireSlotBag_append env ctx bridge L γt slotRes _ _ m_out).mpr
      isplitl [Hw_po1]
      · iapply (hwire_nonEdge _ (hmk_nonEdge _ (fun ⟨_, _, _⟩ _ _ _ h => by cases h) _) (hmk_keep_op _)).1; iexact Hw_po1
      · iapply (hwire_nonEdge _ (hmk_nonEdge _ (fun ⟨_, _, _⟩ _ _ _ h => by cases h) _) (hmk_keep_op _)).2 hdisj_po2
        irevert Hw_po2_surv; simp only [predPipeIn1]; iintro H; iexact H
  -- 8c: `ectx'.consumers newId`
  have hcons₁_surv : ([∗list] cid ∈ ectx.consumers A₁.id, ectx.edgeRes A₁.id cid m_out₁) ⊢@{IProp GF}
      ([∗list] cid ∈ (ectx.consumers A₁.id).filter (· != A₂.id), ectx.edgeRes A₁.id cid m_out₁) := by
    refine (dagCompose_bigSepL_split_pred (· != A₂.id) _ _).trans ?_
    iintro ⟨H1, _⟩; iexact H1
  ihave Hcons₁' := hcons₁_surv $$ Hcons₁
  isplitl [Hcons₁' Hcons₂_surv]
  · iapply (dagCompose_consumers_merged hwf_c hA₁_mem hA₂_mem hne hfresh hB₁_id hno_self)
    iframe Hcons₁' Hcons₂_surv
  -- 8d: `edgesExtraOut edges' newId`
  have hexOut₁_surv : ([∗list] p ∈ edgesExtraOut edges A₁.id, p.2 m_out₁) ⊢@{IProp GF}
      ([∗list] p ∈ (edgesExtraOut edges A₁.id).filter (fun q => q.1 != A₂.id), p.2 m_out₁) := by
    refine (dagCompose_bigSepL_split_pred (·.1 != A₂.id) _ _).trans ?_
    iintro ⟨H1, _⟩; iexact H1
  ihave HexOut₁' := hexOut₁_surv $$ HexOut₁
  iapply (dagCompose_edgesExtraOut_newId_wf A₁.id A₂.id newId hne m_out₁ m_out₂ (keepMergedNonEdge A_merged)
    hno_self hfresh edges hwf_e)
  iframe HexOut₁' HexOut₂_surv

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagCompose_perm_split_two {α : Type} [DecidableEq α]
    (xs : List α) (a b : α) (hne : a ≠ b) (hnd : xs.Nodup) :
    xs.Perm ((if a ∈ xs then [a] else []) ++ (if b ∈ xs then [b] else []) ++
      xs.filter (fun x => x != a && x != b)) := by
  refine dagCompose_perm_of_nodup_iff hnd ?_ fun x => ?_
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨by split <;> simp, by split <;> simp,
      fun u hu v hv => by
        by_cases ha : a ∈ xs <;> by_cases hb : b ∈ xs <;> simp [ha, hb] at hu hv
        intro heq; subst heq; simp_all⟩,
      hnd.filter _, fun u hu v hv => by
        have hf := (List.mem_filter.mp hv).2
        simp only [Bool.and_eq_true, bne_iff_ne] at hf
        by_cases ha : a ∈ xs <;> by_cases hb : b ∈ xs <;> simp [ha, hb] at hu <;>
          intro huv <;> subst huv <;> rcases hu with rfl | rfl <;> first | exact hf.1 rfl | exact hf.2 rfl⟩
  · simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
    constructor
    · intro hx
      by_cases hxa : x = a
      · subst hxa; simp [hx]
      · by_cases hxb : x = b
        · subst hxb; simp [hx]
        · exact Or.inr ⟨hx, hxa, hxb⟩
    · intro hx
      rcases hx with ((h1 | h2) | ⟨hx, _⟩)
      · by_cases ha : a ∈ xs <;> simp [ha] at h1; subst h1; exact ha
      · by_cases hb : b ∈ xs <;> simp [hb] at h2; subst h2; exact hb
      · exact hx

omit [LLBCBaseGS GF] in
private theorem dagCompose_rem_cons_perm {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {Ω : SymState} {ectx : EdgeResCtx ctx GF} {A₁ A₂ B₁ B : RegionAbs} {newId : AbsId}
    (hwf_c : EdgeResCtxWF Ω ectx) (hA₁_mem : A₁ ∈ Ω.abs) (hA₂_mem : A₂ ∈ Ω.abs)
    (hB_orig : B ∈ Ω.abs) (hB1 : B.id ≠ A₁.id) (hB2 : B.id ≠ A₂.id)
    (hBn : B.id ≠ newId) (hB₁_id : B₁.id = A₁.id)
    (hnot : B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents) :
    (ectx.consumers B.id).Perm ((dagCompose_ectx ectx B₁ A₂ newId).consumers B.id) := by
  have hcons_B_nd : (ectx.consumers B.id).Nodup := (hwf_c.2.2.1 B hB_orig).1
  have hcons_nd : ((dagCompose_ectx ectx B₁ A₂ newId).consumers B.id).Nodup := by
    dsimp only [dagCompose_ectx]
    simp only [beq_false_of_ne hBn, beq_false_of_ne (hB₁_id ▸ hB1), beq_false_of_ne hB2,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact cntNoDup_eraseDups _ _ (Nat.le_refl _)
  refine dagCompose_perm_of_nodup_iff hcons_B_nd hcons_nd fun cid => ?_
  dsimp only [dagCompose_ectx]
  simp only [beq_false_of_ne hBn, beq_false_of_ne (hB₁_id ▸ hB1), beq_false_of_ne hB2,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.mem_eraseDups, List.mem_map]
  have hc_ne : ∀ c₀ ∈ ectx.consumers B.id, c₀ ≠ A₁.id ∧ c₀ ≠ A₂.id := fun c₀ hc₀ => by
    obtain ⟨C, hC, rfl, hcpar⟩ := ((hwf_c.2.2.1 B hB_orig).2 c₀).mp hc₀
    exact ⟨fun h => hnot.1 ((hwf_c.abs_unique hC hA₁_mem h) ▸ hcpar),
           fun h => hnot.2 ((hwf_c.abs_unique hC hA₂_mem h) ▸ hcpar)⟩
  exact ⟨fun hc => ⟨cid, hc, by have h := hc_ne cid hc; simp [hB₁_id, h.1, h.2]⟩,
    fun ⟨c₀, hc₀, heq⟩ => by have h := hc_ne c₀ hc₀; simp [hB₁_id, h.1, h.2] at heq; exact heq ▸ hc₀⟩

omit [LLBCBaseGS GF] in
private theorem dagCompose_edgesExtraOut_rem_noChild {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} (ectx : EdgeResCtx ctx GF)
    (hwf_c : EdgeResCtxWF Ω ectx) {A₁ A₂ B : RegionAbs} {newId : AbsId}
    (hA₁_mem : A₁ ∈ Ω.abs) (hA₂_mem : A₂ ∈ Ω.abs) (hB1 : B.id ≠ A₁.id) (hB2 : B.id ≠ A₂.id)
    (hBn : B.id ≠ newId) (hnot : B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents) (m : SlotValMap ctx) :
    ∀ es : List (HandoffEdge ctx GF), HandoffEdgesWF Ω es →
      ([∗list] p ∈ edgesExtraOut es B.id, p.2 m) ⊢@{IProp GF}
      ([∗list] p ∈ edgesExtraOut (dagCompose_edges A₁.id A₂.id newId es) B.id, p.2 m)
  | [], _ => by simp [dagCompose_edges, edgesExtraOut]
  | e :: es, hwf_s => by
    have ih := dagCompose_edgesExtraOut_rem_noChild ectx hwf_c hA₁_mem hA₂_mem hB1 hB2 hBn hnot m es
      fun x hx => hwf_s x (.tail _ hx)
    dsimp only [dagCompose_edges, edgesExtraOut] at ih
    obtain ⟨_, _, ⟨C, hC, hCid, hcpar⟩⟩ := hwf_s e (.head _)
    simp only [dagCompose_edges, List.filterMap_cons, edgesExtraOut]
    dsimp only [dagCompose_remapEdge]
    by_cases hdrop : ((e.prodId == A₂.id && e.consId == A₁.id) || (e.prodId == A₁.id && e.consId == A₂.id)) = true
    · have hnp : (e.prodId == B.id) = false := beq_false_of_ne fun h => by
        rcases (by simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hdrop :
          (e.prodId = A₂.id ∧ e.consId = A₁.id) ∨ (e.prodId = A₁.id ∧ e.consId = A₂.id)) with ⟨h2, _⟩ | ⟨h1, _⟩
        · exact hB2 (h.symm.trans h2)
        · exact hB1 (h.symm.trans h1)
      simp only [hdrop, hnp, Bool.false_eq_true, ↓reduceIte, List.filter_cons]; exact ih
    · simp only [hdrop, Bool.false_eq_true, ↓reduceIte]
      by_cases hp12 : ((e.prodId == A₁.id) || (e.prodId == A₂.id)) = true
      · have hnp : (e.prodId == B.id) = false := beq_false_of_ne fun h => by
          rcases Bool.or_eq_true _ _ |>.mp hp12 with hp1 | hp2
          · exact hB1 (h.symm.trans (beq_iff_eq.mp hp1))
          · exact hB2 (h.symm.trans (beq_iff_eq.mp hp2))
        simp only [hp12, hnp, beq_false_of_ne hBn.symm, ↓reduceIte, List.filter_cons]; exact ih
      · simp only [hp12, Bool.false_eq_true, ↓reduceIte]
        by_cases hp : (e.prodId == B.id) = true
        · have hp' : e.prodId = B.id := beq_iff_eq.mp hp
          have hc1 : (e.consId == A₁.id) = false := beq_false_of_ne fun h =>
            hnot.1 ((hwf_c.abs_unique hC hA₁_mem (hCid.trans h)) ▸ (hp' ▸ hcpar))
          have hc2 : (e.consId == A₂.id) = false := beq_false_of_ne fun h =>
            hnot.2 ((hwf_c.abs_unique hC hA₂_mem (hCid.trans h)) ▸ (hp' ▸ hcpar))
          simp only [hc1, hc2, hp, Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.map_cons]
          iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H with ⟨Hhd, Htl⟩
          iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
          isplitl [Hhd]; · iexact Hhd
          · iapply ih; iexact Htl
        · by_cases hc1 : (e.consId == A₁.id) = true
          · simp only [hc1, hp, Bool.false_eq_true, ↓reduceIte, List.filter_cons]; exact ih
          · by_cases hc2 : (e.consId == A₂.id) = true
            · simp only [hc1, hc2, hp, Bool.false_eq_true, ↓reduceIte, List.filter_cons]; exact ih
            · simp only [hc1, hc2, hp, Bool.false_eq_true, ↓reduceIte, List.filter_cons]; exact ih

private theorem dagCompose_rem_entry {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {env : HiTypeEnv T GF Eff pc} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat}
    {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {Ω : SymState} {env_exec env' : SymExecEnv ctx}
    {A₁ A₂ B₁ A_merged B : RegionAbs} {fs : List AbsEntryFrac}
    (hwf_c : EdgeResCtxWF Ω ectx) (hwf_e : HandoffEdgesWF Ω edges)
    (hA₁_mem : A₁ ∈ Ω.abs) (hA₂_mem : A₂ ∈ Ω.abs) (hne : A₁.id ≠ A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hB₁_id : B₁.id = A₁.id)
    (hB₁_par : B₁.parents = A₁.parents ∨ B₁.parents = A₁.parents.filter (· != A₂.id))
    (hB_rem : B ∈ ((Ω.removeAbs A₁.id).removeAbs A₂.id).abs)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : B.parents.Nodup)
    (hdisj_cp : (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hback_child : (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) →
      env'.backs B.id = fun m => env_exec.backs B.id (m.remapChildEdgeIn A₁.id A₂.id A_merged.id B.id))
    (hback_parent : (B.id ∈ A₁.parents ∨ B.id ∈ A₂.parents) →
      env'.backs B.id = fun m => do
        let m_out ← env_exec.backs B.id m
        pure (m_out.remapParentEdgeOut B.id A₁.id A₂.id A_merged.id))
    (hback_other : ¬ (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → ¬ (B.id ∈ A₁.parents ∨ B.id ∈ A₂.parents) →
      env'.backs B.id = env_exec.backs B.id) :
    let ectx' := dagCompose_ectx ectx B₁ A₂ A_merged.id
    let edges' := dagCompose_edges A₁.id A₂.id A_merged.id edges
    let B' := dagCompose_updRemAbs A₁.id A₂.id A_merged.id B
    OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B fs ⊢@{IProp GF}
      OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env' edges' B' fs := by
  intro ectx' edges' B'
  let newId := A_merged.id
  have hB_orig : B ∈ Ω.abs := (List.mem_filter.mp (List.mem_filter.mp hB_rem).1).1
  have hB1 : B.id ≠ A₁.id := bne_iff_ne.mp (List.mem_filter.mp (List.mem_filter.mp hB_rem).1).2
  have hB2 : B.id ≠ A₂.id := bne_iff_ne.mp (List.mem_filter.mp hB_rem).2
  have hBn : B.id ≠ newId := fun h => hfresh ⟨B, hB_rem, h⟩
  have hBn' : (B.id == A_merged.id) = false := beq_false_of_ne hBn
  have hB1' : (B.id == B₁.id) = false := beq_false_of_ne (hB₁_id ▸ hB1)
  have hB2' : (B.id == A₂.id) = false := beq_false_of_ne hB2
  have hwin_eq : ectx'.inWiresOf B'.id = ectx.inWiresOf B.id := by
    rw [dagCompose_updRemAbs_id]
    dsimp only [ectx', dagCompose_ectx, EdgeResCtx.inWiresOf]
    simp only [hBn', hB1', hB2', Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hwout_eq : ectx'.outWiresOf B'.id = ectx.outWiresOf B.id := by
    rw [dagCompose_updRemAbs_id]
    dsimp only [ectx', dagCompose_ectx, EdgeResCtx.outWiresOf]
    simp only [hBn', hB1', hB2', Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hret_eq : ectx'.retiredWires B'.id = ectx.retiredWires B.id := by
    rw [dagCompose_updRemAbs_id]
    dsimp only [ectx', dagCompose_ectx]
    simp only [hBn', hB1', hB2', Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  have hnew_par_eq : newId ∈ B.parents → newId = A₁.id ∨ newId = A₂.id := fun h => by
    obtain ⟨P, hP, hPid⟩ := hpar_wf B hB_orig newId h
    by_cases hp1 : P.id = A₁.id; · exact Or.inl (hPid.symm.trans hp1)
    · by_cases hp2 : P.id = A₂.id; · exact Or.inr (hPid.symm.trans hp2)
      · exfalso; exact hfresh ⟨P, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr hp1⟩,
          bne_iff_ne.mpr hp2⟩, hPid⟩
  have hnew_par_imp : newId ∈ B.parents → A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents := fun h => by
    rcases hnew_par_eq h with heq | heq
    · exact Or.inl (heq ▸ h)
    · exact Or.inr (heq ▸ h)
  have hB_par_iff : ∀ p, p ∈ B'.parents ↔
      (p = newId ∧ (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents)) ∨
      (p ≠ newId ∧ p ≠ A₁.id ∧ p ≠ A₂.id ∧ p ∈ B.parents) := fun p => by
    refine (dagCompose_mem_updRemAbs_parents_iff A₁.id A₂.id newId B p).trans ?_
    exact or_congr (and_congr .rfl ⟨fun h => h.elim Or.inl (fun h2 => h2.elim (Or.inr ·) hnew_par_imp),
      fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))⟩) .rfl
  have hB'_nd : B'.parents.Nodup := cntNoDup_eraseDups _ _ (Nat.le_refl _)
  have hcons_nd : (ectx'.consumers B'.id).Nodup := by
    rw [dagCompose_updRemAbs_id]
    dsimp only [ectx', dagCompose_ectx, newId]
    simp only [hBn', hB1', hB2', Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact cntNoDup_eraseDups _ _ (Nat.le_refl _)
  have hcons_B_nd : (ectx.consumers B.id).Nodup := (hwf_c.2.2.1 B hB_orig).1
  have hB_in_B1_iff : B.id ∈ B₁.parents ↔ B.id ∈ A₁.parents := by
    rcases hB₁_par with hb | hb
    · rw [hb]
    · rw [hb, List.mem_filter]; exact ⟨fun h => h.1, fun h => ⟨h, bne_iff_ne.mpr hB2⟩⟩
  by_cases hch : A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents
  · have hnot_par := hdisj_cp hch
    have hcons_perm := dagCompose_rem_cons_perm hwf_c hA₁_mem hA₂_mem hB_orig hB1 hB2 hBn hB₁_id hnot_par
    have hpar_ent : ∀ m : SlotValMap ctx,
        ([∗list] pid ∈ B'.parents, ectx'.edgeRes pid B'.id m) ⊢@{IProp GF}
        ([∗list] pid ∈ B.parents, ectx.edgeRes pid B.id (m.remapChildEdgeIn A₁.id A₂.id newId B.id)) := fun m => by
      have hp_B' : B'.parents.Perm (newId :: B.parents.filter (fun p => p != A₁.id && p != A₂.id)) :=
        dagCompose_perm_of_nodup_iff hB'_nd
          (List.nodup_cons.mpr ⟨fun h => by
            have := (List.mem_filter.mp h).2; simp only [Bool.and_eq_true, bne_iff_ne] at this
            rcases hnew_par_eq (List.mem_filter.mp h).1 with h1 | h2
            · exact this.1 h1
            · exact this.2 h2,
            hpar_nd.filter _⟩)
          fun x => by
            simp only [hB_par_iff, List.mem_cons, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
            exact ⟨fun h => h.elim (fun ⟨h1, _⟩ => Or.inl h1) (fun ⟨_, h1, h2, hx⟩ => Or.inr ⟨hx, h1, h2⟩),
              fun h => h.elim (fun h1 => Or.inl ⟨h1, hch⟩) (fun ⟨hx, h1, h2⟩ =>
                Or.inr ⟨fun hn => by
                  rcases hnew_par_eq (hn ▸ hx) with ha | hb
                  · exact h1 (hn.trans ha)
                  · exact h2 (hn.trans hb),
                  h1, h2, hx⟩)⟩
      have hp_B := dagCompose_perm_split_two B.parents A₁.id A₂.id hne hpar_nd
      refine (BigSepL.bigSepL_perm (PROP := IProp GF) hp_B').1.trans ?_
      refine (BigSepL.bigSepL_cons (PROP := IProp GF)).1.trans ?_
      iintro ⟨Hnew, Hrest⟩
      iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hp_B).2
      iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
      isplitl [Hnew]
      · irevert Hnew
        rw [dagCompose_updRemAbs_id]
        dsimp only [ectx', dagCompose_ectx, newId]
        simp only [beq_self_eq_true, ↓reduceIte, hB₁_id]
        iintro ⟨H1, H2⟩
        iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
        have hc_iff : ∀ A_k, A_k ∈ Ω.abs → ((ectx.consumers A_k.id).contains B.id = decide (A_k.id ∈ B.parents)) :=
          fun A_k hAk => by
            cases h : (ectx.consumers A_k.id).contains B.id <;> symm
            · simp only [decide_eq_false_iff_not]; intro hm
              exact absurd (((hwf_c.2.2.1 A_k hAk).2 B.id).mpr ⟨B, hB_orig, rfl, hm⟩)
                (by simpa [List.contains_iff_mem] using h)
            · simp only [decide_eq_true_eq]
              obtain ⟨C, hC, hCid, hcpar⟩ := ((hwf_c.2.2.1 A_k hAk).2 B.id).mp (List.contains_iff_mem.mp h)
              exact (hwf_c.abs_unique hC hB_orig hCid) ▸ hcpar
        isplitl [H1]
        · by_cases h1 : A₁.id ∈ B.parents
          · irevert H1; rw [hc_iff A₁ hA₁_mem]; simp only [h1, _root_.decide_true, ↓reduceIte]; iintro H1
            iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; iexact H1
          · irevert H1; rw [hc_iff A₁ hA₁_mem]; simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
            iintro H1; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; iexact H1
        · by_cases h2 : A₂.id ∈ B.parents
          · irevert H2; rw [hc_iff A₂ hA₂_mem]; simp only [h2, _root_.decide_true, ↓reduceIte]; iintro H2
            iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr; iexact H2
          · irevert H2; rw [hc_iff A₂ hA₂_mem]; simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
            iintro H2; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; iexact H2
      · iapply (dagCompose_bigSepL_congr
          (Φ := fun pid => ectx'.edgeRes pid B'.id m)
          (Ψ := fun pid => ectx.edgeRes pid B.id (m.remapChildEdgeIn A₁.id A₂.id newId B.id))
          fun pid hp => by
            simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hp
            have hpn : (pid == A_merged.id) = false := beq_false_of_ne fun h => by
              rcases hnew_par_eq (by dsimp only [newId]; exact h ▸ hp.1) with ha | hb
              · exact hp.2.1 (h.trans ha)
              · exact hp.2.2 (h.trans hb)
            rw [dagCompose_updRemAbs_id]
            dsimp only [ectx', dagCompose_ectx, newId]
            simp only [hpn, hBn', Bool.false_eq_true, ↓reduceIte]
            exact hwf_c.2.1 pid B.id m (m.remapChildEdgeIn A₁.id A₂.id newId B.id) fun idx v hv => by
              rw [← hv]; exact SlotValMap.remapChildEdgeIn_other A₁.id A₂.id newId B.id m _ fun i =>
                ⟨fun hc => by cases hc; exact hp.2.1 rfl, fun hc => by cases hc; exact hp.2.2 rfl⟩)
        iexact Hrest
    exact dagCompose_preMap (SlotValMap.remapChildEdgeIn A₁.id A₂.id newId B.id)
      rfl rfl (hback_child hch)
      (fun m k hk => SlotValMap.remapChildEdgeIn_other A₁.id A₂.id newId B.id m k fun _ =>
        ⟨fun h => hk _ _ _ h, fun h => hk _ _ _ h⟩)
      hwin_eq hwout_eq (fun k hk => hret_eq ▸ hk) hcons_perm hpar_ent
      (fun cid hc m => by
        obtain ⟨C, hC, rfl, hcpar⟩ := ((hwf_c.2.2.1 B hB_orig).2 cid).mp hc
        have hcn : (C.id == A_merged.id) = false := beq_false_of_ne fun h => by
          have hc1 : C.id ≠ A₁.id := fun h1 => hnot_par.1 ((hwf_c.abs_unique hC hA₁_mem h1) ▸ hcpar)
          have hc2 : C.id ≠ A₂.id := fun h2 => hnot_par.2 ((hwf_c.abs_unique hC hA₂_mem h2) ▸ hcpar)
          exact hfresh ⟨C, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr hc1⟩,
            bne_iff_ne.mpr hc2⟩, h⟩
        rw [dagCompose_updRemAbs_id]
        dsimp only [ectx', dagCompose_ectx, newId]
        simp only [hBn', hcn, Bool.false_eq_true, ↓reduceIte]; exact .rfl)
      (fun m => dagCompose_edgesExtraIn_rem_wf A₁.id A₂.id newId B.id hB1 hB2 hBn m edges fun e he => (hwf_e e he).1)
      (fun m => dagCompose_edgesExtraOut_rem_noChild ectx hwf_c hA₁_mem hA₂_mem hB1 hB2 hBn hnot_par m edges hwf_e)
  · have hpar_perm : B.parents.Perm B'.parents := dagCompose_perm_of_nodup_iff hpar_nd hB'_nd fun p => by
      simp only [hB_par_iff]
      exact ⟨fun hp => Or.inr ⟨fun h => hch (hnew_par_imp (h ▸ hp)), fun h => hch (Or.inl (h ▸ hp)),
        fun h => hch (Or.inr (h ▸ hp)), hp⟩, fun h => h.elim (fun ⟨_, hc⟩ => absurd hc hch) (fun ⟨_, _, _, hp⟩ => hp)⟩
    have hpar_ent : ∀ pid ∈ B.parents, ∀ m : SlotValMap ctx,
        ectx'.edgeRes pid B.id m ⊢@{IProp GF} ectx.edgeRes pid B.id m := fun pid hp _ => by
      have hpn : (pid == A_merged.id) = false := beq_false_of_ne fun h => hch (hnew_par_imp (by dsimp only [newId]; exact h ▸ hp))
      dsimp only [ectx', dagCompose_ectx, newId]
      simp only [hpn, hBn', Bool.false_eq_true, ↓reduceIte]; exact .rfl
    have hexIn_id : ∀ m : SlotValMap ctx,
        ([∗list] p ∈ edgesExtraIn edges' B.id, p.2 m) ⊢@{IProp GF}
        ([∗list] p ∈ edgesExtraIn edges B.id, p.2 m) := fun m => by
      refine (dagCompose_edgesExtraIn_rem_wf A₁.id A₂.id newId B.id hB1 hB2 hBn m edges
        fun e he => (hwf_e e he).1).trans ?_
      refine dagCompose_bigSepL_congr fun q hq => ?_
      simp only [edgesExtraIn, List.mem_map, List.mem_filter, beq_iff_eq] at hq
      rcases hq with ⟨e, ⟨he, hce⟩, rfl⟩
      obtain ⟨hsc_e, _, ⟨C, hC, hCid, hcpar⟩⟩ := hwf_e e he
      have hcpar' : e.prodId ∈ B.parents := (hwf_c.abs_unique hC hB_orig (hCid.trans hce)) ▸ hcpar
      exact hsc_e _ _ fun idx v hv => by
        rw [← hv]; exact (SlotValMap.remapChildEdgeIn_other A₁.id A₂.id newId B.id m _ fun i =>
          ⟨fun hc => hch (Or.inl ((BackSlotKey.edge.inj hc).1 ▸ hcpar')),
           fun hc => hch (Or.inr ((BackSlotKey.edge.inj hc).1 ▸ hcpar'))⟩).symm
    let B'' : RegionAbs := { B with parents := B'.parents }
    have hStep1 : OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B fs ⊢@{IProp GF}
        OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B'' fs :=
      (OwnAbsDagEntry_parents_perm (A := B) (A' := B'') rfl rfl hpar_perm).1
    by_cases hpa : B.id ∈ A₁.parents ∨ B.id ∈ A₂.parents
    · refine hStep1.trans ?_
      refine dagCompose_postMap (SlotValMap.remapParentEdgeOut B.id A₁.id A₂.id newId)
        rfl rfl rfl (hback_parent hpa) ?_ ?_ hwin_eq hwout_eq
        (fun pid hp => hpar_ent pid (hpar_perm.symm.subset hp)) ?_ hexIn_id ?_
      · intro m_out hdom
        refine ⟨fun p c k hs => ?_, fun k hk hs => ?_⟩
        · dsimp only [SlotValMap.remapParentEdgeOut] at hs
          by_cases hpc : (p == B.id && c == newId) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at hpc; exact hpc.1
          · simp only [hpc, Bool.false_eq_true, ↓reduceIte] at hs
            by_cases hpa' : (p == B.id && ((c == A₁.id) || (c == A₂.id))) = true
            · simp [hpa'] at hs
            · simp only [hpa', Bool.false_eq_true, ↓reduceIte] at hs; exact hdom.1 p c k hs
        · rw [SlotValMap.remapParentEdgeOut_other B.id A₁.id A₂.id newId m_out k fun _ _ _ => hk _ _ _] at hs
          exact hwout_eq ▸ hret_eq ▸ hdom.2 k hk hs
      · exact fun m k hk => SlotValMap.remapParentEdgeOut_other B.id A₁.id A₂.id newId m k fun _ _ _ => hk _ _ _
      · intro m_out _
        let g : SlotValMap ctx → SlotValMap ctx := SlotValMap.remapParentEdgeOut B.id A₁.id A₂.id newId
        let cs' := ectx'.consumers B'.id
        have hcons_iff : ∀ cid, cid ∈ cs' ↔
            (cid = newId ∧ (B.id ∈ A₁.parents ∨ B.id ∈ A₂.parents)) ∨
            (cid ≠ newId ∧ cid ≠ A₁.id ∧ cid ≠ A₂.id ∧ cid ∈ ectx.consumers B.id) := fun cid => by
          dsimp only [cs', ectx', dagCompose_ectx, B', dagCompose_updRemAbs_id]
          simp only [hBn', hB1', hB2', Bool.or_self, Bool.false_eq_true, ↓reduceIte, List.mem_eraseDups, List.mem_map]
          constructor
          · rintro ⟨c₀, hc₀, rfl⟩
            by_cases hc12 : ((c₀ == B₁.id) || (c₀ == A₂.id)) = true
            · simp only [hc12, ↓reduceIte]
              obtain ⟨C, hC, hCid, hcpar⟩ := ((hwf_c.2.2.1 B hB_orig).2 c₀).mp hc₀
              refine Or.inl ⟨rfl, ?_⟩
              rcases Bool.or_eq_true _ _ |>.mp hc12 with h1 | h2
              · exact Or.inl ((hwf_c.abs_unique hC hA₁_mem (hCid.trans (hB₁_id ▸ beq_iff_eq.mp h1))) ▸ hcpar)
              · exact Or.inr ((hwf_c.abs_unique hC hA₂_mem (hCid.trans (beq_iff_eq.mp h2))) ▸ hcpar)
            · simp only [hc12, Bool.false_eq_true, ↓reduceIte]
              simp only [Bool.or_eq_true, beq_iff_eq, hB₁_id, not_or] at hc12
              obtain ⟨C, hC, hCid, _⟩ := ((hwf_c.2.2.1 B hB_orig).2 c₀).mp hc₀
              have hC_rem : C ∈ ((Ω.removeAbs A₁.id).removeAbs A₂.id).abs :=
                List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr (hCid ▸ hc12.1)⟩, bne_iff_ne.mpr (hCid ▸ hc12.2)⟩
              exact Or.inr ⟨fun h => hfresh ⟨C, hC_rem, hCid.trans h⟩, hc12.1, hc12.2, hc₀⟩
          · rintro (⟨rfl, h1 | h2⟩ | ⟨_, hne1, hne2, hc⟩)
            · exact ⟨A₁.id, ((hwf_c.2.2.1 B hB_orig).2 A₁.id).mpr ⟨A₁, hA₁_mem, rfl, h1⟩, by simp [hB₁_id, newId]⟩
            · exact ⟨A₂.id, ((hwf_c.2.2.1 B hB_orig).2 A₂.id).mpr ⟨A₂, hA₂_mem, rfl, h2⟩, by simp [newId]⟩
            · exact ⟨cid, hc, by simp [hB₁_id, beq_false_of_ne hne1, beq_false_of_ne hne2]⟩
        have hp_cs' : cs'.Perm (newId :: (ectx.consumers B.id).filter (fun c => c != A₁.id && c != A₂.id)) :=
          dagCompose_perm_of_nodup_iff hcons_nd
            (List.nodup_cons.mpr ⟨fun h => by
              have hc := (List.mem_filter.mp h).1
              have hnf := (List.mem_filter.mp h).2; simp only [Bool.and_eq_true, bne_iff_ne] at hnf
              obtain ⟨C, hC, hCid, _⟩ := ((hwf_c.2.2.1 B hB_orig).2 newId).mp hc
              exact hfresh ⟨C, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr (hCid ▸ hnf.1)⟩,
                bne_iff_ne.mpr (hCid ▸ hnf.2)⟩, hCid⟩, hcons_B_nd.filter _⟩)
            fun x => by
              simp only [hcons_iff, List.mem_cons, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
              exact ⟨fun h => h.elim (fun ⟨h1, _⟩ => Or.inl h1) (fun ⟨_, h1, h2, hx⟩ => Or.inr ⟨hx, h1, h2⟩),
                fun h => h.elim (fun h1 => Or.inl ⟨h1, hpa⟩) (fun ⟨hx, h1, h2⟩ => Or.inr ⟨fun hn => by
                  obtain ⟨C, hC, hCid, _⟩ := ((hwf_c.2.2.1 B hB_orig).2 x).mp hx
                  exact hfresh ⟨C, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hC, bne_iff_ne.mpr (hCid ▸ h1)⟩,
                    bne_iff_ne.mpr (hCid ▸ h2)⟩, hCid.trans hn⟩, h1, h2, hx⟩)⟩
        have hm1 : A₁.id ∈ ectx.consumers B.id ↔ B.id ∈ A₁.parents :=
          ⟨fun h => by obtain ⟨C, hC, hCid, hc⟩ := ((hwf_c.2.2.1 B hB_orig).2 A₁.id).mp h; exact (hwf_c.abs_unique hC hA₁_mem hCid) ▸ hc,
           fun h => ((hwf_c.2.2.1 B hB_orig).2 A₁.id).mpr ⟨A₁, hA₁_mem, rfl, h⟩⟩
        have hm2 : A₂.id ∈ ectx.consumers B.id ↔ B.id ∈ A₂.parents :=
          ⟨fun h => by obtain ⟨C, hC, hCid, hc⟩ := ((hwf_c.2.2.1 B hB_orig).2 A₂.id).mp h; exact (hwf_c.abs_unique hC hA₂_mem hCid) ▸ hc,
           fun h => ((hwf_c.2.2.1 B hB_orig).2 A₂.id).mpr ⟨A₂, hA₂_mem, rfl, h⟩⟩
        have hp_cs : (ectx.consumers B.id).Perm
            ((if B.id ∈ A₁.parents then [A₁.id] else []) ++ (if B.id ∈ A₂.parents then [A₂.id] else []) ++
             (ectx.consumers B.id).filter (fun c => c != A₁.id && c != A₂.id)) := by
          simpa [hm1, hm2] using dagCompose_perm_split_two (ectx.consumers B.id) A₁.id A₂.id hne hcons_B_nd
        refine (BigSepL.bigSepL_perm (PROP := IProp GF) hp_cs).1.trans ?_
        refine (BigSepL.bigSepL_append (PROP := IProp GF)).1.trans ?_
        iintro ⟨H12, Hrest⟩
        iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hp_cs').2
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
        isplitl [H12]
        · irevert H12
          dsimp only [ectx', dagCompose_ectx, B']
          rw [dagCompose_updRemAbs_id]
          dsimp only [newId]
          simp only [hBn', beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            hB₁_id, List.contains_iff_mem, hB_in_B1_iff]
          iintro ⟨H1, H2⟩
          isplitl [H1]
          · by_cases h1 : B.id ∈ A₁.parents
            · simp only [h1, ↓reduceIte]
              icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).1 $$ H1 with H1'
              iapply (hwf_c.2.1 B.id A₁.id m_out ((g m_out).remapMergedIn A₁.id A₂.id newId true) fun idx v hv => by
                dsimp only [g]
                rw [SlotValMap.remapMergedIn_left _ _ _ _ _ _ hB2, SlotValMap.remapParentEdgeOut_even]; exact hv)
              iexact H1'
            · irevert H1; simp only [h1, ↓reduceIte]; iintro H1
              iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).1; iexact H1
          · by_cases h2 : B.id ∈ A₂.parents
            · simp only [h2, ↓reduceIte]
              icases (BigSepL.bigSepL_singleton (PROP := IProp GF)).1 $$ H2 with H2'
              iapply (hwf_c.2.1 B.id A₂.id m_out ((g m_out).remapMergedIn A₁.id A₂.id newId false) fun idx v hv => by
                dsimp only [g]
                rw [SlotValMap.remapMergedIn_right _ _ _ _ _ _ hB1, SlotValMap.remapParentEdgeOut_odd]; exact hv)
              iexact H2'
            · irevert H2; simp only [h2, ↓reduceIte]; iintro H2
              iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).1; iexact H2
        · have hrest_pf : ([∗list] cid ∈ (ectx.consumers B.id).filter (fun c => c != A₁.id && c != A₂.id),
              ectx.edgeRes B''.id cid m_out) ⊢@{IProp GF}
              ([∗list] cid ∈ (ectx.consumers B.id).filter (fun c => c != A₁.id && c != A₂.id),
                ectx'.edgeRes B'.id cid (g m_out)) :=
            dagCompose_bigSepL_congr fun cid hc => by
              simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hc
              obtain ⟨C, hC, hCid, _⟩ := ((hwf_c.2.2.1 B hB_orig).2 cid).mp hc.1
              have hcn : cid ≠ A_merged.id := fun h => hfresh ⟨C, List.mem_filter.mpr ⟨List.mem_filter.mpr
                ⟨hC, bne_iff_ne.mpr (hCid ▸ hc.2.1)⟩, bne_iff_ne.mpr (hCid ▸ hc.2.2)⟩, hCid.trans h⟩
              dsimp only [ectx', dagCompose_ectx, B']
              rw [dagCompose_updRemAbs_id]
              simp only [hBn', beq_false_of_ne hcn, Bool.false_eq_true, ↓reduceIte]
              exact hwf_c.2.1 B.id cid m_out (g m_out) fun idx v hv => by
                dsimp only [g]
                rw [SlotValMap.remapParentEdgeOut_other B.id A₁.id A₂.id newId m_out _ fun c _ h => ?_]
                exact hv
                rcases h with rfl | rfl | rfl <;> intro heq <;> cases heq
                · exact hcn rfl
                · exact hc.2.1 rfl
                · exact hc.2.2 rfl
          iapply hrest_pf; iexact Hrest
      · exact fun m_out => dagCompose_edgesExtraOut_rem_wf A₁.id A₂.id newId B.id hB1 hB2 hBn hfresh m_out edges hwf_e
    · have hcons_perm := dagCompose_rem_cons_perm hwf_c hA₁_mem hA₂_mem hB_orig hB1 hB2 hBn hB₁_id (not_or.mp hpa)
      refine hStep1.trans ?_
      refine dagCompose_preMap id rfl rfl (by rw [dagCompose_updRemAbs_id]; exact hback_other hch hpa)
        (fun _ _ _ => rfl) hwin_eq hwout_eq (fun k hk => hret_eq ▸ hk) hcons_perm
        (fun m => dagCompose_bigSepL_congr fun pid hp => by
          have hpn : (pid == A_merged.id) = false :=
            beq_false_of_ne fun h => hch (hnew_par_imp (by dsimp only [newId]; exact h ▸ hpar_perm.symm.subset hp))
          rw [dagCompose_updRemAbs_id]
          dsimp only [ectx', dagCompose_ectx]
          simp only [hBn', hpn, Bool.false_eq_true, ↓reduceIte]; exact .rfl)
        (fun cid hc m => by
          obtain ⟨C, hC, rfl, hcpar⟩ := ((hwf_c.2.2.1 B hB_orig).2 cid).mp hc
          have hc1 : C.id ≠ A₁.id := fun h => hpa (Or.inl ((hwf_c.abs_unique hC hA₁_mem h) ▸ hcpar))
          have hc2 : C.id ≠ A₂.id := fun h => hpa (Or.inr ((hwf_c.abs_unique hC hA₂_mem h) ▸ hcpar))
          have hcn : (C.id == A_merged.id) = false := beq_false_of_ne fun h =>
            hfresh ⟨C, List.mem_filter.mpr ⟨List.mem_filter.mpr
              ⟨hC, bne_iff_ne.mpr hc1⟩, bne_iff_ne.mpr hc2⟩, h⟩
          rw [dagCompose_updRemAbs_id]
          dsimp only [ectx', dagCompose_ectx]
          simp only [hBn', hcn, Bool.false_eq_true, ↓reduceIte]; exact .rfl)
        hexIn_id
        (fun m => dagCompose_edgesExtraOut_rem_noChild ectx hwf_c hA₁_mem hA₂_mem hB1 hB2 hBn (not_or.mp hpa) m edges hwf_e)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagCompose_usedOrigins_foldl_preMapBack {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (f : AbsId → SlotValMap ctx → SlotValMap ctx) :
    ∀ (xs : List AbsId) (env : SymExecEnv ctx),
      (xs.foldl (fun e cid => e.preMapBack cid (f cid)) env).usedOrigins = env.usedOrigins
  | [], _ => rfl
  | x :: xs, env => dagCompose_usedOrigins_foldl_preMapBack f xs (env.preMapBack x (f x))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagCompose_usedOrigins_foldl_postMapBack {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (g : AbsId → SlotValMap ctx → SlotValMap ctx) :
    ∀ (xs : List AbsId) (env : SymExecEnv ctx),
      (xs.foldl (fun e pid => e.postMapBack pid (g pid)) env).usedOrigins = env.usedOrigins
  | [], _ => rfl
  | x :: xs, env => dagCompose_usedOrigins_foldl_postMapBack g xs (env.postMapBack x (g x))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagCompose_innerOrigin_foldl_preMapBack {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (f : AbsId → SlotValMap ctx → SlotValMap ctx) :
    ∀ (xs : List AbsId) (env : SymExecEnv ctx),
      (xs.foldl (fun e cid => e.preMapBack cid (f cid)) env).innerOrigin = env.innerOrigin
  | [], _ => rfl
  | x :: xs, env => dagCompose_innerOrigin_foldl_preMapBack f xs (env.preMapBack x (f x))

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem dagCompose_innerOrigin_foldl_postMapBack {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (g : AbsId → SlotValMap ctx → SlotValMap ctx) :
    ∀ (xs : List AbsId) (env : SymExecEnv ctx),
      (xs.foldl (fun e pid => e.postMapBack pid (g pid)) env).innerOrigin = env.innerOrigin
  | [], _ => rfl
  | x :: xs, env => dagCompose_innerOrigin_foldl_postMapBack g xs (env.postMapBack x (g x))

end DagComposeHelpers

/-! ## Section 4: Main Exports (`InterpAbsDag_mergeAbs` & `InterpAbsDag_mergeParentChild`) -/

section DagComposeExports

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Unified one-way `InterpAbsDag` merge theorem (covering both `mergeAbs` and `mergeParentChild`)
    for `SymExecEnv.composeBacks`. -/
theorem InterpAbsDag_merge_aux {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    {A₁ A₂ B₁ A_merged : RegionAbs} {fs_m : List AbsEntryFrac}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hB₁_id : B₁.id = A₁.id) (hB₁_ent : B₁.entries = A₁.entries)
    (hB₁_par : B₁.parents = A₁.parents ∨ B₁.parents = A₁.parents.filter (· != A₂.id))
    (hmerge : MergeAbs B₁ A₂ A_merged)
    (hlen_m : A_merged.entries.length = fs_m.length)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup)
    (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true →
      A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj B₁ A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false →
      A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hbor_proj_eq : ∀ σ r τ₁ τ₂,
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₁ R ∨ e = .symProj σ τ₁ R false) ∧ r ∈ R) →
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₂ R ∨ e = .symProj σ τ₂ R false) ∧ r ∈ R) →
      τ₁.eqUpToRegions τ₂ = true) :
    let childIds := ((Ω.abs.filter (fun B =>
      B.id != A₁.id && B.id != A₂.id &&
      (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter
      (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    let ectx' := dagCompose_ectx ectx B₁ A₂ A_merged.id
    let edges' := dagCompose_edges A₁.id A₂.id A_merged.id edges
    let F_abs' := fun id => if id == A_merged.id then fs_m else F_abs id
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' edges' F_abs' Ω' env' := by
  intro childIds parentIds env' Ω' ectx' edges' F_abs'
  unfold InterpAbsDag
  iintro ⟨%⟨hwf_c, hwf_e, hEnv, hcoh, hmut, hsr, hfresh_backs, hall_loans, hwires_used, hret_used⟩, Hlist⟩
  let Ω₁ := Ω.removeAbs A₁.id
  let Ω_rem := Ω₁.removeAbs A₂.id
  have hA₁_mem : A₁ ∈ Ω.abs := List.mem_of_find?_eq_some hA₁
  have hA₂_mem : A₂ ∈ Ω.abs := List.mem_of_find?_eq_some hA₂
  have hA₂' : Ω₁.findAbs? A₂.id = some A₂ := by rw [SymState.findAbs?_removeAbs_ne Ω hne.symm]; exact hA₂
  have hp1 := cntPerm_cons_removeAbs_of_findAbs? hA₁ huniq₁
  have huniq₂' : Ω₁.UniqueAbsAt A₂.id := by
    have hpeq := List.Perm.countP_eq (fun B : RegionAbs => B.id == A₂.id) hp1
    simp only [List.countP_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte] at hpeq
    dsimp only [SymState.UniqueAbsAt, Ω₁] at huniq₂ ⊢; omega
  have hp2 := cntPerm_cons_removeAbs_of_findAbs? hA₂' huniq₂'
  have hp_all : Ω.abs.Perm (A₁ :: A₂ :: Ω_rem.abs) := hp1.trans (List.Perm.cons A₁ hp2)
  have hΩ'_eq : { Ω_rem with abs := Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id) }.pushAbs A_merged = Ω' := by
    dsimp only [Ω', Ω_rem, Ω₁, SymState.rewriteParentAll, SymState.dedupParentsAll, SymState.pushAbs,
      dagCompose_updRemAbs]
    rw [List.map_map, List.map_map]; rfl
  have hwf_c' : EdgeResCtxWF Ω' ectx' := hΩ'_eq ▸ dagCompose_ectxWF hwf_c hA₁_mem hA₂_mem hne hfresh hB₁_id hB₁_par hmerge hpar_wf
  have hwf_e' : HandoffEdgesWF Ω' edges' := hΩ'_eq ▸ dagCompose_edgesWF hwf_e hwf_c.1 hA₁_mem hA₂_mem hne hfresh hB₁_id hB₁_par hmerge hno_self
  have hchild_nd : childIds.Nodup := cntNoDup_eraseDups _ _ (Nat.le_refl _)
  have hpar_nd' : parentIds.Nodup := cntNoDup_eraseDups _ _ (Nat.le_refl _)
  have hchild_ne_m : A_merged.id ∉ childIds := by
    intro h; simp only [childIds, List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨B, ⟨hB, ⟨h1, h2⟩, _⟩, hid⟩
    exact hfresh ⟨B, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hB, bne_iff_ne.mpr h1⟩, bne_iff_ne.mpr h2⟩, hid⟩
  have hpar_ne_m : A_merged.id ∉ parentIds := by
    intro h; simp only [parentIds, List.mem_eraseDups, List.mem_filter, List.mem_append, Bool.and_eq_true, bne_iff_ne] at h
    rcases h with ⟨hpar, h1, h2⟩
    have hex : ∃ P ∈ Ω.abs, P.id = A_merged.id := by
      rcases hpar with ha1 | ha2
      · exact hpar_wf A₁ hA₁_mem A_merged.id ha1
      · exact hpar_wf A₂ hA₂_mem A_merged.id ha2
    obtain ⟨P, hP, hPid⟩ := hex
    exact hfresh ⟨P, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hP, bne_iff_ne.mpr (hPid ▸ h1)⟩, bne_iff_ne.mpr (hPid ▸ h2)⟩, hPid⟩
  have hio' : env'.innerOrigin = env_exec.innerOrigin := by
    dsimp only [env', SymExecEnv.composeBacks]
    rw [dagCompose_innerOrigin_foldl_postMapBack, dagCompose_innerOrigin_foldl_preMapBack]; rfl
  have hused' : env'.usedOrigins = env_exec.usedOrigins := by
    dsimp only [env', SymExecEnv.composeBacks]
    rw [dagCompose_usedOrigins_foldl_postMapBack, dagCompose_usedOrigins_foldl_preMapBack]; rfl
  have habs_sub : ∀ A' ∈ Ω'.abs, ∀ e ∈ A'.entries, ∃ A ∈ Ω.abs, e ∈ A.entries := fun A' hA' e he => by
    rw [← hΩ'_eq] at hA'
    simp only [SymState.pushAbs, List.mem_append, List.mem_singleton, List.mem_map] at hA'
    rcases hA' with ⟨B, hB_rem, rfl⟩ | rfl
    · exact ⟨B, (dagCompose_mem_removeAbs2_iff.mp hB_rem).1, he⟩
    · rcases dagCompose_mergeAbs_entries_sub hmerge e he with h1 | h2
      · exact ⟨A₁, hA₁_mem, hB₁_ent ▸ h1⟩
      · exact ⟨A₂, hA₂_mem, h2⟩
  have hcoh' : ProjSlotTyCoherent Ω' := by
    have hmem : ∀ σ r τ, SymStateProjTyAt Ω' σ r τ → SymStateProjTyAt Ω σ r τ := fun σ r τ hp => by
      rcases hp with ⟨A', hA', e, he, hm⟩ | ⟨hb, hreg⟩
      · obtain ⟨A, hA, he'⟩ := habs_sub A' hA' e he
        exact Or.inl ⟨A, hA, e, he', hm⟩
      · refine Or.inr ⟨?_, hreg⟩
        rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A', hA', e, he, hsub⟩
        · exact Or.inl ⟨x, v, hx, hv⟩
        · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
        · obtain ⟨A, hA, he'⟩ := habs_sub A' hA' e he
          exact Or.inr (Or.inr ⟨A, hA, e, he', hsub⟩)
    intro σ r τ₁ τ₂ h1 h2 heq
    exact hcoh σ r τ₁ τ₂ (hmem σ r τ₁ h1) (hmem σ r τ₂ h2) heq
  have hhas_sub : ∀ ℓ ty, hasLoanMutAt Ω' ℓ ty → hasLoanMutAt Ω ℓ ty := fun ℓ ty hl => by
    rw [← hΩ'_eq] at hl
    rcases hl with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A', hA', e, he, hsub⟩
    · exact Or.inl ⟨x, v, hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, hv⟩)
    · obtain ⟨A, hA, he'⟩ := habs_sub A' (hΩ'_eq ▸ hA') e he
      exact Or.inr (Or.inr ⟨A, hA, e, he', hsub⟩)
  have hmut' : MutLoanSlotTyCoherent env L U Ω' := fun A' hA' e₁ he₁ ℓ v he hv => by
    obtain ⟨A, hA, he₁'⟩ := habs_sub A' hA' e₁ he₁
    obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A hA e₁ he₁' ℓ v he hv
    refine ⟨τ₂, hpt, ?_, hwf_sl, fun ty hty => hmatch ty (hhas_sub ℓ ty hty)⟩
    unfold loanMutEraseTyCompat at hcomp ⊢
    simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
    refine ⟨⟨?_, ?_⟩, fun B' hB' e₂ he₂ => ?_⟩
    · rw [← hΩ'_eq]; exact hcomp.1.1
    · rw [← hΩ'_eq]; exact hcomp.1.2
    · obtain ⟨B, hB, he₂'⟩ := habs_sub B' hB' e₂ he₂
      exact hcomp.2 B hB e₂ he₂'
  have hfresh_backs' : ∀ aid, Ω'.AbsIdFresh aid → env'.backs aid = fun _ => pure (SlotValMap.empty ctx) :=
    fun aid hfr => by
      have hne_m : aid ≠ A_merged.id := fun h => hfr ⟨A_merged, by
        rw [← hΩ'_eq]; simp [SymState.pushAbs], h.symm⟩
      have hnot_ch : aid ∉ childIds := fun h => by
        simp only [childIds, List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at h
        rcases h with ⟨B, ⟨hB, ⟨h1, h2⟩, _⟩, hid⟩
        exact hfr ⟨dagCompose_updRemAbs A₁.id A₂.id A_merged.id B, by
          rw [← hΩ'_eq]; simp only [SymState.pushAbs, List.mem_append, List.mem_map]
          exact Or.inl ⟨B, dagCompose_mem_removeAbs2_iff.mpr ⟨hB, h1, h2⟩, rfl⟩,
          hid⟩
      have hnot_pa : aid ∉ parentIds := fun h => by
        simp only [parentIds, List.mem_eraseDups, List.mem_filter, List.mem_append, Bool.and_eq_true, bne_iff_ne] at h
        rcases h with ⟨hp, h1, h2⟩
        obtain ⟨P, hP, hPid⟩ := hp.elim (hpar_wf A₁ hA₁_mem aid) (hpar_wf A₂ hA₂_mem aid)
        exact hfr ⟨dagCompose_updRemAbs A₁.id A₂.id A_merged.id P, by
          rw [← hΩ'_eq]; simp only [SymState.pushAbs, List.mem_append, List.mem_map]
          exact Or.inl ⟨P, dagCompose_mem_removeAbs2_iff.mpr ⟨hP, hPid ▸ h1, hPid ▸ h2⟩, rfl⟩,
          hPid⟩
      dsimp only [env', SymExecEnv.composeBacks]
      rw [dagCompose_backs_foldl_postMapBack _ parentIds _ aid hpar_nd', ite_eq_right (fun h => absurd h hnot_pa),
          dagCompose_backs_foldl_preMapBack _ childIds _ aid hchild_nd, ite_eq_right (fun h => absurd h hnot_ch)]
      simp only [SymExecEnv.insertBack, beq_false_of_ne hne_m, Bool.false_eq_true, ↓reduceIte, SymExecEnv.removeBack]
      by_cases h2 : aid = A₂.id
      · simp [h2]
      · simp only [beq_false_of_ne h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : aid = A₁.id
        · simp [h1]
        · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
          apply hfresh_backs aid
          rintro ⟨C, hC, hCid⟩
          exact hfr ⟨dagCompose_updRemAbs A₁.id A₂.id A_merged.id C, by
            rw [← hΩ'_eq]; simp only [SymState.pushAbs, List.mem_append, List.mem_map]
            exact Or.inl ⟨C, dagCompose_mem_removeAbs2_iff.mpr ⟨hC, hCid ▸ h1, hCid ▸ h2⟩, rfl⟩,
            hCid⟩
  have hloans_sub : ∀ ℓ, ℓ ∈ Ω'.allLoans → ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
    rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
    rcases hℓ with h | h | h | ⟨A', hA', hc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
      obtain ⟨A, hA, he'⟩ := habs_sub A' hA' e he
      exact Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he', hce⟩⟩))
  have hsr' : SlotResEraseCoherent ctx slotRes L U (· ∈ Ω'.allLoans) :=
    SlotResEraseCoherent.mono_active hloans_sub hsr
  have hall_loans' : ∀ ℓ ∈ Ω'.allLoans, env'.innerOrigin ℓ ∈ env'.usedOrigins :=
    fun ℓ hℓ => by rw [hio', hused']; exact hall_loans ℓ (hloans_sub ℓ hℓ)
  have hwires_used' : ∀ A' ∈ Ω'.abs, ∀ o r τ,
      (o, r, τ) ∈ ectx'.innerIn A'.id ++ ectx'.innerOut A'.id ++ ectx'.outerPipeIn A'.id ++ ectx'.outerPipeOut A'.id →
      o ∈ env'.usedOrigins := fun A' hA' o r τ hmem => by
    rw [hused']; rw [← hΩ'_eq] at hA'
    simp only [SymState.pushAbs, List.mem_append, List.mem_singleton, List.mem_map] at hA'
    rcases hA' with ⟨B, hB_rem, rfl⟩ | rfl
    · have hB1 : B.id ≠ A₁.id := (dagCompose_mem_removeAbs2_iff.mp hB_rem).2.1
      have hB2 : B.id ≠ A₂.id := (dagCompose_mem_removeAbs2_iff.mp hB_rem).2.2
      have hBn : B.id ≠ A_merged.id := fun h => hfresh ⟨B, hB_rem, h⟩
      rw [dagCompose_updRemAbs_id] at hmem
      dsimp only [ectx', dagCompose_ectx] at hmem
      simp only [beq_false_of_ne hBn, beq_false_of_ne (hB₁_id ▸ hB1), beq_false_of_ne hB2,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hmem
      exact hwires_used B (dagCompose_mem_removeAbs2_iff.mp hB_rem).1 o r τ hmem
    · dsimp only [ectx', dagCompose_ectx] at hmem
      simp only [beq_self_eq_true, ↓reduceIte, hB₁_id, List.mem_append, List.mem_filter] at hmem
      rcases hmem with (((h | ⟨h, _⟩) | (h | ⟨h, _⟩)) | (h | ⟨h, _⟩)) | (h | ⟨h, _⟩)
      · exact hwires_used A₂ hA₂_mem o r τ (by simp [h])
      · exact hwires_used A₁ hA₁_mem o r τ (by simp [h])
      · exact hwires_used A₁ hA₁_mem o r τ (by simp [h])
      · exact hwires_used A₂ hA₂_mem o r τ (by simp [h])
      · exact hwires_used A₂ hA₂_mem o r τ (by simp [h])
      · exact hwires_used A₁ hA₁_mem o r τ (by simp [h])
      · exact hwires_used A₁ hA₁_mem o r τ (by simp [h])
      · exact hwires_used A₂ hA₂_mem o r τ (by simp [h])
  have hret_used' : ∀ A' ∈ Ω'.abs, ∀ k ∈ ectx'.retiredWires A'.id, ∀ o r,
      (k = .loanInner o r ∨ k = .outerToPipe o r) → o ∈ env'.usedOrigins := fun A' hA' k hk o r hor => by
    rw [hused']; rw [← hΩ'_eq] at hA'
    simp only [SymState.pushAbs, List.mem_append, List.mem_singleton, List.mem_map] at hA'
    rcases hA' with ⟨B, hB_rem, rfl⟩ | rfl
    · have hB1 : B.id ≠ A₁.id := (dagCompose_mem_removeAbs2_iff.mp hB_rem).2.1
      have hB2 : B.id ≠ A₂.id := (dagCompose_mem_removeAbs2_iff.mp hB_rem).2.2
      have hBn : B.id ≠ A_merged.id := fun h => hfresh ⟨B, hB_rem, h⟩
      rw [dagCompose_updRemAbs_id] at hk
      dsimp only [ectx', dagCompose_ectx] at hk
      simp only [beq_false_of_ne hBn, beq_false_of_ne (hB₁_id ▸ hB1), beq_false_of_ne hB2,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hk
      exact hret_used B (dagCompose_mem_removeAbs2_iff.mp hB_rem).1 k hk o r hor
    · dsimp only [ectx', dagCompose_ectx] at hk
      simp only [beq_self_eq_true, ↓reduceIte, hB₁_id, List.mem_append, List.mem_map, List.mem_filter] at hk
      rcases hk with ((hk1 | hk2) | ⟨⟨o', r', τ'⟩, ⟨ho2, _⟩, hkk⟩) | ⟨⟨o', r', τ'⟩, ⟨ho2, _⟩, hkk⟩
      · exact hret_used A₁ hA₁_mem k hk1 o r hor
      · exact hret_used A₂ hA₂_mem k hk2 o r hor
      · subst hkk; rcases hor with h | h
        · injection h with h1 _; subst h1; exact hwires_used A₂ hA₂_mem o' r' τ' (by simp [ho2])
        · cases h
      · subst hkk; rcases hor with h | h
        · cases h
        · injection h with h1 _; subst h1; exact hwires_used A₂ hA₂_mem o' r' τ' (by simp [ho2])
  have hback_m : env'.backs A_merged.id = (fun m_in => do
      let m_out₂ ← env_exec.backs A₂.id (m_in.remapMergedIn A₁.id A₂.id A_merged.id false)
      let m_out₁ ← env_exec.backs A₁.id (m_out₂.union (m_in.remapMergedIn A₁.id A₂.id A_merged.id true))
      Pure.pure (SlotValMap.mergeEdgeOut A₁.id A₂.id A_merged.id m_out₁ m_out₂ (keepMergedNonEdge A_merged))) := by
    dsimp only [env', SymExecEnv.composeBacks]
    rw [dagCompose_backs_foldl_postMapBack _ parentIds _ A_merged.id hpar_nd', ite_eq_right (fun h => absurd h hpar_ne_m),
        dagCompose_backs_foldl_preMapBack _ childIds _ A_merged.id hchild_nd, ite_eq_right (fun h => absurd h hchild_ne_m)]
    simp [SymExecEnv.insertBack]
  isplitr; · ipureintro; exact ⟨hwf_c', hwf_e', hEnv, hcoh', hmut', hsr', hfresh_backs', hall_loans', hwires_used', hret_used'⟩
  ihave H12rem := (BigSepL.bigSepL_perm (PROP := IProp GF) hp_all).1 $$ Hlist
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H12rem with ⟨HA₁, H2rem⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2rem with ⟨HA₂, Hrem⟩
  rw [← hΩ'_eq]; dsimp only [SymState.pushAbs]
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  isplitr [HA₁ HA₂]
  · have hrem_congr :
        ([∗list] B ∈ Ω_rem.abs, OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx env_exec edges B (F_abs B.id)) ⊢@{IProp GF}
        ([∗list] B' ∈ Ω_rem.abs.map (dagCompose_updRemAbs A₁.id A₂.id A_merged.id),
          OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' env' edges' B' (F_abs' B'.id)) := by
      rw [BigSepL.bigSepL_map]
      refine dagCompose_bigSepL_congr fun B hB => ?_
      have hB_orig : B ∈ Ω.abs := (List.mem_filter.mp (List.mem_filter.mp hB).1).1
      have hB1 : B.id ≠ A₁.id := bne_iff_ne.mp (List.mem_filter.mp (List.mem_filter.mp hB).1).2
      have hB2 : B.id ≠ A₂.id := bne_iff_ne.mp (List.mem_filter.mp hB).2
      have hBn : B.id ≠ A_merged.id := fun h => hfresh ⟨B, hB, h⟩
      have hF_B : F_abs' (dagCompose_updRemAbs A₁.id A₂.id A_merged.id B).id = F_abs B.id := by
        simp [F_abs', dagCompose_updRemAbs_id, hBn]
      have hch_iff : B.id ∈ childIds ↔ A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents := by
        simp only [childIds, List.mem_eraseDups, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne,
          Bool.or_eq_true, List.contains_iff_mem]
        exact ⟨fun ⟨C, ⟨hC, _, hpc⟩, hCid⟩ => (hwf_c.abs_unique hC hB_orig hCid) ▸ hpc,
          fun h => ⟨B, ⟨hB_orig, ⟨hB1, hB2⟩, h⟩, rfl⟩⟩
      have hpa_iff : B.id ∈ parentIds ↔ B.id ∈ A₁.parents ∨ B.id ∈ A₂.parents := by
        simp only [parentIds, List.mem_eraseDups, List.mem_filter, List.mem_append, Bool.and_eq_true, bne_iff_ne]
        exact ⟨fun h => h.1, fun h => ⟨h, hB1, hB2⟩⟩
      have hbacks_rem : env'.backs B.id =
          if B.id ∈ parentIds then (fun m => do
            let m_out ← env_exec.backs B.id m; Pure.pure (m_out.remapParentEdgeOut B.id A₁.id A₂.id A_merged.id))
          else if B.id ∈ childIds then fun m => env_exec.backs B.id (m.remapChildEdgeIn A₁.id A₂.id A_merged.id B.id)
          else env_exec.backs B.id := by
        dsimp only [env', SymExecEnv.composeBacks]
        rw [dagCompose_backs_foldl_postMapBack _ parentIds _ B.id hpar_nd',
            dagCompose_backs_foldl_preMapBack _ childIds _ B.id hchild_nd]
        by_cases hpa_b : B.id ∈ parentIds
        · have hnot_ch : B.id ∉ childIds := fun hc => by
            have hd := hdisj_cp B hB_orig hB1 hB2 (hch_iff.mp hc)
            rcases hpa_iff.mp hpa_b with h1 | h2
            · exact hd.1 h1
            · exact hd.2 h2
          simp only [hpa_b, hnot_ch, ↓reduceIte, SymExecEnv.insertBack, SymExecEnv.removeBack,
            beq_false_of_ne hBn, beq_false_of_ne hB2, beq_false_of_ne hB1, Bool.false_eq_true]
        · simp only [hpa_b, ↓reduceIte]
          by_cases hch_b : B.id ∈ childIds <;>
            simp [hch_b, SymExecEnv.insertBack, SymExecEnv.removeBack, hBn, hB2, hB1]
      rw [hF_B]
      refine dagCompose_rem_entry hwf_c hwf_e hA₁_mem hA₂_mem hne hfresh hB₁_id hB₁_par hB hpar_wf
        (hpar_nd B hB_orig) (hdisj_cp B hB_orig hB1 hB2) ?_ ?_ ?_
      · intro hch; rw [hbacks_rem, ite_eq_right (fun hp => by
          have hd := hdisj_cp B hB_orig hB1 hB2 hch
          rcases hpa_iff.mp hp with h1 | h2
          · exact hd.1 h1
          · exact hd.2 h2), ite_eq_left (hch_iff.mpr hch)]
      · intro hpa; rw [hbacks_rem, ite_eq_left (hpa_iff.mpr hpa)]
      · intro hnch hnpa; rw [hbacks_rem, ite_eq_right (fun h => hnpa (hpa_iff.mp h)),
          ite_eq_right (fun h => hnch (hch_iff.mp h))]
    iapply hrem_congr; iexact Hrem
  · iapply (BigSepL.bigSepL_singleton (PROP := IProp GF)).mpr
    have hFm : F_abs' A_merged.id = fs_m := by simp [F_abs']
    have hdisj_in1_out2 : ∀ k ∈ (absInKeys A₁).map Prod.fst, k ∈ (absInKeys A_merged).map Prod.fst →
        k ∉ (absOutKeys A₂).map Prod.fst := fun k hk1 hkm =>
      dagCompose_disj_in1_out2 hmerge (fun ℓ h1 h2 =>
        hnoUncancMut ℓ (by dsimp only [RegionAbs.containsLoanMut] at h1 ⊢; rw [← hB₁_ent]; exact h1) h2)
        hnoUncancProj hnoConflict k (by unfold absInKeys; rw [hB₁_ent]; exact hk1) hkm
    rw [hFm]
    iapply (dagCompose_backMerged_entry (fs₁ := F_abs A₁.id) (fs₂ := F_abs A₂.id) (fs_m := fs_m)
      hwf_c hwf_e hEnv hcoh hmut hsr hA₁_mem hA₂_mem hne hfresh hB₁_id hB₁_ent hB₁_par
      hmerge hlen_m hpar_wf hpar_nd hno_self hproj_nd
      hback_m hnoUncancMut hnoDupMut hdisj_in1_out2 hdisj_out1_out2 hbor_proj_eq)
    isplitl [HA₁]
    · iexact HA₁
    · iexact HA₂

/-- One-way `InterpAbsDag` composition theorem for `StateRelStepWithEnv.mergeAbs`. -/
theorem InterpAbsDag_mergeAbs {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    {A₁ A₂ A_merged : RegionAbs} {fs_m : List AbsEntryFrac}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmerge : MergeAbs A₁ A₂ A_merged)
    (hlen_m : A_merged.entries.length = fs_m.length)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup)
    (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true →
      A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj A₁ A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false →
      A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hbor_proj_eq : ∀ σ r τ₁ τ₂,
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₁ R ∨ e = .symProj σ τ₁ R false) ∧ r ∈ R) →
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₂ R ∨ e = .symProj σ τ₂ R false) ∧ r ∈ R) →
      τ₁.eqUpToRegions τ₂ = true) :
    let childIds := ((Ω.abs.filter (fun B =>
      B.id != A₁.id && B.id != A₂.id &&
      (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter
      (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    let ectx' := dagCompose_ectx ectx A₁ A₂ A_merged.id
    let edges' := dagCompose_edges A₁.id A₂.id A_merged.id edges
    let F_abs' := fun id => if id == A_merged.id then fs_m else F_abs id
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' edges' F_abs' Ω' env' :=
  InterpAbsDag_merge_aux hA₁ hA₂ hne huniq₁ huniq₂ hfresh rfl rfl (Or.inl rfl) hmerge hlen_m
    hpar_wf hpar_nd hno_self hproj_nd hdisj_cp
    hnoUncancMut hnoUncancProj hnoDupMut hnoConflict hdisj_out1_out2 hbor_proj_eq

/-- One-way `InterpAbsDag` composition theorem for `StateRelStepWithEnv.mergeParentChild`. -/
theorem InterpAbsDag_mergeParentChild {krate : Crate} {fd : FunDecl}
    {env : HiTypeEnv T GF Eff pc} {ctx : PolyTyCtx Eff krate fd}
    {bridge : HiCarrierBridge env ctx} {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId}
    {slotRes : SlotResMap ctx GF} {U : LLBC.Loan → Option Nat} {ectx : EdgeResCtx ctx GF}
    {edges : List (HandoffEdge ctx GF)} {F_abs : AbsId → List AbsEntryFrac}
    {Ω : SymState} {env_exec : SymExecEnv ctx}
    {A₁ A₂ A_merged : RegionAbs} {fs_m : List AbsEntryFrac}
    (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
    (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
    (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
    (hmerge : MergeAbs { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged)
    (hlen_m : A_merged.entries.length = fs_m.length)
    (hpar_wf : ∀ C ∈ Ω.abs, ∀ pid ∈ C.parents, ∃ P ∈ Ω.abs, P.id = pid)
    (hpar_nd : ∀ B ∈ Ω.abs, B.parents.Nodup)
    (hno_self : ∀ B ∈ Ω.abs, B.id ∉ B.parents)
    (hproj_nd : ∀ A ∈ Ω.abs, ∀ σ τ rs, .projLoans σ τ rs ∈ A.entries → rs.Nodup)
    (hdisj_cp : ∀ B ∈ Ω.abs, B.id ≠ A₁.id → B.id ≠ A₂.id →
      (A₁.id ∈ B.parents ∨ A₂.id ∈ B.parents) → B.id ∉ A₁.parents ∧ B.id ∉ A₂.parents)
    (hnoUncancMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true →
      A_merged.containsLoanMut ℓ = false)
    (hnoUncancProj : hasUncancProj A₁ A₂ A_merged = false)
    (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false →
      A_merged.containsLoan ℓ = false)
    (hnoConflict : noSelfProjConflict A_merged = true)
    (hdisj_out1_out2 : ∀ k ∈ (absOutKeys A₂).map Prod.fst, k ∈ (absOutKeys A_merged).map Prod.fst →
      k ∉ (absOutKeys A₁).map Prod.fst)
    (hbor_proj_eq : ∀ σ r τ₁ τ₂,
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₁ R ∨ e = .symProj σ τ₁ R false) ∧ r ∈ R) →
      (∃ A ∈ [A₁, A₂], ∃ e ∈ A.entries,
        ∃ R, (e = .projBorrows σ τ₂ R ∨ e = .symProj σ τ₂ R false) ∧ r ∈ R) →
      τ₁.eqUpToRegions τ₂ = true) :
    let childIds := ((Ω.abs.filter (fun B =>
      B.id != A₁.id && B.id != A₂.id &&
      (B.parents.contains A₁.id || B.parents.contains A₂.id))).map RegionAbs.id).eraseDups
    let parentIds := ((A₁.parents ++ A₂.parents).filter
      (fun pid => pid != A₁.id && pid != A₂.id)).eraseDups
    let env' := env_exec.composeBacks A₁.id A₂.id A_merged.id childIds parentIds (keepMergedNonEdge A_merged)
    let Ω' := (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
      A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
    let ectx' := dagCompose_ectx ectx { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged.id
    let edges' := dagCompose_edges A₁.id A₂.id A_merged.id edges
    let F_abs' := fun id => if id == A_merged.id then fs_m else F_abs id
    InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx edges F_abs Ω env_exec ⊢@{IProp GF}
      InterpAbsDag env ctx bridge MSpecs L Γ Γ_symB S γt slotRes U ectx' edges' F_abs' Ω' env' :=
  InterpAbsDag_merge_aux hA₁ hA₂ hne huniq₁ huniq₂ hfresh rfl rfl (Or.inr rfl) hmerge hlen_m
    hpar_wf hpar_nd hno_self hproj_nd hdisj_cp
    hnoUncancMut hnoUncancProj hnoDupMut hnoConflict hdisj_out1_out2 hbor_proj_eq

end DagComposeExports

/-! ## Section 5: Silent Kernel Sanity Canaries -/

section SilentCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private noncomputable example (ctx : PolyTyCtx Eff krate fd)
    (ectx : EdgeResCtx ctx GF) (B₁ A₂ : RegionAbs) (newId : AbsId) :
    EdgeResCtx ctx GF :=
  dagCompose_ectx ectx B₁ A₂ newId

private example (ctx : PolyTyCtx Eff krate fd)
    (id₁ id₂ newId : AbsId) (edges : List (HandoffEdge ctx GF)) :
    List (HandoffEdge ctx GF) :=
  dagCompose_edges id₁ id₂ newId edges

end SilentCanaries

end Aeneas.IrisWP