/-
  Phase-2 Soundness of `reborrowMutLoanAbs`, `reborrowMutBorAbs`, `freshMutLoanAbs`,
  `freshSharedLoan`, `freshSharedBorrow`, & 8-Constructor `StateRelStepWithEnv` Dispatcher
  (`Aeneas.IrisWP.StateRelSoundSplitProj`, Milestone `M55`, Wave 3B — Phase-2).
-/
import Proofs.Aeneas.IrisWP.StateRelSoundSplitProjWrite
import Proofs.Aeneas.IrisWP.OwnStateLedgerEvac
import Proofs.Aeneas.Sym.SemanticsITreeStmts

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

attribute [local simp] Rat.zero_add Rat.add_zero

/-! ## Section 1: Hole-Write Coherence, Slot, & `AnonMutPayloads` Helpers -/

section SplitProjWriteTailHelpers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem sp_symEnvCoherence_write_fresh {γt : LLBCThreadId}
    (sc : CharonStateCtx T GF Eff pc krate fd) (Ω Ω₁ Ω' : SymState) (env_exec env' : SymExecEnv sc.ctx)
    (wit : CharonStateWit sc γt Ω env_exec) (S' : ShrLoanPin T GF Eff pc)
    {h : SymHole} {w_old w_new : SymVal} (ℓ_target ℓ_new : LLBC.Loan) (As : List RegionAbs)
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁) (hns : h.insideLoanShr = false)
    (hfreshLoan : Ω.LoanFresh ℓ_new) (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hΩ'_eq : Ω' = Ω₁.pushAbsList As) (hvals' : env'.vals = env_exec.vals)
    (hAs_no_ls : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ ℓ, e.containsLoanShr ℓ = false)
    (hAs_no_sym : ∀ A ∈ As, ∀ σ τ', ¬ (∃ (ℓ : LLBC.Loan), ∃ (w : SymVal), .borrowMut ℓ w ∈ A.entries ∧ symValContainsSymTy σ τ' w) ∧
      ¬ (∃ (ℓ : LLBC.Loan), ∃ (sn : SymVal), .loanShr ℓ sn ∈ A.entries ∧ symValContainsSymTy σ τ' sn))
    (hAs_no_sb : ∀ A ∈ As, ∀ σ, A.containsSymB σ = false)
    (hAs_no_bs : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ ℓ ty, e ≠ .borrowShr ℓ ty ∧
      (∀ v, e = .borrowMut ℓ v → ∀ ty_b, ¬ symValContainsBorrowShrTy ℓ ty_b v) ∧
      (∀ sn, e = .loanShr ℓ sn → ∀ ty_b, ¬ symValContainsBorrowShrTy ℓ ty_b sn))
    (hAs_no_bs_any : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ ℓ' ℓ ty_b,
      (∀ v, e = .borrowMut ℓ' v → ¬ symValContainsBorrowShrTy ℓ ty_b v) ∧
      (∀ sn, e = .loanShr ℓ' sn → ¬ symValContainsBorrowShrTy ℓ ty_b sn))
    (_hAs_no_br : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ ℓ ty_b,
      (∀ ℓ' v, e = .borrowMut ℓ' v → ¬ symValContainsBorrowResTy ℓ ty_b v) ∧
      (∀ ℓ' sn, e = .loanShr ℓ' sn → ¬ symValContainsBorrowResTy ℓ ty_b sn))
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω wit.Γ wit.Γ_symB wit.S wit.L env_exec wit.vals_symB wit.extShrLoans)
    (hshr_sub : ∀ ℓ_r, SymHoleHostedLoanShr Ω₁ ℓ_r → ℓ_r = ℓ_new ∨ SymHoleHostedLoanShr Ω ℓ_r)
    (hlook_fwd : ∀ ℓ snap, (∃ C_r : SymValCtx, C_r.extract? w_old = some (.loanShr ℓ snap)) → ∃ C_w : SymValCtx, C_w.extract? w_new = some (.loanShr ℓ snap))
    (hlook_rev : ∀ ℓ snap, (findLoanShr? Ω ℓ).isSome = true → (∃ C_r : SymValCtx, C_r.extract? w_new = some (.loanShr ℓ snap)) → ∃ C_w : SymValCtx, C_w.extract? w_old = some (.loanShr ℓ snap))
    (hsym_sub : (∀ σ τ', symValContainsSymTy σ τ' w_new → symValContainsSymTy σ τ' w_old) ∧
      (∀ σ τ', symValContainsSymBTy σ τ' w_new → symValContainsSymBTy σ τ' w_old) ∧
      (∀ ℓ ty_b, symValContainsBorrowShrTy ℓ ty_b w_new → symValContainsBorrowShrTy ℓ ty_b w_old) ∧
      (∀ ℓ ty_b, symValContainsBorrowResTy ℓ ty_b w_new → symValContainsBorrowResTy ℓ ty_b w_old) ∧
      (∀ σ, w_new.containsSymB σ = true → w_old.containsSymB σ = true))
    (hpin_old : ∀ ℓ_r, ℓ_r ≠ ℓ_new → SymHoleHostedLoanShr Ω ℓ_r → S'.get? (wit.L ℓ_r) = wit.S.get? (wit.L ℓ_r))
    (hpin_new : ∀ sn H a w u, (∃ h' : SymHole, h'.read? Ω₁ = some (.loanShr ℓ_new sn)) →
      S'.Pins ℓ_target H a w u → ∃ (τ_s : SymTy), ∃ (hres : sc.env.resolve? τ_s = some H), ∃ (a_l1 : sc.ctx.carrier τ_s),
        sc.bridge.rel τ_s H hres a_l1 a ∧ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals sn τ_s a_l1) :
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
        Ω' wit.Γ wit.Γ_symB S' (fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ) env' wit.vals_symB wit.extShrLoans := by
  let L' : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then ℓ_target else wit.L ℓ
  have hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = wit.L ℓ := fun ℓ hne => by dsimp only [L']; simp [beq_false_of_ne hne]
  have heq_abs := SymHole.write?_abs_eq hwrite
  have hstat_eq : Ω'.staticLoans = Ω.staticLoans := by simp [hΩ'_eq, SymState.pushAbsList, SymHole.write?_staticLoans_eq hwrite]
  have hfind : ∀ ℓ t snap, findLoanShr? Ω ℓ = some t → t.isHoleTarget = true → t.read? Ω = some (.loanShr ℓ snap) →
      ∃ t' : SymReadTarget, findLoanShr? Ω' ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω' = some (.loanShr ℓ snap) := fun ℓ t snap hf ht hr => by
    rw [hΩ'_eq]; exact sp_findLoanShr?_write_pushAbs hwf.partialWF.uniqueLoanDefs hread hwrite hns hlook_fwd hlook_rev hAs_no_ls ℓ t snap hf ht hr
  have hfind_ghost : ∀ ℓ t snap,
      findLoanShr? (Ω.withGhostStaticLoans wit.extShrLoans) ℓ = some t → t.isHoleTarget = true →
      t.read? (Ω.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) →
      ∃ t' : SymReadTarget, findLoanShr? (Ω'.withGhostStaticLoans wit.extShrLoans) ℓ = some t' ∧ t'.isHoleTarget = true ∧
        t'.read? (Ω'.withGhostStaticLoans wit.extShrLoans) = some (.loanShr ℓ snap) := fun ℓ t snap hf ht hr => by
    have hf1 := (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω wit.extShrLoans ℓ ht).mp hf
    have hr1 : t.read? Ω = some (.loanShr ℓ snap) := by rwa [← SymState.withGhostStaticLoans_readTarget_read? Ω wit.extShrLoans ht]
    obtain ⟨t', hf', ht', hr'⟩ := hfind ℓ t snap hf1 ht hr1
    exact ⟨t', (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff Ω' wit.extShrLoans ℓ ht').mpr hf', ht',
      (SymState.withGhostStaticLoans_readTarget_read? Ω' wit.extShrLoans ht').trans hr'⟩
  have hev : ∀ {v τ a}, EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env_exec.vals v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω' env'.vals v τ a := fun h0 =>
    sp_evalSymVal_congr_findLoanShr_stat hvals'.symm hstat_eq hfind h0
  have hev_ghost : ∀ {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω'.withGhostStaticLoans wit.extShrLoans) wit.vals_symB v τ a := fun h0 =>
    sp_evalSymVal_congr_findLoanShr_stat rfl (by simp [SymState.withGhostStaticLoans, hstat_eq]) hfind_ghost h0
  have hloc_an_prop : ∀ (P : SymVal → Prop), (∀ (C : SymValCtx) (w : SymVal), P (C.plug w) ↔ P w ∨ P (C.plug (.bool false))) → (P w_new → P w_old) →
      (∀ x v, Ω'.getLocal? x = some (.live v) → P v → ∃ (x₀ : LocalId), ∃ (v₀ : SymVal), Ω.getLocal? x₀ = some (.live v₀) ∧ P v₀) ∧
      (∀ u v, Ω'.getAnon? u = some v → P v → ∃ (u₀ : LLBC.Unnamed), ∃ (v₀ : SymVal), Ω.getAnon? u₀ = some v₀ ∧ P v₀) := fun P hP himp => by
    let p : SymVal → Bool := fun v => @decide (P v) (Classical.propDecidable _)
    have hdec : ∀ w, p w = true ↔ P w := fun w => @decide_eq_true_iff (P w) (Classical.propDecidable _)
    have h1 := sp_symHole_loc_an_sub_of_write hread hwrite p (fun C w => by simp only [hdec]; exact hP C w) (fun h2 => (hdec _).mpr (himp ((hdec _).mp h2)))
    exact ⟨fun x v hx hv => let ⟨x₀, v₀, hx0, hv0⟩ := h1.1 x v (by simpa [hΩ'_eq, SymState.pushAbsList, SymState.getLocal?] using hx) ((hdec _).mpr hv); ⟨x₀, v₀, hx0, (hdec _).mp hv0⟩,
           fun u v hu hv => let ⟨u₀, v₀, hu0, hv0⟩ := h1.2 u v (by simpa [hΩ'_eq, SymState.pushAbsList, SymState.getAnon?] using hu) ((hdec _).mpr hv); ⟨u₀, v₀, hu0, (hdec _).mp hv0⟩⟩
  have hsb_rev : ∀ σ_b, Ω'.containsSymB σ_b → Ω.containsSymB σ_b := fun σ_b hc => by
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hb⟩
    · obtain ⟨x₀, v₀, hx0, hv0⟩ := (sp_symHole_loc_an_sub_of_write hread hwrite (SymVal.containsSymB σ_b) (sp_containsSymB_plug_iff σ_b) (hsym_sub.2.2.2.2 σ_b)).1 x v (by simpa [hΩ'_eq, SymState.pushAbsList, SymState.getLocal?] using hx) hv
      exact Or.inl ⟨x₀, v₀, hx0, hv0⟩
    · obtain ⟨u₀, v₀, hu0, hv0⟩ := (sp_symHole_loc_an_sub_of_write hread hwrite (SymVal.containsSymB σ_b) (sp_containsSymB_plug_iff σ_b) (hsym_sub.2.2.2.2 σ_b)).2 u v (by simpa [hΩ'_eq, SymState.pushAbsList, SymState.getAnon?] using hu) hv
      exact Or.inr (Or.inl ⟨u₀, v₀, hu0, hv0⟩)
    · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB
      rcases hB with hB0 | hBA; exact Or.inr (Or.inr ⟨B, hB0, hb⟩); rw [hAs_no_sb B hBA σ_b] at hb; cases hb
  exact
    { staticSigValid := fun g e hs => by simpa [SymState.getStaticLoan?, hstat_eq] using hcoh.staticSigValid g e hs
      staticLoansWf := by simpa only [hstat_eq] using hcoh.staticLoansWf
      symCoherent := fun σ τ hc => by
        have hc0 : SymStateContainsEnvSymTy Ω σ τ := by
          rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, ⟨ℓ, w, hm, hw⟩ | ⟨ℓ, sn, hm, hw⟩⟩
          · obtain ⟨x₀, v₀, hx0, hv0⟩ := (hloc_an_prop _ (sp_hasSymTy_plug_iff σ τ) (hsym_sub.1 σ τ)).1 x v hx hv; exact Or.inl ⟨x₀, v₀, hx0, hv0⟩
          · obtain ⟨u₀, v₀, hu0, hv0⟩ := (hloc_an_prop _ (sp_hasSymTy_plug_iff σ τ) (hsym_sub.1 σ τ)).2 u v hu hv; exact Or.inr (Or.inl ⟨u₀, v₀, hu0, hv0⟩)
          · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB; rcases hB with hB0 | hBA
            exact Or.inr (Or.inr ⟨B, hB0, Or.inl ⟨ℓ, w, hm, hw⟩⟩)
            exact absurd ⟨ℓ, w, hm, hw⟩ (hAs_no_sym B hBA σ τ).1
          · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB; rcases hB with hB0 | hBA
            exact Or.inr (Or.inr ⟨B, hB0, Or.inr ⟨ℓ, sn, hm, hw⟩⟩)
            exact absurd ⟨ℓ, sn, hm, hw⟩ (hAs_no_sym B hBA σ τ).2
        rcases hcoh.symCoherent σ τ hc0 with
          ⟨H, hr, ah, al, hb, hget, hrel⟩ | ⟨el, len, H, hr, ah, asl, aarr, hτ, hb, hsl, harr, hl, hcast, hrel⟩
        · exact Or.inl ⟨H, hr, ah, al, hb, hvals'.symm ▸ hget, hrel⟩
        · exact Or.inr ⟨el, len, H, hr, ah, asl, aarr, hτ, hb, hvals'.symm ▸ hsl, hvals'.symm ▸ harr, hl, hcast, hrel⟩
      symBCoherent := fun σ τ hc => by
        have hc0 : SymStateContainsEnvSymBTy Ω σ τ := by
          rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, ⟨ℓ, w, hm, hw⟩ | ⟨ℓ, sn, hm, hw⟩⟩
          · obtain ⟨x₀, v₀, hx0, hv0⟩ := (hloc_an_prop _ (sp_hasSymBTy_plug_iff σ τ) (hsym_sub.2.1 σ τ)).1 x v hx hv; exact Or.inl ⟨x₀, v₀, hx0, hv0⟩
          · obtain ⟨u₀, v₀, hu0, hv0⟩ := (hloc_an_prop _ (sp_hasSymBTy_plug_iff σ τ) (hsym_sub.2.1 σ τ)).2 u v hu hv; exact Or.inr (Or.inl ⟨u₀, v₀, hu0, hv0⟩)
          · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB; rcases hB with hB0 | hBA
            exact Or.inr (Or.inr ⟨B, hB0, Or.inl ⟨ℓ, w, hm, hw⟩⟩)
            have := hAs_no_sb B hBA σ; simp [RegionAbs.containsSymB] at this; exact absurd (os_containsSymB_of_symValContains hw) (by simpa [AbsProjEntry.containsSymB] using this _ hm)
          · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB; rcases hB with hB0 | hBA
            exact Or.inr (Or.inr ⟨B, hB0, Or.inr ⟨ℓ, sn, hm, hw⟩⟩)
            have := hAs_no_sb B hBA σ; simp [RegionAbs.containsSymB] at this; exact absurd (os_containsSymB_of_symValContains hw) (by simpa [AbsProjEntry.containsSymB] using this _ hm)
        rcases hcoh.symBCoherent σ τ hc0 with
          ⟨e_b, a_l1, heq, hget, heq_orig, hv, hev0⟩ | ⟨el, len, e_b, asl, aarr, heq, rfl, heq_orig, hget, hsl, harr, hl, hcast, hev0⟩
        · exact Or.inl ⟨e_b, a_l1, heq, hget, heq_orig, hvals'.symm ▸ hv, hev_ghost hev0⟩
        · exact Or.inr ⟨el, len, e_b, asl, aarr, heq, rfl, heq_orig, hget, hvals'.symm ▸ hsl, hvals'.symm ▸ harr, hl, hcast, hev_ghost hev0⟩
      symBPlainSymCoherent := fun σ_b e_b σ τ₀ hc hg hmem => hcoh.symBPlainSymCoherent σ_b e_b σ τ₀ (hsb_rev σ_b hc) hg hmem
      symBInnerCoherent := fun σ_b e_b hc hg =>
        sp_symBInnerCoherent_congr_findLoanShr (by simp [SymState.withGhostStaticLoans, hstat_eq]) hfind_ghost _ _ _
          (hcoh.symBInnerCoherent σ_b e_b (hsb_rev σ_b hc) hg)
      pinCoherent := fun ℓ_r sn H a w u ⟨h', hr'⟩ hp => by
        have hr1 : h'.read? Ω₁ = some (.loanShr ℓ_r sn) := by
          cases h' <;> simpa [SymHole.read?, hΩ'_eq, SymState.pushAbsList, SymState.getLocal?, SymState.getAnon?] using hr'
        by_cases he : ℓ_r = ℓ_new
        · subst he; simp only [beq_self_eq_true, ↓reduceIte] at hp; exact hpin_new sn H a w u ⟨h', hr1⟩ hp
        · obtain ⟨h₀, sn₀, hr₀⟩ := (hshr_sub ℓ_r ⟨h', sn, hr1⟩).resolve_left he
          have hro : ∃ h_b : SymHole, h_b.read? Ω = some (.loanShr ℓ_r sn) := by
            obtain ⟨h_b, _, hr_b, rfl⟩ := sp_symHoleHosted_write_aux (sp_containsLoanShrSnap ℓ_r sn) (fun z => z = .loanShr ℓ_r sn)
              hread hwrite (fun _ _ _ heq hex => by subst heq; rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex; exact sp_containsLoanShrSnap_plug_of_val ℓ_r sn _ _ (by simp [sp_containsLoanShrSnap]))
              (fun C_w hctx hc => by
                have hnc : C_w.insideLoanShr = false := by rw [← hctx]; cases h <;> exact hns
                rw [sp_containsLoanShrSnap_plug ℓ_r sn C_w w_new hnc] at hc
                rw [sp_containsLoanShrSnap_plug ℓ_r sn C_w w_old hnc]
                rcases Bool.or_eq_true_iff.mp hc with hw | hc'
                · obtain ⟨Cw, hexw⟩ := sp_exists_extract?_loanShrSnap ℓ_r sn w_new hw
                  have hfd : (findLoanShr? Ω ℓ_r).isSome = true := by
                    rcases h₀ with ⟨x, C⟩ | ⟨u, C⟩
                    · simp [SymHole.read?] at hr₀; cases hx : Ω.getLocal? x <;> simp [hx] at hr₀
                      rename_i s; cases s <;> simp at hr₀
                      have hs := sp_findLoanShrInVal?_isSome ℓ_r _ (containsLoanShr_of_extract C _ sn₀ hr₀)
                      unfold findLoanShr?; split; { rfl }
                      rename_i hnone
                      have h1 := List.findSome?_eq_none_iff.mp hnone (x, .live _) ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx)
                      obtain ⟨C₁, hC₁⟩ := Option.isSome_iff_exists.mp hs; simp [hx, hC₁] at h1
                    · simp [SymHole.read?] at hr₀; cases hu : Ω.getAnon? u <;> simp [hu] at hr₀
                      have hs := sp_findLoanShrInVal?_isSome ℓ_r _ (containsLoanShr_of_extract C _ sn₀ hr₀)
                      unfold findLoanShr?; split; { rfl }; split; { rfl }
                      rename_i hnone
                      have h2 := List.findSome?_eq_none_iff.mp hnone (u, _) ((Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu)
                      obtain ⟨C₁, hC₁⟩ := Option.isSome_iff_exists.mp hs; simp [hu, hC₁] at h2
                  obtain ⟨C₀, hex₀⟩ := hlook_rev ℓ_r sn hfd ⟨Cw, hexw⟩
                  rw [SymValCtx.extract?_eq_some_iff] at hex₀; rw [hex₀]
                  exact Bool.or_eq_true_iff.mpr (Or.inl (sp_containsLoanShrSnap_plug_of_val ℓ_r sn C₀ (.loanShr ℓ_r sn) (by simp [sp_containsLoanShrSnap])))
                · exact Bool.or_eq_true_iff.mpr (Or.inr hc'))
              (fun z hz => by obtain ⟨C, hex⟩ := sp_exists_extract?_loanShrSnap ℓ_r sn z hz; exact ⟨C, .loanShr ℓ_r sn, hex, rfl⟩)
              h' (.loanShr ℓ_r sn) hr1 rfl
            exact ⟨h_b, hr_b⟩
          obtain ⟨h_b, hrb⟩ := hro
          have hsn_eq : sn = sn₀ := sp_uniqueLoanShr_readTarget hwf.partialWF.uniqueLoanDefs (t₁ := .symHole h_b) (t₂ := .symHole h₀) rfl rfl hrb hr₀
          subst hsn_eq; unfold ShrLoanPin.Pins at hp; simp only [beq_false_of_ne he, Bool.false_eq_true, ↓reduceIte, hpin_old ℓ_r he ⟨h₀, sn, hr₀⟩] at hp
          obtain ⟨τ_s, hres_s, a_l1, hbr_s, hev_s⟩ := hcoh.pinCoherent ℓ_r sn H a w u ⟨h₀, hr₀⟩ hp
          exact ⟨τ_s, hres_s, a_l1, hbr_s, hev hev_s⟩
      sglobCoherent := fun gid entry hg => by
        obtain ⟨eg, hsym, hs1, hs2, hsL, hbr⟩ := hcoh.sglobCoherent gid entry hg
        have hne : eg.staticLoan ≠ ℓ_new := fun he => hfreshLoan (he ▸ hs2 ▸ Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr ⟨_, (hcoh.staticSigValid gid entry hg).1⟩))))
        exact ⟨eg, hsym, hs1, hs2, by simp [beq_false_of_ne hne, hsL], hbr⟩
      shrLoanSnapEval := fun ℓ ty_b τ hor heq hcar => by
        have hor0 : (∃ (x : LocalId), ∃ (v : SymVal), Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
            (∃ (u : LLBC.Unnamed), ∃ (v : SymVal), Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
            (∃ B : RegionAbs, B ∈ Ω.abs ∧ ((.borrowShr ℓ ty_b ∈ B.entries) ∨
              (∃ (ℓ' : LLBC.Loan), ∃ (v : SymVal), .loanShr ℓ' v ∈ B.entries ∧ symValContainsBorrowShrTy ℓ ty_b v) ∨
              (∃ (ℓ' : LLBC.Loan), ∃ (v : SymVal), .borrowMut ℓ' v ∈ B.entries ∧ symValContainsBorrowShrTy ℓ ty_b v))) := by
          rcases hor with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hbs | ⟨ℓ', v, hls, hv⟩ | ⟨ℓ', v, hbm, hv⟩⟩
          · obtain ⟨x₀, v₀, hx0, hv0⟩ := (hloc_an_prop _ (sp_hasBorrowShrTy_plug_iff ℓ ty_b) (hsym_sub.2.2.1 ℓ ty_b)).1 x v hx hv
            exact Or.inl ⟨x₀, v₀, hx0, hv0⟩
          · obtain ⟨u₀, v₀, hu0, hv0⟩ := (hloc_an_prop _ (sp_hasBorrowShrTy_plug_iff ℓ ty_b) (hsym_sub.2.2.1 ℓ ty_b)).2 u v hu hv
            exact Or.inr (Or.inl ⟨u₀, v₀, hu0, hv0⟩)
          · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB
            rcases hB with hB0 | hBA; exact Or.inr (Or.inr ⟨B, hB0, Or.inl hbs⟩)
            exact absurd rfl ((hAs_no_bs B hBA _ hbs ℓ ty_b).1)
          · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB
            rcases hB with hB0 | hBA; exact Or.inr (Or.inr ⟨B, hB0, Or.inr (Or.inl ⟨ℓ', v, hls, hv⟩)⟩)
            exact absurd hv ((hAs_no_bs_any B hBA _ hls ℓ' ℓ ty_b).2 v rfl)
          · simp only [hΩ'_eq, SymState.pushAbsList, heq_abs, List.mem_append] at hB
            rcases hB with hB0 | hBA; exact Or.inr (Or.inr ⟨B, hB0, Or.inr (Or.inr ⟨ℓ', v, hbm, hv⟩)⟩)
            exact absurd hv ((hAs_no_bs_any B hBA _ hbm ℓ' ℓ ty_b).1 v rfl)
        rcases hcoh.shrLoanSnapEval ℓ ty_b τ hor0 heq hcar with
          ⟨t₀, snap, hf0, ht0, hr0, a_sn, hev0⟩ | hsg | ⟨ty_s, a_st, hst, hng, hget, heq_s, hcar_s⟩
        · obtain ⟨t', hf', ht', hr'⟩ := hfind ℓ t₀ snap hf0 ht0 hr0
          exact Or.inl ⟨t', snap, hf', ht', hr', a_sn, hev hev0⟩
        · exact Or.inr (Or.inl hsg)
        · exact Or.inr (Or.inr ⟨ty_s, a_st, by simpa [SymState.getStaticLoan?, hstat_eq] using hst, hng, hvals'.symm ▸ hget, heq_s, hcar_s⟩)
      resLoanSnapEval := fun ℓ ty_b τ hor heq hcar => by
        have hor0 : (∃ (x : LocalId), ∃ (v : SymVal), Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowResTy ℓ ty_b v) ∨
            (∃ (u : LLBC.Unnamed), ∃ (v : SymVal), Ω.getAnon? u = some v ∧ symValContainsBorrowResTy ℓ ty_b v) := by
          rcases hor with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
          · obtain ⟨x₀, v₀, hx0, hv0⟩ := (hloc_an_prop _ (sp_hasBorrowResTy_plug_iff ℓ ty_b) (hsym_sub.2.2.2.1 ℓ ty_b)).1 x v hx hv
            exact Or.inl ⟨x₀, v₀, hx0, hv0⟩
          · obtain ⟨u₀, v₀, hu0, hv0⟩ := (hloc_an_prop _ (sp_hasBorrowResTy_plug_iff ℓ ty_b) (hsym_sub.2.2.2.1 ℓ ty_b)).2 u v hu hv
            exact Or.inr ⟨u₀, v₀, hu0, hv0⟩
        obtain ⟨t₀, snap, hf0, ht0, hr0, a_sn, hev0⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hor0 heq hcar
        obtain ⟨t', hf', ht', hr'⟩ := hfind ℓ t₀ snap hf0 ht0 hr0
        exact ⟨t', snap, hf', ht', hr', a_sn, hev hev0⟩ }

theorem sp_ne_of_loanFresh {Ω : SymState} {ℓ ℓ_new : LLBC.Loan}
    (hf : Ω.LoanFresh ℓ_new) (hm : ℓ ∈ Ω.allLoans) : ℓ ≠ ℓ_new :=
  fun h => hf ((mem_allLoans_iff_containsLoan Ω ℓ_new).mp (h ▸ hm))

private theorem sp_containsBorrowShr_false_no_leaf {v : SymVal} {ℓ : LLBC.Loan}
    (h : v.containsBorrowShr ℓ = false) : ¬ symValContainsBorrowShrLeaf ℓ v := fun hm => by
  induction hm with
  | borrowShr => simp [SymVal.containsBorrowShr] at h
  | box _ ih | borrowMut _ ih | loanShr _ ih => exact ih (by simpa [SymVal.containsBorrowShr] using h)
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    rw [SymVal.containsBorrowShr, List.any_eq_false] at h
    exact ih (Bool.eq_false_iff.mpr fun ht => h ⟨_, hm⟩ (List.mem_attach _ _) ht)

theorem sp_extRootLoanMapInj_fresh_write {ext : ExtSigEnv} {sglob : StaticGlobalEnv T GF Eff pc}
    {Ω Ω₁ Ω' : SymState} {h : SymHole} {w_new : SymVal} {L : LLBC.Loan → LLBC.Loan} (ℓ_new ℓ_phys : LLBC.Loan)
    (hinj : ExtRootLoanMapInj ext Ω sglob L) (hwrite : h.write? Ω w_new = some Ω₁)
    (hfreshLoan : Ω.LoanFresh ℓ_new) (hΩ'_st : Ω'.staticLoans = Ω₁.staticLoans)
    (hsub_cbm_abs : ∀ B ∈ Ω'.abs, ∀ ℓ, B.containsBorrowMut ℓ = true → ℓ = ℓ_new ∨ ∃ B0 ∈ Ω.abs, B0.containsBorrowMut ℓ = true)
    (hsub_absShr : ∀ ℓ, AbsHostedLoanShr Ω' ℓ → AbsHostedLoanShr Ω ℓ)
    (hnot_used : ∀ ℓ ∈ Ω.allLoans, L ℓ ≠ ℓ_phys)
    (hfr_sg : ∀ e ∈ sglob.entries, ℓ_phys ≠ e.staticLoan)
    (hshr_sub : ∀ ℓ, SymHoleHostedLoanShr Ω' ℓ → ℓ = ℓ_new ∨ SymHoleHostedLoanShr Ω ℓ)
    (hmut_sub : ∀ ℓ, SymHoleHostedLoanMut Ω' ℓ → ℓ = ℓ_new ∨ SymHoleHostedLoanMut Ω ℓ)
    (hbm_loc_an : ∀ ℓ, (∃ x v, Ω'.getLocal? x = some (.live v) ∧ v.containsBorrowMut ℓ = true) ∨
        (∃ u v, Ω'.getAnon? u = some v ∧ v.containsBorrowMut ℓ = true) →
      ℓ = ℓ_new ∨ Ω.containsBorrowMut ℓ) :
    ExtRootLoanMapInj ext Ω' sglob (fun ℓ => if ℓ == ℓ_new then ℓ_phys else L ℓ) := by
  have hstat_eq : Ω'.staticLoans = Ω.staticLoans := hΩ'_st.trans (SymHole.write?_staticLoans_eq hwrite)
  have hmem_extR : ∀ ℓ, IsExtPhysicalRootLoan ext Ω sglob ℓ → ℓ ∈ Ω.allLoans := fun ℓ hr => by
    rcases hr with ⟨h_s, _, hrs⟩ | ⟨_, _, _, hst⟩ | ⟨h_m, _, hrm⟩ | ⟨_, hbm⟩
    · exact sp_mem_allLoans_of_read?_loan hrs (by simp [SymVal.containsLoan])
    · exact (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inl hst)))
    · exact sp_mem_allLoans_of_read?_loan hrm (by simp [SymVal.containsLoan])
    · refine (mem_allLoans_iff_containsLoan Ω ℓ).mpr ?_
      rcases hbm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hb⟩
      · exact Or.inl ⟨x, v, hx, SymVal.containsLoan_of_containsBorrowMut hv⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, SymVal.containsLoan_of_containsBorrowMut hv⟩)
      · obtain ⟨e, he, hc⟩ := List.any_eq_true.mp hb
        refine Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
        cases e with
        | borrowMut _ _ =>
          simp only [AbsProjEntry.containsBorrowMut, AbsProjEntry.containsLoan, Bool.or_eq_true] at hc ⊢
          exact hc.imp id SymVal.containsLoan_of_containsBorrowMut
        | loanShr _ _ =>
          simp only [AbsProjEntry.containsBorrowMut, AbsProjEntry.containsLoan, Bool.or_eq_true] at hc ⊢
          exact Or.inr (SymVal.containsLoan_of_containsBorrowMut hc)
        | _ => simp [AbsProjEntry.containsBorrowMut] at hc
  have hmem_abs : ∀ ℓ, AbsHostedLoanShr Ω ℓ → ℓ ∈ Ω.allLoans := fun ℓ ⟨A, hA, sn, hs⟩ =>
    (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ sn, hs, by simp [AbsProjEntry.containsLoan]⟩⟩)))
  have hsub_extMut : ∀ ℓ, ExtMutInState ext Ω' ℓ → ℓ = ℓ_new ∨ ExtMutInState ext Ω ℓ := fun ℓ ⟨hext, hbm⟩ => by
    rcases hbm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hb⟩
    · exact (hbm_loc_an ℓ (Or.inl ⟨x, v, hx, hv⟩)).imp id fun hm => ⟨hext, hm⟩
    · exact (hbm_loc_an ℓ (Or.inr ⟨u, v, hu, hv⟩)).imp id fun hm => ⟨hext, hm⟩
    · rcases hsub_cbm_abs B hB ℓ hb with rfl | ⟨B0, hB0, hb0⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hext, Or.inr (Or.inr ⟨B0, hB0, hb0⟩)⟩
  refine hinj.fresh_root_update ℓ_new ℓ_phys
    (fun hr => sp_ne_of_loanFresh hfreshLoan (hmem_extR ℓ_new hr) rfl)
    (fun ha => sp_ne_of_loanFresh hfreshLoan (hmem_abs ℓ_new ha) rfl)
    (fun ⟨_, ha'⟩ => sp_ne_of_loanFresh hfreshLoan (hmem_abs ℓ_new (hsub_absShr ℓ_new ha')) rfl)
    (fun ty hst => hfreshLoan (Or.inr (Or.inr (Or.inl (by
      have h0 : Ω.getStaticLoan? ℓ_new = some ty := by simpa [SymState.getStaticLoan?, hstat_eq] using hst
      simp [h0])))))
    (fun ℓ hr => hnot_used ℓ (hmem_extR ℓ hr))
    (fun ℓ ha => hnot_used ℓ (hmem_abs ℓ ha))
    hfr_sg
    (fun (ℓ : LLBC.Loan) (hr : IsExtPhysicalRootLoan ext Ω' sglob ℓ) => by
      rcases hr with hs | ⟨e, he, heq, hst⟩ | hm | hx
      · exact (hshr_sub ℓ hs).imp id Or.inl
      · exact Or.inr (Or.inr (Or.inl ⟨e, he, heq, by simpa [SymState.getStaticLoan?, hstat_eq] using hst⟩))
      · exact (hmut_sub ℓ hm).imp id (fun h => Or.inr (Or.inr (Or.inl h)))
      · exact (hsub_extMut ℓ hx).imp id (fun h => Or.inr (Or.inr (Or.inr h))))
    (fun (ℓ : LLBC.Loan) (hns : SymHoleHostedLoanShr Ω' ℓ ∨ SymHoleHostedLoanMut Ω' ℓ ∨ ExtMutInState ext Ω' ℓ) => by
      rcases hns with hs | hm | hx
      · exact (hshr_sub ℓ hs).imp id Or.inl
      · exact (hmut_sub ℓ hm).imp id (fun h => Or.inr (Or.inl h))
      · exact (hsub_extMut ℓ hx).imp id (fun h => Or.inr (Or.inr h)))
    hshr_sub (fun ℓ ha => Or.inr (hsub_absShr ℓ ha))
    (fun _ _ ty h => by simpa [SymState.getStaticLoan?, hstat_eq] using h)

theorem sp_symStateContainsBorrowShr_write_pushAbs {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal}
    (As : List RegionAbs) (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (h_fwd : ∀ ℓ_r, symValContainsBorrowShrLeaf ℓ_r w_new → symValContainsBorrowShrLeaf ℓ_r w_old)
    (h_rev : ∀ ℓ_r, symValContainsBorrowShrLeaf ℓ_r w_old → symValContainsBorrowShrLeaf ℓ_r w_new)
    (h_As : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ ℓ_r, e.containsBorrowShr ℓ_r = false) :
    ∀ ℓ_r, SymStateContainsBorrowShr (Ω₁.pushAbsList As) ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r := fun ℓ_r => by
  have heq_abs := SymHole.write?_abs_eq hwrite
  let p : SymVal → Bool := fun z => @decide (symValContainsBorrowShrLeaf ℓ_r z) (Classical.propDecidable _)
  have hp : ∀ z, p z = true ↔ symValContainsBorrowShrLeaf ℓ_r z := fun z => @decide_eq_true_iff _ (Classical.propDecidable _)
  have h_loc := sp_symHole_loc_an_sub_of_write hread hwrite p (fun C w => by simp only [hp]; exact sp_hasBorrowShrLeaf_plug_iff ℓ_r C w)
  constructor <;> rintro (⟨x, vx, hx, hv⟩ | ⟨u, vu, hu, hv⟩ | ⟨B, hB, en, hen, hm⟩)
  · obtain ⟨x₀, v₀, hx0, hv0⟩ := (h_loc (fun hc => (hp _).mpr (h_fwd ℓ_r ((hp _).mp hc)))).1 x vx hx ((hp _).mpr hv)
    exact Or.inl ⟨x₀, v₀, hx0, (hp _).mp hv0⟩
  · obtain ⟨u₀, v₀, hu0, hv0⟩ := (h_loc (fun hc => (hp _).mpr (h_fwd ℓ_r ((hp _).mp hc)))).2 u vu hu ((hp _).mpr hv)
    exact Or.inr (Or.inl ⟨u₀, v₀, hu0, (hp _).mp hv0⟩)
  · simp only [SymState.pushAbsList, heq_abs, List.mem_append] at hB
    rcases hB with hB0 | hBA
    · exact Or.inr (Or.inr ⟨B, hB0, en, hen, hm⟩)
    · exfalso; have hc := h_As B hBA en hen ℓ_r
      cases en with
      | borrowShr _ _ => simp [AbsProjEntry.containsBorrowShr] at hc hm; exact absurd hm hc
      | borrowMut _ _ | loanShr _ _ =>
        simp only [AbsProjEntry.containsBorrowShr] at hc
        exact sp_containsBorrowShr_false_no_leaf hc hm
      | _ => simp at hm
  · cases h with
    | anonHole _ _ =>
      exact Or.inl ⟨x, vx, by rw [SymState.getLocal?_pushAbsList, SymHole.write?_locals_eq_of_anon hwrite]; exact hx, hv⟩
    | localHole x' C =>
      by_cases hxx : x = x'
      · subst hxx; simp only [SymHole.read?] at hread; cases hx0 : Ω.getLocal? x <;> simp [hx0] at hread; rename_i s0; cases s0 <;> simp at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        rw [hx] at hx0; cases hx0; simp only [SymHole.write?, hx, SymValCtx.extract?_plug] at hwrite; cases hwrite
        rw [sp_hasBorrowShrLeaf_plug_iff] at hv
        refine Or.inl ⟨x, C.plug w_new, ?_, (sp_hasBorrowShrLeaf_plug_iff ℓ_r C w_new).mpr (hv.imp (h_rev ℓ_r) id)⟩
        change (Ω.setLocal x (.live (C.plug w_new))).getLocal? x = _
        exact SymState.getLocal?_setLocal_self Ω x (.live (C.plug w_new))
      · refine Or.inl ⟨x, vx, ?_, hv⟩
        simp only [SymHole.write?] at hwrite; cases hx' : Ω.getLocal? x' <;> simp [hx'] at hwrite; rename_i s'; cases s' <;> simp at hwrite; rcases hwrite with ⟨_, rfl⟩
        change (Ω.setLocal x' _).getLocal? x = _
        rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxx)]; exact hx
  · cases h with
    | localHole _ _ =>
      exact Or.inr (Or.inl ⟨u, vu, by rw [SymState.getAnon?_pushAbsList, SymHole.write?_anons_eq_of_local hwrite]; exact hu, hv⟩)
    | anonHole u' C =>
      by_cases huu : u = u'
      · subst huu; simp only [SymHole.read?] at hread; cases hu0 : Ω.getAnon? u <;> simp [hu0] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        rw [hu] at hu0; cases hu0; simp only [SymHole.write?, hu, SymValCtx.extract?_plug] at hwrite; cases hwrite
        rw [sp_hasBorrowShrLeaf_plug_iff] at hv
        refine Or.inr (Or.inl ⟨u, C.plug w_new, ?_, (sp_hasBorrowShrLeaf_plug_iff ℓ_r C w_new).mpr (hv.imp (h_rev ℓ_r) id)⟩)
        change (Ω.setAnon u (C.plug w_new)).getAnon? u = _
        exact SymState.getAnon?_setAnon_self Ω u (C.plug w_new)
      · refine Or.inr (Or.inl ⟨u, vu, ?_, hv⟩)
        simp only [SymHole.write?] at hwrite; cases hu' : Ω.getAnon? u' <;> simp [hu'] at hwrite; rcases hwrite with ⟨_, rfl⟩
        change (Ω.setAnon u' _).getAnon? u = _
        rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)]; exact hu
  · exact Or.inr (Or.inr ⟨B, by simp [SymState.pushAbsList, heq_abs, hB], en, hen, hm⟩)

omit [LLBCBaseGS GF] in
theorem sp_reborrow_unsize_base {ctx : PolyTyCtx Eff krate fd}
    {Ω Ω₁ : SymState} {slotRes : SlotResMap ctx GF} {L L' : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {ℓ₀ ℓ_new : LLBC.Loan} {entries : List AbsProjEntry} {aid : AbsId} {regions : List RegionVar}
    (hfreshLoan : Ω.LoanFresh ℓ_new) (hℓ₀_mem : ℓ₀ ∈ Ω.allLoans) (_heq_abs : Ω₁.abs = Ω.abs)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ) (hL_new : L' ℓ_new = L ℓ₀)
    (_hsr_eq : ∀ τ a, (if BackSlotKey.loan ℓ_new == .loan ℓ_new then slotRes (.loan ℓ₀) τ a else slotRes (.loan ℓ_new) τ a) = slotRes (.loan ℓ₀) τ a)
    (hall_loans_sub : ∀ ℓ ∈ (Ω₁.pushAbs { id := aid, regions, entries }).allLoans, ℓ = ℓ_new ∨ ℓ ∈ Ω.allLoans)
    (hhas_arr_sub : ∀ ℓ_a e_a l_a, hasLoanMutAt (Ω₁.pushAbs { id := aid, regions, entries }) ℓ_a (.array e_a l_a) →
      ∃ ℓ₀_a e₀_a, hasLoanMutAt Ω ℓ₀_a (.array e₀_a l_a) ∧ L' ℓ_a = L ℓ₀_a)
    (huns : UnsizeReadyInv ctx slotRes L U Ω) :
    let Ω' := Ω₁.pushAbs { id := aid, regions, entries }
    let slotRes' : SlotResMap ctx GF := fun k τ a => if k == .loan ℓ_new then slotRes (.loan ℓ₀) τ a else slotRes k τ a
    SlotResSliceArrayReady ctx slotRes' L' U
      (fun ℓ => ℓ ∈ Ω'.allLoans ∧ ∃ ℓ_arr e_arr len_arr, hasLoanMutAt Ω' ℓ_arr (.array e_arr len_arr) ∧ L' ℓ = L' ℓ_arr) ∧
    (∀ ℓ_arr e_arr len_arr, ℓ_arr ≠ ℓ_new → hasLoanMutAt Ω ℓ_arr (.array e_arr len_arr) → U (L' ℓ_arr) = none →
      ∀ B ∈ Ω.abs,
        (∀ ℓ' ty' e_sl, .loanMut ℓ' ty' ∈ B.entries → ovsStripPatternsCore ty' = .slice e_sl → L' ℓ' ≠ L' ℓ_arr) ∧
        (∀ ℓ' v' τ' e_sl, .borrowMut ℓ' v' ∈ B.entries → v'.absBorrowMutPointeeTy? = some τ' → ovsStripPatternsCore τ' = .slice e_sl → L' ℓ' ≠ L' ℓ_arr)) := by
  intro Ω' slotRes'; refine ⟨fun ℓ e₁ e₂ len ⟨hact, ℓ_a, e_a, l_a, hm_a, heqL⟩ hU heq her a₁ a₂ hlen hcast => ?_, fun ℓ_arr e_arr len_arr hne hm0 hU B hB0 => ?_⟩
  · obtain ⟨ℓ₀_a, e₀_a, hm0_a, hLa0⟩ := hhas_arr_sub ℓ_a e_a l_a hm_a
    rcases hall_loans_sub ℓ hact with rfl | h0
    · by_cases he0 : ℓ₀ = ℓ
      · subst he0; exact absurd (sp_ne_of_loanFresh hfreshLoan hℓ₀_mem) (fun h => h rfl)
      · rw [hL_new] at hU
        have heq0 : L ℓ₀ = L ℓ₀_a := hL_new.symm.trans (heqL.trans hLa0)
        simpa only [slotRes', beq_self_eq_true, ↓reduceIte] using
          huns.1 ℓ₀ e₁ e₂ len ⟨hℓ₀_mem, ℓ₀_a, e₀_a, l_a, hm0_a, heq0⟩ hU heq her a₁ a₂ hlen hcast
    · have hne : ℓ ≠ ℓ_new := sp_ne_of_loanFresh hfreshLoan h0
      rw [hL_ne ℓ hne] at hU
      have heq0 : L ℓ = L ℓ₀_a := (hL_ne ℓ hne).symm.trans (heqL.trans hLa0)
      have hbk : (BackSlotKey.loan ℓ == .loan ℓ_new) = false := beq_false_of_ne fun h => hne (by cases h; rfl)
      simpa only [slotRes', hbk, Bool.false_eq_true, ↓reduceIte] using
        huns.1 ℓ e₁ e₂ len ⟨h0, ℓ₀_a, e₀_a, l_a, hm0_a, heq0⟩ hU heq her a₁ a₂ hlen hcast
  · rw [hL_ne ℓ_arr hne] at hU ⊢
    refine ⟨fun ℓ' ty' e_sl hm' hsl => ?_, fun ℓ' v' τ' e_sl hm' hpt hsl => ?_⟩
    · have hne' : ℓ' ≠ ℓ_new := fun h => hfreshLoan (h ▸ Or.inr (Or.inr (Or.inr ⟨B, hB0, List.any_eq_true.mpr ⟨_, hm', by simp [AbsProjEntry.containsLoan]⟩⟩)))
      rw [hL_ne ℓ' hne']; exact (huns.2.1 ℓ_arr e_arr len_arr hm0 hU B hB0).1 ℓ' ty' e_sl hm' hsl
    · have hne' : ℓ' ≠ ℓ_new := fun h => hfreshLoan (h ▸ Or.inr (Or.inr (Or.inr ⟨B, hB0, List.any_eq_true.mpr ⟨_, hm', by simp [AbsProjEntry.containsLoan]⟩⟩)))
      rw [hL_ne ℓ' hne']; exact (huns.2.1 ℓ_arr e_arr len_arr hm0 hU B hB0).2 ℓ' v' τ' e_sl hm' hpt hsl

theorem sp_hasLoanMutAt_plug_iff (ℓ : LLBC.Loan) (τ : SymTy) :
    ∀ (C : SymValCtx) (w : SymVal), SymValHasLoanMutAt ℓ τ (C.plug w) ↔ SymValHasLoanMutAt ℓ τ w ∨ SymValHasLoanMutAt ℓ τ (C.plug (.bool false)) := by
  have hl : ∀ (pre post : List SymVal) (C : SymValCtx) (w : SymVal),
      (SymValHasLoanMutAt ℓ τ (C.plug w) ↔ SymValHasLoanMutAt ℓ τ w ∨ SymValHasLoanMutAt ℓ τ (C.plug (.bool false))) →
      ((∃ f ∈ pre ++ C.plug w :: post, SymValHasLoanMutAt ℓ τ f) ↔
        SymValHasLoanMutAt ℓ τ w ∨ (∃ f ∈ pre ++ C.plug (.bool false) :: post, SymValHasLoanMutAt ℓ τ f)) := by
    intro pre post C w ih; simp only [List.mem_append, List.mem_cons]; constructor
    · rintro ⟨f, hp | rfl | hq, hf⟩
      · exact Or.inr ⟨f, Or.inl hp, hf⟩
      · exact (ih.mp hf).imp id fun h0 => ⟨C.plug (.bool false), Or.inr (Or.inl rfl), h0⟩
      · exact Or.inr ⟨f, Or.inr (Or.inr hq), hf⟩
    · rintro (hw | ⟨f, hp | rfl | hq, hf⟩)
      · exact ⟨C.plug w, Or.inr (Or.inl rfl), ih.mpr (Or.inl hw)⟩
      · exact ⟨f, Or.inl hp, hf⟩
      · exact ⟨C.plug w, Or.inr (Or.inl rfl), ih.mpr (Or.inr hf)⟩
      · exact ⟨f, Or.inr (Or.inr hq), hf⟩
  intro C w; induction C with
  | hole => exact ⟨fun hw => Or.inl hw, fun h => h.elim id (fun hf => by cases hf)⟩
  | box _ ih => exact ⟨fun | .box h => ih.mp h |>.imp id .box, fun h => .box (ih.mpr (h.imp id fun | .box h' => h'))⟩
  | borrowMut _ _ ih => exact ⟨fun | .borrowMut h => ih.mp h |>.imp id .borrowMut, fun h => .borrowMut (ih.mpr (h.imp id fun | .borrowMut h' => h'))⟩
  | loanShr _ _ ih => exact ⟨fun | .loanShr h => ih.mp h |>.imp id .loanShr, fun h => .loanShr (ih.mpr (h.imp id fun | .loanShr h' => h'))⟩
  | tuple pre C post ih =>
    exact ⟨fun | .tuple hm h => (hl pre post C w ih).mp ⟨_, hm, h⟩ |>.imp id fun ⟨_, hm', h'⟩ => .tuple hm' h',
           fun hor => let ⟨_, hm', h'⟩ := (hl pre post C w ih).mpr (hor.imp id fun | .tuple hm h => ⟨_, hm, h⟩); .tuple hm' h'⟩
  | variant _ _ _ pre C post ih =>
    exact ⟨fun | .variant hm h => (hl pre post C w ih).mp ⟨_, hm, h⟩ |>.imp id fun ⟨_, hm', h'⟩ => .variant hm' h',
           fun hor => let ⟨_, hm', h'⟩ := (hl pre post C w ih).mpr (hor.imp id fun | .variant hm h => ⟨_, hm, h⟩); .variant hm' h'⟩
  | array _ pre C post ih =>
    exact ⟨fun | .array hm h => (hl pre post C w ih).mp ⟨_, hm, h⟩ |>.imp id fun ⟨_, hm', h'⟩ => .array hm' h',
           fun hor => let ⟨_, hm', h'⟩ := (hl pre post C w ih).mpr (hor.imp id fun | .array hm h => ⟨_, hm, h⟩); .array hm' h'⟩
  | slice _ pre C post ih =>
    exact ⟨fun | .slice hm h => (hl pre post C w ih).mp ⟨_, hm, h⟩ |>.imp id fun ⟨_, hm', h'⟩ => .slice hm' h',
           fun hor => let ⟨_, hm', h'⟩ := (hl pre post C w ih).mpr (hor.imp id fun | .slice hm h => ⟨_, hm, h⟩); .slice hm' h'⟩

theorem sp_hasLoanMutAt_write_loc_an_sub {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁) (ℓ : LLBC.Loan) (τ : SymTy) :
    ((∃ x v, Ω₁.getLocal? x = some (.live v) ∧ SymValHasLoanMutAt ℓ τ v) ∨ (∃ u v, Ω₁.getAnon? u = some v ∧ SymValHasLoanMutAt ℓ τ v)) →
    SymValHasLoanMutAt ℓ τ w_new ∨ hasLoanMutAt Ω ℓ τ := fun hsub => by
  rcases hsub with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩
  · cases h with
    | anonHole _ _ =>
      exact Or.inr (Or.inl ⟨x, v, by rw [← SymHole.write?_locals_eq_of_anon hwrite]; exact hx, hv⟩)
    | localHole x' C =>
      by_cases hxx : x = x'
      · subst hxx; simp only [SymHole.read?] at hread; cases hx0 : Ω.getLocal? x <;> simp [hx0] at hread; rename_i s0; cases s0 <;> simp at hread
        rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread; simp only [SymHole.write?, hx0, SymValCtx.extract?_plug] at hwrite; cases hwrite
        rw [SymState.getLocal?_setLocal_self] at hx; injection hx with hx'; injection hx' with hx''; subst hx''
        rw [sp_hasLoanMutAt_plug_iff] at hv
        exact hv.imp id fun h0 => Or.inl ⟨x, C.plug w_old, hx0, (sp_hasLoanMutAt_plug_iff ℓ τ C w_old).mpr (Or.inr h0)⟩
      · simp only [SymHole.write?] at hwrite; cases hx0 : Ω.getLocal? x' <;> simp [hx0] at hwrite; rename_i s0; cases s0 <;> simp at hwrite
        rcases hwrite with ⟨_, rfl⟩
        rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxx)] at hx
        exact Or.inr (Or.inl ⟨x, v, hx, hv⟩)
  · cases h with
    | localHole _ _ =>
      exact Or.inr (Or.inr (Or.inl ⟨u, v, by rw [← SymHole.write?_anons_eq_of_local hwrite]; exact hu, hv⟩))
    | anonHole u' C =>
      by_cases huu : u = u'
      · subst huu; simp only [SymHole.read?] at hread; cases hu0 : Ω.getAnon? u <;> simp [hu0] at hread
        rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread; simp only [SymHole.write?, hu0, SymValCtx.extract?_plug] at hwrite; cases hwrite
        rw [SymState.getAnon?_setAnon_self] at hu; injection hu with hu'; subst hu'
        rw [sp_hasLoanMutAt_plug_iff] at hv
        exact hv.imp id fun h0 => Or.inr (Or.inl ⟨u, C.plug w_old, hu0, (sp_hasLoanMutAt_plug_iff ℓ τ C w_old).mpr (Or.inr h0)⟩)
      · simp only [SymHole.write?] at hwrite; cases hu0 : Ω.getAnon? u' <;> simp [hu0] at hwrite
        rcases hwrite with ⟨_, rfl⟩
        rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu
        exact Or.inr (Or.inr (Or.inl ⟨u, v, hu, hv⟩))

theorem sp_hasLoanMutAt_mem_allLoans {Ω : SymState} {ℓ : LLBC.Loan} {τ : SymTy} (hm : hasLoanMutAt Ω ℓ τ) :
    ℓ ∈ Ω.allLoans := by
  have hcl : ∀ {w : SymVal}, SymValHasLoanMutAt ℓ τ w → w.containsLoan ℓ = true := fun h => by
    induction h with
    | loanMut => simp [SymVal.containsLoan]
    | box _ ih | borrowMut _ ih | loanShr _ ih => simp [SymVal.containsLoan, ih]
    | tuple hm' _ ih | variant hm' _ ih | array hm' _ ih | slice hm' _ ih =>
      simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      exact ⟨_, hm', ih⟩
  rw [mem_allLoans_iff_containsLoan]; rcases hm with ⟨x, vx, hx, hv⟩ | ⟨u, vu, hu, hv⟩ | ⟨B, hB, e, he, hsub⟩
  · exact Or.inl ⟨x, vx, hx, hcl hv⟩
  · exact Or.inr (Or.inl ⟨u, vu, hu, hcl hv⟩)
  · refine Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
    rcases hsub with rfl | ⟨_, _, rfl, hm'⟩ | ⟨_, _, rfl, hm'⟩
    · simp [AbsProjEntry.containsLoan]
    · simp [AbsProjEntry.containsLoan, hcl hm']
    · simp [AbsProjEntry.containsLoan, hcl hm']

theorem sp_pushAbs_projCoh_of_write {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal} {A_new : RegionAbs}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hw_no_sbt : ∀ σ τ, symValContainsSymBTy σ τ w_new → symValContainsSymBTy σ τ w_old)
    (hA_no_proj : ∀ e ∈ A_new.entries, (∀ σ τ rs, e ≠ .projLoans σ τ rs ∧ e ≠ .projBorrows σ τ rs ∧ ∀ b, e ≠ .symProj σ τ rs b) ∧
      (∀ ℓ v σ τ, e = .borrowMut ℓ v → ¬ symValContainsSymBTy σ τ v) ∧ (∀ ℓ s σ τ, e = .loanShr ℓ s → ¬ symValContainsSymBTy σ τ s)) :
    ProjSlotTyCoherent Ω → ProjSlotTyCoherent (Ω₁.pushAbs A_new) := fun hproj σ r τ₁ τ₂ h1 h2 => by
  have heq_abs : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hmem : ∀ τ, SymStateProjTyAt (Ω₁.pushAbs A_new) σ r τ → SymStateProjTyAt Ω σ r τ := fun τ hp => by
    rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hr⟩
    · simp only [SymState.pushAbs, heq_abs, List.mem_append, List.mem_singleton] at hB; rcases hB with hB0 | rfl; exact Or.inl ⟨B, hB0, e, he, hm⟩
      exfalso; cases e with
      | projLoans _ _ _ => exact (hA_no_proj _ he).1 _ _ _ |>.1 rfl
      | projBorrows _ _ _ => exact (hA_no_proj _ he).1 _ _ _ |>.2.1 rfl
      | symProj _ _ _ _ => exact (hA_no_proj _ he).1 _ _ _ |>.2.2 _ rfl
      | _ => cases hm
    · refine Or.inr ⟨?_, hr⟩
      let p : SymVal → Bool := fun v => @decide (symValContainsSymBTy σ τ v) (Classical.propDecidable _)
      have hp_iff : ∀ v, p v = true ↔ symValContainsSymBTy σ τ v := fun v => @decide_eq_true_iff _ (Classical.propDecidable _)
      have hsub := sp_symHole_loc_an_sub_of_write hread hwrite p
        (fun C w => by simp only [hp_iff]; exact sp_hasSymBTy_plug_iff σ τ C w)
        (fun hw => (hp_iff _).mpr (hw_no_sbt σ τ ((hp_iff _).mp hw)))
      rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, e, he, hsub_a⟩
      · obtain ⟨x₀, v₀, hx0, hv0⟩ := hsub.1 x v hx ((hp_iff _).mpr hv); exact Or.inl ⟨x₀, v₀, hx0, (hp_iff _).mp hv0⟩
      · obtain ⟨u₀, v₀, hu0, hv0⟩ := hsub.2 u v hu ((hp_iff _).mpr hv); exact Or.inr (Or.inl ⟨u₀, v₀, hu0, (hp_iff _).mp hv0⟩)
      · simp only [SymState.pushAbs, heq_abs, List.mem_append, List.mem_singleton] at hB; rcases hB with hB0 | rfl; exact Or.inr (Or.inr ⟨B, hB0, e, he, hsub_a⟩)
        exfalso; rcases hsub_a with ⟨ℓ, v, heq, hs⟩ | ⟨ℓ, s, heq, hs⟩
        · exact (hA_no_proj e he).2.1 ℓ v σ τ heq hs
        · exact (hA_no_proj e he).2.2 ℓ s σ τ heq hs
  exact hproj σ r τ₁ τ₂ (hmem τ₁ h1) (hmem τ₂ h2)

theorem sp_allLoans_write_pushAbs_sub {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal} {A_new : RegionAbs}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁) (ℓ_new : LLBC.Loan)
    (hw_sub : ∀ ℓ, w_new.containsLoan ℓ = true → ℓ = ℓ_new ∨ w_old.containsLoan ℓ = true)
    (hA_sub : ∀ ℓ, A_new.containsLoan ℓ = true → ℓ = ℓ_new ∨ ℓ ∈ Ω.allLoans) :
    ∀ ℓ ∈ (Ω₁.pushAbs A_new).allLoans, ℓ = ℓ_new ∨ ℓ ∈ Ω.allLoans := fun ℓ hℓ => by
  rw [mem_allLoans_iff_containsLoan] at hℓ
  rcases hℓ with ⟨x, vx, hx, hv⟩ | ⟨u, vu, hu, hv⟩ | hst | ⟨B, hB, hb⟩
  · change Ω₁.getLocal? x = some (.live vx) at hx
    cases h with
    | anonHole _ _ =>
      exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, vx, by rw [← SymHole.write?_locals_eq_of_anon hwrite]; exact hx, hv⟩))
    | localHole x' C =>
      by_cases hxx : x = x'
      · subst hxx; simp only [SymHole.read?] at hread; cases hx0 : Ω.getLocal? x <;> simp [hx0] at hread; rename_i s0; cases s0 <;> simp at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        simp only [SymHole.write?, hx0, SymValCtx.extract?_plug] at hwrite; cases hwrite
        rw [SymState.getLocal?_setLocal_self] at hx; injection hx with hx'; injection hx' with hx''; subst hx''
        rw [SymVal.containsLoan_plug, Bool.or_eq_true] at hv; rcases hv with hC | hw
        · exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, C.plug w_old, hx0, by simp [SymVal.containsLoan_plug, hC]⟩))
        · exact (hw_sub ℓ hw).imp id fun h0 => (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, C.plug w_old, hx0, by simp [SymVal.containsLoan_plug, h0]⟩)
      · simp only [SymHole.write?] at hwrite; cases hx' : Ω.getLocal? x' <;> simp [hx'] at hwrite; rename_i s'; cases s' <;> simp at hwrite; rcases hwrite with ⟨_, rfl⟩
        rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hxx)] at hx
        exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, vx, hx, hv⟩))
  · change Ω₁.getAnon? u = some vu at hu
    cases h with
    | localHole _ _ =>
      exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, vu, by rw [← SymHole.write?_anons_eq_of_local hwrite]; exact hu, hv⟩)))
    | anonHole u' C =>
      by_cases huu : u = u'
      · subst huu; simp only [SymHole.read?] at hread; cases hu0 : Ω.getAnon? u <;> simp [hu0] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
        simp only [SymHole.write?, hu0, SymValCtx.extract?_plug] at hwrite; cases hwrite
        rw [SymState.getAnon?_setAnon_self] at hu; injection hu with hu'; subst hu'
        rw [SymVal.containsLoan_plug, Bool.or_eq_true] at hv; rcases hv with hC | hw
        · exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, C.plug w_old, hu0, by simp [SymVal.containsLoan_plug, hC]⟩)))
        · exact (hw_sub ℓ hw).imp id fun h0 => (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, C.plug w_old, hu0, by simp [SymVal.containsLoan_plug, h0]⟩))
      · simp only [SymHole.write?] at hwrite; cases hu' : Ω.getAnon? u' <;> simp [hu'] at hwrite; rcases hwrite with ⟨_, rfl⟩
        rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu
        exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, vu, hu, hv⟩)))
  · exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inl (by simpa [SymState.pushAbs, SymState.getStaticLoan?, SymHole.write?_staticLoans_eq hwrite] using hst)))))
  · simp only [SymState.pushAbs, SymHole.write?_abs_eq hwrite, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB0 | rfl; exact Or.inr ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨B, hB0, hb⟩)))); exact hA_sub ℓ hb

theorem sp_hasLoans_false_facts {v : SymVal} (h : v.hasLoans = false) (ℓ : LLBC.Loan) :
    v.containsLoanMut ℓ = false ∧ v.containsLoanShr ℓ = false ∧ ∀ τ, ¬ SymValHasLoanMutAt ℓ τ v := by
  have h1 : ∀ w : SymVal, w.hasLoans = false → w.containsLoanMut ℓ = false := fun w hw => by
    induction w using SymVal.ind with
    | loanMut _ _ | loanShr _ _ => simp [SymVal.hasLoans] at hw
    | box _ ih | borrowMut _ _ ih =>
      simpa [SymVal.containsLoanMut] using ih (by simpa [SymVal.hasLoans] using hw)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.hasLoans, List.any_eq_false] at hw
      rw [SymVal.containsLoanMut, List.any_eq_false]; intro ⟨f, hf⟩ _
      have hf0 : f.hasLoans = false := Bool.eq_false_iff.mpr fun ht => hw ⟨f, hf⟩ (List.mem_attach _ _) ht
      exact Bool.eq_false_iff.mp (ih f hf hf0)
    | _ => simp [SymVal.containsLoanMut]
  have h2 : ∀ w : SymVal, w.hasLoans = false → w.containsLoanShr ℓ = false := fun w hw => by
    induction w using SymVal.ind with
    | loanShr _ _ => simp [SymVal.hasLoans] at hw
    | box _ ih | borrowMut _ _ ih =>
      simpa [SymVal.containsLoanShr] using ih (by simpa [SymVal.hasLoans] using hw)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.hasLoans, List.any_eq_false] at hw
      rw [SymVal.containsLoanShr, List.any_eq_false]; intro ⟨f, hf⟩ _
      have hf0 : f.hasLoans = false := Bool.eq_false_iff.mpr fun ht => hw ⟨f, hf⟩ (List.mem_attach _ _) ht
      exact Bool.eq_false_iff.mp (ih f hf hf0)
    | _ => simp [SymVal.containsLoanShr]
  have h3 : ∀ w : SymVal, w.hasLoans = false → ∀ τ, ¬ SymValHasLoanMutAt ℓ τ w := fun w hw τ hm => by
    induction hm with
    | loanMut | loanShr _ _ => simp [SymVal.hasLoans] at hw
    | box _ ih | borrowMut _ ih => exact ih (by simpa [SymVal.hasLoans] using hw)
    | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
      rw [SymVal.hasLoans, List.any_eq_false] at hw
      exact ih (Bool.eq_false_iff.mpr fun ht => hw ⟨_, hm⟩ (List.mem_attach _ _) ht)
  exact ⟨h1 v h, h2 v h, h3 v h⟩

theorem sp_hasNoSymB_facts {v : SymVal} (h : v.hasNoSymB = true) (σ : SymId) : v.containsSymB σ = false := by
  induction v using SymVal.ind with
  | symB _ _ => simp [SymVal.hasNoSymB] at h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymVal.containsSymB] using ih (by simpa [SymVal.hasNoSymB] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    rw [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _
    have hf0 : f.hasNoSymB = true := by
      have := h ⟨f, hf⟩ (List.mem_attach _ _)
      cases hfb : f.hasNoSymB <;> simp_all
    exact Bool.eq_false_iff.mp (ih f hf hf0)
  | _ => simp [SymVal.containsSymB]

theorem sp_isPlain_facts {v : SymVal} (hp : v.isPlain = true) :
    v.hasLoans = false ∧ v.hasBorrows = false ∧ v.hasNoSymB = true ∧ v.hasResBorrow = false ∧
    (∀ ℓ, v.containsBorrowShrRes ℓ = false) ∧ (∀ σ, v.containsSymB σ = false) ∧
    (∀ ℓ, v.containsLoan ℓ = false ∧ v.containsLoanShr ℓ = false) := by
  have h1 := SymVal.isPlainOrBot_imp_hasLoans_false v (SymVal.isPlain_imp_isPlainOrBot v hp)
  have h2 := SymVal.isPlainOrBot_imp_hasBorrows_false v (SymVal.isPlain_imp_isPlainOrBot v hp)
  have hsb : ∀ w : SymVal, w.isPlain = true → w.hasNoSymB = true := fun w hw => by
    induction w using SymVal.ind with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => simp [SymVal.hasNoSymB]
    | box _ ih => simpa [SymVal.hasNoSymB] using ih (by simpa [SymVal.isPlain] using hw)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hw
      rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]; intro ⟨f, hf⟩ _
      simp [ih f hf (hw ⟨f, hf⟩)]
    | _ => simp [SymVal.isPlain] at hw
  have hres : ∀ w : SymVal, w.isPlain = true →
      w.hasResBorrow = false ∧ (∀ ℓ, w.containsBorrowShrRes ℓ = false) ∧ (∀ ℓ, w.containsLoan ℓ = false) := fun w hw => by
    induction w using SymVal.ind with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ =>
      simp [SymVal.hasResBorrow, SymVal.containsBorrowShrRes, SymVal.containsLoan]
    | box _ ih =>
      simpa [SymVal.hasResBorrow, SymVal.containsBorrowShrRes, SymVal.containsLoan] using ih (by simpa [SymVal.isPlain] using hw)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hw
      refine ⟨?_, fun ℓ => ?_, fun ℓ => ?_⟩
      · rw [SymVal.hasResBorrow, List.any_eq_false]; intro ⟨f, hf⟩ _; exact Bool.eq_false_iff.mp (ih f hf (hw ⟨f, hf⟩)).1
      · rw [SymVal.containsBorrowShrRes, List.any_eq_false]; intro ⟨f, hf⟩ _; exact Bool.eq_false_iff.mp ((ih f hf (hw ⟨f, hf⟩)).2.1 ℓ)
      · rw [SymVal.containsLoan, List.any_eq_false]; intro ⟨f, hf⟩ _; exact Bool.eq_false_iff.mp ((ih f hf (hw ⟨f, hf⟩)).2.2 ℓ)
    | _ => simp [SymVal.isPlain] at hw
  have h3 := hsb v hp; have h4 := hres v hp
  exact ⟨h1, h2, h3, h4.1, h4.2.1, fun σ => sp_hasNoSymB_facts h3 σ,
    fun ℓ => ⟨h4.2.2 ℓ, (sp_hasLoans_false_facts h1 ℓ).2.1⟩⟩

theorem sp_hasBorrows_false_no_shrLeaf {v : SymVal} (h : v.hasBorrows = false) (ℓ : LLBC.Loan) :
    ¬ symValContainsBorrowShrLeaf ℓ v := fun hm => by
  induction hm with
  | borrowShr | borrowMut _ _ => simp [SymVal.hasBorrows] at h
  | box _ ih | loanShr _ ih => exact ih (by simpa [SymVal.hasBorrows] using h)
  | tuple hm _ ih | variant hm _ ih | array hm _ ih | slice hm _ ih =>
    rw [SymVal.hasBorrows, List.any_eq_false] at h
    exact ih (Bool.eq_false_iff.mpr fun ht => h ⟨_, hm⟩ (List.mem_attach _ _) ht)

theorem sp_valSymBShrFracSum_zero_of_hasNoSymB (o : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_p : LLBC.Loan) : ∀ v : SymVal, v.hasNoSymB = true → valSymBShrFracSum o Γ_symB L ℓ_p v = 0 := by
  have hl : ∀ gs : List SymVal, (∀ g ∈ gs, valSymBShrFracSum o Γ_symB L ℓ_p g = 0) →
      valSymBShrFracSumList o Γ_symB L ℓ_p gs = 0 := fun gs hg => by
    induction gs with
    | nil => rw [valSymBShrFracSumList.eq_def]
    | cons g gs ihg => rw [valSymBShrFracSumList.eq_def]; dsimp only; rw [hg g (.head _), ihg (fun z hz => hg z (.tail _ hz)), Rat.zero_add]
  intro v hv; induction v using SymVal.ind with
  | symB _ _ => simp [SymVal.hasNoSymB] at hv
  | loanShr _ _ ih =>
    rw [valSymBShrFracSum.eq_def]; dsimp only
    split; { rfl }; exact ih (by simpa [SymVal.hasNoSymB] using hv)
  | box _ ih | borrowMut _ _ ih =>
    rw [valSymBShrFracSum.eq_def]; dsimp only; exact ih (by simpa [SymVal.hasNoSymB] using hv)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [valSymBShrFracSum.eq_def]; dsimp only
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at hv
    refine hl fs fun g hg => ih g hg ?_
    have := hv ⟨g, hg⟩ (List.mem_attach _ _)
    cases hgb : g.hasNoSymB <;> simp_all
  | _ => rw [valSymBShrFracSum.eq_def]

theorem sp_symHole_read?_write?_self {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal}
    (_hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁) :
    h.read? Ω₁ = some w_new :=
  SymHole.read?_write?_same hwrite

theorem sp_contra_dropRoot_of_read
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {w_old : SymVal} (hread : (SymHole.localHole 1 .hole).read? Ω = some w_old)
    (hnb : ∀ ℓ v, w_old ≠ .borrowMut ℓ v) (hnbot : ∀ ty, w_old ≠ .bot ty)
    (cfg : DropGlueRootSlotCfg sc.env) (hcfg : sc.dropRoot? = some cfg) :
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
      sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ⊢@{IProp GF} ⌜False⌝ := by
  simp only [SymHole.read?] at hread; cases hx : Ω.getLocal? 1 <;> simp [hx] at hread
  rename_i s; cases s <;> simp at hread; rename_i v_old; subst hread
  refine (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr
    sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1.trans ?_
  iintro ⟨H1, _⟩; irevert H1; rw [hcfg, OwnLocalSlot_dropRoot_eq]; unfold DropGlueRootSlot
  iintro ⟨_, _, _, Hf⟩
  cases v_old with
  | borrowMut ℓ v => exact absurd rfl (hnb ℓ v)
  | bot ty => exact absurd rfl (hnbot ty)
  | _ => icases Hf with %hf; exact False.elim hf

private theorem containsLoanMut_of_extract (C : SymValCtx) (v : SymVal) {ℓ : LLBC.Loan} (ty : SymTy)
    (h : C.extract? v = some (.loanMut ℓ ty)) : v.containsLoanMut ℓ = true := by
  rw [SymValCtx.extract?_eq_some_iff] at h; subst h
  rw [SymVal.containsLoanMut_plug]; simp [SymVal.containsLoanMut]

theorem sp_not_hosted_loanMut_of_in_abs {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    {sglob : StaticGlobalEnv T GF Eff pc} {Ω : SymState} (hwf : StateWF krate opaqueAdts ext Ω)
    {A : RegionAbs} (hA : A ∈ Ω.abs) {ℓ : LLBC.Loan} {ty : SymTy} (hm : .loanMut ℓ ty ∈ A.entries) :
    ¬ IsExtPhysicalRootLoan ext Ω sglob ℓ := by
  have hcnt_flat : ∀ {α : Type} (xs : List α) (f : α → List LLBC.Loan),
      (xs.flatMap f).count ℓ = (xs.map fun a => (f a).count ℓ).sum := fun xs f => by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [List.flatMap_cons, List.count_append, ih]
  have hall := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ
  rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at hall
  simp only [hcnt_flat] at hall
  obtain ⟨aa, ab, hspa⟩ := List.append_of_mem hA; obtain ⟨ae, be, hspe⟩ := List.append_of_mem hm
  have hcA : 1 ≤ (mutLoansInAbs A).count ℓ := by
    dsimp [mutLoansInAbs]; rw [hcnt_flat, hspe, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; simp [mutLoansInAbsEntry]; omega
  have hsum_abs : 1 ≤ (Ω.abs.map fun B => (mutLoansInAbs B).count ℓ).sum := by
    rw [hspa, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
  rintro (⟨h_s, sn, hrs⟩ | ⟨_, _, rfl, hst⟩ | ⟨h_m, t_m, hrm⟩ | ⟨hext, _⟩)
  · have hsum_s : 1 ≤ (Ω.locals.toList.map fun a => a.2.shrLoans.count ℓ).sum + (Ω.anons.toList.map fun a => (shrLoansInVal a.2).count ℓ).sum := by
      cases h_s with
      | localHole x C =>
        simp only [SymHole.read?] at hrs; cases hx : Ω.getLocal? x <;> simp [hx] at hrs; rename_i s; cases s <;> simp at hrs; rename_i v
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx)
        have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (containsLoanShr_of_extract C v sn hrs))
        rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; simp [LocalSlot.shrLoans]; omega
      | anonHole u C =>
        simp only [SymHole.read?] at hrs; cases hu : Ω.getAnon? u <;> simp [hu] at hrs; rename_i v
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
        have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (containsLoanShr_of_extract C v sn hrs))
        rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; dsimp only; omega
    omega
  · obtain ⟨_, hst_eq⟩ := Option.isSome_iff_exists.mp hst; simp [hst_eq] at hall; omega
  · have hsum_m : 1 ≤ (Ω.locals.toList.map fun a => a.2.mutLoans.count ℓ).sum + (Ω.anons.toList.map fun a => (mutLoansInVal a.2).count ℓ).sum := by
      cases h_m with
      | localHole x C =>
        simp only [SymHole.read?] at hrm; cases hx : Ω.getLocal? x <;> simp [hx] at hrm; rename_i s; cases s <;> simp at hrm; rename_i v
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx)
        have hc := List.count_pos_iff.mpr ((mem_mutLoansInVal_iff ℓ v).mpr (containsLoanMut_of_extract C v t_m hrm))
        rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; simp [LocalSlot.mutLoans]; omega
      | anonHole u C =>
        simp only [SymHole.read?] at hrm; cases hu : Ω.getAnon? u <;> simp [hu] at hrm; rename_i v
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
        have hc := List.count_pos_iff.mpr ((mem_mutLoansInVal_iff ℓ v).mpr (containsLoanMut_of_extract C v t_m hrm))
        rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons]; dsimp only; omega
    omega
  · exact hwf.countingWF.mutCons.extDisjMut ℓ hext
      (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, hm, by simp [AbsProjEntry.containsLoanMut]⟩⟩))

private theorem sp_plug_ne_heads_of {C : SymValCtx} (hne : C ≠ .hole) (hns : C.insideLoanShr = false) (w : SymVal) :
    ∀ t ℓ σ snap, C.plug w ≠ .bot t ∧ C.plug w ≠ .loanMut ℓ t ∧ C.plug w ≠ .ignored t ∧
      C.plug w ≠ .sym σ t ∧ C.plug w ≠ .symB σ t ∧ C.plug w ≠ .loanShr ℓ snap := fun _ _ _ _ => by
  cases C with | hole => exact absurd rfl hne | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns | _ => simp [SymValCtx.plug]

theorem sp_list_plug_step
    (env : HiTypeEnv T GF Eff pc) (L L' : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S S' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ_new : LLBC.Loan) (P_sb : SymId → Prop)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hΓ_sb : ∀ σ e, P_sb σ → Γ_symB.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L' ℓ = L ℓ) ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
        e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → S'.get? (L' ℓ) = S.get? (L ℓ)))
    (hS : ∀ ℓ, ℓ ≠ ℓ_new → S'.get? (L' ℓ) = S.get? (L ℓ))
    (F : BorShrFracMap) (pre post : List SymVal) (w₁ w₂ : SymVal)
    (hpre_fr : ∀ x ∈ pre, x.containsLoan ℓ_new = false) (hpost_fr : ∀ x ∈ post, x.containsLoan ℓ_new = false)
    (hpre_sb : ∀ x ∈ pre, ∀ σ, x.containsSymB σ = true → P_sb σ) (hpost_sb : ∀ x ∈ post, ∀ σ, x.containsSymB σ = true → P_sb σ)
    (τs : List SymTy) (vs : List LLBCVal) (hτ : (pre ++ w₁ :: post).length = τs.length) (hv : vs.length = (pre ++ w₁ :: post).length)
    (hmid : ∀ τ_mid v_mid, OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) w₁ τ_mid v_mid ⊢@{IProp GF}
      OwnValLoanFrac env L' Γ Γ_symB S' γt (F.atIdx pre.length) w₂ τ_mid v_mid) :
    OwnValLoanFracList env L Γ Γ_symB S γt F 0 (pre ++ w₁ :: post) τs vs ⊢@{IProp GF}
      OwnValLoanFracList env L' Γ Γ_symB S' γt F 0 (pre ++ w₂ :: post) τs vs := by
  obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp, _⟩ := ovs_list_split_append (by simp at hτ; omega : τs.length = pre.length + 1 + post.length)
  obtain ⟨vs_pre, v_mid, vs_post, rfl, hvp, _⟩ := ovs_list_split_append (by simp at hv; omega : vs.length = pre.length + 1 + post.length)
  have hctx_l : ∀ (xs : List SymVal), (∀ x ∈ xs, x.containsLoan ℓ_new = false) → (∀ x ∈ xs, ∀ σ, x.containsSymB σ = true → P_sb σ) →
      ∀ x ∈ xs, (∀ ℓ, x.containsLoan ℓ = true → L ℓ = L' ℓ) ∧ (∀ σ, x.containsSym σ = true → Γ.get? σ = Γ.get? σ) ∧
        (∀ σ, x.containsSymB σ = true → Γ_symB.get? σ = Γ_symB.get? σ) ∧
        (∀ σ e, x.containsSymB σ = true → Γ_symB.get? σ = some e →
          (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L ℓ = L' ℓ) ∧
          (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → Γ.get? σ' = Γ.get? σ') ∧
          (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
            e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → S.get? (L ℓ) = S'.get? (L' ℓ))) ∧
        (∀ ℓ, (x.containsLoanShr ℓ = true ∨ x.containsBorrowShrRes ℓ = true) → S.get? (L ℓ) = S'.get? (L' ℓ)) := fun xs hxs hsb x hx =>
    ⟨fun ℓ hc => (hL_ne ℓ fun he => by subst he; rw [hxs x hx] at hc; cases hc).symm, fun _ _ => rfl, fun _ _ => rfl,
     fun σ e hs hg => ⟨fun ℓ h => ((hΓ_sb σ e (hsb x hx σ hs) hg).1 ℓ h).symm, fun _ _ => rfl, fun ℓ h => ((hΓ_sb σ e (hsb x hx σ hs) hg).2 ℓ h).symm⟩,
     fun ℓ hor => (hS ℓ fun he => by subst he; have := hor.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes; rw [hxs x hx] at this; cases this).symm⟩
  refine (OwnValLoanFracList_append_iff env L Γ Γ_symB S γt F 0 pre (w₁ :: post) τ_pre (τ_mid :: τ_post) vs_pre (v_mid :: vs_post) hτp.symm hvp).1.trans ?_
  rw [Nat.zero_add]
  iintro ⟨Hpre, Hmp⟩
  icases (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F pre.length w₁ post τ_mid τ_post v_mid vs_post).1 $$ Hmp with ⟨Hm, Hpost⟩
  iapply (OwnValLoanFracList_append_iff env L' Γ Γ_symB S' γt F 0 pre (w₂ :: post) τ_pre (τ_mid :: τ_post) vs_pre (v_mid :: vs_post) hτp.symm hvp).2
  rw [Nat.zero_add]
  isplitl [Hpre]
  · iapply (OwnValLoanFracList_congr_ctx env γt 0 pre τ_pre vs_pre (fun x hx => (hctx_l pre hpre_fr hpre_sb x hx).1)
      (fun x hx => (hctx_l pre hpre_fr hpre_sb x hx).2.1) (fun x hx => (hctx_l pre hpre_fr hpre_sb x hx).2.2.1)
      (fun x hx => (hctx_l pre hpre_fr hpre_sb x hx).2.2.2.1) (fun x hx => (hctx_l pre hpre_fr hpre_sb x hx).2.2.2.2)
      (fun _ _ _ _ => rfl)).1; iexact Hpre
  iapply (OwnValLoanFracList_cons_iff env L' Γ Γ_symB S' γt F pre.length w₂ post τ_mid τ_post v_mid vs_post).2
  isplitl [Hm]; · iapply (hmid τ_mid v_mid); iexact Hm
  · iapply (OwnValLoanFracList_congr_ctx env γt (pre.length + 1) post τ_post vs_post (fun x hx => (hctx_l post hpost_fr hpost_sb x hx).1)
      (fun x hx => (hctx_l post hpost_fr hpost_sb x hx).2.1) (fun x hx => (hctx_l post hpost_fr hpost_sb x hx).2.2.1)
      (fun x hx => (hctx_l post hpost_fr hpost_sb x hx).2.2.2.1) (fun x hx => (hctx_l post hpost_fr hpost_sb x hx).2.2.2.2)
      (fun _ _ _ _ => rfl)).1; iexact Hpost

theorem sp_ownValLoanFrac_plug_congr_loan
    (env : HiTypeEnv T GF Eff pc) (L L' : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S S' : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ_new : LLBC.Loan) (P_sb : SymId → Prop)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hΓ_sb : ∀ σ e, P_sb σ → Γ_symB.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L' ℓ = L ℓ) ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
        e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → S'.get? (L' ℓ) = S.get? (L ℓ)))
    (hS : ∀ ℓ, ℓ ≠ ℓ_new → S'.get? (L' ℓ) = S.get? (L ℓ)) :
    ∀ (C : SymValCtx) (F : BorShrFracMap) (w₁ w₂ : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
      C.insideLoanShr = false → (∀ ℓ, ℓ ∈ loansInCtx C → ℓ ≠ ℓ_new) → (∀ σ, (C.plug (.bool false)).containsSymB σ = true → P_sb σ) →
      (∀ et es, w₂ = .slice et es → ∃ et' es', w₁ = .slice et' es' ∧ es'.length = es.length) →
      (∀ τ_s v_s, OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) w₁ τ_s v_s ⊢@{IProp GF} OwnValLoanFrac env L' Γ Γ_symB S' γt (F.atCtx C) w₂ τ_s v_s) →
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug w₁) τ v_llbc ⊢@{IProp GF} OwnValLoanFrac env L' Γ Γ_symB S' γt F (C.plug w₂) τ v_llbc := by
  have hsb_list : ∀ (pre post : List SymVal) (C : SymValCtx),
      (∀ σ, ((SymValCtx.tuple pre C post).plug (.bool false)).containsSymB σ = true → P_sb σ) →
      (∀ x ∈ pre, ∀ σ, x.containsSymB σ = true → P_sb σ) ∧ (∀ x ∈ post, ∀ σ, x.containsSymB σ = true → P_sb σ) ∧
      (∀ σ, (C.plug (.bool false)).containsSymB σ = true → P_sb σ) := fun pre post C hsb =>
    ⟨fun x hx σ hs => hsb σ (by simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨x, by simp [hx], hs⟩),
     fun x hx σ hs => hsb σ (by simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨x, by simp [hx], hs⟩),
     fun σ hs => hsb σ (by simp only [SymValCtx.plug, SymVal.containsSymB, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, by simp, hs⟩)⟩
  intro C; induction C with
  | hole => intro F w₁ w₂ τ v_llbc _ _ _ _ hh; simpa [SymValCtx.plug, BorShrFracMap.atCtx_hole] using hh τ v_llbc
  | loanShr _ _ => intro _ _ _ _ _ hns; simp [SymValCtx.insideLoanShr] at hns
  | box C ih =>
    intro F w₁ w₂ τ v_llbc hns hfr hsb hn_sl hh
    have hsb' : ∀ σ, (C.plug (.bool false)).containsSymB σ = true → P_sb σ := fun σ hs => hsb σ (by simpa [SymValCtx.plug, SymVal.containsSymB] using hs)
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (sp_plug_ne_heads_of (by simp) hns w₁) τ).1.trans
      (.trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L' Γ Γ_symB S' γt F _ v_llbc (sp_plug_ne_heads_of (by simp) hns w₂) τ).2)
    cases hst : ovsStripPatterns τ with
    | pattern b p => exact absurd hst (ovsStripPatterns_not_pattern τ b p)
    | box innerTy => cases v_llbc with
      | box p_heap inner_v =>
        exact (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C.plug w₁) innerTy p_heap inner_v).1.trans
          ((ih F.atInner w₁ w₂ innerTy inner_v hns hfr hsb' hn_sl (by simpa using hh)).trans (OwnValLoanFrac_box_iff env L' Γ Γ_symB S' γt F (C.plug w₂) innerTy p_heap inner_v).2)
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | borrowMut ℓ C ih =>
    intro F w₁ w₂ τ v_llbc hns hfr hsb hn_sl hh
    have hLℓ : L' ℓ = L ℓ := hL_ne ℓ (hfr ℓ (by simp [loansInCtx, collectInCtx]))
    have hfr' : ∀ ℓ', ℓ' ∈ loansInCtx C → ℓ' ≠ ℓ_new := fun ℓ' h => hfr ℓ' (List.mem_cons_of_mem _ h)
    have hsb' : ∀ σ, (C.plug (.bool false)).containsSymB σ = true → P_sb σ := fun σ hs => hsb σ (by simpa [SymValCtx.plug, SymVal.containsSymB] using hs)
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (sp_plug_ne_heads_of (by simp) hns w₁) τ).1.trans
      (.trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L' Γ Γ_symB S' γt F _ v_llbc (sp_plug_ne_heads_of (by simp) hns w₂) τ).2)
    cases hst : ovsStripPatterns τ with
    | pattern b p => exact absurd hst (ovsStripPatterns_not_pattern τ b p)
    | ref ρ innerTy kind =>
      cases kind with
      | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | Mut =>
        by_cases huns : isUnsizedTarget env innerTy = true
        · cases hr : env.resolveSem? innerTy with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp [huns, hr]; exact .rfl
          | some I =>
            have hunsz : I.resolvedTy.pointee.layout.isSized = false := by simp [isUnsizedTarget, hr] at huns; exact huns
            dsimp only [SymValCtx.plug]
            refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ (C.plug w₁) ρ innerTy v_llbc hr hunsz).1.trans ?_
            iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha_w, Hdisj, Hpl, Hin⟩
            iapply (OwnValLoanFrac_borrowMut_unsized_iff env L' Γ Γ_symB S' γt F ℓ (C.plug w₂) ρ innerTy v_llbc hr hunsz).2
            iexists ℓ_w, p', v_in; isplitr; · { ipureintro; exact hv }; isplitr; · iexact Ha_w
            isplitl [Hdisj]
            · icases Hdisj with (%heq | ⟨%p_thin, %N, %arrMiniTy, %id, %off, #Hat, #Hpm, %hp⟩)
              · ileft; ipureintro; rw [hLℓ, heq]
              · iright; iexists p_thin, N, arrMiniTy, id, off; rw [hLℓ]
                isplitr; { iexact Hat }
                isplitr; { iexact Hpm }
                ipureintro; refine ⟨hp.1, hp.2.1, hp.2.2.1, ?_, hp.2.2.2.2⟩
                cases C with
                | hole =>
                  cases hw2 : w₂ with
                  | slice et es =>
                    obtain ⟨et', es', hw1, hlen⟩ := hn_sl et es hw2
                    simpa [SymValCtx.plug, hw1, ← hlen] using hp.2.2.2.1
                  | _ => simp [SymValCtx.plug]
                | _ => simp [SymValCtx.plug] at hp ⊢; try exact hp.2.2.2.1
            isplitl [Hpl]; · iexact Hpl
            · iapply ih F.atInner w₁ w₂ innerTy v_in hns hfr' hsb' hn_sl (by simpa using hh); iexact Hin
        · have hsz : isUnsizedTarget env innerTy = false := Bool.eq_false_iff.mpr huns
          dsimp only [SymValCtx.plug]
          refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ (C.plug w₁) ρ innerTy v_llbc hsz).1.trans ?_
          iintro ⟨%v_in, %hv, Hin⟩; iapply (OwnValLoanFrac_borrowMut_sized_iff env L' Γ Γ_symB S' γt F ℓ (C.plug w₂) ρ innerTy v_llbc hsz).2
          iexists v_in; isplitr; · ipureintro; rw [hLℓ, hv]
          · iapply ih F.atInner w₁ w₂ innerTy v_in hns hfr' hsb' hn_sl (by simpa using hh); iexact Hin
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | tuple pre C post ih =>
    intro F w₁ w₂ τ v_llbc hns hfr hsb hn_sl hh; obtain ⟨hpre_fr, hpost_fr, hfr'⟩ := sp_fr_list_of_ctx hfr; obtain ⟨hpre_sb, hpost_sb, hsb'⟩ := hsb_list pre post C hsb
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (sp_plug_ne_heads_of (by simp) hns w₁) τ).1.trans
      (.trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L' Γ Γ_symB S' γt F _ v_llbc (sp_plug_ne_heads_of (by simp) hns w₂) τ).2)
    cases hst : ovsStripPatterns τ with
    | pattern b p => exact absurd hst (ovsStripPatterns_not_pattern τ b p)
    | tuple τs => cases v_llbc with
      | tuple vs =>
        dsimp only [SymValCtx.plug]
        refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C.plug w₁ :: post) τs vs).1.trans ?_
        iintro ⟨%hl, Hls⟩; iapply (OwnValLoanFrac_tuple_iff env L' Γ Γ_symB S' γt F (pre ++ C.plug w₂ :: post) τs vs).2
        isplitr; · ipureintro; simpa using hl
        iapply (sp_list_plug_step env L L' Γ Γ_symB S S' γt ℓ_new P_sb hL_ne hΓ_sb hS F pre post (C.plug w₁) (C.plug w₂) hpre_fr hpost_fr hpre_sb hpost_sb τs vs hl.1 hl.2 (fun τ_m v_m => ih (F.atIdx pre.length) w₁ w₂ τ_m v_m hns hfr' hsb' hn_sl (by simpa using hh)))
        iexact Hls
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | adt id rs ts cs trs => cases v_llbc with
      | tuple vs => cases hstr : structFieldSymTys? env.krate id rs ts cs trs with
        | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp [hstr]; exact .rfl
        | some fTys =>
          dsimp only [SymValCtx.plug]
          refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C.plug w₁ :: post) id rs ts cs trs vs hstr).1.trans ?_
          iintro ⟨%hl, Hls⟩; iapply (OwnValLoanFrac_struct_iff env L' Γ Γ_symB S' γt F (pre ++ C.plug w₂ :: post) id rs ts cs trs vs hstr).2
          isplitr; · ipureintro; simpa using hl
          iapply (sp_list_plug_step env L L' Γ Γ_symB S S' γt ℓ_new P_sb hL_ne hΓ_sb hS F pre post (C.plug w₁) (C.plug w₂) hpre_fr hpost_fr hpre_sb hpost_sb fTys vs hl.1 hl.2 (fun τ_m v_m => ih (F.atIdx pre.length) w₁ w₂ τ_m v_m hns hfr' hsb' hn_sl (by simpa using hh)))
          iexact Hls
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | variant tyId vid disc pre C post ih =>
    intro F w₁ w₂ τ v_llbc hns hfr hsb hn_sl hh
    obtain ⟨hpre_fr, hpost_fr, hfr'⟩ := sp_fr_list_of_ctx (by simpa [loansInCtx, collectInCtx] using hfr)
    obtain ⟨hpre_sb, hpost_sb, hsb'⟩ := hsb_list pre post C (by simpa [SymValCtx.plug, SymVal.containsSymB] using hsb)
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (sp_plug_ne_heads_of (by simp) hns w₁) τ).1.trans
      (.trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L' Γ Γ_symB S' γt F _ v_llbc (sp_plug_ne_heads_of (by simp) hns w₂) τ).2)
    cases hst : ovsStripPatterns τ with
    | pattern b p => exact absurd hst (ovsStripPatterns_not_pattern τ b p)
    | adt id' rs ts cs trs => cases v_llbc with
      | variant d' vs =>
        by_cases hmatch : tyId = id' ∧ disc = d'
        · rcases hmatch with ⟨rfl, rfl⟩; cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
          | none => unfold OwnValLoanFrac; dsimp only [SymValCtx.plug]; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp [hen]
          | some vTys =>
            dsimp only [SymValCtx.plug]
            refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc (pre ++ C.plug w₁ :: post) rs ts cs trs vs hen).1.trans ?_
            iintro ⟨%hl, Hls⟩; iapply (OwnValLoanFrac_variant_iff env L' Γ Γ_symB S' γt F tyId vid disc (pre ++ C.plug w₂ :: post) rs ts cs trs vs hen).2
            isplitr; · ipureintro; simpa using hl
            iapply (sp_list_plug_step env L L' Γ Γ_symB S S' γt ℓ_new P_sb hL_ne hΓ_sb hS F pre post (C.plug w₁) (C.plug w₂) hpre_fr hpost_fr hpre_sb hpost_sb vTys vs hl.1 hl.2 (fun τ_m v_m => ih (F.atIdx pre.length) w₁ w₂ τ_m v_m hns hfr' hsb' hn_sl (by simpa using hh)))
            iexact Hls
        · unfold OwnValLoanFrac; dsimp only [SymValCtx.plug]; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
          have hmf : ((tyId == id') && (disc == d')) = false := by
            by_cases h1 : tyId = id' <;> by_cases h2 : disc = d' <;> simp_all
          simp [hmf]
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | array et pre C post ih =>
    intro F w₁ w₂ τ v_llbc hns hfr hsb hn_sl hh
    obtain ⟨hpre_fr, hpost_fr, hfr'⟩ := sp_fr_list_of_ctx (by simpa [loansInCtx, collectInCtx] using hfr)
    obtain ⟨hpre_sb, hpost_sb, hsb'⟩ := hsb_list pre post C (by simpa [SymValCtx.plug, SymVal.containsSymB] using hsb)
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (sp_plug_ne_heads_of (by simp) hns w₁) τ).1.trans
      (.trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L' Γ Γ_symB S' γt F _ v_llbc (sp_plug_ne_heads_of (by simp) hns w₂) τ).2)
    cases hst : ovsStripPatterns τ with
    | pattern b p => exact absurd hst (ovsStripPatterns_not_pattern τ b p)
    | array elemTy' len => cases v_llbc with
      | array vs =>
        dsimp only [SymValCtx.plug]
        refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C.plug w₁ :: post) len vs).1.trans ?_
        iintro ⟨%hl, Hls⟩; iapply (OwnValLoanFrac_array_iff env L' Γ Γ_symB S' γt F et elemTy' (pre ++ C.plug w₂ :: post) len vs).2
        isplitr; { ipureintro; simpa using hl }; rw [show (pre ++ C.plug w₂ :: post).length = (pre ++ C.plug w₁ :: post).length by simp]
        iapply (sp_list_plug_step env L L' Γ Γ_symB S S' γt ℓ_new P_sb hL_ne hΓ_sb hS F pre post (C.plug w₁) (C.plug w₂) hpre_fr hpost_fr hpre_sb hpost_sb (List.replicate (pre ++ C.plug w₁ :: post).length elemTy') vs (by simp) hl.2 (fun τ_m v_m => ih (F.atIdx pre.length) w₁ w₂ τ_m v_m hns hfr' hsb' hn_sl (by simpa using hh)))
        iexact Hls
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | slice et pre C post ih =>
    intro F w₁ w₂ τ v_llbc hns hfr hsb hn_sl hh
    obtain ⟨hpre_fr, hpost_fr, hfr'⟩ := sp_fr_list_of_ctx (by simpa [loansInCtx, collectInCtx] using hfr)
    obtain ⟨hpre_sb, hpost_sb, hsb'⟩ := hsb_list pre post C (by simpa [SymValCtx.plug, SymVal.containsSymB] using hsb)
    refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F _ v_llbc (sp_plug_ne_heads_of (by simp) hns w₁) τ).1.trans
      (.trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L' Γ Γ_symB S' γt F _ v_llbc (sp_plug_ne_heads_of (by simp) hns w₂) τ).2)
    cases hst : ovsStripPatterns τ with
    | pattern b p => exact absurd hst (ovsStripPatterns_not_pattern τ b p)
    | slice elemTy' => cases v_llbc with
      | slice vs =>
        dsimp only [SymValCtx.plug]
        refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C.plug w₁ :: post) vs).1.trans ?_
        iintro ⟨%hl, Hls⟩; iapply (OwnValLoanFrac_slice_iff env L' Γ Γ_symB S' γt F et elemTy' (pre ++ C.plug w₂ :: post) vs).2
        isplitr; { ipureintro; simpa using hl }; rw [show (pre ++ C.plug w₂ :: post).length = (pre ++ C.plug w₁ :: post).length by simp]
        iapply (sp_list_plug_step env L L' Γ Γ_symB S S' γt ℓ_new P_sb hL_ne hΓ_sb hS F pre post (C.plug w₁) (C.plug w₂) hpre_fr hpost_fr hpre_sb hpost_sb (List.replicate (pre ++ C.plug w₁ :: post).length elemTy') vs (by simp) hl (fun τ_m v_m => ih (F.atIdx pre.length) w₁ w₂ τ_m v_m hns hfr' hsb' hn_sl (by simpa using hh)))
        iexact Hls
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | array elemTy' len => cases v_llbc with
      | array vs =>
        dsimp only [SymValCtx.plug]
        refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et elemTy' (pre ++ C.plug w₁ :: post) len vs).1.trans ?_
        iintro ⟨%hl, Hls⟩; iapply (OwnValLoanFrac_slice_at_array_iff env L' Γ Γ_symB S' γt F et elemTy' (pre ++ C.plug w₂ :: post) len vs).2
        isplitr; { ipureintro; simpa using hl }; rw [show (pre ++ C.plug w₂ :: post).length = (pre ++ C.plug w₁ :: post).length by simp]
        iapply (sp_list_plug_step env L L' Γ Γ_symB S S' γt ℓ_new P_sb hL_ne hΓ_sb hS F pre post (C.plug w₁) (C.plug w₂) hpre_fr hpost_fr hpre_sb hpost_sb (List.replicate (pre ++ C.plug w₁ :: post).length elemTy') vs (by simp) hl.2 (fun τ_m v_m => ih (F.atIdx pre.length) w₁ w₂ τ_m v_m hns hfr' hsb' hn_sl (by simpa using hh)))
        iexact Hls
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl

theorem sp_symHole_write?_same_F_slots
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    (L' : LLBC.Loan → LLBC.Loan) (S' : ShrLoanPin T GF Eff pc) (ℓ_new : LLBC.Loan) (P_sb : SymId → Prop)
    {h : SymHole} {w_old w_new : SymVal}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁) (hns : h.insideLoanShr = false)
    (hfresh : Ω.LoanFresh ℓ_new) (hndg : h ≠ .localHole 1 .hole ∨ sc.dropRoot? = none)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ≠ ℓ_new)
    (hP_loc : ∀ x v, Ω.getLocal? x = some (.live v) → ∀ σ, v.containsSymB σ = true → P_sb σ)
    (hP_an : ∀ u v, Ω.getAnon? u = some v → ∀ σ, v.containsSymB σ = true → P_sb σ)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = wit.L ℓ) (hS_ne : ∀ ℓ, ℓ ≠ ℓ_new → S'.get? (L' ℓ) = wit.S.get? (wit.L ℓ))
    (hΓ_sb : ∀ σ e, P_sb σ → wit.Γ_symB.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → L' ℓ = wit.L ℓ) ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
        e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → S'.get? (L' ℓ) = wit.S.get? (wit.L ℓ)))
    (hn_sl : ∀ et es, w_new = .slice et es → ∃ et' es', w_old = .slice et' es' ∧ es'.length = es.length)
    (hmid : ∀ F_m τ_m v_m, OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_m w_old τ_m v_m ⊢@{IProp GF}
      OwnValLoanFrac sc.env L' wit.Γ wit.Γ_symB S' γt F_m w_new τ_m v_m) :
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ∗
      OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ⊢@{IProp GF}
    OwnLocalSlots sc.env L' wit.Γ wit.Γ_symB S' γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω₁ ∗
      OwnAnonSlots sc.env L' wit.Γ wit.Γ_symB S' γt wit.anonTy? wit.F_anon wit.llbcAnon Ω₁ ∗
      OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω₁ := by
  have hctx_loc : ∀ x s, Ω.getLocal? x = some s → ∀ ℓ, s.containsLoan ℓ = true → wit.L ℓ = L' ℓ := fun x s hx ℓ hc => by
    cases s with | dead _ => simp [LocalSlot.containsLoan] at hc | live v => exact (hL_ne ℓ fun he => by subst he; exact hfresh (Or.inl ⟨x, v, hx, hc⟩)).symm
  have hctx_loc_s : ∀ x v, Ω.getLocal? x = some (.live v) → ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) →
      wit.S.get? (wit.L ℓ) = S'.get? (L' ℓ) := fun x v hx ℓ hor =>
    (hS_ne ℓ fun he => by subst he; exact hfresh (Or.inl ⟨x, v, hx, hor.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes⟩)).symm
  have hctx_an : ∀ u v, Ω.getAnon? u = some v → ∀ ℓ, v.containsLoan ℓ = true → wit.L ℓ = L' ℓ := fun u v hu ℓ hc =>
    (hL_ne ℓ fun he => by subst he; exact hfresh (Or.inr (Or.inl ⟨u, v, hu, hc⟩))).symm
  have hctx_an_s : ∀ u v, Ω.getAnon? u = some v → ∀ ℓ, (v.containsLoanShr ℓ = true ∨ v.containsBorrowShrRes ℓ = true) →
      wit.S.get? (wit.L ℓ) = S'.get? (L' ℓ) := fun u v hu ℓ hor =>
    (hS_ne ℓ fun he => by subst he; exact hfresh (Or.inr (Or.inl ⟨u, v, hu, hor.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes⟩))).symm
  have hL_dr : ∀ cfg, sc.dropRoot? = some cfg → wit.L cfg.ptrLoan = L' cfg.ptrLoan := fun cfg hc => (hL_ne cfg.ptrLoan (hptr_ne cfg hc)).symm
  have hsb_congr_loc : ∀ x v, Ω.getLocal? x = some (.live v) → ∀ σ e, v.containsSymB σ = true → wit.Γ_symB.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → wit.L ℓ = L' ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → wit.Γ.get? σ' = wit.Γ.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
        e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → wit.S.get? (wit.L ℓ) = S'.get? (L' ℓ)) :=
    fun x v hx σ e hv hg => ⟨fun ℓ h => ((hΓ_sb σ e (hP_loc x v hx σ hv) hg).1 ℓ h).symm, fun _ _ => rfl, fun ℓ h => ((hΓ_sb σ e (hP_loc x v hx σ hv) hg).2 ℓ h).symm⟩
  have hsb_congr_an : ∀ u v, Ω.getAnon? u = some v → ∀ σ e, v.containsSymB σ = true → wit.Γ_symB.get? σ = some e →
      (∀ ℓ, (e.valSym.containsLoan ℓ = true ∨ e.inner.containsLoan ℓ = true) → wit.L ℓ = L' ℓ) ∧
      (∀ σ', (e.valSym.containsSym σ' = true ∨ e.inner.containsPlainSym σ' = true) → wit.Γ.get? σ' = wit.Γ.get? σ') ∧
      (∀ ℓ, (e.valSym.containsLoanShr ℓ = true ∨ e.valSym.containsBorrowShrRes ℓ = true ∨
        e.inner.containsLoanShr ℓ = true ∨ e.inner.containsBorrowShrRes ℓ = true) → wit.S.get? (wit.L ℓ) = S'.get? (L' ℓ)) :=
    fun u v hu σ e hv hg => ⟨fun ℓ h => ((hΓ_sb σ e (hP_an u v hu σ hv) hg).1 ℓ h).symm, fun _ _ => rfl, fun ℓ h => ((hΓ_sb σ e (hP_an u v hu σ hv) hg).2 ℓ h).symm⟩
  have hmem_ctx_loan : ∀ (C₀ : SymValCtx) (w₀ : SymVal) (ℓ : LLBC.Loan),
      ℓ ∈ loansInCtx C₀ → (C₀.plug w₀).containsLoan ℓ = true := fun C₀ w₀ ℓ hm => by
    induction C₀ with
    | hole => simp [loansInCtx, collectInCtx] at hm
    | box C' ih => simpa [SymValCtx.plug, SymVal.containsLoan] using ih hm
    | borrowMut ℓ' C' ih | loanShr ℓ' C' ih =>
      simp only [loansInCtx, collectInCtx, List.mem_append, List.mem_singleton] at hm
      rcases hm with rfl | hm'
      · simp [SymValCtx.plug, SymVal.containsLoan]
      · simp [SymValCtx.plug, SymVal.containsLoan, ih hm']
    | tuple pre C' post ih | variant _ _ _ pre C' post ih | array _ pre C' post ih | slice _ pre C' post ih =>
      simp only [loansInCtx, collectInCtx, List.mem_append, List.mem_flatMap] at hm
      simp only [SymValCtx.plug, SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
      rcases hm with (⟨x, hx, hl⟩ | hm') | ⟨x, hx, hl⟩
      · exact ⟨x, by simp [hx], (mem_loansInVal_iff ℓ x).mp hl⟩
      · exact ⟨C'.plug w₀, by simp, ih hm'⟩
      · exact ⟨x, by simp [hx], (mem_loansInVal_iff ℓ x).mp hl⟩
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread; cases hx : Ω.getLocal? x <;> simp [hx] at hread; rename_i s; cases s <;> simp at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    simp only [SymHole.write?, hx, SymValCtx.extract?_plug] at hwrite; cases hwrite
    have hfr_C : ∀ ℓ ∈ loansInCtx C, ℓ ≠ ℓ_new := fun ℓ hm he => by subst he; exact hfresh (Or.inl ⟨x, C.plug w_old, hx, hmem_ctx_loan C w_old ℓ hm⟩)
    have hsb_C : ∀ σ, (C.plug (.bool false)).containsSymB σ = true → P_sb σ := fun σ hs => hP_loc x (C.plug w_old) hx σ ((sp_containsSymB_plug_iff σ C w_old).mpr (Or.inr hs))
    iintro ⟨Hloc, Han, Hpoly⟩; isplitl [Hloc]
    · icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1 $$ Hloc with ⟨Hx, Hrest⟩
      have hother : ∀ y s, (Ω.locals.erase x)[y]? = some s → OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc y s ⊢@{IProp GF} OwnLocalSlot sc.env L' wit.Γ wit.Γ_symB S' γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc y s := fun y s hy => by
        rw [Std.ExtTreeMap.getElem?_erase] at hy
        by_cases hxy : compare x y = .eq
        · simp [hxy] at hy
        · have hy0 : Ω.getLocal? y = some s := by simpa [SymState.getLocal?, hxy] using hy
          exact (OwnLocalSlot_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc y s
            (fun cfg hc _ => hL_dr cfg hc) (hctx_loc y s hy0) (fun _ _ => rfl) (fun _ _ hv _ => by cases hv; rfl)
            (fun σ e v hv => hsb_congr_loc y v (hv ▸ hy0) σ e) (fun ℓ v hv => hctx_loc_s y v (hv ▸ hy0) ℓ) (fun _ _ => rfl)).1
      have Hx' : OwnLocalSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc x (.live (C.plug w_old)) ⊢@{IProp GF} OwnLocalSlot sc.env L' wit.Γ wit.Γ_symB S' γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc x (.live (C.plug w_new)) := by
        by_cases h1 : x = 1 ∧ sc.dropRoot?.isSome = true
        · rcases h1 with ⟨rfl, hdr⟩
          cases hndg with
          | inr hnone => rw [hnone] at hdr; simp at hdr
          | inl hne =>
            cases hdr_eq : sc.dropRoot? with
            | none => simp [hdr_eq] at hdr
            | some cfg =>
              cases C with
              | hole => exact absurd rfl hne
              | loanShr _ _ => simp [SymHole.insideLoanShr, SymHole.ctx, SymValCtx.insideLoanShr] at hns
              | borrowMut ℓ' C' =>
                rw [OwnLocalSlot_dropRoot_eq, OwnLocalSlot_dropRoot_eq]
                refine BI.sep_mono .rfl ?_
                dsimp only [SymValCtx.plug]
                refine (DropGlueRootSlot_live_borrowMut_iff sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr (wit.F_loc 1) cfg ℓ' (C'.plug w_old)).1.trans ?_
                refine .trans ?_ (DropGlueRootSlot_live_borrowMut_iff sc.env L' wit.Γ wit.Γ_symB S' γt γf fr (wit.F_loc 1) cfg ℓ' (C'.plug w_new)).2
                iintro ⟨Hloc1, Haddr, %hℓeq, %v_in, Hin, Hfrac⟩
                isplitl [Hloc1]; · iexact Hloc1
                isplitl [Haddr]; · rw [← hL_dr cfg hdr_eq]; iexact Haddr
                isplitr; · ipureintro; exact hℓeq
                iexists v_in; isplitl [Hin]; · iexact Hin
                iapply (sp_ownValLoanFrac_plug_congr_loan sc.env wit.L L' wit.Γ wit.Γ_symB wit.S S' γt ℓ_new P_sb hL_ne hΓ_sb hS_ne C' (wit.F_loc 1) w_old w_new cfg.innerSymTy v_in (by simpa [SymHole.insideLoanShr, SymHole.ctx, SymValCtx.insideLoanShr] using hns) (fun ℓ hl => hfr_C ℓ (List.mem_cons_of_mem _ hl)) (fun σ hs => hsb_C σ (by simpa [SymValCtx.plug, SymVal.containsSymB] using hs)) hn_sl (fun τ_m v_m => hmid _ τ_m v_m))
                iexact Hfrac
              | box _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ =>
                rw [OwnLocalSlot_dropRoot_eq]; unfold DropGlueRootSlot; dsimp only [SymValCtx.plug]
                iintro ⟨_, _, _, Hf⟩; iexfalso; iexact Hf
        · simp only [OwnLocalSlot, ite_eq_right h1]
          cases sc.localTy? x with
          | none => exact .rfl
          | some τ_x =>
            cases sc.localPty? x with
            | none => exact .rfl
            | some pty =>
              iintro ⟨%id, %ba, %sz, %al, %rty, %hm, #Hp, Hown, Hfr⟩
              iexists id, ba, sz, al, rty
              isplitr; · ipureintro; exact hm
              isplitr; · iexact Hp
              isplitl [Hown]; · iexact Hown
              iapply (sp_ownValLoanFrac_plug_congr_loan sc.env wit.L L' wit.Γ wit.Γ_symB wit.S S' γt ℓ_new P_sb hL_ne hΓ_sb hS_ne C (wit.F_loc x) w_old w_new τ_x (wit.llbcLoc x) hns hfr_C hsb_C hn_sl (fun τ_m v_m => hmid _ τ_m v_m))
              iexact Hfr
      ihave Hx1 := Hx' $$ Hx; ihave Hrest1 := BigSepL.bigSepL_mono (fun {_} {p} hy => hother p.1 p.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hy))) $$ Hrest
      iapply (OwnLocalSlots_update_of_erased sc.env L' wit.Γ wit.Γ_symB S' γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω (.live (C.plug w_new)) hx).1; iframe Hx1 Hrest1
    isplitl [Han]
    · rw [show OwnAnonSlots sc.env L' wit.Γ wit.Γ_symB S' γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.setLocal x (.live (C.plug w_new))) = OwnAnonSlots sc.env L' wit.Γ wit.Γ_symB S' γt wit.anonTy? wit.F_anon wit.llbcAnon Ω from rfl]
      iapply (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon Ω (fun _ _ => rfl) hctx_an (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun u v hu σ e => hsb_congr_an u v hu σ e) (fun u v hu => hctx_an_s u v hu) (fun _ _ _ _ => rfl)).1
      iexact Han
    · rw [← OwnAnonPolyVals_absPerm sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon (Ω₁ := Ω) (Ω₂ := Ω.setLocal x (.live (C.plug w_new))) rfl]; iexact Hpoly
  | anonHole u C =>
    simp only [SymHole.read?] at hread; cases hu : Ω.getAnon? u <;> simp [hu] at hread; rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    simp only [SymHole.write?, hu, SymValCtx.extract?_plug] at hwrite; cases hwrite
    have hfr_C : ∀ ℓ ∈ loansInCtx C, ℓ ≠ ℓ_new := fun ℓ hm he => by subst he; exact hfresh (Or.inr (Or.inl ⟨u, C.plug w_old, hu, hmem_ctx_loan C w_old ℓ hm⟩))
    have hsb_C : ∀ σ, (C.plug (.bool false)).containsSymB σ = true → P_sb σ := fun σ hs => hP_an u (C.plug w_old) hu σ ((sp_containsSymB_plug_iff σ C w_old).mpr (Or.inr hs))
    have hset_er : Ω.setAnon u (C.plug w_new) = (Ω.eraseAnon u).setAnon u (C.plug w_new) := by
      refine SymState.ext rfl ?_ rfl rfl; dsimp only [SymState.setAnon, SymState.eraseAnon]
      apply Std.ExtTreeMap.ext_getElem?; intro u'; simp only [Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase]
      by_cases hc : compare u u' = .eq <;> simp [hc]
    have hnone_er : (Ω.eraseAnon u).getAnon? u = none := by simp [SymState.getAnon?, SymState.eraseAnon]
    have her_sub : ∀ u' v', (Ω.eraseAnon u).getAnon? u' = some v' → Ω.getAnon? u' = some v' := fun u' v' hu' => by
      dsimp only [SymState.getAnon?, SymState.eraseAnon] at hu'; rw [Std.ExtTreeMap.getElem?_erase] at hu'
      by_cases hc : compare u u' = .eq; { simp [hc] at hu' }; simpa [SymState.getAnon?, hc] using hu'
    iintro ⟨Hloc, Han, Hpoly⟩; isplitl [Hloc]
    · rw [show OwnLocalSlots sc.env L' wit.Γ wit.Γ_symB S' γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.setAnon u (C.plug w_new)) = OwnLocalSlots sc.env L' wit.Γ wit.Γ_symB S' γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω from rfl]
      iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot? wit.llbcLoc Ω
        hL_dr hctx_loc (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun x v hx σ e => hsb_congr_loc x v hx σ e) (fun x v hx => hctx_loc_s x v hx) (fun _ _ _ _ => rfl)).1
      iexact Hloc
    isplitl [Han]
    · icases (OwnAnonSlots_extract sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu).1 $$ Han with ⟨Hu, Hrest⟩
      ihave Hrest1 := (OwnAnonSlots_congr_ctx sc.env γt wit.llbcAnon (Ω.eraseAnon u) (fun _ _ => rfl)
        (fun u' v' hu' => hctx_an u' v' (her_sub u' v' hu')) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
        (fun u' v' hu' σ e => hsb_congr_an u' v' (her_sub u' v' hu') σ e)
        (fun u' v' hu' => hctx_an_s u' v' (her_sub u' v' hu')) (fun _ _ _ _ => rfl)).1 $$ Hrest
      have Hu1 : OwnAnonSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon u (C.plug w_old) ⊢@{IProp GF}
          OwnAnonSlot sc.env L' wit.Γ wit.Γ_symB S' γt wit.anonTy? wit.F_anon wit.llbcAnon u (C.plug w_new) := by
        unfold OwnAnonSlot; cases wit.anonTy? u with
        | none => exact .rfl
        | some τ_u => exact sp_ownValLoanFrac_plug_congr_loan sc.env wit.L L' wit.Γ wit.Γ_symB wit.S S' γt ℓ_new P_sb hL_ne hΓ_sb hS_ne C (wit.F_anon u) w_old w_new τ_u (wit.llbcAnon u) hns hfr_C hsb_C hn_sl (fun τ_m v_m => hmid _ τ_m v_m)
      ihave Hu' := Hu1 $$ Hu; rw [hset_er]
      iapply (OwnAnonSlots_alloc sc.env L' wit.Γ wit.Γ_symB S' γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.eraseAnon u) (C.plug w_new) hnone_er).2
      iframe Hu' Hrest1
    · icases (OwnAnonPolyVals_extract sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu).1 $$ Hpoly with ⟨Hpu, Hprest⟩
      rw [hset_er]
      iapply (OwnAnonPolyVals_insert_fresh sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon (Ω.eraseAnon u) (C.plug w_new) hnone_er).2
      rw [show OwnAnonPolySlot sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon u (C.plug w_new) = OwnAnonPolySlot sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon u (C.plug w_old) from rfl]
      iframe Hpu Hprest

theorem sp_boxDerefPtrCoherence_write_fresh
    (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    (llbcLoc : LocalId → LLBCVal) (llbcAnon : LLBC.Unnamed → LLBCVal)
    {Ω Ω₁ : SymState} {h : SymHole} {w_new : SymVal}
    (hwrite : h.write? Ω w_new = some Ω₁)
    (hnobox_new : boxDerefPtrPlacesInVal w_new = [])
    (halive₁ : Ω₁.boxDerefPtrsAlive)
    (hwrite_pres_box : ∀ (bp : SymPlace) (hb : SymHole) (inner : SymVal) (p_heap : MrPlace) (inner_v : LLBCVal),
      bp ∈ Ω₁.allBoxDerefPtrPlaces →
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) →
      holeLLBCVal? llbcLoc llbcAnon hb = some (.box p_heap inner_v) →
      (∀ h_src it, h_src.read? Ω = some (.boxDerefPtr bp it) →
        holeLLBCVal? llbcLoc llbcAnon h_src = some (.rawPtr p_heap.ptr)) →
      ∃ (inner' : SymVal),
        ResolvePlace Ω₁ bp hb ∧ hb.read? Ω₁ = some (.box inner') ∧
        (∀ h_src it, h_src.read? Ω₁ = some (.boxDerefPtr bp it) →
          holeLLBCVal? llbcLoc llbcAnon h_src = some (.rawPtr p_heap.ptr))) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω₁ := by
  refine BoxDerefPtrCoherence_write_nonBox env localPty? hwrite hnobox_new halive₁ fun bp hb inner p_heap inner_v hm hres hrb hll hraw => ?_
  obtain ⟨inner', hres', hrb', hraw'⟩ := hwrite_pres_box bp hb inner p_heap inner_v hm hres hrb hll hraw
  refine ⟨inner', inner_v, hres', hrb', hll, hraw', fun _ _ _ => ⟨rfl, rfl⟩, fun u C heq => ?_⟩
  subst heq; simp only [SymHole.read?] at hrb'
  cases hu1 : Ω₁.getAnon? u <;> simp [hu1] at hrb' ⊢

/-! ### Phase-2 `SymBLeafCoherent` & `AnonMutPayloads` Transport for Reborrow Hole Writes -/

theorem sp_symBLeafCoherent_write_pushAbs
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {Ω Ω₁ : SymState} {h : SymHole} {w_old w_new : SymVal} (As : List RegionAbs)
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {vals_symB : SymValEnv ctx}
    {env_exec env' : SymExecEnv ctx}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hvals' : env'.vals = env_exec.vals)
    (hw_sym : ∀ s, w_new.containsSym s = true → w_old.containsSym s = true)
    (hw_sb : ∀ σ, w_new.containsSymB σ = true → w_old.containsSymB σ = true)
    (hAs_no_sym : ∀ A ∈ As, ∀ e ∈ A.entries, ∀ s, e.containsSym s = false)
    (hAs_no_sb : ∀ A ∈ As, ∀ σ, A.containsSymB σ = false)
    (hsbLeaf : SymBLeafCoherent env ctx bridge Ω Γ Γ_symB vals_symB env_exec) :
    SymBLeafCoherent env ctx bridge (Ω₁.pushAbsList As) Γ Γ_symB vals_symB env' := by
  have hsym_plug_iff : ∀ (s : SymId) (C : SymValCtx) (w : SymVal),
      (C.plug w).containsSym s = true ↔ w.containsSym s = true ∨ (C.plug (.bool false)).containsSym s = true := by
    intro s C w; induction C with
    | hole => simp [SymValCtx.plug, SymVal.containsSym]
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymValCtx.plug, SymVal.containsSym] using ih
    | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
      simp only [SymValCtx.plug, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_append, List.mem_cons]
      constructor
      · rintro ⟨x, (hp | rfl | hq), hx⟩
        · exact Or.inr ⟨x, Or.inl hp, hx⟩
        · exact (ih.mp hx).imp id fun h0 => ⟨_, Or.inr (Or.inl rfl), h0⟩
        · exact Or.inr ⟨x, Or.inr (Or.inr hq), hx⟩
      · rintro (hw | ⟨x, (hp | rfl | hq), hx⟩)
        · exact ⟨_, Or.inr (Or.inl rfl), ih.mpr (Or.inl hw)⟩
        · exact ⟨x, Or.inl hp, hx⟩
        · exact ⟨_, Or.inr (Or.inl rfl), ih.mpr (Or.inr hx)⟩
        · exact ⟨x, Or.inr (Or.inr hq), hx⟩
  have hsym_rev : ∀ s, s ∈ (Ω₁.pushAbsList As).allSyms → s ∈ Ω.allSyms := fun s hs => by
    rw [mem_allSyms_iff_containsSym] at hs ⊢
    rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hb⟩
    · obtain ⟨x₀, v₀, hx0, hv0⟩ := (sp_symHole_loc_an_sub_of_write hread hwrite (SymVal.containsSym s)
        (hsym_plug_iff s) (hw_sym s)).1 x v hx hv
      exact Or.inl ⟨x₀, v₀, hx0, hv0⟩
    · obtain ⟨u₀, v₀, hu0, hv0⟩ := (sp_symHole_loc_an_sub_of_write hread hwrite (SymVal.containsSym s)
        (hsym_plug_iff s) (hw_sym s)).2 u v hu hv
      exact Or.inr (Or.inl ⟨u₀, v₀, hu0, hv0⟩)
    · simp only [SymState.pushAbsList, SymHole.write?_abs_eq hwrite, List.mem_append] at hB
      rcases hB with hB0 | hBA
      · exact Or.inr (Or.inr ⟨B, hB0, hb⟩)
      · obtain ⟨e, he, hc⟩ := List.any_eq_true.mp hb
        rw [hAs_no_sym B hBA e he s] at hc; cases hc
  have hsb_rev : ∀ σ_b, (Ω₁.pushAbsList As).containsSymB σ_b → Ω.containsSymB σ_b := fun σ_b hc => by
    rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨B, hB, hb⟩
    · obtain ⟨x₀, v₀, hx0, hv0⟩ := (sp_symHole_loc_an_sub_of_write hread hwrite (SymVal.containsSymB σ_b)
        (sp_containsSymB_plug_iff σ_b) (hw_sb σ_b)).1 x v hx hv
      exact Or.inl ⟨x₀, v₀, hx0, hv0⟩
    · obtain ⟨u₀, v₀, hu0, hv0⟩ := (sp_symHole_loc_an_sub_of_write hread hwrite (SymVal.containsSymB σ_b)
        (sp_containsSymB_plug_iff σ_b) (hw_sb σ_b)).2 u v hu hv
      exact Or.inr (Or.inl ⟨u₀, v₀, hu0, hv0⟩)
    · simp only [SymState.pushAbsList, SymHole.write?_abs_eq hwrite, List.mem_append] at hB
      rcases hB with hB0 | hBA; { exact Or.inr (Or.inr ⟨B, hB0, hb⟩) }; rw [hAs_no_sb B hBA σ_b] at hb; cases hb
  refine ⟨fun s hs τ => by rw [hvals']; exact hsbLeaf.1 s (hsym_rev s hs) τ,
    fun ℓ τ hst => by
      rw [hvals']; exact hsbLeaf.2.1 ℓ τ (by simpa [SymState.pushAbsList, SymState.getStaticLoan?, SymHole.write?_staticLoans_eq hwrite] using hst),
    fun σ e hσ hg => hsbLeaf.2.2 σ e (hsb_rev σ hσ) hg⟩

private def spValRelReborrow (ℓ₀ ℓ_new : LLBC.Loan) (v₁ v₂ : SymVal) : Prop :=
  v₁.containsLoan ℓ_new = false ∧
  (v₁ = v₂ ∨ ∃ (C : SymValCtx) (v : SymVal),
    v₁ = C.plug (.borrowMut ℓ₀ v) ∧ v₂ = C.plug (.borrowMut ℓ_new v))

private theorem sp_containsLoan_list_false {ℓ : LLBC.Loan} {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.containsLoan ℓ) = false) :
    ∀ f ∈ fs, f.containsLoan ℓ = false := fun f hf => by
  rw [List.any_eq_false] at h
  exact Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht

private theorem spValRelReborrow_refl_list {ℓ₀ ℓ_new : LLBC.Loan} :
    ∀ {fs : List SymVal}, (∀ f ∈ fs, f.containsLoan ℓ_new = false) →
      List.Forall₂ (spValRelReborrow ℓ₀ ℓ_new) fs fs
  | [], _ => .nil
  | f :: _fs, h => .cons ⟨h f (.head _), Or.inl rfl⟩ (spValRelReborrow_refl_list fun g hg => h g (.tail _ hg))

private theorem spValRelReborrow_plug_list {ℓ₀ ℓ_new : LLBC.Loan}
    (pre : List SymVal) (C : SymValCtx) (post : List SymVal) (v : SymVal)
    (hfr : ∀ f ∈ pre ++ C.plug (.borrowMut ℓ₀ v) :: post, f.containsLoan ℓ_new = false) :
    List.Forall₂ (spValRelReborrow ℓ₀ ℓ_new)
      (pre ++ C.plug (.borrowMut ℓ₀ v) :: post)
      (pre ++ C.plug (.borrowMut ℓ_new v) :: post) := by
  induction pre with
  | nil =>
    exact .cons ⟨hfr _ (.head _), Or.inr ⟨C, v, rfl, rfl⟩⟩
      (spValRelReborrow_refl_list fun g hg => hfr g (.tail _ hg))
  | cons p pre ih =>
    exact .cons ⟨hfr p (.head _), Or.inl rfl⟩ (ih fun g hg => hfr g (.tail _ hg))

mutual
  private theorem sp_nestedInnerAddrPins_step
      {L L' io io' : LLBC.Loan → LLBC.Loan} {placePin : BackSlotKey → List MrPlace}
      {ℓ₀ ℓ_new : LLBC.Loan} (hL_new : L' ℓ_new = L ℓ₀) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
      (ℓ₁ ℓ₂ : LLBC.Loan) (nextIdx : RegionVar → Nat) (v₁ v₂ : SymVal) (τ : SymTy)
      (hrel : spValRelReborrow ℓ₀ ℓ_new v₁ v₂) :
      (NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ₁ nextIdx v₁ τ).2 =
        (NestedInnerAddrPinsStep (GF := GF) krate L' io' (fun _ => []) ℓ₂ nextIdx v₂ τ).2 ∧
      ((NestedInnerAddrPinsStep (GF := GF) krate L io placePin ℓ₁ nextIdx v₁ τ).1 ⊢@{IProp GF}
        (NestedInnerAddrPinsStep (GF := GF) krate L' io' (fun _ => []) ℓ₂ nextIdx v₂ τ).1) := by
    cases τ with
    | pattern τ_in _ =>
      simpa only [NestedInnerAddrPinsStep] using
        sp_nestedInnerAddrPins_step hL_new hL_ne ℓ₁ ℓ₂ nextIdx v₁ v₂ τ_in hrel
    | box τ_in =>
      rcases hrel with ⟨hfr, rfl | ⟨C, v, rfl, rfl⟩⟩
      · cases v₁ with
        | box w =>
          simpa only [NestedInnerAddrPinsStep] using
            sp_nestedInnerAddrPins_step hL_new hL_ne ℓ₁ ℓ₂ nextIdx w w τ_in
              ⟨by simpa [SymVal.containsLoan] using hfr, Or.inl rfl⟩
        | _ => simp [NestedInnerAddrPinsStep]
      · cases C with
        | box C' =>
          simpa only [SymValCtx.plug, NestedInnerAddrPinsStep] using
            sp_nestedInnerAddrPins_step hL_new hL_ne ℓ₁ ℓ₂ nextIdx (C'.plug (.borrowMut ℓ₀ v)) (C'.plug (.borrowMut ℓ_new v)) τ_in
              ⟨by simpa [SymValCtx.plug, SymVal.containsLoan] using hfr, Or.inr ⟨C', v, rfl, rfl⟩⟩
        | _ => simp [SymValCtx.plug, NestedInnerAddrPinsStep]
    | ref r τ_in rk =>
      cases rk with
      | Shared => simp [NestedInnerAddrPinsStep]
      | Mut =>
        rcases hrel with ⟨hfr, rfl | ⟨C, v, rfl, rfl⟩⟩
        · cases v₁ with
          | borrowMut ℓ_a w_a =>
            simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
            have hLa : L' ℓ_a = L ℓ_a := hL_ne ℓ_a hfr.1.symm
            have hhere : (match (placePin (.loanInner (io ℓ₁) r))[nextIdx r]? with
                | some p_in => iprop((L ℓ_a) ↦addr p_in)
                | none => iprop(∃ p_in : MrPlace, (L ℓ_a) ↦addr p_in)) ⊢@{IProp GF}
                iprop(∃ p_in : MrPlace, (L' ℓ_a) ↦addr p_in) := by
              rw [hLa]; cases (placePin (.loanInner (io ℓ₁) r))[nextIdx r]? with
              | some p_in => iintro Hp; iexists p_in; iexact Hp
              | none => exact .rfl
            simp only [NestedInnerAddrPinsStep, List.getElem?_nil]
            cases τ_in.hasBorrows with
            | false => exact ⟨rfl, hhere⟩
            | true =>
              obtain ⟨hn_s, hp_s⟩ := sp_nestedInnerAddrPins_step hL_new hL_ne ℓ₁ ℓ₂
                (fun ρ => if ρ == r then nextIdx ρ + 1 else nextIdx ρ) w_a w_a τ_in ⟨hfr.2, Or.inl rfl⟩
              exact ⟨hn_s, BI.sep_mono hhere hp_s⟩
          | _ => simp [NestedInnerAddrPinsStep]
        · cases C with
          | hole =>
            simp only [SymValCtx.plug, SymVal.containsLoan, Bool.or_eq_false_iff] at hfr
            have hhere : (match (placePin (.loanInner (io ℓ₁) r))[nextIdx r]? with
                | some p_in => iprop((L ℓ₀) ↦addr p_in)
                | none => iprop(∃ p_in : MrPlace, (L ℓ₀) ↦addr p_in)) ⊢@{IProp GF}
                iprop(∃ p_in : MrPlace, (L' ℓ_new) ↦addr p_in) := by
              rw [hL_new]; cases (placePin (.loanInner (io ℓ₁) r))[nextIdx r]? with
              | some p_in => iintro Hp; iexists p_in; iexact Hp
              | none => exact .rfl
            simp only [SymValCtx.plug, NestedInnerAddrPinsStep, List.getElem?_nil]
            cases τ_in.hasBorrows with
            | false => exact ⟨rfl, hhere⟩
            | true =>
              obtain ⟨hn_s, hp_s⟩ := sp_nestedInnerAddrPins_step hL_new hL_ne ℓ₁ ℓ₂
                (fun ρ => if ρ == r then nextIdx ρ + 1 else nextIdx ρ) v v τ_in ⟨hfr.2, Or.inl rfl⟩
              exact ⟨hn_s, BI.sep_mono hhere hp_s⟩
          | borrowMut ℓ_a C' =>
            simp only [SymValCtx.plug, SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
            have hLa : L' ℓ_a = L ℓ_a := hL_ne ℓ_a hfr.1.symm
            have hhere : (match (placePin (.loanInner (io ℓ₁) r))[nextIdx r]? with
                | some p_in => iprop((L ℓ_a) ↦addr p_in)
                | none => iprop(∃ p_in : MrPlace, (L ℓ_a) ↦addr p_in)) ⊢@{IProp GF}
                iprop(∃ p_in : MrPlace, (L' ℓ_a) ↦addr p_in) := by
              rw [hLa]; cases (placePin (.loanInner (io ℓ₁) r))[nextIdx r]? with
              | some p_in => iintro Hp; iexists p_in; iexact Hp
              | none => exact .rfl
            simp only [SymValCtx.plug, NestedInnerAddrPinsStep, List.getElem?_nil]
            cases τ_in.hasBorrows with
            | false => exact ⟨rfl, hhere⟩
            | true =>
              obtain ⟨hn_s, hp_s⟩ := sp_nestedInnerAddrPins_step hL_new hL_ne ℓ₁ ℓ₂
                (fun ρ => if ρ == r then nextIdx ρ + 1 else nextIdx ρ)
                (C'.plug (.borrowMut ℓ₀ v)) (C'.plug (.borrowMut ℓ_new v)) τ_in
                ⟨hfr.2, Or.inr ⟨C', v, rfl, rfl⟩⟩
              exact ⟨hn_s, BI.sep_mono hhere hp_s⟩
          | _ => simp [SymValCtx.plug, NestedInnerAddrPinsStep]
    | tuple τs =>
      rcases hrel with ⟨hfr, rfl | ⟨C, v, rfl, rfl⟩⟩
      · cases v₁ with
        | tuple vs =>
          simpa only [NestedInnerAddrPinsStep] using
            sp_nestedInnerAddrPins_list hL_new hL_ne ℓ₁ ℓ₂ nextIdx vs vs τs
              (spValRelReborrow_refl_list (sp_containsLoan_list_false (by rw [SymVal.containsLoan] at hfr; exact hfr)))
        | _ => simp [NestedInnerAddrPinsStep]
      · cases C with
        | tuple pre C' post =>
          simpa only [SymValCtx.plug, NestedInnerAddrPinsStep] using
            sp_nestedInnerAddrPins_list hL_new hL_ne ℓ₁ ℓ₂ nextIdx
              (pre ++ C'.plug (.borrowMut ℓ₀ v) :: post) (pre ++ C'.plug (.borrowMut ℓ_new v) :: post) τs
              (spValRelReborrow_plug_list pre C' post v (sp_containsLoan_list_false (by rw [SymValCtx.plug, SymVal.containsLoan] at hfr; exact hfr)))
        | _ => simp [SymValCtx.plug, NestedInnerAddrPinsStep]
    | adt id rs ts cs trs =>
      rcases hrel with ⟨hfr, rfl | ⟨C, v, rfl, rfl⟩⟩
      · cases v₁ with
        | tuple vs =>
          simp only [NestedInnerAddrPinsStep]
          cases structFieldSymTys? krate id rs ts cs trs with
          | none => exact ⟨rfl, .rfl⟩
          | some fTys =>
            exact sp_nestedInnerAddrPins_list hL_new hL_ne ℓ₁ ℓ₂ nextIdx vs vs fTys
              (spValRelReborrow_refl_list (sp_containsLoan_list_false (by rw [SymVal.containsLoan] at hfr; exact hfr)))
        | variant tyId vid disc vs =>
          simp only [NestedInnerAddrPinsStep]
          by_cases hty : (tyId == id) = true
          · simp only [hty, ↓reduceIte]
            cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
            | none => exact ⟨rfl, .rfl⟩
            | some vTys =>
              exact sp_nestedInnerAddrPins_list hL_new hL_ne ℓ₁ ℓ₂ nextIdx vs vs vTys
                (spValRelReborrow_refl_list (sp_containsLoan_list_false (by rw [SymVal.containsLoan] at hfr; exact hfr)))
          · simp [Bool.eq_false_iff.mpr hty]
        | _ => simp [NestedInnerAddrPinsStep]
      · cases C with
        | tuple pre C' post =>
          simp only [SymValCtx.plug, NestedInnerAddrPinsStep]
          cases structFieldSymTys? krate id rs ts cs trs with
          | none => exact ⟨rfl, .rfl⟩
          | some fTys =>
            exact sp_nestedInnerAddrPins_list hL_new hL_ne ℓ₁ ℓ₂ nextIdx
              (pre ++ C'.plug (.borrowMut ℓ₀ v) :: post) (pre ++ C'.plug (.borrowMut ℓ_new v) :: post) fTys
              (spValRelReborrow_plug_list pre C' post v (sp_containsLoan_list_false (by rw [SymValCtx.plug, SymVal.containsLoan] at hfr; exact hfr)))
        | variant tyId vid disc pre C' post =>
          simp only [SymValCtx.plug, NestedInnerAddrPinsStep]
          by_cases hty : (tyId == id) = true
          · simp only [hty, ↓reduceIte]
            cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
            | none => exact ⟨rfl, .rfl⟩
            | some vTys =>
              exact sp_nestedInnerAddrPins_list hL_new hL_ne ℓ₁ ℓ₂ nextIdx
                (pre ++ C'.plug (.borrowMut ℓ₀ v) :: post) (pre ++ C'.plug (.borrowMut ℓ_new v) :: post) vTys
                (spValRelReborrow_plug_list pre C' post v (sp_containsLoan_list_false (by rw [SymValCtx.plug, SymVal.containsLoan] at hfr; exact hfr)))
          · simp [Bool.eq_false_iff.mpr hty]
        | _ => simp [SymValCtx.plug, NestedInnerAddrPinsStep]
    | array elemTy _ | slice elemTy =>
      rcases hrel with ⟨hfr, rfl | ⟨C, v, rfl, rfl⟩⟩
      · cases v₁ with
        | array _ es | slice _ es =>
          simpa only [NestedInnerAddrPinsStep] using
            sp_nestedInnerAddrPins_list hL_new hL_ne ℓ₁ ℓ₂ nextIdx es es (es.map fun _ => elemTy)
              (spValRelReborrow_refl_list (sp_containsLoan_list_false (by rw [SymVal.containsLoan] at hfr; exact hfr)))
        | _ => simp [NestedInnerAddrPinsStep]
      · cases C with
        | array _ pre C' post | slice _ pre C' post =>
          have hmap : ((pre ++ C'.plug (.borrowMut ℓ_new v) :: post).map fun _ => elemTy) =
              ((pre ++ C'.plug (.borrowMut ℓ₀ v) :: post).map fun _ => elemTy) := by simp
          simp only [SymValCtx.plug, NestedInnerAddrPinsStep, hmap]
          exact sp_nestedInnerAddrPins_list hL_new hL_ne ℓ₁ ℓ₂ nextIdx
            (pre ++ C'.plug (.borrowMut ℓ₀ v) :: post) (pre ++ C'.plug (.borrowMut ℓ_new v) :: post)
            ((pre ++ C'.plug (.borrowMut ℓ₀ v) :: post).map fun _ => elemTy)
            (spValRelReborrow_plug_list pre C' post v (sp_containsLoan_list_false (by rw [SymValCtx.plug, SymVal.containsLoan] at hfr; exact hfr)))
        | _ => simp [SymValCtx.plug, NestedInnerAddrPinsStep]
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never =>
      simp [NestedInnerAddrPinsStep]
  termination_by (sizeOf v₁, sizeOf τ)
  decreasing_by
    all_goals subst_vars
    all_goals try simp only [SymValCtx.plug]
    all_goals simp_wf
    all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)

  private theorem sp_nestedInnerAddrPins_list
      {L L' io io' : LLBC.Loan → LLBC.Loan} {placePin : BackSlotKey → List MrPlace}
      {ℓ₀ ℓ_new : LLBC.Loan} (hL_new : L' ℓ_new = L ℓ₀) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
      (ℓ₁ ℓ₂ : LLBC.Loan) (nextIdx : RegionVar → Nat) (vs₁ vs₂ : List SymVal) (τs : List SymTy)
      (hrel : List.Forall₂ (spValRelReborrow ℓ₀ ℓ_new) vs₁ vs₂) :
      (NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ₁ nextIdx vs₁ τs).2 =
        (NestedInnerAddrPinsList (GF := GF) krate L' io' (fun _ => []) ℓ₂ nextIdx vs₂ τs).2 ∧
      ((NestedInnerAddrPinsList (GF := GF) krate L io placePin ℓ₁ nextIdx vs₁ τs).1 ⊢@{IProp GF}
        (NestedInnerAddrPinsList (GF := GF) krate L' io' (fun _ => []) ℓ₂ nextIdx vs₂ τs).1) := by
    cases vs₁ with
    | nil => cases hrel; cases τs <;> simp [NestedInnerAddrPinsList]
    | cons v₁ vs₁' =>
      cases hrel with
      | cons hhd htl =>
        rename_i v₂ vs₂'
        cases τs with
        | nil => simp [NestedInnerAddrPinsList]
        | cons t ts =>
          simp only [NestedInnerAddrPinsList]
          obtain ⟨hn1, hp1⟩ := sp_nestedInnerAddrPins_step hL_new hL_ne ℓ₁ ℓ₂ nextIdx v₁ v₂ t hhd
          rw [hn1]
          obtain ⟨hn2, hp2⟩ := sp_nestedInnerAddrPins_list hL_new hL_ne ℓ₁ ℓ₂ _ vs₁' vs₂' ts htl
          exact ⟨hn2, BI.sep_mono hp1 hp2⟩
  termination_by (sizeOf vs₁, 0)
  decreasing_by
    all_goals subst_vars
    all_goals simp_wf
    all_goals (apply Prod.Lex.left; omega)
end

end SplitProjWriteTailHelpers

/-! ## Section 2: `reborrowMutLoanAbs` & `reborrowMutBorAbs` Soundness -/

section ReborrowMutAbsSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem sp_not_evalSymVal_containsLoanMut {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValEnv ctx} :
    ∀ {w : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω Γ w τ a →
      ∀ ℓ, w.containsLoanMut ℓ = false := by
  have hlist : ∀ {vs : List SymVal}, (∀ v ∈ vs, ∀ ℓ, v.containsLoanMut ℓ = false) →
      ∀ ℓ, (vs.attach.any fun ⟨f, _⟩ => f.containsLoanMut ℓ) = false :=
    fun ih ℓ => List.any_eq_false.mpr fun ⟨f, hf⟩ _ => by simp [ih f hf ℓ]
  intro w τ a hev
  exact EvalSymVal.rec
    (motive_1 := fun v _ _ _ => ∀ ℓ, v.containsLoanMut ℓ = false)
    (motive_2 := fun vs _ _ _ => ∀ v ∈ vs, ∀ ℓ, v.containsLoanMut ℓ = false)
    (motive_3 := fun vs _ _ _ => ∀ v ∈ vs, ∀ ℓ, v.containsLoanMut ℓ = false)
    (fun _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ => by simp [SymVal.containsLoanMut])
    (fun _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ => by simp [SymVal.containsLoanMut])
    (fun _ _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ _ => by simp [SymVal.containsLoanMut])
    (fun _ _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ _ => by simp [SymVal.containsLoanMut])
    (fun _ ih ℓ => by simpa [SymVal.containsLoanMut] using ih ℓ)
    (fun _ ih ℓ => by simpa [SymVal.containsLoanMut] using ih ℓ)
    (fun _ _ _ _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ _ _ _ => by simp [SymVal.containsLoanMut])
    (fun _ _ _ _ _ => by simp [SymVal.containsLoanMut]) (fun _ _ _ _ _ _ => by simp [SymVal.containsLoanMut])
    (fun _ ih ℓ => by simpa [SymVal.containsLoanMut] using ih ℓ)
    (fun _ _ _ ih ℓ => by simpa [SymVal.containsLoanMut] using hlist ih ℓ)
    (fun _ _ ih ℓ => by simpa [SymVal.containsLoanMut] using hlist ih ℓ)
    (fun _ _ ih ℓ => by simpa [SymVal.containsLoanMut] using hlist ih ℓ)
    (fun _ _ _ ih ℓ => by simpa [SymVal.containsLoanMut] using hlist ih ℓ)
    (fun _ _ _ ih ℓ => by simpa [SymVal.containsLoanMut] using hlist ih ℓ)
    (fun _ _ ih ℓ => ih ℓ)
    (fun _ _ _ ih ℓ => by simpa [SymVal.containsLoanMut] using hlist ih ℓ)
    (fun _ _ _ ih ℓ => by simpa [SymVal.containsLoanMut] using hlist ih ℓ)
    (fun _ _ hm => nomatch hm)
    (fun _ _ ih1 ih2 v hm => by rcases List.mem_cons.mp hm with rfl | h; exact ih1; exact ih2 v h)
    (fun _ hm => nomatch hm)
    (fun _ ih v hm => by rcases List.mem_cons.mp hm with rfl | h; exact ih; nomatch h)
    (fun _ _ ih1 ih2 v hm => by rcases List.mem_cons.mp hm with rfl | h; exact ih1; exact ih2 v h)
    hev

private theorem sp_evalSymVal_plug_borMut {opaqueAdts : List TypeDeclId}
    {ctx : PolyTyCtx Eff krate fd} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω₁ Ω₂ : SymState} {Γ₁ Γ₂ : SymValEnv ctx} {ℓ₀ ℓ_new : LLBC.Loan} {v : SymVal}
    (hvals : Γ₂ = Γ₁) (hstat : Ω₂.staticLoans = Ω₁.staticLoans)
    (hfind : ∀ ℓ t snap, findLoanShr? Ω₁ ℓ = some t → t.isHoleTarget = true → t.read? Ω₁ = some (.loanShr ℓ snap) →
      ∃ t', findLoanShr? Ω₂ ℓ = some t' ∧ t'.isHoleTarget = true ∧ t'.read? Ω₂ = some (.loanShr ℓ snap)) :
    ∀ {w₁ : SymVal} {τ : SymTy} {a : ctx.carrier τ},
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₁ Γ₁ w₁ τ a →
      ∀ (C : SymValCtx), C.insideLoanShr = false → w₁ = C.plug (.borrowMut ℓ₀ v) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ (C.plug (.borrowMut ℓ_new v)) τ a := by
  subst hvals
  intro w₁ τ a hev
  exact (EvalSymVal.rec
    (motive_1 := fun u τ a _ =>
      EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ u τ a ∧
      (∀ (C : SymValCtx), C.insideLoanShr = false → u = C.plug (.borrowMut ℓ₀ v) →
        EvalSymVal krate opaqueAdts ctx sglobSig Ω₂ Γ₂ (C.plug (.borrowMut ℓ_new v)) τ a))
    (motive_2 := fun vs el as' _ =>
      EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ₂ vs el as' ∧
      (∀ (pre post : List SymVal) (C : SymValCtx), C.insideLoanShr = false →
        vs = pre ++ C.plug (.borrowMut ℓ₀ v) :: post →
        EvalSymValList krate opaqueAdts ctx sglobSig Ω₂ Γ₂ (pre ++ C.plug (.borrowMut ℓ_new v) :: post) el as'))
    (motive_3 := fun vs τs tup _ =>
      EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ₂ vs τs tup ∧
      (∀ (pre post : List SymVal) (C : SymValCtx), C.insideLoanShr = false →
        vs = pre ++ C.plug (.borrowMut ℓ₀ v) :: post →
        EvalSymValTuple krate opaqueAdts ctx sglobSig Ω₂ Γ₂ (pre ++ C.plug (.borrowMut ℓ_new v) :: post) τs tup))
    (fun b => ⟨.bool b, fun C _ heq => by cases C <;> simp [SymValCtx.plug] at heq⟩)
    (fun uty n u hu => ⟨.uint uty n u hu, fun C _ heq => by cases C <;> simp [SymValCtx.plug] at heq⟩)
    (fun ity n i hi => ⟨.sint ity n i hi, fun C _ heq => by cases C <;> simp [SymValCtx.plug] at heq⟩)
    (fun c => ⟨.char c, fun C _ heq => by cases C <;> simp [SymValCtx.plug] at heq⟩)
    (fun hfp heq => ⟨.fnDef hfp heq, fun C _ heq' => by cases C <;> simp [SymValCtx.plug] at heq'⟩)
    (fun hty heq => ⟨.boxDerefPtr hty heq, fun C _ heq' => by cases C <;> simp [SymValCtx.plug] at heq'⟩)
    (fun hg hty heq => ⟨.sym hg hty heq, fun C _ heq' => by cases C <;> simp [SymValCtx.plug] at heq'⟩)
    (fun hg hty heq => ⟨.symB hg hty heq, fun C _ heq' => by cases C <;> simp [SymValCtx.plug] at heq'⟩)
    (fun hg hty heq => ⟨.symSliceAsArray hg hty heq, fun C _ heq' => by cases C <;> simp [SymValCtx.plug] at heq'⟩)
    (fun hg hty heq => ⟨.symBSliceAsArray hg hty heq, fun C _ heq' => by cases C <;> simp [SymValCtx.plug] at heq'⟩)
    (fun _ ih => ⟨.box ih.1, fun C hns heq => by
      cases C with
      | box C' =>
        simp only [SymValCtx.plug, SymVal.box.injEq] at heq
        exact .box (ih.2 C' (by simpa [SymValCtx.insideLoanShr] using hns) heq)
      | _ => simp [SymValCtx.plug] at heq⟩)
    (fun _ ih => ⟨.borrowMut ih.1, fun C hns heq => by
      cases C with
      | hole =>
        simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq
        rcases heq with ⟨_, rfl⟩; exact .borrowMut ih.1
      | borrowMut ℓ_b C' =>
        simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq
        rcases heq with ⟨rfl, heq'⟩
        exact .borrowMut (ih.2 C' (by simpa [SymValCtx.insideLoanShr] using hns) heq')
      | _ => simp [SymValCtx.plug] at heq⟩)
    (fun hf ht hr _ ih =>
      let ⟨_, hf', ht', hr'⟩ := hfind _ _ _ hf ht hr
      ⟨.borrowShrLocal hf' ht' hr' ih.1, fun C _ heq => by cases C <;> simp [SymValCtx.plug] at heq⟩)
    (fun hf ht hr _ ih =>
      let ⟨_, hf', ht', hr'⟩ := hfind _ _ _ hf ht hr
      ⟨.borrowRes hf' ht' hr' ih.1, fun C _ heq => by cases C <;> simp [SymValCtx.plug] at heq⟩)
    (fun hs hl hty heq => ⟨.borrowShrStatic hs hl hty heq, fun C _ heq' => by cases C <;> simp [SymValCtx.plug] at heq'⟩)
    (fun hs hnot hget hty heq =>
      ⟨.borrowShrDynStatic (by simpa [SymState.getStaticLoan?, hstat] using hs) hnot hget hty heq,
       fun C _ heq' => by cases C <;> simp [SymValCtx.plug] at heq'⟩)
    (fun _ ih => ⟨.loanShr ih.1, fun C hns heq => by
      cases C with
      | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
      | _ => simp [SymValCtx.plug] at heq⟩)
    (fun hty hlen _ ih => ⟨.array hty hlen ih.1, fun C hns heq => by
      cases C with
      | array et pre C' post =>
        simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq_es⟩
        exact .array hty (by simp [heq_es] at hlen; simp [← hlen]) (ih.2 pre post C' (by simpa [SymValCtx.insideLoanShr] using hns) heq_es)
      | _ => simp [SymValCtx.plug] at heq⟩)
    (fun hty _ ih => ⟨.slice hty ih.1, fun C hns heq => by
      cases C with
      | slice et pre C' post =>
        simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq_es⟩
        exact .slice hty (ih.2 pre post C' (by simpa [SymValCtx.insideLoanShr] using hns) heq_es)
      | _ => simp [SymValCtx.plug] at heq⟩)
    (fun hty _ ih => ⟨.arrayAsSlice hty ih.1, fun C hns heq => by
      cases C with
      | array et pre C' post =>
        simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq_es⟩
        exact .arrayAsSlice hty (ih.2 pre post C' (by simpa [SymValCtx.insideLoanShr] using hns) heq_es)
      | _ => simp [SymValCtx.plug] at heq⟩)
    (fun hty hlen _ ih => ⟨.sliceAsArray hty hlen ih.1, fun C hns heq => by
      cases C with
      | slice et pre C' post =>
        simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq_es⟩
        exact .sliceAsArray hty (by simp [heq_es] at hlen; simp [← hlen]) (ih.2 pre post C' (by simpa [SymValCtx.insideLoanShr] using hns) heq_es)
      | _ => simp [SymValCtx.plug] at heq⟩)
    (fun _ heq ha ih => ⟨.tuple ih.1 heq ha, fun C hns heq_v => by
      cases C with
      | tuple pre C' post =>
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq_v
        exact .tuple (ih.2 pre post C' (by simpa [SymValCtx.insideLoanShr] using hns) heq_v) heq ha
      | _ => simp [SymValCtx.plug] at heq_v⟩)
    (fun _ heq ih => ⟨.pattern ih.1 heq, fun C hns heq_v => .pattern (ih.2 C hns heq_v) heq⟩)
    (fun hfl _ hpk ih => ⟨.structAdt hfl ih.1 hpk, fun C hns heq_v => by
      cases C with
      | tuple pre C' post =>
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq_v
        exact .structAdt hfl (ih.2 pre post C' (by simpa [SymValCtx.insideLoanShr] using hns) heq_v) hpk
      | _ => simp [SymValCtx.plug] at heq_v⟩)
    (fun hfl _ hpk ih => ⟨.enumAdt hfl ih.1 hpk, fun C hns heq_v => by
      cases C with
      | variant tid vid disc pre C' post =>
        simp only [SymValCtx.plug, SymVal.variant.injEq] at heq_v; rcases heq_v with ⟨rfl, rfl, rfl, heq_fs⟩
        exact .enumAdt hfl (ih.2 pre post C' (by simpa [SymValCtx.insideLoanShr] using hns) heq_fs) hpk
      | _ => simp [SymValCtx.plug] at heq_v⟩)
    (fun elemTy => ⟨.nil elemTy, fun pre _ _ _ heq => by cases pre <;> simp at heq⟩)
    (fun _ _ ih1 ih2 => ⟨.cons ih1.1 ih2.1, fun pre post C hns heq => by
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq; rcases heq with ⟨h1, rfl⟩
        exact .cons (ih1.2 C hns h1) ih2.1
      | cons p ps =>
        simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, h2⟩
        exact .cons ih1.1 (ih2.2 ps post C hns h2)⟩)
    ⟨.nil, fun pre _ _ _ heq => by cases pre <;> simp at heq⟩
    (fun _ ih => ⟨.single ih.1, fun pre post C hns heq => by
      cases pre with
      | nil =>
        cases post with
        | nil => simp only [List.nil_append, List.cons.injEq, and_true] at heq; exact .single (ih.2 C hns heq)
        | cons _ _ => simp at heq
      | cons _ ps => cases ps <;> simp at heq⟩)
    (fun _ _ ih1 ih2 => ⟨.cons ih1.1 ih2.1, fun pre post C hns heq => by
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq; rcases heq with ⟨h1, h2⟩; subst h2
        exact .cons (ih1.2 C hns h1) ih2.1
      | cons p ps =>
        simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, h2⟩
        cases ps with
        | nil => exact .cons ih1.1 (ih2.2 [] post C hns h2)
        | cons p₂ ps' => exact .cons ih1.1 (ih2.2 (p₂ :: ps') post C hns h2)⟩)
    hev).2

private theorem sp_symValCtx_split_first_borMut :
    ∀ C : SymValCtx, C.insideLoanShr = false →
      C.insideBorrowMut = false ∨
      ∃ (C_out : SymValCtx) (ℓ_a : LLBC.Loan) (C_in : SymValCtx),
        C = C_out.comp (.borrowMut ℓ_a C_in) ∧ C_out.insideBorrowMut = false ∧ C_out.insideLoanShr = false := by
  intro C; induction C with
  | hole => intro _; exact Or.inl rfl
  | loanShr _ _ _ => intro hns; simp [SymValCtx.insideLoanShr] at hns
  | borrowMut ℓ_a C_in _ => intro _; exact Or.inr ⟨.hole, ℓ_a, C_in, rfl, rfl, rfl⟩
  | box C ih =>
    intro hns
    rcases ih (by simpa [SymValCtx.insideLoanShr] using hns) with hnb | ⟨Co, ℓ_a, Ci, rfl, h1, h2⟩
    · exact Or.inl (by simpa [SymValCtx.insideBorrowMut] using hnb)
    · exact Or.inr ⟨.box Co, ℓ_a, Ci, rfl, by simpa [SymValCtx.insideBorrowMut] using h1, by simpa [SymValCtx.insideLoanShr] using h2⟩
  | tuple pre C post ih =>
    intro hns
    rcases ih (by simpa [SymValCtx.insideLoanShr] using hns) with hnb | ⟨Co, ℓ_a, Ci, rfl, h1, h2⟩
    · exact Or.inl (by simpa [SymValCtx.insideBorrowMut] using hnb)
    · exact Or.inr ⟨.tuple pre Co post, ℓ_a, Ci, rfl, by simpa [SymValCtx.insideBorrowMut] using h1, by simpa [SymValCtx.insideLoanShr] using h2⟩
  | variant tid vid d pre C post ih =>
    intro hns
    rcases ih (by simpa [SymValCtx.insideLoanShr] using hns) with hnb | ⟨Co, ℓ_a, Ci, rfl, h1, h2⟩
    · exact Or.inl (by simpa [SymValCtx.insideBorrowMut] using hnb)
    · exact Or.inr ⟨.variant tid vid d pre Co post, ℓ_a, Ci, rfl, by simpa [SymValCtx.insideBorrowMut] using h1, by simpa [SymValCtx.insideLoanShr] using h2⟩
  | array et pre C post ih =>
    intro hns
    rcases ih (by simpa [SymValCtx.insideLoanShr] using hns) with hnb | ⟨Co, ℓ_a, Ci, rfl, h1, h2⟩
    · exact Or.inl (by simpa [SymValCtx.insideBorrowMut] using hnb)
    · exact Or.inr ⟨.array et pre Co post, ℓ_a, Ci, rfl, by simpa [SymValCtx.insideBorrowMut] using h1, by simpa [SymValCtx.insideLoanShr] using h2⟩
  | slice et pre C post ih =>
    intro hns
    rcases ih (by simpa [SymValCtx.insideLoanShr] using hns) with hnb | ⟨Co, ℓ_a, Ci, rfl, h1, h2⟩
    · exact Or.inl (by simpa [SymValCtx.insideBorrowMut] using hnb)
    · exact Or.inr ⟨.slice et pre Co post, ℓ_a, Ci, rfl, by simpa [SymValCtx.insideBorrowMut] using h1, by simpa [SymValCtx.insideLoanShr] using h2⟩

private def spStripTopPat : SymTy → SymTy
  | .pattern base _ => spStripTopPat base
  | τ => τ

private theorem spStripTopPat_not_pattern : ∀ (τ b : SymTy) (p : TypePattern), spStripTopPat τ ≠ .pattern b p
  | .pattern base _, b, p => spStripTopPat_not_pattern base b p
  | .scalar _, _, _ | .tuple _, _, _ | .adt _ _ _ _ _, _, _ | .array _ _, _, _ | .slice _, _, _ | .box _, _, _
  | .ref _ _ _, _, _ | .rawPtr _ _, _, _ | .fnPtr _ _, _, _ | .fnDef _ _, _, _ | .typeVar _, _, _ | .traitType _ _, _, _ | .never, _, _ =>
    fun h => by cases h

private theorem sp_anonValMutPayloads_stripTopPat
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId)
    (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (placePin : BackSlotKey → List MrPlace)
    (v : SymVal) (v_llbc : LLBCVal) :
    ∀ τ : SymTy,
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin v (spStripTopPat τ) v_llbc =
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin v τ v_llbc
  | .pattern base _ => by
    rw [spStripTopPat, sp_anonValMutPayloads_stripTopPat sc L γt slotRes U Ω env_exec placePin v v_llbc base]
    conv => rhs; rw [AnonValMutPayloads.eq_def]
  | .scalar _ | .tuple _ | .adt _ _ _ _ _ | .array _ _ | .slice _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnPtr _ _ | .fnDef _ _ | .typeVar _ | .traitType _ _ | .never => rfl

private theorem sp_containsLoan_ctx_list {pre post : List SymVal} {C : SymValCtx} {ℓ : LLBC.Loan}
    (h : ((pre ++ C.plug (.bool false) :: post).attach.any fun ⟨x, _⟩ => x.containsLoan ℓ) = false) :
    (∀ x ∈ pre, x.containsLoan ℓ = false) ∧ (∀ x ∈ post, x.containsLoan ℓ = false) ∧
      (C.plug (.bool false)).containsLoan ℓ = false := by
  rw [List.any_eq_false] at h
  exact ⟨fun x hx => Bool.eq_false_iff.mpr (h ⟨x, List.mem_append_left _ hx⟩ (List.mem_attach _ _)),
    fun x hx => Bool.eq_false_iff.mpr (h ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hx)⟩ (List.mem_attach _ _)),
    Bool.eq_false_iff.mpr (h ⟨C.plug (.bool false), List.mem_append_right _ (.head _)⟩ (List.mem_attach _ _))⟩

theorem sp_anonValMutPayloads_unchanged
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {L L' : LLBC.Loan → LLBC.Loan} {slotRes₀ slotRes' : SlotResMap sc.ctx GF}
    {U U' : LLBC.Loan → Option Nat} {Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv sc.ctx}
    {placePin : BackSlotKey → List MrPlace} {ℓ_new : LLBC.Loan}
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hsr_ne : ∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan ℓ) = slotRes₀ (.loan ℓ))
    (hU_eq : ∀ ℓ, ℓ ≠ ℓ_new → U' (L' ℓ) = U (L ℓ))
    (hvals : env₂.vals = env₁.vals)
    (hev₁₂ : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ env₂.vals w τ_in a_in)
    {v : SymVal} (hfr : v.containsLoan ℓ_new = false) (τ : SymTy) (v_llbc : LLBCVal) :
    AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes₀ U sc.opaqueAdts sc.sglobSig Ω₁ env₁ placePin v τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes' U' sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) v τ v_llbc := by
  have hU_congr :
      ∀ {w : SymVal} {t : SymTy} {vl : LLBCVal}, w.containsLoan ℓ_new = false →
        AnonValMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes' U sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) w t vl ⊢@{IProp GF}
          AnonValMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes' U' sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) w t vl := by
    have hlist : ∀ (ws : List SymVal) (ts : List SymTy) (vls : List LLBCVal),
        (∀ x ∈ ws, ∀ t vl, AnonValMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes' U sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) x t vl ⊢@{IProp GF}
          AnonValMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes' U' sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) x t vl) →
        AnonValMutPayloadsList sc.env sc.ctx sc.bridge L' γt slotRes' U sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) ws ts vls ⊢@{IProp GF}
          AnonValMutPayloadsList sc.env sc.ctx sc.bridge L' γt slotRes' U' sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) ws ts vls := by
      intro ws; induction ws with
      | nil => intro ts vls _; cases ts <;> rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      | cons x xs ihx =>
        intro ts vls hx; cases ts with
        | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
        | cons t ts' =>
          rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
          exact BI.sep_mono (hx x (.head _) t (vls.headD .unit)) (ihx ts' vls.tail fun z hz => hx z (.tail _ hz))
    intro w; induction w using SymVal.ind with
    | box w_in ih =>
      intro t vl hw
      rw [← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U Ω₂ env₂ (fun _ => []) (.box w_in) vl t,
          ← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U' Ω₂ env₂ (fun _ => []) (.box w_in) vl t]
      generalize hτ : spStripTopPat t = t'; cases t' with
      | pattern b p => exact False.elim (spStripTopPat_not_pattern t b p hτ)
      | box t_in => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact ih (by simpa [SymVal.containsLoan] using hw)
      | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | borrowMut ℓ w_in _ =>
      intro t vl hw; simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hw
      rw [← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U Ω₂ env₂ (fun _ => []) (.borrowMut ℓ w_in) vl t,
          ← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U' Ω₂ env₂ (fun _ => []) (.borrowMut ℓ w_in) vl t]
      generalize hτ : spStripTopPat t = t'; cases t' with
      | pattern b p => exact False.elim (spStripTopPat_not_pattern t b p hτ)
      | ref ρ t_in kd =>
        cases kd with
        | Shared => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
        | Mut =>
          rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
          split
          · exact .rfl
          · cases sc.env.resolve? t_in with
            | some _ => exact .rfl
            | none =>
              iintro ⟨%a_in, %hp, Hwand, Hpins⟩; iexists a_in; isplitr; { ipureintro; exact hp }
              iframe Hpins; iintro %L'' %Γ' %ΓB' %S' %vsB' %Fw %hc Hfrac
              icases Hwand $$ %L'' %Γ' %ΓB' %S' %vsB' %Fw %hc Hfrac with ⟨Hpay, Hshr⟩
              iframe Hshr
              have hpeq : LoanMutSlotPayload sc.env sc.ctx sc.bridge L' γt slotRes' U (.loan ℓ) t_in a_in =
                  LoanMutSlotPayload sc.env sc.ctx sc.bridge L' γt slotRes' U' (.loan ℓ) t_in a_in := by
                have hUL : U' (L' ℓ) = U (L' ℓ) := by rw [hU_eq ℓ (Ne.symm hw.1), hL_ne ℓ (Ne.symm hw.1)]
                unfold LoanMutSlotPayload; dsimp only; rw [hUL]
              rw [← hpeq]; iexact Hpay
      | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | tuple fs ih =>
      intro t vl hw; have hfs := sp_containsLoan_list_false (by rw [SymVal.containsLoan] at hw; exact hw)
      rw [← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U Ω₂ env₂ (fun _ => []) (.tuple fs) vl t,
          ← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U' Ω₂ env₂ (fun _ => []) (.tuple fs) vl t]
      generalize hτ : spStripTopPat t = t'; cases t' with
      | pattern b p => exact False.elim (spStripTopPat_not_pattern t b p hτ)
      | tuple ts => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact hlist fs ts _ fun x hx _ _ => ih x hx (hfs x hx)
      | adt id rs ts cs trs =>
        rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
        cases structFieldSymTys? krate id rs ts cs trs with
        | none => exact .rfl
        | some fTys => exact hlist fs fTys _ fun x hx _ _ => ih x hx (hfs x hx)
      | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | variant tyId vid disc fs ih =>
      intro t vl hw; have hfs := sp_containsLoan_list_false (by rw [SymVal.containsLoan] at hw; exact hw)
      rw [← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U Ω₂ env₂ (fun _ => []) (.variant tyId vid disc fs) vl t,
          ← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U' Ω₂ env₂ (fun _ => []) (.variant tyId vid disc fs) vl t]
      generalize hτ : spStripTopPat t = t'; cases t' with
      | pattern b p => exact False.elim (spStripTopPat_not_pattern t b p hτ)
      | adt id rs ts cs trs =>
        rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only; split
        · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | none => exact .rfl
          | some vTys => exact hlist fs vTys _ fun x hx _ _ => ih x hx (hfs x hx)
        · exact .rfl
      | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | array et es ih =>
      intro t vl hw; have hes := sp_containsLoan_list_false (by rw [SymVal.containsLoan] at hw; exact hw)
      rw [← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U Ω₂ env₂ (fun _ => []) (.array et es) vl t,
          ← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U' Ω₂ env₂ (fun _ => []) (.array et es) vl t]
      generalize hτ : spStripTopPat t = t'; cases t' with
      | pattern b p => exact False.elim (spStripTopPat_not_pattern t b p hτ)
      | array elemTy _ | slice elemTy =>
        rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
        exact hlist es (es.map fun _ => elemTy) _ fun x hx _ _ => ih x hx (hes x hx)
      | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | slice et es ih =>
      intro t vl hw; have hes := sp_containsLoan_list_false (by rw [SymVal.containsLoan] at hw; exact hw)
      rw [← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U Ω₂ env₂ (fun _ => []) (.slice et es) vl t,
          ← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U' Ω₂ env₂ (fun _ => []) (.slice et es) vl t]
      generalize hτ : spStripTopPat t = t'; cases t' with
      | pattern b p => exact False.elim (spStripTopPat_not_pattern t b p hτ)
      | array elemTy _ | slice elemTy =>
        rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
        exact hlist es (es.map fun _ => elemTy) _ fun x hx _ _ => ih x hx (hes x hx)
      | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | loanShr _ _ _ | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
    | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
      intro t vl _
      rw [AnonValMutPayloads_emp_of_leaf sc.env sc.ctx sc.bridge L' γt slotRes' U sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) trivial t vl,
          AnonValMutPayloads_emp_of_leaf sc.env sc.ctx sc.bridge L' γt slotRes' U' sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) trivial t vl]
  have hfold_max : ∀ (xs : List Nat) (acc : Nat), acc ≤ xs.foldl Nat.max acc ∧ ∀ x ∈ xs, x ≤ xs.foldl Nat.max acc := by
    intro xs; induction xs with
    | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
    | cons x xs ih =>
      intro acc; dsimp only [List.foldl]
      obtain ⟨h1, h2⟩ := ih (Nat.max acc x)
      exact ⟨Nat.le_trans (Nat.le_max_left acc x) h1, fun y hy => by
        rcases List.mem_cons.mp hy with rfl | htl
        · exact Nat.le_trans (Nat.le_max_right acc y) h1
        · exact h2 y htl⟩
  refine (AnonValMutPayloads_congr_L sc.env sc.ctx sc.bridge γt slotRes₀ U sc.opaqueAdts sc.sglobSig Ω₁ env₁ placePin v τ v_llbc
    (fun ℓ hl => (hL_ne ℓ fun he => by subst he; rw [hfr] at hl; cases hl).symm)).trans ?_
  refine (AnonValMutPayloads_congr_eval_guarded sc.env sc.ctx sc.bridge (L₁ := L') (L₂ := L') γt U sc.opaqueAdts sc.sglobSig τ v_llbc
    (fun _ _ => rfl)
    (fun ℓ τ' a hl => by rw [hsr_ne ℓ fun he => by subst he; rw [hfr] at hl; cases hl])
    (fun w τ_in a_in _ _ _ => hev₁₂ w τ_in a_in)
    (fun _ _ _ => hvals ▸ rfl)
    (fun _ _ _ _ hg => hvals ▸ hg)
    (fun ℓ w τ_in _ _ => by
      let ℓ_d : LLBC.Loan := (loansInVal w).foldl Nat.max 0 + 1
      have hw_fr : w.containsLoan ℓ_d = false := Bool.eq_false_iff.mpr fun hc => by
        have := (hfold_max (loansInVal w) 0).2 ℓ_d ((mem_loansInVal_iff ℓ_d w).mpr hc); omega
      exact (sp_nestedInnerAddrPins_step (L := L') (L' := L') (io := env₁.innerOrigin) (io' := env₂.innerOrigin)
        (placePin := placePin) (ℓ₀ := ℓ_d) (ℓ_new := ℓ_d) rfl (fun _ _ => rfl) ℓ ℓ (fun _ => 0) w w τ_in ⟨hw_fr, Or.inl rfl⟩).2)).trans
    (hU_congr hfr)

private theorem sp_anonValMutPayloads_spine
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {L L' : LLBC.Loan → LLBC.Loan} {slotRes₀ slotRes' : SlotResMap sc.ctx GF}
    {U U' : LLBC.Loan → Option Nat} {Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv sc.ctx}
    {placePin : BackSlotKey → List MrPlace} {ℓ_new : LLBC.Loan}
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hsr_ne : ∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan ℓ) = slotRes₀ (.loan ℓ))
    (hU_eq : ∀ ℓ, ℓ ≠ ℓ_new → U' (L' ℓ) = U (L ℓ))
    (hvals : env₂.vals = env₁.vals)
    (hev₁₂ : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₁ env₁.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ env₂.vals w τ_in a_in)
    {u₁ u₂ : SymVal}
    (hbase : ∀ τ_h v_l, (∀ b p, τ_h ≠ .pattern b p) →
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes₀ U sc.opaqueAdts sc.sglobSig Ω₁ env₁ placePin u₁ τ_h v_l ⊢@{IProp GF}
      AnonValMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes' U' sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) u₂ τ_h v_l) :
    ∀ (C_out : SymValCtx), C_out.insideBorrowMut = false → C_out.insideLoanShr = false →
      (C_out.plug (.bool false)).containsLoan ℓ_new = false →
      ∀ (τ : SymTy) (v_llbc : LLBCVal),
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes₀ U sc.opaqueAdts sc.sglobSig Ω₁ env₁ placePin (C_out.plug u₁) τ v_llbc ⊢@{IProp GF}
        AnonValMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes' U' sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) (C_out.plug u₂) τ v_llbc := by
  have hlist : ∀ (pre post : List SymVal) {m₁ m₂ : SymVal},
      (∀ x ∈ pre, x.containsLoan ℓ_new = false) → (∀ x ∈ post, x.containsLoan ℓ_new = false) →
      (∀ τ_m v_m, AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes₀ U sc.opaqueAdts sc.sglobSig Ω₁ env₁ placePin m₁ τ_m v_m ⊢@{IProp GF}
        AnonValMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes' U' sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) m₂ τ_m v_m) →
      ∀ (τs : List SymTy) (vls : List LLBCVal),
        AnonValMutPayloadsList sc.env sc.ctx sc.bridge L γt slotRes₀ U sc.opaqueAdts sc.sglobSig Ω₁ env₁ placePin (pre ++ m₁ :: post) τs vls ⊢@{IProp GF}
        AnonValMutPayloadsList sc.env sc.ctx sc.bridge L' γt slotRes' U' sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) (pre ++ m₂ :: post) τs vls := by
    intro pre post m₁ m₂ hpre hpost hm; induction pre with
    | nil =>
      intro τs vls; cases τs with
      | nil => simp only [List.nil_append]; rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      | cons t ts =>
        simp only [List.nil_append]
        rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
        refine BI.sep_mono (hm t (vls.headD .unit)) ?_
        clear hm t; revert ts; generalize vls.tail = vls'
        induction post generalizing vls' with
        | nil => intro ts; cases ts <;> rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
        | cons q qs ihq =>
          intro ts; cases ts with
          | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
          | cons t' ts' =>
            rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
            exact BI.sep_mono (sp_anonValMutPayloads_unchanged sc γt hL_ne hsr_ne hU_eq hvals hev₁₂ (hpost q (.head _)) t' _)
              (ihq (fun z hz => hpost z (.tail _ hz)) vls'.tail ts')
    | cons p ps ihp =>
      intro τs vls; cases τs with
      | nil => simp only [List.cons_append]; rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      | cons t ts =>
        simp only [List.cons_append]
        rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
        exact BI.sep_mono (sp_anonValMutPayloads_unchanged sc γt hL_ne hsr_ne hU_eq hvals hev₁₂ (hpre p (.head _)) t _)
          (ihp (fun z hz => hpre z (.tail _ hz)) ts vls.tail)
  intro C_out; induction C_out with
  | hole =>
    intro _ _ _ τ v_llbc
    simp only [SymValCtx.plug]
    rw [← sp_anonValMutPayloads_stripTopPat sc L γt slotRes₀ U Ω₁ env₁ placePin u₁ v_llbc τ,
        ← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U' Ω₂ env₂ (fun _ => []) u₂ v_llbc τ]
    exact hbase (spStripTopPat τ) v_llbc (spStripTopPat_not_pattern τ)
  | borrowMut _ _ _ => intro hnb; simp [SymValCtx.insideBorrowMut] at hnb
  | loanShr _ _ _ => intro _ hns; simp [SymValCtx.insideLoanShr] at hns
  | box C ih =>
    intro hnb hns hfr τ v_llbc; simp only [SymValCtx.plug]
    rw [← sp_anonValMutPayloads_stripTopPat sc L γt slotRes₀ U Ω₁ env₁ placePin (.box (C.plug u₁)) v_llbc τ,
        ← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U' Ω₂ env₂ (fun _ => []) (.box (C.plug u₂)) v_llbc τ]
    generalize hτ : spStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (spStripTopPat_not_pattern τ b p hτ)
    | box t_in =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns)
        (by simpa [SymValCtx.plug, SymVal.containsLoan] using hfr) t_in _
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | tuple pre C post ih =>
    intro hnb hns hfr τ v_llbc
    obtain ⟨hpre, hpost, hfr'⟩ := sp_containsLoan_ctx_list (by simpa [SymValCtx.plug, SymVal.containsLoan] using hfr)
    have ihm := ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns) hfr'
    simp only [SymValCtx.plug]
    rw [← sp_anonValMutPayloads_stripTopPat sc L γt slotRes₀ U Ω₁ env₁ placePin (.tuple (pre ++ C.plug u₁ :: post)) v_llbc τ,
        ← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U' Ω₂ env₂ (fun _ => []) (.tuple (pre ++ C.plug u₂ :: post)) v_llbc τ]
    generalize hτ : spStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (spStripTopPat_not_pattern τ b p hτ)
    | tuple ts => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact hlist pre post hpre hpost ihm ts _
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
      cases structFieldSymTys? krate id rs ts cs trs with
      | none => exact .rfl
      | some fTys => exact hlist pre post hpre hpost ihm fTys _
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | variant tid vid d pre C post ih =>
    intro hnb hns hfr τ v_llbc
    obtain ⟨hpre, hpost, hfr'⟩ := sp_containsLoan_ctx_list (by simpa [SymValCtx.plug, SymVal.containsLoan] using hfr)
    have ihm := ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns) hfr'
    simp only [SymValCtx.plug]
    rw [← sp_anonValMutPayloads_stripTopPat sc L γt slotRes₀ U Ω₁ env₁ placePin (.variant tid vid d (pre ++ C.plug u₁ :: post)) v_llbc τ,
        ← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U' Ω₂ env₂ (fun _ => []) (.variant tid vid d (pre ++ C.plug u₂ :: post)) v_llbc τ]
    generalize hτ : spStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (spStripTopPat_not_pattern τ b p hτ)
    | adt id rs ts cs trs =>
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only; split
      · cases enumVariantFieldSymTys? krate id vid d rs ts cs trs with
        | none => exact .rfl
        | some vTys => exact hlist pre post hpre hpost ihm vTys _
      · exact .rfl
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | array et pre C post ih =>
    intro hnb hns hfr τ v_llbc
    obtain ⟨hpre, hpost, hfr'⟩ := sp_containsLoan_ctx_list (by simpa [SymValCtx.plug, SymVal.containsLoan] using hfr)
    have ihm := ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns) hfr'
    simp only [SymValCtx.plug]
    rw [← sp_anonValMutPayloads_stripTopPat sc L γt slotRes₀ U Ω₁ env₁ placePin (.array et (pre ++ C.plug u₁ :: post)) v_llbc τ,
        ← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U' Ω₂ env₂ (fun _ => []) (.array et (pre ++ C.plug u₂ :: post)) v_llbc τ]
    generalize hτ : spStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (spStripTopPat_not_pattern τ b p hτ)
    | array elemTy _ | slice elemTy =>
      have hmap : ((pre ++ C.plug u₂ :: post).map fun _ => elemTy) = ((pre ++ C.plug u₁ :: post).map fun _ => elemTy) := by simp
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only; rw [hmap]
      exact hlist pre post hpre hpost ihm ((pre ++ C.plug u₁ :: post).map fun _ => elemTy) _
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  | slice et pre C post ih =>
    intro hnb hns hfr τ v_llbc
    obtain ⟨hpre, hpost, hfr'⟩ := sp_containsLoan_ctx_list (by simpa [SymValCtx.plug, SymVal.containsLoan] using hfr)
    have ihm := ih (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns) hfr'
    simp only [SymValCtx.plug]
    rw [← sp_anonValMutPayloads_stripTopPat sc L γt slotRes₀ U Ω₁ env₁ placePin (.slice et (pre ++ C.plug u₁ :: post)) v_llbc τ,
        ← sp_anonValMutPayloads_stripTopPat sc L' γt slotRes' U' Ω₂ env₂ (fun _ => []) (.slice et (pre ++ C.plug u₂ :: post)) v_llbc τ]
    generalize hτ : spStripTopPat τ = τ'; cases τ' with
    | pattern b p => exact False.elim (spStripTopPat_not_pattern τ b p hτ)
    | array elemTy _ | slice elemTy =>
      have hmap : ((pre ++ C.plug u₂ :: post).map fun _ => elemTy) = ((pre ++ C.plug u₁ :: post).map fun _ => elemTy) := by simp
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only; rw [hmap]
      exact hlist pre post hpre hpost ihm ((pre ++ C.plug u₁ :: post).map fun _ => elemTy) _
    | ref _ _ kd => cases kd <;> rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
    | _ => rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]

private theorem sp_extTreeMap_erase_cons_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) {k : α} {v : β} (hm : m[k]? = some v) :
    m.toList.Perm ((k, v) :: (m.erase k).toList) := by
  refine cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup m)
    (List.nodup_cons.mpr ⟨fun hc => by
      have := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mp hc
      rw [Std.ExtTreeMap.getElem?_erase] at this; simp [Std.ReflCmp.compare_self] at this,
      cntExtTreeMap_toList_nodup (m.erase k)⟩) fun ⟨k', w⟩ => ?_
  rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons,
      Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
  by_cases hkk : k' = k
  · subst hkk; simp [hm, Std.ReflCmp.compare_self, eq_comm]
  · have hc : ¬ (cmp k k' = Ordering.eq) := fun h => hkk (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
    simp [hc, hkk]

theorem sp_anonMutPayloads_hole_write
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {L L' : LLBC.Loan → LLBC.Loan} {slotRes₀ slotRes' : SlotResMap sc.ctx GF}
    {U U' : LLBC.Loan → Option Nat} {Ω Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv sc.ctx}
    {anonTy? : LLBC.Unnamed → Option SymTy} {anonApp? : LLBC.Unnamed → Option TyApp}
    {placePin : BackSlotKey → List MrPlace} {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    {h : SymHole} {w_old w_new : SymVal} {ℓ_new : LLBC.Loan}
    (hread : h.read? Ω = some w_old) (hwrite : h.write? Ω w_new = some Ω₁)
    (hns : h.insideLoanShr = false) (hfreshLoan : Ω.LoanFresh ℓ_new)
    (han_Ω₂ : Ω₂.anons = Ω₁.anons)
    (hllbc_ne : ∀ u, (∀ C, h ≠ .anonHole u C) → llbcAnon' u = llbcAnon u)
    (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hsr_ne : ∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan ℓ) = slotRes₀ (.loan ℓ))
    (hU_eq : ∀ ℓ, ℓ ≠ ℓ_new → U' (L' ℓ) = U (L ℓ))
    (hvals : env₂.vals = env₁.vals)
    (hev₁₂ : ∀ w τ_in (a_in : sc.ctx.carrier τ_in),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env₁.vals w τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ env₂.vals w τ_in a_in)
    (han_slot : ∀ u C τ_u, h = .anonHole u C → Ω.getAnon? u = some (C.plug w_old) →
      anonTy? u = some τ_u → anonApp? u = none →
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes₀ U sc.opaqueAdts sc.sglobSig Ω env₁ placePin (C.plug w_old) τ_u (llbcAnon u) ⊢@{IProp GF}
      AnonValMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes' U' sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => []) (C.plug w_new) τ_u (llbcAnon' u)) :
    AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes₀ U sc.opaqueAdts sc.sglobSig anonTy? placePin Ω env₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes' U' sc.opaqueAdts sc.sglobSig anonTy? (fun _ => []) Ω₂ env₂ anonApp? llbcAnon' := by
  have hother : ∀ u' v', (∀ C, h ≠ .anonHole u' C) → Ω.getAnon? u' = some v' →
      AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes₀ U sc.opaqueAdts sc.sglobSig anonTy? placePin Ω env₁ anonApp? u' v' (llbcAnon u') ⊢@{IProp GF}
      AnonMutSlot sc.env sc.ctx sc.bridge L' γt slotRes' U' sc.opaqueAdts sc.sglobSig anonTy? (fun _ => []) Ω₂ env₂ anonApp? u' v' (llbcAnon' u') := fun u' v' hne hu' => by
    rw [hllbc_ne u' hne]; unfold AnonMutSlot; cases anonTy? u' <;> cases anonApp? u' <;> try exact .rfl
    exact sp_anonValMutPayloads_unchanged sc γt hL_ne hsr_ne hU_eq hvals hev₁₂
      (Bool.eq_false_iff.mpr fun hc => hfreshLoan (Or.inr (Or.inl ⟨u', v', hu', hc⟩))) _ _
  cases h with
  | localHole x C =>
    have han1 : Ω₁.anons = Ω.anons := Std.ExtTreeMap.ext_getElem? fun _ => SymHole.write?_anons_eq_of_local hwrite
    unfold AnonMutPayloads; rw [han_Ω₂, han1]
    refine BigSepL.bigSepL_mono fun {_} {p} hm => ?_
    exact hother p.1 p.2 (fun _ hc => by cases hc) ((Ω.getAnon?_eq_some_iff_mem_toList p.1 p.2).mpr (List.mem_of_getElem? hm))
  | anonHole u C =>
    simp only [SymHole.read?] at hread; cases hu0 : Ω.getAnon? u <;> simp [hu0] at hread
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    simp only [SymHole.write?, hu0, SymValCtx.extract?_plug] at hwrite; cases hwrite
    have hu1 : Ω₂.anons[u]? = some (C.plug w_new) := by
      rw [han_Ω₂]; exact SymState.getAnon?_setAnon_self Ω u (C.plug w_new)
    have her_eq : Ω₂.anons.erase u = Ω.anons.erase u := by
      rw [han_Ω₂]; dsimp only [SymState.setAnon]
      apply Std.ExtTreeMap.ext_getElem?; intro u'
      rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase]
      by_cases heq : compare u u' = .eq <;> simp [heq]
    unfold AnonMutPayloads
    refine (BigSepL.bigSepL_perm (sp_extTreeMap_erase_cons_perm Ω.anons hu0)).mp.trans ?_
    refine BigSepL.bigSepL_cons.mp.trans ?_
    refine .trans ?_ (BigSepL.bigSepL_perm (sp_extTreeMap_erase_cons_perm Ω₂.anons hu1)).mpr
    refine .trans ?_ BigSepL.bigSepL_cons.mpr
    refine BI.sep_mono ?_ ?_
    · unfold AnonMutSlot
      cases hτ : anonTy? u with
      | none => exact .rfl
      | some τ_u =>
        cases ha : anonApp? u with
        | some _ => exact .rfl
        | none => exact han_slot u C τ_u rfl hu0 hτ ha
    · rw [her_eq]; refine BigSepL.bigSepL_mono fun {_} {p} hm => ?_
      have hm0 := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mp (List.mem_of_getElem? hm)
      rw [Std.ExtTreeMap.getElem?_erase] at hm0
      have hne_u : p.1 ≠ u := fun he => by subst he; simp [Std.ReflCmp.compare_self] at hm0
      have hc : ¬ (compare u p.1 = .eq) := fun h => hne_u (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm
      simp only [hc, ↓reduceIte] at hm0
      exact hother p.1 p.2 (fun _ he => hne_u (SymHole.anonHole.inj he).1.symm) hm0

private theorem sp_substLoan_plug_single_borMut {ℓ₀ ℓ_new : LLBC.Loan} {v : SymVal}
    (hv_bm : v.countBorrowMut ℓ₀ = 0) (hv_lm : ∀ ℓ, v.containsLoanMut ℓ = false)
    (hv_ls : v.containsLoanShr ℓ₀ = false) (hv_bs : v.containsBorrowShrRes ℓ₀ = false) :
    ∀ (C_in : SymValCtx),
      (C_in.plug (.bool false)).countBorrowMut ℓ₀ = 0 →
      (∀ ℓ, (C_in.plug (.bool false)).containsLoanMut ℓ = false) →
      (C_in.plug (.bool false)).containsLoanShr ℓ₀ = false →
      (C_in.plug (.bool false)).containsBorrowShrRes ℓ₀ = false →
      (C_in.plug (.borrowMut ℓ₀ v)).substLoan ℓ_new ℓ₀ = C_in.plug (.borrowMut ℓ_new v) := by
  have hval_id : ∀ (w : SymVal),
      w.countBorrowMut ℓ₀ = 0 → (∀ ℓ, w.containsLoanMut ℓ = false) →
      w.containsLoanShr ℓ₀ = false → w.containsBorrowShrRes ℓ₀ = false →
      w.substLoan ℓ_new ℓ₀ = w := by
    intro w; induction w using SymVal.ind with
    | loanMut ℓ' _ => intro _ hlm _ _; have := hlm ℓ'; simp [SymVal.containsLoanMut] at this
    | borrowShr ℓ' _ | borrowRes ℓ' _ =>
      intro _ _ _ hbs; simp only [SymVal.containsBorrowShrRes, beq_eq_false_iff_ne] at hbs
      simp [SymVal.substLoan, beq_false_of_ne (Ne.symm hbs)]
    | loanShr ℓ' sn ih =>
      intro hbm hlm hls hbs
      rw [SymVal.countBorrowMut.eq_def] at hbm
      simp only [SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hls
      simp only [SymVal.substLoan, beq_false_of_ne (Ne.symm hls.1), Bool.false_eq_true, ↓reduceIte]
      exact congrArg (SymVal.loanShr ℓ') (ih hbm (fun ℓ => by simpa [SymVal.containsLoanMut] using hlm ℓ) hls.2 (by simpa [SymVal.containsBorrowShrRes] using hbs))
    | borrowMut ℓ' w' ih =>
      intro hbm hlm hls hbs
      rw [SymVal.countBorrowMut.eq_def] at hbm; dsimp only at hbm
      have hne : ℓ' ≠ ℓ₀ := fun he => by subst he; simp at hbm
      simp only [beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte] at hbm
      simp only [SymVal.substLoan, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (SymVal.borrowMut ℓ') (ih (by omega) (fun ℓ => by simpa [SymVal.containsLoanMut] using hlm ℓ) (by simpa [SymVal.containsLoanShr] using hls) (by simpa [SymVal.containsBorrowShrRes] using hbs))
    | box w' ih =>
      intro hbm hlm hls hbs; rw [SymVal.countBorrowMut.eq_def] at hbm
      simpa [SymVal.substLoan] using ih hbm (fun ℓ => by simpa [SymVal.containsLoanMut] using hlm ℓ) (by simpa [SymVal.containsLoanShr] using hls) (by simpa [SymVal.containsBorrowShrRes] using hbs)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      intro hbm hlm hls hbs
      rw [SymVal.countBorrowMut.eq_def] at hbm; dsimp only at hbm
      have hmap : (fs.attach.map fun ⟨f, _⟩ => f.substLoan ℓ_new ℓ₀) = fs := by
        have hzero : ∀ f ∈ fs, f.countBorrowMut ℓ₀ = 0 := fun f hf => by
          obtain ⟨a, b, rfl⟩ := List.append_of_mem hf
          have hsum : ((a ++ f :: b).attach.map fun ⟨x, _⟩ => x.countBorrowMut ℓ₀).sum =
              ((a ++ f :: b).map fun x => x.countBorrowMut ℓ₀).sum := by
            rw [List.attach_map_val]
          rw [hsum] at hbm; simp [List.map_append, List.sum_append] at hbm; omega
        rw [List.attach_map_val]
        conv => rhs; rw [← List.map_id fs]
        refine List.map_congr_left fun f hf => ih f hf (hzero f hf)
          (fun ℓ => Bool.eq_false_iff.mpr fun ht => by have h := hlm ℓ; rw [SymVal.containsLoanMut, List.any_eq_false] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _) ht)
          (Bool.eq_false_iff.mpr fun ht => by rw [SymVal.containsLoanShr, List.any_eq_false] at hls; exact hls ⟨f, hf⟩ (List.mem_attach _ _) ht)
          (Bool.eq_false_iff.mpr fun ht => by rw [SymVal.containsBorrowShrRes, List.any_eq_false] at hbs; exact hbs ⟨f, hf⟩ (List.mem_attach _ _) ht)
      simp [SymVal.substLoan, hmap]
    | _ => intros; simp [SymVal.substLoan]
  have hlist_plug : ∀ (pre post : List SymVal) {m₁ m₂ : SymVal},
      ((pre ++ SymVal.bool false :: post).attach.map fun ⟨f, _⟩ => f.countBorrowMut ℓ₀).sum = 0 →
      (∀ ℓ, ((pre ++ SymVal.bool false :: post).attach.any fun ⟨f, _⟩ => f.containsLoanMut ℓ) = false) →
      ((pre ++ SymVal.bool false :: post).attach.any fun ⟨f, _⟩ => f.containsLoanShr ℓ₀) = false →
      ((pre ++ SymVal.bool false :: post).attach.any fun ⟨f, _⟩ => f.containsBorrowShrRes ℓ₀) = false →
      m₁.substLoan ℓ_new ℓ₀ = m₂ →
      ((pre ++ m₁ :: post).attach.map fun ⟨f, _⟩ => f.substLoan ℓ_new ℓ₀) = pre ++ m₂ :: post := by
    intro pre post m₁ m₂ hbm hlm hls hbs hm
    rw [List.attach_map_val] at hbm
    rw [List.attach_map_val]
    have hid_elem : ∀ x ∈ pre ++ post, x.substLoan ℓ_new ℓ₀ = x := fun x hx => by
      have hmem : x ∈ pre ++ SymVal.bool false :: post := by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; exact hx.elim Or.inl (Or.inr ∘ Or.inr)
      have hx_bm : x.countBorrowMut ℓ₀ = 0 := by
        obtain ⟨a, b, hsp⟩ := List.append_of_mem hmem; rw [hsp] at hbm; simp [List.map_append, List.sum_append] at hbm; omega
      exact hval_id x hx_bm
        (fun ℓ => Bool.eq_false_iff.mpr fun ht => by have h := hlm ℓ; rw [List.any_eq_false] at h; exact h ⟨x, hmem⟩ (List.mem_attach _ _) ht)
        (Bool.eq_false_iff.mpr fun ht => by rw [List.any_eq_false] at hls; exact hls ⟨x, hmem⟩ (List.mem_attach _ _) ht)
        (Bool.eq_false_iff.mpr fun ht => by rw [List.any_eq_false] at hbs; exact hbs ⟨x, hmem⟩ (List.mem_attach _ _) ht)
    simp only [List.map_append, List.map_cons, hm]
    have hpre : pre.map (fun f => f.substLoan ℓ_new ℓ₀) = pre := by
      conv => rhs; rw [← List.map_id pre]
      exact List.map_congr_left fun x hx => hid_elem x (List.mem_append_left _ hx)
    have hpost : post.map (fun f => f.substLoan ℓ_new ℓ₀) = post := by
      conv => rhs; rw [← List.map_id post]
      exact List.map_congr_left fun x hx => hid_elem x (List.mem_append_right _ hx)
    rw [hpre, hpost]
  intro C_in; induction C_in with
  | hole =>
    intro _ _ _ _; simp [SymValCtx.plug, SymVal.substLoan, hval_id v hv_bm hv_lm hv_ls hv_bs]
  | box C ih =>
    intro hbm hlm hls hbs
    rw [SymValCtx.plug, SymVal.countBorrowMut.eq_def] at hbm
    simpa [SymValCtx.plug, SymVal.substLoan] using ih hbm
      (fun ℓ => by simpa [SymValCtx.plug, SymVal.containsLoanMut] using hlm ℓ)
      (by simpa [SymValCtx.plug, SymVal.containsLoanShr] using hls)
      (by simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using hbs)
  | borrowMut ℓ' C ih =>
    intro hbm hlm hls hbs
    rw [SymValCtx.plug, SymVal.countBorrowMut.eq_def] at hbm; dsimp only at hbm
    have hne : ℓ' ≠ ℓ₀ := fun he => by subst he; simp at hbm
    simp only [beq_false_of_ne hne.symm, Bool.false_eq_true, ↓reduceIte] at hbm
    simpa [SymValCtx.plug, SymVal.substLoan, beq_false_of_ne hne] using ih (by omega)
      (fun ℓ => by simpa [SymValCtx.plug, SymVal.containsLoanMut] using hlm ℓ)
      (by simpa [SymValCtx.plug, SymVal.containsLoanShr] using hls)
      (by simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using hbs)
  | loanShr ℓ' C ih =>
    intro hbm hlm hls hbs
    rw [SymValCtx.plug, SymVal.countBorrowMut.eq_def] at hbm
    simp only [SymValCtx.plug, SymVal.containsLoanShr, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hls
    simpa [SymValCtx.plug, SymVal.substLoan, beq_false_of_ne (Ne.symm hls.1)] using ih hbm
      (fun ℓ => by simpa [SymValCtx.plug, SymVal.containsLoanMut] using hlm ℓ) hls.2
      (by simpa [SymValCtx.plug, SymVal.containsBorrowShrRes] using hbs)
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    intro hbm hlm hls hbs
    rw [SymValCtx.plug, SymVal.countBorrowMut.eq_def] at hbm; dsimp only at hbm
    have hbm_list : ((pre ++ SymVal.bool false :: post).attach.map fun ⟨f, _⟩ => f.countBorrowMut ℓ₀).sum = 0 ∧
        (C.plug (.bool false)).countBorrowMut ℓ₀ = 0 := by
      rw [List.attach_map_val] at hbm ⊢
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hbm ⊢
      have hb0 : (SymVal.bool false).countBorrowMut ℓ₀ = 0 := by rw [SymVal.countBorrowMut.eq_def]
      rw [hb0]; exact ⟨by omega, by omega⟩
    have hlm_list : (∀ ℓ, ((pre ++ SymVal.bool false :: post).attach.any fun ⟨f, _⟩ => f.containsLoanMut ℓ) = false) ∧
        (∀ ℓ, (C.plug (.bool false)).containsLoanMut ℓ = false) :=
      ⟨fun ℓ => Bool.eq_false_iff.mpr fun ht => by
          have h := hlm ℓ; simp only [SymValCtx.plug, SymVal.containsLoanMut, List.any_eq_false] at h
          rcases List.any_eq_true.mp ht with ⟨⟨x, hx⟩, _, htx⟩
          simp only [List.mem_append, List.mem_cons] at hx
          rcases hx with hp | rfl | hq
          · exact h ⟨x, List.mem_append_left _ hp⟩ (List.mem_attach _ _) htx
          · simp [SymVal.containsLoanMut] at htx
          · exact h ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hq)⟩ (List.mem_attach _ _) htx,
       fun ℓ => Bool.eq_false_iff.mpr fun ht => by
          have h := hlm ℓ; simp only [SymValCtx.plug, SymVal.containsLoanMut, List.any_eq_false] at h
          exact h ⟨C.plug (.bool false), List.mem_append_right _ (.head _)⟩ (List.mem_attach _ _) ht⟩
    have hls_list : ((pre ++ SymVal.bool false :: post).attach.any fun ⟨f, _⟩ => f.containsLoanShr ℓ₀) = false ∧
        (C.plug (.bool false)).containsLoanShr ℓ₀ = false := by
      simp only [SymValCtx.plug, SymVal.containsLoanShr, List.any_eq_false] at hls
      exact ⟨List.any_eq_false.mpr fun ⟨x, hx⟩ _ => by
          simp only [List.mem_append, List.mem_cons] at hx; rcases hx with hp | rfl | hq
          · exact hls ⟨x, List.mem_append_left _ hp⟩ (List.mem_attach _ _)
          · simp [SymVal.containsLoanShr]
          · exact hls ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hq)⟩ (List.mem_attach _ _),
        Bool.eq_false_iff.mpr (hls ⟨C.plug (.bool false), List.mem_append_right _ (.head _)⟩ (List.mem_attach _ _))⟩
    have hbs_list : ((pre ++ SymVal.bool false :: post).attach.any fun ⟨f, _⟩ => f.containsBorrowShrRes ℓ₀) = false ∧
        (C.plug (.bool false)).containsBorrowShrRes ℓ₀ = false := by
      simp only [SymValCtx.plug, SymVal.containsBorrowShrRes, List.any_eq_false] at hbs
      exact ⟨List.any_eq_false.mpr fun ⟨x, hx⟩ _ => by
          simp only [List.mem_append, List.mem_cons] at hx; rcases hx with hp | rfl | hq
          · exact hbs ⟨x, List.mem_append_left _ hp⟩ (List.mem_attach _ _)
          · simp [SymVal.containsBorrowShrRes]
          · exact hbs ⟨x, List.mem_append_right _ (List.mem_cons_of_mem _ hq)⟩ (List.mem_attach _ _),
        Bool.eq_false_iff.mpr (hbs ⟨C.plug (.bool false), List.mem_append_right _ (.head _)⟩ (List.mem_attach _ _))⟩
    have hih := ih hbm_list.2 hlm_list.2 hls_list.2 hbs_list.2
    simp only [SymValCtx.plug, SymVal.substLoan, hlist_plug pre post hbm_list.1 hlm_list.1 hls_list.1 hbs_list.1 hih]

theorem sp_findLoanShr?_of_symHole_or_abs
    {Ω : SymState} {ℓ : LLBC.Loan} {snap : SymVal}
    (huniq : Ω.UniqueLoanDefs)
    (hsrc : (∃ h : SymHole, h.read? Ω = some (.loanShr ℓ snap)) ∨
      ∃ (t : SymReadTarget) (Ω₀ : SymState), Ω.abs = Ω₀.abs ∧ Ω₀.getStaticLoan? ℓ = none ∧
        findLoanShr? Ω₀ ℓ = some t ∧ t.isHoleTarget = true ∧
        (∀ x v C, t = .symHole (.localHole x C) → False) ∧
        (∀ u v C, t = .symHole (.anonHole u C) → False) ∧
        t.read? Ω = some (.loanShr ℓ snap)) :
    ∃ t' : SymReadTarget, findLoanShr? Ω ℓ = some t' ∧ t'.isHoleTarget = true ∧
      t'.read? Ω = some (.loanShr ℓ snap) := by
  have hall := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp huniq ℓ
  rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at hall
  simp only [count_flatMap_eq_sum] at hall
  have hex_t₀ : ∃ t₀ : SymReadTarget, t₀.isHoleTarget = true ∧ t₀.read? Ω = some (.loanShr ℓ snap) := by
    rcases hsrc with ⟨h, hr⟩ | ⟨t, _, _, _, _, ht, _, _, hr⟩
    · exact ⟨.symHole h, rfl, hr⟩
    · exact ⟨t, ht, hr⟩
  obtain ⟨t₀, ht₀_hole, hr₀⟩ := hex_t₀
  have hst_none : Ω.getStaticLoan? ℓ = none := by
    cases hst : Ω.getStaticLoan? ℓ with
    | none => rfl
    | some _ =>
      exfalso
      cases t₀ with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht₀_hole
      | symHole sh =>
        cases sh with
        | localHole x C =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₀; cases hx : Ω.getLocal? x <;> simp [hx] at hr₀
          rename_i s; cases s <;> simp at hr₀; rename_i v
          have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (containsLoanShr_of_extract C v snap hr₀))
          obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx)
          rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hall; simp [LocalSlot.shrLoans, hst] at hall; omega
        | anonHole u C =>
          simp only [SymReadTarget.read?, SymHole.read?] at hr₀; cases hu : Ω.getAnon? u <;> simp [hu] at hr₀; rename_i v
          have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (containsLoanShr_of_extract C v snap hr₀))
          obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
          rw [hsp, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hall; simp [hst] at hall; omega
      | absHole aid idx C =>
        simp only [SymReadTarget.read?] at hr₀; cases hfa : Ω.findAbs? aid <;> simp [hfa] at hr₀; rename_i A
        cases he : A.entries[idx]? <;> simp [he] at hr₀; rename_i e; simp only [Option.bind_eq_some_iff] at hr₀
        rcases hr₀ with ⟨v, hv, hex⟩
        have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ v).mpr (containsLoanShr_of_extract C v snap hex))
        obtain ⟨a1, b1, hsp1⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa)
        obtain ⟨a2, b2, hsp2⟩ := List.append_of_mem (List.mem_of_getElem? he)
        have hle : (shrLoansInVal v).count ℓ ≤ (shrLoansInAbsEntry e).count ℓ := by
          cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> simp [shrLoansInAbsEntry] <;> omega
        simp only [hsp1, List.map_append, List.map_cons, List.sum_append, List.sum_cons, shrLoansInAbs, count_flatMap_eq_sum, hsp2, hst, Option.isSome_some, ↓reduceIte] at hall; omega
  have hfin : (findLoanShr? Ω ℓ).isSome = true := by
    unfold findLoanShr?
    split; { rfl }
    split; { rfl }
    split; { rfl }
    exfalso
    rcases hsrc with ⟨sh, hr⟩ | ⟨t, Ω₀, habs, hst₀, hf₀, ht, hnl, hna, _⟩
    · cases sh with
      | localHole x C =>
        simp only [SymHole.read?] at hr; cases hx : Ω.getLocal? x <;> simp [hx] at hr; rename_i s; cases s <;> simp at hr; rename_i v
        obtain ⟨C₁, hC₁⟩ := Option.isSome_iff_exists.mp (sp_findLoanShrInVal?_isSome ℓ v (containsLoanShr_of_extract C v snap hr))
        have h1 := List.findSome?_eq_none_iff.mp (by assumption : _ = none) (x, LocalSlot.live v) ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx)
        simp [hx, hC₁] at h1
      | anonHole u C =>
        simp only [SymHole.read?] at hr; cases hu : Ω.getAnon? u <;> simp [hu] at hr; rename_i v
        obtain ⟨C₁, hC₁⟩ := Option.isSome_iff_exists.mp (sp_findLoanShrInVal?_isSome ℓ v (containsLoanShr_of_extract C v snap hr))
        have h2 := List.findSome?_eq_none_iff.mp (by assumption : _ = none) (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
        simp [hu, hC₁] at h2
    · rename_i hnone_abs
      have hfm_mem : ∀ {α β : Type} {xs : List α} {f : α → Option β} {b : β}, xs.findSome? f = some b → ∃ a ∈ xs, f a = some b := by
        intro α β xs f b hf; induction xs with | nil => simp at hf | cons a xs ih =>
          simp only [List.findSome?_cons] at hf; cases hfa : f a with | some y => simp [hfa] at hf; exact ⟨a, .head _, hf ▸ hfa⟩ | none => simp [hfa] at hf; obtain ⟨x, hx, hfx⟩ := ih hf; exact ⟨x, .tail _ hx, hfx⟩
      unfold findLoanShr? at hf₀
      split at hf₀
      · rename_i hl0; injection hf₀ with h'; subst h'; obtain ⟨⟨x, _⟩, _, hfx⟩ := hfm_mem hl0
        cases hx : Ω₀.getLocal? x <;> simp [hx] at hfx; rename_i sl; cases sl <;> simp at hfx
        rcases Option.map_eq_some_iff.mp hfx with ⟨C, _, heq⟩; exact hnl x _ C heq.symm
      · split at hf₀
        · rename_i ha0; injection hf₀ with h'; subst h'; obtain ⟨⟨u, _⟩, _, hfu⟩ := hfm_mem ha0
          cases hu : Ω₀.getAnon? u <;> simp [hu] at hfu
          rcases Option.map_eq_some_iff.mp hfu with ⟨C, _, heq⟩; exact hna u _ C heq.symm
        · split at hf₀
          · rename_i hab0; obtain ⟨A, hA_mem, hfA⟩ := hfm_mem hab0
            have h3 := List.findSome?_eq_none_iff.mp hnone_abs A (habs.symm ▸ hA_mem)
            have hfa_eq : Ω.findAbs? A.id = Ω₀.findAbs? A.id := by simp [SymState.findAbs?, habs]
            rw [hfa_eq] at h3; rw [h3] at hfA; cases hfA
          · simp [hst₀] at hf₀
  obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hfin
  rcases findLoanShr?_sound ht' with ⟨ht'_hole, snap', hr'⟩ | ⟨_, hstat', _⟩
  · obtain rfl := sp_uniqueLoanShr_readTarget huniq ht'_hole ht₀_hole hr' hr₀
    exact ⟨t', ht', ht'_hole, hr'⟩
  · rw [hst_none] at hstat'; cases hstat'

private theorem sp_anonValMutPayloads_borMut_subst_wand
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    {L L' : LLBC.Loan → LLBC.Loan} {slotRes₀ slotRes' : SlotResMap sc.ctx GF}
    {U : LLBC.Loan → Option Nat} {Ω Ω₂ : SymState} {env₁ env₂ : SymExecEnv sc.ctx}
    {placePin : BackSlotKey → List MrPlace}
    {u : LLBC.Unnamed} {C_out C_in : SymValCtx} {ℓ_a ℓ₀ ℓ_new : LLBC.Loan} {v : SymVal}
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hstatValid : StaticGlobalSigValid Ω sc.sglobSig)
    (hhasMut : Ω.hasLoanMut ℓ₀ = true)
    (hfreshLoan : Ω.LoanFresh ℓ_new)
    (hu : Ω.getAnon? u = some (C_out.plug (.borrowMut ℓ_a (C_in.plug (.borrowMut ℓ₀ v)))))
    (hns_out : C_out.insideLoanShr = false)
    (hL_new : L' ℓ_new = L ℓ₀) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hsr_a : slotRes' (.loan ℓ_a) = slotRes₀ (.loan ℓ_a))
    (hvals : env₂.vals = env₁.vals)
    (hev_plug : ∀ τ_in (a_in : sc.ctx.carrier τ_in),
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω env₁.vals (C_in.plug (.borrowMut ℓ₀ v)) τ_in a_in →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω₂ env₂.vals (C_in.plug (.borrowMut ℓ_new v)) τ_in a_in)
    {ρ : RegionVar} {τ_in : SymTy} {v_l : LLBCVal} :
    AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes₀ U sc.opaqueAdts sc.sglobSig Ω env₁ placePin
        (.borrowMut ℓ_a (C_in.plug (.borrowMut ℓ₀ v))) (.ref ρ τ_in .Mut) v_l ⊢@{IProp GF}
      AnonValMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes' U sc.opaqueAdts sc.sglobSig Ω₂ env₂ (fun _ => [])
        (.borrowMut ℓ_a (C_in.plug (.borrowMut ℓ_new v))) (.ref ρ τ_in .Mut) v_l := by
  let w₁ := C_in.plug (.borrowMut ℓ₀ v)
  let w₂ := C_in.plug (.borrowMut ℓ_new v)
  have hmem_sub : ∀ ℓ, (SymVal.borrowMut ℓ_a w₁).containsLoan ℓ = true → ℓ ∈ Ω.allLoans := fun ℓ hc =>
    (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, _, hu, (SymVal.containsLoan_plug C_out _ ℓ).mpr (Or.inl hc)⟩))
  have hne_a_new : ℓ_a ≠ ℓ_new := fun he => hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (he ▸ hmem_sub ℓ_a (by simp [SymVal.containsLoan])))
  have hw₁_fr : w₁.containsLoan ℓ_new = false := Bool.eq_false_iff.mpr fun hc =>
    hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (hmem_sub ℓ_new (by simp [SymVal.containsLoan, hc])))
  have hrel_w : spValRelReborrow ℓ₀ ℓ_new w₁ w₂ := ⟨hw₁_fr, Or.inr ⟨C_in, v, rfl, rfl⟩⟩
  have hL_a : L' ℓ_a = L ℓ_a := hL_ne ℓ_a hne_a_new
  rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
  by_cases huns : isUnsizedTarget sc.env τ_in = true
  · simp only [huns, ↓reduceIte]
    iintro ⟨%a_in, %⟨hev, hbr⟩, Hpins⟩; iexists a_in
    isplitr; · ipureintro; exact ⟨hev_plug τ_in a_in hev, hbr⟩
    iapply (sp_nestedInnerAddrPins_step (L := L) (L' := L') (io := env₁.innerOrigin) (io' := env₂.innerOrigin)
      (placePin := placePin) hL_new hL_ne ℓ_a ℓ_a (fun _ => 0) w₁ w₂ τ_in hrel_w).2; iexact Hpins
  · simp only [Bool.eq_false_iff.mpr huns, Bool.false_eq_true, ↓reduceIte]
    cases hres : sc.env.resolve? τ_in with
    | some H =>
      dsimp only
      iintro ⟨%a_in, %p_loc, %⟨hev, hbr⟩, #Haddr, Hpl, Hpins⟩; iexists a_in, p_loc
      isplitr; · ipureintro; exact ⟨hev_plug τ_in a_in hev, hbr⟩
      rw [hL_a]; iframe Haddr Hpl
      iapply (sp_nestedInnerAddrPins_step (L := L) (L' := L') (io := env₁.innerOrigin) (io' := env₂.innerOrigin)
        (placePin := placePin) hL_new hL_ne ℓ_a ℓ_a (fun _ => 0) w₁ w₂ τ_in hrel_w).2; iexact Hpins
    | none =>
      dsimp only
      iintro ⟨%a_in, %⟨hev, hbr⟩, Hw, Hpins⟩
      have hall_ld := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ₀
      rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at hall_ld
      simp only [count_flatMap_eq_sum] at hall_ld
      have hmut_pos : 1 ≤ (Ω.locals.toList.map (fun p => p.2.mutLoans.count ℓ₀)).sum +
          (Ω.anons.toList.map (fun p => (mutLoansInVal p.2).count ℓ₀)).sum +
          (Ω.abs.map (fun A => (mutLoansInAbs A).count ℓ₀)).sum := by
        simp only [SymState.hasLoanMut, Bool.or_eq_true, List.any_eq_true] at hhasMut
        rcases hhasMut with (⟨⟨x, s⟩, hm, hc⟩ | ⟨⟨u', z⟩, hm, hc⟩) | ⟨A, hm, hc⟩
        · obtain ⟨a, b, hsp⟩ := List.append_of_mem hm; rw [hsp]; cases s with
          | dead _ => simp [LocalSlot.containsLoanMut] at hc
          | live z => have hp := List.count_pos_iff.mpr ((mem_mutLoansInVal_iff ℓ₀ z).mpr hc); simp [LocalSlot.mutLoans, List.map_append, List.sum_append]; omega
        · obtain ⟨a, b, hsp⟩ := List.append_of_mem hm; rw [hsp]
          have hp := List.count_pos_iff.mpr ((mem_mutLoansInVal_iff ℓ₀ z).mpr hc); simp [List.map_append, List.sum_append]; omega
        · obtain ⟨a, b, hsp⟩ := List.append_of_mem hm; rw [hsp]
          simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hc; rcases hc with ⟨e, he, hce⟩
          obtain ⟨a2, b2, hsp2⟩ := List.append_of_mem he
          have hp : 0 < (mutLoansInAbsEntry e).count ℓ₀ := List.count_pos_iff.mpr (by
            cases e <;> simp [AbsProjEntry.containsLoanMut, mutLoansInAbsEntry] at hce ⊢ <;>
            first | exact hce | exact (mem_mutLoansInVal_iff ℓ₀ _).mpr hce | exact hce.imp id (mem_mutLoansInVal_iff ℓ₀ _).mpr)
          simp [mutLoansInAbs, count_flatMap_eq_sum, hsp2, List.map_append, List.sum_append]; omega
      have hnot_stat_ℓ₀ : Ω.getStaticLoan? ℓ₀ = none := by
        cases hs : Ω.getStaticLoan? ℓ₀ <;> [rfl; (exfalso; simp [hs] at hall_ld; omega)]
      have hub_u : (C_out.plug (.borrowMut ℓ_a w₁)).countBorrowMut ℓ₀ ≤ 1 := by
        have hub := (SymState.uniqueBorrows_iff_atMostOneBorrowMut Ω).mp hwf.partialWF.uniqueBorrows ℓ₀
        rw [SymState.AtMostOneBorrowMut, SymState.count_allMutBorrows_eq] at hub
        simp only [count_flatMap_eq_sum] at hub
        obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u _).mp hu)
        rw [hsp] at hub; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, SymVal.count_mutBorrowsInVal_eq] at hub; omega
      have hbm_sub : (SymVal.borrowMut ℓ_a w₁).countBorrowMut ℓ₀ ≤ 1 := by
        have hge : ∀ C : SymValCtx, ∀ z : SymVal, z.countBorrowMut ℓ₀ ≤ (C.plug z).countBorrowMut ℓ₀ := fun C z => by
          induction C with
          | hole => exact Nat.le_refl _
          | box _ ih | loanShr _ _ ih => rw [SymValCtx.plug, SymVal.countBorrowMut.eq_def]; exact ih
          | borrowMut _ _ ih => rw [SymValCtx.plug, SymVal.countBorrowMut.eq_def]; dsimp only; split <;> omega
          | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
            rw [SymValCtx.plug, SymVal.countBorrowMut.eq_def]; dsimp only
            rw [List.attach_map_val]; simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        exact Nat.le_trans (hge C_out _) hub_u
      have hbm_in : (C_in.plug (.bool false)).countBorrowMut ℓ₀ = 0 ∧ v.countBorrowMut ℓ₀ = 0 ∧ ℓ_a ≠ ℓ₀ := by
        rw [SymVal.countBorrowMut.eq_def] at hbm_sub; dsimp only at hbm_sub
        have hge_in : (C_in.plug (.bool false)).countBorrowMut ℓ₀ + (1 + v.countBorrowMut ℓ₀) ≤ w₁.countBorrowMut ℓ₀ := by
          dsimp only [w₁]; induction C_in with
          | hole => rw [SymValCtx.plug, SymValCtx.plug, SymVal.countBorrowMut.eq_def, SymVal.countBorrowMut.eq_def]; simp
          | box _ ih | loanShr _ _ ih =>
            rw [SymValCtx.plug, SymValCtx.plug, SymVal.countBorrowMut.eq_def, SymVal.countBorrowMut.eq_def]; omega
          | borrowMut ℓ' _ ih =>
            rw [SymValCtx.plug, SymValCtx.plug, SymVal.countBorrowMut.eq_def, SymVal.countBorrowMut.eq_def]; dsimp only; split <;> omega
          | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
            rw [SymValCtx.plug, SymValCtx.plug, SymVal.countBorrowMut.eq_def, SymVal.countBorrowMut.eq_def]; dsimp only
            rw [List.attach_map_val, List.attach_map_val]
            simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega
        by_cases ha : ℓ_a = ℓ₀
        · subst ha; simp at hbm_sub; omega
        · simp only [beq_false_of_ne ha, Bool.false_eq_true, ↓reduceIte] at hbm_sub
          exact ⟨by omega, by omega, ha⟩
      have hno_lm_w₁ : ∀ ℓ, w₁.containsLoanMut ℓ = false := fun ℓ =>
        Bool.eq_false_iff.mpr fun hlm => sp_not_evalSymVal_containsLoanMut hlm hev
      have hno_lm_parts : (∀ ℓ, (C_in.plug (.bool false)).containsLoanMut ℓ = false) ∧ (∀ ℓ, v.containsLoanMut ℓ = false) :=
        ⟨fun ℓ => Bool.eq_false_iff.mpr fun hc => by
          have h1 := (SymVal.containsLoanMut_plug C_in (.bool false) ℓ).mp hc
          have h2 : w₁.containsLoanMut ℓ = true := (SymVal.containsLoanMut_plug C_in (.borrowMut ℓ₀ v) ℓ).mpr (h1.imp id fun h => by simp [SymVal.containsLoanMut] at h)
          rw [hno_lm_w₁ ℓ] at h2; cases h2,
         fun ℓ => Bool.eq_false_iff.mpr fun hc => by
          have h2 : w₁.containsLoanMut ℓ = true := (SymVal.containsLoanMut_plug C_in (.borrowMut ℓ₀ v) ℓ).mpr (Or.inr (by simpa [SymVal.containsLoanMut] using hc))
          rw [hno_lm_w₁ ℓ] at h2; cases h2⟩
      have hno_ls_Ω : ∀ z : SymVal, (∃ u', Ω.getAnon? u' = some z) ∨ (∃ x', Ω.getLocal? x' = some (.live z)) →
          z.containsLoanShr ℓ₀ = false := fun z hor => Bool.eq_false_iff.mpr fun hls => by
        have hp := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ₀ z).mpr hls)
        rcases hor with ⟨u', hu'⟩ | ⟨x', hx'⟩
        · obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u' z).mp hu'); rw [hsp] at hall_ld; simp [List.map_append, List.sum_append] at hall_ld; omega
        · obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getLocal?_eq_some_iff_mem_toList x' (.live z)).mp hx'); rw [hsp] at hall_ld; simp [LocalSlot.shrLoans, List.map_append, List.sum_append] at hall_ld; omega
      have hno_bs_u : (C_out.plug (.borrowMut ℓ_a w₁)).containsBorrowShrRes ℓ₀ = false := Bool.eq_false_iff.mpr fun hbs => by
        rcases Bool.or_eq_true.mp (by simpa [SymVal.containsBorrowShrRes] using hbs) with hsh_b | hres_b
        · have hbk := hwf.shrBorrowsBacked ℓ₀ (Or.inr (Or.inl ⟨u, _, hu, hsh_b⟩))
          rcases hbk with ⟨x', w', hx', hl⟩ | ⟨u', w', hu', hl⟩ | ⟨A, hA, hl⟩ | ⟨_, hst⟩
          · rw [hno_ls_Ω w' (Or.inr ⟨x', hx'⟩)] at hl; cases hl
          · rw [hno_ls_Ω w' (Or.inl ⟨u', hu'⟩)] at hl; cases hl
          · obtain ⟨a, b, hsp⟩ := List.append_of_mem hA
            simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hl; rcases hl with ⟨e, he, hce⟩
            obtain ⟨a2, b2, hsp2⟩ := List.append_of_mem he
            have hp : 0 < (shrLoansInAbsEntry e).count ℓ₀ := List.count_pos_iff.mpr (by
              cases e <;> simp [AbsProjEntry.containsLoanShr, shrLoansInAbsEntry] at hce ⊢ <;>
              first | exact (mem_shrLoansInVal_iff ℓ₀ _).mpr hce | exact hce.imp id (mem_shrLoansInVal_iff ℓ₀ _).mpr)
            simp [hsp, shrLoansInAbs, count_flatMap_eq_sum, hsp2, List.map_append, List.sum_append] at hall_ld; omega
          · rw [hnot_stat_ℓ₀] at hst; cases hst
        · obtain ⟨h_sh, sn_sh, hr_sh⟩ := hwf.resBorrowsBacked ℓ₀ (Or.inr ⟨u, _, hu, hres_b⟩)
          cases h_sh with
          | localHole x' C' =>
            simp only [SymHole.read?] at hr_sh; cases hx' : Ω.getLocal? x' <;> simp [hx'] at hr_sh
            rename_i sl'; cases sl' <;> simp at hr_sh
            have hls := containsLoanShr_of_extract C' _ sn_sh hr_sh
            rw [hno_ls_Ω _ (Or.inr ⟨x', hx'⟩)] at hls; cases hls
          | anonHole u' C' =>
            simp only [SymHole.read?] at hr_sh; cases hu' : Ω.getAnon? u' <;> simp [hu'] at hr_sh
            have hls := containsLoanShr_of_extract C' _ sn_sh hr_sh
            rw [hno_ls_Ω _ (Or.inl ⟨u', hu'⟩)] at hls; cases hls
      have hls_w₁ : w₁.containsLoanShr ℓ₀ = false := Bool.eq_false_iff.mpr fun hc => by
        have h1 := (SymVal.containsLoanShr_plug C_out (.borrowMut ℓ_a w₁) ℓ₀).mpr (Or.inl (by simpa [SymVal.containsLoanShr] using hc))
        rw [hno_ls_Ω _ (Or.inl ⟨u, hu⟩)] at h1; cases h1
      have hbs_w₁ : w₁.containsBorrowShrRes ℓ₀ = false := Bool.eq_false_iff.mpr fun hc => by
        have h1 := (SymVal.containsBorrowShrRes_plug C_out (.borrowMut ℓ_a w₁) ℓ₀).mpr (Or.inl (by simpa [SymVal.containsBorrowShrRes] using hc))
        rw [hno_bs_u] at h1; cases h1
      have hw₁_sub : w₁.substLoan ℓ_new ℓ₀ = w₂ :=
        sp_substLoan_plug_single_borMut hbm_in.2.1 hno_lm_parts.2
          (Bool.eq_false_iff.mpr fun hc => by
            have h2 := (SymVal.containsLoanShr_plug C_in (.borrowMut ℓ₀ v) ℓ₀).mpr (Or.inr (by simpa [SymVal.containsLoanShr] using hc))
            rw [hls_w₁] at h2; cases h2)
          (Bool.eq_false_iff.mpr fun hc => by
            have h2 := (SymVal.containsBorrowShrRes_plug C_in (.borrowMut ℓ₀ v) ℓ₀).mpr (Or.inr (by simpa [SymVal.containsBorrowShrRes] using hc))
            rw [hbs_w₁] at h2; cases h2)
          C_in hbm_in.1 hno_lm_parts.1
          (Bool.eq_false_iff.mpr fun hc => by
            have h1 := (SymVal.containsLoanShr_plug C_in (.bool false) ℓ₀).mp hc
            have h2 := (SymVal.containsLoanShr_plug C_in (.borrowMut ℓ₀ v) ℓ₀).mpr (h1.imp id fun h => by simp [SymVal.containsLoanShr] at h)
            rw [hls_w₁] at h2; cases h2)
          (Bool.eq_false_iff.mpr fun hc => by
            have h1 := (SymVal.containsBorrowShrRes_plug C_in (.bool false) ℓ₀).mp hc
            have h2 := (SymVal.containsBorrowShrRes_plug C_in (.borrowMut ℓ₀ v) ℓ₀).mpr (h1.imp id fun h => by simp [SymVal.containsBorrowShrRes] at h)
            rw [hbs_w₁] at h2; cases h2)
      let u_f : LLBC.Unnamed := ⟨(Ω.anons.toList.map fun p => p.1.val).foldl Nat.max u.val + 1⟩
      have hu_f_ne : u_f ≠ u := fun he => by
        have hle : u.val ≤ (Ω.anons.toList.map fun p => p.1.val).foldl Nat.max u.val := by
          generalize (Ω.anons.toList.map fun p => p.1.val) = ns; generalize u.val = acc
          induction ns generalizing acc with | nil => exact Nat.le_refl _ | cons n ns ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
        have hv := congrArg LLBC.Unnamed.val he; dsimp [u_f] at hv; omega
      have hu_f_none : Ω.getAnon? u_f = none := by
        cases hg : Ω.getAnon? u_f with
        | none => rfl
        | some z =>
          exfalso
          have hm := List.mem_map_of_mem (f := fun p : LLBC.Unnamed × SymVal => p.1.val) ((Ω.getAnon?_eq_some_iff_mem_toList u_f z).mp hg)
          have hle : ∀ (ns : List Nat) (acc : Nat), ∀ m ∈ ns, m ≤ ns.foldl Nat.max acc := fun ns => by
            induction ns with
            | nil => intro _ _ h; cases h
            | cons n ns ih =>
              intro acc m hm'; rcases List.mem_cons.mp hm' with rfl | htl
              · generalize Nat.max acc m = acc1
                have hacc : m ≤ acc1 := by subst_vars; exact Nat.le_max_right _ _
                clear hm
                induction ns generalizing acc1 with | nil => exact hacc | cons k ks ihk => exact ihk _ (Nat.le_trans hacc (Nat.le_max_left _ _))
              · exact ih _ m htl
          have h1 := hle _ u.val u_f.val hm; dsimp [u_f] at h1; omega
      let Ω_sp := (Ω.setAnon u (C_out.plug (.bool false))).setAnon u_f (.borrowMut ℓ_a w₁)
      have huniq_sp : Ω_sp.UniqueLoanDefs := by
        rw [SymState.uniqueLoanDefs_iff_atMostOneLoanDef]
        intro ℓ_q
        have hud := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ_q
        rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at hud ⊢
        simp only [count_flatMap_eq_sum] at hud ⊢
        have hloc_eq : Ω_sp.locals = Ω.locals := rfl
        have habs_eq : Ω_sp.abs = Ω.abs := rfl
        have hst_eq : Ω_sp.staticLoans = Ω.staticLoans := rfl
        rw [hloc_eq, habs_eq, hst_eq]
        have hperm_sp : Ω_sp.anons.toList.Perm ((u_f, .borrowMut ℓ_a w₁) :: (u, C_out.plug (.bool false)) :: (Ω.anons.erase u).toList) := by
          have hu_sp_f : Ω_sp.anons[u_f]? = some (.borrowMut ℓ_a w₁) := SymState.getAnon?_setAnon_self _ _ _
          have her1 : Ω_sp.anons.erase u_f = (Ω.setAnon u (C_out.plug (.bool false))).anons := by
            dsimp only [Ω_sp, SymState.setAnon]; apply Std.ExtTreeMap.ext_getElem?; intro k
            rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert]
            by_cases hk : k = u_f
            · subst hk; simp [Std.ReflCmp.compare_self, SymState.getAnon?_setAnon_ne _ hu_f_ne, show Ω.anons[u_f]? = none from hu_f_none]
            · have hc : ¬ (compare u_f k = .eq) := fun h => hk (Std.LawfulEqCmp.compare_eq_iff_eq.mp h).symm; simp [hc]
          have h1 := sp_extTreeMap_erase_cons_perm Ω_sp.anons hu_sp_f
          rw [her1] at h1
          have hu_s : (Ω.setAnon u (C_out.plug (.bool false))).anons[u]? = some (C_out.plug (.bool false)) := SymState.getAnon?_setAnon_self _ _ _
          have her2 : (Ω.setAnon u (C_out.plug (.bool false))).anons.erase u = Ω.anons.erase u := by
            dsimp only [SymState.setAnon]; apply Std.ExtTreeMap.ext_getElem?; intro k
            rw [Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_erase]
            by_cases hk : compare u k = .eq <;> simp [hk]
          have h2 := sp_extTreeMap_erase_cons_perm (Ω.setAnon u (C_out.plug (.bool false))).anons hu_s
          rw [her2] at h2
          exact h1.trans (List.Perm.cons _ h2)
        have hperm_Ω := sp_extTreeMap_erase_cons_perm Ω.anons hu
        rw [(hperm_sp.map _).sum_eq, (hperm_sp.map _).sum_eq]
        rw [(hperm_Ω.map (fun p => (mutLoansInVal p.2).count ℓ_q)).sum_eq,
            (hperm_Ω.map (fun p => (shrLoansInVal p.2).count ℓ_q)).sum_eq] at hud
        simp only [List.map_cons, List.sum_cons] at hud ⊢
        have hm_plug : (mutLoansInVal (C_out.plug (.borrowMut ℓ_a w₁))).count ℓ_q =
            (mutLoansInVal (C_out.plug (.bool false))).count ℓ_q + (mutLoansInVal (.borrowMut ℓ_a w₁)).count ℓ_q := by
          rw [count_mutLoansInVal_plug, count_mutLoansInVal_plug]; simp [mutLoansInVal, collectInVal]
        have hs_plug : (shrLoansInVal (C_out.plug (.borrowMut ℓ_a w₁))).count ℓ_q =
            (shrLoansInVal (C_out.plug (.bool false))).count ℓ_q + (shrLoansInVal (.borrowMut ℓ_a w₁)).count ℓ_q := by
          rw [count_shrLoansInVal_plug, count_shrLoansInVal_plug]; simp [shrLoansInVal, collectInVal]
        omega
      have hfresh_sp : Ω_sp.LoanFresh ℓ_new := by
        rintro (⟨x, z, hx, hc⟩ | ⟨u', z, hu', hc⟩ | ⟨ty_s, hs⟩ | ⟨B, hB, hc⟩)
        · exact hfreshLoan (Or.inl ⟨x, z, hx, hc⟩)
        · by_cases h1 : u' = u_f
          · subst h1; simp [Ω_sp, SymState.getAnon?, SymState.getAnon?_setAnon_self] at hu'; subst hu'
            exact hfreshLoan ((mem_allLoans_iff_containsLoan Ω _).mp (hmem_sub ℓ_new hc))
          · simp only [Ω_sp, SymState.getAnon?, SymState.getAnon?_setAnon_ne _ h1] at hu'
            by_cases h2 : u' = u
            · subst h2; simp [SymState.getAnon?_setAnon_self] at hu'; subst hu'
              have hc1 := (SymVal.containsLoan_plug C_out (.bool false) ℓ_new).mp hc
              have hc2 := (SymVal.containsLoan_plug C_out (.borrowMut ℓ_a w₁) ℓ_new).mpr (hc1.imp id fun h => by simp [SymVal.containsLoan] at h)
              exact hfreshLoan (Or.inr (Or.inl ⟨u', _, hu, hc2⟩))
            · simp only [SymState.getAnon?_setAnon_ne _ h2] at hu'
              exact hfreshLoan (Or.inr (Or.inl ⟨u', z, hu', hc⟩))
        · exact hfreshLoan (Or.inr (Or.inr (Or.inl ⟨ty_s, hs⟩)))
        · exact hfreshLoan (Or.inr (Or.inr (Or.inr ⟨B, hB, hc⟩)))
      have hev_sp : EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig Ω_sp env₁.vals w₁ τ_in a_in := by
        refine sp_evalSymVal_congr_findLoanShr_stat rfl (fun _ _ h => h) (fun ℓ_s t_l sn_s hfl ht_hole hrd => ?_) hev
        have hst_s_none : Ω.getStaticLoan? ℓ_s = none := by
          obtain ⟨_, _, _, _⟩ := sp_findLoanShr?_of_symHole_or_abs hwf.partialWF.uniqueLoanDefs (by
            cases t_l with
            | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht_hole
            | symHole sh => exact Or.inl ⟨sh, hrd⟩
            | absHole aid idx C =>
              exact Or.inr ⟨.absHole aid idx C, Ω, rfl, by
                have hall_s := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ_s
                rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at hall_s; simp only [count_flatMap_eq_sum] at hall_s
                cases hs : Ω.getStaticLoan? ℓ_s with | none => rfl | some _ =>
                  exfalso; simp only [SymReadTarget.read?] at hrd; cases hfa : Ω.findAbs? aid <;> simp [hfa] at hrd; rename_i A
                  cases he : A.entries[idx]? <;> simp [he] at hrd; rename_i e; simp only [Option.bind_eq_some_iff] at hrd; rcases hrd with ⟨z, hz, hex⟩
                  have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ_s z).mpr (containsLoanShr_of_extract C z sn_s hex))
                  obtain ⟨a1, b1, hsp1⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa); obtain ⟨a2, b2, hsp2⟩ := List.append_of_mem (List.mem_of_getElem? he)
                  have hle : (shrLoansInVal z).count ℓ_s ≤ (shrLoansInAbsEntry e).count ℓ_s := by cases e <;> simp [AbsProjEntry.val?] at hz <;> subst hz <;> simp [shrLoansInAbsEntry] <;> omega
                  simp only [hsp1, List.map_append, List.map_cons, List.sum_append, List.sum_cons, shrLoansInAbs, count_flatMap_eq_sum, hsp2, hs, Option.isSome_some, ↓reduceIte] at hall_s; omega,
                hfl, rfl, fun _ _ _ h => by cases h, fun _ _ _ h => by cases h, hrd⟩)
          cases hs : Ω.getStaticLoan? ℓ_s with
          | none => rfl
          | some _ =>
            exfalso
            have hall_s := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ_s
            rw [SymState.AtMostOneLoanDef, SymState.count_allLoanDefs_eq] at hall_s; simp only [count_flatMap_eq_sum] at hall_s
            cases t_l with
            | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht_hole
            | symHole sh =>
              cases sh with
              | localHole x' C' =>
                simp only [SymReadTarget.read?, SymHole.read?] at hrd; cases hx' : Ω.getLocal? x' <;> simp [hx'] at hrd; rename_i s'; cases s' <;> simp at hrd; rename_i z
                have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ_s z).mpr (containsLoanShr_of_extract C' z sn_s hrd))
                obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getLocal?_eq_some_iff_mem_toList x' _).mp hx'); rw [hsp] at hall_s; simp [LocalSlot.shrLoans, hs, List.map_append, List.sum_append] at hall_s; omega
              | anonHole u' C' =>
                simp only [SymReadTarget.read?, SymHole.read?] at hrd; cases hu' : Ω.getAnon? u' <;> simp [hu'] at hrd; rename_i z
                have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ_s z).mpr (containsLoanShr_of_extract C' z sn_s hrd))
                obtain ⟨a, b, hsp⟩ := List.append_of_mem ((Ω.getAnon?_eq_some_iff_mem_toList u' _).mp hu'); rw [hsp] at hall_s; simp [hs, List.map_append, List.sum_append] at hall_s; omega
            | absHole aid idx C' =>
              simp only [SymReadTarget.read?] at hrd; cases hfa : Ω.findAbs? aid <;> simp [hfa] at hrd; rename_i A
              cases he : A.entries[idx]? <;> simp [he] at hrd; rename_i e; simp only [Option.bind_eq_some_iff] at hrd; rcases hrd with ⟨z, hz, hex⟩
              have hc := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ_s z).mpr (containsLoanShr_of_extract C' z sn_s hex))
              obtain ⟨a1, b1, hsp1⟩ := List.append_of_mem (List.mem_of_find?_eq_some hfa); obtain ⟨a2, b2, hsp2⟩ := List.append_of_mem (List.mem_of_getElem? he)
              have hle : (shrLoansInVal z).count ℓ_s ≤ (shrLoansInAbsEntry e).count ℓ_s := by cases e <;> simp [AbsProjEntry.val?] at hz <;> subst hz <;> simp [shrLoansInAbsEntry] <;> omega
              simp only [hsp1, List.map_append, List.map_cons, List.sum_append, List.sum_cons, shrLoansInAbs, count_flatMap_eq_sum, hsp2, hs, Option.isSome_some, ↓reduceIte] at hall_s; omega
        refine sp_findLoanShr?_of_symHole_or_abs huniq_sp ?_
        cases t_l with
        | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht_hole
        | absHole aid idx C_t =>
          exact Or.inr ⟨.absHole aid idx C_t, Ω, rfl, hst_s_none, hfl, rfl, fun _ _ _ h => by cases h, fun _ _ _ h => by cases h, hrd⟩
        | symHole sh =>
          cases sh with
          | localHole x_t C_t => exact Or.inl ⟨.localHole x_t C_t, hrd⟩
          | anonHole u_t C_t =>
            by_cases hut : u_t = u
            · subst hut; simp only [SymReadTarget.read?, SymHole.read?, hu] at hrd
              have hc0 : sp_containsLoanShrSnap ℓ_s sn_s (C_out.plug (.borrowMut ℓ_a w₁)) = true := by
                rw [SymValCtx.extract?_eq_some_iff.mp hrd]
                exact sp_containsLoanShrSnap_plug_of_val ℓ_s sn_s C_t (.loanShr ℓ_s sn_s) (by simp [sp_containsLoanShrSnap])
              rw [sp_containsLoanShrSnap_plug ℓ_s sn_s C_out (.borrowMut ℓ_a w₁) hns_out, Bool.or_eq_true] at hc0
              rcases hc0 with h_in | h_out
              · obtain ⟨Cs, hCs⟩ := sp_exists_extract?_loanShrSnap ℓ_s sn_s _ h_in
                exact Or.inl ⟨.anonHole u_f Cs, by simp [SymHole.read?, Ω_sp, SymState.getAnon?, SymState.getAnon?_setAnon_self, hCs]⟩
              · obtain ⟨Ct', hCt'⟩ := sp_exists_extract?_loanShrSnap ℓ_s sn_s _ h_out
                exact Or.inl ⟨.anonHole u_t Ct', by simp [SymHole.read?, Ω_sp, SymState.getAnon?, SymState.getAnon?_setAnon_ne _ (Ne.symm hu_f_ne), SymState.getAnon?_setAnon_self, hCt']⟩
            · have hne_uf : u_t ≠ u_f := fun he => by subst he; simp [SymReadTarget.read?, SymHole.read?, hu_f_none] at hrd
              exact Or.inl ⟨.anonHole u_t C_t, by simpa [SymHole.read?, Ω_sp, SymState.getAnon?, SymState.getAnon?_setAnon_ne _ (Ne.symm hne_uf), SymState.getAnon?_setAnon_ne _ (Ne.symm hut)] using hrd⟩
      let anonTy?_f : LLBC.Unnamed → Option SymTy := fun u' => if u' == u_f then some (.ref ρ τ_in .Mut) else none
      let slotRes_in : SlotResMap sc.ctx GF := fun k τ a =>
        if k == .loan ℓ_a then iprop(⌜HEq a a_in⌝ ∗ slotRes₀ (.loan ℓ_a) τ a) else slotRes₀ k τ a
      let slotRes_sub : SlotResMap sc.ctx GF := fun k τ a =>
        match k with
        | .loan ℓ => if ℓ == ℓ_new then slotRes_in (.loan ℓ₀) τ a else if ℓ == ℓ₀ then slotRes_in (.loan ℓ_new) τ a else slotRes_in (.loan ℓ) τ a
        | _ => slotRes_in k τ a
      let env_z : SymExecEnv sc.ctx := { env₁ with innerOrigin := fun _ => 0 }
      let llbc_f : LLBC.Unnamed → LLBCVal := fun _ => .borrowMut (L ℓ_a) v_l
      ihave Hpins0 := (sp_nestedInnerAddrPins_step (L := L) (L' := L) (io := env₁.innerOrigin) (io' := env_z.innerOrigin)
        (placePin := placePin) (ℓ₀ := ℓ₀) (ℓ_new := ℓ₀) rfl (fun _ _ => rfl) ℓ_a ℓ_a (fun _ => 0) w₁ w₁ τ_in ⟨hw₁_fr, Or.inl rfl⟩).2 $$ Hpins
      have hu_sp_f : Ω_sp.anons[u_f]? = some (.borrowMut ℓ_a w₁) := SymState.getAnon?_setAnon_self _ _ _
      have Hpack_sp : AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes_in U sc.opaqueAdts sc.sglobSig Ω_sp env₁ (fun _ => []) (.borrowMut ℓ_a w₁) (.ref ρ τ_in .Mut) (.borrowMut (L ℓ_a) v_l) ⊢@{IProp GF}
          AnonMutPayloads sc.env sc.ctx sc.bridge L γt slotRes_in U sc.opaqueAdts sc.sglobSig anonTy?_f (fun _ => []) Ω_sp env₁ (fun _ => none) llbc_f := by
        unfold AnonMutPayloads
        refine .trans ?_ (BigSepL.bigSepL_perm (sp_extTreeMap_erase_cons_perm Ω_sp.anons hu_sp_f)).mpr
        refine .trans ?_ BigSepL.bigSepL_cons.mpr
        iintro Hslot; isplitl [Hslot]
        · unfold AnonMutSlot; simp [anonTy?_f, llbc_f]; iexact Hslot
        · suffices hemp : ∀ xs : List (LLBC.Unnamed × SymVal), (∀ p ∈ xs, p.1 ≠ u_f) →
              ⊢@{IProp GF} ([∗list] p ∈ xs, AnonMutSlot sc.env sc.ctx sc.bridge L γt slotRes_in U sc.opaqueAdts sc.sglobSig anonTy?_f (fun _ => []) Ω_sp env₁ (fun _ => none) p.1 p.2 (llbc_f p.1)) by
            iapply (hemp (Ω_sp.anons.erase u_f).toList fun p hp => fun he => by
              have hm := (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mp hp
              rw [he, Std.ExtTreeMap.getElem?_erase] at hm; simp [Std.ReflCmp.compare_self] at hm)
          intro xs; induction xs with
          | nil => intro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
          | cons p xs ihx =>
            intro hne; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitr
            · unfold AnonMutSlot; simp [anonTy?_f, beq_false_of_ne (hne p (.head _))]; itrivial
            · exact ihx fun q hq => hne q (.tail _ hq)
      have Hunpack_sp : AnonMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes_sub U sc.opaqueAdts sc.sglobSig anonTy?_f (fun _ => []) (Ω_sp.substLoan ℓ_new ℓ₀) env_z (fun _ => none) llbc_f ⊢@{IProp GF}
          AnonValMutPayloads sc.env sc.ctx sc.bridge L' γt slotRes_sub U sc.opaqueAdts sc.sglobSig (Ω_sp.substLoan ℓ_new ℓ₀) env_z (fun _ => []) (.borrowMut ℓ_a w₂) (.ref ρ τ_in .Mut) (.borrowMut (L ℓ_a) v_l) := by
        have hu_sub_f : (Ω_sp.substLoan ℓ_new ℓ₀).anons[u_f]? = some (.borrowMut ℓ_a w₂) := by
          dsimp only [SymState.substLoan]
          rw [Std.ExtTreeMap.getElem?_map, hu_sp_f]; dsimp only [Option.map_some]
          simp [SymVal.substLoan, beq_false_of_ne hbm_in.2.2, hw₁_sub]
        unfold AnonMutPayloads
        refine (BigSepL.bigSepL_perm (sp_extTreeMap_erase_cons_perm (Ω_sp.substLoan ℓ_new ℓ₀).anons hu_sub_f)).mp.trans ?_
        refine BigSepL.bigSepL_cons.mp.trans ?_
        iintro ⟨Hslot, _⟩; unfold AnonMutSlot at Hslot; simpa [anonTy?_f, llbc_f] using Hslot
      ihave Hslot_in : AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes_in U sc.opaqueAdts sc.sglobSig Ω_sp env₁ (fun _ => []) (.borrowMut ℓ_a w₁) (.ref ρ τ_in .Mut) (.borrowMut (L ℓ_a) v_l) $$ [Hw Hpins0] := by
        rw [AnonValMutPayloads.eq_def]; dsimp only
        simp only [Bool.eq_false_iff.mpr huns, Bool.false_eq_true, ↓reduceIte, hres]
        iexists a_in; isplitr; · { ipureintro; exact ⟨hev_sp, hbr⟩ }
        isplitl [Hw]
        · iintro %L₁' %Γ₁' %ΓB₁' %S₁' %valsB₁' %F₁ %hpre₁ Hfr₁
          icases (Hw L₁' Γ₁' ΓB₁' S₁' valsB₁' F₁ hpre₁) $$ Hfr₁ with ⟨Hpay₁, Hshr₁⟩
          iframe Hshr₁
          unfold LoanMutSlotPayload at Hpay₁ ⊢; dsimp only at Hpay₁ ⊢; rw [hres] at Hpay₁ ⊢
          icases Hpay₁ with ⟨%hlg, Hsr₁⟩
          isplitr; · { ipureintro; exact hlg }
          dsimp only [slotRes_in]; simp only [beq_self_eq_true, ↓reduceIte]
          isplitr; · { ipureintro; exact HEq.rfl }; iexact Hsr₁
        · iexact Hpins0
      ihave Hslot_out := Hunpack_sp $$ ((AnonMutPayloads_substLoan sc.env sc.ctx sc.bridge (L := L) (L' := L') γt
        (slotRes := slotRes_in) (slotRes' := slotRes_sub) U sc.opaqueAdts sc.sglobSig anonTy?_f
        (placePin := fun _ => []) (placePin' := fun _ => []) (Ω := Ω_sp) (env_exec := env₁) (env_exec' := env_z)
        ℓ_new ℓ₀ (fun _ => 0) huniq_sp hfresh_sp hstatValid hnot_stat_ℓ₀ hL_new hL_ne
        (fun ℓ hne => by
          funext τ' a'; dsimp only [slotRes_sub]
          by_cases h0 : ℓ = ℓ₀
          · subst h0; simp
          · simp [beq_false_of_ne h0, beq_false_of_ne hne])
        rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => none) llbc_f) $$ (Hpack_sp $$ Hslot_in))
      rw [AnonValMutPayloads.eq_def] at Hslot_out; dsimp only at Hslot_out
      simp only [Bool.eq_false_iff.mpr huns, Bool.false_eq_true, ↓reduceIte, hres] at Hslot_out
      icases Hslot_out with ⟨%a_in2, _, Hw2, Hpins2⟩
      iexists a_in
      isplitr; · { ipureintro; exact ⟨hev_plug τ_in a_in hev, hbr⟩ }
      isplitl [Hw2]
      · iintro %L₂' %Γ₂' %ΓB₂' %S₂' %valsB₂' %F₂ %hpre₂ Hfr₂
        have hpre₂' : (∀ ℓ₀, w₂.containsLoan ℓ₀ = true → L₂' ℓ₀ = L' ℓ₀) ∧
            (∀ s τ₀, symValContainsSymTy s τ₀ w₂ → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ₂' env_z.vals s τ₀) ∧
            (∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b w₂ → ΓB₂'.get? σ₀ = some e₀ →
              e₀.origTy = τ_b ∧ (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym → OssSymBindingCoherent sc.env sc.ctx sc.bridge Γ₂' valsB₂' s τ₀) ∧
              ∃ a_b extShr, env_z.vals σ₀ τ_b = some a_b ∧ EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (SymState.empty.withGhostStaticLoans extShr) valsB₂' e₀.valSym τ_b a_b) ∧
            valsB₂'.StatTypeUniq := by
          change env_z.vals with env₁.vals
          rw [← hvals]; exact hpre₂
        icases (Hw2 L₂' Γ₂' ΓB₂' S₂' valsB₂' F₂ hpre₂') $$ Hfr₂ with ⟨Hpay₂, Hshr₂⟩
        iframe Hshr₂
        unfold LoanMutSlotPayload at Hpay₂ ⊢; dsimp only at Hpay₂ ⊢; rw [hres] at Hpay₂ ⊢
        icases Hpay₂ with ⟨%hlg, Hsr₂⟩
        dsimp only [slotRes_sub, slotRes_in] at Hsr₂
        simp only [beq_false_of_ne hne_a_new, beq_false_of_ne hbm_in.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at Hsr₂
        icases Hsr₂ with ⟨%hheq, Hsr₀⟩
        cases eq_of_heq hheq
        isplitr; · { ipureintro; exact hlg }
        rw [hsr_a]; iexact Hsr₀
      · let ℓ_d : LLBC.Loan := ⟨((loansInVal w₂).map LLBC.Loan.val).foldl Nat.max 0 + 1⟩
        have hw₂_d : w₂.containsLoan ℓ_d = false := Bool.eq_false_iff.mpr fun hc => by
          have hm := List.mem_map_of_mem (f := LLBC.Loan.val) ((mem_loansInVal_iff ℓ_d w₂).mpr hc)
          have hle : ∀ (ns : List Nat) (acc : Nat), ∀ m ∈ ns, m ≤ ns.foldl Nat.max acc := fun ns => by
            induction ns with
            | nil => intro _ _ h; cases h
            | cons n ns ih =>
              intro acc m hm'; rcases List.mem_cons.mp hm' with rfl | htl
              · generalize Nat.max acc m = acc1
                have hacc : m ≤ acc1 := by subst_vars; exact Nat.le_max_right _ _
                clear hm; induction ns generalizing acc1 with | nil => exact hacc | cons k ks ihk => exact ihk _ (Nat.le_trans hacc (Nat.le_max_left _ _))
              · exact ih _ m htl
          have h1 := hle _ 0 ℓ_d.val hm; dsimp [ℓ_d] at h1; omega
        iapply (sp_nestedInnerAddrPins_step (L := L') (L' := L') (io := env_z.innerOrigin) (io' := env₂.innerOrigin)
          (placePin := fun _ => []) (ℓ₀ := ℓ_d) (ℓ_new := ℓ_d) rfl (fun _ _ => rfl) ℓ_a ℓ_a (fun _ => 0) w₂ w₂ τ_in
          ⟨hw₂_d, Or.inl rfl⟩).2
        iexact Hpins2

end ReborrowMutAbsSound
end Aeneas.IrisWP
