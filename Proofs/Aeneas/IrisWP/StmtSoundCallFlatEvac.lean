/-
  Wave-3C Flat Function Call Pre-Stage-6 Ghost Evacuation (`Aeneas.IrisWP.StmtSoundCallFlatEvac`,
  Milestone `M62` Part 2a / Phase 2).

  Companion module importing `StmtSoundCallFlatCore` and imported by `StmtSoundCallFlatRet`, keeping
  every Phase-2 `StmtSoundCallFlat*` module comfortably `≤ 2,800` LoC (`0` `sorry`s, `0` banned tokens):
  - `call_extRootLoanMapInj_fresh`, `call_symEnvCoherence_ext`, `call_callShrWandsBag_ext`,
    `call_dynStatRes_prune`, `call_anonMutPayloads_congr_vals`,
    `call_transport_charonStateCoreBody`,
  - Phase-2 `Rat` fraction-sum preservation across ghost loan evacuation (`call_evac_*`,
    `call_stateShrFracSumPhys_evacLoan_gen`, `call_stateResOnlyFracSum_evacLoan_gen`,
    `call_rootShrShadowed_evacLoan`),
  - `call_ownValLoanFrac_evacLoan_symB`, `call_interpAbsShrDagEager_evacFreshLoan`,
    `call_callArgValListRes_congr_L`, `call_evacuateOneFreshLoan`, & `call_evacuateFreshLoansCore`.
-/
import Proofs.Aeneas.IrisWP.StmtSoundCallFlatCore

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

/-! ## Section 3b: Phase-2 State Transport & Ghost-Loan Evacuation Helpers -/

section Stage6Evac

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem call_plug_containsLoan {ℓ : LLBC.Loan} :
    ∀ (C : SymValCtx) (w : SymVal), w.containsLoan ℓ = true → (C.plug w).containsLoan ℓ = true
  | .hole, _, h => h
  | .box C', w, h => by simpa [SymValCtx.plug, SymVal.containsLoan] using call_plug_containsLoan C' w h
  | .borrowMut _ C', w, h | .loanShr _ C', w, h => by
    simp [SymValCtx.plug, SymVal.containsLoan, call_plug_containsLoan C' w h]
  | .tuple _ C' _, w, h | .variant _ _ _ _ C' _, w, h | .array _ _ C' _, w, h | .slice _ _ C' _, w, h => by
    rw [SymValCtx.plug, SymVal.containsLoan, List.any_eq_true]
    exact ⟨⟨C'.plug w, by simp⟩, List.mem_attach _ _, call_plug_containsLoan C' w h⟩

private theorem evac_plug_containsSym {σ : SymId} :
    ∀ (C : SymValCtx) (w : SymVal), w.containsSym σ = true → (C.plug w).containsSym σ = true
  | .hole, _, h => h
  | .box C', w, h | .borrowMut _ C', w, h | .loanShr _ C', w, h => by
    simpa [SymValCtx.plug, SymVal.containsSym] using evac_plug_containsSym C' w h
  | .tuple _ C' _, w, h | .variant _ _ _ _ C' _, w, h
  | .array _ _ C' _, w, h | .slice _ _ C' _, w, h => by
    rw [SymValCtx.plug, SymVal.containsSym, List.any_eq_true]
    exact ⟨⟨C'.plug w, by simp⟩, List.mem_attach _ _, evac_plug_containsSym C' w h⟩

theorem call_symReadTarget_mem_allSyms
    {Ω : SymState} {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal} {σ : SymId}
    (ht : t.isHoleTarget = true) (hr : t.read? Ω = some (.loanShr ℓ snap))
    (hcs : snap.containsSym σ = true) : σ ∈ Ω.allSyms := by
  rw [mem_allSyms_iff_containsSym]
  cases t with
  | symHole h =>
    cases h with
    | localHole x C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hx : Ω.getLocal? x <;> simp [hx] at hr
      rename_i sl; cases sl <;> simp at hr; rename_i v₀
      rw [SymValCtx.extract?_eq_some_iff] at hr
      exact Or.inl ⟨x, v₀, hx, hr ▸ evac_plug_containsSym C (.loanShr ℓ snap) (by simpa [SymVal.containsSym] using hcs)⟩
    | anonHole u C =>
      simp only [SymReadTarget.read?, SymHole.read?] at hr
      cases hu : Ω.getAnon? u <;> simp [hu] at hr
      rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hr
      exact Or.inr (Or.inl ⟨u, v₀, hu, hr ▸ evac_plug_containsSym C (.loanShr ℓ snap) (by simpa [SymVal.containsSym] using hcs)⟩)
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hr
    cases ha : Ω.findAbs? aid <;> simp [ha] at hr
    rename_i A; cases he : A.entries[idx]? <;> simp [he] at hr
    rename_i e; cases hv : e.val? <;> simp [hv] at hr
    rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hr
    have hA_m : A ∈ Ω.abs := List.mem_of_find?_eq_some ha
    have he_m : e ∈ A.entries := List.mem_of_getElem? he
    have hvs : v₀.containsSym σ = true := hr ▸ evac_plug_containsSym C (.loanShr ℓ snap) (by simpa [SymVal.containsSym] using hcs)
    have hes : e.containsSym σ = true := by
      cases e <;> simp [AbsProjEntry.val?] at hv <;> subst hv <;> simpa [AbsProjEntry.containsSym, SymVal.containsSym] using hvs
    exact Or.inr (Or.inr ⟨A, hA_m, List.any_eq_true.mpr ⟨e, he_m, hes⟩⟩)
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

theorem call_containsLoan_of_containsBorrowMut {ℓ : LLBC.Loan} {e : AbsProjEntry}
    (h : e.containsBorrowMut ℓ = true) : e.containsLoan ℓ = true := by
  cases e with
  | borrowMut ℓ' v =>
    simp only [AbsProjEntry.containsBorrowMut, AbsProjEntry.containsLoan, Bool.or_eq_true] at h ⊢
    exact h.elim Or.inl (fun hv => Or.inr (SymVal.containsLoan_of_containsBorrowMut hv))
  | loanShr ℓ' sn =>
    simp only [AbsProjEntry.containsBorrowMut, AbsProjEntry.containsLoan, Bool.or_eq_true] at h ⊢
    exact Or.inr (SymVal.containsLoan_of_containsBorrowMut h)
  | _ => simp only [AbsProjEntry.containsBorrowMut] at h; cases h

private theorem call_containsLoan_of_containsLoanShr {ℓ : LLBC.Loan} {e : AbsProjEntry}
    (h : e.containsLoanShr ℓ = true) : e.containsLoan ℓ = true := by
  cases e with
  | loanShr ℓ' sn =>
    simp only [AbsProjEntry.containsLoanShr, AbsProjEntry.containsLoan, Bool.or_eq_true] at h ⊢
    exact h.elim Or.inl (fun hv => Or.inr (SymVal.containsLoan_of_containsLoanShr hv))
  | borrowMut ℓ' v =>
    simp only [AbsProjEntry.containsLoanShr, AbsProjEntry.containsLoan, Bool.or_eq_true] at h ⊢
    exact Or.inr (SymVal.containsLoan_of_containsLoanShr h)
  | _ => simp only [AbsProjEntry.containsLoanShr] at h; cases h

private theorem call_containsLoan_of_containsBorrowShrRes {ℓ : LLBC.Loan} {e : AbsProjEntry}
    (h : e.containsBorrowShrRes ℓ = true) : e.containsLoan ℓ = true := by
  cases e with
  | borrowShr ℓ' _ => simpa [AbsProjEntry.containsBorrowShrRes, AbsProjEntry.containsLoan] using h
  | borrowMut ℓ' v =>
    simp only [AbsProjEntry.containsBorrowShrRes, AbsProjEntry.containsLoan, Bool.or_eq_true] at h ⊢
    exact Or.inr (SymVal.containsLoan_of_containsBorrowShrRes h)
  | loanShr ℓ' sn =>
    simp only [AbsProjEntry.containsBorrowShrRes, AbsProjEntry.containsLoan, Bool.or_eq_true] at h ⊢
    exact Or.inr (SymVal.containsLoan_of_containsBorrowShrRes h)
  | _ => simp only [AbsProjEntry.containsBorrowShrRes] at h; cases h

theorem call_isExtPhysicalRootLoan_mem_allLoans {ext : ExtSigEnv} {Ω : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {ℓ : LLBC.Loan}
    (hr : IsExtPhysicalRootLoan ext Ω sglob ℓ) : ℓ ∈ Ω.allLoans := by
  rw [mem_allLoans_iff_containsLoan]
  rcases hr with ⟨h, sn, hread⟩ | ⟨_, _, rfl, hst⟩ | ⟨h, ty, hread⟩ | ⟨_, hbm⟩
  · cases h with
    | localHole x C =>
      simp only [SymHole.read?] at hread
      cases hx : Ω.getLocal? x <;> simp [hx] at hread
      rename_i s; cases s <;> simp at hread; rename_i v₀
      rw [SymValCtx.extract?_eq_some_iff] at hread
      exact Or.inl ⟨x, v₀, hx, hread ▸ call_plug_containsLoan C (.loanShr ℓ sn) (by simp [SymVal.containsLoan])⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hread
      cases hu : Ω.getAnon? u <;> simp [hu] at hread
      rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread
      exact Or.inr (Or.inl ⟨u, v₀, hu, hread ▸ call_plug_containsLoan C (.loanShr ℓ sn) (by simp [SymVal.containsLoan])⟩)
  · exact Or.inr (Or.inr (Or.inl hst))
  · cases h with
    | localHole x C =>
      simp only [SymHole.read?] at hread
      cases hx : Ω.getLocal? x <;> simp [hx] at hread
      rename_i s; cases s <;> simp at hread; rename_i v₀
      rw [SymValCtx.extract?_eq_some_iff] at hread
      exact Or.inl ⟨x, v₀, hx, hread ▸ call_plug_containsLoan C (.loanMut ℓ ty) (by simp [SymVal.containsLoan])⟩
    | anonHole u C =>
      simp only [SymHole.read?] at hread
      cases hu : Ω.getAnon? u <;> simp [hu] at hread
      rename_i v₀; rw [SymValCtx.extract?_eq_some_iff] at hread
      exact Or.inr (Or.inl ⟨u, v₀, hu, hread ▸ call_plug_containsLoan C (.loanMut ℓ ty) (by simp [SymVal.containsLoan])⟩)
  · rcases hbm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ha⟩
    · exact Or.inl ⟨x, v, hx, SymVal.containsLoan_of_containsBorrowMut hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, SymVal.containsLoan_of_containsBorrowMut hv⟩)
    · obtain ⟨e, he, hce⟩ := List.any_eq_true.mp ha
      exact Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, call_containsLoan_of_containsBorrowMut hce⟩⟩))

theorem call_extRootLoanMapInj_fresh
    {ext : ExtSigEnv} {Ω : SymState} {sglob : StaticGlobalEnv T GF Eff pc}
    {L L' : LLBC.Loan → LLBC.Loan}
    (hinj : ExtRootLoanMapInj ext Ω sglob L)
    (hL_old : ∀ ℓ ∈ Ω.allLoans, L' ℓ = L ℓ) :
    ExtRootLoanMapInj ext Ω sglob L' :=
  { staticId := fun e he ty hs =>
      (hL_old e.staticLoan ((mem_allLoans_iff_containsLoan Ω e.staticLoan).mpr
        (Or.inr (Or.inr (Or.inl (by simp [hs])))))).trans
        (hinj.staticId e he ty hs)
    rootInj := fun ℓ₁ ℓ₂ h1 h2 heq => by
      have h1' := hL_old ℓ₁ (call_isExtPhysicalRootLoan_mem_allLoans h1)
      have h2' := hL_old ℓ₂ (call_isExtPhysicalRootLoan_mem_allLoans h2)
      rw [h1', h2'] at heq; exact hinj.rootInj ℓ₁ ℓ₂ h1 h2 heq
    nonStaticDisj := fun ℓ hns e he => by
      have hr : IsExtPhysicalRootLoan ext Ω sglob ℓ := by
        rcases hns with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      rw [hL_old ℓ (call_isExtPhysicalRootLoan_mem_allLoans hr)]
      exact hinj.nonStaticDisj ℓ hns e he
    symAbsPhysDisj := fun ℓ₁ ℓ₂ h1 h2 => by
      have hl1 : ℓ₁ ∈ Ω.allLoans := call_isExtPhysicalRootLoan_mem_allLoans (ext := ext) (sglob := sglob) (Or.inl h1)
      rcases h2 with ⟨A, hA, sn, hs⟩
      have hl2 : ℓ₂ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ₂).mpr
        (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ₂ sn, hs, by simp [AbsProjEntry.containsLoan]⟩⟩)))
      rw [hL_old ℓ₁ hl1, hL_old ℓ₂ hl2]
      exact hinj.symAbsPhysDisj ℓ₁ ℓ₂ h1 ⟨A, hA, sn, hs⟩ }

mutual
  theorem call_symBInnerCoherent_congr_vals {krate : Crate} {fd : FunDecl}
      (opaqueAdts : List TypeDeclId) (ctx : PolyTyCtx Eff krate fd)
      (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω₀ : SymState)
      {vals₁ vals₂ : SymValEnv ctx}
      (hstat : ∀ ℓ ty, vals₁.stat ℓ ty = vals₂.stat ℓ ty)
      (hsn : ∀ (t : SymReadTarget) (ℓ_s : LLBC.Loan) (snap : SymVal) (σ : SymId),
        t.isHoleTarget = true → t.read? Ω₀ = some (.loanShr ℓ_s snap) →
        snap.containsSym σ = true → ∀ τ', vals₁ σ τ' = vals₂ σ τ') :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        (∀ σ, (∃ τ₀, snap.ContainsPlainSymTy σ τ₀) → ∀ τ', vals₁ σ τ' = vals₂ σ τ') →
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω₀ vals₁ snap v_sym τ →
        SymBInnerCoherent opaqueAdts ctx sglobSig Ω₀ vals₂ snap v_sym τ
    | .none, v_sym, τ, _, h => by
      rw [SymBInnerCoherent.eq_def] at h ⊢; exact h
    | .shr v_in F_in sub hns _ _, _, τ, hvs, h => by
      rw [SymBInnerCoherent.eq_def] at h ⊢
      cases hτ : ovsStripPatternsCore τ with
      | ref _ innerTy rk =>
        simp only [hτ] at h ⊢
        (cases rk with
        | Mut => exact h
        | Shared =>
          obtain ⟨⟨a_in, hev⟩, hsub⟩ := h
          refine ⟨⟨a_in, call_evalSymVal_congr_vals_all hstat (fun σ hcs => ?_) hsn hev⟩,
            call_symBInnerCoherent_congr_vals opaqueAdts ctx sglobSig Ω₀ hstat hsn sub v_in innerTy
              (fun σ ⟨τ₀, hst⟩ => hvs σ ⟨τ₀, by
                rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy.eq_def]; exact Or.inr hst⟩) hsub⟩
          have hplain := call_containsPlainSym_of_hasNoSymB hns hcs
          obtain ⟨τ₀, hty⟩ := call_containsPlainSym_iff_exists_symValContainsSymTy hplain
          exact hvs σ ⟨τ₀, by rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy.eq_def]; exact Or.inl hty⟩)
      | _ => simp only [hτ] at h ⊢; try exact h
    | .fields ss, v_sym, τ, hvs, h => by
      rw [SymBInnerCoherent.eq_def] at h ⊢
      have hvs_mem : ∀ s ∈ ss, ∀ σ, (∃ τ₀, s.ContainsPlainSymTy σ τ₀) → ∀ τ', vals₁ σ τ' = vals₂ σ τ' :=
        fun s hms σ ⟨τ₀, hst⟩ => hvs σ ⟨τ₀, by
          rw [SymBInnerSnap.ContainsPlainSymTy, SymBInnerContainsSymTy.eq_def]; exact ⟨s, hms, hst⟩⟩
      cases hv : v_sym with
      | box inner =>
        cases hτ : ovsStripPatternsCore τ with
        | box innerTy =>
          simp only [hv, hτ] at h ⊢
          cases ss with
          | nil => exact h
          | cons s ss' =>
            cases ss' with
            | nil => exact call_symBInnerCoherent_congr_vals opaqueAdts ctx sglobSig Ω₀ hstat hsn s inner innerTy (hvs_mem s (.head _)) h
            | cons _ _ => exact h
        | _ => simp only [hv, hτ] at h ⊢; try exact h
      | borrowMut _ inner =>
        cases hτ : ovsStripPatternsCore τ with
        | ref _ innerTy k =>
          simp only [hv, hτ] at h ⊢
          (cases k with
          | Shared => exact h
          | Mut =>
            cases ss with
            | nil => exact h
            | cons s ss' =>
              cases ss' with
              | nil => exact call_symBInnerCoherent_congr_vals opaqueAdts ctx sglobSig Ω₀ hstat hsn s inner innerTy (hvs_mem s (.head _)) h
              | cons _ _ => exact h)
        | _ => simp only [hv, hτ] at h ⊢; try exact h
      | tuple fs =>
        cases hτ : ovsStripPatternsCore τ with
        | tuple τs =>
          simp only [hv, hτ] at h ⊢; split at h
          · rename_i hs; simp only [hs]
            exact call_symBInnerCoherentList_congr_vals opaqueAdts ctx sglobSig Ω₀ hstat hsn ss fs τs hvs_mem h
          · rename_i hs; simp only [hs]; try exact h
        | adt id rs ts cs trs =>
          simp only [hv, hτ] at h ⊢
          (cases hsf : structFieldSymTys? krate id rs ts cs trs with
          | none => simp only [hsf] at h ⊢; try exact h
          | some fTys =>
            simp only [hsf] at h ⊢; split at h
            · rename_i hs; simp only [hs]
              exact call_symBInnerCoherentList_congr_vals opaqueAdts ctx sglobSig Ω₀ hstat hsn ss fs fTys hvs_mem h
            · rename_i hs; simp only [hs]; try exact h)
        | _ => simp only [hv, hτ] at h ⊢; try exact h
      | variant tyId vid disc fs =>
        cases hτ : ovsStripPatternsCore τ with
        | adt tyId' rs ts cs trs =>
          simp only [hv, hτ] at h ⊢; split at h
          · rename_i hty; simp only [hty]
            (cases hev : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
            | none => simp only [hev] at h ⊢; try exact h
            | some vTys =>
              simp only [hev] at h ⊢; split at h
              · rename_i hs; simp only [hs]
                exact call_symBInnerCoherentList_congr_vals opaqueAdts ctx sglobSig Ω₀ hstat hsn ss fs vTys hvs_mem h
              · rename_i hs; simp only [hs]; try exact h)
          · rename_i hty; simp only [hty]; try exact h
        | _ => simp only [hv, hτ] at h ⊢; try exact h
      | array _ es =>
        cases hτ : ovsStripPatternsCore τ with
        | array elemTy' _ =>
          simp only [hv, hτ] at h ⊢; split at h
          · rename_i hs; simp only [hs]
            exact call_symBInnerCoherentList_congr_vals opaqueAdts ctx sglobSig Ω₀ hstat hsn ss es _ hvs_mem h
          · rename_i hs; simp only [hs]; try exact h
        | _ => simp only [hv, hτ] at h ⊢; try exact h
      | slice _ es =>
        cases hτ : ovsStripPatternsCore τ with
        | slice elemTy' =>
          simp only [hv, hτ] at h ⊢; split at h
          · rename_i hs; simp only [hs]
            exact call_symBInnerCoherentList_congr_vals opaqueAdts ctx sglobSig Ω₀ hstat hsn ss es _ hvs_mem h
          · rename_i hs; simp only [hs]; try exact h
        | array elemTy' _ =>
          simp only [hv, hτ] at h ⊢; split at h
          · rename_i hs; simp only [hs]
            exact call_symBInnerCoherentList_congr_vals opaqueAdts ctx sglobSig Ω₀ hstat hsn ss es _ hvs_mem h
          · rename_i hs; simp only [hs]; try exact h
        | _ => simp only [hv, hτ] at h ⊢; try exact h
      | _ =>
        cases hτ : ovsStripPatternsCore τ <;> simp only [hv, hτ] at h ⊢ <;> try exact h
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by
    all_goals simp_wf
    all_goals try simp_all only [List.cons.sizeOf_spec]
    all_goals omega

  theorem call_symBInnerCoherentList_congr_vals {krate : Crate} {fd : FunDecl}
      (opaqueAdts : List TypeDeclId) (ctx : PolyTyCtx Eff krate fd)
      (sglobSig : StaticGlobalSig Eff krate fd ctx) (Ω₀ : SymState)
      {vals₁ vals₂ : SymValEnv ctx}
      (hstat : ∀ ℓ ty, vals₁.stat ℓ ty = vals₂.stat ℓ ty)
      (hsn : ∀ (t : SymReadTarget) (ℓ_s : LLBC.Loan) (snap : SymVal) (σ : SymId),
        t.isHoleTarget = true → t.read? Ω₀ = some (.loanShr ℓ_s snap) →
        snap.containsSym σ = true → ∀ τ', vals₁ σ τ' = vals₂ σ τ') :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ s ∈ ss, ∀ σ, (∃ τ₀, s.ContainsPlainSymTy σ τ₀) → ∀ τ', vals₁ σ τ' = vals₂ σ τ') →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω₀ vals₁ ss fs τs →
        SymBInnerCoherentList opaqueAdts ctx sglobSig Ω₀ vals₂ ss fs τs
    | [], [], [], _, h => by rw [SymBInnerCoherentList.eq_def] at h ⊢; exact h
    | s :: ss, f :: fs, t :: ts, hvs, h => by
      rw [SymBInnerCoherentList.eq_def] at h ⊢
      exact ⟨call_symBInnerCoherent_congr_vals opaqueAdts ctx sglobSig Ω₀ hstat hsn s f t
          (hvs s (.head _)) h.1,
        call_symBInnerCoherentList_congr_vals opaqueAdts ctx sglobSig Ω₀ hstat hsn ss fs ts
          (fun z hz => hvs z (.tail _ hz)) h.2⟩
    | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h => by
      rw [SymBInnerCoherentList.eq_def] at h ⊢; exact h
  termination_by ss _ _ => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem call_symEnvCoherence_ext
    {sc : CharonStateCtx T GF Eff pc krate fd} {Ω : SymState}
    {Γ Γ' : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S S' : ShrLoanPin T GF Eff pc} {L L' : LLBC.Loan → LLBC.Loan}
    {env env' : SymExecEnv sc.ctx} {vals_symB vals_symB' : SymValEnv sc.ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hcoh : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω Γ Γ_symB S L env vals_symB extShrLoans)
    (hL_sg : ∀ eg ∈ sc.sglob.entries, L' eg.staticLoan = L eg.staticLoan)
    (hΓ_old : ∀ σ ∈ Ω.allSyms, Γ'.get? σ = Γ.get? σ)
    (hvals_old : ∀ σ ∈ Ω.allSyms, ∀ τ, env'.vals σ τ = env.vals σ τ)
    (hvals_stat : ∀ ℓ ty, env'.vals.stat ℓ ty = env.vals.stat ℓ ty)
    (hvsb_old : ∀ σ ∈ Ω.allSyms, ∀ τ, vals_symB' σ τ = vals_symB σ τ)
    (hvsb_stat : ∀ ℓ ty, vals_symB'.stat ℓ ty = vals_symB.stat ℓ ty)
    (hS_pin_old : ∀ ℓ ∈ Ω.allLoans, ∀ H a w u, S'.Pins (L' ℓ) H a w u → S.Pins (L ℓ) H a w u)
    (hsb_evac : ∀ σ₀ e, Ω.containsSymB σ₀ → Γ_symB.get? σ₀ = some e →
      (∀ s, e.valSym.containsSym s = true → ∀ τ', vals_symB' s τ' = vals_symB s τ') ∧
      (∀ s τ₀, SymValContainsSymTy s τ₀ e.valSym → Γ'.get? s = Γ.get? s ∧ ∀ τ', vals_symB' s τ' = vals_symB s τ') ∧
      (∀ s τ₀, e.inner.ContainsPlainSymTy s τ₀ → Γ'.get? s = Γ.get? s ∧ ∀ τ', vals_symB' s τ' = vals_symB s τ')) :
    SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω Γ' Γ_symB S' L' env' vals_symB' extShrLoans where
  staticSigValid := hcoh.staticSigValid
  staticLoansWf := hcoh.staticLoansWf
  symCoherent σ τ' hc := by
    have hm : σ ∈ Ω.allSyms := (mem_allSyms_iff_containsSym Ω σ).mpr (by
      rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hv⟩ | ⟨ℓ, sn, hsn, hv⟩⟩
      · exact Or.inl ⟨x, v, hx, call_symValContainsSymTy_containsSym hv⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, call_symValContainsSymTy_containsSym hv⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, hbm, by simp [AbsProjEntry.containsSym, call_symValContainsSymTy_containsSym hv]⟩⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ sn, hsn, by simp [AbsProjEntry.containsSym, call_symValContainsSymTy_containsSym hv]⟩⟩))
    rcases hcoh.symCoherent σ τ' hc with
      ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩ |
      ⟨el, len, H, hres, a_hi, asl, aarr, rfl, hb, hv1, hv2, hl, hc', hrel⟩
    · exact Or.inl ⟨H, hres, a_hi, a_l1, by simpa [SymValTypedEnv.Binds, hΓ_old σ hm] using hb,
        (hvals_old σ hm τ').trans hv, hrel⟩
    · exact Or.inr ⟨el, len, H, hres, a_hi, asl, aarr, rfl, by simpa [SymValTypedEnv.Binds, hΓ_old σ hm] using hb,
        (hvals_old σ hm (.slice el)).trans hv1, (hvals_old σ hm (.array el len)).trans hv2, hl, hc', hrel⟩
  symBCoherent σ τ' hc := by
    have hm : σ ∈ Ω.allSyms := (mem_allSyms_iff_containsSym Ω σ).mpr (by
      rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hv⟩ | ⟨ℓ, sn, hsn, hv⟩⟩
      · exact Or.inl ⟨x, v, hx, call_symValContainsSymBTy_containsSym hv⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, call_symValContainsSymBTy_containsSym hv⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, hbm, by simp [AbsProjEntry.containsSym, call_symValContainsSymBTy_containsSym hv]⟩⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ sn, hsn, by simp [AbsProjEntry.containsSym, call_symValContainsSymBTy_containsSym hv]⟩⟩))
    have hc_sb : Ω.containsSymB σ := by
      rcases hc with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, ⟨ℓ, v, hbm, hv⟩ | ⟨ℓ, sn, hsn, hv⟩⟩
      · exact Or.inl ⟨x, v, hx, os_containsSymB_of_symValContains hv⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, os_containsSymB_of_symValContains hv⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ v, hbm, by simp [AbsProjEntry.containsSymB, os_containsSymB_of_symValContains hv]⟩⟩)
      · exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanShr ℓ sn, hsn, by simp [AbsProjEntry.containsSymB, os_containsSymB_of_symValContains hv]⟩⟩)
    have hsn_congr : ∀ (t : SymReadTarget) (ℓ_s : LLBC.Loan) (snap : SymVal) (s : SymId),
        t.isHoleTarget = true → t.read? (Ω.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ_s snap) →
        snap.containsSym s = true → ∀ τ'', vals_symB s τ'' = vals_symB' s τ'' := fun t _ snap s ht hr hs τ'' => by
      rw [SymState.withGhostStaticLoans_readTarget_read? Ω extShrLoans ht] at hr
      exact (hvsb_old s (call_symReadTarget_mem_allSyms ht hr hs) τ'').symm
    rcases hcoh.symBCoherent σ τ' hc with
      ⟨e, a_l1, heq, hg, ho, hv, hev⟩ |
      ⟨el, len, e, a_sl, a_arr, heq, rfl, horig, hg, hsl, harr, hlen, hc', hev⟩
    · have hex := (hsb_evac σ e hc_sb hg).1
      exact Or.inl ⟨e, a_l1, heq, hg, ho, (hvals_old σ hm τ').trans hv,
        call_evalSymVal_congr_vals_all (fun ℓ ty => (hvsb_stat ℓ ty).symm)
          (fun s hs τ'' => (hex s hs τ'').symm) hsn_congr hev⟩
    · have hex := (hsb_evac σ e hc_sb hg).1
      exact Or.inr ⟨el, len, e, a_sl, a_arr, heq, rfl, horig, hg,
        (hvals_old σ hm (.slice el)).trans hsl, (hvals_old σ hm (.array el len)).trans harr, hlen, hc',
        call_evalSymVal_congr_vals_all (fun ℓ ty => (hvsb_stat ℓ ty).symm)
          (fun s hs τ'' => (hex s hs τ'').symm) hsn_congr hev⟩
  symBPlainSymCoherent σ_b e s τ₀ hΩ hg hc := by
    have he := hsb_evac σ_b e hΩ hg
    have ⟨hΓ, hvsb⟩ : Γ'.get? s = Γ.get? s ∧ ∀ τ', vals_symB' s τ' = vals_symB s τ' :=
      hc.elim (he.2.1 s τ₀) (he.2.2 s τ₀)
    rcases hcoh.symBPlainSymCoherent σ_b e s τ₀ hΩ hg hc with
      ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩ |
      ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hsl, harr, hlen, hc', hrel⟩
    · exact Or.inl ⟨H, hres, a_hi, a_l1, by simpa [SymValTypedEnv.Binds, hΓ] using hb,
        (hvsb τ₀).trans hv, hrel⟩
    · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, by simpa [SymValTypedEnv.Binds, hΓ] using hb,
        (hvsb (.slice el)).trans hsl, (hvsb (.array el len)).trans harr, hlen, hc', hrel⟩
  symBInnerCoherent σ_b e hΩ hg := by
    have he := hsb_evac σ_b e hΩ hg
    have hsn_congr : ∀ (t : SymReadTarget) (ℓ_s : LLBC.Loan) (snap : SymVal) (s : SymId),
        t.isHoleTarget = true → t.read? (Ω.withGhostStaticLoans extShrLoans) = some (.loanShr ℓ_s snap) →
        snap.containsSym s = true → ∀ τ'', vals_symB s τ'' = vals_symB' s τ'' := fun t _ snap s ht hr hs τ'' => by
      rw [SymState.withGhostStaticLoans_readTarget_read? Ω extShrLoans ht] at hr
      exact (hvsb_old s (call_symReadTarget_mem_allSyms ht hr hs) τ'').symm
    exact call_symBInnerCoherent_congr_vals sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extShrLoans)
      (fun ℓ ty => (hvsb_stat ℓ ty).symm) hsn_congr e.inner e.valSym e.origTy
      (fun s ⟨τ₀, hst⟩ τ' => ((he.2.2 s τ₀ hst).2 τ').symm)
      (hcoh.symBInnerCoherent σ_b e hΩ hg)
  pinCoherent ℓ_r sn H a_hi w u h_hr hp := by
    rcases h_hr with ⟨h, hr⟩
    have hr' : h.read? Ω = some (.loanShr ℓ_r sn) := by cases h <;> exact hr
    have hl : ℓ_r ∈ Ω.allLoans := call_isExtPhysicalRootLoan_mem_allLoans (ext := sc.ext) (sglob := sc.sglob) (Or.inl ⟨h, sn, hr'⟩)
    obtain ⟨τ_s, hres, a_l1, hrel, hev⟩ := hcoh.pinCoherent ℓ_r sn H a_hi w u ⟨h, hr⟩ (hS_pin_old ℓ_r hl H a_hi w u hp)
    exact ⟨τ_s, hres, a_l1, hrel, call_evalSymVal_congr_vals_all (fun ℓ ty => (hvals_stat ℓ ty).symm)
      (fun s hs τ' => (hvals_old s (call_symReadTarget_mem_allSyms (t := .symHole h) rfl hr hs) τ').symm)
      (fun (t : SymReadTarget) _ (sn' : SymVal) (s : SymId) ht hrt hs τ' =>
        (hvals_old s (call_symReadTarget_mem_allSyms ht hrt hs) τ').symm) hev⟩
  sglobCoherent gid entry hg := by
    obtain ⟨eg, hsym, hlu, hid, hL, hrel⟩ := hcoh.sglobCoherent gid entry hg
    have hmem : eg ∈ sc.sglob.entries := List.mem_of_find?_eq_some hlu
    exact ⟨eg, hsym, hlu, hid, (hL_sg eg hmem).trans hL, hrel⟩
  shrLoanSnapEval ℓ ty_b τ hc heq hcar := by
    rcases hcoh.shrLoanSnapEval ℓ ty_b τ hc heq hcar with ⟨t_l, sn, hf, ht, hr, a, hev⟩ | hst | ⟨ty_s, a_st, hst, hng, hget, heq', hcar'⟩
    · exact Or.inl ⟨t_l, sn, hf, ht, hr, a, call_evalSymVal_congr_vals_all (fun ℓ ty => (hvals_stat ℓ ty).symm)
        (fun s hs τ' => (hvals_old s (call_symReadTarget_mem_allSyms ht hr hs) τ').symm)
        (fun (t : SymReadTarget) _ (sn' : SymVal) (s : SymId) ht' hrt hs τ' =>
          (hvals_old s (call_symReadTarget_mem_allSyms ht' hrt hs) τ').symm) hev⟩
    · exact Or.inr (Or.inl hst)
    · exact Or.inr (Or.inr ⟨ty_s, a_st, hst, hng, (hvals_stat ℓ ty_s).trans hget, heq', hcar'⟩)
  resLoanSnapEval ℓ ty_b τ hc heq hcar := by
    obtain ⟨t_l, sn, hf, ht, hr, a, hev⟩ := hcoh.resLoanSnapEval ℓ ty_b τ hc heq hcar
    exact ⟨t_l, sn, hf, ht, hr, a, call_evalSymVal_congr_vals_all (fun ℓ ty => (hvals_stat ℓ ty).symm)
      (fun s hs τ' => (hvals_old s (call_symReadTarget_mem_allSyms ht hr hs) τ').symm)
      (fun (t : SymReadTarget) _ (sn' : SymVal) (s : SymId) ht' hrt hs τ' =>
        (hvals_old s (call_symReadTarget_mem_allSyms ht' hrt hs) τ').symm) hev⟩

theorem call_callShrWandsBag_ext {S S' : ShrLoanPin T GF Eff pc}
    {L L' : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    (bag : CallShrWandsBag T GF Eff pc S L γt) (usedPhys : List LLBC.Loan)
    (hsub_nil : bag.subpins = [])
    (hL : (∀ w ∈ bag.wands, (∀ p ∈ w.retLoans, L' p.1 = L p.1) ∧
        (∀ p ∈ w.retCollected, L' p.1 = L p.1) ∧ (∀ p ∈ w.parkedIn, L' p.ℓ_in = L p.ℓ_in)) ∧
      (∀ r ∈ bag.relays, L' r.ℓ_root = L r.ℓ_root))
    (hused : (∀ w ∈ bag.wands, (∀ p ∈ w.retLoans, L p.1 ∈ usedPhys) ∧
        (∀ p ∈ w.retCollected, L p.1 ∈ usedPhys) ∧ (∀ p ∈ w.parkedIn, L p.ℓ_in ∈ usedPhys)) ∧
      (∀ r ∈ bag.relays, r.ℓ_phys ∈ usedPhys))
    (hS : ∀ ℓp ∈ usedPhys, S'.get? ℓp = S.get? ℓp)
    (hret : ∀ w ∈ bag.wands, ∀ p ∈ w.retCollected, (S.get? (L p.1)).isSome = true)
    (hpark : ∀ w ∈ bag.wands, ∀ p ∈ w.parkedIn, (S.get? (L p.ℓ_in)).isSome = true) :
    ∃ bag' : CallShrWandsBag T GF Eff pc S' L' γt,
      (bag.inv ⊢@{IProp GF} bag'.inv) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.retCollected, (S'.get? (L' p.1)).isSome = true) ∧
      (∀ w' ∈ bag'.wands, ∀ p ∈ w'.parkedIn, (S'.get? (L' p.ℓ_in)).isSome = true) ∧
      (∀ s ∈ bag'.subpins, False) ∧
      (bag'.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
        bag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))) ∧
      (bag'.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
        bag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot))) ∧
      (∀ ℓ, bag'.cancelledFracSym ℓ = bag.cancelledFracSym ℓ) ∧
      bag'.addrPins = bag.addrPins ∧
      (∀ Γ_symB Γ_symB_free, CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag →
        CallShrWandsBag.symBFreeCoherent Γ_symB Γ_symB_free bag') ∧
      (∀ Ω F_abs F_abs_free, CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag →
        CallShrWandsBag.fAbsFreeCoherent Ω F_abs F_abs_free bag') := by
  let trW : ∀ w ∈ bag.wands, CallShrRegionWand T GF Eff pc S' L' γt := fun w hw =>
    { ownerAid := w.ownerAid, retLoans := w.retLoans, retCollected := w.retCollected, parkedIn := w.parkedIn
      held := w.held, inTokensProp := w.inTokensProp
      wand := by
        iintro Hh Hp Hreqs; ihave H1 := w.wand $$ Hh; ihave H2 := H1 $$ Hp; iapply H2
        iapply (InterpAbsLoanShrIn_congr_ctx γt w.retLoans
          (fun p hp => (hL.1 w hw).1 p hp)
          (fun p hp => by rw [(hL.1 w hw).1 p hp, hS (L p.1) ((hused.1 w hw).1 p hp)])).1
        iexact Hreqs
      hinTokens := w.hinTokens.trans (InterpAbsLoanShrIn_congr_ctx γt (w.parkedIn.map fun p => (p.ℓ_in, p.q_in))
        (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact ((hL.1 w hw).2.2 p hp).symm)
        (fun q hq => by
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          rw [(hL.1 w hw).2.2 p hp, hS (L p.ℓ_in) ((hused.1 w hw).2.2 p hp)])).1 }
  let trR : ∀ r ∈ bag.relays, CallRelayLedgerEntry T GF Eff pc S' L' γt := fun r hr =>
    { ℓ_root := r.ℓ_root, ℓ_phys := r.ℓ_phys, pin := r.pin, q_ret := r.q_ret, q_tot := r.q_tot
      hL := (hL.2 r hr).trans r.hL
      hS := (hS r.ℓ_phys (hused.2 r hr)).trans r.hS }
  let bag' : CallShrWandsBag T GF Eff pc S' L' γt :=
    { wands := bag.wands.attach.map fun p => trW p.1 p.2
      subpins := []
      relays := bag.relays.attach.map fun p => trR p.1 p.2
      addrPins := bag.addrPins }
  have hmap_w : bag'.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
      bag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) := by
    dsimp only [bag']; rw [List.map_map]
    suffices ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
        (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S' L' γt),
        (∀ w hw, (tw w hw).ownerAid = w.ownerAid ∧ (tw w hw).retLoans = w.retLoans ∧
          (tw w hw).retCollected = w.retCollected ∧ (tw w hw).parkedIn = w.parkedIn) →
        (ws.attach.map fun p => ((tw p.1 p.2).ownerAid, (tw p.1 p.2).retLoans,
          (tw p.1 p.2).retCollected, (tw p.1 p.2).parkedIn)) =
          ws.map fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn) from
      this bag.wands trW fun _ _ => ⟨rfl, rfl, rfl, rfl⟩
    intro ws; induction ws with | nil => intro _ _; rfl | cons w ws ih =>
      intro tw htw; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
        (htw w (.head _)).1, (htw w (.head _)).2.1, (htw w (.head _)).2.2.1, (htw w (.head _)).2.2.2]
      exact congrArg _ (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz)))
  have hmap_r : bag'.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
      bag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) := by
    dsimp only [bag']; rw [List.map_map]
    suffices ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt))
        (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc S' L' γt),
        (∀ r hr, (tr r hr).ℓ_root = r.ℓ_root ∧ (tr r hr).ℓ_phys = r.ℓ_phys ∧
          (tr r hr).pin = r.pin ∧ (tr r hr).q_ret = r.q_ret ∧ (tr r hr).q_tot = r.q_tot) →
        (rs.attach.map fun p => ((tr p.1 p.2).ℓ_root, (tr p.1 p.2).ℓ_phys, (tr p.1 p.2).pin,
          (tr p.1 p.2).q_ret, (tr p.1 p.2).q_tot)) =
          rs.map fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot) from
      this bag.relays trR fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
    intro rs; induction rs with | nil => intro _ _; rfl | cons r rs ih =>
      intro tr htr; simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def,
        (htr r (.head _)).1, (htr r (.head _)).2.1, (htr r (.head _)).2.2.1,
        (htr r (.head _)).2.2.2.1, (htr r (.head _)).2.2.2.2]
      exact congrArg _ (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz)))
  have hcanc_eq : ∀ ℓ, bag'.cancelledFracSym ℓ = bag.cancelledFracSym ℓ := fun ℓ => by
    unfold CallShrWandsBag.cancelledFracSym
    have hpk : bag'.wands.map (·.parkedIn) = bag.wands.map (·.parkedIn) := by
      have h1 := congrArg (List.map fun x => x.2.2.2) hmap_w
      simpa [List.map_map, Function.comp_def] using h1
    suffices haux : ∀ (ws' : List (CallShrRegionWand T GF Eff pc S' L' γt))
        (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
        ws'.map (·.parkedIn) = ws.map (·.parkedIn) →
        (ws'.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else (0 : Rat)).sum =
        (ws.flatMap fun w => w.parkedIn.map fun p => if p.isCancelled && (p.ℓ_in == ℓ) then p.q_in.val else (0 : Rat)).sum from
      haux bag'.wands bag.wands hpk
    intro ws'; induction ws' with
    | nil => intro ws hpk'; cases ws <;> simp_all
    | cons w' ws' ih =>
      intro ws hpk'; cases ws with
      | nil => simp at hpk'
      | cons w ws =>
        simp only [List.map_cons, List.cons.injEq] at hpk'
        simp only [List.flatMap_cons, hpk'.1, List.sum_append, ih ws hpk'.2]
  have hpark_frac_eq : ∀ aid idx, bag'.parkedActiveFracAt aid idx = bag.parkedActiveFracAt aid idx := fun aid idx => by
    unfold CallShrWandsBag.parkedActiveFracAt
    have hpk : bag'.wands.map (·.parkedIn) = bag.wands.map (·.parkedIn) := by
      have h1 := congrArg (List.map fun x => x.2.2.2) hmap_w
      simpa [List.map_map, Function.comp_def] using h1
    suffices haux : ∀ (ws' : List (CallShrRegionWand T GF Eff pc S' L' γt))
        (ws : List (CallShrRegionWand T GF Eff pc S L γt)),
        ws'.map (·.parkedIn) = ws.map (·.parkedIn) →
        (ws'.flatMap fun w => w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == aid) && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum =
        (ws.flatMap fun w => w.parkedIn.map fun p =>
          if !p.isCancelled && (p.aid == aid) && (p.idx == idx) then p.q_in.val else (0 : Rat)).sum from
      haux bag'.wands bag.wands hpk
    intro ws'; induction ws' with
    | nil => intro ws hpk'; cases ws <;> simp_all
    | cons w' ws' ih =>
      intro ws hpk'; cases ws with
      | nil => simp at hpk'
      | cons w ws =>
        simp only [List.map_cons, List.cons.injEq] at hpk'
        simp only [List.flatMap_cons, hpk'.1, List.sum_append, ih ws hpk'.2]
  refine ⟨bag', ?_, ?_, ?_, (fun _ h => by cases h), hmap_w, hmap_r, hcanc_eq, rfl, ?_, ?_⟩
  · unfold CallShrWandsBag.inv; dsimp only [bag']
    refine BI.sep_mono ?_ (BI.sep_mono ?_ .rfl)
    · rw [BigSepL.bigSepL_map]
      suffices ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S' L' γt),
          (∀ (w : CallShrRegionWand T GF Eff pc S L γt) (hw : w ∈ ws),
            (tw w hw).held = w.held ∧ (tw w hw).retCollected = w.retCollected) →
          (∀ (w : CallShrRegionWand T GF Eff pc S L γt) (_ : w ∈ ws),
            ∀ p ∈ w.retCollected, L' p.1 = L p.1 ∧ S'.get? (L p.1) = S.get? (L p.1)) →
          ([∗list] w ∈ ws, w.inv) ⊢@{IProp GF} ([∗list] p ∈ ws.attach, (tw p.1 p.2).inv) from
        this bag.wands trW (fun _ _ => ⟨rfl, rfl⟩) fun w hw p hp =>
          ⟨(hL.1 w hw).2.1 p hp, hS (L p.1) ((hused.1 w hw).2.1 p hp)⟩
      intro ws; induction ws with | nil => intro _ _ _; exact .rfl | cons w ws ih =>
        intro tw htw hrc; simp only [List.attach_cons]; iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hw, Hws⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hw]
        · unfold CallShrRegionWand.inv; rw [(htw w (.head _)).1, (htw w (.head _)).2]
          iapply (BI.sep_mono .rfl (InterpAbsLoanShrIn_congr_ctx (S₁ := S) (S₂ := S') (L₁ := L) (L₂ := L') γt w.retCollected
            (fun p hp => (hrc w (.head _) p hp).1.symm)
            (fun p hp => by rw [(hrc w (.head _) p hp).1, (hrc w (.head _) p hp).2])).1)
          iexact Hw
        · rw [BigSepL.bigSepL_map]
          iapply (ih (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz))
            (fun z hz => hrc z (.tail _ hz)))
          iexact Hws
    · rw [BigSepL.bigSepL_map]
      suffices ∀ (rs : List (CallRelayLedgerEntry T GF Eff pc S L γt))
          (tr : ∀ r ∈ rs, CallRelayLedgerEntry T GF Eff pc S' L' γt),
          (∀ (r : CallRelayLedgerEntry T GF Eff pc S L γt) (hr : r ∈ rs), (tr r hr).retTok = r.retTok) →
          ([∗list] r ∈ rs, r.retTok) ⊢@{IProp GF} ([∗list] p ∈ rs.attach, (tr p.1 p.2).retTok) from
        this bag.relays trR fun _ _ => rfl
      intro rs; induction rs with | nil => intro _ _; exact .rfl | cons r rs ih =>
        intro tr htr; simp only [List.attach_cons]; iintro H
        icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hr, Hrs⟩
        iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hr]; · rw [htr r (.head _)]; iexact Hr
        · rw [BigSepL.bigSepL_map]
          iapply (ih (fun z hz => tr z (.tail _ hz)) (fun z hz => htr z (.tail _ hz))); iexact Hrs
  · intro w' hw' p hp
    simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩
    rw [(hL.1 w hw).2.1 p hp, hS (L p.1) ((hused.1 w hw).2.1 p hp)]; exact hret w hw p hp
  · intro w' hw' p hp
    simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
    rcases hw' with ⟨w, hw, rfl⟩
    rw [(hL.1 w hw).2.2 p hp, hS (L p.ℓ_in) ((hused.1 w hw).2.2 p hp)]; exact hpark w hw p hp
  · intro Γ_symB Γ_symB_free ⟨_, _, hsym⟩
    refine ⟨rfl, .nil, fun σ => ⟨fun _ => (hsym σ).1 fun s hs => absurd hs (by rw [hsub_nil]; simp),
      fun _ h => by cases h⟩⟩
  · intro Ω F_abs F_abs_free ⟨hpk, ⟨hndr, hrrel⟩, hloop, hwl⟩
    have hwl' : CallShrWandsBag.WandListWf Ω bag'.wands bag'.relays := by
      have haux : ∀ (ws : List (CallShrRegionWand T GF Eff pc S L γt))
          (tw : ∀ w ∈ ws, CallShrRegionWand T GF Eff pc S' L' γt),
          (∀ (w : CallShrRegionWand T GF Eff pc S L γt) (hw : w ∈ ws),
            (tw w hw).ownerAid = w.ownerAid ∧ (tw w hw).retLoans = w.retLoans ∧
            (tw w hw).retCollected = w.retCollected ∧ (tw w hw).parkedIn = w.parkedIn) →
          (∀ (w : CallShrRegionWand T GF Eff pc S L γt), w ∈ ws →
            (∀ p ∈ w.retLoans, L' p.1 = L p.1) ∧ (∀ p ∈ w.retCollected, L' p.1 = L p.1) ∧
            (∀ p ∈ w.parkedIn, L' p.ℓ_in = L p.ℓ_in)) →
          (∀ (w : CallShrRegionWand T GF Eff pc S L γt), w ∈ ws →
            (∀ p ∈ w.retLoans, L p.1 ∈ usedPhys) ∧ (∀ p ∈ w.retCollected, L p.1 ∈ usedPhys) ∧
            (∀ p ∈ w.parkedIn, L p.ℓ_in ∈ usedPhys)) →
          CallShrWandsBag.WandListWf Ω ws bag.relays →
          CallShrWandsBag.WandListWf Ω (ws.attach.map fun p => tw p.1 p.2) bag'.relays := by
        intro ws; induction ws with | nil => intro _ _ _ _ _; trivial | cons w ws ih =>
          intro tw htw hLw huw hw_w
          obtain ⟨ho, hrl, hrc, hpk_w⟩ := htw w (.head _)
          rw [List.attach_cons, List.map_cons, List.map_map]
          refine ⟨⟨by rw [hrl]; exact hw_w.1.1, fun p hp => by
              rw [hrl] at hp
              obtain ⟨h1, pin, hpin, hsc⟩ := hw_w.1.2 p hp
              exact ⟨h1, pin, by rw [(hLw w (.head _)).1 p hp, hS (L p.1) ((huw w (.head _)).1 p hp)]; exact hpin, hsc⟩⟩,
            fun p hp w' hw' q hq => by
              rw [hrl] at hp; rw [List.mem_map] at hw'; rcases hw' with ⟨⟨u, hu⟩, _, rfl⟩
              dsimp only [Function.comp_def] at hq
              rw [(htw u (.tail _ hu)).2.1] at hq; exact hw_w.2.1 p hp u hu q hq,
            fun p hp => ⟨fun q hq => by rw [hrl] at hp; rw [hpk_w] at hq; exact (hw_w.2.2.1 p hp).1 q hq,
              fun w' hw' q hq => by
                rw [hrl] at hp; rw [List.mem_map] at hw'; rcases hw' with ⟨⟨u, hu⟩, _, rfl⟩
                dsimp only [Function.comp_def] at hq
                rw [(htw u (.tail _ hu)).2.2.2] at hq; exact (hw_w.2.2.1 p hp).2 u hu q hq⟩,
            fun q hq hnc => by rw [hpk_w] at hq; rw [ho]; exact hw_w.2.2.2.1 q hq hnc,
            fun q hq hqc => by
              rw [hpk_w] at hq; obtain ⟨hsrc, hown⟩ := hw_w.2.2.2.2.1 q hq hqc
              refine ⟨hsrc.elim (fun ⟨A, hA, hid, sn, hsn⟩ => Or.inl ⟨A, hA, hid.trans ho.symm, sn, hsn⟩)
                  (fun ⟨r, hr, h1⟩ => Or.inr ⟨trR r hr, List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_attach _ _, rfl⟩, h1⟩),
                fun w' hw' pr hpr hnc_pr he => by
                  rw [List.mem_map] at hw'; rcases hw' with ⟨⟨u, hu⟩, _, rfl⟩
                  dsimp only [Function.comp_def] at hpr hnc_pr ⊢
                  rw [(htw u (.tail _ hu)).2.1] at hpr
                  have hnc : pr ∉ u.retCollected := fun hm => hnc_pr (by rw [(htw u (.tail _ hu)).2.2.1]; exact hm)
                  exact (htw u (.tail _ hu)).1.trans ((hown u hu pr hpr hnc he).trans ho.symm)⟩,
            by rw [hrc]; exact hw_w.2.2.2.2.2.1,
            fun c hc => by rw [hrc] at hc; rw [hrl]; exact hw_w.2.2.2.2.2.2.1 c hc,
            fun p hp hnc => by
              rw [hrl] at hp
              have hpn : p ∉ w.retCollected := fun hm => hnc (by rw [hrc]; exact hm)
              rcases hw_w.2.2.2.2.2.2.2.1 p hp hpn with ⟨A, hA, hid, sn, hsn⟩ | ⟨r, hr, h1, h2⟩
              · exact Or.inl ⟨A, hA, hid.trans ho.symm, sn, hsn⟩
              · exact Or.inr ⟨trR r hr, by simp [bag', List.mem_map]; exact ⟨r, hr, rfl⟩, h1, h2⟩,
            ih (fun z hz => tw z (.tail _ hz)) (fun z hz => htw z (.tail _ hz))
              (fun z hz => hLw z (.tail _ hz)) (fun z hz => huw z (.tail _ hz)) hw_w.2.2.2.2.2.2.2.2⟩
      exact haux bag.wands trW (fun _ _ => ⟨rfl, rfl, rfl, rfl⟩) hL.1 hused.1 hwl
    refine ⟨fun w' hw' p hp hnc => ?_, ⟨?_, fun r' hr' => ?_⟩, fun A hA => ?_, hwl'⟩
    · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
      rcases hw' with ⟨w, hw, rfl⟩; exact hpk w hw p hp hnc
    · have hm : bag'.relays.map (·.ℓ_root) = bag.relays.map (·.ℓ_root) := by
        have h1 := congrArg (List.map fun x => x.1) hmap_r
        simpa [List.map_map, Function.comp_def] using h1
      rw [hm]; exact hndr
    · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hr'
      rcases hr' with ⟨r, hr, rfl⟩; obtain ⟨hnc, hsm⟩ := hrrel r hr
      exact ⟨hnc, by dsimp only [trR]; rw [hcanc_eq r.ℓ_root]; exact hsm⟩
    · obtain ⟨hnop, hl1, hl2, hAloop⟩ := hloop A hA
      refine ⟨hnop, hl1, hl2, fun idx e he => ?_⟩; have h0 := hAloop idx e he
      cases e with
      | borrowShr ℓ_in _ =>
        refine ⟨fun w' hw' p hp => ?_, ?_⟩
        · simp only [bag', List.mem_map, List.mem_attach, _root_.true_and, Subtype.exists] at hw'
          rcases hw' with ⟨w, hw, rfl⟩; exact h0.1 w hw p hp
        · rw [hpark_frac_eq A.id idx]; exact h0.2
      | _ => exact h0

omit [LLBCBaseGS GF] in
private theorem evac_bigSepL_mono_mem {α : Type _} {xs : List α} {Φ Ψ : α → IProp GF}
    (h : ∀ x ∈ xs, Φ x ⊢@{IProp GF} Ψ x) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs, Ψ x) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hx, Hxs⟩
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
    isplitl [Hx]; · iapply (h x (.head _)); iexact Hx
    · iapply (ih (fun z hz => h z (.tail _ hz))); iexact Hxs

omit [LLBCBaseGS GF] in
theorem call_bigSepL_sublist_filter {α : Type _} {xs : List α} (p : α → Bool) (Φ : α → IProp GF) :
    ([∗list] x ∈ xs, Φ x) ⊢@{IProp GF} ([∗list] x ∈ xs.filter p, Φ x) := by
  induction xs with
  | nil => exact .rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    iintro H; icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hx, Hxs⟩
    cases hp : p x with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]; iapply ih; iexact Hxs
    | true => simp only [↓reduceIte]; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitl [Hx]; { iexact Hx }; { iapply ih; iexact Hxs }

/-- Prune dead/shadowed entries from `DynStaticShrLoanReserve` so every surviving `x ∈ entries`
    satisfies `Ω.getStaticLoan? x.1.1 = some x.1.2` (`x.1.1 ∈ Ω.allLoans`). -/
theorem call_dynStatRes_prune (sc : CharonStateCtx T GF Eff pc krate fd)
    {sglobSig : StaticGlobalSig Eff krate fd sc.ctx}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {γt : LLBCThreadId}
    {vals : SymValEnv sc.ctx} {Ω : SymState}
    (res : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sglobSig S L γt vals Ω) :
    ∃ res' : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sglobSig S L γt vals Ω,
      (res.inv ⊢@{IProp GF} res'.inv) ∧
      (∀ x ∈ res'.entries, Ω.getStaticLoan? x.1.1 = some x.1.2) := by
  let keep : (Σ p : LLBC.Loan × SymTy, DynStaticShrLoanReserveEntry T GF sc.env sc.ctx sc.bridge S L γt vals p.1 p.2) → Bool :=
    fun x => match Ω.getStaticLoan? x.1.1 with | some ty => x.1.2 == ty | none => false
  let entries' := res.entries.filter keep
  have hkeep : ∀ x ∈ entries', Ω.getStaticLoan? x.1.1 = some x.1.2 := fun x hx => by
    have hk := (List.mem_filter.mp hx).2
    dsimp only [keep] at hk
    cases hg : Ω.getStaticLoan? x.1.1 with
    | none => simp [hg] at hk
    | some ty => simp only [hg, beq_iff_eq] at hk; simp [hk]
  let res' : DynStaticShrLoanReserve T GF sc.env sc.ctx sc.bridge sglobSig S L γt vals Ω :=
    { entries := entries'
      nodupLoans := res.nodupLoans.sublist (List.filter_sublist.map _)
      covers := fun ℓ symTy hst hng => by
        obtain ⟨x, hx, hxp⟩ := res.covers ℓ symTy hst hng
        refine ⟨x, List.mem_filter.mpr ⟨hx, ?_⟩, hxp⟩
        dsimp only [keep]; rw [hxp, hst]; simp }
  exact ⟨res', call_bigSepL_sublist_filter keep _, hkeep⟩

mutual
  private theorem call_anonValMutPayloads_congr_vals {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
      (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      {Ω : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx} (placePin : BackSlotKey → List MrPlace)
      (hL : ∀ ℓ ∈ Ω.allLoans, L₁ ℓ = L₂ ℓ)
      (hio : env_exec₂.innerOrigin = env_exec₁.innerOrigin)
      (hvals : ∀ σ ∈ Ω.allSyms, ∀ τ, env_exec₂.vals σ τ = env_exec₁.vals σ τ)
      (hstat : ∀ ℓ ty, env_exec₂.vals.stat ℓ ty = env_exec₁.vals.stat ℓ ty) :
      ∀ (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        (∀ ℓ, v.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) →
        (∀ σ, v.containsSym σ = true → σ ∈ Ω.allSyms) →
        AnonValMutPayloads env ctx bridge L₁ γt slotRes U opaqueAdts sglobSig Ω env_exec₁ placePin v τ v_llbc ⊢@{IProp GF}
          AnonValMutPayloads env ctx bridge L₂ γt slotRes U opaqueAdts sglobSig Ω env_exec₂ placePin v τ v_llbc
    | v, .pattern τ_in _, v_llbc, hvl, hvs => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      exact call_anonValMutPayloads_congr_vals env ctx bridge γt slotRes U opaqueAdts sglobSig placePin hL hio hvals hstat v τ_in v_llbc hvl hvs
    | v, .box τ_in, v_llbc, hvl, hvs => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases v with
      | box w =>
        exact call_anonValMutPayloads_congr_vals env ctx bridge γt slotRes U opaqueAdts sglobSig placePin hL hio hvals hstat w τ_in _
          (fun ℓ h => hvl ℓ (by simpa [SymVal.containsLoan] using h))
          (fun σ h => hvs σ (by simpa [SymVal.containsSym] using h))
      | _ => exact .rfl
    | v, .ref _ τ_in kd, v_llbc, hvl, hvs => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases kd with
      | Shared => exact .rfl
      | Mut =>
        cases v with
        | borrowMut ℓ w =>
          dsimp only
          have hL_eq : L₁ ℓ = L₂ ℓ := hL ℓ (hvl ℓ (by simp [SymVal.containsLoan]))
          have hpin_eq : NestedInnerAddrPins (GF := GF) krate L₂ env_exec₂.innerOrigin placePin ℓ (fun _ => 0) w τ_in =
              NestedInnerAddrPins (GF := GF) krate L₁ env_exec₁.innerOrigin placePin ℓ (fun _ => 0) w τ_in :=
            congrArg Prod.fst (call_nestedInnerAddrPinsStep_congr krate ℓ
              (fun r => by rw [hio]) w τ_in (fun _ => 0)
              (fun ℓ' h => hL ℓ' (hvl ℓ' (by simp [SymVal.containsLoan, h]))))
          have hev : ∀ {a_in : ctx.carrier τ_in},
              EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec₁.vals w τ_in a_in →
              EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec₂.vals w τ_in a_in := fun h =>
            call_evalSymVal_congr_vals_all (fun ℓ' ty => (hstat ℓ' ty).symm)
              (fun σ hs τ' => (hvals σ (hvs σ (by simp [SymVal.containsSym, hs])) τ').symm)
              (fun (t : SymReadTarget) _ (sn : SymVal) (σ : SymId) ht hr hs τ' =>
                (hvals σ (call_symReadTarget_mem_allSyms ht hr hs) τ').symm) h
          cases huns : isUnsizedTarget env τ_in with
          | true =>
            simp only [↓reduceIte]; rw [hpin_eq]
            iintro ⟨%a_in, %⟨h1, h2⟩, Hp⟩; iexists a_in
            isplitr; · ipureintro; exact ⟨hev h1, h2⟩
            iexact Hp
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            cases hres : env.resolve? τ_in with
            | some _ =>
              rw [hpin_eq, hL_eq]
              iintro ⟨%a_in, %p_loc, %⟨h1, h2⟩, #Haddr, Hpl, Hp⟩
              iexists a_in, p_loc
              isplitr; · ipureintro; exact ⟨hev h1, h2⟩
              isplitr; · iexact Haddr
              iframe Hpl Hp
            | none =>
              rw [hpin_eq]
              iintro ⟨%a_in, %⟨h1, h2⟩, Hw, Hp⟩
              iexists a_in
              isplitr; · ipureintro; exact ⟨hev h1, h2⟩
              isplitr [Hp]
              · iintro %L' %Γ' %ΓB' %S' %valsB' %Fw %⟨hL', hsym', hsymB'⟩ Hfr
                have hL_fwd : ∀ ℓ₀, w.containsLoan ℓ₀ = true → L' ℓ₀ = L₁ ℓ₀ := fun ℓ₀ hc =>
                  (hL' ℓ₀ hc).trans (hL ℓ₀ (hvl ℓ₀ (by simp [SymVal.containsLoan, hc]))).symm
                have hsym_fwd : ∀ s τ₀, symValContainsSymTy s τ₀ w →
                    OssSymBindingCoherent env ctx bridge Γ' env_exec₁.vals s τ₀ := fun s τ₀ hs => by
                  have hms : s ∈ Ω.allSyms :=
                    hvs s (by simpa [SymVal.containsSym] using call_symValContainsSymTy_containsSym hs)
                  rcases hsym' s τ₀ hs with
                    ⟨H, hres, a_hi, a_l1, hb, hv, hrel⟩ |
                    ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb, hv1, hv2, hl, hc', hrel⟩
                  · exact Or.inl ⟨H, hres, a_hi, a_l1, hb, (hvals s hms τ₀).symm.trans hv, hrel⟩
                  · exact Or.inr ⟨el, len, H, hres, a_hi, a_sl, a_arr, rfl, hb,
                      (hvals s hms (.slice el)).symm.trans hv1,
                      (hvals s hms (.array el len)).symm.trans hv2, hl, hc', hrel⟩
                have hsymB_fwd : ∀ σ₀ τ_b e₀, symValContainsSymBTy σ₀ τ_b w → ΓB'.get? σ₀ = some e₀ →
                    e₀.origTy = τ_b ∧
                    (∀ s τ₀, symValContainsSymTy s τ₀ e₀.valSym →
                      OssSymBindingCoherent env ctx bridge Γ' valsB' s τ₀) ∧
                    ∃ (a_b : ctx.carrier τ_b) (extShr : Std.ExtTreeMap LLBC.Loan SymTy compare),
                      env_exec₁.vals σ₀ τ_b = some a_b ∧
                      EvalSymVal krate opaqueAdts ctx sglobSig
                        (SymState.empty.withGhostStaticLoans extShr) valsB' e₀.valSym τ_b a_b := by
                  intro σ₀ τ_b e₀ hb hg
                  obtain ⟨ho, hpl, a_b, extShr, hev_b, heval_b⟩ := hsymB'.1 σ₀ τ_b e₀ hb hg
                  refine ⟨ho, hpl, a_b, extShr, ?_, heval_b⟩
                  have hms : σ₀ ∈ Ω.allSyms :=
                    hvs σ₀ (by simpa [SymVal.containsSym] using call_symValContainsSymBTy_containsSym hb)
                  exact (hvals σ₀ hms τ_b).symm.trans hev_b
                icases Hw $$ %L' %Γ' %ΓB' %S' %valsB' %Fw %⟨hL_fwd, hsym_fwd, ⟨hsymB_fwd, hsymB'.2⟩⟩ Hfr with ⟨Hpay, Hshr⟩
                isplitl [Hpay]
                · unfold LoanMutSlotPayload; dsimp only
                  split; { simp only [hL_eq]; iexact Hpay }; { rw [hL_eq]; iexact Hpay }
                · iexact Hshr
              · iexact Hp
        | _ => exact .rfl
    | v, .tuple τs, v_llbc, hvl, hvs => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases v with
      | tuple vs =>
        exact call_anonValMutPayloadsList_congr_vals env ctx bridge γt slotRes U opaqueAdts sglobSig placePin hL hio hvals hstat vs τs _
          (fun w hw ℓ h => hvl ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
          (fun w hw σ h => hvs σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | _ => exact .rfl
    | v, .adt id rs ts cs trs, v_llbc, hvl, hvs => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases v with
      | tuple vs =>
        dsimp only; cases structFieldSymTys? krate id rs ts cs trs with
        | none => exact .rfl
        | some fTys =>
          exact call_anonValMutPayloadsList_congr_vals env ctx bridge γt slotRes U opaqueAdts sglobSig placePin hL hio hvals hstat vs fTys _
            (fun w hw ℓ h => hvl ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
            (fun w hw σ h => hvs σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | variant tyId vid disc vs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate id vid disc rs ts cs trs with
          | none => exact .rfl
          | some vTys =>
            exact call_anonValMutPayloadsList_congr_vals env ctx bridge γt slotRes U opaqueAdts sglobSig placePin hL hio hvals hstat vs vTys _
              (fun w hw ℓ h => hvl ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
              (fun w hw σ h => hvs σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
        · exact .rfl
      | _ => exact .rfl
    | v, .array elemTy _, v_llbc, hvl, hvs | v, .slice elemTy, v_llbc, hvl, hvs => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
      cases v with
      | array _ es | slice _ es =>
        exact call_anonValMutPayloadsList_congr_vals env ctx bridge γt slotRes U opaqueAdts sglobSig placePin hL hio hvals hstat es (es.map fun _ => elemTy) _
          (fun w hw ℓ h => hvl ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
          (fun w hw σ h => hvs σ (by simp only [SymVal.containsSym, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨w, hw, h⟩))
      | _ => exact .rfl
    | _, .scalar _, _, _, _ | _, .rawPtr _ _, _, _, _ | _, .fnPtr _ _, _, _, _
    | _, .fnDef _ _, _, _, _ | _, .typeVar _, _, _, _ | _, .traitType _ _, _, _, _
    | _, .never, _, _, _ => by
      rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]
  termination_by v τ _ => (sizeOf v, sizeOf τ)
  decreasing_by
    all_goals simp_wf
    all_goals try simp_all only
    all_goals try rw [SymVal.box.sizeOf_spec]
    all_goals try rw [SymVal.tuple.sizeOf_spec]
    all_goals try rw [SymVal.variant.sizeOf_spec]
    all_goals try rw [SymVal.array.sizeOf_spec]
    all_goals try rw [SymVal.slice.sizeOf_spec]
    all_goals first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; omega)

  private theorem call_anonValMutPayloadsList_congr_vals {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
      (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
      {Ω : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx} (placePin : BackSlotKey → List MrPlace)
      (hL : ∀ ℓ ∈ Ω.allLoans, L₁ ℓ = L₂ ℓ)
      (hio : env_exec₂.innerOrigin = env_exec₁.innerOrigin)
      (hvals : ∀ σ ∈ Ω.allSyms, ∀ τ, env_exec₂.vals σ τ = env_exec₁.vals σ τ)
      (hstat : ∀ ℓ ty, env_exec₂.vals.stat ℓ ty = env_exec₁.vals.stat ℓ ty) :
      ∀ (vs : List SymVal) (τs : List SymTy) (vs_l : List LLBCVal),
        (∀ w ∈ vs, ∀ ℓ, w.containsLoan ℓ = true → ℓ ∈ Ω.allLoans) →
        (∀ w ∈ vs, ∀ σ, w.containsSym σ = true → σ ∈ Ω.allSyms) →
        AnonValMutPayloadsList env ctx bridge L₁ γt slotRes U opaqueAdts sglobSig Ω env_exec₁ placePin vs τs vs_l ⊢@{IProp GF}
          AnonValMutPayloadsList env ctx bridge L₂ γt slotRes U opaqueAdts sglobSig Ω env_exec₂ placePin vs τs vs_l
    | v :: vs, τ :: τs, vs_l, hvl, hvs => by
      rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
      exact BI.sep_mono
        (call_anonValMutPayloads_congr_vals env ctx bridge γt slotRes U opaqueAdts sglobSig placePin hL hio hvals hstat v τ _
          (hvl v (.head _)) (hvs v (.head _)))
        (call_anonValMutPayloadsList_congr_vals env ctx bridge γt slotRes U opaqueAdts sglobSig placePin hL hio hvals hstat vs τs _
          (fun w hw => hvl w (.tail _ hw)) (fun w hw => hvs w (.tail _ hw)))
    | [], _, _, _, _ | _ :: _, [], _, _, _ => by
      rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
  termination_by vs _ _ => (sizeOf vs, 0)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

theorem call_anonMutPayloads_congr_vals {krate : Crate} {fd : FunDecl}
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId) (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    {Ω : SymState} {env_exec₁ env_exec₂ : SymExecEnv ctx}
    (anonApp? : LLBC.Unnamed → Option TyApp) (llbcAnon : LLBC.Unnamed → LLBCVal)
    (hL : ∀ ℓ ∈ Ω.allLoans, L₁ ℓ = L₂ ℓ)
    (hio : env_exec₂.innerOrigin = env_exec₁.innerOrigin)
    (hvals : ∀ σ ∈ Ω.allSyms, ∀ τ, env_exec₂.vals σ τ = env_exec₁.vals σ τ)
    (hstat : ∀ ℓ ty, env_exec₂.vals.stat ℓ ty = env_exec₁.vals.stat ℓ ty) :
    AnonMutPayloads env ctx bridge L₁ γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec₁ anonApp? llbcAnon ⊢@{IProp GF}
      AnonMutPayloads env ctx bridge L₂ γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec₂ anonApp? llbcAnon := by
  unfold AnonMutPayloads
  apply BigSepL.bigSepL_mono; intro _ ⟨u, v⟩ hm
  have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr (List.mem_of_getElem? hm)
  unfold AnonMutSlot; cases anonTy? u <;> cases anonApp? u <;> try exact .rfl
  exact call_anonValMutPayloads_congr_vals env ctx bridge γt slotRes U opaqueAdts sglobSig placePin hL hio hvals hstat v _ (llbcAnon u)
    (fun ℓ hl => (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, hl⟩)))
    (fun σ hs => (mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u, v, hu, hs⟩)))

/-- Coercion package proving Phase-2 `CharonStateCoreBody` preservation across fresh Stage-6 extensions
    `(L', Γ', vals_symB', S', loanTy?', env')` agreeing with `(wc, env)` on existing `Ω`/`sglob`/`dropRoot?`/`usedPhys` keys. -/
theorem call_transport_charonStateCoreBody
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env env' : SymExecEnv sc.ctx)
    (wc : CharonStateWitCore sc γt Ω env)
    (usedPhys : List LLBC.Loan)
    (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
    (vals_symB' : SymValEnv sc.ctx) (S' : ShrLoanPin T GF Eff pc)
    (loanTy?' : LLBC.Loan → Option _root_.MiniRust.Ty)
    (hcoh' : SymEnvCoherence sc.opaqueAdts sc.env sc.ctx sc.bridge sc.sglob sc.sglobSig
      Ω Γ' wc.Γ_symB S' L' env' vals_symB' wc.extShrLoans)
    (hsbLeaf' : SymBLeafCoherent sc.env sc.ctx sc.bridge Ω Γ' wc.Γ_symB vals_symB' env')
    (hio : env'.innerOrigin = env.innerOrigin) (huo : env'.usedOrigins = env.usedOrigins)
    (hbacks : env'.backs = env.backs)
    (hL_old : ∀ ℓ ∈ Ω.allLoans, L' ℓ = wc.L ℓ)
    (hL_sg : ∀ eg ∈ sc.sglob.entries, L' eg.staticLoan = wc.L eg.staticLoan)
    (hL_root : ∀ cfg, sc.dropRoot? = some cfg → L' cfg.ptrLoan = wc.L cfg.ptrLoan)
    (hΓ_old : ∀ σ ∈ Ω.allSyms, Γ'.get? σ = wc.Γ.get? σ)
    (hvals_old : ∀ σ ∈ Ω.allSyms, ∀ τ, env'.vals σ τ = env.vals σ τ)
    (hvals_stat : ∀ ℓ ty, env'.vals.stat ℓ ty = env.vals.stat ℓ ty)
    (hS_used : ∀ ℓp ∈ usedPhys, S'.get? ℓp = wc.S.get? ℓp)
    (hS_sg : ∀ eg ∈ sc.sglob.entries, S'.get? eg.staticLoan = wc.S.get? eg.staticLoan)
    (hL_used : ∀ ℓ ∈ Ω.allLoans, wc.L ℓ ∈ usedPhys)
    (hS_pin_old : ∀ ℓ ∈ Ω.allLoans, ∀ H a w u, S'.Pins (L' ℓ) H a w u → wc.S.Pins (wc.L ℓ) H a w u)
    (hbag_used : (∀ w ∈ wc.callShrBag.wands,
        (∀ p ∈ w.retLoans, L' p.1 = wc.L p.1 ∧ wc.L p.1 ∈ usedPhys) ∧
        (∀ p ∈ w.retCollected, L' p.1 = wc.L p.1 ∧ wc.L p.1 ∈ usedPhys) ∧
        (∀ p ∈ w.parkedIn, L' p.ℓ_in = wc.L p.ℓ_in ∧ wc.L p.ℓ_in ∈ usedPhys)) ∧
      (∀ r ∈ wc.callShrBag.relays, L' r.ℓ_root = wc.L r.ℓ_root ∧ r.ℓ_phys ∈ usedPhys))
    (hsr_coh : SlotResEraseCoherent sc.ctx wc.slotRes L' wc.U (· ∈ Ω.allLoans))
    (hsb_ext : ∀ P : SymId → Prop, (∀ s, P s → s ∈ Ω.allSyms ∨ s ∈ wc.complSyms) →
      ∀ σ entry, P σ → wc.Γ_symB.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → wc.L ℓ = L' ℓ) ∧
      (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) → wc.Γ.get? σ' = Γ'.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
          entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
        wc.S.get? (wc.L ℓ) = S'.get? (L' ℓ)))
    (hled_S : ∀ sn ∈ wc.ledSnaps, ∀ ℓ,
      (sn.containsLoanShr ℓ = true ∨ sn.containsBorrowShrRes ℓ = true) →
      L' ℓ = wc.L ℓ ∧ S'.get? (L' ℓ) = wc.S.get? (wc.L ℓ))
    (hdyn_old : ∀ p e, ⟨p, e⟩ ∈ wc.dynStatRes.entries → p.1 ∈ Ω.allLoans)
    (hret_S : ∀ r ∈ wc.extShrRetired, S'.get? r.2.1 = wc.S.get? r.2.1) :
    CharonStateCoreBody (sc := sc) γt γf fr Ω env wc -∗
    LoanPlaceBounds T loanTy?' -∗
    ∃ wc' : CharonStateWitCore sc γt Ω env',
      ⌜wc'.L = L' ∧ wc'.Γ = Γ' ∧ wc'.Γ_symB = wc.Γ_symB ∧ wc'.vals_symB = vals_symB' ∧ wc'.S = S' ∧
       wc'.anonTy? = wc.anonTy? ∧ wc'.anonApp? = wc.anonApp? ∧
       wc'.F_loc = wc.F_loc ∧ wc'.F_anon = wc.F_anon ∧ wc'.F_abs = wc.F_abs ∧
       wc'.F_abs_free = wc.F_abs_free ∧ wc'.Γ_symB_free = wc.Γ_symB_free ∧
       wc'.complSyms = wc.complSyms ∧ wc'.llbcLoc = wc.llbcLoc ∧ wc'.llbcAnon = wc.llbcAnon ∧
       wc'.U = wc.U ∧ wc'.slotRes = wc.slotRes ∧ wc'.ectx = wc.ectx ∧
       wc'.edges = wc.edges ∧ wc'.shrReqs = wc.shrReqs ∧
       wc'.loanTy? = loanTy?' ∧ wc'.ledSnaps = wc.ledSnaps ∧
       wc'.extShrRetired = wc.extShrRetired ∧ wc'.localShrSide = wc.localShrSide ∧
       wc'.absShrSide = wc.absShrSide ∧ wc'.placePin = wc.placePin ∧ wc'.extShrLoans = wc.extShrLoans ∧
       (wc'.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn)) =
         wc.callShrBag.wands.map (fun w => (w.ownerAid, w.retLoans, w.retCollected, w.parkedIn))) ∧
       wc'.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) =
         wc.callShrBag.relays.map (fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot)) ∧
       (∀ ℓ, wc'.callShrBag.cancelledFracSym ℓ = wc.callShrBag.cancelledFracSym ℓ) ∧
       wc'.callShrBag.addrPins = wc.callShrBag.addrPins ∧
       (∀ x ∈ wc'.dynStatRes.entries, x.1.1 ∈ Ω.allLoans)⌝ ∗
      CharonStateCoreBody (sc := sc) γt γf fr Ω env' wc' := by
  unfold CharonStateCoreBody
  let _ := hS_pin_old; let _ := hret_S
  iintro ⟨_, %hinj, %⟨hwire, hpin_all, huns, _, hsymBf, hfAbsf⟩, #Hsglob, Hloc, Han, Hpoly, HanM, #Hbdp, Hdag, HshrDag, Hbag, Hstat, Hdyn, Hcomp, _, Hret⟩ #Hlb'
  have hS_old : ∀ ℓ ∈ Ω.allLoans, S'.get? (wc.L ℓ) = wc.S.get? (wc.L ℓ) := fun ℓ hℓ =>
    hS_used (wc.L ℓ) (hL_used ℓ hℓ)
  have hinj' : ExtRootLoanMapInj sc.ext Ω sc.sglob L' :=
    call_extRootLoanMapInj_fresh hinj hL_old
  have hpin_all' : AllShrRefLoansPinned Ω wc.Γ_symB S' L' wc.ledSnaps wc.complSyms := by
    refine ⟨fun x v hx ℓ h => ?_, fun u v hu ℓ h => ?_, fun A hA e he ℓ h => ?_, fun σ e hc hg => ?_, fun sn hsn ℓ h => ?_⟩
    · have hl : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, hx,
        h.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes⟩)
      rw [hL_old ℓ hl, hS_old ℓ hl]; exact hpin_all.1 x v hx ℓ h
    · have hl : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu,
        h.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes⟩))
      rw [hL_old ℓ hl, hS_old ℓ hl]; exact hpin_all.2.1 u v hu ℓ h
    · have hl : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA,
        List.any_eq_true.mpr ⟨e, he, h.elim call_containsLoan_of_containsLoanShr call_containsLoan_of_containsBorrowShrRes⟩⟩)))
      rw [hL_old ℓ hl, hS_old ℓ hl]; exact hpin_all.2.2.1 A hA e he ℓ h
    · have hh := hpin_all.2.2.2.1 σ e hc hg
      have hm : σ ∈ Ω.allSyms ∨ σ ∈ wc.complSyms := hc.imp os_symStateContainsSymB_mem_allSyms id
      have hxs := hsb_ext (fun s => s ∈ Ω.allSyms ∨ s ∈ wc.complSyms) (fun _ h => h) σ e hm hg
      refine ⟨fun ℓ hb => ?_, fun ℓ hlr => ?_⟩
      · rw [← hxs.2.2 ℓ (Or.inr (Or.inl hb))]; exact hh.1 ℓ hb
      · rw [← hxs.2.2 ℓ (Or.inr (Or.inr hlr))]
        exact hh.2 ℓ hlr
    · rw [(hled_S sn hsn ℓ h).2]; exact hpin_all.2.2.2.2 sn hsn ℓ h
  have huns' : UnsizeReadyInv sc.ctx wc.slotRes L' wc.U Ω := by
    have hact_mem : ∀ ℓ ty, hasLoanMutAt Ω ℓ ty → ℓ ∈ Ω.allLoans := fun ℓ ty hm => by
      rw [mem_allLoans_iff_containsLoan]
      rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
      · exact Or.inl ⟨x, v, hx, by clear hx; induction hv with
          | loanMut => simp [SymVal.containsLoan]
          | borrowMut _ ih | loanShr _ ih | box _ ih => simp [SymVal.containsLoan, ih]
          | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
            simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
            exact ⟨_, hf, ih⟩⟩
      · exact Or.inr (Or.inl ⟨u, v, hu, by clear hu; induction hv with
          | loanMut => simp [SymVal.containsLoan]
          | borrowMut _ ih | loanShr _ ih | box _ ih => simp [SymVal.containsLoan, ih]
          | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
            simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
            exact ⟨_, hf, ih⟩⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, by
          rcases hsub with rfl | ⟨ℓ', v, rfl, hv⟩ | ⟨ℓ', v, rfl, hv⟩
          · simp [AbsProjEntry.containsLoan]
          · simp only [AbsProjEntry.containsLoan, Bool.or_eq_true]; right
            clear he; induction hv with
            | loanMut => simp [SymVal.containsLoan]
            | borrowMut _ ih | loanShr _ ih | box _ ih => simp [SymVal.containsLoan, ih]
            | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
              simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hf, ih⟩
          · simp only [AbsProjEntry.containsLoan, Bool.or_eq_true]; right
            clear he; induction hv with
            | loanMut => simp [SymVal.containsLoan]
            | borrowMut _ ih | loanShr _ ih | box _ ih => simp [SymVal.containsLoan, ih]
            | tuple hf _ ih | variant hf _ ih | array hf _ ih | slice hf _ ih =>
              simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨_, hf, ih⟩⟩⟩))
    refine ⟨fun ℓ e1 e2 len hact hU heq her a1 a2 hlen hcast => huns.1 ℓ e1 e2 len
        ⟨hact.1, let ⟨ℓ_arr, e_arr, len_arr, hmut, hleq⟩ := hact.2;
          ⟨ℓ_arr, e_arr, len_arr, hmut, by rw [← hL_old ℓ hact.1, ← hL_old ℓ_arr (hact_mem _ _ hmut), hleq]⟩⟩
        (by rwa [← hL_old ℓ hact.1]) heq her a1 a2 hlen hcast,
      fun ℓ_arr e_arr len_arr hm hU A hA => ?_, fun ℓ e_arr len_arr n hm hU => huns.2.2.1 ℓ e_arr len_arr n hm (by rwa [← hL_old ℓ (hact_mem _ _ hm)]),
      fun ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ hm1 hm2 hLeq => huns.2.2.2 ℓ₁ ℓ₂ e₁ e₂ len₁ len₂ hm1 hm2 (by rwa [← hL_old ℓ₁ (hact_mem _ _ hm1), ← hL_old ℓ₂ (hact_mem _ _ hm2)])⟩
    have hl_arr := hact_mem _ _ hm
    obtain ⟨h1, h2⟩ := huns.2.1 ℓ_arr e_arr len_arr hm (by rwa [← hL_old ℓ_arr hl_arr]) A hA
    refine ⟨fun ℓ' ty e_sl he hsl => by
      have hl' : ℓ' ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.loanMut ℓ' ty, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
      rw [hL_old ℓ' hl', hL_old ℓ_arr hl_arr]; exact h1 ℓ' ty e_sl he hsl,
      fun ℓ' v τ e_sl he hpt hsl => by
      have hl' : ℓ' ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ').mpr (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨.borrowMut ℓ' v, he, by simp [AbsProjEntry.containsLoan]⟩⟩)))
      rw [hL_old ℓ' hl', hL_old ℓ_arr hl_arr]; exact h2 ℓ' v τ e_sl he hpt hsl⟩
  obtain ⟨bag', HbagTrans, hbag'_ret, hbag'_park, hbag'_sub, hbag_w, hbag_r, hbag_c, hbag_addr, hsymBf', hfAbsf'⟩ :=
    call_callShrWandsBag_ext wc.callShrBag usedPhys hsymBf.1
      ⟨fun w hw => ⟨fun p hp => (hbag_used.1 w hw).1 p hp |>.1,
        fun p hp => (hbag_used.1 w hw).2.1 p hp |>.1,
        fun p hp => (hbag_used.1 w hw).2.2 p hp |>.1⟩,
       fun r hr => (hbag_used.2 r hr).1⟩
      ⟨fun w hw => ⟨fun p hp => (hbag_used.1 w hw).1 p hp |>.2,
        fun p hp => (hbag_used.1 w hw).2.1 p hp |>.2,
        fun p hp => (hbag_used.1 w hw).2.2 p hp |>.2⟩,
       fun r hr => (hbag_used.2 r hr).2⟩
      hS_used
      wc.callShrBagRetPinned wc.callShrBagParkedPinned
  let statRes' : StaticShrLoanReserve T GF Eff pc sc.sglob S' L' γt (Ω.crateStaticView sc.sglobSig) :=
    { entries := wc.statRes.entries.map fun x =>
        ⟨x.1, match x.2 with
          | .unmaterialized eg hm hl hs hu =>
            .unmaterialized eg hm hl hs (by rw [← hl, hS_sg eg hm, hl, hu])
          | .pinned eg hm hl hs w u q hp =>
            .pinned eg hm hl hs w u q (by unfold ShrLoanPin.Pins at hp ⊢; rw [← hl, hS_sg eg hm, hl, hp])⟩
      nodupLoans := by
        have hcomp : ∀ f : (Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sc.sglob wc.S γt p.1 p.2) →
              (Σ p : LLBC.Loan × SymTy, StaticShrLoanReserveEntry T GF Eff pc sc.sglob S' γt p.1 p.2),
            (∀ x, (f x).1 = x.1) →
            ((wc.statRes.entries.map f).map (fun x => x.1.1)) = wc.statRes.entries.map (fun x => x.1.1) := by
          intro f hf; rw [List.map_map]; congr 1; funext x; exact congrArg Prod.fst (hf x)
        rw [hcomp _ fun _ => rfl]; exact wc.statRes.nodupLoans
      staticL := fun x hx => by
        rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩
        rcases y with ⟨p, e⟩; cases e with
        | unmaterialized eg hm hl hs hu =>
          dsimp only at hl ⊢; rw [← hl, hL_sg eg hm, hl]; exact wc.statRes.staticL ⟨p, _⟩ hy
        | pinned eg hm hl hs w u q hp =>
          dsimp only at hl ⊢; rw [← hl, hL_sg eg hm, hl]; exact wc.statRes.staticL ⟨p, _⟩ hy
      inView := fun x hx => by
        rw [List.mem_map] at hx; rcases hx with ⟨y, hy, rfl⟩; exact wc.statRes.inView y hy
      covers := fun ℓ τ hs => by
        obtain ⟨y, hy, hy1⟩ := wc.statRes.covers ℓ τ hs
        exact ⟨_, List.mem_map_of_mem hy, hy1⟩ }
  have hstat_inv : wc.statRes.inv ⊢@{IProp GF} statRes'.inv := by
    unfold StaticShrLoanReserve.inv; rw [BigSepL.bigSepL_map]
    apply BigSepL.bigSepL_mono; intro _ x _
    rcases x with ⟨p, e⟩; cases e <;> exact .rfl
  obtain ⟨dynStatRes0', hDynTrans0⟩ := wc.dynStatRes.transport_congr
    (fun _ _ h _ => h) (fun p e hm => hL_old p.1 (hdyn_old p e hm))
    (fun p e hm => by
      have hp := e.hpin; have hl := hdyn_old p e hm
      unfold ShrLoanPin.Pins at hp ⊢; rw [hL_old p.1 hl, hS_old p.1 hl]; exact hp)
    (fun p e _ => (hvals_stat p.1 p.2).trans e.hstat)
    (fun ℓ τ₁ τ₂ h1 h2 => wc.dynStatRes.statUniq ℓ τ₁ τ₂ ((hvals_stat ℓ τ₁).symm ▸ h1) ((hvals_stat ℓ τ₂).symm ▸ h2))
  obtain ⟨dynStatRes', hDynPrune, hdyn_stat'⟩ := call_dynStatRes_prune sc dynStatRes0'
  have hDynTrans : wc.dynStatRes.inv ⊢@{IProp GF} dynStatRes'.inv := hDynTrans0.trans hDynPrune
  have hdyn_entries' : ∀ x ∈ dynStatRes'.entries, x.1.1 ∈ Ω.allLoans := fun x hx =>
    (mem_allLoans_iff_containsLoan Ω x.1.1).mpr (Or.inr (Or.inr (Or.inl (by simp [hdyn_stat' x hx]))))
  have hloc_cl : ∀ x s, Ω.getLocal? x = some s → ∀ ℓ, s.containsLoan ℓ = true → wc.L ℓ = L' ℓ := by
    intro x s hx ℓ hc; cases s with
    | dead _ => simp [LocalSlot.containsLoan] at hc
    | live v => exact (hL_old ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, hx, hc⟩))).symm
  have hloc_sy : ∀ x s, Ω.getLocal? x = some s → ∀ σ, s.containsSym σ = true → wc.Γ.get? σ = Γ'.get? σ := by
    intro x s hx σ hc; cases s with
    | dead _ => simp [LocalSlot.containsSym] at hc
    | live v => exact (hΓ_old σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inl ⟨x, v, hx, hc⟩))).symm
  have han_cl : ∀ u v, Ω.getAnon? u = some v → ∀ ℓ, v.containsLoan ℓ = true → wc.L ℓ = L' ℓ := fun u v hu ℓ hc =>
    (hL_old ℓ ((mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu, hc⟩)))).symm
  have han_sy : ∀ u v, Ω.getAnon? u = some v → ∀ σ, v.containsSym σ = true → wc.Γ.get? σ = Γ'.get? σ := fun u v hu σ hc =>
    (hΓ_old σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inl ⟨u, v, hu, hc⟩)))).symm
  have hU_abs : ∀ A ∈ Ω.abs, ∀ ℓ τ,
      (.loanMut ℓ τ ∈ A.entries ∨ (∃ v, .borrowMut ℓ v ∈ A.entries ∧ v.absBorrowMutPointeeTy? = some τ)) →
      (∃ e_sl, ovsStripPatternsCore τ = .slice e_sl) → wc.U (wc.L ℓ) = wc.U (L' ℓ) := by
    intro A hA ℓ τ hmem _; rcases hmem with hlm | ⟨v, hbm, _⟩
    · have hl : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA,
        List.any_eq_true.mpr ⟨.loanMut ℓ τ, hlm, by simp [AbsProjEntry.containsLoan]⟩⟩)))
      rw [hL_old ℓ hl]
    · have hl : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA,
        List.any_eq_true.mpr ⟨.borrowMut ℓ v, hbm, by simp [AbsProjEntry.containsLoan]⟩⟩)))
      rw [hL_old ℓ hl]
  ihave Hdag1 := InterpAbsDag_congr_ctx wc.Γ Γ' wc.Γ_symB wc.Γ_symB wc.S S'
    (fun ℓ hℓ => (hL_old ℓ hℓ).symm) hsr_coh hU_abs $$ Hdag
  have hΓB_free_eq : ∀ σ, wc.Γ_symB_free.get? σ = wc.Γ_symB.get? σ := fun σ =>
    (hsymBf.2.2 σ).1 fun s hs => absurd hs (by rw [hsymBf.1]; simp)
  let wc' : CharonStateWitCore sc γt Ω env' :=
    { L := L', Γ := Γ', Γ_symB := wc.Γ_symB, vals_symB := vals_symB', S := S',
      anonTy? := wc.anonTy?, anonApp? := wc.anonApp?,
      F_loc := wc.F_loc, F_anon := wc.F_anon, F_abs := wc.F_abs, complSyms := wc.complSyms,
      llbcLoc := wc.llbcLoc, llbcAnon := wc.llbcAnon, slotRes := wc.slotRes, U := wc.U,
      ectx := wc.ectx, edges := wc.edges, shrReqs := wc.shrReqs,
      loanTy? := loanTy?', ledSnaps := wc.ledSnaps, callShrBag := bag',
      callShrBagRetPinned := hbag'_ret, callShrBagParkedPinned := hbag'_park,
      callShrSubpinsPinned := fun s hs => False.elim (hbag'_sub s hs),
      statRes := statRes', dynStatRes := dynStatRes', extShrRetired := wc.extShrRetired,
      localShrSide := wc.localShrSide, absShrSide := wc.absShrSide, placePin := wc.placePin,
      Γ_symB_free := wc.Γ_symB_free, F_abs_free := wc.F_abs_free,
      extShrLoans := wc.extShrLoans, extShrLoansSub := wc.extShrLoansSub }
  iexists wc'
  isplitr
  · ipureintro
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hbag_w, hbag_r, hbag_c, hbag_addr, hdyn_entries'⟩
  isplitr; · ipureintro; exact hcoh'
  isplitr; · ipureintro; exact hinj'
  isplitr; · ipureintro; exact ⟨hio ▸ hwire, hpin_all', huns', hsbLeaf',
    hsymBf' wc.Γ_symB wc.Γ_symB_free hsymBf, hfAbsf' Ω wc.F_abs wc.F_abs_free hfAbsf⟩
  isplitr; · iexact Hsglob
  isplitl [Hloc]
  · iapply (OwnLocalSlots_congr_ctx sc.env γt γf fr sc.localTy? sc.localPty? sc.argCount sc.dropRoot?
      wc.llbcLoc Ω (fun cfg hcfg => (hL_root cfg hcfg).symm) hloc_cl hloc_sy (fun _ _ _ _ _ => rfl)
      (fun x v hx σ e hs hg => hsb_ext (· ∈ Ω.allSyms) (fun _ h => Or.inl h) σ e
        (os_containsSymB_implies_mem_allSyms (Or.inl ⟨x, v, hx, hs⟩)) hg)
      (fun x v hx ℓ hlr => by
        have hl : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inl ⟨x, v, hx,
          hlr.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes⟩)
        rw [hL_old ℓ hl, hS_old ℓ hl])
      (fun _ _ _ _ => rfl)).1
    iexact Hloc
  isplitl [Han]
  · iapply (OwnAnonSlots_congr_ctx sc.env γt wc.llbcAnon Ω (fun _ _ => rfl) han_cl han_sy (fun _ _ _ _ _ => rfl)
      (fun u v hu σ e hs hg => hsb_ext (· ∈ Ω.allSyms) (fun _ h => Or.inl h) σ e
        (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inl ⟨u, v, hu, hs⟩))) hg)
      (fun u v hu ℓ hlr => by
        have hl : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inl ⟨u, v, hu,
          hlr.elim SymVal.containsLoan_of_containsLoanShr SymVal.containsLoan_of_containsBorrowShrRes⟩))
        rw [hL_old ℓ hl, hS_old ℓ hl])
      (fun _ _ _ _ => rfl)).1
    iexact Han
  isplitl [Hpoly]; · iexact Hpoly
  isplitl [HanM]
  · iapply (call_anonMutPayloads_congr_vals sc.env sc.ctx sc.bridge γt wc.slotRes wc.U sc.opaqueAdts sc.sglobSig
      wc.anonTy? wc.placePin wc.anonApp? wc.llbcAnon (fun ℓ hℓ => (hL_old ℓ hℓ).symm) hio
      hvals_old hvals_stat)
    iexact HanM
  isplitr; · iexact Hbdp
  isplitl [Hdag1]
  · irevert Hdag1; unfold InterpAbsDag; iintro ⟨%⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, Hl⟩
    isplitr
    · ipureintro; refine ⟨h1, h2, h3, h4, h5, h6, ?_, ?_, ?_, ?_⟩
      · intro aid haid; rw [hbacks]; exact h7 aid haid
      · intro ℓ hℓ; rw [hio, huo]; exact h8 ℓ hℓ
      · intro B hB o r τ hm; rw [huo]; exact h9 B hB o r τ hm
      · intro B hB k hk o r ho; rw [huo]; exact h10 B hB k hk o r ho
    · iapply (evac_bigSepL_mono_mem fun B _ => OwnAbsDagEntry_congr_back (env₁ := env) (env₂ := env') (by rw [hbacks])); iexact Hl
  isplitl [HshrDag]
  · iapply (InterpAbsShrDagEager_congr_ctx wc.Γ Γ' wc.Γ_symB_free wc.Γ_symB_free wc.S S'
      (fun ℓ hℓ => (hL_old ℓ hℓ).symm)
      (fun A hA e he σ hs => (hΓ_old σ ((mem_allSyms_iff_containsSym Ω σ).mpr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hs⟩⟩)))).symm)
      (fun _ _ _ _ _ _ => rfl)
      (fun A hA e he σ entry hs hg => hsb_ext (· ∈ Ω.allSyms) (fun _ h => Or.inl h) σ entry
        (os_containsSymB_implies_mem_allSyms (Or.inr (Or.inr ⟨A, hA, e, he, hs⟩))) (hΓB_free_eq σ ▸ hg))
      (fun A hA e he ℓ hlr => by
        have hl : ℓ ∈ Ω.allLoans := (mem_allLoans_iff_containsLoan Ω ℓ).mpr (Or.inr (Or.inr (Or.inr ⟨A, hA,
          List.any_eq_true.mpr ⟨e, he, hlr.elim call_containsLoan_of_containsLoanShr call_containsLoan_of_containsBorrowShrRes⟩⟩)))
        rw [hL_old ℓ hl, hS_old ℓ hl])).1
    iexact HshrDag
  isplitl [Hbag]; · iapply HbagTrans; iexact Hbag
  isplitl [Hstat]; · iapply hstat_inv; iexact Hstat
  isplitl [Hdyn]; · iapply hDynTrans; iexact Hdyn
  isplitl [Hcomp]
  · iapply (ComplSymsTokBag_congr_env sc.env.krate γt wc.complSyms (fun _ _ => rfl)
      (fun σ hσ entry hg ℓ hlr =>
        let hh := hsb_ext (· ∈ wc.complSyms) (fun _ h => Or.inr h) σ entry hσ hg
        ⟨hh.1 ℓ (hlr.imp SymVal.containsLoan_of_containsBorrowShrRes SymBInnerSnap.containsLoan_of_containsBorrowShrRes),
         hh.2.2 ℓ (hlr.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h))))⟩)).1
    iexact Hcomp
  isplitr; · iexact Hlb'
  · iapply (CharonExtRetInv_congr (relays₁ := wc.callShrBag.relays) (relays₂ := bag'.relays) (fun rel₁ hm₁ _ => by
      have hm : (rel₁.ℓ_root, rel₁.ℓ_phys, rel₁.pin, rel₁.q_ret, rel₁.q_tot) ∈
          bag'.relays.map fun r => (r.ℓ_root, r.ℓ_phys, r.pin, r.q_ret, r.q_tot) :=
        hbag_r ▸ List.mem_map_of_mem hm₁
      rcases List.mem_map.mp hm with ⟨rel₂, hm₂, heq⟩
      simp only [Prod.mk.injEq] at heq
      exact ⟨rel₂, hm₂, heq.2.1, heq.2.2.2.2, heq.2.2.1⟩))
    iexact Hret

/-! ### Stage 6 Pre-Pass: `call_evacuateFreshLoansCore` (`guardLoans` Evacuation at `Ω_args`) -/

def call_loansInInner : SymBInnerSnap → List LLBC.Loan
  | .none => []
  | .shr v_in _ sub _ _ _ => loansInVal v_in ++ call_loansInInner sub
  | .fields fs => fs.attach.flatMap fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      call_loansInInner f
termination_by s => sizeOf s

private theorem call_loansInInner_map_attach (fs : List SymBInnerSnap) :
    (fs.attach.flatMap fun x => match x with
      | ⟨f, hf⟩ =>
        have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
        call_loansInInner f) = fs.flatMap call_loansInInner := by
  induction fs with | nil => rfl | cons f fs ih => simp [List.attach_cons, List.flatMap_map, ih]

private theorem call_substLoan_map_attach (ℓ_g ℓ_old : LLBC.Loan) (fs : List SymBInnerSnap) :
    (fs.attach.map fun x => match x with
      | ⟨f, hf⟩ =>
        have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
        f.substLoan ℓ_g ℓ_old) = fs.map (SymBInnerSnap.substLoan ℓ_g ℓ_old) := by
  induction fs with | nil => rfl | cons f fs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (f.substLoan ℓ_g ℓ_old :: ·) ih

theorem call_mem_loansInInner_of_containsLoan {ℓ : LLBC.Loan} :
    ∀ {s : SymBInnerSnap}, s.containsLoan ℓ = true → ℓ ∈ call_loansInInner s := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => intro h; simp at h
  | shr v_in _ sub _ _ _ ih =>
    intro h; rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_true] at h
    rw [call_loansInInner.eq_def]
    exact h.elim (fun h1 => List.mem_append_left _ ((mem_loansInVal_iff ℓ v_in).mpr h1))
      (fun h2 => List.mem_append_right _ (ih h2))
  | fields fs ih =>
    intro h; rw [SymBInnerSnap.containsLoan.eq_def, List.any_eq_true] at h
    rcases h with ⟨⟨f, hf⟩, _, hcf⟩
    rw [call_loansInInner.eq_def]; dsimp only
    rw [call_loansInInner_map_attach, List.mem_flatMap]
    exact ⟨f, hf, ih f hf hcf⟩

theorem call_evac_inner_containsLoan_substLoan_ne {ℓ_g ℓ_old : LLBC.Loan} (hne : ℓ_g ≠ ℓ_old) :
    ∀ s : SymBInnerSnap, (s.substLoan ℓ_g ℓ_old).containsLoan ℓ_old = false := by
  intro s; induction s using SymBInnerSnap.ind with
  | none => rw [SymBInnerSnap.substLoan.eq_def, SymBInnerSnap.containsLoan.eq_def]
  | shr v_in _ sub _ _ _ ih =>
    rw [SymBInnerSnap.substLoan.eq_def, SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_false_iff]
    exact ⟨osis_substLoan_val_ne_of_ne hne v_in, ih⟩
  | fields fs ih =>
    rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
    rw [call_substLoan_map_attach, SymBInnerSnap.containsLoan.eq_def, List.any_eq_false]
    rintro ⟨_, hm⟩ _; rw [List.mem_map] at hm; rcases hm with ⟨f, hf, rfl⟩; simp [ih f hf]

theorem call_evac_map_attach_fn {α β : Type _} (f : α → β) (xs : List α) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg (f x :: ·) ih

private theorem call_evac_containsLoan_list_false {ℓ : LLBC.Loan} {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.containsLoan ℓ) = false) :
    ∀ f ∈ fs, f.containsLoan ℓ = false := by
  rw [List.any_eq_false] at h
  intro f hf; exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))

theorem call_evac_containsSymB_false_of_hasNoSymB :
    ∀ (v : SymVal), v.hasNoSymB = true → ∀ σ, v.containsSymB σ = false
  | .symB _ _, h, _ => by simp [SymVal.hasNoSymB] at h
  | .borrowMut _ inner, h, σ | .loanShr _ inner, h, σ | .box inner, h, σ => by
    simpa [SymVal.containsSymB] using call_evac_containsSymB_false_of_hasNoSymB inner (by simpa [SymVal.hasNoSymB] using h) σ
  | .tuple fs, h, σ | .variant _ _ _ fs, h, σ | .array _ fs, h, σ | .slice _ fs, h, σ => by
    rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
    simp only [SymVal.containsSymB, List.any_eq_false]; intro ⟨f, hf⟩ _
    have hno : f.hasNoSymB = true := by
      cases hb : f.hasNoSymB with | true => rfl | false => have := h ⟨f, hf⟩ (List.mem_attach _ _); simp [hb] at this
    rw [call_evac_containsSymB_false_of_hasNoSymB f hno σ]; decide
  | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _ | .boxDerefPtr _ _, _, _ | .bot _, _, _
  | .loanMut _ _, _, _ | .borrowShr _ _, _, _ | .borrowRes _ _, _, _ | .borrowFake _, _, _ | .sym _ _, _, _ | .ignored _, _, _ => by
    simp [SymVal.containsSymB]
termination_by v => sizeOf v

private theorem call_evac_valShrFracSum_ne (owns₁ owns₂ : LLBC.Loan → Bool)
    {L₀ L₀' : LLBC.Loan → LLBC.Loan} (ℓ_ghost ℓ_t : LLBC.Loan)
    (howns_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → owns₁ (L₀' ℓ) = owns₂ (L₀ ℓ))
    (hmatch_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → ((L₀' ℓ == ℓ_t) = (L₀ ℓ == ℓ_t))) :
    ∀ (F : BorShrFracMap) (v : SymVal), v.containsLoan ℓ_ghost = false →
      valShrFracSum owns₁ L₀' F ℓ_t v = valShrFracSum owns₂ L₀ F ℓ_t v := by
  intro F v hfr; induction v using SymVal.ind generalizing F with
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfr
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    rw [hmatch_ne ℓ hfr.symm]
  | loanShr ℓ snap ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    rw [howns_ne ℓ hfr.1.symm]; split; { rfl }; { exact ih F.atInner hfr.2 }
  | box _ ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    exact ih F.atInner (by simpa [SymVal.containsLoan] using hfr)
  | borrowMut _ _ ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    exact ih F.atInner (by simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr; exact hfr.2)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsLoan] at hfr; have hm := call_evac_containsLoan_list_false hfr
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F', g.containsLoan ℓ_ghost = false →
          valShrFracSum owns₁ L₀' F' ℓ_t g = valShrFracSum owns₂ L₀ F' ℓ_t g) →
        (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
        valShrFracSumList owns₁ L₀' F ℓ_t k gs = valShrFracSumList owns₂ L₀ F ℓ_t k gs from
      this 0 fs ih hm
    intro k gs hih hgs; induction gs generalizing k with
    | nil => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]
    | cons g gs ihg =>
      rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
      rw [hih g (.head _) (F.atIdx k) (hgs g (.head _)), ihg (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz))]
  | _ => rw [valShrFracSum.eq_def, valShrFracSum.eq_def]

private theorem call_evac_valShrFracSum_ren (owns₁ owns₂ : LLBC.Loan → Bool)
    {L₀ L₀' : LLBC.Loan → LLBC.Loan} (ℓ_ghost ℓ_new ℓ_t₁ : LLBC.Loan) (ℓ_t₂ : LLBC.Loan := ℓ_t₁)
    (howns_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → owns₁ (L₀' (if ℓ == ℓ_new then ℓ_ghost else ℓ)) = owns₂ (L₀ ℓ))
    (hmatch_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → ((L₀' (if ℓ == ℓ_new then ℓ_ghost else ℓ) == ℓ_t₁) = (L₀ ℓ == ℓ_t₂))) :
    ∀ (F : BorShrFracMap) (v : SymVal), v.containsLoan ℓ_ghost = false →
      valShrFracSum owns₁ L₀' (F.renameLoan ℓ_ghost ℓ_new) ℓ_t₁ (v.substLoan ℓ_ghost ℓ_new) =
        valShrFracSum owns₂ L₀ F ℓ_t₂ v := by
  intro F v hfr; induction v using SymVal.ind generalizing F with
  | borrowShr ℓ _ | borrowRes ℓ _ =>
    simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfr
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    have h2 : (F.renameLoan ℓ_ghost ℓ_new).get? [] (if ℓ == ℓ_new then ℓ_ghost else ℓ) = F.get? [] ℓ := by
      by_cases h0 : ℓ = ℓ_new <;> simp [h0, BorShrFracMap.renameLoan, hfr.symm]
    rw [hmatch_ren ℓ hfr.symm, h2]
  | loanShr ℓ snap ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    rw [howns_ren ℓ hfr.1.symm]; split; { rfl }; { exact ih F.atInner hfr.2 }
  | box _ ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    exact ih F.atInner (by simpa [SymVal.containsLoan] using hfr)
  | borrowMut _ _ ih =>
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan]
    exact ih F.atInner (by simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr; exact hfr.2)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsLoan] at hfr; have hm := call_evac_containsLoan_list_false hfr
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp only [SymVal.substLoan, call_evac_map_attach_fn]
    suffices ∀ (k : Nat) (gs : List SymVal),
        (∀ g ∈ gs, ∀ F', g.containsLoan ℓ_ghost = false →
          valShrFracSum owns₁ L₀' (F'.renameLoan ℓ_ghost ℓ_new) ℓ_t₁ (g.substLoan ℓ_ghost ℓ_new) =
            valShrFracSum owns₂ L₀ F' ℓ_t₂ g) →
        (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
        valShrFracSumList owns₁ L₀' (F.renameLoan ℓ_ghost ℓ_new) ℓ_t₁ k (gs.map (SymVal.substLoan ℓ_ghost ℓ_new)) =
          valShrFracSumList owns₂ L₀ F ℓ_t₂ k gs from
      this 0 fs ih hm
    intro k gs hih hgs; induction gs generalizing k with
    | nil => simp [valShrFracSumList.eq_def]
    | cons g gs ihg =>
      rw [List.map_cons, valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
      have hrn : (F.renameLoan ℓ_ghost ℓ_new).atIdx k = (F.atIdx k).renameLoan ℓ_ghost ℓ_new := rfl
      rw [hrn, hih g (.head _) (F.atIdx k) (hgs g (.head _)),
        ihg (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz))]
  | _ => rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp [SymVal.substLoan]

private theorem call_evac_valShrFracSum_gen (owns₁ owns₂ : LLBC.Loan → Bool)
    {L₀ L₀' : LLBC.Loan → LLBC.Loan} (ℓ_ghost ℓ_new ℓ_t : LLBC.Loan)
    (howns_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → owns₁ (L₀' ℓ) = owns₂ (L₀ ℓ))
    (howns_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → owns₁ (L₀' (if ℓ == ℓ_new then ℓ_ghost else ℓ)) = owns₂ (L₀ ℓ))
    (hmatch_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → ((L₀' ℓ == ℓ_t) = (L₀ ℓ == ℓ_t)))
    (hmatch_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → ((L₀' (if ℓ == ℓ_new then ℓ_ghost else ℓ) == ℓ_t) = (L₀ ℓ == ℓ_t))) :
    (∀ (F : BorShrFracMap) (v : SymVal), v.containsLoan ℓ_ghost = false →
      valShrFracSum owns₁ L₀' F ℓ_t v = valShrFracSum owns₂ L₀ F ℓ_t v) ∧
    (∀ (F : BorShrFracMap) (v : SymVal), v.containsLoan ℓ_ghost = false →
      valShrFracSum owns₁ L₀' (F.renameLoan ℓ_ghost ℓ_new) ℓ_t (v.substLoan ℓ_ghost ℓ_new) =
        valShrFracSum owns₂ L₀ F ℓ_t v) :=
  ⟨call_evac_valShrFracSum_ne owns₁ owns₂ ℓ_ghost ℓ_t howns_ne hmatch_ne,
   call_evac_valShrFracSum_ren owns₁ owns₂ ℓ_ghost ℓ_new ℓ_t ℓ_t howns_ren hmatch_ren⟩

private theorem call_evac_typedValShrFracSum_gen (krate : Crate)
    {L₀ L₀' : LLBC.Loan → LLBC.Loan} (ℓ_ghost ℓ_new ℓ_t₁ : LLBC.Loan) (ℓ_t₂ : LLBC.Loan := ℓ_t₁)
    (hmatch_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → ((L₀' (if ℓ == ℓ_new then ℓ_ghost else ℓ) == ℓ_t₁) = (L₀ ℓ == ℓ_t₂)))
    (R : List RegionVar) (F : BorShrFracMap) (v : SymVal) (τ : SymTy)
    (hfr : v.containsLoan ℓ_ghost = false) :
    typedValShrFracSum krate L₀' R (F.renameLoan ℓ_ghost ℓ_new) ℓ_t₁ (v.substLoan ℓ_ghost ℓ_new) τ =
      typedValShrFracSum krate L₀ R F ℓ_t₂ v τ := by
  have hF_eq : ∀ p ℓ, ℓ ≠ ℓ_ghost → (F.renameLoan ℓ_ghost ℓ_new).get? p (if ℓ == ℓ_new then ℓ_ghost else ℓ) = F.get? p ℓ :=
    fun p ℓ hne => by by_cases h0 : ℓ = ℓ_new <;> simp [h0, BorShrFracMap.renameLoan, hne]
  have aux : ∀ (F₁ F₂ : BorShrFracMap) (v : SymVal) (τ : SymTy),
      v.containsLoan ℓ_ghost = false →
      (∀ p ℓ, ℓ ≠ ℓ_ghost → F₁.get? p (if ℓ == ℓ_new then ℓ_ghost else ℓ) = F₂.get? p ℓ) →
      typedValShrFracSum krate L₀' R F₁ ℓ_t₁ (v.substLoan ℓ_ghost ℓ_new) τ =
        typedValShrFracSum krate L₀ R F₂ ℓ_t₂ v τ := by
    intro F₁ F₂ v τ hfv hF; induction v using SymVal.ind generalizing F₁ F₂ τ with
    | borrowShr ℓ _ =>
      simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfv
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan]
      cases ovsStripPatterns τ with
      | ref _ _ k => (cases k with | Mut => rfl | Shared =>
        dsimp only; rw [hmatch_ren ℓ hfv.symm, hF [] ℓ hfv.symm])
      | _ => rfl
    | box _ ih =>
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan]
      cases ovsStripPatterns τ with
      | box iTy => exact ih F₁.atInner F₂.atInner iTy (by simpa [SymVal.containsLoan] using hfv) (fun p ℓ h => hF (0 :: p) ℓ h)
      | _ => rfl
    | tuple fs ih =>
      rw [SymVal.containsLoan] at hfv; have hm := call_evac_containsLoan_list_false hfv
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, call_evac_map_attach_fn]
      have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
          (∀ g ∈ gs, ∀ F₁' F₂' τ', g.containsLoan ℓ_ghost = false →
            (∀ p ℓ, ℓ ≠ ℓ_ghost → F₁'.get? p (if ℓ == ℓ_new then ℓ_ghost else ℓ) = F₂'.get? p ℓ) →
            typedValShrFracSum krate L₀' R F₁' ℓ_t₁ (g.substLoan ℓ_ghost ℓ_new) τ' =
              typedValShrFracSum krate L₀ R F₂' ℓ_t₂ g τ') →
          (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
          typedValShrFracSumList krate L₀' R F₁ ℓ_t₁ k (gs.map (SymVal.substLoan ℓ_ghost ℓ_new)) τs =
            typedValShrFracSumList krate L₀ R F₂ ℓ_t₂ k gs τs := by
        intro k gs; induction gs generalizing k with
        | nil => intro τs _ _; cases τs <;> simp [typedValShrFracSumList.eq_def]
        | cons g gs ihg =>
          intro τs hih hgs; cases τs with | nil => simp [typedValShrFracSumList.eq_def] | cons t ts =>
            rw [List.map_cons, typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only
            rw [hih g (.head _) (F₁.atIdx k) (F₂.atIdx k) t (hgs g (.head _)) (fun p ℓ h => hF (k :: p) ℓ h),
                ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz))]
      cases ovsStripPatterns τ with
      | tuple τs => exact hlist 0 fs τs ih hm
      | adt id rs ts cs trs =>
        dsimp only
        (cases structFieldSymTys? krate id rs ts cs trs with | none => rfl | some fTys => exact hlist 0 fs fTys ih hm)
      | _ => rfl
    | variant _ _ _ fs ih =>
      rw [SymVal.containsLoan] at hfv; have hm := call_evac_containsLoan_list_false hfv
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, call_evac_map_attach_fn]
      have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
          (∀ g ∈ gs, ∀ F₁' F₂' τ', g.containsLoan ℓ_ghost = false →
            (∀ p ℓ, ℓ ≠ ℓ_ghost → F₁'.get? p (if ℓ == ℓ_new then ℓ_ghost else ℓ) = F₂'.get? p ℓ) →
            typedValShrFracSum krate L₀' R F₁' ℓ_t₁ (g.substLoan ℓ_ghost ℓ_new) τ' =
              typedValShrFracSum krate L₀ R F₂' ℓ_t₂ g τ') →
          (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
          typedValShrFracSumList krate L₀' R F₁ ℓ_t₁ k (gs.map (SymVal.substLoan ℓ_ghost ℓ_new)) τs =
            typedValShrFracSumList krate L₀ R F₂ ℓ_t₂ k gs τs := by
        intro k gs; induction gs generalizing k with
        | nil => intro τs _ _; cases τs <;> simp [typedValShrFracSumList.eq_def]
        | cons g gs ihg =>
          intro τs hih hgs; cases τs with | nil => simp [typedValShrFracSumList.eq_def] | cons t ts =>
            rw [List.map_cons, typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only
            rw [hih g (.head _) (F₁.atIdx k) (F₂.atIdx k) t (hgs g (.head _)) (fun p ℓ h => hF (k :: p) ℓ h),
                ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz))]
      cases ovsStripPatterns τ with
      | adt id rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate _ _ _ rs ts cs trs with | none => rfl | some vTys => exact hlist 0 fs vTys ih hm
        · rfl
      | _ => rfl
    | array _ fs ih | slice _ fs ih =>
      rw [SymVal.containsLoan] at hfv; have hm := call_evac_containsLoan_list_false hfv
      rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp only [SymVal.substLoan, call_evac_map_attach_fn]
      have hlist : ∀ (k : Nat) (gs : List SymVal) (τs : List SymTy),
          (∀ g ∈ gs, ∀ F₁' F₂' τ', g.containsLoan ℓ_ghost = false →
            (∀ p ℓ, ℓ ≠ ℓ_ghost → F₁'.get? p (if ℓ == ℓ_new then ℓ_ghost else ℓ) = F₂'.get? p ℓ) →
            typedValShrFracSum krate L₀' R F₁' ℓ_t₁ (g.substLoan ℓ_ghost ℓ_new) τ' =
              typedValShrFracSum krate L₀ R F₂' ℓ_t₂ g τ') →
          (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
          typedValShrFracSumList krate L₀' R F₁ ℓ_t₁ k (gs.map (SymVal.substLoan ℓ_ghost ℓ_new)) τs =
            typedValShrFracSumList krate L₀ R F₂ ℓ_t₂ k gs τs := by
        intro k gs; induction gs generalizing k with
        | nil => intro τs _ _; cases τs <;> simp [typedValShrFracSumList.eq_def]
        | cons g gs ihg =>
          intro τs hih hgs; cases τs with | nil => simp [typedValShrFracSumList.eq_def] | cons t ts =>
            rw [List.map_cons, typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only
            rw [hih g (.head _) (F₁.atIdx k) (F₂.atIdx k) t (hgs g (.head _)) (fun p ℓ h => hF (k :: p) ℓ h),
                ihg (k + 1) ts (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz))]
      cases ovsStripPatterns τ with
      | array elemTy' _ | slice elemTy' =>
        simp only [List.length_map]; try exact hlist 0 fs _ ih hm
      | _ => rfl
    | _ => rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]; simp [SymVal.substLoan]
  exact aux (F.renameLoan ℓ_ghost ℓ_new) F v τ hfr hF_eq

private theorem call_evac_symBInnerFracSumCore_gen (krate : Crate)
    {L₀ L₀' : LLBC.Loan → LLBC.Loan} (ℓ_ghost ℓ_new ℓ_t₁ : LLBC.Loan) (ℓ_t₂ : LLBC.Loan := ℓ_t₁)
    (hmatch_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → ((L₀' (if ℓ == ℓ_new then ℓ_ghost else ℓ) == ℓ_t₁) = (L₀ ℓ == ℓ_t₂)))
    (R : List RegionVar) :
    ∀ (snap : SymBInnerSnap) (v : SymVal) (τ : SymTy),
      snap.containsLoan ℓ_ghost = false →
      symBInnerFracSumCore krate L₀' R ℓ_t₁ (snap.substLoan ℓ_ghost ℓ_new) (v.substLoan ℓ_ghost ℓ_new) τ =
        symBInnerFracSumCore krate L₀ R ℓ_t₂ snap v τ := by
  intro snap v τ hfr; induction snap using SymBInnerSnap.ind generalizing v τ with
  | none => simp [SymBInnerSnap.substLoan_none, symBInnerFracSumCore.eq_def]
  | shr v_in F_in sub _ _ _ ih =>
    rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_false_iff] at hfr
    rw [SymBInnerSnap.substLoan.eq_def, symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
    cases ovsStripPatterns τ with
    | ref _ innerTy rk =>
      (cases rk with | Mut => rfl | Shared =>
        dsimp only
        rw [call_evac_typedValShrFracSum_gen krate (L₀ := L₀) (L₀' := L₀') ℓ_ghost ℓ_new ℓ_t₁ ℓ_t₂ hmatch_ren R F_in v_in innerTy hfr.1,
            ih v_in innerTy hfr.2])
    | _ => rfl
  | fields ss ih =>
    rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
    rw [call_substLoan_map_attach, symBInnerFracSumCore.eq_def, symBInnerFracSumCore.eq_def]; dsimp only
    have hfr_ss := SymBInnerSnap.containsLoan_fields_false hfr
    have hlist : ∀ (xs : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        (∀ x ∈ xs, ∀ v' τ', x.containsLoan ℓ_ghost = false →
          symBInnerFracSumCore krate L₀' R ℓ_t₁ (x.substLoan ℓ_ghost ℓ_new) (v'.substLoan ℓ_ghost ℓ_new) τ' =
            symBInnerFracSumCore krate L₀ R ℓ_t₂ x v' τ') →
        (∀ x ∈ xs, x.containsLoan ℓ_ghost = false) →
        symBInnerFracSumListCore krate L₀' R ℓ_t₁
            (xs.map (SymBInnerSnap.substLoan ℓ_ghost ℓ_new)) (fs.map (SymVal.substLoan ℓ_ghost ℓ_new)) τs =
          symBInnerFracSumListCore krate L₀ R ℓ_t₂ xs fs τs := by
      intro xs; induction xs with
      | nil => intro fs τs _ _; cases fs <;> cases τs <;> simp [symBInnerFracSumListCore.eq_def]
      | cons x xs ihx =>
        intro fs τs hih hxs; cases fs with
        | nil => cases τs <;> simp [symBInnerFracSumListCore.eq_def]
        | cons f fs => cases τs with
          | nil => simp [symBInnerFracSumListCore.eq_def]
          | cons t ts =>
            rw [List.map_cons, List.map_cons, symBInnerFracSumListCore.eq_def, symBInnerFracSumListCore.eq_def]
            dsimp only
            rw [hih x (.head _) f t (hxs x (.head _)), ihx fs ts (fun z hz => hih z (.tail _ hz)) (fun z hz => hxs z (.tail _ hz))]
    cases v with
    | box _ =>
      cases ovsStripPatterns τ with
      | box _ =>
        simp only [SymVal.substLoan]
        cases ss with | nil => rfl | cons s ss' => cases ss' with | nil => exact ih s (.head _) _ _ (hfr_ss s (.head _)) | cons _ _ => rfl
      | _ => simp only [SymVal.substLoan]
    | borrowMut _ _ =>
      cases ovsStripPatterns τ with
      | ref _ _ rk =>
        simp only [SymVal.substLoan]
        (cases rk with | Shared => rfl | Mut =>
          cases ss with | nil => rfl | cons s ss' => cases ss' with | nil => exact ih s (.head _) _ _ (hfr_ss s (.head _)) | cons _ _ => rfl)
      | _ => simp only [SymVal.substLoan]
    | tuple _ =>
      cases ovsStripPatterns τ with
      | tuple _ => simp only [SymVal.substLoan, call_evac_map_attach_fn, List.length_map]; split; { exact hlist ss _ _ ih hfr_ss }; { rfl }
      | adt _ _ _ _ _ =>
        simp only [SymVal.substLoan, call_evac_map_attach_fn, List.length_map]
        (cases structFieldSymTys? krate _ _ _ _ _ with | none => rfl | some _ => dsimp only; split; { exact hlist ss _ _ ih hfr_ss }; { rfl })
      | _ => simp only [SymVal.substLoan]
    | variant _ _ _ _ =>
      cases ovsStripPatterns τ with
      | adt _ _ _ _ _ =>
        simp only [SymVal.substLoan, call_evac_map_attach_fn, List.length_map]; split
        · cases enumVariantFieldSymTys? krate _ _ _ _ _ _ _ with | none => rfl | some _ => dsimp only; split; { exact hlist ss _ _ ih hfr_ss }; { rfl }
        · rfl
      | _ => simp only [SymVal.substLoan]
    | array _ _ =>
      cases ovsStripPatterns τ with
      | array _ _ => simp only [SymVal.substLoan, call_evac_map_attach_fn, List.length_map]; split; { exact hlist ss _ _ ih hfr_ss }; { rfl }
      | _ => simp only [SymVal.substLoan]
    | slice _ _ =>
      cases ovsStripPatterns τ with
      | slice _ | array _ _ => simp only [SymVal.substLoan, call_evac_map_attach_fn, List.length_map]; split; { exact hlist ss _ _ ih hfr_ss }; { rfl }
      | _ => simp only [SymVal.substLoan]
    | _ => simp only [SymVal.substLoan]; try (cases ovsStripPatterns τ <;> rfl)

private theorem call_evac_inner_shrFracSum_gen (owns₁ owns₂ : LLBC.Loan → Bool)
    {L₀ L₀' : LLBC.Loan → LLBC.Loan} (ℓ_ghost ℓ_new ℓ_t₁ : LLBC.Loan) (ℓ_t₂ : LLBC.Loan := ℓ_t₁)
    (howns_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → owns₁ (L₀' (if ℓ == ℓ_new then ℓ_ghost else ℓ)) = owns₂ (L₀ ℓ))
    (hmatch_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → ((L₀' (if ℓ == ℓ_new then ℓ_ghost else ℓ) == ℓ_t₁) = (L₀ ℓ == ℓ_t₂))) :
    ∀ s : SymBInnerSnap, s.containsLoan ℓ_ghost = false →
      (s.substLoan ℓ_ghost ℓ_new).shrFracSum owns₁ L₀' ℓ_t₁ = s.shrFracSum owns₂ L₀ ℓ_t₂ := by
  intro s hfr; induction s using SymBInnerSnap.ind with
  | none => simp [SymBInnerSnap.substLoan_none]
  | shr v_in F_in sub _ _ _ ih =>
    rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_false_iff] at hfr
    rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
    rw [SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
    rw [call_evac_valShrFracSum_ren owns₁ owns₂ ℓ_ghost ℓ_new ℓ_t₁ ℓ_t₂ howns_ren hmatch_ren F_in v_in hfr.1,
        ih hfr.2]
  | fields ss ih =>
    rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
    rw [call_substLoan_map_attach, SymBInnerSnap.shrFracSum.eq_def, SymBInnerSnap.shrFracSum.eq_def]; dsimp only
    have hfr_ss := SymBInnerSnap.containsLoan_fields_false hfr
    suffices hlist : ∀ xs : List SymBInnerSnap,
        (∀ x ∈ xs, x.containsLoan ℓ_ghost = false →
          (x.substLoan ℓ_ghost ℓ_new).shrFracSum owns₁ L₀' ℓ_t₁ = x.shrFracSum owns₂ L₀ ℓ_t₂) →
        (∀ x ∈ xs, x.containsLoan ℓ_ghost = false) →
        SymBInnerSnap.shrFracSumList owns₁ L₀' ℓ_t₁ (xs.map (SymBInnerSnap.substLoan ℓ_ghost ℓ_new)) =
          SymBInnerSnap.shrFracSumList owns₂ L₀ ℓ_t₂ xs from
      hlist ss ih hfr_ss
    intro xs hih hxs; induction xs with
    | nil => simp [SymBInnerSnap.shrFracSumList.eq_def]
    | cons x xs ihx =>
      rw [List.map_cons, SymBInnerSnap.shrFracSumList.eq_def, SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
      rw [hih x (.head _) (hxs x (.head _)), ihx (fun z hz => hih z (.tail _ hz)) (fun z hz => hxs z (.tail _ hz))]

theorem call_stateShrFracSumPhys_evacLoan_gen (owns₁ owns₂ : LLBC.Loan → Bool)
    (krate : Crate) (Ω : SymState) (Γ_symB : SymBValEnv)
    {L₀ L₀' : LLBC.Loan → LLBC.Loan}
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_ghost ℓ_new ℓ_t : LLBC.Loan) (complSyms : List SymId)
    (hfresh_g : Ω.LoanFresh ℓ_ghost)
    (hfr_sb : ∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false)
    (howns_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → owns₁ (L₀' ℓ) = owns₂ (L₀ ℓ))
    (howns_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → owns₁ (L₀' (if ℓ == ℓ_new then ℓ_ghost else ℓ)) = owns₂ (L₀ ℓ))
    (hmatch_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → ((L₀' ℓ == ℓ_t) = (L₀ ℓ == ℓ_t)))
    (hmatch_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → ((L₀' (if ℓ == ℓ_new then ℓ_ghost else ℓ) == ℓ_t) = (L₀ ℓ == ℓ_t))) :
    stateShrFracSumPhys owns₁ krate Ω (Γ_symB.substLoan ℓ_ghost ℓ_new) L₀' F_loc F_anon F_abs ℓ_t complSyms =
      stateShrFracSumPhys owns₂ krate Ω Γ_symB L₀ F_loc F_anon F_abs ℓ_t complSyms := by
  have hv_gen := call_evac_valShrFracSum_gen owns₁ owns₂ ℓ_ghost ℓ_new ℓ_t howns_ne howns_ren hmatch_ne hmatch_ren
  have hsymB_val : ∀ v : SymVal, v.containsLoan ℓ_ghost = false →
      valSymBShrFracSum owns₁ (Γ_symB.substLoan ℓ_ghost ℓ_new) L₀' ℓ_t v =
        valSymBShrFracSum owns₂ Γ_symB L₀ ℓ_t v := by
    intro v hv; induction v using SymVal.ind with
    | symB σ _ =>
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      rw [SymBValEnv.get?_substLoan]; cases hg : Γ_symB.get? σ with
      | none => rfl | some e =>
        dsimp only [Option.map_some, SymBValEntry.substLoan]
        rw [hv_gen.2 e.fracMap e.valSym (hfr_sb σ e hg).1,
            call_evac_inner_shrFracSum_gen owns₁ owns₂ ℓ_ghost ℓ_new ℓ_t ℓ_t howns_ren hmatch_ren e.inner (hfr_sb σ e hg).2]
    | loanShr ℓ snap ih =>
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      rw [howns_ne ℓ hv.1.symm]; split; { rfl }; { exact ih hv.2 }
    | box _ ih =>
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact ih (by simpa [SymVal.containsLoan] using hv)
    | borrowMut _ _ ih =>
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      exact ih (by simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hv; exact hv.2)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.containsLoan] at hv; have hm := call_evac_containsLoan_list_false hv
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      suffices ∀ gs : List SymVal, (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
          (∀ g ∈ gs, g.containsLoan ℓ_ghost = false →
            valSymBShrFracSum owns₁ (Γ_symB.substLoan ℓ_ghost ℓ_new) L₀' ℓ_t g = valSymBShrFracSum owns₂ Γ_symB L₀ ℓ_t g) →
          valSymBShrFracSumList owns₁ (Γ_symB.substLoan ℓ_ghost ℓ_new) L₀' ℓ_t gs =
            valSymBShrFracSumList owns₂ Γ_symB L₀ ℓ_t gs from
        this fs hm ih
      intro gs hgs hih; induction gs with | nil => simp [valSymBShrFracSumList.eq_def] | cons g gs ihg =>
        rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
        rw [hih g (.head _) (hgs g (.head _)), ihg (fun z hz => hgs z (.tail _ hz)) (fun z hz => hih z (.tail _ hz))]
    | _ => rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
  have hcomp_one : ∀ σ, (match (Γ_symB.substLoan ℓ_ghost ℓ_new).get? σ with
      | some e => typedValShrFracSum krate L₀' [.erased] e.fracMap ℓ_t e.valSym e.origTy + symBInnerFracSum krate L₀' [.erased] ℓ_t e
      | none => 0) =
      (match Γ_symB.get? σ with
      | some e => typedValShrFracSum krate L₀ [.erased] e.fracMap ℓ_t e.valSym e.origTy + symBInnerFracSum krate L₀ [.erased] ℓ_t e
      | none => 0) := fun σ => by
    rw [SymBValEnv.get?_substLoan]; cases hg : Γ_symB.get? σ with | none => rfl | some entry =>
      dsimp only [Option.map_some]
      have h1 := call_evac_typedValShrFracSum_gen krate (L₀ := L₀) (L₀' := L₀') ℓ_ghost ℓ_new ℓ_t ℓ_t hmatch_ren [.erased] entry.fracMap entry.valSym entry.origTy (hfr_sb σ entry hg).1
      have h2 : symBInnerFracSum krate L₀' [.erased] ℓ_t (entry.substLoan ℓ_ghost ℓ_new) = symBInnerFracSum krate L₀ [.erased] ℓ_t entry := by
        unfold symBInnerFracSum; dsimp only [SymBValEntry.substLoan]
        exact call_evac_symBInnerFracSumCore_gen krate (L₀ := L₀) (L₀' := L₀') ℓ_ghost ℓ_new ℓ_t ℓ_t hmatch_ren [.erased] entry.inner entry.valSym entry.origTy (hfr_sb σ entry hg).2
      dsimp only [SymBValEntry.substLoan] at h2 ⊢; rw [h1, h2]
  unfold stateShrFracSumPhys
  congr 1
  · congr 1
    · congr 1
      · refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
        cases s with | dead _ => rfl | live v =>
          have hx := (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm
          have hfr_v : v.containsLoan ℓ_ghost = false := Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, hx, hc⟩)
          dsimp only; rw [hv_gen.1 (F_loc x) v hfr_v, hsymB_val v hfr_v]
      · refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm => ?_
        have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
        have hfr_v : v.containsLoan ℓ_ghost = false := Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, hu, hc⟩))
        dsimp only; rw [hv_gen.1 (F_anon u) v hfr_v, hsymB_val v hfr_v]
    · refine os_rat_sum_eq Ω.abs _ _ fun A hA => ?_
      have hfr_A : ∀ e ∈ A.entries, e.containsLoan ℓ_ghost = false := fun e he => Bool.eq_false_iff.mpr fun hc =>
        hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
      have aux_1 : ∀ es fs, (∀ e ∈ es, e.containsLoan ℓ_ghost = false) →
          absEntriesShrFracSum owns₁ L₀' es fs ℓ_t = absEntriesShrFracSum owns₂ L₀ es fs ℓ_t ∧
          absEntriesSymBShrFracSum owns₁ (Γ_symB.substLoan ℓ_ghost ℓ_new) L₀' es fs ℓ_t =
            absEntriesSymBShrFracSum owns₂ Γ_symB L₀ es fs ℓ_t := by
        intro es fs hfr; induction es generalizing fs with
        | nil => cases fs <;> simp [absEntriesShrFracSum, absEntriesSymBShrFracSum]
        | cons e es ih =>
          cases fs with
          | nil => simp [absEntriesShrFracSum, absEntriesSymBShrFracSum]
          | cons f fs =>
            have ihr := ih fs (fun g hg => hfr g (.tail _ hg))
            rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_cons, absEntriesSymBShrFracSum_cons,
              absEntriesSymBShrFracSum_cons, ihr.1, ihr.2]
            have he := hfr e (.head _)
            refine ⟨congrArg (· + _) ?_, congrArg (· + _) ?_⟩
            · cases e with
              | borrowShr ℓ _ =>
                simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at he
                cases f <;> simp [absEntryFracVal, hmatch_ne ℓ he.symm]
              | borrowMut _ v =>
                cases f with
                | sub F_in =>
                  (cases v with | ignored _ => rfl | _ =>
                    exact hv_gen.1 F_in _ (by simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he; exact he.2))
                | _ => cases v <;> rfl
              | loanShr ℓ snap =>
                simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
                (cases f with
                | sub F_in =>
                  dsimp only [absEntryFracVal]; rw [howns_ne ℓ he.1.symm]; split; { rfl }; { exact hv_gen.1 F_in snap he.2 }
                | _ => rfl)
              | _ => cases f <;> rfl
            · cases e with
              | borrowMut _ v =>
                cases f with
                | sub _ =>
                  (cases v with | ignored _ => rfl | _ =>
                    exact hsymB_val _ (by simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he; exact he.2))
                | _ => cases v <;> rfl
              | loanShr ℓ snap =>
                simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
                (cases f with
                | sub _ =>
                  dsimp only [absEntrySymBShrFracVal]; rw [howns_ne ℓ he.1.symm]; split; { rfl }; { exact hsymB_val snap he.2 }
                | _ => rfl)
              | _ => cases f <;> rfl
      have haz := aux_1 A.entries (F_abs A.id) hfr_A
      have hpb : absProjBorrowsShrFracSum krate (Γ_symB.substLoan ℓ_ghost ℓ_new) L₀' ℓ_t A.entries =
          absProjBorrowsShrFracSum krate Γ_symB L₀ ℓ_t A.entries := by
        unfold absProjBorrowsShrFracSum; congr 1; apply List.map_congr_left; intro e _
        cases e with
        | projBorrows σ _ R =>
          dsimp only; rw [SymBValEnv.get?_substLoan]
          (cases hg : Γ_symB.get? σ with
          | none => rfl
          | some entry =>
            dsimp only [Option.map_some]
            have ha := call_evac_typedValShrFracSum_gen krate (L₀ := L₀) (L₀' := L₀') ℓ_ghost ℓ_new ℓ_t ℓ_t hmatch_ren R entry.fracMap entry.valSym entry.origTy (hfr_sb σ entry hg).1
            have hb : symBInnerFracSum krate L₀' R ℓ_t (entry.substLoan ℓ_ghost ℓ_new) = symBInnerFracSum krate L₀ R ℓ_t entry := by
              unfold symBInnerFracSum; dsimp only [SymBValEntry.substLoan]
              exact call_evac_symBInnerFracSumCore_gen krate (L₀ := L₀) (L₀' := L₀') ℓ_ghost ℓ_new ℓ_t ℓ_t hmatch_ren R entry.inner entry.valSym entry.origTy (hfr_sb σ entry hg).2
            dsimp only [SymBValEntry.substLoan] at hb ⊢; rw [ha, hb])
        | _ => rfl
      rw [haz.1, haz.2, hpb]
  · unfold complSymsShrFracSum; congr 1; exact List.map_congr_left fun σ _ => hcomp_one σ

theorem call_stateShrFracSumSym_evacLoan (owns₁ owns₂ : LLBC.Loan → Bool)
    (krate : Crate) (Ω : SymState) (Γ_symB : SymBValEnv)
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_ghost ℓ_new ℓ_v : LLBC.Loan) (complSyms : List SymId)
    (hne_g : ℓ_v ≠ ℓ_ghost) (hne_n : ℓ_v ≠ ℓ_new)
    (hfresh_g : Ω.LoanFresh ℓ_ghost)
    (hfr_sb : ∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false)
    (howns_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → owns₁ ℓ = owns₂ ℓ)
    (howns_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → owns₁ (if ℓ == ℓ_new then ℓ_ghost else ℓ) = owns₂ ℓ) :
    stateShrFracSumSym owns₁ krate Ω (Γ_symB.substLoan ℓ_ghost ℓ_new) F_loc F_anon F_abs ℓ_v complSyms =
      stateShrFracSumSym owns₂ krate Ω Γ_symB F_loc F_anon F_abs ℓ_v complSyms := by
  unfold stateShrFracSumSym
  exact call_stateShrFracSumPhys_evacLoan_gen (L₀ := id) (L₀' := id)
    owns₁ owns₂ krate Ω Γ_symB F_loc F_anon F_abs ℓ_ghost ℓ_new ℓ_v complSyms
    hfresh_g hfr_sb howns_ne howns_ren (fun _ _ => rfl)
    (fun ℓ _ => by by_cases h0 : ℓ = ℓ_new <;> simp [h0, beq_false_of_ne hne_g.symm, beq_false_of_ne hne_n.symm])

theorem call_stateResOnlyFracSum_evacLoan_gen (owns₁ owns₂ : LLBC.Loan → Bool)
    (Ω : SymState) {L₀ L₀' : LLBC.Loan → LLBC.Loan}
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap) (F_abs : AbsId → List AbsEntryFrac)
    (ℓ_ghost ℓ_t : LLBC.Loan)
    (hfresh_g : Ω.LoanFresh ℓ_ghost)
    (howns_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → owns₁ (L₀' ℓ) = owns₂ (L₀ ℓ))
    (hmatch_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → ((L₀' ℓ == ℓ_t) = (L₀ ℓ == ℓ_t))) :
    stateResOnlyFracSum owns₁ Ω L₀' F_loc F_anon F_abs ℓ_t =
      stateResOnlyFracSum owns₂ Ω L₀ F_loc F_anon F_abs ℓ_t := by
  have hv_res : ∀ (F : BorShrFracMap) (v : SymVal), v.containsLoan ℓ_ghost = false →
      valResFracSum owns₁ L₀' F ℓ_t v = valResFracSum owns₂ L₀ F ℓ_t v := by
    intro F v hfr; induction v using SymVal.ind generalizing F with
    | borrowRes ℓ _ =>
      simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfr
      rw [valResFracSum.eq_def, valResFracSum.eq_def]; dsimp only; rw [hmatch_ne ℓ hfr.symm]
    | loanShr ℓ snap ih =>
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
      rw [valResFracSum.eq_def, valResFracSum.eq_def]; dsimp only; rw [howns_ne ℓ hfr.1.symm]; split; { rfl }; { exact ih F.atInner hfr.2 }
    | box _ ih =>
      rw [valResFracSum.eq_def, valResFracSum.eq_def]; exact ih F.atInner (by simpa [SymVal.containsLoan] using hfr)
    | borrowMut _ _ ih =>
      rw [valResFracSum.eq_def, valResFracSum.eq_def]
      exact ih F.atInner (by simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hfr; exact hfr.2)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.containsLoan] at hfr; have hm := call_evac_containsLoan_list_false hfr
      rw [valResFracSum.eq_def, valResFracSum.eq_def]
      suffices ∀ (k : Nat) (gs : List SymVal),
          (∀ g ∈ gs, ∀ F', g.containsLoan ℓ_ghost = false → valResFracSum owns₁ L₀' F' ℓ_t g = valResFracSum owns₂ L₀ F' ℓ_t g) →
          (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
          valResFracSumList owns₁ L₀' F ℓ_t k gs = valResFracSumList owns₂ L₀ F ℓ_t k gs from this 0 fs ih hm
      intro k gs hih hgs; induction gs generalizing k with
      | nil => rw [valResFracSumList.eq_def, valResFracSumList.eq_def]
      | cons g gs ihg =>
        rw [valResFracSumList.eq_def, valResFracSumList.eq_def]; dsimp only
        rw [hih g (.head _) (F.atIdx k) (hgs g (.head _)), ihg (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz))]
    | _ => rw [valResFracSum.eq_def, valResFracSum.eq_def]
  unfold stateResOnlyFracSum; congr 1
  · congr 1
    · refine os_rat_sum_eq Ω.locals.toList _ _ fun ⟨x, s⟩ hm => ?_
      cases s with | dead _ => rfl | live v =>
        exact hv_res (F_loc x) v (Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm, hc⟩))
    · refine os_rat_sum_eq Ω.anons.toList _ _ fun ⟨u, v⟩ hm =>
        hv_res (F_anon u) v (Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm, hc⟩)))
  · refine os_rat_sum_eq Ω.abs _ _ fun A hA => ?_
    have hfr_A : ∀ e ∈ A.entries, e.containsLoan ℓ_ghost = false := fun e he => Bool.eq_false_iff.mpr fun hc =>
      hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
    suffices haux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
        (∀ e ∈ es, e.containsLoan ℓ_ghost = false) →
        absEntriesResFracSum owns₁ L₀' es fs ℓ_t =
        absEntriesResFracSum owns₂ L₀ es fs ℓ_t from
      haux A.entries (F_abs A.id) hfr_A
    intro es; induction es with
    | nil => intro fs _; cases fs <;> simp [absEntriesResFracSum]
    | cons e es ih =>
      intro fs hfr'
      cases fs with | nil => simp [absEntriesResFracSum] | cons f fs =>
        rw [absEntriesResFracSum_cons, absEntriesResFracSum_cons, ih fs (fun g hg => hfr' g (.tail _ hg))]
        congr 1; have he := hfr' e (.head _)
        cases e with
        | borrowMut _ v =>
          cases f with
          | sub F_in =>
            (cases v with | ignored _ => rfl | _ =>
              exact hv_res F_in _ (by simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he; exact he.2))
          | _ => cases v <;> rfl
        | loanShr ℓ snap =>
          simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
          (cases f with
          | sub F_in =>
            dsimp only [absEntryResFracVal]; rw [howns_ne ℓ he.1.symm]; split; { rfl }; { exact hv_res F_in snap he.2 }
          | _ => rfl)
        | _ => cases f <;> rfl

private theorem evac_valShrFracSum_congr (o₁ o₂ : LLBC.Loan → Bool) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal),
      (∀ ℓ, v.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      (∀ ℓ, v.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) →
      valShrFracSum o₁ L₁ F ℓ_phys v = valShrFracSum o₂ L₂ F ℓ_phys v
  | F, .borrowShr ℓ _, _, hL => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    rw [hL ℓ (by simp [SymVal.containsBorrowShrRes])]
  | F, .borrowRes ℓ _, _, hL => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    rw [hL ℓ (by simp [SymVal.containsBorrowShrRes])]
  | F, .loanShr ℓ snap, ho, hL => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
    rw [ho ℓ (by simp [SymVal.containsLoanShr])]
    split
    · rfl
    · exact evac_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys F.atInner snap
        (fun ℓ' h => ho ℓ' (by simp [SymVal.containsLoanShr, h]))
        (fun ℓ' h => hL ℓ' (by simp [SymVal.containsBorrowShrRes, h]))
  | F, .box inner, ho, hL => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    exact evac_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys F.atInner inner
      (fun ℓ' h => ho ℓ' (by simpa [SymVal.containsLoanShr] using h))
      (fun ℓ' h => hL ℓ' (by simpa [SymVal.containsBorrowShrRes] using h))
  | F, .borrowMut _ inner, ho, hL => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    exact evac_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys F.atInner inner
      (fun ℓ' h => ho ℓ' (by simpa [SymVal.containsLoanShr] using h))
      (fun ℓ' h => hL ℓ' (by simpa [SymVal.containsBorrowShrRes] using h))
  | F, .tuple fs, ho, hL | F, .variant _ _ _ fs, ho, hL
  | F, .array _ fs, ho, hL | F, .slice _ fs, ho, hL => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
    suffices ∀ k gs, (∀ g ∈ gs, ∀ F', valShrFracSum o₁ L₁ F' ℓ_phys g = valShrFracSum o₂ L₂ F' ℓ_phys g) →
        valShrFracSumList o₁ L₁ F ℓ_phys k gs = valShrFracSumList o₂ L₂ F ℓ_phys k gs from
      this 0 fs fun g hg F' => evac_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys F' g
        (fun ℓ' h => ho ℓ' (by simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h⟩))
        (fun ℓ' h => hL ℓ' (by simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h⟩))
    intro k gs hih; induction gs generalizing k with
    | nil => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]
    | cons g gs ih => rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only; rw [hih g (.head _) (F.atIdx k), ih (k + 1) (fun z hz => hih z (.tail _ hz))]
  | _, .bot _, _, _ | _, .loanMut _ _, _, _ | _, .ignored _, _, _ | _, .sym _ _, _, _ | _, .symB _ _, _, _
  | _, .bool _, _, _ | _, .int _ _, _, _ | _, .char _, _, _ | _, .fnDef _, _, _
  | _, .boxDerefPtr _ _, _, _ | _, .borrowFake _, _, _ => by
    rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
termination_by _ v => (sizeOf v, 0)

theorem evac_callArgListShrFracSum_congr (o₁ o₂ : LLBC.Loan → Bool)
    (L₁ L₂ : LLBC.Loan → LLBC.Loan) (getF : Nat → BorShrFracMap) (ℓ_phys : LLBC.Loan) :
    ∀ (k : Nat) (vs : List SymVal),
      (∀ v ∈ vs, ∀ ℓ, v.containsLoanShr ℓ = true → o₁ (L₁ ℓ) = o₂ (L₂ ℓ)) →
      (∀ v ∈ vs, ∀ ℓ, v.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ) →
      callArgListShrFracSum o₁ L₁ getF k vs ℓ_phys = callArgListShrFracSum o₂ L₂ getF k vs ℓ_phys
  | _, [], _, _ => rfl
  | k, v :: vs, ho, hL => by
    simp only [callArgListShrFracSum]
    rw [evac_valShrFracSum_congr o₁ o₂ L₁ L₂ ℓ_phys (getF k) v (ho v (.head _)) (hL v (.head _)),
        evac_callArgListShrFracSum_congr o₁ o₂ L₁ L₂ getF ℓ_phys (k + 1) vs
          (fun u hu => ho u (.tail _ hu)) (fun u hu => hL u (.tail _ hu))]

private theorem evac_valShrFracSum_zero_of_all_ne (o : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (F : BorShrFracMap) (v : SymVal), (∀ ℓ, v.containsLoan ℓ = true → L ℓ ≠ ℓ_phys) →
      valShrFracSum o L F ℓ_phys v = 0
  | F, .borrowShr ℓ _, h => by rw [valShrFracSum.eq_def]; simp [beq_false_of_ne (h ℓ (by simp [SymVal.containsLoan]))]
  | F, .borrowRes ℓ _, h => by rw [valShrFracSum.eq_def]; simp [beq_false_of_ne (h ℓ (by simp [SymVal.containsLoan]))]
  | F, .loanShr ℓ snap, h => by
    rw [valShrFracSum.eq_def]; dsimp only
    split
    · rfl
    · exact evac_valShrFracSum_zero_of_all_ne o L ℓ_phys F.atInner snap (fun ℓ' h' => h ℓ' (by simp [SymVal.containsLoan, h']))
  | F, .box inner, h => by
    rw [valShrFracSum.eq_def]
    exact evac_valShrFracSum_zero_of_all_ne o L ℓ_phys F.atInner inner (fun ℓ' h' => h ℓ' (by simpa [SymVal.containsLoan] using h'))
  | F, .borrowMut _ inner, h => by
    rw [valShrFracSum.eq_def]
    exact evac_valShrFracSum_zero_of_all_ne o L ℓ_phys F.atInner inner
      (fun ℓ' h' => h ℓ' (by simp [SymVal.containsLoan, h']))
  | F, .tuple fs, h | F, .variant _ _ _ fs, h | F, .array _ fs, h | F, .slice _ fs, h => by
    rw [valShrFracSum.eq_def]
    suffices ∀ k gs, (∀ g ∈ gs, ∀ F', valShrFracSum o L F' ℓ_phys g = 0) →
        valShrFracSumList o L F ℓ_phys k gs = 0 from
      this 0 fs fun g hg F' => evac_valShrFracSum_zero_of_all_ne o L ℓ_phys F' g
        (fun ℓ' h' => h ℓ' (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩))
    intro k gs hih; induction gs generalizing k with
    | nil => rw [valShrFracSumList.eq_def]
    | cons g gs ih => rw [valShrFracSumList.eq_def]; dsimp only; rw [hih g (.head _) (F.atIdx k), ih (k + 1) (fun z hz => hih z (.tail _ hz)), Rat.add_zero]
  | _, .bot _, _ | _, .loanMut _ _, _ | _, .ignored _, _ | _, .sym _ _, _ | _, .symB _ _, _
  | _, .bool _, _ | _, .int _ _, _ | _, .char _, _ | _, .fnDef _, _
  | _, .boxDerefPtr _ _, _ | _, .borrowFake _, _ => by rw [valShrFracSum.eq_def]
termination_by _ v => (sizeOf v, 0)

private theorem evac_typedValShrFracSum_congr_or_zero (krate : Crate) (L₁ L₂ : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) :
    ∀ (R : List RegionVar) (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      ((∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
        typedValShrFracSum krate L₁ R F ℓ_phys v τ = typedValShrFracSum krate L₂ R F ℓ_phys v τ) ∧
      ((∀ ℓ, v.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) → typedValShrFracSum krate L₁ R F ℓ_phys v τ = 0)
  | R, F, .borrowShr ℓ _, τ => by
    constructor
    · intro h; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
      cases ovsStripPatterns τ <;> try rfl
      rename_i ρ _ rk; cases rk <;> try rfl
      simp [h ℓ (by simp [SymVal.containsLoan])]
    · intro h; rw [typedValShrFracSum.eq_def]
      cases ovsStripPatterns τ <;> try rfl
      rename_i ρ _ rk; cases rk <;> try rfl
      simp [beq_false_of_ne (h ℓ (by simp [SymVal.containsLoan]))]
  | R, F, .box inner, τ => by
    constructor
    · intro h; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
      cases ovsStripPatterns τ <;> try rfl
      exact (evac_typedValShrFracSum_congr_or_zero krate L₁ L₂ ℓ_phys R F.atInner inner _).1
        (fun ℓ h' => h ℓ (by simpa [SymVal.containsLoan] using h'))
    · intro h; rw [typedValShrFracSum.eq_def]
      cases ovsStripPatterns τ <;> try rfl
      exact (evac_typedValShrFracSum_congr_or_zero krate L₁ L₂ ℓ_phys R F.atInner inner _).2
        (fun ℓ h' => h ℓ (by simpa [SymVal.containsLoan] using h'))
  | R, F, .tuple fs, τ | R, F, .variant _ _ _ fs, τ | R, F, .array _ fs, τ | R, F, .slice _ fs, τ => by
    have aux : ∀ k gs τs, (∀ g ∈ gs, ∀ F' τ', ((∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
          typedValShrFracSum krate L₁ R F' ℓ_phys g τ' = typedValShrFracSum krate L₂ R F' ℓ_phys g τ') ∧
          ((∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) → typedValShrFracSum krate L₁ R F' ℓ_phys g τ' = 0)) →
        ((∀ g ∈ gs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) →
          typedValShrFracSumList krate L₁ R F ℓ_phys k gs τs = typedValShrFracSumList krate L₂ R F ℓ_phys k gs τs) ∧
        ((∀ g ∈ gs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys) →
          typedValShrFracSumList krate L₁ R F ℓ_phys k gs τs = 0) := by
      intro k gs τs hih; induction gs generalizing k τs with
      | nil => cases τs <;> simp [typedValShrFracSumList.eq_def]
      | cons g gs ih => cases τs with
        | nil => simp [typedValShrFracSumList.eq_def]
        | cons t ts =>
          have ih1 := hih g (.head _) (F.atIdx k) t
          have ih2 := ih (k + 1) ts (fun z hz => hih z (.tail _ hz))
          exact ⟨fun h => by rw [typedValShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only; rw [ih1.1 (h g (.head _)), ih2.1 (fun z hz => h z (.tail _ hz))],
                 fun h => by rw [typedValShrFracSumList.eq_def]; dsimp only; rw [ih1.2 (h g (.head _)), ih2.2 (fun z hz => h z (.tail _ hz)), Rat.add_zero]⟩
    have ih := fun k τs => aux k fs τs fun g hg F' τ' => evac_typedValShrFracSum_congr_or_zero krate L₁ L₂ ℓ_phys R F' g τ'
    constructor
    · intro h; rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def]
      have hm : ∀ g ∈ fs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ := fun g hg ℓ h' =>
        h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩)
      cases ovsStripPatterns τ <;> dsimp only <;> try rfl
      all_goals try exact (ih 0 _).1 hm
      all_goals first
        | (cases structFieldSymTys? krate _ _ _ _ _ with | none => rfl | some _ => dsimp only; exact (ih 0 _).1 hm)
        | (split; { cases enumVariantFieldSymTys? krate _ _ _ _ _ _ _ with | none => rfl | some _ => dsimp only; exact (ih 0 _).1 hm }; { rfl })
        | (split; { exact (ih 0 _).1 hm }; { rfl })
        | rfl
    · intro h; rw [typedValShrFracSum.eq_def]
      have hm : ∀ g ∈ fs, ∀ ℓ, g.containsLoan ℓ = true → L₁ ℓ ≠ ℓ_phys := fun g hg ℓ h' =>
        h ℓ (by simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]; exact ⟨g, hg, h'⟩)
      cases ovsStripPatterns τ <;> dsimp only <;> try rfl
      all_goals try exact (ih 0 _).2 hm
      all_goals first
        | (cases structFieldSymTys? krate _ _ _ _ _ with | none => rfl | some _ => dsimp only; exact (ih 0 _).2 hm)
        | (split; { cases enumVariantFieldSymTys? krate _ _ _ _ _ _ _ with | none => rfl | some _ => dsimp only; exact (ih 0 _).2 hm }; { rfl })
        | (split; { exact (ih 0 _).2 hm }; { rfl })
        | rfl
  | _, _, .bot _, _ | _, _, .loanMut _ _, _ | _, _, .ignored _, _ | _, _, .sym _ _, _ | _, _, .symB _ _, _
  | _, _, .bool _, _ | _, _, .int _ _, _ | _, _, .char _, _ | _, _, .fnDef _, _ | _, _, .boxDerefPtr _ _, _
  | _, _, .borrowMut _ _, _ | _, _, .borrowRes _ _, _ | _, _, .borrowFake _, _ | _, _, .loanShr _ _, _ =>
    ⟨fun _ => by rw [typedValShrFracSum.eq_def, typedValShrFracSum.eq_def], fun _ => by rw [typedValShrFracSum.eq_def]⟩
termination_by _ _ v _ => (sizeOf v, 0)

theorem call_rootShrShadowed_evacLoan (krate : Crate) (ownsSnap : LLBC.Loan → Bool)
    (Ω : SymState) (Γ_symB : SymBValEnv) {L L' : LLBC.Loan → LLBC.Loan}
    (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (ℓ_ghost ℓ_new ℓ_root ℓ_phys : LLBC.Loan)
    (complSyms : List SymId)
    (hne_g : ℓ_root ≠ ℓ_ghost) (hne_n : ℓ_root ≠ ℓ_new)
    (hfresh_g : Ω.LoanFresh ℓ_ghost)
    (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false)
    (hsh : RootShrShadowed krate ownsSnap Ω Γ_symB L F_loc F_anon F_abs ℓ_root ℓ_phys complSyms) :
    RootShrShadowed krate ownsSnap Ω (Γ_symB.substLoan ℓ_ghost ℓ_new) L' F_loc F_anon F_abs ℓ_root ℓ_phys complSyms := by
  have howns_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → ownsSnap (L' ℓ) = ownsSnap (L ℓ) := fun ℓ h => by rw [hL_ne ℓ h]
  have howns_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → ownsSnap (L' (if ℓ == ℓ_new then ℓ_ghost else ℓ)) = ownsSnap (L ℓ) :=
    fun ℓ h => by rw [osib_substLoan_loan_eq hL_ghost hL_ne h]
  have hsymB_val_eq : ∀ v : SymVal, v.containsLoan ℓ_ghost = false →
      valSymBShrFracSum ownsSnap (Γ_symB.substLoan ℓ_ghost ℓ_new) L' ℓ_phys v =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v := by
    have hv_gen := call_evac_valShrFracSum_gen ownsSnap ownsSnap ℓ_ghost ℓ_new ℓ_phys howns_ne howns_ren
      (fun ℓ h => by rw [hL_ne ℓ h]) (fun ℓ h => by rw [osib_substLoan_loan_eq hL_ghost hL_ne h])
    intro v hv; induction v using SymVal.ind with
    | symB σ _ =>
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      rw [SymBValEnv.get?_substLoan]; cases hg : Γ_symB.get? σ with | none => rfl | some e =>
        dsimp only [Option.map_some, SymBValEntry.substLoan]
        rw [hv_gen.2 e.fracMap e.valSym (hfr_sb σ e hg).1,
            call_evac_inner_shrFracSum_gen ownsSnap ownsSnap ℓ_ghost ℓ_new ℓ_phys ℓ_phys howns_ren
              (fun ℓ h => by rw [osib_substLoan_loan_eq hL_ghost hL_ne h]) e.inner (hfr_sb σ e hg).2]
    | loanShr ℓ snap ih =>
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
      rw [hL_ne ℓ hv.1.symm]; split; { rfl }; { exact ih hv.2 }
    | box _ ih =>
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact ih (by simpa [SymVal.containsLoan] using hv)
    | borrowMut _ _ ih =>
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      exact ih (by simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hv; exact hv.2)
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      rw [SymVal.containsLoan] at hv; have hm := call_evac_containsLoan_list_false hv
      rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
      suffices ∀ gs : List SymVal, (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
          (∀ g ∈ gs, g.containsLoan ℓ_ghost = false →
            valSymBShrFracSum ownsSnap (Γ_symB.substLoan ℓ_ghost ℓ_new) L' ℓ_phys g = valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys g) →
          valSymBShrFracSumList ownsSnap (Γ_symB.substLoan ℓ_ghost ℓ_new) L' ℓ_phys gs =
            valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys gs from this fs hm ih
      intro gs hgs hih; induction gs with | nil => simp [valSymBShrFracSumList.eq_def] | cons g gs ihg =>
        rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
        rw [hih g (.head _) (hgs g (.head _)), ihg (fun z hz => hgs z (.tail _ hz)) (fun z hz => hih z (.tail _ hz))]
    | _ => rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
  have hsum_add : ∀ {α : Type _} (xs : List α) (f g : α → Rat),
      (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
    intro α xs f g; induction xs with | nil => exact (Rat.add_zero 0).symm | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]; grind
  have hsplit_sym : ∀ (o : LLBC.Loan → Bool) (ΓB : SymBValEnv) (ℓ_v : LLBC.Loan),
      stateShrFracSumSym o krate Ω ΓB F_loc F_anon F_abs ℓ_v complSyms =
        ((Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o id (F_loc p.1) ℓ_v v).sum +
         (Ω.anons.toList.map fun p => valShrFracSum o id (F_anon p.1) ℓ_v p.2).sum +
         (Ω.abs.map fun A => absEntriesShrFracSum o id A.entries (F_abs A.id) ℓ_v).sum) +
        ((Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valSymBShrFracSum o ΓB id ℓ_v v).sum +
         (Ω.anons.toList.map fun p => valSymBShrFracSum o ΓB id ℓ_v p.2).sum +
         (Ω.abs.map fun A => absProjBorrowsShrFracSum krate ΓB id ℓ_v A.entries + absEntriesSymBShrFracSum o ΓB id A.entries (F_abs A.id) ℓ_v).sum +
         complSymsShrFracSum krate ΓB id ℓ_v complSyms) := fun o ΓB ℓ_v => by
    unfold stateShrFracSumSym stateShrFracSumPhys
    have h1 : (Ω.locals.toList.map fun (x, s) => match s with
        | .dead _ => (0 : Rat) | .live v => valShrFracSum o id (F_loc x) ℓ_v v + valSymBShrFracSum o ΓB id ℓ_v v).sum =
        (Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o id (F_loc p.1) ℓ_v v).sum +
        (Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valSymBShrFracSum o ΓB id ℓ_v v).sum := by
      rw [← hsum_add]; congr 1; apply List.map_congr_left; rintro ⟨_, s⟩ _; cases s; { exact (Rat.add_zero 0).symm }; { rfl }
    have h2 : (Ω.anons.toList.map fun (u, v) => valShrFracSum o id (F_anon u) ℓ_v v + valSymBShrFracSum o ΓB id ℓ_v v).sum =
        (Ω.anons.toList.map fun p => valShrFracSum o id (F_anon p.1) ℓ_v p.2).sum +
        (Ω.anons.toList.map fun p => valSymBShrFracSum o ΓB id ℓ_v p.2).sum := hsum_add _ _ _
    have h3 : (Ω.abs.map fun A => absEntriesShrFracSum o id A.entries (F_abs A.id) ℓ_v +
          absProjBorrowsShrFracSum krate ΓB id ℓ_v A.entries + absEntriesSymBShrFracSum o ΓB id A.entries (F_abs A.id) ℓ_v).sum =
        (Ω.abs.map fun A => absEntriesShrFracSum o id A.entries (F_abs A.id) ℓ_v).sum +
        (Ω.abs.map fun A => absProjBorrowsShrFracSum krate ΓB id ℓ_v A.entries + absEntriesSymBShrFracSum o ΓB id A.entries (F_abs A.id) ℓ_v).sum := by
      rw [← hsum_add]; congr 1; apply List.map_congr_left; intro A _; exact Rat.add_assoc _ _ _
    erw [h1, h2, h3]; grind
  have hzero_direct_ghost :
      ((Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F_loc p.1) ℓ_ghost v).sum +
       (Ω.anons.toList.map fun p => valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F_anon p.1) ℓ_ghost p.2).sum +
       (Ω.abs.map fun A => absEntriesShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id A.entries (F_abs A.id) ℓ_ghost).sum) = 0 := by
    have hz_v : ∀ (o : LLBC.Loan → Bool) (F : BorShrFracMap) (v : SymVal), v.containsLoan ℓ_ghost = false →
        valShrFracSum o id F ℓ_ghost v = 0 := fun o F v hv =>
      evac_valShrFracSum_zero_of_all_ne o id ℓ_ghost F v fun ℓ h => by
        intro heq; have hℓ : ℓ = ℓ_ghost := heq; subst hℓ; rw [hv] at h; cases h
    have h1 : (Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F_loc p.1) ℓ_ghost v).sum = 0 :=
      os_rat_sum_eq_zero _ _ fun ⟨x, s⟩ hm => by
        cases s with | dead _ => rfl | live v =>
          exact hz_v _ (F_loc x) v (Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm, hc⟩))
    have h2 : (Ω.anons.toList.map fun p => valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F_anon p.1) ℓ_ghost p.2).sum = 0 :=
      os_rat_sum_eq_zero _ _ fun ⟨u, v⟩ hm =>
        hz_v _ (F_anon u) v (Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm, hc⟩)))
    have h3 : (Ω.abs.map fun A => absEntriesShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id A.entries (F_abs A.id) ℓ_ghost).sum = 0 :=
      os_rat_sum_eq_zero _ _ fun A hA => by
        have hfrA : ∀ e ∈ A.entries, e.containsLoan ℓ_ghost = false := fun e he => Bool.eq_false_iff.mpr fun hc =>
          hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
        suffices haux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
            (∀ e ∈ es, e.containsLoan ℓ_ghost = false) →
            absEntriesShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id es fs ℓ_ghost = 0 from
          haux A.entries (F_abs A.id) hfrA
        intro es; induction es with | nil => intro fs _; cases fs <;> simp [absEntriesShrFracSum] | cons e es ih =>
          intro fs hfr'
          cases fs with | nil => simp [absEntriesShrFracSum] | cons f fs =>
            rw [absEntriesShrFracSum_cons, ih fs (fun g hg => hfr' g (.tail _ hg)), Rat.add_zero]
            have he := hfr' e (.head _)
            cases e with
            | borrowShr ℓ _ =>
              simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at he
              cases f <;> simp [absEntryFracVal, beq_false_of_ne he.symm]
            | borrowMut _ v =>
              (cases f with
              | sub _ =>
                (cases v with | ignored _ => rfl | _ =>
                  exact hz_v _ _ _ (by simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he; exact he.2))
              | _ => cases v <;> rfl)
            | loanShr ℓ snap =>
              simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
              (cases f with
              | sub _ => dsimp only [absEntryFracVal]; split; { rfl }; { exact hz_v _ _ _ he.2 }
              | _ => rfl)
            | _ => cases f <;> rfl
    rw [h1, h2, h3]; simp
  have hzero_symB_new :
      ((Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_new v).sum +
       (Ω.anons.toList.map fun p => valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_new p.2).sum +
       (Ω.abs.map fun A => absProjBorrowsShrFracSum krate (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_new A.entries + absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id A.entries (F_abs A.id) ℓ_new).sum +
       complSymsShrFracSum krate (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_new complSyms) = 0 := by
    have hfr_sb' : ∀ σ e, (Γ_symB.substLoan ℓ_ghost ℓ_new).get? σ = some e →
        e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false := fun σ e hg => by
      rw [SymBValEnv.get?_substLoan, Option.map_eq_some_iff] at hg
      rcases hg with ⟨e₀, hg₀, rfl⟩
      by_cases hgn : ℓ_ghost = ℓ_new
      · subst hgn
        refine ⟨?_, ?_⟩
        · have h0 := (hfr_sb σ e₀ hg₀).1
          suffices ∀ v : SymVal, v.containsLoan ℓ_ghost = false → (v.substLoan ℓ_ghost ℓ_ghost).containsLoan ℓ_ghost = false from
            this e₀.valSym h0
          intro v hv; induction v using SymVal.ind with
          | borrowMut ℓ inner ih =>
            simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv ⊢
            refine ⟨?_, ih hv.2⟩
            by_cases h0 : ℓ = ℓ_ghost
            · exact absurd h0.symm hv.1
            · simp [h0, hv.1]
          | loanShr ℓ snap ih =>
            simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv ⊢
            refine ⟨?_, ih hv.2⟩
            by_cases h0 : ℓ = ℓ_ghost
            · exact absurd h0.symm hv.1
            · simp [h0, hv.1]
          | borrowShr ℓ _ | borrowRes ℓ _ | loanMut ℓ _ =>
            simp only [SymVal.substLoan, SymVal.containsLoan, beq_eq_false_iff_ne] at hv ⊢
            by_cases h : ℓ = ℓ_ghost
            · exact absurd h.symm hv
            · simp [h, hv]
          | box _ ih => simpa [SymVal.substLoan, SymVal.containsLoan] using ih (by simpa [SymVal.containsLoan] using hv)
          | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
            simp only [SymVal.substLoan, SymVal.containsLoan, List.any_eq_false] at hv ⊢
            rintro ⟨g, hg'⟩ _; rw [call_evac_map_attach_fn, List.mem_map] at hg'
            rcases hg' with ⟨f, hf, rfl⟩
            rw [ih f hf (Bool.eq_false_iff.mpr (hv ⟨f, hf⟩ (List.mem_attach _ _)))]; decide
          | _ => simp [SymVal.substLoan, SymVal.containsLoan]
        · have h0 := (hfr_sb σ e₀ hg₀).2
          suffices ∀ s : SymBInnerSnap, s.containsLoan ℓ_ghost = false → (s.substLoan ℓ_ghost ℓ_ghost).containsLoan ℓ_ghost = false from
            this e₀.inner h0
          intro s hs; induction s using SymBInnerSnap.ind with
          | none => rw [SymBInnerSnap.substLoan.eq_def, SymBInnerSnap.containsLoan.eq_def]
          | shr v_in _ sub _ _ _ ih =>
            rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_false_iff] at hs
            rw [SymBInnerSnap.substLoan.eq_def, SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_false_iff]
            refine ⟨?_, ih hs.2⟩
            suffices ∀ v : SymVal, v.containsLoan ℓ_ghost = false → (v.substLoan ℓ_ghost ℓ_ghost).containsLoan ℓ_ghost = false from
              this v_in hs.1
            intro v hv; induction v using SymVal.ind with
            | borrowMut ℓ inner ih' =>
              simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv ⊢
              refine ⟨?_, ih' hv.2⟩
              by_cases h0 : ℓ = ℓ_ghost
              · exact absurd h0.symm hv.1
              · simp [h0, hv.1]
            | loanShr ℓ snap ih' =>
              simp only [SymVal.substLoan, SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv ⊢
              refine ⟨?_, ih' hv.2⟩
              by_cases h0 : ℓ = ℓ_ghost
              · exact absurd h0.symm hv.1
              · simp [h0, hv.1]
            | borrowShr ℓ _ | borrowRes ℓ _ | loanMut ℓ _ =>
              simp only [SymVal.substLoan, SymVal.containsLoan, beq_eq_false_iff_ne] at hv ⊢
              by_cases h : ℓ = ℓ_ghost
              · exact absurd h.symm hv
              · simp [h, hv]
            | box _ ih' => simpa [SymVal.substLoan, SymVal.containsLoan] using ih' (by simpa [SymVal.containsLoan] using hv)
            | tuple fs ih' | variant _ _ _ fs ih' | array _ fs ih' | slice _ fs ih' =>
              simp only [SymVal.substLoan, SymVal.containsLoan, List.any_eq_false] at hv ⊢
              rintro ⟨g, hg'⟩ _; rw [call_evac_map_attach_fn, List.mem_map] at hg'
              rcases hg' with ⟨f, hf, rfl⟩
              rw [ih' f hf (Bool.eq_false_iff.mpr (hv ⟨f, hf⟩ (List.mem_attach _ _)))]; decide
            | _ => simp [SymVal.substLoan, SymVal.containsLoan]
          | fields fs ih =>
            rw [SymBInnerSnap.substLoan.eq_def]; dsimp only
            rw [call_substLoan_map_attach, SymBInnerSnap.containsLoan.eq_def, List.any_eq_false]
            have hm := SymBInnerSnap.containsLoan_fields_false hs
            rintro ⟨g, hg'⟩ _; rw [List.mem_map] at hg'; rcases hg' with ⟨f, hf, rfl⟩
            simp [ih f hf (hm f hf)]
      · exact ⟨osis_substLoan_val_ne_of_ne hgn e₀.valSym, call_evac_inner_containsLoan_substLoan_ne hgn e₀.inner⟩
    have hz_sb_v : ∀ {o} {ΓB : SymBValEnv} {v : SymVal},
        (∀ σ e, ΓB.get? σ = some e → e.valSym.containsLoan ℓ_new = false ∧ e.inner.containsLoan ℓ_new = false) →
        valSymBShrFracSum o ΓB id ℓ_new v = 0 := by
      intro o ΓB v hfr; induction v using SymVal.ind with
      | symB σ _ =>
        rw [valSymBShrFracSum.eq_def]; dsimp only
        cases hg : ΓB.get? σ with | none => rfl | some e =>
          dsimp only
          have h1 := evac_valShrFracSum_zero_of_all_ne o id ℓ_new e.fracMap e.valSym
            (fun ℓ h => by intro heq; have hℓ : ℓ = ℓ_new := heq; subst hℓ; rw [(hfr σ e hg).1] at h; cases h)
          have h2 : e.inner.shrFracSum o id ℓ_new = 0 := by
            suffices haux : ∀ (inn : SymBInnerSnap), inn.containsLoan ℓ_new = false →
                inn.shrFracSum o id ℓ_new = 0 from haux e.inner (hfr σ e hg).2
            intro inn hin; induction inn using SymBInnerSnap.ind with
            | none => rw [SymBInnerSnap.shrFracSum.eq_def]
            | shr v_in F_in sub _ _ _ ih =>
              rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_false_iff] at hin
              rw [SymBInnerSnap.shrFracSum.eq_def]; dsimp only
              rw [evac_valShrFracSum_zero_of_all_ne o id ℓ_new F_in v_in
                (fun ℓ h => by intro heq; have hℓ : ℓ = ℓ_new := heq; subst hℓ; rw [hin.1] at h; cases h), ih hin.2, Rat.add_zero]
            | fields ss ih =>
              rw [SymBInnerSnap.shrFracSum.eq_def]; dsimp only; have hm := SymBInnerSnap.containsLoan_fields_false hin
              clear hin; induction ss with | nil => rw [SymBInnerSnap.shrFracSumList.eq_def] | cons x xs ihx =>
                rw [SymBInnerSnap.shrFracSumList.eq_def]; dsimp only
                rw [ih x (.head _) (hm x (.head _)),
                  ihx (fun z hz => ih z (.tail _ hz)) (fun z hz => hm z (.tail _ hz)), Rat.add_zero]
          rw [h1, h2, Rat.add_zero]
      | loanShr _ _ ih => rw [valSymBShrFracSum.eq_def]; dsimp only; split; { rfl }; { exact ih }
      | box _ ih | borrowMut _ _ ih => rw [valSymBShrFracSum.eq_def]; exact ih
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        rw [valSymBShrFracSum.eq_def]
        suffices ∀ gs : List SymVal, (∀ g ∈ gs, valSymBShrFracSum o ΓB id ℓ_new g = 0) →
            valSymBShrFracSumList o ΓB id ℓ_new gs = 0 from this fs ih
        intro gs hgs; induction gs with | nil => rw [valSymBShrFracSumList.eq_def] | cons g gs ihg =>
          rw [valSymBShrFracSumList.eq_def]; dsimp only
          rw [hgs g (.head _), ihg (fun z hz => hgs z (.tail _ hz)), Rat.add_zero]
      | _ => rw [valSymBShrFracSum.eq_def]
    have hz_ty : ∀ e : SymBValEntry, e.valSym.containsLoan ℓ_new = false → e.inner.containsLoan ℓ_new = false →
        ∀ R, typedValShrFracSum krate id R e.fracMap ℓ_new e.valSym e.origTy + symBInnerFracSum krate id R ℓ_new e = 0 := by
      intro e h1 h2 R
      have ha : typedValShrFracSum krate id R e.fracMap ℓ_new e.valSym e.origTy = 0 :=
        (evac_typedValShrFracSum_congr_or_zero krate id id ℓ_new R e.fracMap e.valSym e.origTy).2
          (fun ℓ hl => by intro heq; have hℓ : ℓ = ℓ_new := heq; subst hℓ; rw [h1] at hl; cases hl)
      have hb : symBInnerFracSum krate id R ℓ_new e = 0 := by
        unfold symBInnerFracSum; generalize e.origTy = τ; generalize e.valSym = v
        clear h1; revert h2; generalize e.inner = inn; intro h2
        induction inn using SymBInnerSnap.ind generalizing v τ with
        | none => rw [symBInnerFracSumCore.eq_def]
        | shr v_in F_in sub _ _ _ ih =>
          rw [SymBInnerSnap.containsLoan.eq_def, Bool.or_eq_false_iff] at h2
          rw [symBInnerFracSumCore.eq_def]; dsimp only; cases ovsStripPatterns τ with
          | ref _ iTy rk =>
            (cases rk with | Mut => rfl | Shared =>
              dsimp only
              rw [(evac_typedValShrFracSum_congr_or_zero krate id id ℓ_new R F_in v_in iTy).2
                (fun ℓ hl => by intro heq; have hℓ : ℓ = ℓ_new := heq; subst hℓ; rw [h2.1] at hl; cases hl),
                ih iTy v_in h2.2, Rat.add_zero])
          | _ => rfl
        | fields ss ih =>
          have hm := SymBInnerSnap.containsLoan_fields_false h2
          have hlist : ∀ fs τs, symBInnerFracSumListCore krate id R ℓ_new ss fs τs = 0 := by
            suffices haux : ∀ (xs : List SymBInnerSnap),
                (∀ x ∈ xs, ∀ v τ, symBInnerFracSumCore krate id R ℓ_new x v τ = 0) →
                ∀ fs τs, symBInnerFracSumListCore krate id R ℓ_new xs fs τs = 0 from
              haux ss (fun x hx v' τ' => ih x hx τ' v' (hm x hx))
            intro xs hxs; induction xs with
            | nil => intro fs τs; cases fs <;> cases τs <;> simp [symBInnerFracSumListCore.eq_def]
            | cons x xs ihx =>
              intro fs τs; cases fs with | nil => cases τs <;> simp [symBInnerFracSumListCore.eq_def] | cons f fs => cases τs with
                | nil => simp [symBInnerFracSumListCore.eq_def] | cons t ts =>
                  rw [symBInnerFracSumListCore.eq_def]; dsimp only
                  rw [hxs x (.head _), ihx (fun z hz => hxs z (.tail _ hz)), Rat.add_zero]
          rw [symBInnerFracSumCore.eq_def]; dsimp only
          cases v with
          | box _ =>
            cases ovsStripPatterns τ with
            | box _ => cases ss with | nil => rfl | cons s ss' => cases ss' with | nil => exact ih s (.head _) _ _ (hm s (.head _)) | cons _ _ => rfl
            | _ => rfl
          | borrowMut _ _ =>
            cases ovsStripPatterns τ with
            | ref _ _ rk =>
              (cases rk with | Shared => rfl | Mut =>
                cases ss with | nil => rfl | cons s ss' => cases ss' with | nil => exact ih s (.head _) _ _ (hm s (.head _)) | cons _ _ => rfl)
            | _ => rfl
          | tuple _ =>
            cases ovsStripPatterns τ with
            | tuple _ => dsimp only; split; { exact hlist _ _ }; { rfl }
            | adt _ _ _ _ _ =>
              dsimp only; (cases structFieldSymTys? krate _ _ _ _ _ with | none => rfl | some _ => dsimp only; split; { exact hlist _ _ }; { rfl })
            | _ => rfl
          | variant _ _ _ _ =>
            cases ovsStripPatterns τ with
            | adt _ _ _ _ _ =>
              dsimp only; split
              · cases enumVariantFieldSymTys? krate _ _ _ _ _ _ _ with | none => rfl | some _ => dsimp only; split; { exact hlist _ _ }; { rfl }
              · rfl
            | _ => rfl
          | array _ _ =>
            cases ovsStripPatterns τ with | array _ _ => dsimp only; split; { exact hlist _ _ }; { rfl } | _ => rfl
          | slice _ _ =>
            cases ovsStripPatterns τ with
            | slice _ | array _ _ => dsimp only; split; { exact hlist _ _ }; { rfl }
            | _ => rfl
          | _ => cases ovsStripPatterns τ <;> rfl
      rw [ha, hb, Rat.add_zero]
    have h1 : (Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_new v).sum = 0 :=
      os_rat_sum_eq_zero _ _ fun ⟨_, s⟩ _ => by cases s with | dead _ => rfl | live v => exact hz_sb_v hfr_sb'
    have h2 : (Ω.anons.toList.map fun p => valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_new p.2).sum = 0 :=
      os_rat_sum_eq_zero _ _ fun ⟨_, _⟩ _ => hz_sb_v hfr_sb'
    have h3 : (Ω.abs.map fun A => absProjBorrowsShrFracSum krate (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_new A.entries +
          absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id A.entries (F_abs A.id) ℓ_new).sum = 0 :=
      os_rat_sum_eq_zero _ _ fun A _ => by
        have ha : absProjBorrowsShrFracSum krate (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_new A.entries = 0 := by
          unfold absProjBorrowsShrFracSum; refine os_rat_sum_eq_zero _ _ fun e _ => ?_
          cases e with
          | projBorrows σ _ R =>
            dsimp only; (cases hg : (Γ_symB.substLoan ℓ_ghost ℓ_new).get? σ with | none => rfl | some entry =>
              exact hz_ty entry (hfr_sb' σ entry hg).1 (hfr_sb' σ entry hg).2 R)
          | _ => rfl
        have hb : absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id A.entries (F_abs A.id) ℓ_new = 0 := by
          generalize F_abs A.id = fs; generalize A.entries = es
          induction es generalizing fs with | nil => cases fs <;> simp [absEntriesSymBShrFracSum] | cons e es ih =>
            cases fs with | nil => simp [absEntriesSymBShrFracSum] | cons f fs =>
              rw [absEntriesSymBShrFracSum_cons, ih fs, Rat.add_zero]
              cases e <;> cases f <;> try rfl
              · cases ‹SymVal› <;> first | rfl | exact hz_sb_v hfr_sb'
              · dsimp only [absEntrySymBShrFracVal]; split; { rfl }; { exact hz_sb_v hfr_sb' }
        rw [ha, hb, Rat.add_zero]
    have h4 : complSymsShrFracSum krate (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_new complSyms = 0 := by
      unfold complSymsShrFracSum; refine os_rat_sum_eq_zero _ _ fun σ _ => ?_
      cases hg : (Γ_symB.substLoan ℓ_ghost ℓ_new).get? σ with | none => rfl | some entry =>
        exact hz_ty entry (hfr_sb' σ entry hg).1 (hfr_sb' σ entry hg).2 [.erased]
    rw [h1, h2, h3, h4]; simp
  have hdir_new_eq :
      ((Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F_loc p.1) ℓ_new v).sum +
       (Ω.anons.toList.map fun p => valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F_anon p.1) ℓ_new p.2).sum +
       (Ω.abs.map fun A => absEntriesShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id A.entries (F_abs A.id) ℓ_new).sum) =
      ((Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id (F_loc p.1) ℓ_new v).sum +
       (Ω.anons.toList.map fun p => valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id (F_anon p.1) ℓ_new p.2).sum +
       (Ω.abs.map fun A => absEntriesShrFracSum (fun ℓ => ownsSnap (L ℓ)) id A.entries (F_abs A.id) ℓ_new).sum) := by
    have hv := call_evac_valShrFracSum_ne (fun ℓ => ownsSnap (L' ℓ)) (fun ℓ => ownsSnap (L ℓ)) ℓ_ghost ℓ_new
      howns_ne (fun _ _ => rfl)
    congr 1
    · congr 1
      · refine os_rat_sum_eq _ _ _ fun ⟨x, s⟩ hm => by cases s with | dead _ => rfl | live v =>
          exact hv (F_loc x) v (Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm, hc⟩))
      · refine os_rat_sum_eq _ _ _ fun ⟨u, v⟩ hm =>
          hv (F_anon u) v (Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm, hc⟩)))
    · refine os_rat_sum_eq _ _ _ fun A hA => by
        have hfrA : ∀ e ∈ A.entries, e.containsLoan ℓ_ghost = false := fun e he => Bool.eq_false_iff.mpr fun hc =>
          hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
        suffices haux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
            (∀ e ∈ es, e.containsLoan ℓ_ghost = false) →
            absEntriesShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id es fs ℓ_new =
            absEntriesShrFracSum (fun ℓ => ownsSnap (L ℓ)) id es fs ℓ_new from
          haux A.entries (F_abs A.id) hfrA
        intro es; induction es with | nil => intro fs _; cases fs <;> simp [absEntriesShrFracSum] | cons e es ih =>
          intro fs hfr'
          cases fs with | nil => simp [absEntriesShrFracSum] | cons f fs =>
            rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_cons, ih fs (fun g hg => hfr' g (.tail _ hg))]
            congr 1; have he := hfr' e (.head _)
            cases e with
            | borrowShr ℓ _ =>
              simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at he
              cases f <;> simp [absEntryFracVal]
            | borrowMut _ v =>
              (cases f with
              | sub _ =>
                (cases v with | ignored _ => rfl | _ =>
                  exact hv _ _ (by simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he; exact he.2))
              | _ => cases v <;> rfl)
            | loanShr ℓ snap =>
              simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
              (cases f with
              | sub _ => dsimp only [absEntryFracVal, id]; simp only [howns_ne _ he.1.symm]; split; { rfl }; { exact hv _ _ he.2 }
              | _ => rfl)
            | _ => cases f <;> rfl
  have hsymB_ghost_eq :
      ((Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_ghost v).sum +
       (Ω.anons.toList.map fun p => valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_ghost p.2).sum +
       (Ω.abs.map fun A => absProjBorrowsShrFracSum krate (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_ghost A.entries + absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id A.entries (F_abs A.id) ℓ_ghost).sum +
       complSymsShrFracSum krate (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_ghost complSyms) =
      ((Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_new v).sum +
       (Ω.anons.toList.map fun p => valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_new p.2).sum +
       (Ω.abs.map fun A => absProjBorrowsShrFracSum krate Γ_symB id ℓ_new A.entries + absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id A.entries (F_abs A.id) ℓ_new).sum +
       complSymsShrFracSum krate Γ_symB id ℓ_new complSyms) := by
    have hmatch_gn : ∀ ℓ, ℓ ≠ ℓ_ghost → ((id (if ℓ == ℓ_new then ℓ_ghost else ℓ) == ℓ_ghost) = (id ℓ == ℓ_new)) := fun ℓ h => by
      by_cases h0 : ℓ = ℓ_new <;> simp [h0, beq_false_of_ne h]
    have h1 : ∀ (F : BorShrFracMap) (v : SymVal), v.containsLoan ℓ_ghost = false →
        valShrFracSum (fun ℓ => ownsSnap (L' ℓ)) id (F.renameLoan ℓ_ghost ℓ_new) ℓ_ghost (v.substLoan ℓ_ghost ℓ_new) =
          valShrFracSum (fun ℓ => ownsSnap (L ℓ)) id F ℓ_new v :=
      call_evac_valShrFracSum_ren (fun ℓ => ownsSnap (L' ℓ)) (fun ℓ => ownsSnap (L ℓ)) ℓ_ghost ℓ_new ℓ_ghost ℓ_new
        howns_ren hmatch_gn
    have hsymB_v : ∀ v : SymVal, v.containsLoan ℓ_ghost = false →
        valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_ghost v =
          valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_new v := by
      intro v hv; induction v using SymVal.ind with
      | symB σ _ =>
        rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
        rw [SymBValEnv.get?_substLoan]; cases hg : Γ_symB.get? σ with | none => rfl | some e =>
          dsimp only [Option.map_some, SymBValEntry.substLoan]
          rw [h1 e.fracMap e.valSym (hfr_sb σ e hg).1,
            call_evac_inner_shrFracSum_gen (fun ℓ => ownsSnap (L' ℓ)) (fun ℓ => ownsSnap (L ℓ)) ℓ_ghost ℓ_new ℓ_ghost ℓ_new
              howns_ren hmatch_gn e.inner (hfr_sb σ e hg).2]
      | loanShr ℓ snap ih =>
        simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
        rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only [id]
        simp only [howns_ne ℓ hv.1.symm]; split; { rfl }; { exact ih hv.2 }
      | box _ ih =>
        rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact ih (by simpa [SymVal.containsLoan] using hv)
      | borrowMut _ _ ih =>
        rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
        exact ih (by simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hv; exact hv.2)
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        rw [SymVal.containsLoan] at hv; have hm := call_evac_containsLoan_list_false hv
        rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
        suffices ∀ gs : List SymVal, (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
            (∀ g ∈ gs, g.containsLoan ℓ_ghost = false →
              valSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_ghost g =
                valSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_new g) →
            valSymBShrFracSumList (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_ghost gs =
              valSymBShrFracSumList (fun ℓ => ownsSnap (L ℓ)) Γ_symB id ℓ_new gs from this fs hm ih
        intro gs hgs hih; induction gs with | nil => simp [valSymBShrFracSumList.eq_def] | cons g gs ihg =>
          rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
          rw [hih g (.head _) (hgs g (.head _)), ihg (fun z hz => hgs z (.tail _ hz)) (fun z hz => hih z (.tail _ hz))]
      | _ => rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    have hty_eq : ∀ e : SymBValEntry, e.valSym.containsLoan ℓ_ghost = false → e.inner.containsLoan ℓ_ghost = false →
        ∀ R, typedValShrFracSum krate id R (e.substLoan ℓ_ghost ℓ_new).fracMap ℓ_ghost (e.substLoan ℓ_ghost ℓ_new).valSym e.origTy =
          typedValShrFracSum krate id R e.fracMap ℓ_new e.valSym e.origTy ∧
          symBInnerFracSum krate id R ℓ_ghost (e.substLoan ℓ_ghost ℓ_new) = symBInnerFracSum krate id R ℓ_new e := by
      intro e h_v h_i R
      refine ⟨?_, ?_⟩
      · exact call_evac_typedValShrFracSum_gen krate (L₀ := id) (L₀' := id) ℓ_ghost ℓ_new ℓ_ghost ℓ_new
          hmatch_gn R e.fracMap e.valSym e.origTy h_v
      · exact call_evac_symBInnerFracSumCore_gen krate (L₀ := id) (L₀' := id) ℓ_ghost ℓ_new ℓ_ghost ℓ_new
          hmatch_gn R e.inner e.valSym e.origTy h_i
    congr 1
    · congr 1
      · congr 1
        · refine os_rat_sum_eq _ _ _ fun ⟨x, s⟩ hm => by cases s with | dead _ => rfl | live v =>
            exact hsymB_v v (Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm, hc⟩))
        · refine os_rat_sum_eq _ _ _ fun ⟨u, v⟩ hm =>
            hsymB_v v (Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm, hc⟩)))
      · refine os_rat_sum_eq _ _ _ fun A hA => ?_
        have hfrA : ∀ e ∈ A.entries, e.containsLoan ℓ_ghost = false := fun e he => Bool.eq_false_iff.mpr fun hc =>
          hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
        have hpb : absProjBorrowsShrFracSum krate (Γ_symB.substLoan ℓ_ghost ℓ_new) id ℓ_ghost A.entries =
            absProjBorrowsShrFracSum krate Γ_symB id ℓ_new A.entries := by
          unfold absProjBorrowsShrFracSum; congr 1; apply List.map_congr_left; intro e _
          cases e with
          | projBorrows σ _ R =>
            dsimp only; rw [SymBValEnv.get?_substLoan]
            (cases hg : Γ_symB.get? σ with | none => rfl | some entry =>
              dsimp only [Option.map_some]
              have ht := hty_eq entry (hfr_sb σ entry hg).1 (hfr_sb σ entry hg).2 R
              dsimp only [SymBValEntry.substLoan] at ht ⊢
              rw [ht.1, ht.2])
          | _ => rfl
        have hsb_e : absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id A.entries (F_abs A.id) ℓ_ghost =
            absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id A.entries (F_abs A.id) ℓ_new := by
          suffices haux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
              (∀ e ∈ es, e.containsLoan ℓ_ghost = false) →
              absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L' ℓ)) (Γ_symB.substLoan ℓ_ghost ℓ_new) id es fs ℓ_ghost =
              absEntriesSymBShrFracSum (fun ℓ => ownsSnap (L ℓ)) Γ_symB id es fs ℓ_new from
            haux A.entries (F_abs A.id) hfrA
          intro es; induction es with | nil => intro fs _; cases fs <;> simp [absEntriesSymBShrFracSum] | cons e es ih =>
            intro fs hfr'
            cases fs with | nil => simp [absEntriesSymBShrFracSum] | cons f fs =>
              rw [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_cons, ih fs (fun g hg => hfr' g (.tail _ hg))]
              congr 1; have he := hfr' e (.head _)
              cases e with
              | borrowMut _ v =>
                (cases f with
                | sub _ =>
                  (cases v with | ignored _ => rfl | _ =>
                    dsimp only [absEntrySymBShrFracVal]
                    exact hsymB_v _ (by simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he; exact he.2))
                | _ => cases v <;> rfl)
              | loanShr ℓ snap =>
                simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
                (cases f with
                | sub _ => dsimp only [absEntrySymBShrFracVal, id]; simp only [howns_ne _ he.1.symm]; split; { rfl }; { exact hsymB_v _ he.2 }
                | _ => rfl)
              | _ => cases f <;> rfl
        rw [hpb, hsb_e]
    · unfold complSymsShrFracSum; congr 1; apply List.map_congr_left; intro σ _
      rw [SymBValEnv.get?_substLoan]; cases hg : Γ_symB.get? σ with | none => rfl | some entry =>
        dsimp only [Option.map_some]
        have ht := hty_eq entry (hfr_sb σ entry hg).1 (hfr_sb σ entry hg).2 [.erased]
        dsimp only [SymBValEntry.substLoan] at ht ⊢
        rw [ht.1, ht.2]
  have hsum_sym_le_new : ∀ (ℓ_t : LLBC.Loan), (ℓ_t = ℓ_ghost ∨ ℓ_t = ℓ_new) →
      stateShrFracSumSym (fun ℓ => ownsSnap (L' ℓ)) krate Ω (Γ_symB.substLoan ℓ_ghost ℓ_new)
        F_loc F_anon F_abs ℓ_t complSyms ≤
      stateShrFracSumSym (fun ℓ => ownsSnap (L ℓ)) krate Ω Γ_symB F_loc F_anon F_abs ℓ_new complSyms := by
    intro ℓ_t ht
    have hnn_dir : ∀ o ℓ_v, 0 ≤ ((Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valShrFracSum o id (F_loc p.1) ℓ_v v).sum +
        (Ω.anons.toList.map fun p => valShrFracSum o id (F_anon p.1) ℓ_v p.2).sum +
        (Ω.abs.map fun A => absEntriesShrFracSum o id A.entries (F_abs A.id) ℓ_v).sum) := fun o ℓ_v =>
      Rat.add_nonneg (Rat.add_nonneg
        (os_rat_sum_nonneg _ _ fun ⟨_, s⟩ _ => by cases s; { exact Rat.le_refl }; { exact valShrFracSum_nonneg o id ℓ_v _ _ })
        (os_rat_sum_nonneg _ _ fun ⟨_, _⟩ _ => valShrFracSum_nonneg o id ℓ_v _ _))
        (os_rat_sum_nonneg _ _ fun _ _ => absEntriesShrFracSum_nonneg o id ℓ_v _ _)
    have hnn_sym : ∀ o ΓB ℓ_v, 0 ≤ ((Ω.locals.toList.map fun p => match p.2 with | .dead _ => (0 : Rat) | .live v => valSymBShrFracSum o ΓB id ℓ_v v).sum +
        (Ω.anons.toList.map fun p => valSymBShrFracSum o ΓB id ℓ_v p.2).sum +
        (Ω.abs.map fun A => absProjBorrowsShrFracSum krate ΓB id ℓ_v A.entries + absEntriesSymBShrFracSum o ΓB id A.entries (F_abs A.id) ℓ_v).sum +
        complSymsShrFracSum krate ΓB id ℓ_v complSyms) := fun o ΓB ℓ_v =>
      Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg
        (os_rat_sum_nonneg _ _ fun ⟨_, s⟩ _ => by cases s; { exact Rat.le_refl }; { exact valSymBShrFracSum_nonneg o ΓB id ℓ_v _ })
        (os_rat_sum_nonneg _ _ fun ⟨_, _⟩ _ => valSymBShrFracSum_nonneg o ΓB id ℓ_v _))
        (os_rat_sum_nonneg _ _ fun A _ => Rat.add_nonneg (by
          unfold absProjBorrowsShrFracSum; refine os_rat_sum_nonneg _ _ fun e _ => ?_
          cases e with
          | projBorrows σ _ R =>
            dsimp only; (cases ΓB.get? σ with | none => exact Rat.le_refl | some _ =>
              exact Rat.add_nonneg (typedValShrFracSum_nonneg krate id R ℓ_v _ _ _) (symBInnerFracSum_nonneg krate id R ℓ_v _))
          | _ => exact Rat.le_refl) (absEntriesSymBShrFracSum_nonneg o ΓB id ℓ_v _ _)))
        (by unfold complSymsShrFracSum; refine os_rat_sum_nonneg _ _ fun σ _ => ?_
            cases ΓB.get? σ with | none => exact Rat.le_refl | some _ =>
              exact Rat.add_nonneg (typedValShrFracSum_nonneg krate id [.erased] ℓ_v _ _ _) (symBInnerFracSum_nonneg krate id [.erased] ℓ_v _))
    rcases ht with rfl | rfl
    · rw [hsplit_sym (fun ℓ => ownsSnap (L' ℓ)) _ ℓ_t, hsplit_sym (fun ℓ => ownsSnap (L ℓ)) Γ_symB ℓ_new,
        hzero_direct_ghost, Rat.zero_add, hsymB_ghost_eq]
      have h0 := hnn_dir (fun ℓ => ownsSnap (L ℓ)) ℓ_new; grind
    · rw [hsplit_sym (fun ℓ => ownsSnap (L' ℓ)) _ ℓ_t, hsplit_sym (fun ℓ => ownsSnap (L ℓ)) Γ_symB ℓ_t,
        hdir_new_eq, hzero_symB_new, Rat.add_zero]
      have h0 := hnn_sym (fun ℓ => ownsSnap (L ℓ)) Γ_symB ℓ_t; grind
  have hres_ghost_eq : stateResOnlyFracSum (fun ℓ => ownsSnap (L' ℓ)) Ω id F_loc F_anon F_abs ℓ_ghost = 0 := by
    have hz_r : ∀ (o : LLBC.Loan → Bool) (F : BorShrFracMap) (v : SymVal), v.containsLoan ℓ_ghost = false →
        valResFracSum o id F ℓ_ghost v = 0 := fun o F v hv => by
      induction v using SymVal.ind generalizing F with
      | borrowRes ℓ _ =>
        simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hv
        rw [valResFracSum.eq_def]; simp [beq_false_of_ne hv.symm]
      | loanShr ℓ snap ih =>
        simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hv
        rw [valResFracSum.eq_def]; dsimp only; split; { rfl }; { exact ih F.atInner hv.2 }
      | box _ ih =>
        rw [valResFracSum.eq_def]; exact ih F.atInner (by simpa [SymVal.containsLoan] using hv)
      | borrowMut _ _ ih =>
        rw [valResFracSum.eq_def]
        exact ih F.atInner (by simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hv; exact hv.2)
      | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
        rw [SymVal.containsLoan] at hv; have hm := call_evac_containsLoan_list_false hv
        rw [valResFracSum.eq_def]
        suffices ∀ (k : Nat) (gs : List SymVal), (∀ g ∈ gs, ∀ F', g.containsLoan ℓ_ghost = false → valResFracSum o id F' ℓ_ghost g = 0) →
            (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) → valResFracSumList o id F ℓ_ghost k gs = 0 from this 0 fs ih hm
        intro k gs hih hgs; induction gs generalizing k with
        | nil => rw [valResFracSumList.eq_def]
        | cons g gs ihg =>
          rw [valResFracSumList.eq_def]; dsimp only
          rw [hih g (.head _) (F.atIdx k) (hgs g (.head _)),
            ihg (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hgs z (.tail _ hz)), Rat.add_zero]
      | _ => rw [valResFracSum.eq_def]
    unfold stateResOnlyFracSum
    rw [os_rat_sum_eq_zero Ω.locals.toList _ fun ⟨x, s⟩ hm => by
        cases s with | dead _ => rfl | live v =>
          exact hz_r _ (F_loc x) v (Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mpr hm, hc⟩)),
      os_rat_sum_eq_zero Ω.anons.toList _ fun ⟨u, v⟩ hm =>
        hz_r _ (F_anon u) v (Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm, hc⟩))),
      os_rat_sum_eq_zero Ω.abs _ fun A hA => by
        have hfrA : ∀ e ∈ A.entries, e.containsLoan ℓ_ghost = false := fun e he => Bool.eq_false_iff.mpr fun hc =>
          hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
        suffices haux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
            (∀ e ∈ es, e.containsLoan ℓ_ghost = false) →
            absEntriesResFracSum (fun ℓ => ownsSnap (L' ℓ)) id es fs ℓ_ghost = 0 from
          haux A.entries (F_abs A.id) hfrA
        intro es; induction es with | nil => intro fs _; cases fs <;> simp [absEntriesResFracSum] | cons e es ih =>
          intro fs hfr'
          cases fs with | nil => simp [absEntriesResFracSum] | cons f fs =>
            rw [absEntriesResFracSum_cons, ih fs (fun g hg => hfr' g (.tail _ hg)), Rat.add_zero]
            have he := hfr' e (.head _)
            cases e with
            | borrowMut _ v =>
              (cases f with
              | sub _ =>
                (cases v with | ignored _ => rfl | _ =>
                  dsimp only [absEntryResFracVal]
                  exact hz_r _ _ _ (by simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he; exact he.2))
              | _ => cases v <;> rfl)
            | loanShr ℓ snap =>
              simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he
              (cases f with
              | sub _ => dsimp only [absEntryResFracVal]; split; { rfl }; { exact hz_r _ _ _ he.2 }
              | _ => rfl)
            | _ => cases f <;> rfl]
    simp
  obtain ⟨⟨hl, ha, hab, hcp⟩, ⟨hs, hr⟩⟩ := hsh
  refine ⟨⟨fun x v hx => ?_, fun u v hu => ?_, fun A hA => ?_, ?_⟩, ⟨fun ℓ_v hne_r hL => ?_, fun ℓ_v hne_r hL => ?_⟩⟩
  · rw [hsymB_val_eq v (Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inl ⟨x, v, hx, hc⟩))]; exact hl x v hx
  · rw [hsymB_val_eq v (Bool.eq_false_iff.mpr fun hc => hfresh_g (Or.inr (Or.inl ⟨u, v, hu, hc⟩)))]; exact ha u v hu
  · have hfrA : ∀ e ∈ A.entries, e.containsLoan ℓ_ghost = false := fun e he => Bool.eq_false_iff.mpr fun hc =>
      hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
    have hpb : absProjBorrowsShrFracSum krate (Γ_symB.substLoan ℓ_ghost ℓ_new) L' ℓ_phys A.entries =
        absProjBorrowsShrFracSum krate Γ_symB L ℓ_phys A.entries := by
      unfold absProjBorrowsShrFracSum; congr 1; apply List.map_congr_left; intro e _
      cases e with
      | projBorrows σ _ R =>
        dsimp only; rw [SymBValEnv.get?_substLoan]
        (cases hg : Γ_symB.get? σ with | none => rfl | some entry =>
          dsimp only [Option.map_some]
          have h1 := call_evac_typedValShrFracSum_gen krate (L₀ := L) (L₀' := L') ℓ_ghost ℓ_new ℓ_phys ℓ_phys
            (fun ℓ h => by rw [osib_substLoan_loan_eq hL_ghost hL_ne h]) R entry.fracMap entry.valSym entry.origTy (hfr_sb σ entry hg).1
          have h2 : symBInnerFracSum krate L' R ℓ_phys (entry.substLoan ℓ_ghost ℓ_new) = symBInnerFracSum krate L R ℓ_phys entry := by
            unfold symBInnerFracSum; dsimp only [SymBValEntry.substLoan]
            exact call_evac_symBInnerFracSumCore_gen krate (L₀ := L) (L₀' := L') ℓ_ghost ℓ_new ℓ_phys ℓ_phys
              (fun ℓ h => by rw [osib_substLoan_loan_eq hL_ghost hL_ne h]) R entry.inner entry.valSym entry.origTy (hfr_sb σ entry hg).2
          dsimp only [SymBValEntry.substLoan] at h2 ⊢; rw [h1, h2])
      | _ => rfl
    have hsb_e : absEntriesSymBShrFracSum ownsSnap (Γ_symB.substLoan ℓ_ghost ℓ_new) L' A.entries (F_abs A.id) ℓ_phys =
        absEntriesSymBShrFracSum ownsSnap Γ_symB L A.entries (F_abs A.id) ℓ_phys := by
      suffices haux : ∀ (es : List AbsProjEntry) (fs : List AbsEntryFrac),
          (∀ e ∈ es, e.containsLoan ℓ_ghost = false) →
          absEntriesSymBShrFracSum ownsSnap (Γ_symB.substLoan ℓ_ghost ℓ_new) L' es fs ℓ_phys =
          absEntriesSymBShrFracSum ownsSnap Γ_symB L es fs ℓ_phys from
        haux A.entries (F_abs A.id) hfrA
      intro es; induction es with | nil => intro fs _; cases fs <;> simp [absEntriesSymBShrFracSum] | cons e es ih =>
        intro fs hfr'
        cases fs with | nil => simp [absEntriesSymBShrFracSum] | cons f fs =>
          rw [absEntriesSymBShrFracSum_cons, absEntriesSymBShrFracSum_cons, ih fs (fun g hg => hfr' g (.tail _ hg))]
          congr 1; have he := hfr' e (.head _)
          cases e with
          | borrowMut _ v =>
            (cases f with
            | sub _ =>
              (cases v with | ignored _ => rfl | _ =>
                dsimp only [absEntrySymBShrFracVal]
                exact hsymB_val_eq _ (by simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he; exact he.2))
            | _ => cases v <;> rfl)
          | loanShr ℓ snap =>
            simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he
            (cases f with
            | sub _ => dsimp only [absEntrySymBShrFracVal]; simp only [hL_ne _ he.1.symm]; split; { rfl }; { exact hsymB_val_eq _ he.2 }
            | _ => rfl)
          | _ => cases f <;> rfl
    rw [hpb, hsb_e]; exact hab A hA
  · have hcomp_eq : complSymsShrFracSum krate (Γ_symB.substLoan ℓ_ghost ℓ_new) L' ℓ_phys complSyms =
        complSymsShrFracSum krate Γ_symB L ℓ_phys complSyms := by
      unfold complSymsShrFracSum; congr 1; apply List.map_congr_left; intro σ _
      rw [SymBValEnv.get?_substLoan]; cases hg : Γ_symB.get? σ with | none => rfl | some entry =>
        dsimp only [Option.map_some]
        have h1 := call_evac_typedValShrFracSum_gen krate (L₀ := L) (L₀' := L') ℓ_ghost ℓ_new ℓ_phys ℓ_phys
          (fun ℓ h => by rw [osib_substLoan_loan_eq hL_ghost hL_ne h]) [.erased] entry.fracMap entry.valSym entry.origTy (hfr_sb σ entry hg).1
        have h2 : symBInnerFracSum krate L' [.erased] ℓ_phys (entry.substLoan ℓ_ghost ℓ_new) = symBInnerFracSum krate L [.erased] ℓ_phys entry := by
          unfold symBInnerFracSum; dsimp only [SymBValEntry.substLoan]
          exact call_evac_symBInnerFracSumCore_gen krate (L₀ := L) (L₀' := L') ℓ_ghost ℓ_new ℓ_phys ℓ_phys
            (fun ℓ h => by rw [osib_substLoan_loan_eq hL_ghost hL_ne h]) [.erased] entry.inner entry.valSym entry.origTy (hfr_sb σ entry hg).2
        dsimp only [SymBValEntry.substLoan] at h2 ⊢; rw [h1, h2]
    rw [hcomp_eq]; exact hcp
  · by_cases hg : ℓ_v = ℓ_ghost
    · have hL' : L ℓ_new = ℓ_phys := by rwa [hg, hL_ghost] at hL
      rcases hs ℓ_new hne_n.symm hL' with hz0 | hbr
      · left; have hle := hsum_sym_le_new ℓ_ghost (Or.inl rfl)
        have hnn := stateShrFracSumSym_nonneg (fun ℓ => ownsSnap (L' ℓ)) krate Ω (Γ_symB.substLoan ℓ_ghost ℓ_new) F_loc F_anon F_abs ℓ_ghost complSyms
        rw [hg]; grind
      · exact Or.inr hbr
    · by_cases hn : ℓ_v = ℓ_new
      · have hL' : L ℓ_new = ℓ_phys := by rwa [hn, hL_ne ℓ_new (hn ▸ hg)] at hL
        rcases hs ℓ_new hne_n.symm hL' with hz0 | hbr
        · left; have hle := hsum_sym_le_new ℓ_new (Or.inr rfl)
          have hnn := stateShrFracSumSym_nonneg (fun ℓ => ownsSnap (L' ℓ)) krate Ω (Γ_symB.substLoan ℓ_ghost ℓ_new) F_loc F_anon F_abs ℓ_new complSyms
          rw [hn]; grind
        · exact Or.inr hbr
      · rw [hL_ne ℓ_v hg] at hL
        rw [call_stateShrFracSumSym_evacLoan (fun ℓ => ownsSnap (L' ℓ)) (fun ℓ => ownsSnap (L ℓ))
          krate Ω Γ_symB F_loc F_anon F_abs ℓ_ghost ℓ_new ℓ_v complSyms hg hn hfresh_g hfr_sb
          howns_ne howns_ren]
        exact hs ℓ_v hne_r hL
  · by_cases hg : ℓ_v = ℓ_ghost
    · rw [hg]; exact hres_ghost_eq
    · rw [hL_ne ℓ_v hg] at hL
      rw [call_stateResOnlyFracSum_evacLoan_gen (L₀ := id) (L₀' := id) (fun ℓ => ownsSnap (L' ℓ)) (fun ℓ => ownsSnap (L ℓ))
        Ω F_loc F_anon F_abs ℓ_ghost ℓ_v hfresh_g howns_ne (fun _ _ => rfl)]
      exact hr ℓ_v hne_r hL

theorem call_valSymBShrFracSum_evacLoan_gen (ownsSnap : LLBC.Loan → Bool)
    (Γ_symB : SymBValEnv) {L L' : LLBC.Loan → LLBC.Loan}
    (ℓ_ghost ℓ_new ℓ_phys : LLBC.Loan)
    (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false) :
    ∀ v : SymVal, v.containsLoan ℓ_ghost = false →
      valSymBShrFracSum ownsSnap (Γ_symB.substLoan ℓ_ghost ℓ_new) L' ℓ_phys v =
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys v := by
  have howns_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → ownsSnap (L' ℓ) = ownsSnap (L ℓ) := fun ℓ h => by rw [hL_ne ℓ h]
  have howns_ren : ∀ ℓ, ℓ ≠ ℓ_ghost → ownsSnap (L' (if ℓ == ℓ_new then ℓ_ghost else ℓ)) = ownsSnap (L ℓ) :=
    fun ℓ h => by rw [osib_substLoan_loan_eq hL_ghost hL_ne h]
  have hv_gen := call_evac_valShrFracSum_gen ownsSnap ownsSnap ℓ_ghost ℓ_new ℓ_phys howns_ne howns_ren
    (fun ℓ h => by rw [hL_ne ℓ h]) (fun ℓ h => by rw [osib_substLoan_loan_eq hL_ghost hL_ne h])
  intro v hv; induction v using SymVal.ind with
  | symB σ _ =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    rw [SymBValEnv.get?_substLoan]; cases hg : Γ_symB.get? σ with | none => rfl | some e =>
      dsimp only [Option.map_some, SymBValEntry.substLoan]
      rw [hv_gen.2 e.fracMap e.valSym (hfr_sb σ e hg).1,
          call_evac_inner_shrFracSum_gen ownsSnap ownsSnap ℓ_ghost ℓ_new ℓ_phys ℓ_phys howns_ren
            (fun ℓ h => by rw [osib_substLoan_loan_eq hL_ghost hL_ne h]) e.inner (hfr_sb σ e hg).2]
  | loanShr ℓ snap ih =>
    simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hv
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; dsimp only
    rw [hL_ne ℓ hv.1.symm]; split; { rfl }; { exact ih hv.2 }
  | box _ ih =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]; exact ih (by simpa [SymVal.containsLoan] using hv)
  | borrowMut _ _ ih =>
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    exact ih (by simp only [SymVal.containsLoan, Bool.or_eq_false_iff] at hv; exact hv.2)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.containsLoan] at hv; have hm := call_evac_containsLoan_list_false hv
    rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]
    suffices ∀ gs : List SymVal, (∀ g ∈ gs, g.containsLoan ℓ_ghost = false) →
        (∀ g ∈ gs, g.containsLoan ℓ_ghost = false →
          valSymBShrFracSum ownsSnap (Γ_symB.substLoan ℓ_ghost ℓ_new) L' ℓ_phys g = valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys g) →
        valSymBShrFracSumList ownsSnap (Γ_symB.substLoan ℓ_ghost ℓ_new) L' ℓ_phys gs =
          valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys gs from this fs hm ih
    intro gs hgs hih; induction gs with | nil => simp [valSymBShrFracSumList.eq_def] | cons g gs ihg =>
      rw [valSymBShrFracSumList.eq_def, valSymBShrFracSumList.eq_def]; dsimp only
      rw [hih g (.head _) (hgs g (.head _)), ihg (fun z hz => hgs z (.tail _ hz)) (fun z hz => hih z (.tail _ hz))]
  | _ => rw [valSymBShrFracSum.eq_def, valSymBShrFracSum.eq_def]

mutual
  theorem call_ownValLoanFrac_evacLoan_symB (env : HiTypeEnv T GF Eff pc)
      {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (ℓ_ghost ℓ_new : LLBC.Loan)
      (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
      (hfr_sb : ∀ σ e, Γ_symB.get? σ = some e →
        e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false) :
      ∀ (F : BorShrFracMap) (v_sym : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v_sym.containsLoan ℓ_ghost = false →
        OwnValLoanFrac env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F v_sym τ v_llbc ⊣⊢@{IProp GF}
          OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc
    | F, .bool _, τ, v_llbc, _ | F, .int _ _, τ, v_llbc, _ | F, .char _, τ, v_llbc, _
    | F, .fnDef _, τ, v_llbc, _ | F, .boxDerefPtr _ _, τ, v_llbc, _ | F, .bot _, τ, v_llbc, _
    | F, .borrowFake _, τ, v_llbc, _ | F, .sym _ _, τ, v_llbc, _ | F, .ignored _, τ, v_llbc, _ =>
      OwnValLoanFrac_congr_ctx env γt (fun _ h => by simp [SymVal.containsLoan] at h) (fun _ _ => rfl)
        (fun _ h => by simp [SymVal.containsSymB] at h) (fun _ _ h _ => by simp [SymVal.containsSymB] at h)
        (fun _ h => by simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at h) (fun _ _ => rfl)
    | F, .loanMut ℓ _, τ, v_llbc, hfr => by
      simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfr
      exact OwnValLoanFrac_congr_ctx env γt
        (fun ℓ' h => by simp only [SymVal.containsLoan, beq_iff_eq] at h; subst h; exact hL_ne ℓ' hfr.symm)
        (fun _ _ => rfl) (fun _ h => by simp [SymVal.containsSymB] at h)
        (fun _ _ h _ => by simp [SymVal.containsSymB] at h)
        (fun _ h => by simp [SymVal.containsLoanShr, SymVal.containsBorrowShrRes] at h) (fun _ _ => rfl)
    | F, .borrowShr ℓ _, τ, v_llbc, hfr | F, .borrowRes ℓ _, τ, v_llbc, hfr => by
      simp only [SymVal.containsLoan, beq_eq_false_iff_ne] at hfr
      exact OwnValLoanFrac_congr_ctx env γt
        (fun ℓ' h => by simp only [SymVal.containsLoan, beq_iff_eq] at h; subst h; exact hL_ne ℓ' hfr.symm)
        (fun _ _ => rfl) (fun _ h => by simp [SymVal.containsSymB] at h)
        (fun _ _ h _ => by simp [SymVal.containsSymB] at h)
        (fun ℓ' h => by
          rcases h with h1 | h1 <;> simp only [SymVal.containsLoanShr, SymVal.containsBorrowShrRes, beq_iff_eq] at h1
          · cases h1
          · subst h1; rw [hL_ne ℓ' hfr.symm]) (fun _ _ => rfl)
    | F, .symB σ τ_b, τ, v_llbc, _ => by
      have hsub_no : ∀ (v : SymVal), v.hasNoSymB = true → (v.substLoan ℓ_ghost ℓ_new).hasNoSymB = true := by
        intro v; induction v using SymVal.ind with
        | symB _ _ => intro h; simp [SymVal.hasNoSymB] at h
        | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
          intro h; simpa [SymVal.substLoan, SymVal.hasNoSymB] using ih (by simpa [SymVal.hasNoSymB] using h)
        | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
          intro h
          rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false] at h
          rw [SymVal.substLoan.eq_def]; simp only [call_evac_map_attach_fn]
          rw [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false]
          intro ⟨u, hu⟩ _; rw [List.mem_map] at hu; rcases hu with ⟨f, hf, rfl⟩
          have hf_no : f.hasNoSymB = true := by
            cases hf0 : f.hasNoSymB with | true => rfl | false =>
              have := h ⟨f, hf⟩ (List.mem_attach _ _); simp [hf0] at this
          simp [ih f hf hf_no]
        | _ => intro _; simp [SymVal.substLoan, SymVal.hasNoSymB]
      refine (OwnValLoanFrac_symB_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F σ τ_b τ v_llbc).trans ?_
      refine .trans ?_ (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ τ_b τ v_llbc).symm
      rw [SymBValEnv.get?_substLoan]
      isplit <;> iintro ⟨%e, %hg, Hval, Hin⟩
      · rcases Option.map_eq_some_iff.mp hg with ⟨e₀, hg₀, rfl⟩
        iexists e₀; isplitr; · { ipureintro; exact hg₀ }
        irevert Hval Hin; dsimp only [SymBValEntry.substLoan]; iintro Hval Hin
        have hfg := hfr_sb σ e₀ hg₀
        have hno' := hsub_no e₀.valSym e₀.noSymB
        have hstep := (ownValLoanFracCore_congr_ctx env
          (L₁ := L') (L₂ := L') (Γ₁ := Γ) (Γ₂ := Γ)
          (Γ_symB₁ := Γ_symB.substLoan ℓ_ghost ℓ_new) (Γ_symB₂ := Γ_symB) (S₁ := S) (S₂ := S)
          γt false (F₁ := e₀.fracMap.renameLoan ℓ_ghost ℓ_new) (F₂ := e₀.fracMap.renameLoan ℓ_ghost ℓ_new)
          (v_sym := e₀.valSym.substLoan ℓ_ghost ℓ_new) (τ := τ) (v_llbc := v_llbc)
          (fun _ _ => rfl) (fun _ _ => rfl)
          (fun σ' hs => False.elim (by have hc := call_evac_containsSymB_false_of_hasNoSymB _ hno' σ'; rw [hc] at hs; cases hs))
          (fun σ' _ hs _ => False.elim (by have hc := call_evac_containsSymB_false_of_hasNoSymB _ hno' σ'; rw [hc] at hs; cases hs))
          (fun _ _ => rfl) (fun _ _ => rfl)).trans
          (ownValLoanFracCore_substLoan env Γ Γ_symB S γt false (F := e₀.fracMap)
            (F' := e₀.fracMap.renameLoan ℓ_ghost ℓ_new) e₀.valSym τ v_llbc ℓ_ghost ℓ_new hL_ghost hL_ne hfg.1
            (fun σ' _ hs _ => False.elim (by have hc := call_evac_containsSymB_false_of_hasNoSymB e₀.valSym e₀.noSymB σ'; rw [hc] at hs; cases hs))
            fun p ℓ hne => by by_cases h0 : ℓ = ℓ_new <;> simp [h0, beq_false_of_ne hne])
        isplitl [Hval]
        · iapply hstep.mp; iexact Hval
        · iapply (OwnSymBInner_substLoan env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne
            e₀.inner e₀.valSym e₀.origTy hfg.2).mp
          iapply (OwnSymBInner_congr_ctx env (L₁ := L') (L₂ := L') (Γ₁ := Γ) (Γ₂ := Γ)
            (Γ_symB₁ := Γ_symB.substLoan ℓ_ghost ℓ_new) (Γ_symB₂ := Γ_symB) (S₁ := S) (S₂ := S) γt
            (e₀.inner.substLoan ℓ_ghost ℓ_new) (e₀.valSym.substLoan ℓ_ghost ℓ_new) e₀.origTy
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).mp
          iexact Hin
      · iexists e.substLoan ℓ_ghost ℓ_new; isplitr; · { ipureintro; simp [hg] }
        dsimp only [SymBValEntry.substLoan]
        have hfg := hfr_sb σ e hg
        have hno' := hsub_no e.valSym e.noSymB
        have hstep := (ownValLoanFracCore_congr_ctx env
          (L₁ := L') (L₂ := L') (Γ₁ := Γ) (Γ₂ := Γ)
          (Γ_symB₁ := Γ_symB.substLoan ℓ_ghost ℓ_new) (Γ_symB₂ := Γ_symB) (S₁ := S) (S₂ := S)
          γt false (F₁ := e.fracMap.renameLoan ℓ_ghost ℓ_new) (F₂ := e.fracMap.renameLoan ℓ_ghost ℓ_new)
          (v_sym := e.valSym.substLoan ℓ_ghost ℓ_new) (τ := τ) (v_llbc := v_llbc)
          (fun _ _ => rfl) (fun _ _ => rfl)
          (fun σ' hs => False.elim (by have hc := call_evac_containsSymB_false_of_hasNoSymB _ hno' σ'; rw [hc] at hs; cases hs))
          (fun σ' _ hs _ => False.elim (by have hc := call_evac_containsSymB_false_of_hasNoSymB _ hno' σ'; rw [hc] at hs; cases hs))
          (fun _ _ => rfl) (fun _ _ => rfl)).trans
          (ownValLoanFracCore_substLoan env Γ Γ_symB S γt false (F := e.fracMap)
            (F' := e.fracMap.renameLoan ℓ_ghost ℓ_new) e.valSym τ v_llbc ℓ_ghost ℓ_new hL_ghost hL_ne hfg.1
            (fun σ' _ hs _ => False.elim (by have hc := call_evac_containsSymB_false_of_hasNoSymB e.valSym e.noSymB σ'; rw [hc] at hs; cases hs))
            fun p ℓ hne => by by_cases h0 : ℓ = ℓ_new <;> simp [h0, beq_false_of_ne hne])
        isplitl [Hval]
        · iapply hstep.mpr; iexact Hval
        · iapply (OwnSymBInner_congr_ctx env (L₁ := L') (L₂ := L') (Γ₁ := Γ) (Γ₂ := Γ)
            (Γ_symB₁ := Γ_symB.substLoan ℓ_ghost ℓ_new) (Γ_symB₂ := Γ_symB) (S₁ := S) (S₂ := S) γt
            (e.inner.substLoan ℓ_ghost ℓ_new) (e.valSym.substLoan ℓ_ghost ℓ_new) e.origTy
            (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)).mpr
          iapply (OwnSymBInner_substLoan env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne
            e.inner e.valSym e.origTy hfg.2).mpr
          iexact Hin
    | F, .box inner, τ, v_llbc, hfr => by
      have hnot : ∀ t ℓ σ snap, SymVal.box inner ≠ .bot t ∧ SymVal.box inner ≠ .loanMut ℓ t ∧
          SymVal.box inner ≠ .ignored t ∧ SymVal.box inner ≠ .sym σ t ∧ SymVal.box inner ≠ .symB σ t ∧
          SymVal.box inner ≠ .loanShr ℓ snap := fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F (.box inner) v_llbc hnot τ).trans ?_
      refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box inner) v_llbc hnot τ).symm
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        cases v_llbc with
        | box p_h iv =>
          refine (OwnValLoanFrac_box_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F inner innerTy p_h iv).trans ?_
          refine .trans ?_ (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_h iv).symm
          exact call_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb
            F.atInner inner innerTy iv (by simpa [SymVal.containsLoan] using hfr)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .borrowMut ℓ inner, τ, v_llbc, hfr => by
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
      have hL_eq : L' ℓ = L ℓ := hL_ne ℓ hfr.1.symm
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowMut ℓ inner ≠ .bot t ∧ SymVal.borrowMut ℓ inner ≠ .loanMut ℓ' t ∧
          SymVal.borrowMut ℓ inner ≠ .ignored t ∧ SymVal.borrowMut ℓ inner ≠ .sym σ t ∧ SymVal.borrowMut ℓ inner ≠ .symB σ t ∧
          SymVal.borrowMut ℓ inner ≠ .loanShr ℓ' snap := fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F (.borrowMut ℓ inner) v_llbc hnot τ).trans ?_
      refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowMut ℓ inner) v_llbc hnot τ).symm
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
        | Mut =>
          have ih := fun v_in => call_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb
            F.atInner inner innerTy v_in hfr.2
          cases huns : isUnsizedTarget env innerTy with
          | false =>
            refine (OwnValLoanFrac_borrowMut_sized_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F ℓ inner ρ innerTy v_llbc huns).trans ?_
            refine .trans ?_ (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc huns).symm
            rw [hL_eq]
            isplit <;> iintro ⟨%v_in, %hv, H⟩ <;> iexists v_in <;> (isplitr; · { ipureintro; exact hv })
            · iapply (ih v_in).mp; iexact H
            · iapply (ih v_in).mpr; iexact H
          | true =>
            cases hsem : env.resolveSem? innerTy with
            | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [huns, ↓reduceIte, hsem]; exact .rfl
            | some I =>
              have hunsized : I.resolvedTy.pointee.layout.isSized = false := by simpa [isUnsizedTarget, hsem] using huns
              refine (OwnValLoanFrac_borrowMut_unsized_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).trans ?_
              refine .trans ?_ (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ innerTy v_llbc hsem hunsized).symm
              rw [hL_eq]
              isplit <;> iintro ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, Hrec⟩ <;>
                iexists ℓ_w, p', v_in <;> (isplitr; · { ipureintro; exact hv }) <;> (isplitr; · iexact Ha) <;>
                (isplitl [Hdisj]; · iexact Hdisj) <;> (isplitl [Hpl]; · iexact Hpl)
              · iapply (ih v_in).mp; iexact Hrec
              · iapply (ih v_in).mpr; iexact Hrec
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .loanShr ℓ snap, τ, v_llbc, hfr => by
      simp only [SymVal.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfr
      have hL_eq : L' ℓ = L ℓ := hL_ne ℓ hfr.1.symm
      cases hp : S.get? (L ℓ) with
      | none =>
        have hp' : S.get? (L' ℓ) = none := by rw [hL_eq, hp]
        refine (OwnValLoanFrac_loanShr_unfolded_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F ℓ snap τ v_llbc hp').trans ?_
        refine .trans ?_ (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp).symm
        rw [hL_eq]
        have ih := fun u_s => call_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F.atInner snap τ u_s hfr.2
        isplit <;> iintro ⟨%u_s, %hv, H⟩ <;> iexists u_s <;> (isplitr; · { ipureintro; exact hv })
        · iapply (ih u_s).mp; iexact H
        · iapply (ih u_s).mpr; iexact H
      | some e =>
        have hp' : S.get? (L' ℓ) = some e := by rw [hL_eq, hp]
        cases hos : e.ownsSnap with
        | true =>
          refine (OwnValLoanFrac_loanShr_pinned_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F ℓ snap τ v_llbc hp' hos).trans ?_
          refine .trans ?_ (OwnValLoanFrac_loanShr_pinned_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
          rw [hL_eq]; exact .rfl
        | false =>
          refine (OwnValLoanFrac_loanShr_compound_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F ℓ snap τ v_llbc hp' hos).trans ?_
          refine .trans ?_ (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).symm
          rw [hL_eq]
          exact BI.sep_congr .rfl (call_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F.atInner snap τ e.valLlbc hfr.2)
    | F, .tuple fs, τ, v_llbc, hfr => by
      rw [SymVal.containsLoan] at hfr; have hm := call_evac_containsLoan_list_false hfr
      have hnot : ∀ t ℓ σ snap, SymVal.tuple fs ≠ .bot t ∧ SymVal.tuple fs ≠ .loanMut ℓ t ∧ SymVal.tuple fs ≠ .ignored t ∧
          SymVal.tuple fs ≠ .sym σ t ∧ SymVal.tuple fs ≠ .symB σ t ∧ SymVal.tuple fs ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F (.tuple fs) v_llbc hnot τ).trans ?_
      refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc hnot τ).symm
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F fs τs vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).symm
          exact BI.sep_congr .rfl (call_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F 0 fs τs vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          cases hst : structFieldSymTys? env.krate id rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [hst]; exact .rfl
          | some fTys =>
            refine (OwnValLoanFrac_struct_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F fs id rs ts cs trs vs hst).trans ?_
            refine .trans ?_ (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).symm
            exact BI.sep_congr .rfl (call_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F 0 fs fTys vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .variant tyId vid disc fs, τ, v_llbc, hfr => by
      rw [SymVal.containsLoan] at hfr; have hm := call_evac_containsLoan_list_false hfr
      have hnot : ∀ t ℓ σ snap, SymVal.variant tyId vid disc fs ≠ .bot t ∧ SymVal.variant tyId vid disc fs ≠ .loanMut ℓ t ∧
          SymVal.variant tyId vid disc fs ≠ .ignored t ∧ SymVal.variant tyId vid disc fs ≠ .sym σ t ∧
          SymVal.variant tyId vid disc fs ≠ .symB σ t ∧ SymVal.variant tyId vid disc fs ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F (.variant tyId vid disc fs) v_llbc hnot τ).trans ?_
      refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tyId vid disc fs) v_llbc hnot τ).symm
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          by_cases h1 : tyId = tyId'
          · by_cases h2 : disc = d'
            · subst h1 h2
              cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte, hen]; exact .rfl
              | some vTys =>
                refine (OwnValLoanFrac_variant_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F tyId vid disc fs rs ts cs trs vs hen).trans ?_
                refine .trans ?_ (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).symm
                exact BI.sep_congr .rfl (call_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F 0 fs vTys vs hm)
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_false_of_ne h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact .rfl
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; simp only [beq_false_of_ne h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; exact .rfl
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .array elemTy es, τ, v_llbc, hfr => by
      rw [SymVal.containsLoan] at hfr; have hm := call_evac_containsLoan_list_false hfr
      have hnot : ∀ t ℓ σ snap, SymVal.array elemTy es ≠ .bot t ∧ SymVal.array elemTy es ≠ .loanMut ℓ t ∧
          SymVal.array elemTy es ≠ .ignored t ∧ SymVal.array elemTy es ≠ .sym σ t ∧
          SymVal.array elemTy es ≠ .symB σ t ∧ SymVal.array elemTy es ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F (.array elemTy es) v_llbc hnot τ).trans ?_
      refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.array elemTy es) v_llbc hnot τ).symm
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F elemTy elemTy' es len vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm
          exact BI.sep_congr .rfl (call_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
    | F, .slice elemTy es, τ, v_llbc, hfr => by
      rw [SymVal.containsLoan] at hfr; have hm := call_evac_containsLoan_list_false hfr
      have hnot : ∀ t ℓ σ snap, SymVal.slice elemTy es ≠ .bot t ∧ SymVal.slice elemTy es ≠ .loanMut ℓ t ∧
          SymVal.slice elemTy es ≠ .ignored t ∧ SymVal.slice elemTy es ≠ .sym σ t ∧
          SymVal.slice elemTy es ≠ .symB σ t ∧ SymVal.slice elemTy es ≠ .loanShr ℓ snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F (.slice elemTy es) v_llbc hnot τ).trans ?_
      refine .trans ?_ (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.slice elemTy es) v_llbc hnot τ).symm
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F elemTy elemTy' es vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).symm
          exact BI.sep_congr .rfl (call_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F elemTy elemTy' es len vs).trans ?_
          refine .trans ?_ (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).symm
          exact BI.sep_congr .rfl (call_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F 0 es (List.replicate es.length elemTy') vs hm)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  termination_by _ v_sym _ _ => (sizeOf v_sym, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem call_ownValLoanFracList_evacLoan_symB (env : HiTypeEnv T GF Eff pc)
      {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (ℓ_ghost ℓ_new : LLBC.Loan)
      (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
      (hfr_sb : ∀ σ e, Γ_symB.get? σ = some e →
        e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.containsLoan ℓ_ghost = false) →
        OwnValLoanFracList env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F k fs τs vs ⊣⊢@{IProp GF}
          OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs
    | _, _, [], [], [], _ => by
      unfold OwnValLoanFracList; rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]; exact .rfl
    | F, k, [], [], _ :: _, _ | F, k, [], _ :: _, _, _
    | F, k, _ :: _, [], _, _ | F, k, _ :: _, _ :: _, [], _ =>
      (OwnValLoanFracList_mismatch_len_false env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F k _ _ _ (by simp)).trans
        (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k _ _ _ (by simp)).symm
    | F, k, f :: fs', t :: ts, v :: vs', hfr => by
      refine (OwnValLoanFracList_cons_iff env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt F k f fs' t ts v vs').trans ?_
      refine .trans ?_ (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').symm
      exact BI.sep_congr
        (call_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb (F.atIdx k) f t v (hfr f (.head _)))
        (call_ownValLoanFracList_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne hfr_sb F (k + 1) fs' ts vs' (fun g hg => hfr g (.tail _ hg)))
  termination_by _ _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem call_interpAbsShrDagEager_evacFreshLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (shrReqs : AbsId → List (LLBC.Loan × Qp)) (F_abs : AbsId → List AbsEntryFrac)
    (Ω : SymState) (ℓ_ghost ℓ_new : LLBC.Loan)
    (hfresh_g : Ω.LoanFresh ℓ_ghost)
    (hL_ghost : L' ℓ_ghost = L ℓ_new) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_ghost → L' ℓ = L ℓ)
    (hfr_sb : ∀ σ e, Γ_symB.get? σ = some e →
      e.valSym.containsLoan ℓ_ghost = false ∧ e.inner.containsLoan ℓ_ghost = false) :
    InterpAbsShrDagEager env L Γ Γ_symB S γt shrReqs F_abs Ω ⊢@{IProp GF}
      InterpAbsShrDagEager env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt shrReqs F_abs Ω := by
  unfold InterpAbsShrDagEager
  iintro ⟨%hp, Hlist⟩; isplitr; · ipureintro; exact hp
  have hmono : ([∗list] A ∈ Ω.abs, OwnAbsShrEntryEager env L Γ Γ_symB S γt (shrReqs A.id) A (F_abs A.id)) ⊢@{IProp GF}
      ([∗list] A ∈ Ω.abs, OwnAbsShrEntryEager env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt (shrReqs A.id) A (F_abs A.id)) :=
    BigSepL.bigSepL_mono fun {_} {A} hm => by
      have hA := List.mem_of_getElem? hm
      have hL_ent : ∀ e ∈ A.entries, ∀ f,
          InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF}
            InterpAbsEntryF env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt e f := fun e he f => by
        have he_g : e.containsLoan ℓ_ghost = false := Bool.eq_false_iff.mpr fun hc =>
          hfresh_g (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)))
        unfold InterpAbsEntryF InterpAbsEntry
        cases e with
        | borrowShr ℓ _ =>
          dsimp only; simp only [AbsProjEntry.containsLoan, beq_eq_false_iff_ne] at he_g
          rw [hL_ne ℓ he_g.symm]
        | loanMut _ _ | projLoans _ _ _ | symProj _ _ _ _ => exact .rfl
        | borrowMut ℓ v =>
          cases v with | ignored _ => exact .rfl | _ =>
            (cases f with
            | sub F_in =>
              simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff] at he_g
              iintro ⟨%τ_v, %v_llbc, Hfrac⟩; iexists τ_v, v_llbc
              iapply (call_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne
                hfr_sb F_in _ τ_v v_llbc he_g.2).2
              iexact Hfrac
            | _ => exact .rfl)
        | loanShr ℓ snap =>
          dsimp only; simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at he_g
          rw [hL_ne ℓ he_g.1.symm]
          cases S.get? (L ℓ) with
          | none =>
            cases f with
            | sub F_in =>
              iintro ⟨%τ_s, %u_s, Hfrac⟩; iexists τ_s, u_s
              iapply (call_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne
                hfr_sb F_in snap τ_s u_s he_g.2).2
              iexact Hfrac
            | _ => exact .rfl
          | some pin =>
            cases hp_owns : pin.ownsSnap with
            | true => simp only [hp_owns, ↓reduceIte]; exact .rfl
            | false =>
              simp only [hp_owns, Bool.false_eq_true, ↓reduceIte]
              (cases f with
              | sub F_in =>
                iintro ⟨%τ_s, Hfrac⟩; iexists τ_s
                iapply (call_ownValLoanFrac_evacLoan_symB env Γ Γ_symB S γt ℓ_ghost ℓ_new hL_ghost hL_ne
                  hfr_sb F_in snap τ_s pin.valLlbc he_g.2).2
                iexact Hfrac
              | _ => exact .rfl)
        | projBorrows σ _ R =>
          dsimp only; rw [SymBValEnv.get?_substLoan]
          cases hget : Γ_symB.get? σ with
          | none => exact .rfl
          | some entry =>
            dsimp only [Option.map_some]
            have hfg := hfr_sb σ entry hget
            have hbr1 : entry.valSym.containsBorrowShrRes ℓ_ghost = false := Bool.eq_false_iff.mpr fun h => by
              have hc := SymVal.containsLoan_of_containsBorrowShrRes h; rw [hfg.1] at hc; cases hc
            have hbr2 : entry.inner.containsBorrowShrRes ℓ_ghost = false := Bool.eq_false_iff.mpr fun h => by
              have hc := SymBInnerSnap.containsLoan_of_containsBorrowShrRes h; rw [hfg.2] at hc; cases hc
            rw [symBInnerTokBag_substLoan env.krate S γt R entry ℓ_ghost ℓ_new hL_ghost hL_ne hbr2]
            dsimp only [SymBValEntry.substLoan]
            rw [typedValShrTokBag_substLoan env.krate S γt R entry.fracMap ℓ_ghost ℓ_new hL_ghost hL_ne entry.valSym entry.origTy hbr1]
      have hfilter : ∀ pred : (AbsProjEntry × AbsEntryFrac) → Bool,
          ([∗list] p ∈ (A.entries.zip (F_abs A.id)).filter pred, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2) ⊢@{IProp GF}
          ([∗list] p ∈ (A.entries.zip (F_abs A.id)).filter pred,
            InterpAbsEntryF env L' Γ (Γ_symB.substLoan ℓ_ghost ℓ_new) S γt p.1 p.2) :=
        fun pred => BigSepL.bigSepL_mono fun {_} {p} hm' =>
          hL_ent p.1 (List.of_mem_zip (List.mem_filter.mp (List.mem_of_getElem? hm')).1).1 p.2
      have hreq_congr : ∀ p ∈ shrReqs A.id, L' p.1 = L p.1 := fun p hmem => by
        obtain ⟨sn, hsn⟩ := hp.2.1 A hA p hmem
        have hne : p.1 ≠ ℓ_ghost := fun heq => hfresh_g (heq ▸ Or.inr (Or.inr (Or.inr ⟨A, hA,
          List.any_eq_true.mpr ⟨_, hsn, by simp [AbsProjEntry.containsLoan]⟩⟩)))
        exact hL_ne p.1 hne
      have hreq_bag : InterpAbsLoanShrIn S L γt (shrReqs A.id) ⊣⊢@{IProp GF}
          InterpAbsLoanShrIn S L' γt (shrReqs A.id) :=
        InterpAbsLoanShrIn_congr_ctx γt (shrReqs A.id) (fun p hmem => (hreq_congr p hmem).symm)
          (fun p hmem => by rw [hreq_congr p hmem])
      unfold OwnAbsShrEntryEager
      cases hreq : shrReqs A.id with
      | nil =>
        dsimp only; iintro ⟨%hl, Hl, Hnl⟩
        isplitr; · ipureintro; exact hl
        isplitl [Hl]; · iapply (hfilter (fun p => p.1.isLoanShr)); iexact Hl
        iapply (hfilter (fun p => !p.1.isLoanShr)); iexact Hnl
      | cons p reqs =>
        dsimp only; iintro ⟨%hl, Hl, Hw⟩
        isplitr; · ipureintro; exact hl
        isplitl [Hl]; · iapply (hfilter (fun p => p.1.isLoanShr)); iexact Hl
        iintro Hpool Hreqs
        rw [hreq] at hreq_bag
        ihave Hreqs0 := hreq_bag.2 $$ Hreqs
        ihave Hw0 := Hw $$ Hpool
        ihave Hw1 := Hw0 $$ Hreqs0
        imod Hw1 with ⟨Hpool', Hents⟩
        imodintro; isplitl [Hpool']; · iexact Hpool'
        iapply (hfilter (fun p => !p.1.isLoanShr)); iexact Hents
  iapply hmono; iexact Hlist

mutual
  theorem call_callArgValRes_congr_L {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      {L₁ L₂ : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB₁ Γ_symB₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) (U : LLBC.Loan → Option Nat)
      (F : BorShrFracMap) :
      ∀ (v : SymVal) (τ : SymTy) (a : ctx.carrier τ) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty),
        (∀ ℓ, v.containsLoan ℓ = true → L₂ ℓ = L₁ ℓ) →
        CallArgValRes env ctx bridge L₁ Γ Γ_symB₁ S γt loanTy? U F v τ a mv ty_mr ⊣⊢@{IProp GF}
          CallArgValRes env ctx bridge L₂ Γ Γ_symB₂ S γt loanTy? U F v τ a mv ty_mr
    | v, τ, a, mv, ty_mr, hL => by
      by_cases hnb : τ.hasBorrows = false
      · unfold CallArgValRes; simp only [hnb, ↓reduceIte, Bool.not_false]; exact .rfl
      · have hb : τ.hasBorrows = true := (Bool.not_eq_false _).mp hnb
        cases τ with
        | pattern base pat =>
          rw [CallArgValRes.eq_def, CallArgValRes.eq_def]; simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact call_callArgValRes_congr_L env ctx bridge Γ Γ_symB₁ Γ_symB₂ S γt loanTy? U F v base _ mv ty_mr hL
        | box inner =>
          rw [CallArgValRes.eq_def, CallArgValRes.eq_def]; simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases v with
          | box v_in =>
            refine BI.exists_congr fun p_h => BI.exists_congr fun bid =>
              BI.exists_congr fun mv_in => BI.exists_congr fun ty_in =>
              BI.sep_congr .rfl (BI.sep_congr .rfl ?_)
            exact call_callArgValRes_congr_L env ctx bridge Γ Γ_symB₁ Γ_symB₂ S γt loanTy? U F.atInner v_in inner _ mv_in ty_in
              fun ℓ hl => hL ℓ (by simpa [SymVal.containsLoan] using hl)
          | _ => exact .rfl
        | tuple elems =>
          rw [CallArgValRes.eq_def, CallArgValRes.eq_def]; simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases v with
          | tuple vs =>
            cases mrTupleParts? mv ty_mr with
            | none => exact .rfl
            | some mrParts =>
              refine BI.sep_congr .rfl ?_
              exact call_callArgValListRes_congr_L env ctx bridge Γ Γ_symB₁ Γ_symB₂ S γt loanTy? U
                (fun i => F.atIdx i) 0 vs elems _ mrParts
                fun w hw ℓ hl => hL ℓ (by
                  simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
                  exact ⟨w, hw, hl⟩)
          | _ => exact .rfl
        | ref ρ inner kd =>
          rw [CallArgValRes.eq_def, CallArgValRes.eq_def]; simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases kd with
          | Mut =>
            cases v with
            | borrowMut ℓ _ =>
              dsimp only; split
              · have hLeq : L₂ ℓ = L₁ ℓ := hL ℓ (by simp [SymVal.containsLoan])
                rw [hLeq]; exact .rfl
              · exact .rfl
            | _ => exact .rfl
          | Shared =>
            cases v with
            | borrowShr ℓ _ =>
              dsimp only; split
              · have hLeq : L₂ ℓ = L₁ ℓ := hL ℓ (by simp [SymVal.containsLoan])
                rw [hLeq]; unfold ShrPinBindable; rw [hLeq]; exact .rfl
              · exact .rfl
            | _ => exact .rfl
        | scalar _ | rawPtr _ _ | fnPtr _ _ | fnDef _ _ | typeVar _ | traitType _ _ | never
        | array _ _ | slice _ | adt _ _ _ _ _ =>
          rw [CallArgValRes.eq_def, CallArgValRes.eq_def]; simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases v <;> exact .rfl
  termination_by _ τ _ _ _ => (sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals try simp_all only [SymTy.box.sizeOf_spec, SymTy.tuple.sizeOf_spec, SymTy.pattern.sizeOf_spec]
    all_goals try exact Nat.lt_of_lt_of_le (SymTy.mem_tuple_sizeOf_lt _) (by omega)
    all_goals omega

  theorem call_callArgValListRes_congr_L {krate : Crate} {fd : FunDecl}
      (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
      {L₁ L₂ : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB₁ Γ_symB₂ : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (loanTy? : LLBC.Loan → Option _root_.MiniRust.Ty) (U : LLBC.Loan → Option Nat)
      (getF : Nat → BorShrFracMap) :
      ∀ (k : Nat) (vs : List SymVal) (τs : List SymTy) (as' : List (Σ τ : SymTy, ctx.carrier τ))
        (mrs : List (MrValue × _root_.MiniRust.Ty)),
        (∀ v ∈ vs, ∀ ℓ, v.containsLoan ℓ = true → L₂ ℓ = L₁ ℓ) →
        CallArgValListRes env ctx bridge L₁ Γ Γ_symB₁ S γt loanTy? U getF k vs τs as' mrs ⊣⊢@{IProp GF}
          CallArgValListRes env ctx bridge L₂ Γ Γ_symB₂ S γt loanTy? U getF k vs τs as' mrs
    | _, [], [], [], [], _ => by rw [CallArgValListRes.eq_def, CallArgValListRes.eq_def]; exact .rfl
    | k, v :: vs, τ :: τs, ⟨τ', a⟩ :: as', (mv, ty_mr) :: mrs, hL => by
      rw [CallArgValListRes.eq_def, CallArgValListRes.eq_def]; dsimp only
      split
      · exact BI.sep_congr
          (call_callArgValRes_congr_L env ctx bridge Γ Γ_symB₁ Γ_symB₂ S γt loanTy? U (getF k) v τ _ mv ty_mr (hL v (.head _)))
          (call_callArgValListRes_congr_L env ctx bridge Γ Γ_symB₁ Γ_symB₂ S γt loanTy? U getF (k + 1) vs τs as' mrs
            fun u hu => hL u (.tail _ hu))
      · exact .rfl
    | _, [], [], [], _ :: _, _ | _, [], [], _ :: _, _, _ | _, [], _ :: _, _, _, _
    | _, _ :: _, [], _, _, _ | _, _ :: _, _ :: _, [], _, _ | _, _ :: _, _ :: _, _ :: _, [], _ => by
      rw [CallArgValListRes.eq_def, CallArgValListRes.eq_def]; exact .rfl
  termination_by _ _ τs _ _ => (sizeOf τs, 1)
  decreasing_by all_goals simp_wf; omega
end

end Stage6Evac

/-! ## Section 4: Silent Kernel Sanity Canaries -/

section SilentCanaries

private noncomputable example := @call_transport_charonStateCoreBody
private noncomputable example := @call_stateShrFracSumSym_evacLoan
private noncomputable example := @call_ownValLoanFrac_evacLoan_symB
private noncomputable example := @call_interpAbsShrDagEager_evacFreshLoan
private example := @call_symReadTarget_mem_allSyms
private example := @evac_callArgListShrFracSum_congr

end SilentCanaries

end Aeneas.IrisWP
