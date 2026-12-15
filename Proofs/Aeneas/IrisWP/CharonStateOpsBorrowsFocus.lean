/-
  Phase-2 Placed/Unaddressed Hole-Focusing & Unsized `&mut [T]` Slice Machinery
  (`Aeneas.IrisWP.CharonStateOpsBorrowsFocus`, Milestone `M48`).

  Companion module imported by `CharonStateOpsBorrowsHole`, `CharonStateOpsBorrowsShr*`,
  and `CharonStateOpsBorrowsMut*` (`≤ 3,450` LoC, `0` `sorry`, `0` banned tokens):
  - `cbHasAddrHop`, `cb_symCtxOptPlaceTrace_hasAddrHop_some`,
  - `CbSliceSemBridgeCoh`, `cb_symTyAppCompat_slice_elem`,
  - `cbCtxTargetTy?`, `cbNoBareSlice`, `cb_placed_ctx_split_aux`,
  - `cb_unsized_slice_elem_focus_exact`, `borrows_placed_hole_focus_acc`.
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsBorrowsCore

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

section BorrowsFocusMachinery

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- `[P1-3d]` Whether `C : SymValCtx` crosses at least one `.box` or `.borrowMut` indirection hop
    (ensuring `SymCtxOptPlaceTrace` yields `p? = some p'`!). -/
def cbHasAddrHop : SymValCtx → Bool
  | .hole => false
  | .box _ | .borrowMut _ _ => true
  | .tuple _ C_i _ | .variant _ _ _ _ C_i _ | .array _ _ C_i _
  | .slice _ _ C_i _ | .loanShr _ C_i => cbHasAddrHop C_i

/-- `[P1-3d]` `cbHasAddrHop C = true` implies `SymCtxOptPlaceTrace` produces `some p'`. -/
theorem cb_symCtxOptPlaceTrace_hasAddrHop_some
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan) :
    ∀ (C : SymValCtx) (τ : SymTy) (t_root : TyApp) (v_llbc : LLBCVal)
      (t' : TyApp) (p? : Option MrPlace) (v_sub : LLBCVal),
      cbHasAddrHop C = true →
      SymCtxOptPlaceTrace env L C τ t_root v_llbc t' p? v_sub ⊢@{IProp GF} ⌜∃ p', p? = some p'⌝
  | .hole, _, _, _, _, _, _, hb => by cases hb
  | .slice _ _ _ _, _, _, _, _, _, _, _ | .loanShr _ _, _, _, _, _, _, _, _ => by
    unfold SymCtxOptPlaceTrace; iintro %hf; exact False.elim hf
  | .box _, _, _, _, _, _, _, _ => by
    unfold SymCtxOptPlaceTrace; iintro ⟨%_, %_, %_, %p_out, %_, %_, %_, %_, %_, %⟨_, hp, _⟩, _, _, _⟩
    ipureintro; exact ⟨p_out, hp⟩
  | .borrowMut _ _, _, _, _, _, _, _, _ => by
    unfold SymCtxOptPlaceTrace; iintro ⟨%_, %_, %_, %p_out, %_, %_, %⟨_, _, hp, _⟩, _, _⟩
    ipureintro; exact ⟨p_out, hp⟩
  | .tuple _ C_i _, _, _, _, _, _, _, hb | .variant _ _ _ _ C_i _, _, _, _, _, _, _, hb
  | .array _ _ C_i _, _, _, _, _, _, _, hb => by
    have hbi : cbHasAddrHop C_i = true := by simpa [cbHasAddrHop] using hb
    unfold SymCtxOptPlaceTrace
    iintro ⟨%τ_m, %t_m, %vs, %v_m, _, #Htr⟩
    iapply (cb_symCtxOptPlaceTrace_hasAddrHop_some env L C_i τ_m t_m v_m _ _ _ hbi)
    iexact Htr

/-- Static `SliceSemBridge` & region-erased `resolveSem?` coherence on `env` (`[P1-3c]`),
    supporting `&mut [T]` slice-element focusing across arbitrary sized/unsized nestings. -/
structure CbSliceSemBridgeCoh (env : HiTypeEnv T GF Eff pc) : Type 2 where
  eraseSem : ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToErasedRegions τ₂ = true → env.resolveSem? τ₁ = env.resolveSem? τ₂
  stripPatSem : ∀ {τ : SymTy}, isUnsizedTarget env τ = true →
    env.resolveSem? (ovsStripPatternsCore τ) = env.resolveSem? τ
  sliceCoh : ∀ {elemTy : SymTy} {I_slice : SemTyInterp T GF pc},
    env.resolveSem? (.slice elemTy) = some I_slice →
    I_slice.resolvedTy.pointee.layout.isSized = false ∧
    ∃ (I_elem : SemTyInterp T GF pc) (_br : SliceSemBridge pc I_elem I_slice),
      ∀ (t_elem : TyApp), SymTyAppCompat env elemTy t_elem →
        ∀ γt p_e u, I_elem.ownPlace γt p_e u ⊣⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx t_elem).ownPlace γt p_e u

theorem cb_symTyAppCompat_slice_elem {env : HiTypeEnv T GF Eff pc}
    {τ_ref : SymTy} {t_ref : TyApp} {ρ : RegionVar} {elemTy : SymTy}
    (hstrip : ovsStripPatternsCore τ_ref = .ref ρ (.slice elemTy) .Mut)
    (hcomp : SymTyAppCompat env τ_ref t_ref) :
    ∃ t_elem : TyApp, SymTyAppCompat env elemTy t_elem := by
  have hoph_slice : ∀ {τ₀ : SymTy} {s : SymTy},
      ophShapeErase τ₀ = .slice s → ∃ e₀, τ₀ = .slice e₀ := fun {τ₀} {s} h => by
    cases τ₀ <;> simp [ophShapeErase] at h; exact ⟨_, rfl⟩
  have hslice_uns : ∀ {e₀ : SymTy} {H : HiTyRel T GF Eff pc},
      env.resolve? (.slice e₀) = some H → H.semInterp.resolvedTy.pointee.layout.isSized = false := by
    intro e₀ H hres
    dsimp only [HiTypeEnv.resolve?] at hres
    rw [resolveSymHiTyRel?.eq_def] at hres
    dsimp only at hres
    cases hr : resolveSymHiTyRel? env e₀ with
    | none => rw [hr] at hres; cases hres
    | some H_el =>
      rw [hr] at hres; dsimp only at hres
      split at hres
      · cases hres
        exact (sliceSemBridge_direct pc H_el.semInterp ‹_› H_el.zeroShareSteps).slice_unsized
      · cases hres
  have peel_slice : ∀ {τ_s : SymTy} {t_s : TyApp},
      ovsStripPatternsCore τ_s = .slice elemTy → SymTyAppCompat env τ_s t_s →
      ∃ t_elem, SymTyAppCompat env elemTy t_elem := by
    intro τ_s t_s hs hc
    induction hc with
    | typeVar _ _ _ _ _ _ _ _ ih | adtAlias _ _ _ _ _ _ _ _ _ _ _ _ ih
    | patternPoly _ _ _ _ _ _ _ _ _ _ ih => exact ih hs
    | patternSym hne _ ih => exact ih (by simpa [ovsStripPatternsCore] using hs)
    | slice _ _ _ _ _ hc_el =>
      simp only [ovsStripPatternsCore, SymTy.slice.injEq] at hs; subst hs; exact ⟨_, hc_el⟩
    | @hiResolved τ₀ τ _ H _ _ heq hres hsz =>
      cases τ with
      | slice e' =>
        simp only [RegionShapeEq, ophShapeErase] at heq
        obtain ⟨e₀, rfl⟩ := hoph_slice heq
        have hfalse := hslice_uns hres
        rw [hsz] at hfalse; cases hfalse
      | pattern _ _ =>
        exact False.elim (by simpa [SymTyIsLeafOrOpaque] using ‹SymTyIsLeafOrOpaque env.krate τ₀›.of_regionShapeEq heq)
      | _ => simp [ovsStripPatternsCore] at hs
    | _ => simp [ovsStripPatternsCore] at hs
  induction hcomp with
  | typeVar _ _ _ _ _ _ _ _ ih | adtAlias _ _ _ _ _ _ _ _ _ _ _ _ ih
  | patternPoly _ _ _ _ _ _ _ _ _ _ ih => exact ih hstrip
  | patternSym _ _ ih => exact ih (by simpa [ovsStripPatternsCore] using hstrip)
  | refMut _ _ _ _ _ hcomp_in =>
    simp only [ovsStripPatternsCore, SymTy.ref.injEq] at hstrip
    exact peel_slice (by rw [hstrip.2.1]; rfl) hcomp_in
  | @hiResolved τ₀ τ _ _ _ _ heq _ _ =>
    have hlo := ‹SymTyIsLeafOrOpaque env.krate τ₀›.of_regionShapeEq heq
    clear heq
    revert hlo hstrip
    cases τ with
    | ref _ _ rk => cases rk <;> simp [SymTyIsLeafOrOpaque, ovsStripPatternsCore]
    | _ => simp [SymTyIsLeafOrOpaque, ovsStripPatternsCore]
  | _ => cases hstrip

theorem cb_ownValLoanFrac_borrowMut_strip
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {F : BorShrFracMap} {ℓ : LLBC.Loan} {inner : SymVal}
    {v_llbc : LLBCVal} :
    ∀ τ : SymTy,
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ inner) τ v_llbc ⊢@{IProp GF}
        ⌜∃ ρ innerTy, ovsStripPatternsCore τ = .ref ρ innerTy .Mut⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ inner) τ v_llbc
  | .pattern base pat => by
    have hnot : ∀ t ℓ' σ sn, SymVal.borrowMut ℓ inner ≠ .bot t ∧ SymVal.borrowMut ℓ inner ≠ .loanMut ℓ' t ∧
        SymVal.borrowMut ℓ inner ≠ .ignored t ∧ SymVal.borrowMut ℓ inner ≠ .sym σ t ∧
        SymVal.borrowMut ℓ inner ≠ .symB σ t ∧ SymVal.borrowMut ℓ inner ≠ .loanShr ℓ' sn :=
      fun _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    iintro H
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.borrowMut ℓ inner) base pat v_llbc hnot).1 $$ H with H'
    icases (cb_ownValLoanFrac_borrowMut_strip base) $$ H' with ⟨%hp, H''⟩
    isplitr; · ipureintro; simpa [ovsStripPatternsCore] using hp
    iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.borrowMut ℓ inner) base pat v_llbc hnot).2
    iexact H''
  | .ref ρ innerTy .Mut => by
    iintro H; isplitr; · { ipureintro; exact ⟨ρ, innerTy, rfl⟩ }; iexact H
  | .ref _ _ .Shared | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _
  | .box _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => by
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf

private theorem cb_symCtxStepTy?_tuple_of_struct
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {pre post : List SymVal} {C_i : SymValCtx} {fTys : List SymTy} {τ_mid : SymTy}
    (hst : structFieldSymTys? krate id rs ts cs trs = some fTys) (hget : fTys[pre.length]? = some τ_mid) :
    SymCtxStepTy? krate (.tuple pre C_i post) (.adt id rs ts cs trs) = some τ_mid := by
  simp [SymCtxStepTy?, ovsStripPatternsCore, hst, hget]

private theorem cb_symCtxTraversesSized_wrap_tuple (env : HiTypeEnv T GF Eff pc)
    {pre post : List SymVal} {C_i : SymValCtx} {τ τ_mid : SymTy}
    (hstep : SymCtxStepTy? env.krate (.tuple pre C_i post) τ = some τ_mid)
    (hsz : SymCtxTraversesSized env C_i τ_mid) :
    SymCtxTraversesSized env (.tuple pre C_i post) τ := by
  induction τ with
  | pattern base _ ih =>
    have hstep' : SymCtxStepTy? env.krate (.tuple pre C_i post) base = some τ_mid := by
      simpa [SymCtxStepTy?, ovsStripPatternsCore] using hstep
    have h1 := ih hstep'
    unfold SymCtxTraversesSized at h1 ⊢; simpa [ovsStripPatternsCore] using h1
  | tuple τs =>
    simp only [SymCtxStepTy?, ovsStripPatternsCore] at hstep
    unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore, hstep, hsz]
  | adt id rs ts cs trs =>
    simp only [SymCtxStepTy?, ovsStripPatternsCore] at hstep
    unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore]
    cases hs : structFieldSymTys? env.krate id rs ts cs trs with
    | none => simp [hs] at hstep
    | some fTys => simp [hs] at hstep ⊢; simp [hstep, hsz]
  | _ => simp [SymCtxStepTy?, ovsStripPatternsCore] at hstep

private theorem cb_symCtxStepTy?_tuple_ctx (krate : Crate) (pre : List SymVal)
    (C₁ C₂ : SymValCtx) (post : List SymVal) (τ : SymTy) :
    SymCtxStepTy? krate (.tuple pre C₁ post) τ = SymCtxStepTy? krate (.tuple pre C₂ post) τ := by
  simp only [SymCtxStepTy?]; cases ovsStripPatternsCore τ <;> rfl

private theorem cb_symCtxStepTy?_variant_ctx (krate : Crate) (tid : TypeDeclId) (vid : VariantId)
    (disc : Int) (pre : List SymVal) (C₁ C₂ : SymValCtx) (post : List SymVal) (τ : SymTy) :
    SymCtxStepTy? krate (.variant tid vid disc pre C₁ post) τ =
      SymCtxStepTy? krate (.variant tid vid disc pre C₂ post) τ := by
  simp only [SymCtxStepTy?]; cases ovsStripPatternsCore τ <;> rfl

private theorem cb_symCtxStepTy?_array_ctx (krate : Crate) (et : SymTy) (pre : List SymVal)
    (C₁ C₂ : SymValCtx) (post : List SymVal) (τ : SymTy) :
    SymCtxStepTy? krate (.array et pre C₁ post) τ = SymCtxStepTy? krate (.array et pre C₂ post) τ := by
  simp only [SymCtxStepTy?]; cases ovsStripPatternsCore τ <;> rfl

private theorem cb_symCtxStepTy?_box_ctx (krate : Crate) (C₁ C₂ : SymValCtx) (τ : SymTy) :
    SymCtxStepTy? krate (.box C₁) τ = SymCtxStepTy? krate (.box C₂) τ := by
  simp only [SymCtxStepTy?]; cases ovsStripPatternsCore τ <;> rfl

private theorem cb_symCtxStepTy?_borrowMut_ctx (krate : Crate) (ℓ : LLBC.Loan)
    (C₁ C₂ : SymValCtx) (τ : SymTy) :
    SymCtxStepTy? krate (.borrowMut ℓ C₁) τ = SymCtxStepTy? krate (.borrowMut ℓ C₂) τ := by
  simp only [SymCtxStepTy?]; cases ovsStripPatternsCore τ with
  | ref _ _ rk => cases rk <;> rfl
  | _ => rfl

private theorem cb_symCtxTargetTy?_wrap_tuple {pre post : List SymVal} {_C_i C_out : SymValCtx}
    {τ τ_mid τ_tgt : SymTy}
    (hstep : SymCtxStepTy? krate (.tuple pre _C_i post) τ = some τ_mid)
    (htgt : SymCtxTargetTy? krate C_out τ_mid = some τ_tgt) :
    SymCtxTargetTy? krate (.tuple pre C_out post) τ = some τ_tgt := by
  have hst : SymCtxStepTy? krate (.tuple pre C_out post) τ = some τ_mid :=
    (cb_symCtxStepTy?_tuple_ctx krate pre C_out _C_i post τ).trans hstep
  simp [SymCtxTargetTy?, hst, htgt]

private theorem cb_symCtxStepTy?_pattern_eq (krate : Crate) (C : SymValCtx) (base : SymTy) (pat : TypePattern)
    (hne : C ≠ .hole) :
    SymCtxStepTy? krate C (.pattern base pat) = SymCtxStepTy? krate C base := by
  cases C <;> first | exact absurd rfl hne | rfl

private theorem cb_symCtxTraversesSized_pattern_iff (env : HiTypeEnv T GF Eff pc)
    {C : SymValCtx} {base : SymTy} {pat : TypePattern} (hne : C ≠ .hole) :
    SymCtxTraversesSized env C (.pattern base pat) = SymCtxTraversesSized env C base := by
  cases C <;> first | exact absurd rfl hne | (unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore])

private theorem cb_symCtxTargetTy?_pattern_eq (krate : Crate) {C : SymValCtx} {base : SymTy} {pat : TypePattern}
    (hne : C ≠ .hole) :
    SymCtxTargetTy? krate C (.pattern base pat) = SymCtxTargetTy? krate C base := by
  cases C <;> first | exact absurd rfl hne | simp only [SymCtxTargetTy?, SymCtxStepTy?, ovsStripPatternsCore]

private theorem cb_ownValLoanFrac_peel_pattern
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {F : BorShrFracMap} {C : SymValCtx} (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    {v_hole : SymVal} {base : SymTy} {pat : TypePattern} {v_llbc : LLBCVal} :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) (.pattern base pat) v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) base v_llbc := by
  have hnot : ∀ t ℓ σ sn, C.plug v_hole ≠ .bot t ∧ C.plug v_hole ≠ .loanMut ℓ t ∧
      C.plug v_hole ≠ .ignored t ∧ C.plug v_hole ≠ .sym σ t ∧
      C.plug v_hole ≠ .symB σ t ∧ C.plug v_hole ≠ .loanShr ℓ sn := fun t ℓ σ sn => by
    cases C with
    | hole => exact absurd rfl hne
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | _ => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; cases h)
  exact (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).1

private theorem cb_ownValLoanFrac_repack_pattern
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {F : BorShrFracMap} {C : SymValCtx} (hne : C ≠ .hole) (hns : C.insideLoanShr = false)
    {v_hole : SymVal} {base : SymTy} {pat : TypePattern} {v_llbc : LLBCVal} :
    OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) base v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) (.pattern base pat) v_llbc := by
  have hnot : ∀ t ℓ σ sn, C.plug v_hole ≠ .bot t ∧ C.plug v_hole ≠ .loanMut ℓ t ∧
      C.plug v_hole ≠ .ignored t ∧ C.plug v_hole ≠ .sym σ t ∧
      C.plug v_hole ≠ .symB σ t ∧ C.plug v_hole ≠ .loanShr ℓ sn := fun t ℓ σ sn => by
    cases C with
    | hole => exact absurd rfl hne
    | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns
    | _ => refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro h; cases h)
  exact (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C.plug v_hole) base pat v_llbc hnot).2

private def CbPlacedCtxCase (env : HiTypeEnv T GF Eff pc) (C : SymValCtx) (τ : SymTy) : Prop :=
  SymCtxTraversesSized env C τ ∨
  (∃ C_outer ℓ_s et pre C_inner post τ_ref ρ innerTy elemTy,
    C = C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post)) ∧
    SymCtxTraversesSized env C_outer τ ∧
    SymCtxTargetTy? env.krate C_outer τ = some τ_ref ∧
    ovsStripPatternsCore τ_ref = .ref ρ innerTy .Mut ∧
    ovsStripPatternsCore innerTy = .slice elemTy ∧
    isUnsizedTarget env innerTy = true) ∨
  (∃ C_outer ℓ_s τ_ref ρ innerTy,
    C = C_outer.comp (.borrowMut ℓ_s .hole) ∧
    isUnsizedTarget env innerTy = true ∧
    SymCtxTraversesSized env C_outer τ ∧
    SymCtxTargetTy? env.krate C_outer τ = some τ_ref ∧
    ovsStripPatternsCore τ_ref = .ref ρ innerTy .Mut) ∨
  (∃ C_outer et pre C_in post τ_sl,
    C = C_outer.comp (.slice et pre C_in post) ∧
    SymCtxTraversesSized env C_outer τ ∧
    SymCtxTargetTy? env.krate C_outer τ = some τ_sl ∧
    ((∃ elemTy, ovsStripPatternsCore τ_sl = .slice elemTy) ∨
     (∃ elemTy len, ovsStripPatternsCore τ_sl = .array elemTy len)))

private theorem cb_placed_ctx_case_wrap_tuple {env : HiTypeEnv T GF Eff pc}
    {pre post : List SymVal} {C_i : SymValCtx} {τ τ_mid : SymTy}
    (hstep : SymCtxStepTy? env.krate (.tuple pre C_i post) τ = some τ_mid)
    (hc : CbPlacedCtxCase env C_i τ_mid) :
    CbPlacedCtxCase env (.tuple pre C_i post) τ := by
  have hsz_mk : ∀ C₀, SymCtxTraversesSized env C₀ τ_mid →
      SymCtxTraversesSized env (.tuple pre C₀ post) τ := fun C₀ hsz =>
    cb_symCtxTraversesSized_wrap_tuple env ((cb_symCtxStepTy?_tuple_ctx env.krate pre C₀ C_i post τ).trans hstep) hsz
  have htgt_mk : ∀ C₀ τ_t, SymCtxTargetTy? env.krate C₀ τ_mid = some τ_t →
      SymCtxTargetTy? env.krate (.tuple pre C₀ post) τ = some τ_t := fun C₀ τ_t ht =>
    cb_symCtxTargetTy?_wrap_tuple ((cb_symCtxStepTy?_tuple_ctx env.krate pre C₀ C_i post τ).trans hstep) ht
  rcases hc with hsz | ⟨Co, ℓ_s, et, p, Ci, q, τ_r, ρ, inT, el, rfl, h1, h2, h3, h4, h5⟩ |
      ⟨Co, ℓ_s, τ_r, ρ, inT, rfl, h1, h2, h3, h4⟩ | ⟨Co, et, p, Ci, q, τ_s, rfl, h1, h2, h3⟩
  · exact Or.inl (hsz_mk C_i hsz)
  · exact Or.inr (Or.inl ⟨.tuple pre Co post, ℓ_s, et, p, Ci, q, τ_r, ρ, inT, el, rfl, hsz_mk Co h1, htgt_mk Co τ_r h2, h3, h4, h5⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨.tuple pre Co post, ℓ_s, τ_r, ρ, inT, rfl, h1, hsz_mk Co h2, htgt_mk Co τ_r h3, h4⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨.tuple pre Co post, et, p, Ci, q, τ_s, rfl, hsz_mk Co h1, htgt_mk Co τ_s h2, h3⟩))

private theorem cb_placed_ctx_case_wrap_variant {env : HiTypeEnv T GF Eff pc}
    {tid : TypeDeclId} {vid : VariantId} {disc : Int} {pre post : List SymVal} {C_i : SymValCtx} {τ τ_mid : SymTy}
    (hstep : SymCtxStepTy? env.krate (.variant tid vid disc pre C_i post) τ = some τ_mid)
    (hc : CbPlacedCtxCase env C_i τ_mid) :
    CbPlacedCtxCase env (.variant tid vid disc pre C_i post) τ := by
  have hsz_mk : ∀ C₀, SymCtxTraversesSized env C₀ τ_mid →
      SymCtxTraversesSized env (.variant tid vid disc pre C₀ post) τ := fun C₀ hsz => by
    induction τ with
    | pattern base _ ih =>
      have h1 := ih (by simpa [SymCtxStepTy?, ovsStripPatternsCore] using hstep)
      unfold SymCtxTraversesSized at h1 ⊢; simpa [ovsStripPatternsCore] using h1
    | adt id rs ts cs trs =>
      simp only [SymCtxStepTy?, ovsStripPatternsCore] at hstep
      unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore]
      split at hstep <;> try cases hstep
      rename_i htid; subst htid; simp only [↓reduceIte]
      cases he : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
      | none => simp [he] at hstep
      | some vTys => simp [he] at hstep; simp [hstep, hsz]
    | _ => simp [SymCtxStepTy?, ovsStripPatternsCore] at hstep
  have htgt_mk : ∀ C₀ τ_t, SymCtxTargetTy? env.krate C₀ τ_mid = some τ_t →
      SymCtxTargetTy? env.krate (.variant tid vid disc pre C₀ post) τ = some τ_t := fun C₀ τ_t ht => by
    have hstep₀ : SymCtxStepTy? env.krate (.variant tid vid disc pre C₀ post) τ = some τ_mid :=
      (cb_symCtxStepTy?_variant_ctx env.krate tid vid disc pre C₀ C_i post τ).trans hstep
    simp [SymCtxTargetTy?, hstep₀, ht]
  rcases hc with hsz | ⟨Co, ℓ_s, et, p, Ci, q, τ_r, ρ, inT, el, rfl, h1, h2, h3, h4, h5⟩ |
      ⟨Co, ℓ_s, τ_r, ρ, inT, rfl, h1, h2, h3, h4⟩ | ⟨Co, et, p, Ci, q, τ_s, rfl, h1, h2, h3⟩
  · exact Or.inl (hsz_mk C_i hsz)
  · exact Or.inr (Or.inl ⟨.variant tid vid disc pre Co post, ℓ_s, et, p, Ci, q, τ_r, ρ, inT, el, rfl, hsz_mk Co h1, htgt_mk Co τ_r h2, h3, h4, h5⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨.variant tid vid disc pre Co post, ℓ_s, τ_r, ρ, inT, rfl, h1, hsz_mk Co h2, htgt_mk Co τ_r h3, h4⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨.variant tid vid disc pre Co post, et, p, Ci, q, τ_s, rfl, hsz_mk Co h1, htgt_mk Co τ_s h2, h3⟩))

private theorem cb_placed_ctx_case_wrap_array {env : HiTypeEnv T GF Eff pc}
    {et_a : SymTy} {pre post : List SymVal} {C_i : SymValCtx} {τ τ_mid : SymTy}
    (hstep : SymCtxStepTy? env.krate (.array et_a pre C_i post) τ = some τ_mid)
    (hc : CbPlacedCtxCase env C_i τ_mid) :
    CbPlacedCtxCase env (.array et_a pre C_i post) τ := by
  have hsz_mk : ∀ C₀, SymCtxTraversesSized env C₀ τ_mid →
      SymCtxTraversesSized env (.array et_a pre C₀ post) τ := fun C₀ hsz => by
    induction τ with
    | pattern base _ ih =>
      have h1 := ih (by simpa [SymCtxStepTy?, ovsStripPatternsCore] using hstep)
      unfold SymCtxTraversesSized at h1 ⊢; simpa [ovsStripPatternsCore] using h1
    | array el len =>
      simp only [SymCtxStepTy?, ovsStripPatternsCore, Option.some.injEq] at hstep; subst hstep
      unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore]; exact hsz
    | _ => simp [SymCtxStepTy?, ovsStripPatternsCore] at hstep
  have htgt_mk : ∀ C₀ τ_t, SymCtxTargetTy? env.krate C₀ τ_mid = some τ_t →
      SymCtxTargetTy? env.krate (.array et_a pre C₀ post) τ = some τ_t := fun C₀ τ_t ht => by
    have hstep₀ : SymCtxStepTy? env.krate (.array et_a pre C₀ post) τ = some τ_mid :=
      (cb_symCtxStepTy?_array_ctx env.krate et_a pre C₀ C_i post τ).trans hstep
    simp [SymCtxTargetTy?, hstep₀, ht]
  rcases hc with hsz | ⟨Co, ℓ_s, et, p, Ci, q, τ_r, ρ, inT, el, rfl, h1, h2, h3, h4, h5⟩ |
      ⟨Co, ℓ_s, τ_r, ρ, inT, rfl, h1, h2, h3, h4⟩ | ⟨Co, et, p, Ci, q, τ_s, rfl, h1, h2, h3⟩
  · exact Or.inl (hsz_mk C_i hsz)
  · exact Or.inr (Or.inl ⟨.array et_a pre Co post, ℓ_s, et, p, Ci, q, τ_r, ρ, inT, el, rfl, hsz_mk Co h1, htgt_mk Co τ_r h2, h3, h4, h5⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨.array et_a pre Co post, ℓ_s, τ_r, ρ, inT, rfl, h1, hsz_mk Co h2, htgt_mk Co τ_r h3, h4⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨.array et_a pre Co post, et, p, Ci, q, τ_s, rfl, hsz_mk Co h1, htgt_mk Co τ_s h2, h3⟩))

private theorem cb_placed_ctx_case_wrap_box {env : HiTypeEnv T GF Eff pc}
    {C_i : SymValCtx} {τ τ_mid : SymTy}
    (hstep : SymCtxStepTy? env.krate (.box C_i) τ = some τ_mid)
    (hc : CbPlacedCtxCase env C_i τ_mid) :
    CbPlacedCtxCase env (.box C_i) τ := by
  have hsz_mk : ∀ C₀, SymCtxTraversesSized env C₀ τ_mid →
      SymCtxTraversesSized env (.box C₀) τ := fun C₀ hsz => by
    induction τ with
    | pattern base _ ih =>
      have h1 := ih (by simpa [SymCtxStepTy?, ovsStripPatternsCore] using hstep)
      unfold SymCtxTraversesSized at h1 ⊢; simpa [ovsStripPatternsCore] using h1
    | box inT =>
      simp only [SymCtxStepTy?, ovsStripPatternsCore, Option.some.injEq] at hstep; subst hstep
      unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore]; exact hsz
    | _ => simp [SymCtxStepTy?, ovsStripPatternsCore] at hstep
  have htgt_mk : ∀ C₀ τ_t, SymCtxTargetTy? env.krate C₀ τ_mid = some τ_t →
      SymCtxTargetTy? env.krate (.box C₀) τ = some τ_t := fun C₀ τ_t ht => by
    have hstep₀ : SymCtxStepTy? env.krate (.box C₀) τ = some τ_mid :=
      (cb_symCtxStepTy?_box_ctx env.krate C₀ C_i τ).trans hstep
    simp [SymCtxTargetTy?, hstep₀, ht]
  rcases hc with hsz | ⟨Co, ℓ_s, et, p, Ci, q, τ_r, ρ, inT, el, rfl, h1, h2, h3, h4, h5⟩ |
      ⟨Co, ℓ_s, τ_r, ρ, inT, rfl, h1, h2, h3, h4⟩ | ⟨Co, et, p, Ci, q, τ_s, rfl, h1, h2, h3⟩
  · exact Or.inl (hsz_mk C_i hsz)
  · exact Or.inr (Or.inl ⟨.box Co, ℓ_s, et, p, Ci, q, τ_r, ρ, inT, el, rfl, hsz_mk Co h1, htgt_mk Co τ_r h2, h3, h4, h5⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨.box Co, ℓ_s, τ_r, ρ, inT, rfl, h1, hsz_mk Co h2, htgt_mk Co τ_r h3, h4⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨.box Co, et, p, Ci, q, τ_s, rfl, hsz_mk Co h1, htgt_mk Co τ_s h2, h3⟩))

private theorem cb_placed_ctx_case_wrap_borrowMut_sized {env : HiTypeEnv T GF Eff pc}
    {ℓ : LLBC.Loan} {C_i : SymValCtx} {τ : SymTy} {ρ : RegionVar} {innerTy : SymTy}
    (hstrip : ovsStripPatternsCore τ = .ref ρ innerTy .Mut)
    (hsized : isUnsizedTarget env innerTy = false)
    (hc : CbPlacedCtxCase env C_i innerTy) :
    CbPlacedCtxCase env (.borrowMut ℓ C_i) τ := by
  have hstep : ∀ C₀, SymCtxStepTy? env.krate (.borrowMut ℓ C₀) τ = some innerTy := fun C₀ => by
    simp [SymCtxStepTy?, hstrip]
  have hsz_mk : ∀ C₀, SymCtxTraversesSized env C₀ innerTy →
      SymCtxTraversesSized env (.borrowMut ℓ C₀) τ := fun C₀ hsz => by
    unfold SymCtxTraversesSized; rw [hstrip]; exact ⟨hsized, hsz⟩
  have htgt_mk : ∀ C₀ τ_t, SymCtxTargetTy? env.krate C₀ innerTy = some τ_t →
      SymCtxTargetTy? env.krate (.borrowMut ℓ C₀) τ = some τ_t := fun C₀ τ_t ht => by
    simp [SymCtxTargetTy?, hstep C₀, ht]
  rcases hc with hsz | ⟨Co, ℓ_s, et, p, Ci, q, τ_r, ρ', inT, el, rfl, h1, h2, h3, h4, h5⟩ |
      ⟨Co, ℓ_s, τ_r, ρ', inT, rfl, h1, h2, h3, h4⟩ | ⟨Co, et, p, Ci, q, τ_s, rfl, h1, h2, h3⟩
  · exact Or.inl (hsz_mk C_i hsz)
  · exact Or.inr (Or.inl ⟨.borrowMut ℓ Co, ℓ_s, et, p, Ci, q, τ_r, ρ', inT, el, rfl, hsz_mk Co h1, htgt_mk Co τ_r h2, h3, h4, h5⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨.borrowMut ℓ Co, ℓ_s, τ_r, ρ', inT, rfl, h1, hsz_mk Co h2, htgt_mk Co τ_r h3, h4⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨.borrowMut ℓ Co, et, p, Ci, q, τ_s, rfl, hsz_mk Co h1, htgt_mk Co τ_s h2, h3⟩))

private theorem cb_placed_ctx_case_wrap_pattern {env : HiTypeEnv T GF Eff pc}
    {C : SymValCtx} {base : SymTy} {pat : TypePattern} (hne : C ≠ .hole)
    (hc : CbPlacedCtxCase env C base) :
    CbPlacedCtxCase env C (.pattern base pat) := by
  rcases hc with h | ⟨Co, ℓ_s, et, p, Ci, q, τ_r, ρ, inT, el, heq, h1, h2, h3, h4, h5⟩ |
      ⟨Co, ℓ_s, τ_r, ρ, inT, heq, h1, h2, h3, h4⟩ | ⟨Co, et, p, Ci, q, τ_s, heq, h1, h2, h3⟩
  · exact Or.inl ((cb_symCtxTraversesSized_pattern_iff env hne).mpr h)
  · by_cases h0 : Co = .hole
    · subst h0
      exact Or.inr (Or.inl ⟨.hole, ℓ_s, et, p, Ci, q, .pattern τ_r pat, ρ, inT, el, heq,
        (by simp [SymCtxTraversesSized]),
        (by simp [SymCtxTargetTy?] at h2; subst h2; rfl),
        (by simpa [ovsStripPatternsCore] using h3), h4, h5⟩)
    · exact Or.inr (Or.inl ⟨Co, ℓ_s, et, p, Ci, q, τ_r, ρ, inT, el, heq,
        (cb_symCtxTraversesSized_pattern_iff env h0).mpr h1,
        (cb_symCtxTargetTy?_pattern_eq env.krate h0).symm ▸ h2, h3, h4, h5⟩)
  · by_cases h0 : Co = .hole
    · subst h0
      exact Or.inr (Or.inr (Or.inl ⟨.hole, ℓ_s, .pattern τ_r pat, ρ, inT, heq, h1,
        (by simp [SymCtxTraversesSized]),
        (by simp [SymCtxTargetTy?] at h3; subst h3; rfl),
        (by simpa [ovsStripPatternsCore] using h4)⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨Co, ℓ_s, τ_r, ρ, inT, heq, h1,
        (cb_symCtxTraversesSized_pattern_iff env h0).mpr h2,
        (cb_symCtxTargetTy?_pattern_eq env.krate h0).symm ▸ h3, h4⟩))
  · by_cases h0 : Co = .hole
    · subst h0
      exact Or.inr (Or.inr (Or.inr ⟨.hole, et, p, Ci, q, .pattern τ_s pat, heq,
        (by simp [SymCtxTraversesSized]),
        (by simp [SymCtxTargetTy?] at h2; subst h2; rfl),
        (by rcases h3 with ⟨el, hel⟩ | ⟨el, n, hel⟩
            · exact Or.inl ⟨el, by simpa [ovsStripPatternsCore] using hel⟩
            · exact Or.inr ⟨el, n, by simpa [ovsStripPatternsCore] using hel⟩)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨Co, et, p, Ci, q, τ_s, heq,
        (cb_symCtxTraversesSized_pattern_iff env h0).mpr h1,
        (cb_symCtxTargetTy?_pattern_eq env.krate h0).symm ▸ h2, h3⟩))

private theorem cb_placed_ctx_split_aux
    (env : HiTypeEnv T GF Eff pc)
    (huns_only_slice : ∀ τ_u, isUnsizedTarget env τ_u = true → ∃ el, ovsStripPatternsCore τ_u = .slice el)
    (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (C : SymValCtx) (τ : SymTy) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal),
      C.insideLoanShr = false →
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        ⌜CbPlacedCtxCase env C τ⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc
  | .hole, τ, _, _, _, _ => by
    iintro H; isplitr; · ipureintro; exact Or.inl (by unfold SymCtxTraversesSized; trivial)
    iexact H
  | .loanShr _ _, _, _, _, _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .tuple pre C_i post, τ, F, v_hole, v_llbc, hns => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases τ with
    | pattern base pat =>
      iintro H
      icases (cb_ownValLoanFrac_peel_pattern (C := .tuple pre C_i post) (by simp) hns) $$ H with H_b
      icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt (.tuple pre C_i post) base F v_hole v_llbc hns) $$ H_b with
        ⟨%hc_b, H_b'⟩
      isplitr; · ipureintro; exact cb_placed_ctx_case_wrap_pattern (by simp) hc_b
      · iapply (cb_ownValLoanFrac_repack_pattern (C := .tuple pre C_i post) (by simp) hns); iexact H_b'
    | tuple τs =>
      cases v_llbc with
      | tuple vs =>
        dsimp only [SymValCtx.plug]
        iintro H
        icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) τs vs).mp $$ H with
          ⟨%⟨htlen, hvlen⟩, Hlist⟩
        have hlt : pre.length < τs.length := by rw [← htlen]; simp
        obtain ⟨τ_pre, τ_post, hteq, hτp⟩ : ∃ tp tq, τs = tp ++ τs[pre.length] :: tq ∧ tp.length = pre.length :=
          ⟨τs.take pre.length, τs.drop (pre.length + 1),
            by rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop],
            by simp [Nat.min_eq_left (Nat.le_of_lt hlt)]⟩
        have hlt_v : pre.length < vs.length := by rw [hvlen]; simp
        obtain ⟨vs_pre, v_el, vs_post, hveq, hvsp⟩ : ∃ vp ve vq, vs = vp ++ ve :: vq ∧ vp.length = pre.length :=
          ⟨vs.take pre.length, vs[pre.length], vs.drop (pre.length + 1),
            by rw [← List.drop_eq_getElem_cons hlt_v, List.take_append_drop],
            by simp [Nat.min_eq_left (Nat.le_of_lt hlt_v)]⟩
        irevert Hlist; rw [hteq, hveq]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
          τ_pre (τs[pre.length]) τ_post vs_pre v_el vs_post hτp hvsp).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt C_i (τs[pre.length]) (F.atIdx pre.length) v_hole v_el hns_i) $$ Hmid with
          ⟨%hc_i, Hmid'⟩
        have hstep : SymCtxStepTy? env.krate (.tuple pre C_i post) (.tuple (τ_pre ++ τs[pre.length] :: τ_post)) = some (τs[pre.length]) := by
          simp [SymCtxStepTy?, ovsStripPatternsCore, hτp]
        isplitr
        · ipureintro; exact cb_placed_ctx_case_wrap_tuple hstep hc_i
        · iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) (τ_pre ++ τs[pre.length] :: τ_post)
            (vs_pre ++ v_el :: vs_post)).mpr
          isplitr; · ipureintro; exact ⟨hteq ▸ htlen, hveq ▸ hvlen⟩
          iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
            τ_pre (τs[pre.length]) τ_post vs_pre v_el vs_post hτp hvsp).mpr
          iframe Hmid' Hpre Hpost
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | adt id rs ts cs trs =>
      cases v_llbc with
      | tuple vs =>
        dsimp only [SymValCtx.plug]
        cases hst : structFieldSymTys? env.krate id rs ts cs trs with
        | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hst]; iintro %hf; exact False.elim hf
        | some fTys =>
          iintro H
          icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) id rs ts cs trs vs hst).mp $$ H with
            ⟨%⟨hflen, hvlen⟩, Hlist⟩
          have hlt : pre.length < fTys.length := by rw [← hflen]; simp
          obtain ⟨τ_pre, τ_post, hfeq, hτp⟩ : ∃ tp tq, fTys = tp ++ fTys[pre.length] :: tq ∧ tp.length = pre.length :=
            ⟨fTys.take pre.length, fTys.drop (pre.length + 1),
              by rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop],
              by simp [Nat.min_eq_left (Nat.le_of_lt hlt)]⟩
          have hlt_v : pre.length < vs.length := by rw [hvlen]; simp
          obtain ⟨vs_pre, v_el, vs_post, hveq, hvsp⟩ : ∃ vp ve vq, vs = vp ++ ve :: vq ∧ vp.length = pre.length :=
            ⟨vs.take pre.length, vs[pre.length], vs.drop (pre.length + 1),
              by rw [← List.drop_eq_getElem_cons hlt_v, List.take_append_drop],
              by simp [Nat.min_eq_left (Nat.le_of_lt hlt_v)]⟩
          have hst' := hst; rw [hfeq] at hst'
          irevert Hlist; rw [hfeq, hveq]; iintro Hlist
          icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
            τ_pre (fTys[pre.length]) τ_post vs_pre v_el vs_post hτp hvsp).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
          icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt C_i (fTys[pre.length]) (F.atIdx pre.length) v_hole v_el hns_i) $$ Hmid with
            ⟨%hc_i, Hmid'⟩
          have hstep : SymCtxStepTy? env.krate (.tuple pre C_i post) (.adt id rs ts cs trs) = some (fTys[pre.length]) :=
            cb_symCtxStepTy?_tuple_of_struct hst' (by simp [hτp])
          isplitr
          · ipureintro; exact cb_placed_ctx_case_wrap_tuple hstep hc_i
          · iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) id rs ts cs trs
              (vs_pre ++ v_el :: vs_post) hst').mpr
            isplitr; · ipureintro; exact ⟨hfeq ▸ hflen, hveq ▸ hvlen⟩
            iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
              τ_pre (fTys[pre.length]) τ_post vs_pre v_el vs_post hτp hvsp).mpr
            iframe Hmid' Hpre Hpost
      | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | .variant tid vid disc pre C_i post, τ, F, v_hole, v_llbc, hns => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases τ with
    | pattern base pat =>
      iintro H
      icases (cb_ownValLoanFrac_peel_pattern (C := .variant tid vid disc pre C_i post) (by simp) hns) $$ H with H_b
      icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt (.variant tid vid disc pre C_i post) base F v_hole v_llbc hns) $$ H_b with
        ⟨%hc_b, H_b'⟩
      isplitr; · ipureintro; exact cb_placed_ctx_case_wrap_pattern (by simp) hc_b
      · iapply (cb_ownValLoanFrac_repack_pattern (C := .variant tid vid disc pre C_i post) (by simp) hns); iexact H_b'
    | adt tid' rs ts cs trs =>
      dsimp only [SymValCtx.plug]
      cases v_llbc with
      | variant d' vs =>
        by_cases htid : tid = tid'
        · subst htid; by_cases hd : disc = d'
          · subst hd
            cases hen : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
            | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; exact False.elim hf
            | some vTys =>
              iintro H
              icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc
                (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs hen).mp $$ H with ⟨%⟨hvlen, hvsl⟩, Hlist⟩
              have hlt : pre.length < vTys.length := by rw [← hvlen]; simp
              obtain ⟨τ_pre, τ_post, hveq, hτp⟩ : ∃ tp tq, vTys = tp ++ vTys[pre.length] :: tq ∧ tp.length = pre.length :=
                ⟨vTys.take pre.length, vTys.drop (pre.length + 1),
                  by rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop],
                  by simp [Nat.min_eq_left (Nat.le_of_lt hlt)]⟩
              have hlt_v : pre.length < vs.length := by rw [hvsl]; simp
              obtain ⟨vs_pre, v_el, vs_post, hveq_v, hvsp⟩ : ∃ vp ve vq, vs = vp ++ ve :: vq ∧ vp.length = pre.length :=
                ⟨vs.take pre.length, vs[pre.length], vs.drop (pre.length + 1),
                  by rw [← List.drop_eq_getElem_cons hlt_v, List.take_append_drop],
                  by simp [Nat.min_eq_left (Nat.le_of_lt hlt_v)]⟩
              have hen' := hen; rw [hveq] at hen'
              irevert Hlist; rw [hveq, hveq_v]; iintro Hlist
              icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
                τ_pre (vTys[pre.length]) τ_post vs_pre v_el vs_post hτp hvsp).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
              icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt C_i (vTys[pre.length]) (F.atIdx pre.length) v_hole v_el hns_i) $$ Hmid with
                ⟨%hc_i, Hmid'⟩
              have hstep : SymCtxStepTy? env.krate (.variant tid vid disc pre C_i post) (.adt tid rs ts cs trs) = some (vTys[pre.length]) := by
                simp [SymCtxStepTy?, ovsStripPatternsCore, hen', hτp]
              isplitr
              · ipureintro; exact cb_placed_ctx_case_wrap_variant hstep hc_i
              · iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc
                  (pre ++ C_i.plug v_hole :: post) rs ts cs trs (vs_pre ++ v_el :: vs_post) hen').mpr
                isplitr; · ipureintro; exact ⟨hveq ▸ hvlen, hveq_v ▸ hvsl⟩
                iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
                  τ_pre (vTys[pre.length]) τ_post vs_pre v_el vs_post hτp hvsp).mpr
                iframe Hmid' Hpre Hpost
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne hd]; iintro %hf; exact False.elim hf
        · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne htid]; iintro %hf; exact False.elim hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | .array et_a pre C_i post, τ, F, v_hole, v_llbc, hns => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases τ with
    | pattern base pat =>
      iintro H
      icases (cb_ownValLoanFrac_peel_pattern (C := .array et_a pre C_i post) (by simp) hns) $$ H with H_b
      icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt (.array et_a pre C_i post) base F v_hole v_llbc hns) $$ H_b with
        ⟨%hc_b, H_b'⟩
      isplitr; · ipureintro; exact cb_placed_ctx_case_wrap_pattern (by simp) hc_b
      · iapply (cb_ownValLoanFrac_repack_pattern (C := .array et_a pre C_i post) (by simp) hns); iexact H_b'
    | array elemTy len =>
      dsimp only [SymValCtx.plug]
      cases v_llbc with
      | array vs =>
        iintro H
        icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et_a elemTy (pre ++ C_i.plug v_hole :: post) len vs).mp $$ H with
          ⟨%⟨hlen_a, hvsl⟩, Hlist⟩
        have hlen_es : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        have hlt_v : pre.length < vs.length := by rw [hvsl]; simp
        obtain ⟨vs_pre, v_el, vs_post, hveq_v, hvsp⟩ : ∃ vp ve vq, vs = vp ++ ve :: vq ∧ vp.length = pre.length :=
          ⟨vs.take pre.length, vs[pre.length], vs.drop (pre.length + 1),
            by rw [← List.drop_eq_getElem_cons hlt_v, List.take_append_drop],
            by simp [Nat.min_eq_left (Nat.le_of_lt hlt_v)]⟩
        irevert Hlist; rw [hveq_v, hlen_es, ovs_replicate_split elemTy pre.length post.length]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
          vs_pre v_el vs_post (by simp) hvsp).mp $$ Hlist with ⟨Hmid, Hpre, Hpost⟩
        icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt C_i elemTy (F.atIdx pre.length) v_hole v_el hns_i) $$ Hmid with
          ⟨%hc_i, Hmid'⟩
        have hstep : SymCtxStepTy? env.krate (.array et_a pre C_i post) (.array elemTy len) = some elemTy := by
          simp [SymCtxStepTy?, ovsStripPatternsCore]
        isplitr
        · ipureintro; exact cb_placed_ctx_case_wrap_array hstep hc_i
        · iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et_a elemTy (pre ++ C_i.plug v_hole :: post) len
            (vs_pre ++ v_el :: vs_post)).mpr
          isplitr; · ipureintro; exact ⟨hlen_a, hveq_v ▸ hvsl⟩
          rw [hlen_es, ovs_replicate_split elemTy pre.length post.length]
          iapply (ovsOwnValLoanFracList_focus_at0 env L Γ Γ_symB S γt F pre (C_i.plug v_hole) post
            (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
            vs_pre v_el vs_post (by simp) hvsp).mpr
          iframe Hmid' Hpre Hpost
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | .box C_i, τ, F, v_hole, v_llbc, hns => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    cases τ with
    | pattern base pat =>
      iintro H
      icases (cb_ownValLoanFrac_peel_pattern (C := .box C_i) (by simp) hns) $$ H with H_b
      icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt (.box C_i) base F v_hole v_llbc hns) $$ H_b with
        ⟨%hc_b, H_b'⟩
      isplitr; · ipureintro; exact cb_placed_ctx_case_wrap_pattern (by simp) hc_b
      · iapply (cb_ownValLoanFrac_repack_pattern (C := .box C_i) (by simp) hns); iexact H_b'
    | box innerTy =>
      dsimp only [SymValCtx.plug]
      cases v_llbc with
      | box p_h iv =>
        iintro H
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_h iv).mp $$ H with H_in
        icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt C_i innerTy F.atInner v_hole iv hns_i) $$ H_in with ⟨%hc_i, H_in'⟩
        have hstep : SymCtxStepTy? env.krate (.box C_i) (.box innerTy) = some innerTy := by
          simp [SymCtxStepTy?, ovsStripPatternsCore]
        isplitr
        · ipureintro; exact cb_placed_ctx_case_wrap_box hstep hc_i
        · iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) innerTy p_h iv).mpr
          iexact H_in'
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | .slice et pre C_i post, τ, F, v_hole, v_llbc, hns => by
    cases τ with
    | pattern base pat =>
      iintro H
      icases (cb_ownValLoanFrac_peel_pattern (C := .slice et pre C_i post) (by simp) hns) $$ H with H_b
      icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt (.slice et pre C_i post) base F v_hole v_llbc hns) $$ H_b with
        ⟨%hc_b, H_b'⟩
      isplitr; · ipureintro; exact cb_placed_ctx_case_wrap_pattern (by simp) hc_b
      · iapply (cb_ownValLoanFrac_repack_pattern (C := .slice et pre C_i post) (by simp) hns); iexact H_b'
    | slice elemTy =>
      iintro H; isplitr; · ipureintro; exact Or.inr (Or.inr (Or.inr ⟨.hole, et, pre, C_i, post, .slice elemTy, rfl, (by unfold SymCtxTraversesSized; trivial), rfl, Or.inl ⟨elemTy, rfl⟩⟩))
      iexact H
    | array elemTy len =>
      iintro H; isplitr; · ipureintro; exact Or.inr (Or.inr (Or.inr ⟨.hole, et, pre, C_i, post, .array elemTy len, rfl, (by unfold SymCtxTraversesSized; trivial), rfl, Or.inr ⟨elemTy, len, rfl⟩⟩))
      iexact H
    | _ => dsimp only [SymValCtx.plug]; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | .borrowMut ℓ C_i, τ, F, v_hole, v_llbc, hns => by
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    have hplug_bm : (SymValCtx.borrowMut ℓ C_i).plug v_hole = .borrowMut ℓ (C_i.plug v_hole) := rfl
    iintro H
    irevert H; rw [hplug_bm]; iintro H
    icases (cb_ownValLoanFrac_borrowMut_strip (inner := C_i.plug v_hole) τ) $$ H with ⟨%⟨ρ, innerTy, hstrip⟩, H⟩
    cases huns : isUnsizedTarget env innerTy
    · cases τ with
      | pattern base pat =>
        irevert H; rw [← hplug_bm]; iintro H
        icases (cb_ownValLoanFrac_peel_pattern (C := .borrowMut ℓ C_i) (by simp) hns) $$ H with H_b
        icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt (.borrowMut ℓ C_i) base F v_hole v_llbc hns) $$ H_b with
          ⟨%hc_b, H_b'⟩
        isplitr; · ipureintro; exact cb_placed_ctx_case_wrap_pattern (by simp) hc_b
        · iapply (cb_ownValLoanFrac_repack_pattern (C := .borrowMut ℓ C_i) (by simp) hns); iexact H_b'
      | ref ρ₀ in₀ rk =>
        simp only [ovsStripPatternsCore, SymTy.ref.injEq] at hstrip
        rcases hstrip with ⟨rfl, rfl, rfl⟩
        icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) ρ₀ in₀ v_llbc huns).mp $$ H with
          ⟨%v_in, %hv_eq, H_in⟩
        icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt C_i in₀ F.atInner v_hole v_in hns_i) $$ H_in with
          ⟨%hc_i, H_in'⟩
        isplitr
        · ipureintro; exact cb_placed_ctx_case_wrap_borrowMut_sized (by rfl) huns hc_i
        · iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ (C_i.plug v_hole) ρ₀ in₀ v_llbc huns).mpr
          iexists v_in; isplitr; · ipureintro; exact hv_eq
          iexact H_in'
      | _ => cases hstrip
    · obtain ⟨el_u, hel_u⟩ := huns_only_slice innerTy huns
      cases C_i with
      | hole =>
        isplitr; · ipureintro; exact Or.inr (Or.inr (Or.inl ⟨.hole, ℓ, τ, ρ, innerTy, rfl, huns, (by simp [SymCtxTraversesSized]), rfl, hstrip⟩))
        iexact H
      | slice et pre C_in post =>
        isplitr
        · ipureintro
          exact Or.inr (Or.inl ⟨.hole, ℓ, et, pre, C_in, post, τ, ρ, innerTy, el_u,
            rfl, (by simp [SymCtxTraversesSized]), rfl, hstrip, hel_u, huns⟩)
        iexact H
      | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns_i
      | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | box _ | borrowMut _ _ =>
        iexfalso
        have hbad : ∀ (C_cur : SymValCtx) (τ_b : SymTy) (v_l : LLBCVal),
            C_cur ≠ .hole → C_cur.insideLoanShr = false →
            (∀ et pre Ci post, C_cur ≠ .slice et pre Ci post) →
            ovsStripPatternsCore τ_b = .ref ρ innerTy .Mut →
            OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ (C_cur.plug v_hole)) τ_b v_l ⊢@{IProp GF} ⌜False⌝ := by
          intro C_cur τ_b v_l hne_cur hns_cur hnsl_cur
          induction τ_b with
          | pattern base pat ih =>
            intro hs
            have hp0 : (SymValCtx.borrowMut ℓ C_cur).plug v_hole = .borrowMut ℓ (C_cur.plug v_hole) := rfl
            have hns_bm : (SymValCtx.borrowMut ℓ C_cur).insideLoanShr = false := by
              simpa [SymValCtx.insideLoanShr] using hns_cur
            have hpeel : OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ (C_cur.plug v_hole)) (.pattern base pat) v_l ⊢@{IProp GF}
                OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ (C_cur.plug v_hole)) base v_l := by
              rw [← hp0]; exact cb_ownValLoanFrac_peel_pattern (C := .borrowMut ℓ C_cur) (by simp) hns_bm
            exact hpeel.trans (ih (by simpa [ovsStripPatternsCore] using hs))
          | ref ρ₀ in₀ rk =>
            intro hs; simp only [ovsStripPatternsCore, SymTy.ref.injEq] at hs
            rcases hs with ⟨rfl, rfl, rfl⟩
            unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [huns, ↓reduceIte]
            cases hsem : env.resolveSem? in₀ with
            | none => dsimp only; exact .rfl
            | some I =>
              dsimp only; iintro ⟨%ℓ_w, %p', %v_in, _, _, _, _, Hfr⟩
              have hbad_in : ∀ (τ_in : SymTy) (v_in : LLBCVal) (F_in : BorShrFracMap),
                  (∀ et pre Ci post, C_cur ≠ .slice et pre Ci post) →
                  ovsStripPatternsCore τ_in = .slice el_u →
                  OwnValLoanFrac env L Γ Γ_symB S γt F_in (C_cur.plug v_hole) τ_in v_in ⊢@{IProp GF} ⌜False⌝ := by
                intro τ_in v_in F_in hnsl_cur
                induction τ_in with
                | pattern base' pat' ih' =>
                  intro hs_in
                  exact (cb_ownValLoanFrac_peel_pattern hne_cur hns_cur).trans
                    (ih' (by simpa [ovsStripPatternsCore] using hs_in))
                | slice _ =>
                  intro _; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
                  cases C_cur with
                  | hole => exact absurd rfl hne_cur
                  | loanShr _ _ => simp [SymValCtx.insideLoanShr] at hns_cur
                  | slice et pre Ci post => exact absurd rfl (hnsl_cur et pre Ci post)
                  | _ => dsimp only [SymValCtx.plug]; iintro %hf; exact False.elim hf
                | _ => intro hs_in; simp [ovsStripPatternsCore] at hs_in
              iapply (hbad_in in₀ v_in F.atInner hnsl_cur hel_u); unfold OwnValLoanFrac; iexact Hfr
          | _ => intro hs; cases hs
        iapply (hbad _ τ v_llbc (by simp) hns_i (fun _ _ _ _ h => by cases h) hstrip); iexact H
termination_by C τ _ _ _ => (sizeOf C, sizeOf τ)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp only [SymTy.pattern.sizeOf_spec]; omega)
    | (apply Prod.Lex.right; omega)

private theorem cb_ownValCtxShape_repl_apply {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal}
    (hsh : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl) :
    repl v_sub = v_llbc := by
  induction hsh with
  | hole => rfl
  | pattern _ _ _ ih => exact ih
  | tuple _ _ _ _ _ ih | struct _ _ _ _ _ _ ih | variant _ _ _ _ _ _ ih
  | array _ _ _ ih | slice _ _ _ ih => dsimp only; rw [ih]
  | box _ ih | borrowMut _ _ ih | loanShrUnpinned _ _ ih => dsimp only; rw [ih]

private theorem cb_symTyAppCompat_unwrap_refMut_slice {env : HiTypeEnv T GF Eff pc}
    {τ_ref : SymTy} {t_ref : TyApp} {ρ : RegionVar} {innerTy elemTy : SymTy}
    (hstrip : ovsStripPatternsCore τ_ref = .ref ρ innerTy .Mut)
    (hs_in : ovsStripPatternsCore innerTy = .slice elemTy)
    (hcomp : SymTyAppCompat env τ_ref t_ref) :
    innerTy = .slice elemTy ∧ ∃ t_elem : TyApp, SymTyAppCompat env elemTy t_elem := by
  have peel_in : ∀ {τ_s : SymTy} {t_s : TyApp},
      ovsStripPatternsCore τ_s = .slice elemTy → SymTyAppCompat env τ_s t_s →
      τ_s = .slice elemTy ∧ ∃ t_elem, SymTyAppCompat env elemTy t_elem := by
    intro τ_s t_s hs hc
    induction hc with
    | typeVar _ _ _ _ _ _ _ _ ih | adtAlias _ _ _ _ _ _ _ _ _ _ _ _ ih
    | patternPoly _ _ _ _ _ _ _ _ _ _ ih => exact ih hs
    | patternSym hne _ => exact False.elim (hne elemTy hs)
    | slice _ _ _ _ _ hc_el =>
      simp only [ovsStripPatternsCore, SymTy.slice.injEq] at hs; subst hs; exact ⟨rfl, _, hc_el⟩
    | @hiResolved τ₀ τ _ H _ _ heq hres hsz =>
      have hoph_slice : ∀ {τ₁ : SymTy} {s : SymTy},
          ophShapeErase τ₁ = .slice s → ∃ e₀, τ₁ = .slice e₀ := fun {τ₁} {s} h => by
        cases τ₁ <;> simp [ophShapeErase] at h; exact ⟨_, rfl⟩
      have hslice_uns : ∀ {e₀ : SymTy} {H₀ : HiTyRel T GF Eff pc},
          env.resolve? (.slice e₀) = some H₀ → H₀.semInterp.resolvedTy.pointee.layout.isSized = false := by
        intro e₀ H₀ hres₀
        dsimp only [HiTypeEnv.resolve?] at hres₀
        rw [resolveSymHiTyRel?.eq_def] at hres₀; dsimp only at hres₀
        cases hr : resolveSymHiTyRel? env e₀ with
        | none => rw [hr] at hres₀; cases hres₀
        | some H_el =>
          rw [hr] at hres₀; dsimp only at hres₀; split at hres₀
          · cases hres₀; exact (sliceSemBridge_direct pc H_el.semInterp ‹_› H_el.zeroShareSteps).slice_unsized
          · cases hres₀
      exfalso
      cases τ with
      | slice e' =>
        simp only [RegionShapeEq, ophShapeErase] at heq
        obtain ⟨e₀, rfl⟩ := hoph_slice heq
        have hf := hslice_uns hres; rw [hsz] at hf; cases hf
      | pattern _ _ =>
        exact False.elim (by simpa [SymTyIsLeafOrOpaque] using ‹SymTyIsLeafOrOpaque env.krate τ₀›.of_regionShapeEq heq)
      | _ => simp [ovsStripPatternsCore] at hs
    | _ => simp [ovsStripPatternsCore] at hs
  induction hcomp with
  | typeVar _ _ _ _ _ _ _ _ ih | adtAlias _ _ _ _ _ _ _ _ _ _ _ _ ih
  | patternPoly _ _ _ _ _ _ _ _ _ _ ih => exact ih hstrip
  | patternSym _ _ ih => exact ih (by simpa [ovsStripPatternsCore] using hstrip)
  | refMut _ _ _ _ _ hcomp_in =>
    simp only [ovsStripPatternsCore, SymTy.ref.injEq] at hstrip
    rcases hstrip with ⟨_, rfl, _⟩
    exact peel_in hs_in hcomp_in
  | @hiResolved τ₀ τ _ _ _ _ heq _ _ =>
    have hlo := ‹SymTyIsLeafOrOpaque env.krate τ₀›.of_regionShapeEq heq
    clear heq
    revert hlo hstrip
    cases τ with
    | ref _ _ rk => cases rk <;> simp [SymTyIsLeafOrOpaque, ovsStripPatternsCore]
    | _ => simp [SymTyIsLeafOrOpaque, ovsStripPatternsCore]
  | _ => cases hstrip

omit [LLBCBaseGS GF] in
private theorem cb_bigSepL_split_at {α : Type _} {P : Nat → α → IProp GF}
    (pre_l : List α) (x : α) (post_l : List α) :
    ([∗list] i ↦ v ∈ (pre_l ++ x :: post_l), P i v) ⊢@{IProp GF}
      P pre_l.length x ∗
      (∀ x', P pre_l.length x' -∗ ([∗list] i ↦ v ∈ (pre_l ++ x' :: post_l), P i v)) := by
  iintro H
  icases (BigSepL.bigSepL_append (PROP := IProp GF)).mp $$ H with ⟨Hpre, Hcons⟩
  icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Hcons with ⟨Hx, Hpost⟩
  isplitl [Hx]
  · irevert Hx; simp only [Nat.zero_add]; iintro Hx; iexact Hx
  iintro %x' Hx'
  iapply (BigSepL.bigSepL_append (PROP := IProp GF)).mpr
  isplitl [Hpre]; · iexact Hpre
  iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
  isplitl [Hx']
  · irevert Hx'; simp only [Nat.zero_add]; iintro Hx'; iexact Hx'
  · iexact Hpost

private theorem cb_ownValLoanFrac_borrowMut_unsized_resolveSem
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {F : BorShrFracMap} {ℓ : LLBC.Loan} {v_in : SymVal}
    {ρ : RegionVar} {inT : SymTy} {v_llbc : LLBCVal}
    (huns : isUnsizedTarget env inT = true) :
    ∀ τ : SymTy, ovsStripPatternsCore τ = .ref ρ inT .Mut →
      OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) τ v_llbc ⊢@{IProp GF}
        ⌜∃ I, env.resolveSem? inT = some I⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) τ v_llbc
  | .pattern base pat, hs => by
    have hnot : ∀ t ℓ' σ sn, SymVal.borrowMut ℓ v_in ≠ .bot t ∧ SymVal.borrowMut ℓ v_in ≠ .loanMut ℓ' t ∧
        SymVal.borrowMut ℓ v_in ≠ .ignored t ∧ SymVal.borrowMut ℓ v_in ≠ .sym σ t ∧
        SymVal.borrowMut ℓ v_in ≠ .symB σ t ∧ SymVal.borrowMut ℓ v_in ≠ .loanShr ℓ' sn :=
      fun _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    iintro H
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) base pat v_llbc hnot).1 $$ H with H'
    icases (cb_ownValLoanFrac_borrowMut_unsized_resolveSem huns base (by simpa [ovsStripPatternsCore] using hs)) $$ H' with ⟨%hsem, H''⟩
    isplitr; · ipureintro; exact hsem
    iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) base pat v_llbc hnot).2
    iexact H''
  | .ref ρ₀ in₀ .Mut, hs => by
    simp only [ovsStripPatternsCore, SymTy.ref.injEq] at hs
    rcases hs with ⟨rfl, rfl, _⟩
    cases hsem : env.resolveSem? in₀ with
    | none =>
      unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
      simp only [huns, ↓reduceIte, hsem]; iintro %hf; exact False.elim hf
    | some I =>
      iintro H; isplitr; · { ipureintro; exact ⟨I, rfl⟩ }; iexact H
  | .ref _ _ .Shared, hs | .scalar _, hs | .tuple _, hs | .array _ _, hs | .slice _, hs
  | .adt _ _ _ _ _, hs | .box _, hs | .rawPtr _ _, hs | .fnDef _ _, hs | .fnPtr _ _, hs
  | .typeVar _, hs | .traitType _ _, hs | .never, hs => by simp [ovsStripPatternsCore] at hs

private theorem cb_ownValCtxShape_repl_ne_bot_of_ne_bot {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ τ_sub : SymTy} {v_llbc v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hsh : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl) :
    ∀ u, u ≠ .bot → repl u ≠ .bot := by
  intro u hu
  induction hsh with
  | hole => exact hu
  | pattern _ _ _ ih => exact ih
  | tuple | struct | variant | array | slice | box | borrowMut | loanShrUnpinned =>
    intro h; cases h

private theorem cb_ownValCtxShape_repl_ne_bot_of_ne_hole {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ τ_sub : SymTy} {v_llbc v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hsh : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl) :
    C ≠ .hole → ∀ u, repl u ≠ .bot := by
  intro hne u
  induction hsh with
  | hole => exact absurd rfl hne
  | pattern _ _ _ ih => exact ih hne
  | tuple | struct | variant | array | slice | box | borrowMut | loanShrUnpinned =>
    intro h; cases h

private theorem cb_unsized_slice_elem_focus_exact
    (env : HiTypeEnv T GF Eff pc) (hSlCoh : CbSliceSemBridgeCoh env)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C_outer : SymValCtx} {ℓ_s : LLBC.Loan} {et : SymTy} {pre post : List SymVal}
    {v_inner_hole : SymVal}
    {τ_root τ_ref_tgt innerTy elemTy : SymTy} {ρ : RegionVar}
    {t_root : TyApp} {p_root : MrPlace}
    {F : BorShrFracMap} {v_sym : SymVal} {v_llbc : LLBCVal}
    (hns_out : C_outer.insideLoanShr = false)
    (hsz_out : SymCtxTraversesSized env C_outer τ_root)
    (hcomp_root : SymTyAppCompat env τ_root t_root)
    (htgt : SymCtxTargetTy? env.krate C_outer τ_root = some τ_ref_tgt)
    (href : ovsStripPatternsCore τ_ref_tgt = .ref ρ innerTy .Mut)
    (hs_in : ovsStripPatternsCore innerTy = .slice elemTy)
    (huns_in : isUnsizedTarget env innerTy = true)
    (hplug : v_sym = (C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))).plug v_inner_hole) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ_root v_llbc ⊢@{IProp GF}
      ∃ (t_elem : TyApp) (p_elem : MrPlace) (v_elem : LLBCVal),
        ⌜SymTyAppCompat env elemTy t_elem ∧ v_llbc ≠ .bot⌝ ∗
        (evalTyAppPreds env.hκ.toInstCtx t_elem).ownPlace γt p_elem v_elem ∗
        OwnValLoanFrac env L Γ Γ_symB S γt
          (F.atCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))))
          v_inner_hole elemTy v_elem ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_elem' : LLBCVal),
          ⌜OvsCtxPreserves (C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post)))
            L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          (evalTyAppPreds env.hκ.toInstCtx t_elem).ownPlace γt p_elem v_elem' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' elemTy v_elem' -∗
          (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt
            (F.plugCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))) F_hole')
            ((C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))).plug v_hole')
            τ_root v_llbc) := by
  have hplug_out : v_sym = C_outer.plug (.borrowMut ℓ_s (.slice et (pre ++ v_inner_hole :: post))) := by
    rw [hplug, SymValCtx.plug_comp]; rfl
  iintro Hroot
  icases (OwnLocalHole_focus_acc env L Γ Γ_symB S γt hns_out hsz_out hcomp_root hplug_out) $$ Hroot with
    ⟨%t_ref, %p_ref, %τ_ref, %v_ref, %repl_out, %⟨hc_ref, hsh_out⟩, _, Hown_ref, Hfr_ref, Hw_out⟩
  have hrepl_eq : repl_out v_ref = v_llbc := cb_ownValCtxShape_repl_apply hsh_out
  have hstrip_ref : ovsStripPatternsCore τ_ref = .ref ρ innerTy .Mut :=
    (OwnValCtxShape_target_strip_eq hsh_out htgt).trans href
  obtain ⟨rfl, ⟨t_elem, hc_elem⟩⟩ := cb_symTyAppCompat_unwrap_refMut_slice hstrip_ref hs_in hc_ref
  icases (cb_ownValLoanFrac_borrowMut_unsized_resolveSem huns_in τ_ref hstrip_ref) $$ Hfr_ref with ⟨%⟨I_slice, hsem_sl⟩, Hfr_ref⟩
  obtain ⟨huns_sl, I_elem, br, hElemCoh⟩ := hSlCoh.sliceCoh hsem_sl
  icases (OwnPlacedBorrowMutUnsized_deref_acc env L Γ Γ_symB S γt
    hstrip_ref hsem_sl huns_sl hc_ref) $$ [Hown_ref Hfr_ref] with
    ⟨%ℓ_w, %p_wide, %_, %v_slice, %⟨_, hv_ref⟩, _, Hpl_sl, Hfr_sl, Hw_bm⟩
  · iframe Hown_ref Hfr_ref
  have hv_llbc_eq : repl_out (.borrowRes ℓ_w) = v_llbc := hv_ref ▸ hrepl_eq
  have hslice_vs : ∀ F_s, OwnValLoanFrac env L Γ Γ_symB S γt F_s (.slice et (pre ++ v_inner_hole :: post)) (.slice elemTy) v_slice ⊢@{IProp GF}
      ∃ vs : List LLBCVal, ⌜v_slice = .slice vs ∧ vs.length = (pre ++ v_inner_hole :: post).length⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F_s (.slice et (pre ++ v_inner_hole :: post)) (.slice elemTy) v_slice := by
    intro F_s; cases v_slice with
    | slice vs =>
      iintro Hf; icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F_s et elemTy _ vs).mp $$ Hf with ⟨%hl, Hl⟩
      iexists vs; isplitr; · ipureintro; exact ⟨rfl, hl⟩
      iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F_s et elemTy _ vs).mpr
      isplitr; · { ipureintro; exact hl }; · iexact Hl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  icases hslice_vs (F.atCtx C_outer).atInner $$ Hfr_sl with ⟨%vs, %⟨hv_sl, hvs_len⟩, Hfr_sl⟩
  subst hv_sl
  have hlt_vs : pre.length < vs.length := by rw [hvs_len]; simp
  obtain ⟨v_elem, hv_elem⟩ : ∃ m, vs[pre.length]? = some m := ⟨vs[pre.length], List.getElem?_eq_getElem hlt_vs⟩
  have hv_elem_eq : vs[pre.length] = v_elem := Option.some.inj ((List.getElem?_eq_getElem hlt_vs).symm.trans hv_elem)
  obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ : ∃ vp vq, vs = vp ++ v_elem :: vq ∧ vp.length = pre.length :=
    ⟨vs.take pre.length, vs.drop (pre.length + 1),
      by rw [← hv_elem_eq, ← List.drop_eq_getElem_cons hlt_vs, List.take_append_drop],
      by simp [Nat.min_eq_left (Nat.le_of_lt hlt_vs)]⟩
  have hvs_post : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvs_len; omega
  have hiff_sl := br.ownPlace_slice_iff γt p_wide (vs_pre ++ v_elem :: vs_post)
  dsimp only [sliceOwnPlace] at hiff_sl
  icases hiff_sl.mp $$ Hpl_sl with ⟨%hp_pure, Helems⟩
  icases (cb_bigSepL_split_at vs_pre v_elem vs_post) $$ Helems with ⟨Hpl_el_i, Hw_sl_pl⟩
  irevert Hpl_el_i Hw_sl_pl; rw [hvs_pre]; iintro Hpl_el_i Hw_sl_pl
  icases (hElemCoh t_elem hc_elem γt (sliceElemPlace p_wide br.elem_sz pre.length) v_elem).mp $$ Hpl_el_i with Hown_el
  have hsh_sl : OwnValCtxShape env L S (.slice et pre .hole post) (.slice elemTy)
      (.slice (vs_pre ++ v_elem :: vs_post)) elemTy v_elem
      (fun u => .slice (vs_pre ++ u :: vs_post)) :=
    .slice hvs_pre hvs_post (.hole elemTy v_elem)
  have hfoc_sl := OwnValLoanFrac_focus_ctx hsh_sl Γ Γ_symB γt (F.atCtx C_outer).atInner v_inner_hole
  dsimp only [SymValCtx.plug] at hfoc_sl
  icases hfoc_sl $$ Hfr_sl with ⟨Hfr_el, Hw_sl_fr⟩
  have hat_eq : ((F.atCtx C_outer).atInner).atCtx (.slice et pre .hole post) =
      F.atCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))) := by
    have h1 : (F.atCtx C_outer).atInner = (F.atCtx C_outer).atCtx (.borrowMut ℓ_s .hole) :=
      ((BorShrFracMap.atCtx_borrowMut ℓ_s .hole (F.atCtx C_outer)).trans (BorShrFracMap.atCtx_hole _)).symm
    rw [h1, BorShrFracMap.atCtx_comp, BorShrFracMap.atCtx_comp]; rfl
  irevert Hfr_el; rw [hat_eq]; iintro Hfr_el
  have hv_ne_bot : v_llbc ≠ .bot :=
    hv_llbc_eq ▸ cb_ownValCtxShape_repl_ne_bot_of_ne_bot hsh_out (.borrowRes ℓ_w) (by intro h; cases h)
  iexists t_elem, (sliceElemPlace p_wide br.elem_sz pre.length), v_elem
  isplitr; · ipureintro; exact ⟨hc_elem, hv_ne_bot⟩
  isplitl [Hown_el]; · iexact Hown_el
  isplitl [Hfr_el]; · iexact Hfr_el
  iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_elem' %hctx_all Hu_pl Hu_fr
  obtain ⟨hctx_out, hctx_rest⟩ := OvsCtxPreserves_comp_split hctx_all
  have hbm_comp : SymValCtx.borrowMut ℓ_s (.slice et pre .hole post) =
      (SymValCtx.borrowMut ℓ_s .hole).comp (.slice et pre .hole post) := rfl
  rw [hbm_comp] at hctx_rest
  obtain ⟨hctx_bm, hctx_sl⟩ := OvsCtxPreserves_comp_split hctx_rest
  have hL_s : L' ℓ_s = L ℓ_s := hctx_bm.1 ℓ_s (by simp [loansInCtx, collectInCtx])
  icases (hElemCoh t_elem hc_elem γt (sliceElemPlace p_wide br.elem_sz pre.length) v_elem').mpr $$ Hu_pl with Hu_el_i
  ihave Helems' := Hw_sl_pl $$ %v_elem' Hu_el_i
  have hlen_new : (vs_pre ++ v_elem' :: vs_post).length = (vs_pre ++ v_elem :: vs_post).length := by simp
  have hp_pure' : SlicePlacePure T p_wide br.elem_al (vs_pre ++ v_elem' :: vs_post).length := by
    rw [hlen_new]; exact hp_pure
  ihave Hpl_sl' : I_slice.ownPlace γt p_wide (.slice (vs_pre ++ v_elem' :: vs_post)) $$ [Helems']
  · iapply (br.ownPlace_slice_iff γt p_wide (vs_pre ++ v_elem' :: vs_post)).mpr
    dsimp only [sliceOwnPlace]; isplitr; · ipureintro; exact hp_pure'
    iexact Helems'
  ihave Hfr_sl' := Hw_sl_fr $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_elem' %hctx_sl Hu_fr
  have hpres_bm : L' ℓ_s = L ℓ_s ∧
      (∀ elemTy' es',
        SymVal.slice et (pre ++ v_hole' :: post) = .slice elemTy' es' →
        (∃ elemTy es,
          SymVal.slice et (pre ++ v_inner_hole :: post) = .slice elemTy es ∧
          es'.length = es.length) ∨
          p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length))) := by
    refine ⟨hL_s, fun _ _ he => ?_⟩; injection he with _ hes; subst hes; exact Or.inl ⟨et, _, rfl, by simp⟩
  icases Hw_bm $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_outer).atInner.plugCtx (.slice et pre .hole post) F_hole')
    %(.slice et (pre ++ v_hole' :: post)) %(.slice (vs_pre ++ v_elem' :: vs_post)) %hpres_bm Hpl_sl' Hfr_sl' with
    ⟨Hown_ref', Hfr_ref'⟩
  icases Hw_out $$ %L' %Γ' %Γ_symB' %S'
    %((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole)
      ((F.atCtx C_outer).atInner.plugCtx (.slice et pre .hole post) F_hole'))
    %(.borrowMut ℓ_s (.slice et (pre ++ v_hole' :: post)))
    %(.borrowRes ℓ_w) %hctx_out Hown_ref' Hfr_ref' with ⟨Hown_root', Hfr_root'⟩
  have hplug_f :
      F.plugCtx C_outer
        ((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole)
          ((F.atCtx C_outer).atInner.plugCtx (.slice et pre .hole post) F_hole')) =
      F.plugCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))) F_hole' := by
    have h1 : (F.atCtx C_outer).atInner = (F.atCtx C_outer).atCtx (.borrowMut ℓ_s .hole) :=
      ((BorShrFracMap.atCtx_borrowMut ℓ_s .hole (F.atCtx C_outer)).trans (BorShrFracMap.atCtx_hole _)).symm
    rw [h1, BorShrFracMap.plugCtx_comp (.borrowMut ℓ_s .hole),
      BorShrFracMap.plugCtx_comp C_outer]; rfl
  have hplug_v :
      C_outer.plug (.borrowMut ℓ_s (.slice et (pre ++ v_hole' :: post))) =
      (C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))).plug v_hole' := by
    rw [SymValCtx.plug_comp]; rfl
  irevert Hown_root' Hfr_root'; rw [hv_llbc_eq, hplug_f, hplug_v]; iintro H1 H2; iframe H1 H2

private theorem cb_sizeOf_comp_slice_lt (C_outer : SymValCtx) (ℓ_s : LLBC.Loan) (et : SymTy)
    (pre : List SymVal) (C_inner : SymValCtx) (post : List SymVal) :
    sizeOf C_inner < sizeOf (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))) := by
  induction C_outer with
  | hole =>
    simp only [SymValCtx.comp, SymValCtx.borrowMut.sizeOf_spec, SymValCtx.slice.sizeOf_spec]; omega
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    dsimp only [SymValCtx.comp]; simp_all; omega
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    dsimp only [SymValCtx.comp]; simp_all; omega

/-- Inner-target `SymTy` along any `SymValCtx` (including `.slice` over `.slice`/`.array`). -/
def cbCtxTargetTy? (krate : Crate) : SymValCtx → SymTy → Option SymTy
  | .hole, τ => some τ
  | .loanShr _ _, _ => none
  | .tuple pre C_i post, τ => (SymCtxStepTy? krate (.tuple pre C_i post) τ).bind (cbCtxTargetTy? krate C_i)
  | .variant tid vid disc pre C_i post, τ =>
    (SymCtxStepTy? krate (.variant tid vid disc pre C_i post) τ).bind (cbCtxTargetTy? krate C_i)
  | .array et pre C_i post, τ => (SymCtxStepTy? krate (.array et pre C_i post) τ).bind (cbCtxTargetTy? krate C_i)
  | .box C_i, τ => (SymCtxStepTy? krate (.box C_i) τ).bind (cbCtxTargetTy? krate C_i)
  | .borrowMut ℓ C_i, τ => (SymCtxStepTy? krate (.borrowMut ℓ C_i) τ).bind (cbCtxTargetTy? krate C_i)
  | .slice _ _ C_i _, τ =>
    match ovsStripPatternsCore τ with
    | .slice el | .array el _ => cbCtxTargetTy? krate C_i el
    | _ => none

private theorem cb_ctxTargetTy?_comp (krate : Crate) :
    ∀ (C₁ C₂ : SymValCtx) (τ : SymTy),
      cbCtxTargetTy? krate (C₁.comp C₂) τ = (cbCtxTargetTy? krate C₁ τ).bind (cbCtxTargetTy? krate C₂)
  | .hole, _, _ => rfl
  | .loanShr _ _, _, _ => by simp [cbCtxTargetTy?, SymValCtx.comp]
  | .tuple pre C_i post, C₂, τ => by
    simp only [SymValCtx.comp, cbCtxTargetTy?, cb_symCtxStepTy?_tuple_ctx krate pre (C_i.comp C₂) C_i post τ]
    cases SymCtxStepTy? krate (.tuple pre C_i post) τ <;> simp [cb_ctxTargetTy?_comp krate C_i C₂]
  | .variant tid vid disc pre C_i post, C₂, τ => by
    simp only [SymValCtx.comp, cbCtxTargetTy?, cb_symCtxStepTy?_variant_ctx krate tid vid disc pre (C_i.comp C₂) C_i post τ]
    cases SymCtxStepTy? krate (.variant tid vid disc pre C_i post) τ <;> simp [cb_ctxTargetTy?_comp krate C_i C₂]
  | .array et pre C_i post, C₂, τ => by
    simp only [SymValCtx.comp, cbCtxTargetTy?, cb_symCtxStepTy?_array_ctx krate et pre (C_i.comp C₂) C_i post τ]
    cases SymCtxStepTy? krate (.array et pre C_i post) τ <;> simp [cb_ctxTargetTy?_comp krate C_i C₂]
  | .box C_i, C₂, τ => by
    simp only [SymValCtx.comp, cbCtxTargetTy?, cb_symCtxStepTy?_box_ctx krate (C_i.comp C₂) C_i τ]
    cases SymCtxStepTy? krate (.box C_i) τ <;> simp [cb_ctxTargetTy?_comp krate C_i C₂]
  | .borrowMut ℓ C_i, C₂, τ => by
    simp only [SymValCtx.comp, cbCtxTargetTy?, cb_symCtxStepTy?_borrowMut_ctx krate ℓ (C_i.comp C₂) C_i τ]
    cases SymCtxStepTy? krate (.borrowMut ℓ C_i) τ <;> simp [cb_ctxTargetTy?_comp krate C_i C₂]
  | .slice et pre C_i post, C₂, τ => by
    simp only [SymValCtx.comp, cbCtxTargetTy?]
    cases ovsStripPatternsCore τ <;> simp [cb_ctxTargetTy?_comp krate C_i C₂]

private theorem cb_ctxTargetTy?_of_symCtxTargetTy? (krate : Crate) :
    ∀ {C : SymValCtx} {τ τ_tgt : SymTy},
      SymCtxTargetTy? krate C τ = some τ_tgt → cbCtxTargetTy? krate C τ = some τ_tgt
  | .hole, _, _, h => h
  | .slice _ _ _ _, _, _, h | .loanShr _ _, _, _, h => by simp [SymCtxTargetTy?] at h
  | .tuple pre C_i post, τ, τ_tgt, h => by
    simp only [SymCtxTargetTy?, Option.bind_eq_some_iff] at h
    rcases h with ⟨τ_m, hm, ht⟩
    have hs : SymCtxStepTy? krate (.tuple pre C_i post) τ = some τ_m := hm
    simp [cbCtxTargetTy?, hs, cb_ctxTargetTy?_of_symCtxTargetTy? krate ht]
  | .variant tid vid disc pre C_i post, τ, τ_tgt, h => by
    simp only [SymCtxTargetTy?, Option.bind_eq_some_iff] at h
    rcases h with ⟨τ_m, hm, ht⟩
    have hs : SymCtxStepTy? krate (.variant tid vid disc pre C_i post) τ = some τ_m := hm
    simp [cbCtxTargetTy?, hs, cb_ctxTargetTy?_of_symCtxTargetTy? krate ht]
  | .array et pre C_i post, τ, τ_tgt, h => by
    simp only [SymCtxTargetTy?, Option.bind_eq_some_iff] at h
    rcases h with ⟨τ_m, hm, ht⟩
    have hs : SymCtxStepTy? krate (.array et pre C_i post) τ = some τ_m := hm
    simp [cbCtxTargetTy?, hs, cb_ctxTargetTy?_of_symCtxTargetTy? krate ht]
  | .box C_i, τ, τ_tgt, h => by
    simp only [SymCtxTargetTy?, Option.bind_eq_some_iff] at h
    rcases h with ⟨τ_m, hm, ht⟩
    have hs : SymCtxStepTy? krate (.box C_i) τ = some τ_m := hm
    simp [cbCtxTargetTy?, hs, cb_ctxTargetTy?_of_symCtxTargetTy? krate ht]
  | .borrowMut ℓ C_i, τ, τ_tgt, h => by
    simp only [SymCtxTargetTy?, Option.bind_eq_some_iff] at h
    rcases h with ⟨τ_m, hm, ht⟩
    have hs : SymCtxStepTy? krate (.borrowMut ℓ C_i) τ = some τ_m := hm
    simp [cbCtxTargetTy?, hs, cb_ctxTargetTy?_of_symCtxTargetTy? krate ht]

private theorem cb_hasAddrHop_comp_borrowMut_true :
    ∀ (C_outer : SymValCtx) (ℓ_s : LLBC.Loan) (C_inner : SymValCtx),
      cbHasAddrHop (C_outer.comp (.borrowMut ℓ_s C_inner)) = true
  | .hole, _, _ => rfl
  | .tuple _ C_i _, ℓ_s, C_in | .variant _ _ _ _ C_i _, ℓ_s, C_in
  | .array _ _ C_i _, ℓ_s, C_in | .loanShr _ C_i, ℓ_s, C_in
  | .slice _ _ C_i _, ℓ_s, C_in =>
    cb_hasAddrHop_comp_borrowMut_true C_i ℓ_s C_in
  | .box _, _, _ | .borrowMut _ _, _, _ => rfl

/-- Any `.slice` target `τ` under `OwnValLoanFrac` rejects `.borrow*` leaves (`[P1-3c]`). -/
theorem cb_ownValLoanFrac_slice_not_borrowOrLoan
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {F : BorShrFracMap} {v_hole : SymVal} {v_llbc : LLBCVal}
    {elemTy : SymTy}
    (hv : (∃ ℓ ty, v_hole = .borrowShr ℓ ty) ∨
          (∃ ℓ ty, v_hole = .borrowRes ℓ ty) ∨
          (∃ ty, v_hole = .borrowFake ty) ∨
          (∃ ℓ v_in, v_hole = .borrowMut ℓ v_in)) :
    ∀ {τ : SymTy}, ovsStripPatternsCore τ = .slice elemTy →
      OwnValLoanFrac env L Γ Γ_symB S γt F v_hole τ v_llbc ⊢@{IProp GF} ⌜False⌝
  | .pattern base pat, hs => by
    have hnot : ∀ t ℓ σ sn, v_hole ≠ .bot t ∧ v_hole ≠ .loanMut ℓ t ∧
        v_hole ≠ .ignored t ∧ v_hole ≠ .sym σ t ∧
        v_hole ≠ .symB σ t ∧ v_hole ≠ .loanShr ℓ sn := fun t ℓ σ sn => by
      rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
        exact ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
          (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    exact (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F v_hole base pat v_llbc hnot).1.trans
      (cb_ownValLoanFrac_slice_not_borrowOrLoan hv (by simpa [ovsStripPatternsCore] using hs))
  | .slice _, _ => by
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
    rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      (iintro %hf; exact False.elim hf)
  | .ref _ _ _, hs | .scalar _, hs | .tuple _, hs | .array _ _, hs | .adt _ _ _ _ _, hs
  | .box _, hs | .rawPtr _ _, hs | .fnDef _ _, hs | .fnPtr _ _, hs | .typeVar _, hs
  | .traitType _ _, hs | .never, hs => by simp [ovsStripPatternsCore] at hs

theorem cb_ctxTargetTy?_of_ownValCtxShape
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} :
    ∀ {C : SymValCtx} {τ₀ : SymTy} {v₀ : LLBCVal} {τ_s : SymTy} {v_s : LLBCVal} {r : LLBCVal → LLBCVal},
      OwnValCtxShape env L S C τ₀ v₀ τ_s v_s r → C.insideLoanShr = false →
      cbCtxTargetTy? env.krate C τ₀ = some τ_s
  | _, _, _, _, _, _, .hole _ _, _ => rfl
  | _, _, _, _, _, _, .pattern (C := C_p) (base := base) (pat := pat) hne_hole hne_lshr hsh, hns => by
    have hpat : cbCtxTargetTy? env.krate C_p (.pattern base pat) = cbCtxTargetTy? env.krate C_p base := by
      cases C_p <;> first | exact absurd rfl hne_hole | exact absurd rfl (hne_lshr _ _) | simp [cbCtxTargetTy?, SymCtxStepTy?, ovsStripPatternsCore]
    exact hpat ▸ cb_ctxTargetTy?_of_ownValCtxShape hsh hns
  | _, _, _, _, _, _, .tuple (pre := pre) (C := C_i) (τ_pre := τ_pre) (τ_mid := τ_mid) (τ_post := τ_post) hτ_pre _ _ _ hsh, hns => by
    have hget : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτ_pre]
    simp only [cbCtxTargetTy?, SymCtxStepTy?, ovsStripPatternsCore, hget, Option.bind_some]
    exact cb_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymValCtx.insideLoanShr] using hns)
  | _, _, _, _, _, _, .struct (pre := pre) (C := C_i) (τ_pre := τ_pre) (τ_mid := τ_mid) (τ_post := τ_post) hstruct hτ_pre _ _ _ hsh, hns => by
    have hget : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτ_pre]
    simp only [cbCtxTargetTy?, SymCtxStepTy?, ovsStripPatternsCore, hstruct, hget, Option.bind_some]
    exact cb_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymValCtx.insideLoanShr] using hns)
  | _, _, _, _, _, _, .variant (pre := pre) (C := C_i) (τ_pre := τ_pre) (τ_mid := τ_mid) (τ_post := τ_post) henum hτ_pre _ _ _ hsh, hns => by
    have hget : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτ_pre]
    simp only [cbCtxTargetTy?, SymCtxStepTy?, ovsStripPatternsCore, ↓reduceIte, henum, hget, Option.bind_some]
    exact cb_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymValCtx.insideLoanShr] using hns)
  | _, _, _, _, _, _, .array _ _ hsh, hns | _, _, _, _, _, _, .slice _ _ hsh, hns
  | _, _, _, _, _, _, .box hsh, hns | _, _, _, _, _, _, .borrowMut _ hsh, hns => by
    simp only [cbCtxTargetTy?, SymCtxStepTy?, ovsStripPatternsCore]
    exact cb_ctxTargetTy?_of_ownValCtxShape hsh (by simpa [SymValCtx.insideLoanShr] using hns)
  | _, _, _, _, _, _, .loanShrUnpinned _ hsh, hns => by simp [SymValCtx.insideLoanShr] at hns

private theorem cb_symTyAppCompat_slice_ownPlace_false {env : HiTypeEnv T GF Eff pc}
    {elemTy : SymTy} (γt : LLBCThreadId) (p : MrPlace) {v : LLBCVal}
    (hne : v ≠ .bot) (hnoM : ∀ ℓ, v ≠ .loanMut ℓ) (hnoS : ∀ ℓ s, v ≠ .loanShr ℓ s) :
    ∀ {τ : SymTy} {t : TyApp},
      ovsStripPatternsCore τ = .slice elemTy →
      SymTyAppCompat env τ t →
      (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v ⊢@{IProp GF} ⌜False⌝ := by
  intro τ t hs hc
  induction hc with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
    iintro H
    iapply (ih hs)
    iapply (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx
      hres hrl htrs hgp harg hres_a hsized γt p v).mp
    iexact H
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfuelOwn _ _ _ ih =>
    have heq0 := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx
      hres hrl htrs hgp hadt hkind hct hres_mid γt p v
    dsimp only at heq0
    iintro H
    iapply (ih hs)
    iapply (hfuelOwn γt p v).mp
    rw [← heq0]; iexact H
  | patternPoly _ _ _ _ _ _ hfOwn _ _ _ ih =>
    iintro H
    iapply (ih hs)
    iapply (hfOwn γt p v).mp
    iexact H
  | patternSym hne _ => exact False.elim (hne elemTy hs)
  | @slice _ id tyApps cArgs trArgs rty rTys rTrs elem hres hrl htrs hgp _ _ =>
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
    cases v <;> first | exact absurd rfl hne | exact absurd rfl (hnoM _) | exact absurd rfl (hnoS _ _) | exact .rfl
  | @hiResolved τ₀ τ _ H _ _ heq hres hsz =>
    have hoph_slice : ∀ {τ₁ : SymTy} {s : SymTy},
        ophShapeErase τ₁ = .slice s → ∃ e₀, τ₁ = .slice e₀ := fun {τ₁} {s} h => by
      cases τ₁ <;> simp [ophShapeErase] at h; exact ⟨_, rfl⟩
    have hslice_uns : ∀ {e₀ : SymTy} {H₀ : HiTyRel T GF Eff pc},
        env.resolve? (.slice e₀) = some H₀ → H₀.semInterp.resolvedTy.pointee.layout.isSized = false := by
      intro e₀ H₀ hres₀
      dsimp only [HiTypeEnv.resolve?] at hres₀
      rw [resolveSymHiTyRel?.eq_def] at hres₀; dsimp only at hres₀
      cases hr : resolveSymHiTyRel? env e₀ with
      | none => rw [hr] at hres₀; cases hres₀
      | some H_el =>
        rw [hr] at hres₀; dsimp only at hres₀; split at hres₀
        · cases hres₀; exact (sliceSemBridge_direct pc H_el.semInterp ‹_› H_el.zeroShareSteps).slice_unsized
        · cases hres₀
    exfalso
    cases τ with
    | slice e' =>
      simp only [RegionShapeEq, ophShapeErase] at heq
      obtain ⟨e₀, rfl⟩ := hoph_slice heq
      have hf := hslice_uns hres; rw [hsz] at hf; cases hf
    | pattern _ _ =>
      exact False.elim (by simpa [SymTyIsLeafOrOpaque] using ‹SymTyIsLeafOrOpaque env.krate τ₀›.of_regionShapeEq heq)
    | _ => simp [ovsStripPatternsCore] at hs
  | _ => simp [ovsStripPatternsCore] at hs

private theorem cb_symTyAppCompat_slice_ownNoAddr_false {env : HiTypeEnv T GF Eff pc}
    {elemTy : SymTy} (γt : LLBCThreadId) {v : LLBCVal}
    (hne : v ≠ .bot) (hnoM : ∀ ℓ, v ≠ .loanMut ℓ) (hnoS : ∀ ℓ s, v ≠ .loanShr ℓ s) :
    ∀ {τ : SymTy} {t : TyApp},
      ovsStripPatternsCore τ = .slice elemTy →
      SymTyAppCompat env τ t →
      (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt v ⊢@{IProp GF} ⌜False⌝ := by
  intro τ t hs hc
  induction hc with
  | typeVar hres hrl htrs hgp harg _ _ _ ih =>
    iintro H
    iapply (ih hs)
    rw [← evalTyAppPreds_poly_ownNoAddr_typeVar_core env.hκ.toInstCtx hres hrl htrs hgp harg γt hne ⟨hnoM, hnoS⟩]
    iexact H
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid _ hfNA _ _ ih =>
    have heq0 := evalTyAppPreds_poly_ownNoAddr_adtAlias_core env.hκ.toInstCtx
      hres hrl htrs hgp hadt hkind hct hres_mid γt hne ⟨hnoM, hnoS⟩
    dsimp only at heq0
    iintro H
    iapply (ih hs)
    iapply (hfNA γt v).mp
    rw [← heq0]; iexact H
  | patternPoly _ _ _ _ _ _ _ hfNA _ _ ih =>
    iintro H
    iapply (ih hs)
    iapply (hfNA γt v).mp
    iexact H
  | patternSym hne _ => exact False.elim (hne elemTy hs)
  | @slice _ id tyApps cArgs trArgs rty rTys rTrs elem hres hrl htrs hgp _ _ =>
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
    cases v <;> first | exact absurd rfl hne | exact absurd rfl (hnoM _) | exact absurd rfl (hnoS _ _) | exact .rfl
  | @hiResolved τ₀ τ _ H _ _ heq hres hsz =>
    have hoph_slice : ∀ {τ₁ : SymTy} {s : SymTy},
        ophShapeErase τ₁ = .slice s → ∃ e₀, τ₁ = .slice e₀ := fun {τ₁} {s} h => by
      cases τ₁ <;> simp [ophShapeErase] at h; exact ⟨_, rfl⟩
    have hslice_uns : ∀ {e₀ : SymTy} {H₀ : HiTyRel T GF Eff pc},
        env.resolve? (.slice e₀) = some H₀ → H₀.semInterp.resolvedTy.pointee.layout.isSized = false := by
      intro e₀ H₀ hres₀
      dsimp only [HiTypeEnv.resolve?] at hres₀
      rw [resolveSymHiTyRel?.eq_def] at hres₀; dsimp only at hres₀
      cases hr : resolveSymHiTyRel? env e₀ with
      | none => rw [hr] at hres₀; cases hres₀
      | some H_el =>
        rw [hr] at hres₀; dsimp only at hres₀; split at hres₀
        · cases hres₀; exact (sliceSemBridge_direct pc H_el.semInterp ‹_› H_el.zeroShareSteps).slice_unsized
        · cases hres₀
    exfalso
    cases τ with
    | slice e' =>
      simp only [RegionShapeEq, ophShapeErase] at heq
      obtain ⟨e₀, rfl⟩ := hoph_slice heq
      have hf := hslice_uns hres; rw [hsz] at hf; cases hf
    | pattern _ _ =>
      exact False.elim (by simpa [SymTyIsLeafOrOpaque] using ‹SymTyIsLeafOrOpaque env.krate τ₀›.of_regionShapeEq heq)
    | _ => simp [ovsStripPatternsCore] at hs
  | _ => simp [ovsStripPatternsCore] at hs

private theorem cb_symValCtx_comp_ne_hole {C₁ C₂ : SymValCtx} (h : C₁ ≠ .hole) :
    C₁.comp C₂ ≠ .hole := by
  cases C₁ <;> first | exact absurd rfl h | simp [SymValCtx.comp]

private theorem cb_symValCtx_comp_ne_loanShr {C₁ C₂ : SymValCtx}
    (hne : C₁ ≠ .hole) (hns : C₁.insideLoanShr = false) :
    ∀ ℓ C', C₁.comp C₂ ≠ .loanShr ℓ C' := fun ℓ C' h => by
  cases C₁ with
  | hole => exact absurd rfl hne
  | _ => simp [SymValCtx.comp, SymValCtx.insideLoanShr] at h hns

private theorem cb_ownValCtxShape_comp {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc} :
    ∀ {C₁ C₂ : SymValCtx} {τ v₁ τ_m v₂ τ_sub v_sub} {r₁ r₂ : LLBCVal → LLBCVal},
      C₁.insideLoanShr = false → C₂.insideLoanShr = false →
      OwnValCtxShape env L S C₁ τ v₁ τ_m v₂ r₁ →
      OwnValCtxShape env L S C₂ τ_m v₂ τ_sub v_sub r₂ →
      OwnValCtxShape env L S (C₁.comp C₂) τ v₁ τ_sub v_sub (fun u => r₁ (r₂ u)) := by
  intro C₁ C₂ τ v₁ τ_m v₂ τ_sub v_sub r₁ r₂ hns₁ hns₂ h1 h2
  induction h1 with
  | hole => exact h2
  | pattern hne _ _ ih =>
    exact .pattern (cb_symValCtx_comp_ne_hole hne) (cb_symValCtx_comp_ne_loanShr hne hns₁) (ih hns₁ h2)
  | tuple htp htq hvp hvq _ ih =>
    exact .tuple htp htq hvp hvq (ih (by simpa [SymValCtx.insideLoanShr] using hns₁) h2)
  | struct hst htp htq hvp hvq _ ih =>
    exact .struct hst htp htq hvp hvq (ih (by simpa [SymValCtx.insideLoanShr] using hns₁) h2)
  | variant hen htp htq hvp hvq _ ih =>
    exact .variant hen htp htq hvp hvq (ih (by simpa [SymValCtx.insideLoanShr] using hns₁) h2)
  | array hvp hvq _ ih =>
    exact .array hvp hvq (ih (by simpa [SymValCtx.insideLoanShr] using hns₁) h2)
  | slice hvp hvq _ ih =>
    exact .slice hvp hvq (ih (by simpa [SymValCtx.insideLoanShr] using hns₁) h2)
  | box _ ih =>
    exact .box (ih (by simpa [SymValCtx.insideLoanShr] using hns₁) h2)
  | borrowMut hsz _ ih =>
    exact .borrowMut hsz (ih (by simpa [SymValCtx.insideLoanShr] using hns₁) h2)
  | loanShrUnpinned _ _ => simp [SymValCtx.insideLoanShr] at hns₁

private theorem cb_sizeOf_comp_inner_slice_lt (C_outer : SymValCtx) (et : SymTy)
    (pre : List SymVal) (C_in : SymValCtx) (post : List SymVal) :
    sizeOf C_in < sizeOf (C_outer.comp (.slice et pre C_in post)) := by
  induction C_outer with
  | hole => simp only [SymValCtx.comp, SymValCtx.slice.sizeOf_spec]; omega
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => dsimp only [SymValCtx.comp]; simp_all; omega
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih =>
    dsimp only [SymValCtx.comp]; simp_all; omega

/-- Shape of an LLBC value plugger `repl : LLBCVal → LLBCVal` extending `OwnValCtxShape`
    with `.slice` over `.array`. -/
inductive CbReplShape {krate : Crate} :
    SymValCtx → SymTy → LLBCVal → SymTy → LLBCVal → (LLBCVal → LLBCVal) → Prop where
  | hole (τ : SymTy) (v_llbc : LLBCVal) :
      @CbReplShape krate .hole τ v_llbc τ v_llbc id
  | pattern {C : SymValCtx} {base : SymTy} {pat : TypePattern} {v_llbc : LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hne_hole : C ≠ .hole)
      (hinner : @CbReplShape krate C base v_llbc τ_sub v_sub repl) :
      @CbReplShape krate C (.pattern base pat) v_llbc τ_sub v_sub repl
  | tuple {pre post : List SymVal} {C : SymValCtx}
      {τ_pre : List SymTy} {τ_mid : SymTy} {τ_post : List SymTy}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hτ_pre : τ_pre.length = pre.length) (hτ_post : τ_post.length = post.length)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : @CbReplShape krate C τ_mid v_mid τ_sub v_sub repl) :
      @CbReplShape krate (.tuple pre C post) (.tuple (τ_pre ++ τ_mid :: τ_post))
        (.tuple (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .tuple (vs_pre ++ repl u :: vs_post))
  | struct {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
      {trs : List SymTraitRef} {pre post : List SymVal} {C : SymValCtx}
      {τ_pre : List SymTy} {τ_mid : SymTy} {τ_post : List SymTy}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hstruct : structFieldSymTys? krate id rs ts cs trs = some (τ_pre ++ τ_mid :: τ_post))
      (hτ_pre : τ_pre.length = pre.length) (hτ_post : τ_post.length = post.length)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : @CbReplShape krate C τ_mid v_mid τ_sub v_sub repl) :
      @CbReplShape krate (.tuple pre C post) (.adt id rs ts cs trs)
        (.tuple (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .tuple (vs_pre ++ repl u :: vs_post))
  | variant {tyId : TypeDeclId} {vid : VariantId} {disc : Int}
      {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {pre post : List SymVal} {C : SymValCtx}
      {τ_pre : List SymTy} {τ_mid : SymTy} {τ_post : List SymTy}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (henum : enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs =
        some (τ_pre ++ τ_mid :: τ_post))
      (hτ_pre : τ_pre.length = pre.length) (hτ_post : τ_post.length = post.length)
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : @CbReplShape krate C τ_mid v_mid τ_sub v_sub repl) :
      @CbReplShape krate (.variant tyId vid disc pre C post) (.adt tyId rs ts cs trs)
        (.variant disc (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .variant disc (vs_pre ++ repl u :: vs_post))
  | array {elemTy elemTy' : SymTy} {pre post : List SymVal} {C : SymValCtx}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : @CbReplShape krate C elemTy' v_mid τ_sub v_sub repl) :
      @CbReplShape krate (.array elemTy pre C post)
        (.array elemTy' (pre.length + 1 + post.length))
        (.array (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .array (vs_pre ++ repl u :: vs_post))
  | slice {elemTy elemTy' : SymTy} {pre post : List SymVal} {C : SymValCtx}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : @CbReplShape krate C elemTy' v_mid τ_sub v_sub repl) :
      @CbReplShape krate (.slice elemTy pre C post) (.slice elemTy')
        (.slice (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .slice (vs_pre ++ repl u :: vs_post))
  | sliceArray {elemTy elemTy' : SymTy} {pre post : List SymVal} {C : SymValCtx}
      {vs_pre : List LLBCVal} {v_mid : LLBCVal} {vs_post : List LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hvs_pre : vs_pre.length = pre.length) (hvs_post : vs_post.length = post.length)
      (hinner : @CbReplShape krate C elemTy' v_mid τ_sub v_sub repl) :
      @CbReplShape krate (.slice elemTy pre C post) (.array elemTy' (pre.length + 1 + post.length))
        (.array (vs_pre ++ v_mid :: vs_post)) τ_sub v_sub
        (fun u => .array (vs_pre ++ repl u :: vs_post))
  | box {C : SymValCtx} {innerTy : SymTy} {p_heap : MrPlace} {inner_v : LLBCVal}
      {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hinner : @CbReplShape krate C innerTy inner_v τ_sub v_sub repl) :
      @CbReplShape krate (.box C) (.box innerTy) (.box p_heap inner_v) τ_sub v_sub
        (fun u => .box p_heap (repl u))
  | borrowMut {ℓ ℓ_w : LLBC.Loan} {C : SymValCtx} {ρ : RegionVar} {innerTy : SymTy}
      {v_in : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
      (hinner : @CbReplShape krate C innerTy v_in τ_sub v_sub repl) :
      @CbReplShape krate (.borrowMut ℓ C) (.ref ρ innerTy .Mut) (.borrowMut ℓ_w v_in) τ_sub v_sub
        (fun u => .borrowMut ℓ_w (repl u))

theorem CbReplShape.of_ownValCtxShape
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan} {S : ShrLoanPin T GF Eff pc}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal}
    (hsh : OwnValCtxShape env L S C τ v_llbc τ_sub v_sub repl)
    (hns : C.insideLoanShr = false) :
    CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl := by
  induction hsh with
  | hole τ v => exact .hole τ v
  | pattern hne _ _ ih => exact .pattern hne (ih hns)
  | tuple h1 h2 h3 h4 _ ih => exact .tuple h1 h2 h3 h4 (ih (by simpa [SymValCtx.insideLoanShr] using hns))
  | struct hst h1 h2 h3 h4 _ ih => exact .struct hst h1 h2 h3 h4 (ih (by simpa [SymValCtx.insideLoanShr] using hns))
  | variant hen h1 h2 h3 h4 _ ih => exact .variant hen h1 h2 h3 h4 (ih (by simpa [SymValCtx.insideLoanShr] using hns))
  | array h1 h2 _ ih => exact .array h1 h2 (ih (by simpa [SymValCtx.insideLoanShr] using hns))
  | slice h1 h2 _ ih => exact .slice h1 h2 (ih (by simpa [SymValCtx.insideLoanShr] using hns))
  | box _ ih => exact .box (ih (by simpa [SymValCtx.insideLoanShr] using hns))
  | borrowMut _ _ ih => exact .borrowMut (ih (by simpa [SymValCtx.insideLoanShr] using hns))
  | loanShrUnpinned _ _ => simp [SymValCtx.insideLoanShr] at hns

private theorem cbReplShape_array_to_sliceArray {krate : Crate}
    {et : SymTy} {pre post : List SymVal} {τ v₁ τ_sub v_sub} {r : LLBCVal → LLBCVal}
    (h : CbReplShape (krate := krate) (.array et pre .hole post) τ v₁ τ_sub v_sub r) :
    CbReplShape (krate := krate) (.slice et pre .hole post) τ v₁ τ_sub v_sub r := by
  generalize hC : SymValCtx.array et pre .hole post = C₀ at h
  induction h with
  | hole => cases hC
  | pattern _ _ ih => exact .pattern (by simp) (ih hC)
  | array h1 h2 hinner =>
    injection hC with h_et h_pre hc h_post; subst h_et h_pre hc h_post
    exact .sliceArray (elemTy := et) h1 h2 hinner
  | tuple | struct _ | variant _ | slice | sliceArray | box | borrowMut => cases hC

private theorem cbReplShape_comp {krate : Crate} :
    ∀ {C₁ C₂ : SymValCtx} {τ v₁ τ_m v₂ τ_sub v_sub} {r₁ r₂ : LLBCVal → LLBCVal},
      CbReplShape (krate := krate) C₁ τ v₁ τ_m v₂ r₁ →
      CbReplShape (krate := krate) C₂ τ_m v₂ τ_sub v_sub r₂ →
      CbReplShape (krate := krate) (C₁.comp C₂) τ v₁ τ_sub v_sub (fun u => r₁ (r₂ u)) := by
  intro C₁ C₂ τ v₁ τ_m v₂ τ_sub v_sub r₁ r₂ h1 h2
  induction h1 with
  | hole => exact h2
  | pattern hne _ ih => exact .pattern (cb_symValCtx_comp_ne_hole hne) (ih h2)
  | tuple htp htq hvp hvq _ ih => exact .tuple htp htq hvp hvq (ih h2)
  | struct hst htp htq hvp hvq _ ih => exact .struct hst htp htq hvp hvq (ih h2)
  | variant hen htp htq hvp hvq _ ih => exact .variant hen htp htq hvp hvq (ih h2)
  | array hvp hvq _ ih => exact .array hvp hvq (ih h2)
  | slice hvp hvq _ ih => exact .slice hvp hvq (ih h2)
  | sliceArray hvp hvq _ ih => exact .sliceArray hvp hvq (ih h2)
  | box _ ih => exact .box (ih h2)
  | borrowMut _ ih => exact .borrowMut (ih h2)

private theorem cb_ownValLoanFrac_array_slice_swap
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {F : BorShrFracMap} (et : SymTy) (es : List SymVal) (v_llbc : LLBCVal) :
    ∀ {τ : SymTy} {elemTy : SymTy} {len : Nat},
      ovsStripPatternsCore τ = .array elemTy len →
      OwnValLoanFrac env L Γ Γ_symB S γt F (.slice et es) τ v_llbc ⊣⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F (.array et es) τ v_llbc
  | .pattern base pat, elemTy, len, hs => by
    have h1 : ∀ t ℓ σ sn, SymVal.slice et es ≠ .bot t ∧ SymVal.slice et es ≠ .loanMut ℓ t ∧
        SymVal.slice et es ≠ .ignored t ∧ SymVal.slice et es ≠ .sym σ t ∧
        SymVal.slice et es ≠ .symB σ t ∧ SymVal.slice et es ≠ .loanShr ℓ sn :=
      fun _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    have h2 : ∀ t ℓ σ sn, SymVal.array et es ≠ .bot t ∧ SymVal.array et es ≠ .loanMut ℓ t ∧
        SymVal.array et es ≠ .ignored t ∧ SymVal.array et es ≠ .sym σ t ∧
        SymVal.array et es ≠ .symB σ t ∧ SymVal.array et es ≠ .loanShr ℓ sn :=
      fun _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    exact (OwnValLoanFrac_pattern_iff _ _ _ _ _ _ _ _ _ _ v_llbc h1).trans
      ((cb_ownValLoanFrac_array_slice_swap et es v_llbc (by simpa [ovsStripPatternsCore] using hs)).trans
        (OwnValLoanFrac_pattern_iff _ _ _ _ _ _ _ _ _ _ v_llbc h2).symm)
  | .array el n, elemTy, len, hs => by
    simp only [ovsStripPatternsCore, SymTy.array.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    cases v_llbc with
    | array vs =>
      exact (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et el es n vs).trans
        (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et el es n vs).symm
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]; exact .rfl
  | .slice _, _, _, hs | .ref _ _ _, _, _, hs | .scalar _, _, _, hs | .tuple _, _, _, hs
  | .adt _ _ _ _ _, _, _, hs | .box _, _, _, hs | .rawPtr _ _, _, _, hs
  | .fnDef _ _, _, _, hs | .fnPtr _ _, _, _, hs | .typeVar _, _, _, hs
  | .traitType _ _, _, _, hs | .never, _, _, hs => by simp [ovsStripPatternsCore] at hs

private theorem cb_symCtxTraversesSized_array_hole (env : HiTypeEnv T GF Eff pc)
    (et : SymTy) (pre post : List SymVal) :
    ∀ {τ : SymTy} {elemTy : SymTy} {len : Nat},
      ovsStripPatternsCore τ = .array elemTy len →
      SymCtxTraversesSized env (.array et pre .hole post) τ
  | .pattern base pat, elemTy, len, hs =>
    (cb_symCtxTraversesSized_pattern_iff env (by simp)).mpr
      (cb_symCtxTraversesSized_array_hole env et pre post (by simpa [ovsStripPatternsCore] using hs))
  | .array _ _, _, _, _ => by unfold SymCtxTraversesSized; simp [ovsStripPatternsCore]; unfold SymCtxTraversesSized; trivial
  | .slice _, _, _, hs | .ref _ _ _, _, _, hs | .scalar _, _, _, hs | .tuple _, _, _, hs
  | .adt _ _ _ _ _, _, _, hs | .box _, _, _, hs | .rawPtr _ _, _, _, hs
  | .fnDef _ _, _, _, hs | .fnPtr _ _, _, _, hs | .typeVar _, _, _, hs
  | .traitType _ _, _, _, hs | .never, _, _, hs => by simp [ovsStripPatternsCore] at hs

private theorem cb_ownValLoanFrac_slice_is_slice
    {env : HiTypeEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv} {S : ShrLoanPin T GF Eff pc}
    {γt : LLBCThreadId} {F : BorShrFracMap} {et : SymTy} {es : List SymVal} {v_llbc : LLBCVal} :
    ∀ {τ elemTy : SymTy}, ovsStripPatternsCore τ = .slice elemTy →
      OwnValLoanFrac env L Γ Γ_symB S γt F (.slice et es) τ v_llbc ⊢@{IProp GF}
        ⌜∃ vs, v_llbc = .slice vs⌝
  | .pattern base pat, elemTy, hs => by
    have hnot : ∀ t ℓ σ sn, SymVal.slice et es ≠ .bot t ∧ SymVal.slice et es ≠ .loanMut ℓ t ∧
        SymVal.slice et es ≠ .ignored t ∧ SymVal.slice et es ≠ .sym σ t ∧
        SymVal.slice et es ≠ .symB σ t ∧ SymVal.slice et es ≠ .loanShr ℓ sn :=
      fun _ _ _ _ => ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h),
        (fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩
    exact (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.slice et es) base pat v_llbc hnot).1.trans
      (cb_ownValLoanFrac_slice_is_slice (by simpa [ovsStripPatternsCore] using hs))
  | .slice _, _, _ => by
    cases v_llbc with
    | slice vs => iintro _; ipureintro; exact ⟨vs, rfl⟩
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | .ref _ _ _, _, hs | .scalar _, _, hs | .tuple _, _, hs | .array _ _, _, hs
  | .adt _ _ _ _ _, _, hs | .box _, _, hs | .rawPtr _ _, _, hs | .fnDef _ _, _, hs
  | .fnPtr _ _, _, hs | .typeVar _, _, hs | .traitType _ _, _, hs | .never, _, hs => by
    simp [ovsStripPatternsCore] at hs

/-- `[P1-3c]` Primary placed 1-hole focusing theorem (`borrows_placed_hole_focus_acc`) handling
    arbitrary sized + nested `&mut [T]` slice contexts (including `.borrowMut ℓ_s .hole` over
    unsized `.slice` and coerced `.slice`-at-`.array`), with zero `hno_unsized_hole`/`cbNoBareSlice`. -/
theorem borrows_placed_hole_focus_acc
    (env : HiTypeEnv T GF Eff pc) (hSlCoh : CbSliceSemBridgeCoh env)
    (huns_only_slice : ∀ τ_u, isUnsizedTarget env τ_u = true → ∃ el, ovsStripPatternsCore τ_u = .slice el)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} {τ : SymTy} {t_root : TyApp} {p_root : MrPlace}
    {F : BorShrFracMap} {v_sym v_hole : SymVal} {v_llbc : LLBCVal}
    (hns : C.insideLoanShr = false)
    (hcomp : SymTyAppCompat env τ t_root) (hplug : v_sym = C.plug v_hole) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      (∃ (t' : TyApp) (p' : MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧
          cbCtxTargetTy? env.krate C τ = some τ_sub ∧
          (∀ u, u ≠ .bot → repl u ≠ .bot) ∧
          (C ≠ .hole → ∀ u, repl u ≠ .bot) ∧
          repl v_sub = v_llbc ∧
          (CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl ∨
            (C.insideBorrowMut = true ∧ repl = fun _ => v_llbc))⌝ ∗
        (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root (repl v_sub') ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ (repl v_sub'))) ∨
      (∃ (C_o : SymValCtx) (ℓ_s : LLBC.Loan) (τ_sub elemTy : SymTy)
          (I_slice : SemTyInterp T GF pc) (p_wide : MrPlace) (v_slice : LLBCVal),
        ⌜C = C_o.comp (.borrowMut ℓ_s .hole) ∧
          cbCtxTargetTy? env.krate C τ = some τ_sub ∧
          isUnsizedTarget env τ_sub = true ∧
          ovsStripPatternsCore τ_sub = .slice elemTy ∧
          env.resolveSem? τ_sub = some I_slice ∧
          I_slice.resolvedTy.pointee.layout.isSized = false⌝ ∗
        I_slice.ownPlace γt p_wide v_slice ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_slice ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_slice' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
            (∀ elemTy' es', v_hole' = .slice elemTy' es' →
              (∃ elemTy₀ es₀, v_hole = .slice elemTy₀ es₀ ∧ es'.length = es₀.length) ∨
              p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length)))⌝ -∗
          I_slice.ownPlace γt p_wide v_slice' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_slice' -∗
          (evalTyAppPreds env.hκ.toInstCtx t_root).ownPlace γt p_root v_llbc ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ v_llbc)) := by
  subst hplug
  iintro ⟨Hpl, Hfr⟩
  icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt C τ F v_hole v_llbc hns) $$ Hfr with
    ⟨%hcase, Hfr⟩
  rcases hcase with hsz | ⟨C_outer, ℓ_s, et, pre, C_inner, post, τ_ref, ρ, innerTy, elemTy,
      rfl, hsz_out, htgt, href, hs_in, huns_in⟩ |
      ⟨C_outer, ℓ_s, τ_ref, ρ, inT, rfl, huns_f, hsz_out, htgt, href⟩ |
      ⟨C_outer, et, pre, C_in, post, τ_sl, rfl, hsz_out, htgt, hsl_or_arr⟩
  · ileft
    icases (OwnLocalHole_focus_acc env L Γ Γ_symB S γt hns hsz hcomp rfl) $$ [Hpl Hfr] with
      ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hc', hsh'⟩, _, Ht', Hfr', Hw⟩
    · iframe Hpl Hfr
    iexists t', p', τ_sub, v_sub, repl
    isplitr
    · ipureintro
      exact ⟨hc', cb_ctxTargetTy?_of_ownValCtxShape hsh' hns,
        cb_ownValCtxShape_repl_ne_bot_of_ne_bot hsh',
        cb_ownValCtxShape_repl_ne_bot_of_ne_hole hsh',
        cb_ownValCtxShape_repl_apply hsh',
        Or.inl (CbReplShape.of_ownValCtxShape hsh' hns)⟩
    iframe Ht' Hfr' Hw
  · have hns_split := by simpa [SymValCtx.insideLoanShr_comp, Bool.or_eq_false_iff] using hns
    have hns_out : C_outer.insideLoanShr = false := hns_split.1
    have hns_in : C_inner.insideLoanShr = false := by
      simpa [SymValCtx.insideLoanShr] using hns_split.2
    have hplug_step : (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))).plug v_hole =
        (C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))).plug (C_inner.plug v_hole) := by
      rw [SymValCtx.plug_comp, SymValCtx.plug_comp]; rfl
    irevert Hfr; rw [hplug_step]; iintro Hfr
    icases (cb_unsized_slice_elem_focus_exact env hSlCoh L Γ Γ_symB S γt hns_out hsz_out hcomp htgt href hs_in huns_in rfl) $$
      [Hpl Hfr] with ⟨%t_elem, %p_elem, %v_elem, %⟨hc_elem, hv_ne_bot⟩, Hpl_el, Hfr_el, Hw_step⟩
    · iframe Hpl Hfr
    let C_step := C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))
    have hat_eq : F.atCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))) =
        (F.atCtx C_step).atCtx C_inner := by
      have hc : C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post)) = C_step.comp C_inner := by
        simp [C_step, SymValCtx.comp_assoc]; rfl
      rw [hc, BorShrFracMap.atCtx_comp]
    have htgt_step : cbCtxTargetTy? env.krate C_step τ = some elemTy := by
      dsimp only [C_step]; rw [cb_ctxTargetTy?_comp, cb_ctxTargetTy?_of_symCtxTargetTy? env.krate htgt]
      simp [cbCtxTargetTy?, SymCtxStepTy?, href, hs_in]
    have _hlt : sizeOf C_inner < sizeOf (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))) :=
      cb_sizeOf_comp_slice_lt C_outer ℓ_s et pre C_inner post
    icases (borrows_placed_hole_focus_acc env hSlCoh huns_only_slice L Γ Γ_symB S γt hns_in hc_elem rfl) $$
      [Hpl_el Hfr_el] with Hres_in
    · iframe Hpl_el Hfr_el
    icases Hres_in with
      (⟨%t', %p', %τ_sub, %v_sub, %repl_in, %⟨hc', htgt_in, _, _, _, _⟩, Ht', Hfr', Hw_in⟩ |
       ⟨%C_o, %ℓ', %τ_sub, %el', %I_sl, %p_wide, %v_sl, %⟨rfl, htgt_in, huns', hel', hsem', hsz'⟩, Hpl_sl, Hfr', Hw_in⟩)
    · ileft
      have htgt_full : cbCtxTargetTy? env.krate (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))) τ = some τ_sub := by
        have hc : C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post)) = C_step.comp C_inner := by
          simp [C_step, SymValCtx.comp_assoc]; rfl
        rw [hc, cb_ctxTargetTy?_comp, htgt_step]; exact htgt_in
      have hbm_all : (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))).insideBorrowMut = true := by
        simp [SymValCtx.insideBorrowMut_comp, SymValCtx.insideBorrowMut]
      iexists t', p', τ_sub, v_sub, (fun _ => v_llbc)
      isplitr; · ipureintro; exact ⟨hc', htgt_full, fun _ _ => hv_ne_bot, fun _ _ => hv_ne_bot, rfl, Or.inr ⟨hbm_all, rfl⟩⟩
      isplitl [Ht']; · iexact Ht'
      isplitl [Hfr']; · rw [hat_eq]; iexact Hfr'
      iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_all Hu_pl Hu_fr
      have hcomp_eq : C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post)) = C_step.comp C_inner := by
        simp [C_step, SymValCtx.comp_assoc]; rfl
      rw [hcomp_eq] at hctx_all
      obtain ⟨hctx_step, hctx_in⟩ := OvsCtxPreserves_comp_split hctx_all
      icases Hw_in $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_in Hu_pl Hu_fr with ⟨Hown_el', Hfr_el'⟩
      icases Hw_step $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_step).plugCtx C_inner F_hole') %(C_inner.plug v_hole')
        %(repl_in v_sub') %hctx_step Hown_el' Hfr_el' with ⟨Hown_root', Hfr_root'⟩
      have hpf : F.plugCtx C_step ((F.atCtx C_step).plugCtx C_inner F_hole') =
          F.plugCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))) F_hole' := by
        rw [hcomp_eq, BorShrFracMap.plugCtx_comp]
      have hpv : (C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))).plug (C_inner.plug v_hole') =
          (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))).plug v_hole' := by
        rw [SymValCtx.plug_comp, SymValCtx.plug_comp]; rfl
      irevert Hown_root' Hfr_root'; rw [hpf, hpv]; iintro H1 H2; iframe H1 H2
    · iright
      have hcomp_c : C_outer.comp (.borrowMut ℓ_s (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post)) =
          (C_step.comp C_o).comp (.borrowMut ℓ' .hole) := by
        simp [C_step, SymValCtx.comp_assoc]; rfl
      have htgt_full : cbCtxTargetTy? env.krate ((C_step.comp C_o).comp (.borrowMut ℓ' .hole)) τ = some τ_sub := by
        rw [← hcomp_c]
        have hc : C_outer.comp (.borrowMut ℓ_s (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post)) =
            C_step.comp (C_o.comp (.borrowMut ℓ' .hole)) := by
          simp [C_step, SymValCtx.comp_assoc]; rfl
        rw [hc, cb_ctxTargetTy?_comp, htgt_step]; exact htgt_in
      iexists (C_step.comp C_o), ℓ', τ_sub, el', I_sl, p_wide, v_sl
      isplitr; · ipureintro; exact ⟨hcomp_c, hcomp_c ▸ htgt_full, huns', hel', hsem', hsz'⟩
      isplitl [Hpl_sl]; · iexact Hpl_sl
      isplitl [Hfr']
      · have hc_at : F.atCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post))) =
            (F.atCtx C_step).atCtx (C_o.comp (.borrowMut ℓ' .hole)) := hat_eq
        rw [hc_at]; iexact Hfr'
      iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %⟨hctx_all, hlen_ok⟩ Hu_pl Hu_fr
      have hcomp_eq : C_outer.comp (.borrowMut ℓ_s (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post)) =
          C_step.comp (C_o.comp (.borrowMut ℓ' .hole)) := by
        simp [C_step, SymValCtx.comp_assoc]; rfl
      rw [hcomp_eq] at hctx_all
      obtain ⟨hctx_step, hctx_in⟩ := OvsCtxPreserves_comp_split hctx_all
      icases Hw_in $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %⟨hctx_in, hlen_ok⟩ Hu_pl Hu_fr with
        ⟨Hown_el', Hfr_el'⟩
      icases Hw_step $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole')
        %((C_o.comp (.borrowMut ℓ' .hole)).plug v_hole') %v_elem %hctx_step Hown_el' Hfr_el' with ⟨Hown_root', Hfr_root'⟩
      have hpf : F.plugCtx C_step ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole') =
          F.plugCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post))) F_hole' := by
        rw [hcomp_eq, BorShrFracMap.plugCtx_comp]
      have hpv : (C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))).plug ((C_o.comp (.borrowMut ℓ' .hole)).plug v_hole') =
          (C_outer.comp (.borrowMut ℓ_s (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post))).plug v_hole' := by
        rw [SymValCtx.plug_comp C_outer, SymValCtx.plug_comp C_outer]; rfl
      irevert Hown_root' Hfr_root'; rw [hpf, hpv]; iintro H1 H2; iframe H1 H2
  · iright
    have hns_split : C_outer.insideLoanShr = false ∧ (SymValCtx.borrowMut ℓ_s .hole).insideLoanShr = false := by
      simpa [SymValCtx.insideLoanShr_comp, Bool.or_eq_false_iff] using hns
    have hns_out : C_outer.insideLoanShr = false := hns_split.1
    have hplug_out : (C_outer.comp (.borrowMut ℓ_s .hole)).plug v_hole = C_outer.plug (.borrowMut ℓ_s v_hole) := by
      rw [SymValCtx.plug_comp]; rfl
    irevert Hfr; rw [hplug_out]; iintro Hfr
    icases (OwnLocalHole_focus_acc env L Γ Γ_symB S γt hns_out hsz_out hcomp rfl) $$ [Hpl Hfr] with
      ⟨%t_ref, %p_ref, %τ_r, %v_ref, %repl_out, %⟨hc_ref, hsh_out⟩, _, Hown_ref, Hfr_ref, Hw_out⟩
    · iframe Hpl Hfr
    have hrepl_eq : repl_out v_ref = v_llbc := cb_ownValCtxShape_repl_apply hsh_out
    have hstrip_ref : ovsStripPatternsCore τ_r = .ref ρ inT .Mut :=
      (OwnValCtxShape_target_strip_eq hsh_out htgt).trans href
    obtain ⟨elemTy, hel_in⟩ := huns_only_slice inT huns_f
    icases (cb_ownValLoanFrac_borrowMut_unsized_resolveSem huns_f τ_r hstrip_ref) $$ Hfr_ref with
      ⟨%⟨I_slice, hsem_sl⟩, Hfr_ref⟩
    have huns_sl : I_slice.resolvedTy.pointee.layout.isSized = false := by
      have heq_sl : env.resolveSem? (.slice elemTy) = some I_slice := by
        rw [← hel_in, hSlCoh.stripPatSem huns_f]; exact hsem_sl
      exact (hSlCoh.sliceCoh heq_sl).1
    icases (OwnPlacedBorrowMutUnsized_deref_acc env L Γ Γ_symB S γt
        hstrip_ref hsem_sl huns_sl hc_ref) $$ [Hown_ref Hfr_ref] with
      ⟨%ℓ_w, %p_wide, %_, %v_slice, %⟨_, hv_ref⟩, _, Hpl_sl, Hfr_sl, Hw_bm⟩
    · iframe Hown_ref Hfr_ref
    have hv_llbc_eq : repl_out (.borrowRes ℓ_w) = v_llbc := hv_ref ▸ hrepl_eq
    have htgt_full : cbCtxTargetTy? env.krate (C_outer.comp (.borrowMut ℓ_s .hole)) τ = some inT := by
      rw [cb_ctxTargetTy?_comp, cb_ctxTargetTy?_of_symCtxTargetTy? env.krate htgt]
      simp [cbCtxTargetTy?, SymCtxStepTy?, href]
    have hat_eq : F.atCtx (C_outer.comp (.borrowMut ℓ_s .hole)) = (F.atCtx C_outer).atInner := by
      rw [← BorShrFracMap.atCtx_comp, BorShrFracMap.atCtx_borrowMut, BorShrFracMap.atCtx_hole]
    iexists C_outer, ℓ_s, inT, elemTy, I_slice, p_wide, v_slice
    isplitr; · ipureintro; exact ⟨rfl, htgt_full, huns_f, hel_in, hsem_sl, huns_sl⟩
    isplitl [Hpl_sl]; · iexact Hpl_sl
    isplitl [Hfr_sl]; · rw [hat_eq]; iexact Hfr_sl
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %⟨hctx_all, hlen_ok⟩ Hu_pl Hu_fr
    obtain ⟨hctx_out, hctx_bm⟩ := OvsCtxPreserves_comp_split hctx_all
    have hL_s : L' ℓ_s = L ℓ_s := hctx_bm.1 ℓ_s (by simp [loansInCtx, collectInCtx])
    have hpres_bm : L' ℓ_s = L ℓ_s ∧
        (∀ elemTy' es', v_hole' = .slice elemTy' es' →
          (∃ elemTy₀ es₀, v_hole = .slice elemTy₀ es₀ ∧ es'.length = es₀.length) ∨
          p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length))) := ⟨hL_s, hlen_ok⟩
    icases Hw_bm $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %hpres_bm Hu_pl Hu_fr with
      ⟨Hown_ref', Hfr_ref'⟩
    icases Hw_out $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole) F_hole')
      %(.borrowMut ℓ_s v_hole') %(.borrowRes ℓ_w) %hctx_out Hown_ref' Hfr_ref' with ⟨Hown_root', Hfr_root'⟩
    have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole) F_hole') =
        F.plugCtx (C_outer.comp (.borrowMut ℓ_s .hole)) F_hole' := by
      rw [BorShrFracMap.plugCtx_comp]
    have hpv : C_outer.plug (.borrowMut ℓ_s v_hole') = (C_outer.comp (.borrowMut ℓ_s .hole)).plug v_hole' := by
      rw [SymValCtx.plug_comp]; rfl
    irevert Hown_root' Hfr_root'; rw [hv_llbc_eq, hpf, hpv]; iintro H1 H2; iframe H1 H2
  · have hns_split : C_outer.insideLoanShr = false ∧ (SymValCtx.slice et pre C_in post).insideLoanShr = false := by
      simpa [SymValCtx.insideLoanShr_comp, Bool.or_eq_false_iff] using hns
    have hns_out : C_outer.insideLoanShr = false := hns_split.1
    have hns_sl : (SymValCtx.slice et pre C_in post).insideLoanShr = false := hns_split.2
    have hns_in : C_in.insideLoanShr = false := by
      simpa [SymValCtx.insideLoanShr] using hns_sl
    have hplug_out : (C_outer.comp (.slice et pre C_in post)).plug v_hole =
        C_outer.plug (.slice et (pre ++ C_in.plug v_hole :: post)) := by
      rw [SymValCtx.plug_comp]; rfl
    irevert Hfr; rw [hplug_out]; iintro Hfr
    icases (OwnLocalHole_focus_acc env L Γ Γ_symB S γt hns_out hsz_out hcomp rfl) $$ [Hpl Hfr] with
      ⟨%t_sl, %p_sl, %τ_sl', %v_sl, %repl_out, %⟨hc_sl, hsh_out⟩, _, Hown_sl, Hfr_sl, Hw_out⟩
    · iframe Hpl Hfr
    have hrepl_eq : repl_out v_sl = v_llbc := cb_ownValCtxShape_repl_apply hsh_out
    have hstrip_sl : ovsStripPatternsCore τ_sl' = ovsStripPatternsCore τ_sl :=
      OwnValCtxShape_target_strip_eq hsh_out htgt
    rcases hsl_or_arr with ⟨elemTy, hsl⟩ | ⟨elemTy, len, harr⟩
    · iexfalso
      icases (cb_ownValLoanFrac_slice_is_slice (hstrip_sl.trans hsl)) $$ Hfr_sl with %⟨vs, rfl⟩
      iapply (cb_symTyAppCompat_slice_ownPlace_false γt p_sl (v := .slice vs)
        (by intro h; cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) (hstrip_sl.trans hsl) hc_sl)
      iexact Hown_sl
    · have hstrip_arr : ovsStripPatternsCore τ_sl' = .array elemTy len := hstrip_sl.trans harr
      icases (cb_ownValLoanFrac_array_slice_swap et (pre ++ C_in.plug v_hole :: post) v_sl hstrip_arr).mp $$ Hfr_sl with
        Hfr_arr
      have hsz_arr : SymCtxTraversesSized env (.array et pre .hole post) τ_sl' :=
        cb_symCtxTraversesSized_array_hole env et pre post hstrip_arr
      have hns_arr : (SymValCtx.array et pre .hole post).insideLoanShr = false := by
        simp [SymValCtx.insideLoanShr]
      icases (OwnLocalHole_focus_acc env L Γ Γ_symB S γt (C := .array et pre .hole post)
          (v_sym := .array et (pre ++ C_in.plug v_hole :: post))
          (v_hole := C_in.plug v_hole) hns_arr hsz_arr hc_sl rfl) $$ [Hown_sl Hfr_arr] with
        ⟨%t_elem, %p_elem, %τ_elem, %v_elem, %repl_arr, %⟨hc_elem, hsh_arr⟩, _, Hown_el, Hfr_el, Hw_arr⟩
      · iframe Hown_sl Hfr_arr
      have hrepl_arr_eq : repl_arr v_elem = v_sl := cb_ownValCtxShape_repl_apply hsh_arr
      have htgt_arr_step : cbCtxTargetTy? env.krate (.slice et pre .hole post) τ_sl' = some τ_elem := by
        have ht_a := cb_ctxTargetTy?_of_ownValCtxShape hsh_arr hns_arr
        cases hτ_st : ovsStripPatternsCore τ_sl' <;> rw [hτ_st] at hstrip_arr <;> cases hstrip_arr
        have h1 : ∀ τ₀, ovsStripPatternsCore τ₀ = .array elemTy len →
            cbCtxTargetTy? env.krate (.slice et pre .hole post) τ₀ =
              cbCtxTargetTy? env.krate (.array et pre .hole post) τ₀ := fun τ₀ hs0 => by
          unfold cbCtxTargetTy?; rw [hs0]; unfold cbCtxTargetTy? SymCtxStepTy?; rw [hs0]; rfl
        rw [h1 τ_sl' (hτ_st ▸ rfl)]; exact ht_a
      let C_step := C_outer.comp (.slice et pre .hole post)
      have hat_eq : F.atCtx (C_outer.comp (.slice et pre C_in post)) = (F.atCtx C_step).atCtx C_in := by
        have hc : C_outer.comp (.slice et pre C_in post) = C_step.comp C_in := by
          simp [C_step, SymValCtx.comp_assoc]; rfl
        rw [hc, BorShrFracMap.atCtx_comp]
      have htgt_step : cbCtxTargetTy? env.krate C_step τ = some τ_elem := by
        dsimp only [C_step]
        rw [cb_ctxTargetTy?_comp, cb_ctxTargetTy?_of_symCtxTargetTy? env.krate htgt]
        have hteq_sl : cbCtxTargetTy? env.krate (.slice et pre .hole post) τ_sl =
            cbCtxTargetTy? env.krate (.slice et pre .hole post) τ_sl' := by
          unfold cbCtxTargetTy?; rw [hstrip_sl]
        dsimp only [Option.bind]; rw [hteq_sl, htgt_arr_step]
      have _hlt : sizeOf C_in < sizeOf (C_outer.comp (.slice et pre C_in post)) :=
        cb_sizeOf_comp_inner_slice_lt C_outer et pre C_in post
      icases (borrows_placed_hole_focus_acc env hSlCoh huns_only_slice L Γ Γ_symB S γt hns_in hc_elem rfl) $$
        [Hown_el Hfr_el] with Hres_in
      · iframe Hown_el Hfr_el
      icases Hres_in with
        (⟨%t', %p', %τ_sub, %v_sub, %repl_in, %⟨hc', htgt_in, hnb_in, _, hap_in, hsh_in⟩, Ht', Hfr', Hw_in⟩ |
         ⟨%C_o, %ℓ', %τ_sub, %el', %I_sl, %p_wide, %v_slice, %⟨rfl, htgt_in, huns', hel', hsem', hsz'⟩, Hpl_sl, Hfr', Hw_in⟩)
      · ileft
        have hc_eq : C_outer.comp (.slice et pre C_in post) = C_step.comp C_in := by
          simp [C_step, SymValCtx.comp_assoc]; rfl
        have htgt_full : cbCtxTargetTy? env.krate (C_outer.comp (.slice et pre C_in post)) τ = some τ_sub := by
          rw [hc_eq, cb_ctxTargetTy?_comp, htgt_step]; exact htgt_in
        have hnb1 : ∀ u, u ≠ .bot → repl_out (repl_arr (repl_in u)) ≠ .bot := fun u hu =>
          cb_ownValCtxShape_repl_ne_bot_of_ne_bot hsh_out _
            (cb_ownValCtxShape_repl_ne_bot_of_ne_hole hsh_arr (by simp) _)
        have hnb2 : C_outer.comp (.slice et pre C_in post) ≠ .hole → ∀ u, repl_out (repl_arr (repl_in u)) ≠ .bot :=
          fun _ u => cb_ownValCtxShape_repl_ne_bot_of_ne_bot hsh_out _
            (cb_ownValCtxShape_repl_ne_bot_of_ne_hole hsh_arr (by simp) _)
        have hap : repl_out (repl_arr (repl_in v_sub)) = v_llbc := by
          rw [hap_in, hrepl_arr_eq, hrepl_eq]
        have hsh_comb : CbReplShape (krate := env.krate) (C_outer.comp (.slice et pre C_in post)) τ v_llbc τ_sub v_sub
              (fun u => repl_out (repl_arr (repl_in u))) ∨
            ((C_outer.comp (.slice et pre C_in post)).insideBorrowMut = true ∧
              (fun u => repl_out (repl_arr (repl_in u))) = fun _ => v_llbc) := by
          rcases hsh_in with hsh_c | ⟨hbm_in, rfl⟩
          · refine Or.inl ?_
            have h1 := cbReplShape_comp (cbReplShape_array_to_sliceArray (CbReplShape.of_ownValCtxShape hsh_arr hns_arr)) hsh_c
            have h2 := cbReplShape_comp (CbReplShape.of_ownValCtxShape hsh_out hns_out) h1
            have h2_eq : C_outer.comp ((SymValCtx.slice et pre .hole post).comp C_in) =
                C_outer.comp (.slice et pre C_in post) := rfl
            rw [h2_eq] at h2; exact h2
          · refine Or.inr ⟨?_, funext fun _ => by rw [hrepl_arr_eq, hrepl_eq]⟩
            simp [SymValCtx.insideBorrowMut_comp, SymValCtx.insideBorrowMut, hbm_in]
        iexists t', p', τ_sub, v_sub, (fun u => repl_out (repl_arr (repl_in u)))
        isplitr; · ipureintro; exact ⟨hc', htgt_full, hnb1, hnb2, hap, hsh_comb⟩
        isplitl [Ht']; · iexact Ht'
        have hat_arr_eq : (F.atCtx C_outer).atCtx (.array et pre .hole post) = F.atCtx C_step := by
          dsimp only [C_step]; rw [← BorShrFracMap.atCtx_comp]; rfl
        isplitl [Hfr']; · rw [hat_eq, ← hat_arr_eq]; iexact Hfr'
        iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_all Hu_pl Hu_fr
        rw [hc_eq] at hctx_all
        obtain ⟨hctx_step, hctx_in⟩ := OvsCtxPreserves_comp_split hctx_all
        have hcomp_step : C_step = C_outer.comp (.slice et pre .hole post) := rfl
        rw [hcomp_step] at hctx_step
        obtain ⟨hctx_out, hctx_sl⟩ := OvsCtxPreserves_comp_split hctx_step
        have hctx_arr : OvsCtxPreserves (.array et pre .hole post) L L' Γ Γ' Γ_symB Γ_symB' S S' := hctx_sl
        icases Hw_in $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_in Hu_pl Hu_fr with ⟨Hown_el', Hfr_el'⟩
        irevert Hfr_el'; rw [hat_arr_eq]; iintro Hfr_el'
        icases Hw_arr $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_step).plugCtx C_in F_hole') %(C_in.plug v_hole')
          %(repl_in v_sub') %hctx_arr Hown_el' Hfr_el' with ⟨Hown_sl', Hfr_arr'⟩
        have hfr_conv := (cb_ownValLoanFrac_array_slice_swap (env := env) (L := L') (Γ := Γ') (Γ_symB := Γ_symB') (S := S') (γt := γt)
            (F := (F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx C_in F_hole'))
            et (pre ++ C_in.plug v_hole' :: post) (repl_arr (repl_in v_sub')) hstrip_arr).2
        have h1 : (F.atCtx C_outer).plugCtx (.array et pre .hole post) ((F.atCtx C_step).plugCtx C_in F_hole') =
            (F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx C_in F_hole') := rfl
        have hp_a : (SymValCtx.array et pre .hole post).plug (C_in.plug v_hole') =
            .array et (pre ++ C_in.plug v_hole' :: post) := rfl
        irevert Hfr_arr'; rw [h1, hp_a]; iintro Hfr_arr'
        ihave hfr_sl' := hfr_conv $$ Hfr_arr'
        icases Hw_out $$ %L' %Γ' %Γ_symB' %S'
          %((F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx C_in F_hole'))
          %(.slice et (pre ++ C_in.plug v_hole' :: post)) %(repl_arr (repl_in v_sub'))
          %hctx_out Hown_sl' hfr_sl' with ⟨Hown_root', Hfr_root'⟩
        have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.slice et pre .hole post)
            ((F.atCtx C_step).plugCtx C_in F_hole')) =
            F.plugCtx (C_outer.comp (.slice et pre C_in post)) F_hole' := by
          rw [hc_eq, hcomp_step, ← BorShrFracMap.plugCtx_comp, ← BorShrFracMap.plugCtx_comp]
        have hpv : C_outer.plug (.slice et (pre ++ C_in.plug v_hole' :: post)) =
            (C_outer.comp (.slice et pre C_in post)).plug v_hole' := by
          rw [SymValCtx.plug_comp]; rfl
        irevert Hown_root' Hfr_root'; rw [hpf, hpv]; iintro H1 H2; iframe H1 H2
      · iright
        have hcomp_c : C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) =
            (C_step.comp C_o).comp (.borrowMut ℓ' .hole) := by
          simp [C_step, SymValCtx.comp_assoc]; rfl
        have htgt_full : cbCtxTargetTy? env.krate ((C_step.comp C_o).comp (.borrowMut ℓ' .hole)) τ = some τ_sub := by
          rw [← hcomp_c]
          have hc : C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) =
              C_step.comp (C_o.comp (.borrowMut ℓ' .hole)) := by
            simp [C_step, SymValCtx.comp_assoc]; rfl
          rw [hc, cb_ctxTargetTy?_comp, htgt_step]; exact htgt_in
        iexists (C_step.comp C_o), ℓ', τ_sub, el', I_sl, p_wide, v_slice
        isplitr; · ipureintro; exact ⟨hcomp_c, hcomp_c ▸ htgt_full, huns', hel', hsem', hsz'⟩
        isplitl [Hpl_sl]; · iexact Hpl_sl
        have hat_arr_eq : (F.atCtx C_outer).atCtx (.array et pre .hole post) = F.atCtx C_step := by
          dsimp only [C_step]; rw [← BorShrFracMap.atCtx_comp]; rfl
        isplitl [Hfr']; · rw [hat_eq, ← hat_arr_eq]; iexact Hfr'
        iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %⟨hctx_all, hlen_ok⟩ Hu_pl Hu_fr
        have hc_eq : C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) =
            C_step.comp (C_o.comp (.borrowMut ℓ' .hole)) := by
          simp [C_step, SymValCtx.comp_assoc]; rfl
        rw [hc_eq] at hctx_all
        obtain ⟨hctx_step, hctx_in⟩ := OvsCtxPreserves_comp_split hctx_all
        have hcomp_step : C_step = C_outer.comp (.slice et pre .hole post) := rfl
        rw [hcomp_step] at hctx_step
        obtain ⟨hctx_out, hctx_sl⟩ := OvsCtxPreserves_comp_split hctx_step
        have hctx_arr : OvsCtxPreserves (.array et pre .hole post) L L' Γ Γ' Γ_symB Γ_symB' S S' := hctx_sl
        icases Hw_in $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %⟨hctx_in, hlen_ok⟩ Hu_pl Hu_fr with
          ⟨Hown_el', Hfr_el'⟩
        irevert Hfr_el'; rw [hat_arr_eq]; iintro Hfr_el'
        icases Hw_arr $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole')
          %((C_o.comp (.borrowMut ℓ' .hole)).plug v_hole') %v_elem %hctx_arr Hown_el' Hfr_el' with ⟨Hown_sl', Hfr_arr'⟩
        have hfr_conv := (cb_ownValLoanFrac_array_slice_swap (env := env) (L := L') (Γ := Γ') (Γ_symB := Γ_symB') (S := S') (γt := γt)
            (F := (F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole'))
            et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post) (repl_arr v_elem) hstrip_arr).2
        have h1 : (F.atCtx C_outer).plugCtx (.array et pre .hole post) ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole') =
            (F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole') := rfl
        have hp_a : (SymValCtx.array et pre .hole post).plug ((C_o.comp (.borrowMut ℓ' .hole)).plug v_hole') =
            .array et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post) := rfl
        irevert Hfr_arr'; rw [h1, hp_a]; iintro Hfr_arr'
        ihave hfr_sl' := hfr_conv $$ Hfr_arr'
        icases Hw_out $$ %L' %Γ' %Γ_symB' %S'
          %((F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole'))
          %(.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post)) %(repl_arr v_elem)
          %hctx_out Hown_sl' hfr_sl' with ⟨Hown_root', Hfr_root'⟩
        have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.slice et pre .hole post)
            ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole')) =
            F.plugCtx (C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post)) F_hole' := by
          rw [BorShrFracMap.plugCtx_comp C_outer (.slice et pre .hole post) F]
          change F.plugCtx C_step ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole') = _
          rw [BorShrFracMap.plugCtx_comp C_step (C_o.comp (.borrowMut ℓ' .hole)) F, ← hc_eq]
        have hpv : C_outer.plug (.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post)) =
            (C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post)).plug v_hole' := by
          rw [SymValCtx.plug_comp C_outer]; rfl
        irevert Hown_root' Hfr_root'; rw [hrepl_arr_eq, hrepl_eq, hpf, hpv]; iintro H1 H2; iframe H1 H2
termination_by sizeOf C


private theorem cb_hasAddrHop_comp_slice :
    ∀ (C₁ : SymValCtx) (et : SymTy) (pre : List SymVal) (C₂ : SymValCtx) (post : List SymVal),
      cbHasAddrHop (C₁.comp (.slice et pre C₂ post)) = (cbHasAddrHop C₁ || cbHasAddrHop C₂)
  | .hole, _, _, _, _ => rfl
  | .tuple _ C_i _, et, pre, C₂, post | .variant _ _ _ _ C_i _, et, pre, C₂, post
  | .array _ _ C_i _, et, pre, C₂, post | .loanShr _ C_i, et, pre, C₂, post
  | .slice _ _ C_i _, et, pre, C₂, post => cb_hasAddrHop_comp_slice C_i et pre C₂ post
  | .box _, _, _, _, _ | .borrowMut _ _, _, _, _, _ => rfl

private theorem cb_slice_val_elem_focus_acc
    (env : HiTypeEnv T GF Eff pc) (hSlCoh : CbSliceSemBridgeCoh env)
    (huns_only_slice : ∀ τ_u, isUnsizedTarget env τ_u = true → ∃ el, ovsStripPatternsCore τ_u = .slice el)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {et elemTy : SymTy} {pre : List SymVal} {C_inner : SymValCtx} {post : List SymVal}
    {v_hole : SymVal} {p_wide : MrPlace} {v_slice : LLBCVal} {F_sl : BorShrFracMap}
    {I_slice : SemTyInterp T GF pc} {t_elem : TyApp}
    (hSl_coh : I_slice.resolvedTy.pointee.layout.isSized = false ∧
      ∃ (I_elem : SemTyInterp T GF pc) (_br : SliceSemBridge pc I_elem I_slice),
        ∀ (t_e : TyApp), SymTyAppCompat env elemTy t_e →
          ∀ γt p_e u, I_elem.ownPlace γt p_e u ⊣⊢@{IProp GF}
            (evalTyAppPreds env.hκ.toInstCtx t_e).ownPlace γt p_e u)
    (hc_elem : SymTyAppCompat env elemTy t_elem)
    (hns_in : C_inner.insideLoanShr = false) :
    I_slice.ownPlace γt p_wide v_slice ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F_sl
        (.slice et (pre ++ C_inner.plug v_hole :: post)) (.slice elemTy) v_slice ⊢@{IProp GF}
      (∃ (t' : TyApp) (p' : MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (_repl_in : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧
          cbCtxTargetTy? env.krate C_inner elemTy = some τ_sub⌝ ∗
        (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F_sl.atCtx (.slice et pre C_inner post)) v_hole τ_sub v_sub ∗
        (∀ L' Γ' Γ_symB' S' F_hole' v_hole' v_sub',
          ⌜OvsCtxPreserves (.slice et pre C_inner post) L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          (evalTyAppPreds env.hκ.toInstCtx t').ownPlace γt p' v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          ∃ v_slice' : LLBCVal,
            I_slice.ownPlace γt p_wide v_slice' ∗
            OwnValLoanFrac env L' Γ' Γ_symB' S' γt
              (F_sl.plugCtx (.slice et pre C_inner post) F_hole')
              (.slice et (pre ++ C_inner.plug v_hole' :: post)) (.slice elemTy) v_slice')) ∨
      (∃ (C_o : SymValCtx) (ℓ_s : LLBC.Loan) (τ_sub el_u : SymTy)
          (I_sl_u : SemTyInterp T GF pc) (p_wide_u : MrPlace) (v_sl_u : LLBCVal),
        ⌜C_inner = C_o.comp (.borrowMut ℓ_s .hole) ∧
          cbCtxTargetTy? env.krate C_inner elemTy = some τ_sub ∧
          isUnsizedTarget env τ_sub = true ∧
          ovsStripPatternsCore τ_sub = .slice el_u ∧
          env.resolveSem? τ_sub = some I_sl_u ∧
          I_sl_u.resolvedTy.pointee.layout.isSized = false⌝ ∗
        I_sl_u.ownPlace γt p_wide_u v_sl_u ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F_sl.atCtx (.slice et pre C_inner post)) v_hole τ_sub v_sl_u ∗
        (∀ L' Γ' Γ_symB' S' F_hole' v_hole' v_slice_u',
          ⌜OvsCtxPreserves (.slice et pre C_inner post) L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
            (∀ elemTy' es', v_hole' = .slice elemTy' es' →
              (∃ elemTy₀ es₀, v_hole = .slice elemTy₀ es₀ ∧ es'.length = es₀.length) ∨
              p_wide_u.ptr.metadata = some (.ElementCount (Int.ofNat es'.length)))⌝ -∗
          I_sl_u.ownPlace γt p_wide_u v_slice_u' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_slice_u' -∗
          ∃ v_slice' : LLBCVal,
            I_slice.ownPlace γt p_wide v_slice' ∗
            OwnValLoanFrac env L' Γ' Γ_symB' S' γt
              (F_sl.plugCtx (.slice et pre C_inner post) F_hole')
              (.slice et (pre ++ C_inner.plug v_hole' :: post)) (.slice elemTy) v_slice')) := by
  obtain ⟨_, I_elem, br, hElemCoh⟩ := hSl_coh
  have hslice_vs : ∀ F_s, OwnValLoanFrac env L Γ Γ_symB S γt F_s
      (.slice et (pre ++ C_inner.plug v_hole :: post)) (.slice elemTy) v_slice ⊢@{IProp GF}
      ∃ vs : List LLBCVal, ⌜v_slice = .slice vs ∧ vs.length = (pre ++ C_inner.plug v_hole :: post).length⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F_s
          (.slice et (pre ++ C_inner.plug v_hole :: post)) (.slice elemTy) v_slice := by
    intro F_s; cases v_slice with
    | slice vs =>
      iintro Hf; icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F_s et elemTy _ vs).mp $$ Hf with ⟨%hl, Hl⟩
      iexists vs; isplitr; · ipureintro; exact ⟨rfl, hl⟩
      iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F_s et elemTy _ vs).mpr
      isplitr; · { ipureintro; exact hl }; · iexact Hl
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  iintro ⟨Hpl_sl, Hfr_sl⟩
  icases hslice_vs F_sl $$ Hfr_sl with ⟨%vs, %⟨hv_sl, hvs_len⟩, Hfr_sl⟩
  subst hv_sl
  have hlt_vs : pre.length < vs.length := by rw [hvs_len]; simp
  obtain ⟨v_elem, hv_elem⟩ : ∃ m, vs[pre.length]? = some m := ⟨vs[pre.length], List.getElem?_eq_getElem hlt_vs⟩
  have hv_elem_eq : vs[pre.length] = v_elem := Option.some.inj ((List.getElem?_eq_getElem hlt_vs).symm.trans hv_elem)
  obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ : ∃ vp vq, vs = vp ++ v_elem :: vq ∧ vp.length = pre.length :=
    ⟨vs.take pre.length, vs.drop (pre.length + 1),
      by rw [← hv_elem_eq, ← List.drop_eq_getElem_cons hlt_vs, List.take_append_drop],
      by simp [Nat.min_eq_left (Nat.le_of_lt hlt_vs)]⟩
  have hvs_post : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvs_len; omega
  have hiff_sl := br.ownPlace_slice_iff γt p_wide (vs_pre ++ v_elem :: vs_post)
  dsimp only [sliceOwnPlace] at hiff_sl
  icases hiff_sl.mp $$ Hpl_sl with ⟨%hp_pure, Helems⟩
  icases (cb_bigSepL_split_at vs_pre v_elem vs_post) $$ Helems with ⟨Hpl_el_i, Hw_sl_pl⟩
  irevert Hpl_el_i Hw_sl_pl; rw [hvs_pre]; iintro Hpl_el_i Hw_sl_pl
  icases (hElemCoh t_elem hc_elem γt (sliceElemPlace p_wide br.elem_sz pre.length) v_elem).mp $$ Hpl_el_i with Hown_el
  have hsh_sl : OwnValCtxShape env L S (.slice et pre .hole post) (.slice elemTy)
      (.slice (vs_pre ++ v_elem :: vs_post)) elemTy v_elem
      (fun u => .slice (vs_pre ++ u :: vs_post)) :=
    .slice hvs_pre hvs_post (.hole elemTy v_elem)
  have hfoc_sl := OwnValLoanFrac_focus_ctx hsh_sl Γ Γ_symB γt F_sl (C_inner.plug v_hole)
  dsimp only [SymValCtx.plug] at hfoc_sl
  icases hfoc_sl $$ Hfr_sl with ⟨Hfr_el, Hw_sl_fr⟩
  have hcomp_sl : SymValCtx.slice et pre C_inner post = (SymValCtx.slice et pre .hole post).comp C_inner := rfl
  have hat_eq : F_sl.atCtx (.slice et pre C_inner post) = (F_sl.atCtx (.slice et pre .hole post)).atCtx C_inner := by
    rw [hcomp_sl, BorShrFracMap.atCtx_comp]
  icases (borrows_placed_hole_focus_acc env hSlCoh huns_only_slice L Γ Γ_symB S γt hns_in hc_elem rfl) $$
    [Hown_el Hfr_el] with Hres_in
  · iframe Hown_el Hfr_el
  icases Hres_in with
    (⟨%t', %p', %τ_sub, %v_sub, %repl_in, %⟨hc', htgt_in, _⟩, Ht', Hfr', Hw_in⟩ |
     ⟨%C_o, %ℓ_s, %τ_sub, %el_u, %I_sl_u, %p_wide_u, %v_sl_u, %⟨rfl, htgt_in, huns_u, hel_u, hsem_u, hsz_u⟩, Hpl_u, Hfr', Hw_in⟩)
  · ileft
    iexists t', p', τ_sub, v_sub, repl_in
    isplitr; · ipureintro; exact ⟨hc', htgt_in⟩
    isplitl [Ht']; · iexact Ht'
    isplitl [Hfr']; · rw [hat_eq]; iexact Hfr'
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_all Hu_pl Hu_fr
    rw [hcomp_sl] at hctx_all
    obtain ⟨hctx_step, hctx_in⟩ := OvsCtxPreserves_comp_split hctx_all
    icases Hw_in $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_in Hu_pl Hu_fr with ⟨Hown_el', Hfr_el'⟩
    icases (hElemCoh t_elem hc_elem γt (sliceElemPlace p_wide br.elem_sz pre.length) (repl_in v_sub')).mpr $$ Hown_el' with Hu_el_i
    ihave Helems' := Hw_sl_pl $$ %(repl_in v_sub') Hu_el_i
    have hlen_new : (vs_pre ++ repl_in v_sub' :: vs_post).length = (vs_pre ++ v_elem :: vs_post).length := by simp
    have hp_pure' : SlicePlacePure T p_wide br.elem_al (vs_pre ++ repl_in v_sub' :: vs_post).length := by
      rw [hlen_new]; exact hp_pure
    ihave Hpl_sl' : I_slice.ownPlace γt p_wide (.slice (vs_pre ++ repl_in v_sub' :: vs_post)) $$ [Helems']
    · iapply (br.ownPlace_slice_iff γt p_wide (vs_pre ++ repl_in v_sub' :: vs_post)).mpr
      dsimp only [sliceOwnPlace]; isplitr; · ipureintro; exact hp_pure'
      iexact Helems'
    ihave Hfr_sl' := Hw_sl_fr $$ %L' %Γ' %Γ_symB' %S' %((F_sl.atCtx (.slice et pre .hole post)).plugCtx C_inner F_hole')
      %(C_inner.plug v_hole') %(repl_in v_sub') %hctx_step Hfr_el'
    have hpf : F_sl.plugCtx (.slice et pre .hole post) ((F_sl.atCtx (.slice et pre .hole post)).plugCtx C_inner F_hole') =
        F_sl.plugCtx (.slice et pre C_inner post) F_hole' := by
      rw [BorShrFracMap.plugCtx_comp (.slice et pre .hole post), ← hcomp_sl]
    irevert Hfr_sl'; rw [hpf]; iintro Hfr_sl'
    iexists (.slice (vs_pre ++ repl_in v_sub' :: vs_post))
    iframe Hpl_sl' Hfr_sl'
  · iright
    iexists C_o, ℓ_s, τ_sub, el_u, I_sl_u, p_wide_u, v_sl_u
    isplitr; · ipureintro; exact ⟨rfl, htgt_in, huns_u, hel_u, hsem_u, hsz_u⟩
    isplitl [Hpl_u]; · iexact Hpl_u
    isplitl [Hfr']; · rw [hat_eq]; iexact Hfr'
    iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice_u' %⟨hctx_all, hlen_ok⟩ Hu_pl Hu_fr
    rw [hcomp_sl] at hctx_all
    obtain ⟨hctx_step, hctx_in⟩ := OvsCtxPreserves_comp_split hctx_all
    icases Hw_in $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice_u' %⟨hctx_in, hlen_ok⟩ Hu_pl Hu_fr with
      ⟨Hown_el', Hfr_el'⟩
    icases (hElemCoh t_elem hc_elem γt (sliceElemPlace p_wide br.elem_sz pre.length) v_elem).mpr $$ Hown_el' with Hu_el_i
    ihave Helems' := Hw_sl_pl $$ %v_elem Hu_el_i
    ihave Hpl_sl' : I_slice.ownPlace γt p_wide (.slice (vs_pre ++ v_elem :: vs_post)) $$ [Helems']
    · iapply (br.ownPlace_slice_iff γt p_wide (vs_pre ++ v_elem :: vs_post)).mpr
      dsimp only [sliceOwnPlace]; isplitr; · ipureintro; exact hp_pure
      iexact Helems'
    ihave Hfr_sl' := Hw_sl_fr $$ %L' %Γ' %Γ_symB' %S' %((F_sl.atCtx (.slice et pre .hole post)).plugCtx (C_o.comp (.borrowMut ℓ_s .hole)) F_hole')
      %((C_o.comp (.borrowMut ℓ_s .hole)).plug v_hole') %v_elem %hctx_step Hfr_el'
    have hpf : F_sl.plugCtx (.slice et pre .hole post) ((F_sl.atCtx (.slice et pre .hole post)).plugCtx (C_o.comp (.borrowMut ℓ_s .hole)) F_hole') =
        F_sl.plugCtx (.slice et pre (C_o.comp (.borrowMut ℓ_s .hole)) post) F_hole' := by
      rw [BorShrFracMap.plugCtx_comp (.slice et pre .hole post), ← hcomp_sl]
    irevert Hfr_sl'; rw [hpf]; iintro Hfr_sl'
    iexists (.slice (vs_pre ++ v_elem :: vs_post))
    iframe Hpl_sl' Hfr_sl'

/-- `[P1-3c]` Mode-B `.anonHole u C` 1-hole focusing (`ownNoAddr` at root) handling arbitrary
    sized + nested `&mut [T]` slice contexts (including `.borrowMut ℓ_s .hole` over unsized `.slice`
    and coerced `.slice`-at-`.array`), with zero `hno_unsized_hole`/`cbNoBareSlice`. -/
theorem borrows_anon_modeB_focus_acc
    (env : HiTypeEnv T GF Eff pc) (hSlCoh : CbSliceSemBridgeCoh env)
    (huns_only_slice : ∀ τ_u, isUnsizedTarget env τ_u = true → ∃ el, ovsStripPatternsCore τ_u = .slice el)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C : SymValCtx} {τ : SymTy} {t_root : TyApp}
    {F : BorShrFracMap} {v_sym v_hole : SymVal} {v_llbc : LLBCVal}
    (hns : C.insideLoanShr = false)
    (hcomp : SymTyAppCompat env τ t_root) (hplug : v_sym = C.plug v_hole) :
    (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      (∃ (t' : TyApp) (p? : Option MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧
          cbCtxTargetTy? env.krate C τ = some τ_sub ∧
          (cbHasAddrHop C = true → ∃ p', p? = some p') ∧
          (∀ u, u ≠ .bot → repl u ≠ .bot) ∧
          (C ≠ .hole → ∀ u, repl u ≠ .bot) ∧
          repl v_sub = v_llbc ∧
          (CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl ∨
            (C.insideBorrowMut = true ∧ repl = fun _ => v_llbc))⌝ ∗
        OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p? v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt (repl v_sub') ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ (repl v_sub'))) ∨
      (∃ (C_o : SymValCtx) (ℓ_s : LLBC.Loan) (τ_sub elemTy : SymTy)
          (I_slice : SemTyInterp T GF pc) (p_wide : MrPlace) (v_slice : LLBCVal),
        ⌜C = C_o.comp (.borrowMut ℓ_s .hole) ∧
          cbCtxTargetTy? env.krate C τ = some τ_sub ∧
          isUnsizedTarget env τ_sub = true ∧
          ovsStripPatternsCore τ_sub = .slice elemTy ∧
          env.resolveSem? τ_sub = some I_slice ∧
          I_slice.resolvedTy.pointee.layout.isSized = false⌝ ∗
        I_slice.ownPlace γt p_wide v_slice ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_slice ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_slice' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S' ∧
            (∀ elemTy' es', v_hole' = .slice elemTy' es' →
              (∃ elemTy₀ es₀, v_hole = .slice elemTy₀ es₀ ∧ es'.length = es₀.length) ∨
              p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length)))⌝ -∗
          I_slice.ownPlace γt p_wide v_slice' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_slice' -∗
          (evalTyAppPreds env.hκ.toInstCtx t_root).ownNoAddr γt v_llbc ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ v_llbc)) := by
  subst hplug
  iintro ⟨Hna, Hfr⟩
  icases (cb_placed_ctx_split_aux env huns_only_slice L Γ Γ_symB S γt C τ F v_hole v_llbc hns) $$ Hfr with
    ⟨%hcase, Hfr⟩
  rcases hcase with hsz | ⟨C_outer, ℓ_s, et, pre, C_inner, post, τ_ref, ρ, innerTy, elemTy,
      rfl, hsz_out, htgt, href, hs_in, huns_in⟩ |
      ⟨C_outer, ℓ_s, τ_ref, ρ, inT, rfl, huns_f, hsz_out, htgt, href⟩ |
      ⟨C_outer, et, pre, C_in, post, τ_sl, rfl, hsz_out, htgt, hsl_or_arr⟩
  · ileft
    icases (OwnValNoAddr_hole_acc env L Γ Γ_symB S γt hns hsz hcomp rfl) $$ [Hna Hfr] with
      ⟨%t', %p?, %τ_sub, %v_sub, %repl, %⟨hc', hsh'⟩, #Htr, Ht', Hfr', Hw⟩
    · iframe Hna Hfr
    by_cases hhop : cbHasAddrHop C = true
    · icases (cb_symCtxOptPlaceTrace_hasAddrHop_some env L C τ t_root v_llbc t' p? v_sub hhop) $$ Htr with %⟨p', hp'⟩
      iexists t', p?, τ_sub, v_sub, repl
      isplitr
      · ipureintro
        exact ⟨hc', cb_ctxTargetTy?_of_ownValCtxShape hsh' hns, fun _ => ⟨p', hp'⟩,
          cb_ownValCtxShape_repl_ne_bot_of_ne_bot hsh',
          cb_ownValCtxShape_repl_ne_bot_of_ne_hole hsh',
          cb_ownValCtxShape_repl_apply hsh',
          Or.inl (CbReplShape.of_ownValCtxShape hsh' hns)⟩
      iframe Ht' Hfr' Hw
    · iexists t', p?, τ_sub, v_sub, repl
      isplitr
      · ipureintro
        exact ⟨hc', cb_ctxTargetTy?_of_ownValCtxShape hsh' hns, fun h => absurd h hhop,
          cb_ownValCtxShape_repl_ne_bot_of_ne_bot hsh',
          cb_ownValCtxShape_repl_ne_bot_of_ne_hole hsh',
          cb_ownValCtxShape_repl_apply hsh',
          Or.inl (CbReplShape.of_ownValCtxShape hsh' hns)⟩
      iframe Ht' Hfr' Hw
  · have hns_split : C_outer.insideLoanShr = false ∧ (SymValCtx.borrowMut ℓ_s (.slice et pre C_inner post)).insideLoanShr = false := by
      simpa [SymValCtx.insideLoanShr_comp, Bool.or_eq_false_iff] using hns
    have hns_out : C_outer.insideLoanShr = false := hns_split.1
    have hns_in : C_inner.insideLoanShr = false := by
      simpa [SymValCtx.insideLoanShr] using hns_split.2
    have hplug_step : (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))).plug v_hole =
        C_outer.plug (.borrowMut ℓ_s (.slice et (pre ++ C_inner.plug v_hole :: post))) := by
      rw [SymValCtx.plug_comp]; rfl
    irevert Hfr; rw [hplug_step]; iintro Hfr
    icases (OwnValNoAddr_hole_acc env L Γ Γ_symB S γt hns_out hsz_out hcomp rfl) $$ [Hna Hfr] with
      ⟨%t_ref, %p_ref?, %τ_r, %v_ref, %repl_out, %⟨hc_ref, hsh_out⟩, _, Hown_ref, Hfr_ref, Hw_out⟩
    · iframe Hna Hfr
    have hrepl_eq : repl_out v_ref = v_llbc := cb_ownValCtxShape_repl_apply hsh_out
    have hstrip_ref : ovsStripPatternsCore τ_r = .ref ρ innerTy .Mut :=
      (OwnValCtxShape_target_strip_eq hsh_out htgt).trans href
    obtain ⟨rfl, ⟨t_elem, hc_elem⟩⟩ := cb_symTyAppCompat_unwrap_refMut_slice hstrip_ref hs_in hc_ref
    icases (cb_ownValLoanFrac_borrowMut_unsized_resolveSem huns_in τ_r hstrip_ref) $$ Hfr_ref with
      ⟨%⟨I_slice, hsem_sl⟩, Hfr_ref⟩
    have hSl_coh := hSlCoh.sliceCoh hsem_sl
    have hat_eq : F.atCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))) =
        ((F.atCtx C_outer).atInner).atCtx (.slice et pre C_inner post) := by
      have h1 : (F.atCtx C_outer).atInner = (F.atCtx C_outer).atCtx (.borrowMut ℓ_s .hole) :=
        ((BorShrFracMap.atCtx_borrowMut ℓ_s .hole (F.atCtx C_outer)).trans (BorShrFracMap.atCtx_hole _)).symm
      have hc : C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post)) =
          (C_outer.comp (.borrowMut ℓ_s .hole)).comp (.slice et pre C_inner post) := by
        simp [SymValCtx.comp_assoc]; rfl
      rw [hc, ← BorShrFracMap.atCtx_comp, ← BorShrFracMap.atCtx_comp, h1]
    have hcomp_tail : SymValCtx.borrowMut ℓ_s (.slice et pre C_inner post) =
        (SymValCtx.borrowMut ℓ_s .hole).comp (.slice et pre C_inner post) := rfl
    have htgt_full_mk : ∀ {τ_sub}, cbCtxTargetTy? env.krate C_inner elemTy = some τ_sub →
        cbCtxTargetTy? env.krate (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))) τ = some τ_sub := by
      intro τ_sub htgt_in
      let C_step := C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))
      have htgt_step : cbCtxTargetTy? env.krate C_step τ = some elemTy := by
        dsimp only [C_step]; rw [cb_ctxTargetTy?_comp, cb_ctxTargetTy?_of_symCtxTargetTy? env.krate htgt]
        simp [cbCtxTargetTy?, SymCtxStepTy?, href, hs_in]
      have hc : C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post)) = C_step.comp C_inner := by
        simp [C_step, SymValCtx.comp_assoc]; rfl
      rw [hc, cb_ctxTargetTy?_comp, htgt_step]; exact htgt_in
    cases p_ref? with
    | some p_ref =>
      irevert Hown_ref; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hown_ref
      icases (OwnPlacedBorrowMutUnsized_deref_acc env L Γ Γ_symB S γt
        hstrip_ref hsem_sl hSl_coh.1 hc_ref) $$ [Hown_ref Hfr_ref] with
        ⟨%ℓ_w, %p_wide, %_, %v_slice, %⟨_, hv_ref⟩, _, Hpl_sl, Hfr_sl, Hw_bm⟩
      · iframe Hown_ref Hfr_ref
      have hv_llbc_eq : repl_out (.borrowRes ℓ_w) = v_llbc := hv_ref ▸ hrepl_eq
      have hv_ne_bot : v_llbc ≠ .bot :=
        hv_llbc_eq ▸ cb_ownValCtxShape_repl_ne_bot_of_ne_bot hsh_out (.borrowRes ℓ_w) (by intro h; cases h)
      icases (cb_slice_val_elem_focus_acc env hSlCoh huns_only_slice L Γ Γ_symB S γt
          hSl_coh hc_elem hns_in) $$ [Hpl_sl Hfr_sl] with Hres_sl
      · iframe Hpl_sl Hfr_sl
      icases Hres_sl with
        (⟨%t', %p', %τ_sub, %v_sub, %repl_in, %⟨hc', htgt_in⟩, Ht', Hfr', Hw_sl⟩ |
         ⟨%C_o, %ℓ', %τ_sub, %el_u, %I_sl_u, %p_wide_u, %v_sl_u, %⟨rfl, htgt_in, huns_u, hel_u, hsem_u, hsz_u⟩, Hpl_u, Hfr', Hw_sl⟩)
      · ileft
        have hbm_all : (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))).insideBorrowMut = true := by
          simp [SymValCtx.insideBorrowMut_comp, SymValCtx.insideBorrowMut]
        iexists t', some p', τ_sub, v_sub, (fun _ => v_llbc)
        isplitr
        · ipureintro
          exact ⟨hc', htgt_full_mk htgt_in, fun _ => ⟨p', rfl⟩,
            fun _ _ => hv_ne_bot, fun _ _ => hv_ne_bot, rfl, Or.inr ⟨hbm_all, rfl⟩⟩
        isplitl [Ht']; · irevert Ht'; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Ht'; iexact Ht'
        isplitl [Hfr']; · rw [hat_eq]; iexact Hfr'
        iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_all Hu_pl Hu_fr
        obtain ⟨hctx_out, hctx_rest⟩ := OvsCtxPreserves_comp_split hctx_all
        rw [hcomp_tail] at hctx_rest
        obtain ⟨hctx_bm, hctx_sl⟩ := OvsCtxPreserves_comp_split hctx_rest
        have hL_s : L' ℓ_s = L ℓ_s := hctx_bm.1 ℓ_s (by simp [loansInCtx, collectInCtx])
        irevert Hu_pl; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hu_pl
        icases Hw_sl $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_sl Hu_pl Hu_fr with
          ⟨%v_slice', Hpl_sl', Hfr_sl'⟩
        have hpres_bm : L' ℓ_s = L ℓ_s ∧
            (∀ elemTy' es',
              SymVal.slice et (pre ++ C_inner.plug v_hole' :: post) = .slice elemTy' es' →
              (∃ elemTy es,
                SymVal.slice et (pre ++ C_inner.plug v_hole :: post) = .slice elemTy es ∧
                es'.length = es.length) ∨
                p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length))) := by
          refine ⟨hL_s, fun _ _ he => ?_⟩; injection he with _ hes; subst hes; exact Or.inl ⟨et, _, rfl, by simp⟩
        icases Hw_bm $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_outer).atInner.plugCtx (.slice et pre C_inner post) F_hole')
          %(.slice et (pre ++ C_inner.plug v_hole' :: post)) %v_slice' %hpres_bm Hpl_sl' Hfr_sl' with
          ⟨Hown_ref', Hfr_ref'⟩
        icases Hw_out $$ %L' %Γ' %Γ_symB' %S'
          %((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole)
            ((F.atCtx C_outer).atInner.plugCtx (.slice et pre C_inner post) F_hole'))
          %(.borrowMut ℓ_s (.slice et (pre ++ C_inner.plug v_hole' :: post)))
          %(.borrowRes ℓ_w) %hctx_out Hown_ref' Hfr_ref' with ⟨Hna_out', Hfr_out'⟩
        have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole)
            ((F.atCtx C_outer).atInner.plugCtx (.slice et pre C_inner post) F_hole')) =
            F.plugCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))) F_hole' := by
          have h1 : (F.atCtx C_outer).atInner = (F.atCtx C_outer).atCtx (.borrowMut ℓ_s .hole) :=
            ((BorShrFracMap.atCtx_borrowMut ℓ_s .hole (F.atCtx C_outer)).trans (BorShrFracMap.atCtx_hole _)).symm
          rw [h1, BorShrFracMap.plugCtx_comp (.borrowMut ℓ_s .hole),
            BorShrFracMap.plugCtx_comp C_outer]; rfl
        have hpv : C_outer.plug (.borrowMut ℓ_s (.slice et (pre ++ C_inner.plug v_hole' :: post))) =
            (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))).plug v_hole' := by
          rw [SymValCtx.plug_comp]; rfl
        irevert Hna_out' Hfr_out'; rw [hv_llbc_eq, hpf, hpv]; iintro H1 H2; iframe H1 H2
      · iright
        let C_step := C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))
        have hcomp_c : C_outer.comp (.borrowMut ℓ_s (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post)) =
            (C_step.comp C_o).comp (.borrowMut ℓ' .hole) := by
          simp [C_step, SymValCtx.comp_assoc]; rfl
        iexists (C_step.comp C_o), ℓ', τ_sub, el_u, I_sl_u, p_wide_u, v_sl_u
        isplitr; · ipureintro; exact ⟨hcomp_c, htgt_full_mk htgt_in, huns_u, hel_u, hsem_u, hsz_u⟩
        isplitl [Hpl_u]; · iexact Hpl_u
        isplitl [Hfr']; · rw [hat_eq]; iexact Hfr'
        iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice_u' %⟨hctx_all, hlen_ok⟩ Hu_pl Hu_fr
        obtain ⟨hctx_out, hctx_rest⟩ := OvsCtxPreserves_comp_split hctx_all
        rw [hcomp_tail] at hctx_rest
        obtain ⟨hctx_bm, hctx_sl⟩ := OvsCtxPreserves_comp_split hctx_rest
        have hL_s : L' ℓ_s = L ℓ_s := hctx_bm.1 ℓ_s (by simp [loansInCtx, collectInCtx])
        icases Hw_sl $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice_u' %⟨hctx_sl, hlen_ok⟩ Hu_pl Hu_fr with
          ⟨%v_slice', Hpl_sl', Hfr_sl'⟩
        have hpres_bm : L' ℓ_s = L ℓ_s ∧
            (∀ elemTy' es',
              SymVal.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post) = .slice elemTy' es' →
              (∃ elemTy es,
                SymVal.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole :: post) = .slice elemTy es ∧
                es'.length = es.length) ∨
                p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length))) := by
          refine ⟨hL_s, fun _ _ he => ?_⟩; injection he with _ hes; subst hes; exact Or.inl ⟨et, _, rfl, by simp⟩
        icases Hw_bm $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_outer).atInner.plugCtx (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) F_hole')
          %(.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post)) %v_slice' %hpres_bm Hpl_sl' Hfr_sl' with
          ⟨Hown_ref', Hfr_ref'⟩
        icases Hw_out $$ %L' %Γ' %Γ_symB' %S'
          %((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole)
            ((F.atCtx C_outer).atInner.plugCtx (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) F_hole'))
          %(.borrowMut ℓ_s (.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post)))
          %(.borrowRes ℓ_w) %hctx_out Hown_ref' Hfr_ref' with ⟨Hna_out', Hfr_out'⟩
        have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole)
            ((F.atCtx C_outer).atInner.plugCtx (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) F_hole')) =
            F.plugCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post))) F_hole' := by
          have h1 : (F.atCtx C_outer).atInner = (F.atCtx C_outer).atCtx (.borrowMut ℓ_s .hole) :=
            ((BorShrFracMap.atCtx_borrowMut ℓ_s .hole (F.atCtx C_outer)).trans (BorShrFracMap.atCtx_hole _)).symm
          rw [h1, BorShrFracMap.plugCtx_comp (.borrowMut ℓ_s .hole),
            BorShrFracMap.plugCtx_comp C_outer]; rfl
        have hpv : C_outer.plug (.borrowMut ℓ_s (.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post))) =
            (C_outer.comp (.borrowMut ℓ_s (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post))).plug v_hole' := by
          rw [SymValCtx.plug_comp C_outer]; rfl
        irevert Hna_out' Hfr_out'; rw [hv_llbc_eq, hpf, hpv]; iintro H1 H2; iframe H1 H2
    | none =>
      irevert Hown_ref; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hown_ref
      icases (OwnAnonPolySlot_borrowMut_unsized_extract env L Γ Γ_symB S γt
          hstrip_ref hsem_sl hSl_coh.1 hc_ref) $$ [Hown_ref Hfr_ref] with
        ⟨%ℓ_w, %p_wide, %_, %v_slice, %⟨_, hv_ref⟩, _, _, Hpl_sl, Hfr_sl, Hw_bm⟩
      · iframe Hown_ref Hfr_ref
      have hv_llbc_eq : repl_out (.borrowRes ℓ_w) = v_llbc := hv_ref ▸ hrepl_eq
      have hv_ne_bot : v_llbc ≠ .bot :=
        hv_llbc_eq ▸ cb_ownValCtxShape_repl_ne_bot_of_ne_bot hsh_out (.borrowRes ℓ_w) (by intro h; cases h)
      icases (cb_slice_val_elem_focus_acc env hSlCoh huns_only_slice L Γ Γ_symB S γt
          hSl_coh hc_elem hns_in) $$ [Hpl_sl Hfr_sl] with Hres_sl
      · iframe Hpl_sl Hfr_sl
      icases Hres_sl with
        (⟨%t', %p', %τ_sub, %v_sub, %repl_in, %⟨hc', htgt_in⟩, Ht', Hfr', Hw_sl⟩ |
         ⟨%C_o, %ℓ', %τ_sub, %el_u, %I_sl_u, %p_wide_u, %v_sl_u, %⟨rfl, htgt_in, huns_u, hel_u, hsem_u, hsz_u⟩, Hpl_u, Hfr', Hw_sl⟩)
      · ileft
        have hbm_all : (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))).insideBorrowMut = true := by
          simp [SymValCtx.insideBorrowMut_comp, SymValCtx.insideBorrowMut]
        iexists t', some p', τ_sub, v_sub, (fun _ => v_llbc)
        isplitr
        · ipureintro
          exact ⟨hc', htgt_full_mk htgt_in, fun _ => ⟨p', rfl⟩,
            fun _ _ => hv_ne_bot, fun _ _ => hv_ne_bot, rfl, Or.inr ⟨hbm_all, rfl⟩⟩
        isplitl [Ht']; · irevert Ht'; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Ht'; iexact Ht'
        isplitl [Hfr']; · rw [hat_eq]; iexact Hfr'
        iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_all Hu_pl Hu_fr
        obtain ⟨hctx_out, hctx_rest⟩ := OvsCtxPreserves_comp_split hctx_all
        rw [hcomp_tail] at hctx_rest
        obtain ⟨hctx_bm, hctx_sl⟩ := OvsCtxPreserves_comp_split hctx_rest
        have hL_s : L' ℓ_s = L ℓ_s := hctx_bm.1 ℓ_s (by simp [loansInCtx, collectInCtx])
        irevert Hu_pl; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hu_pl
        icases Hw_sl $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_sl Hu_pl Hu_fr with
          ⟨%v_slice', Hpl_sl', Hfr_sl'⟩
        have hpres_bm : L' ℓ_s = L ℓ_s ∧
            (∀ elemTy' es',
              SymVal.slice et (pre ++ C_inner.plug v_hole' :: post) = .slice elemTy' es' →
              (∃ elemTy es,
                SymVal.slice et (pre ++ C_inner.plug v_hole :: post) = .slice elemTy es ∧
                es'.length = es.length) ∨
                p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length))) := by
          refine ⟨hL_s, fun _ _ he => ?_⟩; injection he with _ hes; subst hes; exact Or.inl ⟨et, _, rfl, by simp⟩
        icases Hw_bm $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_outer).atInner.plugCtx (.slice et pre C_inner post) F_hole')
          %(.slice et (pre ++ C_inner.plug v_hole' :: post)) %v_slice' %hpres_bm Hpl_sl' Hfr_sl' with
          ⟨Hown_ref', Hfr_ref'⟩
        icases Hw_out $$ %L' %Γ' %Γ_symB' %S'
          %((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole)
            ((F.atCtx C_outer).atInner.plugCtx (.slice et pre C_inner post) F_hole'))
          %(.borrowMut ℓ_s (.slice et (pre ++ C_inner.plug v_hole' :: post)))
          %(.borrowRes ℓ_w) %hctx_out Hown_ref' Hfr_ref' with ⟨Hna_out', Hfr_out'⟩
        have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole)
            ((F.atCtx C_outer).atInner.plugCtx (.slice et pre C_inner post) F_hole')) =
            F.plugCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))) F_hole' := by
          have h1 : (F.atCtx C_outer).atInner = (F.atCtx C_outer).atCtx (.borrowMut ℓ_s .hole) :=
            ((BorShrFracMap.atCtx_borrowMut ℓ_s .hole (F.atCtx C_outer)).trans (BorShrFracMap.atCtx_hole _)).symm
          rw [h1, BorShrFracMap.plugCtx_comp (.borrowMut ℓ_s .hole),
            BorShrFracMap.plugCtx_comp C_outer]; rfl
        have hpv : C_outer.plug (.borrowMut ℓ_s (.slice et (pre ++ C_inner.plug v_hole' :: post))) =
            (C_outer.comp (.borrowMut ℓ_s (.slice et pre C_inner post))).plug v_hole' := by
          rw [SymValCtx.plug_comp]; rfl
        irevert Hna_out' Hfr_out'; rw [hv_llbc_eq, hpf, hpv]; iintro H1 H2; iframe H1 H2
      · iright
        let C_step := C_outer.comp (.borrowMut ℓ_s (.slice et pre .hole post))
        have hcomp_c : C_outer.comp (.borrowMut ℓ_s (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post)) =
            (C_step.comp C_o).comp (.borrowMut ℓ' .hole) := by
          simp [C_step, SymValCtx.comp_assoc]; rfl
        iexists (C_step.comp C_o), ℓ', τ_sub, el_u, I_sl_u, p_wide_u, v_sl_u
        isplitr; · ipureintro; exact ⟨hcomp_c, htgt_full_mk htgt_in, huns_u, hel_u, hsem_u, hsz_u⟩
        isplitl [Hpl_u]; · iexact Hpl_u
        isplitl [Hfr']; · rw [hat_eq]; iexact Hfr'
        iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice_u' %⟨hctx_all, hlen_ok⟩ Hu_pl Hu_fr
        obtain ⟨hctx_out, hctx_rest⟩ := OvsCtxPreserves_comp_split hctx_all
        rw [hcomp_tail] at hctx_rest
        obtain ⟨hctx_bm, hctx_sl⟩ := OvsCtxPreserves_comp_split hctx_rest
        have hL_s : L' ℓ_s = L ℓ_s := hctx_bm.1 ℓ_s (by simp [loansInCtx, collectInCtx])
        icases Hw_sl $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice_u' %⟨hctx_sl, hlen_ok⟩ Hu_pl Hu_fr with
          ⟨%v_slice', Hpl_sl', Hfr_sl'⟩
        have hpres_bm : L' ℓ_s = L ℓ_s ∧
            (∀ elemTy' es',
              SymVal.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post) = .slice elemTy' es' →
              (∃ elemTy es,
                SymVal.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole :: post) = .slice elemTy es ∧
                es'.length = es.length) ∨
                p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length))) := by
          refine ⟨hL_s, fun _ _ he => ?_⟩; injection he with _ hes; subst hes; exact Or.inl ⟨et, _, rfl, by simp⟩
        icases Hw_bm $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_outer).atInner.plugCtx (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) F_hole')
          %(.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post)) %v_slice' %hpres_bm Hpl_sl' Hfr_sl' with
          ⟨Hown_ref', Hfr_ref'⟩
        icases Hw_out $$ %L' %Γ' %Γ_symB' %S'
          %((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole)
            ((F.atCtx C_outer).atInner.plugCtx (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) F_hole'))
          %(.borrowMut ℓ_s (.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post)))
          %(.borrowRes ℓ_w) %hctx_out Hown_ref' Hfr_ref' with ⟨Hna_out', Hfr_out'⟩
        have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole)
            ((F.atCtx C_outer).atInner.plugCtx (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) F_hole')) =
            F.plugCtx (C_outer.comp (.borrowMut ℓ_s (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post))) F_hole' := by
          have h1 : (F.atCtx C_outer).atInner = (F.atCtx C_outer).atCtx (.borrowMut ℓ_s .hole) :=
            ((BorShrFracMap.atCtx_borrowMut ℓ_s .hole (F.atCtx C_outer)).trans (BorShrFracMap.atCtx_hole _)).symm
          rw [h1, BorShrFracMap.plugCtx_comp (.borrowMut ℓ_s .hole),
            BorShrFracMap.plugCtx_comp C_outer]; rfl
        have hpv : C_outer.plug (.borrowMut ℓ_s (.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post))) =
            (C_outer.comp (.borrowMut ℓ_s (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post))).plug v_hole' := by
          rw [SymValCtx.plug_comp C_outer]; rfl
        irevert Hna_out' Hfr_out'; rw [hv_llbc_eq, hpf, hpv]; iintro H1 H2; iframe H1 H2
  · iright
    have hns_split : C_outer.insideLoanShr = false ∧ (SymValCtx.borrowMut ℓ_s .hole).insideLoanShr = false := by
      simpa [SymValCtx.insideLoanShr_comp, Bool.or_eq_false_iff] using hns
    have hns_out : C_outer.insideLoanShr = false := hns_split.1
    have hplug_out : (C_outer.comp (.borrowMut ℓ_s .hole)).plug v_hole = C_outer.plug (.borrowMut ℓ_s v_hole) := by
      rw [SymValCtx.plug_comp]; rfl
    irevert Hfr; rw [hplug_out]; iintro Hfr
    icases (OwnValNoAddr_hole_acc env L Γ Γ_symB S γt hns_out hsz_out hcomp rfl) $$ [Hna Hfr] with
      ⟨%t_ref, %p_ref?, %τ_r, %v_ref, %repl_out, %⟨hc_ref, hsh_out⟩, _, Hown_ref, Hfr_ref, Hw_out⟩
    · iframe Hna Hfr
    have hrepl_eq : repl_out v_ref = v_llbc := cb_ownValCtxShape_repl_apply hsh_out
    have hstrip_ref : ovsStripPatternsCore τ_r = .ref ρ inT .Mut :=
      (OwnValCtxShape_target_strip_eq hsh_out htgt).trans href
    obtain ⟨elemTy, hel_in⟩ := huns_only_slice inT huns_f
    icases (cb_ownValLoanFrac_borrowMut_unsized_resolveSem huns_f τ_r hstrip_ref) $$ Hfr_ref with
      ⟨%⟨I_slice, hsem_sl⟩, Hfr_ref⟩
    have huns_sl : I_slice.resolvedTy.pointee.layout.isSized = false := by
      have heq_sl : env.resolveSem? (.slice elemTy) = some I_slice := by
        rw [← hel_in, hSlCoh.stripPatSem huns_f]; exact hsem_sl
      exact (hSlCoh.sliceCoh heq_sl).1
    have htgt_full : cbCtxTargetTy? env.krate (C_outer.comp (.borrowMut ℓ_s .hole)) τ = some inT := by
      rw [cb_ctxTargetTy?_comp, cb_ctxTargetTy?_of_symCtxTargetTy? env.krate htgt]
      simp [cbCtxTargetTy?, SymCtxStepTy?, href]
    have hat_eq : F.atCtx (C_outer.comp (.borrowMut ℓ_s .hole)) = (F.atCtx C_outer).atInner := by
      rw [← BorShrFracMap.atCtx_comp, BorShrFracMap.atCtx_borrowMut, BorShrFracMap.atCtx_hole]
    cases p_ref? with
    | some p_ref =>
      irevert Hown_ref; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hown_ref
      icases (OwnPlacedBorrowMutUnsized_deref_acc env L Γ Γ_symB S γt
          hstrip_ref hsem_sl huns_sl hc_ref) $$ [Hown_ref Hfr_ref] with
        ⟨%ℓ_w, %p_wide, %_, %v_slice, %⟨_, hv_ref⟩, _, Hpl_sl, Hfr_sl, Hw_bm⟩
      · iframe Hown_ref Hfr_ref
      have hv_llbc_eq : repl_out (.borrowRes ℓ_w) = v_llbc := hv_ref ▸ hrepl_eq
      iexists C_outer, ℓ_s, inT, elemTy, I_slice, p_wide, v_slice
      isplitr; · ipureintro; exact ⟨rfl, htgt_full, huns_f, hel_in, hsem_sl, huns_sl⟩
      isplitl [Hpl_sl]; · iexact Hpl_sl
      isplitl [Hfr_sl]; · rw [hat_eq]; iexact Hfr_sl
      iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %⟨hctx_all, hlen_ok⟩ Hu_pl Hu_fr
      obtain ⟨hctx_out, hctx_bm⟩ := OvsCtxPreserves_comp_split hctx_all
      have hL_s : L' ℓ_s = L ℓ_s := hctx_bm.1 ℓ_s (by simp [loansInCtx, collectInCtx])
      have hpres_bm : L' ℓ_s = L ℓ_s ∧
          (∀ elemTy' es', v_hole' = .slice elemTy' es' →
            (∃ elemTy₀ es₀, v_hole = .slice elemTy₀ es₀ ∧ es'.length = es₀.length) ∨
            p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length))) := ⟨hL_s, hlen_ok⟩
      icases Hw_bm $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %hpres_bm Hu_pl Hu_fr with
        ⟨Hown_ref', Hfr_ref'⟩
      icases Hw_out $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole) F_hole')
        %(.borrowMut ℓ_s v_hole') %(.borrowRes ℓ_w) %hctx_out Hown_ref' Hfr_ref' with ⟨Hna_out', Hfr_root'⟩
      have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole) F_hole') =
          F.plugCtx (C_outer.comp (.borrowMut ℓ_s .hole)) F_hole' := by
        rw [← BorShrFracMap.plugCtx_comp]
      have hpv : C_outer.plug (.borrowMut ℓ_s v_hole') = (C_outer.comp (.borrowMut ℓ_s .hole)).plug v_hole' := by
        rw [SymValCtx.plug_comp]; rfl
      irevert Hna_out' Hfr_root'; rw [hv_llbc_eq, hpf, hpv]; iintro H1 H2; iframe H1 H2
    | none =>
      irevert Hown_ref; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hown_ref
      icases (OwnAnonPolySlot_borrowMut_unsized_extract env L Γ Γ_symB S γt
          hstrip_ref hsem_sl huns_sl hc_ref) $$ [Hown_ref Hfr_ref] with
        ⟨%ℓ_w, %p_wide, %_, %v_slice, %⟨_, hv_ref⟩, _, _, Hpl_sl, Hfr_sl, Hw_bm⟩
      · iframe Hown_ref Hfr_ref
      have hv_llbc_eq : repl_out (.borrowRes ℓ_w) = v_llbc := hv_ref ▸ hrepl_eq
      iexists C_outer, ℓ_s, inT, elemTy, I_slice, p_wide, v_slice
      isplitr; · ipureintro; exact ⟨rfl, htgt_full, huns_f, hel_in, hsem_sl, huns_sl⟩
      isplitl [Hpl_sl]; · iexact Hpl_sl
      isplitl [Hfr_sl]; · rw [hat_eq]; iexact Hfr_sl
      iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %⟨hctx_all, hlen_ok⟩ Hu_pl Hu_fr
      obtain ⟨hctx_out, hctx_bm⟩ := OvsCtxPreserves_comp_split hctx_all
      have hL_s : L' ℓ_s = L ℓ_s := hctx_bm.1 ℓ_s (by simp [loansInCtx, collectInCtx])
      have hpres_bm : L' ℓ_s = L ℓ_s ∧
          (∀ elemTy' es', v_hole' = .slice elemTy' es' →
            (∃ elemTy₀ es₀, v_hole = .slice elemTy₀ es₀ ∧ es'.length = es₀.length) ∨
            p_wide.ptr.metadata = some (.ElementCount (Int.ofNat es'.length))) := ⟨hL_s, hlen_ok⟩
      icases Hw_bm $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %hpres_bm Hu_pl Hu_fr with
        ⟨Hown_ref', Hfr_ref'⟩
      icases Hw_out $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole) F_hole')
        %(.borrowMut ℓ_s v_hole') %(.borrowRes ℓ_w) %hctx_out Hown_ref' Hfr_ref' with ⟨Hna_out', Hfr_root'⟩
      have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.borrowMut ℓ_s .hole) F_hole') =
          F.plugCtx (C_outer.comp (.borrowMut ℓ_s .hole)) F_hole' := by
        rw [← BorShrFracMap.plugCtx_comp]
      have hpv : C_outer.plug (.borrowMut ℓ_s v_hole') = (C_outer.comp (.borrowMut ℓ_s .hole)).plug v_hole' := by
        rw [SymValCtx.plug_comp]; rfl
      irevert Hna_out' Hfr_root'; rw [hv_llbc_eq, hpf, hpv]; iintro H1 H2; iframe H1 H2
  · have hns_split : C_outer.insideLoanShr = false ∧ (SymValCtx.slice et pre C_in post).insideLoanShr = false := by
      simpa [SymValCtx.insideLoanShr_comp, Bool.or_eq_false_iff] using hns
    have hns_out : C_outer.insideLoanShr = false := hns_split.1
    have hns_sl : (SymValCtx.slice et pre C_in post).insideLoanShr = false := hns_split.2
    have hns_in : C_in.insideLoanShr = false := by
      simpa [SymValCtx.insideLoanShr] using hns_sl
    have hplug_out : (C_outer.comp (.slice et pre C_in post)).plug v_hole =
        C_outer.plug (.slice et (pre ++ C_in.plug v_hole :: post)) := by
      rw [SymValCtx.plug_comp]; rfl
    irevert Hfr; rw [hplug_out]; iintro Hfr
    icases (OwnValNoAddr_hole_acc env L Γ Γ_symB S γt hns_out hsz_out hcomp rfl) $$ [Hna Hfr] with
      ⟨%t_sl, %p_sl?, %τ_sl', %v_sl, %repl_out, %⟨hc_sl, hsh_out⟩, #Htr_out, Hown_sl, Hfr_sl, Hw_out⟩
    · iframe Hna Hfr
    have hrepl_eq : repl_out v_sl = v_llbc := cb_ownValCtxShape_repl_apply hsh_out
    have hstrip_sl : ovsStripPatternsCore τ_sl' = ovsStripPatternsCore τ_sl :=
      OwnValCtxShape_target_strip_eq hsh_out htgt
    rcases hsl_or_arr with ⟨elemTy, hsl⟩ | ⟨elemTy, len, harr⟩
    · iexfalso
      icases (cb_ownValLoanFrac_slice_is_slice (hstrip_sl.trans hsl)) $$ Hfr_sl with %⟨vs, rfl⟩
      cases p_sl? with
      | some p_sl =>
        irevert Hown_sl; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hown_sl
        iapply (cb_symTyAppCompat_slice_ownPlace_false γt p_sl (v := .slice vs)
          (by intro h; cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) (hstrip_sl.trans hsl) hc_sl)
        iexact Hown_sl
      | none =>
        irevert Hown_sl; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hown_sl
        iapply (cb_symTyAppCompat_slice_ownNoAddr_false γt (v := .slice vs)
          (by intro h; cases h) (fun _ h => by cases h) (fun _ _ h => by cases h) (hstrip_sl.trans hsl) hc_sl)
        iexact Hown_sl
    · have hstrip_arr : ovsStripPatternsCore τ_sl' = .array elemTy len := hstrip_sl.trans harr
      icases (cb_ownValLoanFrac_array_slice_swap et (pre ++ C_in.plug v_hole :: post) v_sl hstrip_arr).mp $$ Hfr_sl with
        Hfr_arr
      have hsz_arr : SymCtxTraversesSized env (.array et pre .hole post) τ_sl' :=
        cb_symCtxTraversesSized_array_hole env et pre post hstrip_arr
      have hns_arr : (SymValCtx.array et pre .hole post).insideLoanShr = false := by
        simp [SymValCtx.insideLoanShr]
      let C_step := C_outer.comp (.slice et pre .hole post)
      have hat_eq : F.atCtx (C_outer.comp (.slice et pre C_in post)) = (F.atCtx C_step).atCtx C_in := by
        have hc : C_outer.comp (.slice et pre C_in post) = C_step.comp C_in := by
          simp [C_step, SymValCtx.comp_assoc]; rfl
        rw [hc, BorShrFracMap.atCtx_comp]
      have hteq_sl : cbCtxTargetTy? env.krate (.slice et pre .hole post) τ_sl =
          cbCtxTargetTy? env.krate (.slice et pre .hole post) τ_sl' := by
        unfold cbCtxTargetTy?; rw [hstrip_sl]
      have hc_eq : C_outer.comp (.slice et pre C_in post) = C_step.comp C_in := by
        simp [C_step, SymValCtx.comp_assoc]; rfl
      cases p_sl? with
      | some p_sl =>
        irevert Hown_sl; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hown_sl
        icases (OwnLocalHole_focus_acc env L Γ Γ_symB S γt (C := .array et pre .hole post)
            (v_sym := .array et (pre ++ C_in.plug v_hole :: post))
            (v_hole := C_in.plug v_hole) hns_arr hsz_arr hc_sl rfl) $$ [Hown_sl Hfr_arr] with
          ⟨%t_elem, %p_elem, %τ_elem, %v_elem, %repl_arr, %⟨hc_elem, hsh_arr⟩, _, Hown_el, Hfr_el, Hw_arr⟩
        · iframe Hown_sl Hfr_arr
        have hrepl_arr_eq : repl_arr v_elem = v_sl := cb_ownValCtxShape_repl_apply hsh_arr
        have htgt_arr_step : cbCtxTargetTy? env.krate (.slice et pre .hole post) τ_sl' = some τ_elem := by
          have ht_a := cb_ctxTargetTy?_of_ownValCtxShape hsh_arr hns_arr
          cases hτ_st : ovsStripPatternsCore τ_sl' <;> rw [hτ_st] at hstrip_arr <;> cases hstrip_arr
          have h1 : ∀ τ₀, ovsStripPatternsCore τ₀ = .array elemTy len →
              cbCtxTargetTy? env.krate (.slice et pre .hole post) τ₀ =
                cbCtxTargetTy? env.krate (.array et pre .hole post) τ₀ := fun τ₀ hs0 => by
            unfold cbCtxTargetTy?; rw [hs0]; unfold cbCtxTargetTy? SymCtxStepTy?; rw [hs0]; rfl
          rw [h1 τ_sl' (hτ_st ▸ rfl)]; exact ht_a
        have htgt_step : cbCtxTargetTy? env.krate C_step τ = some τ_elem := by
          dsimp only [C_step]
          rw [cb_ctxTargetTy?_comp, cb_ctxTargetTy?_of_symCtxTargetTy? env.krate htgt]
          dsimp only [Option.bind]; rw [hteq_sl, htgt_arr_step]
        icases (borrows_placed_hole_focus_acc env hSlCoh huns_only_slice L Γ Γ_symB S γt hns_in hc_elem rfl) $$
          [Hown_el Hfr_el] with Hres_in
        · iframe Hown_el Hfr_el
        icases Hres_in with
          (⟨%t', %p', %τ_sub, %v_sub, %repl_in, %⟨hc', htgt_in, hnb_in, _, hap_in, hsh_in⟩, Ht', Hfr', Hw_in⟩ |
           ⟨%C_o, %ℓ', %τ_sub, %el', %I_sl, %p_wide, %v_slice, %⟨rfl, htgt_in, huns', hel', hsem', hsz'⟩, Hpl_sl, Hfr', Hw_in⟩)
        · ileft
          have htgt_full : cbCtxTargetTy? env.krate (C_outer.comp (.slice et pre C_in post)) τ = some τ_sub := by
            rw [hc_eq, cb_ctxTargetTy?_comp, htgt_step]; exact htgt_in
          have hnb1 : ∀ u, u ≠ .bot → repl_out (repl_arr (repl_in u)) ≠ .bot := fun u hu =>
            cb_ownValCtxShape_repl_ne_bot_of_ne_bot hsh_out _
              (cb_ownValCtxShape_repl_ne_bot_of_ne_hole hsh_arr (by simp) _)
          have hnb2 : C_outer.comp (.slice et pre C_in post) ≠ .hole → ∀ u, repl_out (repl_arr (repl_in u)) ≠ .bot :=
            fun _ u => cb_ownValCtxShape_repl_ne_bot_of_ne_bot hsh_out _
              (cb_ownValCtxShape_repl_ne_bot_of_ne_hole hsh_arr (by simp) _)
          have hap : repl_out (repl_arr (repl_in v_sub)) = v_llbc := by
            rw [hap_in, hrepl_arr_eq, hrepl_eq]
          have hsh_comb : CbReplShape (krate := env.krate) (C_outer.comp (.slice et pre C_in post)) τ v_llbc τ_sub v_sub
                (fun u => repl_out (repl_arr (repl_in u))) ∨
              ((C_outer.comp (.slice et pre C_in post)).insideBorrowMut = true ∧
                (fun u => repl_out (repl_arr (repl_in u))) = fun _ => v_llbc) := by
            rcases hsh_in with hsh_c | ⟨hbm_in, rfl⟩
            · refine Or.inl ?_
              have h1 := cbReplShape_comp (cbReplShape_array_to_sliceArray (CbReplShape.of_ownValCtxShape hsh_arr hns_arr)) hsh_c
              have h2 := cbReplShape_comp (CbReplShape.of_ownValCtxShape hsh_out hns_out) h1
              have h2_eq : C_outer.comp ((SymValCtx.slice et pre .hole post).comp C_in) =
                  C_outer.comp (.slice et pre C_in post) := rfl
              rw [h2_eq] at h2; exact h2
            · refine Or.inr ⟨?_, funext fun _ => by rw [hrepl_arr_eq, hrepl_eq]⟩
              simp [SymValCtx.insideBorrowMut_comp, SymValCtx.insideBorrowMut, hbm_in]
          iexists t', some p', τ_sub, v_sub, (fun u => repl_out (repl_arr (repl_in u)))
          isplitr; · ipureintro; exact ⟨hc', htgt_full, fun _ => ⟨p', rfl⟩, hnb1, hnb2, hap, hsh_comb⟩
          isplitl [Ht']; · irevert Ht'; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Ht'; iexact Ht'
          have hat_arr_eq : (F.atCtx C_outer).atCtx (.array et pre .hole post) = F.atCtx C_step := by
            dsimp only [C_step]; rw [← BorShrFracMap.atCtx_comp]; rfl
          isplitl [Hfr']; · rw [hat_eq, ← hat_arr_eq]; iexact Hfr'
          iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_all Hu_pl Hu_fr
          rw [hc_eq] at hctx_all
          obtain ⟨hctx_step, hctx_in⟩ := OvsCtxPreserves_comp_split hctx_all
          have hcomp_step : C_step = C_outer.comp (.slice et pre .hole post) := rfl
          rw [hcomp_step] at hctx_step
          obtain ⟨hctx_out, hctx_sl⟩ := OvsCtxPreserves_comp_split hctx_step
          have hctx_arr : OvsCtxPreserves (.array et pre .hole post) L L' Γ Γ' Γ_symB Γ_symB' S S' := hctx_sl
          irevert Hu_pl; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hu_pl
          icases Hw_in $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_in Hu_pl Hu_fr with ⟨Hown_el', Hfr_el'⟩
          irevert Hfr_el'; rw [hat_arr_eq]; iintro Hfr_el'
          icases Hw_arr $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_step).plugCtx C_in F_hole') %(C_in.plug v_hole')
            %(repl_in v_sub') %hctx_arr Hown_el' Hfr_el' with ⟨Hown_sl', Hfr_arr'⟩
          have hfr_conv := (cb_ownValLoanFrac_array_slice_swap (env := env) (L := L') (Γ := Γ') (Γ_symB := Γ_symB') (S := S') (γt := γt)
              (F := (F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx C_in F_hole'))
              et (pre ++ C_in.plug v_hole' :: post) (repl_arr (repl_in v_sub')) hstrip_arr).2
          have h1 : (F.atCtx C_outer).plugCtx (.array et pre .hole post) ((F.atCtx C_step).plugCtx C_in F_hole') =
              (F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx C_in F_hole') := rfl
          have hp_a : (SymValCtx.array et pre .hole post).plug (C_in.plug v_hole') =
              .array et (pre ++ C_in.plug v_hole' :: post) := rfl
          irevert Hfr_arr'; rw [h1, hp_a]; iintro Hfr_arr'
          ihave hfr_sl' := hfr_conv $$ Hfr_arr'
          icases Hw_out $$ %L' %Γ' %Γ_symB' %S'
            %((F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx C_in F_hole'))
            %(.slice et (pre ++ C_in.plug v_hole' :: post)) %(repl_arr (repl_in v_sub'))
            %hctx_out Hown_sl' hfr_sl' with ⟨Hna_out', Hfr_root'⟩
          have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.slice et pre .hole post)
              ((F.atCtx C_step).plugCtx C_in F_hole')) =
              F.plugCtx (C_outer.comp (.slice et pre C_in post)) F_hole' := by
            rw [hc_eq, hcomp_step, ← BorShrFracMap.plugCtx_comp, ← BorShrFracMap.plugCtx_comp]
          have hpv : C_outer.plug (.slice et (pre ++ C_in.plug v_hole' :: post)) =
              (C_outer.comp (.slice et pre C_in post)).plug v_hole' := by
            rw [SymValCtx.plug_comp]; rfl
          irevert Hna_out' Hfr_root'; rw [hpf, hpv]; iintro H1 H2; iframe H1 H2
        · iright
          have hcomp_c : C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) =
              (C_step.comp C_o).comp (.borrowMut ℓ' .hole) := by
            simp [C_step, SymValCtx.comp_assoc]; rfl
          have htgt_full : cbCtxTargetTy? env.krate ((C_step.comp C_o).comp (.borrowMut ℓ' .hole)) τ = some τ_sub := by
            rw [← hcomp_c]
            have hc : C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) =
                C_step.comp (C_o.comp (.borrowMut ℓ' .hole)) := by
              simp [C_step, SymValCtx.comp_assoc]; rfl
            rw [hc, cb_ctxTargetTy?_comp, htgt_step]; exact htgt_in
          iexists (C_step.comp C_o), ℓ', τ_sub, el', I_sl, p_wide, v_slice
          isplitr; · ipureintro; exact ⟨hcomp_c, hcomp_c ▸ htgt_full, huns', hel', hsem', hsz'⟩
          isplitl [Hpl_sl]; · iexact Hpl_sl
          have hat_arr_eq : (F.atCtx C_outer).atCtx (.array et pre .hole post) = F.atCtx C_step := by
            dsimp only [C_step]; rw [← BorShrFracMap.atCtx_comp]; rfl
          isplitl [Hfr']; · rw [hat_eq, ← hat_arr_eq]; iexact Hfr'
          iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %⟨hctx_all, hlen_ok⟩ Hu_pl Hu_fr
          have hc_eq' : C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) =
              C_step.comp (C_o.comp (.borrowMut ℓ' .hole)) := by
            simp [C_step, SymValCtx.comp_assoc]; rfl
          rw [hc_eq'] at hctx_all
          obtain ⟨hctx_step, hctx_in⟩ := OvsCtxPreserves_comp_split hctx_all
          have hcomp_step : C_step = C_outer.comp (.slice et pre .hole post) := rfl
          rw [hcomp_step] at hctx_step
          obtain ⟨hctx_out, hctx_sl⟩ := OvsCtxPreserves_comp_split hctx_step
          have hctx_arr : OvsCtxPreserves (.array et pre .hole post) L L' Γ Γ' Γ_symB Γ_symB' S S' := hctx_sl
          icases Hw_in $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %⟨hctx_in, hlen_ok⟩ Hu_pl Hu_fr with
            ⟨Hown_el', Hfr_el'⟩
          irevert Hfr_el'; rw [hat_arr_eq]; iintro Hfr_el'
          icases Hw_arr $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole')
            %((C_o.comp (.borrowMut ℓ' .hole)).plug v_hole') %v_elem %hctx_arr Hown_el' Hfr_el' with ⟨Hown_sl', Hfr_arr'⟩
          have hfr_conv := (cb_ownValLoanFrac_array_slice_swap (env := env) (L := L') (Γ := Γ') (Γ_symB := Γ_symB') (S := S') (γt := γt)
              (F := (F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole'))
              et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post) (repl_arr v_elem) hstrip_arr).2
          have h1 : (F.atCtx C_outer).plugCtx (.array et pre .hole post) ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole') =
              (F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole') := rfl
          have hp_a : (SymValCtx.array et pre .hole post).plug ((C_o.comp (.borrowMut ℓ' .hole)).plug v_hole') =
              .array et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post) := rfl
          irevert Hfr_arr'; rw [h1, hp_a]; iintro Hfr_arr'
          ihave hfr_sl' := hfr_conv $$ Hfr_arr'
          icases Hw_out $$ %L' %Γ' %Γ_symB' %S'
            %((F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole'))
            %(.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post)) %(repl_arr v_elem)
            %hctx_out Hown_sl' hfr_sl' with ⟨Hna_out', Hfr_root'⟩
          have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.slice et pre .hole post)
              ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole')) =
              F.plugCtx (C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post)) F_hole' := by
            rw [BorShrFracMap.plugCtx_comp C_outer (.slice et pre .hole post) F]
            change F.plugCtx C_step ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole') = _
            rw [BorShrFracMap.plugCtx_comp C_step (C_o.comp (.borrowMut ℓ' .hole)) F, ← hc_eq']
          have hpv : C_outer.plug (.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post)) =
              (C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post)).plug v_hole' := by
            rw [SymValCtx.plug_comp C_outer]; rfl
          irevert Hna_out' Hfr_root'; rw [hrepl_arr_eq, hrepl_eq, hpf, hpv]; iintro H1 H2; iframe H1 H2
      | none =>
        by_cases hhop_out : cbHasAddrHop C_outer = true
        · iexfalso
          icases (cb_symCtxOptPlaceTrace_hasAddrHop_some env L C_outer τ t_root v_llbc t_sl none v_sl hhop_out) $$
            Htr_out with %⟨p', hp'⟩
          cases hp'
        irevert Hown_sl; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hown_sl
        icases (OwnValNoAddr_hole_acc env L Γ Γ_symB S γt (C := .array et pre .hole post)
            (v_sym := .array et (pre ++ C_in.plug v_hole :: post))
            (v_hole := C_in.plug v_hole) hns_arr hsz_arr hc_sl rfl) $$ [Hown_sl Hfr_arr] with
          ⟨%t_elem, %p_elem?, %τ_elem, %v_elem, %repl_arr, %⟨hc_elem, hsh_arr⟩, #Htr_arr, Hown_el, Hfr_el, Hw_arr⟩
        · iframe Hown_sl Hfr_arr
        have hrepl_arr_eq : repl_arr v_elem = v_sl := cb_ownValCtxShape_repl_apply hsh_arr
        icases (by
          unfold SymCtxOptPlaceTrace; iintro ⟨%_, %_, %_, %_, %_, #Htr_hole⟩
          irevert Htr_hole; unfold SymCtxOptPlaceTrace; iintro %⟨_, hpe_none, _⟩
          ipureintro; exact hpe_none :
          SymCtxOptPlaceTrace env L (.array et pre .hole post) τ_sl' t_sl v_sl t_elem p_elem? v_elem ⊢@{IProp GF}
            ⌜p_elem? = none⌝) $$ Htr_arr with %hp_el_none
        subst hp_el_none; irevert Hown_el; dsimp only [OwnValAtPlaceOrNoAddr]; iintro Hown_el
        have htgt_arr_step : cbCtxTargetTy? env.krate (.slice et pre .hole post) τ_sl' = some τ_elem := by
          have ht_a := cb_ctxTargetTy?_of_ownValCtxShape hsh_arr hns_arr
          cases hτ_st : ovsStripPatternsCore τ_sl' <;> rw [hτ_st] at hstrip_arr <;> cases hstrip_arr
          have h1 : ∀ τ₀, ovsStripPatternsCore τ₀ = .array elemTy len →
              cbCtxTargetTy? env.krate (.slice et pre .hole post) τ₀ =
                cbCtxTargetTy? env.krate (.array et pre .hole post) τ₀ := fun τ₀ hs0 => by
            unfold cbCtxTargetTy?; rw [hs0]; unfold cbCtxTargetTy? SymCtxStepTy?; rw [hs0]; rfl
          rw [h1 τ_sl' (hτ_st ▸ rfl)]; exact ht_a
        have htgt_step : cbCtxTargetTy? env.krate C_step τ = some τ_elem := by
          dsimp only [C_step]
          rw [cb_ctxTargetTy?_comp, cb_ctxTargetTy?_of_symCtxTargetTy? env.krate htgt]
          dsimp only [Option.bind]; rw [hteq_sl, htgt_arr_step]
        have _hlt : sizeOf C_in < sizeOf (C_outer.comp (.slice et pre C_in post)) :=
          cb_sizeOf_comp_inner_slice_lt C_outer et pre C_in post
        icases (borrows_anon_modeB_focus_acc env hSlCoh huns_only_slice L Γ Γ_symB S γt hns_in hc_elem rfl) $$
          [Hown_el Hfr_el] with Hres_in
        · iframe Hown_el Hfr_el
        icases Hres_in with
          (⟨%t', %p'?, %τ_sub, %v_sub, %repl_in, %⟨hc', htgt_in, hhop_in, hnb_in, _, hap_in, hsh_in⟩, Ht', Hfr', Hw_in⟩ |
           ⟨%C_o, %ℓ', %τ_sub, %el', %I_sl, %p_wide, %v_slice, %⟨rfl, htgt_in, huns', hel', hsem', hsz'⟩, Hpl_sl, Hfr', Hw_in⟩)
        · ileft
          have htgt_full : cbCtxTargetTy? env.krate (C_outer.comp (.slice et pre C_in post)) τ = some τ_sub := by
            rw [hc_eq, cb_ctxTargetTy?_comp, htgt_step]; exact htgt_in
          have hhop_comb : cbHasAddrHop (C_outer.comp (.slice et pre C_in post)) = true → ∃ p', p'? = some p' := by
            intro hhop
            rw [cb_hasAddrHop_comp_slice] at hhop
            rcases Bool.or_eq_true _ _ |>.mp hhop with hhop_out' | hhop_in'
            · exact absurd hhop_out' hhop_out
            · exact hhop_in hhop_in'
          have hnb1 : ∀ u, u ≠ .bot → repl_out (repl_arr (repl_in u)) ≠ .bot := fun u hu =>
            cb_ownValCtxShape_repl_ne_bot_of_ne_bot hsh_out _
              (cb_ownValCtxShape_repl_ne_bot_of_ne_hole hsh_arr (by simp) _)
          have hnb2 : C_outer.comp (.slice et pre C_in post) ≠ .hole → ∀ u, repl_out (repl_arr (repl_in u)) ≠ .bot :=
            fun _ u => cb_ownValCtxShape_repl_ne_bot_of_ne_bot hsh_out _
              (cb_ownValCtxShape_repl_ne_bot_of_ne_hole hsh_arr (by simp) _)
          have hap : repl_out (repl_arr (repl_in v_sub)) = v_llbc := by
            rw [hap_in, hrepl_arr_eq, hrepl_eq]
          have hsh_comb : CbReplShape (krate := env.krate) (C_outer.comp (.slice et pre C_in post)) τ v_llbc τ_sub v_sub
                (fun u => repl_out (repl_arr (repl_in u))) ∨
              ((C_outer.comp (.slice et pre C_in post)).insideBorrowMut = true ∧
                (fun u => repl_out (repl_arr (repl_in u))) = fun _ => v_llbc) := by
            rcases hsh_in with hsh_c | ⟨hbm_in, rfl⟩
            · refine Or.inl ?_
              have h1 := cbReplShape_comp (cbReplShape_array_to_sliceArray (CbReplShape.of_ownValCtxShape hsh_arr hns_arr)) hsh_c
              have h2 := cbReplShape_comp (CbReplShape.of_ownValCtxShape hsh_out hns_out) h1
              have h2_eq : C_outer.comp ((SymValCtx.slice et pre .hole post).comp C_in) =
                  C_outer.comp (.slice et pre C_in post) := rfl
              rw [h2_eq] at h2; exact h2
            · refine Or.inr ⟨?_, funext fun _ => by rw [hrepl_arr_eq, hrepl_eq]⟩
              simp [SymValCtx.insideBorrowMut_comp, SymValCtx.insideBorrowMut, hbm_in]
          iexists t', p'?, τ_sub, v_sub, (fun u => repl_out (repl_arr (repl_in u)))
          isplitr; · ipureintro; exact ⟨hc', htgt_full, hhop_comb, hnb1, hnb2, hap, hsh_comb⟩
          isplitl [Ht']; · iexact Ht'
          have hat_arr_eq : (F.atCtx C_outer).atCtx (.array et pre .hole post) = F.atCtx C_step := by
            dsimp only [C_step]; rw [← BorShrFracMap.atCtx_comp]; rfl
          isplitl [Hfr']; · rw [hat_eq, ← hat_arr_eq]; iexact Hfr'
          iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_all Hu_pl Hu_fr
          rw [hc_eq] at hctx_all
          obtain ⟨hctx_step, hctx_in⟩ := OvsCtxPreserves_comp_split hctx_all
          have hcomp_step : C_step = C_outer.comp (.slice et pre .hole post) := rfl
          rw [hcomp_step] at hctx_step
          obtain ⟨hctx_out, hctx_sl⟩ := OvsCtxPreserves_comp_split hctx_step
          have hctx_arr : OvsCtxPreserves (.array et pre .hole post) L L' Γ Γ' Γ_symB Γ_symB' S S' := hctx_sl
          icases Hw_in $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_sub' %hctx_in Hu_pl Hu_fr with ⟨Hown_el', Hfr_el'⟩
          irevert Hfr_el'; rw [hat_arr_eq]; iintro Hfr_el'
          icases Hw_arr $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_step).plugCtx C_in F_hole') %(C_in.plug v_hole')
            %(repl_in v_sub') %hctx_arr Hown_el' Hfr_el' with ⟨Hown_sl', Hfr_arr'⟩
          have hfr_conv := (cb_ownValLoanFrac_array_slice_swap (env := env) (L := L') (Γ := Γ') (Γ_symB := Γ_symB') (S := S') (γt := γt)
              (F := (F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx C_in F_hole'))
              et (pre ++ C_in.plug v_hole' :: post) (repl_arr (repl_in v_sub')) hstrip_arr).2
          have h1 : (F.atCtx C_outer).plugCtx (.array et pre .hole post) ((F.atCtx C_step).plugCtx C_in F_hole') =
              (F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx C_in F_hole') := rfl
          have hp_a : (SymValCtx.array et pre .hole post).plug (C_in.plug v_hole') =
              .array et (pre ++ C_in.plug v_hole' :: post) := rfl
          irevert Hfr_arr'; rw [h1, hp_a]; iintro Hfr_arr'
          ihave hfr_sl' := hfr_conv $$ Hfr_arr'
          icases Hw_out $$ %L' %Γ' %Γ_symB' %S'
            %((F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx C_in F_hole'))
            %(.slice et (pre ++ C_in.plug v_hole' :: post)) %(repl_arr (repl_in v_sub'))
            %hctx_out Hown_sl' hfr_sl' with ⟨Hna_out', Hfr_root'⟩
          have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.slice et pre .hole post)
              ((F.atCtx C_step).plugCtx C_in F_hole')) =
              F.plugCtx (C_outer.comp (.slice et pre C_in post)) F_hole' := by
            rw [hc_eq, hcomp_step, ← BorShrFracMap.plugCtx_comp, ← BorShrFracMap.plugCtx_comp]
          have hpv : C_outer.plug (.slice et (pre ++ C_in.plug v_hole' :: post)) =
              (C_outer.comp (.slice et pre C_in post)).plug v_hole' := by
            rw [SymValCtx.plug_comp]; rfl
          irevert Hna_out' Hfr_root'; rw [hpf, hpv]; iintro H1 H2; iframe H1 H2
        · iright
          have hcomp_c : C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) =
              (C_step.comp C_o).comp (.borrowMut ℓ' .hole) := by
            simp [C_step, SymValCtx.comp_assoc]; rfl
          have htgt_full : cbCtxTargetTy? env.krate ((C_step.comp C_o).comp (.borrowMut ℓ' .hole)) τ = some τ_sub := by
            rw [← hcomp_c]
            have hc : C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) =
                C_step.comp (C_o.comp (.borrowMut ℓ' .hole)) := by
              simp [C_step, SymValCtx.comp_assoc]; rfl
            rw [hc, cb_ctxTargetTy?_comp, htgt_step]; exact htgt_in
          iexists (C_step.comp C_o), ℓ', τ_sub, el', I_sl, p_wide, v_slice
          isplitr; · ipureintro; exact ⟨hcomp_c, hcomp_c ▸ htgt_full, huns', hel', hsem', hsz'⟩
          isplitl [Hpl_sl]; · iexact Hpl_sl
          have hat_arr_eq : (F.atCtx C_outer).atCtx (.array et pre .hole post) = F.atCtx C_step := by
            dsimp only [C_step]; rw [← BorShrFracMap.atCtx_comp]; rfl
          isplitl [Hfr']; · rw [hat_eq, ← hat_arr_eq]; iexact Hfr'
          iintro %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %⟨hctx_all, hlen_ok⟩ Hu_pl Hu_fr
          have hc_eq' : C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post) =
              C_step.comp (C_o.comp (.borrowMut ℓ' .hole)) := by
            simp [C_step, SymValCtx.comp_assoc]; rfl
          rw [hc_eq'] at hctx_all
          obtain ⟨hctx_step, hctx_in⟩ := OvsCtxPreserves_comp_split hctx_all
          have hcomp_step : C_step = C_outer.comp (.slice et pre .hole post) := rfl
          rw [hcomp_step] at hctx_step
          obtain ⟨hctx_out, hctx_sl⟩ := OvsCtxPreserves_comp_split hctx_step
          have hctx_arr : OvsCtxPreserves (.array et pre .hole post) L L' Γ Γ' Γ_symB Γ_symB' S S' := hctx_sl
          icases Hw_in $$ %L' %Γ' %Γ_symB' %S' %F_hole' %v_hole' %v_slice' %⟨hctx_in, hlen_ok⟩ Hu_pl Hu_fr with
            ⟨Hown_el', Hfr_el'⟩
          irevert Hfr_el'; rw [hat_arr_eq]; iintro Hfr_el'
          icases Hw_arr $$ %L' %Γ' %Γ_symB' %S' %((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole')
            %((C_o.comp (.borrowMut ℓ' .hole)).plug v_hole') %v_elem %hctx_arr Hown_el' Hfr_el' with ⟨Hown_sl', Hfr_arr'⟩
          have hfr_conv := (cb_ownValLoanFrac_array_slice_swap (env := env) (L := L') (Γ := Γ') (Γ_symB := Γ_symB') (S := S') (γt := γt)
              (F := (F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole'))
              et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post) (repl_arr v_elem) hstrip_arr).2
          have h1 : (F.atCtx C_outer).plugCtx (.array et pre .hole post) ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole') =
              (F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole') := rfl
          have hp_a : (SymValCtx.array et pre .hole post).plug ((C_o.comp (.borrowMut ℓ' .hole)).plug v_hole') =
              .array et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post) := rfl
          irevert Hfr_arr'; rw [h1, hp_a]; iintro Hfr_arr'
          ihave hfr_sl' := hfr_conv $$ Hfr_arr'
          icases Hw_out $$ %L' %Γ' %Γ_symB' %S'
            %((F.atCtx C_outer).plugCtx (.slice et pre .hole post) ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole'))
            %(.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post)) %(repl_arr v_elem)
            %hctx_out Hown_sl' hfr_sl' with ⟨Hna_out', Hfr_root'⟩
          have hpf : F.plugCtx C_outer ((F.atCtx C_outer).plugCtx (.slice et pre .hole post)
              ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole')) =
              F.plugCtx (C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post)) F_hole' := by
            rw [BorShrFracMap.plugCtx_comp C_outer (.slice et pre .hole post) F]
            change F.plugCtx C_step ((F.atCtx C_step).plugCtx (C_o.comp (.borrowMut ℓ' .hole)) F_hole') = _
            rw [BorShrFracMap.plugCtx_comp C_step (C_o.comp (.borrowMut ℓ' .hole)) F, ← hc_eq']
          have hpv : C_outer.plug (.slice et (pre ++ (C_o.comp (.borrowMut ℓ' .hole)).plug v_hole' :: post)) =
              (C_outer.comp (.slice et pre (C_o.comp (.borrowMut ℓ' .hole)) post)).plug v_hole' := by
            rw [SymValCtx.plug_comp C_outer]; rfl
          irevert Hna_out' Hfr_root'; rw [hrepl_arr_eq, hrepl_eq, hpf, hpv]; iintro H1 H2; iframe H1 H2
termination_by sizeOf C

end BorrowsFocusMachinery

end Aeneas.IrisWP
