/-
  Phase-2 `sp_charonSlotResWitCoherent_fin` (`CharonSlotResWitCoherent` preservation across
  `SplitPending`, Milestone `M50` / Phase 2).

  Companion module importing `Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingHole`
  (`≤ 750` LoC, `0` `sorry`, `0` banned tokens):
  - **`sp_cbCtxAdapt_props` & `sp_back_redex_of_fin` / `sp_back_borrowMut_loan_of_fin`**:
      Inverse hole-adaptation from `Ω_fin` back to `Ω` preserving `isLocal`, `.hole` / `hasBoxHop`,
      and `spHoleMutBorrowCompat`.
  - **`sp_findLoanShr_of_holeTarget_read`**:
      Constructs `findLoanShr? Ω ℓ' = some t_old` from any hole/abs `.loanShr` witness.
  - **`sp_charonSlotResWitCoherent_fin`**:
      Proves `CharonSlotResWitCoherent sc γt Ω_fin env_fin wit' srWit` unconditionally across
      both `splitPendingMutBorrow` and `splitPendingMutBorrowMulti`, ready for wiring into
      post-`#48` `CharonStateInterpBody` (`finishSplitPending`).
  - **Canary**: Silent kernel sanity canary (`private example`).
-/
import Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingHole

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

section SlotResWitCoherentFinSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem sp_canSplitPendingMut_plug_bot (ty_b : SymTy) :
    ∀ (C : SymValCtx), (C.plug (.bot ty_b)).canSplitPendingMut = false := by
  intro C; induction C with
  | hole => simp [SymValCtx.plug, SymVal.canSplitPendingMut]
  | box _ ih | borrowMut _ _ ih => simpa [SymValCtx.plug, SymVal.canSplitPendingMut] using ih
  | loanShr _ _ => simp [SymValCtx.plug, SymVal.canSplitPendingMut]
  | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
    simp only [SymValCtx.plug, SymVal.canSplitPendingMut, List.all_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    exact ⟨⟨_, by simp⟩, ih⟩

private theorem sp_cbCtxAdapt_props (krate : Crate) (ty_in : SymTy) (v_new : SymVal) :
    ∀ (C C_r : SymValCtx),
      (cbCtxAdapt v_new C C_r).insideBorrowMut = C_r.insideBorrowMut ∧
      (cbCtxAdapt v_new C C_r).insideLoanShr = C_r.insideLoanShr ∧
      (cbCtxAdapt v_new C C_r).hasBoxHop = C_r.hasBoxHop ∧
      ((cbCtxAdapt v_new C C_r) = .hole ↔ C_r = .hole) ∧
      ∀ τ, (spHoleMutBorrowCompat krate ty_in (cbCtxAdapt v_new C C_r) τ ↔ spHoleMutBorrowCompat krate ty_in C_r τ) := by
  intro C C_r; induction C generalizing C_r with
  | hole => simp [cbCtxAdapt]
  | box C' ih =>
    cases C_r with
    | box C_r' =>
      obtain ⟨h1, h2, h3, _, h5⟩ := ih C_r'
      refine ⟨by simpa [cbCtxAdapt, SymValCtx.insideBorrowMut] using h1,
        by simpa [cbCtxAdapt, SymValCtx.insideLoanShr] using h2,
        by simpa [cbCtxAdapt, SymValCtx.hasBoxHop] using h3,
        by simp [cbCtxAdapt], fun τ => ?_⟩
      induction τ with
      | pattern b _ ihp => exact ihp
      | box i_t => exact h5 i_t
      | _ => rfl
    | _ => cases ‹SymValCtx› <;> simp [cbCtxAdapt]
  | borrowMut _ C' ih =>
    cases C_r with
    | borrowMut ℓ' C_r' =>
      obtain ⟨_, h2, h3, _, _⟩ := ih C_r'
      exact ⟨by simp [cbCtxAdapt, SymValCtx.insideBorrowMut], by simp [cbCtxAdapt, SymValCtx.insideLoanShr, h2],
        by simp [cbCtxAdapt, SymValCtx.hasBoxHop, h3], by simp [cbCtxAdapt], fun _ => by simp [cbCtxAdapt, spHoleMutBorrowCompat]⟩
    | _ => cases ‹SymValCtx› <;> simp [cbCtxAdapt]
  | loanShr _ C' ih =>
    cases C_r with
    | loanShr ℓ' C_r' =>
      obtain ⟨h1, _, h3, _, _⟩ := ih C_r'
      exact ⟨by simp [cbCtxAdapt, SymValCtx.insideBorrowMut, h1], by simp [cbCtxAdapt, SymValCtx.insideLoanShr],
        by simp [cbCtxAdapt, SymValCtx.hasBoxHop, h3], by simp [cbCtxAdapt], fun _ => by simp [cbCtxAdapt, spHoleMutBorrowCompat]⟩
    | _ => cases ‹SymValCtx› <;> simp [cbCtxAdapt]
  | tuple pre C' post ih =>
    cases C_r with
    | tuple pre_r C_r' post_r =>
      dsimp only [cbCtxAdapt]
      by_cases h1 : pre_r.length < pre.length
      · simp only [h1, ↓reduceIte, SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr, SymValCtx.hasBoxHop, reduceCtorEq, iff_self, true_and]
        intro τ; induction τ with | pattern b _ ihp => exact ihp | _ => simp [spHoleMutBorrowCompat]
      · by_cases h2 : pre.length < pre_r.length
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr, SymValCtx.hasBoxHop, reduceCtorEq, iff_self, true_and]
          intro τ; induction τ with | pattern b _ ihp => exact ihp | _ => simp [spHoleMutBorrowCompat]
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
          obtain ⟨a1, a2, a3, _, a5⟩ := ih C_r'
          refine ⟨by simpa [SymValCtx.insideBorrowMut] using a1, by simpa [SymValCtx.insideLoanShr] using a2,
            by simpa [SymValCtx.hasBoxHop] using a3, by simp, fun τ => ?_⟩
          induction τ with
          | pattern b _ ihp => exact ihp
          | tuple τs => simp only [spHoleMutBorrowCompat]; exact exists_congr fun τᵢ => and_congr Iff.rfl (a5 τᵢ)
          | adt id rs ts cs trs =>
            simp only [spHoleMutBorrowCompat]
            exact exists_congr fun fTys => exists_congr fun τᵢ => and_congr Iff.rfl (and_congr Iff.rfl (a5 τᵢ))
          | _ => rfl
    | _ => cases ‹SymValCtx› <;> simp [cbCtxAdapt]
  | variant tid vid disc pre C' post ih =>
    cases C_r with
    | variant tid' vid' disc' pre_r C_r' post_r =>
      dsimp only [cbCtxAdapt]
      by_cases h1 : pre_r.length < pre.length
      · simp only [h1, ↓reduceIte, SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr, SymValCtx.hasBoxHop, reduceCtorEq, iff_self, true_and]
        intro τ; induction τ with | pattern b _ ihp => exact ihp | _ => simp [spHoleMutBorrowCompat]
      · by_cases h2 : pre.length < pre_r.length
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr, SymValCtx.hasBoxHop, reduceCtorEq, iff_self, true_and]
          intro τ; induction τ with | pattern b _ ihp => exact ihp | _ => simp [spHoleMutBorrowCompat]
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
          obtain ⟨a1, a2, a3, _, a5⟩ := ih C_r'
          refine ⟨by simpa [SymValCtx.insideBorrowMut] using a1, by simpa [SymValCtx.insideLoanShr] using a2,
            by simpa [SymValCtx.hasBoxHop] using a3, by simp, fun τ => ?_⟩
          induction τ with
          | pattern b _ ihp => exact ihp
          | adt id rs ts cs trs =>
            simp only [spHoleMutBorrowCompat]
            exact exists_congr fun hid => exists_congr fun fTys => exists_congr fun τᵢ => and_congr Iff.rfl (and_congr Iff.rfl (a5 τᵢ))
          | _ => rfl
    | _ => cases ‹SymValCtx› <;> simp [cbCtxAdapt]
  | array et pre C' post ih =>
    cases C_r with
    | array et' pre_r C_r' post_r =>
      dsimp only [cbCtxAdapt]
      by_cases h1 : pre_r.length < pre.length
      · simp only [h1, ↓reduceIte, SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr, SymValCtx.hasBoxHop, reduceCtorEq, iff_self, true_and]
        intro τ; induction τ with | pattern b _ ihp => exact ihp | _ => simp [spHoleMutBorrowCompat]
      · by_cases h2 : pre.length < pre_r.length
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr, SymValCtx.hasBoxHop, reduceCtorEq, iff_self, true_and]
          intro τ; induction τ with | pattern b _ ihp => exact ihp | _ => simp [spHoleMutBorrowCompat]
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
          obtain ⟨a1, a2, a3, _, a5⟩ := ih C_r'
          refine ⟨by simpa [SymValCtx.insideBorrowMut] using a1, by simpa [SymValCtx.insideLoanShr] using a2,
            by simpa [SymValCtx.hasBoxHop] using a3, by simp, fun τ => ?_⟩
          induction τ with | pattern b _ ihp => exact ihp | array el _ => exact a5 el | _ => rfl
    | _ => cases ‹SymValCtx› <;> simp [cbCtxAdapt]
  | slice et pre C' post ih =>
    cases C_r with
    | slice et' pre_r C_r' post_r =>
      dsimp only [cbCtxAdapt]
      by_cases h1 : pre_r.length < pre.length
      · simp only [h1, ↓reduceIte, SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr, SymValCtx.hasBoxHop, reduceCtorEq, iff_self, true_and]
        intro τ; induction τ with | pattern b _ ihp => exact ihp | _ => simp [spHoleMutBorrowCompat]
      · by_cases h2 : pre.length < pre_r.length
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, SymValCtx.insideBorrowMut, SymValCtx.insideLoanShr, SymValCtx.hasBoxHop, reduceCtorEq, iff_self, true_and]
          intro τ; induction τ with | pattern b _ ihp => exact ihp | _ => simp [spHoleMutBorrowCompat]
        · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
          obtain ⟨a1, a2, a3, _, a5⟩ := ih C_r'
          refine ⟨by simpa [SymValCtx.insideBorrowMut] using a1, by simpa [SymValCtx.insideLoanShr] using a2,
            by simpa [SymValCtx.hasBoxHop] using a3, by simp, fun τ => ?_⟩
          induction τ with | pattern b _ ihp => exact ihp | slice el => exact a5 el | _ => rfl
    | _ => cases ‹SymValCtx› <;> simp [cbCtxAdapt]

private theorem sp_back_redex_of_fin
    {Ω Ω₁ Ω_fin : SymState} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    {h_bor₂ : SymHole} {ℓ₂ : LLBC.Loan} {v_inner₂ : SymVal}
    (hr₂ : h_bor₂.read? Ω_fin = some (.borrowMut ℓ₂ v_inner₂))
    (hcan₂ : v_inner₂.canSplitPendingMut = true) :
    ∃ h_old : SymHole,
      h_old.read? Ω = some (.borrowMut ℓ₂ v_inner₂) ∧
      (h_old.isLocal = h_bor₂.isLocal) ∧
      (∀ x C₂, h_bor₂ = .localHole x C₂ → ∃ C_old, h_old = .localHole x C_old ∧
        (C_old = .hole ↔ C₂ = .hole) ∧ C_old.hasBoxHop = C₂.hasBoxHop ∧
        ∀ krate ty_in₂ τ, spHoleMutBorrowCompat krate ty_in₂ C_old τ ↔ spHoleMutBorrowCompat krate ty_in₂ C₂ τ) ∧
      (∀ u C₂, h_bor₂ = .anonHole u C₂ → ∃ C_old, h_old = .anonHole u C_old ∧
        (C_old = .hole ↔ C₂ = .hole) ∧ C_old.hasBoxHop = C₂.hasBoxHop ∧
        ∀ krate ty_in₂ τ, spHoleMutBorrowCompat krate ty_in₂ C_old τ ↔ spHoleMutBorrowCompat krate ty_in₂ C₂ τ) := by
  have hr₂_1 : h_bor₂.read? Ω₁ = some (.borrowMut ℓ₂ v_inner₂) := by
    cases h_bor₂ <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_fin, han_fin] using hr₂
  rcases cntWrite?_root_replace hbor hupd₁ with ⟨x₀, v₀, _, hx₀, heq₀, h1⟩ | ⟨u₀, v₀, _, hu₀, heq₀, h1⟩
  · cases h_bor₂ with
    | localHole x C₂ =>
      by_cases hxx₀ : x = x₀
      · subst hxx₀; rw [h1] at hr₂_1; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr₂_1
        rw [SymValCtx.extract?_eq_some_iff] at hr₂_1
        rcases cb_ctxAdapt_dichotomy (.bot (.ref .erased ty_in .Mut)) (.borrowMut ℓ v_inner) rfl h_bor.ctx C₂ (.borrowMut ℓ₂ v_inner₂) hr₂_1.symm with
          ⟨hplug, _⟩ | ⟨C_tail, _, heq_bot, _⟩
        · let C_old := cbCtxAdapt (.borrowMut ℓ v_inner) h_bor.ctx C₂
          have hpr := fun krate ty_in₂ => sp_cbCtxAdapt_props krate ty_in₂ (.borrowMut ℓ v_inner) h_bor.ctx C₂
          refine ⟨.localHole x C_old, by simp [SymHole.read?, hx₀, heq₀, hplug], rfl, ?_, fun _ _ h => by cases h⟩
          intro x' C' heq; injection heq with rfl rfl
          exact ⟨C_old, rfl, (hpr default ty_in).2.2.2.1, (hpr default ty_in).2.2.1, fun k t τ => (hpr k t τ).2.2.2.2 τ⟩
        · exfalso
          have hbad : (SymVal.borrowMut ℓ₂ v_inner₂).canSplitPendingMut = false := by
            rw [heq_bot]; exact sp_canSplitPendingMut_plug_bot (.ref .erased ty_in .Mut) C_tail
          simp [SymVal.canSplitPendingMut, hcan₂] at hbad
      · rw [h1] at hr₂_1; simp only [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxx₀)] at hr₂_1
        exact ⟨.localHole x C₂, hr₂_1, rfl, fun x' C' heq => by injection heq with rfl rfl; exact ⟨C₂, rfl, Iff.rfl, rfl, fun _ _ _ => Iff.rfl⟩, fun _ _ h => by cases h⟩
    | anonHole u C₂ =>
      rw [h1] at hr₂_1
      exact ⟨.anonHole u C₂, hr₂_1, rfl, fun _ _ h => by cases h, fun u' C' heq => by injection heq with rfl rfl; exact ⟨C₂, rfl, Iff.rfl, rfl, fun _ _ _ => Iff.rfl⟩⟩
  · cases h_bor₂ with
    | localHole x C₂ =>
      rw [h1] at hr₂_1
      exact ⟨.localHole x C₂, hr₂_1, rfl, fun x' C' heq => by injection heq with rfl rfl; exact ⟨C₂, rfl, Iff.rfl, rfl, fun _ _ _ => Iff.rfl⟩, fun _ _ h => by cases h⟩
    | anonHole u C₂ =>
      by_cases huu₀ : u = u₀
      · subst huu₀; rw [h1] at hr₂_1; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr₂_1
        rw [SymValCtx.extract?_eq_some_iff] at hr₂_1
        rcases cb_ctxAdapt_dichotomy (.bot (.ref .erased ty_in .Mut)) (.borrowMut ℓ v_inner) rfl h_bor.ctx C₂ (.borrowMut ℓ₂ v_inner₂) hr₂_1.symm with
          ⟨hplug, _⟩ | ⟨C_tail, _, heq_bot, _⟩
        · let C_old := cbCtxAdapt (.borrowMut ℓ v_inner) h_bor.ctx C₂
          have hpr := fun krate ty_in₂ => sp_cbCtxAdapt_props krate ty_in₂ (.borrowMut ℓ v_inner) h_bor.ctx C₂
          refine ⟨.anonHole u C_old, by simp [SymHole.read?, hu₀, heq₀, hplug], rfl, fun _ _ h => by cases h, ?_⟩
          intro u' C' heq; injection heq with rfl rfl
          exact ⟨C_old, rfl, (hpr default ty_in).2.2.2.1, (hpr default ty_in).2.2.1, fun k t τ => (hpr k t τ).2.2.2.2 τ⟩
        · exfalso
          have hbad : (SymVal.borrowMut ℓ₂ v_inner₂).canSplitPendingMut = false := by
            rw [heq_bot]; exact sp_canSplitPendingMut_plug_bot (.ref .erased ty_in .Mut) C_tail
          simp [SymVal.canSplitPendingMut, hcan₂] at hbad
      · rw [h1] at hr₂_1; simp only [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu₀)] at hr₂_1
        exact ⟨.anonHole u C₂, hr₂_1, rfl, fun _ _ h => by cases h, fun u' C' heq => by injection heq with rfl rfl; exact ⟨C₂, rfl, Iff.rfl, rfl, fun _ _ _ => Iff.rfl⟩⟩

private theorem sp_back_borrowMut_loan_of_fin
    {Ω Ω₁ Ω_fin : SymState} {h_bor : SymHole} {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    {h_m : SymHole} {ℓ' : LLBC.Loan} {v' : SymVal}
    (hr : h_m.read? Ω_fin = some (.borrowMut ℓ' v')) :
    ∃ h_old v_old, h_old.read? Ω = some (.borrowMut ℓ' v_old) := by
  have hr1 : h_m.read? Ω₁ = some (.borrowMut ℓ' v') := by
    cases h_m <;> simpa [SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc_fin, han_fin] using hr
  rcases cntWrite?_root_replace hbor hupd₁ with ⟨x₀, v₀, _, hx₀, heq₀, h1⟩ | ⟨u₀, v₀, _, hu₀, heq₀, h1⟩
  · cases h_m with
    | localHole x C₂ =>
      by_cases hxx₀ : x = x₀
      · subst hxx₀; rw [h1] at hr1; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr1
        rw [SymValCtx.extract?_eq_some_iff] at hr1
        rcases cb_ctxAdapt_dichotomy (.bot (.ref .erased ty_in .Mut)) (.borrowMut ℓ v_inner) rfl h_bor.ctx C₂ (.borrowMut ℓ' v') hr1.symm with
          ⟨hplug, _⟩ | ⟨C_tail, hct_eq, heq_bot, _⟩
        · exact ⟨.localHole x (cbCtxAdapt (.borrowMut ℓ v_inner) h_bor.ctx C₂), v', by simp [SymHole.read?, hx₀, heq₀, hplug]⟩
        · cases C_tail with
          | borrowMut ℓ'' C_t' =>
            simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq_bot; rcases heq_bot with ⟨rfl, _⟩
            have hc_eq : C₂.plug (.borrowMut ℓ' (C_t'.plug (.borrowMut ℓ v_inner))) = h_bor.ctx.plug (.borrowMut ℓ v_inner) := by
              have hcomp : C₂.plug ((SymValCtx.borrowMut ℓ' C_t').plug (.borrowMut ℓ v_inner)) =
                  (C₂.comp (.borrowMut ℓ' C_t')).plug (.borrowMut ℓ v_inner) := SymValCtx.plug_comp _ _ _
              simpa [SymValCtx.plug, SymValCtx.comp, hct_eq] using hcomp
            exact ⟨.localHole x C₂, _, by simp [SymHole.read?, hx₀, heq₀, hc_eq]⟩
          | _ => simp [SymValCtx.plug] at heq_bot
      · rw [h1] at hr1; simp only [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hxx₀)] at hr1
        exact ⟨.localHole x C₂, v', hr1⟩
    | anonHole u C₂ => rw [h1] at hr1; exact ⟨.anonHole u C₂, v', hr1⟩
  · cases h_m with
    | localHole x C₂ => rw [h1] at hr1; exact ⟨.localHole x C₂, v', hr1⟩
    | anonHole u C₂ =>
      by_cases huu₀ : u = u₀
      · subst huu₀; rw [h1] at hr1; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr1
        rw [SymValCtx.extract?_eq_some_iff] at hr1
        rcases cb_ctxAdapt_dichotomy (.bot (.ref .erased ty_in .Mut)) (.borrowMut ℓ v_inner) rfl h_bor.ctx C₂ (.borrowMut ℓ' v') hr1.symm with
          ⟨hplug, _⟩ | ⟨C_tail, hct_eq, heq_bot, _⟩
        · exact ⟨.anonHole u (cbCtxAdapt (.borrowMut ℓ v_inner) h_bor.ctx C₂), v', by simp [SymHole.read?, hu₀, heq₀, hplug]⟩
        · cases C_tail with
          | borrowMut ℓ'' C_t' =>
            simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq_bot; rcases heq_bot with ⟨rfl, _⟩
            have hc_eq : C₂.plug (.borrowMut ℓ' (C_t'.plug (.borrowMut ℓ v_inner))) = h_bor.ctx.plug (.borrowMut ℓ v_inner) := by
              have hcomp : C₂.plug ((SymValCtx.borrowMut ℓ' C_t').plug (.borrowMut ℓ v_inner)) =
                  (C₂.comp (.borrowMut ℓ' C_t')).plug (.borrowMut ℓ v_inner) := SymValCtx.plug_comp _ _ _
              simpa [SymValCtx.plug, SymValCtx.comp, hct_eq] using hcomp
            exact ⟨.anonHole u C₂, _, by simp [SymHole.read?, hu₀, heq₀, hc_eq]⟩
          | _ => simp [SymValCtx.plug] at heq_bot
      · rw [h1] at hr1; simp only [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu₀)] at hr1
        exact ⟨.anonHole u C₂, v', hr1⟩

private theorem sp_findLoanShr_of_holeTarget_read {Ω : SymState} {t₀ : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (ht : t₀.isHoleTarget = true) (hr : t₀.read? Ω = some (.loanShr ℓ snap)) :
    ∃ t_old snap₀, findLoanShr? Ω ℓ = some t_old ∧ t_old.isHoleTarget = true ∧ t_old.read? Ω = some (.loanShr ℓ snap₀) := by
  have hex : (findLoanShr? Ω ℓ).isSome = true ∧ ∀ st, findLoanShr? Ω ℓ ≠ some (.staticLoan ℓ st []) := by
    have hns : (∃ x v C, Ω.getLocal? x = some (.live v) ∧ C.extract? v = some (.loanShr ℓ snap)) ∨
        (∃ u v C, Ω.getAnon? u = some v ∧ C.extract? v = some (.loanShr ℓ snap)) ∨
        (∃ A ∈ Ω.abs, Ω.findAbs? A.id = some A ∧ ∃ e ∈ A.entries, ∃ v C, e.val? = some v ∧ C.extract? v = some (.loanShr ℓ snap)) := by
      cases t₀ with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
      | symHole h =>
        cases h with
        | localHole x C =>
          dsimp only [SymReadTarget.read?, SymHole.read?] at hr
          cases hx : Ω.getLocal? x with | none => simp [hx] at hr | some s =>
            rw [hx] at hr; cases s with | dead _ => simp at hr | live v =>
              exact Or.inl ⟨x, v, C, hx, hr⟩
        | anonHole u C =>
          dsimp only [SymReadTarget.read?, SymHole.read?] at hr
          cases hu : Ω.getAnon? u with | none => simp [hu] at hr | some v =>
            rw [hu] at hr; exact Or.inr (Or.inl ⟨u, v, C, hu, hr⟩)
      | absHole aid k C =>
        dsimp only [SymReadTarget.read?] at hr
        cases hfa : Ω.findAbs? aid with | none => simp [hfa] at hr | some A =>
          rw [hfa] at hr; cases hget : A.entries[k]? with | none => simp [hget] at hr | some e =>
            rw [hget] at hr; cases hv : e.val? with | none => simp [hv] at hr | some v =>
              rw [hv] at hr
              exact Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hfa, os_findAbs?_id hfa ▸ hfa, e, List.getElem?_mem hget, v, C, hv, hr⟩)
    unfold findLoanShr?
    split
    · rename_i t₁ _; exact ⟨rfl, fun st h => by cases h⟩
    · split
      · rename_i t₂ _; exact ⟨rfl, fun st h => by cases h⟩
      · split
        · rename_i t₃ _; exact ⟨rfl, fun st h => by cases h⟩
        · exfalso
          rename_i hn1 hn2 hn3
          rcases hns with ⟨x, v, C, hx, hex_v⟩ | ⟨u, v, C, hu, hex_v⟩ | ⟨A, hA, hfa, e, he, v, C, hv, hex_v⟩
          · have hf := List.findSome?_eq_none_iff.mp hn1 (x, .live v) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
            dsimp only at hf; rw [hx] at hf
            obtain ⟨_, hC⟩ := Option.isSome_iff_exists.mp (findLoanShrInVal?_isSome_of_extract ℓ snap C v hex_v); simp [hC] at hf
          · have hf := List.findSome?_eq_none_iff.mp hn2 (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
            dsimp only at hf; rw [hu] at hf
            obtain ⟨_, hC⟩ := Option.isSome_iff_exists.mp (findLoanShrInVal?_isSome_of_extract ℓ snap C v hex_v); simp [hC] at hf
          · have hf := List.findSome?_eq_none_iff.mp hn3 A hA; dsimp only at hf; rw [hfa] at hf
            simp only [Option.map_eq_none_iff] at hf
            have hs := findLoanShrInVal?_isSome_of_extract ℓ snap C v hex_v
            generalize A.entries = es at he hf; revert hf; generalize (0 : Nat) = idx₀; intro hf
            induction es generalizing idx₀ with
            | nil => cases he
            | cons e' rest ih =>
              conv at hf => lhs; whnf
              rcases List.mem_cons.mp he with rfl | htl
              · obtain ⟨_, hC⟩ := Option.isSome_iff_exists.mp hs; simp [hv, hC] at hf
              · cases hv' : e'.val? <;> simp [hv'] at hf
                · exact ih htl (idx₀ + 1) hf
                · cases hc : findLoanShrInVal? ℓ _ <;> simp [hc] at hf; exact ih htl (idx₀ + 1) hf
  obtain ⟨t_old, hf_old⟩ := Option.isSome_iff_exists.mp hex.1
  rcases findLoanShr?_sound hf_old with ⟨ht_old, snap₀, hr_old⟩ | ⟨st, _, rfl⟩
  · exact ⟨t_old, snap₀, hf_old, ht_old, hr_old⟩
  · exact absurd rfl (hex.2 st hf_old)

private theorem sp_nestedBorrowMutAt_plug {ℓ_in : LLBC.Loan} {ty' : SymTy} :
    ∀ {v : SymVal} {ty : SymTy}, SpNestedBorrowMutAt ℓ_in ty' v ty →
      ∃ C w, v = C.plug (.borrowMut ℓ_in w)
  | _, _, .here => ⟨.hole, _, rfl⟩
  | _, _, .borrowMut h =>
    let ⟨C, w, h⟩ := sp_nestedBorrowMutAt_plug h
    ⟨.borrowMut _ C, w, by simp [SymValCtx.plug, h]⟩
  | _, _, .box h =>
    let ⟨C, w, h⟩ := sp_nestedBorrowMutAt_plug h
    ⟨.box C, w, by simp [SymValCtx.plug, h]⟩
  | _, _, .tuple (vs := _) hm h => by
    obtain ⟨C, w, h⟩ := sp_nestedBorrowMutAt_plug h
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem (List.of_mem_zip hm).1
    exact ⟨.tuple pre C post, w, by simp [SymValCtx.plug, h]⟩
  | _, _, .array (es := _) hm h => by
    obtain ⟨C, w, h⟩ := sp_nestedBorrowMutAt_plug h
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm
    exact ⟨.array _ pre C post, w, by simp [SymValCtx.plug, h]⟩
  | _, _, .slice (es := _) hm h => by
    obtain ⟨C, w, h⟩ := sp_nestedBorrowMutAt_plug h
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hm
    exact ⟨.slice _ pre C post, w, by simp [SymValCtx.plug, h]⟩

/-- Full preservation of `CharonSlotResWitCoherent` across `SplitPending` (`Ω → Ω_fin`). -/
theorem sp_charonSlotResWitCoherent_fin
    {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv}
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {Ω Ω₁ Ω_fin : SymState} {env_exec env_fin : SymExecEnv sc.ctx} {γt : LLBCThreadId}
    {wit : CharonStateWit sc γt Ω env_exec} {wit' : CharonStateWit sc γt Ω_fin env_fin}
    {srWit : CharonSlotResWit sc.env sc.ctx sc.bridge wit.L γt wit.slotRes}
    (hsrCoh : CharonSlotResWitCoherent sc γt Ω env_exec wit srWit)
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hwf_fin : StateWF krate opaqueAdts ext Ω_fin)
    {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {outerEs : List AbsProjEntry}
    {pipes : List (AbsId × List AbsProjEntry × List AbsEntryFrac)}
    {ts : List SplitPendingTarget} {ectx' : EdgeResCtx sc.ctx GF}
    {anonApp?' : LLBC.Unnamed → Option TyApp}
    (hloc_fin : Ω_fin.locals = Ω₁.locals) (han_fin : Ω_fin.anons = Ω₁.anons)
    (hstat_fin : Ω_fin.staticLoans = Ω.staticLoans)
    (henv_vals : env_fin.vals = env_exec.vals) (henv_orig : env_fin.innerOrigin = env_exec.innerOrigin)
    (houter_loan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hns : h_bor.insideLoanShr = false)
    (hborTy : ty_in.hasBorrows = true) (hvalid : v_inner.canSplitPendingMut = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hnoloan_vin : v_inner.hasLoans = false)
    (isDag : Bool) (hts_nd : (ts.map SplitPendingTarget.pipeId).Nodup)
    (hok : (if isDag then splitPendingArgOKDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in
      else splitPendingArgOK (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in) = true)
    (hve : valToAbsEntries? (if isDag then (splitPendingByTyDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1
      else (splitPendingByTy (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1) = some outerEs)
    (hpipes_ts : pipes.map Prod.fst = ts.map SplitPendingTarget.pipeId ∧
      ∀ p ∈ pipes, ∃ t ∈ ts, p.1 = t.pipeId ∧ p.2.1 = (if isDag then (splitPendingByTyDag t.R_reg v_inner ty_in).2
        else (splitPendingByTy t.R_reg v_inner ty_in).2))
    (hΩ_fin_ids : Ω_fin.abs.map RegionAbs.id = Ω.abs.map RegionAbs.id)
    (hΩ_fin_other : ∀ aid, aid ≠ outerId → (∀ p ∈ pipes, aid ≠ p.1) → Ω_fin.findAbs? aid = Ω.findAbs? aid)
    (hΩ_fin_outer : ∀ A_o, Ω.findAbs? outerId = some A_o →
      Ω_fin.findAbs? outerId = some { A_o with entries := A_o.entries.take idx ++ outerEs ++ A_o.entries.drop (idx + 1) })
    (hΩ_fin_pipe : ∀ p ∈ pipes, ∀ A_p, Ω.findAbs? p.1 = some A_p →
      Ω_fin.findAbs? p.1 = some { A_p with entries := A_p.entries ++ p.2.1 })
    (hectxs : ectx' = dagSplitPending_ectx_removeInner wit.ectx (env_exec.innerOrigin ℓ) ts (some ty_in))
    (hanonApp_sub : ∀ u t_u, anonApp?' u = some t_u → wit.anonApp? u = some t_u)
    (hwit_eq : wit'.L = wit.L ∧ wit'.Γ_symB = wit.Γ_symB ∧ wit'.vals_symB = wit.vals_symB ∧
      wit'.S = wit.S ∧ wit'.anonTy? = wit.anonTy? ∧ wit'.anonApp? = anonApp?' ∧
      wit'.slotRes = wit.slotRes ∧ wit'.U = wit.U ∧ wit'.ectx = ectx' ∧
      wit'.loanTy? = wit.loanTy? ∧ wit'.placePin = wit.placePin ∧
      wit'.extShrLoans = wit.extShrLoans ∧ wit'.complSyms = wit.complSyms ++ spComplSyms v_inner) :
    CharonSlotResWitCoherent sc γt Ω_fin env_fin wit'
      (hwit_eq.1 ▸ hwit_eq.2.2.2.2.2.2.1 ▸ srWit) := by
  have hnd := hwf.partialWF.allUniqueAbs
  have hsub := sp_state_sub_preds hnd hloc_fin han_fin houter_loan hbor hupd₁ hnoloan_vin
    isDag hok hve hpipes_ts hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have hshr_pres := sp_findLoanShr_preserves_snap_fin hwf_fin hnd hloc_fin han_fin houter_loan hbor hns hupd₁ hnoloan_vin
    isDag hok hve hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have houter_fa : ∃ A_o, Ω.findAbs? outerId = some A_o ∧ A_o.entries[idx]? = some (.loanMut ℓ ty_in) := by
    dsimp only [SymLoanTarget.read?] at houter_loan
    cases hfa : Ω.findAbs? outerId with | none => simp [hfa] at houter_loan | some A_o =>
      rw [hfa] at houter_loan; cases he : A_o.entries[idx]? with | none => simp [he] at houter_loan | some e =>
        rw [he] at houter_loan; cases e with
        | loanMut ℓ' ty' =>
          simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at houter_loan
          obtain ⟨rfl, rfl⟩ := houter_loan; exact ⟨A_o, rfl, he⟩
        | _ => simp [AbsProjEntry.loanVal?] at houter_loan
  obtain ⟨A_o, hfa_o, hget_o⟩ := houter_fa
  have hlt_o : idx < A_o.entries.length := (List.getElem?_eq_some_iff.mp hget_o).1
  have habs_back := sp_abs_of_fin_mem hnd hfa_o hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have habs_fwd := sp_abs_of_old_mem hnd hΩ_fin_ids hΩ_fin_other hΩ_fin_outer hΩ_fin_pipe
  have hprops := sp_splitPending_entries_props isDag (ts.flatMap SplitPendingTarget.R_reg)
  have hloan_back : ∀ B ∈ Ω_fin.abs, ∀ idx₂ ℓ₁ ty₁,
      (SymLoanTarget.absHole B.id idx₂ .hole).read? Ω_fin = some (.loanMut ℓ₁ ty₁) →
      ∃ A ∈ Ω.abs, ∃ idx_o, A.id = B.id ∧ A.parents = B.parents ∧ A.regions = B.regions ∧
        (SymLoanTarget.absHole A.id idx_o .hole).read? Ω = some (.loanMut ℓ₁ ty₁) ∧ .loanMut ℓ₁ ty₁ ∈ A.entries ∧
        (A.id = outerId → ℓ₁ ≠ ℓ) := by
    intro B hB idx₂ ℓ₁ ty₁ hread
    obtain ⟨A, hA, hid, hpar, hreg, _, hcase⟩ := habs_back B hB
    have hfaB := sp_list_mem_find?_id hwf_fin.partialWF.allUniqueAbs hB
    dsimp only [SymLoanTarget.read?] at hread; rw [hfaB] at hread
    cases hgetB : B.entries[idx₂]? with | none => simp [hgetB] at hread | some eB =>
      rw [hgetB] at hread; cases eB with
      | loanMut ℓ_e ty_e =>
        simp only [AbsProjEntry.loanVal?, SymValCtx.extract?, Option.bind_some, Option.some.injEq, SymVal.loanMut.injEq] at hread
        obtain ⟨rfl, rfl⟩ := hread
        have hfindA := sp_list_mem_find?_id hnd hA
        rcases hcase with ⟨hao, rfl, hBe⟩ | ⟨p, hp, hap, hBe⟩ | ⟨hao, _, rfl⟩
        · have hmB : AbsProjEntry.loanMut ℓ₁ ty₁ ∈ B.entries := List.getElem?_mem hgetB
          rw [hBe, List.mem_append, List.mem_append] at hmB
          rcases hmB with (h1 | h2) | h3
          · obtain ⟨k, hlt_k, hget_k⟩ := List.mem_iff_getElem.mp (List.take_subset idx _ h1)
            refine ⟨A_o, hA, k, hid.symm, hpar.symm, hreg.symm, by simp [SymLoanTarget.read?, hfindA, hget_k], List.getElem_mem hlt_k, fun _ he => ?_⟩
            subst he
            have hle := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ
            rw [SymState.count_allLoanDefs_eq] at hle
            have hm1 : ℓ ∈ (A_o.entries.take idx).flatMap mutLoansInAbsEntry := List.mem_flatMap.mpr ⟨.loanMut ℓ ty₁, h1, by simp [mutLoansInAbsEntry]⟩
            have hdrop : A_o.entries.drop idx = .loanMut ℓ ty_in :: A_o.entries.drop (idx + 1) := by
              rw [List.drop_eq_getElem_cons hlt_o, (List.getElem?_eq_some_iff.mp hget_o).2]
            have hm2 : ℓ ∈ (A_o.entries.drop idx).flatMap mutLoansInAbsEntry := by rw [hdrop]; simp [mutLoansInAbsEntry]
            have hc : 2 ≤ (A_o.entries.flatMap mutLoansInAbsEntry).count ℓ := by
              conv => rhs; rw [← List.take_append_drop idx A_o.entries, List.flatMap_append, List.count_append]
              have := List.count_pos_iff.mpr hm1; have := List.count_pos_iff.mpr hm2; omega
            have hc_abs : 2 ≤ (Ω.abs.flatMap loansInAbs).count ℓ := by
              obtain ⟨q1, q2, hsp⟩ := List.append_of_mem hA
              have hsubA : (A_o.entries.flatMap mutLoansInAbsEntry).count ℓ ≤ (loansInAbs A_o).count ℓ := by
                dsimp only [loansInAbs]; clear hc hm1 hm2 hdrop; induction A_o.entries with | nil => simp | cons e es ih =>
                  cases e <;> simp only [List.flatMap_cons, List.count_append, loansInAbsEntry, mutLoansInAbsEntry] at ih ⊢ <;> omega
              rw [hsp, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append]; omega
            omega
          · exact absurd h2 (fun hm' => ((hprops _ v_inner ty_in).1 hok outerEs hve _ hm').2.1 hnoloan_vin ℓ₁ ty₁ rfl)
          · obtain ⟨k, hlt_k, hget_k⟩ := List.mem_iff_getElem.mp (List.drop_subset (idx + 1) _ h3)
            refine ⟨A_o, hA, k, hid.symm, hpar.symm, hreg.symm, by simp [SymLoanTarget.read?, hfindA, hget_k], List.getElem_mem hlt_k, fun _ he => ?_⟩
            subst he
            have hle := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.partialWF.uniqueLoanDefs ℓ
            rw [SymState.count_allLoanDefs_eq] at hle
            have htake : (A_o.entries.take (idx + 1)).flatMap mutLoansInAbsEntry =
                (A_o.entries.take idx).flatMap mutLoansInAbsEntry ++ [ℓ] := by
              rw [List.take_add_one, hget_o]; simp [List.flatMap_append, mutLoansInAbsEntry]
            have hm1 : ℓ ∈ (A_o.entries.take (idx + 1)).flatMap mutLoansInAbsEntry := by rw [htake]; simp
            have hm2 : ℓ ∈ (A_o.entries.drop (idx + 1)).flatMap mutLoansInAbsEntry := List.mem_flatMap.mpr ⟨.loanMut ℓ ty₁, h3, by simp [mutLoansInAbsEntry]⟩
            have hc : 2 ≤ (A_o.entries.flatMap mutLoansInAbsEntry).count ℓ := by
              conv => rhs; rw [← List.take_append_drop (idx + 1) A_o.entries, List.flatMap_append, List.count_append]
              have := List.count_pos_iff.mpr hm1; have := List.count_pos_iff.mpr hm2; omega
            have hc_abs : 2 ≤ (Ω.abs.flatMap loansInAbs).count ℓ := by
              obtain ⟨q1, q2, hsp⟩ := List.append_of_mem hA
              have hsubA : (A_o.entries.flatMap mutLoansInAbsEntry).count ℓ ≤ (loansInAbs A_o).count ℓ := by
                dsimp only [loansInAbs]; clear hc hm1 hm2 htake; induction A_o.entries with | nil => simp | cons e es ih =>
                  cases e <;> simp only [List.flatMap_cons, List.count_append, loansInAbsEntry, mutLoansInAbsEntry] at ih ⊢ <;> omega
              rw [hsp, List.flatMap_append, List.flatMap_cons, List.count_append, List.count_append]; omega
            omega
        · have hmB : AbsProjEntry.loanMut ℓ₁ ty₁ ∈ B.entries := List.getElem?_mem hgetB
          rw [hBe, List.mem_append] at hmB
          rcases hmB with h1 | h2
          · obtain ⟨k, hlt_k, hget_k⟩ := List.mem_iff_getElem.mp h1
            exact ⟨A, hA, k, hid.symm, hpar.symm, hreg.symm, by simp [SymLoanTarget.read?, hfindA, hget_k], List.getElem_mem hlt_k, fun h => absurd h hao⟩
          · obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
            exact absurd h2 (fun hm' => ((hprops t.R_reg v_inner ty_in).2 _ (hpt ▸ hm')).2.1 ℓ₁ ty₁ rfl)
        · exact ⟨A, hA, idx₂, hid.symm, hpar.symm, hreg.symm, by simp [SymLoanTarget.read?, hfindA, hgetB], List.getElem?_mem hgetB, fun h => absurd h hao⟩
      | _ => simp [AbsProjEntry.loanVal?] at hread
  have hloan_back_sym : ∀ outerId₂ idx₂ ℓ₂ ty_in₂,
      (SymLoanTarget.absHole outerId₂ idx₂ .hole).read? Ω_fin = some (.loanMut ℓ₂ ty_in₂) →
      ∃ idx_o A_o', Ω.findAbs? outerId₂ = some A_o' ∧ A_o' ∈ Ω.abs ∧
        (SymLoanTarget.absHole outerId₂ idx_o .hole).read? Ω = some (.loanMut ℓ₂ ty_in₂) ∧
        (outerId₂ = outerId → ℓ₂ ≠ ℓ) := by
    intro outerId₂ idx₂ ℓ₂ ty_in₂ hr
    have hr' := hr; dsimp only [SymLoanTarget.read?] at hr'
    cases hfa : Ω_fin.findAbs? outerId₂ with | none => simp [hfa] at hr' | some B =>
      have hB := List.mem_of_find?_eq_some hfa
      have hBid := os_findAbs?_id hfa
      obtain ⟨A, hA, idx_o, hid, _, _, hread, _, hne⟩ := hloan_back B hB idx₂ ℓ₂ ty_in₂ (hBid ▸ hr)
      exact ⟨idx_o, A, sp_list_mem_find?_id hnd hA |> fun hf => hid.symm ▸ hBid ▸ hf, hA, hid ▸ hBid ▸ hread, fun h => hne (hid ▸ hBid ▸ h)⟩
  have hloanShr_back : ∀ ℓ' snap t_fin, findLoanShr? Ω_fin ℓ' = some t_fin → t_fin.isHoleTarget = true →
      t_fin.read? Ω_fin = some (.loanShr ℓ' snap) →
      ∃ t_old, findLoanShr? Ω ℓ' = some t_old ∧ t_old.isHoleTarget = true ∧
        t_old.read? Ω = some (.loanShr ℓ' snap) := by
    intro ℓ' snap t_fin hf ht hr
    have hex_old : ∃ t₀ sn₀, t₀.isHoleTarget = true ∧ t₀.read? Ω = some (.loanShr ℓ' sn₀) := by
      cases t_fin with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
      | symHole h_m =>
        obtain ⟨h₀, sn₀, hr₀⟩ := hsub.2.2.2.2.2.2.2.1 ℓ' ⟨h_m, snap, hr⟩
        exact ⟨.symHole h₀, sn₀, rfl, hr₀⟩
      | absHole aid k C_k =>
        dsimp only [SymReadTarget.read?] at hr
        cases hfa : Ω_fin.findAbs? aid with | none => simp [hfa] at hr | some B =>
          rw [hfa] at hr; cases hgetB : B.entries[k]? with | none => simp [hgetB] at hr | some eB =>
            rw [hgetB] at hr
            obtain ⟨A, hA, hid, _, _, _, hcase⟩ := habs_back B (List.mem_of_find?_eq_some hfa)
            have heA : eB ∈ A.entries := by
              have hmB : eB ∈ B.entries := List.getElem?_mem hgetB
              rcases hcase with ⟨_, rfl, hBe⟩ | ⟨p, hp, _, hBe⟩ | ⟨_, _, rfl⟩
              · rw [hBe, List.mem_append, List.mem_append] at hmB; rcases hmB with (h1 | h2) | h3
                · exact List.take_subset idx _ h1
                · exfalso; cases hv : eB.val? with | none => simp [hv] at hr | some v_e =>
                    rw [hv] at hr
                    cases eB with
                    | borrowMut ℓe ve => exact ((hprops _ v_inner ty_in).1 hok outerEs hve _ h2).1.1 ℓe ve rfl
                    | loanShr ℓe ve => exact ((hprops _ v_inner ty_in).1 hok outerEs hve _ h2).1.2 ℓe ve rfl
                    | borrowShr _ _ => simp [AbsProjEntry.val?] at hv; subst hv; cases C_k <;> simp [SymValCtx.extract?] at hr
                    | _ => simp [AbsProjEntry.val?] at hv
                · exact List.drop_subset (idx + 1) _ h3
              · rw [hBe, List.mem_append] at hmB; rcases hmB with h1 | h2
                · exact h1
                · exfalso; obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
                  cases eB with
                  | borrowMut ℓe ve =>
                    have ⟨_, hve_ig, _⟩ := sp_pipeEntries_borrowMut_nested isDag t.R_reg v_inner ty_in (hpt ▸ h2)
                    subst hve_ig; simp [AbsProjEntry.val?] at hr
                    cases C_k with | hole => simp [SymValCtx.extract?] at hr | borrowMut _ C' =>
                      simp only [SymValCtx.extract?] at hr; split at hr <;> try cases hr
                      cases C' <;> simp [SymValCtx.extract?] at hr
                    | _ => simp [SymValCtx.extract?] at hr
                  | loanShr ℓe ve => exact ((hprops t.R_reg v_inner ty_in).2 _ (hpt ▸ h2)).1.2 ℓe ve rfl
                  | borrowShr _ _ =>
                    simp [AbsProjEntry.val?] at hr; cases C_k <;> simp [SymValCtx.extract?] at hr
                  | _ => simp [AbsProjEntry.val?] at hr
              · exact hmB
            obtain ⟨k_A, _, hgetA⟩ := List.mem_iff_getElem.mp heA
            have hfaA := sp_list_mem_find?_id hnd hA
            exact ⟨.absHole A.id k_A C_k, snap, rfl, by simp [SymReadTarget.read?, hfaA, hgetA]; exact hr⟩
    obtain ⟨t₀, sn₀, ht₀, hr₀⟩ := hex_old
    obtain ⟨t_old, sn₁, hf_old, ht_old, hr_old⟩ := sp_findLoanShr_of_holeTarget_read ht₀ hr₀
    obtain ⟨t₂, hf₂, _, hr₂⟩ := hshr_pres ℓ' t_old sn₁ hf_old ht_old hr_old
    rw [hf] at hf₂; injection hf₂ with ht_eq; subst ht_eq
    rw [hr] at hr₂; injection hr₂ with hsn; injection hsn with _ hsn_eq; subst hsn_eq
    exact ⟨t_old, hf_old, ht_old, hr_old⟩
  have heval_fin_to_old : ∀ (extMap : Std.ExtTreeMap LLBC.Loan SymTy compare) {v τ a},
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω_fin.withGhostStaticLoans extMap) wit.vals_symB v τ a →
      EvalSymVal krate sc.opaqueAdts sc.ctx sc.sglobSig (Ω.withGhostStaticLoans extMap) wit.vals_symB v τ a := fun extMap {v τ a} hev => by
    refine cb_evalSymVal_congr_loanShr_pres ?_ (fun ℓ' ty' _ hs => ?_) (fun _ _ _ h => h) (fun _ _ _ h => h) hev
    · intro ℓ' t_f snap hf ht hr
      rw [SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ ht] at hf
      have hr' : t_f.read? Ω_fin = some (.loanShr ℓ' snap) := by
        cases t_f with
        | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
        | symHole h => cases h <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.withGhostStaticLoans, SymState.getLocal?, SymState.getAnon?] using hr
        | absHole _ _ _ => simpa [SymReadTarget.read?, SymState.withGhostStaticLoans, SymState.findAbs?] using hr
      obtain ⟨t_o, hf_o, ht_o, hr_o⟩ := hloanShr_back ℓ' snap t_f hf ht hr'
      refine ⟨t_o, (SymState.withGhostStaticLoans_findLoanShr?_isHoleTarget_iff _ _ _ ht_o).mpr hf_o, ht_o, ?_⟩
      cases t_o with
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht_o
      | symHole h => cases h <;> simpa [SymReadTarget.read?, SymHole.read?, SymState.withGhostStaticLoans, SymState.getLocal?, SymState.getAnon?] using hr_o
      | absHole _ _ _ => simpa [SymReadTarget.read?, SymState.withGhostStaticLoans, SymState.findAbs?] using hr_o
    · simpa [SymState.withGhostStaticLoans, SymState.getStaticLoan?, hstat_fin] using hs
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13⟩ := hwit_eq
  refine
    { placePin_eq := by subst r1; subst r7; subst r11; exact hsrCoh.placePin_eq
      anonApp_wf := fun u t_u hu => hsrCoh.anonApp_wf u t_u (hanonApp_sub u t_u (r6 ▸ hu))
      symB_ok := fun σ hσ => r2 ▸ hsrCoh.symB_ok σ (hsub.2.2.2.2.2.1 σ hσ)
      symB_slice_orig := fun σ el e hσ hg => r2 ▸ hsrCoh.symB_slice_orig σ el e (hsub.2.2.2.2.1 σ (.slice el) hσ) (r2 ▸ hg)
      complSyms_ok := fun σ hσ => by
        rw [r2]; rw [r13, List.mem_append] at hσ
        rcases hσ with h1 | h2
        · exact hsrCoh.complSyms_ok σ h1
        · have hc_v : v_inner.containsSymB σ = true := spComplSyms_mem_containsSymB h2
          exact hsrCoh.symB_ok σ (by
            cases h_bor with
            | localHole x C =>
              have hr := hbor; dsimp only [SymHole.read?] at hr
              cases hx : Ω.getLocal? x with | none => simp [hx] at hr | some s =>
                cases s with | dead _ => simp [hx] at hr | live v_x =>
                  rw [hx, SymValCtx.extract?_eq_some_iff] at hr
                  exact Or.inl ⟨x, v_x, hx, by rw [hr]; exact (mem_containsSymB_plug_iff C (.borrowMut ℓ v_inner) σ).mpr (Or.inr (by simpa [SymVal.containsSymB] using hc_v))⟩
            | anonHole u C =>
              have hr := hbor; dsimp only [SymHole.read?] at hr
              cases hu : Ω.getAnon? u with | none => simp [hu] at hr | some v_u =>
                rw [hu, SymValCtx.extract?_eq_some_iff] at hr
                exact Or.inr (Or.inl ⟨u, v_u, hu, by rw [hr]; exact (mem_containsSymB_plug_iff C (.borrowMut ℓ v_inner) σ).mpr (Or.inr (by simpa [SymVal.containsSymB] using hc_v))⟩))
      shrSnap_det := fun ℓ' snap τ₁ τ₂ a₁ a₂ t hf ht hr he1 he2 => by
        rw [r3, r12] at he1 he2
        obtain ⟨t_o, hf_o, ht_o, hr_o⟩ := hloanShr_back ℓ' snap t hf ht hr
        exact hsrCoh.shrSnap_det ℓ' snap τ₁ τ₂ a₁ a₂ t_o hf_o ht_o hr_o (heval_fin_to_old wit.extShrLoans he1) (heval_fin_to_old wit.extShrLoans he2)
      shrSnap_disjStat := fun ℓ' t snap hf ht hr => by
        rw [r12]
        obtain ⟨t_o, hf_o, ht_o, hr_o⟩ := hloanShr_back ℓ' snap t hf ht hr
        exact hsrCoh.shrSnap_disjStat ℓ' t_o snap hf_o ht_o hr_o
      innerOut_noAlias := fun A_out₂ hAo₂ idx₂ h_bor₂ ℓ₂ ty_in₂ v_in₂ hr_l hr_b hbt hcan B_out₂ hBo₂ ℓ₁ ty₁ hm_l hne P_t₂ hPt₂ hpA hpB r hr_reg τ hm_io => by
        rw [henv_orig]
        have hr_l' : (SymLoanTarget.absHole A_out₂.id idx₂ .hole).read? Ω_fin = some (.loanMut ℓ₂ ty_in₂) := hr_l
        obtain ⟨idx_o, A_o_old, hfa_o2, hAo_old, hr_l_old, _⟩ := hloan_back_sym A_out₂.id idx₂ ℓ₂ ty_in₂ hr_l'
        obtain ⟨h_old, hr_b_old, _⟩ := sp_back_redex_of_fin hloc_fin han_fin hbor hupd₁ hr_b hcan
        obtain ⟨B_old, hB_old, hidB, _, _, _, hcaseB⟩ := habs_back B_out₂ hBo₂
        have hm_l_old : .loanMut ℓ₁ ty₁ ∈ B_old.entries := by
          rcases hcaseB with ⟨_, rfl, hBe⟩ | ⟨p, hp, _, hBe⟩ | ⟨_, _, rfl⟩
          · rw [hBe, List.mem_append, List.mem_append] at hm_l; rcases hm_l with (h1 | h2) | h3
            · exact List.take_subset idx _ h1
            · exact absurd h2 (fun hm' => ((hprops _ v_inner ty_in).1 hok outerEs hve _ hm').2.1 hnoloan_vin ℓ₁ ty₁ rfl)
            · exact List.drop_subset (idx + 1) _ h3
          · rw [hBe, List.mem_append] at hm_l; rcases hm_l with h1 | h2
            · exact h1
            · obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
              exact absurd h2 (fun hm' => ((hprops t.R_reg v_inner ty_in).2 _ (hpt ▸ hm')).2.1 ℓ₁ ty₁ rfl)
          · exact hm_l
        obtain ⟨P_old, hP_old, hidP, hparP, hregP, _, _⟩ := habs_back P_t₂ hPt₂
        have hm_io_old : (env_exec.innerOrigin ℓ₁, r, τ) ∈ wit.ectx.innerOut P_old.id := by
          rw [r9, hectxs, hidP] at hm_io; dsimp only [dagSplitPending_ectx_removeInner] at hm_io
          split at hm_io; exact (List.mem_filter.mp hm_io).1; exact hm_io
        exact hsrCoh.innerOut_noAlias A_o_old hAo_old idx_o h_old ℓ₂ ty_in₂ v_in₂
          (by simpa [os_findAbs?_id hfa_o2] using hr_l_old) hr_b_old hbt hcan B_old hB_old ℓ₁ ty₁ hm_l_old hne
          P_old hP_old (by rw [os_findAbs?_id hfa_o2, ← hidP]; exact hpA) (by rw [← hidB, ← hidP]; exact hpB)
          r (hregP ▸ hr_reg) τ hm_io_old
      symHoleBorrowMut_origin_inj := fun h₁ h₂ ℓ₁ ℓ₂ v₁ v₂ hr1 hr2 hne => by
        rw [henv_orig]
        obtain ⟨h1_old, v1_old, hr1_old⟩ := sp_back_borrowMut_loan_of_fin hloc_fin han_fin hbor hupd₁ hr1
        obtain ⟨h2_old, v2_old, hr2_old⟩ := sp_back_borrowMut_loan_of_fin hloc_fin han_fin hbor hupd₁ hr2
        exact hsrCoh.symHoleBorrowMut_origin_inj h1_old h2_old ℓ₁ ℓ₂ v1_old v2_old hr1_old hr2_old hne
      innerOut_childFresh := fun outerId₂ idx₂ ℓ₂ ty_in₂ A_out₂ hr_l hfa₂ P₂ hP₂ hp r τ hm_io => by
        rw [henv_orig]
        obtain ⟨idx_o, A_o_old, hfa_old, _, hr_old, _⟩ := hloan_back_sym outerId₂ idx₂ ℓ₂ ty_in₂ hr_l
        obtain ⟨P_old, hP_old, hidP, _, _, _, _⟩ := habs_back P₂ hP₂
        have hAo_back : ∃ B_old, B_old ∈ Ω.abs ∧ B_old.id = A_out₂.id ∧ B_old.regions = A_out₂.regions := by
          obtain ⟨B_old, hB_old, hid, _, hreg, _, _⟩ := habs_back A_out₂ (List.mem_of_find?_eq_some hfa₂)
          exact ⟨B_old, hB_old, hid.symm, hreg.symm⟩
        obtain ⟨B_old, hBo, hidB, hregB⟩ := hAo_back
        have hB_eq : B_old = A_o_old := by
          have h1 := sp_list_mem_find?_id hnd hBo; rw [← hidB, os_findAbs?_id hfa₂, hfa_old] at h1; cases h1; rfl
        subst hB_eq
        have hm_io_old : (env_exec.innerOrigin ℓ₂, r, τ) ∈ wit.ectx.innerOut P_old.id := by
          rw [r9, hectxs, hidP] at hm_io; dsimp only [dagSplitPending_ectx_removeInner] at hm_io
          split at hm_io; exact (List.mem_filter.mp hm_io).1; exact hm_io
        rw [← hregB]
        exact hsrCoh.innerOut_childFresh outerId₂ idx_o ℓ₂ ty_in₂ B_old hr_old hfa_old P_old hP_old
          (hidP ▸ hp) r τ hm_io_old
      splitPending_redex_coh := fun outerId₂ idx₂ h_bor₂ ℓ₂ ty_in₂ v_in₂ hr_l₂ hr_b₂ hbt₂ hcan₂ hok₂ => by
        obtain ⟨idx_o, _, _, _, hr_l_old, _⟩ := hloan_back_sym outerId₂ idx₂ ℓ₂ ty_in₂ hr_l₂
        obtain ⟨h_old, hr_b_old, hloc_eq, hloc_case, han_case⟩ := sp_back_redex_of_fin hloc_fin han_fin hbor hupd₁ hr_b₂ hcan₂
        have hcoh_old := hsrCoh.splitPending_redex_coh outerId₂ idx_o h_old ℓ₂ ty_in₂ v_in₂ hr_l_old hr_b_old hbt₂ hcan₂ hok₂
        subst r1; subst r2; subst r3; subst r4; subst r5; subst r6; subst r7; subst r8; subst r9; subst r10; subst r11; subst r12
        rcases hcoh_old with ⟨c1, c2, c3, c_bs, c4, c5, c6, c7, c8, c9, c10, c11⟩
        refine ⟨c1, c2, c3, c_bs, c4, c5, ⟨?_, ?_, c6.2.2⟩, ?_, c8, ?_, ?_, ?_, ?_⟩
        · intro x C τ_x hx htx
          obtain ⟨C_old, h_eq, _, _, hc_iff⟩ := hloc_case x C hx
          exact (hc_iff krate ty_in₂ τ_x).mp (c6.1 x C_old τ_x h_eq htx)
        · intro u C τ_u hu htu
          obtain ⟨C_old, h_eq, _, _, hc_iff⟩ := han_case u C hu
          exact (hc_iff krate ty_in₂ τ_u).mp (c6.2.1 u C_old τ_u h_eq htu)
        · intro hbr
          have hbr_old : h_old.isLocal = true ∨ ∃ u C, h_old = .anonHole u C ∧ (wit.anonApp? u).isSome = true := by
            rcases hbr with hl | ⟨u, C, rfl, ha⟩
            · exact Or.inl (hloc_eq ▸ hl)
            · obtain ⟨C_old, rfl, _⟩ := han_case u C rfl
              right; refine ⟨u, C_old, rfl, ?_⟩
              cases h1 : anonApp?' u with | none => simp [h1] at ha | some t_u => simp [hanonApp_sub u t_u h1]
          have h6 := c7 hbr_old
          refine ⟨fun u C hu hau hne => ?_, h6.2.1, fun hk => ?_⟩
          · obtain ⟨C_old, h_eq, hhol, hbox, _⟩ := han_case u C hu
            have hau_old : (wit.anonApp? u).isSome = true := by
              cases h1 : anonApp?' u with | none => simp [h1] at hau | some t_u => simp [hanonApp_sub u t_u h1]
            exact hbox ▸ h6.1 u C_old h_eq hau_old (fun he => hne (hhol.mp he))
          · have hf := h6.2.2 hk
            refine ⟨hf.1, hf.2.1, hf.2.2.1, fun a hev => ?_, hf.2.2.2.2.1, fun σ τ_s e hm hb hg => ?_⟩
            · refine hf.2.2.2.1 a (sp_evalSymVal_fin_congr (fun ℓ' t_f snap hff htf hrf => ?_)
                hstat_fin.symm (fun _ _ _ h => by rw [← henv_vals]; exact h) (fun _ _ _ h => by rw [← henv_vals]; exact h) hev)
              exact hloanShr_back ℓ' snap t_f hff htf hrf
            · have he_old := hf.2.2.2.2.2 σ τ_s e hm hb hg
              refine ⟨he_old.1, fun a_e hev_e => ?_, he_old.2.2.1, fun s τ₀ hs => by rw [henv_vals]; exact he_old.2.2.2 s τ₀ hs⟩
              exact he_old.2.1 a_e (heval_fin_to_old wit.extShrLoans hev_e)
        · simpa [henv_orig] using c9
        · intro r hgb
          have h10 := c10 r hgb
          refine ⟨h10.1, h10.2.1, fun σ_in ty_s hm hc => by
            have h10s := h10.2.2.1 σ_in ty_s hm hc
            exact ⟨h10s.1, h10s.2.1, h10s.2.2.1, h10s.2.2.2.1, h10s.2.2.2.2.1, h10s.2.2.2.2.2.1,
              by simpa [henv_orig] using h10s.2.2.2.2.2.2⟩, ?_, h10.2.2.2.2⟩
          intro ⟨ℓ_in, ty', j, hsp, hnone⟩
          obtain ⟨hAct, γ_w, hcell, htk⟩ := h10.2.2.2.1 ⟨ℓ_in, ty', j, hsp, by simpa [henv_orig] using hnone⟩
          refine ⟨fun P hP hpar hr_P => ?_, γ_w, ?_, ?_⟩
          · obtain ⟨A_p, hAp, hidp, hparp, hregp, _, _⟩ := habs_back P hP
            have hA_act := hAct A_p hAp (hparp ▸ hpar) (hregp ▸ hr_P)
            rw [← hidp, hectxs]; exact hA_act
          · rw [hectxs, henv_orig]; exact hcell
          · simpa [henv_orig] using htk
        · simpa [henv_orig] using c11.1
        · intro P hP hcP hpar ℓ_in ty' hsp htb
          obtain ⟨A_p, hAp, hidp, _, _, hcanp, hcaseP⟩ := habs_back P hP
          have hpar_o : outerId₂ ∈ A_p.parents := hidp ▸ hpar
          have hcAp : A_p.canEnd = true := hcanp.symm.trans hcP
          have h1 := c11.2 A_p hAp hcAp hpar_o ℓ_in ty' hsp htb
          refine ⟨fun ℓ₁ v₁ ty₁ hm₁ htb₁ hne => ?_, fun r τ hr_ne hcon hgb ⟨C₀, hC₀, hpar0, hreg0⟩ => ?_⟩
          · rcases hcaseP with ⟨_, rfl, hPe⟩ | ⟨p, hp, _, hPe⟩ | ⟨_, _, rfl⟩
            · rw [hPe, List.mem_append, List.mem_append] at hm₁; rcases hm₁ with (h_a | h_b) | h_c
              · simpa [henv_orig] using h1.1 ℓ₁ v₁ ty₁ (List.take_subset idx _ h_a) htb₁ hne
              · exact absurd h_b (sp_outerEs_no_borrowMut isDag (ts.flatMap SplitPendingTarget.R_reg) v_inner ty_in hok hve ℓ₁ v₁)
              · simpa [henv_orig] using h1.1 ℓ₁ v₁ ty₁ (List.drop_subset (idx + 1) _ h_c) htb₁ hne
            · rw [hPe, List.mem_append] at hm₁; rcases hm₁ with h_a | h_b
              · simpa [henv_orig] using h1.1 ℓ₁ v₁ ty₁ h_a htb₁ hne
              · obtain ⟨t, _, _, hpt⟩ := hpipes_ts.2 p hp
                have ⟨_, _, hsp₁⟩ := sp_pipeEntries_borrowMut_nested isDag t.R_reg v_inner ty_in (hpt ▸ h_b)
                obtain ⟨C₁, w₁, hw₁⟩ := sp_nestedBorrowMutAt_plug hsp₁
                obtain ⟨C₂, w₂, hw₂⟩ := sp_nestedBorrowMutAt_plug hsp
                have hr₁ : (h_bor.comp (.borrowMut ℓ C₁)).read? Ω = some (.borrowMut ℓ₁ w₁) := by
                  have := SymHole.read?_comp_eq h_bor (.borrowMut ℓ C₁) Ω hbor
                  simpa [SymValCtx.extract?, hw₁] using this
                have hr₂ : (h_old.comp (.borrowMut ℓ₂ C₂)).read? Ω = some (.borrowMut ℓ_in w₂) := by
                  have := SymHole.read?_comp_eq h_old (.borrowMut ℓ₂ C₂) Ω hr_b_old
                  simpa [SymValCtx.extract?, hw₂] using this
                rw [henv_orig]
                exact hsrCoh.symHoleBorrowMut_origin_inj (h_bor.comp (.borrowMut ℓ C₁)) (h_old.comp (.borrowMut ℓ₂ C₂)) ℓ₁ ℓ_in w₁ w₂ hr₁ hr₂ hne
            · simpa [henv_orig] using h1.1 ℓ₁ v₁ ty₁ hm₁ htb₁ hne
          · obtain ⟨C_o0, hCo0, hid0, hpar0', hreg0', _, _⟩ := habs_back C₀ hC₀
            obtain ⟨C_t, hCt, hpar_t, hreg_t, hm_in, hex_in⟩ := h1.2 r τ hr_ne hcon hgb ⟨C_o0, hCo0, hid0 ▸ hidp ▸ hpar0' ▸ hpar0, hreg0' ▸ hreg0⟩
            obtain ⟨B_t, hBt, hidBt, hparBt, hregBt, _, _⟩ := habs_fwd C_t hCt
            refine ⟨B_t, hBt, hparBt.symm ▸ hidBt ▸ hidp ▸ hpar_t, hregBt.symm ▸ hreg_t, ?_, ?_⟩
            · rw [hectxs, hidBt]; simpa [henv_orig] using hm_in
            · intro τ₀ hm₀; rw [hectxs, hidBt] at hm₀; exact hex_in τ₀ (by simpa [henv_orig] using hm₀) }

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_hooks_eqUpToRegions_symm : ∀ {τ₁ τ₂ : SymTy},
    τ₁.eqUpToRegions τ₂ = true → τ₂.eqUpToRegions τ₁ = true := by
  have htr : ∀ (r₁ r₂ : SymTraitRef), r₁.eqUpToRegions r₂ = true → r₂.eqUpToRegions r₁ = true := by
    intro r₁; induction r₁ using SymTraitRef.ind with
    | clause _ | selfId =>
      intro r₂ h; cases r₂ <;> rw [SymTraitRef.eqUpToRegions.eq_def] at h ⊢ <;>
        first | exact False.elim (Bool.false_ne_true h) | exact Eq.symm (beq_iff_eq.mp h) ▸ rfl | exact h
    | parentClause b pid ih | itemClause b aid pid ih =>
      intro r₂ h; cases r₂ <;> try (rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h)
      · rw [SymTraitRef.eqUpToRegions.eq_def] at h ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
        exact ⟨ih _ h.1, h.2.symm⟩
    | traitImpl id rs ts cs trs iht ihr =>
      intro r₂ h; cases r₂ with
      | traitImpl id₂ rs₂ ts₂ cs₂ trs₂ =>
        rw [SymTraitRef.eqUpToRegions.eq_def] at h ⊢
        simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
        refine ⟨⟨⟨⟨h.1.1.1.1.symm, h.1.1.1.2.symm⟩, ?_⟩, h.1.2.symm⟩, ?_⟩
        · obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1.1.2
          rw [SymTy.eqUpToRegionsList_iff_zip]; refine ⟨hl.symm, fun (y, x) hyx => ?_⟩
          have hxy : (x, y) ∈ ts.zip ts₂ := by
            clear h iht ihr hl; induction ts generalizing ts₂ with
            | nil => cases ts₂ <;> cases hyx
            | cons a as iha => cases ts₂ with | nil => cases hyx | cons b bs =>
              simp only [List.zip_cons_cons, List.mem_cons] at hyx ⊢
              rcases hyx with ⟨rfl, rfl⟩ | htl; exact Or.inl rfl; exact Or.inr (iha htl)
          exact sp_hooks_eqUpToRegions_symm (hz (x, y) hxy)
        · obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h.2
          rw [SymTraitRef.eqUpToRegionsList_iff_zip]; refine ⟨hl.symm, fun (y, x) hyx => ?_⟩
          have hxy : (x, y) ∈ trs.zip trs₂ := by
            clear h iht ihr hl; induction trs generalizing trs₂ with
            | nil => cases trs₂ <;> cases hyx
            | cons a as iha => cases trs₂ with | nil => cases hyx | cons b bs =>
              simp only [List.zip_cons_cons, List.mem_cons] at hyx ⊢
              rcases hyx with ⟨rfl, rfl⟩ | htl; exact Or.inl rfl; exact Or.inr (iha htl)
          exact ihr x (List.of_mem_zip hxy).1 y (hz (x, y) hxy)
      | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h
    | builtinOrAuto tid aTys _ =>
      intro r₂ h; cases r₂ with
      | builtinOrAuto tid₂ aTys₂ =>
        rw [SymTraitRef.eqUpToRegions.eq_def] at h ⊢
        simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
        refine ⟨h.1.symm, ?_⟩
        obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsAssoc_iff_zip.mp h.2
        rw [SymTraitRef.eqUpToRegionsAssoc_iff_zip]; refine ⟨hl.symm, fun (q, p) hqp => ?_⟩
        have hpq : (p, q) ∈ aTys.zip aTys₂ := by
          clear h hl; induction aTys generalizing aTys₂ with
          | nil => cases aTys₂ <;> cases hqp
          | cons a as iha => cases aTys₂ with | nil => cases hqp | cons b bs =>
            simp only [List.zip_cons_cons, List.mem_cons] at hqp ⊢
            rcases hqp with ⟨rfl, rfl⟩ | htl; exact Or.inl rfl; exact Or.inr (iha htl)
        have h1 := hz (p, q) hpq; simp only [Bool.and_eq_true, beq_iff_eq] at h1 ⊢
        exact ⟨h1.1.symm, sp_hooks_eqUpToRegions_symm h1.2⟩
      | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h
  intro τ₁; induction τ₁ using SymTy.ind with
  | scalar _ | rawPtr _ _ | fnDef _ _ | typeVar _ | never =>
    intro τ₂ h; cases τ₂ <;> rw [SymTy.eqUpToRegions.eq_def] at h ⊢ <;>
      first | exact False.elim (Bool.false_ne_true h) | (simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢; first | exact ⟨h.1.symm, h.2.symm⟩ | exact h.symm | exact h)
  | box _ ih | array _ _ ih | slice _ ih | pattern _ _ ih =>
    intro τ₂ h; cases τ₂ <;> try (rw [SymTy.eqUpToRegions.eq_def] at h; cases h)
    · rw [SymTy.eqUpToRegions.eq_def] at h ⊢
      try (simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢; exact ⟨ih h.1, h.2.symm⟩)
      try exact ih h
  | ref _ _ _ ih =>
    intro τ₂ h; cases τ₂ with | ref _ _ _ =>
      rw [SymTy.eqUpToRegions.eq_def] at h ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨h.1.symm, ih h.2⟩
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | fnPtr ins out ihi iho =>
    intro τ₂ h; cases τ₂ with | fnPtr ins₂ out₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h ⊢; simp only [Bool.and_eq_true] at h ⊢
      obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1
      refine ⟨SymTy.eqUpToRegionsList_iff_zip.mpr ⟨hl.symm, fun (y, x) hyx => ?_⟩, iho out₂ h.2⟩
      have hxy : (x, y) ∈ ins.zip ins₂ := by
        clear h iho ihi hl; induction ins generalizing ins₂ with
        | nil => cases ins₂ <;> cases hyx
        | cons a as iha => cases ins₂ with | nil => cases hyx | cons b bs =>
          simp only [List.zip_cons_cons, List.mem_cons] at hyx ⊢
          rcases hyx with ⟨rfl, rfl⟩ | htl; exact Or.inl rfl; exact Or.inr (iha htl)
      exact ihi x (List.of_mem_zip hxy).1 y (hz (x, y) hxy)
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | tuple elems ih =>
    intro τ₂ h; cases τ₂ with | tuple elems₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h ⊢
      obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h
      exact SymTy.eqUpToRegionsList_iff_zip.mpr ⟨hl.symm, fun (y, x) hyx => by
        have hxy : (x, y) ∈ elems.zip elems₂ := by
          clear h ih hl; induction elems generalizing elems₂ with
          | nil => cases elems₂ <;> cases hyx
          | cons a as iha => cases elems₂ with | nil => cases hyx | cons b bs =>
            simp only [List.zip_cons_cons, List.mem_cons] at hyx ⊢
            rcases hyx with ⟨rfl, rfl⟩ | htl; exact Or.inl rfl; exact Or.inr (iha htl)
        exact ih x (List.of_mem_zip hxy).1 y (hz (x, y) hxy)⟩
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | adt id rs ts cs trs iht =>
    intro τ₂ h; cases τ₂ with | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
      refine ⟨⟨⟨⟨h.1.1.1.1.symm, h.1.1.1.2.symm⟩, ?_⟩, h.1.2.symm⟩, ?_⟩
      · obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1.1.2
        rw [SymTy.eqUpToRegionsList_iff_zip]; refine ⟨hl.symm, fun (y, x) hyx => ?_⟩
        have hxy : (x, y) ∈ ts.zip ts₂ := by
          clear h iht hl; induction ts generalizing ts₂ with
          | nil => cases ts₂ <;> cases hyx
          | cons a as iha => cases ts₂ with | nil => cases hyx | cons b bs =>
            simp only [List.zip_cons_cons, List.mem_cons] at hyx ⊢
            rcases hyx with ⟨rfl, rfl⟩ | htl; exact Or.inl rfl; exact Or.inr (iha htl)
        exact iht x (List.of_mem_zip hxy).1 y (hz (x, y) hxy)
      · obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h.2
        rw [SymTraitRef.eqUpToRegionsList_iff_zip]; refine ⟨hl.symm, fun (y, x) hyx => ?_⟩
        have hxy : (x, y) ∈ trs.zip trs₂ := by
          clear h iht hl; induction trs generalizing trs₂ with
          | nil => cases trs₂ <;> cases hyx
          | cons a as iha => cases trs₂ with | nil => cases hyx | cons b bs =>
            simp only [List.zip_cons_cons, List.mem_cons] at hyx ⊢
            rcases hyx with ⟨rfl, rfl⟩ | htl; exact Or.inl rfl; exact Or.inr (iha htl)
        exact htr x y (hz (x, y) hxy)
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | traitType tr aid =>
    intro τ₂ h; cases τ₂ with | traitType tr₂ aid₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
      exact ⟨htr tr tr₂ h.1, h.2.symm⟩
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
termination_by τ₁ => sizeOf τ₁

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_hooks_eqUpToRegions_trans : ∀ {τ₁ τ₂ τ₃ : SymTy},
    τ₁.eqUpToRegions τ₂ = true → τ₂.eqUpToRegions τ₃ = true → τ₁.eqUpToRegions τ₃ = true := by
  have htr : ∀ (r₁ r₂ r₃ : SymTraitRef),
      r₁.eqUpToRegions r₂ = true → r₂.eqUpToRegions r₃ = true → r₁.eqUpToRegions r₃ = true := by
    intro r₁; induction r₁ using SymTraitRef.ind with
    | clause _ | selfId =>
      intro r₂ r₃ h1 h2; cases r₂ <;> rw [SymTraitRef.eqUpToRegions.eq_def] at h1 <;>
        try exact False.elim (Bool.false_ne_true h1)
      all_goals (cases r₃ <;> rw [SymTraitRef.eqUpToRegions.eq_def] at h2 ⊢ <;>
        first | exact False.elim (Bool.false_ne_true h2) | (simp only [beq_iff_eq] at h1 h2 ⊢; exact h1.trans h2) | exact trivial)
    | parentClause b pid ih | itemClause b aid pid ih =>
      intro r₂ r₃ h1 h2; cases r₂ <;> rw [SymTraitRef.eqUpToRegions.eq_def] at h1 <;>
        try exact False.elim (Bool.false_ne_true h1)
      all_goals (cases r₃ <;> rw [SymTraitRef.eqUpToRegions.eq_def] at h2 ⊢ <;>
        try exact False.elim (Bool.false_ne_true h2))
      all_goals (simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢; exact ⟨ih _ _ h1.1 h2.1, h1.2.trans h2.2⟩)
    | traitImpl id rs ts cs trs iht ihr =>
      intro r₂ r₃ h1 h2; cases r₂ with | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h1; cases h1
      | traitImpl id₂ rs₂ ts₂ cs₂ trs₂ => cases r₃ with | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h2; cases h2
        | traitImpl id₃ rs₃ ts₃ cs₃ trs₃ =>
          rw [SymTraitRef.eqUpToRegions.eq_def] at h1 h2 ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
          refine ⟨⟨⟨⟨h1.1.1.1.1.trans h2.1.1.1.1, h1.1.1.1.2.trans h2.1.1.1.2⟩, ?_⟩, h1.1.2.trans h2.1.2⟩, ?_⟩
          · obtain ⟨hl1, hz1⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h1.1.1.2
            obtain ⟨hl2, hz2⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h2.1.1.2
            rw [SymTy.eqUpToRegionsList_iff_zip]; refine ⟨hl1.trans hl2, fun (x, z) hxz => ?_⟩
            clear h1 h2 iht ihr
            induction ts generalizing ts₂ ts₃ with
            | nil => cases ts₂ <;> cases ts₃ <;> cases hxz
            | cons a as iha => cases ts₂ with | nil => simp at hl1 | cons b bs => cases ts₃ with | nil => simp at hl2 | cons c cs' =>
              simp only [List.zip_cons_cons, List.mem_cons] at hxz
              rcases hxz with ⟨rfl, rfl⟩ | htl
              · exact sp_hooks_eqUpToRegions_trans (hz1 (x, b) (.head _)) (hz2 (b, z) (.head _))
              · exact iha (Nat.succ.inj hl1) (fun q hq => hz1 q (.tail _ hq)) (Nat.succ.inj hl2) (fun q hq => hz2 q (.tail _ hq)) htl
          · obtain ⟨hl1, hz1⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h1.2
            obtain ⟨hl2, hz2⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h2.2
            rw [SymTraitRef.eqUpToRegionsList_iff_zip]; refine ⟨hl1.trans hl2, fun (x, z) hxz => ?_⟩
            clear h1 h2 iht
            induction trs generalizing trs₂ trs₃ with
            | nil => cases trs₂ <;> cases trs₃ <;> cases hxz
            | cons a as iha => cases trs₂ with | nil => simp at hl1 | cons b bs => cases trs₃ with | nil => simp at hl2 | cons c cs' =>
              simp only [List.zip_cons_cons, List.mem_cons] at hxz
              rcases hxz with ⟨rfl, rfl⟩ | htl
              · exact ihr x (.head _) b z (hz1 (x, b) (.head _)) (hz2 (b, z) (.head _))
              · exact iha (fun q hq => ihr q (.tail _ hq)) (Nat.succ.inj hl1) (fun q hq => hz1 q (.tail _ hq)) (Nat.succ.inj hl2) (fun q hq => hz2 q (.tail _ hq)) htl
    | builtinOrAuto tid aTys _ =>
      intro r₂ r₃ h1 h2; cases r₂ with | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h1; cases h1
      | builtinOrAuto tid₂ aTys₂ => cases r₃ with | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h2; cases h2
        | builtinOrAuto tid₃ aTys₃ =>
          rw [SymTraitRef.eqUpToRegions.eq_def] at h1 h2 ⊢; simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
          refine ⟨h1.1.trans h2.1, ?_⟩
          obtain ⟨hl1, hz1⟩ := SymTraitRef.eqUpToRegionsAssoc_iff_zip.mp h1.2
          obtain ⟨hl2, hz2⟩ := SymTraitRef.eqUpToRegionsAssoc_iff_zip.mp h2.2
          rw [SymTraitRef.eqUpToRegionsAssoc_iff_zip]; refine ⟨hl1.trans hl2, fun (p, r) hpr => ?_⟩
          clear h1 h2
          induction aTys generalizing aTys₂ aTys₃ with
          | nil => cases aTys₂ <;> cases aTys₃ <;> cases hpr
          | cons a as iha => cases aTys₂ with | nil => simp at hl1 | cons b bs => cases aTys₃ with | nil => simp at hl2 | cons c cs' =>
            simp only [List.zip_cons_cons, List.mem_cons] at hpr
            rcases hpr with ⟨rfl, rfl⟩ | htl
            · have ha1 := hz1 (p, b) (.head _); have ha2 := hz2 (b, r) (.head _)
              simp only [Bool.and_eq_true, beq_iff_eq] at ha1 ha2 ⊢
              exact ⟨ha1.1.trans ha2.1, sp_hooks_eqUpToRegions_trans ha1.2 ha2.2⟩
            · exact iha (Nat.succ.inj hl1) (fun q hq => hz1 q (.tail _ hq)) (Nat.succ.inj hl2) (fun q hq => hz2 q (.tail _ hq)) htl
  intro τ₁; induction τ₁ using SymTy.ind with
  | scalar _ | rawPtr _ _ | fnDef _ _ | typeVar _ | never =>
    intro τ₂ τ₃ h1 h2; cases τ₂ <;> rw [SymTy.eqUpToRegions.eq_def] at h1 <;>
      try exact False.elim (Bool.false_ne_true h1)
    all_goals (cases τ₃ <;> rw [SymTy.eqUpToRegions.eq_def] at h2 ⊢ <;>
      try exact False.elim (Bool.false_ne_true h2))
    all_goals (simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢; first | exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩ | exact h1.trans h2 | exact trivial)
  | box _ ih | array _ _ ih | slice _ ih | pattern _ _ ih =>
    intro τ₂ τ₃ h1 h2; cases τ₂ <;> rw [SymTy.eqUpToRegions.eq_def] at h1 <;>
      try exact False.elim (Bool.false_ne_true h1)
    all_goals (cases τ₃ <;> rw [SymTy.eqUpToRegions.eq_def] at h2 ⊢ <;>
      try exact False.elim (Bool.false_ne_true h2))
    all_goals (try (simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢; exact ⟨ih h1.1 h2.1, h1.2.trans h2.2⟩); try exact ih h1 h2)
  | ref _ _ _ ih =>
    intro τ₂ τ₃ h1 h2; cases τ₂ <;> rw [SymTy.eqUpToRegions.eq_def] at h1 <;>
      try exact False.elim (Bool.false_ne_true h1)
    cases τ₃ <;> rw [SymTy.eqUpToRegions.eq_def] at h2 ⊢ <;>
      try exact False.elim (Bool.false_ne_true h2)
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢; exact ⟨h1.1.trans h2.1, ih h1.2 h2.2⟩
  | fnPtr ins out ihi iho =>
    intro τ₂ τ₃ h1 h2; cases τ₂ <;> rw [SymTy.eqUpToRegions.eq_def] at h1 <;> try exact False.elim (Bool.false_ne_true h1)
    rename_i ins₂ out₂; cases τ₃ <;> rw [SymTy.eqUpToRegions.eq_def] at h2 <;> try exact False.elim (Bool.false_ne_true h2)
    rename_i ins₃ out₃; rw [SymTy.eqUpToRegions.eq_def]; simp only [Bool.and_eq_true] at h1 h2 ⊢
    refine ⟨?_, iho out₂ out₃ h1.2 h2.2⟩
    obtain ⟨hl1, hz1⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h1.1
    obtain ⟨hl2, hz2⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h2.1
    rw [SymTy.eqUpToRegionsList_iff_zip]; refine ⟨hl1.trans hl2, fun (x, z) hxz => ?_⟩
    clear h1 h2 iho
    induction ins generalizing ins₂ ins₃ with
    | nil => cases ins₂ <;> cases ins₃ <;> cases hxz
    | cons a as iha => cases ins₂ with | nil => simp at hl1 | cons b bs => cases ins₃ with | nil => simp at hl2 | cons c cs' =>
      simp only [List.zip_cons_cons, List.mem_cons] at hxz
      rcases hxz with ⟨rfl, rfl⟩ | htl
      · exact ihi x (.head _) b z (hz1 (x, b) (.head _)) (hz2 (b, z) (.head _))
      · exact iha (fun q hq => ihi q (.tail _ hq)) (Nat.succ.inj hl1) (fun q hq => hz1 q (.tail _ hq)) (Nat.succ.inj hl2) (fun q hq => hz2 q (.tail _ hq)) htl
  | tuple elems ih =>
    intro τ₂ τ₃ h1 h2; cases τ₂ <;> rw [SymTy.eqUpToRegions.eq_def] at h1 <;> try exact False.elim (Bool.false_ne_true h1)
    rename_i elems₂; cases τ₃ <;> rw [SymTy.eqUpToRegions.eq_def] at h2 <;> try exact False.elim (Bool.false_ne_true h2)
    rename_i elems₃; rw [SymTy.eqUpToRegions.eq_def]
    obtain ⟨hl1, hz1⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h1
    obtain ⟨hl2, hz2⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h2
    rw [SymTy.eqUpToRegionsList_iff_zip]; refine ⟨hl1.trans hl2, fun (x, z) hxz => ?_⟩
    clear h1 h2
    induction elems generalizing elems₂ elems₃ with
    | nil => cases elems₂ <;> cases elems₃ <;> cases hxz
    | cons a as iha => cases elems₂ with | nil => simp at hl1 | cons b bs => cases elems₃ with | nil => simp at hl2 | cons c cs' =>
      simp only [List.zip_cons_cons, List.mem_cons] at hxz
      rcases hxz with ⟨rfl, rfl⟩ | htl
      · exact ih x (.head _) b z (hz1 (x, b) (.head _)) (hz2 (b, z) (.head _))
      · exact iha (fun q hq => ih q (.tail _ hq)) (Nat.succ.inj hl1) (fun q hq => hz1 q (.tail _ hq)) (Nat.succ.inj hl2) (fun q hq => hz2 q (.tail _ hq)) htl
  | adt id rs ts cs trs iht =>
    intro τ₂ τ₃ h1 h2; cases τ₂ <;> rw [SymTy.eqUpToRegions.eq_def] at h1 <;> try exact False.elim (Bool.false_ne_true h1)
    rename_i id₂ rs₂ ts₂ cs₂ trs₂; cases τ₃ <;> rw [SymTy.eqUpToRegions.eq_def] at h2 <;> try exact False.elim (Bool.false_ne_true h2)
    rename_i id₃ rs₃ ts₃ cs₃ trs₃; rw [SymTy.eqUpToRegions.eq_def]
    simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    refine ⟨⟨⟨⟨h1.1.1.1.1.trans h2.1.1.1.1, h1.1.1.1.2.trans h2.1.1.1.2⟩, ?_⟩, h1.1.2.trans h2.1.2⟩, ?_⟩
    · obtain ⟨hl1, hz1⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h1.1.1.2
      obtain ⟨hl2, hz2⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h2.1.1.2
      rw [SymTy.eqUpToRegionsList_iff_zip]; refine ⟨hl1.trans hl2, fun (x, z) hxz => ?_⟩
      clear h1 h2
      induction ts generalizing ts₂ ts₃ with
      | nil => cases ts₂ <;> cases ts₃ <;> cases hxz
      | cons a as iha => cases ts₂ with | nil => simp at hl1 | cons b bs => cases ts₃ with | nil => simp at hl2 | cons c cs' =>
        simp only [List.zip_cons_cons, List.mem_cons] at hxz
        rcases hxz with ⟨rfl, rfl⟩ | htl
        · exact iht x (.head _) b z (hz1 (x, b) (.head _)) (hz2 (b, z) (.head _))
        · exact iha (fun q hq => iht q (.tail _ hq)) (Nat.succ.inj hl1) (fun q hq => hz1 q (.tail _ hq)) (Nat.succ.inj hl2) (fun q hq => hz2 q (.tail _ hq)) htl
    · obtain ⟨hl1, hz1⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h1.2
      obtain ⟨hl2, hz2⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h2.2
      rw [SymTraitRef.eqUpToRegionsList_iff_zip]; refine ⟨hl1.trans hl2, fun (x, z) hxz => ?_⟩
      clear h1 h2 iht
      induction trs generalizing trs₂ trs₃ with
      | nil => cases trs₂ <;> cases trs₃ <;> cases hxz
      | cons a as iha => cases trs₂ with | nil => simp at hl1 | cons b bs => cases trs₃ with | nil => simp at hl2 | cons c cs' =>
        simp only [List.zip_cons_cons, List.mem_cons] at hxz
        rcases hxz with ⟨rfl, rfl⟩ | htl
        · exact htr x b z (hz1 (x, b) (.head _)) (hz2 (b, z) (.head _))
        · exact iha (Nat.succ.inj hl1) (fun q hq => hz1 q (.tail _ hq)) (Nat.succ.inj hl2) (fun q hq => hz2 q (.tail _ hq)) htl
  | traitType tr aid =>
    intro τ₂ τ₃ h1 h2; cases τ₂ <;> rw [SymTraitRef.eqUpToRegions.eq_def] at h1 <;> try exact False.elim (Bool.false_ne_true h1)
    rename_i tr₂ aid₂; cases τ₃ <;> rw [SymTy.eqUpToRegions.eq_def] at h2 <;> try exact False.elim (Bool.false_ne_true h2)
    rename_i tr₃ aid₃; rw [SymTy.eqUpToRegions.eq_def]; simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2 ⊢
    exact ⟨htr tr tr₂ tr₃ h1.1 h2.1, h1.2.trans h2.2⟩
termination_by τ₁ => sizeOf τ₁

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_hooks_eraseSlotTy_eq_of_eqUpToRegions : ∀ {τ₁ τ₂ : SymTy},
    τ₁.eqUpToRegions τ₂ = true → τ₁.eraseSlotTy = τ₂.eraseSlotTy := by
  have htr : ∀ (r₁ r₂ : SymTraitRef), r₁.eqUpToRegions r₂ = true → r₁.eraseSlotRegions = r₂.eraseSlotRegions := by
    intro r₁; induction r₁ using SymTraitRef.ind with
    | clause _ | selfId =>
      intro r₂ h; cases r₂ <;> rw [SymTraitRef.eqUpToRegions.eq_def] at h <;> try cases h
      all_goals (try simp only [beq_iff_eq] at h; simp [SymTraitRef.eraseSlotRegions, h])
    | parentClause b pid ih | itemClause b aid pid ih =>
      intro r₂ h; cases r₂ <;> try (rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h)
      · rw [SymTraitRef.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        simp [SymTraitRef.eraseSlotRegions, ih _ h.1, h.2]
    | traitImpl id rs ts cs trs iht ihr =>
      intro r₂ h; cases r₂ with
      | traitImpl id₂ rs₂ ts₂ cs₂ trs₂ =>
        rw [SymTraitRef.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        simp only [SymTraitRef.eraseSlotRegions, map_attach_eq_core]
        congr 1
        · exact congrArg (List.map fun _ => RegionVar.erased) h.1.1.1.2
        · obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1.1.2
          clear h iht ihr
          induction ts generalizing ts₂ with | nil => cases ts₂ <;> simp_all | cons x xs ihx => cases ts₂ with | nil => simp at hl | cons y ys =>
            exact congrArg₂ List.cons (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions (hz (x, y) (.head _))) (ihx (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq)))
        · obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h.2
          clear h iht
          induction trs generalizing trs₂ with | nil => cases trs₂ <;> simp_all | cons x xs ihx => cases trs₂ with | nil => simp at hl | cons y ys =>
            exact congrArg₂ List.cons (ihr x (.head _) y (hz (x, y) (.head _))) (ihx (fun q hq => ihr q (.tail _ hq)) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq)))
      | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h
    | builtinOrAuto tid aTys _ =>
      intro r₂ h; cases r₂ with
      | builtinOrAuto tid₂ aTys₂ =>
        rw [SymTraitRef.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        simp only [SymTraitRef.eraseSlotRegions, map_attach_snd_eq_core]
        congr 1
        obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsAssoc_iff_zip.mp h.2
        clear h
        induction aTys generalizing aTys₂ with | nil => cases aTys₂ <;> simp_all | cons p ps ihp => cases aTys₂ with | nil => simp at hl | cons q qs =>
          have hq := hz (p, q) (.head _); simp only [Bool.and_eq_true, beq_iff_eq] at hq
          exact congrArg₂ List.cons (Prod.ext hq.1 (sp_hooks_eraseSlotTy_eq_of_eqUpToRegions hq.2)) (ihp (Nat.succ.inj hl) (fun z hz' => hz z (.tail _ hz')))
      | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h
  intro τ₁; induction τ₁ using SymTy.ind with
  | scalar _ | rawPtr _ _ | fnDef _ _ | typeVar _ | never =>
    intro τ₂ h; cases τ₂ <;> rw [SymTy.eqUpToRegions.eq_def] at h <;> try cases h
    all_goals (try simp only [Bool.and_eq_true, beq_iff_eq] at h; try simp [SymTy.eraseSlotTy, h])
  | box _ ih | array _ _ ih | slice _ ih | pattern _ _ ih =>
    intro τ₂ h; cases τ₂ <;> try (rw [SymTy.eqUpToRegions.eq_def] at h; cases h)
    · rw [SymTy.eqUpToRegions.eq_def] at h
      try (simp only [Bool.and_eq_true, beq_iff_eq] at h; simp [SymTy.eraseSlotTy, ih h.1, h.2])
      try (simp [SymTy.eraseSlotTy, ih h])
  | ref _ _ _ ih =>
    intro τ₂ h; cases τ₂ with | ref _ _ _ =>
      rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [SymTy.eraseSlotTy, h.1, ih h.2]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | fnPtr ins out ihi iho =>
    intro τ₂ h; cases τ₂ with | fnPtr ins₂ out₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true] at h
      simp only [SymTy.eraseSlotTy, map_attach_eq_core]
      congr 1
      · obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1
        clear h iho
        induction ins generalizing ins₂ with | nil => cases ins₂ <;> simp_all | cons x xs ihx => cases ins₂ with | nil => simp at hl | cons y ys =>
          exact congrArg₂ List.cons (ihi x (.head _) y (hz (x, y) (.head _))) (ihx (fun q hq => ihi q (.tail _ hq)) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq)))
      · exact iho out₂ h.2
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | tuple elems ih =>
    intro τ₂ h; cases τ₂ with | tuple elems₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h
      simp only [SymTy.eraseSlotTy, map_attach_eq_core]
      congr 1
      obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h
      clear h
      induction elems generalizing elems₂ with | nil => cases elems₂ <;> simp_all | cons x xs ihx => cases elems₂ with | nil => simp at hl | cons y ys =>
        exact congrArg₂ List.cons (ih x (.head _) y (hz (x, y) (.head _))) (ihx (fun q hq => ih q (.tail _ hq)) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq)))
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | adt id rs ts cs trs iht =>
    intro τ₂ h; cases τ₂ with | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [SymTy.eraseSlotTy, map_attach_eq_core]
      congr 1
      · exact congrArg (List.map fun _ => RegionVar.erased) h.1.1.1.2
      · obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1.1.2
        clear h
        induction ts generalizing ts₂ with | nil => cases ts₂ <;> simp_all | cons x xs ihx => cases ts₂ with | nil => simp at hl | cons y ys =>
          exact congrArg₂ List.cons (iht x (.head _) y (hz (x, y) (.head _))) (ihx (fun q hq => iht q (.tail _ hq)) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq)))
      · obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h.2
        clear h iht
        induction trs generalizing trs₂ with | nil => cases trs₂ <;> simp_all | cons x xs ihx => cases trs₂ with | nil => simp at hl | cons y ys =>
          exact congrArg₂ List.cons (htr x y (hz (x, y) (.head _))) (ihx (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq)))
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
  | traitType tr aid =>
    intro τ₂ h; cases τ₂ with | traitType tr₂ aid₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [SymTy.eraseSlotTy, htr tr tr₂ h.1, h.2]
    | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
termination_by τ₁ => sizeOf τ₁

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_hooks_tupleFieldsAligned_forall
    (p : MrPlace) (sizedFields : List (Offset × _root_.MiniRust.Ty))
    (hal : tupleFieldsAligned T p sizedFields = true) :
    ∀ f ∈ sizedFields, ∀ fsz fal, f.2.layout? T = some (.Sized fsz fal) →
      fal.isAligned (p.ptr.thin_pointer.addr + f.1.bytes) = true := by
  intro f hf fsz fal hlay
  simp only [tupleFieldsAligned, List.all_eq_true] at hal
  have h1 := hal f hf; rw [hlay] at h1; exact h1

mutual
  theorem sp_hooks_ownNestedMutTargetValCore_mono_ticket
      (sc : CharonStateCtx T GF Eff pc krate fd)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      (tk₁ tk₂ : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
      (γt : LLBCThreadId) (ℓ_outer : LLBC.Loan)
      (hm : ∀ r j p, tk₁ r ℓ_outer j p ⊢@{IProp GF} tk₂ r ℓ_outer j p) :
      ∀ (fuel : Nat) (τ : SymTy) (a : sc.ctx.carrier τ) (mv : MrValue) (ty_mr : _root_.MiniRust.Ty)
        (nextIdx : RegionVar → Nat),
        ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool tk₁ γt ℓ_outer fuel τ a mv ty_mr nextIdx ⊢@{IProp GF}
        ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool tk₂ γt ℓ_outer fuel τ a mv ty_mr nextIdx
    | 0, _, _, _, _, _ => .rfl
    | fuel' + 1, τ, a, mv, ty_mr, nextIdx => by
      rw [ownNestedMutTargetValCore.eq_def, ownNestedMutTargetValCore.eq_def]
      dsimp only; split
      · exact .rfl
      · cases τ with
        | pattern base pat =>
          exact sp_hooks_ownNestedMutTargetValCore_mono_ticket sc opaqueSpec shrPool tk₁ tk₂ γt ℓ_outer hm
            (fuel' + 1) base _ mv ty_mr nextIdx
        | box inner =>
          dsimp only; refine BI.exist_mono fun _ => BI.exist_mono fun _ => BI.exist_mono fun _ => BI.exist_mono fun _ => ?_
          refine BI.sep_mono .rfl (BI.sep_mono .rfl ?_)
          exact sp_hooks_ownNestedMutTargetValCore_mono_ticket sc opaqueSpec shrPool tk₁ tk₂ γt ℓ_outer hm
            (fuel' + 1) inner _ _ _ nextIdx
        | tuple elems =>
          dsimp only; cases mrTupleParts? mv ty_mr with | none => exact .rfl | some mrParts =>
            split
            · exact sp_hooks_ownNestedMutTargetValCoreList_mono_ticket sc opaqueSpec shrPool tk₁ tk₂ γt ℓ_outer hm
                (fuel' + 1) elems _ mrParts nextIdx
            · exact .rfl
        | array elem len =>
          dsimp only; cases mrArrayParts? mv ty_mr with | none => exact .rfl | some p =>
            split
            · exact sp_hooks_ownNestedMutTargetValCoreElemList_mono_ticket sc opaqueSpec shrPool tk₁ tk₂ γt ℓ_outer hm
                (fuel' + 1) elem _ p.1 p.2 nextIdx
            · exact .rfl
        | slice elem =>
          dsimp only; cases mrSliceParts? mv ty_mr with | none => exact .rfl | some p =>
            split
            · exact sp_hooks_ownNestedMutTargetValCoreElemList_mono_ticket sc opaqueSpec shrPool tk₁ tk₂ γt ℓ_outer hm
                (fuel' + 1) elem _ p.1 p.2 nextIdx
            · exact .rfl
        | ref ρ inner kd =>
          cases kd with
          | Shared => exact .rfl
          | Mut =>
            dsimp only; split
            · exact .rfl
            · split
              · cases sc.env.resolve? inner with | none => exact .rfl | some _ =>
                  refine BI.exist_mono fun p_inner => BI.exist_mono fun _ => BI.exist_mono fun _ => ?_
                  refine BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl ?_))
                  exact hm ρ (nextIdx ρ) p_inner
              · refine BI.exist_mono fun p_inner => BI.exist_mono fun _ => BI.exist_mono fun _ => BI.exist_mono fun _ => BI.exist_mono fun mv_pt => ?_
                refine BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono .rfl (BI.sep_mono (hm ρ (nextIdx ρ) p_inner) ?_)))
                exact sp_hooks_ownNestedMutTargetValCore_mono_ticket sc opaqueSpec shrPool tk₁ tk₂ γt ℓ_outer hm
                  (fuel' + 1) inner _ mv_pt _ _
        | adt id rs ts cs trs =>
          dsimp only
          cases opaqueSpec.ownAdt? sc.ctx γt id rs ts cs trs a mv ty_mr {} with
          | some _ => exact .rfl
          | none =>
            cases structFieldSymTys? sc.env.krate id rs ts cs trs with
            | some fieldTys =>
              cases sc.ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a <;>
                cases mrTupleParts? mv ty_mr <;> try exact .rfl
              split
              · exact sp_hooks_ownNestedMutTargetValCoreList_mono_ticket sc opaqueSpec shrPool tk₁ tk₂ γt ℓ_outer hm
                  fuel' fieldTys _ _ nextIdx
              · exact .rfl
            | none =>
              cases sc.ctx.adtCodec.unpackVariant? id rs ts cs trs a <;>
                cases mrEnumParts? mv ty_mr <;> try exact .rfl
              dsimp only; split
              · cases enumAdtVariantFields? sc.env.krate [] id rs ts cs trs _ (some _) sc.ctx.aliasFuel with
                | none => exact .rfl
                | some _ =>
                  dsimp only; split
                  · split
                    · exact sp_hooks_ownNestedMutTargetValCoreList_mono_ticket sc opaqueSpec shrPool tk₁ tk₂ γt ℓ_outer hm
                        fuel' _ _ _ nextIdx
                    · exact .rfl
                  · exact .rfl
              · exact .rfl
        | _ => exact .rfl
  termination_by fuel τ _ _ _ _ => (fuel, sizeOf τ, 0, 0)
  decreasing_by
    all_goals
      simp_wf
      try (apply Prod.Lex.left; omega)
      try (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  theorem sp_hooks_ownNestedMutTargetValCoreList_mono_ticket
      (sc : CharonStateCtx T GF Eff pc krate fd)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      (tk₁ tk₂ : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
      (γt : LLBCThreadId) (ℓ_outer : LLBC.Loan)
      (hm : ∀ r j p, tk₁ r ℓ_outer j p ⊢@{IProp GF} tk₂ r ℓ_outer j p) :
      ∀ (fuel : Nat) (τs : List SymTy) (as' : List (Σ τ : SymTy, sc.ctx.carrier τ))
        (mrs : List (MrValue × _root_.MiniRust.Ty)) (nextIdx : RegionVar → Nat),
        ownNestedMutTargetValCoreList sc.env sc.ctx sc.bridge opaqueSpec shrPool tk₁ γt ℓ_outer fuel τs as' mrs nextIdx ⊢@{IProp GF}
        ownNestedMutTargetValCoreList sc.env sc.ctx sc.bridge opaqueSpec shrPool tk₂ γt ℓ_outer fuel τs as' mrs nextIdx
    | _, [], [], [], _ => .rfl
    | fuel, τ :: τs, ⟨τ', a⟩ :: as', (mv, ty_mr) :: mrs, nextIdx => by
      rw [ownNestedMutTargetValCoreList.eq_def, ownNestedMutTargetValCoreList.eq_def]
      dsimp only; split
      · exact BI.sep_mono
          (sp_hooks_ownNestedMutTargetValCore_mono_ticket sc opaqueSpec shrPool tk₁ tk₂ γt ℓ_outer hm fuel τ _ mv ty_mr nextIdx)
          (sp_hooks_ownNestedMutTargetValCoreList_mono_ticket sc opaqueSpec shrPool tk₁ tk₂ γt ℓ_outer hm fuel τs as' mrs _)
      · exact .rfl
    | _, _, _, _, _ => .rfl
  termination_by fuel τs _ _ _ => (fuel, sizeOf τs, 1, 0)
  decreasing_by
    all_goals simp_wf
    · apply Prod.Lex.right; apply Prod.Lex.left; omega
    · apply Prod.Lex.right; apply Prod.Lex.left; omega

  theorem sp_hooks_ownNestedMutTargetValCoreElemList_mono_ticket
      (sc : CharonStateCtx T GF Eff pc krate fd)
      (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
      (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
      (tk₁ tk₂ : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
      (γt : LLBCThreadId) (ℓ_outer : LLBC.Loan)
      (hm : ∀ r j p, tk₁ r ℓ_outer j p ⊢@{IProp GF} tk₂ r ℓ_outer j p) :
      ∀ (fuel : Nat) (elem : SymTy) (xs : List (sc.ctx.carrier elem))
        (mvs : List MrValue) (elemTy_mr : _root_.MiniRust.Ty) (nextIdx : RegionVar → Nat),
        ownNestedMutTargetValCoreElemList sc.env sc.ctx sc.bridge opaqueSpec shrPool tk₁ γt ℓ_outer fuel elem xs mvs elemTy_mr nextIdx ⊢@{IProp GF}
        ownNestedMutTargetValCoreElemList sc.env sc.ctx sc.bridge opaqueSpec shrPool tk₂ γt ℓ_outer fuel elem xs mvs elemTy_mr nextIdx
    | _, _, [], [], _, _ => .rfl
    | fuel, elem, x :: xs, mv :: mvs, elemTy_mr, nextIdx => by
      rw [ownNestedMutTargetValCoreElemList.eq_def, ownNestedMutTargetValCoreElemList.eq_def]
      exact BI.sep_mono
        (sp_hooks_ownNestedMutTargetValCore_mono_ticket sc opaqueSpec shrPool tk₁ tk₂ γt ℓ_outer hm fuel elem x mv elemTy_mr nextIdx)
        (sp_hooks_ownNestedMutTargetValCoreElemList_mono_ticket sc opaqueSpec shrPool tk₁ tk₂ γt ℓ_outer hm fuel elem xs mvs elemTy_mr _)
    | _, _, _, _, _, _ => .rfl
  termination_by fuel elem xs _ _ _ => (fuel, sizeOf elem, 1, xs.length)
  decreasing_by
    all_goals simp_wf
    · apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; omega
    · apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega
end

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_hooks_evalSymVal_plain_irrel
    (sc : CharonStateCtx T GF Eff pc krate fd)
    {opaqueAdts : List TypeDeclId} {sglobSig : StaticGlobalSig Eff krate fd sc.ctx}
    {Ω₁ Ω₂ : SymState} {vals₁ vals₂ : SymValEnv sc.ctx}
    (hvals : ∀ σ τ, vals₁ σ τ = vals₂ σ τ) :
    ∀ {v : SymVal} {τ : SymTy} {a : sc.ctx.carrier τ},
      v.isPlain = true →
      EvalSymVal krate opaqueAdts sc.ctx sglobSig Ω₁ vals₁ v τ a →
      EvalSymVal krate opaqueAdts sc.ctx sglobSig Ω₂ vals₂ v τ a
  | _, _, _, _, .bool b => .bool b
  | _, _, _, _, .uint uty n u hu => .uint uty n u hu
  | _, _, _, _, .sint ity n i hi => .sint ity n i hi
  | _, _, _, _, .char c => .char c
  | _, _, _, _, .fnDef hfp heq => .fnDef hfp heq
  | _, _, _, _, .boxDerefPtr heqTy heq => .boxDerefPtr heqTy heq
  | _, _, _, _, .sym hget heqTy heq => .sym (by rw [← hvals]; exact hget) heqTy heq
  | _, _, _, _, .symSliceAsArray hget heqTy heq => .symSliceAsArray (by rw [← hvals]; exact hget) heqTy heq
  | _, _, _, hp, .symB _ _ _ | _, _, _, hp, .symBSliceAsArray _ _ _ => by simp [SymVal.isPlain] at hp
  | _, _, _, hp, .borrowShrLocal .. | _, _, _, hp, .borrowShrStatic ..
  | _, _, _, hp, .borrowShrDynStatic .. | _, _, _, hp, .borrowRes ..
  | _, _, _, hp, .borrowMut .. | _, _, _, hp, .loanShr .. => by simp [SymVal.isPlain] at hp
  | _, _, _, hp, .box h =>
    .box (sp_hooks_evalSymVal_plain_irrel sc hvals (by simpa [SymVal.isPlain] using hp) h)
  | _, _, _, hp, .array heqTy hlen helems => by
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    have hl : ∀ {es : List SymVal} {el : SymTy} {as' : List (sc.ctx.carrier el)},
        (∀ e ∈ es, e.isPlain = true) →
        EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω₁ vals₁ es el as' →
        EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω₂ vals₂ es el as' := by
      intro es el as' hpl hel; induction hel with
      | nil => exact .nil _
      | cons hhd _ ih =>
        exact .cons (sp_hooks_evalSymVal_plain_irrel sc hvals (hpl _ (.head _)) hhd) (ih fun z hz => hpl z (.tail _ hz))
    exact .array heqTy hlen (hl (fun e he => hp ⟨e, he⟩) helems)
  | _, _, _, hp, .slice heqTy helems => by
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    have hl : ∀ {es : List SymVal} {el : SymTy} {as' : List (sc.ctx.carrier el)},
        (∀ e ∈ es, e.isPlain = true) →
        EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω₁ vals₁ es el as' →
        EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω₂ vals₂ es el as' := by
      intro es el as' hpl hel; induction hel with
      | nil => exact .nil _
      | cons hhd _ ih =>
        exact .cons (sp_hooks_evalSymVal_plain_irrel sc hvals (hpl _ (.head _)) hhd) (ih fun z hz => hpl z (.tail _ hz))
    exact .slice heqTy (hl (fun e he => hp ⟨e, he⟩) helems)
  | _, _, _, hp, .arrayAsSlice heqTy helems => by
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    have hl : ∀ {es : List SymVal} {el : SymTy} {as' : List (sc.ctx.carrier el)},
        (∀ e ∈ es, e.isPlain = true) →
        EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω₁ vals₁ es el as' →
        EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω₂ vals₂ es el as' := by
      intro es el as' hpl hel; induction hel with
      | nil => exact .nil _
      | cons hhd _ ih =>
        exact .cons (sp_hooks_evalSymVal_plain_irrel sc hvals (hpl _ (.head _)) hhd) (ih fun z hz => hpl z (.tail _ hz))
    exact .arrayAsSlice heqTy (hl (fun e he => hp ⟨e, he⟩) helems)
  | _, _, _, hp, .sliceAsArray heqTy hlen helems => by
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    have hl : ∀ {es : List SymVal} {el : SymTy} {as' : List (sc.ctx.carrier el)},
        (∀ e ∈ es, e.isPlain = true) →
        EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω₁ vals₁ es el as' →
        EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω₂ vals₂ es el as' := by
      intro es el as' hpl hel; induction hel with
      | nil => exact .nil _
      | cons hhd _ ih =>
        exact .cons (sp_hooks_evalSymVal_plain_irrel sc hvals (hpl _ (.head _)) hhd) (ih fun z hz => hpl z (.tail _ hz))
    exact .sliceAsArray heqTy hlen (hl (fun e he => hp ⟨e, he⟩) helems)
  | _, _, _, hp, .tuple htup heq ha => by
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    have ht : ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map sc.ctx.carrier)},
        (∀ f ∈ vs, f.isPlain = true) →
        EvalSymValTuple krate opaqueAdts sc.ctx sglobSig Ω₁ vals₁ vs τs tup →
        EvalSymValTuple krate opaqueAdts sc.ctx sglobSig Ω₂ vals₂ vs τs tup := by
      intro vs τs tup hpl htu; induction htu with
      | nil => exact .nil
      | single ha => exact .single (sp_hooks_evalSymVal_plain_irrel sc hvals (hpl _ (.head _)) ha)
      | cons hhd _ ih =>
        exact .cons (sp_hooks_evalSymVal_plain_irrel sc hvals (hpl _ (.head _)) hhd) (ih fun z hz => hpl z (.tail _ hz))
    exact .tuple (ht (fun e he => hp ⟨e, he⟩) htup) heq ha
  | _, _, _, hp, .pattern hb heq => .pattern (sp_hooks_evalSymVal_plain_irrel sc hvals hp hb) heq
  | _, _, _, hp, .structAdt hf htup hpack => by
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    have ht : ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map sc.ctx.carrier)},
        (∀ f ∈ vs, f.isPlain = true) →
        EvalSymValTuple krate opaqueAdts sc.ctx sglobSig Ω₁ vals₁ vs τs tup →
        EvalSymValTuple krate opaqueAdts sc.ctx sglobSig Ω₂ vals₂ vs τs tup := by
      intro vs τs tup hpl htu; induction htu with
      | nil => exact .nil
      | single ha => exact .single (sp_hooks_evalSymVal_plain_irrel sc hvals (hpl _ (.head _)) ha)
      | cons hhd _ ih =>
        exact .cons (sp_hooks_evalSymVal_plain_irrel sc hvals (hpl _ (.head _)) hhd) (ih fun z hz => hpl z (.tail _ hz))
    exact .structAdt hf (ht (fun e he => hp ⟨e, he⟩) htup) hpack
  | _, _, _, hp, .enumAdt hf htup hpack => by
    simp only [SymVal.isPlain, List.all_eq_true, List.mem_attach, true_implies] at hp
    have ht : ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map sc.ctx.carrier)},
        (∀ f ∈ vs, f.isPlain = true) →
        EvalSymValTuple krate opaqueAdts sc.ctx sglobSig Ω₁ vals₁ vs τs tup →
        EvalSymValTuple krate opaqueAdts sc.ctx sglobSig Ω₂ vals₂ vs τs tup := by
      intro vs τs tup hpl htu; induction htu with
      | nil => exact .nil
      | single ha => exact .single (sp_hooks_evalSymVal_plain_irrel sc hvals (hpl _ (.head _)) ha)
      | cons hhd _ ih =>
        exact .cons (sp_hooks_evalSymVal_plain_irrel sc hvals (hpl _ (.head _)) hhd) (ih fun z hz => hpl z (.tail _ hz))
    exact .enumAdt hf (ht (fun e he => hp ⟨e, he⟩) htup) hpack

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_hooks_cbReplShape_det {krate : Crate} :
    ∀ {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal}
      {τ_sub₁ τ_sub₂ : SymTy} {v_sub₁ v_sub₂ : LLBCVal} {repl₁ repl₂ : LLBCVal → LLBCVal},
      CbReplShape (krate := krate) C τ v_llbc τ_sub₁ v_sub₁ repl₁ →
      CbReplShape (krate := krate) C τ v_llbc τ_sub₂ v_sub₂ repl₂ →
      τ_sub₁ = τ_sub₂ ∧ v_sub₁ = v_sub₂ := by
  intro C τ v_llbc τ_sub₁ τ_sub₂ v_sub₁ v_sub₂ repl₁ repl₂ h1
  revert τ_sub₂ v_sub₂ repl₂
  induction h1 with
  | hole _ _ => intro _ _ _ h2; cases h2; exact ⟨rfl, rfl⟩
  | pattern _ ih => intro _ _ _ h2; cases h2 with | pattern h2' => exact ih h2'
  | tuple hτp _ hvs _ h1' ih =>
    intro _ _ _ h2; cases h2 with
    | tuple hτp₂ _ hvs₂ _ h2' =>
      obtain ⟨_, rfl, _⟩ := ovs_list_append_cons_eq_of_len ‹_› (hτp.trans hτp₂.symm)
      obtain ⟨_, rfl, _⟩ := ovs_list_append_cons_eq_of_len ‹_› (hvs.trans hvs₂.symm)
      exact ih h2'
    | struct hst _ _ _ _ _ => rw [hst] at *; simp_all
  | struct hst hτp _ hvs _ h1' ih =>
    intro _ _ _ h2; cases h2 with
    | struct hst₂ hτp₂ _ hvs₂ _ h2' =>
      rw [hst] at hst₂; cases hst₂
      obtain ⟨_, rfl, _⟩ := ovs_list_append_cons_eq_of_len ‹_› (hτp.trans hτp₂.symm)
      obtain ⟨_, rfl, _⟩ := ovs_list_append_cons_eq_of_len ‹_› (hvs.trans hvs₂.symm)
      exact ih h2'
  | variant hen hτp _ hvs _ h1' ih =>
    intro _ _ _ h2; cases h2 with
    | variant hen₂ hτp₂ _ hvs₂ _ h2' =>
      rw [hen] at hen₂; cases hen₂
      obtain ⟨_, rfl, _⟩ := ovs_list_append_cons_eq_of_len ‹_› (hτp.trans hτp₂.symm)
      obtain ⟨_, rfl, _⟩ := ovs_list_append_cons_eq_of_len ‹_› (hvs.trans hvs₂.symm)
      exact ih h2'
  | array hvs _ h1' ih =>
    intro _ _ _ h2; cases h2 with
    | array hvs₂ _ h2' =>
      obtain ⟨_, rfl, _⟩ := ovs_list_append_cons_eq_of_len ‹_› (hvs.trans hvs₂.symm)
      exact ih h2'
  | slice hvs _ h1' ih =>
    intro _ _ _ h2; cases h2 with
    | slice hvs₂ _ h2' =>
      obtain ⟨_, rfl, _⟩ := ovs_list_append_cons_eq_of_len ‹_› (hvs.trans hvs₂.symm)
      exact ih h2'
  | sliceArray hvs _ h1' ih =>
    intro _ _ _ h2; cases h2 with
    | sliceArray hvs₂ _ h2' =>
      obtain ⟨_, rfl, _⟩ := ovs_list_append_cons_eq_of_len ‹_› (hvs.trans hvs₂.symm)
      exact ih h2'
  | box _ ih =>
    intro _ _ _ h2; cases h2 with | box h2' => exact ih h2'
  | borrowMut _ ih =>
    intro _ _ _ h2; cases h2 with | borrowMut h2' => exact ih h2'

theorem sp_hooks_anonValMutPayloads_stripPatternsCore
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan)
    (γt : LLBCThreadId) (slotRes : SlotResMap sc.ctx GF) (U : LLBC.Loan → Option Nat)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (placePin : BackSlotKey → List MrPlace)
    (v : SymVal) (v_llbc : LLBCVal) :
    ∀ τ : SymTy,
      AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin v τ v_llbc =
        AnonValMutPayloads sc.env sc.ctx sc.bridge L γt slotRes U sc.opaqueAdts sc.sglobSig Ω env_exec placePin
          v (ovsStripPatternsCore τ) v_llbc
  | .pattern base _ => by
    rw [AnonValMutPayloads.eq_def, ovsStripPatternsCore]
    exact sp_hooks_anonValMutPayloads_stripPatternsCore sc L γt slotRes U Ω env_exec placePin v v_llbc base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => rfl

theorem sp_hooks_ownValLoanFrac_stripPatternsCore
    (sc : CharonStateCtx T GF Eff pc krate fd) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F : BorShrFracMap) (ℓ : LLBC.Loan) (v_inner : SymVal) (v_llbc : LLBCVal) :
    ∀ τ : SymTy,
      OwnValLoanFrac sc.env L Γ Γ_symB S γt F (.borrowMut ℓ v_inner) τ v_llbc ⊣⊢@{IProp GF}
        OwnValLoanFrac sc.env L Γ Γ_symB S γt F (.borrowMut ℓ v_inner) (ovsStripPatternsCore τ) v_llbc
  | .pattern base pat => by
    have hnot : ∀ t ℓ' σ' snap, SymVal.borrowMut ℓ v_inner ≠ .bot t ∧ SymVal.borrowMut ℓ v_inner ≠ .loanMut ℓ' t ∧
        SymVal.borrowMut ℓ v_inner ≠ .ignored t ∧ SymVal.borrowMut ℓ v_inner ≠ .sym σ' t ∧
        SymVal.borrowMut ℓ v_inner ≠ .symB σ' t ∧ SymVal.borrowMut ℓ v_inner ≠ .loanShr ℓ' snap :=
      fun _ _ _ _ => ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
    refine (OwnValLoanFrac_pattern_iff sc.env L Γ Γ_symB S γt F (.borrowMut ℓ v_inner) base pat v_llbc hnot).trans ?_
    simpa [ovsStripPatternsCore] using sp_hooks_ownValLoanFrac_stripPatternsCore sc L Γ Γ_symB S γt F ℓ v_inner v_llbc base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => .rfl

theorem sp_hooks_ownValShrOnlyFalse_extract_cspiValShrTokReady
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      ownValShrOnlyCore env L Γ_symB S γt false F v τ ⊢@{IProp GF}
        ⌜cspiValShrTokReady env.krate L S R F v τ⌝ ∗ ownValShrOnlyCore env L Γ_symB S γt false F v τ := by
  intro F v τ; induction v using SymVal.ind generalizing F τ with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ | borrowMut _ _ =>
    iintro H; isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def]; cases ‹SymVal› <;> trivial
    · iexact H
  | borrowShr ℓ _ =>
    iintro H; rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq] at H
    rw [cspiValShrTokReady.eq_def]
    cases hst : ovsStripPatternsCore τ with
    | ref ρ _ rk => cases rk with
      | Mut => simp only [hst] at H; iexfalso; iexact H
      | Shared =>
        simp only [hst] at H ⊢
        cases hS : S.get? (L ℓ) with
        | none => simp [hS] at H
        | some e => cases hF : F.get? [] ℓ with
          | none => simp [hS, hF] at H
          | some q =>
            isplitr; · ipureintro; simp [hS, hF]
            · rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst, hS, hF]; iexact H
    | _ => simp only [hst] at H; iexfalso; iexact H
  | box inner ih =>
    iintro H; rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq] at H
    rw [cspiValShrTokReady.eq_def]
    cases hst : ovsStripPatternsCore τ with
    | box i_t =>
      simp only [hst] at H ⊢
      icases (ih F.atInner i_t) $$ H with ⟨%hr, H'⟩
      isplitr; · ipureintro; exact hr
      · rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst]; iexact H'
    | _ => simp only [hst] at H; iexfalso; iexact H
  | tuple fs ih =>
    have hlist : ∀ (F₀ : BorShrFracMap) (k : Nat) (us : List SymVal) (ts : List SymTy),
        (∀ u ∈ us, ∀ F' t', ownValShrOnlyCore env L Γ_symB S γt false F' u t' ⊢@{IProp GF}
          ⌜cspiValShrTokReady env.krate L S R F' u t'⌝ ∗ ownValShrOnlyCore env L Γ_symB S γt false F' u t') →
        ownValShrOnlyListCore env L Γ_symB S γt false F₀ k us ts ⊢@{IProp GF}
          ⌜cspiValShrTokReadyList env.krate L S R F₀ k us ts⌝ ∗
          ownValShrOnlyListCore env L Γ_symB S γt false F₀ k us ts := by
      intro F₀ k us; induction us generalizing k with
      | nil => intro ts _; cases ts <;> (rw [ownValShrOnlyListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiValShrTokReadyList.eq_def]; trivial; · iexact H)
      | cons u us ihu =>
        intro ts hih; cases ts with | nil => rw [ownValShrOnlyListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiValShrTokReadyList.eq_def]; trivial; · iexact H | cons t ts =>
          rw [ownValShrOnlyListCore.eq_def]; iintro ⟨Hu, Hus⟩
          icases (hih u (.head _) (F₀.atIdx k) t) $$ Hu with ⟨%hr1, Hu'⟩
          icases (ihu (k + 1) ts fun z hz => hih z (.tail _ hz)) $$ Hus with ⟨%hr2, Hus'⟩
          isplitr; · ipureintro; rw [cspiValShrTokReadyList.eq_def]; exact ⟨hr1, hr2⟩
          · rw [ownValShrOnlyListCore.eq_def]; iframe Hu' Hus'
    iintro H; rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq] at H
    rw [cspiValShrTokReady.eq_def]
    cases hst : ovsStripPatternsCore τ with
    | tuple τs =>
      simp only [hst] at H ⊢
      icases (hlist F 0 fs τs fun u hu F' t' => ih u hu F' t') $$ H with ⟨%hr, H'⟩
      isplitr; · ipureintro; exact hr
      · rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst]; iexact H'
    | adt id rs ts cs trs =>
      simp only [hst] at H ⊢
      cases hsf : structFieldSymTys? env.krate id rs ts cs trs with
      | none => simp [hsf] at H
      | some fTys =>
        simp only [hsf] at H ⊢
        icases (hlist F 0 fs fTys fun u hu F' t' => ih u hu F' t') $$ H with ⟨%hr, H'⟩
        isplitr; · ipureintro; exact hr
        · rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst, hsf]; iexact H'
    | _ => simp only [hst] at H; iexfalso; iexact H
  | variant tyId vid disc fs ih =>
    have hlist : ∀ (F₀ : BorShrFracMap) (k : Nat) (us : List SymVal) (ts : List SymTy),
        (∀ u ∈ us, ∀ F' t', ownValShrOnlyCore env L Γ_symB S γt false F' u t' ⊢@{IProp GF}
          ⌜cspiValShrTokReady env.krate L S R F' u t'⌝ ∗ ownValShrOnlyCore env L Γ_symB S γt false F' u t') →
        ownValShrOnlyListCore env L Γ_symB S γt false F₀ k us ts ⊢@{IProp GF}
          ⌜cspiValShrTokReadyList env.krate L S R F₀ k us ts⌝ ∗
          ownValShrOnlyListCore env L Γ_symB S γt false F₀ k us ts := by
      intro F₀ k us; induction us generalizing k with
      | nil => intro ts _; cases ts <;> (rw [ownValShrOnlyListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiValShrTokReadyList.eq_def]; trivial; · iexact H)
      | cons u us ihu =>
        intro ts hih; cases ts with | nil => rw [ownValShrOnlyListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiValShrTokReadyList.eq_def]; trivial; · iexact H | cons t ts =>
          rw [ownValShrOnlyListCore.eq_def]; iintro ⟨Hu, Hus⟩
          icases (hih u (.head _) (F₀.atIdx k) t) $$ Hu with ⟨%hr1, Hu'⟩
          icases (ihu (k + 1) ts fun z hz => hih z (.tail _ hz)) $$ Hus with ⟨%hr2, Hus'⟩
          isplitr; · ipureintro; rw [cspiValShrTokReadyList.eq_def]; exact ⟨hr1, hr2⟩
          · rw [ownValShrOnlyListCore.eq_def]; iframe Hu' Hus'
    iintro H; rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq] at H
    rw [cspiValShrTokReady.eq_def]
    cases hst : ovsStripPatternsCore τ with
    | adt tyId' rs ts cs trs =>
      simp only [hst] at H ⊢; split
      · rename_i hid; cases hef : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => simp [hid, hef] at H
        | some vTys =>
          simp only [hid, hef] at H ⊢
          icases (hlist F 0 fs vTys fun u hu F' t' => ih u hu F' t') $$ H with ⟨%hr, H'⟩
          isplitr; · ipureintro; exact hr
          · rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst]; simp [hid, hef]; iexact H'
      · simp [‹_›] at H
    | _ => simp only [hst] at H; iexfalso; iexact H
  | array _ fs ih | slice _ fs ih =>
    have hlist : ∀ (F₀ : BorShrFracMap) (k : Nat) (us : List SymVal) (el : SymTy),
        (∀ u ∈ us, ∀ F' t', ownValShrOnlyCore env L Γ_symB S γt false F' u t' ⊢@{IProp GF}
          ⌜cspiValShrTokReady env.krate L S R F' u t'⌝ ∗ ownValShrOnlyCore env L Γ_symB S γt false F' u t') →
        ownValShrOnlyListCore env L Γ_symB S γt false F₀ k us (List.replicate us.length el) ⊢@{IProp GF}
          ⌜cspiValShrTokReadyList env.krate L S R F₀ k us (List.replicate us.length el)⌝ ∗
          ownValShrOnlyListCore env L Γ_symB S γt false F₀ k us (List.replicate us.length el) := by
      intro F₀ k us; induction us generalizing k with
      | nil => intro _; rw [ownValShrOnlyListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiValShrTokReadyList.eq_def]; trivial; · iexact H
      | cons u us ihu =>
        intro el hih; rw [List.length_cons, List.replicate_succ, ownValShrOnlyListCore.eq_def]
        iintro ⟨Hu, Hus⟩
        icases (hih u (.head _) (F₀.atIdx k) el) $$ Hu with ⟨%hr1, Hu'⟩
        icases (ihu (k + 1) el fun z hz => hih z (.tail _ hz)) $$ Hus with ⟨%hr2, Hus'⟩
        isplitr; · ipureintro; rw [cspiValShrTokReadyList.eq_def]; exact ⟨hr1, hr2⟩
        · rw [List.length_cons, List.replicate_succ, ownValShrOnlyListCore.eq_def]; iframe Hu' Hus'
    iintro H; rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq] at H
    rw [cspiValShrTokReady.eq_def]
    cases hst : ovsStripPatternsCore τ with
    | array el _ =>
      simp only [hst] at H ⊢
      icases (hlist F 0 fs el fun u hu F' t' => ih u hu F' t') $$ H with ⟨%hr, H'⟩
      isplitr; · ipureintro; exact hr
      · rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst]; iexact H'
    | slice el =>
      all_goals try (simp only [hst] at H; iexfalso; iexact H)
      simp only [hst] at H ⊢
      icases (hlist F 0 fs el fun u hu F' t' => ih u hu F' t') $$ H with ⟨%hr, H'⟩
      isplitr; · ipureintro; exact hr
      · rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst]; iexact H'
    | _ => simp only [hst] at H; iexfalso; iexact H

theorem sp_hooks_ownSymBInnerShrOnlyCore_extract_cspiInnerShrTokReady
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      ownSymBInnerShrOnlyCore env L Γ_symB S γt snap v_sym τ ⊢@{IProp GF}
        ⌜cspiInnerShrTokReady env.krate L S R snap v_sym τ⌝ ∗
        ownSymBInnerShrOnlyCore env L Γ_symB S γt snap v_sym τ := by
  have hlist : ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ s ∈ ss, ∀ f t, ownSymBInnerShrOnlyCore env L Γ_symB S γt s f t ⊢@{IProp GF}
        ⌜cspiInnerShrTokReady env.krate L S R s f t⌝ ∗ ownSymBInnerShrOnlyCore env L Γ_symB S γt s f t) →
      ownSymBInnerShrOnlyListCore env L Γ_symB S γt ss fs τs ⊢@{IProp GF}
        ⌜cspiInnerShrTokReadyList env.krate L S R ss fs τs⌝ ∗
        ownSymBInnerShrOnlyListCore env L Γ_symB S γt ss fs τs := by
    intro ss; induction ss with
    | nil => intro fs τs _; cases fs <;> cases τs <;> (rw [ownSymBInnerShrOnlyListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReadyList.eq_def]; trivial; · iexact H)
    | cons s ss ih =>
      intro fs τs hih; cases fs with | nil => rw [ownSymBInnerShrOnlyListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReadyList.eq_def]; trivial; · iexact H
      | cons f fs => cases τs with | nil => rw [ownSymBInnerShrOnlyListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReadyList.eq_def]; trivial; · iexact H
      | cons t ts =>
        rw [ownSymBInnerShrOnlyListCore.eq_def]; iintro ⟨Hs, Hss⟩
        icases (hih s (.head _) f t) $$ Hs with ⟨%hr1, Hs'⟩
        icases (ih fs ts fun z hz => hih z (.tail _ hz)) $$ Hss with ⟨%hr2, Hss'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReadyList.eq_def]; exact ⟨hr1, hr2⟩
        · rw [ownSymBInnerShrOnlyListCore.eq_def]; iframe Hs' Hss'
  intro snap; induction snap using SymBInnerSnap.ind with
  | none => intro _ _; rw [ownSymBInnerShrOnlyCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; trivial; · iexact H
  | shr v_in F_in sub _ _ _ ih =>
    intro v_sym τ; rw [ownSymBInnerShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | ref _ innerTy rk => cases rk with
      | Mut => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; · iexact H
      | Shared =>
        iintro ⟨Hfr, Hsub⟩
        icases (sp_hooks_ownValShrOnlyFalse_extract_cspiValShrTokReady env L Γ_symB S γt R F_in v_in innerTy) $$ Hfr with ⟨%hr1, Hfr'⟩
        icases (ih v_in innerTy) $$ Hsub with ⟨%hr2, Hsub'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; exact ⟨hr1, hr2⟩
        · rw [ownSymBInnerShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst]; iframe Hfr' Hsub'
    | _ => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; · iexact H
  | fields ss ih =>
    intro v_sym τ; rw [ownSymBInnerShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq]
    cases v_sym <;> cases hst : ovsStripPatternsCore τ <;> try (iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; · iexact H)
    · cases ss with
      | cons s [] =>
        iintro H; icases (ih s (.head _) _ _) $$ H with ⟨%hr, H'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; exact hr
        · rw [ownSymBInnerShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst]; iexact H'
      | _ => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; · iexact H
    · rename_i kd; cases kd with
      | Shared => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; · iexact H
      | Mut => cases ss with
        | cons s [] =>
          iintro H; icases (ih s (.head _) _ _) $$ H with ⟨%hr, H'⟩
          isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; exact hr
          · rw [ownSymBInnerShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst]; iexact H'
        | _ => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; · iexact H
    · split
      · rename_i hl; iintro H; icases (hlist ss _ _ ih) $$ H with ⟨%hr, H'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hl]; exact hr
        · rw [ownSymBInnerShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst]; simp [hl]; iexact H'
      · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, ‹_›]; · iexact H
    · rename_i fs id rs ts cs trs
      cases hsf : structFieldSymTys? env.krate id rs ts cs trs with
      | none => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hsf]; · iexact H
      | some fTys =>
        split
        · rename_i hl; iintro H; icases (hlist ss fs fTys ih) $$ H with ⟨%hr, H'⟩
          isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hsf, hl]; exact hr
          · rw [ownSymBInnerShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst, hsf]; simp [hl]; iexact H'
        · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hsf, ‹_›]; · iexact H
    · rename_i tyId vid disc fs tyId' rs ts cs trs
      split
      · rename_i hid; cases hef : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hid, hef]; · iexact H
        | some vTys =>
          split
          · rename_i hl; iintro H; icases (hlist ss fs vTys ih) $$ H with ⟨%hr, H'⟩
            isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hid, hef, hl]; exact hr
            · rw [ownSymBInnerShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst, hef]; simp [hid, hl]; iexact H'
          · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hid, hef, ‹_›]; · iexact H
      · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, ‹_›]; · iexact H
    · split
      · rename_i hl; iintro H; icases (hlist ss _ _ ih) $$ H with ⟨%hr, H'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hl]; exact hr
        · rw [ownSymBInnerShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst]; simp [hl]; iexact H'
      · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, ‹_›]; · iexact H
    · split
      · rename_i hl; iintro H; icases (hlist ss _ _ ih) $$ H with ⟨%hr, H'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hl]; exact hr
        · rw [ownSymBInnerShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst]; simp [hl]; iexact H'
      · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, ‹_›]; · iexact H
    · split
      · rename_i hl; iintro H; icases (hlist ss _ _ ih) $$ H with ⟨%hr, H'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hl]; exact hr
        · rw [ownSymBInnerShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq, hst]; simp [hl]; iexact H'
      · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, ‹_›]; · iexact H

theorem sp_sc_argOK_container_shape {R : List RegionVar} {v : SymVal} {τ : SymTy}
    (hok : splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) :
    (∀ fs, v = .tuple fs → ∃ ts, τ = .tuple ts ∧ fs.length = ts.length) ∧
    (∀ tyId vid disc fs, v = .variant tyId vid disc fs → False) ∧
    (∀ et fs, v = .array et fs → ∃ elemTy len, τ = .array elemTy len ∧ fs.length = len) ∧
    (∀ et fs, v = .slice et fs → ∃ elemTy, τ = .slice elemTy) := by
  refine ⟨fun fs hv => ?_, fun _ _ _ _ hv => ?_, fun et fs hv => ?_, fun et fs hv => ?_⟩
  all_goals subst hv
  · cases τ with | tuple ts =>
      refine ⟨ts, rfl, ?_⟩
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  · cases τ <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  · cases τ with | array elemTy len =>
      refine ⟨elemTy, len, rfl, ?_⟩
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  · cases τ with | slice elemTy => exact ⟨elemTy, rfl⟩
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
def spShrPointeeHasBorrowsFalse : SymVal → SymTy → Prop
  | .borrowShr _ _, .ref _ innerSh .Shared => innerSh.hasBorrows = false
  | .box w, .box inner => spShrPointeeHasBorrowsFalse w inner
  | .borrowMut _ w, .ref _ inner .Mut => spShrPointeeHasBorrowsFalse w inner
  | .tuple vs, .tuple τs => vs.length = τs.length ∧ ∀ p ∈ vs.zip τs, spShrPointeeHasBorrowsFalse p.1 p.2
  | .array _ es, .array el _ | .slice _ es, .slice el => ∀ e ∈ es, spShrPointeeHasBorrowsFalse e el
  | v, .pattern b _ => spShrPointeeHasBorrowsFalse v b
  | _, _ => True
termination_by v τ => (sizeOf v, sizeOf τ)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_hooks_shrPointeeHasBorrowsFalse_of_hasBorrows_false :
    ∀ {v : SymVal} {τ : SymTy},
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      τ.hasBorrows = false → spShrPointeeHasBorrowsFalse v τ := by
  intro v; induction v using SymVal.ind with
  | borrowShr _ _ =>
    intro τ ⟨_, hok⟩ hnb; cases τ <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    simp [SymTy.hasBorrows] at hnb
  | borrowMut _ _ =>
    intro τ ⟨_, hok⟩ hnb; cases τ <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    simp [SymTy.hasBorrows] at hnb
  | box w ih =>
    intro τ ⟨R, hok⟩ hnb; cases τ with
    | box i =>
      exact ih ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
        (by simpa [SymTy.hasBorrows] using hnb)
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ ⟨R, hok⟩ hnb
    obtain ⟨τs, rfl, hlen⟩ := (sp_sc_argOK_container_shape hok).1 fs rfl
    refine ⟨hlen, fun (f, t) hm => ?_⟩
    have hft : t.hasBorrows = false := by
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb
      exact hnb ⟨t, (List.of_mem_zip hm).2⟩
    have hzm : ∃ hx : f ∈ fs, (⟨f, hx⟩, t) ∈ fs.attach.zip τs := by
      clear hnb ih hlen; induction fs generalizing τs with | nil => cases hm | cons x xs ihx => cases τs with | nil => cases hm | cons y ys =>
        simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hm ⊢
        rcases hm with ⟨rfl, rfl⟩ | htl; exact ⟨.head _, .head _⟩
        obtain ⟨hx, hm'⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm')⟩
    have hso : splitPendingArgOK R f t = true ∨ splitPendingArgOKDag R f t = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
    exact ih f (List.of_mem_zip hm).1 ⟨R, hso⟩ hft
  | array _ es ih =>
    intro τ ⟨R, hok⟩ hnb
    obtain ⟨el, _, rfl, _⟩ := (sp_sc_argOK_container_shape hok).2.2.1 _ es rfl
    intro e he
    have hso : splitPendingArgOK R e el = true ∨ splitPendingArgOKDag R e el = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))
    exact ih e he ⟨R, hso⟩ (by simpa [SymTy.hasBorrows] using hnb)
  | slice _ es ih =>
    intro τ ⟨R, hok⟩ hnb
    obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape hok).2.2.2 _ es rfl
    intro e he
    have hso : splitPendingArgOK R e el = true ∨ splitPendingArgOKDag R e el = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨e, he⟩ (List.mem_attach _ _))
    exact ih e he ⟨R, hso⟩ (by simpa [SymTy.hasBorrows] using hnb)
  | _ => intro _ _ _; cases ‹SymVal› <;> cases ‹SymTy› <;> simp [spShrPointeeHasBorrowsFalse]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_hooks_evalSymVal_plain_det
    {sc : CharonStateCtx T GF Eff pc krate fd}
    {opaqueAdts : List TypeDeclId} {sglobSig : StaticGlobalSig Eff krate fd sc.ctx}
    {Ω : SymState} {vals : SymValEnv sc.ctx} :
    ∀ {v : SymVal} {τ : SymTy} {a₁ a₂ : sc.ctx.carrier τ},
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      v.hasLoans = false → (∀ ℓ', v.containsBorrowRes ℓ' = false) →
      τ.hasBorrows = false →
      (∀ σ τ_b, symValContainsSymBTy σ τ_b v → ∃ e, τ_b = e ∧
        (∀ elemTy' len, τ_b ≠ .slice elemTy' ∨ τ ≠ .array elemTy' len)) →
      EvalSymVal krate opaqueAdts sc.ctx sglobSig Ω vals v τ a₁ →
      EvalSymVal krate opaqueAdts sc.ctx sglobSig Ω vals v τ a₂ →
      a₁ = a₂ := by
  intro v τ a₁ a₂ ⟨R, hok⟩ hnl hnr hnb hnsb hev1 hev2
  induction v using SymVal.ind generalizing τ with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ | boxDerefPtr _ _ | borrowFake _ | variant _ _ _ _ _ =>
    rcases hok with h | h <;> cases τ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | loanMut ℓ_m _ => simp [SymVal.hasLoans] at hnl
  | borrowShr _ _ | borrowMut _ _ =>
    cases τ <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    all_goals simp [SymTy.hasBorrows] at hnb
  | bool b => cases hev1; cases hev2; rfl
  | int it n =>
    cases hev1 with
    | uint _ _ u1 hu1 => cases hev2 with | uint _ _ u2 hu2 => rw [hu1] at hu2; cases hu2; rfl
    | sint _ _ i1 hi1 => cases hev2 with | sint _ _ i2 hi2 => rw [hi1] at hi2; cases hi2; rfl
  | char c => cases hev1; cases hev2; rfl
  | fnDef fp => cases hev1; cases hev2; rfl
  | sym σ ty_s =>
    have hty : ty_s = τ := by
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    subst hty
    cases hev1 with
    | sym hg1 heq1 _ =>
      cases hev2 with
      | sym hg2 _ _ => rw [hg1] at hg2; cases hg2; rfl
      | symSliceAsArray _ _ _ =>
        have : (SymTy.slice _).eqUpToErasedRegions (.array _ _) = true := heq1
        rw [SymTy.eqUpToErasedRegions.eq_def] at this; cases this
    | symSliceAsArray _ heq1 _ =>
      cases hev2 with
      | sym _ heq2 _ =>
        have : (SymTy.slice _).eqUpToErasedRegions (.array _ _) = true := heq2
        rw [SymTy.eqUpToErasedRegions.eq_def] at this; cases this
      | symSliceAsArray hg2 _ _ => rw [‹vals σ (.array _ _) = _›] at hg2; cases hg2; rfl
  | symB σ ty_s =>
    have hty : ty_s = τ := by
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    subst hty
    cases hev1 with
    | symB hg1 _ _ =>
      cases hev2 with
      | symB hg2 _ _ => rw [hg1] at hg2; cases hg2; rfl
      | symBSliceAsArray _ _ _ =>
        obtain ⟨_, hs⟩ := hnsb σ ty_s .symB
        rcases hs _ _ with h | h; exact absurd rfl h; exact absurd rfl h
    | symBSliceAsArray _ _ _ =>
      obtain ⟨_, hs⟩ := hnsb σ ty_s .symB
      rcases hs _ _ with h | h; exact absurd rfl h; exact absurd rfl h
  | box w ih =>
    cases τ with
    | box inner =>
      cases hev1 with | box h1 => cases hev2 with | box h2 =>
        have hok' : ∃ R', splitPendingArgOK R' w inner = true ∨ splitPendingArgOKDag R' w inner = true :=
          ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
        have hih := ih hok' (by simpa [SymVal.hasLoans] using hnl) (fun ℓ' => by simpa [SymVal.containsBorrowRes] using hnr ℓ')
          (by simpa [SymTy.hasBorrows] using hnb) (fun σ τ_b hb => by
            obtain ⟨e, he, hs⟩ := hnsb σ τ_b (.box hb)
            exact ⟨e, he, fun _ _ => Or.inr fun hc => by cases hc⟩) h1 h2
        rw [hih]
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple vs ih =>
    cases τ with
    | tuple τs =>
      cases hev1 with | tuple ht1 heq1 ha1 => cases hev2 with | tuple ht2 heq2 ha2 =>
        have hlen : vs.length = τs.length := by
          rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
        have htup_eq : ∀ {us : List SymVal} {ts : List SymTy} {t₁ t₂ : rightProdType (ts.map sc.ctx.carrier)},
            (∀ u ∈ us, ∀ {t'} {b₁ b₂ : sc.ctx.carrier t'},
              (∃ R', splitPendingArgOK R' u t' = true ∨ splitPendingArgOKDag R' u t' = true) →
              u.hasLoans = false → (∀ ℓ', u.containsBorrowRes ℓ' = false) → t'.hasBorrows = false →
              (∀ σ τ_b, symValContainsSymBTy σ τ_b u → ∃ e, τ_b = e ∧ (∀ el len, τ_b ≠ .slice el ∨ t' ≠ .array el len)) →
              EvalSymVal krate opaqueAdts sc.ctx sglobSig Ω vals u t' b₁ →
              EvalSymVal krate opaqueAdts sc.ctx sglobSig Ω vals u t' b₂ → b₁ = b₂) →
            us.length = ts.length →
            (∀ p ∈ us.zip ts, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true) →
            (∀ u ∈ us, u.hasLoans = false) → (∀ u ∈ us, ∀ ℓ', u.containsBorrowRes ℓ' = false) →
            (∀ t ∈ ts, t.hasBorrows = false) →
            (∀ u ∈ us, ∀ σ τ_b, symValContainsSymBTy σ τ_b u → ∃ e, τ_b = e ∧ ∀ el len, τ_b ≠ .slice el) →
            EvalSymValTuple krate opaqueAdts sc.ctx sglobSig Ω vals us ts t₁ →
            EvalSymValTuple krate opaqueAdts sc.ctx sglobSig Ω vals us ts t₂ →
            t₁ = t₂ := by
          intro us ts t₁ t₂ hih hl hso hnl' hnr' hnb' hsb' e1 e2
          induction e1 generalizing t₂ with
          | nil => cases e2; rfl
          | single h_a =>
            cases e2 with | single h_b =>
              exact hih _ (.head _) ⟨R, hso _ (.head _)⟩ (hnl' _ (.head _)) (hnr' _ (.head _)) (hnb' _ (.head _))
                (fun σ τ_b hb => let ⟨e, he, hs⟩ := hsb' _ (.head _) σ τ_b hb; ⟨e, he, fun el len => Or.inl (hs el len)⟩) h_a h_b
          | cons hhd htl ih_t =>
            cases e2 with | cons hhd2 htl2 =>
              have h1 := hih _ (.head _) ⟨R, hso _ (.head _)⟩ (hnl' _ (.head _)) (hnr' _ (.head _)) (hnb' _ (.head _))
                (fun σ τ_b hb => let ⟨e, he, hs⟩ := hsb' _ (.head _) σ τ_b hb; ⟨e, he, fun el len => Or.inl (hs el len)⟩) hhd hhd2
              have h2 := ih_t (fun z hz => hih z (.tail _ hz)) (Nat.succ.inj hl) (fun q hq => hso q (.tail _ hq))
                (fun z hz => hnl' z (.tail _ hz)) (fun z hz => hnr' z (.tail _ hz)) (fun t ht => hnb' t (.tail _ ht))
                (fun z hz => hsb' z (.tail _ hz)) htl2
              rw [h1, h2]
        have hso : ∀ p ∈ vs.zip τs, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := fun p hp => by
          have hzm : ∃ hx : p.1 ∈ vs, (⟨p.1, hx⟩, p.2) ∈ vs.attach.zip τs := by
            clear hok ih hnl hnr hnb hnsb hev1 hev2 ht1 ht2 ha1 ha2
            induction vs generalizing τs with | nil => cases hp | cons x xs ihx => cases τs with | nil => cases hp | cons y ys =>
              simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
              rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
              obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
          rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
        have hnl' : ∀ f ∈ vs, f.hasLoans = false := fun f hf => by
          rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht
        have hnr' : ∀ f ∈ vs, ∀ ℓ', f.containsBorrowRes ℓ' = false := fun f hf ℓ' => by
          have h := hnr ℓ'; rw [SymVal.containsBorrowRes, List.any_eq_false] at h; exact Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht
        have hnb' : ∀ t ∈ τs, t.hasBorrows = false := fun t ht => by
          rw [SymTy.hasBorrows, List.any_eq_false] at hnb; exact Bool.eq_false_iff.mpr fun hd => hnb ⟨t, ht⟩ (List.mem_attach _ _) hd
        have hsb' : ∀ f ∈ vs, ∀ σ τ_b, symValContainsSymBTy σ τ_b f → ∃ e, τ_b = e ∧ ∀ el len, τ_b ≠ .slice el := fun f hf σ τ_b hb =>
          ⟨τ_b, rfl, fun el len heq => by
            subst heq
            have h0 := hnsb σ (.slice el) (.tuple hf hb)
            rcases h0 with ⟨_, hs⟩; rcases hs el len with hc | hc; exact hc rfl; cases hc⟩
        have hteq := htup_eq (fun u hu t' b₁ b₂ => ih u hu) hlen hso hnl' hnr' hnb' hsb' ht1 ht2
        rw [ha1, ha2, hteq]
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | array et es ih =>
    cases τ with
    | array elemTy len =>
      cases hev1 with
      | array _ _ helems1 =>
        cases hev2 with
        | array _ _ helems2 =>
          have hso : ∀ e ∈ es, splitPendingArgOK R e elemTy = true ∨ splitPendingArgOKDag R e elemTy = true := fun e he => by
            rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))
          have hnl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
            rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht
          have hnr' : ∀ f ∈ es, ∀ ℓ', f.containsBorrowRes ℓ' = false := fun f hf ℓ' => by
            have h := hnr ℓ'; rw [SymVal.containsBorrowRes, List.any_eq_false] at h; exact Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht
          have hnb' : elemTy.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
          have hl : ∀ {gs : List SymVal} {as₁ as₂ : List (sc.ctx.carrier elemTy)},
              (∀ g ∈ gs, g ∈ es) → EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω vals gs elemTy as₁ →
              EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω vals gs elemTy as₂ → as₁ = as₂ := by
            intro gs as₁ as₂ hsub e1 e2; induction e1 generalizing as₂ with
            | nil => cases e2; rfl
            | cons hhd htl ih_l =>
              cases e2 with | cons hhd2 htl2 =>
                have hg := hsub _ (.head _)
                have h1 := ih _ hg ⟨R, hso _ hg⟩ (hnl' _ hg) (hnr' _ hg) hnb' (fun σ τ_b hb => ⟨τ_b, rfl, fun el len => Or.inr fun hc => by cases hc⟩) hhd hhd2
                have h2 := ih_l (fun z hz => hsub z (.tail _ hz)) htl2
                rw [h1, h2]
          rw [hl (fun _ h => h) helems1 helems2]
        | sliceAsArray _ _ _ => cases hok with | inl h => simp [splitPendingArgOK] at h | inr h => simp [splitPendingArgOKDag] at h
      | sliceAsArray _ _ _ => cases hok with | inl h => simp [splitPendingArgOK] at h | inr h => simp [splitPendingArgOKDag] at h
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | slice et es ih =>
    cases τ with
    | slice elemTy =>
      cases hev1 with
      | slice _ helems1 =>
        cases hev2 with
        | slice _ helems2 =>
          have hso : ∀ e ∈ es, splitPendingArgOK R e elemTy = true ∨ splitPendingArgOKDag R e elemTy = true := fun e he => by
            rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨e, he⟩ (List.mem_attach _ _))
          have hnl' : ∀ f ∈ es, f.hasLoans = false := fun f hf => by
            rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨f, hf⟩ (List.mem_attach _ _) ht
          have hnr' : ∀ f ∈ es, ∀ ℓ', f.containsBorrowRes ℓ' = false := fun f hf ℓ' => by
            have h := hnr ℓ'; rw [SymVal.containsBorrowRes, List.any_eq_false] at h; exact Bool.eq_false_iff.mpr fun ht => h ⟨f, hf⟩ (List.mem_attach _ _) ht
          have hnb' : elemTy.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
          have hl : ∀ {gs : List SymVal} {as₁ as₂ : List (sc.ctx.carrier elemTy)},
              (∀ g ∈ gs, g ∈ es) → EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω vals gs elemTy as₁ →
              EvalSymValList krate opaqueAdts sc.ctx sglobSig Ω vals gs elemTy as₂ → as₁ = as₂ := by
            intro gs as₁ as₂ hsub e1 e2; induction e1 generalizing as₂ with
            | nil => cases e2; rfl
            | cons hhd htl ih_l =>
              cases e2 with | cons hhd2 htl2 =>
                have hg := hsub _ (.head _)
                have h1 := ih _ hg ⟨R, hso _ hg⟩ (hnl' _ hg) (hnr' _ hg) hnb' (fun σ τ_b hb => ⟨τ_b, rfl, fun el len => Or.inr fun hc => by cases hc⟩) hhd hhd2
                have h2 := ih_l (fun z hz => hsub z (.tail _ hz)) htl2
                rw [h1, h2]
          rw [hl (fun _ h => h) helems1 helems2]
        | arrayAsSlice _ _ => cases hok with | inl h => simp [splitPendingArgOK] at h | inr h => simp [splitPendingArgOKDag] at h
      | arrayAsSlice _ _ => cases hok with | inl h => simp [splitPendingArgOK] at h | inr h => simp [splitPendingArgOKDag] at h
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h

theorem sp_hooks_ownNestedMutTargetValCore_shrFree_borrowsFalse
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (opaqueSpec : OpaqueBorrowAdtSpec T GF Eff pc)
    (shrPool : RegionVar → List (ShrPlaceBind T GF Eff pc))
    (tk : RegionVar → LLBC.Loan → Nat → MrPlace → IProp GF)
    (γt : LLBCThreadId) (ℓ_outer : LLBC.Loan) :
    ∀ (v : SymVal) (τ : SymTy) (fuel : Nat) (a : sc.ctx.carrier τ)
      (mv : MrValue) (ty_mr : _root_.MiniRust.Ty) (nextIdx : RegionVar → Nat),
      0 < fuel →
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SpNoBorrowSlice v τ →
      ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool tk γt ℓ_outer fuel τ a mv ty_mr nextIdx ⊢@{IProp GF}
        ⌜spShrPointeeHasBorrowsFalse v τ⌝ := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | variant _ _ _ _ _ | ignored _ =>
    intro τ _ _ _ _ _ _ _ _; iintro _; ipureintro; cases ‹SymVal› <;> cases ‹SymTy› <;> simp [spShrPointeeHasBorrowsFalse]
  | borrowShr _ _ =>
    intro τ fuel a mv ty_mr nextIdx hpos ⟨_, hok⟩ _
    cases τ with
    | ref ρ innerSh rk =>
      cases rk with | Mut => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Shared =>
        obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [ownNestedMutTargetValCore.eq_def]; dsimp only
        have hbt : (SymTy.ref ρ innerSh .Shared).hasBorrows = true := rfl
        simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hi : innerSh.hasBorrows = false
        · iintro _; ipureintro; exact hi
        · have hi_t : innerSh.hasBorrows = true := Bool.eq_true_of_not_eq_false hi
          simp only [hi_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          iintro %hf; exact False.elim hf
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | box w ih =>
    intro τ fuel a mv ty_mr nextIdx hpos ⟨R, hok⟩ hnbs
    cases τ with
    | box inner =>
      obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hok' : ∃ R', splitPendingArgOK R' w inner = true ∨ splitPendingArgOKDag R' w inner = true :=
        ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
      rw [ownNestedMutTargetValCore.eq_def]; dsimp only
      by_cases hb : (SymTy.box inner).hasBorrows = false
      · iintro _; ipureintro; exact sp_hooks_shrPointeeHasBorrowsFalse_of_hasBorrows_false ⟨R, hok⟩ hb
      · have hbt : (SymTy.box inner).hasBorrows = true := Bool.eq_true_of_not_eq_false hb
        simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨%_, %_, %_, %_, _, _, Hin⟩
        exact ih inner (fuel' + 1) _ _ _ nextIdx (Nat.succ_pos _) hok' (by simpa [SpNoBorrowSlice] using hnbs) $$ Hin
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut _ w ih =>
    intro τ fuel a mv ty_mr nextIdx hpos ⟨R, hok⟩ hnbs
    cases τ with
    | ref ρ inner kd =>
      cases kd with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
        obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        have hok' : ∃ R', splitPendingArgOK R' w inner = true ∨ splitPendingArgOKDag R' w inner = true :=
          ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
        rw [ownNestedMutTargetValCore.eq_def]; dsimp only
        have hbt : (SymTy.ref ρ inner .Mut).hasBorrows = true := rfl
        simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split
        · iintro %hf; exact False.elim hf
        · split
          · rename_i hnb_i
            iintro _; ipureintro; exact sp_hooks_shrPointeeHasBorrowsFalse_of_hasBorrows_false hok' (by simpa using hnb_i)
          · iintro ⟨%_, %_, %_, %_, %mv_pt, _, _, _, _, Hin⟩
            exact ih inner (fuel' + 1) _ mv_pt _ _ (Nat.succ_pos _) hok' (by simpa [SpNoBorrowSlice] using hnbs) $$ Hin
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple vs ih =>
    intro τ fuel a mv ty_mr nextIdx hpos ⟨R, hok⟩ hnbs
    obtain ⟨τs, rfl, hlen⟩ := (sp_sc_argOK_container_shape hok).1 vs rfl
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hso : ∀ p ∈ vs.zip τs, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := fun p hp => by
      have hzm : ∃ hx : p.1 ∈ vs, (⟨p.1, hx⟩, p.2) ∈ vs.attach.zip τs := by
        clear hpos hok ih hnbs; induction vs generalizing τs with | nil => cases hp | cons x xs ihx => cases τs with | nil => cases hp | cons y ys =>
          simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
          rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
          obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
    have hnbs' : ∀ p ∈ vs.zip τs, SpNoBorrowSlice p.1 p.2 := (by simpa [SpNoBorrowSlice] using hnbs).2
    by_cases hb : (SymTy.tuple τs).hasBorrows = false
    · iintro _; ipureintro; exact sp_hooks_shrPointeeHasBorrowsFalse_of_hasBorrows_false ⟨R, hok⟩ hb
    · have hbt : (SymTy.tuple τs).hasBorrows = true := Bool.eq_true_of_not_eq_false hb
      rw [ownNestedMutTargetValCore.eq_def]; simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases mrTupleParts? mv ty_mr with | none => iintro %hf; exact False.elim hf | some mrParts =>
        dsimp only; split
        · have hlist : ∀ (us : List SymVal) (ts : List SymTy)
              (as' : List (Σ τ : SymTy, sc.ctx.carrier τ)) (mrs : List (MrValue × _root_.MiniRust.Ty)) (ni : RegionVar → Nat),
              (∀ u ∈ us, ∀ t ni' mv' ty' a', (∃ R', splitPendingArgOK R' u t = true ∨ splitPendingArgOKDag R' u t = true) →
                SpNoBorrowSlice u t →
                ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool tk γt ℓ_outer (fuel' + 1) t a' mv' ty' ni' ⊢@{IProp GF}
                  ⌜spShrPointeeHasBorrowsFalse u t⌝) →
              us.length = ts.length → (∀ p ∈ us.zip ts, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true) →
              (∀ p ∈ us.zip ts, SpNoBorrowSlice p.1 p.2) →
              ownNestedMutTargetValCoreList sc.env sc.ctx sc.bridge opaqueSpec shrPool tk γt ℓ_outer (fuel' + 1) ts as' mrs ni ⊢@{IProp GF}
                ⌜∀ p ∈ us.zip ts, spShrPointeeHasBorrowsFalse p.1 p.2⌝ := by
            intro us; induction us with
            | nil => intro ts _ _ _ _ hl _ _; cases ts <;> try simp at hl; iintro _; ipureintro; intro _ hm; cases hm
            | cons u us ihu =>
              intro ts as' mrs ni hih hl hso' hnb_s; cases ts with | nil => simp at hl | cons t ts =>
                cases as' with | nil => rw [ownNestedMutTargetValCoreList.eq_def]; iintro %hf; exact False.elim hf | cons ⟨τ', a'⟩ as' =>
                  cases mrs with | nil => rw [ownNestedMutTargetValCoreList.eq_def]; iintro %hf; exact False.elim hf | cons ⟨mv', ty'⟩ mrs =>
                    rw [ownNestedMutTargetValCoreList.eq_def]; dsimp only; split
                    · subst ‹τ' = t›; iintro ⟨Hhd, Htl⟩
                      ihave %h1 := hih u (.head _) t ni mv' ty' _ ⟨R, hso' _ (.head _)⟩ (hnb_s _ (.head _)) $$ Hhd
                      ihave %h2 := ihu ts as' mrs _ (fun z hz => hih z (.tail _ hz)) (Nat.succ.inj hl) (fun q hq => hso' q (.tail _ hq)) (fun q hq => hnb_s q (.tail _ hq)) $$ Htl
                      ipureintro; intro q hq; rcases List.mem_cons.mp hq with rfl | htl; exact h1; exact h2 q htl
                    · iintro %hf; exact False.elim hf
          iintro Hlist
          ihave %hz := hlist vs τs (unpackRightProd sc.ctx τs (cast (sc.ctx.carrier_tuple τs) a)) mrParts nextIdx
            (fun u hu t ni' mv' ty' a' hok_i hnb_i => ih u hu t (fuel' + 1) a' mv' ty' ni' (Nat.succ_pos _) hok_i hnb_i)
            hlen hso hnbs' $$ Hlist
          ipureintro; exact ⟨hlen, hz⟩
        · iintro %hf; exact False.elim hf
  | array _ es ih =>
    intro τ fuel a mv ty_mr nextIdx hpos ⟨R, hok⟩ hnbs
    obtain ⟨el, len, rfl, hlen⟩ := (sp_sc_argOK_container_shape hok).2.2.1 _ es rfl
    obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hso : ∀ e ∈ es, splitPendingArgOK R e el = true ∨ splitPendingArgOKDag R e el = true := fun e he => by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))
    have hnbs' : ∀ e ∈ es, SpNoBorrowSlice e el := by simpa [SpNoBorrowSlice] using hnbs
    by_cases hb : (SymTy.array el len).hasBorrows = false
    · iintro _; ipureintro; exact sp_hooks_shrPointeeHasBorrowsFalse_of_hasBorrows_false ⟨R, hok⟩ hb
    · have hbt : (SymTy.array el len).hasBorrows = true := Bool.eq_true_of_not_eq_false hb
      rw [ownNestedMutTargetValCore.eq_def]; simp only [hbt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases mrArrayParts? mv ty_mr with | none => iintro %hf; exact False.elim hf | some p =>
        dsimp only; split
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hlist : ∀ (us : List SymVal) (xs : List (sc.ctx.carrier el)) (mvs : List MrValue) (ni : RegionVar → Nat),
              (∀ u ∈ us, ∀ x ni' mv', (∃ R', splitPendingArgOK R' u el = true ∨ splitPendingArgOKDag R' u el = true) →
                SpNoBorrowSlice u el →
                ownNestedMutTargetValCore sc.env sc.ctx sc.bridge opaqueSpec shrPool tk γt ℓ_outer (fuel' + 1) el x mv' p.2 ni' ⊢@{IProp GF}
                  ⌜spShrPointeeHasBorrowsFalse u el⌝) →
              us.length = xs.length → (∀ u ∈ us, splitPendingArgOK R u el = true ∨ splitPendingArgOKDag R u el = true) →
              (∀ u ∈ us, SpNoBorrowSlice u el) →
              ownNestedMutTargetValCoreElemList sc.env sc.ctx sc.bridge opaqueSpec shrPool tk γt ℓ_outer (fuel' + 1) el xs mvs p.2 ni ⊢@{IProp GF}
                ⌜∀ u ∈ us, spShrPointeeHasBorrowsFalse u el⌝ := by
            intro us; induction us with
            | nil => intro _ _ _ _ _ _ _; iintro _; ipureintro; intro _ h; cases h
            | cons u us ihu =>
              intro xs mvs ni hih hl hso' hnb_s; cases xs with | nil => simp at hl | cons x xs =>
                cases mvs with | nil => rw [ownNestedMutTargetValCoreElemList.eq_def]; iintro %hf; exact False.elim hf | cons mv' mvs =>
                  rw [ownNestedMutTargetValCoreElemList.eq_def]; iintro ⟨Hhd, Htl⟩
                  ihave %h1 := hih u (.head _) x ni mv' ⟨R, hso' u (.head _)⟩ (hnb_s u (.head _)) $$ Hhd
                  ihave %h2 := ihu xs mvs _ (fun z hz => hih z (.tail _ hz)) (Nat.succ.inj hl) (fun z hz => hso' z (.tail _ hz)) (fun z hz => hnb_s z (.tail _ hz)) $$ Htl
                  ipureintro; intro z hz; rcases List.mem_cons.mp hz with rfl | htl; exact h1; exact h2 z htl
          exact hlist es (cast (sc.ctx.carrier_array el len) a) p.1 nextIdx
            (fun u hu x ni' mv' hok_i hnb_i => ih u hu el (fuel' + 1) x mv' p.2 ni' (Nat.succ_pos _) hok_i hnb_i)
            (hlen.trans hcond.1.symm) hso hnbs'
        · iintro %hf; exact False.elim hf
  | slice _ es ih =>
    intro τ fuel a mv ty_mr nextIdx hpos ⟨R, hok⟩ hnbs
    obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape hok).2.2.2 _ es rfl
    have hnb_el : el.hasBorrows = false := by simpa [SpNoBorrowSlice] using hnbs
    iintro _; ipureintro; exact sp_hooks_shrPointeeHasBorrowsFalse_of_hasBorrows_false ⟨R, hok⟩ (by simpa [SymTy.hasBorrows] using hnb_el)

theorem sp_hooks_ownValShrOnly_extract_cspiSplitPendingShrReady
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      v.canSplitPendingMut = true →
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SymBOrigTyOk env.krate Γ_symB v τ →
      OwnValShrOnly env L Γ_symB S γt F v τ ⊢@{IProp GF}
        ⌜cspiSplitPendingShrReady env.krate L Γ_symB S F v τ⌝ ∗
        OwnValShrOnly env L Γ_symB S γt F v τ := by
  intro F v τ hcan ⟨R_ok, hsok⟩ hOrig
  induction v using SymVal.ind generalizing F τ R_ok with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ => simp [SymVal.canSplitPendingMut] at hcan
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | borrowFake _ | sym _ _ | loanMut _ _ =>
    iintro H; isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; cases ‹SymVal› <;> trivial
    · iexact H
  | borrowShr ℓ tb =>
    iintro H; cases τ with
    | ref ρ' innerTy rk => cases rk with
      | Mut => unfold OwnValShrOnly at *; rw [ownValShrOnlyCore.eq_def] at H; iexfalso; iexact H
      | Shared =>
        cases hS : S.get? (L ℓ) with
        | none => unfold OwnValShrOnly at *; rw [ownValShrOnlyCore.eq_def] at H; simp [hS] at H
        | some pin => cases hF : F.get? [] ℓ with
          | none => unfold OwnValShrOnly at *; rw [ownValShrOnlyCore.eq_def] at H; simp [hS, hF] at H
          | some q =>
            isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simp [ovsStripPatternsCore, hS, hF]
            · iexact H
    | _ => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | symB σ tb =>
    iintro H; unfold OwnValShrOnly; rw [ownValShrOnlyCore.eq_def]; dsimp only
    cases hg : Γ_symB.get? σ with
    | none => simp [hg] at H
    | some e =>
      have horig_e : e.origTy = τ := hOrig e hg
      rw [hg] at H; dsimp only at H
      icases H with ⟨Hvf, Hin⟩
      icases (sp_hooks_ownValShrOnlyFalse_extract_cspiValShrTokReady env L Γ_symB S γt
        (spEntryAllRegions env.krate e) e.fracMap e.valSym τ) $$ Hvf with ⟨%hrv, Hvf'⟩
      icases (sp_hooks_ownSymBInnerShrOnlyCore_extract_cspiInnerShrTokReady env L Γ_symB S γt
        (spEntryAllRegions env.krate e) e.inner e.valSym e.origTy) $$ Hin with ⟨%hri, Hin'⟩
      isplitr
      · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; refine ⟨e, hg, horig_e, ?_, hri⟩; rw [horig_e]; exact hrv
      · unfold OwnValShrOnly; rw [ownValShrOnlyCore.eq_def]; simp only [↓reduceDIte, hg]; iframe Hvf' Hin'
  | box inner ih =>
    simp only [SymVal.canSplitPendingMut] at hcan
    iintro H; cases τ with
    | box innerTy =>
      have hsok' : splitPendingArgOK R_ok inner innerTy = true ∨ splitPendingArgOKDag R_ok inner innerTy = true := by
        rcases hsok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h
      unfold OwnValShrOnly; rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq]
      icases (ih F.atInner innerTy hcan R_ok hsok' (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)) $$ H with ⟨%hr, H'⟩
      isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simpa [ovsStripPatternsCore] using hr
      · rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq]; iexact H'
    | _ => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut ℓ inner ih =>
    simp only [SymVal.canSplitPendingMut] at hcan
    iintro H; cases τ with
    | ref ρ' innerTy rk => cases rk with
      | Shared => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      | Mut =>
        have hsok' : splitPendingArgOK R_ok inner innerTy = true ∨ splitPendingArgOKDag R_ok inner innerTy = true := by
          rcases hsok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)
        unfold OwnValShrOnly; rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq]
        icases (ih F.atInner innerTy hcan R_ok hsok' (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)) $$ H with ⟨%hr, H'⟩
        isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simpa [ovsStripPatternsCore] using hr
        · rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq]; iexact H'
    | _ => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | variant tyId vid disc fs _ =>
    exact False.elim ((sp_sc_argOK_container_shape hsok).2.1 tyId vid disc fs rfl)
  | tuple fs ih =>
    obtain ⟨τs, rfl, hlen_ft⟩ := (sp_sc_argOK_container_shape hsok).1 fs rfl
    have hcan' : ∀ f ∈ fs, f.canSplitPendingMut = true := fun f hf => by
      rw [SymVal.canSplitPendingMut] at hcan; exact List.all_eq_true.mp hcan ⟨f, hf⟩ (List.mem_attach _ _)
    have hsok_zip : ∀ p ∈ fs.zip τs, splitPendingArgOK R_ok p.1 p.2 = true ∨ splitPendingArgOKDag R_ok p.1 p.2 = true := fun p hp => by
      have hzm : ∃ hx : p.1 ∈ fs, (⟨p.1, hx⟩, p.2) ∈ fs.attach.zip τs := by
        clear hcan hsok hOrig ih hcan'
        induction fs generalizing τs with | nil => cases hp | cons x xs ihx => cases τs with | nil => cases hp | cons y ys =>
          simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
          rcases hp with rfl | htl; exact ⟨.head _, .head _⟩
          obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen_ft); exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
      rcases hsok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec)
    have hOrig_l : SymBOrigTyOkList env.krate Γ_symB fs τs := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
    have hlist : ∀ (F₀ : BorShrFracMap) (k : Nat) (us : List SymVal) (ts' : List SymTy),
        (∀ u ∈ us, ∀ F' t', u.canSplitPendingMut = true →
          (splitPendingArgOK R_ok u t' = true ∨ splitPendingArgOKDag R_ok u t' = true) → SymBOrigTyOk env.krate Γ_symB u t' →
          OwnValShrOnly env L Γ_symB S γt F' u t' ⊢@{IProp GF}
            ⌜cspiSplitPendingShrReady env.krate L Γ_symB S F' u t'⌝ ∗ OwnValShrOnly env L Γ_symB S γt F' u t') →
        us.length = ts'.length → (∀ u ∈ us, u.canSplitPendingMut = true) →
        (∀ p ∈ us.zip ts', splitPendingArgOK R_ok p.1 p.2 = true ∨ splitPendingArgOKDag R_ok p.1 p.2 = true) →
        SymBOrigTyOkList env.krate Γ_symB us ts' →
        ownValShrOnlyListCore env L Γ_symB S γt true F₀ k us ts' ⊢@{IProp GF}
          ⌜cspiSplitPendingShrReadyList env.krate L Γ_symB S F₀ k us ts'⌝ ∗
          ownValShrOnlyListCore env L Γ_symB S γt true F₀ k us ts' := by
      intro F₀ k us; induction us generalizing k with
      | nil => intro ts' _ hl _ _ _; cases ts' with | cons _ _ => simp at hl | nil =>
        rw [ownValShrOnlyListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiSplitPendingShrReadyList.eq_def]; trivial; · iexact H
      | cons u us ihu =>
        intro ts' hih hl hcu hsu hOu; cases ts' with | nil => simp at hl | cons t ts' =>
          rw [SymBOrigTyOkList.eq_def] at hOu; rw [ownValShrOnlyListCore.eq_def]; iintro ⟨Hu, Hus⟩
          icases (hih u (.head _) (F₀.atIdx k) t (hcu u (.head _)) (hsu _ (.head _)) hOu.1) $$ Hu with ⟨%hr1, Hu'⟩
          icases (ihu (k + 1) ts' (fun z hz => hih z (.tail _ hz)) (Nat.succ.inj hl) (fun z hz => hcu z (.tail _ hz)) (fun q hq => hsu q (.tail _ hq)) hOu.2) $$ Hus with ⟨%hr2, Hus'⟩
          isplitr; · ipureintro; rw [cspiSplitPendingShrReadyList.eq_def]; exact ⟨hr1, hr2⟩
          · rw [ownValShrOnlyListCore.eq_def]; iframe Hu' Hus'
    iintro H; unfold OwnValShrOnly at H ⊢; rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq] at H
    icases (hlist F 0 fs τs (fun u hu F' t' => ih u hu F' t') hlen_ft hcan' hsok_zip hOrig_l) $$ H with ⟨%hr, H'⟩
    isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simp [ovsStripPatternsCore, hlen_ft, hr]
    · rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq]; iexact H'
  | array et fs ih =>
    obtain ⟨elemTy, len, rfl, _⟩ := (sp_sc_argOK_container_shape hsok).2.2.1 et fs rfl
    have hcan' : ∀ f ∈ fs, f.canSplitPendingMut = true := fun f hf => by
      rw [SymVal.canSplitPendingMut] at hcan; exact List.all_eq_true.mp hcan ⟨f, hf⟩ (List.mem_attach _ _)
    have hsok_l : ∀ f ∈ fs, splitPendingArgOK R_ok f elemTy = true ∨ splitPendingArgOKDag R_ok f elemTy = true := fun f hf => by
      rcases hsok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _))
    have hOrig_l : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy) := by
      simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
    have hlist : ∀ (F₀ : BorShrFracMap) (k : Nat) (us : List SymVal),
        (∀ u ∈ us, ∀ F' t', u.canSplitPendingMut = true →
          (splitPendingArgOK R_ok u t' = true ∨ splitPendingArgOKDag R_ok u t' = true) → SymBOrigTyOk env.krate Γ_symB u t' →
          OwnValShrOnly env L Γ_symB S γt F' u t' ⊢@{IProp GF}
            ⌜cspiSplitPendingShrReady env.krate L Γ_symB S F' u t'⌝ ∗ OwnValShrOnly env L Γ_symB S γt F' u t') →
        (∀ u ∈ us, u.canSplitPendingMut = true) → (∀ u ∈ us, splitPendingArgOK R_ok u elemTy = true ∨ splitPendingArgOKDag R_ok u elemTy = true) →
        SymBOrigTyOkList env.krate Γ_symB us (List.replicate us.length elemTy) →
        ownValShrOnlyListCore env L Γ_symB S γt true F₀ k us (List.replicate us.length elemTy) ⊢@{IProp GF}
          ⌜cspiSplitPendingShrReadyList env.krate L Γ_symB S F₀ k us (List.replicate us.length elemTy)⌝ ∗
          ownValShrOnlyListCore env L Γ_symB S γt true F₀ k us (List.replicate us.length elemTy) := by
      intro F₀ k us; induction us generalizing k with
      | nil => intro _ _ _ _; rw [ownValShrOnlyListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiSplitPendingShrReadyList.eq_def]; trivial; · iexact H
      | cons u us ihu =>
        intro hih hcu hsu hOu; rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOu
        rw [List.length_cons, List.replicate_succ, ownValShrOnlyListCore.eq_def]; iintro ⟨Hu, Hus⟩
        icases (hih u (.head _) (F₀.atIdx k) elemTy (hcu u (.head _)) (hsu u (.head _)) hOu.1) $$ Hu with ⟨%hr1, Hu'⟩
        icases (ihu (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hcu z (.tail _ hz)) (fun z hz => hsu z (.tail _ hz)) hOu.2) $$ Hus with ⟨%hr2, Hus'⟩
        isplitr; · ipureintro; rw [cspiSplitPendingShrReadyList.eq_def]; exact ⟨hr1, hr2⟩
        · rw [List.length_cons, List.replicate_succ, ownValShrOnlyListCore.eq_def]; iframe Hu' Hus'
    iintro H; unfold OwnValShrOnly at H ⊢; rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq] at H
    icases (hlist F 0 fs (fun u hu F' t' => ih u hu F' t') hcan' hsok_l hOrig_l) $$ H with ⟨%hr, H'⟩
    isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simp [ovsStripPatternsCore]; exact hr
    · rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq]; iexact H'
  | slice et fs ih =>
    obtain ⟨elemTy, rfl⟩ := (sp_sc_argOK_container_shape hsok).2.2.2 et fs rfl
    have hcan' : ∀ f ∈ fs, f.canSplitPendingMut = true := fun f hf => by
      rw [SymVal.canSplitPendingMut] at hcan; exact List.all_eq_true.mp hcan ⟨f, hf⟩ (List.mem_attach _ _)
    have hsok_l : ∀ f ∈ fs, splitPendingArgOK R_ok f elemTy = true ∨ splitPendingArgOKDag R_ok f elemTy = true := fun f hf => by
      rcases hsok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _))
    have hOrig_l : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy) := by
      simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
    have hlist : ∀ (F₀ : BorShrFracMap) (k : Nat) (us : List SymVal),
        (∀ u ∈ us, ∀ F' t', u.canSplitPendingMut = true →
          (splitPendingArgOK R_ok u t' = true ∨ splitPendingArgOKDag R_ok u t' = true) → SymBOrigTyOk env.krate Γ_symB u t' →
          OwnValShrOnly env L Γ_symB S γt F' u t' ⊢@{IProp GF}
            ⌜cspiSplitPendingShrReady env.krate L Γ_symB S F' u t'⌝ ∗ OwnValShrOnly env L Γ_symB S γt F' u t') →
        (∀ u ∈ us, u.canSplitPendingMut = true) → (∀ u ∈ us, splitPendingArgOK R_ok u elemTy = true ∨ splitPendingArgOKDag R_ok u elemTy = true) →
        SymBOrigTyOkList env.krate Γ_symB us (List.replicate us.length elemTy) →
        ownValShrOnlyListCore env L Γ_symB S γt true F₀ k us (List.replicate us.length elemTy) ⊢@{IProp GF}
          ⌜cspiSplitPendingShrReadyList env.krate L Γ_symB S F₀ k us (List.replicate us.length elemTy)⌝ ∗
          ownValShrOnlyListCore env L Γ_symB S γt true F₀ k us (List.replicate us.length elemTy) := by
      intro F₀ k us; induction us generalizing k with
      | nil => intro _ _ _ _; rw [ownValShrOnlyListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiSplitPendingShrReadyList.eq_def]; trivial; · iexact H
      | cons u us ihu =>
        intro hih hcu hsu hOu; rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOu
        rw [List.length_cons, List.replicate_succ, ownValShrOnlyListCore.eq_def]; iintro ⟨Hu, Hus⟩
        icases (hih u (.head _) (F₀.atIdx k) elemTy (hcu u (.head _)) (hsu u (.head _)) hOu.1) $$ Hu with ⟨%hr1, Hu'⟩
        icases (ihu (k + 1) (fun z hz => hih z (.tail _ hz)) (fun z hz => hcu z (.tail _ hz)) (fun z hz => hsu z (.tail _ hz)) hOu.2) $$ Hus with ⟨%hr2, Hus'⟩
        isplitr; · ipureintro; rw [cspiSplitPendingShrReadyList.eq_def]; exact ⟨hr1, hr2⟩
        · rw [List.length_cons, List.replicate_succ, ownValShrOnlyListCore.eq_def]; iframe Hu' Hus'
    iintro H; unfold OwnValShrOnly at H ⊢; rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq] at H
    icases (hlist F 0 fs (fun u hu F' t' => ih u hu F' t') hcan' hsok_l hOrig_l) $$ H with ⟨%hr, H'⟩
    isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simp [ovsStripPatternsCore]; exact hr
    · rw [ownValShrOnlyCore.eq_def, cspi_ovsStripPatterns_eq]; iexact H'

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_hooks_isPlain_of_noBorrows_argOK :
    ∀ {v : SymVal} {τ : SymTy},
      τ.hasBorrows = false →
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      v.hasNoSymB = true → v.hasLoans = false → (∀ ℓ', v.containsBorrowRes ℓ' = false) →
      v.isPlain = true := by
  intro v; induction v using SymVal.ind with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ | borrowFake _ | variant _ _ _ _ _ =>
    intro τ _ ⟨_, hok⟩ _ _ _; rcases hok with h | h <;> cases τ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | loanMut _ _ => intro _ _ _ _ hnl _; simp [SymVal.hasLoans] at hnl
  | symB _ _ => intro _ _ _ hnsb _ _; simp [SymVal.hasNoSymB] at hnsb
  | borrowShr _ _ | borrowMut _ _ =>
    intro τ hnb ⟨_, hok⟩ _ _ _; cases τ <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
    all_goals simp [SymTy.hasBorrows] at hnb
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ =>
    intro _ _ _ _ _ _; simp [SymVal.isPlain]
  | box w ih =>
    intro τ hnb ⟨R, hok⟩ hnsb hnl hnr; cases τ with
    | box inner =>
      simpa [SymVal.isPlain] using ih (by simpa [SymTy.hasBorrows] using hnb)
        ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
        (by simpa [SymVal.hasNoSymB] using hnsb) (by simpa [SymVal.hasLoans] using hnl)
        (fun ℓ' => by simpa [SymVal.containsBorrowRes] using hnr ℓ')
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ hnb ⟨R, hok⟩ hnsb hnl hnr
    obtain ⟨τs, rfl, hlen⟩ := (sp_sc_argOK_container_shape hok).1 fs rfl
    rw [SymVal.isPlain, List.all_eq_true]; intro ⟨f, hf⟩ _
    obtain ⟨k, hkf, rfl⟩ := List.mem_iff_getElem.mp hf
    have hkt : k < τs.length := hlen ▸ hkf
    have hm : (⟨fs[k], hf⟩, τs[k]) ∈ fs.attach.zip τs := by rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hkf], by simp⟩
    have hnb_k : τs[k].hasBorrows = false := by
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb
      exact hnb ⟨τs[k], List.getElem_mem hkt⟩
    have hok_k : splitPendingArgOK R fs[k] τs[k] = true ∨ splitPendingArgOKDag R fs[k] τs[k] = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hm)
    have hsb_k : fs[k].hasNoSymB = true := by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at hnsb
      exact Bool.eq_false_iff.mpr (hnsb ⟨fs[k], hf⟩)
    have hnl_k : fs[k].hasLoans = false := by
      rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨fs[k], hf⟩ (List.mem_attach _ _) ht
    have hnr_k : ∀ ℓ', fs[k].containsBorrowRes ℓ' = false := fun ℓ' => by
      have h := hnr ℓ'; rw [SymVal.containsBorrowRes, List.any_eq_false] at h; exact Bool.eq_false_iff.mpr fun ht => h ⟨fs[k], hf⟩ (List.mem_attach _ _) ht
    exact ih fs[k] hf hnb_k ⟨R, hok_k⟩ hsb_k hnl_k hnr_k
  | array _ es ih =>
    intro τ hnb ⟨R, hok⟩ hnsb hnl hnr
    obtain ⟨el, _, rfl, _⟩ := (sp_sc_argOK_container_shape hok).2.2.1 _ es rfl
    rw [SymVal.isPlain, List.all_eq_true]; intro ⟨e, he⟩ _
    have hok_e : splitPendingArgOK R e el = true ∨ splitPendingArgOKDag R e el = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))
    have hsb_e : e.hasNoSymB = true := by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at hnsb
      exact Bool.eq_false_iff.mpr (hnsb ⟨e, he⟩)
    have hnl_e : e.hasLoans = false := by
      rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨e, he⟩ (List.mem_attach _ _) ht
    have hnr_e : ∀ ℓ', e.containsBorrowRes ℓ' = false := fun ℓ' => by
      have h := hnr ℓ'; rw [SymVal.containsBorrowRes, List.any_eq_false] at h; exact Bool.eq_false_iff.mpr fun ht => h ⟨e, he⟩ (List.mem_attach _ _) ht
    exact ih e he (by simpa [SymTy.hasBorrows] using hnb) ⟨R, hok_e⟩ hsb_e hnl_e hnr_e
  | slice _ es ih =>
    intro τ hnb ⟨R, hok⟩ hnsb hnl hnr
    obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape hok).2.2.2 _ es rfl
    rw [SymVal.isPlain, List.all_eq_true]; intro ⟨e, he⟩ _
    have hok_e : splitPendingArgOK R e el = true ∨ splitPendingArgOKDag R e el = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨e, he⟩ (List.mem_attach _ _))
    have hsb_e : e.hasNoSymB = true := by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at hnsb
      exact Bool.eq_false_iff.mpr (hnsb ⟨e, he⟩)
    have hnl_e : e.hasLoans = false := by
      rw [SymVal.hasLoans, List.any_eq_false] at hnl; exact Bool.eq_false_iff.mpr fun ht => hnl ⟨e, he⟩ (List.mem_attach _ _) ht
    have hnr_e : ∀ ℓ', e.containsBorrowRes ℓ' = false := fun ℓ' => by
      have h := hnr ℓ'; rw [SymVal.containsBorrowRes, List.any_eq_false] at h; exact Bool.eq_false_iff.mpr fun ht => h ⟨e, he⟩ (List.mem_attach _ _) ht
    exact ih e he (by simpa [SymTy.hasBorrows] using hnb) ⟨R, hok_e⟩ hsb_e hnl_e hnr_e

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_hooks_symBOrigTyOk_of_hasNoSymB (krateEnv : Crate) (Γ_symB : SymBValEnv) :
    ∀ (v : SymVal) (τ : SymTy), v.hasNoSymB = true → SymBOrigTyOk krateEnv Γ_symB v τ := by
  have hlist : ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
      (∀ f ∈ fs, ∀ t, f.hasNoSymB = true → SymBOrigTyOk krateEnv Γ_symB f t) →
      (∀ f ∈ fs, f.hasNoSymB = true) → SymBOrigTyOkList krateEnv Γ_symB fs τs := by
    intro k fs; induction fs with
    | nil => intro τs _ _; cases τs <;> rw [SymBOrigTyOkList.eq_def] <;> trivial
    | cons f fs ih =>
      intro τs hih hsb; cases τs with
      | nil => rw [SymBOrigTyOkList.eq_def]; trivial
      | cons t ts =>
        rw [SymBOrigTyOkList.eq_def]
        exact ⟨hih f (.head _) t (hsb f (.head _)), ih ts (fun z hz => hih z (.tail _ hz)) (fun z hz => hsb z (.tail _ hz))⟩
  intro v; induction v using SymVal.ind with
  | symB _ _ => intro _ h; simp [SymVal.hasNoSymB] at h
  | box inner ih =>
    intro τ h; rw [SymBOrigTyOk.eq_def]
    cases ovsStripPatterns τ with | box i => exact ih i (by simpa [SymVal.hasNoSymB] using h) | _ => trivial
  | borrowMut _ inner ih =>
    intro τ h; rw [SymBOrigTyOk.eq_def]
    cases ovsStripPatterns τ with | ref _ i kd => cases kd with | Mut => exact ih i (by simpa [SymVal.hasNoSymB] using h) | Shared => trivial | _ => trivial
  | tuple fs ih =>
    intro τ h
    have hsb : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at h
      exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩)
    rw [SymBOrigTyOk.eq_def]
    cases ovsStripPatterns τ with
    | tuple ts => exact hlist 0 fs ts (fun f hf t => ih f hf t) hsb
    | adt id rs ts cs trs =>
      cases structFieldSymTys? krateEnv id rs ts cs trs with | none => trivial | some fTys =>
        exact hlist 0 fs fTys (fun f hf t => ih f hf t) hsb
    | _ => trivial
  | variant tyId vid disc fs ih =>
    intro τ h
    have hsb : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at h
      exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩)
    rw [SymBOrigTyOk.eq_def]
    cases ovsStripPatterns τ with
    | adt tyId' rs ts cs trs =>
      split
      · cases enumVariantFieldSymTys? krateEnv tyId vid disc rs ts cs trs with | none => trivial | some vTys =>
          exact hlist 0 fs vTys (fun f hf t => ih f hf t) hsb
      · trivial
    | _ => trivial
  | array _ es ih | slice _ es ih =>
    intro τ h
    have hsb : ∀ f ∈ es, f.hasNoSymB = true := fun f hf => by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at h
      exact Bool.eq_false_iff.mpr (h ⟨f, hf⟩)
    rw [SymBOrigTyOk.eq_def]
    cases ovsStripPatterns τ with | array el _ | slice el => exact hlist 0 es _ (fun f hf t => ih f hf t) hsb | _ => trivial
  | _ => intro τ _; rw [SymBOrigTyOk.eq_def]; cases ‹SymVal› <;> trivial

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_hooks_noBorrowRes_of_argOK :
    ∀ {R : List RegionVar} {v : SymVal} {τ : SymTy},
      (splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      ∀ ℓ', v.containsBorrowRes ℓ' = false := by
  intro R v; induction v using SymVal.ind with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ | boxDerefPtr _ _ | borrowFake _ | variant _ _ _ _ _ =>
    intro τ hok _; rcases hok with h | h <;> cases τ <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | symB _ _ | borrowShr _ _ | loanMut _ _ =>
    intro _ _ _; cases ‹SymVal› <;> simp [SymVal.containsBorrowRes]
  | box w ih =>
    intro τ hok ℓ'; cases τ with
    | box i => exact ih (by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h) ℓ'
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut _ w ih =>
    intro τ hok ℓ'; cases τ with
    | ref _ i kd => cases kd with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
      exact ih (by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)) ℓ'
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple fs ih =>
    intro τ hok ℓ'
    obtain ⟨τs, rfl, hlen⟩ := (sp_sc_argOK_container_shape hok).1 fs rfl
    rw [SymVal.containsBorrowRes, List.any_eq_false]; intro ⟨f, hf⟩ _
    obtain ⟨k, hkf, rfl⟩ := List.mem_iff_getElem.mp hf
    have hkt : k < τs.length := hlen ▸ hkf
    have hm : (⟨fs[k], hf⟩, τs[k]) ∈ fs.attach.zip τs := by rw [List.mem_iff_getElem]; exact ⟨k, by simp [hlen, hkf], by simp⟩
    have hok_k : splitPendingArgOK R fs[k] τs[k] = true ∨ splitPendingArgOKDag R fs[k] τs[k] = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hm)
    simp [ih fs[k] hf hok_k ℓ']
  | array _ es ih =>
    intro τ hok ℓ'
    obtain ⟨el, _, rfl, _⟩ := (sp_sc_argOK_container_shape hok).2.2.1 _ es rfl
    rw [SymVal.containsBorrowRes, List.any_eq_false]; intro ⟨e, he⟩ _
    have hok_e : splitPendingArgOK R e el = true ∨ splitPendingArgOKDag R e el = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))
    simp [ih e he hok_e ℓ']
  | slice _ es ih =>
    intro τ hok ℓ'
    obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape hok).2.2.2 _ es rfl
    rw [SymVal.containsBorrowRes, List.any_eq_false]; intro ⟨e, he⟩ _
    have hok_e : splitPendingArgOK R e el = true ∨ splitPendingArgOKDag R e el = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨e, he⟩ (List.mem_attach _ _))
    simp [ih e he hok_e ℓ']

theorem sp_hooks_ownValLoanFrac_noSymB_false_eq
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
      v.hasNoSymB = true →
      ownValLoanFracCore env L Γ Γ_symB S γt false F v τ v_llbc =
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc := by
  have hlist : ∀ (F₀ : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
      (∀ f ∈ fs, ∀ F' t vl, f.hasNoSymB = true →
        ownValLoanFracCore env L Γ Γ_symB S γt false F' f t vl = OwnValLoanFrac env L Γ Γ_symB S γt F' f t vl) →
      (∀ f ∈ fs, f.hasNoSymB = true) →
      ownValLoanFracListCore env L Γ Γ_symB S γt false F₀ k fs τs vs =
        ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k fs τs vs := by
    intro F₀ k fs; induction fs generalizing k with
    | nil => intro τs vs _ _; cases τs <;> cases vs <;> rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
    | cons f fs ih =>
      intro τs vs hih hsb; cases τs with
      | nil => cases vs <;> rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
      | cons t ts => cases vs with
        | nil => rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
        | cons vl vs =>
          rw [ownValLoanFracListCore.eq_def, ownValLoanFracListCore.eq_def]
          congr 1
          · exact hih f (.head _) (F₀.atIdx k) t vl (hsb f (.head _))
          · exact ih (k + 1) ts vs (fun z hz => hih z (.tail _ hz)) (fun z hz => hsb z (.tail _ hz))
  intro F v τ v_llbc hsb; unfold OwnValLoanFrac
  induction v using SymVal.ind generalizing F τ v_llbc with
  | symB _ _ => simp [SymVal.hasNoSymB] at hsb
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    cases τ with
    | pattern b p =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]
      dsimp only
      induction b generalizing p with
      | pattern b₂ p₂ ihb =>
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]
        dsimp only; exact ihb p₂
      | _ =>
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]
        cases ‹SymVal› <;> rfl
    | _ => cases ‹SymVal› <;> rfl
  | box inner ih =>
    have hsb' : inner.hasNoSymB = true := by simpa [SymVal.hasNoSymB] using hsb
    induction τ with
    | pattern b p ihp =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; exact ihp
    | box i =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; dsimp only
      cases v_llbc <;> try rfl
      exact ih F.atInner i _ hsb'
    | _ => rfl
  | borrowMut _ inner ih =>
    have hsb' : inner.hasNoSymB = true := by simpa [SymVal.hasNoSymB] using hsb
    induction τ with
    | pattern b p ihp =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; exact ihp
    | ref ρ i kd =>
      cases kd with | Shared => rfl | Mut =>
        rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; dsimp only
        split <;> split <;> try rfl
        · cases v_llbc <;> try rfl
          exact ih F.atInner i _ hsb'
    | _ => rfl
  | tuple fs ih =>
    have hsb' : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at hsb
      exact Bool.eq_false_iff.mpr (hsb ⟨f, hf⟩)
    induction τ with
    | pattern b p ihp =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; exact ihp
    | tuple τs =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; dsimp only
      cases v_llbc with | tuple vs => split <;> try rfl; exact hlist F 0 fs τs vs ih hsb' | _ => rfl
    | adt id rs ts cs trs =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; dsimp only
      cases structFieldSymTys? env.krate id rs ts cs trs with | none => rfl | some fTys =>
        cases v_llbc with | tuple vs => split <;> try rfl; exact hlist F 0 fs fTys vs ih hsb' | _ => rfl
    | _ => rfl
  | variant tyId vid disc fs ih =>
    have hsb' : ∀ f ∈ fs, f.hasNoSymB = true := fun f hf => by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at hsb
      exact Bool.eq_false_iff.mpr (hsb ⟨f, hf⟩)
    induction τ with
    | pattern b p ihp =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; exact ihp
    | adt tyId' rs ts cs trs =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; dsimp only
      split
      · cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with | none => rfl | some vTys =>
          cases v_llbc with | enum disc' vs => split <;> try rfl; exact hlist F 0 fs vTys vs ih hsb' | _ => rfl
      · rfl
    | _ => rfl
  | array _ es ih =>
    have hsb' : ∀ f ∈ es, f.hasNoSymB = true := fun f hf => by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at hsb
      exact Bool.eq_false_iff.mpr (hsb ⟨f, hf⟩)
    induction τ with
    | pattern b p ihp =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; exact ihp
    | array el len =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; dsimp only
      cases v_llbc with | array vs => split <;> try rfl; exact hlist F 0 es (List.replicate es.length el) vs ih hsb' | _ => rfl
    | _ => rfl
  | slice _ es ih =>
    have hsb' : ∀ f ∈ es, f.hasNoSymB = true := fun f hf => by
      simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at hsb
      exact Bool.eq_false_iff.mpr (hsb ⟨f, hf⟩)
    induction τ with
    | pattern b p ihp =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; exact ihp
    | slice el =>
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def (allowSymB := true)]; dsimp only
      cases v_llbc with | slice vs => exact hlist F 0 es (List.replicate es.length el) vs ih hsb' | _ => rfl
    | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sp_hooks_eqUpToRegions_to_regionShapeEq :
    ∀ {τ₁ τ₂ : SymTy}, τ₁.eqUpToRegions τ₂ = true → RegionShapeEq τ₁ τ₂ := by
  have htr : ∀ (r₁ r₂ : SymTraitRef), r₁.eqUpToRegions r₂ = true → ophShapeEraseTr r₁ = ophShapeEraseTr r₂ := by
    intro r₁; induction r₁ using SymTraitRef.ind with
    | clause _ | selfId => intro r₂ h; cases r₂ <;> first | (rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h) | (simp [SymTraitRef.eqUpToRegions] at h; subst h; rfl) | rfl
    | parentClause b pid ih | itemClause b aid pid ih =>
      intro r₂ h; cases r₂ <;> rw [SymTraitRef.eqUpToRegions.eq_def] at h <;> try cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [ophShapeEraseTr.eq_def, ophShapeEraseTr.eq_def, ih _ h.1, h.2]
    | traitImpl id rs ts cs trs iht ihr =>
      intro r₂ h; cases r₂ with | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h
      | traitImpl id₂ rs₂ ts₂ cs₂ trs₂ =>
        rw [SymTraitRef.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hl1, hz1⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1.1.2
        obtain ⟨hl2, hz2⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h.2
        rw [ophShapeEraseTr.eq_def, ophShapeEraseTr.eq_def]; dsimp only
        rw [h.1.1.1.1, h.1.2]; congr 1
        · have hm : ts.attach.map (fun ⟨t, _⟩ => ophShapeErase t) = ts₂.attach.map (fun ⟨t, _⟩ => ophShapeErase t) := by
            clear h ihr hl2 hz2; induction ts generalizing ts₂ with | nil => cases ts₂ <;> simp_all | cons a as iha => cases ts₂ with | nil => simp at hl1 | cons b bs =>
              simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1
              · exact iht a (.head _) b (hz1 (a, b) (.head _))
              · exact iha (fun z hz => iht z (.tail _ hz)) (Nat.succ.inj hl1) (fun q hq => hz1 q (.tail _ hq))
          exact hm
        · have hm : trs.attach.map (fun ⟨r, _⟩ => ophShapeEraseTr r) = trs₂.attach.map (fun ⟨r, _⟩ => ophShapeEraseTr r) := by
            clear h iht hl1 hz1; induction trs generalizing trs₂ with | nil => cases trs₂ <;> simp_all | cons a as iha => cases trs₂ with | nil => simp at hl2 | cons b bs =>
              simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1
              · exact ihr a (.head _) b (hz2 (a, b) (.head _))
              · exact iha (fun z hz => ihr z (.tail _ hz)) (Nat.succ.inj hl2) (fun q hq => hz2 q (.tail _ hq))
          exact hm
    | builtinOrAuto tid aTys ih =>
      intro r₂ h; cases r₂ with | _ => rw [SymTraitRef.eqUpToRegions.eq_def] at h; cases h
      | builtinOrAuto tid₂ aTys₂ =>
        rw [SymTraitRef.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨hl, hz⟩ := SymTraitRef.eqUpToRegionsAssoc_iff_zip.mp h.2
        rw [ophShapeEraseTr.eq_def, ophShapeEraseTr.eq_def]; dsimp only; rw [h.1]; congr 1
        clear h; induction aTys generalizing aTys₂ with | nil => cases aTys₂ <;> simp_all | cons p ps ihp => cases aTys₂ with | nil => simp at hl | cons q qs =>
          simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1
          · have h1 := hz (p, q) (.head _); simp only [Bool.and_eq_true, beq_iff_eq] at h1
            exact Prod.ext h1.1 (ih p (.head _) q h1.2)
          · exact ihp (fun z hzm => ih z (.tail _ hzm)) (Nat.succ.inj hl) (fun x hx => hz x (.tail _ hx))
  intro τ₁; induction τ₁ using SymTy.ind with
  | scalar _ | rawPtr _ _ | fnDef _ _ | typeVar _ | never =>
    intro τ₂ h; cases τ₂ <;> try (rw [SymTy.eqUpToRegions.eq_def] at h; cases h)
    all_goals (try (rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h))
    all_goals (unfold RegionShapeEq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def]; try simp [*])
  | box _ ih | array _ _ ih | slice _ ih | pattern _ _ ih | ref _ _ _ ih =>
    intro τ₂ h; cases τ₂ <;> try (rw [SymTy.eqUpToRegions.eq_def] at h; cases h)
    all_goals (rw [SymTy.eqUpToRegions.eq_def] at h; try simp only [Bool.and_eq_true, beq_iff_eq] at h)
    all_goals (unfold RegionShapeEq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def]; try (congr 1; first | exact ih _ h.1 | exact ih _ h.2 | exact ih _ h | exact h.2))
  | fnPtr ins out ihi iho =>
    intro τ₂ h; cases τ₂ with | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
    | fnPtr ins₂ out₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true] at h
      obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1
      unfold RegionShapeEq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def]; dsimp only
      congr 1
      · clear h iho; induction ins generalizing ins₂ with | nil => cases ins₂ <;> simp_all | cons a as iha => cases ins₂ with | nil => simp at hl | cons b bs =>
          simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1
          · exact ihi a (.head _) b (hz (a, b) (.head _))
          · exact iha (fun z hzm => ihi z (.tail _ hzm)) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq))
      · exact iho _ h.2
  | tuple elems ih =>
    intro τ₂ h; cases τ₂ with | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
    | tuple elems₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h
      obtain ⟨hl, hz⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h
      unfold RegionShapeEq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def]; dsimp only; congr 1
      clear h; induction elems generalizing elems₂ with | nil => cases elems₂ <;> simp_all | cons a as iha => cases elems₂ with | nil => simp at hl | cons b bs =>
        simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1
        · exact ih a (.head _) b (hz (a, b) (.head _))
        · exact iha (fun z hzm => ih z (.tail _ hzm)) (Nat.succ.inj hl) (fun q hq => hz q (.tail _ hq))
  | adt id rs ts cs trs iht =>
    intro τ₂ h; cases τ₂ with | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
    | adt id₂ rs₂ ts₂ cs₂ trs₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨hl1, hz1⟩ := SymTy.eqUpToRegionsList_iff_zip.mp h.1.1.2
      obtain ⟨hl2, hz2⟩ := SymTraitRef.eqUpToRegionsList_iff_zip.mp h.2
      unfold RegionShapeEq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def]; dsimp only
      rw [h.1.1.1.1, h.1.2]; congr 1
      · clear h hl2 hz2; induction ts generalizing ts₂ with | nil => cases ts₂ <;> simp_all | cons a as iha => cases ts₂ with | nil => simp at hl1 | cons b bs =>
          simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1
          · exact iht a (.head _) b (hz1 (a, b) (.head _))
          · exact iha (fun z hzm => iht z (.tail _ hzm)) (Nat.succ.inj hl1) (fun q hq => hz1 q (.tail _ hq))
      · clear h iht hl1 hz1; induction trs generalizing trs₂ with | nil => cases trs₂ <;> simp_all | cons a as iha => cases trs₂ with | nil => simp at hl2 | cons b bs =>
          simp only [List.attach_cons, List.map_cons, List.map_map]; congr 1
          · exact htr a b (hz2 (a, b) (.head _))
          · exact iha (Nat.succ.inj hl2) (fun q hq => hz2 q (.tail _ hq))
  | traitType tr aid =>
    intro τ₂ h; cases τ₂ with | _ => rw [SymTy.eqUpToRegions.eq_def] at h; cases h
    | traitType tr₂ aid₂ =>
      rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      unfold RegionShapeEq; rw [ophShapeErase.eq_def, ophShapeErase.eq_def, htr _ _ h.1, h.2]
termination_by τ₁ => sizeOf τ₁

theorem sp_hooks_ownValLoanFrac_focus_hole
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (C : SymValCtx) (τ : SymTy) (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal),
      C.insideBorrowMut = false → C.insideLoanShr = false →
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        ∃ (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
          ⌜CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
          (∀ (v_hole' : SymVal) (v_sub' : LLBCVal),
            OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole' τ_sub v_sub' -∗
            OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole') τ (repl v_sub')) := by
  intro C; induction C with
  | hole =>
    intro τ F v_hole v_llbc _ _
    iintro Hfr; iexists τ, v_llbc, id
    isplitr; · ipureintro; exact .hole τ v_llbc
    isplitl [Hfr]; · simpa [BorShrFracMap.atCtx_hole] using Hfr
    · iintro %vh' %vs' Hfr'; simpa [BorShrFracMap.atCtx_hole] using Hfr'
  | borrowMut _ _ => intro _ _ _ _ hnb _; simp [SymValCtx.insideBorrowMut] at hnb
  | loanShr _ _ => intro _ _ _ _ _ hns; simp [SymValCtx.insideLoanShr] at hns
  | box C_i ih =>
    intro τ F v_hole v_llbc hnb hns
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern b p ihp =>
      have hn : ∀ t ℓ' σ' snap, SymVal.box (C_i.plug v_hole) ≠ .bot t ∧ _ := fun _ _ _ _ =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      have hn' : ∀ (vh' : SymVal) t ℓ' σ' snap, SymVal.box (C_i.plug vh') ≠ .bot t ∧ _ := fun _ _ _ _ _ =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      iintro Hfr
      icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).1 $$ Hfr with Hfr'
      icases ihp $$ Hfr' with ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hwand⟩
      iexists τ_sub, v_sub, repl
      isplitr; · ipureintro; exact .pattern hsh
      isplitl [Hsub]; · iexact Hsub
      · iintro %vh' %vs' Hsub'
        iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p (repl vs') (hn' vh')).2
        exact Hwand $$ %vh' %vs' Hsub'
    | box inner =>
      iintro Hfr; cases v_llbc with
      | box p_h iv =>
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) inner p_h iv).1 $$ Hfr with Hfr'
        icases (ih inner F.atInner v_hole iv hnb_i hns_i) $$ Hfr' with ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hwand⟩
        iexists τ_sub, v_sub, fun u => .box p_h (repl u)
        isplitr; · ipureintro; exact .box hsh
        isplitl [Hsub]; · simpa [BorShrFracMap.atCtx_box] using Hsub
        · iintro %vh' %vs' Hsub'
          iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug vh') inner p_h (repl vs')).2
          exact Hwand $$ %vh' %vs' (by simpa [BorShrFracMap.atCtx_box] using Hsub')
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def] at Hfr; iexfalso; iexact Hfr
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | tuple pre C_i post ih =>
    intro τ F v_hole v_llbc hnb hns
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern b p ihp =>
      have hn : ∀ t ℓ' σ' snap, SymVal.tuple (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧ _ := fun _ _ _ _ =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      have hn' : ∀ (vh' : SymVal) t ℓ' σ' snap, SymVal.tuple (pre ++ C_i.plug vh' :: post) ≠ .bot t ∧ _ := fun _ _ _ _ _ =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      iintro Hfr
      icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).1 $$ Hfr with Hfr'
      icases ihp $$ Hfr' with ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hwand⟩
      iexists τ_sub, v_sub, repl
      isplitr; · ipureintro; exact .pattern hsh
      isplitl [Hsub]; · iexact Hsub
      · iintro %vh' %vs' Hsub'
        iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p (repl vs') (hn' vh')).2
        exact Hwand $$ %vh' %vs' Hsub'
    | tuple τs =>
      iintro Hfr; cases v_llbc with
      | tuple vs =>
        icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) τs vs).1 $$ Hfr with
          ⟨%⟨hlen1, hlen2⟩, Hl⟩
        have hlt_t : pre.length < τs.length := by rw [← hlen1]; simp
        have hlt_v : pre.length < vs.length := by rw [hlen2]; simp
        obtain ⟨τ_pre, τ_mid, τ_post, rfl, hτp⟩ := by
          obtain ⟨tm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_t, rfl⟩
          exact ovs_split_list_eq hm
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvsp⟩ := by
          obtain ⟨vm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_v, rfl⟩
          exact ovs_split_list_eq hm
        have hτpost : τ_post.length = post.length := by simp only [List.length_append, List.length_cons] at hlen1; omega
        have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hlen2; omega
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post τ_pre τ_mid τ_post
            vs_pre v_mid vs_post hτp hvsp).1 $$ Hl with ⟨Hm, Hp, Hq⟩
        icases (ih τ_mid (F.atIdx (0 + pre.length)) v_hole v_mid hnb_i hns_i) $$ Hm with ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hwand⟩
        iexists τ_sub, v_sub, fun u => .tuple (vs_pre ++ repl u :: vs_post)
        isplitr; · ipureintro; exact .tuple hτp hτpost hvsp hvpost hsh
        isplitl [Hsub]; · simpa [BorShrFracMap.atCtx_tuple] using Hsub
        · iintro %vh' %vs' Hsub'
          iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug vh' :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ repl vs' :: vs_post)).2
          isplitr; · ipureintro; exact ⟨by simp [hτp, hτpost], by simp [hvsp, hvpost]⟩
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug vh') post τ_pre τ_mid τ_post vs_pre (repl vs') vs_post hτp hvsp).2
          have Hmid' := Hwand $$ %vh' %vs' (by simpa [BorShrFracMap.atCtx_tuple] using Hsub')
          iframe Hmid' Hp Hq
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def] at Hfr; iexfalso; iexact Hfr
    | adt id rs ts cs trs =>
      cases hsf : structFieldSymTys? env.krate id rs ts cs trs with
      | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hsf]
      | some fTys =>
        iintro Hfr; cases v_llbc with
        | tuple vs =>
          icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) id rs ts cs trs fTys vs hsf).1 $$ Hfr with
            ⟨%⟨hlen1, hlen2⟩, Hl⟩
          have hlt_t : pre.length < fTys.length := by rw [← hlen1]; simp
          have hlt_v : pre.length < vs.length := by rw [hlen2]; simp
          obtain ⟨τ_pre, τ_mid, τ_post, heq_ft, hτp⟩ := by
            obtain ⟨tm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_t, rfl⟩
            exact ovs_split_list_eq hm
          obtain ⟨vs_pre, v_mid, vs_post, rfl, hvsp⟩ := by
            obtain ⟨vm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_v, rfl⟩
            exact ovs_split_list_eq hm
          have hτpost : τ_post.length = post.length := by rw [heq_ft] at hlen1; simp only [List.length_append, List.length_cons] at hlen1; omega
          have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hlen2; omega
          irevert Hl; rw [heq_ft]; iintro Hl
          icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post τ_pre τ_mid τ_post
              vs_pre v_mid vs_post hτp hvsp).1 $$ Hl with ⟨Hm, Hp, Hq⟩
          icases (ih τ_mid (F.atIdx (0 + pre.length)) v_hole v_mid hnb_i hns_i) $$ Hm with ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hwand⟩
          iexists τ_sub, v_sub, fun u => .tuple (vs_pre ++ repl u :: vs_post)
          isplitr; · ipureintro; exact .struct hsf (heq_ft ▸ hτp) (by rw [← heq_ft]; exact hτp) hτpost hvsp hvpost hsh
          isplitl [Hsub]; · simpa [BorShrFracMap.atCtx_tuple] using Hsub
          · iintro %vh' %vs' Hsub'
            iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug vh' :: post) id rs ts cs trs fTys (vs_pre ++ repl vs' :: vs_post) hsf).2
            isplitr; · ipureintro; exact ⟨by rw [heq_ft]; simp [hτp, hτpost], by simp [hvsp, hvpost]⟩
            rw [heq_ft]
            iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug vh') post τ_pre τ_mid τ_post vs_pre (repl vs') vs_post hτp hvsp).2
            have Hmid' := Hwand $$ %vh' %vs' (by simpa [BorShrFracMap.atCtx_tuple] using Hsub')
            iframe Hmid' Hp Hq
        | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def] at Hfr; iexfalso; iexact Hfr
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | variant tyId vid disc pre C_i post ih =>
    intro τ F v_hole v_llbc hnb hns
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern b p ihp =>
      have hn : ∀ t ℓ' σ' snap, SymVal.variant tyId vid disc (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧ _ := fun _ _ _ _ =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      have hn' : ∀ (vh' : SymVal) t ℓ' σ' snap, SymVal.variant tyId vid disc (pre ++ C_i.plug vh' :: post) ≠ .bot t ∧ _ := fun _ _ _ _ _ =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      iintro Hfr
      icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).1 $$ Hfr with Hfr'
      icases ihp $$ Hfr' with ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hwand⟩
      iexists τ_sub, v_sub, repl
      isplitr; · ipureintro; exact .pattern hsh
      isplitl [Hsub]; · iexact Hsub
      · iintro %vh' %vs' Hsub'
        iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p (repl vs') (hn' vh')).2
        exact Hwand $$ %vh' %vs' Hsub'
    | adt tyId' rs ts cs trs =>
      by_cases hid : tyId = tyId'
      · subst hid
        cases hef : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hef]
        | some vTys =>
          iintro Hfr; cases v_llbc with
          | enum d' vs =>
            icases (OwnValLoanFrac_enum_iff env L Γ Γ_symB S γt F tyId vid disc (pre ++ C_i.plug v_hole :: post) rs ts cs trs vTys d' vs hef).1 $$ Hfr with
              ⟨%⟨rfl, hlen1, hlen2⟩, Hl⟩
            have hlt_t : pre.length < vTys.length := by rw [← hlen1]; simp
            have hlt_v : pre.length < vs.length := by rw [hlen2]; simp
            obtain ⟨τ_pre, τ_mid, τ_post, heq_vt, hτp⟩ := by
              obtain ⟨tm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_t, rfl⟩
              exact ovs_split_list_eq hm
            obtain ⟨vs_pre, v_mid, vs_post, rfl, hvsp⟩ := by
              obtain ⟨vm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_v, rfl⟩
              exact ovs_split_list_eq hm
            have hτpost : τ_post.length = post.length := by rw [heq_vt] at hlen1; simp only [List.length_append, List.length_cons] at hlen1; omega
            have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hlen2; omega
            irevert Hl; rw [heq_vt]; iintro Hl
            icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post τ_pre τ_mid τ_post
                vs_pre v_mid vs_post hτp hvsp).1 $$ Hl with ⟨Hm, Hp, Hq⟩
            icases (ih τ_mid (F.atIdx (0 + pre.length)) v_hole v_mid hnb_i hns_i) $$ Hm with ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hwand⟩
            iexists τ_sub, v_sub, fun u => .enum disc (vs_pre ++ repl u :: vs_post)
            isplitr; · ipureintro; exact .variant hef (heq_vt ▸ hτp) hτpost hvsp hvpost hsh
            isplitl [Hsub]; · simpa [BorShrFracMap.atCtx_variant] using Hsub
            · iintro %vh' %vs' Hsub'
              iapply (OwnValLoanFrac_enum_iff env L Γ Γ_symB S γt F tyId vid disc (pre ++ C_i.plug vh' :: post) rs ts cs trs vTys disc (vs_pre ++ repl vs' :: vs_post) hef).2
              isplitr; · ipureintro; exact ⟨rfl, by rw [heq_vt]; simp [hτp, hτpost], by simp [hvsp, hvpost]⟩
              rw [heq_vt]
              iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug vh') post τ_pre τ_mid τ_post vs_pre (repl vs') vs_post hτp hvsp).2
              have Hmid' := Hwand $$ %vh' %vs' (by simpa [BorShrFracMap.atCtx_variant] using Hsub')
              iframe Hmid' Hp Hq
          | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def] at Hfr; iexfalso; iexact Hfr
      | unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne hid]
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | array et pre C_i post ih =>
    intro τ F v_hole v_llbc hnb hns
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern b p ihp =>
      have hn : ∀ t ℓ' σ' snap, SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧ _ := fun _ _ _ _ =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      have hn' : ∀ (vh' : SymVal) t ℓ' σ' snap, SymVal.array et (pre ++ C_i.plug vh' :: post) ≠ .bot t ∧ _ := fun _ _ _ _ _ =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      iintro Hfr
      icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).1 $$ Hfr with Hfr'
      icases ihp $$ Hfr' with ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hwand⟩
      iexists τ_sub, v_sub, repl
      isplitr; · ipureintro; exact .pattern hsh
      isplitl [Hsub]; · iexact Hsub
      · iintro %vh' %vs' Hsub'
        iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p (repl vs') (hn' vh')).2
        exact Hwand $$ %vh' %vs' Hsub'
    | array elemTy len =>
      iintro Hfr; cases v_llbc with
      | array vs =>
        icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et (pre ++ C_i.plug v_hole :: post) elemTy len vs).1 $$ Hfr with
          ⟨%⟨hlen1, hlen2⟩, Hl⟩
        have hlt_v : pre.length < vs.length := by rw [hlen2]; simp
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvsp⟩ := by
          obtain ⟨vm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_v, rfl⟩
          exact ovs_split_list_eq hm
        have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hlen2; omega
        have hrep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        irevert Hl; rw [hrep, ovs_replicate_split elemTy pre.length post.length]; iintro Hl
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
            vs_pre v_mid vs_post (by simp) hvsp).1 $$ Hl with ⟨Hm, Hp, Hq⟩
        icases (ih elemTy (F.atIdx (0 + pre.length)) v_hole v_mid hnb_i hns_i) $$ Hm with ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hwand⟩
        iexists τ_sub, v_sub, fun u => .array (vs_pre ++ repl u :: vs_post)
        isplitr; · ipureintro; exact .array hvsp hvpost hsh
        isplitl [Hsub]; · simpa [BorShrFracMap.atCtx_array] using Hsub
        · iintro %vh' %vs' Hsub'
          iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et (pre ++ C_i.plug vh' :: post) elemTy len (vs_pre ++ repl vs' :: vs_post)).2
          isplitr; · ipureintro; exact ⟨by simp [hvsp, hvpost] at hlen1 ⊢; exact hlen1, by simp [hvsp, hvpost]⟩
          rw [show (pre ++ C_i.plug vh' :: post).length = pre.length + 1 + post.length by simp; omega, ovs_replicate_split elemTy pre.length post.length]
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug vh') post
            (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy) vs_pre (repl vs') vs_post (by simp) hvsp).2
          have Hmid' := Hwand $$ %vh' %vs' (by simpa [BorShrFracMap.atCtx_array] using Hsub')
          iframe Hmid' Hp Hq
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def] at Hfr; iexfalso; iexact Hfr
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | slice et pre C_i post ih =>
    intro τ F v_hole v_llbc hnb hns
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern b p ihp =>
      have hn : ∀ t ℓ' σ' snap, SymVal.slice et (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧ _ := fun _ _ _ _ =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      have hn' : ∀ (vh' : SymVal) t ℓ' σ' snap, SymVal.slice et (pre ++ C_i.plug vh' :: post) ≠ .bot t ∧ _ := fun _ _ _ _ _ =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      iintro Hfr
      icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).1 $$ Hfr with Hfr'
      icases ihp $$ Hfr' with ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hwand⟩
      iexists τ_sub, v_sub, repl
      isplitr; · ipureintro; exact .pattern hsh
      isplitl [Hsub]; · iexact Hsub
      · iintro %vh' %vs' Hsub'
        iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p (repl vs') (hn' vh')).2
        exact Hwand $$ %vh' %vs' Hsub'
    | slice elemTy =>
      iintro Hfr; cases v_llbc with
      | slice vs =>
        icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et (pre ++ C_i.plug v_hole :: post) elemTy vs).1 $$ Hfr with ⟨%hlen, Hl⟩
        have hlt_v : pre.length < vs.length := by rw [hlen]; simp
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvsp⟩ := by
          obtain ⟨vm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_v, rfl⟩
          exact ovs_split_list_eq hm
        have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hlen; omega
        have hrep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        irevert Hl; rw [hrep, ovs_replicate_split elemTy pre.length post.length]; iintro Hl
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
            vs_pre v_mid vs_post (by simp) hvsp).1 $$ Hl with ⟨Hm, Hp, Hq⟩
        icases (ih elemTy (F.atIdx (0 + pre.length)) v_hole v_mid hnb_i hns_i) $$ Hm with ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hwand⟩
        iexists τ_sub, v_sub, fun u => .slice (vs_pre ++ repl u :: vs_post)
        isplitr; · ipureintro; exact .slice hvsp hvpost hsh
        isplitl [Hsub]; · simpa [BorShrFracMap.atCtx_slice] using Hsub
        · iintro %vh' %vs' Hsub'
          iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et (pre ++ C_i.plug vh' :: post) elemTy (vs_pre ++ repl vs' :: vs_post)).2
          isplitr; · ipureintro; simp [hvsp, hvpost]
          rw [show (pre ++ C_i.plug vh' :: post).length = pre.length + 1 + post.length by simp; omega, ovs_replicate_split elemTy pre.length post.length]
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug vh') post
            (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy) vs_pre (repl vs') vs_post (by simp) hvsp).2
          have Hmid' := Hwand $$ %vh' %vs' (by simpa [BorShrFracMap.atCtx_slice] using Hsub')
          iframe Hmid' Hp Hq
      | array vs =>
        icases (OwnValLoanFrac_slice_array_iff env L Γ Γ_symB S γt F et (pre ++ C_i.plug v_hole :: post) elemTy vs).1 $$ Hfr with ⟨%hlen, Hl⟩
        have hlt_v : pre.length < vs.length := by rw [hlen]; simp
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvsp⟩ := by
          obtain ⟨vm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_v, rfl⟩
          exact ovs_split_list_eq hm
        have hvpost : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hlen; omega
        have hrep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        irevert Hl; rw [hrep, ovs_replicate_split elemTy pre.length post.length]; iintro Hl
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
            vs_pre v_mid vs_post (by simp) hvsp).1 $$ Hl with ⟨Hm, Hp, Hq⟩
        icases (ih elemTy (F.atIdx (0 + pre.length)) v_hole v_mid hnb_i hns_i) $$ Hm with ⟨%τ_sub, %v_sub, %repl, %hsh, Hsub, Hwand⟩
        iexists τ_sub, v_sub, fun u => .array (vs_pre ++ repl u :: vs_post)
        isplitr; · ipureintro; exact .sliceArray hvsp hvpost hsh
        isplitl [Hsub]; · simpa [BorShrFracMap.atCtx_slice] using Hsub
        · iintro %vh' %vs' Hsub'
          iapply (OwnValLoanFrac_slice_array_iff env L Γ Γ_symB S γt F et (pre ++ C_i.plug vh' :: post) elemTy (vs_pre ++ repl vs' :: vs_post)).2
          isplitr; · ipureintro; simp [hvsp, hvpost]
          rw [show (pre ++ C_i.plug vh' :: post).length = pre.length + 1 + post.length by simp; omega, ovs_replicate_split elemTy pre.length post.length]
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug vh') post
            (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy) vs_pre (repl vs') vs_post (by simp) hvsp).2
          have Hmid' := Hwand $$ %vh' %vs' (by simpa [BorShrFracMap.atCtx_slice] using Hsub')
          iframe Hmid' Hp Hq
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def] at Hfr; iexfalso; iexact Hfr
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf

private theorem cspi_ownValShrOnlyFalse_to_typedValShrTokBag_aux
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) :
    (∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy),
      cspiValShrTokReady env.krate L S R F v τ →
      ownValShrOnlyCore env L Γ_symB S γt false F v τ ⊢@{IProp GF}
        typedValShrTokBag env.krate L S γt R F v τ) := by
  have hlist : ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy),
      (∀ f ∈ fs, ∀ F' t', cspiValShrTokReady env.krate L S R F' f t' →
        ownValShrOnlyCore env L Γ_symB S γt false F' f t' ⊢@{IProp GF}
          typedValShrTokBag env.krate L S γt R F' f t') →
      cspiValShrTokReadyList env.krate L S R F k fs τs →
      ownValShrOnlyListCore env L Γ_symB S γt false F k fs τs ⊢@{IProp GF}
        typedValShrTokBagList env.krate L S γt R F k fs τs := by
    intro F k fs; induction fs generalizing k with
    | nil =>
      intro τs _ _; cases τs <;>
        (rw [ownValShrOnlyListCore.eq_def, typedValShrTokBagList.eq_def]; exact .rfl)
    | cons f fs ih =>
      intro τs hih hr; cases τs with
      | nil => rw [ownValShrOnlyListCore.eq_def, typedValShrTokBagList.eq_def]; exact .rfl
      | cons t ts =>
        rw [cspiValShrTokReadyList.eq_def] at hr
        rw [ownValShrOnlyListCore.eq_def, typedValShrTokBagList.eq_def]
        exact BI.sep_mono (hih f (.head _) (F.atIdx k) t hr.1)
          (ih (k + 1) ts (fun g hg => hih g (.tail _ hg)) hr.2)
  intro F v τ hr
  induction v using SymVal.ind generalizing F τ with
  | borrowShr ℓ tb =>
    rw [cspiValShrTokReady.eq_def] at hr
    rw [ownValShrOnlyCore.eq_def, typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | ref ρ _ kd =>
      cases kd with
      | Mut => exact .rfl
      | Shared =>
        simp only [hst] at hr ⊢
        by_cases hcon : R.contains ρ = true
        · simp only [hcon, ↓reduceIte]
          obtain ⟨hS, hF⟩ := hr hcon
          obtain ⟨pin, hpin⟩ := Option.isSome_iff_exists.mp hS
          obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hF
          rw [hpin, hq]; exact .rfl
        · simp only [hcon, ↓reduceIte]; iintro _; itrivial
    | _ => exact .rfl
  | box inner ih =>
    rw [cspiValShrTokReady.eq_def] at hr
    rw [ownValShrOnlyCore.eq_def, typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | box innerTy =>
      simp only [hst] at hr; exact ih F.atInner innerTy hr
    | _ => exact .rfl
  | tuple fs ih =>
    rw [cspiValShrTokReady.eq_def] at hr
    rw [ownValShrOnlyCore.eq_def, typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | tuple τs =>
      simp only [hst] at hr
      exact hlist F 0 fs τs (fun f hf F' t' => ih f hf F' t') hr
    | adt id rs ts cs trs =>
      simp only [hst] at hr ⊢
      cases hs : structFieldSymTys? env.krate id rs ts cs trs with
      | none => exact .rfl
      | some fTys =>
        simp only [hs] at hr
        exact hlist F 0 fs fTys (fun f hf F' t' => ih f hf F' t') hr
    | _ => exact .rfl
  | variant tyId vid disc fs ih =>
    rw [cspiValShrTokReady.eq_def] at hr
    rw [ownValShrOnlyCore.eq_def, typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | adt tyId' rs ts cs trs =>
      simp only [hst] at hr ⊢
      by_cases hid : (tyId == tyId') = true
      · simp only [hid, ↓reduceIte] at hr ⊢
        cases he : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => exact .rfl
        | some vTys =>
          simp only [he] at hr
          exact hlist F 0 fs vTys (fun f hf F' t' => ih f hf F' t') hr
      · simp only [hid, Bool.false_eq_true, ↓reduceIte]; exact .rfl
    | _ => exact .rfl
  | array _ es ih =>
    rw [cspiValShrTokReady.eq_def] at hr
    rw [ownValShrOnlyCore.eq_def, typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | array elemTy' _ =>
      simp only [hst] at hr
      exact hlist F 0 es (List.replicate es.length elemTy') (fun f hf F' t' => ih f hf F' t') hr
    | _ => exact .rfl
  | slice _ es ih =>
    rw [cspiValShrTokReady.eq_def] at hr
    rw [ownValShrOnlyCore.eq_def, typedValShrTokBag.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | slice elemTy' | array elemTy' _ =>
      simp only [hst] at hr
      exact hlist F 0 es (List.replicate es.length elemTy') (fun f hf F' t' => ih f hf F' t') hr
    | _ => exact .rfl
  | _ =>
    rw [ownValShrOnlyCore.eq_def, typedValShrTokBag.eq_def]
    iintro _; itrivial

theorem cspi_ownSymBInnerShrOnlyCore_to_symBInnerTokBagCore
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      cspiInnerShrTokReady env.krate L S R snap v_sym τ →
      ownSymBInnerShrOnlyCore env L Γ_symB S γt snap v_sym τ ⊢@{IProp GF}
        symBInnerTokBagCore env.krate L S γt R snap v_sym τ := by
  have hlist : ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ s ∈ ss, ∀ f t, cspiInnerShrTokReady env.krate L S R s f t →
        ownSymBInnerShrOnlyCore env L Γ_symB S γt s f t ⊢@{IProp GF}
          symBInnerTokBagCore env.krate L S γt R s f t) →
      cspiInnerShrTokReadyList env.krate L S R ss fs τs →
      ownSymBInnerShrOnlyListCore env L Γ_symB S γt ss fs τs ⊢@{IProp GF}
        symBInnerTokBagListCore env.krate L S γt R ss fs τs := by
    intro ss; induction ss with
    | nil =>
      intro fs τs _ _; cases fs <;> cases τs <;>
        (rw [ownSymBInnerShrOnlyListCore.eq_def, symBInnerTokBagListCore.eq_def]; exact .rfl)
    | cons s ss ih =>
      intro fs τs hih hr
      cases fs with
      | nil => rw [ownSymBInnerShrOnlyListCore.eq_def, symBInnerTokBagListCore.eq_def]; exact .rfl
      | cons f fs =>
        cases τs with
        | nil => rw [ownSymBInnerShrOnlyListCore.eq_def, symBInnerTokBagListCore.eq_def]; exact .rfl
        | cons t ts =>
          rw [cspiInnerShrTokReadyList.eq_def] at hr
          rw [ownSymBInnerShrOnlyListCore.eq_def, symBInnerTokBagListCore.eq_def]
          exact BI.sep_mono (hih s (.head _) f t hr.1)
            (ih fs ts (fun g hg => hih g (.tail _ hg)) hr.2)
  intro snap; induction snap using SymBInnerSnap.ind with
  | none =>
    intro v_sym τ _; rw [ownSymBInnerShrOnlyCore.eq_def, symBInnerTokBagCore.eq_def]; exact .rfl
  | shr v_in F_in sub _ _ _ ih =>
    intro v_sym τ hr
    rw [cspiInnerShrTokReady.eq_def] at hr
    rw [ownSymBInnerShrOnlyCore.eq_def, symBInnerTokBagCore.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | ref _ innerTy kd =>
      cases kd with
      | Mut => exact .rfl
      | Shared =>
        simp only [hst] at hr
        exact BI.sep_mono
          (cspi_ownValShrOnlyFalse_to_typedValShrTokBag_aux env L Γ_symB S γt R F_in v_in innerTy hr.1)
          (ih v_in innerTy hr.2)
    | _ => exact .rfl
  | fields ss ih =>
    intro v_sym τ hr
    rw [cspiInnerShrTokReady.eq_def] at hr
    rw [ownSymBInnerShrOnlyCore.eq_def, symBInnerTokBagCore.eq_def, cspi_ovsStripPatterns_eq]
    cases v_sym <;> cases hst : ovsStripPatternsCore τ <;> try exact .rfl
    · simp only [hst] at hr ⊢
      cases ss with | cons s [] => exact ih s (.head _) _ _ hr | _ => exact .rfl
    · rename_i kd; cases kd with
      | Shared => exact .rfl
      | Mut =>
        simp only [hst] at hr ⊢
        cases ss with | cons s [] => exact ih s (.head _) _ _ hr | _ => exact .rfl
    · simp only [hst] at hr ⊢; split
      · rename_i hl; simp only [hl, ↓reduceIte] at hr
        exact hlist ss _ _ ih hr
      · exact .rfl
    · rename_i fs id rs ts cs trs
      simp only [hst] at hr ⊢
      cases hsf : structFieldSymTys? env.krate id rs ts cs trs with
      | none => exact .rfl
      | some fTys =>
        simp only [hsf] at hr ⊢; split
        · rename_i hl; simp only [hl, ↓reduceIte] at hr
          exact hlist ss fs fTys ih hr
        · exact .rfl
    · rename_i tyId vid disc fs tyId' rs ts cs trs
      simp only [hst] at hr ⊢; split
      · rename_i hid; simp only [hid, ↓reduceIte] at hr
        cases hef : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => exact .rfl
        | some vTys =>
          simp only [hef] at hr ⊢; split
          · rename_i hl; simp only [hl, ↓reduceIte] at hr
            exact hlist ss fs vTys ih hr
          · exact .rfl
      · exact .rfl
    · simp only [hst] at hr ⊢; split
      · rename_i hl; simp only [hl, ↓reduceIte] at hr
        exact hlist ss _ _ ih hr
      · exact .rfl
    · simp only [hst] at hr ⊢; split
      · rename_i hl; simp only [hl, ↓reduceIte] at hr
        exact hlist ss _ _ ih hr
      · exact .rfl
    · simp only [hst] at hr ⊢; split
      · rename_i hl; simp only [hl, ↓reduceIte] at hr
        exact hlist ss _ _ ih hr
      · exact .rfl

/-- `[P2-CSPI-1]` Convert `OwnValShrOnly` (`OwnStateSlotRes`) into `SplitPendingValShrOnly`
    (`OwnValSplitFrac`) under `v.canSplitPendingMut = true` and `cspiSplitPendingShrReady`
    (leaf pin/fraction/`.symB` readiness). -/
theorem OwnValShrOnly_to_SplitPendingValShrOnly
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (F : BorShrFracMap) (v : SymVal) (τ : SymTy)
    (hcan : v.canSplitPendingMut = true)
    (hready : cspiSplitPendingShrReady env.krate L Γ_symB S F v τ) :
    OwnValShrOnly env L Γ_symB S γt F v τ ⊢@{IProp GF}
      SplitPendingValShrOnly env.krate L Γ_symB S γt F v τ := by
  have hlist : ∀ (F₀ : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy),
      (∀ f ∈ fs, ∀ F' t', f.canSplitPendingMut = true →
        cspiSplitPendingShrReady env.krate L Γ_symB S F' f t' →
        ownValShrOnlyCore env L Γ_symB S γt true F' f t' ⊢@{IProp GF}
          SplitPendingValShrOnly env.krate L Γ_symB S γt F' f t') →
      (∀ f ∈ fs, f.canSplitPendingMut = true) →
      cspiSplitPendingShrReadyList env.krate L Γ_symB S F₀ k fs τs →
      ownValShrOnlyListCore env L Γ_symB S γt true F₀ k fs τs ⊢@{IProp GF}
        SplitPendingValShrOnlyList env.krate L Γ_symB S γt F₀ k fs τs := by
    intro F₀ k fs; induction fs generalizing k with
    | nil =>
      intro τs _ _ hr
      cases τs with
      | nil => rw [ownValShrOnlyListCore.eq_def, SplitPendingValShrOnlyList.eq_def]; exact .rfl
      | cons _ _ => rw [cspiSplitPendingShrReadyList.eq_def] at hr; exact False.elim hr
    | cons f fs ih =>
      intro τs hih hcan_fs hr
      cases τs with
      | nil => rw [cspiSplitPendingShrReadyList.eq_def] at hr; exact False.elim hr
      | cons t ts =>
        rw [cspiSplitPendingShrReadyList.eq_def] at hr
        rw [ownValShrOnlyListCore.eq_def, SplitPendingValShrOnlyList.eq_def]
        exact BI.sep_mono
          (hih f (.head _) (F₀.atIdx k) t (hcan_fs f (.head _)) hr.1)
          (ih (k + 1) ts (fun g hg => hih g (.tail _ hg)) (fun g hg => hcan_fs g (.tail _ hg)) hr.2)
  unfold OwnValShrOnly
  induction v using SymVal.ind generalizing F τ with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    simp [SymVal.canSplitPendingMut] at hcan
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | borrowFake _ | sym _ _ | loanMut _ _ =>
    rw [SplitPendingValShrOnly.eq_def]; iintro _; itrivial
  | borrowShr ℓ _ =>
    rw [cspiSplitPendingShrReady.eq_def] at hready
    rw [ownValShrOnlyCore.eq_def, SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | ref _ _ kd =>
      cases kd with
      | Mut => simp [hst] at hready
      | Shared =>
        simp only [hst] at hready ⊢
        obtain ⟨pin, hpin⟩ := Option.isSome_iff_exists.mp hready.1
        obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hready.2
        rw [hpin, hq]; exact .rfl
    | _ => simp [hst] at hready
  | symB σ _ =>
    rw [cspiSplitPendingShrReady.eq_def] at hready
    obtain ⟨e, hget, horig, hrv, hri⟩ := hready
    rw [ownValShrOnlyCore.eq_def, SplitPendingValShrOnly.eq_def]
    simp only [↓reduceDIte, hget]
    subst horig
    exact BI.sep_mono
      (cspi_ownValShrOnlyFalse_to_typedValShrTokBag_aux env L Γ_symB S γt (spEntryAllRegions env.krate e)
        e.fracMap e.valSym e.origTy hrv)
      (cspi_ownSymBInnerShrOnlyCore_to_symBInnerTokBagCore env L Γ_symB S γt (spEntryAllRegions env.krate e)
        e.inner e.valSym e.origTy hri)
  | box inner ih =>
    simp only [SymVal.canSplitPendingMut] at hcan
    rw [cspiSplitPendingShrReady.eq_def] at hready
    rw [ownValShrOnlyCore.eq_def, SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | box innerTy => simp only [hst] at hready; exact ih F.atInner innerTy hcan hready
    | _ => simp [hst] at hready
  | borrowMut _ inner ih =>
    simp only [SymVal.canSplitPendingMut] at hcan
    rw [cspiSplitPendingShrReady.eq_def] at hready
    rw [ownValShrOnlyCore.eq_def, SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | ref _ innerTy kd =>
      cases kd with
      | Shared => simp [hst] at hready
      | Mut => simp only [hst] at hready; exact ih F.atInner innerTy hcan hready
    | _ => simp [hst] at hready
  | tuple fs ih =>
    simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies] at hcan
    rw [cspiSplitPendingShrReady.eq_def] at hready
    rw [ownValShrOnlyCore.eq_def, SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | tuple τs =>
      simp only [hst] at hready
      exact hlist F 0 fs τs (fun f hf F' t' => ih f hf F' t') (fun f hf => hcan ⟨f, hf⟩) hready.2
    | _ => simp [hst] at hready
  | variant _ _ _ fs _ =>
    rw [SplitPendingValShrOnly.eq_def]; iintro _; itrivial
  | array _ es ih =>
    simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies] at hcan
    rw [cspiSplitPendingShrReady.eq_def] at hready
    rw [ownValShrOnlyCore.eq_def, SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | array elemTy _ =>
      simp only [hst] at hready
      exact hlist F 0 es (List.replicate es.length elemTy) (fun f hf F' t' => ih f hf F' t')
        (fun f hf => hcan ⟨f, hf⟩) hready
    | _ => simp [hst] at hready
  | slice _ es ih =>
    simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies] at hcan
    rw [cspiSplitPendingShrReady.eq_def] at hready
    rw [ownValShrOnlyCore.eq_def, SplitPendingValShrOnly.eq_def, cspi_ovsStripPatterns_eq]
    cases hst : ovsStripPatternsCore τ with
    | slice elemTy =>
      simp only [hst] at hready
      exact hlist F 0 es (List.replicate es.length elemTy) (fun f hf F' t' => ih f hf F' t')
        (fun f hf => hcan ⟨f, hf⟩) hready
    | _ => simp [hst] at hready

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_containsRegion_of_giveBackSlotTy?_some {r : RegionVar} (hr : r ≠ .erased) :
    ∀ {τ slotTy : SymTy}, τ.giveBackSlotTy? [r] = some slotTy → τ.containsRegion r = true := by
  intro τ; induction τ using SymTy.ind with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ =>
    intro _ h; rw [SymTy.giveBackSlotTy?] at h; cases h
  | ref ρ inner rk ih =>
    intro slotTy h; cases rk with
    | Shared => rw [SymTy.giveBackSlotTy?] at h; cases h
    | Mut =>
      rw [SymTy.giveBackSlotTy?] at h; dsimp only at h
      by_cases hρ : ([r] : List RegionVar).contains ρ = true
      · have heq : ρ = r := by simpa [List.contains] using hρ
        subst heq; simp [SymTy.containsRegion, hr]
      · simp only [Bool.eq_false_iff.mpr hρ, Bool.false_eq_true, ↓reduceIte] at h
        simp [SymTy.containsRegion, ih h]
  | box inner ih | pattern inner _ ih =>
    intro slotTy h; rw [SymTy.giveBackSlotTy?] at h; simpa [SymTy.containsRegion] using ih h
  | array elem _ ih | slice elem ih =>
    intro slotTy h; rw [SymTy.giveBackSlotTy?] at h; simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨s, hs, _⟩; simpa [SymTy.containsRegion] using ih hs
  | tuple elems ih =>
    intro slotTy h; rw [SymTy.giveBackSlotTy?] at h
    have hne : (elems.attach.filterMap fun ⟨e, he⟩ => e.giveBackSlotTy? [r]) ≠ [] := fun hnil => by
      rw [hnil] at h; simp [combineTupleBackTys] at h
    obtain ⟨t, ht_mem⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filterMap] at ht_mem; rcases ht_mem with ⟨⟨e, he⟩, _, hgb⟩
    simp only [SymTy.containsRegion, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨e, he, ih e he hgb⟩
  | adt id rs ts cs trs ih =>
    intro slotTy h; rw [SymTy.giveBackSlotTy?] at h; dsimp only at h
    split at h
    · rename_i hor; simp only [SymTy.containsRegion, Bool.or_eq_true, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      rcases Bool.or_eq_true _ _ |>.mp hor with hrs | hts
      · left; rw [List.any_eq_true] at hrs; rcases hrs with ⟨ρ, hρ, hrc⟩
        have heq : ρ = r := by simpa [List.contains] using hρ
        subst heq; exact ⟨r, hrc, by simp [hr]⟩
      · left; right; have hne : (ts.attach.filterMap fun ⟨e, he⟩ => e.giveBackSlotTy? [r]) ≠ [] := by simpa using hts
        obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
        rw [List.mem_filterMap] at hs; rcases hs with ⟨⟨e, he⟩, _, hgb⟩
        exact ⟨e, he, ih e he hgb⟩
    · cases h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_nestedMutCount_zero_of_giveBack_none {r : RegionVar} :
    ∀ {v : SymVal} {τ : SymTy},
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SpNoErasedMutRegion v τ →
      τ.giveBackSlotTy? [r] = none →
      spNestedMutCount r v τ = 0 := by
  have hcomb : ∀ (xs : List SymTy), xs ≠ [] → (combineTupleBackTys xs).isSome = true
    | [], h => absurd rfl h | [_], _ => by simp [combineTupleBackTys] | _ :: _ :: _, _ => by simp [combineTupleBackTys]
  intro v; induction v using SymVal.ind with
  | borrowMut ℓ w ih =>
    intro τ ⟨R, hok⟩ hner hgb; cases τ with
    | ref ρ i rk => cases rk with | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h | Mut =>
      have hne_er : ρ ≠ .erased := (by simpa [SpNoErasedMutRegion] using hner).1
      rw [SymTy.giveBackSlotTy?] at hgb; dsimp only at hgb
      have hρ_ne : ρ ≠ r := fun heq => by subst heq; simp [List.contains] at hgb
      have hcf : ([r] : List RegionVar).contains ρ = false := by simp [List.contains, hρ_ne]
      simp only [hcf, Bool.false_eq_true, ↓reduceIte] at hgb
      rw [spNestedMutCount]; simp only [beq_false_of_ne hρ_ne, ↓reduceIte, Nat.zero_add]
      split
      · exact ih ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2)⟩
          (by simpa [SpNoErasedMutRegion] using hner).2 hgb
      · rfl
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | box w ih =>
    intro τ ⟨R, hok⟩ hner hgb; cases τ with
    | box i =>
      rw [spNestedMutCount]
      exact ih ⟨R, by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h⟩
        (by simpa [SpNoErasedMutRegion] using hner) (by simpa [SymTy.giveBackSlotTy?] using hgb)
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple vs ih =>
    intro τ ⟨R, hok⟩ hner hgb
    obtain ⟨ts, rfl, hlen⟩ := (sp_sc_argOK_container_shape hok).1 vs rfl
    have hnone_t : ∀ t ∈ ts, t.giveBackSlotTy? [r] = none := fun t ht => by
      cases hg : t.giveBackSlotTy? [r] with | none => rfl | some s =>
        exfalso; rw [SymTy.giveBackSlotTy?] at hgb
        have hne : (ts.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? [r]) ≠ [] := fun hn => by
          have hf := List.filterMap_eq_nil_iff.mp hn ⟨t, ht⟩ (List.mem_attach _ _); rw [hg] at hf; cases hf
        have hsm := hcomb _ hne; rw [hgb] at hsm; cases hsm
    rw [spNestedMutCount, List.sum_eq_zero_iff]
    intro n hn; simp only [List.mem_map] at hn; rcases hn with ⟨⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩, hm, rfl⟩
    have hv_t : (vᵢ, tᵢ) ∈ vs.zip ts := by
      clear hgb hner ih hok; induction vs generalizing ts with | nil => cases hm | cons x xs ihx => cases ts with | nil => cases hm | cons y ys =>
        simp only [List.attach_cons, List.zip_cons_cons, List.mem_cons] at hm ⊢
        rcases hm with rfl | htl; exact Or.inl rfl
        rw [List.zip_map_left, List.mem_map] at htl; rcases htl with ⟨⟨⟨a, ha⟩, b⟩, hab, heq⟩; cases heq; exact Or.inr (ihx hab (Nat.succ.inj hlen))
    have hok' : splitPendingArgOK R vᵢ tᵢ = true ∨ splitPendingArgOKDag R vᵢ tᵢ = true := by
      rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hm)
    exact ih vᵢ hvᵢ ⟨R, hok'⟩ ((by simpa [SpNoErasedMutRegion] using hner).2 _ hv_t) (hnone_t tᵢ (List.of_mem_zip hv_t).2)
  | array _ es ih =>
    intro τ ⟨R, hok⟩ hner hgb
    obtain ⟨el, len, rfl, _⟩ := (sp_sc_argOK_container_shape hok).2.2.1 _ es rfl
    have hg' : el.giveBackSlotTy? [r] = none := by rw [SymTy.giveBackSlotTy?] at hgb; cases h : el.giveBackSlotTy? [r] <;> simp_all
    rw [spNestedMutCount, List.sum_eq_zero_iff]; intro n hn
    simp only [List.mem_map] at hn; rcases hn with ⟨⟨e, he⟩, _, rfl⟩
    exact ih e he ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨e, he⟩ (List.mem_attach _ _))⟩
      ((by simpa [SpNoErasedMutRegion] using hner) e he) hg'
  | slice _ es ih =>
    intro τ ⟨R, hok⟩ hner hgb
    obtain ⟨el, rfl⟩ := (sp_sc_argOK_container_shape hok).2.2.2 _ es rfl
    have hg' : el.giveBackSlotTy? [r] = none := by rw [SymTy.giveBackSlotTy?] at hgb; cases h : el.giveBackSlotTy? [r] <;> simp_all
    rw [spNestedMutCount, List.sum_eq_zero_iff]; intro n hn
    simp only [List.mem_map] at hn; rcases hn with ⟨⟨e, he⟩, _, rfl⟩
    exact ih e he ⟨R, by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨e, he⟩ (List.mem_attach _ _))⟩
      ((by simpa [SpNoErasedMutRegion] using hner) e he) hg'
  | _ => intro τ ⟨_, hok⟩ _ _; cases τ <;> cases hok <;> simp [splitPendingArgOK, splitPendingArgOKDag, spNestedMutCount] at *

end SlotResWitCoherentFinSection

/-! ## Section 2: Silent Kernel Sanity Canary (`private example`) -/

section SlotCohCanary

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example (ty_b : SymTy) (C : SymValCtx) :
    (C.plug (.bot ty_b)).canSplitPendingMut = false :=
  sp_canSplitPendingMut_plug_bot ty_b C

end SlotCohCanary

end Aeneas.IrisWP
