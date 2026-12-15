/-
  Phase-2 Wave-3B Cleanup, Move, Substitution, & `ExpandSymEnum` State-Relation Soundness
  (`Aeneas.IrisWP.StateRelSoundJoin`, Milestone `M56` Part 2 / `M60`).

  Upgrades `StateRelSoundJoin_stage.lean` to the full Phase-2 20-conjunct `CharonStateInterpBody`
  + 9-field `{extPin}` contract (importing `StateRelSoundJoinCore` and `OwnStateSubstAndDag`):
  1. **Section 1**: `eraseAnon`, `eraseAllAnons`, `weakenToBot`, and `moveToAnon` soundness
     (`_withExtPin` + default-`extPin`, supporting Mode-A `AnonMutPayloads` and Mode-B
     `OwnAnonPolyVals`).
  2. **Section 2**: `substSymB` and `substLoan` step soundness (`CharonStateInterp_substSymB_step*`,
     `CharonStateInterp_substLoan_step*` wrapping `CharonStateInterp_{substSymB,substLoan}_withExtPin`
     with automatic `hnot_ext` via `hwf.countingWF.mutCons.loanFresh_not_mem_extLoans`).
  3. **Section 3**: $N$-variant `ExpandSymEnum` (`M60`) soundness (`ExpandSymEnumBridge`,
     `CharonStateInterp_expandSymEnum{_withExtPin}`).
  4. **Section 4**: `LUpd1` leaf wrappers + `StateRelJoinExtPinStable`.
  5. **Section 5**: Silent kernel surface canaries (zero banned tokens).
-/
import Proofs.Aeneas.IrisWP.StateRelSoundJoinCore
import Proofs.Aeneas.IrisWP.OwnStateSubstAndDag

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

/-! ## Section 0: Mode-B Struct/Compat Detach & `LocalHoleMovePayloadOk.of_pureStepOk` -/

section ModeBLocalHolePayloadOk

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem srj_ownValLoanFrac_modeBOk_nonPat
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) {v_sym : SymVal}
    (hv : v_sym.isMoveToAnonModeBOk = true) {τ : SymTy}
    (hnp : ∀ b pt, τ ≠ .pattern b pt) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      ⌜srjModeBLlbcGood v_llbc = true ∧
        (SymTyIsLeafOrOpaque env.krate τ → srjModeBLlbcLeafShape v_llbc) ∧
        (match τ with
         | .array _ _ | .slice _ | .rawPtr _ _ | .fnPtr _ _ | .never
         | .typeVar _ | .traitType _ _ => False
         | .adt id_s rs ts cs trs => Aeneas.IrisWP.structFieldSymTys? env.krate id_s rs ts cs trs ≠ none
         | _ => True)⌝ ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc := by
  cases v_sym <;> simp [SymVal.isMoveToAnonModeBOk] at hv
  case bool b =>
    cases τ with
    | pattern b' pt => exact absurd rfl (hnp b' pt)
    | scalar sc_s =>
      cases sc_s with
      | Bool =>
        iintro Hfrac; irevert Hfrac; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
        iintro %rfl; isplitr; · { ipureintro; exact ⟨rfl, fun _ => trivial, trivial⟩ }; ipureintro; rfl
      | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
    | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
  case int it n =>
    cases τ with
    | pattern b' pt => exact absurd rfl (hnp b' pt)
    | scalar sc_s =>
      cases sc_s with
      | Integer it' =>
        iintro Hfrac; irevert Hfrac; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
        iintro %⟨he, rfl⟩; isplitr; · { ipureintro; exact ⟨rfl, fun _ => trivial, trivial⟩ }; ipureintro; exact ⟨he, rfl⟩
      | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
    | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
  case char c =>
    cases τ with
    | pattern b' pt => exact absurd rfl (hnp b' pt)
    | scalar sc_s =>
      cases sc_s with
      | Char =>
        iintro Hfrac; irevert Hfrac; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
        iintro %rfl; isplitr; · { ipureintro; exact ⟨rfl, fun _ => trivial, trivial⟩ }; ipureintro; rfl
      | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
    | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
  case fnDef fp =>
    cases τ with
    | pattern b' pt => exact absurd rfl (hnp b' pt)
    | fnDef _ _ =>
      iintro Hfrac; irevert Hfrac; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
      iintro %rfl; isplitr; · { ipureintro; exact ⟨rfl, fun _ => trivial, trivial⟩ }; ipureintro; rfl
    | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
  case box inner =>
    cases τ with
    | pattern b' pt => exact absurd rfl (hnp b' pt)
    | box innerTy =>
      cases v_llbc with
      | box _ _ =>
        iintro Hfrac; isplitr; · { ipureintro; exact ⟨rfl, fun hlo => False.elim hlo, trivial⟩ }; iexact Hfrac
      | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
    | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
  case tuple fs =>
    cases τ with
    | pattern b' pt => exact absurd rfl (hnp b' pt)
    | tuple τs =>
      cases v_llbc with
      | tuple vs =>
        by_cases hlen : (fs.length == τs.length && vs.length == fs.length) = true
        · iintro Hfrac; isplitr
          · ipureintro; refine ⟨rfl, fun hlo => ?_, trivial⟩
            cases τs with
            | cons _ _ => exact False.elim hlo
            | nil =>
              simp only [Bool.and_eq_true, beq_iff_eq, List.length_nil] at hlen
              have h0 : vs.length = 0 := hlen.2.trans hlen.1
              cases vs with | nil => trivial | cons _ _ => simp at h0
          · iexact Hfrac
        · iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          dsimp only; simp only [hlen, Bool.false_eq_true, ↓reduceIte]; iintro %hf; ipureintro; exact hf
      | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
    | adt id_s rs ts cs trs =>
      cases v_llbc with
      | tuple vs =>
        cases hsf : Aeneas.IrisWP.structFieldSymTys? env.krate id_s rs ts cs trs with
        | none =>
          iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          dsimp only; rw [hsf]; iintro %hf; ipureintro; exact hf
        | some _ =>
          iintro Hfrac; isplitr
          · ipureintro; refine ⟨rfl, fun hlo => ?_, by simp [hsf]⟩; unfold SymTyIsLeafOrOpaque at hlo; dsimp only at hlo; rw [hsf] at hlo; cases hlo.1
          · iexact Hfrac
      | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
    | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
  case borrowShr ℓ tb =>
    cases τ with
    | pattern b' pt => exact absurd rfl (hnp b' pt)
    | ref _ innerTy rk =>
      cases rk with
      | Mut => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
      | Shared =>
        iintro Hfrac; irevert Hfrac; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
        cases S.get? (L ℓ) with
        | none => iintro %hf; iexfalso; ipureintro; exact hf
        | some _ =>
          by_cases huns : isUnsizedTarget env innerTy = true
          · simp only [huns, ↓reduceIte]
            iintro ⟨%ℓ_w, %q, %⟨rfl, hFg⟩, Hr⟩
            isplitr; · { ipureintro; exact ⟨rfl, fun _ => trivial, trivial⟩ }
            iexists ℓ_w, q; isplitr; · { ipureintro; exact ⟨rfl, hFg⟩ }; iexact Hr
          · simp only [Bool.eq_false_iff.mpr huns, Bool.false_eq_true, ↓reduceIte]
            iintro ⟨%q, %⟨rfl, hFg⟩, Hr⟩
            isplitr; · { ipureintro; exact ⟨rfl, fun _ => trivial, trivial⟩ }
            iexists q; isplitr; · { ipureintro; exact ⟨rfl, hFg⟩ }; iexact Hr
    | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
  case borrowRes ℓ tb =>
    cases τ with
    | pattern b' pt => exact absurd rfl (hnp b' pt)
    | ref _ innerTy rk =>
      cases rk with
      | Shared => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
      | Mut =>
        iintro Hfrac; irevert Hfrac; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
        cases S.get? (L ℓ) with
        | none => iintro %hf; iexfalso; ipureintro; exact hf
        | some _ =>
          by_cases huns : isUnsizedTarget env innerTy = true
          · simp only [huns, ↓reduceIte]
            iintro ⟨%ℓ_w, %q, %⟨rfl, hFg⟩, Hr⟩
            isplitr; · { ipureintro; exact ⟨rfl, fun hlo => False.elim hlo, trivial⟩ }
            iexists ℓ_w, q; isplitr; · { ipureintro; exact ⟨rfl, hFg⟩ }; iexact Hr
          · simp only [Bool.eq_false_iff.mpr huns, Bool.false_eq_true, ↓reduceIte]
            iintro ⟨%q, %⟨rfl, hFg⟩, Hr⟩
            isplitr; · { ipureintro; exact ⟨rfl, fun hlo => False.elim hlo, trivial⟩ }
            iexists q; isplitr; · { ipureintro; exact ⟨rfl, hFg⟩ }; iexact Hr
    | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
  case borrowFake tb =>
    cases τ with
    | pattern b' pt => exact absurd rfl (hnp b' pt)
    | ref _ _ _ =>
      iintro Hfrac; irevert Hfrac; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
      iintro ⟨%ℓ_f, %p_f, %rfl, Haddr⟩
      isplitr
      · ipureintro; exact ⟨rfl, fun _ => trivial, trivial⟩
      · iexists ℓ_f, p_f; isplitr; · { ipureintro; rfl }; iexact Haddr
    | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
  case borrowMut ℓ inner =>
    cases τ with
    | pattern b' pt => exact absurd rfl (hnp b' pt)
    | ref _ innerTy rk =>
      cases rk with
      | Shared => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf
      | Mut =>
        by_cases huns : isUnsizedTarget env innerTy = true
        · iintro Hfrac; irevert Hfrac; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          dsimp only; simp only [huns, ↓reduceIte]
          cases env.resolveSem? innerTy with
          | none => iintro %hf; iexfalso; ipureintro; exact hf
          | some _ =>
            iintro ⟨%ℓ_w, %p', %v_in, %rfl, Hr⟩
            isplitr; · { ipureintro; exact ⟨rfl, fun hlo => False.elim hlo, trivial⟩ }
            iexists ℓ_w, p', v_in; isplitr; · { ipureintro; rfl }; iexact Hr
        · have huns_f : isUnsizedTarget env innerTy = false := Bool.eq_false_iff.mpr huns
          cases v_llbc with
          | borrowMut _ _ =>
            iintro Hfrac; isplitr; · { ipureintro; exact ⟨rfl, fun hlo => False.elim hlo, trivial⟩ }; iexact Hfrac
          | _ =>
            iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
            dsimp only; simp only [huns_f, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]; iintro %hf; ipureintro; exact hf
    | _ => iintro H; iexfalso; irevert H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; ipureintro; exact hf

theorem srj_ownValLoanFrac_modeBOk_info
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) {v_sym : SymVal}
    (hv : v_sym.isMoveToAnonModeBOk = true) :
    ∀ (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
        ⌜srjModeBLlbcGood v_llbc = true ∧
          (SymTyIsLeafOrOpaque env.krate τ → srjModeBLlbcLeafShape v_llbc) ∧
          (match τ with
           | .array _ _ | .slice _ | .rawPtr _ _ | .fnPtr _ _ | .never
           | .typeVar _ | .traitType _ _ => False
           | .adt id_s rs ts cs trs => Aeneas.IrisWP.structFieldSymTys? env.krate id_s rs ts cs trs ≠ none
           | _ => True)⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc := by
  intro τ v_llbc
  induction τ with
  | pattern base pat ih =>
    have hnot := srj_not_outer_sym_of_modeBOk hv
    iintro Hfrac
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F v_sym base pat v_llbc hnot).mp $$ Hfrac with Hbase
    icases ih $$ Hbase with ⟨%hp, Hbase⟩
    isplitr
    · ipureintro; exact ⟨hp.1, fun hlo => False.elim hlo, trivial⟩
    · iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F v_sym base pat v_llbc hnot).mpr
      iexact Hbase
  | _ => exact srj_ownValLoanFrac_modeBOk_nonPat env L Γ Γ_symB S γt F hv (fun _ _ h => by cases h) v_llbc

theorem srj_ownValLoanFrac_structTuple_unpack
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) {v_sym : SymVal}
    (hv : v_sym.isMoveToAnonModeBOk = true) (τs : List SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_sym (.tuple τs) v_llbc ⊢@{IProp GF}
      ∃ (fs : List SymVal) (vs : List LLBCVal),
        ⌜v_sym = .tuple fs ∧ v_llbc = .tuple vs ∧
          isMoveToAnonModeBOkList fs = true ∧
          fs.length = τs.length ∧ vs.length = fs.length⌝ ∗
        ownValLoanFracListCore env L Γ Γ_symB S γt true F 0 fs τs vs := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
  cases v_sym <;> simp [SymVal.isMoveToAnonModeBOk] at hv
  case tuple fs =>
    cases v_llbc with
    | tuple vs =>
      dsimp only
      by_cases hlen : (fs.length == τs.length && vs.length == fs.length) = true
      · simp only [hlen, ↓reduceIte]
        have ⟨hl1, hl2⟩ : fs.length = τs.length ∧ vs.length = fs.length := by
          simpa [Bool.and_eq_true, beq_iff_eq] using hlen
        iintro Hfl; iexists fs, vs
        isplitr; · { ipureintro; exact ⟨rfl, rfl, hv, hl1, hl2⟩ }; iexact Hfl
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        iintro %hf; exact False.elim hf
    | _ => iintro %hf; exact False.elim hf
  all_goals (iintro %hf; exact False.elim hf)

theorem srj_ownValLoanFrac_structAdt_unpack
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) {v_sym : SymVal}
    (hv : v_sym.isMoveToAnonModeBOk = true)
    {id_s : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {fTys : List SymTy}
    (hsf : Aeneas.IrisWP.structFieldSymTys? env.krate id_s rs ts cs trs = some fTys) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v_sym (.adt id_s rs ts cs trs) v_llbc ⊢@{IProp GF}
      ∃ (fs : List SymVal) (vs : List LLBCVal),
        ⌜v_sym = .tuple fs ∧ v_llbc = .tuple vs ∧
          isMoveToAnonModeBOkList fs = true ∧
          fs.length = fTys.length ∧ vs.length = fs.length⌝ ∗
        ownValLoanFracListCore env L Γ Γ_symB S γt true F 0 fs fTys vs := by
  unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
  cases v_sym <;> simp [SymVal.isMoveToAnonModeBOk] at hv
  case tuple fs =>
    cases v_llbc with
    | tuple vs =>
      dsimp only; rw [hsf]; dsimp only
      by_cases hlen : (fs.length == fTys.length && vs.length == fs.length) = true
      · simp only [hlen, ↓reduceIte]
        have ⟨hl1, hl2⟩ : fs.length = fTys.length ∧ vs.length = fs.length := by
          simpa [Bool.and_eq_true, beq_iff_eq] using hlen
        iintro Hfl; iexists fs, vs
        isplitr; · { ipureintro; exact ⟨rfl, rfl, hv, hl1, hl2⟩ }; iexact Hfl
      · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
        iintro %hf; exact False.elim hf
    | _ => iintro %hf; exact False.elim hf
  all_goals (iintro %hf; exact False.elim hf)

theorem srj_hiResolved_detach
    (env : HiTypeEnv T GF Eff pc) (γt : LLBCThreadId) (p : MrPlace)
    {t : TyApp} {H : HiTyRel T GF Eff pc}
    (hsz_hi : H.semInterp.resolvedTy.pointee.layout.isSized = true)
    (hown : ∀ γt p v, (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v ⊣⊢@{IProp GF}
      H.semInterp.ownPlace γt p v)
    (hna : ∀ γt v, (evalTyAppPreds env.hκ.toInstCtx t).ownNoAddr γt v ⊣⊢@{IProp GF}
      H.semInterp.ownNoAddr γt v)
    {v_llbc : LLBCVal} (hleaf_v : srjModeBLlbcLeafShape v_llbc) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v_llbc ⊢@{IProp GF}
      (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p .bot ∗
      ownValNoAddrAppOpt env.hκ.toInstCtx γt t v_llbc := by
  obtain ⟨hne, hno_out, hno_bot, hno_uc, hno_adt⟩ := srj_leafShape_props hleaf_v
  rw [ownValNoAddrAppOpt_ne_bot env.hκ.toInstCtx γt t hne]
  iintro Hpl; icases (hown γt p v_llbc).mp $$ Hpl with Hhi
  icases (H.semInterp.ownPlace_iff_ownVal γt p v_llbc hsz_hi hno_out hno_bot hno_uc (Or.inr hno_adt)).mp $$ Hhi with
    ⟨%mv, Hpts, _, Hna⟩
  ihave Hun := live_place_pts_to_uninit pc.env p (.own 1) mv H.semInterp.resolvedTy.ty $$ Hpts
  isplitl [Hun]
  · iapply (hown γt p .bot).mpr; iapply (H.semInterp.ownPlace_bot γt p hsz_hi).mpr; iexact Hun
  · iapply (hna γt v_llbc).mpr; iexact Hna

theorem srj_poly_detach_refShr {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Immutable inner))
    (γt : LLBCThreadId) (p : MrPlace) {v_llbc : LLBCVal}
    (hne : v_llbc ≠ .bot) (hnoM : ∀ ℓ, v_llbc ≠ .loanMut ℓ) (hnoS : ∀ ℓ s, v_llbc ≠ .loanShr ℓ s) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v_llbc ⊢@{IProp GF}
      (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p .bot ∗
      ownValNoAddrAppOpt κ γt (.poly id tyApps cArgs trArgs) v_llbc := by
  rw [evalTyAppPreds_poly_ownPlace_bot κ hres hrl htrs hgp γt p, ownValNoAddrAppOpt_ne_bot κ γt _ hne]
  cases v_llbc with
  | bot => exact absurd rfl hne | loanMut ℓ => exact absurd rfl (hnoM ℓ) | loanShr ℓ s => exact absurd rfl (hnoS ℓ s)
  | _ =>
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]
    iintro ⟨%ℓ', %p', %heq, Hpts, _⟩
    ihave Hun := live_place_pts_to_uninit pc.env p (.own 1) (.Ptr p'.ptr) rty.ty $$ Hpts
    isplitl [Hun]; · iexact Hun
    rw [heq, evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]; iexists ℓ'; ipureintro; rfl

theorem srj_poly_detach_refMut {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Ref .Mutable inner))
    (γt : LLBCThreadId) (p : MrPlace) {v_llbc : LLBCVal}
    (hne : v_llbc ≠ .bot) (hnoM : ∀ ℓ, v_llbc ≠ .loanMut ℓ) (hnoS : ∀ ℓ s, v_llbc ≠ .loanShr ℓ s) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v_llbc ⊢@{IProp GF}
      (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p .bot ∗
      ownValNoAddrAppOpt κ γt (.poly id tyApps cArgs trArgs) v_llbc := by
  rw [evalTyAppPreds_poly_ownPlace_bot κ hres hrl htrs hgp γt p, ownValNoAddrAppOpt_ne_bot κ γt _ hne]
  cases v_llbc with
  | bot => exact absurd rfl hne | loanMut ℓ => exact absurd rfl (hnoM ℓ) | loanShr ℓ s => exact absurd rfl (hnoS ℓ s)
  | borrowMut ℓ' v_in =>
    rw [evalTyAppPreds_poly_ownPlace_refMut κ hres hrl htrs hgp γt p ℓ' v_in,
        evalTyAppPreds_poly_ownNoAddr_refMut κ hres hrl htrs hgp γt ℓ' v_in]
    iintro ⟨%p', Hpts, Haddr, Hin⟩
    ihave Hun := live_place_pts_to_uninit pc.env p (.own 1) (.Ptr p'.ptr) rty.ty $$ Hpts
    isplitl [Hun]; · iexact Hun
    iexists p'; iframe Haddr Hin
  | borrowRes ℓ' =>
    rw [evalTyAppPreds_poly_ownPlace_refMut_borrowRes κ hres hrl htrs hgp γt p ℓ',
        evalTyAppPreds_poly_ownNoAddr_refMut_borrowRes κ hres hrl htrs hgp γt ℓ']
    iintro ⟨%p', Hpts, _⟩
    ihave Hun := live_place_pts_to_uninit pc.env p (.own 1) (.Ptr p'.ptr) rty.ty $$ Hpts
    isplitl [Hun]; · iexact Hun
    itrivial
  | _ =>
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]; iintro %hf; exact False.elim hf

theorem srj_poly_detach_box {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {inner : PolyTyId} {alloc? : Option PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Box inner alloc?))
    (γt : LLBCThreadId) (p : MrPlace) {v_llbc : LLBCVal}
    (hne : v_llbc ≠ .bot) (hnoM : ∀ ℓ, v_llbc ≠ .loanMut ℓ) (hnoS : ∀ ℓ s, v_llbc ≠ .loanShr ℓ s) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v_llbc ⊢@{IProp GF}
      (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p .bot ∗
      ownValNoAddrAppOpt κ γt (.poly id tyApps cArgs trArgs) v_llbc := by
  rw [evalTyAppPreds_poly_ownPlace_bot κ hres hrl htrs hgp γt p, ownValNoAddrAppOpt_ne_bot κ γt _ hne]
  cases v_llbc with
  | bot => exact absurd rfl hne | loanMut ℓ => exact absurd rfl (hnoM ℓ) | loanShr ℓ s => exact absurd rfl (hnoS ℓ s)
  | box p' inner_v =>
    rw [evalTyAppPreds_poly_ownPlace_box κ hres hrl htrs hgp γt p p' inner_v,
        evalTyAppPreds_poly_ownNoAddr_box κ hres hrl htrs hgp γt p' inner_v]
    iintro ⟨%bid, %sz, %al, %hpure, Hpts, Htok, Hin⟩
    ihave Hun := live_place_pts_to_uninit pc.env p (.own 1) (.Ptr p'.ptr) rty.ty $$ Hpts
    isplitl [Hun]; · iexact Hun
    iexists bid, sz, al; isplitr; · { ipureintro; exact hpure }; iframe Htok Hin
  | _ =>
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]; iintro %hf; exact False.elim hf

theorem srj_poly_detach_adtBox {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef} {inner : PolyTyId}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hna : ∀ inner', adt.kind ≠ .Alias inner')
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none) (hbox : adt.isBox = true) (ht0 : tArgs[0]? = some inner)
    (γt : LLBCThreadId) (p : MrPlace) {v_llbc : LLBCVal}
    (hne : v_llbc ≠ .bot) (hnoM : ∀ ℓ, v_llbc ≠ .loanMut ℓ) (hnoS : ∀ ℓ s, v_llbc ≠ .loanShr ℓ s) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p v_llbc ⊢@{IProp GF}
      (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownPlace γt p .bot ∗
      ownValNoAddrAppOpt κ γt (.poly id tyApps cArgs trArgs) v_llbc := by
  rw [evalTyAppPreds_poly_ownPlace_bot κ hres hrl htrs hgp γt p, ownValNoAddrAppOpt_ne_bot κ γt _ hne]
  cases v_llbc with
  | bot => exact absurd rfl hne | loanMut ℓ => exact absurd rfl (hnoM ℓ) | loanShr ℓ s => exact absurd rfl (hnoS ℓ s)
  | box p' inner_v =>
    rw [evalTyAppPreds_poly_ownPlace_adtBox κ hres hrl htrs hgp hadt hna hct hnone hbox ht0 γt p p' inner_v,
        evalTyAppPreds_poly_ownNoAddr_adtBox κ hres hrl htrs hgp hadt hna hct hnone hbox ht0 γt p' inner_v]
    iintro ⟨%bid, %sz, %al, %hpure, Hpts, Htok, Hin⟩
    ihave Hun := live_place_pts_to_uninit pc.env p (.own 1) (.Ptr p'.ptr) rty.ty $$ Hpts
    isplitl [Hun]; · iexact Hun
    iexists bid, sz, al; isplitr; · { ipureintro; exact hpure }; iframe Htok Hin
  | _ =>
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hnone, hbox, ht0, ↓reduceIte]
    cases hk : adt.kind with
    | Alias inner' => exact absurd hk (hna inner')
    | _ => iintro %hf; exact False.elim hf

private theorem srj_poly_bot_uninit {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {fid : PolyTyId} {subApps : List TyApp} {mConsts' : List Int} {subTrArgs : List (TraitArg TyApp)}
    {rty_i : ResolvedTy} (γt : LLBCThreadId) (p : MrPlace)
    (hres : TyApp.resolve? T pc κ (.poly fid subApps mConsts' subTrArgs) false 64 = .ok rty_i) :
    (evalTyAppPreds κ (.poly fid subApps mConsts' subTrArgs)).ownPlace γt p .bot =
      live_place_pts_uninit T pc.env p (.own 1) rty_i.ty := by
  have h0 := hres
  rw [← TyApp.polyWith_true, TyApp.resolve?_polyWith pc κ true fid subApps mConsts' subTrArgs false 64] at h0
  cases hrl : TyApp.resolveList? T pc κ subApps true 64 with
  | error _ => simp [hrl, bind, Except.bind] at h0
  | ok rTys' =>
    simp only [hrl, bind, Except.bind] at h0
    cases htrs : TyApp.resolveTraitArgs? T pc κ subTrArgs with
    | error _ => simp [htrs] at h0
    | ok rTrs' =>
      simp only [htrs] at h0; unfold MiniRust.Poly.resolvePoly? at h0; dsimp only at h0
      cases hgp : getPolyTy? pc.bundle fid with
      | error _ => simp [hgp, bind, Except.bind] at h0
      | ok pty' =>
        exact evalTyAppPreds_poly_ownPlace_bot κ hres hrl htrs hgp γt p

private theorem srj_struct_fields_detach
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    {subApps : List TyApp} {mConsts' : List Int} {subTrArgs : List (TraitArg TyApp)}
    (htr_sub : ∀ x ∈ subApps, TyApp.TraitRefsWf T pc.env.prog x)
    (htr_subTrs : ∀ ta ∈ subTrArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta) :
    ∀ (k : Nat) (fs : List SymVal) (fTys : List SymTy) (fids : List PolyTyId)
      (sfs : List (Offset × _root_.MiniRust.Ty)) (vs : List LLBCVal),
      isMoveToAnonModeBOkList fs = true →
      fs.length = fTys.length → fTys.length = sfs.length → fTys.length = fids.length →
      vs.length = fs.length →
      (∀ (i : Nat) fid off fty,
        fids[i]? = some fid → sfs[i]? = some (off, fty) →
        ∃ rty_i : ResolvedTy,
          TyApp.resolve? T pc env.hκ.toInstCtx (.poly fid subApps mConsts' subTrArgs) false 64 = .ok rty_i ∧
          rty_i.ty = fty) →
      (∀ (i : Nat) τᵢ fid (F' : BorShrFracMap) (v_s : SymVal) (p' : MrPlace) (v_l : LLBCVal),
        fTys[i]? = some τᵢ → fids[i]? = some fid →
        TyApp.TraitRefsWf T pc.env.prog (.poly fid subApps mConsts' subTrArgs) →
        v_s.isMoveToAnonModeBOk = true →
        (evalTyAppPreds env.hκ.toInstCtx (.poly fid subApps mConsts' subTrArgs)).ownPlace γt p' v_l ∗
          OwnValLoanFrac env L Γ Γ_symB S γt F' v_s τᵢ v_l ⊢@{IProp GF}
          (evalTyAppPreds env.hκ.toInstCtx (.poly fid subApps mConsts' subTrArgs)).ownPlace γt p' .bot ∗
          ownValNoAddrAppOpt env.hκ.toInstCtx γt (.poly fid subApps mConsts' subTrArgs) v_l ∗
          OwnValLoanFrac env L Γ Γ_symB S γt F' v_s τᵢ v_l) →
      evalOwnPlaceFieldList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx)
          (fids.map fun fid => .poly fid subApps mConsts' subTrArgs) p sfs γt vs 64 ∗
        ownValLoanFracListCore env L Γ Γ_symB S γt true F k fs fTys vs ⊢@{IProp GF}
        ([∗list] sf ∈ sfs, live_place_pts_uninit T pc.env (placeOffset p sf.1) (.own 1) sf.2) ∗
        evalOwnNoAddrList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx)
          (fids.map fun fid => .poly fid subApps mConsts' subTrArgs) γt vs 64 ∗
        ownValLoanFracListCore env L Γ Γ_symB S γt true F k fs fTys vs
  | _, [], [], [], [], [], _, _, _, _, _, _, _ => by
    simp only [List.map_nil]
    rw [evalOwnPlaceFieldList.eq_1, evalOwnNoAddrList.eq_1, ownValLoanFracListCore.eq_1]
    iintro ⟨_, _⟩
    isplitr; · { iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial }
    isplitr <;> itrivial
  | k, f :: fs, τᵢ :: fTys, fid :: fids, (off, fty) :: sfs, v :: vs,
      hv_all, hl1, hl2, hl3, hl4, hres_fn, ih_field => by
    simp only [isMoveToAnonModeBOkList, Bool.and_eq_true] at hv_all
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl1 hl2 hl3 hl4
    simp only [List.map_cons]
    rw [evalOwnPlaceFieldList.eq_2, evalOwnNoAddrList.eq_2, ownValLoanFracListCore.eq_2,
        ← evalTyAppPreds_ownPlace, ← evalTyAppPreds_ownNoAddr]
    obtain ⟨rty_i, hres_i, hty_i⟩ := hres_fn 0 fid off fty rfl rfl
    have htr_i : TyApp.TraitRefsWf T pc.env.prog (.poly fid subApps mConsts' subTrArgs) :=
      TyApp.traitRefsWf_poly.mpr ⟨htr_sub, htr_subTrs⟩
    have hfl_eq : ownValLoanFracCore env L Γ Γ_symB S γt true (F.atIdx k) f τᵢ v =
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx k) f τᵢ v := by unfold OwnValLoanFrac; rfl
    rw [hfl_eq]
    iintro ⟨⟨Hpl_hd, Hpl_tl⟩, ⟨Hfr_hd, Hfr_tl⟩⟩
    icases (srj_ownValLoanFrac_modeBOk_info env L Γ Γ_symB S γt (F.atIdx k) hv_all.1 τᵢ v) $$ Hfr_hd with ⟨%hinfo, Hfr_hd⟩
    have hne_v : v ≠ .bot := (srj_outerOk_of_good hinfo.1).1
    icases (ih_field 0 τᵢ fid (F.atIdx k) f (placeOffset p off) v rfl rfl htr_i hv_all.1) $$ [Hpl_hd Hfr_hd] with
      ⟨Hbot_hd, Hna_hd, Hfr_hd⟩
    · iframe Hpl_hd Hfr_hd
    irevert Hbot_hd; rw [srj_poly_bot_uninit env.hκ.toInstCtx γt (placeOffset p off) hres_i, hty_i]; iintro Hbot_hd
    irevert Hna_hd; rw [ownValNoAddrAppOpt_ne_bot env.hκ.toInstCtx γt _ hne_v]; iintro Hna_hd
    icases (srj_struct_fields_detach env L Γ Γ_symB S γt F p htr_sub htr_subTrs (k + 1) fs fTys fids sfs vs
      hv_all.2 hl1 hl2 hl3 hl4
      (fun i fid' off' fty' h1 h2 => hres_fn (i + 1) fid' off' fty' h1 h2)
      (fun i τ' fid' F' vs' p' vl' h1 h2 => ih_field (i + 1) τ' fid' F' vs' p' vl' h1 h2)) $$
      [Hpl_tl Hfr_tl] with ⟨Hun_tl, Hna_tl, Hfr_tl⟩
    · iframe Hpl_tl Hfr_tl
    isplitl [Hbot_hd Hun_tl]
    · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hbot_hd Hun_tl
    isplitl [Hna_hd Hna_tl]; · iframe Hna_hd Hna_tl
    iframe Hfr_hd Hfr_tl
  | _, [], _ :: _, _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _, _ :: _, [], _, _, _, _, h, _, _, _, _, _ => by simp at h
  | _, _ :: _, _ :: _, [], _, _, _, _, _, h, _, _, _ => by simp at h
  | _, _ :: _, _ :: _, _ :: _, [], _, _, _, h, _, _, _, _ => by simp at h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, _, h, _, _ => by simp at h

private theorem srj_poly_sub_traitRefsWf {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {adt : PolyAdtDecl} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (htr : TyApp.TraitRefsWf T pc.env.prog (.poly id tyApps cArgs trArgs)) :
    (∀ x ∈ mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs, TyApp.TraitRefsWf T pc.env.prog x) ∧
      (∀ ta ∈ buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits',
        TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta) := by
  have htr_p := TyApp.traitRefsWf_poly.mp htr
  have hmonoWf : LLBC.Poly.MonoEnvWf T pc.env.prog
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
    LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc κ htr_p.1 hrl)
      (TyApp.resolveTraitArgs?_wf pc κ htr_p.2 htrs)
      (fun _ h => by cases h)
  exact ⟨mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htr_p.1 htr_p.2 true (cArgs := cArgs),
    buildTraitArgs_traitRefsWf (bundle := pc.bundle) (cArgs := cArgs) (trIds := trArgs') htr_p.1 htr_p.2
      (resolveConstsAndTraitsLocal_traitsWf _ hmonoWf cArgs' trArgs' mConsts' rTraits' hct)⟩

private theorem srj_adtAlias_sub_traitRefsWf {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {inner : PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (_hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (_hadt : findAdt? pc.bundle declId = .ok adt)
    (_hkind : adt.kind = .Alias inner)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (htr : TyApp.TraitRefsWf T pc.env.prog (.poly id tyApps cArgs trArgs)) :
    TyApp.TraitRefsWf T pc.env.prog
      (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) :=
  TyApp.traitRefsWf_poly.mpr (srj_poly_sub_traitRefsWf κ hrl htrs hct htr)

private theorem srj_patternPoly_sub_traitRefsWf {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {id base : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty_b : ResolvedTy}
    (_hres_b : TyApp.resolve? T pc κ (.poly base tyApps cArgs trArgs) false 64 = .ok rty_b)
    (htr : TyApp.TraitRefsWf T pc.env.prog (.poly id tyApps cArgs trArgs)) :
    TyApp.TraitRefsWf T pc.env.prog (.poly base tyApps cArgs trArgs) :=
  TyApp.traitRefsWf_poly.mpr (TyApp.traitRefsWf_poly.mp htr)

private theorem srj_poly_detach_struct
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (p : MrPlace)
    {fTys : List SymTy} {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {rty : ResolvedTy} {rTys : List ResolvedTy}
    {rTrs : List ResolvedTraitRef} {declId : Nat} {tArgs : List PolyTyId}
    {cArgs' : List PolyConst} {trArgs' : List TraitRefId} {adt : PolyAdtDecl}
    {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × _root_.MiniRust.Ty)} {head : TupleHeadLayout}
    (hres : TyApp.resolve? T pc env.hκ.toInstCtx (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc env.hκ.toInstCtx tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc env.hκ.toInstCtx trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt)
    (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 =
      .ok (mConsts', rTraits'))
    (hnone : (SemCtx.empty (T := T) (GF := GF) (pc := pc)).adtEnv declId = none)
    (hnotBox : adt.isBox = false)
    (hnotUC : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none)
    (hlen_sf : fTys.length = sizedFields.length)
    (hlen_f : fTys.length = fields.length)
    (htr : TyApp.TraitRefsWf T pc.env.prog (.poly id tyApps cArgs trArgs))
    (hres_fn : ∀ (i : Nat) fid off fty,
      fields[i]? = some fid → sizedFields[i]? = some (off, fty) →
      ∃ rty_i : ResolvedTy,
        TyApp.resolve? T pc env.hκ.toInstCtx
          (.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 = .ok rty_i ∧
        rty_i.ty = fty)
    (ih_field : ∀ (i : Nat) τᵢ fid (F' : BorShrFracMap) (v_s : SymVal) (p' : MrPlace) (v_l : LLBCVal),
      fTys[i]? = some τᵢ → fields[i]? = some fid →
      TyApp.TraitRefsWf T pc.env.prog
        (.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) →
      v_s.isMoveToAnonModeBOk = true →
      (evalTyAppPreds env.hκ.toInstCtx
          (.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).ownPlace γt p' v_l ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F' v_s τᵢ v_l ⊢@{IProp GF}
        (evalTyAppPreds env.hκ.toInstCtx
          (.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))).ownPlace γt p' .bot ∗
        ownValNoAddrAppOpt env.hκ.toInstCtx γt
          (.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) v_l ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F' v_s τᵢ v_l)
    {fs : List SymVal} {vs : List LLBCVal}
    (hv_fs : isMoveToAnonModeBOkList fs = true)
    (hlen_fs : fs.length = fTys.length) (hlen_vs : vs.length = fs.length) :
    (evalTyAppPreds env.hκ.toInstCtx (.poly id tyApps cArgs trArgs)).ownPlace γt p (.tuple vs) ∗
      ownValLoanFracListCore env L Γ Γ_symB S γt true F 0 fs fTys vs ⊢@{IProp GF}
      (evalTyAppPreds env.hκ.toInstCtx (.poly id tyApps cArgs trArgs)).ownPlace γt p .bot ∗
      ownValNoAddrAppOpt env.hκ.toInstCtx γt (.poly id tyApps cArgs trArgs) (.tuple vs) ∗
      ownValLoanFracListCore env L Γ Γ_symB S γt true F 0 fs fTys vs := by
  have hvs_sf : vs.length = sizedFields.length := hlen_vs.trans (hlen_fs.trans hlen_sf)
  have hvs_f : vs.length = fields.length := hlen_vs.trans (hlen_fs.trans hlen_f)
  rw [evalTyAppPreds_poly_ownPlace_bot env.hκ.toInstCtx hres hrl htrs hgp γt p,
      ownValNoAddrAppOpt_ne_bot env.hκ.toInstCtx γt _ (by intro h; cases h)]
  have hna_eq : (evalTyAppPreds env.hκ.toInstCtx (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.tuple vs) =
      iprop(⌜vs.length = fields.length⌝ ∗
        evalOwnNoAddrList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx)
          (fields.map fun fid => .poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) γt vs 64) := by
    rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
      htup, Bool.false_eq_true, ↓reduceIte]
  rw [hna_eq]
  by_cases hal : tupleFieldsAligned T p sizedFields = true
  · rw [evalTyAppPreds_poly_ownPlace_struct_aligned env.hκ.toInstCtx hres hrl htrs hgp hadt hkind
        hct hnone hnotBox hnotUC htup γt p vs ⟨hvs_sf, hvs_f⟩ hal]
    obtain ⟨htr_sub, htr_subTrs⟩ := srj_poly_sub_traitRefsWf env.hκ.toInstCtx hrl htrs hct htr
    have hwf_tup : (Ty.Tuple sizedFields head none).Wf T pc.env.prog :=
      htup ▸ (TyApp.resolve?_wf pc env.hκ.toInstCtx htr hres).ty_wf
    iintro ⟨⟨%aid, %off, Hmeta, Hflds, Hgaps⟩, Hfl⟩
    icases (srj_struct_fields_detach env L Γ Γ_symB S γt F p htr_sub htr_subTrs 0 fs fTys fields
      sizedFields vs hv_fs hlen_fs hlen_sf hlen_f hlen_vs hres_fn ih_field) $$ [Hflds Hfl] with
      ⟨Hun_flds, Hna_flds, Hfl⟩
    · iframe Hflds Hfl
    isplitl [Hmeta Hun_flds Hgaps]
    · rw [htup]
      iapply (live_place_pts_uninit_tuple_split pc.env p (.own 1) sizedFields head hwf_tup
        (tupleFieldsAligned_implies p sizedFields hal)).mpr
      iexists aid, off; iframe Hmeta Hun_flds Hgaps
    isplitl [Hna_flds]
    · isplitr; · { ipureintro; exact hvs_f }; iexact Hna_flds
    · iexact Hfl
  · have hfal : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr hal
    have h2 : sizedFields.length = fields.length := hlen_sf.symm.trans hlen_f
    rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
    simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC,
      htup, Bool.false_eq_true, ↓reduceIte, hvs_sf, h2, List.length_map, beq_self_eq_true,
      Bool.and_self, hfal]
    iintro ⟨⟨%mvs, %_, Hpts, _, Hna_flds⟩, Hfl⟩
    ihave Hun := live_place_pts_to_uninit pc.env p (.own 1) (.Tuple mvs) (.Tuple sizedFields head none) $$ Hpts
    isplitl [Hun]; · iexact Hun
    isplitl [Hna_flds]
    · isplitr; · { ipureintro; trivial }; iexact Hna_flds
    · iexact Hfl

/-- 0-step physical Mode-B `ownPlace` detachment across all 18 `SymTyAppCompat` constructors:
    for any `v_sym.isMoveToAnonModeBOk = true`, splits `(evalTyAppPreds κ t).ownPlace γt p v_llbc`
    into `(evalTyAppPreds κ t).ownPlace γt p .bot ∗ ownValNoAddrAppOpt κ γt t v_llbc` while
    preserving `OwnValLoanFrac`. -/
theorem srj_ownPlace_detach_modeB
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap)
    {τ : SymTy} {t : TyApp} {v_sym : SymVal} (p : MrPlace) (v_llbc : LLBCVal)
    (hcomp : SymTyAppCompat env τ t)
    (htr : TyApp.TraitRefsWf T pc.env.prog t)
    (hv : v_sym.isMoveToAnonModeBOk = true) :
    (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      (evalTyAppPreds env.hκ.toInstCtx t).ownPlace γt p .bot ∗
      ownValNoAddrAppOpt env.hκ.toInstCtx γt t v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc := by
  induction hcomp generalizing F v_sym p v_llbc with
  | typeVar hres hrl htrs hgp harg hres_a hsized _ ih =>
    iintro ⟨Hpl, Hfr⟩
    icases (srj_ownValLoanFrac_modeBOk_info env L Γ Γ_symB S γt F hv _ v_llbc) $$ Hfr with ⟨%hinfo, Hfr⟩
    obtain ⟨hne, hnoM, hnoS⟩ := srj_outerOk_of_good hinfo.1
    have htr_a := (TyApp.traitRefsWf_poly.mp htr).1 _ (List.mem_of_getElem? harg)
    icases (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt p v_llbc).mp $$ Hpl with Hpl_a
    icases (ih F p v_llbc htr_a hv) $$ [Hpl_a Hfr] with ⟨Hbot_a, Hna_a, Hfr⟩
    · iframe Hpl_a Hfr
    isplitl [Hbot_a]
    · iapply (evalTyAppPreds_poly_ownPlace_typeVar_all env.hκ.toInstCtx hres hrl htrs hgp harg hres_a hsized γt p .bot).mpr
      iexact Hbot_a
    isplitl [Hna_a]
    · irevert Hna_a
      simp only [ownValNoAddrAppOpt_ne_bot env.hκ.toInstCtx γt _ hne,
        evalTyAppPreds_poly_ownNoAddr_typeVar_core env.hκ.toInstCtx hres hrl htrs hgp harg γt hne ⟨hnoM, hnoS⟩]
      iintro Hna_a; iexact Hna_a
    · iexact Hfr
  | adtAlias hres hrl htrs hgp hadt hkind hct hres_mid hfOwn hfNA _ _ ih =>
    iintro ⟨Hpl, Hfr⟩
    icases (srj_ownValLoanFrac_modeBOk_info env L Γ Γ_symB S γt F hv _ v_llbc) $$ Hfr with ⟨%hinfo, Hfr⟩
    obtain ⟨hne, hnoM, hnoS⟩ := srj_outerOk_of_good hinfo.1
    have htr_mid := srj_adtAlias_sub_traitRefsWf env.hκ.toInstCtx hrl htrs hgp hadt hkind hct htr
    have heq_pl := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt p v_llbc
    dsimp only at heq_pl; irevert Hpl; rw [heq_pl]; iintro Hpl
    icases (hfOwn γt p v_llbc).mp $$ Hpl with Hpl_mid
    icases (ih F p v_llbc htr_mid hv) $$ [Hpl_mid Hfr] with ⟨Hbot_mid, Hna_mid, Hfr⟩
    · iframe Hpl_mid Hfr
    isplitl [Hbot_mid]
    · have heq_bot := evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt p .bot
      dsimp only at heq_bot; rw [heq_bot]
      iapply (hfOwn γt p .bot).mpr; iexact Hbot_mid
    isplitl [Hna_mid]
    · have heq_na := evalTyAppPreds_poly_ownNoAddr_adtAlias_core env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hres_mid γt hne ⟨hnoM, hnoS⟩
      dsimp only at heq_na
      irevert Hna_mid
      simp only [ownValNoAddrAppOpt_ne_bot env.hκ.toInstCtx γt _ hne, heq_na]
      iintro Hna_mid; iapply (hfNA γt v_llbc).mpr; iexact Hna_mid
    · iexact Hfr
  | patternPoly _ _ _ _ hres_b _ hfOwn hfNA _ _ ih =>
    iintro ⟨Hpl, Hfr⟩
    icases (srj_ownValLoanFrac_modeBOk_info env L Γ Γ_symB S γt F hv _ v_llbc) $$ Hfr with ⟨%hinfo, Hfr⟩
    obtain ⟨hne, _, _⟩ := srj_outerOk_of_good hinfo.1
    have htr_b := srj_patternPoly_sub_traitRefsWf env.hκ.toInstCtx hres_b htr
    icases (hfOwn γt p v_llbc).mp $$ Hpl with Hpl_b
    icases (ih F p v_llbc htr_b hv) $$ [Hpl_b Hfr] with ⟨Hbot_b, Hna_b, Hfr⟩
    · iframe Hpl_b Hfr
    isplitl [Hbot_b]; · { iapply (hfOwn γt p .bot).mpr; iexact Hbot_b }
    isplitl [Hna_b]
    · irevert Hna_b
      simp only [ownValNoAddrAppOpt_ne_bot env.hκ.toInstCtx γt _ hne]
      iintro Hna_b; iapply (hfNA γt v_llbc).mpr; iexact Hna_b
    · iexact Hfr
  | @patternSym base pat _ _ _ ih =>
    have hnot := srj_not_outer_sym_of_modeBOk hv
    iintro ⟨Hpl, Hfr⟩
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F v_sym base pat v_llbc hnot).mp $$ Hfr with Hfr_b
    icases (ih F p v_llbc htr hv) $$ [Hpl Hfr_b] with ⟨Hbot, Hna, Hfr_b⟩
    · iframe Hpl Hfr_b
    isplitl [Hbot]; · iexact Hbot
    isplitl [Hna]; · iexact Hna
    iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F v_sym base pat v_llbc hnot).mpr; iexact Hfr_b
  | @structTuple τs _ _ _ _ _ _ _ _ _ _ _ adt fields _ _ sizedFields head
      hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup _ hlen_sf hlen_f hlay_fn _ ih =>
    iintro ⟨Hpl, Hfr⟩
    icases (srj_ownValLoanFrac_structTuple_unpack env L Γ Γ_symB S γt F hv τs v_llbc) $$ Hfr with
      ⟨%fs, %vs, %⟨rfl, rfl, hv_fs, hlen_fs, hlen_vs⟩, Hfl⟩
    icases (srj_poly_detach_struct env L Γ Γ_symB S γt F p hres hrl htrs hgp hadt hkind hct hnone
      hnotBox hnotUC htup hlen_sf hlen_f htr
      (fun i fid off fty hfid hsfi =>
        let ⟨rty_i, _, _, hr, hty, _, _⟩ := hlay_fn i _ off fty (by simp [List.getElem?_map, hfid]) hsfi
        ⟨rty_i, hr, hty⟩)
      (fun i τᵢ fid F' vs' p' vl' hτ hfid htr_i hv_i =>
        ih i τᵢ _ hτ (by simp [List.getElem?_map, hfid]) F' p' vl' htr_i hv_i)
      hv_fs hlen_fs hlen_vs) $$ [Hpl Hfl] with ⟨Hbot, Hna, Hfl⟩
    · iframe Hpl Hfl
    isplitl [Hbot]; · iexact Hbot
    isplitl [Hna]; · iexact Hna
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
    simp only [hlen_fs, hlen_vs, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    iexact Hfl
  | structAdt hsf hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup _ hlen_sf hlen_f _ hlay_fn _ ih =>
    iintro ⟨Hpl, Hfr⟩
    icases (srj_ownValLoanFrac_structAdt_unpack env L Γ Γ_symB S γt F hv hsf v_llbc) $$ Hfr with
      ⟨%fs, %vs, %⟨rfl, rfl, hv_fs, hlen_fs, hlen_vs⟩, Hfl⟩
    icases (srj_poly_detach_struct env L Γ Γ_symB S γt F p hres hrl htrs hgp hadt hkind hct hnone
      hnotBox hnotUC htup hlen_sf hlen_f htr
      (fun i fid off fty hfid hsfi =>
        let ⟨rty_i, _, _, hr, hty, _, _⟩ := hlay_fn i _ off fty (by simp [List.getElem?_map, hfid]) hsfi
        ⟨rty_i, hr, hty⟩)
      (fun i τᵢ fid F' vs' p' vl' hτ hfid htr_i hv_i =>
        ih i τᵢ _ hτ (by simp [List.getElem?_map, hfid]) F' p' vl' htr_i hv_i)
      hv_fs hlen_fs hlen_vs) $$ [Hpl Hfl] with ⟨Hbot, Hna, Hfl⟩
    · iframe Hpl Hfl
    isplitl [Hbot]; · iexact Hbot
    isplitl [Hna]; · iexact Hna
    unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
    rw [hsf]; dsimp only
    simp only [hlen_fs, hlen_vs, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    iexact Hfl
  | enumAdt _ _ _ _ _ _ _ _ _ _ _ _ hno_struct _ _ _ =>
    iintro ⟨_, Hfr⟩
    icases (srj_ownValLoanFrac_modeBOk_info env L Γ Γ_symB S γt F hv _ v_llbc) $$ Hfr with ⟨%hinfo, _⟩
    exact False.elim (hinfo.2.2 hno_struct)
  | unsafeCell hno_struct _ _ _ _ _ _ _ _ _ _ _ _ =>
    iintro ⟨_, Hfr⟩
    icases (srj_ownValLoanFrac_modeBOk_info env L Γ Γ_symB S γt F hv _ v_llbc) $$ Hfr with ⟨%hinfo, _⟩
    exact False.elim (hinfo.2.2 hno_struct)
  | array | rawPtr | fnPtr | never | slice =>
    iintro ⟨_, Hfr⟩
    icases (srj_ownValLoanFrac_modeBOk_info env L Γ Γ_symB S γt F hv _ v_llbc) $$ Hfr with ⟨%hinfo, _⟩
    exact False.elim hinfo.2.2
  | refMut hres hrl htrs hgp _ _ =>
    iintro ⟨Hpl, Hfr⟩
    icases (srj_ownValLoanFrac_modeBOk_info env L Γ Γ_symB S γt F hv _ v_llbc) $$ Hfr with ⟨%hinfo, Hfr⟩
    obtain ⟨hne, hnoM, hnoS⟩ := srj_outerOk_of_good hinfo.1
    icases (srj_poly_detach_refMut env.hκ.toInstCtx hres hrl htrs hgp γt p hne hnoM hnoS) $$ Hpl with ⟨Hbot, Hna⟩
    iframe Hbot Hna Hfr
  | refShr hres hrl htrs hgp _ _ =>
    iintro ⟨Hpl, Hfr⟩
    icases (srj_ownValLoanFrac_modeBOk_info env L Γ Γ_symB S γt F hv _ v_llbc) $$ Hfr with ⟨%hinfo, Hfr⟩
    obtain ⟨hne, hnoM, hnoS⟩ := srj_outerOk_of_good hinfo.1
    icases (srj_poly_detach_refShr env.hκ.toInstCtx hres hrl htrs hgp γt p hne hnoM hnoS) $$ Hpl with ⟨Hbot, Hna⟩
    iframe Hbot Hna Hfr
  | box hres hrl htrs hgp _ _ =>
    iintro ⟨Hpl, Hfr⟩
    icases (srj_ownValLoanFrac_modeBOk_info env L Γ Γ_symB S γt F hv _ v_llbc) $$ Hfr with ⟨%hinfo, Hfr⟩
    obtain ⟨hne, hnoM, hnoS⟩ := srj_outerOk_of_good hinfo.1
    icases (srj_poly_detach_box env.hκ.toInstCtx hres hrl htrs hgp γt p hne hnoM hnoS) $$ Hpl with ⟨Hbot, Hna⟩
    iframe Hbot Hna Hfr
  | adtBox hres hrl htrs hgp hadt hna hct hnone hbox ht0 _ _ =>
    iintro ⟨Hpl, Hfr⟩
    icases (srj_ownValLoanFrac_modeBOk_info env L Γ Γ_symB S γt F hv _ v_llbc) $$ Hfr with ⟨%hinfo, Hfr⟩
    obtain ⟨hne, hnoM, hnoS⟩ := srj_outerOk_of_good hinfo.1
    icases (srj_poly_detach_adtBox env.hκ.toInstCtx hres hrl htrs hgp hadt hna hct hnone hbox ht0 γt p hne hnoM hnoS) $$ Hpl with ⟨Hbot, Hna⟩
    iframe Hbot Hna Hfr
  | hiResolved hleaf hsh _ hsz_hi _ _ _ hown hna _ =>
    iintro ⟨Hpl, Hfr⟩
    icases (srj_ownValLoanFrac_modeBOk_info env L Γ Γ_symB S γt F hv _ v_llbc) $$ Hfr with ⟨%hinfo, Hfr⟩
    have hleaf_v := hinfo.2.1 (srj_leafOrOpaque_of_regionShapeEq hleaf hsh)
    icases (srj_hiResolved_detach env γt p hsz_hi hown hna hleaf_v) $$ Hpl with ⟨Hbot, Hna⟩
    iframe Hbot Hna Hfr

theorem srj_detach_localHole_modeB (sc : CharonStateCtx T GF Eff pc krate fd)
    {γt : LLBCThreadId} {Ω : SymState} {env_exec : SymExecEnv sc.ctx}
    (wit : CharonStateWit sc γt Ω env_exec) {F : BorShrFracMap}
    {C : SymValCtx} {τ_x : SymTy} {pty : PolyTyId} {p : MrPlace}
    {sz : Size} {al : Align} {rty : ResolvedTy}
    {v_full v_hole : SymVal} {v_llbc : LLBCVal} (ty_b : SymTy)
    (hres : sc.env.hκ.toInstCtx.resolvePoly? pty false 64 = .ok rty)
    (hlay : rty.ty.layout? T = some (.Sized sz al))
    (hns : C.insideLoanShr = false) (hplug : v_full = C.plug v_hole)
    (hv_modeB : v_hole.isMoveToAnonModeBOk = true)
    (hdeinit : LocalHoleDeinitOk sc C τ_x pty)
    (hcomp_hole : C = .hole → SymPolyTyCompat sc.env τ_x pty) :
    OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F p v_full τ_x pty v_llbc ⊢@{IProp GF}
      ∃ (τ_sub : SymTy) (t' : TyApp) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜(C = .hole → v_sub = v_llbc) ∧ SymTyAppCompat sc.env τ_sub t' ∧
          OwnValCtxShape sc.env wit.L wit.S C τ_x v_llbc τ_sub v_sub repl⌝ ∗
        OwnValPlace sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F p (C.plug (.bot ty_b)) τ_x pty (repl .bot) ∗
        ownValNoAddrAppOpt sc.env.hκ.toInstCtx γt t' v_sub ∗
        OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (F.atCtx C) v_hole τ_sub v_sub := by
  have ⟨hsz_or, hcomp⟩ :
      (SymCtxTraversesSized sc.env C τ_x ∨ (C.insideBorrowMut = false ∧ C.hasNoSlice = true)) ∧
      SymPolyTyCompat sc.env τ_x pty := by
    rcases hdeinit.nested with rfl | ⟨hsz_or, hcomp⟩
    · exact ⟨Or.inl (by unfold SymCtxTraversesSized; trivial), hcomp_hole rfl⟩
    · exact ⟨hsz_or, hcomp⟩
  unfold OwnValPlace ownValPlace; iintro ⟨Hfrac, Hown⟩
  irevert Hfrac; rw [hplug]; iintro Hfrac
  icases (srj_extract_symCtxTraversesSized sc.env wit.L wit.Γ wit.Γ_symB wit.S γt hns hsz_or) $$ Hfrac with ⟨%hsz, Hfrac⟩
  have hwf_root : TyApp.TraitRefsWf T pc.env.prog (TyApp.ofPoly sc.env.hκ.toInstCtx pty) ∧
      TyAppNoCycleStubs (TyApp.ofPoly sc.env.hκ.toInstCtx pty) :=
    ⟨TyApp.traitRefsWf_ofPoly sc.env.hκ.toInstCtx pty, tyAppNoCycleStubs_ofPoly sc.env.hκ.toInstCtx pty⟩
  have hsz_root : SrjSizedApp sc.env (TyApp.ofPoly sc.env.hκ.toInstCtx pty) :=
    ⟨rty, sz, al, (TyApp.resolve?_ofPoly pc sc.env.hκ.toInstCtx pty false 64).trans hres, hlay⟩
  icases (srj_ownLocalHole_focus_acc_wf sc.env wit.L wit.Γ wit.Γ_symB wit.S γt hns hsz hcomp hwf_root hsz_root rfl) $$
    [Hown Hfrac] with ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨hc', ⟨htr', _⟩, _, hsh'⟩, Ht', Hfrac_sub, Hwand⟩
  · iframe Hown Hfrac
  have hv_eq : C = .hole → v_sub = v_llbc := fun hC => by
    subst hC
    have h := (symValCtxLLBC?_of_ownValCtxShape hsh').1
    dsimp only [symValCtxLLBC?] at h
    exact (Option.some.inj h).symm
  icases (srj_ownPlace_detach_modeB sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (F.atCtx C) p' v_sub hc' htr' hv_modeB) $$ [Ht' Hfrac_sub] with
    ⟨Ht_bot, Hna, Hfrac_sub⟩
  · iframe Ht' Hfrac_sub
  ihave Hfrac_bot := (OwnValLoanFrac_bot_zero_res sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (F.atCtx C) ty_b τ_sub) $$ []; · itrivial
  ihave Hfin := Hwand $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %(F.atCtx C) %(.bot ty_b) %.bot
    %⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩ Ht_bot Hfrac_bot
  icases Hfin with ⟨Hpl', Hfr'⟩
  iexists τ_sub, t', v_sub, repl
  isplitr; · { ipureintro; exact ⟨hv_eq, hc', hsh'⟩ }
  isplitl [Hpl' Hfr']
  · isplitl [Hfr']
    · iapply (OwnValLoanFrac_fracMap_ext sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (C.plug (.bot ty_b)) τ_x (repl .bot) (BorShrFracMap.plugCtx_atCtx_self C F)).mp; iexact Hfr'
    · iexact Hpl'
  · iframe Hna Hfrac_sub

theorem srj_localHole_move_modeB_lupd
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {x : LocalId} {C : SymValCtx} {v_old v_mid : SymVal} (ty : SymTy)
    (hx : Ω.getLocal? x = some (.live v_old)) (hfold : C.plug v_mid = v_old)
    (hns_C : C.insideLoanShr = false) (hv_modeB : v_mid.isMoveToAnonModeBOk = true)
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hdeinit : ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → LocalHoleDeinitOk sc C τ_x pty)
    (hcomp_hole : C = .hole → ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → SymPolyTyCompat sc.env τ_x pty) :
    OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω ⊢@{IProp GF}
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ (τ_x τ_sub : SymTy) (t' : TyApp) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
          ⌜(C = .hole → v_sub = wit.llbcLoc x) ∧ SymTyAppCompat sc.env τ_sub t' ∧
            OwnValCtxShape sc.env wit.L wit.S C τ_x (wit.llbcLoc x) τ_sub v_sub repl⌝ ∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot?
            (fun y => if y = x then repl .bot else wit.llbcLoc y) (Ω.setLocal x (.live (C.plug (.bot ty)))) ∗
          ownValNoAddrAppOpt sc.env.hκ.toInstCtx γt t' v_sub ∗
          OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_loc x).atCtx C) v_mid τ_sub v_sub) := by
  have hneg : ¬ (x = 1 ∧ sc.dropRoot?.isSome = true) := fun ⟨h1, hd⟩ => hndg.elim (fun hn => hn h1) (fun hn => by rw [hn] at hd; cases hd)
  iintro Hloc; cases hty_x : sc.localTy? x with
  | none =>
    icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1 $$ Hloc with ⟨Hx, _⟩
    irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty_x]; iintro %hf; cases hf
  | some τ_x => cases hpty_x : sc.localPty? x with
    | none =>
      icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω hx).1 $$ Hloc with ⟨Hx, _⟩
      irevert Hx; unfold OwnLocalSlot; simp only [ite_eq_right hneg, hty_x, hpty_x]; iintro %hf; cases hf
    | some pty =>
      icases (OwnLocalSlots_lupd_live_ownValPlace_acc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr wit.F_loc wit.llbcLoc (E := ⊤) (F := ↑unsyncN) Ω hndg hx hty_x hpty_x) $$ Hloc with Hupd
      iapply (LUpd_bind sc.env.hκ.toInstCtx γt γf) $$ Hupd
      iintro ⟨%id, %ba, %sz, %al, %rty, %⟨hres_p, hlay_p, _, _, _⟩, _, _, Hvp, Hloc_wand⟩
      icases (srj_detach_localHole_modeB sc wit ty hres_p hlay_p hns_C hfold.symm hv_modeB
        (hdeinit τ_x pty hty_x hpty_x) (fun hC => hcomp_hole hC τ_x pty hty_x hpty_x)) $$ Hvp with
        ⟨%τ_sub, %t', %v_sub, %repl, %⟨hv_eq, hc', hsh'⟩, Hvp', Hna, Hfrac_mid⟩
      ihave Hloc_upd := Hloc_wand $$ %(C.plug (.bot ty)) %(repl .bot) %(wit.F_loc x) %⊤ %(↑unsyncN) Hvp'
      iapply (LUpd_bind sc.env.hκ.toInstCtx γt γf) $$ Hloc_upd
      have hF_loc_eq : (fun y => if y = x then wit.F_loc x else wit.F_loc y) = wit.F_loc :=
        funext fun y => by by_cases h : y = x <;> simp [h]
      rw [hF_loc_eq]; iintro Hloc'
      iapply LUpd_intro; iexists τ_x, τ_sub, t', v_sub, repl
      isplitr; · { ipureintro; exact ⟨hv_eq, hc', hsh'⟩ }
      iframe Hloc' Hna Hfrac_mid

/-- Automatic Mode-B constructor of `LocalHoleMovePayloadOk` when `v.isMoveToAnonModeBOk = true`
    (sets `app_u := some t'`, holding `ownValNoAddrAppOpt` in `OwnAnonPolySlot` and `emp` in `AnonMutSlot`). -/
def LocalHoleMovePayloadOk.of_modeB (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    {x : LocalId} {C : SymValCtx} {v : SymVal} {u : LLBC.Unnamed} {ty : SymTy}
    (hno_loans : v.hasNoLoans = true)
    (hv_modeB : v.isMoveToAnonModeBOk = true)
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hdeinit : ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → LocalHoleDeinitOk sc C τ_x pty)
    (hcomp_hole : C = .hole → ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → SymPolyTyCompat sc.env τ_x pty)
    (hbdp : MoveLocalToAnonBoxDerefOk sc.env fr sc.localPty? Ω (Ω₁.setAnon u v) x C v u) :
    LocalHoleMovePayloadOk sc γt γf fr Ω Ω₁ env_exec x C v u ty where
  no_loans := hno_loans
  ndg := hndg
  bdp := hbdp
  extract wit v_old hx hfold hns_C _hno_ign := by
    refine (srj_localHole_move_modeB_lupd sc γt γf fr Ω env_exec wit ty hx hfold hns_C hv_modeB hndg hdeinit hcomp_hole).trans ?_
    refine LUpd_mono' sc.env.hκ.toInstCtx γt γf ?_
    iintro ⟨%τ_x, %τ_sub, %t', %v_sub, %repl, %⟨hv_eq, hc', hsh'⟩, Hloc', Hna, Hfrac⟩
    iexists τ_x, τ_sub, (some t'), v_sub, repl
    isplitr; · ipureintro; exact ⟨hv_eq, hsh'⟩
    isplitl [Hloc']; · iexact Hloc'
    isplitl [Hfrac]; · iexact Hfrac
    isplitl [Hna]
    · rw [OwnAnonPolySlot_eq sc.env γt _ (by simp; rfl) (by simp; rfl) v]
      simp only [↓reduceIte]
      isplitr; · { ipureintro; exact hc' }
      iexact Hna
    · unfold AnonMutSlot; simp only [↓reduceIte]; itrivial

/-- Unified Mode-A / Mode-B constructor of `LocalHoleMovePayloadOk` discharging the
    `PureStateRelStepOk.moveToAnon` disjunct
    `((mutBorrowsInVal v).isEmpty || (v.isMoveToAnonModeBOk && ty.isMoveToAnonModeBTy)) = true`:
    - `(mutBorrowsInVal v).isEmpty = true` → Mode A (`of_noBorrowMut`, `app_u := none`)
    - `v.isMoveToAnonModeBOk = true` → Mode B (`of_modeB`, `app_u := some t'`). -/
def LocalHoleMovePayloadOk.of_pureStepOk (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx)
    {x : LocalId} {C : SymValCtx} {v : SymVal} {u : LLBC.Unnamed} {ty : SymTy}
    (hno_loans0 : v.hasLoans = false)
    (hmode : ((mutBorrowsInVal v).isEmpty || (v.isMoveToAnonModeBOk && ty.isMoveToAnonModeBTy)) = true)
    (hndg : x ≠ 1 ∨ sc.dropRoot? = none)
    (hdeinit : ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → LocalHoleDeinitOk sc C τ_x pty)
    (hcomp_hole : C = .hole → ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → SymPolyTyCompat sc.env τ_x pty)
    (hbdp : MoveLocalToAnonBoxDerefOk sc.env fr sc.localPty? Ω (Ω₁.setAnon u v) x C v u) :
    LocalHoleMovePayloadOk sc γt γf fr Ω Ω₁ env_exec x C v u ty := by
  have hno_loans : v.hasNoLoans = true := by simp [SymVal.hasNoLoans, hno_loans0]
  cases hmb : (mutBorrowsInVal v).isEmpty
  · simp only [hmb, Bool.false_or, Bool.and_eq_true] at hmode
    exact LocalHoleMovePayloadOk.of_modeB sc γt γf fr Ω Ω₁ env_exec
      hno_loans hmode.1 hndg hdeinit hcomp_hole hbdp
  · exact LocalHoleMovePayloadOk.of_noBorrowMut sc γt γf fr Ω Ω₁ env_exec
      hno_loans (srj_noBorrowMut_of_mutBorrowsInVal_isEmpty hmb) hndg hdeinit hbdp

end ModeBLocalHolePayloadOk

/-! ## Section 1: `eraseAnon`, `eraseAllAnons`, `weakenToBot`, & `moveToAnon` Soundness (`withExtPin`) -/

section PureStateRelJoinSoundP2

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-! ### 1.0 Internal `.localHole x C` `BoxDerefPtrCoherence` Transport (`[P1-2]`) -/

inductive ValBotRel : SymVal → SymVal → Prop where
  | refl (v : SymVal) : ValBotRel v v
  | bot (ty : SymTy) (v : SymVal) : ValBotRel (.bot ty) v
  | box {v₁ v₂ : SymVal} : ValBotRel v₁ v₂ → ValBotRel (.box v₁) (.box v₂)
  | borrowMut {ℓ : LLBC.Loan} {v₁ v₂ : SymVal} : ValBotRel v₁ v₂ → ValBotRel (.borrowMut ℓ v₁) (.borrowMut ℓ v₂)
  | loanShr {ℓ : LLBC.Loan} {v₁ v₂ : SymVal} : ValBotRel v₁ v₂ → ValBotRel (.loanShr ℓ v₁) (.loanShr ℓ v₂)
  | tuple {fs₁ fs₂ : List SymVal} : List.Forall₂ ValBotRel fs₁ fs₂ → ValBotRel (.tuple fs₁) (.tuple fs₂)
  | variant {tid : TypeDeclId} {vid : VariantId} {d : Int} {fs₁ fs₂ : List SymVal} :
      List.Forall₂ ValBotRel fs₁ fs₂ → ValBotRel (.variant tid vid d fs₁) (.variant tid vid d fs₂)
  | array {et : SymTy} {fs₁ fs₂ : List SymVal} : List.Forall₂ ValBotRel fs₁ fs₂ → ValBotRel (.array et fs₁) (.array et fs₂)
  | slice {et : SymTy} {fs₁ fs₂ : List SymVal} : List.Forall₂ ValBotRel fs₁ fs₂ → ValBotRel (.slice et fs₁) (.slice et fs₂)

private theorem srj_forall₂_refl_valBotRel : ∀ (xs : List SymVal), List.Forall₂ ValBotRel xs xs
  | [] => .nil | x :: xs => .cons (.refl x) (srj_forall₂_refl_valBotRel xs)

private theorem srj_forall₂_append_cons_valBotRel {v₁ v₂ : SymVal} (h : ValBotRel v₁ v₂) :
    ∀ (pre post : List SymVal), List.Forall₂ ValBotRel (pre ++ v₁ :: post) (pre ++ v₂ :: post)
  | [], post => .cons h (srj_forall₂_refl_valBotRel post)
  | p :: ps, post => .cons (.refl p) (srj_forall₂_append_cons_valBotRel h ps post)

theorem ValBotRel.of_plug_bot (v : SymVal) (ty : SymTy) :
    ∀ (C : SymValCtx), ValBotRel (C.plug (.bot ty)) (C.plug v)
  | .hole => .bot ty v
  | .box C => .box (ValBotRel.of_plug_bot v ty C)
  | .borrowMut _ C => .borrowMut (ValBotRel.of_plug_bot v ty C)
  | .loanShr _ C => .loanShr (ValBotRel.of_plug_bot v ty C)
  | .tuple pre C post => .tuple (srj_forall₂_append_cons_valBotRel (ValBotRel.of_plug_bot v ty C) pre post)
  | .variant _ _ _ pre C post => .variant (srj_forall₂_append_cons_valBotRel (ValBotRel.of_plug_bot v ty C) pre post)
  | .array _ pre C post => .array (srj_forall₂_append_cons_valBotRel (ValBotRel.of_plug_bot v ty C) pre post)
  | .slice _ pre C post => .slice (srj_forall₂_append_cons_valBotRel (ValBotRel.of_plug_bot v ty C) pre post)

private theorem srj_forall₂_split_at {pre₁ post₁ fs₂ : List SymVal} {e₁ : SymVal}
    (hf : List.Forall₂ ValBotRel (pre₁ ++ e₁ :: post₁) fs₂) :
    ∃ pre₂ e₂ post₂, fs₂ = pre₂ ++ e₂ :: post₂ ∧ pre₂.length = pre₁.length ∧
      post₂.length = post₁.length ∧ ValBotRel e₁ e₂ := by
  induction pre₁ generalizing fs₂ with
  | nil => cases hf with | cons h1 hrest => exact ⟨[], _, _, rfl, rfl, hrest.length_eq.symm, h1⟩
  | cons _ _ ih =>
    cases hf with | cons _ hrest =>
      obtain ⟨pre₂, e₂, post₂, rfl, hlp, hlq, he⟩ := ih hrest
      exact ⟨_ :: pre₂, e₂, post₂, rfl, congrArg Nat.succ hlp, hlq, he⟩

inductive SymValCtxSamePath : SymValCtx → SymValCtx → Prop where
  | hole : SymValCtxSamePath .hole .hole
  | box {C₁ C₂ : SymValCtx} : SymValCtxSamePath C₁ C₂ → SymValCtxSamePath (.box C₁) (.box C₂)
  | borrowMut {ℓ : LLBC.Loan} {C₁ C₂ : SymValCtx} : SymValCtxSamePath C₁ C₂ → SymValCtxSamePath (.borrowMut ℓ C₁) (.borrowMut ℓ C₂)
  | loanShr {ℓ : LLBC.Loan} {C₁ C₂ : SymValCtx} : SymValCtxSamePath C₁ C₂ → SymValCtxSamePath (.loanShr ℓ C₁) (.loanShr ℓ C₂)
  | tuple {pre₁ post₁ pre₂ post₂ : List SymVal} {C₁ C₂ : SymValCtx} :
      pre₁.length = pre₂.length → SymValCtxSamePath C₁ C₂ → SymValCtxSamePath (.tuple pre₁ C₁ post₁) (.tuple pre₂ C₂ post₂)
  | variant {tid : TypeDeclId} {vid : VariantId} {d : Int} {pre₁ post₁ pre₂ post₂ : List SymVal} {C₁ C₂ : SymValCtx} :
      pre₁.length = pre₂.length → SymValCtxSamePath C₁ C₂ → SymValCtxSamePath (.variant tid vid d pre₁ C₁ post₁) (.variant tid vid d pre₂ C₂ post₂)
  | array {et : SymTy} {pre₁ post₁ pre₂ post₂ : List SymVal} {C₁ C₂ : SymValCtx} :
      pre₁.length = pre₂.length → SymValCtxSamePath C₁ C₂ → SymValCtxSamePath (.array et pre₁ C₁ post₁) (.array et pre₂ C₂ post₂)
  | slice {et : SymTy} {pre₁ post₁ pre₂ post₂ : List SymVal} {C₁ C₂ : SymValCtx} :
      pre₁.length = pre₂.length → SymValCtxSamePath C₁ C₂ → SymValCtxSamePath (.slice et pre₁ C₁ post₁) (.slice et pre₂ C₂ post₂)

theorem SymValCtxSamePath.comp {C₁ C₂ D₁ D₂ : SymValCtx}
    (hC : SymValCtxSamePath C₁ C₂) (hD : SymValCtxSamePath D₁ D₂) :
    SymValCtxSamePath (C₁.comp D₁) (C₂.comp D₂) := by
  induction hC with
  | hole => exact hD | box _ ih => exact .box ih | borrowMut _ ih => exact .borrowMut ih | loanShr _ ih => exact .loanShr ih
  | tuple hl _ ih => exact .tuple hl ih | variant hl _ ih => exact .variant hl ih | array hl _ ih => exact .array hl ih | slice hl _ ih => exact .slice hl ih

inductive SymHoleSamePath : SymHole → SymHole → Prop where
  | localHole (x : LocalId) {C₁ C₂ : SymValCtx} : SymValCtxSamePath C₁ C₂ → SymHoleSamePath (.localHole x C₁) (.localHole x C₂)
  | anonHole (u : LLBC.Unnamed) {C₁ C₂ : SymValCtx} : SymValCtxSamePath C₁ C₂ → SymHoleSamePath (.anonHole u C₁) (.anonHole u C₂)

theorem SymHoleSamePath.comp {h₁ h₂ : SymHole} {D₁ D₂ : SymValCtx}
    (hh : SymHoleSamePath h₁ h₂) (hD : SymValCtxSamePath D₁ D₂) :
    SymHoleSamePath (h₁.comp D₁) (h₂.comp D₂) := by
  cases hh with | localHole x hC => exact .localHole x (hC.comp hD) | anonHole u hC => exact .anonHole u (hC.comp hD)

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_symValCtxLLBC?_of_samePath {C₁ C₂ : SymValCtx} (hp : SymValCtxSamePath C₁ C₂) :
    ∀ (v : LLBCVal), symValCtxLLBC? C₁ v = symValCtxLLBC? C₂ v := by
  induction hp with
  | hole => intro _; rfl
  | box _ ih | borrowMut _ ih | loanShr _ ih => intro v; cases v <;> simp only [symValCtxLLBC?]; all_goals try exact ih _
  | @tuple _ _ pre₂ _ _ _ hl _ ih => intro v; cases v <;> simp only [symValCtxLLBC?]; rename_i fs; rw [hl]; cases fs[pre₂.length]? <;> simp [ih]
  | @array _ _ _ pre₂ _ _ _ hl _ ih => intro v; cases v <;> simp only [symValCtxLLBC?]; rename_i fs; rw [hl]; cases fs[pre₂.length]? <;> simp [ih]
  | @slice _ _ _ pre₂ _ _ _ hl _ ih => intro v; cases v <;> simp only [symValCtxLLBC?]; rename_i fs; rw [hl]; cases fs[pre₂.length]? <;> simp [ih]
  | @variant _ _ _ _ _ pre₂ _ _ _ hl _ ih =>
    intro v; cases v with
    | variant d' vs => simp only [symValCtxLLBC?]; rw [hl]; split; · { cases vs[pre₂.length]? <;> simp [ih] }; · rfl
    | _ => rfl

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_ofLocal_ne_push (x : LocalId) (p : SymPlace) (e : SymProjElem) :
    SymPlace.ofLocal x ≠ p.push e := by
  intro h; have hp := congrArg SymPlace.proj h; simp [SymPlace.ofLocal, SymPlace.push] at hp

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_resolvePlace_det {Ω : SymState} {bp : SymPlace} {h₁ h₂ : SymHole}
    (hr₁ : ResolvePlace Ω bp h₁) (hr₂ : ResolvePlace Ω bp h₂) : h₁ = h₂ := by
  induction hr₁ generalizing h₂ with
  | @loc x _ _ =>
    generalize hbp : SymPlace.ofLocal x = bp' at hr₂; cases hr₂ with
    | loc _ => simp only [SymPlace.ofLocal, SymPlace.mk.injEq, SymPlaceRoot.loc.injEq] at hbp; rw [hbp.1]
    | _ => exfalso; exact srj_ofLocal_ne_push _ _ _ hbp
  | @fieldTuple p₁ _ fid₁ _ _ _ _ hr1 hfid1 ih =>
    generalize hbp : p₁.push (.field none fid₁) = bp' at hr₂; cases hr₂ with
    | loc _ => exfalso; exact srj_ofLocal_ne_push _ _ _ hbp.symm
    | fieldTuple hp2 hr2 hfid2 =>
      obtain ⟨rfl, hpe⟩ := SymPlace.push_inj hbp; cases hpe; obtain rfl := ih hp2
      rw [hr1] at hr2; injection hr2 with hfs; injection hfs with hfs
      obtain ⟨rfl, _, rfl⟩ := append_cons_inj_of_length_eq (hfid1.trans hfid2.symm) hfs; rfl
    | _ => obtain ⟨_, hpe⟩ := SymPlace.push_inj hbp; cases hpe
  | @fieldVariant p₁ _ _ vid₁ _ fid₁ _ _ _ _ hr1 hfid1 ih =>
    generalize hbp : p₁.push (.field (some vid₁) fid₁) = bp' at hr₂; cases hr₂ with
    | loc _ => exfalso; exact srj_ofLocal_ne_push _ _ _ hbp.symm
    | fieldVariant hp2 hr2 hfid2 =>
      obtain ⟨rfl, hpe⟩ := SymPlace.push_inj hbp; cases hpe; obtain rfl := ih hp2
      rw [hr1] at hr2; injection hr2 with hfs; injection hfs with ht _ hd hfs
      subst ht hd; obtain ⟨rfl, _, rfl⟩ := append_cons_inj_of_length_eq (hfid1.trans hfid2.symm) hfs; rfl
    | _ => obtain ⟨_, hpe⟩ := SymPlace.push_inj hbp; cases hpe
  | @indexArray p₁ _ _ idx₁ fe₁ pre₁ post₁ _ _ hr1 hidx1 ih =>
    generalize hbp : p₁.push (.index (some idx₁) fe₁) = bp' at hr₂; cases hr₂ with
    | loc _ => exfalso; exact srj_ofLocal_ne_push _ _ _ hbp.symm
    | @indexArray _ _ _ _ _ pre₂ post₂ _ hp2 hr2 hidx2 =>
      obtain ⟨rfl, hpe⟩ := SymPlace.push_inj hbp; cases hpe; obtain rfl := ih hp2
      rw [hr1] at hr2; injection hr2 with hfs; injection hfs with het hfs; subst het
      have hlen : pre₁.length + 1 + post₁.length = pre₂.length + 1 + post₂.length := by
        have := congrArg List.length hfs; simp only [List.length_append, List.length_cons] at this; omega
      rw [← hlen, hidx1] at hidx2; injection hidx2 with hl
      obtain ⟨rfl, _, rfl⟩ := append_cons_inj_of_length_eq hl hfs; rfl
    | indexSlice hp2 hr2 _ => obtain ⟨rfl, _⟩ := SymPlace.push_inj hbp; obtain rfl := ih hp2; rw [hr1] at hr2; cases hr2
    | _ => obtain ⟨_, hpe⟩ := SymPlace.push_inj hbp; cases hpe
  | @indexSlice p₁ _ _ idx₁ fe₁ pre₁ post₁ _ _ hr1 hidx1 ih =>
    generalize hbp : p₁.push (.index (some idx₁) fe₁) = bp' at hr₂; cases hr₂ with
    | loc _ => exfalso; exact srj_ofLocal_ne_push _ _ _ hbp.symm
    | @indexSlice _ _ _ _ _ pre₂ post₂ _ hp2 hr2 hidx2 =>
      obtain ⟨rfl, hpe⟩ := SymPlace.push_inj hbp; cases hpe; obtain rfl := ih hp2
      rw [hr1] at hr2; injection hr2 with hfs; injection hfs with het hfs; subst het
      have hlen : pre₁.length + 1 + post₁.length = pre₂.length + 1 + post₂.length := by
        have := congrArg List.length hfs; simp only [List.length_append, List.length_cons] at this; omega
      rw [← hlen, hidx1] at hidx2; injection hidx2 with hl
      obtain ⟨rfl, _, rfl⟩ := append_cons_inj_of_length_eq hl hfs; rfl
    | indexArray hp2 hr2 _ => obtain ⟨rfl, _⟩ := SymPlace.push_inj hbp; obtain rfl := ih hp2; rw [hr1] at hr2; cases hr2
    | _ => obtain ⟨_, hpe⟩ := SymPlace.push_inj hbp; cases hpe
  | @derefMut p₁ _ _ _ _ hr1 ih =>
    generalize hbp : p₁.push .deref = bp' at hr₂; cases hr₂ with
    | loc _ => exfalso; exact srj_ofLocal_ne_push _ _ _ hbp.symm
    | derefMut hp2 hr2 =>
      obtain ⟨rfl, _⟩ := SymPlace.push_inj hbp; obtain rfl := ih hp2
      rw [hr1] at hr2; injection hr2 with hv; injection hv with hℓ _; subst hℓ; rfl
    | derefBox hp2 hr2 | derefBoxPtr hp2 hr2 _ _ => obtain ⟨rfl, _⟩ := SymPlace.push_inj hbp; obtain rfl := ih hp2; rw [hr1] at hr2; cases hr2
    | _ => obtain ⟨_, hpe⟩ := SymPlace.push_inj hbp; cases hpe
  | @derefBox p₁ _ _ _ hr1 ih =>
    generalize hbp : p₁.push .deref = bp' at hr₂; cases hr₂ with
    | loc _ => exfalso; exact srj_ofLocal_ne_push _ _ _ hbp.symm
    | derefBox hp2 _ => obtain ⟨rfl, _⟩ := SymPlace.push_inj hbp; exact congrArg (·.comp (.box .hole)) (ih hp2)
    | derefMut hp2 hr2 | derefBoxPtr hp2 hr2 _ _ => obtain ⟨rfl, _⟩ := SymPlace.push_inj hbp; obtain rfl := ih hp2; rw [hr1] at hr2; cases hr2
    | _ => obtain ⟨_, hpe⟩ := SymPlace.push_inj hbp; cases hpe
  | @derefBoxPtr p₁ _ _ _ _ _ _ hr1 _ _ ih1 ihBox =>
    generalize hbp : p₁.push .deref = bp' at hr₂; cases hr₂ with
    | loc _ => exfalso; exact srj_ofLocal_ne_push _ _ _ hbp.symm
    | derefBoxPtr hp2 hr2 hbox2 _ =>
      obtain ⟨rfl, _⟩ := SymPlace.push_inj hbp; obtain rfl := ih1 hp2
      rw [hr1] at hr2; injection hr2 with hv; injection hv with hbp_eq _; subst hbp_eq
      exact congrArg (·.comp (.box .hole)) (ihBox hbox2)
    | derefMut hp2 hr2 | derefBox hp2 hr2 => obtain ⟨rfl, _⟩ := SymPlace.push_inj hbp; obtain rfl := ih1 hp2; rw [hr1] at hr2; cases hr2
    | _ => obtain ⟨_, hpe⟩ := SymPlace.push_inj hbp; cases hpe

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem srj_resolvePlace_lift_bot {Ω₁ Ω₂ : SymState}
    (hloc : ∀ y v₁, Ω₁.getLocal? y = some (.live v₁) →
      ∃ v₂, Ω₂.getLocal? y = some (.live v₂) ∧ ValBotRel v₁ v₂) :
    ∀ {bp : SymPlace} {hb₁ : SymHole}, ResolvePlace Ω₁ bp hb₁ →
      ∃ hb₂, ResolvePlace Ω₂ bp hb₂ ∧ SymHoleSamePath hb₁ hb₂ ∧
        ∀ w₁, hb₁.read? Ω₁ = some w₁ → ∃ w₂, hb₂.read? Ω₂ = some w₂ ∧ ValBotRel w₁ w₂ := by
  intro bp hb₁ hres; induction hres with
  | @loc y v₁ hx₁ =>
    obtain ⟨v₂, hx₂, hrel⟩ := hloc y v₁ hx₁
    refine ⟨.localHole y .hole, .loc hx₂, .localHole y .hole, fun w₁ hr => ?_⟩
    simp only [SymHole.read?, hx₁, SymValCtx.extract?_hole, Option.some.injEq] at hr; subst hr
    exact ⟨v₂, by simp [SymHole.read?, hx₂], hrel⟩
  | @fieldTuple p h₁ fid pre₁ post₁ f₁ _ hr₁ hfid ih =>
    obtain ⟨hb₂, hp₂, hpath, hrd⟩ := ih; obtain ⟨w₂, hr₂, hrel⟩ := hrd _ hr₁
    obtain ⟨fs₂, hw₂_eq, hfor⟩ : ∃ fs₂, w₂ = .tuple fs₂ ∧ List.Forall₂ ValBotRel (pre₁ ++ f₁ :: post₁) fs₂ := by
      cases hrel with | refl => exact ⟨_, rfl, srj_forall₂_refl_valBotRel _⟩ | tuple hf => exact ⟨_, rfl, hf⟩
    subst hw₂_eq; obtain ⟨pre₂, f₂, post₂, rfl, hlp, _, hfrel⟩ := srj_forall₂_split_at hfor
    refine ⟨hb₂.comp (.tuple pre₂ .hole post₂), .fieldTuple hp₂ hr₂ (hlp.trans hfid), hpath.comp (.tuple hlp.symm .hole), fun w₁ hr => ?_⟩
    rw [SymHole.read?_comp, hr₁] at hr; simp only [Option.bind_some, SymValCtx.extract?, matchListAround?_plug, Option.some.injEq] at hr; subst hr
    exact ⟨f₂, by rw [SymHole.read?_comp, hr₂]; simp [SymValCtx.extract?], hfrel⟩
  | @fieldVariant p h₁ tid vid disc fid pre₁ post₁ f₁ _ hr₁ hfid ih =>
    obtain ⟨hb₂, hp₂, hpath, hrd⟩ := ih; obtain ⟨w₂, hr₂, hrel⟩ := hrd _ hr₁
    obtain ⟨fs₂, hw₂_eq, hfor⟩ : ∃ fs₂, w₂ = .variant tid vid disc fs₂ ∧ List.Forall₂ ValBotRel (pre₁ ++ f₁ :: post₁) fs₂ := by
      cases hrel with | refl => exact ⟨_, rfl, srj_forall₂_refl_valBotRel _⟩ | variant hf => exact ⟨_, rfl, hf⟩
    subst hw₂_eq; obtain ⟨pre₂, f₂, post₂, rfl, hlp, _, hfrel⟩ := srj_forall₂_split_at hfor
    refine ⟨hb₂.comp (.variant tid vid disc pre₂ .hole post₂), .fieldVariant hp₂ hr₂ (hlp.trans hfid), hpath.comp (.variant hlp.symm .hole), fun w₁ hr => ?_⟩
    rw [SymHole.read?_comp, hr₁] at hr; simp only [Option.bind_some, SymValCtx.extract?, beq_self_eq_true, Bool.and_self, ↓reduceIte, matchListAround?_plug, Option.some.injEq] at hr; subst hr
    exact ⟨f₂, by rw [SymHole.read?_comp, hr₂]; simp [SymValCtx.extract?], hfrel⟩
  | @indexArray p h₁ et idx fromEnd pre₁ post₁ e₁ _ hr₁ hidx ih =>
    obtain ⟨hb₂, hp₂, hpath, hrd⟩ := ih; obtain ⟨w₂, hr₂, hrel⟩ := hrd _ hr₁
    obtain ⟨fs₂, hw₂_eq, hfor⟩ : ∃ fs₂, w₂ = .array et fs₂ ∧ List.Forall₂ ValBotRel (pre₁ ++ e₁ :: post₁) fs₂ := by
      cases hrel with | refl => exact ⟨_, rfl, srj_forall₂_refl_valBotRel _⟩ | array hf => exact ⟨_, rfl, hf⟩
    subst hw₂_eq; obtain ⟨pre₂, e₂, post₂, rfl, hlp, hlq, herel⟩ := srj_forall₂_split_at hfor
    refine ⟨hb₂.comp (.array et pre₂ .hole post₂), .indexArray hp₂ hr₂ (by simpa [hlp, hlq] using hidx), hpath.comp (.array hlp.symm .hole), fun w₁ hr => ?_⟩
    rw [SymHole.read?_comp, hr₁] at hr; simp only [Option.bind_some, SymValCtx.extract?, beq_self_eq_true, ↓reduceIte, matchListAround?_plug, Option.some.injEq] at hr; subst hr
    exact ⟨e₂, by rw [SymHole.read?_comp, hr₂]; simp [SymValCtx.extract?], herel⟩
  | @indexSlice p h₁ et idx fromEnd pre₁ post₁ e₁ _ hr₁ hidx ih =>
    obtain ⟨hb₂, hp₂, hpath, hrd⟩ := ih; obtain ⟨w₂, hr₂, hrel⟩ := hrd _ hr₁
    obtain ⟨fs₂, hw₂_eq, hfor⟩ : ∃ fs₂, w₂ = .slice et fs₂ ∧ List.Forall₂ ValBotRel (pre₁ ++ e₁ :: post₁) fs₂ := by
      cases hrel with | refl => exact ⟨_, rfl, srj_forall₂_refl_valBotRel _⟩ | slice hf => exact ⟨_, rfl, hf⟩
    subst hw₂_eq; obtain ⟨pre₂, e₂, post₂, rfl, hlp, hlq, herel⟩ := srj_forall₂_split_at hfor
    refine ⟨hb₂.comp (.slice et pre₂ .hole post₂), .indexSlice hp₂ hr₂ (by simpa [hlp, hlq] using hidx), hpath.comp (.slice hlp.symm .hole), fun w₁ hr => ?_⟩
    rw [SymHole.read?_comp, hr₁] at hr; simp only [Option.bind_some, SymValCtx.extract?, beq_self_eq_true, ↓reduceIte, matchListAround?_plug, Option.some.injEq] at hr; subst hr
    exact ⟨e₂, by rw [SymHole.read?_comp, hr₂]; simp [SymValCtx.extract?], herel⟩
  | @derefMut p h₁ ℓ inner₁ _ hr₁ ih =>
    obtain ⟨hb₂, hp₂, hpath, hrd⟩ := ih; obtain ⟨w₂, hr₂, hrel⟩ := hrd _ hr₁
    obtain ⟨inner₂, hw₂_eq, hinrel⟩ : ∃ inner₂, w₂ = .borrowMut ℓ inner₂ ∧ ValBotRel inner₁ inner₂ := by
      cases hrel with | refl => exact ⟨_, rfl, .refl _⟩ | borrowMut hi => exact ⟨_, rfl, hi⟩
    subst hw₂_eq; refine ⟨hb₂.comp (.borrowMut ℓ .hole), .derefMut hp₂ hr₂, hpath.comp (.borrowMut .hole), fun w₁ hr => ?_⟩
    rw [SymHole.read?_comp, hr₁] at hr; simp only [Option.bind_some, SymValCtx.extract?, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hr; subst hr
    exact ⟨inner₂, by rw [SymHole.read?_comp, hr₂]; simp [SymValCtx.extract?], hinrel⟩
  | @derefBox p h₁ inner₁ _ hr₁ ih =>
    obtain ⟨hb₂, hp₂, hpath, hrd⟩ := ih; obtain ⟨w₂, hr₂, hrel⟩ := hrd _ hr₁
    obtain ⟨inner₂, hw₂_eq, hinrel⟩ : ∃ inner₂, w₂ = .box inner₂ ∧ ValBotRel inner₁ inner₂ := by
      cases hrel with | refl => exact ⟨_, rfl, .refl _⟩ | box hi => exact ⟨_, rfl, hi⟩
    subst hw₂_eq; refine ⟨hb₂.comp (.box .hole), .derefBox hp₂ hr₂, hpath.comp (.box .hole), fun w₁ hr => ?_⟩
    rw [SymHole.read?_comp, hr₁] at hr; simp only [Option.bind_some, SymValCtx.extract?, Option.some.injEq] at hr; subst hr
    exact ⟨inner₂, by rw [SymHole.read?_comp, hr₂]; simp [SymValCtx.extract?], hinrel⟩
  | @derefBoxPtr p boxPlace h₁ hbox₁ it inner₁ _ hr₁ _ hrBox₁ ih1 ihBox =>
    obtain ⟨hb₂, hp₂, _, hrd1⟩ := ih1; obtain ⟨w₂, hr₂, hrel1⟩ := hrd1 _ hr₁
    have hr₂' : hb₂.read? Ω₂ = some (.boxDerefPtr boxPlace it) := by cases hrel1 with | refl => exact hr₂
    obtain ⟨hbox₂, hbp₂, hpathBox, hrdBox⟩ := ihBox; obtain ⟨wb₂, hrb₂, hrelBox⟩ := hrdBox _ hrBox₁
    obtain ⟨inner₂, hwb_eq, hinrel⟩ : ∃ inner₂, wb₂ = .box inner₂ ∧ ValBotRel inner₁ inner₂ := by
      cases hrelBox with | refl => exact ⟨_, rfl, .refl _⟩ | box hi => exact ⟨_, rfl, hi⟩
    subst hwb_eq; refine ⟨hbox₂.comp (.box .hole), .derefBoxPtr hp₂ hr₂' hbp₂ hrb₂, hpathBox.comp (.box .hole), fun w₁ hr => ?_⟩
    rw [SymHole.read?_comp, hrBox₁] at hr; simp only [Option.bind_some, SymValCtx.extract?, Option.some.injEq] at hr; subst hr
    exact ⟨inner₂, by rw [SymHole.read?_comp, hrb₂]; simp [SymValCtx.extract?], hinrel⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
private theorem srj_bigSepL_intro_of_mem {α : Type} {Φ : α → IProp GF} [∀ a, Persistent (PROP := IProp GF) (Φ a)]
    {P : IProp GF} [Persistent (PROP := IProp GF) P] :
    ∀ (l : List α), (∀ a ∈ l, P ⊢@{IProp GF} Φ a) → P ⊢@{IProp GF} ([∗list] a ∈ l, Φ a)
  | [], _ => by iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
  | a :: tl, h => by
    iintro #HP; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; isplitr
    · iapply (h a (.head _)); iexact HP
    · iapply (srj_bigSepL_intro_of_mem tl (fun b hb => h b (.tail _ hb))); iexact HP

/-- Internal `BoxDerefPtrCoherence` transport for `.localHole x C` on BOTH `weakenToBot` and `moveToAnon`,
    requiring only `Ω'.boxDerefPtrsAlive` (`[P1-2]`). -/
theorem srj_boxDerefPtrCoherence_localHole_bot_or_move (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) {fr : StackFrame (BasicMem T)} (localPty? : LocalId → Option PolyTyId)
    {llbcLoc llbcLoc' : LocalId → LLBCVal} {llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal}
    {Ω Ω' : SymState} {x : LocalId} {C : SymValCtx} {v_old v_mid : SymVal} {ty : SymTy} {v_sub : LLBCVal}
    (hx : Ω.getLocal? x = some (.live v_old)) (hfold : C.plug v_mid = v_old)
    (hns_C : C.insideLoanShr = false) (halive' : Ω'.boxDerefPtrsAlive)
    (hll_ne : ∀ y, y ≠ x → llbcLoc' y = llbcLoc y)
    (hll_x : C ≠ .hole → ∃ τ_x τ_sub repl,
      OwnValCtxShape env L S C τ_x (llbcLoc x) τ_sub v_sub repl ∧ llbcLoc' x = repl .bot)
    (hmode : (Ω' = Ω.setLocal x (.live (C.plug (.bot ty))) ∧ llbcAnon' = llbcAnon) ∨
      (∃ u, Ω.AnonFresh u ∧ Ω' = (Ω.setLocal x (.live (C.plug (.bot ty)))).setAnon u v_mid ∧
        (C = .hole → v_sub = llbcLoc x) ∧
        (C ≠ .hole → ∃ τ_x τ_sub repl, OwnValCtxShape env L S C τ_x (llbcLoc x) τ_sub v_sub repl) ∧
        llbcAnon' = fun w => if w = u then v_sub else llbcAnon w)) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc' llbcAnon' Ω' := by
  let Ω₁ := Ω.setLocal x (.live (C.plug (.bot ty)))
  have hv_mid : C.extract? v_old = some v_mid := SymValCtx.extract?_eq_some_iff.mpr hfold.symm
  have hwrite₁ : (SymHole.localHole x C).write? Ω (.bot ty) = some Ω₁ := by
    simp [SymHole.write?, hx, hv_mid, Ω₁]
  have hloc_eq : Ω'.locals = Ω₁.locals := by rcases hmode with ⟨rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> rfl
  have hget_x' : Ω'.getLocal? x = some (.live (C.plug (.bot ty))) := by
    change Ω'.locals[x]? = _; rw [hloc_eq]; exact SymState.getLocal?_setLocal_self Ω x _
  have hsub₁ : ∀ bp ∈ Ω₁.allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := fun bp hm => by
    rcases allBoxDerefPtrPlaces_write?_sub hwrite₁ bp hm with hw | hold
    · simp [boxDerefPtrPlacesInVal] at hw
    · exact hold
  have hsub_bp : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := by
    intro bp hm
    rcases hmode with ⟨rfl, _⟩ | ⟨u, _, rfl, _⟩
    · exact hsub₁ bp hm
    · simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap] at hm
      rcases hm with hloc_m | ⟨⟨w, vw⟩, hw, hbp⟩
      · exact hsub₁ bp (by simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap]; exact Or.inl hloc_m)
      · have hw' := ((Ω₁.setAnon u v_mid).getAnon?_eq_some_iff_mem_toList w vw).mpr hw
        by_cases hwu : w = u
        · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw'; subst hw'
          have hplug_m : bp ∈ boxDerefPtrPlacesInVal v_old :=
            hfold ▸ srj_boxDerefPtrPlacesInVal_plug_mem C v_mid bp hbp
          simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap]
          exact Or.inl ⟨(x, .live v_old), (Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx, hplug_m⟩
        · rw [SymState.getAnon?_setAnon_ne Ω₁ _ (Ne.symm hwu)] at hw'
          simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap]
          exact Or.inr ⟨(w, vw), (Ω.getAnon?_eq_some_iff_mem_toList w vw).mp hw', hbp⟩
  have hres_to_Ω₁ : ∀ {bp hb}, ResolvePlace Ω' bp hb → ResolvePlace Ω₁ bp hb :=
    srj_resolvePlace_of_local_read fun h₀ _ hl hw => by
      cases h₀ with
      | localHole y C₀ => simpa [SymHole.read?, SymState.getLocal?, hloc_eq] using hw
      | anonHole _ _ => simp [SymHole.isLocal] at hl
  have hloc_rel : ∀ y v₁, Ω₁.getLocal? y = some (.live v₁) →
      ∃ v₂, Ω.getLocal? y = some (.live v₂) ∧ ValBotRel v₁ v₂ := by
    intro y v₁ hy
    by_cases hyx : y = x
    · subst hyx; simp only [Ω₁, SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
      subst hy; exact ⟨v_old, hx, hfold ▸ ValBotRel.of_plug_bot v_mid ty C⟩
    · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
      exact ⟨v₁, hy, .refl v₁⟩
  have hstep : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces,
      ([∗list] q ∈ Ω.allBoxDerefPtrPlaces, BoxDerefPtrTargetCoh env fr localPty? llbcLoc llbcAnon Ω q) ⊢@{IProp GF}
        BoxDerefPtrTargetCoh env fr localPty? llbcLoc' llbcAnon' Ω' bp := by
    intro bp hmem'
    obtain ⟨hb', inner', hres', hread'_hb⟩ := halive' bp hmem'
    obtain ⟨hb₀, hres₀, hpath, _⟩ := srj_resolvePlace_lift_bot hloc_rel (hres_to_Ω₁ hres')
    have hmem : bp ∈ Ω.allBoxDerefPtrPlaces := hsub_bp bp hmem'
    iintro #HL
    icases (BigSepL.bigSepL_mem (PROP := IProp GF) hmem) $$ HL with #Hbp
    unfold BoxDerefPtrTargetCoh
    icases Hbp with ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, _, hll_hb, hraw⟩, #Hbak⟩
    have hhb_eq : hb₀ = hb := srj_resolvePlace_det hres₀ hres; subst hhb_eq
    have hloc_hb' : hb'.isLocal = true := hres'.isLocal
    cases hpath with
    | anonHole _ _ => simp [SymHole.isLocal] at hloc_hb'
    | @localHole y C_hb' C_hb hC_path =>
      have hll_hb' : ∃ inner_v', holeLLBCVal? llbcLoc' llbcAnon' (.localHole y C_hb') = some (.box p_heap inner_v') := by
        dsimp only [holeLLBCVal?] at hll_hb ⊢
        have hsame : symValCtxLLBC? C_hb' (llbcLoc y) = some (.box p_heap inner_v) :=
          (srj_symValCtxLLBC?_of_samePath hC_path (llbcLoc y)).trans hll_hb
        by_cases hyx : y = x
        · subst hyx; simp only [SymHole.read?, hget_x'] at hread'_hb
          have hC_ne : C ≠ .hole := fun hC => by subst hC; cases C_hb' <;> simp [SymValCtx.plug, SymValCtx.extract?] at hread'_hb
          obtain ⟨τ_x, τ_sub, repl, hsh, hll_eq⟩ := hll_x hC_ne
          rw [hll_eq]
          exact (srj_symValCtxLLBC?_disjoint_repl env L S C_hb' hsh hns_C).2 inner' p_heap inner_v hread'_hb hsame
        · rw [hll_ne y hyx]; exact ⟨inner_v, hsame⟩
      obtain ⟨inner_v', hll_hb''⟩ := hll_hb'
      have hraw' : ∀ (h_src : SymHole) (it : SymTy),
          h_src.read? Ω' = some (.boxDerefPtr bp it) →
          holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap.ptr) := by
        intro h_src it hs'
        cases h_src with
        | localHole z C_s =>
          dsimp only [holeLLBCVal?]
          by_cases hzx : z = x
          · subst z; simp only [SymHole.read?, hget_x'] at hs'
            have hC_ne : C ≠ .hole := fun hC => by subst hC; cases C_s <;> simp [SymValCtx.plug, SymValCtx.extract?] at hs'
            obtain ⟨τ_x, τ_sub, repl, hsh, hll_eq⟩ := hll_x hC_ne
            obtain ⟨C_s₀, hdisj, hsame_ll⟩ := (srj_plug_extract?_disjoint (v_hole := v_mid) (ty := ty)
              (fun C₀ w _ h0 => by cases C₀ <;> simp_all [SymValCtx.plug]) C C_s hns_C).1 hs'
            have hs₀ : (SymHole.localHole x C_s₀).read? Ω = some (.boxDerefPtr bp it) := by
              simp only [SymHole.read?, hx]; first | (rw [← hfold]; exact hdisj) | (rw [hfold]; exact hdisj)
            rw [hll_eq, (srj_symValCtxLLBC?_disjoint_repl env L S C_s hsh hns_C).1 (.boxDerefPtr bp it) rfl hs', ← hsame_ll]
            exact hraw (.localHole x C_s₀) it hs₀
          · have hget_z' : Ω'.getLocal? z = Ω.getLocal? z := by
              change Ω'.locals[z]? = Ω.locals[z]?
              rw [hloc_eq]; exact SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hzx)
            have hs₀ : (SymHole.localHole z C_s).read? Ω = some (.boxDerefPtr bp it) := by
              simpa only [SymHole.read?, hget_z'] using hs'
            rw [hll_ne z hzx]; exact hraw (.localHole z C_s) it hs₀
        | anonHole w C_s =>
          rcases hmode with ⟨rfl, rfl⟩ | ⟨u, _, rfl, hv_hole, hsh_ne, rfl⟩
          · exact hraw (.anonHole w C_s) it hs'
          · dsimp only [holeLLBCVal?]
            by_cases hwu : w = u
            · subst hwu; simp only [↓reduceIte]
              simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hs'
              have hs₀ : (SymHole.localHole x (C.comp C_s)).read? Ω = some (.boxDerefPtr bp it) := by
                simp only [SymHole.read?, hx, SymValCtx.extract?_comp, ← hfold, SymValCtx.extract?_plug, Option.bind_some, hs']
              have hcomp_raw : symValCtxLLBC? (C.comp C_s) (llbcLoc x) = some (.rawPtr p_heap.ptr) :=
                hraw (.localHole x (C.comp C_s)) it hs₀
              by_cases hC : C = .hole
              · subst hC; rw [hv_hole rfl]; simpa [SymValCtx.comp] using hcomp_raw
              · obtain ⟨τ_x, τ_sub, repl, hsh⟩ := hsh_ne hC
                rw [srj_symValCtxLLBC?_comp C C_s (llbcLoc x), (symValCtxLLBC?_of_ownValCtxShape hsh).1, Option.bind_some] at hcomp_raw
                exact hcomp_raw
            · simp only [hwu, ↓reduceIte]
              have hs₀ : (SymHole.anonHole w C_s).read? Ω = some (.boxDerefPtr bp it) := by
                rw [SymHole.read?, SymState.getAnon?_setAnon_ne Ω₁ v_mid (Ne.symm hwu)] at hs'
                exact hs'
              exact hraw (.anonHole w C_s) it hs₀
      iexists (.localHole y C_hb'), inner', p_heap, inner_v'
      isplitr; · ipureintro; exact ⟨hres', hread'_hb, hll_hb'', hraw'⟩
      dsimp only [boxTargetBak]; iexact Hbak
  unfold BoxDerefPtrCoherence
  iintro ⟨_, #Hlist⟩
  isplitr; · ipureintro; exact halive'
  iapply (srj_bigSepL_intro_of_mem Ω'.allBoxDerefPtrPlaces hstep)
  iexact Hlist

private abbrev SrjSymBLeProp (Ω Ω' : SymState) (Γ_symB : SymBValEnv) : Prop :=
  ∀ o L₀ ℓ_p,
    (∀ x v, Ω'.getLocal? x = some (.live v) → valSymBShrFracSum o Γ_symB L₀ ℓ_p v = 0 ∨
      (∃ x₀ v₀, Ω.getLocal? x₀ = some (.live v₀) ∧ valSymBShrFracSum o Γ_symB L₀ ℓ_p v ≤ valSymBShrFracSum o Γ_symB L₀ ℓ_p v₀) ∨
      (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ valSymBShrFracSum o Γ_symB L₀ ℓ_p v ≤ valSymBShrFracSum o Γ_symB L₀ ℓ_p v₀)) ∧
    (∀ u v, Ω'.getAnon? u = some v → valSymBShrFracSum o Γ_symB L₀ ℓ_p v = 0 ∨
      (∃ x₀ v₀, Ω.getLocal? x₀ = some (.live v₀) ∧ valSymBShrFracSum o Γ_symB L₀ ℓ_p v ≤ valSymBShrFracSum o Γ_symB L₀ ℓ_p v₀) ∨
      (∃ u₀ v₀, Ω.getAnon? u₀ = some v₀ ∧ valSymBShrFracSum o Γ_symB L₀ ℓ_p v ≤ valSymBShrFracSum o Γ_symB L₀ ℓ_p v₀))

/-- Sealed `{extPin}`-preserving `CharonStateInterp` entailment for `.eraseAnon u`
    (`v.hasNoLoansOrBorrows = true`). -/
theorem CharonStateInterp_eraseAnon_entails_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {u : LLBC.Unnamed} {v : SymVal}
    (hlook : Ω.getAnon? u = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin (Ω.eraseAnon u) L S slotRes U edges ectx F_abs shrReqs extRet) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr (Ω.eraseAnon u) env_exec extPin := by
  refine CharonStateInterp_elim fun wit => ?_; iintro Hbody
  icases (srj_body_peek_wf sc γt γf fr Ω env_exec wit extPin) $$ Hbody with ⟨%hwf, Hbody⟩
  have hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.eraseAnon u) := hwf.stateRelStep (.eraseAnon hlook hnoLB)
  have hno := srj_val_no_leaves_of_noLB v hnoLB; have hnoSymB := srj_hasNoSymB_of_noLB v hnoLB
  have hget_er : ∀ w, (Ω.eraseAnon u).getAnon? w = if w = u then none else Ω.getAnon? w := fun w => by
    by_cases hw : w = u
    · subst hw; simp [SymState.getAnon?_eraseAnon_self]
    · simp only [hw, ↓reduceIte]; exact SymState.getAnon?_eraseAnon_ne Ω (Ne.symm hw)
  have hperm_er := (srj_extTreeMap_erase_cons_perm Ω.anons hlook).symm
  have hsum_eq : ∀ o L₀ ℓ_p, stateShrFracSumPhys o sc.env.krate (Ω.eraseAnon u) wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms =
      stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := fun o L₀ ℓ_p => by
    unfold stateShrFracSumPhys; congr 1; congr 1; congr 1
    have hp := os_rat_perm_sum_eq (hperm_er.symm.map fun (p : LLBC.Unnamed × SymVal) => valShrFracSum o L₀ (wit.F_anon p.1) ℓ_p p.2 + valSymBShrFracSum o wit.Γ_symB L₀ ℓ_p p.2)
    simp only [SymState.eraseAnon, List.map_cons, List.sum_cons] at hp ⊢
    rw [hp, srj_valShrFracSum_zero_of_noLB o L₀ (wit.F_anon u) ℓ_p v hnoLB, srj_valSymBShrFracSum_zero_of_noSymB o wit.Γ_symB L₀ ℓ_p v hnoSymB, Rat.add_zero, Rat.zero_add]
  have hres_eq : ∀ o L₀ ℓ_p, stateResOnlyFracSum o (Ω.eraseAnon u) L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p =
      stateResOnlyFracSum o Ω L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p := fun o L₀ ℓ_p => by
    unfold stateResOnlyFracSum; congr 1; congr 1
    have hp := os_rat_perm_sum_eq (hperm_er.symm.map fun (p : LLBC.Unnamed × SymVal) => valResFracSum o L₀ (wit.F_anon p.1) ℓ_p p.2)
    simp only [SymState.eraseAnon, List.map_cons, List.sum_cons] at hp ⊢
    rw [hp, srj_valResFracSum_zero_of_noLB o L₀ (wit.F_anon u) ℓ_p v hnoLB, Rat.zero_add]
  have hhost_shr_iff : ∀ ℓ sn, (∃ h : SymHole, h.read? (Ω.eraseAnon u) = some (.loanShr ℓ sn)) ↔ ∃ h : SymHole, h.read? Ω = some (.loanShr ℓ sn) := fun ℓ sn => by
    constructor
    · rintro ⟨h, hr⟩; cases h with
      | localHole x C => exact ⟨.localHole x C, hr⟩
      | anonHole u' C =>
        by_cases huu : u' = u
        · subst huu; simp [SymHole.read?, hget_er] at hr
        · exact ⟨.anonHole u' C, by simpa [SymHole.read?, hget_er, huu] using hr⟩
    · rintro ⟨h, hr⟩; cases h with
      | localHole x C => exact ⟨.localHole x C, hr⟩
      | anonHole u' C =>
        by_cases huu : u' = u
        · subst huu; simp only [SymHole.read?, hlook] at hr
          have h1 := srj_count_shrLoansInVal_extract?_eq_succ C v hr
          have h0 : (shrLoansInVal v).count ℓ = 0 := List.count_eq_zero.mpr (by rw [mem_shrLoansInVal_iff]; simp [hno.2.2.2.2.2.1 ℓ]); omega
        · exact ⟨.anonHole u' C, by simpa [SymHole.read?, hget_er, huu] using hr⟩
  have hshr_iff : ∀ ℓ_r, SymStateContainsBorrowShr (Ω.eraseAnon u) ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r := fun ℓ_r => by
    constructor
    · rintro (h | ⟨u', w, hu', hw⟩ | h)
      · exact Or.inl h
      · rw [hget_er] at hu'; split at hu'
        · cases hu'
        · exact Or.inr (Or.inl ⟨u', w, hu', hw⟩)
      · exact Or.inr (Or.inr h)
    · rintro (h | ⟨u', w, hu', hw⟩ | h)
      · exact Or.inl h
      · by_cases huu : u' = u
        · subst huu; rw [hlook] at hu'; cases hu'; exact absurd hw (hno.2.1 ℓ_r)
        · exact Or.inr (Or.inl ⟨u', w, by simp [hget_er, huu, hu'], hw⟩)
      · exact Or.inr (Or.inr h)
  have helim : ∀ {P : SymVal → Prop}, ((∃ x w, (Ω.eraseAnon u).getLocal? x = some (.live w) ∧ P w) ∨ (∃ u' w, (Ω.eraseAnon u).getAnon? u' = some w ∧ P w)) →
      (∃ x w, Ω.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u' w, Ω.getAnon? u' = some w ∧ P w) := fun hc =>
    hc.elim Or.inl fun ⟨u', w, hu', hw⟩ => by rw [hget_er] at hu'; split at hu'; cases hu'; exact Or.inr ⟨u', w, hu', hw⟩
  have h3elim : ∀ {P : SymVal → Prop} {Q : Prop},
      ((∃ x w, (Ω.eraseAnon u).getLocal? x = some (.live w) ∧ P w) ∨ (∃ u' w, (Ω.eraseAnon u).getAnon? u' = some w ∧ P w) ∨ Q) →
      ((∃ x w, Ω.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u' w, Ω.getAnon? u' = some w ∧ P w) ∨ Q) := fun h => by
    rcases h with h1 | h2 | h3; exact Or.inl h1; exact (helim (Or.inr h2)).elim Or.inl (Or.inr ∘ Or.inl); exact Or.inr (Or.inr h3)
  icases (srj_body_split_slots sc γt γf fr Ω env_exec wit extPin) $$ Hbody with ⟨Hloc, Han, Hpoly, HanMut, Hno⟩
  have hloc_er : OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω =
      OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.eraseAnon u) := by
    unfold OwnLocalSlots; rfl
  irevert Hloc; rw [hloc_er]; iintro Hloc
  ihave Hclose := (srj_no_slots_update_withExtPin sc γt γf fr Ω (Ω.eraseAnon u) env_exec wit wit.anonTy? wit.anonApp? wit.F_loc wit.F_anon
    wit.llbcLoc wit.llbcAnon hwf' rfl rfl (fun _ _ => h3elim) (fun _ _ => h3elim) (fun _ => helim) (fun _ _ => helim) (fun _ _ => helim)
    hhost_shr_iff (fun _ ⟨h, ty', hr⟩ => by
      cases h with
      | localHole x C => exact ⟨.localHole x C, ty', hr⟩
      | anonHole u' C =>
        by_cases huu : u' = u
        · subst huu; simp [SymHole.read?, hget_er] at hr
        · exact ⟨.anonHole u' C, ty', by simpa [SymHole.read?, hget_er, huu] using hr⟩)
    hshr_iff (fun _ _ => h3elim) (fun _ => h3elim)
    (fun s hs => by rw [mem_allSyms_iff_containsSym] at hs ⊢; exact h3elim hs)
    (fun _ _ => h3elim)
    (fun ℓ hℓ => by
      rw [mem_allLoans_iff_containsLoan] at hℓ ⊢
      rcases hℓ with h1 | ⟨u', w, hu', hs⟩ | h3 | h4
      · exact Or.inl h1
      · rw [hget_er] at hu'; split at hu'; cases hu'; exact Or.inr (Or.inl ⟨u', w, hu', hs⟩)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4)))
    (fun ℓ ⟨hex, hbm⟩ => ⟨hex, h3elim hbm⟩)
    (fun ℓ τ₂ x w hc hx => by simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc; exact hc.1.1 (x, .live w) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live w)).mp hx))
    (fun ℓ τ₂ u' w hc hu => by rw [hget_er] at hu; split at hu; cases hu; simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc; exact hc.1.2 (u', w) ((Ω.getAnon?_eq_some_iff_mem_toList u' w).mp hu))
    (fun _ => helim)
    (fun _ _ _ => ⟨fun x w hx => Or.inr (Or.inl ⟨x, w, hx, Rat.le_refl⟩), fun u' w hu => by rw [hget_er] at hu; split at hu; cases hu; exact Or.inr (Or.inr ⟨u', w, hu, Rat.le_refl⟩)⟩)
    hsum_eq hres_eq (srj_boxDerefPtrCoherence_eraseAnon sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon hlook)
    (fun σ τ =>
      ⟨fun h₀ hr₀ => by
        cases h₀ with
        | localHole x C => exact ⟨.localHole x C, hr₀⟩
        | anonHole u' C =>
          by_cases huu : u' = u
          · subst huu; simp only [SymHole.read?, hlook] at hr₀; exact False.elim (srj_extract?_symB_false_of_hasNoSymB hnoSymB hr₀)
          · exact ⟨.anonHole u' C, by simpa [SymHole.read?, hget_er, huu] using hr₀⟩,
       fun h' hr' => by
        cases h' with
        | localHole x C => exact ⟨.localHole x C, hr', fun _ h => h⟩
        | anonHole u' C =>
          by_cases huu : u' = u
          · subst huu; simp [SymHole.read?, hget_er] at hr'
          · exact ⟨.anonHole u' C, by simpa [SymHole.read?, hget_er, huu] using hr', fun _ h => h⟩⟩)
    extPin (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)) $$ Hno
  icases (CharonStateInterpBody_erase_anon sc γt γf fr Ω env_exec wit hlook) $$ Han with ⟨%_, %_, _, Han'⟩
  ihave Hpoly' := (OwnAnonPolyVals_erase sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hlook) $$ Hpoly
  ihave HanMut' := (AnonMutPayloads_erase sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
    wit.anonTy? wit.placePin Ω env_exec hlook hno.2.2.2.2.2.1 wit.anonApp? wit.llbcAnon) $$ HanMut
  icases Hclose $$ [Hloc Han' Hpoly' HanMut'] with ⟨%wit', Hbody'⟩
  · iframe Hloc Han' Hpoly' HanMut'
  · iapply (CharonStateInterp_intro wit'); iexact Hbody'

theorem CharonStateInterp_eraseAnon_entails
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {u : LLBC.Unnamed} {v : SymVal}
    (hlook : Ω.getAnon? u = some v) (hnoLB : v.hasNoLoansOrBorrows = true) :
    CharonStateInterp sc γt γf fr Ω env_exec ⊢@{IProp GF} CharonStateInterp sc γt γf fr (Ω.eraseAnon u) env_exec :=
  CharonStateInterp_eraseAnon_entails_withExtPin sc γt γf fr Ω env_exec hlook hnoLB
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial)

/-- `wpWith`-coupled `{extPin}`-preserving soundness for `StateRelStepWithEnv.pureStep (.eraseAnon u)`. -/
theorem CharonStateInterp_eraseAnon_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {u : LLBC.Unnamed} {v : SymVal}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hlook : Ω.getAnon? u = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin (Ω.eraseAnon u) L S slotRes U edges ectx F_abs shrReqs extRet) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx, NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω.eraseAnon u) env' extPin ∗ Ψ env' := by
  iintro Hinterp Hpool Hwp; irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
  imodintro; iexists env_exec; isplitl [Hpool]; · iexact Hpool
  isplitr [Hψ]; · iapply (CharonStateInterp_eraseAnon_entails_withExtPin sc γt γf fr Ω env_exec hlook hnoLB extPin hExtPin); iexact Hinterp
  · iexact Hψ

theorem CharonStateInterp_eraseAnon
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {u : LLBC.Unnamed} {v : SymVal}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hlook : Ω.getAnon? u = some v) (hnoLB : v.hasNoLoansOrBorrows = true) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx, NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr (Ω.eraseAnon u) env' ∗ Ψ env' :=
  CharonStateInterp_eraseAnon_withExtPin sc γt γf fr Ω env_exec hlook hnoLB
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Unconditional `{extPin}`-preserving soundness of `StateRelStepWithEnv.pureStep .eraseAllAnons`. -/
theorem CharonStateInterp_eraseAllAnons_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hclean : Ω' = { Ω with anons := Ω.anons.toList.foldl (fun acc (u, v) => if v.hasNoLoansOrBorrows then acc.erase u else acc) Ω.anons })
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ (Ω₀ : SymState) (u : LLBC.Unnamed) (v : SymVal) L S slotRes U edges ectx F_abs shrReqs extRet,
      Ω₀.getAnon? u = some v → v.hasNoLoansOrBorrows = true →
      extPin Ω₀ L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin (Ω₀.eraseAnon u) L S slotRes U edges ectx F_abs shrReqs extRet) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx, NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env' extPin ∗ Ψ env' := by
  subst hclean
  have hfold : ∀ (xs : List (LLBC.Unnamed × SymVal)) (Ω₀ : SymState), (xs.map Prod.fst).Nodup → (∀ p ∈ xs, Ω₀.getAnon? p.1 = some p.2) →
      CharonStateInterp sc γt γf fr Ω₀ env_exec extPin ⊢@{IProp GF}
        CharonStateInterp sc γt γf fr { Ω₀ with anons := xs.foldl (fun acc (u, v) => if v.hasNoLoansOrBorrows then acc.erase u else acc) Ω₀.anons } env_exec extPin := by
    intro xs; induction xs with | nil => intro _ _ _; exact .rfl | cons p xs ih =>
      rcases p with ⟨u, v⟩; intro Ω₀ hnd hcov; simp only [List.foldl_cons]
      have hu : Ω₀.getAnon? u = some v := hcov (u, v) (.head _)
      have hnd_rest : (xs.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      have hne_rest : ∀ q ∈ xs, q.1 ≠ u := fun q hq he => (List.nodup_cons.mp hnd).1 (he ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      cases hnlb : v.hasNoLoansOrBorrows with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih Ω₀ hnd_rest (fun q hq => hcov q (.tail _ hq))
      | true =>
        simp only [↓reduceIte]
        exact (CharonStateInterp_eraseAnon_entails_withExtPin sc γt γf fr Ω₀ env_exec hu hnlb extPin
            (fun L S slotRes U edges ectx F_abs shrReqs extRet => hExtPin Ω₀ u v L S slotRes U edges ectx F_abs shrReqs extRet hu hnlb)).trans
          (ih (Ω₀.eraseAnon u) hnd_rest fun q hq => by rw [SymState.getAnon?_eraseAnon_ne _ (Ne.symm (hne_rest q hq))]; exact hcov q (.tail _ hq))
  have hnd_an : (Ω.anons.toList.map Prod.fst).Nodup := by
    have hpw := cntExtTreeMap_toList_pairwise_ne Ω.anons; generalize Ω.anons.toList = ps at hpw
    induction ps with | nil => exact .nil | cons _ _ ih =>
      rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => let ⟨q, hq, heq⟩ := List.mem_map.mp hm; hpw.1 q hq heq.symm, ih hpw.2⟩
  iintro Hinterp Hpool Hwp; irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
  imodintro; iexists env_exec; isplitl [Hpool]; · iexact Hpool
  isplitr [Hψ]; · iapply (hfold Ω.anons.toList Ω hnd_an (fun p hp => (Ω.getAnon?_eq_some_iff_mem_toList p.1 p.2).mpr hp)); iexact Hinterp
  · iexact Hψ

theorem CharonStateInterp_eraseAllAnons
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hclean : Ω' = { Ω with anons := Ω.anons.toList.foldl (fun acc (u, v) => if v.hasNoLoansOrBorrows then acc.erase u else acc) Ω.anons }) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx, NaPool γt (↑unsyncN) ∗ CharonStateInterp sc γt γf fr Ω' env' ∗ Ψ env' :=
  CharonStateInterp_eraseAllAnons_withExtPin sc γt γf fr Ω Ω' env_exec hclean
    (fun _ _ _ _ _ _ _ _ _ _ => True) (by intros; trivial)

/-- Uniform Phase-2 `LUpd1` soundness of `StateRelStepWithEnv.pureStep (.weakenToBot ...)`
    with `{extPin}` preservation (`v.hasNoLoansOrBorrows = true`). -/
theorem CharonStateInterp_weakenToBot_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) {h : SymHole} {v : SymVal} {ty : SymTy}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hread : h.read? Ω = some v) (hnotInBor : h.insideBorrowMut = false) (hnotInShr : h.insideLoanShr = false)
    (hnoLB : v.hasNoLoansOrBorrows = true) (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true) (hwrite : h.write? Ω (.bot ty) = some Ω')
    (hdeinit : ∀ x C, h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) → ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → LocalHoleDeinitOk sc C τ_x pty)
    (hbdp : WriteBotBoxDerefOk sc.env fr sc.localPty? Ω Ω' h)
    (han_deinit : ∀ u C t_u, h = .anonHole u C → C ≠ .hole →
      (∃ wit : CharonStateWit sc γt Ω env_exec, wit.anonApp? u = some t_u) →
      ∀ τ_u, AnonModeBWeakenDeinitOk sc C τ_u t_u)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin Ω' L S slotRes U edges ectx F_abs shrReqs extRet) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env', CharonStateInterp sc γt γf fr Ω' env' extPin ∗ Ψ env') := by
  iintro Hinterp Hwp; irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
  iapply (LUpd_bind sc.env.hκ.toInstCtx γt γf) $$ [Hwp]; · { iapply LUpd_fupd; iexact Hwp }
  iintro Hψ; icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin).1 $$ Hinterp with ⟨%wit, Hbody⟩
  icases (srj_body_peek_wf sc γt γf fr Ω env_exec wit extPin) $$ Hbody with ⟨%hwf, Hbody⟩
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' := hwf.stateRelStep (.weakenToBot hread hnotInBor hnotInShr hnoLB hty hwrite)
  have hno := srj_val_no_leaves_of_noLB v hnoLB; have hnoSymB := srj_hasNoSymB_of_noLB v hnoLB
  obtain ⟨hstat, habs, hsub_P, hrev_P, hshr_1, hshr_2, hmut_1⟩ := srj_write_bot_sub_props hread hnotInShr hwrite
  obtain ⟨hsym_sub, hsymb_sub, hshr_leaf_sub, hshr_ty_sub, hres_ty_sub, hsb_has_sub, hsb_Ω_sub,
    hsym_mem_sub, hlmut_sub, hall_loans_sub, hext_mut_sub, hpin_sub⟩ := srj_leaf_monos_of_sub_P (ext := sc.ext) hstat habs hsub_P
  have hshr_leaf_rev := fun ℓ => hrev_P (hno.2.1 ℓ) (.borrowShrLeaf ℓ)
  have hhost_shr_iff : ∀ ℓ sn, (∃ h' : SymHole, h'.read? Ω' = some (.loanShr ℓ sn)) ↔ ∃ h' : SymHole, h'.read? Ω = some (.loanShr ℓ sn) := fun ℓ sn =>
    ⟨hshr_1 ℓ sn, fun hw => (hshr_2 ℓ sn hw).elim id fun ⟨C_in, hin⟩ => by
      have := srj_count_shrLoansInVal_extract?_eq_succ C_in v hin
      have h0 := List.count_eq_zero.mpr (by rw [mem_shrLoansInVal_iff]; exact Bool.eq_false_iff.mp (hno.2.2.2.2.2.1 ℓ)); omega⟩
  have hshr_iff : ∀ ℓ_r, SymStateContainsBorrowShr Ω' ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r := fun ℓ_r =>
    ⟨fun hc => hc.elim (fun h1 => ((hshr_leaf_sub ℓ_r) (Or.inl h1)).imp id Or.inl) (fun hc => hc.elim (fun h2 => ((hshr_leaf_sub ℓ_r) (Or.inr h2)).imp id Or.inl) (fun h3 => Or.inr (Or.inr (habs ▸ h3)))),
     fun hc => hc.elim (fun h1 => ((hshr_leaf_rev ℓ_r) (Or.inl h1)).imp id Or.inl) (fun hc => hc.elim (fun h2 => ((hshr_leaf_rev ℓ_r) (Or.inr h2)).imp id Or.inl) (fun h3 => Or.inr (Or.inr (habs ▸ h3))))⟩
  have hfind_tr : ∀ ℓ t_loan snap, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true → t_loan.read? Ω = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧ t_loan'.read? Ω' = some (.loanShr ℓ snap) := fun ℓ t_loan snap _ ht hr => by
    obtain ⟨t₀, ht₀, hr₀⟩ : ∃ t₀ : SymReadTarget, t₀.isHoleTarget = true ∧ t₀.read? Ω' = some (.loanShr ℓ snap) := by
      cases t_loan with
      | symHole h => obtain ⟨h', hr'⟩ := (hhost_shr_iff ℓ snap).mpr ⟨h, hr⟩; exact ⟨.symHole h', rfl, hr'⟩
      | absHole aid idx C => exact ⟨.absHole aid idx C, rfl, by simpa only [SymReadTarget.read?, SymState.findAbs?, habs] using hr⟩
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    exact srj_findLoanShr?_of_hole_read hwf'.partialWF ht₀ hr₀
  cases h with
  | anonHole u C =>
    have hwr0 := hwrite; simp only [SymHole.write?] at hwr0; cases hu : Ω.getAnon? u <;> simp [hu] at hwr0; rename_i v_old
    rcases hwr0 with ⟨hex, rfl⟩; obtain ⟨v_mid, hv_mid⟩ := Option.isSome_iff_exists.mp hex
    have hfold : C.plug v_mid = v_old := (SymValCtx.extract?_eq_some_iff.mp hv_mid).symm
    simp only [SymHole.read?, hu, hv_mid, Option.some.injEq] at hread; subst hread; have hns_C : C.insideLoanShr = false := hnotInShr
    have hperm_u := srj_extTreeMap_insert_some_perm Ω.anons (C.plug (.bot ty)) hu; have hperm_0 := (srj_extTreeMap_erase_cons_perm Ω.anons hu).symm
    have hsum_eq : ∀ o L₀ ℓ_p, stateShrFracSumPhys o sc.env.krate (Ω.setAnon u (C.plug (.bot ty))) wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms =
        stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := fun o L₀ ℓ_p => by
      unfold stateShrFracSumPhys; dsimp only [SymState.setAnon]; congr 1; congr 1; congr 1; rw [os_rat_perm_sum_eq (hperm_u.map _), os_rat_perm_sum_eq (hperm_0.symm.map _)]; simp only [List.map_cons, List.sum_cons, ← hfold]
      rw [srj_plug_valShrFracSum_split o L₀ ℓ_p v_mid ty C (wit.F_anon u) hns_C, srj_plug_valSymBShrFracSum_split o wit.Γ_symB L₀ ℓ_p v_mid ty C hns_C, srj_valShrFracSum_zero_of_noLB o L₀ _ ℓ_p v_mid hnoLB, srj_valSymBShrFracSum_zero_of_noSymB o wit.Γ_symB L₀ ℓ_p v_mid hnoSymB, Rat.add_zero, Rat.add_zero]
    have hres_eq : ∀ o L₀ ℓ_p, stateResOnlyFracSum o (Ω.setAnon u (C.plug (.bot ty))) L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p =
        stateResOnlyFracSum o Ω L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p := fun o L₀ ℓ_p => by
      unfold stateResOnlyFracSum; dsimp only [SymState.setAnon]; congr 1; congr 1; rw [os_rat_perm_sum_eq (hperm_u.map _), os_rat_perm_sum_eq (hperm_0.symm.map _)]; simp only [List.map_cons, List.sum_cons, ← hfold]
      rw [srj_plug_valResFracSum_split o L₀ ℓ_p v_mid ty C (wit.F_anon u) hns_C, srj_valResFracSum_zero_of_noLB o L₀ _ ℓ_p v_mid hnoLB, Rat.add_zero]
    have hsb_le : SrjSymBLeProp Ω (Ω.setAnon u (C.plug (.bot ty))) wit.Γ_symB := fun o L₀ ℓ_p => ⟨fun x w hx => Or.inr (Or.inl ⟨x, w, hx, Rat.le_refl⟩), fun u' w hu' => by
      by_cases huu : u' = u
      · subst u'; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
        exact Or.inr (Or.inr ⟨u, v_old, hu, by rw [← hfold, srj_plug_valSymBShrFracSum_split o wit.Γ_symB L₀ ℓ_p v_mid ty C hns_C, srj_valSymBShrFracSum_zero_of_noSymB o wit.Γ_symB L₀ ℓ_p v_mid hnoSymB, Rat.add_zero]; exact Rat.le_refl⟩)
      · exact Or.inr (Or.inr ⟨u', w, by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hu', Rat.le_refl⟩)⟩
    have hlmut_loc : ∀ ℓ τ₂ y w, loanMutEraseTyCompat Ω ℓ τ₂ = true → (Ω.setAnon u (C.plug (.bot ty))).getLocal? y = some (.live w) → valLoanMutCompat ℓ τ₂ w = true := fun ℓ τ₂ y w hc hy => by
      simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc
      exact hc.1.1 (y, .live w) ((Ω.getLocal?_eq_some_iff_mem_toList y (.live w)).mp hy)
    have hlmut_an : ∀ ℓ τ₂ u' w, loanMutEraseTyCompat Ω ℓ τ₂ = true → (Ω.setAnon u (C.plug (.bot ty))).getAnon? u' = some w → valLoanMutCompat ℓ τ₂ w = true := fun ℓ τ₂ u' w hc hu' => by
      simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc
      by_cases huu : u' = u
      · subst u'; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
        exact srj_plug_valLoanMutCompat_pres C hns_C (hfold ▸ hc.1.2 (u, v_old) ((Ω.getAnon?_eq_some_iff_mem_toList u v_old).mp hu))
      · exact hc.1.2 (u', w) ((Ω.getAnon?_eq_some_iff_mem_toList u' w).mp (by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hu'))
    have hF_an_eq : (fun w => if w = u then wit.F_anon u else wit.F_anon w) = wit.F_anon := funext fun w => by by_cases h : w = u <;> simp [h]
    have hslot_close : ∀ (llbcAnon' : LLBC.Unnamed → LLBCVal),
        (∀ w, w ≠ u → llbcAnon' w = wit.llbcAnon w) →
        (∃ τ_u τ_sub v_sub repl, SrjAnonCtxShape sc.env wit.L wit.S C τ_u (wit.llbcAnon u) τ_sub v_sub repl ∧ llbcAnon' u = repl .bot) →
        ⊢@{IProp GF}
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.setAnon u (C.plug (.bot ty))) ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' (Ω.setAnon u (C.plug (.bot ty))) ∗
        OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' (Ω.setAnon u (C.plug (.bot ty))) ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin (Ω.setAnon u (C.plug (.bot ty))) env_exec wit.anonApp? llbcAnon' -∗
        CharonStateRestNoSlotsP2 sc γt fr Ω env_exec wit extPin -∗
        Ψ env_exec -∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
          iprop(∃ env', CharonStateInterp sc γt γf fr (Ω.setAnon u (C.plug (.bot ty))) env' extPin ∗ Ψ env') := by
      intro llbcAnon' hll_ne ⟨τ_u, τ_sub, v_sub, repl, hsh, hllu⟩
      have hbdp_upd := srj_boxDerefPtrCoherence_write_bot_path sc.env fr sc.localPty?
        (llbcLoc := wit.llbcLoc) (llbcLoc' := wit.llbcLoc) (llbcAnon := wit.llbcAnon) (llbcAnon' := llbcAnon')
        hwrite hbdp.alive' (fun _ h => h)
        (fun h_src bp it hs => by
          cases h_src with
          | localHole y C' => exact ⟨.localHole y C', hs, rfl⟩
          | anonHole u' C' =>
            by_cases huu : u' = u
            · subst u'; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hs
              obtain ⟨C'₀, hdisj, hsame_ll⟩ := (srj_plug_extract?_disjoint (v_hole := v_mid)
                (fun C₀ w hns₀ h0 => by cases C₀ <;> simp_all [SymValCtx.insideLoanShr, SymValCtx.plug]) C C' hns_C).1 hs
              refine ⟨.anonHole u C'₀, ?_, hsame_ll (wit.llbcAnon u)⟩
              dsimp only [SymHole.read?]; rw [hu, ← hfold]; exact hdisj
            · exact ⟨.anonHole u' C', by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hs, rfl⟩)
        (fun bp hb inner hr hrb _ =>
          ⟨inner, srj_resolvePlace_of_local_read (Ω' := Ω.setAnon u (C.plug (.bot ty)))
            (fun h₀ _ hl hw => by cases h₀; { exact hw }; simp [SymHole.isLocal] at hl) hr,
            by cases hb; { exact hrb }; have hl := hr.isLocal; simp [SymHole.isLocal] at hl⟩)
        (fun _ hb _ p_heap inner_v hres _ hll => by cases hb with | localHole _ _ => exact ⟨inner_v, hll⟩ | anonHole _ _ => exact absurd hres.isLocal (by simp [SymHole.isLocal]))
        (fun h_src bp it p_heap hs' hraw => by
          cases h_src with
          | localHole y C' => exact hraw
          | anonHole u' C' =>
            by_cases huu : u' = u
            · subst u'; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hs'
              simpa [holeLLBCVal?, hllu, (srj_symValCtxLLBC?_disjoint_repl_anon sc.env wit.L wit.S C' hsh hns_C).1 (.boxDerefPtr bp it) rfl hs'] using hraw
            · simpa [holeLLBCVal?, hll_ne u' huu] using hraw)
        (fun u' C' _ hrd => by
          by_cases huu : u' = u
          · subst u'; simp [SymState.getAnon?_setAnon_self]
          · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)]
            cases h0 : Ω.getAnon? u' with
            | none => simp [SymHole.read?, h0] at hrd
            | some _ => rfl)
      have hclose := srj_no_slots_update_withExtPin sc γt γf fr Ω (Ω.setAnon u (C.plug (.bot ty))) env_exec wit
        wit.anonTy? wit.anonApp? wit.F_loc wit.F_anon wit.llbcLoc llbcAnon' hwf' rfl habs hsym_sub hsymb_sub
        hshr_leaf_sub hshr_ty_sub hres_ty_sub hhost_shr_iff (fun ℓ ⟨h', ty', hr⟩ => let ⟨h₀, hr₀⟩ := hmut_1 ℓ ty' ⟨h', hr⟩; ⟨h₀, ty', hr₀⟩) hshr_iff hsb_has_sub hsb_Ω_sub hsym_mem_sub
        hlmut_sub hall_loans_sub hext_mut_sub hlmut_loc hlmut_an hpin_sub hsb_le hsum_eq hres_eq hbdp_upd
        (fun σ τ =>
          have hnot_sb : ∀ (C₀ : SymValCtx) (w : SymVal), C₀.insideLoanShr = false → (C₀ = .hole → w = .bot ty) → C₀.plug w ≠ .symB σ τ :=
            fun C₀ w _ h0 => by cases C₀ <;> simp_all [SymValCtx.plug]
          ⟨fun h₀ hr₀ => by
            cases h₀ with
            | localHole y C' => exact ⟨.localHole y C', hr₀⟩
            | anonHole u' C' =>
              by_cases huu : u' = u
              · subst u'; simp only [SymHole.read?, hu, ← hfold] at hr₀
                rcases (srj_plug_extract?_disjoint (v_hole := v_mid) hnot_sb C C' hns_C).2 hr₀ with ⟨C'₁, hd, _⟩ | ⟨C_in, hin⟩
                · exact ⟨.anonHole u C'₁, by simpa [SymHole.read?, SymState.getAnon?_setAnon_self] using hd⟩
                · exact False.elim (srj_extract?_symB_false_of_hasNoSymB hnoSymB hin)
              · exact ⟨.anonHole u' C', by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr₀⟩,
           fun h' hr' => by
            cases h' with
            | localHole y C' => exact ⟨.localHole y C', hr', fun _ h => h⟩
            | anonHole u' C' =>
              by_cases huu : u' = u
              · subst u'; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr'
                obtain ⟨C'₀, hd, hsame⟩ := (srj_plug_extract?_disjoint (v_hole := v_mid) hnot_sb C C' hns_C).1 hr'
                refine ⟨.anonHole u C'₀, by dsimp only [SymHole.read?]; rw [hu, ← hfold]; exact hd, fun v_ll hll₀ => ?_⟩
                simpa only [holeLLBCVal?, hllu, (srj_symValCtxLLBC?_disjoint_repl_anon sc.env wit.L wit.S C' hsh hns_C).1 (.symB σ τ) rfl hr', ← hsame] using hll₀
              · exact ⟨.anonHole u' C', by simpa [SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr',
                fun v_ll hll₀ => by simpa [holeLLBCVal?, hll_ne u' huu] using hll₀⟩⟩)
        extPin (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)
      iintro ⟨Hloc', Han', Hpoly', HanMut'⟩ Hno Hψ
      ihave Hno' := hclose $$ Hno
      icases Hno' $$ [Hloc' Han' Hpoly' HanMut'] with ⟨%wit', Hbody'⟩
      · iframe Hloc' Han' Hpoly' HanMut'
      · iapply LUpd_intro; iexists env_exec; isplitr [Hψ]; · { iapply (CharonStateInterp_intro wit'); iexact Hbody' }; iexact Hψ
    icases (srj_body_split_slots sc γt γf fr Ω env_exec wit extPin) $$ Hbody with ⟨Hloc, Han, Hpoly, HanMut, Hno⟩
    have hloc_an : OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω =
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc (Ω.setAnon u (C.plug (.bot ty))) := by
      unfold OwnLocalSlots; rfl
    irevert Hloc; rw [hloc_an]; iintro Hloc
    cases ht_app : wit.anonApp? u with
    | none =>
      icases (OwnAnonSlots_focus_val sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu) $$ Han with ⟨%τ_u, %hτ_u, Hval, Han_wand⟩
      irevert Hval; rw [← hfold]; iintro Hval
      icases (srj_anonCtxShape_of_noBorShr sc.env wit.L wit.Γ wit.Γ_symB wit.S γt C τ_u (wit.F_anon u) v_mid (wit.llbcAnon u) hnotInBor hns_C) $$ Hval with ⟨⟨%τ_sub, %v_sub, %repl, %hsh⟩, Hval'⟩
      icases (srj_anonCtxShape_focus_ctx_same hsh wit.Γ wit.Γ_symB γt (wit.F_anon u) v_mid) $$ Hval' with ⟨_, Hval_wand⟩
      ihave Hbot := (OwnValLoanFrac_bot_zero_res sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C) ty τ_sub) $$ []; · itrivial
      ihave Hvw := Hval_wand $$ %(.bot ty) %.bot Hbot
      ihave Han' := Han_wand $$ %(C.plug (.bot ty)) %(repl .bot) %(wit.F_anon u) Hvw
      irevert Han'; rw [hF_an_eq]; iintro Han'
      let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl .bot else wit.llbcAnon w
      icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu) $$ Hpoly with ⟨_, Hpoly_wand⟩
      ihave Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' (Ω.setAnon u (C.plug (.bot ty))) $$ [Hpoly_wand]
      · iapply Hpoly_wand; rw [OwnAnonPolySlot_eq_emp_of_anonApp_none sc.env γt llbcAnon' hτ_u ht_app _]; itrivial
      ihave HanMut' := (srj_anonMutPayloads_update_slot sc wit.L γt wit.slotRes wit.U wit.anonTy? wit.placePin wit.anonApp? env_exec
        (llbcAnon := wit.llbcAnon) (llbcAnon' := llbcAnon') hu rfl
        (fun w hne => by simp [llbcAnon', hne]) hstat hfind_tr (by
          unfold AnonMutSlot; rw [hτ_u, ht_app, ← hfold]; simp only [llbcAnon', ↓reduceIte]
          refine (srj_anonValMutPayloads_split_anonCtx sc.env sc.ctx sc.bridge sc.henv_krate wit.L γt wit.slotRes wit.U
            sc.opaqueAdts sc.sglobSig Ω env_exec wit.placePin ty v_mid hsh hnotInBor hns_C).trans ?_
          iintro ⟨HbotM, _⟩
          iapply (AnonValMutPayloads_congr_eval sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig τ_u (repl .bot)
            (fun _ _ => rfl) (fun _ _ _ => .rfl) (fun _ _ _ h => srj_evalSymVal_mono_findLoanShr? hstat hfind_tr h)
            (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl))
          iexact HbotM)) $$ HanMut
      iapply (hslot_close llbcAnon' (fun w hne => by simp [llbcAnon', hne]) ⟨τ_u, τ_sub, v_sub, repl, hsh, by simp [llbcAnon']⟩) $$ [Hloc Han' Hpoly' HanMut'] [Hno] [Hψ]
      · iframe Hloc Han' Hpoly' HanMut'
      · iexact Hno
      · iexact Hψ
    | some t_u =>
      by_cases hC : C = .hole
      · subst hC
        icases (OwnAnonSlots_focus_val sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu) $$ Han with ⟨%τ_u, %hτ_u, _, Han_wand⟩
        ihave Hbot := (OwnValLoanFrac_bot_zero_res sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u) ty τ_u) $$ []; · itrivial
        ihave Han' := Han_wand $$ %(.bot ty) %.bot %(wit.F_anon u) Hbot
        irevert Han'; rw [hF_an_eq]; iintro Han'
        let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then .bot else wit.llbcAnon w
        icases (OwnAnonPolyVals_update sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu) $$ Hpoly with ⟨Hpu, Hpoly_wand⟩
        irevert Hpu; rw [OwnAnonPolySlot_eq sc.env γt wit.llbcAnon hτ_u ht_app v_old]; iintro ⟨%hcomp_u, _⟩
        ihave Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' (Ω.setAnon u (.bot ty)) $$ [Hpoly_wand]
        · iapply Hpoly_wand; rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' hτ_u ht_app (.bot ty)]
          isplitr; · ipureintro; exact hcomp_u
          · simp [llbcAnon', ownValNoAddrAppOpt]; itrivial
        ihave HanMut' := (srj_anonMutPayloads_update_slot sc wit.L γt wit.slotRes wit.U wit.anonTy? wit.placePin wit.anonApp? env_exec
          (llbcAnon := wit.llbcAnon) (llbcAnon' := llbcAnon') hu rfl
          (fun w hne => by simp [llbcAnon', hne]) hstat hfind_tr (by
            unfold AnonMutSlot; rw [hτ_u, ht_app])) $$ HanMut
        dsimp only [SymValCtx.plug] at hslot_close; irevert Hloc; dsimp only [SymValCtx.plug]; iintro Hloc
        iapply (hslot_close llbcAnon' (fun w hne => by simp [llbcAnon', hne]) ⟨τ_u, τ_u, wit.llbcAnon u, id, .ofShape (.hole τ_u (wit.llbcAnon u)), by simp [llbcAnon']⟩) $$ [Hloc Han' Hpoly' HanMut'] [Hno] [Hψ]
        · iframe Hloc Han' Hpoly' HanMut'
        · iexact Hno
        · iexact Hψ
      · icases (OwnAnonSlots_extract sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu).1 $$ Han with ⟨Hu_fr, Han_er⟩
        icases (OwnAnonPolyVals_extract sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu).1 $$ Hpoly with ⟨Hu_pl, Hpoly_er⟩
        cases hτ_u : wit.anonTy? u with
        | none =>
          irevert Hu_fr; unfold OwnAnonSlot; rw [hτ_u]; iintro %hf; exact False.elim hf
        | some τ_u =>
          have hmd := han_deinit u C t_u rfl hC ⟨wit, ht_app⟩ τ_u
          irevert Hu_fr; unfold OwnAnonSlot; rw [hτ_u]; iintro Hu_fr
          irevert Hu_pl; unfold OwnAnonPolySlot; rw [hτ_u, ht_app]; iintro ⟨%hcomp_u, Hna⟩
          by_cases hbot_u : wit.llbcAnon u = .bot
          · iexfalso
            irevert Hu_fr; rw [hbot_u, ← hfold]; iintro Hu_fr
            icases (srj_anonCtxShape_of_noBorShr sc.env wit.L wit.Γ wit.Γ_symB wit.S γt C τ_u (wit.F_anon u) v_mid
              .bot hnotInBor hns_C) $$ Hu_fr with ⟨⟨%_, %_, %_, %hsh⟩, _⟩
            ipureintro; exact srj_anonCtxShape_ne_bot_of_ne_hole hC hns_C hsh
          · irevert Hna; rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u hbot_u]; iintro Hna
            irevert Hu_fr; rw [← hfold]; iintro Hu_fr
            icases (srj_extract_symCtxTraversesSized sc.env wit.L wit.Γ wit.Γ_symB wit.S γt hns_C hmd.hsz) $$ Hu_fr with ⟨%hsz_u, Hu_fr⟩
            icases (srj_ownValNoAddr_addrHop_focus_acc_wf sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
              hmd.haddr hns_C hsz_u hcomp_u hmd.hRootWf rfl) $$
              [Hna Hu_fr] with ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨_, ⟨htr', hnc'⟩, ⟨rty', sz', al', hres₀', hlay'⟩, hsh⟩, Htp, Hfr_sub, Hwand⟩
            · iframe Hna Hu_fr
            icases (srj_hasNoLoans_of_ownValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C) v_mid τ_sub v_sub
              (by simp [SymVal.hasNoLoans, ((SymVal.hasNoLoansOrBorrows_iff v_mid).mp hnoLB).1])
              (srj_hasIgnored_false_of_valWF (PartialStateWF_read?_hole hwf.partialWF (h := .anonHole u C) (by simp [SymHole.read?, hu, hv_mid])))) $$ Hfr_sub with %hno_sub
            ihave Htp_bot := (srj_ownPlace_deinit_to_bot hmd.hFuel sc.env.hκ.toInstCtx hmd.hDeinit htr' hnc' hres₀' hlay' γt p' hno_sub) $$ Htp
            ihave Hfrac_bot := (OwnValLoanFrac_bot_zero_res sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u).atCtx C) ty τ_sub) $$ []; · itrivial
            ihave Hout := Hwand $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %((wit.F_anon u).atCtx C) %(.bot ty) %.bot
              %⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩ Htp_bot Hfrac_bot
            icases Hout with ⟨Hna', Hfr'⟩
            let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then repl .bot else wit.llbcAnon w
            have hperm_u' := srj_extTreeMap_insert_some_perm Ω.anons (C.plug (.bot ty)) hu
            ihave Han' : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon' (Ω.setAnon u (C.plug (.bot ty))) $$ [Hfr' Han_er]
            · unfold OwnAnonSlots; dsimp only [SymState.setAnon]
              iapply (BigSepL.bigSepL_perm hperm_u').2; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
              isplitl [Hfr']
              · rw [OwnAnonSlot_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.F_anon llbcAnon' hτ_u (C.plug (.bot ty))]
                simp only [llbcAnon', ↓reduceIte]
                iapply (OwnValLoanFrac_fracMap_ext sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (C.plug (.bot ty)) τ_u (repl .bot) (BorShrFracMap.plugCtx_atCtx_self C (wit.F_anon u))).1; iexact Hfr'
              · iapply (BigSepL.bigSepL_mono (Φ := fun _ p => OwnAnonSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon p.1 p.2) fun {_} {p} hm => by
                  rcases p with ⟨w, vw⟩; dsimp only
                  have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
                  rw [Std.ExtTreeMap.getElem?_erase] at hm'
                  have hne : w ≠ u := fun h => by subst h; simp at hm'
                  rw [OwnAnonSlot_congr_llbc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon vw (llbcAnon₂ := llbcAnon') (by simp [llbcAnon', hne])])
                irevert Han_er; dsimp only [SymState.eraseAnon]; iintro Han_er; iexact Han_er
            ihave Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? llbcAnon' (Ω.setAnon u (C.plug (.bot ty))) $$ [Hna' Hpoly_er]
            · unfold OwnAnonPolyVals; dsimp only [SymState.setAnon]
              iapply (BigSepL.bigSepL_perm hperm_u').2; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
              isplitl [Hna']
              · rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' hτ_u ht_app (C.plug (.bot ty))]
                isplitr; · ipureintro; exact hcomp_u
                simp only [llbcAnon', ↓reduceIte]
                by_cases hbot_r : repl .bot = .bot
                · rw [hbot_r]; dsimp only [ownValNoAddrAppOpt]; itrivial
                · rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt _ hbot_r]; iexact Hna'
              · iapply (BigSepL.bigSepL_mono (Φ := fun _ p => OwnAnonPolySlot sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon p.1 p.2) fun {_} {p} hm => by
                  rcases p with ⟨w, vw⟩; dsimp only
                  have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
                  rw [Std.ExtTreeMap.getElem?_erase] at hm'
                  have hne : w ≠ u := fun h => by subst h; simp at hm'
                  rw [OwnAnonPolySlot_congr_llbc sc.env γt wit.anonTy? wit.anonApp? vw (llbcAnon₂ := llbcAnon') (by simp [llbcAnon', hne])])
                irevert Hpoly_er; dsimp only [SymState.eraseAnon]; iintro Hpoly_er; iexact Hpoly_er
            ihave HanMut' := (srj_anonMutPayloads_update_slot sc wit.L γt wit.slotRes wit.U wit.anonTy? wit.placePin wit.anonApp? env_exec
              (llbcAnon := wit.llbcAnon) (llbcAnon' := llbcAnon') hu rfl
              (fun w hne => by simp [llbcAnon', hne]) hstat hfind_tr (by
                unfold AnonMutSlot; rw [hτ_u, ht_app])) $$ HanMut
            iapply (hslot_close llbcAnon' (fun w hne => by simp [llbcAnon', hne]) ⟨τ_u, τ_sub, v_sub, repl, .ofShape hsh, by simp [llbcAnon']⟩) $$ [Hloc Han' Hpoly' HanMut'] [Hno] [Hψ]
            · iframe Hloc Han' Hpoly' HanMut'
            · iexact Hno
            · iexact Hψ
  | localHole x C =>
    have hwr0 := hwrite; simp only [SymHole.write?] at hwr0; cases hx : Ω.getLocal? x <;> simp [hx] at hwr0; rename_i sl; cases sl <;> simp at hwr0; rename_i v_old
    rcases hwr0 with ⟨hex, rfl⟩; obtain ⟨v_mid, hv_mid⟩ := Option.isSome_iff_exists.mp hex
    have hfold : C.plug v_mid = v_old := (SymValCtx.extract?_eq_some_iff.mp hv_mid).symm
    simp only [SymHole.read?, hx, hv_mid, Option.some.injEq] at hread; subst hread; have hns_C : C.insideLoanShr = false := hnotInShr
    icases (srj_body_split_slots sc γt γf fr Ω env_exec wit extPin) $$ Hbody with ⟨Hloc, Han, Hpoly, HanMut, Hno⟩
    ihave Hdein : LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ (v_sub : LLBCVal) (llbcLoc' : LocalId → LLBCVal),
          ⌜(∀ y, y ≠ x → llbcLoc' y = wit.llbcLoc y) ∧
            (C ≠ .hole → ∃ τ_x τ_sub repl,
              OwnValCtxShape sc.env wit.L wit.S C τ_x (wit.llbcLoc x) τ_sub v_sub repl ∧ llbcLoc' x = repl .bot)⌝ ∗
          OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount
            wit.F_loc sc.dropRoot? llbcLoc' (Ω.setLocal x (.live (C.plug (.bot ty))))) $$ [Hloc]
    · by_cases hndg_pre : x ≠ 1 ∨ sc.dropRoot? = none
      · ihave H0 := (srj_localHole_deinit_lupd sc γt γf fr Ω env_exec wit ty hx hfold hns_C
          (by simp [SymVal.hasNoLoans, ((SymVal.hasNoLoansOrBorrows_iff v_mid).mp hnoLB).1])
          (srj_hasIgnored_false_of_valWF (PartialStateWF_read?_hole hwf.partialWF (h := .localHole x C) (by simp [SymHole.read?, hx, hv_mid])))
          hndg_pre (hdeinit x C rfl hndg_pre)) $$ Hloc
        iapply (LUpd_mono' sc.env.hκ.toInstCtx γt γf ?_) $$ H0
        iintro ⟨%τ_x, %τ_sub, %v_sub, %repl, %⟨_, hsh⟩, Hloc', _⟩
        iexists v_sub, (fun y => if y = x then repl .bot else wit.llbcLoc y)
        isplitr; · { ipureintro; exact ⟨fun y hne => by simp [hne], fun _ => ⟨τ_x, τ_sub, repl, hsh, by simp⟩⟩ }; iexact Hloc'
      · have hx1 : x = 1 := Decidable.byContradiction fun hne => hndg_pre (Or.inl hne)
        subst hx1
        cases hdg : sc.dropRoot? with
        | none => exact False.elim (hndg_pre (Or.inr hdg))
        | some cfg =>
          by_cases hC_bot : C = .hole ∧ v_old.isBot = true
          · rcases hC_bot with ⟨rfl, hbot_old⟩
            have ⟨t₀, ht₀⟩ : ∃ t₀, v_old = .bot t₀ := by cases v_old <;> simp [SymVal.isBot] at hbot_old <;> exact ⟨_, rfl⟩
            subst ht₀
            icases (OwnLocalSlots_focus sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc (some cfg) wit.llbcLoc Ω hx).1 $$ Hloc with ⟨H1, Her⟩
            irevert H1; rw [OwnLocalSlot_dropRoot_eq]
            have hdg_eq : DropGlueRootSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr (wit.F_loc 1) cfg (.live (.bot t₀)) =
                DropGlueRootSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr (wit.F_loc 1) cfg (.live (.bot ty)) := rfl
            rw [hdg_eq, ← OwnLocalSlot_dropRoot_eq]; iintro H1
            ihave Hloc' := (OwnLocalSlots_update_of_erased sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc (some cfg) wit.llbcLoc Ω (.live (.bot ty)) hx).1 $$ [H1 Her]
            · iframe H1 Her
            iapply LUpd_intro; iexists .bot, wit.llbcLoc
            isplitr; · { ipureintro; exact ⟨fun _ _ => rfl, fun hC => absurd rfl hC⟩ }
            · dsimp only [SymValCtx.plug]; iexact Hloc'
          · have hnotBot_or : C ≠ .hole ∨ v_mid.isBot = false := by
              by_cases hC : C = .hole
              · subst hC; simp only [SymValCtx.plug_hole] at hfold; subst hfold
                exact Or.inr (Bool.eq_false_iff.mpr fun hb => hC_bot ⟨rfl, hb⟩)
              · exact Or.inl hC
            irevert Hloc; rw [← hdg]; iintro Hloc
            icases (srj_ndg_of_localHole_noLB sc γt γf fr Ω env_exec wit (by simp [SymHole.read?, hx, hv_mid]) hnotInBor hnotBot_or hnoLB) $$ Hloc with ⟨%hndg, _⟩
            exact False.elim (hndg_pre hndg)
    iapply (LUpd_bind sc.env.hκ.toInstCtx γt γf) $$ Hdein
    iintro ⟨%v_sub, %llbcLoc', %⟨hll_ne, hll_x⟩, Hloc'⟩
    have hperm_x := srj_extTreeMap_insert_some_perm Ω.locals (.live (C.plug (.bot ty))) hx; have hperm_0 := (srj_extTreeMap_erase_cons_perm Ω.locals hx).symm
    have hsum_eq : ∀ o L₀ ℓ_p, stateShrFracSumPhys o sc.env.krate (Ω.setLocal x (.live (C.plug (.bot ty)))) wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms =
        stateShrFracSumPhys o sc.env.krate Ω wit.Γ_symB L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p wit.complSyms := fun o L₀ ℓ_p => by
      unfold stateShrFracSumPhys; dsimp only [SymState.setLocal]; congr 1; congr 1; congr 1; rw [os_rat_perm_sum_eq (hperm_x.map _), os_rat_perm_sum_eq (hperm_0.symm.map _)]; simp only [List.map_cons, List.sum_cons, ← hfold]
      rw [srj_plug_valShrFracSum_split o L₀ ℓ_p v_mid ty C (wit.F_loc x) hns_C, srj_plug_valSymBShrFracSum_split o wit.Γ_symB L₀ ℓ_p v_mid ty C hns_C, srj_valShrFracSum_zero_of_noLB o L₀ _ ℓ_p v_mid hnoLB, srj_valSymBShrFracSum_zero_of_noSymB o wit.Γ_symB L₀ ℓ_p v_mid hnoSymB, Rat.add_zero, Rat.add_zero]
    have hres_eq : ∀ o L₀ ℓ_p, stateResOnlyFracSum o (Ω.setLocal x (.live (C.plug (.bot ty)))) L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p =
        stateResOnlyFracSum o Ω L₀ wit.F_loc wit.F_anon wit.F_abs ℓ_p := fun o L₀ ℓ_p => by
      unfold stateResOnlyFracSum; dsimp only [SymState.setLocal]; congr 1; congr 1; rw [os_rat_perm_sum_eq (hperm_x.map _), os_rat_perm_sum_eq (hperm_0.symm.map _)]; simp only [List.map_cons, List.sum_cons, ← hfold]
      rw [srj_plug_valResFracSum_split o L₀ ℓ_p v_mid ty C (wit.F_loc x) hns_C, srj_valResFracSum_zero_of_noLB o L₀ _ ℓ_p v_mid hnoLB, Rat.add_zero]
    have hsb_le : SrjSymBLeProp Ω (Ω.setLocal x (.live (C.plug (.bot ty)))) wit.Γ_symB := fun o L₀ ℓ_p => ⟨fun y w hy => by
      by_cases hyx : y = x
      · subst y; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
        exact Or.inr (Or.inl ⟨x, v_old, hx, by rw [← hfold, srj_plug_valSymBShrFracSum_split o wit.Γ_symB L₀ ℓ_p v_mid ty C hns_C, srj_valSymBShrFracSum_zero_of_noSymB o wit.Γ_symB L₀ ℓ_p v_mid hnoSymB, Rat.add_zero]; exact Rat.le_refl⟩)
      · exact Or.inr (Or.inl ⟨y, w, by simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hy, Rat.le_refl⟩),
      fun u w hu => Or.inr (Or.inr ⟨u, w, hu, Rat.le_refl⟩)⟩
    have han_eq : (Ω.setLocal x (.live (C.plug (.bot ty)))).anons = Ω.anons := rfl
    have han_sl : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω =
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.setLocal x (.live (C.plug (.bot ty)))) := by
      unfold OwnAnonSlots; rfl
    irevert Han; rw [han_sl]; iintro Han
    ihave Hpoly' : OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon (Ω.setLocal x (.live (C.plug (.bot ty)))) $$ [Hpoly]
    · unfold OwnAnonPolyVals; rw [han_eq]; iexact Hpoly
    ihave HanMut' : AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
        wit.anonTy? wit.placePin (Ω.setLocal x (.live (C.plug (.bot ty)))) env_exec wit.anonApp? wit.llbcAnon $$ [HanMut]
    · iapply (AnonMutPayloads_congr_eval sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig wit.anonTy?
        (fun _ _ => rfl) (fun _ _ _ => .rfl) (fun _ _ _ h => srj_evalSymVal_mono_findLoanShr? hstat hfind_tr h)
        (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl) han_eq wit.anonApp? wit.llbcAnon)
      iexact HanMut
    have hclose := srj_no_slots_update_withExtPin sc γt γf fr Ω (Ω.setLocal x (.live (C.plug (.bot ty)))) env_exec wit
      wit.anonTy? wit.anonApp? wit.F_loc wit.F_anon llbcLoc' wit.llbcAnon
      hwf' hstat habs hsym_sub hsymb_sub hshr_leaf_sub hshr_ty_sub hres_ty_sub hhost_shr_iff
      (fun ℓ ⟨h', ty', hr⟩ => let ⟨h₀, hr₀⟩ := hmut_1 ℓ ty' ⟨h', hr⟩; ⟨h₀, ty', hr₀⟩) hshr_iff
      hsb_has_sub hsb_Ω_sub hsym_mem_sub hlmut_sub hall_loans_sub hext_mut_sub
      (fun ℓ τ₂ y w hc hy => by
        simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc
        by_cases hyx : y = x
        · subst y; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          exact srj_plug_valLoanMutCompat_pres C hns_C (hfold ▸ hc.1.1 (x, .live v_old) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v_old)).mp hx))
        · exact hc.1.1 (y, .live w) ((Ω.getLocal?_eq_some_iff_mem_toList y (.live w)).mp (by simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hy)))
      (fun ℓ τ₂ u w hc hu => by simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc; exact hc.1.2 (u, w) ((Ω.getAnon?_eq_some_iff_mem_toList u w).mp hu))
      hpin_sub hsb_le hsum_eq hres_eq
      (srj_boxDerefPtrCoherence_localHole_bot_or_move sc.env wit.L wit.S sc.localPty? hx hfold hns_C hbdp.alive' hll_ne hll_x (Or.inl ⟨rfl, rfl⟩))
      (fun σ τ =>
        have hnot_sb : ∀ (C₀ : SymValCtx) (w : SymVal), C₀.insideLoanShr = false → (C₀ = .hole → w = .bot ty) → C₀.plug w ≠ .symB σ τ :=
          fun C₀ w _ h0 => by cases C₀ <;> simp_all [SymValCtx.plug]
        ⟨fun h₀ hr₀ => by
          cases h₀ with
          | anonHole w C' => exact ⟨.anonHole w C', hr₀⟩
          | localHole y C' =>
            by_cases hyx : y = x
            · subst y; simp only [SymHole.read?, hx, ← hfold] at hr₀
              rcases (srj_plug_extract?_disjoint (v_hole := v_mid) hnot_sb C C' hns_C).2 hr₀ with ⟨C'₁, hd, _⟩ | ⟨C_in, hin⟩
              · exact ⟨.localHole x C'₁, by simpa [SymHole.read?, SymState.getLocal?_setLocal_self] using hd⟩
              · exact False.elim (srj_extract?_symB_false_of_hasNoSymB hnoSymB hin)
            · exact ⟨.localHole y C', by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr₀⟩,
         fun h' hr' => by
          cases h' with
          | anonHole w C' => exact ⟨.anonHole w C', hr', fun _ h => h⟩
          | localHole y C' =>
            by_cases hyx : y = x
            · subst y; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr'
              have hC_ne : C ≠ .hole := fun hC => by subst hC; cases C' <;> simp [SymValCtx.plug, SymValCtx.extract?] at hr'
              obtain ⟨τ_x, τ_sub, repl, hsh, hll_eq⟩ := hll_x hC_ne
              obtain ⟨C'₀, hd, hsame⟩ := (srj_plug_extract?_disjoint (v_hole := v_mid) hnot_sb C C' hns_C).1 hr'
              refine ⟨.localHole x C'₀, by dsimp only [SymHole.read?]; rw [hx, ← hfold]; exact hd, fun v_ll hll₀ => ?_⟩
              simpa only [holeLLBCVal?, hll_eq, (srj_symValCtxLLBC?_disjoint_repl sc.env wit.L wit.S C' hsh hns_C).1 (.symB σ τ) rfl hr', ← hsame] using hll₀
            · exact ⟨.localHole y C', by simpa [SymHole.read?, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr',
              fun v_ll hll₀ => by simpa [holeLLBCVal?, hll_ne y hyx] using hll₀⟩⟩)
      extPin (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)
    ihave Hno' := hclose $$ Hno
    icases Hno' $$ [Hloc' Han Hpoly' HanMut'] with ⟨%wit', Hbody''⟩
    · iframe Hloc' Han Hpoly' HanMut'
    · iapply LUpd_intro; iexists env_exec; isplitr [Hψ]; · { iapply (CharonStateInterp_intro wit'); iexact Hbody'' }; iexact Hψ

theorem CharonStateInterp_weakenToBot
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) {h : SymHole} {v : SymVal} {ty : SymTy}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hread : h.read? Ω = some v) (hnotInBor : h.insideBorrowMut = false) (hnotInShr : h.insideLoanShr = false)
    (hnoLB : v.hasNoLoansOrBorrows = true) (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true) (hwrite : h.write? Ω (.bot ty) = some Ω')
    (hdeinit : ∀ x C, h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) → ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → LocalHoleDeinitOk sc C τ_x pty)
    (hbdp : WriteBotBoxDerefOk sc.env fr sc.localPty? Ω Ω' h)
    (han_deinit : ∀ u C t_u, h = .anonHole u C → C ≠ .hole →
      (∃ wit : CharonStateWit sc γt Ω env_exec, wit.anonApp? u = some t_u) →
      ∀ τ_u, AnonModeBWeakenDeinitOk sc C τ_u t_u) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) iprop(∃ env', CharonStateInterp sc γt γf fr Ω' env' ∗ Ψ env') :=
  CharonStateInterp_weakenToBot_withExtPin sc γt γf fr Ω Ω' env_exec hread hnotInBor hnotInShr hnoLB hty hwrite
    hdeinit hbdp han_deinit (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial)

private theorem srj_moveToAnon_anonHole_none_slots
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {u u₀ : LLBC.Unnamed} {C : SymValCtx} {v_old v_mid : SymVal} (ty : SymTy)
    (hfresh : Ω.AnonFresh u) (hu₀ : Ω.getAnon? u₀ = some v_old)
    (hfold : C.plug v_mid = v_old)
    (hnotInBor : (SymHole.anonHole u₀ C).insideBorrowMut = false) (hns_C : C.insideLoanShr = false)
    (hne_u : u ≠ u₀) (ht_app : wit.anonApp? u₀ = none)
    (hget_u_old : (Ω.setAnon u₀ (C.plug (.bot ty))).getAnon? u = none)
    (hfind_tr : ∀ ℓ t_loan snap, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? ((Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid) ℓ = some t_loan' ∧
        t_loan'.isHoleTarget = true ∧
        t_loan'.read? ((Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid) = some (.loanShr ℓ snap)) :
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
      wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ⊢@{IProp GF}
      ∃ (τ_u0 τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜SrjAnonCtxShape sc.env wit.L wit.S C τ_u0 (wit.llbcAnon u₀) τ_sub v_sub repl⌝ ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          (fun w => if w = u then some τ_sub else wit.anonTy? w)
          (fun w => if w = u then (wit.F_anon u₀).atCtx C else wit.F_anon w)
          (fun w => if w = u then v_sub else if w = u₀ then repl .bot else wit.llbcAnon w)
          ((Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid) ∗
        OwnAnonPolyVals sc.env γt
          (fun w => if w = u then some τ_sub else wit.anonTy? w)
          (fun w => if w = u then none else wit.anonApp? w)
          (fun w => if w = u then v_sub else if w = u₀ then repl .bot else wit.llbcAnon w)
          ((Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid) ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
          (fun w => if w = u then some τ_sub else wit.anonTy? w) wit.placePin
          ((Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid) env_exec
          (fun w => if w = u then none else wit.anonApp? w)
          (fun w => if w = u then v_sub else if w = u₀ then repl .bot else wit.llbcAnon w) := by
  let Ω' := (Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid
  let F_u := (wit.F_anon u₀).atCtx C
  have hF_an1 : (fun w => if w = u₀ then wit.F_anon u₀ else wit.F_anon w) = wit.F_anon :=
    funext fun w => by by_cases h : w = u₀ <;> simp [h]
  have hperm_ins_u := srj_extTreeMap_insert_none_perm ((Ω.setAnon u₀ (C.plug (.bot ty))).anons) v_mid hget_u_old
  dsimp only [SymState.setAnon] at hperm_ins_u
  have hperm_u0 := srj_extTreeMap_insert_some_perm Ω.anons (C.plug (.bot ty)) hu₀
  have hperm_0 := (srj_extTreeMap_erase_cons_perm Ω.anons hu₀).symm
  iintro ⟨Han, Hpoly, HanMut⟩
  icases (OwnAnonSlots_focus_val sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu₀) $$ Han with ⟨%τ_u0, %hτ_u0, Hval, Han_wand⟩
  irevert Hval; rw [← hfold]; iintro Hval
  icases (srj_anonCtxShape_of_noBorShr sc.env wit.L wit.Γ wit.Γ_symB wit.S γt C τ_u0 (wit.F_anon u₀) v_mid (wit.llbcAnon u₀) hnotInBor hns_C) $$ Hval with ⟨⟨%τ_sub, %v_sub, %repl, %hsh⟩, Hval'⟩
  icases (srj_anonCtxShape_focus_ctx_same hsh wit.Γ wit.Γ_symB γt (wit.F_anon u₀) v_mid) $$ Hval' with ⟨Hfrac_mid, Hval_wand⟩
  ihave Hbot := (OwnValLoanFrac_bot_zero_res sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u₀).atCtx C) ty τ_sub) $$ []; · itrivial
  ihave Hvw := Hval_wand $$ %(.bot ty) %.bot Hbot
  ihave Han₁ := Han_wand $$ %(C.plug (.bot ty)) %(repl .bot) %(wit.F_anon u₀) Hvw
  let llbcAnon₁ : LLBC.Unnamed → LLBCVal := fun w => if w = u₀ then repl .bot else wit.llbcAnon w
  irevert Han₁; rw [hF_an1]; iintro Han₁
  ihave Han' := (OwnAnonSlots_alloc_ext sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon₁
    (Ω.setAnon u₀ (C.plug (.bot ty))) v_mid τ_sub F_u v_sub hget_u_old) $$ Hfrac_mid Han₁
  let anonTy?' : LLBC.Unnamed → Option SymTy := fun w => if w = u then some τ_sub else wit.anonTy? w
  let anonApp?' : LLBC.Unnamed → Option TyApp := fun w => if w = u then none else wit.anonApp? w
  let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then v_sub else llbcAnon₁ w
  ihave Hpoly' : OwnAnonPolyVals sc.env γt anonTy?' anonApp?' llbcAnon' Ω' $$ [Hpoly]
  · icases (OwnAnonPolyVals_extract sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu₀).1 $$ Hpoly with ⟨_, Hpoly_er⟩
    unfold OwnAnonPolyVals; dsimp only [Ω', SymState.setAnon]
    iapply (BigSepL.bigSepL_perm hperm_ins_u).2; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    isplitr
    · rw [OwnAnonPolySlot_eq_emp_of_anonApp_none sc.env γt llbcAnon' (show anonTy?' u = some τ_sub by simp [anonTy?']) (show anonApp?' u = none by simp [anonApp?']) v_mid]; itrivial
    · iapply (BigSepL.bigSepL_perm hperm_u0).2; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
      isplitr
      · rw [OwnAnonPolySlot_eq_emp_of_anonApp_none sc.env γt llbcAnon' (show anonTy?' u₀ = some τ_u0 by simp [anonTy?', hne_u.symm, hτ_u0]) (show anonApp?' u₀ = none by simp [anonApp?', hne_u.symm, ht_app]) (C.plug (.bot ty))]; itrivial
      · iapply (BigSepL.bigSepL_mono (Φ := fun _ p => OwnAnonPolySlot sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon p.1 p.2) fun {_} {p} hm => by
          rcases p with ⟨w, vw⟩; dsimp only
          have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
          rw [Std.ExtTreeMap.getElem?_erase] at hm'
          have hne0 : w ≠ u₀ := fun h => by subst h; simp at hm'
          have hw_get : Ω.getAnon? w = some vw := by change Ω.anons[w]? = some vw; simpa [Std.LawfulEqCmp.compare_eq_iff_eq, hne0.symm] using hm'
          have hneu : w ≠ u := fun h => by subst h; rw [hfresh] at hw_get; cases hw_get
          rw [OwnAnonPolySlot_congr_ctx sc.env γt w vw (show anonTy?' w = wit.anonTy? w by simp [anonTy?', hneu]) (show anonApp?' w = wit.anonApp? w by simp [anonApp?', hneu]) (show llbcAnon' w = wit.llbcAnon w by simp [llbcAnon', llbcAnon₁, hneu, hne0])])
        irevert Hpoly_er; dsimp only [SymState.eraseAnon]; iintro Hpoly_er; iexact Hpoly_er
  have hmut_ent :
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ⊢@{IProp GF}
      AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig anonTy?' wit.placePin Ω' env_exec anonApp?' llbcAnon' := by
    let Φ_old : LLBC.Unnamed × SymVal → IProp GF := fun p =>
      AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig wit.anonTy? wit.placePin Ω env_exec wit.anonApp? p.1 p.2 (wit.llbcAnon p.1)
    let Φ_new : LLBC.Unnamed × SymVal → IProp GF := fun p =>
      AnonMutSlot sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig anonTy?' wit.placePin Ω' env_exec anonApp?' p.1 p.2 (llbcAnon' p.1)
    change ([∗list] p ∈ Ω.anons.toList, Φ_old p) ⊢
      ([∗list] p ∈ ((Ω.anons.insert u₀ (C.plug (.bot ty))).insert u v_mid).toList, Φ_new p)
    iintro Hbag
    icases (BigSepL.bigSepL_perm (Φ := Φ_old) hperm_0.symm).1 $$ Hbag with HanMut_c
    icases (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ p => Φ_old p)).1 $$ HanMut_c with ⟨Hu0, Hrest⟩
    ihave Hu0' : AnonValMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
        sc.opaqueAdts sc.sglobSig Ω env_exec wit.placePin (C.plug v_mid) τ_u0 (wit.llbcAnon u₀) $$ [Hu0]
    · dsimp only [Φ_old]; unfold AnonMutSlot; rw [hτ_u0, ht_app, ← hfold]; iexact Hu0
    icases (srj_anonValMutPayloads_split_anonCtx sc.env sc.ctx sc.bridge sc.henv_krate wit.L γt wit.slotRes wit.U
      sc.opaqueAdts sc.sglobSig Ω env_exec wit.placePin ty v_mid hsh hnotInBor hns_C) $$ Hu0' with ⟨Hbot0, Hu_pay⟩
    iapply (BigSepL.bigSepL_perm (Φ := Φ_new) hperm_ins_u).2
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ p => Φ_new p)).2
    isplitl [Hu_pay]
    · dsimp only [Φ_new]; unfold AnonMutSlot
      rw [(show anonTy?' u = some τ_sub from by simp [anonTy?']), (show anonApp?' u = none from by simp [anonApp?'])]
      simp only [llbcAnon', ↓reduceIte]
      iapply (AnonValMutPayloads_congr_eval sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig τ_sub v_sub
        (fun _ _ => rfl) (fun _ _ _ => .rfl) (fun _ _ _ h => srj_evalSymVal_mono_findLoanShr? (Ω := Ω) (Ω' := Ω') rfl hfind_tr h)
        (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)); iexact Hu_pay
    · iapply (BigSepL.bigSepL_perm (Φ := Φ_new) hperm_u0).2
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ p => Φ_new p)).2
      isplitl [Hbot0]
      · dsimp only [Φ_new]; unfold AnonMutSlot
        rw [(show anonTy?' u₀ = some τ_u0 from by simp [anonTy?', hne_u.symm, hτ_u0]), (show anonApp?' u₀ = none from by simp [anonApp?', hne_u.symm, ht_app])]
        simp only [llbcAnon', llbcAnon₁, hne_u.symm, ↓reduceIte]
        iapply (AnonValMutPayloads_congr_eval sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig τ_u0 (repl .bot)
          (fun _ _ => rfl) (fun _ _ _ => .rfl) (fun _ _ _ h => srj_evalSymVal_mono_findLoanShr? (Ω := Ω) (Ω' := Ω') rfl hfind_tr h)
          (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)); iexact Hbot0
      · iapply (BigSepL.bigSepL_mono (Φ := fun _ p => Φ_old p) (Ψ := fun _ p => Φ_new p) fun {_} {p} hm => by
          rcases p with ⟨w, vw⟩; dsimp only [Φ_old, Φ_new]
          have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
          rw [Std.ExtTreeMap.getElem?_erase] at hm'
          have hne0 : w ≠ u₀ := fun h => by subst h; simp at hm'
          have hw_get : Ω.getAnon? w = some vw := by change Ω.anons[w]? = some vw; simpa [Std.LawfulEqCmp.compare_eq_iff_eq, hne0.symm] using hm'
          have hneu : w ≠ u := fun h => by subst h; rw [hfresh] at hw_get; cases hw_get
          rw [(show llbcAnon' w = wit.llbcAnon w from by simp [llbcAnon', llbcAnon₁, hneu, hne0])]
          unfold AnonMutSlot; rw [(show anonTy?' w = wit.anonTy? w from by simp [anonTy?', hneu]), (show anonApp?' w = wit.anonApp? w from by simp [anonApp?', hneu])]
          cases wit.anonTy? w <;> cases wit.anonApp? w <;> try exact .rfl
          exact AnonValMutPayloads_congr_eval sc.env sc.ctx sc.bridge γt wit.U sc.opaqueAdts sc.sglobSig _ (wit.llbcAnon w)
            (fun _ _ => rfl) (fun _ _ _ => .rfl) (fun _ _ _ h => srj_evalSymVal_mono_findLoanShr? (Ω := Ω) (Ω' := Ω') rfl hfind_tr h) (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl))
        iexact Hrest
  ihave HanMut' := hmut_ent $$ HanMut
  iexists τ_u0, τ_sub, v_sub, repl
  isplitr; · ipureintro; exact hsh
  irevert Han' Hpoly' HanMut'; dsimp only [Ω', F_u, llbcAnon', llbcAnon₁, anonTy?', anonApp?']; iintro Han' Hpoly' HanMut'
  iframe Han' Hpoly' HanMut'

private theorem srj_moveToAnon_anonHole_some_hole_slots
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {u u₀ : LLBC.Unnamed} {v_old v_mid : SymVal} {t_u0 : TyApp} (ty : SymTy)
    (hfresh : Ω.AnonFresh u) (hu₀ : Ω.getAnon? u₀ = some v_old)
    (hfold : SymValCtx.hole.plug v_mid = v_old)
    (hne_u : u ≠ u₀) (ht_app : wit.anonApp? u₀ = some t_u0)
    (hwrite : (SymHole.anonHole u₀ .hole).write? Ω (.bot ty) = some (Ω.setAnon u₀ (SymValCtx.hole.plug (.bot ty))))
    (hget_u_old : (Ω.setAnon u₀ (SymValCtx.hole.plug (.bot ty))).getAnon? u = none)
    (hfind_tr : ∀ ℓ t_loan snap, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? ((Ω.setAnon u₀ (SymValCtx.hole.plug (.bot ty))).setAnon u v_mid) ℓ = some t_loan' ∧
        t_loan'.isHoleTarget = true ∧
        t_loan'.read? ((Ω.setAnon u₀ (SymValCtx.hole.plug (.bot ty))).setAnon u v_mid) = some (.loanShr ℓ snap)) :
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
      wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ⊢@{IProp GF}
      ∃ (τ_u0 : SymTy),
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          (fun w => if w = u then some τ_u0 else wit.anonTy? w)
          (fun w => if w = u then (wit.F_anon u₀).atCtx .hole else wit.F_anon w)
          (fun w => if w = u then wit.llbcAnon u₀ else if w = u₀ then .bot else wit.llbcAnon w)
          ((Ω.setAnon u₀ (SymValCtx.hole.plug (.bot ty))).setAnon u v_mid) ∗
        OwnAnonPolyVals sc.env γt
          (fun w => if w = u then some τ_u0 else wit.anonTy? w)
          (fun w => if w = u then some t_u0 else wit.anonApp? w)
          (fun w => if w = u then wit.llbcAnon u₀ else if w = u₀ then .bot else wit.llbcAnon w)
          ((Ω.setAnon u₀ (SymValCtx.hole.plug (.bot ty))).setAnon u v_mid) ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
          (fun w => if w = u then some τ_u0 else wit.anonTy? w) wit.placePin
          ((Ω.setAnon u₀ (SymValCtx.hole.plug (.bot ty))).setAnon u v_mid) env_exec
          (fun w => if w = u then some t_u0 else wit.anonApp? w)
          (fun w => if w = u then wit.llbcAnon u₀ else if w = u₀ then .bot else wit.llbcAnon w) := by
  let Ω' := (Ω.setAnon u₀ (SymValCtx.hole.plug (.bot ty))).setAnon u v_mid
  let F_u := (wit.F_anon u₀).atCtx .hole
  have hF_an1 : (fun w => if w = u₀ then wit.F_anon u₀ else wit.F_anon w) = wit.F_anon :=
    funext fun w => by by_cases h : w = u₀ <;> simp [h]
  have hperm_ins_u := srj_extTreeMap_insert_none_perm ((Ω.setAnon u₀ (SymValCtx.hole.plug (.bot ty))).anons) v_mid hget_u_old
  dsimp only [SymState.setAnon] at hperm_ins_u
  have hperm_u0 := srj_extTreeMap_insert_some_perm Ω.anons (SymValCtx.hole.plug (.bot ty)) hu₀
  iintro ⟨Han, Hpoly, HanMut⟩
  icases (OwnAnonSlots_focus_val sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu₀) $$ Han with ⟨%τ_u0, %hτ_u0, Hfrac_mid, Han_wand⟩
  ihave Hbot := (OwnValLoanFrac_bot_zero_res sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (wit.F_anon u₀) ty τ_u0) $$ []; · itrivial
  let llbcAnon₁ : LLBC.Unnamed → LLBCVal := fun w => if w = u₀ then .bot else wit.llbcAnon w
  ihave Han₁ : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon₁ (Ω.setAnon u₀ (SymValCtx.hole.plug (.bot ty))) $$ [Han_wand Hbot]
  · ihave H1 := Han_wand $$ %(.bot ty) %.bot %(wit.F_anon u₀) Hbot
    rw [hF_an1]; dsimp only [SymValCtx.plug]; iexact H1
  ihave Hfrac_mid' : OwnValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt F_u v_mid τ_u0 (wit.llbcAnon u₀) $$ [Hfrac_mid]
  · rw [(show F_u = wit.F_anon u₀ from BorShrFracMap.atCtx_hole _), ← SymValCtx.plug_hole v_mid, hfold]; iexact Hfrac_mid
  ihave Han' := (OwnAnonSlots_alloc_ext sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon₁
    (Ω.setAnon u₀ (SymValCtx.hole.plug (.bot ty))) v_mid τ_u0 F_u (wit.llbcAnon u₀) hget_u_old) $$ Hfrac_mid' Han₁
  let anonTy?' : LLBC.Unnamed → Option SymTy := fun w => if w = u then some τ_u0 else wit.anonTy? w
  let anonApp?' : LLBC.Unnamed → Option TyApp := fun w => if w = u then some t_u0 else wit.anonApp? w
  let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then wit.llbcAnon u₀ else llbcAnon₁ w
  ihave Hpoly' : OwnAnonPolyVals sc.env γt anonTy?' anonApp?' llbcAnon' Ω' $$ [Hpoly]
  · icases (OwnAnonPolyVals_extract sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu₀).1 $$ Hpoly with ⟨Hpu0, Hpoly_er⟩
    irevert Hpu0; rw [OwnAnonPolySlot_eq sc.env γt wit.llbcAnon hτ_u0 ht_app v_old]; iintro ⟨%hcomp_u0, Hna0⟩
    unfold OwnAnonPolyVals; dsimp only [Ω', SymState.setAnon]
    iapply (BigSepL.bigSepL_perm hperm_ins_u).2; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
    isplitl [Hna0]
    · rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' (show anonTy?' u = some τ_u0 by simp [anonTy?']) (show anonApp?' u = some t_u0 by simp [anonApp?']) v_mid]
      isplitr; · ipureintro; exact hcomp_u0
      simp only [llbcAnon', ↓reduceIte]; iexact Hna0
    · iapply (BigSepL.bigSepL_perm hperm_u0).2; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
      isplitr
      · rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' (show anonTy?' u₀ = some τ_u0 by simp [anonTy?', hne_u.symm, hτ_u0]) (show anonApp?' u₀ = some t_u0 by simp [anonApp?', hne_u.symm, ht_app]) (SymValCtx.hole.plug (.bot ty))]
        isplitr; · ipureintro; exact hcomp_u0
        simp only [llbcAnon', llbcAnon₁, hne_u.symm, ↓reduceIte, ownValNoAddrAppOpt]; itrivial
      · iapply (BigSepL.bigSepL_mono (Φ := fun _ p => OwnAnonPolySlot sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon p.1 p.2) fun {_} {p} hm => by
          rcases p with ⟨w, vw⟩; dsimp only
          have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
          rw [Std.ExtTreeMap.getElem?_erase] at hm'
          have hne0 : w ≠ u₀ := fun h => by subst h; simp at hm'
          have hw_get : Ω.getAnon? w = some vw := by change Ω.anons[w]? = some vw; simpa [Std.LawfulEqCmp.compare_eq_iff_eq, hne0.symm] using hm'
          have hneu : w ≠ u := fun h => by subst h; rw [hfresh] at hw_get; cases hw_get
          rw [OwnAnonPolySlot_congr_ctx sc.env γt w vw (show anonTy?' w = wit.anonTy? w by simp [anonTy?', hneu]) (show anonApp?' w = wit.anonApp? w by simp [anonApp?', hneu]) (show llbcAnon' w = wit.llbcAnon w by simp [llbcAnon', llbcAnon₁, hneu, hne0])])
        irevert Hpoly_er; dsimp only [SymState.eraseAnon]; iintro Hpoly_er; iexact Hpoly_er
  ihave HanMut' := (srj_anonMutPayloads_moveToAnon sc wit.L γt wit.slotRes wit.U wit.anonTy? anonTy?' wit.placePin wit.anonApp? anonApp?' env_exec
    (llbcAnon := wit.llbcAnon) (llbcAnon' := llbcAnon')
    hfresh hwrite rfl (fun w hne => by simp [anonTy?', hne]) (fun w hne => by simp [anonApp?', hne])
    (fun w hne hne0 => by simp [llbcAnon', llbcAnon₁, hne, hne0 u₀ .hole rfl]) (rfl : (Ω.setAnon u₀ (SymValCtx.hole.plug (.bot ty))).staticLoans = Ω.staticLoans) hfind_tr
    (fun u' C' v' heq _ => by
      injection heq with hu' hC'; subst hu'; subst hC'
      unfold AnonMutSlot; rw [hτ_u0, (show anonTy?' u₀ = some τ_u0 by simp [anonTy?', hne_u.symm, hτ_u0]), ht_app, (show anonApp?' u₀ = some t_u0 by simp [anonApp?', hne_u.symm, ht_app])])) $$ [HanMut]
  · iframe HanMut; unfold AnonMutSlot; rw [(show anonTy?' u = some τ_u0 by simp [anonTy?']), (show anonApp?' u = some t_u0 by simp [anonApp?'])]; itrivial
  iexists τ_u0
  irevert Han' Hpoly' HanMut'; dsimp only [Ω', F_u, llbcAnon', llbcAnon₁, anonTy?', anonApp?']; iintro Han' Hpoly' HanMut'
  iframe Han' Hpoly' HanMut'

private theorem srj_moveToAnon_anonHole_some_nested_slots
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId)
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
    {u u₀ : LLBC.Unnamed} {C : SymValCtx} {v_old v_mid : SymVal} {t_u0 : TyApp} (ty : SymTy)
    (hwf : StateWF krate sc.opaqueAdts sc.ext Ω)
    (hfresh : Ω.AnonFresh u) (hu₀ : Ω.getAnon? u₀ = some v_old) (hv_mid : C.extract? v_old = some v_mid)
    (hfold : C.plug v_mid = v_old) (hC : C ≠ .hole)
    (hnotInBor : (SymHole.anonHole u₀ C).insideBorrowMut = false) (hns_C : C.insideLoanShr = false)
    (hne_u : u ≠ u₀) (ht_app : wit.anonApp? u₀ = some t_u0)
    (hwrite : (SymHole.anonHole u₀ C).write? Ω (.bot ty) = some (Ω.setAnon u₀ (C.plug (.bot ty))))
    (hget_u_old : (Ω.setAnon u₀ (C.plug (.bot ty))).getAnon? u = none)
    (han_m : ∀ τ_u0, AnonModeBWeakenDeinitOk sc C τ_u0 t_u0 ∧ v_mid.hasNoLoans = true ∧ ∀ ℓ, v_mid.containsBorrowMut ℓ = false)
    (hfind_tr : ∀ ℓ t_loan snap, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
      t_loan.read? Ω = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? ((Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid) ℓ = some t_loan' ∧
        t_loan'.isHoleTarget = true ∧
        t_loan'.read? ((Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid) = some (.loanShr ℓ snap)) :
    OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω ∗
    OwnAnonPolyVals sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω ∗
    AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
      wit.anonTy? wit.placePin Ω env_exec wit.anonApp? wit.llbcAnon ⊢@{IProp GF}
      ∃ (τ_u0 τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜OwnValCtxShape sc.env wit.L wit.S C τ_u0 (wit.llbcAnon u₀) τ_sub v_sub repl⌝ ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
          (fun w => if w = u then some τ_sub else wit.anonTy? w)
          (fun w => if w = u then (wit.F_anon u₀).atCtx C else wit.F_anon w)
          (fun w => if w = u then v_sub else if w = u₀ then repl .bot else wit.llbcAnon w)
          ((Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid) ∗
        OwnAnonPolyVals sc.env γt
          (fun w => if w = u then some τ_sub else wit.anonTy? w)
          (fun w => if w = u then none else wit.anonApp? w)
          (fun w => if w = u then v_sub else if w = u₀ then repl .bot else wit.llbcAnon w)
          ((Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid) ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig
          (fun w => if w = u then some τ_sub else wit.anonTy? w) wit.placePin
          ((Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid) env_exec
          (fun w => if w = u then none else wit.anonApp? w)
          (fun w => if w = u then v_sub else if w = u₀ then repl .bot else wit.llbcAnon w) := by
  let Ω' := (Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid
  let F_u := (wit.F_anon u₀).atCtx C
  have hperm_ins_u := srj_extTreeMap_insert_none_perm ((Ω.setAnon u₀ (C.plug (.bot ty))).anons) v_mid hget_u_old
  dsimp only [SymState.setAnon] at hperm_ins_u
  have hperm_u0 := srj_extTreeMap_insert_some_perm Ω.anons (C.plug (.bot ty)) hu₀
  iintro ⟨Han, Hpoly, HanMut⟩
  icases (OwnAnonSlots_extract sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω hu₀).1 $$ Han with ⟨Hu_fr, Han_er⟩
  icases (OwnAnonPolyVals_extract sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon Ω hu₀).1 $$ Hpoly with ⟨Hu_pl, Hpoly_er⟩
  cases hτ_u0 : wit.anonTy? u₀ with
  | none =>
    irevert Hu_fr; unfold OwnAnonSlot; rw [hτ_u0]; iintro %hf; exact False.elim hf
  | some τ_u0 =>
    obtain ⟨hmd, hno_l, hno_bm⟩ := han_m τ_u0
    irevert Hu_fr; unfold OwnAnonSlot; rw [hτ_u0]; iintro Hu_fr
    irevert Hu_pl; unfold OwnAnonPolySlot; rw [hτ_u0, ht_app]; iintro ⟨%hcomp_u0, Hna⟩
    by_cases hbot_u : wit.llbcAnon u₀ = .bot
    · iexfalso
      irevert Hu_fr; rw [hbot_u, ← hfold]; iintro Hu_fr
      icases (srj_anonCtxShape_of_noBorShr sc.env wit.L wit.Γ wit.Γ_symB wit.S γt C τ_u0 (wit.F_anon u₀) v_mid
        .bot hnotInBor hns_C) $$ Hu_fr with ⟨⟨%_, %_, %_, %hsh⟩, _⟩
      ipureintro; exact srj_anonCtxShape_ne_bot_of_ne_hole hC hns_C hsh
    · irevert Hna; rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt t_u0 hbot_u]; iintro Hna
      irevert Hu_fr; rw [← hfold]; iintro Hu_fr
      icases (srj_extract_symCtxTraversesSized sc.env wit.L wit.Γ wit.Γ_symB wit.S γt hns_C hmd.hsz) $$ Hu_fr with ⟨%hsz_u0, Hu_fr⟩
      icases (srj_ownValNoAddr_addrHop_focus_acc_wf sc.env wit.L wit.Γ wit.Γ_symB wit.S γt
        hmd.haddr hns_C hsz_u0 hcomp_u0 hmd.hRootWf rfl) $$
        [Hna Hu_fr] with ⟨%t', %p', %τ_sub, %v_sub, %repl, %⟨_, ⟨htr', hnc'⟩, ⟨rty', sz', al', hres₀', hlay'⟩, hsh⟩, Htp, Hfr_sub, Hwand⟩
      · iframe Hna Hu_fr
      icases (srj_hasNoLoans_of_ownValLoanFrac sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u₀).atCtx C) v_mid τ_sub v_sub hno_l
        (srj_hasIgnored_false_of_valWF (PartialStateWF_read?_hole hwf.partialWF (h := .anonHole u₀ C) (by simp [SymHole.read?, hu₀, hv_mid])))) $$ Hfr_sub with %hno_sub
      ihave Htp_bot := (srj_ownPlace_deinit_to_bot hmd.hFuel sc.env.hκ.toInstCtx hmd.hDeinit htr' hnc' hres₀' hlay' γt p' hno_sub) $$ Htp
      ihave Hfrac_bot := (OwnValLoanFrac_bot_zero_res sc.env wit.L wit.Γ wit.Γ_symB wit.S γt ((wit.F_anon u₀).atCtx C) ty τ_sub) $$ []; · itrivial
      ihave Hout := Hwand $$ %wit.L %wit.Γ %wit.Γ_symB %wit.S %((wit.F_anon u₀).atCtx C) %(.bot ty) %.bot
        %⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => rfl⟩ Htp_bot Hfrac_bot
      icases Hout with ⟨Hna', Hfr'⟩
      let llbcAnon₁ : LLBC.Unnamed → LLBCVal := fun w => if w = u₀ then repl .bot else wit.llbcAnon w
      let anonTy?' : LLBC.Unnamed → Option SymTy := fun w => if w = u then some τ_sub else wit.anonTy? w
      let anonApp?' : LLBC.Unnamed → Option TyApp := fun w => if w = u then none else wit.anonApp? w
      let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then v_sub else llbcAnon₁ w
      ihave Han₁ : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon₁ (Ω.setAnon u₀ (C.plug (.bot ty))) $$ [Hfr' Han_er]
      · unfold OwnAnonSlots; dsimp only [SymState.setAnon]
        iapply (BigSepL.bigSepL_perm hperm_u0).2; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
        isplitl [Hfr']
        · rw [OwnAnonSlot_eq sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.F_anon llbcAnon₁ hτ_u0 (C.plug (.bot ty))]
          simp only [llbcAnon₁, ↓reduceIte]
          iapply (OwnValLoanFrac_fracMap_ext sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (C.plug (.bot ty)) τ_u0 (repl .bot) (BorShrFracMap.plugCtx_atCtx_self C (wit.F_anon u₀))).1; iexact Hfr'
        · iapply (BigSepL.bigSepL_mono (Φ := fun _ p => OwnAnonSlot sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon p.1 p.2) fun {_} {p} hm => by
            rcases p with ⟨w, vw⟩; dsimp only
            have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
            rw [Std.ExtTreeMap.getElem?_erase] at hm'
            have hne : w ≠ u₀ := fun h => by subst h; simp at hm'
            rw [OwnAnonSlot_congr_llbc sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon vw (llbcAnon₂ := llbcAnon₁) (by simp [llbcAnon₁, hne])])
          irevert Han_er; dsimp only [SymState.eraseAnon]; iintro Han_er; iexact Han_er
      ihave Han' := (OwnAnonSlots_alloc_ext sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon llbcAnon₁
        (Ω.setAnon u₀ (C.plug (.bot ty))) v_mid τ_sub F_u v_sub hget_u_old) $$ Hfr_sub Han₁
      ihave Hpoly' : OwnAnonPolyVals sc.env γt anonTy?' anonApp?' llbcAnon' Ω' $$ [Hna' Hpoly_er]
      · unfold OwnAnonPolyVals; dsimp only [Ω', SymState.setAnon]
        iapply (BigSepL.bigSepL_perm hperm_ins_u).2; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
        isplitr
        · rw [OwnAnonPolySlot_eq_emp_of_anonApp_none sc.env γt llbcAnon' (show anonTy?' u = some τ_sub by simp [anonTy?']) (show anonApp?' u = none by simp [anonApp?']) v_mid]; itrivial
        · iapply (BigSepL.bigSepL_perm hperm_u0).2; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
          isplitl [Hna']
          · rw [OwnAnonPolySlot_eq sc.env γt llbcAnon' (show anonTy?' u₀ = some τ_u0 by simp [anonTy?', hne_u.symm, hτ_u0]) (show anonApp?' u₀ = some t_u0 by simp [anonApp?', hne_u.symm, ht_app]) (C.plug (.bot ty))]
            isplitr; · ipureintro; exact hcomp_u0
            simp only [llbcAnon', llbcAnon₁, hne_u.symm, ↓reduceIte]
            by_cases hbot_r : repl .bot = .bot
            · rw [hbot_r]; dsimp only [ownValNoAddrAppOpt]; itrivial
            · rw [ownValNoAddrAppOpt_ne_bot sc.env.hκ.toInstCtx γt _ hbot_r]; iexact Hna'
          · iapply (BigSepL.bigSepL_mono (Φ := fun _ p => OwnAnonPolySlot sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon p.1 p.2) fun {_} {p} hm => by
              rcases p with ⟨w, vw⟩; dsimp only
              have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hm)
              rw [Std.ExtTreeMap.getElem?_erase] at hm'
              have hne0 : w ≠ u₀ := fun h => by subst h; simp at hm'
              have hw_get : Ω.getAnon? w = some vw := by change Ω.anons[w]? = some vw; simpa [Std.LawfulEqCmp.compare_eq_iff_eq, hne0.symm] using hm'
              have hneu : w ≠ u := fun h => by subst h; rw [hfresh] at hw_get; cases hw_get
              rw [OwnAnonPolySlot_congr_ctx sc.env γt w vw (show anonTy?' w = wit.anonTy? w by simp [anonTy?', hneu]) (show anonApp?' w = wit.anonApp? w by simp [anonApp?', hneu]) (show llbcAnon' w = wit.llbcAnon w by simp [llbcAnon', llbcAnon₁, hneu, hne0])])
            irevert Hpoly_er; dsimp only [SymState.eraseAnon]; iintro Hpoly_er; iexact Hpoly_er
      ihave HanMut' := (srj_anonMutPayloads_moveToAnon sc wit.L γt wit.slotRes wit.U wit.anonTy? anonTy?' wit.placePin wit.anonApp? anonApp?' env_exec
        (llbcAnon := wit.llbcAnon) (llbcAnon' := llbcAnon')
        hfresh hwrite rfl (fun w hne => by simp [anonTy?', hne]) (fun w hne => by simp [anonApp?', hne])
        (fun w hne hne0 => by simp [llbcAnon', llbcAnon₁, hne, hne0 u₀ C rfl]) (rfl : (Ω.setAnon u₀ (C.plug (.bot ty))).staticLoans = Ω.staticLoans) hfind_tr
        (fun u' C' v' heq _ => by
          injection heq with hu' hC'; subst hu'; subst hC'
          unfold AnonMutSlot; rw [hτ_u0, (show anonTy?' u₀ = some τ_u0 by simp [anonTy?', hne_u.symm, hτ_u0]), ht_app, (show anonApp?' u₀ = some t_u0 by simp [anonApp?', hne_u.symm, ht_app])])) $$ [HanMut]
      · iframe HanMut
        unfold AnonMutSlot; simp only [anonTy?', anonApp?', ↓reduceIte]
        iapply (srj_anonValMutPayloads_emp_of_noBorrowMut sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U
          sc.opaqueAdts sc.sglobSig Ω' env_exec wit.placePin v_mid τ_sub _ hno_bm).2; itrivial
      iexists τ_u0, τ_sub, v_sub, repl
      isplitr; · ipureintro; exact hsh
      irevert Han' Hpoly' HanMut'; dsimp only [Ω', F_u, llbcAnon', llbcAnon₁, anonTy?', anonApp?']; iintro Han' Hpoly' HanMut'
      iframe Han' Hpoly' HanMut'

private theorem srj_moveToAnon_anonHole_sums (krate₀ : Crate) (Ω : SymState)
    (Γ_symB : SymBValEnv) (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId)
    {u u₀ : LLBC.Unnamed} {C : SymValCtx} {v_old v_mid : SymVal} (ty : SymTy)
    (hu₀ : Ω.getAnon? u₀ = some v_old) (hfold : C.plug v_mid = v_old)
    (hns_C : C.insideLoanShr = false)
    (hget_u_old : (Ω.setAnon u₀ (C.plug (.bot ty))).getAnon? u = none) :
    let Ω' := (Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid
    let F_anon' : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then (F_anon u₀).atCtx C else F_anon w
    (∀ o L₀ ℓ_p, stateShrFracSumPhys o krate₀ Ω' Γ_symB L₀ F_loc F_anon' F_abs ℓ_p complSyms =
      stateShrFracSumPhys o krate₀ Ω Γ_symB L₀ F_loc F_anon F_abs ℓ_p complSyms) ∧
    (∀ o L₀ ℓ_p, stateResOnlyFracSum o Ω' L₀ F_loc F_anon' F_abs ℓ_p =
      stateResOnlyFracSum o Ω L₀ F_loc F_anon F_abs ℓ_p) ∧
    SrjSymBLeProp Ω Ω' Γ_symB := by
  have hperm_ins_u := srj_extTreeMap_insert_none_perm ((Ω.setAnon u₀ (C.plug (.bot ty))).anons) v_mid hget_u_old
  dsimp only [SymState.setAnon] at hperm_ins_u
  have hperm_u0 := srj_extTreeMap_insert_some_perm Ω.anons (C.plug (.bot ty)) hu₀
  have hperm_0 := (srj_extTreeMap_erase_cons_perm Ω.anons hu₀).symm
  have hmap_sub {α : Type _} (f g : LLBC.Unnamed × SymVal → α) (hfg : ∀ w ∈ (Ω.anons.insert u₀ (C.plug (.bot ty))).toList, w.1 ≠ u → f w = g w) :
      (Ω.anons.insert u₀ (C.plug (.bot ty))).toList.map f = (Ω.anons.insert u₀ (C.plug (.bot ty))).toList.map g :=
    List.map_congr_left fun ⟨w, vw⟩ hw => hfg (w, vw) hw fun he : w = u => by subst w; have := (((Ω.setAnon u₀ (C.plug (.bot ty))).getAnon?_eq_some_iff_mem_toList u vw).mpr hw); rw [hget_u_old] at this; cases this
  refine ⟨fun o L₀ ℓ_p => ?_, fun o L₀ ℓ_p => ?_, fun o L₀ ℓ_p => ⟨fun y w hy => Or.inr (Or.inl ⟨y, w, hy, Rat.le_refl⟩), fun u' w hu' => ?_⟩⟩
  · unfold stateShrFracSumPhys; dsimp only [SymState.setAnon]; congr 1; congr 1; congr 1; rw [os_rat_perm_sum_eq (hperm_ins_u.map _)]; simp only [List.map_cons, List.sum_cons]
    rw [hmap_sub _ (fun x => valShrFracSum o L₀ (F_anon x.1) ℓ_p x.2 + valSymBShrFracSum o Γ_symB L₀ ℓ_p x.2) (fun w _ hne => by simp only [hne, ↓reduceIte]), os_rat_perm_sum_eq (hperm_u0.map _), os_rat_perm_sum_eq (hperm_0.symm.map _)]; simp only [List.map_cons, List.sum_cons, ↓reduceIte, ← hfold]
    rw [srj_plug_valShrFracSum_split o L₀ ℓ_p v_mid ty C (F_anon u₀) hns_C, srj_plug_valSymBShrFracSum_split o Γ_symB L₀ ℓ_p v_mid ty C hns_C]; grind
  · unfold stateResOnlyFracSum; dsimp only [SymState.setAnon]; congr 1; congr 1; rw [os_rat_perm_sum_eq (hperm_ins_u.map _)]; simp only [List.map_cons, List.sum_cons]
    rw [hmap_sub _ (fun x => valResFracSum o L₀ (F_anon x.1) ℓ_p x.2) (fun w _ hne => by simp only [hne, ↓reduceIte]), os_rat_perm_sum_eq (hperm_u0.map _), os_rat_perm_sum_eq (hperm_0.symm.map _)]; simp only [List.map_cons, List.sum_cons, ↓reduceIte, ← hfold]
    rw [srj_plug_valResFracSum_split o L₀ ℓ_p v_mid ty C (F_anon u₀) hns_C]; grind
  · by_cases huu : u' = u
    · subst u'; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
      exact Or.inr (Or.inr ⟨u₀, v_old, hu₀, by rw [← hfold, srj_plug_valSymBShrFracSum_split o Γ_symB L₀ ℓ_p v_mid ty C hns_C]; have := valSymBShrFracSum_nonneg o Γ_symB L₀ ℓ_p (C.plug (.bot ty)); grind⟩)
    · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; by_cases hu0 : u' = u₀
      · subst u'; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
        exact Or.inr (Or.inr ⟨u₀, v_old, hu₀, by rw [← hfold, srj_plug_valSymBShrFracSum_split o Γ_symB L₀ ℓ_p v_mid ty C hns_C]; have := valSymBShrFracSum_nonneg o Γ_symB L₀ ℓ_p v_mid; grind⟩)
      · exact Or.inr (Or.inr ⟨u', w, by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hu0)] using hu', Rat.le_refl⟩)

private theorem srj_moveToAnon_localHole_sums (krate₀ : Crate) (Ω : SymState)
    (Γ_symB : SymBValEnv) (F_loc : LocalId → BorShrFracMap) (F_anon : LLBC.Unnamed → BorShrFracMap)
    (F_abs : AbsId → List AbsEntryFrac) (complSyms : List SymId)
    {x : LocalId} {u : LLBC.Unnamed} {C : SymValCtx} {v_old v_mid : SymVal} (ty : SymTy)
    (hfresh : Ω.AnonFresh u) (hx : Ω.getLocal? x = some (.live v_old))
    (hfold : C.plug v_mid = v_old) (hns_C : C.insideLoanShr = false)
    (hget_u_old : (Ω.setLocal x (.live (C.plug (.bot ty)))).getAnon? u = none) :
    let Ω' := (Ω.setLocal x (.live (C.plug (.bot ty)))).setAnon u v_mid
    let F_anon' : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then (F_loc x).atCtx C else F_anon w
    (∀ o L₀ ℓ_p, stateShrFracSumPhys o krate₀ Ω' Γ_symB L₀ F_loc F_anon' F_abs ℓ_p complSyms =
      stateShrFracSumPhys o krate₀ Ω Γ_symB L₀ F_loc F_anon F_abs ℓ_p complSyms) ∧
    (∀ o L₀ ℓ_p, stateResOnlyFracSum o Ω' L₀ F_loc F_anon' F_abs ℓ_p =
      stateResOnlyFracSum o Ω L₀ F_loc F_anon F_abs ℓ_p) ∧
    SrjSymBLeProp Ω Ω' Γ_symB := by
  have hperm_ins_u := srj_extTreeMap_insert_none_perm ((Ω.setLocal x (.live (C.plug (.bot ty)))).anons) v_mid hget_u_old
  dsimp only [SymState.setLocal] at hperm_ins_u
  have hperm_x := srj_extTreeMap_insert_some_perm Ω.locals (.live (C.plug (.bot ty))) hx
  have hperm_0 := (srj_extTreeMap_erase_cons_perm Ω.locals hx).symm
  have hmap_sub {α : Type _} (f g : LLBC.Unnamed × SymVal → α) (hfg : ∀ w ∈ Ω.anons.toList, w.1 ≠ u → f w = g w) :
      Ω.anons.toList.map f = Ω.anons.toList.map g :=
    List.map_congr_left fun ⟨w, vw⟩ hw => hfg (w, vw) hw fun he : w = u => by subst w; have := (Ω.getAnon?_eq_some_iff_mem_toList u vw).mpr hw; rw [hfresh] at this; cases this
  refine ⟨fun o L₀ ℓ_p => ?_, fun o L₀ ℓ_p => ?_, fun o L₀ ℓ_p => ⟨fun y w hy => ?_, fun u' w hu' => ?_⟩⟩
  · unfold stateShrFracSumPhys; dsimp only [SymState.setAnon, SymState.setLocal]; congr 1; congr 1
    rw [os_rat_perm_sum_eq (hperm_x.map _), os_rat_perm_sum_eq (hperm_0.symm.map _), os_rat_perm_sum_eq (hperm_ins_u.map _)]; simp only [List.map_cons, List.sum_cons, ↓reduceIte, ← hfold]
    rw [hmap_sub _ (fun x => valShrFracSum o L₀ (F_anon x.1) ℓ_p x.2 + valSymBShrFracSum o Γ_symB L₀ ℓ_p x.2) (fun w _ hne => by simp only [hne, ↓reduceIte]), srj_plug_valShrFracSum_split o L₀ ℓ_p v_mid ty C (F_loc x) hns_C, srj_plug_valSymBShrFracSum_split o Γ_symB L₀ ℓ_p v_mid ty C hns_C]; grind
  · unfold stateResOnlyFracSum; dsimp only [SymState.setAnon, SymState.setLocal]; congr 1
    rw [os_rat_perm_sum_eq (hperm_x.map _), os_rat_perm_sum_eq (hperm_0.symm.map _), os_rat_perm_sum_eq (hperm_ins_u.map _)]; simp only [List.map_cons, List.sum_cons, ↓reduceIte, ← hfold]
    rw [hmap_sub _ (fun x => valResFracSum o L₀ (F_anon x.1) ℓ_p x.2) (fun w _ hne => by simp only [hne, ↓reduceIte]), srj_plug_valResFracSum_split o L₀ ℓ_p v_mid ty C (F_loc x) hns_C]; grind
  · change (Ω.setLocal x (.live (C.plug (.bot ty)))).getLocal? y = some (.live w) at hy
    by_cases hyx : y = x
    · subst y; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
      exact Or.inr (Or.inl ⟨x, v_old, hx, by rw [← hfold, srj_plug_valSymBShrFracSum_split o Γ_symB L₀ ℓ_p v_mid ty C hns_C]; have := valSymBShrFracSum_nonneg o Γ_symB L₀ ℓ_p v_mid; grind⟩)
    · exact Or.inr (Or.inl ⟨y, w, by simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hy, Rat.le_refl⟩)
  · by_cases huu : u' = u
    · subst u'; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
      exact Or.inr (Or.inl ⟨x, v_old, hx, by rw [← hfold, srj_plug_valSymBShrFracSum_split o Γ_symB L₀ ℓ_p v_mid ty C hns_C]; have := valSymBShrFracSum_nonneg o Γ_symB L₀ ℓ_p (C.plug (.bot ty)); grind⟩)
    · exact Or.inr (Or.inr ⟨u', w, by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hu', Rat.le_refl⟩)

/-- Uniform Phase-2 `LUpd1` soundness of `StateRelStepWithEnv.pureStep (.moveToAnon h u ty)`
    with `{extPin}` preservation. -/
theorem CharonStateInterp_moveToAnon_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) {h : SymHole} {v : SymVal} {u : LLBC.Unnamed} {ty : SymTy}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hread : h.read? Ω = some v) (hnoOut : v.hasOuterLoan = false) (hnotBot : v.isBot = false)
    (hnotInBor : h.insideBorrowMut = false) (hnotInShr : h.insideLoanShr = false)
    (hfresh : Ω.AnonFresh u) (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true) (hwrite : h.write? Ω (.bot ty) = some Ω₁)
    (hdrop_move : h = .localHole 1 .hole →
      sc.dropRoot? = none ∨ ((mutBorrowsInVal v).all Ω.hasLoanMut = true ∧ ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans))
    (hloc_ok : ∀ x C, h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) → LocalHoleMovePayloadOk sc γt γf fr Ω Ω₁ env_exec x C v u ty)
    (halive_anon : ∀ u₀ C, h = .anonHole u₀ C → (Ω₁.setAnon u v).boxDerefPtrsAlive)
    (han_nested : ∀ u₀ C t_u0, h = .anonHole u₀ C → C ≠ .hole →
      (∃ wit : CharonStateWit sc γt Ω env_exec, wit.anonApp? u₀ = some t_u0) →
      ∀ τ_u0, AnonModeBWeakenDeinitOk sc C τ_u0 t_u0 ∧ v.hasNoLoans = true ∧ ∀ ℓ, v.containsBorrowMut ℓ = false)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin (Ω₁.setAnon u v) L S slotRes U edges ectx F_abs shrReqs extRet) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env', CharonStateInterp sc γt γf fr (Ω₁.setAnon u v) env' extPin ∗ Ψ env') := by
  iintro Hinterp Hwp; irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
  iapply (LUpd_bind sc.env.hκ.toInstCtx γt γf) $$ [Hwp]; · { iapply LUpd_fupd; iexact Hwp }
  iintro Hψ; icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin).1 $$ Hinterp with ⟨%wit, Hbody⟩
  icases (srj_body_peek_wf sc γt γf fr Ω env_exec wit extPin) $$ Hbody with ⟨%hwf, Hbody⟩
  let Ω' := Ω₁.setAnon u v
  have hwf' : StateWF krate sc.opaqueAdts sc.ext Ω' := hwf.stateRelStep (.moveToAnon hread hnoOut hnotBot hnotInBor hnotInShr hfresh hty hwrite)
  obtain ⟨hstat₁, habs₁, hsub_P₁, _, hshr_1, hshr_2, hmut_1⟩ := srj_write_bot_sub_props hread hnotInShr hwrite
  have hget_u_old : Ω₁.getAnon? u = none := by
    cases h with
    | localHole x C =>
      have hwr0 := hwrite; simp only [SymHole.write?] at hwr0; cases hx : Ω.getLocal? x <;> simp [hx] at hwr0; rename_i sl; cases sl <;> simp at hwr0
      rcases hwr0 with ⟨_, rfl⟩; exact hfresh
    | anonHole u₀ C =>
      have hwr0 := hwrite; simp only [SymHole.write?] at hwr0; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hwr0
      rcases hwr0 with ⟨_, rfl⟩; exact (SymState.getAnon?_setAnon_ne Ω _ (fun he : u₀ = u => by subst he; rw [hfresh] at hu₀; cases hu₀)).trans hfresh
  have hsub_P : ∀ {P : SymVal → Prop}, (¬ P (.bot ty)) → PlugLeafPred P →
      ((∃ x w, Ω'.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u' w, Ω'.getAnon? u' = some w ∧ P w)) →
      ((∃ x w, Ω.getLocal? x = some (.live w) ∧ P w) ∨ (∃ u' w, Ω.getAnon? u' = some w ∧ P w)) := fun {P} hnb hp hc => by
    rcases hc with ⟨y, w, hy, hw⟩ | ⟨u', w, hu', hw⟩
    · exact hsub_P₁ hnb hp (Or.inl ⟨y, w, hy, hw⟩)
    · by_cases huu : u' = u
      · subst huu; simp only [Ω', SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst w
        have aux : ∀ C₀ : SymValCtx, C₀.insideLoanShr = false → P v → P (C₀.plug v) := fun C₀ => by
          induction C₀ with
          | hole => exact fun _ h0 => h0
          | loanShr _ _ => intro hns; simp [SymValCtx.insideLoanShr] at hns
          | box _ ih => exact fun hns h0 => hp.boxI _ (ih (by simpa [SymValCtx.insideLoanShr] using hns) h0)
          | borrowMut ℓ _ ih => exact fun hns h0 => hp.bmI ℓ _ (ih (by simpa [SymValCtx.insideLoanShr] using hns) h0)
          | tuple _ _ _ ih => exact fun hns h0 => hp.tupI _ _ (List.mem_append_right _ (.head _)) (ih (by simpa [SymValCtx.insideLoanShr] using hns) h0)
          | variant ti vi di _ _ _ ih => exact fun hns h0 => hp.varI ti vi di _ _ (List.mem_append_right _ (.head _)) (ih (by simpa [SymValCtx.insideLoanShr] using hns) h0)
          | array et _ _ _ ih => exact fun hns h0 => hp.arrI et _ _ (List.mem_append_right _ (.head _)) (ih (by simpa [SymValCtx.insideLoanShr] using hns) h0)
          | slice et _ _ _ ih => exact fun hns h0 => hp.sliI et _ _ (List.mem_append_right _ (.head _)) (ih (by simpa [SymValCtx.insideLoanShr] using hns) h0)
        cases h with
        | localHole x C => simp only [SymHole.read?] at hread; cases hx : Ω.getLocal? x <;> simp [hx] at hread; rename_i sl; cases sl <;> simp at hread; exact Or.inl ⟨x, _, hx, SymValCtx.extract?_eq_some_iff.mp hread ▸ aux C hnotInShr hw⟩
        | anonHole u₀ C => simp only [SymHole.read?] at hread; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread; exact Or.inr ⟨u₀, _, hu₀, SymValCtx.extract?_eq_some_iff.mp hread ▸ aux C hnotInShr hw⟩
      · exact hsub_P₁ hnb hp (Or.inr ⟨u', w, by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hu', hw⟩)
  obtain ⟨hsym_sub, hsymb_sub, hshr_leaf_sub, hshr_ty_sub, hres_ty_sub, hsb_has_sub, hsb_Ω_sub,
    hsym_mem_sub, hlmut_sub, hall_loans_sub, hext_mut_sub, hpin_sub⟩ := srj_leaf_monos_of_sub_P (ext := sc.ext) (Ω' := Ω') hstat₁ habs₁ hsub_P
  have hread_back_sub : (∀ ℓ sn, (∃ h' : SymHole, h'.read? Ω₁ = some (.loanShr ℓ sn)) → ∃ h' : SymHole, h'.read? Ω = some (.loanShr ℓ sn)) →
      (∀ ℓ ty', (∃ h' : SymHole, h'.read? Ω₁ = some (.loanMut ℓ ty')) → ∃ h' : SymHole, h'.read? Ω = some (.loanMut ℓ ty')) →
      (∀ ℓ sn, (∃ h' : SymHole, h'.read? Ω' = some (.loanShr ℓ sn)) → ∃ h' : SymHole, h'.read? Ω = some (.loanShr ℓ sn)) ∧ (∀ ℓ, SymHoleHostedLoanMut Ω' ℓ → SymHoleHostedLoanMut Ω ℓ) := fun h_w1 h_m1 =>
    ⟨fun ℓ sn ⟨h', hr'⟩ => by
       cases h' with
       | localHole y C' => exact h_w1 ℓ sn ⟨.localHole y C', hr'⟩
       | anonHole u' C' =>
         by_cases huu : u' = u
         · subst u'; simp only [Ω', SymHole.read?, SymState.getAnon?_setAnon_self] at hr'; cases h with
           | localHole x C => simp only [SymHole.read?] at hread; cases hx : Ω.getLocal? x <;> simp [hx] at hread; rename_i sl; cases sl <;> simp at hread; exact ⟨.localHole x (C.comp C'), by simpa [SymHole.read?, hx, SymValCtx.extract?_comp, hread] using hr'⟩
           | anonHole u₀ C => simp only [SymHole.read?] at hread; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread; exact ⟨.anonHole u₀ (C.comp C'), by simpa [SymHole.read?, hu₀, SymValCtx.extract?_comp, hread] using hr'⟩
         · exact h_w1 ℓ sn ⟨.anonHole u' C', by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr'⟩,
     fun ℓ ⟨h', ty', hr'⟩ => by
       cases h' with
       | localHole y C' => let ⟨h₀, hr₀⟩ := h_m1 ℓ ty' ⟨.localHole y C', hr'⟩; exact ⟨h₀, ty', hr₀⟩
       | anonHole u' C' =>
         by_cases huu : u' = u
         · subst u'; simp only [Ω', SymHole.read?, SymState.getAnon?_setAnon_self] at hr'; cases h with
           | localHole x C => simp only [SymHole.read?] at hread; cases hx : Ω.getLocal? x <;> simp [hx] at hread; rename_i sl; cases sl <;> simp at hread; exact ⟨.localHole x (C.comp C'), ty', by simpa [SymHole.read?, hx, SymValCtx.extract?_comp, hread] using hr'⟩
           | anonHole u₀ C => simp only [SymHole.read?] at hread; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hread; exact ⟨.anonHole u₀ (C.comp C'), ty', by simpa [SymHole.read?, hu₀, SymValCtx.extract?_comp, hread] using hr'⟩
         · let ⟨h₀, hr₀⟩ := h_m1 ℓ ty' ⟨.anonHole u' C', by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hr'⟩; exact ⟨h₀, ty', hr₀⟩⟩
  have ⟨hshr_fwd, hhost_mut_sub⟩ := hread_back_sub hshr_1 hmut_1
  have hhost_shr_iff : ∀ ℓ sn, (∃ h' : SymHole, h'.read? Ω' = some (.loanShr ℓ sn)) ↔ ∃ h' : SymHole, h'.read? Ω = some (.loanShr ℓ sn) := fun ℓ sn =>
    ⟨hshr_fwd ℓ sn, fun hw => by
      rcases hshr_2 ℓ sn hw with ⟨h', hr'⟩ | ⟨C_in, hin⟩
      · cases h' with
        | localHole y C' => exact ⟨.localHole y C', hr'⟩
        | anonHole u' C' =>
          have hne : u' ≠ u := fun he => by subst he; simp [SymHole.read?, hget_u_old] at hr'
          exact ⟨.anonHole u' C', by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm hne)] using hr'⟩
      · exact ⟨.anonHole u C_in, by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_self] using hin⟩⟩
  have hshr_iff : ∀ ℓ_r, SymStateContainsBorrowShr Ω' ℓ_r ↔ SymStateContainsBorrowShr Ω ℓ_r := fun ℓ_r =>
    ⟨fun hc => hc.elim (fun h1 => ((hshr_leaf_sub ℓ_r) (Or.inl h1)).imp id Or.inl) (fun hc => hc.elim (fun h2 => ((hshr_leaf_sub ℓ_r) (Or.inr h2)).imp id Or.inl) (fun h3 => Or.inr (Or.inr (habs₁ ▸ h3)))),
     fun hc => by
       rcases hc with ⟨y, w, hy, hb⟩ | ⟨u', w, hu', hb⟩ | h3
       · cases h with
         | anonHole u₀ C =>
           have hwr0 := hwrite; simp only [SymHole.write?] at hwr0; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hwr0
           rcases hwr0 with ⟨_, rfl⟩; exact Or.inl ⟨y, w, hy, hb⟩
         | localHole x C =>
           by_cases hyx : y = x
           · subst hyx; simp only [SymHole.read?, hy] at hread; have hplug := SymValCtx.extract?_eq_some_iff.mp hread
             rcases srj_plug_pred_split (w₁ := v) (w₂ := .bot ty) (.borrowShrLeaf ℓ_r) C hnotInShr (hplug ▸ hb) with hv_b | hb_b
             · exact Or.inr (Or.inl ⟨u, v, SymState.getAnon?_setAnon_self .., hv_b⟩)
             · have hwr0 := hwrite; simp only [SymHole.write?, hy, hread, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hwr0; subst hwr0; exact Or.inl ⟨y, C.plug (.bot ty), SymState.getLocal?_setLocal_self .., hb_b⟩
           · have hwr0 := hwrite; simp only [SymHole.write?] at hwr0; cases hx : Ω.getLocal? x <;> simp [hx] at hwr0; rename_i sl; cases sl <;> simp at hwr0; rcases hwr0 with ⟨_, rfl⟩; exact Or.inl ⟨y, w, by simpa [Ω', SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hy, hb⟩
       · cases h with
         | localHole x C =>
           have hwr0 := hwrite; simp only [SymHole.write?] at hwr0; cases hx : Ω.getLocal? x <;> simp [hx] at hwr0; rename_i sl; cases sl <;> simp at hwr0
           rcases hwr0 with ⟨_, rfl⟩
           have hne : u' ≠ u := fun he => by subst he; rw [hfresh] at hu'; cases hu'
           exact Or.inr (Or.inl ⟨u', w, by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm hne)] using hu', hb⟩)
         | anonHole u₀ C =>
           have hne : u' ≠ u := fun he => by subst he; rw [hfresh] at hu'; cases hu'
           by_cases huu : u' = u₀
           · subst huu; simp only [SymHole.read?, hu'] at hread; have hplug := SymValCtx.extract?_eq_some_iff.mp hread
             rcases srj_plug_pred_split (w₁ := v) (w₂ := .bot ty) (.borrowShrLeaf ℓ_r) C hnotInShr (hplug ▸ hb) with hv_b | hb_b
             · exact Or.inr (Or.inl ⟨u, v, SymState.getAnon?_setAnon_self .., hv_b⟩)
             · have hwr0 := hwrite; simp only [SymHole.write?, hu', hread, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hwr0; subst hwr0; exact Or.inr (Or.inl ⟨u', C.plug (.bot ty), by rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hne)]; exact SymState.getAnon?_setAnon_self .., hb_b⟩)
           · have hwr0 := hwrite; simp only [SymHole.write?] at hwr0; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hwr0; rcases hwr0 with ⟨_, rfl⟩; exact Or.inr (Or.inl ⟨u', w, by rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hne), SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)]; exact hu', hb⟩)
       · exact Or.inr (Or.inr (habs₁ ▸ h3))⟩
  have hfind_tr : ∀ ℓ t_loan snap, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true → t_loan.read? Ω = some (.loanShr ℓ snap) →
      ∃ t_loan', findLoanShr? Ω' ℓ = some t_loan' ∧ t_loan'.isHoleTarget = true ∧ t_loan'.read? Ω' = some (.loanShr ℓ snap) := fun ℓ t_loan snap _ ht hr => by
    obtain ⟨t₀, ht₀, hr₀⟩ : ∃ t₀ : SymReadTarget, t₀.isHoleTarget = true ∧ t₀.read? Ω' = some (.loanShr ℓ snap) := by
      cases t_loan with
      | symHole h => obtain ⟨h', hr'⟩ := (hhost_shr_iff ℓ snap).mpr ⟨h, hr⟩; exact ⟨.symHole h', rfl, hr'⟩
      | absHole aid idx C => exact ⟨.absHole aid idx C, rfl, by simpa only [Ω', SymState.setAnon, SymReadTarget.read?, SymState.findAbs?, habs₁] using hr⟩
      | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht
    exact srj_findLoanShr?_of_hole_read hwf'.partialWF ht₀ hr₀
  cases h with
  | anonHole u₀ C =>
    have hwr0 := hwrite; simp only [SymHole.write?] at hwr0; cases hu₀ : Ω.getAnon? u₀ <;> simp [hu₀] at hwr0; rename_i v_old
    rcases hwr0 with ⟨hex, rfl⟩; obtain ⟨v_mid, hv_mid⟩ := Option.isSome_iff_exists.mp hex
    have hfold : C.plug v_mid = v_old := (SymValCtx.extract?_eq_some_iff.mp hv_mid).symm
    simp only [SymHole.read?, hu₀, hv_mid, Option.some.injEq] at hread; subst hread; have hns_C : C.insideLoanShr = false := hnotInShr
    have hne_u : u ≠ u₀ := fun he => by subst he; rw [hfresh] at hu₀; cases hu₀
    have halive' := halive_anon u₀ C rfl
    let F_u := (wit.F_anon u₀).atCtx C; let F_anon' : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then F_u else wit.F_anon w
    obtain ⟨hsum_eq, hres_eq, hsb_le⟩ := srj_moveToAnon_anonHole_sums sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs wit.complSyms ty hu₀ hfold hns_C hget_u_old
    have hlmut_loc : ∀ ℓ τ₂ y w, loanMutEraseTyCompat Ω ℓ τ₂ = true → Ω'.getLocal? y = some (.live w) → valLoanMutCompat ℓ τ₂ w = true := fun ℓ τ₂ y w hc hy => by
      simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc
      exact hc.1.1 (y, .live w) ((Ω.getLocal?_eq_some_iff_mem_toList y (.live w)).mp hy)
    have hlmut_an : ∀ ℓ τ₂ u' w, loanMutEraseTyCompat Ω ℓ τ₂ = true → Ω'.getAnon? u' = some w → valLoanMutCompat ℓ τ₂ w = true := fun ℓ τ₂ u' w hc hu' => by
      simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc
      by_cases huu : u' = u
      · subst u'; simp only [Ω', SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
        exact srj_valLoanMutCompat_plug C v_mid (hfold ▸ hc.1.2 (u₀, v_old) ((Ω.getAnon?_eq_some_iff_mem_toList u₀ v_old).mp hu₀))
      · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; by_cases hu0 : u' = u₀
        · subst u'; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          exact srj_plug_valLoanMutCompat_pres C hns_C (hfold ▸ hc.1.2 (u₀, v_old) ((Ω.getAnon?_eq_some_iff_mem_toList u₀ v_old).mp hu₀))
        · exact hc.1.2 (u', w) ((Ω.getAnon?_eq_some_iff_mem_toList u' w).mp (by simpa [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hu0)] using hu'))
    have hclose_an : ∀ (τ_u0 τ_sub : SymTy) (app_u : Option TyApp) (v_sub : LLBCVal)
        (repl : LLBCVal → LLBCVal) (llbcAnon₁ llbcAnon' : LLBC.Unnamed → LLBCVal),
        (llbcAnon₁ = fun w => if w = u₀ then repl .bot else wit.llbcAnon w) →
        (llbcAnon' = fun w => if w = u then v_sub else llbcAnon₁ w) →
        SrjAnonCtxShape sc.env wit.L wit.S C τ_u0 (wit.llbcAnon u₀) τ_sub v_sub repl →
        ⊢@{IProp GF}
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω' ∗
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt (fun w => if w = u then some τ_sub else wit.anonTy? w) F_anon' llbcAnon' Ω' ∗
        OwnAnonPolyVals sc.env γt (fun w => if w = u then some τ_sub else wit.anonTy? w) (fun w => if w = u then app_u else wit.anonApp? w) llbcAnon' Ω' ∗
        AnonMutPayloads sc.env sc.ctx sc.bridge wit.L γt wit.slotRes wit.U sc.opaqueAdts sc.sglobSig (fun w => if w = u then some τ_sub else wit.anonTy? w) wit.placePin Ω' env_exec (fun w => if w = u then app_u else wit.anonApp? w) llbcAnon' -∗
        CharonStateRestNoSlotsP2 sc γt fr Ω env_exec wit extPin -∗
        Ψ env_exec -∗
        LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) iprop(∃ env', CharonStateInterp sc γt γf fr Ω' env' extPin ∗ Ψ env') := by
      intro τ_u0 τ_sub app_u v_sub repl llbcAnon₁ llbcAnon' hll1_eq hll'_eq hsh
      have hbdp_upd : BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc wit.llbcAnon Ω ⊢@{IProp GF}
          BoxDerefPtrCoherence sc.env fr sc.localPty? wit.llbcLoc llbcAnon' Ω' :=
        BoxDerefPtrCoherence_of_preserve sc.env sc.localPty? halive'
          (fun bp hm => by
            simp only [Ω', SymState.allBoxDerefPtrPlaces, SymState.setAnon, List.mem_append, List.mem_flatMap] at hm ⊢
            rcases hm with ⟨⟨x, s⟩, hx, hbp⟩ | ⟨⟨w, vw⟩, hw, hbp⟩
            · exact Or.inl ⟨(x, s), hx, hbp⟩
            · have hw' := (((Ω.setAnon u₀ (C.plug (.bot ty))).setAnon u v_mid).getAnon?_eq_some_iff_mem_toList w vw).mpr hw
              by_cases hwu : w = u
              · subst hwu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hw'; subst hw'
                exact Or.inr ⟨(u₀, v_old), (Ω.getAnon?_eq_some_iff_mem_toList u₀ v_old).mp hu₀, hfold ▸ srj_boxDerefPtrPlacesInVal_plug_mem C v_mid bp hbp⟩
              · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hwu)] at hw'
                rcases allBoxDerefPtrPlaces_write?_sub hwrite bp
                    (by simp only [SymState.allBoxDerefPtrPlaces, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨(w, vw), ((Ω.setAnon u₀ (C.plug (.bot ty))).getAnon?_eq_some_iff_mem_toList w vw).mp hw', hbp⟩) with hb | ho
                · simp [boxDerefPtrPlacesInVal] at hb
                · simpa [SymState.allBoxDerefPtrPlaces] using ho)
          (fun bp hb inner p_heap inner_v hm hres hread hll hraw => by
            have hloc : hb.isLocal = true := hres.isLocal
            have hres' := srj_resolvePlace_of_local_read (Ω' := Ω') (fun h₀ w hl hr => by cases h₀; { exact hr }; simp [SymHole.isLocal] at hl) hres
            have hread' : hb.read? Ω' = some (.box inner) := by cases hb; { exact hread }; simp [SymHole.isLocal] at hloc
            have hll' : holeLLBCVal? wit.llbcLoc llbcAnon' hb = some (.box p_heap inner_v) := by cases hb; { exact hll }; simp [SymHole.isLocal] at hloc
            refine ⟨inner, inner_v, hres', hread', hll', fun h_src it hs' => ?_, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ hhb => absurd hloc (by subst hhb; simp [SymHole.isLocal])⟩
            cases h_src with | localHole y C' => exact hraw (.localHole y C') it hs' | anonHole u' C' =>
              by_cases huu : u' = u
              · subst u'; simp only [Ω', SymHole.read?, SymState.getAnon?_setAnon_self] at hs'
                have hraw₀ := hraw (.anonHole u₀ (C.comp C')) it (by simpa [SymHole.read?, hu₀, SymValCtx.extract?_comp, ← hfold] using hs')
                simp only [holeLLBCVal?, srj_symValCtxLLBC?_comp, Option.bind_eq_some_iff] at hraw₀
                rcases hraw₀ with ⟨w_sub, hw_sub, hraw_w⟩
                simpa [holeLLBCVal?, hll'_eq, ↓reduceIte, srj_symValCtxLLBC?_eq_of_anonCtxShape hsh hw_sub] using hraw_w
              · by_cases hu0 : u' = u₀
                · subst u'; simp only [Ω', SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu), SymState.getAnon?_setAnon_self] at hs'
                  obtain ⟨C'₀, hdisj, hsame_ll⟩ := (srj_plug_extract?_disjoint (v_hole := v_mid)
                    (fun C₀ w hns₀ h0 => by cases C₀ <;> simp_all [SymValCtx.insideLoanShr, SymValCtx.plug]) C C' hns_C).1 hs'
                  have hll_raw : holeLLBCVal? wit.llbcLoc llbcAnon' (.anonHole u₀ C') = holeLLBCVal? wit.llbcLoc wit.llbcAnon (.anonHole u₀ C'₀) := by
                    simp only [holeLLBCVal?, hll'_eq, hll1_eq, huu, ↓reduceIte]; rw [hsame_ll]
                    exact (srj_symValCtxLLBC?_disjoint_repl_anon sc.env wit.L wit.S C' hsh hns_C).1 (.boxDerefPtr bp it) rfl hs'
                  rw [hll_raw]
                  exact hraw (.anonHole u₀ C'₀) it (by dsimp only [SymHole.read?]; rw [hu₀, ← hfold]; exact hdisj)
                · simpa [holeLLBCVal?, hll'_eq, hll1_eq, huu, hu0] using hraw (.anonHole u' C') it (by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu), SymState.getAnon?_setAnon_ne _ _ (Ne.symm hu0)] using hs'))
      have hclose := srj_no_slots_update_withExtPin sc γt γf fr Ω Ω' env_exec wit
        (fun w => if w = u then some τ_sub else wit.anonTy? w)
        (fun w => if w = u then app_u else wit.anonApp? w)
        wit.F_loc F_anon' wit.llbcLoc llbcAnon' hwf' rfl habs₁ hsym_sub hsymb_sub
        hshr_leaf_sub hshr_ty_sub hres_ty_sub hhost_shr_iff hhost_mut_sub hshr_iff
        hsb_has_sub hsb_Ω_sub hsym_mem_sub hlmut_sub hall_loans_sub hext_mut_sub hlmut_loc hlmut_an
        hpin_sub hsb_le hsum_eq hres_eq hbdp_upd
        (fun σ τ =>
          have hnot_sb : ∀ (C₀ : SymValCtx) (w : SymVal), C₀.insideLoanShr = false → (C₀ = .hole → w = .bot ty) → C₀.plug w ≠ .symB σ τ :=
            fun C₀ w _ h0 => by cases C₀ <;> simp_all [SymValCtx.plug]
          ⟨fun h₀ hr₀ => by
            cases h₀ with
            | localHole y C' => exact ⟨.localHole y C', hr₀⟩
            | anonHole u' C' =>
              have hne : u' ≠ u := fun he => by subst he; simp [SymHole.read?, hfresh] at hr₀
              by_cases hu0 : u' = u₀
              · subst u'; simp only [SymHole.read?, hu₀, ← hfold] at hr₀
                rcases (srj_plug_extract?_disjoint (v_hole := v_mid) hnot_sb C C' hns_C).2 hr₀ with ⟨C'₁, hd, _⟩ | ⟨C_in, hin⟩
                · exact ⟨.anonHole u₀ C'₁, by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_ne _ _ hne_u, SymState.getAnon?_setAnon_self] using hd⟩
                · exact ⟨.anonHole u C_in, by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_self] using hin⟩
              · exact ⟨.anonHole u' C', by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm hne), SymState.getAnon?_setAnon_ne _ _ (Ne.symm hu0)] using hr₀⟩,
           fun h' hr' => by
            cases h' with
            | localHole y C' => exact ⟨.localHole y C', hr', fun _ h => h⟩
            | anonHole u' C' =>
              by_cases huu : u' = u
              · subst u'; simp only [Ω', SymHole.read?, SymState.getAnon?_setAnon_self] at hr'
                refine ⟨.anonHole u₀ (C.comp C'), by simpa [SymHole.read?, hu₀, SymValCtx.extract?_comp, ← hfold] using hr', fun v_ll hll₀ => ?_⟩
                simp only [holeLLBCVal?, srj_symValCtxLLBC?_comp, Option.bind_eq_some_iff] at hll₀
                rcases hll₀ with ⟨w_sub, hw_sub, hraw_w⟩
                simpa [holeLLBCVal?, hll'_eq, ↓reduceIte, srj_symValCtxLLBC?_eq_of_anonCtxShape hsh hw_sub] using hraw_w
              · by_cases hu0 : u' = u₀
                · subst u'; simp only [Ω', SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu), SymState.getAnon?_setAnon_self] at hr'
                  obtain ⟨C'₀, hd, hsame⟩ := (srj_plug_extract?_disjoint (v_hole := v_mid) hnot_sb C C' hns_C).1 hr'
                  refine ⟨.anonHole u₀ C'₀, by dsimp only [SymHole.read?]; rw [hu₀, ← hfold]; exact hd, fun v_ll hll₀ => ?_⟩
                  simpa only [holeLLBCVal?, hll'_eq, hll1_eq, huu, ↓reduceIte, (srj_symValCtxLLBC?_disjoint_repl_anon sc.env wit.L wit.S C' hsh hns_C).1 (.symB σ τ) rfl hr', ← hsame] using hll₀
                · exact ⟨.anonHole u' C', by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu), SymState.getAnon?_setAnon_ne _ _ (Ne.symm hu0)] using hr',
                  fun v_ll hll₀ => by simpa [holeLLBCVal?, hll'_eq, hll1_eq, huu, hu0] using hll₀⟩⟩)
        extPin
        (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)
      iintro ⟨Hloc', Han', Hpoly', HanMut'⟩ Hno Hψ
      ihave Hno' := hclose $$ Hno
      icases Hno' $$ [Hloc' Han' Hpoly' HanMut'] with ⟨%wit', Hbody'⟩
      · iframe Hloc' Han' Hpoly' HanMut'
      · iapply LUpd_intro; iexists env_exec; isplitr [Hψ]; · { iapply (CharonStateInterp_intro wit'); iexact Hbody' }; iexact Hψ
    icases (srj_body_split_slots sc γt γf fr Ω env_exec wit extPin) $$ Hbody with ⟨Hloc, Han, Hpoly, HanMut, Hno⟩
    have hloc_an' : OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω =
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω' := by
      unfold OwnLocalSlots; rfl
    irevert Hloc; rw [hloc_an']; iintro Hloc
    cases ht_app : wit.anonApp? u₀ with
    | none =>
      icases (srj_moveToAnon_anonHole_none_slots sc γt Ω env_exec wit ty hfresh hu₀ hfold hnotInBor hns_C hne_u ht_app hget_u_old hfind_tr) $$ [Han Hpoly HanMut] with
        ⟨%τ_u0, %τ_sub, %v_sub, %repl, %hsh, Han', Hpoly', HanMut'⟩
      · iframe Han Hpoly HanMut
      iapply (hclose_an τ_u0 τ_sub none v_sub repl _ _ rfl rfl hsh) $$ [Hloc Han' Hpoly' HanMut'] [Hno] [Hψ]
      · iframe Hloc Han' Hpoly' HanMut'
      · iexact Hno
      · iexact Hψ
    | some t_u0 =>
      by_cases hC : C = .hole
      · subst hC
        icases (srj_moveToAnon_anonHole_some_hole_slots sc γt Ω env_exec wit ty hfresh hu₀ hfold hne_u ht_app hwrite hget_u_old hfind_tr) $$ [Han Hpoly HanMut] with
          ⟨%τ_u0, Han', Hpoly', HanMut'⟩
        · iframe Han Hpoly HanMut
        iapply (hclose_an τ_u0 τ_u0 (some t_u0) (wit.llbcAnon u₀) id (fun w => if w = u₀ then .bot else wit.llbcAnon w) _ rfl rfl (.ofShape (.hole τ_u0 (wit.llbcAnon u₀)))) $$ [Hloc Han' Hpoly' HanMut'] [Hno] [Hψ]
        · iframe Hloc Han' Hpoly' HanMut'
        · iexact Hno
        · iexact Hψ
      · icases (srj_moveToAnon_anonHole_some_nested_slots sc γt Ω env_exec wit ty hwf hfresh hu₀ hv_mid hfold hC hnotInBor hns_C hne_u ht_app hwrite hget_u_old
          (han_nested u₀ C t_u0 rfl hC ⟨wit, ht_app⟩) hfind_tr) $$ [Han Hpoly HanMut] with
          ⟨%τ_u0, %τ_sub, %v_sub, %repl, %hsh, Han', Hpoly', HanMut'⟩
        · iframe Han Hpoly HanMut
        iapply (hclose_an τ_u0 τ_sub none v_sub repl _ _ rfl rfl (.ofShape hsh)) $$ [Hloc Han' Hpoly' HanMut'] [Hno] [Hψ]
        · iframe Hloc Han' Hpoly' HanMut'
        · iexact Hno
        · iexact Hψ
  | localHole x C =>
    have hwr0 := hwrite; simp only [SymHole.write?] at hwr0; cases hx : Ω.getLocal? x <;> simp [hx] at hwr0; rename_i sl; cases sl <;> simp at hwr0; rename_i v_old
    rcases hwr0 with ⟨hex, rfl⟩; obtain ⟨v_mid, hv_mid⟩ := Option.isSome_iff_exists.mp hex
    have hfold : C.plug v_mid = v_old := (SymValCtx.extract?_eq_some_iff.mp hv_mid).symm
    simp only [SymHole.read?, hx, hv_mid, Option.some.injEq] at hread; subst hread; have hns_C : C.insideLoanShr = false := hnotInShr
    icases (srj_body_split_slots sc γt γf fr Ω env_exec wit extPin) $$ Hbody with ⟨Hloc, Han, Hpoly, HanMut, Hno⟩
    ihave Hndg_loc : (⌜x ≠ 1 ∨ sc.dropRoot? = none⌝ ∗ OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? wit.llbcLoc Ω) $$ [Hloc]
    · by_cases hC_ne : C = .hole
      · subst hC_ne
        by_cases hx1 : x = 1
        · subst hx1
          rcases hdrop_move rfl with hnone | ⟨hall, hext⟩
          · isplitr; · { ipureintro; exact Or.inr hnone }; iexact Hloc
          · iapply (srj_ndg_of_localHole sc γt γf fr Ω env_exec wit (by simp [SymHole.read?, hx, hv_mid]) hnotInBor (Or.inr hnotBot)
              (Or.inr (Or.inr ⟨hall, fun cfg hdg => hwf.countingWF.mutCons.extDisjMut cfg.ptrLoan (hext cfg hdg)⟩))); iexact Hloc
        · isplitr; · { ipureintro; exact Or.inl hx1 }; iexact Hloc
      · iapply (srj_ndg_of_localHole sc γt γf fr Ω env_exec wit (v_mid := v_mid) (by simp [SymHole.read?, hx, hv_mid]) hnotInBor (Or.inl hC_ne) (Or.inl hC_ne)); iexact Hloc
    icases Hndg_loc with ⟨%hndg, Hloc⟩
    obtain hlok := hloc_ok x C rfl hndg
    ihave Hext := (hlok.extract wit v_old hx hfold hns_C
      (srj_hasIgnored_false_of_valWF (PartialStateWF_read?_hole hwf.partialWF (h := .localHole x C) (by simp [SymHole.read?, hx, hv_mid])))) $$ Hloc
    iapply (LUpd_bind sc.env.hκ.toInstCtx γt γf) $$ Hext
    iintro ⟨%τ_x, %τ_sub, %app_u, %v_sub, %repl, %⟨hv_eq, hsh⟩, Hloc', Hfrac_mid, Hpoly_u, HanMut_u⟩
    let F_u := (wit.F_loc x).atCtx C; let F_anon' : LLBC.Unnamed → BorShrFracMap := fun w => if w = u then F_u else wit.F_anon w
    let anonTy?' : LLBC.Unnamed → Option SymTy := fun w => if w = u then some τ_sub else wit.anonTy? w
    let anonApp?' : LLBC.Unnamed → Option TyApp := fun w => if w = u then app_u else wit.anonApp? w
    let llbcLoc' : LocalId → LLBCVal := fun y => if y = x then repl .bot else wit.llbcLoc y; let llbcAnon' : LLBC.Unnamed → LLBCVal := fun w => if w = u then v_sub else wit.llbcAnon w
    have han_sl : OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon Ω =
        OwnAnonSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.setLocal x (.live (C.plug (.bot ty)))) := by
      unfold OwnAnonSlots; rfl
    irevert Han; rw [han_sl]; iintro Han
    ihave Han' := (OwnAnonSlots_alloc_ext sc.env wit.L wit.Γ wit.Γ_symB wit.S γt wit.anonTy? wit.F_anon wit.llbcAnon (Ω.setLocal x (.live (C.plug (.bot ty)))) v_mid τ_sub F_u v_sub hget_u_old) $$ Hfrac_mid Han
    have hperm_ins_u := srj_extTreeMap_insert_none_perm ((Ω.setLocal x (.live (C.plug (.bot ty)))).anons) v_mid hget_u_old
    dsimp only [SymState.setLocal] at hperm_ins_u
    obtain ⟨hsum_eq, hres_eq, hsb_le⟩ := srj_moveToAnon_localHole_sums sc.env.krate Ω wit.Γ_symB wit.F_loc wit.F_anon wit.F_abs wit.complSyms ty hfresh hx hfold hns_C hget_u_old
    ihave Hpoly' : OwnAnonPolyVals sc.env γt anonTy?' anonApp?' llbcAnon' Ω' $$ [Hpoly_u Hpoly]
    · unfold OwnAnonPolyVals; dsimp only [Ω', SymState.setAnon, SymState.setLocal]
      iapply (BigSepL.bigSepL_perm hperm_ins_u).2; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
      isplitl [Hpoly_u]; · iexact Hpoly_u
      iapply (BigSepL.bigSepL_mono (Φ := fun _ p => OwnAnonPolySlot sc.env γt wit.anonTy? wit.anonApp? wit.llbcAnon p.1 p.2) fun {_} {p} hm => by
        rcases p with ⟨w, vw⟩; dsimp only
        have hw_get := (Ω.getAnon?_eq_some_iff_mem_toList w vw).mpr (List.mem_of_getElem? hm)
        have hne : w ≠ u := fun he => by subst he; rw [hfresh] at hw_get; cases hw_get
        rw [OwnAnonPolySlot_congr_ctx sc.env γt w vw (show anonTy?' w = wit.anonTy? w by simp [anonTy?', hne]) (show anonApp?' w = wit.anonApp? w by simp [anonApp?', hne]) (show llbcAnon' w = wit.llbcAnon w by simp [llbcAnon', hne])])
      iexact Hpoly
    ihave HanMut' := (srj_anonMutPayloads_moveToAnon sc wit.L γt wit.slotRes wit.U wit.anonTy? anonTy?' wit.placePin wit.anonApp? anonApp?' env_exec
      (llbcAnon := wit.llbcAnon) (llbcAnon' := llbcAnon')
      hfresh hwrite rfl (fun w hne => by simp [anonTy?', hne]) (fun w hne => by simp [anonApp?', hne])
      (fun w hne _ => by simp [llbcAnon', hne]) hstat₁ hfind_tr (fun _ _ _ h0 => by cases h0)) $$ [HanMut HanMut_u]
    · iframe HanMut HanMut_u
    have hclose := srj_no_slots_update_withExtPin sc γt γf fr Ω Ω' env_exec wit anonTy?' anonApp?' wit.F_loc F_anon' llbcLoc' llbcAnon' hwf' rfl habs₁
      hsym_sub hsymb_sub hshr_leaf_sub hshr_ty_sub hres_ty_sub hhost_shr_iff hhost_mut_sub hshr_iff
      hsb_has_sub hsb_Ω_sub hsym_mem_sub hlmut_sub hall_loans_sub hext_mut_sub
      (fun ℓ τ₂ y w hc hy => by
        change (Ω.setLocal x (.live (C.plug (.bot ty)))).getLocal? y = some (.live w) at hy
        simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc
        by_cases hyx : y = x
        · subst y; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy; exact srj_plug_valLoanMutCompat_pres C hns_C (hfold ▸ hc.1.1 (x, .live v_old) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v_old)).mp hx))
        · exact hc.1.1 (y, .live w) ((Ω.getLocal?_eq_some_iff_mem_toList y (.live w)).mp (by simpa [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hy)))
      (fun ℓ τ₂ u' w hc hu' => by
        simp only [loanMutEraseTyCompat, Bool.and_eq_true, List.all_eq_true] at hc
        by_cases huu : u' = u
        · subst u'; simp only [Ω', SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact srj_valLoanMutCompat_plug C v_mid (hfold ▸ hc.1.1 (x, .live v_old) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v_old)).mp hx))
        · exact hc.1.2 (u', w) ((Ω.getAnon?_eq_some_iff_mem_toList u' w).mp (by simpa [Ω', SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] using hu')))
      hpin_sub hsb_le hsum_eq hres_eq
      (srj_boxDerefPtrCoherence_localHole_bot_or_move sc.env wit.L wit.S sc.localPty? hx hfold hns_C hlok.bdp.alive'
        (fun y hne => by simp [llbcLoc', hne]) (fun _ => ⟨τ_x, τ_sub, repl, hsh, by simp [llbcLoc']⟩)
        (Or.inr ⟨u, hfresh, rfl, hv_eq, (fun _ => ⟨τ_x, τ_sub, repl, hsh⟩), rfl⟩))
      (fun σ τ =>
        have hnot_sb : ∀ (C₀ : SymValCtx) (w : SymVal), C₀.insideLoanShr = false → (C₀ = .hole → w = .bot ty) → C₀.plug w ≠ .symB σ τ :=
          fun C₀ w _ h0 => by cases C₀ <;> simp_all [SymValCtx.plug]
        ⟨fun h₀ hr₀ => by
          cases h₀ with
          | anonHole w C' =>
            have hne : w ≠ u := fun he => by subst he; simp [SymHole.read?, hfresh] at hr₀
            exact ⟨.anonHole w C', by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm hne)] using hr₀⟩
          | localHole y C' =>
            by_cases hyx : y = x
            · subst y; simp only [SymHole.read?, hx, ← hfold] at hr₀
              rcases (srj_plug_extract?_disjoint (v_hole := v_mid) hnot_sb C C' hns_C).2 hr₀ with ⟨C'₁, hd, _⟩ | ⟨C_in, hin⟩
              · exact ⟨.localHole x C'₁, by simpa [Ω', SymHole.read?, SymState.setAnon, SymState.getLocal?_setLocal_self] using hd⟩
              · exact ⟨.anonHole u C_in, by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_self] using hin⟩
            · exact ⟨.localHole y C', by simpa [Ω', SymHole.read?, SymState.setAnon, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr₀⟩,
         fun h' hr' => by
          cases h' with
          | localHole y C' =>
            by_cases hyx : y = x
            · subst y; simp only [Ω', SymHole.read?, SymState.setAnon, SymState.getLocal?_setLocal_self] at hr'
              obtain ⟨C'₀, hd, hsame⟩ := (srj_plug_extract?_disjoint (v_hole := v_mid) hnot_sb C C' hns_C).1 hr'
              refine ⟨.localHole x C'₀, by dsimp only [SymHole.read?]; rw [hx, ← hfold]; exact hd, fun v_ll hll₀ => ?_⟩
              simpa only [holeLLBCVal?, llbcLoc', ↓reduceIte, (srj_symValCtxLLBC?_disjoint_repl sc.env wit.L wit.S C' hsh hns_C).1 (.symB σ τ) rfl hr', ← hsame] using hll₀
            · exact ⟨.localHole y C', by simpa [Ω', SymHole.read?, SymState.setAnon, SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] using hr',
              fun v_ll hll₀ => by simpa [holeLLBCVal?, llbcLoc', hyx] using hll₀⟩
          | anonHole w C' =>
            by_cases hwu : w = u
            · subst w; simp only [Ω', SymHole.read?, SymState.getAnon?_setAnon_self] at hr'
              refine ⟨.localHole x (C.comp C'), by simpa [SymHole.read?, hx, SymValCtx.extract?_comp, ← hfold, SymValCtx.extract?_plug] using hr', fun v_ll hll₀ => ?_⟩
              rw [holeLLBCVal?, srj_symValCtxLLBC?_comp, (symValCtxLLBC?_of_ownValCtxShape hsh).1, Option.bind_some] at hll₀
              simpa [holeLLBCVal?, llbcAnon'] using hll₀
            · exact ⟨.anonHole w C', by simpa [Ω', SymHole.read?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm hwu)] using hr',
              fun v_ll hll₀ => by simpa [holeLLBCVal?, llbcAnon', hwu] using hll₀⟩⟩)
      extPin (hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)
    have hloc_fin : OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' (Ω.setLocal x (.live (C.plug (.bot ty)))) =
        OwnLocalSlots sc.env wit.L wit.Γ wit.Γ_symB wit.S γt γf fr sc.localTy? sc.localPty? sc.argCount wit.F_loc sc.dropRoot? llbcLoc' Ω' := by
      unfold OwnLocalSlots; rfl
    irevert Hloc'; rw [hloc_fin]; iintro Hloc'
    ihave Hno' := hclose $$ Hno
    icases Hno' $$ [Hloc' Han' Hpoly' HanMut'] with ⟨%wit', Hbody''⟩
    · iframe Hloc' Han' Hpoly' HanMut'
    · iapply LUpd_intro; iexists env_exec; isplitr [Hψ]; · { iapply (CharonStateInterp_intro wit'); iexact Hbody'' }; iexact Hψ

theorem CharonStateInterp_moveToAnon
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) {h : SymHole} {v : SymVal} {u : LLBC.Unnamed} {ty : SymTy}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hread : h.read? Ω = some v) (hnoOut : v.hasOuterLoan = false) (hnotBot : v.isBot = false)
    (hnotInBor : h.insideBorrowMut = false) (hnotInShr : h.insideLoanShr = false)
    (hfresh : Ω.AnonFresh u) (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true) (hwrite : h.write? Ω (.bot ty) = some Ω₁)
    (hdrop_move : h = .localHole 1 .hole →
      sc.dropRoot? = none ∨ ((mutBorrowsInVal v).all Ω.hasLoanMut = true ∧ ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans))
    (hloc_ok : ∀ x C, h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) → LocalHoleMovePayloadOk sc γt γf fr Ω Ω₁ env_exec x C v u ty)
    (halive_anon : ∀ u₀ C, h = .anonHole u₀ C → (Ω₁.setAnon u v).boxDerefPtrsAlive)
    (han_nested : ∀ u₀ C t_u0, h = .anonHole u₀ C → C ≠ .hole →
      (∃ wit : CharonStateWit sc γt Ω env_exec, wit.anonApp? u₀ = some t_u0) →
      ∀ τ_u0, AnonModeBWeakenDeinitOk sc C τ_u0 t_u0 ∧ v.hasNoLoans = true ∧ ∀ ℓ, v.containsBorrowMut ℓ = false) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) iprop(∃ env', CharonStateInterp sc γt γf fr (Ω₁.setAnon u v) env' ∗ Ψ env') :=
  CharonStateInterp_moveToAnon_withExtPin sc γt γf fr Ω Ω₁ env_exec hread hnoOut hnotBot hnotInBor hnotInShr
    hfresh hty hwrite hdrop_move hloc_ok halive_anon han_nested (fun _ _ _ _ _ _ _ _ _ _ => True)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial)

end PureStateRelJoinSoundP2

/-! ## Section 2: `substSymB` & `substLoan` Soundness (`withExtPin`) -/

section SubstStepSoundP2

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Full `wpWith`-coupled `{extPin}`-preserving soundness of `StateRelStepWithEnv.substSymB`,
    wrapping zero-unfold `CharonStateInterp_substSymB_withExtPin` (`copySymBindings`). -/
theorem CharonStateInterp_substSymB_step_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {σ_new σ_old : SymId} {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hbound : Ω.containsSymB σ_old) (hfresh : Ω.SymFresh σ_new) (hvalid : Ω.ValidSubstSymB σ_old)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extShrRetired,
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extShrRetired →
      extPin (Ω.substSymB σ_new σ_old) L S (slotRes.precomp (BackSlotKey.swapSym σ_new σ_old))
        U edges ectx F_abs shrReqs extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (pure ((env_exec.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old)) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx, NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω.substSymB σ_new σ_old) env' extPin ∗ Ψ env' := by
  iintro Hinterp Hpool Hwp; irevert Hwp
  rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
  icases (CharonStateInterp_stateWF sc γt γf fr Ω env_exec extPin) $$ Hinterp with ⟨%hwf, Hinterp⟩
  have hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substSymB σ_new σ_old) :=
    hwf.stateRelStep (.substSymB hbound hfresh hvalid)
  imodintro; iexists ((env_exec.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old)
  iframe Hpool Hψ
  iapply (CharonStateInterp_substSymB_withExtPin sc γt γf fr Ω env_exec hfresh hwf' extPin hExtPin)
  iexact Hinterp

theorem CharonStateInterp_substSymB_step
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx)
    {σ_new σ_old : SymId} {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hbound : Ω.containsSymB σ_old) (hfresh : Ω.SymFresh σ_new) (hvalid : Ω.ValidSubstSymB σ_old) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (pure ((env_exec.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old)) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx, NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω.substSymB σ_new σ_old) env' ∗ Ψ env' :=
  CharonStateInterp_substSymB_step_withExtPin sc γt γf fr Ω env_exec hbound hfresh hvalid
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ _ _ _ _ _ _ => trivial)

/-- Full `wpWith`-coupled `{extPin}`-preserving soundness of `StateRelStepWithEnv.substLoan`,
    discharging `ℓ_new ∉ sc.ext.mutLoans` automatically via `hwf.countingWF.mutCons.loanFresh_not_mem_extLoans`. -/
theorem CharonStateInterp_substLoan_step_withExtPin
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ_new ℓ_old : LLBC.Loan}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hfresh : Ω.LoanFresh ℓ_new) (hvalid : Ω.ValidSubstLoan ℓ_old) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → StateWF krate sc.opaqueAdts sc.ext Ω → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin_evac : ∀ (wit : CharonStateWit sc γt Ω env_exec) (L' : LLBC.Loan → LLBC.Loan),
      (∀ ℓ, (ℓ ∈ Ω.allLoans ∨ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans ∨
          (∃ x ∈ wit.extShrRetired, ℓ = x.1 ∨ ℓ = x.2.1)) → L' ℓ = wit.L ℓ) →
      extPin Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
      extPin Ω L' wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired)
    (hExtPin_subst : ∀ (wit₀ : CharonStateWit sc γt Ω env_exec)
        (slotRes' : SlotResMap sc.ctx GF) (ectx' : EdgeResCtx sc.ctx GF),
      StateWF krate sc.opaqueAdts sc.ext Ω →
      let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
      let L' : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then wit₀.L ℓ_old else wit₀.L ℓ
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => (wit₀.F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid => (wit₀.shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)
      (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (ren ℓ)) = wit₀.slotRes (.loan ℓ)) →
      (∀ σ r, slotRes' (.proj σ r) = wit₀.slotRes (.proj σ r)) →
      ectx'.edgeRes = wit₀.ectx.edgeRes → ectx'.consumers = wit₀.ectx.consumers →
      extPin Ω wit₀.L wit₀.S wit₀.slotRes wit₀.U wit₀.edges wit₀.ectx wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired →
      extPin (Ω.substLoan ℓ_new ℓ_old) L' wit₀.S slotRes' wit₀.U wit₀.edges ectx' F_abs' shrReqs' wit₀.extShrRetired) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old)) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx, NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω.substLoan ℓ_new ℓ_old) env' extPin ∗ Ψ env' := by
  iintro Hinterp Hpool Hwp; irevert Hwp; rw [_root_.Aeneas.ITree.wpWith_pure]; iintro Hwp; imod Hwp with Hψ
  icases (CharonStateInterp_stateWF sc γt γf fr Ω env_exec extPin) $$ Hinterp with ⟨%hwf, Hinterp⟩
  have hwf' : StateWF krate sc.opaqueAdts sc.ext (Ω.substLoan ℓ_new ℓ_old) :=
    hwf.stateRelStep (.substLoan hfresh hvalid hnotStat)
  have hnot_ext : ℓ_new ∉ sc.ext.mutLoans := hwf.countingWF.mutCons.loanFresh_not_mem_extLoans hfresh
  imodintro; iexists (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old); iframe Hpool Hψ
  iapply (CharonStateInterp_substLoan_withExtPin_rel sc γt γf fr Ω env_exec ℓ_new ℓ_old
    hfresh hnotStat hwf' hnot_ext (fun cfg hdg => hptr_ne cfg hdg hwf) extPin hExtPin_evac
    (fun wit₀ slotRes' ectx' => hExtPin_subst wit₀ slotRes' ectx' hwf))
  iexact Hinterp

theorem CharonStateInterp_substLoan_step
    (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {ℓ_new ℓ_old : LLBC.Loan}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hfresh : Ω.LoanFresh ℓ_new) (hvalid : Ω.ValidSubstLoan ℓ_old) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → StateWF krate sc.opaqueAdts sc.ext Ω → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ NaPool γt (↑unsyncN) -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old)) Ψ -∗
    |={⊤}=> ∃ env' : SymExecEnv sc.ctx, NaPool γt (↑unsyncN) ∗
      CharonStateInterp sc γt γf fr (Ω.substLoan ℓ_new ℓ_old) env' ∗ Ψ env' :=
  CharonStateInterp_substLoan_step_withExtPin sc γt γf fr Ω env_exec hfresh hvalid hnotStat hptr_ne
    (fun _ _ _ _ _ _ _ _ _ _ => True) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)

end SubstStepSoundP2

/-! ## Section 3: $N$-Variant `ExpandSymEnum` Soundness (`M60`, `withExtPin`) -/

section ExpandSymEnumSoundP2

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Pure `StateWF` preservation for all $N$ branches of `ExpandSymEnum` (`M60`). -/
theorem CharonStateInterp_expandSymEnum_branch_stateWF {opaqueAdts : List TypeDeclId} {ext : ExtSigEnv} {Ω : SymState} {t : SymLoanTarget} {tyId : TypeDeclId}
    {σ : SymId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef} {branches : List ExpandEnumBranch}
    (hwf : StateWF krate opaqueAdts ext Ω) (hread : t.read? Ω = some (.sym σ (.adt tyId rs ts cs trs)) ∨ t.read? Ω = some (.symB σ (.adt tyId rs ts cs trs)))
    (hex : ExpandSymEnum krate opaqueAdts Ω t tyId branches) (halign : t.read? Ω = some (.symB σ (.adt tyId rs ts cs trs)) → ExpandSymBAligned Ω t branches) :
    ∀ br ∈ branches, StateWF krate opaqueAdts ext br.state := by
  rcases hread with h_sym | h_symB
  · exact StateWF.expandSymEnum_sym hwf ⟨σ, rs, ts, cs, trs, h_sym⟩ hex
  · exact hwf.expandSymEnum hex (halign h_symB)

/-- Soundness bridge for $N$-variant `SymEval.switchEnumSym` (`ExpandSymEnum`, `M60`, `{extPin}`). -/
structure ExpandSymEnumBridge (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω₁ : SymState) (h_scrut : SymHole) (tyId : TypeDeclId) (σ : SymId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (branches : List ExpandEnumBranch) (env₁ : SymExecEnv sc.ctx) (br : ExpandEnumBranch) (fieldTys : List SymTy) (tup : rightProdType (fieldTys.map sc.ctx.carrier))
    (extPin : CharonExtPinHook T GF sc := fun _ _ _ _ _ _ _ _ _ _ => True) : Prop where
  fieldTys_eq : br.fields.map Prod.snd = fieldTys
  step_sym : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) → ∃ Γ_br : SymValEnv sc.ctx,
    bindSymPairsTyped? sc.ctx br.fields (unpackRightProd sc.ctx fieldTys tup) env₁.vals = some Γ_br ∧
    (CharonStateInterp sc γt γf fr Ω₁ env₁ extPin ⊢@{IProp GF} |={⊤}=> CharonStateInterp sc γt γf fr br.state (env₁.withVals (fun _ => Γ_br)) extPin)
  step_symB : h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) →
    let env₁' := prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) fieldTys tup br.fields env₁
    ∃ Γ_br : SymValEnv sc.ctx, bindSymPairsTyped? sc.ctx br.fields (unpackRightProd sc.ctx fieldTys tup) env₁'.vals = some Γ_br ∧
      (CharonStateInterp sc γt γf fr Ω₁ env₁ extPin ⊢@{IProp GF} |={⊤}=> CharonStateInterp sc γt γf fr br.state (env₁'.withVals (fun _ => Γ_br)) extPin)

/-- $N$-variant `ExpandSymEnum` state-transition soundness for `SymEval.switchEnumSym` (`M60`, `{extPin}`). -/
theorem CharonStateInterp_expandSymEnum_withExtPin (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω₁ : SymState) (h_scrut : SymHole) (tyId : TypeDeclId) (σ : SymId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (branches : List ExpandEnumBranch) (env₁ : SymExecEnv sc.ctx)
    (hread : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨ h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
    (hex : ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId branches)
    (halign : h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) → ExpandSymBAligned Ω₁ (.symHole h_scrut) branches)
    {vid : VariantId} {d : Int} {fieldTys : List SymTy} {tup : rightProdType (fieldTys.map sc.ctx.carrier)} {a_enum : sc.ctx.carrier (.adt tyId rs ts cs trs)} {br : ExpandEnumBranch}
    (_ha : env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum) (_hunpack : sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, d, ⟨fieldTys, tup⟩))
    (hbr_mem : br ∈ branches) (_hbr_disc : br.disc = d) (extPin : CharonExtPinHook T GF sc)
    (hbridge : ExpandSymEnumBridge sc γt γf fr Ω₁ h_scrut tyId σ rs ts cs trs branches env₁ br fieldTys tup extPin) :
    let env₁' := match h_scrut.read? Ω₁ with | some (.symB _ _) => prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) fieldTys tup br.fields env₁ | _ => env₁
    ∃ Γ_br : SymValEnv sc.ctx, bindSymPairsTyped? sc.ctx br.fields (unpackRightProd sc.ctx fieldTys tup) env₁'.vals = some Γ_br ∧
      (CharonStateInterp sc γt γf fr Ω₁ env₁ extPin ⊢@{IProp GF} ⌜StateWF krate sc.opaqueAdts sc.ext br.state⌝ ∗ |={⊤}=> CharonStateInterp sc γt γf fr br.state (env₁'.withVals (fun _ => Γ_br)) extPin) := by
  intro env₁'; have hwf_br : CharonStateInterp sc γt γf fr Ω₁ env₁ extPin ⊢@{IProp GF} ⌜StateWF krate sc.opaqueAdts sc.ext br.state⌝ ∗ CharonStateInterp sc γt γf fr Ω₁ env₁ extPin := by
    iintro H; icases (CharonStateInterp_stateWF sc γt γf fr Ω₁ env₁ extPin) $$ H with ⟨%hwf, H'⟩
    isplitr
    · ipureintro; exact (CharonStateInterp_expandSymEnum_branch_stateWF (t := .symHole h_scrut) hwf hread hex halign) br hbr_mem
    · iexact H'
  rcases hread with h_sym | h_symB
  · obtain ⟨Γ_br, hbind, hstep⟩ := hbridge.step_sym h_sym; have henv'_eq : env₁' = env₁ := by simp [env₁', h_sym]
    refine ⟨Γ_br, henv'_eq ▸ hbind, ?_⟩; iintro H; icases hwf_br $$ H with ⟨%hwf', H'⟩; isplitr; · { ipureintro; exact hwf' }; rw [henv'_eq]; iapply hstep; iexact H'
  · obtain ⟨Γ_br, hbind, hstep⟩ := hbridge.step_symB h_symB; have henv'_eq : env₁' = prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) fieldTys tup br.fields env₁ := by simp [env₁', h_symB]
    refine ⟨Γ_br, henv'_eq ▸ hbind, ?_⟩; iintro H; icases hwf_br $$ H with ⟨%hwf', H'⟩; isplitr; · { ipureintro; exact hwf' }; rw [henv'_eq]; iapply hstep; iexact H'

theorem CharonStateInterp_expandSymEnum (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω₁ : SymState) (h_scrut : SymHole) (tyId : TypeDeclId) (σ : SymId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (branches : List ExpandEnumBranch) (env₁ : SymExecEnv sc.ctx)
    (hread : h_scrut.read? Ω₁ = some (.sym σ (.adt tyId rs ts cs trs)) ∨ h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)))
    (hex : ExpandSymEnum krate sc.opaqueAdts Ω₁ (.symHole h_scrut) tyId branches)
    (halign : h_scrut.read? Ω₁ = some (.symB σ (.adt tyId rs ts cs trs)) → ExpandSymBAligned Ω₁ (.symHole h_scrut) branches)
    {vid : VariantId} {d : Int} {fieldTys : List SymTy} {tup : rightProdType (fieldTys.map sc.ctx.carrier)} {a_enum : sc.ctx.carrier (.adt tyId rs ts cs trs)} {br : ExpandEnumBranch}
    (ha : env₁.vals σ (.adt tyId rs ts cs trs) = some a_enum) (hunpack : sc.ctx.adtCodec.unpackVariant? tyId rs ts cs trs a_enum = some (vid, d, ⟨fieldTys, tup⟩))
    (hbr_mem : br ∈ branches) (hbr_disc : br.disc = d) (hbridge : ExpandSymEnumBridge sc γt γf fr Ω₁ h_scrut tyId σ rs ts cs trs branches env₁ br fieldTys tup) :
    let env₁' := match h_scrut.read? Ω₁ with | some (.symB _ _) => prePackAdtBacks sc.ctx Ω₁.abs σ tyId rs ts cs trs (some br.variantId) fieldTys tup br.fields env₁ | _ => env₁
    ∃ Γ_br : SymValEnv sc.ctx, bindSymPairsTyped? sc.ctx br.fields (unpackRightProd sc.ctx fieldTys tup) env₁'.vals = some Γ_br ∧
      (CharonStateInterp sc γt γf fr Ω₁ env₁ ⊢@{IProp GF} ⌜StateWF krate sc.opaqueAdts sc.ext br.state⌝ ∗ |={⊤}=> CharonStateInterp sc γt γf fr br.state (env₁'.withVals (fun _ => Γ_br))) :=
  CharonStateInterp_expandSymEnum_withExtPin sc γt γf fr Ω₁ h_scrut tyId σ rs ts cs trs branches env₁ hread hex halign
    ha hunpack hbr_mem hbr_disc (fun _ _ _ _ _ _ _ _ _ _ => True) hbridge

end ExpandSymEnumSoundP2

/-! ## Section 4: `StateRelJoinExtPinStable` & Uniform `LUpd1` Leaf Wrappers (`M56`) -/

section Phase2JoinLUpd1Wrappers

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private theorem srj_fupd_to_lupd1_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx)
    (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    (xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx))
    (hfupd :
      CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
      NaPool γt (↑unsyncN) -∗
      Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
      |={⊤}=> ∃ env' : SymExecEnv sc.ctx,
        NaPool γt (↑unsyncN) ∗
        CharonStateInterp sc γt γf fr Ω' env' extHook ∗
        Ψ env') :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  unfold LUpd1 LUpd
  iintro Hst Hwp Hframe Hpool
  imod hfupd $$ Hst Hpool Hwp with ⟨%env', Hpool', Hst', Hψ⟩
  imodintro; iframe Hframe Hpool'; iexists env'; iframe Hψ Hst'

/-- Pure `extHook` stability obligations across all 6 `M56` rules (`StateRelJoin`). -/
structure StateRelJoinExtPinStable
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (extHook : CharonExtPinHook T GF sc) : Prop where
  eraseAnon_ok :
    ∀ Ω (u : LLBC.Unnamed) v, Ω.getAnon? u = some v → v.hasNoLoansOrBorrows = true →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω.eraseAnon u) L S slotRes U edges ectx F_abs shrReqs extRet
  weakenToBot_ok :
    ∀ Ω Ω' (h : SymHole) (v : SymVal) (ty : SymTy),
      h.read? Ω = some v → h.insideBorrowMut = false → h.insideLoanShr = false →
      v.hasNoLoansOrBorrows = true → h.write? Ω (.bot ty) = some Ω' →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook Ω' L S slotRes U edges ectx F_abs shrReqs extRet
  moveToAnon_ok :
    ∀ Ω Ω₁ (h : SymHole) (v : SymVal) (u : LLBC.Unnamed) (ty : SymTy),
      h.read? Ω = some v → h.insideBorrowMut = false → h.insideLoanShr = false →
      Ω.AnonFresh u → h.write? Ω (.bot ty) = some Ω₁ →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω₁.setAnon u v) L S slotRes U edges ectx F_abs shrReqs extRet
  substSymB_ok :
    ∀ Ω (σ_new σ_old : SymId),
      Ω.containsSymB σ_old → Ω.SymFresh σ_new → Ω.ValidSubstSymB σ_old →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
        extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
        extHook (Ω.substSymB σ_new σ_old) L S (slotRes.precomp (BackSlotKey.swapSym σ_new σ_old))
          U edges ectx F_abs shrReqs extRet
  substLoan_evac :
    ∀ Ω (ℓ_new ℓ_old : LLBC.Loan) L L' S slotRes U edges ectx F_abs shrReqs
        (extRet : List (LLBC.Loan × LLBC.Loan × Qp × ShrLoanPinEntry T GF Eff pc)),
      Ω.LoanFresh ℓ_new → Ω.ValidSubstLoan ℓ_old → Ω.getStaticLoan? ℓ_old = none →
      (∀ ℓ, (ℓ ∈ Ω.allLoans ∨ ℓ ∈ sc.ext.mutLoans ++ sc.ext.shrLoans ∨
          (∃ x ∈ extRet, ℓ = x.1 ∨ ℓ = x.2.1)) → L' ℓ = L ℓ) →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extHook Ω L' S slotRes U edges ectx F_abs shrReqs extRet
  substLoan_subst :
    ∀ Ω (ℓ_new ℓ_old : LLBC.Loan) L S slotRes slotRes' U edges ectx ectx' F_abs shrReqs extRet,
      StateWF krate sc.opaqueAdts sc.ext Ω →
      Ω.LoanFresh ℓ_new → Ω.ValidSubstLoan ℓ_old → Ω.getStaticLoan? ℓ_old = none →
      let ren := fun ℓ : LLBC.Loan => if ℓ == ℓ_old then ℓ_new else ℓ
      let L' : LLBC.Loan → LLBC.Loan := fun ℓ => if ℓ == ℓ_new then L ℓ_old else L ℓ
      let F_abs' : AbsId → List AbsEntryFrac := fun aid => (F_abs aid).map (AbsEntryFrac.substLoan ℓ_new ℓ_old)
      let shrReqs' : AbsId → List (LLBC.Loan × Qp) := fun aid => (shrReqs aid).map fun (ℓ, q) => (if ℓ == ℓ_old then ℓ_new else ℓ, q)
      (∀ ℓ, ℓ ≠ ℓ_new → slotRes' (.loan (ren ℓ)) = slotRes (.loan ℓ)) →
      (∀ σ r, slotRes' (.proj σ r) = slotRes (.proj σ r)) →
      ectx'.edgeRes = ectx.edgeRes → ectx'.consumers = ectx.consumers →
      extHook Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extHook (Ω.substLoan ℓ_new ℓ_old) L' S slotRes' U edges ectx' F_abs' shrReqs' extRet

theorem StateRelJoinExtPinStable.trivial (sc : CharonStateCtx T GF Eff pc krate fd) :
    StateRelJoinExtPinStable sc (fun _ _ _ _ _ _ _ _ _ _ => True) where
  eraseAnon_ok := by intros; trivial
  weakenToBot_ok := by intros; trivial
  moveToAnon_ok := by intros; trivial
  substSymB_ok := by intros; trivial
  substLoan_evac := by intros; trivial
  substLoan_subst := by intros; trivial

theorem StateRelSound_eraseAnon_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd) (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelJoinExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {u : LLBC.Unnamed}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.eraseAnon u) Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  cases hstep with
  | eraseAnon hlook hno =>
    exact srj_fupd_to_lupd1_ext sc extHook γt γf fr Ω _ env_exec TermPost Ψ (fun env => pure env)
      (CharonStateInterp_eraseAnon_withExtPin sc γt γf fr Ω env_exec hlook hno extHook
        (hpin.eraseAnon_ok Ω u _ hlook hno))

theorem StateRelSound_eraseAnon_lupd1_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {u : LLBC.Unnamed}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.eraseAnon u) Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  StateRelSound_eraseAnon_lupd1_p2_ext sc _ (StateRelJoinExtPinStable.trivial sc) γt γf fr env_exec TermPost Ψ hstep

theorem StateRelSound_eraseAllAnons_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd) (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelJoinExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω .eraseAllAnons Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  cases hstep with
  | eraseAllAnons hclean =>
    exact srj_fupd_to_lupd1_ext sc extHook γt γf fr Ω Ω' env_exec TermPost Ψ (fun env => pure env)
      (CharonStateInterp_eraseAllAnons_withExtPin sc γt γf fr Ω Ω' env_exec hclean extHook
        (fun Ω₀ u v L S slotRes U edges ectx F_abs shrReqs extRet hu hno =>
          hpin.eraseAnon_ok Ω₀ u v hu hno L S slotRes U edges ectx F_abs shrReqs extRet))

theorem StateRelSound_eraseAllAnons_lupd1_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω .eraseAllAnons Ω') :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  StateRelSound_eraseAllAnons_lupd1_p2_ext sc _ (StateRelJoinExtPinStable.trivial sc) γt γf fr env_exec TermPost Ψ hstep

theorem StateRelSound_weakenToBot_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd) (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelJoinExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h : SymHole} {ty : SymTy}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.weakenToBot h ty) Ω')
    (hdeinit : ∀ x C, h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) → ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → LocalHoleDeinitOk sc C τ_x pty)
    (hbdp : WriteBotBoxDerefOk sc.env fr sc.localPty? Ω Ω' h)
    (han_deinit : ∀ u C t_u, h = .anonHole u C → C ≠ .hole →
      (∃ wit : CharonStateWit sc γt Ω env_exec, wit.anonApp? u = some t_u) →
      ∀ τ_u, AnonModeBWeakenDeinitOk sc C τ_u t_u) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  cases hstep with
  | @weakenToBot _ _ v _ hread hnb hns hno hty hwr =>
    iintro Hst Hwp
    ihave Hupd := (CharonStateInterp_weakenToBot_withExtPin sc γt γf fr Ω Ω' env_exec hread hnb hns hno hty hwr
      hdeinit hbdp han_deinit extHook (hpin.weakenToBot_ok Ω Ω' h v ty hread hnb hns hno hwr)) $$ Hst Hwp
    iapply (LUpd_mono' sc.env.hκ.toInstCtx γt γf ?_) $$ Hupd
    iintro ⟨%env', Hst', Hψ⟩; iexists env'; iframe Hψ Hst'

theorem StateRelSound_moveToAnon_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd) (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelJoinExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h : SymHole} {u : LLBC.Unnamed} {ty : SymTy}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.moveToAnon h u ty) Ω')
    (hdrop_move : ∀ v, h.read? Ω = some v → h = .localHole 1 .hole →
      sc.dropRoot? = none ∨ ((mutBorrowsInVal v).all Ω.hasLoanMut = true ∧ ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans))
    (hloc_ok : ∀ Ω₁ v x C, Ω' = Ω₁.setAnon u v → h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) → LocalHoleMovePayloadOk sc γt γf fr Ω Ω₁ env_exec x C v u ty)
    (halive_anon : ∀ u₀ C, h = .anonHole u₀ C → Ω'.boxDerefPtrsAlive)
    (han_nested : ∀ v u₀ C t_u0, h.read? Ω = some v → h = .anonHole u₀ C → C ≠ .hole →
      (∃ wit : CharonStateWit sc γt Ω env_exec, wit.anonApp? u₀ = some t_u0) →
      ∀ τ_u0, AnonModeBWeakenDeinitOk sc C τ_u0 t_u0 ∧ v.hasNoLoans = true ∧ ∀ ℓ, v.containsBorrowMut ℓ = false) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  cases hstep with
  | @moveToAnon Ω₁ _ v _ _ hread hnoOut hnotBot hnb hns hfr hty hwr =>
    iintro Hst Hwp
    ihave Hupd := (CharonStateInterp_moveToAnon_withExtPin sc γt γf fr Ω Ω₁ env_exec hread hnoOut hnotBot hnb hns hfr hty hwr
      (hdrop_move v hread) (fun x C hh hndg => hloc_ok Ω₁ v x C rfl hh hndg) halive_anon
      (fun u₀ C t_u0 hh => han_nested v u₀ C t_u0 hread hh) extHook
      (hpin.moveToAnon_ok Ω Ω₁ h v u ty hread hnb hns hfr hwr)) $$ Hst Hwp
    iapply (LUpd_mono' sc.env.hκ.toInstCtx γt γf ?_) $$ Hupd
    iintro ⟨%env', Hst', Hψ⟩; iexists env'; iframe Hψ Hst'

theorem StateRelSound_weakenToBot_pureOk_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd) (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelJoinExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h : SymHole} {ty : SymTy}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.weakenToBot h ty) Ω')
    (hpureOk : PureStateRelStepOk Ω Ω' (.weakenToBot h ty))
    (hdeinit : ∀ x C, h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) → ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → LocalHoleDeinitOk sc C τ_x pty) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) :=
  StateRelSound_weakenToBot_lupd1_p2_ext sc extHook hpin γt γf fr env_exec TermPost Ψ hstep
    hdeinit ⟨hpureOk.1⟩
    (fun u C _ hh hC _ _ => by subst hh; exact absurd hpureOk.2 hC)

theorem StateRelSound_moveToAnon_pureOk_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd) (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelJoinExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {h : SymHole} {u : LLBC.Unnamed} {ty : SymTy}
    (hstep : StateRelStepRel krate sc.opaqueAdts Ω (.moveToAnon h u ty) Ω')
    (hpureOk : PureStateRelStepOk Ω Ω' (.moveToAnon h u ty))
    (hndg : h = .localHole 1 .hole → sc.dropRoot? = none ∨ ∀ cfg, sc.dropRoot? = some cfg → cfg.ptrLoan ∈ sc.ext.mutLoans)
    (hdeinit : ∀ x C, h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) → ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → LocalHoleDeinitOk sc C τ_x pty)
    (hcomp_hole : ∀ x, h = .localHole x .hole → (x ≠ 1 ∨ sc.dropRoot? = none) → ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → SymPolyTyCompat sc.env τ_x pty) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extHook) := by
  cases hstep with
  | @moveToAnon Ω₁ _ v _ _ hread hnoOut hnotBot hnb hns hfr hty hwr =>
    exact StateRelSound_moveToAnon_lupd1_p2_ext sc extHook hpin γt γf fr env_exec TermPost Ψ
      (.moveToAnon hread hnoOut hnotBot hnb hns hfr hty hwr)
      (fun v' hread' hh1 => by
        have hp2 := hpureOk.2
        rw [hh1] at hread' hp2
        simp only [hread'] at hp2
        exact (hndg hh1).imp_right fun hext => ⟨hp2.2.2.1, hext⟩)
      (fun Ω₁' v' x C hΩ' hh hndg_x => by
        subst hh
        have hp2 := hpureOk.2
        simp only [hread] at hp2
        have hv_eq : v' = v := by
          have h1 : (Ω₁'.setAnon u v').getAnon? u = some v' := SymState.getAnon?_setAnon_self ..
          have h2 : (Ω₁.setAnon u v).getAnon? u = some v := SymState.getAnon?_setAnon_self ..
          rw [← hΩ', h2] at h1; exact Option.some.inj h1.symm
        subst hv_eq
        exact LocalHoleMovePayloadOk.of_pureStepOk sc γt γf fr Ω Ω₁' env_exec
          hp2.2.1 hp2.2.2.2.2 hndg_x (hdeinit x C rfl hndg_x)
          (fun hC => by subst hC; exact hcomp_hole x rfl hndg_x)
          ⟨hΩ' ▸ hpureOk.1, hp2.2.2.2.1⟩)
      (fun _ _ _ => hpureOk.1)
      (fun v' u₀ C _ hread' hh hC _ _ => by
        subst hh
        have hp2 := hpureOk.2
        simp only [hread'] at hp2
        exact absurd hp2.1 hC)

theorem StateRelSound_substSymB_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd) (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelJoinExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω : SymState} {σ_new σ_old : SymId}
    (hbound : Ω.containsSymB σ_old) (hfresh : Ω.SymFresh σ_new) (hvalid : Ω.ValidSubstSymB σ_old) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (pure ((env_exec.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old)) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
        CharonStateInterp sc γt γf fr (Ω.substSymB σ_new σ_old) env' extHook) :=
  srj_fupd_to_lupd1_ext sc extHook γt γf fr Ω _ env_exec TermPost Ψ
    (fun env => pure ((env.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old))
    (CharonStateInterp_substSymB_step_withExtPin sc γt γf fr Ω env_exec hbound hfresh hvalid extHook
      (hpin.substSymB_ok Ω σ_new σ_old hbound hfresh hvalid))

theorem StateRelSound_substSymB_lupd1_p2
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω : SymState} {σ_new σ_old : SymId}
    (hbound : Ω.containsSymB σ_old) (hfresh : Ω.SymFresh σ_new) (hvalid : Ω.ValidSubstSymB σ_old) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (pure ((env_exec.copySymBindings σ_new σ_old).renameSymBKey σ_new σ_old)) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
        CharonStateInterp sc γt γf fr (Ω.substSymB σ_new σ_old) env') :=
  StateRelSound_substSymB_lupd1_p2_ext sc _ (StateRelJoinExtPinStable.trivial sc)
    γt γf fr env_exec TermPost Ψ hbound hfresh hvalid

theorem StateRelSound_substLoan_lupd1_p2_ext
    (sc : CharonStateCtx T GF Eff pc krate fd) (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelJoinExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω : SymState} {ℓ_new ℓ_old : LLBC.Loan}
    (hfresh : Ω.LoanFresh ℓ_new) (hvalid : Ω.ValidSubstLoan ℓ_old) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → StateWF krate sc.opaqueAdts sc.ext Ω → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old)) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
        CharonStateInterp sc γt γf fr (Ω.substLoan ℓ_new ℓ_old) env' extHook) :=
  srj_fupd_to_lupd1_ext sc extHook γt γf fr Ω _ env_exec TermPost Ψ
    (fun env => pure (env.renameLoanKey Ω.allLoans ℓ_new ℓ_old))
    (CharonStateInterp_substLoan_step_withExtPin sc γt γf fr Ω env_exec hfresh hvalid hnotStat hptr_ne extHook
      (fun wit L' hL => hpin.substLoan_evac Ω ℓ_new ℓ_old wit.L L' wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired hfresh hvalid hnotStat hL)
      (fun wit₀ slotRes' ectx' hwf =>
        hpin.substLoan_subst Ω ℓ_new ℓ_old wit₀.L wit₀.S wit₀.slotRes slotRes' wit₀.U wit₀.edges wit₀.ectx ectx'
          wit₀.F_abs wit₀.shrReqs wit₀.extShrRetired hwf hfresh hvalid hnotStat))

end Phase2JoinLUpd1Wrappers

/-! ## Section 5: Silent Kernel Surface & Zero-Unfold Sanity Canaries -/

section JoinSanityCanariesP2

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Canary 1: `eraseAnon` pure cleanup against sealed Phase-2 `CharonStateInterp ... extPin`. -/
private example (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω : SymState) (env_exec : SymExecEnv sc.ctx) {u : LLBC.Unnamed} {v : SymVal}
    (hlook : Ω.getAnon? u = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
    (extPin : CharonExtPinHook T GF sc)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet,
      extPin Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin (Ω.eraseAnon u) L S slotRes U edges ectx F_abs shrReqs extRet) :
    CharonStateInterp sc γt γf fr Ω env_exec extPin ⊢@{IProp GF}
      CharonStateInterp sc γt γf fr (Ω.eraseAnon u) env_exec extPin :=
  CharonStateInterp_eraseAnon_entails_withExtPin sc γt γf fr Ω env_exec hlook hnoLB extPin hExtPin

/-- Canary 2: `weakenToBot` Phase-2 `LUpd1` soundness typechecks with zero unfolds. -/
private example (sc : CharonStateCtx T GF Eff pc krate fd) (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (Ω Ω' : SymState) (env_exec : SymExecEnv sc.ctx) {h : SymHole} {v : SymVal} {ty : SymTy}
    {TermPost : TerminationInfo → IProp GF} {Ψ : SymExecEnv sc.ctx → IProp GF}
    (hread : h.read? Ω = some v) (hnb : h.insideBorrowMut = false) (hns : h.insideLoanShr = false) (hno : v.hasNoLoansOrBorrows = true)
    (hty : valMatchesErasedTy krate sc.opaqueAdts v ty = true) (hwrite : h.write? Ω (.bot ty) = some Ω')
    (hdeinit : ∀ x C, h = .localHole x C → (x ≠ 1 ∨ sc.dropRoot? = none) → ∀ τ_x pty, sc.localTy? x = some τ_x → sc.localPty? x = some pty → LocalHoleDeinitOk sc C τ_x pty)
    (hbdp : WriteBotBoxDerefOk sc.env fr sc.localPty? Ω Ω' h)
    (han_deinit : ∀ u C t_u, h = .anonHole u C → C ≠ .hole →
      (∃ wit : CharonStateWit sc γt Ω env_exec, wit.anonApp? u = some t_u) →
      ∀ τ_u, AnonModeBWeakenDeinitOk sc C τ_u t_u) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗ Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN) iprop(∃ env', CharonStateInterp sc γt γf fr Ω' env' ∗ Ψ env') :=
  CharonStateInterp_weakenToBot sc γt γf fr Ω Ω' env_exec hread hnb hns hno hty hwrite hdeinit hbdp han_deinit

/-- Canary 3: `StateRelSound_substLoan_lupd1_p2_ext` typechecks with zero unfolds. -/
private example (sc : CharonStateCtx T GF Eff pc krate fd) (extHook : CharonExtPinHook T GF sc)
    (hpin : StateRelJoinExtPinStable sc extHook)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF) (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω : SymState} {ℓ_new ℓ_old : LLBC.Loan}
    (hfresh : Ω.LoanFresh ℓ_new) (hvalid : Ω.ValidSubstLoan ℓ_old) (hnotStat : Ω.getStaticLoan? ℓ_old = none)
    (hptr_ne : ∀ cfg, sc.dropRoot? = some cfg → StateWF krate sc.opaqueAdts sc.ext Ω → cfg.ptrLoan ≠ ℓ_old ∧ cfg.ptrLoan ≠ ℓ_new) :
    CharonStateInterp sc γt γf fr Ω env_exec extHook -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (pure (env_exec.renameLoanKey Ω.allLoans ℓ_new ℓ_old)) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx, Ψ env' ∗
        CharonStateInterp sc γt γf fr (Ω.substLoan ℓ_new ℓ_old) env' extHook) :=
  StateRelSound_substLoan_lupd1_p2_ext sc extHook hpin γt γf fr env_exec TermPost Ψ hfresh hvalid hnotStat hptr_ne

end JoinSanityCanariesP2

end Aeneas.IrisWP
