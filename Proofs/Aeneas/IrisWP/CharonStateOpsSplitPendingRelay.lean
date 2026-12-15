/-
  Phase-2 `detachMutBorrowHole`, `relaySingle` / `relayMulti`, & `splitPendingB3aSupply_of_wf`
  over Native 20-Conjunct `CharonStateInterpBody`
  (`Aeneas.IrisWP.CharonStateOpsSplitPendingRelay`, Milestone `M50`).

  Companion module importing `Proofs.Aeneas.IrisWP.CharonStateOpsSplitPendingHole`:
  - **Section 1 (`detachMutBorrowHole`)**:
      Unified 3-mode detachment across `.localHole x C`, Mode-A `.anonHole u C`, and Mode-B
      `.anonHole u C` (`sp_ownValLoanFrac_extract_cspiSplitPendingShrReady`,
      `sp_boxDerefPtrCoherence_of_borrowMut_write_bot` via `NoBoxDerefIntoMutHole`,
      `sp_anonMutPayloads_borrowMut_hole_write_bot`, `sp_ownPlace_extract_nestedInnerAddrPins`,
      `sp_localOrModeB_evalSymVal_extract`, `sp_ownPlace_to_loanMutSlotPayload`, and
      `splitPending_detachMutBorrowHole`).
  - **Section 2 (`relaySingle` & `relayMulti`)**:
      Lockstep `sp_wireOrigAt_relay_step` over `OwnWireOrigAtStep`, `NestedInnerAddrPinsStep`,
      and `splitPendingRelayAtSlot`, discharging both borrow-free and borrow-bearing
      `.borrowMut ℓ_in (.ignored ty')` plus `.projBorrows σ_in τ rs` and `.borrowShr`,
      closing `splitPending_relaySingle` and `splitPending_relayMulti`.
  - **Section 3 (`splitPendingB3aSupply_of_wf`, `splitPendingB3aHooks_of_wf`, & Canaries)**:
      Concrete constructors for `SplitPendingB3aSupply sc` and `SplitPendingB3aHooks GF sc`,
      plus silent kernel sanity canaries (`private example`).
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

/-! ## Section 1: Unified 3-Mode `detachMutBorrowHole` (`localHole`, Mode-A, Mode-B) -/

section DetachMutBorrowHoleSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

theorem sp_ovsStripPatternsCore_eq : ∀ τ : SymTy, ovsStripPatterns τ = ovsStripPatternsCore τ
  | .pattern b _ => by rw [ovsStripPatterns, ovsStripPatternsCore]; exact sp_ovsStripPatternsCore_eq b
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _ | .box _
  | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => rfl

private theorem sp_ownValLoanFracFalse_extract_cspiValShrTokReady
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
        ⌜cspiValShrTokReady env.krate L S R F v τ⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc := by
  intro F v τ v_llbc
  induction v using SymVal.ind generalizing F τ v_llbc with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    iintro H; isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def]; cases ‹SymVal› <;> trivial
    iexact H
  | borrowShr ℓ tb =>
    iintro H; induction τ with
    | pattern b p ih =>
      have hnot : ∀ t ℓ' σ' snap, SymVal.borrowShr ℓ tb ≠ .bot t ∧ SymVal.borrowShr ℓ tb ≠ .loanMut ℓ' t ∧
          SymVal.borrowShr ℓ tb ≠ .ignored t ∧ SymVal.borrowShr ℓ tb ≠ .sym σ' t ∧
          SymVal.borrowShr ℓ tb ≠ .symB σ' t ∧ SymVal.borrowShr ℓ tb ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.borrowShr ℓ tb) b p v_llbc hnot).1 $$ H with H'
      icases ih $$ H' with ⟨%hr, H''⟩
      isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def]; simpa [cspiValShrTokReady, ovsStripPatternsCore] using hr
      iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.borrowShr ℓ tb) b p v_llbc hnot).mpr; iexact H''
    | ref ρ' innerTy rk =>
      cases rk with
      | Mut => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
      | Shared =>
        cases hS : S.get? (L ℓ) with
        | none => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [hS]
        | some pin =>
          ihave H' := (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ tb ρ' innerTy v_llbc hS).1 $$ H
          icases H' with ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hrest⟩
          isplitr
          · ipureintro; rw [cspiValShrTokReady.eq_def]; simp only [ovsStripPatternsCore, hS, hq, Option.isSome_some]; exact fun _ => ⟨rfl, rfl⟩
          · iapply (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ tb ρ' innerTy v_llbc hS).mpr
            iexists ℓ_w, q; isplitr; · ipureintro; exact ⟨hv, hq⟩; iexact Hrest
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | box inner ih =>
    iintro H; induction τ with
    | pattern b p ihp =>
      have hnot : ∀ t ℓ' σ' snap, SymVal.box inner ≠ .bot t ∧ SymVal.box inner ≠ .loanMut ℓ' t ∧
          SymVal.box inner ≠ .ignored t ∧ SymVal.box inner ≠ .sym σ' t ∧
          SymVal.box inner ≠ .symB σ' t ∧ SymVal.box inner ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.box inner) b p v_llbc hnot).1 $$ H with H'
      icases ihp $$ H' with ⟨%hr, H''⟩
      isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def]; simpa [cspiValShrTokReady, ovsStripPatternsCore] using hr
      iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (.box inner) b p v_llbc hnot).mpr; iexact H''
    | box innerTy =>
      cases v_llbc with
      | box p_h iv =>
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_h iv).1 $$ H with H'
        icases (ih F.atInner innerTy iv) $$ H' with ⟨%hr, H''⟩
        isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def]; simpa [ovsStripPatternsCore] using hr
        iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_h iv).2; iexact H''
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | borrowMut ℓ inner _ =>
    iintro H; isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def]; trivial
    iexact H
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hlist : ∀ (F₀ : BorShrFracMap) (k : Nat) (us : List SymVal) (τs : List SymTy) (vs_l : List LLBCVal),
        (∀ u ∈ us, ∀ F' t' vl', OwnValLoanFrac env L Γ Γ_symB S γt F' u t' vl' ⊢@{IProp GF}
          ⌜cspiValShrTokReady env.krate L S R F' u t'⌝ ∗ OwnValLoanFrac env L Γ Γ_symB S γt F' u t' vl') →
        ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k us τs vs_l ⊢@{IProp GF}
          ⌜cspiValShrTokReadyList env.krate L S R F₀ k us τs⌝ ∗
          ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k us τs vs_l := by
      intro F₀ k us; induction us generalizing k with
      | nil =>
        intro τs vs_l _; cases τs <;> cases vs_l <;>
          (rw [ownValLoanFracListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiValShrTokReadyList.eq_def]; trivial; · iexact H)
      | cons u us ihu =>
        intro τs vs_l hih; cases τs with
        | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
        | cons t ts =>
          cases vs_l with
          | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
          | cons vl vls =>
            rw [ownValLoanFracListCore.eq_def]; iintro ⟨Hu, Hus⟩
            icases (hih u (.head _) (F₀.atIdx k) t vl) $$ Hu with ⟨%hr1, Hu'⟩
            icases (ihu (k + 1) ts vls fun z hz => hih z (.tail _ hz)) $$ Hus with ⟨%hr2, Hus'⟩
            isplitr; · ipureintro; rw [cspiValShrTokReadyList.eq_def]; exact ⟨hr1, hr2⟩
            rw [ownValLoanFracListCore.eq_def]; iframe Hu' Hus'
    -- Use `OwnValLoanFrac_tuple_iff` / `struct` / `variant` / `array` / `slice` uniformly via pattern stripping:
    have hnot_all : ∀ {w : SymVal} t ℓ' σ' snap, (∀ a b, w ≠ .bot a ∧ w ≠ .loanMut ℓ' b ∧ w ≠ .ignored a ∧ w ≠ .sym σ' b ∧ w ≠ .symB σ' b ∧ w ≠ .loanShr ℓ' snap) := by
      intro w t ℓ' σ' snap a b; cases ‹SymVal› <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> cases h
    -- Dispatch per container constructor matching `cspiValShrTokReady`
    iintro H
    induction τ with
    | pattern b p ihp =>
      have hn : ∀ t ℓ' σ' snap, _ := fun t ℓ' σ' snap => ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).1 $$ H with H'
      icases ihp $$ H' with ⟨%hr, H''⟩
      isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def] at hr ⊢; simpa [ovsStripPatternsCore] using hr
      iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).2; iexact H''
    | tuple τs =>
      all_goals try (unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; irevert H; iintro %hf; exact False.elim hf)
      cases v_llbc with
      | tuple vs_l =>
        icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs_l).1 $$ H with ⟨%⟨hl1, hl2⟩, Hl⟩
        icases (hlist F 0 fs τs vs_l fun u hu F' t' vl' => ih u hu F' t' vl') $$ Hl with ⟨%hr, Hl'⟩
        isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def]; simpa [ovsStripPatternsCore] using hr
        iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs_l).2; isplitr; · ipureintro; exact ⟨hl1, hl2⟩; iexact Hl'
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; irevert H; iintro %hf; exact False.elim hf
    | adt id rs ts cs trs =>
      all_goals try (unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; irevert H; iintro %hf; exact False.elim hf)
      · cases v_llbc with
        | tuple vs_l =>
          cases hsf : structFieldSymTys? env.krate id rs ts cs trs with
          | none => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [hsf] at H
          | some fTys =>
            icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs_l hsf).1 $$ H with ⟨%⟨hl1, hl2⟩, Hl⟩
            icases (hlist F 0 fs fTys vs_l fun u hu F' t' vl' => ih u hu F' t' vl') $$ Hl with ⟨%hr, Hl'⟩
            isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def]; simp [ovsStripPatternsCore, hsf]; exact hr
            iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs_l hsf).2
            isplitr; · ipureintro; exact ⟨hl1, hl2⟩; iexact Hl'
        | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; irevert H; iintro %hf; exact False.elim hf
      · rename_i tyId vid disc
        cases v_llbc with
        | variant d' vs_l =>
          by_cases htid : tyId = id
          · subst htid; by_cases hd : disc = d'
            · subst hd; cases hef : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [hef] at H
              | some vTys =>
                icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs_l hef).1 $$ H with ⟨%⟨hl1, hl2⟩, Hl⟩
                icases (hlist F 0 fs vTys vs_l fun u hu F' t' vl' => ih u hu F' t' vl') $$ Hl with ⟨%hr, Hl'⟩
                isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def]; simp [ovsStripPatternsCore, hef]; exact hr
                iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs_l hef).2
                isplitr; · ipureintro; exact ⟨hl1, hl2⟩; iexact Hl'
            · unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [hd] at H
          · unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne htid] at H
        | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; irevert H; iintro %hf; exact False.elim hf
    | array elemTy' len' =>
      all_goals try (unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; irevert H; iintro %hf; exact False.elim hf)
      · cases v_llbc with
        | array vs_l =>
          icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F _ fs elemTy' len' vs_l).1 $$ H with ⟨%⟨hl1, hl2⟩, Hl⟩
          icases (hlist F 0 fs (List.replicate fs.length elemTy') vs_l fun u hu F' t' vl' => ih u hu F' t' vl') $$ Hl with ⟨%hr, Hl'⟩
          isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def]; simp [ovsStripPatternsCore]; exact hr
          iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F _ fs elemTy' len' vs_l).2; isplitr; · ipureintro; exact ⟨hl1, hl2⟩; iexact Hl'
        | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; irevert H; iintro %hf; exact False.elim hf
      · cases v_llbc with
        | array vs_l =>
          icases (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F _ elemTy' fs len' vs_l).1 $$ H with ⟨%⟨hl1, hl2⟩, Hl⟩
          icases (hlist F 0 fs (List.replicate fs.length elemTy') vs_l fun u hu F' t' vl' => ih u hu F' t' vl') $$ Hl with ⟨%hr, Hl'⟩
          isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def]; simp [ovsStripPatternsCore]; exact hr
          iapply (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F _ elemTy' fs len' vs_l).2; isplitr; · ipureintro; exact ⟨hl1, hl2⟩; iexact Hl'
        | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; irevert H; iintro %hf; exact False.elim hf
    | slice elemTy' =>
      all_goals try (unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; irevert H; iintro %hf; exact False.elim hf)
      · cases v_llbc with
        | slice vs_l =>
          icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F _ fs elemTy' vs_l).1 $$ H with ⟨%hl, Hl⟩
          icases (hlist F 0 fs (List.replicate fs.length elemTy') vs_l fun u hu F' t' vl' => ih u hu F' t' vl') $$ Hl with ⟨%hr, Hl'⟩
          isplitr; · ipureintro; rw [cspiValShrTokReady.eq_def]; simp [ovsStripPatternsCore]; exact hr
          iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F _ fs elemTy' vs_l).2; isplitr; · ipureintro; exact hl; iexact Hl'
        | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; irevert H; iintro %hf; exact False.elim hf
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; irevert H; iintro %hf; exact False.elim hf

theorem sp_ownSymBInnerCore_extract_cspiInnerShrTokReady
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar) :
    ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
      ownSymBInnerCore env L Γ Γ_symB S γt snap v_sym τ ⊢@{IProp GF}
        ⌜cspiInnerShrTokReady env.krate L S R snap v_sym τ⌝ ∗
        ownSymBInnerCore env L Γ Γ_symB S γt snap v_sym τ := by
  have hlist : ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
      (∀ s ∈ ss, ∀ f t, ownSymBInnerCore env L Γ Γ_symB S γt s f t ⊢@{IProp GF}
        ⌜cspiInnerShrTokReady env.krate L S R s f t⌝ ∗ ownSymBInnerCore env L Γ Γ_symB S γt s f t) →
      ownSymBInnerListCore env L Γ Γ_symB S γt ss fs τs ⊢@{IProp GF}
        ⌜cspiInnerShrTokReadyList env.krate L S R ss fs τs⌝ ∗
        ownSymBInnerListCore env L Γ Γ_symB S γt ss fs τs := by
    intro ss; induction ss with
    | nil =>
      intro fs τs _; cases fs <;> cases τs <;>
        (rw [ownSymBInnerListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReadyList.eq_def]; trivial; · iexact H)
    | cons s ss ih =>
      intro fs τs hih; cases fs with | nil => rw [ownSymBInnerListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReadyList.eq_def]; trivial; · iexact H
      | cons f fs => cases τs with | nil => rw [ownSymBInnerListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReadyList.eq_def]; trivial; · iexact H
      | cons t ts =>
        rw [ownSymBInnerListCore.eq_def]; iintro ⟨Hs, Hss⟩
        icases (hih s (.head _) f t) $$ Hs with ⟨%hr1, Hs'⟩
        icases (ih fs ts fun z hz => hih z (.tail _ hz)) $$ Hss with ⟨%hr2, Hss'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReadyList.eq_def]; exact ⟨hr1, hr2⟩
        rw [ownSymBInnerListCore.eq_def]; iframe Hs' Hss'
  intro snap; induction snap using SymBInnerSnap.ind with
  | none => intro _ _; rw [ownSymBInnerCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; trivial; · iexact H
  | shr v_in F_in sub q_in w_in u_in ih =>
    intro v_sym τ; rw [ownSymBInnerCore.eq_def, sp_ovsStripPatternsCore_eq]
    cases hst : ovsStripPatternsCore τ with
    | ref _ innerTy rk =>
      cases rk with
      | Mut => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; · iexact H
      | Shared =>
        iintro ⟨%a_hi, Hown, Hfrac, Hsub⟩
        have Hfrac' : OwnValLoanFrac env L Γ Γ_symB S γt F_in v_in innerTy u_in := Hfrac
        icases (sp_ownValLoanFracFalse_extract_cspiValShrTokReady env L Γ Γ_symB S γt R F_in v_in innerTy u_in) $$ Hfrac' with ⟨%hr1, Hfrac''⟩
        icases (ih v_in innerTy) $$ Hsub with ⟨%hr2, Hsub'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; exact ⟨hr1, hr2⟩
        rw [ownSymBInnerCore.eq_def, sp_ovsStripPatternsCore_eq, hst]; iexists a_hi; iframe Hown Hfrac'' Hsub'
    | _ => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; · iexact H
  | fields ss ih =>
    intro v_sym τ; rw [ownSymBInnerCore.eq_def, sp_ovsStripPatternsCore_eq]
    cases v_sym <;> cases hst : ovsStripPatternsCore τ <;> try (iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; · iexact H)
    · cases ss with
      | cons s [] =>
        iintro H; icases (ih s (.head _) _ _) $$ H with ⟨%hr, H'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; exact hr
        rw [ownSymBInnerCore.eq_def, sp_ovsStripPatternsCore_eq, hst]; iexact H'
      | _ => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; · iexact H
    · rename_i kd; cases kd with
      | Shared => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; · iexact H
      | Mut =>
        cases ss with
        | cons s [] =>
          iintro H; icases (ih s (.head _) _ _) $$ H with ⟨%hr, H'⟩
          isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; exact hr
          rw [ownSymBInnerCore.eq_def, sp_ovsStripPatternsCore_eq, hst]; iexact H'
        | _ => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst]; · iexact H
    · split
      · rename_i hl; iintro H; icases (hlist ss _ _ ih) $$ H with ⟨%hr, H'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hl]; exact hr
        rw [ownSymBInnerCore.eq_def, sp_ovsStripPatternsCore_eq, hst, hl]; dsimp only; simp [↓reduceIte]; iexact H'
      · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, ‹_›]; · iexact H
    · rename_i fs id rs ts cs trs
      cases hsf : structFieldSymTys? env.krate id rs ts cs trs with
      | none => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hsf]; · iexact H
      | some fTys =>
        split
        · rename_i hl; iintro H; icases (hlist ss fs fTys ih) $$ H with ⟨%hr, H'⟩
          isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hsf, hl]; exact hr
          rw [ownSymBInnerCore.eq_def, sp_ovsStripPatternsCore_eq, hst, hsf]; simp [hl]; iexact H'
        · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hsf, ‹_›]; · iexact H
    · rename_i tyId vid disc fs tyId' rs ts cs trs
      split
      · rename_i hid
        cases hef : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
        | none => iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hid, hef]; · iexact H
        | some vTys =>
          split
          · rename_i hl; iintro H; icases (hlist ss fs vTys ih) $$ H with ⟨%hr, H'⟩
            isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hid, hef, hl]; exact hr
            rw [ownSymBInnerCore.eq_def, sp_ovsStripPatternsCore_eq, hst, hef]; simp [hid, hl]; iexact H'
          · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hid, hef, ‹_›]; · iexact H
      · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, ‹_›]; · iexact H
    · split
      · rename_i hl; iintro H; icases (hlist ss _ _ ih) $$ H with ⟨%hr, H'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hl]; exact hr
        rw [ownSymBInnerCore.eq_def, sp_ovsStripPatternsCore_eq, hst]; simp [hl]; iexact H'
      · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, ‹_›]; · iexact H
    · split
      · rename_i hl; iintro H; icases (hlist ss _ _ ih) $$ H with ⟨%hr, H'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hl]; exact hr
        rw [ownSymBInnerCore.eq_def, sp_ovsStripPatternsCore_eq, hst]; simp [hl]; iexact H'
      · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, ‹_›]; · iexact H
    · split
      · rename_i hl; iintro H; icases (hlist ss _ _ ih) $$ H with ⟨%hr, H'⟩
        isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, hl]; exact hr
        rw [ownSymBInnerCore.eq_def, sp_ovsStripPatternsCore_eq, hst]; simp [hl]; iexact H'
      · iintro H; isplitr; · ipureintro; rw [cspiInnerShrTokReady.eq_def]; simp [hst, ‹_›]; · iexact H

theorem sp_splitPendingArgOK_container_shape {R : List RegionVar} {v : SymVal} {τ : SymTy}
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

theorem sp_ownValLoanFrac_extract_cspiSplitPendingShrReady
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
      v.canSplitPendingMut = true →
      (∃ R, splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      SymBOrigTyOk env.krate Γ_symB v τ →
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
        ⌜cspiSplitPendingShrReady env.krate L Γ_symB S F v τ⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc := by
  intro F v τ v_llbc hcan ⟨R_ok, hsok⟩ hOrig
  induction v using SymVal.ind generalizing F τ v_llbc R_ok with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ => simp [SymVal.canSplitPendingMut] at hcan
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | borrowFake _ | sym _ _ | loanMut _ _ =>
    iintro H; isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; cases ‹SymVal› <;> trivial
    iexact H
  | borrowShr ℓ tb =>
    iintro H; cases τ with
    | ref ρ' innerTy rk =>
      cases rk with
      | Mut => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; exact False.elim ‹_›
      | Shared =>
        cases hS : S.get? (L ℓ) with
        | none => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [hS]
        | some pin =>
          icases (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ tb ρ' innerTy v_llbc hS).1 $$ H with
            ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hrest⟩
          isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simp [ovsStripPatternsCore, hS, hq]
          iapply (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ tb ρ' innerTy v_llbc hS).2
          iexists ℓ_w, q; isplitr; · ipureintro; exact ⟨hv, hq⟩; iexact Hrest
    | _ => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | symB σ tb =>
    iintro H; unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; dsimp only
    cases hg : Γ_symB.get? σ with
    | none => simp [hg]; exact False.elim ‹_›
    | some e =>
      have horig_e : e.origTy = τ := hOrig e hg
      rw [hg]; dsimp only
      icases H with ⟨Hvf, Hin⟩
      have Hvf_eq : ownValLoanFracCore env L Γ Γ_symB S γt false e.fracMap e.valSym τ v_llbc =
          OwnValLoanFrac env L Γ Γ_symB S γt e.fracMap e.valSym τ v_llbc := by
        unfold OwnValLoanFrac; exact (ownValLoanFracCore_allowSymB_irrel env L Γ Γ_symB S γt e.fracMap e.valSym τ v_llbc e.noSymB).symm
      rw [Hvf_eq] at Hvf
      icases (sp_ownValLoanFracFalse_extract_cspiValShrTokReady env L Γ Γ_symB S γt
        (spEntryAllRegions env.krate e) e.fracMap e.valSym τ v_llbc) $$ Hvf with ⟨%hrv, Hvf''⟩
      icases (sp_ownSymBInnerCore_extract_cspiInnerShrTokReady env L Γ Γ_symB S γt
        (spEntryAllRegions env.krate e) e.inner e.valSym e.origTy) $$ Hin with ⟨%hri, Hin'⟩
      isplitr
      · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; refine ⟨e, hg, horig_e, ?_, hri⟩; rw [horig_e]; exact hrv
      · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [↓reduceDIte, hg]
        rw [Hvf_eq]; iframe Hvf'' Hin'
  | box inner ih =>
    simp only [SymVal.canSplitPendingMut] at hcan
    iintro H; cases τ with
    | box innerTy =>
      cases v_llbc with
      | box p_h iv =>
        have hsok' : splitPendingArgOK R_ok inner innerTy = true ∨ splitPendingArgOKDag R_ok inner innerTy = true := by
          rcases hsok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_h iv).1 $$ H with H'
        icases (ih F.atInner innerTy iv hcan R_ok hsok' (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)) $$ H' with ⟨%hr, H''⟩
        isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simpa [ovsStripPatternsCore] using hr
        iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_h iv).2; iexact H''
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; exact False.elim ‹_›
    | _ => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut ℓ inner ih =>
    simp only [SymVal.canSplitPendingMut] at hcan
    iintro H; cases τ with
    | ref ρ' innerTy rk =>
      cases rk with
      | Shared => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      | Mut =>
        have hsok' : splitPendingArgOK R_ok inner innerTy = true ∨ splitPendingArgOKDag R_ok inner innerTy = true := by
          rcases hsok with h | h
          · left; simp only [splitPendingArgOK, Bool.and_eq_true] at h; exact h.2
          · right; simp only [splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2
        cases huns : isUnsizedTarget env innerTy
        · icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ' innerTy v_llbc huns).1 $$ H with
            ⟨%v_in, %hv_eq, H'⟩
          icases (ih F.atInner innerTy v_in hcan R_ok hsok' (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)) $$ H' with ⟨%hr, H''⟩
          isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simpa [ovsStripPatternsCore] using hr
          iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ inner ρ' innerTy v_llbc huns).2
          iexists v_in; isplitr; · ipureintro; exact hv_eq; iexact H''
        · cases hsem : env.resolveSem? innerTy with
          | none => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [huns, hsem] at H
          | some I =>
            have hu : I.resolvedTy.pointee.layout.isSized = false := by simpa [isUnsizedTarget, hsem] using huns
            icases (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ' innerTy v_llbc hsem hu).1 $$ H with
              ⟨%ℓ_w, %p', %v_in, %hv, #Ha, Hdisj, Hpl, H'⟩
            icases (ih F.atInner innerTy v_in hcan R_ok hsok' (by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig)) $$ H' with ⟨%hr, H''⟩
            isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simpa [ovsStripPatternsCore] using hr
            iapply (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ inner ρ' innerTy v_llbc hsem hu).2
            iexists ℓ_w, p', v_in; isplitr; · ipureintro; exact hv
            isplitr; · iexact Ha; iframe Hdisj Hpl H''
    | _ => rcases hsok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | variant tyId vid disc fs _ =>
    exact False.elim ((sp_splitPendingArgOK_container_shape hsok).2.1 tyId vid disc fs rfl)
  | tuple fs ih =>
    obtain ⟨τs, rfl, hlen_ft⟩ := (sp_splitPendingArgOK_container_shape hsok).1 fs rfl
    have hcan' : ∀ f ∈ fs, f.canSplitPendingMut = true := fun f hf => by
      rw [SymVal.canSplitPendingMut] at hcan; exact List.all_eq_true.mp hcan ⟨f, hf⟩ (List.mem_attach _ _)
    have hsok_l : ∀ p ∈ fs.attach.zip τs, splitPendingArgOK R_ok p.1.1 p.2 = true ∨ splitPendingArgOKDag R_ok p.1.1 p.2 = true := fun p hp => by
      rcases hsok with h | h
      · left; simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 p hp
      · right; simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 p hp
    have hOrig_l : SymBOrigTyOkList env.krate Γ_symB fs τs := by simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
    have hlist : ∀ (F₀ : BorShrFracMap) (k : Nat) (us : List SymVal) (ts' : List SymTy) (vs_l : List LLBCVal),
        (∀ u ∈ us, ∀ F' t' vl', u.canSplitPendingMut = true →
          (splitPendingArgOK R_ok u t' = true ∨ splitPendingArgOKDag R_ok u t' = true) →
          SymBOrigTyOk env.krate Γ_symB u t' →
          OwnValLoanFrac env L Γ Γ_symB S γt F' u t' vl' ⊢@{IProp GF}
            ⌜cspiSplitPendingShrReady env.krate L Γ_symB S F' u t'⌝ ∗ OwnValLoanFrac env L Γ Γ_symB S γt F' u t' vl') →
        us.length = ts'.length → (∀ u ∈ us, u.canSplitPendingMut = true) →
        (∀ p ∈ us.zip ts', splitPendingArgOK R_ok p.1 p.2 = true ∨ splitPendingArgOKDag R_ok p.1 p.2 = true) →
        SymBOrigTyOkList env.krate Γ_symB us ts' →
        ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k us ts' vs_l ⊢@{IProp GF}
          ⌜cspiSplitPendingShrReadyList env.krate L Γ_symB S F₀ k us ts'⌝ ∗
          ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k us ts' vs_l := by
      intro F₀ k us; induction us generalizing k with
      | nil => intro ts' vs_l _ hl _ _ _; cases ts' with | cons _ _ => simp at hl | nil =>
          cases vs_l with | cons _ _ => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
          | nil => rw [ownValLoanFracListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiSplitPendingShrReadyList.eq_def]; trivial; · iexact H
      | cons u us ihu =>
        intro ts' vs_l hih hl hcu hsu hOu; cases ts' with | nil => simp at hl | cons t ts' =>
          rw [SymBOrigTyOkList.eq_def] at hOu
          cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
          | cons vl vls =>
            rw [ownValLoanFracListCore.eq_def]; iintro ⟨Hu, Hus⟩
            icases (hih u (.head _) (F₀.atIdx k) t vl (hcu u (.head _)) (hsu _ (.head _)) hOu.1) $$ Hu with ⟨%hr1, Hu'⟩
            icases (ihu (k + 1) ts' vls (fun z hz => hih z (.tail _ hz)) (Nat.succ.inj hl)
              (fun z hz => hcu z (.tail _ hz)) (fun q hq => hsu q (.tail _ hq)) hOu.2) $$ Hus with ⟨%hr2, Hus'⟩
            isplitr; · ipureintro; rw [cspiSplitPendingShrReadyList.eq_def]; exact ⟨hr1, hr2⟩
            rw [ownValLoanFracListCore.eq_def]; iframe Hu' Hus'
    have hsok_zip : ∀ p ∈ fs.zip τs, splitPendingArgOK R_ok p.1 p.2 = true ∨ splitPendingArgOKDag R_ok p.1 p.2 = true := by
      intro p hp
      have hzm : ∃ hx : p.1 ∈ fs, (⟨p.1, hx⟩, p.2) ∈ fs.attach.zip τs := by
        clear hcan hsok hOrig ih hcan' hsok_l hOrig_l hlist
        induction fs generalizing τs with | nil => cases hp | cons x xs ihx =>
          cases τs with | nil => cases hp | cons y ys =>
            simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
            rcases hp with rfl | htl
            · exact ⟨.head _, .head _⟩
            · obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen_ft)
              exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
      exact hsok_l _ hzm.choose_spec
    iintro H; cases v_llbc with
    | tuple vs_l =>
      icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs_l).1 $$ H with ⟨%⟨hl1, hl2⟩, Hl⟩
      icases (hlist F 0 fs τs vs_l (fun u hu F' t' vl' hc hso hO => ih u hu F' t' vl' hc R_ok hso hO)
        hlen_ft hcan' hsok_zip hOrig_l) $$ Hl with ⟨%hr, Hl'⟩
      isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simp [ovsStripPatternsCore, hlen_ft, hr]
      iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs_l).2; isplitr; · ipureintro; exact ⟨hl1, hl2⟩; iexact Hl'
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; exact False.elim ‹_›
  | array et fs ih =>
    obtain ⟨elemTy, len, rfl, hlen_fl⟩ := (sp_splitPendingArgOK_container_shape hsok).2.2.1 et fs rfl
    have hcan' : ∀ f ∈ fs, f.canSplitPendingMut = true := fun f hf => by
      rw [SymVal.canSplitPendingMut] at hcan; exact List.all_eq_true.mp hcan ⟨f, hf⟩ (List.mem_attach _ _)
    have hsok_l : ∀ f ∈ fs, splitPendingArgOK R_ok f elemTy = true ∨ splitPendingArgOKDag R_ok f elemTy = true := fun f hf => by
      rcases hsok with h | h
      · left; simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _)
      · right; simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _)
    have hOrig_l : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy) := by
      simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
    have hlist : ∀ (F₀ : BorShrFracMap) (k : Nat) (us : List SymVal) (vs_l : List LLBCVal),
        (∀ u ∈ us, ∀ F' t' vl', u.canSplitPendingMut = true →
          (splitPendingArgOK R_ok u t' = true ∨ splitPendingArgOKDag R_ok u t' = true) →
          SymBOrigTyOk env.krate Γ_symB u t' →
          OwnValLoanFrac env L Γ Γ_symB S γt F' u t' vl' ⊢@{IProp GF}
            ⌜cspiSplitPendingShrReady env.krate L Γ_symB S F' u t'⌝ ∗ OwnValLoanFrac env L Γ Γ_symB S γt F' u t' vl') →
        (∀ u ∈ us, u.canSplitPendingMut = true) →
        (∀ u ∈ us, splitPendingArgOK R_ok u elemTy = true ∨ splitPendingArgOKDag R_ok u elemTy = true) →
        SymBOrigTyOkList env.krate Γ_symB us (List.replicate us.length elemTy) →
        ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k us (List.replicate us.length elemTy) vs_l ⊢@{IProp GF}
          ⌜cspiSplitPendingShrReadyList env.krate L Γ_symB S F₀ k us (List.replicate us.length elemTy)⌝ ∗
          ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k us (List.replicate us.length elemTy) vs_l := by
      intro F₀ k us; induction us generalizing k with
      | nil => intro vs_l _ _ _ _; cases vs_l with
        | cons _ _ => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
        | nil => rw [ownValLoanFracListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiSplitPendingShrReadyList.eq_def]; trivial; · iexact H
      | cons u us ihu =>
        intro vs_l hih hcu hsu hOu; rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOu
        cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
        | cons vl vls =>
          rw [ownValLoanFracListCore.eq_def]; iintro ⟨Hu, Hus⟩
          icases (hih u (.head _) (F₀.atIdx k) elemTy vl (hcu u (.head _)) (hsu u (.head _)) hOu.1) $$ Hu with ⟨%hr1, Hu'⟩
          icases (ihu (k + 1) vls (fun z hz => hih z (.tail _ hz)) (fun z hz => hcu z (.tail _ hz))
            (fun z hz => hsu z (.tail _ hz)) hOu.2) $$ Hus with ⟨%hr2, Hus'⟩
          isplitr; · ipureintro; rw [cspiSplitPendingShrReadyList.eq_def]; exact ⟨hr1, hr2⟩
          rw [ownValLoanFracListCore.eq_def]; iframe Hu' Hus'
    iintro H; cases v_llbc with
    | array vs_l =>
      icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et fs elemTy len vs_l).1 $$ H with ⟨%⟨hl1, hl2⟩, Hl⟩
      icases (hlist F 0 fs vs_l (fun u hu F' t' vl' hc hso hO => ih u hu F' t' vl' hc R_ok hso hO)
        hcan' hsok_l hOrig_l) $$ Hl with ⟨%hr, Hl'⟩
      isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simp [ovsStripPatternsCore]; exact hr
      iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et fs elemTy len vs_l).2; isplitr; · ipureintro; exact ⟨hl1, hl2⟩; iexact Hl'
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; exact False.elim ‹_›
  | slice et fs ih =>
    obtain ⟨elemTy, rfl⟩ := (sp_splitPendingArgOK_container_shape hsok).2.2.2 et fs rfl
    have hcan' : ∀ f ∈ fs, f.canSplitPendingMut = true := fun f hf => by
      rw [SymVal.canSplitPendingMut] at hcan; exact List.all_eq_true.mp hcan ⟨f, hf⟩ (List.mem_attach _ _)
    have hsok_l : ∀ f ∈ fs, splitPendingArgOK R_ok f elemTy = true ∨ splitPendingArgOKDag R_ok f elemTy = true := fun f hf => by
      rcases hsok with h | h
      · left; simp only [splitPendingArgOK, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _)
      · right; simp only [splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _)
    have hOrig_l : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy) := by
      simpa [SymBOrigTyOk, ovsStripPatterns] using hOrig
    have hlist : ∀ (F₀ : BorShrFracMap) (k : Nat) (us : List SymVal) (vs_l : List LLBCVal),
        (∀ u ∈ us, ∀ F' t' vl', u.canSplitPendingMut = true →
          (splitPendingArgOK R_ok u t' = true ∨ splitPendingArgOKDag R_ok u t' = true) →
          SymBOrigTyOk env.krate Γ_symB u t' →
          OwnValLoanFrac env L Γ Γ_symB S γt F' u t' vl' ⊢@{IProp GF}
            ⌜cspiSplitPendingShrReady env.krate L Γ_symB S F' u t'⌝ ∗ OwnValLoanFrac env L Γ Γ_symB S γt F' u t' vl') →
        (∀ u ∈ us, u.canSplitPendingMut = true) →
        (∀ u ∈ us, splitPendingArgOK R_ok u elemTy = true ∨ splitPendingArgOKDag R_ok u elemTy = true) →
        SymBOrigTyOkList env.krate Γ_symB us (List.replicate us.length elemTy) →
        ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k us (List.replicate us.length elemTy) vs_l ⊢@{IProp GF}
          ⌜cspiSplitPendingShrReadyList env.krate L Γ_symB S F₀ k us (List.replicate us.length elemTy)⌝ ∗
          ownValLoanFracListCore env L Γ Γ_symB S γt true F₀ k us (List.replicate us.length elemTy) vs_l := by
      intro F₀ k us; induction us generalizing k with
      | nil => intro vs_l _ _ _ _; cases vs_l with
        | cons _ _ => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
        | nil => rw [ownValLoanFracListCore.eq_def]; iintro H; isplitr; · ipureintro; rw [cspiSplitPendingShrReadyList.eq_def]; trivial; · iexact H
      | cons u us ihu =>
        intro vs_l hih hcu hsu hOu; rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def] at hOu
        cases vs_l with | nil => rw [ownValLoanFracListCore.eq_def]; iintro %hf; exact False.elim hf
        | cons vl vls =>
          rw [ownValLoanFracListCore.eq_def]; iintro ⟨Hu, Hus⟩
          icases (hih u (.head _) (F₀.atIdx k) elemTy vl (hcu u (.head _)) (hsu u (.head _)) hOu.1) $$ Hu with ⟨%hr1, Hu'⟩
          icases (ihu (k + 1) vls (fun z hz => hih z (.tail _ hz)) (fun z hz => hcu z (.tail _ hz))
            (fun z hz => hsu z (.tail _ hz)) hOu.2) $$ Hus with ⟨%hr2, Hus'⟩
          isplitr; · ipureintro; rw [cspiSplitPendingShrReadyList.eq_def]; exact ⟨hr1, hr2⟩
          rw [ownValLoanFracListCore.eq_def]; iframe Hu' Hus'
    iintro H; cases v_llbc with
    | slice vs_l =>
      icases (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et fs elemTy vs_l).1 $$ H with ⟨%hl, Hl⟩
      icases (hlist F 0 fs vs_l (fun u hu F' t' vl' hc hso hO => ih u hu F' t' vl' hc R_ok hso hO)
        hcan' hsok_l hOrig_l) $$ Hl with ⟨%hr, Hl'⟩
      isplitr; · ipureintro; rw [cspiSplitPendingShrReady.eq_def]; simp [ovsStripPatternsCore]; exact hr
      iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F et fs elemTy vs_l).2; isplitr; · ipureintro; exact hl; iexact Hl'
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; exact False.elim ‹_›

theorem sp_symValContainsSymTy_plug (C : SymValCtx) (v : SymVal) {s : SymId} {τ₀ : SymTy}
    (hs : symValContainsSymTy s τ₀ v) : symValContainsSymTy s τ₀ (C.plug v) := by
  induction C with
  | hole => exact hs
  | box _ ih => exact .box ih
  | borrowMut _ _ ih => exact .borrowMut ih
  | loanShr _ _ ih => exact .loanShr ih
  | tuple _ _ _ ih => exact .tuple (by simp) ih
  | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
  | array _ _ _ _ ih => exact .array (by simp) ih
  | slice _ _ _ _ ih => exact .slice (by simp) ih

theorem sp_symValContainsSymBTy_plug (C : SymValCtx) (v : SymVal) {σ : SymId} {τ_b : SymTy}
    (hs : symValContainsSymBTy σ τ_b v) : symValContainsSymBTy σ τ_b (C.plug v) := by
  induction C with
  | hole => exact hs
  | box _ ih => exact .box ih
  | borrowMut _ _ ih => exact .borrowMut ih
  | loanShr _ _ ih => exact .loanShr ih
  | tuple _ _ _ ih => exact .tuple (by simp) ih
  | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
  | array _ _ _ _ ih => exact .array (by simp) ih
  | slice _ _ _ _ ih => exact .slice (by simp) ih

private theorem sp_symValContainsBorrowShrTy_plug (C : SymValCtx) (v : SymVal) {ℓ : LLBC.Loan} {ty_b : SymTy}
    (hs : symValContainsBorrowShrTy ℓ ty_b v) : symValContainsBorrowShrTy ℓ ty_b (C.plug v) := by
  induction C with
  | hole => exact hs
  | box _ ih => exact .box ih
  | borrowMut _ _ ih => exact .borrowMut ih
  | loanShr _ _ ih => exact .loanShr ih
  | tuple _ _ _ ih => exact .tuple (by simp) ih
  | variant _ _ _ _ _ _ ih => exact .variant (by simp) ih
  | array _ _ _ _ ih => exact .array (by simp) ih
  | slice _ _ _ _ ih => exact .slice (by simp) ih

theorem sp_symStateContains_of_hole_borrowMut
    {Ω : SymState} {h_bor : SymHole} {ℓ : LLBC.Loan} {v_inner : SymVal}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) :
    (∀ s τ₀, symValContainsSymTy s τ₀ v_inner → SymStateContainsEnvSymTy Ω s τ₀) ∧
    (∀ σ₀ τ_b, symValContainsSymBTy σ₀ τ_b v_inner → SymStateContainsEnvSymBTy Ω σ₀ τ_b ∧ Ω.containsSymB σ₀) ∧
    (∀ ℓ_s ty_b, symValContainsBorrowShrTy ℓ_s ty_b v_inner →
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ symValContainsBorrowShrTy ℓ_s ty_b v) ∨
      (∃ u v, Ω.getAnon? u = some v ∧ symValContainsBorrowShrTy ℓ_s ty_b v) ∨
      (∃ A ∈ Ω.abs,
        (.borrowShr ℓ_s ty_b ∈ A.entries) ∨
        (∃ ℓ' v, .loanShr ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ_s ty_b v) ∨
        (∃ ℓ' v, .borrowMut ℓ' v ∈ A.entries ∧ symValContainsBorrowShrTy ℓ_s ty_b v))) := by
  rcases cntWrite?_root_replace hbor (SymHole.write?_read?_self hbor) with
    ⟨x, v_r, _, hx, rfl, _⟩ | ⟨u, v_r, _, hu, rfl, _⟩
  · refine ⟨fun s τ₀ hs => Or.inl ⟨x, _, hx, sp_symValContainsSymTy_plug h_bor.ctx (.borrowMut ℓ v_inner) (.borrowMut hs)⟩,
      fun σ₀ τ_b hb =>
        have hc := sp_symValContainsSymBTy_plug h_bor.ctx (.borrowMut ℓ v_inner) (.borrowMut hb)
        ⟨Or.inl ⟨x, _, hx, hc⟩, Or.inl ⟨x, _, hx, symValContainsSymB_of_containsSymBTy hc⟩⟩,
      fun ℓ_s ty_b hs => Or.inl ⟨x, _, hx, sp_symValContainsBorrowShrTy_plug h_bor.ctx (.borrowMut ℓ v_inner) (.borrowMut hs)⟩⟩
  · refine ⟨fun s τ₀ hs => Or.inr (Or.inl ⟨u, _, hu, sp_symValContainsSymTy_plug h_bor.ctx (.borrowMut ℓ v_inner) (.borrowMut hs)⟩),
      fun σ₀ τ_b hb =>
        have hc := sp_symValContainsSymBTy_plug h_bor.ctx (.borrowMut ℓ v_inner) (.borrowMut hb)
        ⟨Or.inr (Or.inl ⟨u, _, hu, hc⟩), Or.inr (Or.inl ⟨u, _, hu, symValContainsSymB_of_containsSymBTy hc⟩)⟩,
      fun ℓ_s ty_b hs => Or.inr (Or.inl ⟨u, _, hu, sp_symValContainsBorrowShrTy_plug h_bor.ctx (.borrowMut ℓ v_inner) (.borrowMut hs)⟩)⟩

theorem sp_valHasNoLoans_of_canSplit :
    ∀ v : SymVal, v.canSplitPendingMut = true → (∀ ℓ_m ty_m, ¬ SymValHasLoanMutAt ℓ_m ty_m v) →
      v.hasLoans = false ∧ (∀ ℓ_r, v.containsBorrowRes ℓ_r = false) := by
  intro v hcan hnom
  induction v using SymVal.ind with
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ => simp [SymVal.canSplitPendingMut] at hcan
  | loanMut ℓ_m ty_m => exact False.elim (hnom ℓ_m ty_m .here)
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ =>
    exact ⟨by cases ‹SymVal› <;> simp [SymVal.hasLoans], fun _ => by cases ‹SymVal› <;> simp [SymVal.containsBorrowRes]⟩
  | box _ ih =>
    obtain ⟨h1, h2⟩ := ih (by simpa [SymVal.canSplitPendingMut] using hcan) fun ℓ_m ty_m hm => hnom ℓ_m ty_m (.box hm)
    exact ⟨by simpa [SymVal.hasLoans] using h1, fun ℓ_r => by simpa [SymVal.containsBorrowRes] using h2 ℓ_r⟩
  | borrowMut _ _ ih =>
    obtain ⟨h1, h2⟩ := ih (by simpa [SymVal.canSplitPendingMut] using hcan) fun ℓ_m ty_m hm => hnom ℓ_m ty_m (.borrowMut hm)
    exact ⟨by simpa [SymVal.hasLoans] using h1, fun ℓ_r => by simpa [SymVal.containsBorrowRes] using h2 ℓ_r⟩
  | tuple fs ih =>
    simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies] at hcan
    have hind : ∀ f ∈ fs, f.hasLoans = false ∧ ∀ ℓ_r, f.containsBorrowRes ℓ_r = false := fun f hf =>
      ih f hf (hcan ⟨f, hf⟩) fun ℓ_m ty_m hm => hnom ℓ_m ty_m (.tuple hf hm)
    refine ⟨?_, fun ℓ_r => ?_⟩
    · rw [SymVal.hasLoans, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [(hind f hf).1]
    · rw [SymVal.containsBorrowRes, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [(hind f hf).2 ℓ_r]
  | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies] at hcan
    have hind : ∀ f ∈ fs, f.hasLoans = false ∧ ∀ ℓ_r, f.containsBorrowRes ℓ_r = false := fun f hf =>
      ih f hf (hcan ⟨f, hf⟩) fun ℓ_m ty_m hm => by
        first | exact hnom ℓ_m ty_m (.variant hf hm) | exact hnom ℓ_m ty_m (.array hf hm) | exact hnom ℓ_m ty_m (.slice hf hm)
    refine ⟨?_, fun ℓ_r => ?_⟩
    · rw [SymVal.hasLoans, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [(hind f hf).1]
    · rw [SymVal.containsBorrowRes, List.any_eq_false]; intro ⟨f, hf⟩ _; simp [(hind f hf).2 ℓ_r]

theorem sp_symBOrigTyOk_of_argOK
    {krate : Crate} {opaqueAdts : List TypeDeclId} {env : HiTypeEnv T GF Eff pc}
    {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {sglob : StaticGlobalEnv T GF Eff pc} {sglobSig : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {env_exec : SymExecEnv ctx} {vals_symB : SymValEnv ctx}
    {extShrLoans : Std.ExtTreeMap LLBC.Loan SymTy compare}
    (hcoh : SymEnvCoherence opaqueAdts env ctx bridge sglob sglobSig Ω Γ Γ_symB S L env_exec vals_symB extShrLoans)
    (hslice_orig : ∀ σ el e, SymStateContainsEnvSymBTy Ω σ (.slice el) → Γ_symB.get? σ = some e → e.origTy = .slice el)
    {R : List RegionVar} :
    ∀ (v : SymVal) (τ : SymTy),
      (splitPendingArgOK R v τ = true ∨ splitPendingArgOKDag R v τ = true) →
      (∀ σ τ_b, symValContainsSymBTy σ τ_b v → SymStateContainsEnvSymBTy Ω σ τ_b) →
      SymBOrigTyOk krate Γ_symB v τ := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    intro τ _ _; rw [SymBOrigTyOk.eq_def]; cases ‹SymVal› <;> trivial
  | loanShr _ _ =>
    intro τ hok _; cases τ <;> rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | variant _ _ _ _ _ =>
    intro τ hok _; exact False.elim ((sp_splitPendingArgOK_container_shape hok).2.1 _ _ _ _ rfl)
  | symB σ τ_b =>
    intro τ hok hsub
    have hty_eq : τ_b = τ := by
      rcases hok with h | h <;> simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at h <;> exact h.1
    subst hty_eq
    rw [SymBOrigTyOk.eq_def]; intro e hget
    have hc := hsub σ τ_b .symB
    rcases hcoh.symBCoherent σ τ_b hc with
      ⟨e', _, _, hg', horig, _⟩ | ⟨el, _, _, _, _, _, rfl, _⟩
    · rw [hget] at hg'; cases hg'; exact horig
    · exact hslice_orig σ el e hc hget
  | box w ih =>
    intro τ hok hsub
    cases τ with
    | box inner =>
      rw [SymBOrigTyOk.eq_def]; dsimp only [ovsStripPatterns]
      exact ih inner (by rcases hok with h | h <;> [left; right] <;> simpa [splitPendingArgOK, splitPendingArgOKDag] using h)
        fun σ τ_b hb => hsub σ τ_b (.box hb)
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | borrowMut _ w ih =>
    intro τ hok hsub
    cases τ with
    | ref _ inner rk =>
      cases rk with
      | Shared => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
      | Mut =>
        rw [SymBOrigTyOk.eq_def]; dsimp only [ovsStripPatterns]
        exact ih inner (by rcases hok with h | h <;> [left; right] <;> (simp only [splitPendingArgOK, splitPendingArgOKDag, Bool.and_eq_true] at h; exact h.2))
          fun σ τ_b hb => hsub σ τ_b (.borrowMut hb)
    | _ => rcases hok with h | h <;> simp [splitPendingArgOK, splitPendingArgOKDag] at h
  | tuple vs ih =>
    intro τ hok hsub
    obtain ⟨ts, rfl, hlen⟩ := (sp_splitPendingArgOK_container_shape hok).1 vs rfl
    rw [SymBOrigTyOk.eq_def]; dsimp only [ovsStripPatterns]
    have hok_l : ∀ p ∈ vs.zip ts, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true := by
      intro p hp
      have hzm : ∃ hx : p.1 ∈ vs, (⟨p.1, hx⟩, p.2) ∈ vs.attach.zip ts := by
        clear hok hsub ih; induction vs generalizing ts with | nil => cases hp | cons x xs ihx =>
          cases ts with | nil => cases hp | cons y ys =>
            simp only [List.zip_cons_cons, List.mem_cons, List.attach_cons] at hp ⊢
            rcases hp with rfl | htl
            · exact ⟨.head _, .head _⟩
            · obtain ⟨hx, hm⟩ := ihx htl (Nat.succ.inj hlen)
              exact ⟨.tail _ hx, .tail _ (by rw [List.zip_map_left]; exact List.mem_map_of_mem hm)⟩
      rcases hok with h | h
      · left; simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec
      · right; simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 _ hzm.choose_spec
    have hlist : ∀ gs us, (∀ g ∈ gs, ∀ t, (splitPendingArgOK R g t = true ∨ splitPendingArgOKDag R g t = true) →
          (∀ σ τ_b, symValContainsSymBTy σ τ_b g → SymStateContainsEnvSymBTy Ω σ τ_b) → SymBOrigTyOk krate Γ_symB g t) →
        gs.length = us.length → (∀ p ∈ gs.zip us, splitPendingArgOK R p.1 p.2 = true ∨ splitPendingArgOKDag R p.1 p.2 = true) →
        (∀ g ∈ gs, ∀ σ τ_b, symValContainsSymBTy σ τ_b g → SymStateContainsEnvSymBTy Ω σ τ_b) →
        SymBOrigTyOkList krate Γ_symB gs us := by
      intro gs; induction gs with
      | nil => intro us _ hl _ _; cases us <;> simp_all [SymBOrigTyOkList.eq_def]
      | cons g gs ihg =>
        intro us hind hl hok' hs'; cases us with | nil => simp at hl | cons u us =>
          rw [SymBOrigTyOkList.eq_def]
          exact ⟨hind g (.head _) u (hok' _ (.head _)) (hs' g (.head _)),
            ihg us (fun z hz => hind z (.tail _ hz)) (Nat.succ.inj hl) (fun q hq => hok' q (.tail _ hq)) (fun z hz => hs' z (.tail _ hz))⟩
    exact hlist vs ts ih hlen hok_l fun v hv σ τ_b hb => hsub σ τ_b (.tuple hv hb)
  | array et es ih =>
    intro τ hok hsub
    obtain ⟨elemTy, len, rfl, _⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.1 et es rfl
    rw [SymBOrigTyOk.eq_def]; dsimp only [ovsStripPatterns]
    have hok_l : ∀ f ∈ es, splitPendingArgOK R f elemTy = true ∨ splitPendingArgOKDag R f elemTy = true := fun f hf => by
      rcases hok with h | h
      · left; simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _)
      · right; simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h; exact h.2 ⟨f, hf⟩ (List.mem_attach _ _)
    have hlist : ∀ gs, (∀ g ∈ gs, (splitPendingArgOK R g elemTy = true ∨ splitPendingArgOKDag R g elemTy = true) →
          (∀ σ τ_b, symValContainsSymBTy σ τ_b g → SymStateContainsEnvSymBTy Ω σ τ_b) → SymBOrigTyOk krate Γ_symB g elemTy) →
        (∀ g ∈ gs, splitPendingArgOK R g elemTy = true ∨ splitPendingArgOKDag R g elemTy = true) →
        (∀ g ∈ gs, ∀ σ τ_b, symValContainsSymBTy σ τ_b g → SymStateContainsEnvSymBTy Ω σ τ_b) →
        SymBOrigTyOkList krate Γ_symB gs (List.replicate gs.length elemTy) := by
      intro gs; induction gs with
      | nil => intro _ _ _; simp [SymBOrigTyOkList.eq_def]
      | cons g gs ihg =>
        intro hind hok' hs'; rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def]
        exact ⟨hind g (.head _) (hok' g (.head _)) (hs' g (.head _)),
          ihg (fun z hz => hind z (.tail _ hz)) (fun z hz => hok' z (.tail _ hz)) (fun z hz => hs' z (.tail _ hz))⟩
    exact hlist es (fun f hf hfo => ih f hf elemTy hfo) hok_l fun f hf σ τ_b hb => hsub σ τ_b (.array hf hb)
  | slice et es ih =>
    intro τ hok hsub
    obtain ⟨elemTy, rfl⟩ := (sp_splitPendingArgOK_container_shape hok).2.2.2 et es rfl
    rw [SymBOrigTyOk.eq_def]; dsimp only [ovsStripPatterns]
    have hok_l : ∀ f ∈ es, splitPendingArgOK R f elemTy = true ∨ splitPendingArgOKDag R f elemTy = true := fun f hf => by
      rcases hok with h | h
      · left; simp only [splitPendingArgOK, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _)
      · right; simp only [splitPendingArgOKDag, List.all_eq_true] at h; exact h ⟨f, hf⟩ (List.mem_attach _ _)
    have hlist : ∀ gs, (∀ g ∈ gs, (splitPendingArgOK R g elemTy = true ∨ splitPendingArgOKDag R g elemTy = true) →
          (∀ σ τ_b, symValContainsSymBTy σ τ_b g → SymStateContainsEnvSymBTy Ω σ τ_b) → SymBOrigTyOk krate Γ_symB g elemTy) →
        (∀ g ∈ gs, splitPendingArgOK R g elemTy = true ∨ splitPendingArgOKDag R g elemTy = true) →
        (∀ g ∈ gs, ∀ σ τ_b, symValContainsSymBTy σ τ_b g → SymStateContainsEnvSymBTy Ω σ τ_b) →
        SymBOrigTyOkList krate Γ_symB gs (List.replicate gs.length elemTy) := by
      intro gs; induction gs with
      | nil => intro _ _ _; simp [SymBOrigTyOkList.eq_def]
      | cons g gs ihg =>
        intro hind hok' hs'; rw [List.length_cons, List.replicate_succ, SymBOrigTyOkList.eq_def]
        exact ⟨hind g (.head _) (hok' g (.head _)) (hs' g (.head _)),
          ihg (fun z hz => hind z (.tail _ hz)) (fun z hz => hok' z (.tail _ hz)) (fun z hz => hs' z (.tail _ hz))⟩
    exact hlist es (fun f hf hfo => ih f hf elemTy hfo) hok_l fun f hf σ τ_b hb => hsub σ τ_b (.slice hf hb)

private theorem sp_list_append_set_lt {α : Type _} :
    ∀ (pre_r post_r pre : List α) (w v₁ v₂ : α) (post : List α),
      pre_r ++ w :: post_r = pre ++ v₁ :: post → pre_r.length < pre.length →
      pre_r ++ w :: (post_r.set (pre.length - pre_r.length - 1) v₂) = pre ++ v₂ :: post
  | [], w' :: post_r, _ :: pre, w, v₁, v₂, post, heq, _ => by
    simp only [List.nil_append, List.length_nil, List.length_cons, List.cons_append] at heq ⊢
    injection heq with _ htl; refine congrArg (w :: ·) ?_
    revert post_r v₁ v₂ post htl
    induction pre with
    | nil => intro post_r v₁ v₂ post htl; cases post_r with | nil => cases htl | cons x xs =>
      injection htl with _ h2; subst h2; rfl
    | cons _ ps ih => intro post_r v₁ v₂ post htl; cases post_r with | nil => cases htl | cons x xs =>
      injection htl with _ h2
      rw [show ps.length + 1 - 0 - 1 = (ps.length - 0 - 1) + 1 by omega]
      simp only [List.set_cons_succ, List.length_nil, Nat.sub_zero]
      exact congrArg (x :: ·) (ih xs v₁ v₂ post h2)
  | [], [], _ :: _, _, _, _, _, heq, _ => by simp at heq
  | x :: pre_r, post_r, _ :: pre, w, v₁, v₂, post, heq, hlt => by
    simp only [List.cons_append, List.length_cons] at heq hlt ⊢
    injection heq with _ htl
    rw [show (pre.length + 1) - (pre_r.length + 1) - 1 = pre.length - pre_r.length - 1 by omega]
    exact congrArg (x :: ·) (sp_list_append_set_lt pre_r post_r pre w v₁ v₂ post htl (by omega))
  | _ :: _, _, [], _, _, _, _, _, hlt => by simp at hlt

private theorem sp_list_append_set_gt {α : Type _} :
    ∀ (pre_r post_r pre : List α) (w v₁ v₂ : α) (post : List α),
      pre_r ++ w :: post_r = pre ++ v₁ :: post → pre.length < pre_r.length →
      (pre_r.set pre.length v₂) ++ w :: post_r = pre ++ v₂ :: post
  | _ :: pre_r, post_r, [], w, v₁, v₂, post, heq, _ => by
    simp only [List.nil_append, List.length_nil, List.cons_append, List.set_cons_zero] at heq ⊢
    injection heq with _ htl; rw [htl]
  | x :: pre_r, post_r, _ :: pre, w, v₁, v₂, post, heq, hlt => by
    simp only [List.cons_append, List.length_cons, List.set_cons_succ] at heq hlt ⊢
    injection heq with _ htl
    exact congrArg (x :: ·) (sp_list_append_set_gt pre_r post_r pre w v₁ v₂ post htl (by omega))
  | [], _, _, _, _, _, _, _, hlt => by simp at hlt

private theorem sp_list_append_cons_eq_set {α : Type _} :
    ∀ {pre₁ pre₂ : List α} {v₁ v₂ : α} {post₁ post₂ : List α},
      pre₁ ++ v₁ :: post₁ = pre₂ ++ v₂ :: post₂ → pre₁.length = pre₂.length →
      pre₁ = pre₂ ∧ v₁ = v₂ ∧ post₁ = post₂
  | [], [], _, _, _, _, heq, _ => by simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq⟩
  | _ :: _, _ :: _, _, _, _, _, heq, hl => by
    simp only [List.cons_append, List.cons.injEq] at heq
    obtain ⟨h1, h2, h3⟩ := sp_list_append_cons_eq_set heq.2 (Nat.succ.inj hl)
    exact ⟨congrArg (_ :: ·) (heq.1 ▸ h1), h2, h3⟩
  | [], _ :: _, _, _, _, _, _, hl | _ :: _, [], _, _, _, _, _, hl => by simp at hl

private theorem sp_ctxAdapt_dichotomy_gen (v_old v_new : SymVal) :
    ∀ (C C_r : SymValCtx) (v_tgt : SymVal), C.plug v_old = C_r.plug v_tgt →
      ((cbCtxAdapt v_new C C_r).plug v_tgt = C.plug v_new ∧
        ∀ K : SymValCtx, cbCtxAdapt v_new C (C_r.comp K) = (cbCtxAdapt v_new C C_r).comp K) ∨
      (∃ C_tail : SymValCtx, C = C_r.comp C_tail ∧ v_tgt = C_tail.plug v_old ∧
        ∀ K : SymValCtx, cbCtxAdapt v_new C K = cbCtxAdapt v_new C_tail K) ∨
      (∃ C_tail : SymValCtx, C_r = C.comp C_tail ∧ v_old = C_tail.plug v_tgt)
  | .hole, C_r, v_tgt, heq => Or.inr (Or.inr ⟨C_r, rfl, by simpa [SymValCtx.plug] using heq⟩)
  | C, .hole, v_tgt, heq => Or.inr (Or.inl ⟨C, rfl, heq, fun _ => rfl⟩)
  | .box C', .box C_r', v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.box.injEq] at heq
    rcases sp_ctxAdapt_dichotomy_gen v_old v_new C' C_r' v_tgt heq with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩ | ⟨Ct, hct, hv⟩
    · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
    · exact Or.inr (Or.inl ⟨Ct, by simp [hct, SymValCtx.comp], hv, fun K => by simp [cbCtxAdapt, ha K]⟩)
    · exact Or.inr (Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv⟩)
  | .borrowMut ℓ C', .borrowMut ℓ_r C_r', v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
    rcases sp_ctxAdapt_dichotomy_gen v_old v_new C' C_r' v_tgt heq' with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩ | ⟨Ct, hct, hv⟩
    · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
    · exact Or.inr (Or.inl ⟨Ct, by simp [hct, SymValCtx.comp], hv, fun K => by simp [cbCtxAdapt, ha K]⟩)
    · exact Or.inr (Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv⟩)
  | .loanShr ℓ C', .loanShr ℓ_r C_r', v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.loanShr.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
    rcases sp_ctxAdapt_dichotomy_gen v_old v_new C' C_r' v_tgt heq' with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩ | ⟨Ct, hct, hv⟩
    · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
    · exact Or.inr (Or.inl ⟨Ct, by simp [hct, SymValCtx.comp], hv, fun K => by simp [cbCtxAdapt, ha K]⟩)
    · exact Or.inr (Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv⟩)
  | .tuple pre C' post, .tuple pre_r C_r' post_r, v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
    by_cases hlt1 : pre_r.length < pre.length
    · exact Or.inl ⟨by simp [cbCtxAdapt, hlt1, SymValCtx.plug, sp_list_append_set_lt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq.symm hlt1],
        fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
    · by_cases hlt2 : pre.length < pre_r.length
      · exact Or.inl ⟨by simp [cbCtxAdapt, hlt1, hlt2, SymValCtx.plug, sp_list_append_set_gt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq.symm hlt2],
          fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
      · obtain ⟨rfl, hc, rfl⟩ := sp_list_append_cons_eq_set heq.symm (by omega)
        rcases sp_ctxAdapt_dichotomy_gen v_old v_new C' C_r' v_tgt hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩ | ⟨Ct, hct, hv⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr (Or.inl ⟨Ct, by simp [hct, SymValCtx.comp], hv, fun K => by simp [cbCtxAdapt, ha K]⟩)
        · exact Or.inr (Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv⟩)
  | .variant tid vid disc pre C' post, .variant tid_r vid_r disc_r pre_r C_r' post_r, v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.variant.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, heq'⟩
    by_cases hlt1 : pre_r.length < pre.length
    · exact Or.inl ⟨by simp [cbCtxAdapt, hlt1, SymValCtx.plug, sp_list_append_set_lt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1],
        fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
    · by_cases hlt2 : pre.length < pre_r.length
      · exact Or.inl ⟨by simp [cbCtxAdapt, hlt1, hlt2, SymValCtx.plug, sp_list_append_set_gt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2],
          fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
      · obtain ⟨rfl, hc, rfl⟩ := sp_list_append_cons_eq_set heq'.symm (by omega)
        rcases sp_ctxAdapt_dichotomy_gen v_old v_new C' C_r' v_tgt hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩ | ⟨Ct, hct, hv⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr (Or.inl ⟨Ct, by simp [hct, SymValCtx.comp], hv, fun K => by simp [cbCtxAdapt, ha K]⟩)
        · exact Or.inr (Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv⟩)
  | .array et pre C' post, .array et_r pre_r C_r' post_r, v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
    by_cases hlt1 : pre_r.length < pre.length
    · exact Or.inl ⟨by simp [cbCtxAdapt, hlt1, SymValCtx.plug, sp_list_append_set_lt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1],
        fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
    · by_cases hlt2 : pre.length < pre_r.length
      · exact Or.inl ⟨by simp [cbCtxAdapt, hlt1, hlt2, SymValCtx.plug, sp_list_append_set_gt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2],
          fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
      · obtain ⟨rfl, hc, rfl⟩ := sp_list_append_cons_eq_set heq'.symm (by omega)
        rcases sp_ctxAdapt_dichotomy_gen v_old v_new C' C_r' v_tgt hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩ | ⟨Ct, hct, hv⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr (Or.inl ⟨Ct, by simp [hct, SymValCtx.comp], hv, fun K => by simp [cbCtxAdapt, ha K]⟩)
        · exact Or.inr (Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv⟩)
  | .slice et pre C' post, .slice et_r pre_r C_r' post_r, v_tgt, heq => by
    simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
    by_cases hlt1 : pre_r.length < pre.length
    · exact Or.inl ⟨by simp [cbCtxAdapt, hlt1, SymValCtx.plug, sp_list_append_set_lt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt1],
        fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1]⟩
    · by_cases hlt2 : pre.length < pre_r.length
      · exact Or.inl ⟨by simp [cbCtxAdapt, hlt1, hlt2, SymValCtx.plug, sp_list_append_set_gt pre_r post_r pre (C_r'.plug v_tgt) (C'.plug v_old) (C'.plug v_new) post heq'.symm hlt2],
          fun K => by simp [cbCtxAdapt, SymValCtx.comp, hlt1, hlt2]⟩
      · obtain ⟨rfl, hc, rfl⟩ := sp_list_append_cons_eq_set heq'.symm (by omega)
        rcases sp_ctxAdapt_dichotomy_gen v_old v_new C' C_r' v_tgt hc.symm with ⟨h1, h2⟩ | ⟨Ct, hct, hv, ha⟩ | ⟨Ct, hct, hv⟩
        · exact Or.inl ⟨by simp [cbCtxAdapt, SymValCtx.plug, h1], fun K => by simp [cbCtxAdapt, SymValCtx.comp, h2 K]⟩
        · exact Or.inr (Or.inl ⟨Ct, by simp [hct, SymValCtx.comp], hv, fun K => by simp [cbCtxAdapt, ha K]⟩)
        · exact Or.inr (Or.inr ⟨Ct, by simp [hct, SymValCtx.comp], hv⟩)
  | .box _, .borrowMut _ _, _, heq | .box _, .loanShr _ _, _, heq
  | .box _, .tuple _ _ _, _, heq | .box _, .variant _ _ _ _ _ _, _, heq
  | .box _, .array _ _ _ _, _, heq | .box _, .slice _ _ _ _, _, heq
  | .borrowMut _ _, .box _, _, heq | .borrowMut _ _, .loanShr _ _, _, heq
  | .borrowMut _ _, .tuple _ _ _, _, heq | .borrowMut _ _, .variant _ _ _ _ _ _, _, heq
  | .borrowMut _ _, .array _ _ _ _, _, heq | .borrowMut _ _, .slice _ _ _ _, _, heq
  | .loanShr _ _, .box _, _, heq | .loanShr _ _, .borrowMut _ _, _, heq
  | .loanShr _ _, .tuple _ _ _, _, heq | .loanShr _ _, .variant _ _ _ _ _ _, _, heq
  | .loanShr _ _, .array _ _ _ _, _, heq | .loanShr _ _, .slice _ _ _ _, _, heq
  | .tuple _ _ _, .box _, _, heq | .tuple _ _ _, .borrowMut _ _, _, heq
  | .tuple _ _ _, .loanShr _ _, _, heq | .tuple _ _ _, .variant _ _ _ _ _ _, _, heq
  | .tuple _ _ _, .array _ _ _ _, _, heq | .tuple _ _ _, .slice _ _ _ _, _, heq
  | .variant _ _ _ _ _ _, .box _, _, heq | .variant _ _ _ _ _ _, .borrowMut _ _, _, heq
  | .variant _ _ _ _ _ _, .loanShr _ _, _, heq | .variant _ _ _ _ _ _, .tuple _ _ _, _, heq
  | .variant _ _ _ _ _ _, .array _ _ _ _, _, heq | .variant _ _ _ _ _ _, .slice _ _ _ _, _, heq
  | .array _ _ _ _, .box _, _, heq | .array _ _ _ _, .borrowMut _ _, _, heq
  | .array _ _ _ _, .loanShr _ _, _, heq | .array _ _ _ _, .tuple _ _ _, _, heq
  | .array _ _ _ _, .variant _ _ _ _ _ _, _, heq | .array _ _ _ _, .slice _ _ _ _, _, heq
  | .slice _ _ _ _, .box _, _, heq | .slice _ _ _ _, .borrowMut _ _, _, heq
  | .slice _ _ _ _, .loanShr _ _, _, heq | .slice _ _ _ _, .tuple _ _ _, _, heq
  | .slice _ _ _ _, .variant _ _ _ _ _ _, _, heq | .slice _ _ _ _, .array _ _ _ _, _, heq => by
    simp [SymValCtx.plug] at heq

private theorem sp_ctxAdapt_comp_left (v_new : SymVal) :
    ∀ (C_r C_t K : SymValCtx),
      cbCtxAdapt v_new (C_r.comp C_t) (C_r.comp K) = C_r.comp (cbCtxAdapt v_new C_t K)
  | .hole, _, _ => rfl
  | .box C_r', C_t, K => by simp [SymValCtx.comp, cbCtxAdapt, sp_ctxAdapt_comp_left v_new C_r' C_t K]
  | .borrowMut ℓ C_r', C_t, K => by simp [SymValCtx.comp, cbCtxAdapt, sp_ctxAdapt_comp_left v_new C_r' C_t K]
  | .loanShr ℓ C_r', C_t, K => by simp [SymValCtx.comp, cbCtxAdapt, sp_ctxAdapt_comp_left v_new C_r' C_t K]
  | .tuple pre C_r' post, C_t, K => by simp [SymValCtx.comp, cbCtxAdapt, sp_ctxAdapt_comp_left v_new C_r' C_t K]
  | .variant tid vid disc pre C_r' post, C_t, K => by simp [SymValCtx.comp, cbCtxAdapt, sp_ctxAdapt_comp_left v_new C_r' C_t K]
  | .array et pre C_r' post, C_t, K => by simp [SymValCtx.comp, cbCtxAdapt, sp_ctxAdapt_comp_left v_new C_r' C_t K]
  | .slice et pre C_r' post, C_t, K => by simp [SymValCtx.comp, cbCtxAdapt, sp_ctxAdapt_comp_left v_new C_r' C_t K]

private theorem sp_holeAdapt_read?_gen {Ω Ω' : SymState} {h_bor : SymHole} {v_old v_new : SymVal}
    (hlook : h_bor.read? Ω = some v_old) (hupd : h_bor.write? Ω v_new = some Ω') :
    ∀ (h : SymHole) (v_tgt : SymVal), h.read? Ω = some v_tgt →
      ((cbHoleAdapt v_new h_bor h).read? Ω' = some v_tgt ∧
        ∀ K : SymValCtx, cbHoleAdapt v_new h_bor (h.comp K) = (cbHoleAdapt v_new h_bor h).comp K) ∨
      (∃ C_tail : SymValCtx,
        v_tgt = C_tail.plug v_old ∧
        (∀ K : SymValCtx, cbHoleAdapt v_new h_bor (h.comp K) = h.comp (cbCtxAdapt v_new C_tail K)) ∧
        h.read? Ω' = some (C_tail.plug v_new)) ∨
      (∃ C_tail : SymValCtx, h = h_bor.comp C_tail ∧ v_old = C_tail.plug v_tgt) := by
  intro h v_tgt hr
  rcases cntWrite?_root_replace hlook hupd with
    ⟨x, v_root, hbx, hx, hroot, rfl⟩ | ⟨u, v_root, hbu, hu, hroot, rfl⟩
  · cases h with
    | anonHole u' C_r => exact Or.inl ⟨hr, fun K => by rw [hbx]; rfl⟩
    | localHole y C_r =>
      by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff] at hr; rw [hroot, hbx] at hr ⊢
        simp only [cbHoleAdapt, ↓reduceIte, SymHole.comp, SymHole.read?, SymState.getLocal?_setLocal_self, SymValCtx.extract?_eq_some_iff]
        rcases sp_ctxAdapt_dichotomy_gen v_old v_new h_bor.ctx C_r v_tgt (by simpa [hbx] using hr) with
          ⟨h1, h2⟩ | ⟨Ct, hc, hv, _⟩ | ⟨Ct, hc, hv⟩
        · exact Or.inl ⟨h1.symm, fun K => by simp [cbHoleAdapt, hbx, h2 K]⟩
        · exact Or.inr (Or.inl ⟨Ct, hv, fun K => by
            simp only [cbHoleAdapt, ↓reduceIte, SymHole.comp]; rw [hc, sp_ctxAdapt_comp_left],
            by rw [hc, SymValCtx.plug_comp]⟩)
        · exact Or.inr (Or.inr ⟨Ct, by simp [hbx, SymHole.comp, hc], hv⟩)
      · rw [hbx]; simp only [cbHoleAdapt, hyx, ↓reduceIte, SymHole.comp, SymHole.read?,
          SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr ⊢
        exact Or.inl ⟨hr, fun K => by simp [cbHoleAdapt, hyx]⟩
  · cases h with
    | localHole y C_r => exact Or.inl ⟨hr, fun K => by rw [hbu]; rfl⟩
    | anonHole w C_r =>
      by_cases hwu : w = u
      · subst hwu; simp only [SymHole.read?, hu, SymValCtx.extract?_eq_some_iff] at hr; rw [hroot, hbu] at hr ⊢
        simp only [cbHoleAdapt, ↓reduceIte, SymHole.comp, SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff]
        rcases sp_ctxAdapt_dichotomy_gen v_old v_new h_bor.ctx C_r v_tgt (by simpa [hbu] using hr) with
          ⟨h1, h2⟩ | ⟨Ct, hc, hv, _⟩ | ⟨Ct, hc, hv⟩
        · exact Or.inl ⟨h1.symm, fun K => by simp [cbHoleAdapt, hbu, h2 K]⟩
        · exact Or.inr (Or.inl ⟨Ct, hv, fun K => by
            simp only [cbHoleAdapt, ↓reduceIte, SymHole.comp]; rw [hc, sp_ctxAdapt_comp_left],
            by rw [hc, SymValCtx.plug_comp]⟩)
        · exact Or.inr (Or.inr ⟨Ct, by simp [hbu, SymHole.comp, hc], hv⟩)
      · rw [hbu]; simp only [cbHoleAdapt, hwu, ↓reduceIte, SymHole.comp, SymHole.read?,
          SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)] at hr ⊢
        exact Or.inl ⟨hr, fun K => by simp [cbHoleAdapt, hwu]⟩

private theorem sp_noStepIn_of_comp {h_bor h : SymHole} (C_step : SymValCtx)
    (hno : ¬ ∃ C_tail, h.comp C_step = h_bor.comp C_tail) : ¬ ∃ C_tail, h = h_bor.comp C_tail := by
  rintro ⟨C_tail, rfl⟩; exact hno ⟨C_tail.comp C_step, (SymHole.comp_assoc _ _ _).symm⟩

private theorem sp_noBoxDeref_of_val_no_bdp {Ω : SymState} {h_bor h_src : SymHole} {ℓ : LLBC.Loan}
    {v_inner : SymVal} {bp : SymPlace} {it : SymTy}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hno_bdp : boxDerefPtrPlacesInVal v_inner = [])
    (hread : h_src.read? Ω = some (.boxDerefPtr bp it)) :
    ¬ ∃ C_tail, h_src = h_bor.comp C_tail := by
  rintro ⟨C_tail, rfl⟩
  rw [SymHole.read?_comp, hbor, SymValCtx.extract?_eq_some_iff] at hread
  cases C_tail with
  | hole => cases hread
  | borrowMut _ C_i =>
    simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hread
    rcases hread with ⟨_, rfl⟩
    have hmem : ∀ C' : SymValCtx, bp ∈ boxDerefPtrPlacesInVal (C'.plug (.boxDerefPtr bp it)) := by
      intro C'; induction C' with
      | hole => simp [boxDerefPtrPlacesInVal]
      | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [boxDerefPtrPlacesInVal] using ih
      | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
        simp only [SymValCtx.plug, boxDerefPtrPlacesInVal, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
        exact ⟨_, by simp, ih⟩
    have hm := hmem C_i; rw [hno_bdp] at hm; cases hm
  | _ => simp [SymValCtx.plug] at hread

private theorem sp_resolvePlace_borrowMut_write_bot
    {Ω Ω' : SymState} {h_bor : SymHole} {ℓ : LLBC.Loan} {v_inner : SymVal} {ty_bot : SymTy}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hno_bdp : boxDerefPtrPlacesInVal v_inner = [])
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω') :
    ∀ {bp : SymPlace} {hb : SymHole},
      ResolvePlace Ω bp hb →
      (¬ ∃ C_tail, hb = h_bor.comp C_tail) →
      ResolvePlace Ω' bp (cbHoleAdapt (.bot ty_bot) h_bor hb) := by
  intro bp hb hres
  induction hres with
  | @loc y _ hlook_y =>
    intro _
    rcases cntWrite?_root_replace hbor hupd with ⟨x, _, hbx, hx, _, rfl⟩ | ⟨_, _, hbu, _, _, rfl⟩
    · rw [hbx]
      by_cases hyx : y = x
      · subst hyx
        have hce : cbHoleAdapt (.bot ty_bot) (.localHole y h_bor.ctx) (.localHole y .hole) = .localHole y .hole := by
          cases h_bor.ctx <;> simp [cbHoleAdapt, cbCtxAdapt]
        rw [hce]; exact ResolvePlace.loc (SymState.getLocal?_setLocal_self _ _ _)
      · simp only [cbHoleAdapt, hyx, ↓reduceIte]
        exact ResolvePlace.loc (by rwa [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)])
    · rw [hbu]; exact ResolvePlace.loc hlook_y
  | @fieldTuple p h fid pre post f hp hread hfid ih =>
    intro hno
    have ih' := ih (sp_noStepIn_of_comp (.tuple pre .hole post) hno)
    rcases sp_holeAdapt_read?_gen hbor hupd h (.tuple (pre ++ f :: post)) hread with
      ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr'⟩ | ⟨Ct, rfl, hbad⟩
    · rw [hk]; exact ResolvePlace.fieldTuple ih' hr' hfid
    · have ih'' : ResolvePlace Ω' p h := by
        have hcomp := hk .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih'
      rw [hk]
      cases Ct with
      | hole => cases hv
      | tuple pre_c C_c post_c =>
        simp only [SymValCtx.plug, SymVal.tuple.injEq] at hv
        by_cases hlt1 : pre.length < pre_c.length
        · have heq := sp_list_append_set_lt pre post pre_c f (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt1
          rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, ↓reduceIte]; exact ResolvePlace.fieldTuple ih'' hr' hfid
        · by_cases hlt2 : pre_c.length < pre.length
          · have heq := sp_list_append_set_gt pre post pre_c f (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt2
            rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]; exact ResolvePlace.fieldTuple ih'' hr' (by simp [hfid])
          · obtain ⟨rfl, _, rfl⟩ := sp_list_append_cons_eq_set hv (by omega)
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte]; exact ResolvePlace.fieldTuple ih'' hr' hfid
      | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (sp_noStepIn_of_comp (.tuple pre .hole post) hno ⟨Ct, rfl⟩)
  | @fieldVariant p h tyId vid disc fid pre post f hp hread hfid ih =>
    intro hno
    have ih' := ih (sp_noStepIn_of_comp (.variant tyId vid disc pre .hole post) hno)
    rcases sp_holeAdapt_read?_gen hbor hupd h (.variant tyId vid disc (pre ++ f :: post)) hread with
      ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr'⟩ | ⟨Ct, rfl, hbad⟩
    · rw [hk]; exact ResolvePlace.fieldVariant ih' hr' hfid
    · have ih'' : ResolvePlace Ω' p h := by
        have hcomp := hk .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih'
      rw [hk]
      cases Ct with
      | hole => cases hv
      | variant tid_c vid_c disc_c pre_c C_c post_c =>
        simp only [SymValCtx.plug, SymVal.variant.injEq] at hv; rcases hv with ⟨rfl, rfl, rfl, hv⟩
        by_cases hlt1 : pre.length < pre_c.length
        · have heq := sp_list_append_set_lt pre post pre_c f (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt1
          rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, ↓reduceIte]; exact ResolvePlace.fieldVariant ih'' hr' hfid
        · by_cases hlt2 : pre_c.length < pre.length
          · have heq := sp_list_append_set_gt pre post pre_c f (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt2
            rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]; exact ResolvePlace.fieldVariant ih'' hr' (by simp [hfid])
          · obtain ⟨rfl, _, rfl⟩ := sp_list_append_cons_eq_set hv (by omega)
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte]; exact ResolvePlace.fieldVariant ih'' hr' hfid
      | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (sp_noStepIn_of_comp (.variant tyId vid disc pre .hole post) hno ⟨Ct, rfl⟩)
  | @indexArray p h elemTy idx fromEnd pre post e hp hread hidx ih =>
    intro hno
    have ih' := ih (sp_noStepIn_of_comp (.array elemTy pre .hole post) hno)
    rcases sp_holeAdapt_read?_gen hbor hupd h (.array elemTy (pre ++ e :: post)) hread with
      ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr'⟩ | ⟨Ct, rfl, hbad⟩
    · rw [hk]; exact ResolvePlace.indexArray ih' hr' hidx
    · have ih'' : ResolvePlace Ω' p h := by
        have hcomp := hk .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih'
      rw [hk]
      cases Ct with
      | hole => cases hv
      | array et_c pre_c C_c post_c =>
        simp only [SymValCtx.plug, SymVal.array.injEq] at hv; rcases hv with ⟨rfl, hv⟩
        by_cases hlt1 : pre.length < pre_c.length
        · have heq := sp_list_append_set_lt pre post pre_c e (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt1
          rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, ↓reduceIte]; exact ResolvePlace.indexArray ih'' hr' (by simpa [List.length_set] using hidx)
        · by_cases hlt2 : pre_c.length < pre.length
          · have heq := sp_list_append_set_gt pre post pre_c e (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt2
            rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]; exact ResolvePlace.indexArray ih'' hr' (by simpa [List.length_set] using hidx)
          · obtain ⟨rfl, _, rfl⟩ := sp_list_append_cons_eq_set hv (by omega)
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte]; exact ResolvePlace.indexArray ih'' hr' hidx
      | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (sp_noStepIn_of_comp (.array elemTy pre .hole post) hno ⟨Ct, rfl⟩)
  | @indexSlice p h elemTy idx fromEnd pre post e hp hread hidx ih =>
    intro hno
    have ih' := ih (sp_noStepIn_of_comp (.slice elemTy pre .hole post) hno)
    rcases sp_holeAdapt_read?_gen hbor hupd h (.slice elemTy (pre ++ e :: post)) hread with
      ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr'⟩ | ⟨Ct, rfl, hbad⟩
    · rw [hk]; exact ResolvePlace.indexSlice ih' hr' hidx
    · have ih'' : ResolvePlace Ω' p h := by
        have hcomp := hk .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih'
      rw [hk]
      cases Ct with
      | hole => cases hv
      | slice et_c pre_c C_c post_c =>
        simp only [SymValCtx.plug, SymVal.slice.injEq] at hv; rcases hv with ⟨rfl, hv⟩
        by_cases hlt1 : pre.length < pre_c.length
        · have heq := sp_list_append_set_lt pre post pre_c e (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt1
          rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, ↓reduceIte]; exact ResolvePlace.indexSlice ih'' hr' (by simpa [List.length_set] using hidx)
        · by_cases hlt2 : pre_c.length < pre.length
          · have heq := sp_list_append_set_gt pre post pre_c e (C_c.plug (.borrowMut ℓ v_inner)) (C_c.plug (.bot ty_bot)) post_c hv hlt2
            rw [← heq] at hr'; simp only [cbCtxAdapt, hlt1, hlt2, ↓reduceIte]; exact ResolvePlace.indexSlice ih'' hr' (by simpa [List.length_set] using hidx)
          · obtain ⟨rfl, _, rfl⟩ := sp_list_append_cons_eq_set hv (by omega)
            simp only [cbCtxAdapt, Nat.lt_irrefl, ↓reduceIte]; exact ResolvePlace.indexSlice ih'' hr' hidx
      | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (sp_noStepIn_of_comp (.slice elemTy pre .hole post) hno ⟨Ct, rfl⟩)
  | @derefMut p h ℓ' inner hp hread ih =>
    intro hno
    have ih' := ih (sp_noStepIn_of_comp (.borrowMut ℓ' .hole) hno)
    rcases sp_holeAdapt_read?_gen hbor hupd h (.borrowMut ℓ' inner) hread with
      ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr'⟩ | ⟨Ct, rfl, hbad⟩
    · rw [hk]; exact ResolvePlace.derefMut ih' hr'
    · have ih'' : ResolvePlace Ω' p h := by
        have hcomp := hk .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih'
      rw [hk]
      cases Ct with
      | hole => exact False.elim (hno ⟨.borrowMut ℓ' .hole, rfl⟩)
      | borrowMut ℓ_c C_c =>
        simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hv; rcases hv with ⟨rfl, _⟩
        simp only [cbCtxAdapt]; exact ResolvePlace.derefMut ih'' hr'
      | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (sp_noStepIn_of_comp (.borrowMut ℓ' .hole) hno ⟨Ct, rfl⟩)
  | @derefBox p h inner hp hread ih =>
    intro hno
    have ih' := ih (sp_noStepIn_of_comp (.box .hole) hno)
    rcases sp_holeAdapt_read?_gen hbor hupd h (.box inner) hread with
      ⟨hr', hk⟩ | ⟨Ct, hv, hk, hr'⟩ | ⟨Ct, rfl, hbad⟩
    · rw [hk]; exact ResolvePlace.derefBox ih' hr'
    · have ih'' : ResolvePlace Ω' p h := by
        have hcomp := hk .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ih'
      rw [hk]
      cases Ct with
      | hole => cases hv
      | box C_c => simp only [SymValCtx.plug, SymVal.box.injEq] at hv; simp only [cbCtxAdapt]; exact ResolvePlace.derefBox ih'' hr'
      | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (sp_noStepIn_of_comp (.box .hole) hno ⟨Ct, rfl⟩)
  | @derefBoxPtr p boxPlace h h_box innerTy inner hp hread hbox hreadBox ihp ihBox =>
    intro hno
    have hno_h := sp_noBoxDeref_of_val_no_bdp hbor hno_bdp hread
    have ihp' := ihp hno_h
    have ihBox' := ihBox (sp_noStepIn_of_comp (.box .hole) hno)
    have hread' : (cbHoleAdapt (.bot ty_bot) h_bor h).read? Ω' = some (.boxDerefPtr boxPlace innerTy) := by
      rcases sp_holeAdapt_read?_gen hbor hupd h (.boxDerefPtr boxPlace innerTy) hread with
        ⟨hr', _⟩ | ⟨Ct, hv, _, _⟩ | ⟨Ct, rfl, _⟩
      · exact hr'
      · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
      · exact False.elim (hno_h ⟨Ct, rfl⟩)
    rcases sp_holeAdapt_read?_gen hbor hupd h_box (.box inner) hreadBox with
      ⟨hr_b, hk_b⟩ | ⟨Ct, hv_b, hk_b, hr_b⟩ | ⟨Ct, rfl, _⟩
    · rw [hk_b]; exact ResolvePlace.derefBoxPtr ihp' hread' ihBox' hr_b
    · have ihBox'' : ResolvePlace Ω' boxPlace h_box := by
        have hcomp := hk_b .hole; rw [SymHole.comp_hole] at hcomp; rw [← hcomp]; exact ihBox'
      rw [hk_b]
      cases Ct with
      | hole => cases hv_b
      | box C_c => simp only [SymValCtx.plug, SymVal.box.injEq] at hv_b; simp only [cbCtxAdapt]; exact ResolvePlace.derefBoxPtr ihp' hread' ihBox'' hr_b
      | _ => simp [SymValCtx.plug] at hv_b
    · exact False.elim (sp_noStepIn_of_comp (.box .hole) hno ⟨Ct, rfl⟩)

private theorem sp_ctxShape_llbc_adapt_box {krate : Crate}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal}
    (hsh : CbReplShape (krate := krate) C τ v_llbc τ_sub v_sub repl) :
    ∀ (C_r : SymValCtx) (ℓ : LLBC.Loan) (v_inner v_new inner : SymVal) (w : LLBCVal),
      (∀ C_tail, C_r ≠ C.comp C_tail) →
      C.plug (.borrowMut ℓ v_inner) = C_r.plug (.box inner) →
      symValCtxLLBC? C_r v_llbc = some w →
      ∀ u p_heap iv, w = .box p_heap iv →
        ∃ iv', symValCtxLLBC? (cbCtxAdapt v_new C C_r) (repl u) = some (.box p_heap iv') := by
  induction hsh with
  | hole _ _ =>
    intro C_r _ _ _ _ _ hno _ _ _ _ _ _; exact False.elim (hno C_r rfl)
  | pattern _ ih => exact ih
  | @tuple pre post C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ hvs_pre _ _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | tuple pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
      simp only [symValCtxLLBC?] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨rfl, hmid, rfl⟩ := cb_list_append_cons_eq_set heq.symm hne
        have hlen_pre : pre.length = vs_pre.length := hvs_pre.symm
        simp only [hlen_pre, cb_getElem?_append_cons_zero, Option.bind_some] at hll ⊢
        have hno' : ∀ C_tail, C_r' ≠ C_i.comp C_tail := fun Ct h =>
          hno Ct (by simp [SymValCtx.comp, h])
        obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w hno' hmid.symm hll u p_heap iv hw
        exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨iv, ?_⟩
        rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs, hll, hw]
    | _ => simp [SymValCtx.plug] at heq
  | @struct _ _ _ _ _ pre post C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ _ hvs_pre _ _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | tuple pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.tuple.injEq] at heq
      simp only [symValCtxLLBC?] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨rfl, hmid, rfl⟩ := cb_list_append_cons_eq_set heq.symm hne
        have hlen_pre : pre.length = vs_pre.length := hvs_pre.symm
        simp only [hlen_pre, cb_getElem?_append_cons_zero, Option.bind_some] at hll ⊢
        have hno' : ∀ C_tail, C_r' ≠ C_i.comp C_tail := fun Ct h =>
          hno Ct (by simp [SymValCtx.comp, h])
        obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w hno' hmid.symm hll u p_heap iv hw
        exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨iv, ?_⟩
        rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs, hll, hw]
    | _ => simp [SymValCtx.plug] at heq
  | @variant tyId vid disc _ _ _ _ pre post C_i _ _ _ vs_pre v_mid vs_post _ _ repl_i _ _ _ hvs_pre _ _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | variant tid_r vid_r disc_r pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.variant.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, heq'⟩
      simp only [symValCtxLLBC?, beq_self_eq_true, ↓reduceIte] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨rfl, hmid, rfl⟩ := cb_list_append_cons_eq_set heq'.symm hne
        have hlen_pre : pre.length = vs_pre.length := hvs_pre.symm
        simp only [hlen_pre, cb_getElem?_append_cons_zero, Option.bind_some] at hll ⊢
        have hno' : ∀ C_tail, C_r' ≠ C_i.comp C_tail := fun Ct h =>
          hno Ct (by simp [SymValCtx.comp, h])
        obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w hno' hmid.symm hll u p_heap iv hw
        exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨iv, ?_⟩
        rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs, hll, hw]
    | _ => simp [SymValCtx.plug] at heq
  | @array _ _ pre post C_i vs_pre v_mid vs_post _ _ repl_i hvs_pre _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | array et_r pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.array.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
      simp only [symValCtxLLBC?] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨rfl, hmid, rfl⟩ := cb_list_append_cons_eq_set heq'.symm hne
        have hlen_pre : pre.length = vs_pre.length := hvs_pre.symm
        simp only [hlen_pre, cb_getElem?_append_cons_zero, Option.bind_some] at hll ⊢
        have hno' : ∀ C_tail, C_r' ≠ C_i.comp C_tail := fun Ct h =>
          hno Ct (by simp [SymValCtx.comp, h])
        obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w hno' hmid.symm hll u p_heap iv hw
        exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨iv, ?_⟩
        rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs, hll, hw]
    | _ => simp [SymValCtx.plug] at heq
  | @slice _ _ pre post C_i vs_pre v_mid vs_post _ _ repl_i hvs_pre _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | slice et_r pre_r C_r' post_r =>
      simp only [SymValCtx.plug, SymVal.slice.injEq] at heq; rcases heq with ⟨rfl, heq'⟩
      simp only [symValCtxLLBC?] at hll ⊢
      by_cases hne : pre_r.length = pre.length
      · obtain ⟨rfl, hmid, rfl⟩ := cb_list_append_cons_eq_set heq'.symm hne
        have hlen_pre : pre.length = vs_pre.length := hvs_pre.symm
        simp only [hlen_pre, cb_getElem?_append_cons_zero, Option.bind_some] at hll ⊢
        have hno' : ∀ C_tail, C_r' ≠ C_i.comp C_tail := fun Ct h =>
          hno Ct (by simp [SymValCtx.comp, h])
        obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w hno' hmid.symm hll u p_heap iv hw
        exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
      · have hne_vs : pre_r.length ≠ vs_pre.length := fun h => hne (h.trans hvs_pre)
        refine ⟨iv, ?_⟩
        rw [cb_list_append_getElem?_eq_ne vs_pre vs_post v_mid (repl_i u) hne_vs, hll, hw]
    | _ => simp [SymValCtx.plug] at heq
  | sliceArray _ _ _ =>
    intro C_r _ _ _ _ _ _ heq hll _ _ _ _
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | slice _ _ _ _ => simp [symValCtxLLBC?] at hll
    | _ => simp [SymValCtx.plug] at heq
  | @box C_i _ p_h inner_v _ _ repl_i _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole =>
      simp only [symValCtxLLBC?, Option.some.injEq] at hll; subst hll
      injection hw with hp _; subst hp
      exact ⟨repl_i u, rfl⟩
    | box C_r' =>
      simp only [SymValCtx.plug, SymVal.box.injEq] at heq
      simp only [symValCtxLLBC?] at hll ⊢
      have hno' : ∀ C_tail, C_r' ≠ C_i.comp C_tail := fun Ct h =>
        hno Ct (by simp [SymValCtx.comp, h])
      obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w hno' heq hll u p_heap iv hw
      exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
    | _ => simp [SymValCtx.plug] at heq
  | @borrowMut ℓ' C_i _ _ v_in _ _ repl_i _ ih =>
    intro C_r ℓ v_inner v_new inner w hno heq hll u p_heap iv hw
    rw [cb_symValCtxLLBC?_adapt]
    cases C_r with
    | hole => simp [SymValCtx.plug] at heq
    | borrowMut ℓ_r C_r' =>
      simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at heq; rcases heq with ⟨_, heq'⟩
      simp only [symValCtxLLBC?] at hll ⊢
      have hno' : ∀ C_tail, C_r' ≠ C_i.comp C_tail := fun Ct h =>
        hno Ct (by simp [SymValCtx.comp, h])
      obtain ⟨iv', hiv'⟩ := ih C_r' ℓ v_inner v_new inner w hno' heq' hll u p_heap iv hw
      exact ⟨iv', by simpa [cb_symValCtxLLBC?_adapt] using hiv'⟩
    | _ => simp [SymValCtx.plug] at heq

theorem sp_boxDerefPtrCoherence_of_borrowMut_write_bot
    (env : HiTypeEnv T GF Eff pc) (fr : StackFrame (BasicMem T))
    (localPty? : LocalId → Option PolyTyId)
    {llbcLoc : LocalId → LLBCVal} {llbcAnon : LLBC.Unnamed → LLBCVal}
    {Ω Ω' : SymState} {h_bor : SymHole} {ℓ : LLBC.Loan} {v_inner : SymVal} {ty_bot : SymTy}
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hno_boxDeref : NoBoxDerefIntoMutHole Ω h_bor)
    (hno_bdp : boxDerefPtrPlacesInVal v_inner = [])
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (llbcLoc' : LocalId → LLBCVal) (llbcAnon' : LLBC.Unnamed → LLBCVal)
    (hll_spec :
      (∃ (x : LocalId) (C : SymValCtx) (τ : SymTy) (τ_sub : SymTy) (v_sub : LLBCVal)
          (repl : LLBCVal → LLBCVal) (u : LLBCVal),
        h_bor = .localHole x C ∧
        CbReplShape (krate := env.krate) C τ (llbcLoc x) τ_sub v_sub repl ∧
        llbcLoc' = (fun y => if y = x then repl u else llbcLoc y) ∧
        llbcAnon' = llbcAnon) ∨
      (∃ (u_id : LLBC.Unnamed) (C : SymValCtx) (τ : SymTy) (τ_sub : SymTy) (v_sub : LLBCVal)
          (repl : LLBCVal → LLBCVal) (u : LLBCVal),
        h_bor = .anonHole u_id C ∧
        CbReplShape (krate := env.krate) C τ (llbcAnon u_id) τ_sub v_sub repl ∧
        llbcLoc' = llbcLoc ∧
        llbcAnon' = (fun w => if w = u_id then repl u else llbcAnon w)) ∨
      (∃ (u_id : LLBC.Unnamed),
        h_bor = .anonHole u_id .hole ∧
        llbcLoc' = llbcLoc ∧
        llbcAnon' = (fun w => if w = u_id then .bot else llbcAnon w))) :
    BoxDerefPtrCoherence env fr localPty? llbcLoc llbcAnon Ω ⊢@{IProp GF}
      BoxDerefPtrCoherence env fr localPty? llbcLoc' llbcAnon' Ω' := by
  have hno_container : cbIsContainer (.bot ty_bot) = false := rfl
  have hbot_nobox : boxDerefPtrPlacesInVal (.bot ty_bot) = [] := by simp [boxDerefPtrPlacesInVal]
  have hsub : ∀ bp ∈ Ω'.allBoxDerefPtrPlaces, bp ∈ Ω.allBoxDerefPtrPlaces := fun bp hm => by
    rcases allBoxDerefPtrPlaces_write?_sub hupd bp hm with hw | hold
    · rw [hbot_nobox] at hw; cases hw
    · exact hold
  have h_alive_box : ∀ {bp hb inner}, bp ∈ Ω'.allBoxDerefPtrPlaces →
      ResolvePlace Ω bp hb → hb.read? Ω = some (.box inner) →
      ∃ inner', ResolvePlace Ω' bp (cbHoleAdapt (.bot ty_bot) h_bor hb) ∧
        (cbHoleAdapt (.bot ty_bot) h_bor hb).read? Ω' = some (.box inner') := by
    intro bp hb inner hbp' hres hread
    have hno_hb := hno_boxDeref bp (hsub bp hbp') hb inner hres hread
    refine ⟨_, sp_resolvePlace_borrowMut_write_bot hbor hno_bdp hupd hres hno_hb, ?_⟩
    rcases sp_holeAdapt_read?_gen hbor hupd hb (.box inner) hread with
      ⟨hr', _⟩ | ⟨Ct, hv, ha, hr'⟩ | ⟨Ct, rfl, _⟩
    · exact hr'
    · rw [ha]
      cases Ct with | hole => cases hv | box _ => exact hr' | _ => simp [SymValCtx.plug] at hv
    · exact False.elim (hno_hb ⟨Ct, rfl⟩)
  have hrev_read : ∀ (h_src : SymHole) (bp : SymPlace) (it : SymTy),
      h_src.read? Ω' = some (.boxDerefPtr bp it) →
      (cbHoleAdapt (.borrowMut ℓ v_inner) h_bor h_src).read? Ω = some (.boxDerefPtr bp it) ∧
      (∀ C_r u_id, h_bor = .anonHole u_id C_r → ∀ C_s, h_src = .anonHole u_id C_s →
        C_r.plug (.bot ty_bot) = C_s.plug (.boxDerefPtr bp it)) := by
    intro h_src bp it hr'
    rcases cntWrite?_root_replace hbor hupd with
      ⟨x, _, hbx, hx, hroot, rfl⟩ | ⟨u, _, hbu, hu, hroot, rfl⟩
    · refine ⟨?_, fun _ _ hb => by rw [hb] at hbx; cases hbx⟩
      cases h_src with
      | anonHole _ _ => rw [hbx]; exact hr'
      | localHole y C_s =>
        rw [hbx]
        by_cases hyx : y = x
        · subst hyx
          simp only [SymHole.read?, SymState.getLocal?_setLocal_self, SymValCtx.extract?_eq_some_iff] at hr'
          simp only [cbHoleAdapt, ↓reduceIte, SymHole.read?, hx, SymValCtx.extract?_eq_some_iff]; rw [hroot]
          rcases sp_ctxAdapt_dichotomy_gen (.bot ty_bot) (.borrowMut ℓ v_inner) h_bor.ctx C_s (.boxDerefPtr bp it) hr' with
            ⟨h1, _⟩ | ⟨Ct, _, hv, _⟩ | ⟨Ct, hc, hv⟩
          · exact h1.symm
          · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
          · rw [hc] at hr'; cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
        · simp only [cbHoleAdapt, hyx, ↓reduceIte, SymHole.read?,
            SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr' ⊢; exact hr'
    · refine ⟨?_, fun C_r u_id hb C_s hs => ?_⟩
      · cases h_src with
        | localHole _ _ => rw [hbu]; exact hr'
        | anonHole w C_s =>
          rw [hbu]
          by_cases hwu : w = u
          · subst hwu
            simp only [SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr'
            simp only [cbHoleAdapt, ↓reduceIte, SymHole.read?, hu, SymValCtx.extract?_eq_some_iff]; rw [hroot]
            rcases sp_ctxAdapt_dichotomy_gen (.bot ty_bot) (.borrowMut ℓ v_inner) h_bor.ctx C_s (.boxDerefPtr bp it) hr' with
              ⟨h1, _⟩ | ⟨Ct, _, hv, _⟩ | ⟨Ct, hc, hv⟩
            · exact h1.symm
            · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
            · rw [hc] at hr'; cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
          · simp only [cbHoleAdapt, hwu, ↓reduceIte, SymHole.read?,
              SymState.getAnon?_setAnon_ne Ω _ (Ne.symm hwu)] at hr' ⊢; exact hr'
      · rw [hb] at hbu; injection hbu with huu hcc; subst huu hcc
        subst hs; simp only [SymHole.read?, SymState.getAnon?_setAnon_self, SymValCtx.extract?_eq_some_iff] at hr'; exact hr'
  have hraw_pres : ∀ (bp : SymPlace) (p_heap : MrPlace) (h_src : SymHole) (it : SymTy),
      h_src.read? Ω' = some (.boxDerefPtr bp it) →
      (∀ hs it', hs.read? Ω = some (.boxDerefPtr bp it') →
        holeLLBCVal? llbcLoc llbcAnon hs = some (.rawPtr p_heap.ptr)) →
      holeLLBCVal? llbcLoc' llbcAnon' h_src = some (.rawPtr p_heap.ptr) := by
    intro bp p_heap h_src it hr' hraw
    obtain ⟨hread_src, h_an⟩ := hrev_read h_src bp it hr'
    have hll_raw := hraw (cbHoleAdapt (.borrowMut ℓ v_inner) h_bor h_src) it hread_src
    have h_adapt_not_in : ∀ (C : SymValCtx) (C_s : SymValCtx),
        C.plug (.bot ty_bot) = C_s.plug (.boxDerefPtr bp it) →
        C.plug (.borrowMut ℓ v_inner) = (cbCtxAdapt (.borrowMut ℓ v_inner) C C_s).plug (.boxDerefPtr bp it) := by
      intro C C_s heq'
      rcases sp_ctxAdapt_dichotomy_gen (.bot ty_bot) (.borrowMut ℓ v_inner) C C_s (.boxDerefPtr bp it) heq' with
        ⟨h1, _⟩ | ⟨Ct, _, hv, _⟩ | ⟨Ct, hc, hv⟩
      · exact h1.symm
      · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
      · cases Ct with | hole => cases hv | _ => simp [SymValCtx.plug] at hv
    rcases hll_spec with
      ⟨x, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, rfl, rfl, rfl⟩
    · cases h_src with
      | anonHole _ _ => exact hll_raw
      | localHole y C_s =>
        by_cases hyx : y = x
        · subst hyx
          have heq_plug' : C.plug (.bot ty_bot) = C_s.plug (.boxDerefPtr bp it) := by
            rcases cntWrite?_root_replace hbor hupd with ⟨_, _, hbx, _, _, rfl⟩ | ⟨_, _, hbu, _, _, _⟩
            · cases hbx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self, SymValCtx.extract?_eq_some_iff] at hr'; exact hr'
            · cases hbu
          have heq_plug := h_adapt_not_in C C_s heq_plug'
          simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢
          have hll_src := (cb_ctxShape_llbc_adapt hsh).2 (cbCtxAdapt (.borrowMut ℓ v_inner) C C_s)
            (.borrowMut ℓ v_inner) (.bot ty_bot) (.boxDerefPtr bp it) (.rawPtr p_heap.ptr)
            hno_container heq_plug hll_raw ⟨rfl, by intro h; cases h⟩ u_val
          rw [cb_symValCtxLLBC?_adapt, cb_symValCtxLLBC?_adapt] at hll_src; exact hll_src
        · simp only [cbHoleAdapt, hyx, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢; exact hll_raw
    · cases h_src with
      | localHole _ _ => exact hll_raw
      | anonHole w C_s =>
        by_cases hwu : w = u_id
        · subst hwu
          have heq_plug' := h_an C u_id rfl C_s rfl
          have heq_plug := h_adapt_not_in C C_s heq_plug'
          simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢
          have hll_src := (cb_ctxShape_llbc_adapt hsh).2 (cbCtxAdapt (.borrowMut ℓ v_inner) C C_s)
            (.borrowMut ℓ v_inner) (.bot ty_bot) (.boxDerefPtr bp it) (.rawPtr p_heap.ptr)
            hno_container heq_plug hll_raw ⟨rfl, by intro h; cases h⟩ u_val
          rw [cb_symValCtxLLBC?_adapt, cb_symValCtxLLBC?_adapt] at hll_src; exact hll_src
        · simp only [cbHoleAdapt, hwu, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢; exact hll_raw
    · cases h_src with
      | localHole _ _ => exact hll_raw
      | anonHole w C_s =>
        by_cases hwu : w = u_id
        · subst hwu; have heq_plug' := h_an .hole w rfl C_s rfl
          cases C_s with | hole => cases heq_plug' | _ => simp [SymValCtx.plug] at heq_plug'
        · simp only [cbHoleAdapt, hwu, ↓reduceIte, holeLLBCVal?] at hll_raw ⊢; exact hll_raw
  have hbig_intro : ∀ {α : Type _} {P : IProp GF} [Persistent (PROP := IProp GF) P]
      {Φ : α → IProp GF} [∀ a, Persistent (PROP := IProp GF) (Φ a)] (l : List α),
      (∀ a ∈ l, P ⊢@{IProp GF} Φ a) → P ⊢@{IProp GF} ([∗list] a ∈ l, Φ a) := by
    intro α P _ Φ _ l h; induction l with
    | nil => iintro _; iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial
    | cons a l ih =>
      iintro #HP; iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr; · { iapply (h a (.head _)); iexact HP }; · { iapply (ih fun b hb => h b (.tail _ hb)); iexact HP }
  unfold BoxDerefPtrCoherence
  iintro ⟨%halive, #Hlist⟩
  have halive' : Ω'.boxDerefPtrsAlive := fun bp hm =>
    let ⟨hb, inner, hres, hread⟩ := halive bp (hsub bp hm)
    let ⟨_, hres', hread'⟩ := h_alive_box hm hres hread
    ⟨cbHoleAdapt (.bot ty_bot) h_bor hb, _, hres', hread'⟩
  isplitr; · ipureintro; exact halive'
  iapply (hbig_intro Ω'.allBoxDerefPtrPlaces fun bp hm' => ?_) $$ Hlist
  have hm := hsub bp hm'
  iintro #HL
  icases (BigSepL.bigSepL_mem (PROP := IProp GF) hm) $$ HL with #Hbp
  unfold BoxDerefPtrTargetCoh
  icases Hbp with ⟨%hb, %inner, %p_heap, %inner_v, %⟨hres, hread, hll_hb, hraw⟩, #Hbak⟩
  obtain ⟨inner', hres', hread'⟩ := h_alive_box hm' hres hread
  have hno_hb := hno_boxDeref bp hm hb inner hres hread
  have hbak' : boxTargetBak env fr localPty? Ω hb ⊢@{IProp GF}
      boxTargetBak env fr localPty? Ω' (cbHoleAdapt (.bot ty_bot) h_bor hb) := by
    have hloc := hres.isLocal
    cases hb with
    | anonHole _ _ => simp [SymHole.isLocal] at hloc
    | localHole y C_r =>
      cases h_bor with
      | anonHole _ _ => exact .rfl
      | localHole x C => by_cases hyx : y = x <;> simp [cbHoleAdapt, hyx, boxTargetBak] <;> exact .rfl
  have hll_hb' : ∃ inner_v', holeLLBCVal? llbcLoc' llbcAnon' (cbHoleAdapt (.bot ty_bot) h_bor hb) =
      some (.box p_heap inner_v') := by
    have hloc := hres.isLocal
    rcases hll_spec with
      ⟨x, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, C, τ, τ_sub, v_sub, repl, u_val, rfl, hsh, rfl, rfl⟩ |
      ⟨u_id, rfl, rfl, rfl⟩
    · cases hb with
      | anonHole _ _ => simp [SymHole.isLocal] at hloc
      | localHole y C_r =>
        by_cases hyx : y = x
        · subst hyx
          have heq_plug : C.plug (.borrowMut ℓ v_inner) = C_r.plug (.box inner) := by
            rcases cntWrite?_root_replace hbor hupd with ⟨_, _, hbx, hx, hroot, rfl⟩ | ⟨_, _, hbu, _, _, _⟩
            · cases hbx; simp only [SymHole.read?, hx, SymValCtx.extract?_eq_some_iff] at hread
              rw [hroot] at hread; exact hread
            · cases hbu
          simp only [cbHoleAdapt, ↓reduceIte, holeLLBCVal?] at hll_hb ⊢
          have hno_c : ∀ Ct, C_r ≠ C.comp Ct := fun Ct h => hno_hb ⟨Ct, by simp [SymHole.comp, h]⟩
          have hll_src := sp_ctxShape_llbc_adapt_box hsh C_r ℓ v_inner (.bot ty_bot) inner
            (.box p_heap inner_v) hno_c heq_plug hll_hb u_val p_heap inner_v rfl
          rwa [cb_symValCtxLLBC?_adapt] at hll_src
        · simp only [cbHoleAdapt, hyx, ↓reduceIte, holeLLBCVal?] at hll_hb ⊢; exact ⟨inner_v, hll_hb⟩
    · cases hb with
      | anonHole _ _ => simp [SymHole.isLocal] at hloc
      | localHole _ _ => exact ⟨inner_v, hll_hb⟩
    · cases hb with
      | anonHole _ _ => simp [SymHole.isLocal] at hloc
      | localHole _ _ => exact ⟨inner_v, hll_hb⟩
  obtain ⟨inner_v', hll_hb_eq⟩ := hll_hb'
  iexists cbHoleAdapt (.bot ty_bot) h_bor hb, inner', p_heap, inner_v'
  isplitr
  · ipureintro; exact ⟨hres', hread', hll_hb_eq, fun h_src it hr' => hraw_pres bp p_heap h_src it hr' hraw⟩
  · iapply hbak'; iexact Hbak

private theorem sp_anonValMutPayloads_pres_eval
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω' : SymState} (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hv_nol : v_old.hasLoans = false) (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin v τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin v τ v_llbc := by
  have hbot_nol : (SymVal.bot ty_bot).hasLoans = false := by simp [SymVal.hasLoans]
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd
  exact AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig τ v_llbc
    (fun _ _ => rfl) (fun _ _ _ _ => .rfl)
    (fun w τ_in a_in _ _ _ hev => cb_evalSymVal_congr_loanShr_pres
      (cb_findLoanShr_preserves_snap_of_noLoans_write hns hlook hv_nol hbot_nol hupd)
      (fun ℓ _ _ hs => by simpa [SymState.getStaticLoan?, hstat] using hs)
      (fun _ _ _ h => h) (fun _ _ _ h => h) hev)
    (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)

private theorem sp_anonValMutPayloads_strip_pat
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    (v : SymVal) (base : SymTy) (pat : TypePattern) (v_llbc : LLBCVal) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
        v (.pattern base pat) v_llbc =
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
        v base v_llbc := by
  rw [AnonValMutPayloads.eq_def]

private theorem sp_anonValMutPayloadsList_extract
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω' : SymState} (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    {h_bor : SymHole} {v_old : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some v_old) (hns : h_bor.insideLoanShr = false)
    (hv_nol : v_old.hasLoans = false) (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (P_ext : IProp GF) :
    ∀ (pre post : List SymVal) (m₁ m₂ : SymVal) (τ_pre : List SymTy) (τ_mid : SymTy) (τ_post : List SymTy)
      (vs_pre : List LLBCVal) (v_mid v_mid' : LLBCVal) (vs_post : List LLBCVal),
      τ_pre.length = pre.length → vs_pre.length = pre.length →
      (AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin m₁ τ_mid v_mid ⊢@{IProp GF}
        P_ext ∗ AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin m₂ τ_mid v_mid') →
      AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
          (pre ++ m₁ :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post) ⊢@{IProp GF}
        P_ext ∗ AnonValMutPayloadsList env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin
          (pre ++ m₂ :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid' :: vs_post)
  | [], post, m₁, m₂, [], τ_mid, τ_post, [], v_mid, v_mid', vs_post, _, _, hmid => by
    simp only [List.nil_append]
    rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
    dsimp only [List.headD, List.tail]
    iintro ⟨Hm, Htail⟩
    icases hmid $$ Hm with ⟨Hext, Hm'⟩
    isplitl [Hext]; · iexact Hext
    isplitl [Hm']; · iexact Hm'
    clear hmid Hm Hm' m₁ m₂ v_mid v_mid' τ_mid Hext
    induction post generalizing τ_post vs_post with
    | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; iexact Htail
    | cons p ps ih =>
      cases τ_post with
      | nil => rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]; iexact Htail
      | cons tp tps =>
        rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
        irevert Htail; iintro ⟨Hp, Hps⟩
        isplitl [Hp]; · { iapply (sp_anonValMutPayloads_pres_eval env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin hlook hns hv_nol hupd p tp _); iexact Hp }
        iapply (ih tps vs_post.tail); iexact Hps
  | p :: pre, post, m₁, m₂, tp :: τ_pre, τ_mid, τ_post, vp :: vs_pre, v_mid, v_mid', vs_post, hτ, hvs, hmid => by
    simp only [List.cons_append]
    rw [AnonValMutPayloadsList.eq_def, AnonValMutPayloadsList.eq_def]
    dsimp only [List.headD, List.tail]
    iintro ⟨Hp, Htail⟩
    ihave Hp' := (sp_anonValMutPayloads_pres_eval env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin hlook hns hv_nol hupd p tp vp) $$ Hp
    icases (sp_anonValMutPayloadsList_extract env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin hlook hns hv_nol hupd P_ext
      pre post m₁ m₂ τ_pre τ_mid τ_post vs_pre v_mid v_mid' vs_post (by simpa using hτ) (by simpa using hvs) hmid) $$ Htail with ⟨Hext, Htail'⟩
    isplitl [Hext]; · iexact Hext
    iframe Hp' Htail'
  | _ :: _, _, _, _, [], _, _, _, _, _, _, hτ, _, _ | [], _, _, _, _ :: _, _, _, _, _, _, _, hτ, _, _ => by simp at hτ
  | _ :: _, _, _, _, _, _, _, [], _, _, _, _, hvs, _ | [], _, _, _, _, _, _, _ :: _, _, _, _, _, hvs, _ => by simp at hvs

private theorem sp_anonValMutPayloads_plug_extract
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    {Ω Ω' : SymState} (env_exec : SymExecEnv ctx) (placePin : BackSlotKey → List MrPlace)
    {h_bor : SymHole} {ℓ : LLBC.Loan} {v_inner : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hns : h_bor.insideLoanShr = false)
    (hv_nol : (SymVal.borrowMut ℓ v_inner).hasLoans = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal}
    {repl : LLBCVal → LLBCVal}
    (hnb : C.insideBorrowMut = false)
    (hsh : CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl) :
    AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
        (C.plug (.borrowMut ℓ v_inner)) τ v_llbc ⊢@{IProp GF}
      AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
          (.borrowMut ℓ v_inner) τ_sub v_sub ∗
        AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin
          (C.plug (.bot ty_bot)) τ (repl .bot) := by
  induction hsh with
  | hole τ v_ll =>
    have hl2 : AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin (.bot ty_bot) τ .bot = iprop(emp) :=
      AnonValMutPayloads_emp_of_leaf env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec placePin trivial τ .bot
    simp only [SymValCtx.plug, hl2]; iintro H; isplitl [H]; · iexact H; · itrivial
  | pattern _ ih =>
    simpa only [sp_anonValMutPayloads_strip_pat] using ih hnb
  | @tuple pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hτp _ hvsp _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    exact sp_anonValMutPayloadsList_extract env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
      hlook hns hv_nol hupd _ pre post (C_i.plug (.borrowMut ℓ v_inner)) (C_i.plug (.bot ty_bot)) τ_pre τ_mid τ_post
      vs_pre v_mid (repl_i .bot) vs_post hτp hvsp (ih hnb_i)
  | @struct id rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hst hτp _ hvsp _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only [hst]; rw [hst]
    exact sp_anonValMutPayloadsList_extract env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
      hlook hns hv_nol hupd _ pre post (C_i.plug (.borrowMut ℓ v_inner)) (C_i.plug (.bot ty_bot)) τ_pre τ_mid τ_post
      vs_pre v_mid (repl_i .bot) vs_post hτp hvsp (ih hnb_i)
  | @variant tyId vid disc rs ts cs trs pre post C_i τ_pre τ_mid τ_post vs_pre v_mid vs_post _ _ repl_i hen hτp _ hvsp _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    simp only [beq_self_eq_true, ↓reduceIte, hen]
    exact sp_anonValMutPayloadsList_extract env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
      hlook hns hv_nol hupd _ pre post (C_i.plug (.borrowMut ℓ v_inner)) (C_i.plug (.bot ty_bot)) τ_pre τ_mid τ_post
      vs_pre v_mid (repl_i .bot) vs_post hτp hvsp (ih hnb_i)
  | @array et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    rw [show (pre ++ C_i.plug (.borrowMut ℓ v_inner) :: post).map (fun _ => elemTy') =
          List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by
        simp [List.map_append, List.map_replicate],
      show (pre ++ C_i.plug (.bot ty_bot) :: post).map (fun _ => elemTy') =
          List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by
        simp [List.map_append, List.map_replicate]]
    exact sp_anonValMutPayloadsList_extract env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
      hlook hns hv_nol hupd _ pre post (C_i.plug (.borrowMut ℓ v_inner)) (C_i.plug (.bot ty_bot))
      (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid (repl_i .bot) vs_post (by simp) hvsp (ih hnb_i)
  | @slice et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    rw [show (pre ++ C_i.plug (.borrowMut ℓ v_inner) :: post).map (fun _ => elemTy') =
          List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by
        simp [List.map_append, List.map_replicate],
      show (pre ++ C_i.plug (.bot ty_bot) :: post).map (fun _ => elemTy') =
          List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by
        simp [List.map_append, List.map_replicate]]
    exact sp_anonValMutPayloadsList_extract env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
      hlook hns hv_nol hupd _ pre post (C_i.plug (.borrowMut ℓ v_inner)) (C_i.plug (.bot ty_bot))
      (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid (repl_i .bot) vs_post (by simp) hvsp (ih hnb_i)
  | @sliceArray et elemTy' pre post C_i vs_pre v_mid vs_post _ _ repl_i hvsp _ _ ih =>
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    simp only [SymValCtx.plug]
    rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; dsimp only
    rw [show (pre ++ C_i.plug (.borrowMut ℓ v_inner) :: post).map (fun _ => elemTy') =
          List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by
        simp [List.map_append, List.map_replicate],
      show (pre ++ C_i.plug (.bot ty_bot) :: post).map (fun _ => elemTy') =
          List.replicate pre.length elemTy' ++ elemTy' :: List.replicate post.length elemTy' from by
        simp [List.map_append, List.map_replicate]]
    exact sp_anonValMutPayloadsList_extract env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
      hlook hns hv_nol hupd _ pre post (C_i.plug (.borrowMut ℓ v_inner)) (C_i.plug (.bot ty_bot))
      (List.replicate pre.length elemTy') elemTy' (List.replicate post.length elemTy')
      vs_pre v_mid (repl_i .bot) vs_post (by simp) hvsp (ih hnb_i)
  | box _ ih =>
    have hnb_i : _ := by simpa [SymValCtx.insideBorrowMut] using hnb
    simp only [SymValCtx.plug]; rw [AnonValMutPayloads.eq_def, AnonValMutPayloads.eq_def]; exact ih hnb_i
  | borrowMut _ => simp [SymValCtx.insideBorrowMut] at hnb

theorem sp_anonMutPayloads_hole_extract
    (env : HiTypeEnv T GF Eff pc) (ctx : PolyTyCtx Eff krate fd) (bridge : HiCarrierBridge env ctx)
    (L : LLBC.Loan → LLBC.Loan) (γt : LLBCThreadId) (slotRes : SlotResMap ctx GF)
    (U : LLBC.Loan → Option Nat) (opaqueAdts : List TypeDeclId)
    (sglobSig : StaticGlobalSig Eff krate fd ctx)
    (anonTy? : LLBC.Unnamed → Option SymTy) (placePin : BackSlotKey → List MrPlace)
    {Ω Ω' : SymState} (env_exec : SymExecEnv ctx)
    (anonApp? : LLBC.Unnamed → Option TyApp)
    (llbcAnon llbcAnon' : LLBC.Unnamed → LLBCVal)
    {h_bor : SymHole} {ℓ : LLBC.Loan} {v_inner : SymVal} {ty_bot : SymTy}
    (hlook : h_bor.read? Ω = some (.borrowMut ℓ v_inner)) (hnb : h_bor.insideBorrowMut = false)
    (hns : h_bor.insideLoanShr = false) (hv_nol : v_inner.hasLoans = false)
    (hupd : h_bor.write? Ω (.bot ty_bot) = some Ω')
    (hll_an :
      (h_bor.isLocal = true ∧ llbcAnon' = llbcAnon) ∨
      (∃ (u : LLBC.Unnamed) (C : SymValCtx), h_bor = .anonHole u C ∧
        llbcAnon' = (fun w => if w = u then llbcAnon' u else llbcAnon w) ∧
        ((anonApp? u).isSome = true ∨
          ∃ τ_u τ_sub v_sub repl, anonTy? u = some τ_u ∧ anonApp? u = none ∧
            CbReplShape (krate := env.krate) C τ_u (llbcAnon u) τ_sub v_sub repl ∧
            llbcAnon' u = repl .bot))) :
    AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin Ω env_exec anonApp? llbcAnon ⊢@{IProp GF}
      (match h_bor with
       | .anonHole u _ =>
         match anonTy? u, anonApp? u with
         | some τ_u, none =>
           ∃ τ_sub v_sub repl,
             ⌜CbReplShape (krate := env.krate) h_bor.ctx τ_u (llbcAnon u) τ_sub v_sub repl⌝ ∗
             AnonValMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω env_exec placePin
               (.borrowMut ℓ v_inner) τ_sub v_sub
         | _, _ => iprop(emp)
       | _ => iprop(emp)) ∗
      AnonMutPayloads env ctx bridge L γt slotRes U opaqueAdts sglobSig Ω' env_exec anonApp? llbcAnon' := by
  have hv_old_nol : (SymVal.borrowMut ℓ v_inner).hasLoans = false := by simpa [SymVal.hasLoans] using hv_nol
  have hbot_nol : (SymVal.bot ty_bot).hasLoans = false := by simp [SymVal.hasLoans]
  have hstat : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hupd
  have hev_congr : ∀ w τ_in (a_in : ctx.carrier τ_in),
      EvalSymVal krate opaqueAdts ctx sglobSig Ω env_exec.vals w τ_in a_in →
      EvalSymVal krate opaqueAdts ctx sglobSig Ω' env_exec.vals w τ_in a_in :=
    cb_evalSymVal_congr_loanShr_pres
      (cb_findLoanShr_preserves_snap_of_noLoans_write hns hlook hv_old_nol hbot_nol hupd)
      (fun ℓ _ _ hs => by simpa [SymState.getStaticLoan?, hstat] using hs)
      (fun _ _ _ h => h) (fun _ _ _ h => h)
  rcases hll_an with ⟨hloc_b, rfl⟩ | ⟨u, C, rfl, hll_eq, hmode⟩
  · have han_eq : Ω'.anons = Ω.anons := by
      cases h_bor with | localHole _ _ => exact SymHole.write?_anons_eq hupd | anonHole _ _ => cases hloc_b
    have hcase : h_bor.isLocal = true := hloc_b
    iintro Han
    isplitr
    · cases h_bor with | localHole _ _ => itrivial | anonHole _ _ => cases hcase
    · iapply (AnonMutPayloads_congr_eval env ctx bridge γt U opaqueAdts sglobSig anonTy?
        (fun _ _ => rfl) (fun _ _ _ _ => .rfl) (fun _ _ _ => hev_congr _ _)
        (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl) han_eq anonApp? llbcAnon)
      iexact Han
  · have hu_root : ∃ v_r, Ω.getAnon? u = some v_r ∧ v_r = C.plug (.borrowMut ℓ v_inner) ∧
        Ω' = Ω.setAnon u (C.plug (.bot ty_bot)) := by
      simp only [SymHole.read?, SymHole.write?] at hlook hupd
      cases hu : Ω.getAnon? u <;> simp [hu] at hlook hupd
      rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook; exact ⟨_, rfl, rfl, hupd.symm⟩
    obtain ⟨v_r, hu_get, rfl, rfl⟩ := hu_root
    have hperm₁ := cntExtTreeMap_erase_cons_perm Ω.anons hu_get
    have hperm₂ := cntExtTreeMap_insert_some_perm Ω.anons (C.plug (.bot ty_bot)) hu_get
    unfold AnonMutPayloads
    iintro Han
    icases (BigSepL.bigSepL_perm (PROP := IProp GF) hperm₁).1 $$ Han with Han'
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ Han' with ⟨Hu, Hrest⟩
    have Hrest' :
        ([∗list] p ∈ (Ω.anons.erase u).toList, AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig
          anonTy? placePin Ω env_exec anonApp? p.1 p.2 (llbcAnon p.1)) ⊢@{IProp GF}
        ([∗list] p ∈ (Ω.anons.erase u).toList, AnonMutSlot env ctx bridge L γt slotRes U opaqueAdts sglobSig
          anonTy? placePin (Ω.setAnon u (C.plug (.bot ty_bot))) env_exec anonApp? p.1 p.2 (llbcAnon' p.1)) := by
      apply BigSepL.bigSepL_mono; intro _ p hmem
      have hm' := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_getElem? hmem)
      dsimp only [SymState.eraseAnon] at hm'; rw [Std.ExtTreeMap.getElem?_erase] at hm'
      by_cases hpu : p.1 = u
      · subst hpu; simp at hm'
      · have hll_p : llbcAnon' p.1 = llbcAnon p.1 := by rw [hll_eq]; simp [hpu]
        rw [hll_p]; unfold AnonMutSlot
        cases anonTy? p.1 <;> cases anonApp? p.1 <;> try exact .rfl
        exact AnonValMutPayloads_congr_eval_guarded env ctx bridge γt U opaqueAdts sglobSig _ (llbcAnon p.1)
          (fun _ _ => rfl) (fun _ _ _ _ => .rfl) (fun w τ_in a_in _ _ _ hev => hev_congr w τ_in a_in hev)
          (fun _ _ _ => rfl) (fun _ _ _ _ h => h) (fun _ _ _ _ => .rfl)
    ihave Hrest_out := Hrest' $$ Hrest
    rcases hmode with happ_some | ⟨τ_u, τ_sub, v_sub, repl, hτ, ha, hsh, hll_u⟩
    · obtain ⟨t_u, ha⟩ := Option.isSome_iff_exists.mp happ_some
      dsimp only [SymHole.ctx]; rw [ha]
      isplitr; · cases anonTy? u <;> itrivial
      iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm₂).2
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitr [Hrest_out]
      · rw [AnonMutSlot_eq_emp_of_anonApp_some env ctx bridge L γt slotRes U opaqueAdts sglobSig anonTy? placePin _ env_exec ha]
        itrivial
      · iexact Hrest_out
    · dsimp only [SymHole.ctx]; rw [hτ, ha]
      rw [AnonMutSlot_eq_of_anonApp_none env ctx bridge L γt slotRes U opaqueAdts sglobSig placePin Ω env_exec hτ ha] at Hu
      icases (sp_anonValMutPayloads_plug_extract env ctx bridge L γt slotRes U opaqueAdts sglobSig env_exec placePin
        hlook hns hv_old_nol hupd hnb hsh) $$ Hu with ⟨Hext, Hu'⟩
      isplitl [Hext]
      · iexists τ_sub, v_sub, repl; isplitr; · { ipureintro; exact hsh }; iexact Hext
      iapply (BigSepL.bigSepL_perm (PROP := IProp GF) hperm₂).2
      iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr
      isplitl [Hu']
      · rw [AnonMutSlot_eq_of_anonApp_none env ctx bridge L γt slotRes U opaqueAdts sglobSig placePin _ env_exec hτ ha, hll_u]
        iexact Hu'
      · iexact Hrest_out

/-! ### 1c. Unrestricted 1-Hole Focusing, Inner `ownPlace` Extraction, & Unified `detachMutBorrowHole` -/

private theorem sp_cbReplShape_comp {krate : Crate}
    {C₁ C₂ : SymValCtx} {τ τ_m τ_sub : SymTy} {v_llbc v_m v_sub : LLBCVal}
    {repl₁ repl₂ : LLBCVal → LLBCVal}
    (h1 : CbReplShape (krate := krate) C₁ τ v_llbc τ_m v_m repl₁)
    (h2 : CbReplShape (krate := krate) C₂ τ_m v_m τ_sub v_sub repl₂) :
    CbReplShape (krate := krate) (C₁.comp C₂) τ v_llbc τ_sub v_sub (fun u => repl₁ (repl₂ u)) := by
  induction h1 with
  | hole => exact h2
  | pattern _ ih => exact .pattern (ih h2)
  | tuple h1 h2' h3 h4 _ ih => exact .tuple h1 h2' h3 h4 (ih h2)
  | struct hst h1 h2' h3 h4 _ ih => exact .struct hst h1 h2' h3 h4 (ih h2)
  | variant hen h1 h2' h3 h4 _ ih => exact .variant hen h1 h2' h3 h4 (ih h2)
  | array h1 h2' _ ih => exact .array h1 h2' (ih h2)
  | slice h1 h2' _ ih => exact .slice h1 h2' (ih h2)
  | sliceArray h1 h2' _ ih => exact .sliceArray h1 h2' (ih h2)
  | box _ ih => exact .box (ih h2)
  | borrowMut _ ih => exact .borrowMut (ih h2)

private def spSplitFirstSlice? : SymValCtx → Option (SymValCtx × SymTy × List SymVal × SymValCtx × List SymVal)
  | .hole => none
  | .slice et pre C_i post => some (.hole, et, pre, C_i, post)
  | .box C_i => (spSplitFirstSlice? C_i).map fun (Cp, et, pre, Cq, post) => (.box Cp, et, pre, Cq, post)
  | .borrowMut ℓ C_i => (spSplitFirstSlice? C_i).map fun (Cp, et, pre, Cq, post) => (.borrowMut ℓ Cp, et, pre, Cq, post)
  | .loanShr ℓ C_i => (spSplitFirstSlice? C_i).map fun (Cp, et, pre, Cq, post) => (.loanShr ℓ Cp, et, pre, Cq, post)
  | .tuple pre C_i post =>
    (spSplitFirstSlice? C_i).map fun (Cp, et, pre', Cq, post') => (.tuple pre Cp post, et, pre', Cq, post')
  | .variant tid vid d pre C_i post =>
    (spSplitFirstSlice? C_i).map fun (Cp, et, pre', Cq, post') => (.variant tid vid d pre Cp post, et, pre', Cq, post')
  | .array et pre C_i post =>
    (spSplitFirstSlice? C_i).map fun (Cp, et', pre', Cq, post') => (.array et pre Cp post, et', pre', Cq, post')

private theorem spSplitFirstSlice?_none_sub {C : SymValCtx} :
    spSplitFirstSlice? C = none →
    C.insideBorrowMut = false → C.insideLoanShr = false →
    ∀ env (L : LLBC.Loan → LLBC.Loan) Γ Γ_symB (S : ShrLoanPin T GF Eff pc) γt F v_hole τ v_llbc,
      OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
        ⌜SymCtxTraversesSized env C τ⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc := by
  induction C with
  | hole =>
    intro _ _ _ env L Γ Γ_symB S γt F v_hole τ v_llbc
    iintro H; isplitr; · ipureintro; unfold SymCtxTraversesSized; trivial; · iexact H
  | loanShr _ _ => intro _ _ hns; simp [SymValCtx.insideLoanShr] at hns
  | borrowMut _ _ => intro _ hnb _; simp [SymValCtx.insideBorrowMut] at hnb
  | slice _ _ _ _ => intro h _; cases h
  | box C_i ih =>
    intro hsp hnb hns env L Γ Γ_symB S γt F v_hole τ v_llbc
    simp only [spSplitFirstSlice?, Option.map_eq_none_iff] at hsp
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern b p ihp =>
      have hn : ∀ t ℓ' σ' snap, SymVal.box (C_i.plug v_hole) ≠ .bot t ∧ _ := fun t ℓ' σ' snap =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      iintro H
      icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).1 $$ H with H'
      icases ihp $$ H' with ⟨%hsz, H''⟩
      isplitr; · ipureintro; rwa [symCtxTraversesSized_pattern_iff _ (by simp)]
      iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).2; iexact H''
    | box inner =>
      iintro H
      cases v_llbc with
      | box p_h iv =>
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) inner p_h iv).1 $$ H with H'
        icases (ih hsp hnb_i hns_i env L Γ Γ_symB S γt F.atInner v_hole inner iv) $$ H' with ⟨%hsz, H''⟩
        isplitr; · ipureintro; simpa [SymCtxTraversesSized, ovsStripPatternsCore] using hsz
        iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F (C_i.plug v_hole) inner p_h iv).2; iexact H''
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | array et pre C_i post ih =>
    intro hsp hnb hns env L Γ Γ_symB S γt F v_hole τ v_llbc
    simp only [spSplitFirstSlice?, Option.map_eq_none_iff] at hsp
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern b p ihp =>
      have hn : ∀ t ℓ' σ' snap, SymVal.array et (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧ _ := fun t ℓ' σ' snap =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      iintro H
      icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).1 $$ H with H'
      icases ihp $$ H' with ⟨%hsz, H''⟩
      isplitr; · ipureintro; rwa [symCtxTraversesSized_pattern_iff _ (by simp)]
      iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).2; iexact H''
    | array elemTy len =>
      iintro H
      cases v_llbc with
      | array vs =>
        icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et (pre ++ C_i.plug v_hole :: post) elemTy len vs).1 $$ H with ⟨%⟨hl1, hl2⟩, Hl⟩
        have hlt_v : pre.length < vs.length := by rw [hl2]; simp
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvsp⟩ := by
          obtain ⟨v_mid, hvm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_v, rfl⟩
          obtain ⟨vp, vq, rfl, hvsp⟩ := ovs_split_list_eq hvm
          exact ⟨vp, vs[pre.length], vq, rfl, hvsp⟩
        have hrep : (pre ++ C_i.plug v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        irevert Hl; rw [hrep, ovs_replicate_split elemTy pre.length post.length]; iintro Hl
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
          vs_pre v_mid vs_post (by simp) hvsp).mp $$ Hl with ⟨Hm, Hp, Hq⟩
        icases (ih hsp hnb_i hns_i env L Γ Γ_symB S γt (F.atIdx (0 + pre.length)) v_hole elemTy v_mid) $$ Hm with ⟨%hsz, Hm'⟩
        isplitr; · ipureintro; simpa [SymCtxTraversesSized, ovsStripPatternsCore] using hsz
        iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et (pre ++ C_i.plug v_hole :: post) elemTy len (vs_pre ++ v_mid :: vs_post)).mpr
        isplitr; · ipureintro; exact ⟨hl1, hl2⟩
        rw [hrep, ovs_replicate_split elemTy pre.length post.length]
        iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
          vs_pre v_mid vs_post (by simp) hvsp).mpr
        iframe Hm' Hp Hq
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | tuple pre C_i post ih =>
    intro hsp hnb hns env L Γ Γ_symB S γt F v_hole τ v_llbc
    simp only [spSplitFirstSlice?, Option.map_eq_none_iff] at hsp
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern b p ihp =>
      have hn : ∀ t ℓ' σ' snap, SymVal.tuple (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧ _ := fun t ℓ' σ' snap =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      iintro H
      icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).1 $$ H with H'
      icases ihp $$ H' with ⟨%hsz, H''⟩
      isplitr; · ipureintro; rwa [symCtxTraversesSized_pattern_iff _ (by simp)]
      iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).2; iexact H''
    | tuple τs =>
      iintro H
      cases v_llbc with
      | tuple vs =>
        icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) τs vs).1 $$ H with ⟨%⟨hl1, hl2⟩, Hl⟩
        have hlt_τ : pre.length < τs.length := by rw [← hl1]; simp
        have hlt_v : pre.length < vs.length := by rw [hl2]; simp
        obtain ⟨τ_pre, τ_mid, τ_post, hτ_eq, hτp⟩ : ∃ tp tm tq, τs = tp ++ tm :: tq ∧ tp.length = pre.length := by
          obtain ⟨tm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_τ, rfl⟩
          obtain ⟨tp, tq, h1, h2⟩ := ovs_split_list_eq hm; exact ⟨tp, tm, tq, h1, h2⟩
        obtain ⟨vs_pre, v_mid, vs_post, hv_eq, hvsp⟩ : ∃ vp vm vq, vs = vp ++ vm :: vq ∧ vp.length = pre.length := by
          obtain ⟨vm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_v, rfl⟩
          obtain ⟨vp, vq, h1, h2⟩ := ovs_split_list_eq hm; exact ⟨vp, vm, vq, h1, h2⟩
        subst hv_eq; irevert Hl; rw [hτ_eq]; iintro Hl
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvsp).mp $$ Hl with ⟨Hm, Hp, Hq⟩
        icases (ih hsp hnb_i hns_i env L Γ Γ_symB S γt (F.atIdx (0 + pre.length)) v_hole τ_mid v_mid) $$ Hm with ⟨%hsz, Hm'⟩
        isplitr
        · ipureintro; unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore, hτ_eq, hτp, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]; exact hsz
        iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ v_mid :: vs_post)).mpr
        isplitr; · ipureintro; exact ⟨by rw [← hτ_eq]; exact hl1, hl2⟩
        iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
          τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvsp).mpr; iframe Hm' Hp Hq
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | adt id rs ts cs trs =>
      iintro H
      cases v_llbc with
      | tuple vs =>
        cases hsf : structFieldSymTys? env.krate id rs ts cs trs with
        | none => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [hsf] at H
        | some fTys =>
          icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) id rs ts cs trs vs hsf).1 $$ H with ⟨%⟨hl1, hl2⟩, Hl⟩
          have hlt_τ : pre.length < fTys.length := by rw [← hl1]; simp
          have hlt_v : pre.length < vs.length := by rw [hl2]; simp
          obtain ⟨τ_pre, τ_mid, τ_post, hτ_eq, hτp⟩ : ∃ tp tm tq, fTys = tp ++ tm :: tq ∧ tp.length = pre.length := by
            obtain ⟨tm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_τ, rfl⟩
            obtain ⟨tp, tq, h1, h2⟩ := ovs_split_list_eq hm; exact ⟨tp, tm, tq, h1, h2⟩
          obtain ⟨vs_pre, v_mid, vs_post, hv_eq, hvsp⟩ : ∃ vp vm vq, vs = vp ++ vm :: vq ∧ vp.length = pre.length := by
            obtain ⟨vm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_v, rfl⟩
            obtain ⟨vp, vq, h1, h2⟩ := ovs_split_list_eq hm; exact ⟨vp, vm, vq, h1, h2⟩
          subst hv_eq; irevert Hl; rw [hτ_eq]; iintro Hl
          icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvsp).mp $$ Hl with ⟨Hm, Hp, Hq⟩
          icases (ih hsp hnb_i hns_i env L Γ Γ_symB S γt (F.atIdx (0 + pre.length)) v_hole τ_mid v_mid) $$ Hm with ⟨%hsz, Hm'⟩
          isplitr
          · ipureintro; unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore, hsf, hτ_eq, hτp, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]; exact hsz
          iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ C_i.plug v_hole :: post) id rs ts cs trs (vs_pre ++ v_mid :: vs_post) hsf).mpr
          isplitr; · ipureintro; exact ⟨by rw [← hτ_eq]; exact hl1, hl2⟩
          rw [hτ_eq]
          iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
            τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvsp).mpr; iframe Hm' Hp Hq
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | variant tyId vid disc pre C_i post ih =>
    intro hsp hnb hns env L Γ Γ_symB S γt F v_hole τ v_llbc
    simp only [spSplitFirstSlice?, Option.map_eq_none_iff] at hsp
    have hnb_i : C_i.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut] using hnb
    have hns_i : C_i.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr] using hns
    induction τ with
    | pattern b p ihp =>
      have hn : ∀ t ℓ' σ' snap, SymVal.variant tyId vid disc (pre ++ C_i.plug v_hole :: post) ≠ .bot t ∧ _ := fun t ℓ' σ' snap =>
        ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
      iintro H
      icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).1 $$ H with H'
      icases ihp $$ H' with ⟨%hsz, H''⟩
      isplitr; · ipureintro; rwa [symCtxTraversesSized_pattern_iff _ (by simp)]
      iapply (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ b p v_llbc hn).2; iexact H''
    | adt tyId' rs ts cs trs =>
      iintro H
      cases v_llbc with
      | variant d' vs =>
        by_cases htid : tyId = tyId'
        · subst htid; by_cases hd : disc = d'
          · subst hd; cases hef : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
            | none => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [hef] at H
            | some vTys =>
              icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc (pre ++ C_i.plug v_hole :: post) rs ts cs trs vs hef).1 $$ H with ⟨%⟨hl1, hl2⟩, Hl⟩
              have hlt_τ : pre.length < vTys.length := by rw [← hl1]; simp
              have hlt_v : pre.length < vs.length := by rw [hl2]; simp
              obtain ⟨τ_pre, τ_mid, τ_post, hτ_eq, hτp⟩ : ∃ tp tm tq, vTys = tp ++ tm :: tq ∧ tp.length = pre.length := by
                obtain ⟨tm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_τ, rfl⟩
                obtain ⟨tp, tq, h1, h2⟩ := ovs_split_list_eq hm; exact ⟨tp, tm, tq, h1, h2⟩
              obtain ⟨vs_pre, v_mid, vs_post, hv_eq, hvsp⟩ : ∃ vp vm vq, vs = vp ++ vm :: vq ∧ vp.length = pre.length := by
                obtain ⟨vm, hm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_v, rfl⟩
                obtain ⟨vp, vq, h1, h2⟩ := ovs_split_list_eq hm; exact ⟨vp, vm, vq, h1, h2⟩
              subst hv_eq; irevert Hl; rw [hτ_eq]; iintro Hl
              icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
                τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvsp).mp $$ Hl with ⟨Hm, Hp, Hq⟩
              icases (ih hsp hnb_i hns_i env L Γ Γ_symB S γt (F.atIdx (0 + pre.length)) v_hole τ_mid v_mid) $$ Hm with ⟨%hsz, Hm'⟩
              isplitr
              · ipureintro; unfold SymCtxTraversesSized; simp only [ovsStripPatternsCore, ↓reduceIte, hef, hτ_eq, hτp, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]; exact hsz
              iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc (pre ++ C_i.plug v_hole :: post) rs ts cs trs (vs_pre ++ v_mid :: vs_post) hef).mpr
              isplitr; · ipureintro; exact ⟨by rw [← hτ_eq]; exact hl1, hl2⟩
              rw [hτ_eq]
              iapply (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre (C_i.plug v_hole) post
                τ_pre τ_mid τ_post vs_pre v_mid vs_post hτp hvsp).mpr; iframe Hm' Hp Hq
          · unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [hd] at H
        · unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne htid] at H
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf

private theorem spSplitFirstSlice?_some_spec :
    ∀ {C C_pre C_post : SymValCtx} {et : SymTy} {pre post : List SymVal},
      spSplitFirstSlice? C = some (C_pre, et, pre, C_post, post) →
      C = C_pre.comp (.slice et pre C_post post) ∧
      spSplitFirstSlice? C_pre = none ∧
      C_pre.insideBorrowMut = C.insideBorrowMut ∧
      C_pre.insideLoanShr = C.insideLoanShr ∧
      sizeOf C_post < sizeOf C := by
  intro C; induction C with
  | hole => intro _ _ _ _ _ h; cases h
  | slice _ _ _ _ =>
    intro C_pre C_post et' pre' post' h; simp only [spSplitFirstSlice?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, by simp_wf; omega⟩
  | box C_i ih =>
    intro C_pre C_post et' pre' post' h; simp only [spSplitFirstSlice?, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨Cp, et0, pre0, Cq, post0⟩, h1, h2⟩; injection h2 with h1' h2' h3' h4' h5'; subst h1' h2' h3' h4' h5'
    obtain ⟨hc, hn, hb, hs, hlt⟩ := ih h1
    exact ⟨by simp [SymValCtx.comp, hc], by simp [spSplitFirstSlice?, hn], by simpa [SymValCtx.insideBorrowMut] using hb, by simpa [SymValCtx.insideLoanShr] using hs, by simp_wf at *; omega⟩
  | borrowMut ℓ C_i ih =>
    intro C_pre C_post et' pre' post' h; simp only [spSplitFirstSlice?, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨Cp, et0, pre0, Cq, post0⟩, h1, h2⟩; injection h2 with h1' h2' h3' h4' h5'; subst h1' h2' h3' h4' h5'
    obtain ⟨hc, hn, hb, hs, hlt⟩ := ih h1
    exact ⟨by simp [SymValCtx.comp, hc], by simp [spSplitFirstSlice?, hn], by simp [SymValCtx.insideBorrowMut, hb], by simpa [SymValCtx.insideLoanShr] using hs, by simp_wf at *; omega⟩
  | loanShr ℓ C_i ih =>
    intro C_pre C_post et' pre' post' h; simp only [spSplitFirstSlice?, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨Cp, et0, pre0, Cq, post0⟩, h1, h2⟩; injection h2 with h1' h2' h3' h4' h5'; subst h1' h2' h3' h4' h5'
    obtain ⟨hc, hn, hb, hs, hlt⟩ := ih h1
    exact ⟨by simp [SymValCtx.comp, hc], by simp [spSplitFirstSlice?, hn], by simpa [SymValCtx.insideBorrowMut] using hb, by simp [SymValCtx.insideLoanShr, hs], by simp_wf at *; omega⟩
  | tuple pre C_i post ih | variant _ _ _ pre C_i post ih | array _ pre C_i post ih =>
    intro C_pre C_post et' pre' post' h; simp only [spSplitFirstSlice?, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨Cp, et0, pre0, Cq, post0⟩, h1, h2⟩; injection h2 with h1' h2' h3' h4' h5'; subst h1' h2' h3' h4' h5'
    obtain ⟨hc, hn, hb, hs, hlt⟩ := ih h1
    exact ⟨by simp [SymValCtx.comp, hc], by simp [spSplitFirstSlice?, hn], by simpa [SymValCtx.insideBorrowMut] using hb, by simpa [SymValCtx.insideLoanShr] using hs, by simp_wf at *; omega⟩

private theorem sp_sliceStep_focus_acc
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {et : SymTy} {pre post : List SymVal} {τ : SymTy} {t_root : TyApp} {p? : Option MrPlace}
    {F : BorShrFracMap} {v_hole : SymVal} {v_llbc : LLBCVal}
    (hcomp : SymTyAppCompat env τ t_root)
    (htr : TyApp.TraitRefsWf T pc.env.prog t_root) :
    OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t_root p? v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (.slice et (pre ++ v_hole :: post)) τ v_llbc ⊢@{IProp GF}
      ∃ (t' : TyApp) (p_el? : Option MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧
          TyApp.TraitRefsWf T pc.env.prog t' ∧
          (p?.isSome = true → p_el?.isSome = true) ∧
          CbReplShape (krate := env.krate) (.slice et pre .hole post) τ v_llbc τ_sub v_sub repl⌝ ∗
        OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p_el? v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atIdx pre.length) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves (.slice et pre .hole post) L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p_el? v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t_root p? (repl v_sub') ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx (.slice et pre .hole post) F_hole')
            (.slice et (pre ++ v_hole' :: post)) τ (repl v_sub')) := by
  have hnot : ∀ t ℓ' σ' snap, SymVal.slice et (pre ++ v_hole :: post) ≠ .bot t ∧ _ := fun t ℓ' σ' snap =>
    ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
  have hnot_out : ∀ v' t ℓ' σ' snap, SymVal.slice et (pre ++ v' :: post) ≠ .bot t ∧ _ := fun v' t ℓ' σ' snap =>
    ⟨by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h, by intro h; cases h⟩
  revert htr
  induction hcomp with
  | @typeVar _ id vid tyApps cArgs trArgs a rty rTys rTrs hres hrl htrs hgp harg _ _ _ ih =>
    intro htr; iintro ⟨Hown, Hfrac⟩
    have htr_a : TyApp.TraitRefsWf T pc.env.prog a :=
      ((TyApp.traitRefsWf_poly).mp htr).1 a (List.mem_of_getElem? harg)
    icases (ovs_ownValLoanFrac_ne_outer_peek env L Γ Γ_symB S γt (by simp) rfl _ F v_llbc) $$ Hfrac with ⟨%⟨hn1, hn2⟩, Hfrac⟩
    irevert Hown
    cases p? with
    | none => rw [evalValNoAddr_typeVar_eq env.hκ.toInstCtx hres hrl htrs hgp harg γt hn1 hn2]
    | some p => rw [evalValPlace_typeVar_eq env.hκ.toInstCtx hres hrl htrs hgp harg γt p hn1 hn2]
    iintro Hown
    icases (ih htr_a) $$ [Hown Hfrac] with ⟨%t', %p_el?, %τ_sub, %v_sub, %repl, %⟨hc', htr', hp_is, hsh'⟩, Hel, Hfr, Hw⟩
    · iframe Hown Hfrac
    iexists t', p_el?, τ_sub, v_sub, repl; isplitr; · ipureintro; exact ⟨hc', htr', hp_is, hsh'⟩
    isplitl [Hel]; · iexact Hel; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
    icases Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr' with ⟨Hout, Hfr_out⟩
    isplitl [Hout]
    · have hn1' : repl vs' ≠ .bot := by cases hsh' <;> intro h <;> cases h
      have hn2' : (∀ ℓ, repl vs' ≠ .loanMut ℓ) ∧ (∀ ℓ s, repl vs' ≠ .loanShr ℓ s) := ⟨fun ℓ h => by cases hsh' <;> cases h, fun ℓ s h => by cases hsh' <;> cases h⟩
      cases p? with
      | none => rw [evalValNoAddr_typeVar_eq env.hκ.toInstCtx hres hrl htrs hgp harg γt hn1' hn2']; iexact Hout
      | some p => rw [evalValPlace_typeVar_eq env.hκ.toInstCtx hres hrl htrs hgp harg γt p hn1' hn2']; iexact Hout
    · iexact Hfr_out
  | @adtAlias _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt inner mConsts' rTraits'
      hres hrl htrs hgp hadt hk hct hrm hfOwn hfNa _ _ ih =>
    intro htr; iintro ⟨Hown, Hfrac⟩
    have htp := (TyApp.traitRefsWf_poly).mp htr
    have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
    have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc env.hκ.toInstCtx htp.1 hrl)
      (TyApp.resolveTraitArgs?_wf pc env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
    have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
    have htr_mid : TyApp.TraitRefsWf T pc.env.prog _ :=
      (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt⟩
    have h1 : OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt (.poly _ _ _ _) p? v_llbc ⊢@{IProp GF}
        OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt _ p? v_llbc := by
      cases p? with
      | none => rw [evalTyAppPreds_poly_ownNoAddr_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hk hct hrm]; exact (hfNa γt v_llbc).1
      | some p => rw [evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hk hct hrm]; exact (hfOwn γt p v_llbc).1
    ihave Hown' := h1 $$ Hown
    icases (ih htr_mid) $$ [Hown' Hfrac] with ⟨%t', %p_el?, %τ_sub, %v_sub, %repl, %⟨hc', htr', hp_is, hsh'⟩, Hel, Hfr, Hw⟩
    · iframe Hown' Hfrac
    iexists t', p_el?, τ_sub, v_sub, repl; isplitr; · ipureintro; exact ⟨hc', htr', hp_is, hsh'⟩
    isplitl [Hel]; · iexact Hel; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
    icases Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr' with ⟨Hout, Hfr_out⟩
    isplitl [Hout]
    · cases p? with
      | none => rw [evalTyAppPreds_poly_ownNoAddr_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hk hct hrm]; iapply (hfNa γt (repl vs')).2; iexact Hout
      | some p => rw [evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hk hct hrm]; iapply (hfOwn γt p (repl vs')).2; iexact Hout
    · iexact Hfr_out
  | patternPoly _ _ _ _ _ _ hfOwn hfNa _ _ ih =>
    intro htr; iintro ⟨Hown, Hfrac⟩
    have htr_b : TyApp.TraitRefsWf T pc.env.prog _ :=
      (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    have h1 : OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt (.poly _ _ _ _) p? v_llbc ⊢@{IProp GF}
        OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt _ p? v_llbc := by
      cases p? with | none => exact (hfNa γt v_llbc).1 | some p => exact (hfOwn γt p v_llbc).1
    ihave Hown' := h1 $$ Hown
    icases (ih htr_b) $$ [Hown' Hfrac] with ⟨%t', %p_el?, %τ_sub, %v_sub, %repl, %⟨hc', htr', hp_is, hsh'⟩, Hel, Hfr, Hw⟩
    · iframe Hown' Hfrac
    iexists t', p_el?, τ_sub, v_sub, repl; isplitr; · ipureintro; exact ⟨hc', htr', hp_is, hsh'⟩
    isplitl [Hel]; · iexact Hel; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
    icases Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr' with ⟨Hout, Hfr_out⟩
    isplitl [Hout]
    · cases p? with | none => iapply (hfNa γt (repl vs')).2; iexact Hout | some p => iapply (hfOwn γt p (repl vs')).2; iexact Hout
    · iexact Hfr_out
  | @patternSym base pat _ _ _ ih =>
    intro htr; iintro ⟨Hown, Hfrac⟩
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F _ base pat v_llbc hnot).1 $$ Hfrac with Hfrac_b
    icases (ih htr) $$ [Hown Hfrac_b] with ⟨%t', %p_el?, %τ_sub, %v_sub, %repl, %⟨hc', htr', hp_is, hsh'⟩, Hel, Hfr, Hw⟩
    · iframe Hown Hfrac_b
    iexists t', p_el?, τ_sub, v_sub, repl; isplitr; · ipureintro; exact ⟨hc', htr', hp_is, .pattern hsh'⟩
    isplitl [Hel]; · iexact Hel; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
    icases Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr' with ⟨Hout, Hfr_out⟩
    isplitl [Hout]; · iexact Hout
    · iapply (OwnValLoanFrac_pattern_iff env L' Γ' ΓB' S' γt _ _ base pat (repl vs') (hnot_out vh')).2; iexact Hfr_out
  | @array elemTy len id tyApps cArgs trArgs rty rty_el rTys rTrs elem count mElem mCount
      arrSz elemSz elemAl hres hrl htrs hgp harr hlay_a hlay_e _ _ _ _ hlen_eq hcomp_el =>
    intro htr; iintro ⟨Hown, Hfrac⟩
    have htr_el : TyApp.TraitRefsWf T pc.env.prog (.poly elem tyApps cArgs trArgs) :=
      (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    cases v_llbc with
    | array vs =>
      icases (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F et (pre ++ v_hole :: post) elemTy len vs).1 $$ Hfrac with ⟨%⟨hl1, hl2⟩, Hl⟩
      have hlen_p : vs.length = mCount.toNat := by rw [hl2, hl1, hlen_eq]
      have hlt_v : pre.length < vs.length := by rw [hl2]; simp
      obtain ⟨vs_pre, v_mid, vs_post, rfl, hvsp⟩ := by
        obtain ⟨vm, hvm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_v, rfl⟩
        obtain ⟨vp, vq, h1, h2⟩ := ovs_split_list_eq hvm; exact ⟨vp, vs[pre.length], vq, h1, h2⟩
      have hvsp_post : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hl2; omega
      have hrep : (pre ++ v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
      have hlen_eq' : len = pre.length + 1 + post.length := hl1.symm.trans hrep
      irevert Hl; rw [hrep, ovs_replicate_split elemTy pre.length post.length]; iintro Hl
      icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre v_hole post
        (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
        vs_pre v_mid vs_post (by simp) hvsp).mp $$ Hl with ⟨Hm, Hp, Hq⟩
      irevert Hm; rw [Nat.zero_add]; iintro Hm
      cases p? with
      | none =>
        irevert Hown; rw [evalTyAppPreds_poly_ownNoAddr_array env.hκ.toInstCtx hres hrl htrs hgp harr γt (vs_pre ++ v_mid :: vs_post)]
        iintro ⟨%hlen_mC, HnoList⟩
        have hvs_len' : (vs_pre ++ v_mid :: vs_post).length = pre.length + 1 + post.length := by simp [hvsp, hvsp_post]; omega
        irevert HnoList; rw [hvs_len', ovs_replicate_split (TyApp.poly elem tyApps cArgs trArgs) pre.length post.length]; iintro HnoList
        icases (evalOwnNoAddrList_focus env.hκ.toInstCtx γt (by simp [hvsp])) $$ HnoList with ⟨Hown_mid, Hwand_outer⟩
        iexists (.poly elem tyApps cArgs trArgs), none, elemTy, v_mid, (fun u => .array (vs_pre ++ u :: vs_post))
        isplitr; · ipureintro; refine ⟨hcomp_el, htr_el, (fun h => by cases h), ?_⟩; rw [hlen_eq']; exact .sliceArray hvsp hvsp_post (.hole elemTy v_mid)
        isplitl [Hown_mid]; · iexact Hown_mid; isplitl [Hm]; · iexact Hm
        iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
        have ⟨hl_list, _⟩ := ⟨ovs_list_hctx_of_ctx hpr, ovs_inner_hctx_of_list hpr⟩
        isplitl [Hwand_outer Hel']
        · rw [evalTyAppPreds_poly_ownNoAddr_array env.hκ.toInstCtx hres hrl htrs hgp harr γt (vs_pre ++ vs' :: vs_post)]
          isplitr; · { ipureintro; simpa [hvsp] using hlen_mC }
          have hlen_u : (vs_pre ++ vs' :: vs_post).length = pre.length + 1 + post.length := by simp [hvsp, hvsp_post]; omega
          rw [hlen_u, ovs_replicate_split (TyApp.poly elem tyApps cArgs trArgs) pre.length post.length]
          iapply Hwand_outer; iexact Hel'
        · iapply (OwnValLoanFrac_slice_at_array_iff env L' Γ' ΓB' S' γt _ et (pre ++ vh' :: post) elemTy len (vs_pre ++ vs' :: vs_post)).mpr
          isplitr; · ipureintro; exact ⟨by simp [hvsp, hvsp_post]; omega, by simp [hvsp, hvsp_post]⟩
          rw [show (pre ++ vh' :: post).length = pre.length + 1 + post.length by simp; omega, ovs_replicate_split elemTy pre.length post.length]
          iapply (ovsOwnValLoanFracList_focus_at env L' Γ' ΓB' S' γt (F.plugCtx (.slice et pre .hole post) Fh') 0 pre vh' post
            (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
            vs_pre vs' vs_post (by simp) hvsp).mpr
          have hpre' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.slice et pre .hole post) Fh')
            (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
            env γt 0 pre (List.replicate pre.length elemTy) vs_pre (by simp) (by simp)
            (fun i hi => by simp [BorShrFracMap.plugCtx_atIdx_lt _ _ _ _ hi]) hl_list.1) $$ Hp
          have hpost' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.slice et pre .hole post) Fh')
            (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
            env γt (pre.length + 1) post (List.replicate post.length elemTy) vs_post (by simp) (by simp [hvsp_post])
            (fun i _ => by simp [BorShrFracMap.plugCtx_atIdx_gt _ _ _ _ (by omega : pre.length < pre.length + 1 + i)]) hl_list.2) $$ Hq
          have hmid_f : (F.plugCtx (.slice et pre .hole post) Fh').atIdx (0 + pre.length) = Fh' := by
            simp [BorShrFracMap.plugCtx, symValCtxPath]
          rw [hmid_f]; iframe Hfr' hpre' hpost'
      | some p =>
        have hvi : (vs_pre ++ v_mid :: vs_post)[pre.length]? = some v_mid := by simp [hvsp]
        icases (evalTyAppPreds_index_focus_own env.hκ.toInstCtx hres hrl htrs hgp harr hlay_e γt p
          (vs_pre ++ v_mid :: vs_post) hlen_p hvi) $$ Hown with ⟨Hown_mid, Hwand_outer⟩
        iexists (.poly elem tyApps cArgs trArgs), some (placeOffset p ⟨pre.length * elemSz.raw⟩), elemTy, v_mid, (fun u => .array (vs_pre ++ u :: vs_post))
        isplitr; · ipureintro; refine ⟨hcomp_el, htr_el, (fun _ => rfl), ?_⟩; rw [hlen_eq']; exact .sliceArray hvsp hvsp_post (.hole elemTy v_mid)
        isplitl [Hown_mid]; · iexact Hown_mid; isplitl [Hm]; · iexact Hm
        iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
        have ⟨hl_list, _⟩ := ⟨ovs_list_hctx_of_ctx hpr, ovs_inner_hctx_of_list hpr⟩
        isplitl [Hwand_outer Hel']
        · ihave Hout := Hwand_outer $$ %vs' Hel'
          irevert Hout
          rw [show (vs_pre ++ v_mid :: vs_post).set pre.length vs' = vs_pre ++ vs' :: vs_post from by simp [hvsp]]
          iintro Hout; iexact Hout
        · iapply (OwnValLoanFrac_slice_at_array_iff env L' Γ' ΓB' S' γt _ et (pre ++ vh' :: post) elemTy len (vs_pre ++ vs' :: vs_post)).mpr
          isplitr; · ipureintro; exact ⟨by simp [hvsp, hvsp_post]; omega, by simp [hvsp, hvsp_post]⟩
          rw [show (pre ++ vh' :: post).length = pre.length + 1 + post.length by simp; omega, ovs_replicate_split elemTy pre.length post.length]
          iapply (ovsOwnValLoanFracList_focus_at env L' Γ' ΓB' S' γt (F.plugCtx (.slice et pre .hole post) Fh') 0 pre vh' post
            (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy)
            vs_pre vs' vs_post (by simp) hvsp).mpr
          have hpre' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.slice et pre .hole post) Fh')
            (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
            env γt 0 pre (List.replicate pre.length elemTy) vs_pre (by simp) (by simp)
            (fun i hi => by simp [BorShrFracMap.plugCtx_atIdx_lt _ _ _ _ hi]) hl_list.1) $$ Hp
          have hpost' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.slice et pre .hole post) Fh')
            (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
            env γt (pre.length + 1) post (List.replicate post.length elemTy) vs_post (by simp) (by simp [hvsp_post])
            (fun i _ => by simp [BorShrFracMap.plugCtx_atIdx_gt _ _ _ _ (by omega : pre.length < pre.length + 1 + i)]) hl_list.2) $$ Hq
          have hmid_f : (F.plugCtx (.slice et pre .hole post) Fh').atIdx (0 + pre.length) = Fh' := by
            simp [BorShrFracMap.plugCtx, symValCtxPath]
          rw [hmid_f]; iframe Hfr' hpre' hpost'
    | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | @slice _ id tyApps cArgs trArgs _ _ _ elem hres hrl htrs hgp _ _ =>
    intro _; iintro ⟨Hown, _⟩; iexfalso
    cases p? with
    | none =>
      irevert Hown; rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
      simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]; exact .rfl
    | some p =>
      irevert Hown; rw [evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
      simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp]; exact .rfl
  | structTuple | structAdt | enumAdt | box | adtBox | refMut
  | refShr | rawPtr | fnPtr | never | unsafeCell | hiResolved =>
    intro _; iintro ⟨_, Hfrac⟩; iexfalso
    all_goals try (unfold OwnValLoanFrac at Hfrac; rw [ownValLoanFracCore.eq_def] at Hfrac; iexact Hfrac)
    rename_i hleaf _
    cases ‹SymTy› with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ | never | ref _ _ _ =>
      unfold OwnValLoanFrac at Hfrac; rw [ownValLoanFracCore.eq_def] at Hfrac; iexact Hfrac
    | tuple _ | adt _ _ _ _ _ | array _ _ | slice _ _ | box _ | pattern _ _ =>
      cases hleaf

private theorem sp_evalOwnNoAddrList_focus (κ : InstCtx T GF pc sem) (γt : LLBCThreadId) :
    ∀ {ts_pre : List TyApp} {ti : TyApp} {ts_post : List TyApp}
      {vs_pre : List LLBCVal} {vi : LLBCVal} {vs_post : List LLBCVal},
      ts_pre.length = vs_pre.length →
      evalOwnNoAddrList κ (evalTyAppPreds κ) (ts_pre ++ ti :: ts_post) γt (vs_pre ++ vi :: vs_post) 64 ⊢@{IProp GF}
        (evalTyAppPreds κ ti).ownNoAddr γt vi ∗
        (∀ u, (evalTyAppPreds κ ti).ownNoAddr γt u -∗
          evalOwnNoAddrList κ (evalTyAppPreds κ) (ts_pre ++ ti :: ts_post) γt (vs_pre ++ u :: vs_post) 64)
  | [], ti, ts_post, [], vi, vs_post, _ => by
    simp only [List.nil_append]; rw [evalOwnNoAddrList.eq_2, evalTyAppPreds_ownNoAddr]
    iintro ⟨Hi, Htail⟩; isplitl [Hi]; · iexact Hi
    · iintro %u Hu; rw [evalOwnNoAddrList.eq_2, evalTyAppPreds_ownNoAddr]; iframe Hu Htail
  | _ :: _, _, _, [], _, _, hlen | [], _, _, _ :: _, _, _, hlen => by simp at hlen
  | t :: ts_pre, ti, ts_post, v :: vs_pre, vi, vs_post, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen; simp only [List.cons_append]
    rw [evalOwnNoAddrList.eq_2]
    iintro ⟨Hhead, Htail⟩
    icases sp_evalOwnNoAddrList_focus κ γt hlen $$ Htail with ⟨Hi, Hwand⟩
    isplitl [Hi]; · iexact Hi
    · iintro %u Hu; rw [evalOwnNoAddrList.eq_2]; isplitl [Hhead]; · iexact Hhead; · iapply Hwand; iexact Hu

private theorem sp_evalTyAppPreds_poly_ownNoAddr_struct (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {fields : List PolyTyId} {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {sizedFields : List (Offset × _root_.MiniRust.Ty)} {head : TupleHeadLayout}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt) (hkind : adt.kind = .Struct fields)
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none) (hnb : adt.isBox = false) (hnu : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (htup : rty.ty = .Tuple sizedFields head none) (γt : LLBCThreadId) (vs : List LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.tuple vs) =
      iprop(⌜vs.length = fields.length⌝ ∗ evalOwnNoAddrList κ (evalTyAppPreds κ)
        (fields.map (fun fid => .poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))) γt vs 64) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnb, hnu, htup, Bool.false_eq_true, ↓reduceIte]

private theorem sp_evalTyAppPreds_poly_ownNoAddr_enum (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    {adt : PolyAdtDecl} {variants : List (String × Int × List PolyTyId)}
    {mConsts' : List Int} {rTraits' : List ResolvedTraitRef}
    {vmap : SpecMap Int Variant} {dt : IntType} {disc : Discriminator} {size : Size} {align : Align}
    {d : Int} {vName : String} {vFields : List PolyTyId} {var : Variant}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (hadt : findAdt? pc.bundle declId = .ok adt) (hkind : adt.kind = .Enum variants)
    (hct : resolveConstsAndTraitsLocal T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 = .ok (mConsts', rTraits'))
    (hnone : sem.adtEnv declId = none) (hnb : adt.isBox = false) (hnu : (adt.isUnsafeCell || adt.isUnsafePinned) = false)
    (henum : rty.ty = .Enum vmap dt disc size align)
    (hvf : variants.find? (fun (_, vd, _) => vd == d) = some (vName, d, vFields)) (hvm : vmap.get d = some var)
    (γt : LLBCThreadId) (vs : List LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.variant d vs) =
      iprop(⌜vs.length = vFields.length⌝ ∗ evalOwnNoAddrList κ (evalTyAppPreds κ)
        (vFields.map (fun fid => .poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))) γt vs 64) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnb, hnu, henum, hvf, hvm, Bool.false_eq_true, ↓reduceIte]

private theorem sp_evalTyAppPreds_poly_ownNoAddr_array (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    {elem : PolyTyId} {count : PolyConst} {mElem : _root_.MiniRust.Ty} {mCount : Int}
    (hres : TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 = .ok rty)
    (hrl : TyApp.resolveList? T pc κ tyApps true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs)
    (hgp : getPolyTy? pc.bundle id = .ok (.Array elem count)) (harr : rty.ty = .Array mElem mCount)
    (γt : LLBCThreadId) (vs : List LLBCVal) :
    (evalTyAppPreds κ (.poly id tyApps cArgs trArgs)).ownNoAddr γt (.array vs) =
      iprop(⌜vs.length = mCount.toNat⌝ ∗ evalOwnNoAddrList κ (evalTyAppPreds κ)
        (List.replicate vs.length (.poly elem tyApps cArgs trArgs)) γt vs 64) := by
  rw [evalTyAppPreds_ownNoAddr, evalOwnNoAddr_poly]; unfold evalOwnNoAddrPoly
  simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, harr]

private theorem sp_noneSlice_step_focus_tr
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    {C_step : SymValCtx}
    (hstep : (C_step = .box .hole) ∨ (∃ pre post, C_step = .tuple pre .hole post) ∨
      (∃ tid vid disc pre post, C_step = .variant tid vid disc pre .hole post) ∨
      (∃ et pre post, C_step = .array et pre .hole post))
    {τ : SymTy} {t_root : TyApp} {p? : Option MrPlace}
    {F : BorShrFracMap} {v_hole : SymVal} {v_llbc : LLBCVal}
    (hcomp : SymTyAppCompat env τ t_root)
    (htr : TyApp.TraitRefsWf T pc.env.prog t_root) :
    OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t_root p? v_llbc ∗
      OwnValLoanFrac env L Γ Γ_symB S γt F (C_step.plug v_hole) τ v_llbc ⊢@{IProp GF}
      ∃ (t' : TyApp) (p_el? : Option MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧
          TyApp.TraitRefsWf T pc.env.prog t' ∧
          (p?.isSome = true ∨ C_step.hasBoxHop = true → p_el?.isSome = true) ∧
          CbReplShape (krate := env.krate) C_step τ v_llbc τ_sub v_sub repl⌝ ∗
        OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p_el? v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C_step) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C_step L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p_el? v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t_root p? (repl v_sub') ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C_step F_hole') (C_step.plug v_hole') τ (repl v_sub')) := by
  have hne : C_step ≠ .hole := by rcases hstep with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
  have hns : C_step.insideLoanShr = false := by
    rcases hstep with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [SymValCtx.insideLoanShr]
  have hnot := ovs_plug_not_outer_of_ne_hole (v_hole := v_hole) hne hns
  have hnot_out : ∀ vh', ∀ t ℓ' σ' snap, C_step.plug vh' ≠ .bot t ∧ C_step.plug vh' ≠ .loanMut ℓ' t ∧
      C_step.plug vh' ≠ .ignored t ∧ C_step.plug vh' ≠ .sym σ' t ∧ C_step.plug vh' ≠ .symB σ' t ∧
      C_step.plug vh' ≠ .loanShr ℓ' snap := fun vh' => ovs_plug_not_outer_of_ne_hole (v_hole := vh') hne hns
  revert htr; induction hcomp with
  | @typeVar _ id vid tyApps cArgs trArgs a rty rTys rTrs hres hrl htrs hgp harg _ _ _ ih =>
    intro htr; iintro ⟨Hown, Hfrac⟩
    have htr_a := ((TyApp.traitRefsWf_poly).mp htr).1 a (List.mem_of_getElem? harg)
    icases (ovs_ownValLoanFrac_ne_outer_peek env L Γ Γ_symB S γt hne hns _ F v_llbc) $$ Hfrac with ⟨%⟨hn1, hn2⟩, Hfrac⟩
    irevert Hown; cases p? with
    | none => rw [evalValNoAddr_typeVar_eq env.hκ.toInstCtx hres hrl htrs hgp harg γt hn1 hn2]
    | some p => rw [evalValPlace_typeVar_eq env.hκ.toInstCtx hres hrl htrs hgp harg γt p hn1 hn2]
    iintro Hown; icases (ih htr_a) $$ [Hown Hfrac] with ⟨%t', %p_el?, %τ_sub, %v_sub, %repl, %⟨hc', htr', hp_is, hsh'⟩, Hel, Hfr, Hw⟩
    · iframe Hown Hfrac
    iexists t', p_el?, τ_sub, v_sub, repl; isplitr; · ipureintro; exact ⟨hc', htr', hp_is, hsh'⟩
    isplitl [Hel]; · iexact Hel; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
    icases Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr' with ⟨Hout, Hfr_out⟩
    isplitl [Hout]
    · have hn1' : repl vs' ≠ .bot := by cases hsh' <;> intro h <;> cases h
      have hn2' : (∀ ℓ, repl vs' ≠ .loanMut ℓ) ∧ (∀ ℓ s, repl vs' ≠ .loanShr ℓ s) := ⟨fun ℓ h => by cases hsh' <;> cases h, fun ℓ s h => by cases hsh' <;> cases h⟩
      cases p? with
      | none => rw [evalValNoAddr_typeVar_eq env.hκ.toInstCtx hres hrl htrs hgp harg γt hn1' hn2']; iexact Hout
      | some p => rw [evalValPlace_typeVar_eq env.hκ.toInstCtx hres hrl htrs hgp harg γt p hn1' hn2']; iexact Hout
    · iexact Hfr_out
  | @adtAlias _ id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs' adt inner mConsts' rTraits'
      hres hrl htrs hgp hadt hk hct hrm hfOwn hfNa _ _ ih =>
    intro htr; iintro ⟨Hown, Hfrac⟩
    have htp := (TyApp.traitRefsWf_poly).mp htr
    have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
    have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
      (TyApp.resolveList?_wf pc env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
    have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
    have htr_mid : TyApp.TraitRefsWf T pc.env.prog _ :=
      (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt⟩
    have h1 : OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt (.poly _ _ _ _) p? v_llbc ⊢@{IProp GF} OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt _ p? v_llbc := by
      cases p? with
      | none => rw [evalTyAppPreds_poly_ownNoAddr_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hk hct hrm]; exact (hfNa γt v_llbc).1
      | some p => rw [evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hk hct hrm]; exact (hfOwn γt p v_llbc).1
    ihave Hown' := h1 $$ Hown
    icases (ih htr_mid) $$ [Hown' Hfrac] with ⟨%t', %p_el?, %τ_sub, %v_sub, %repl, %⟨hc', htr', hp_is, hsh'⟩, Hel, Hfr, Hw⟩
    · iframe Hown' Hfrac
    iexists t', p_el?, τ_sub, v_sub, repl; isplitr; · ipureintro; exact ⟨hc', htr', hp_is, hsh'⟩
    isplitl [Hel]; · iexact Hel; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
    icases Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr' with ⟨Hout, Hfr_out⟩
    isplitl [Hout]
    · cases p? with
      | none => rw [evalTyAppPreds_poly_ownNoAddr_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hk hct hrm]; iapply (hfNa γt (repl vs')).2; iexact Hout
      | some p => rw [evalTyAppPreds_poly_ownPlace_adtAlias_all env.hκ.toInstCtx hres hrl htrs hgp hadt hk hct hrm]; iapply (hfOwn γt p (repl vs')).2; iexact Hout
    · iexact Hfr_out
  | patternPoly _ _ _ _ _ _ hfOwn hfNa _ _ ih =>
    intro htr; iintro ⟨Hown, Hfrac⟩
    have htr_b : TyApp.TraitRefsWf T pc.env.prog _ := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
    have h1 : OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt (.poly _ _ _ _) p? v_llbc ⊢@{IProp GF} OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt _ p? v_llbc := by
      cases p? with | none => exact (hfNa γt v_llbc).1 | some p => exact (hfOwn γt p v_llbc).1
    ihave Hown' := h1 $$ Hown
    icases (ih htr_b) $$ [Hown' Hfrac] with ⟨%t', %p_el?, %τ_sub, %v_sub, %repl, %⟨hc', htr', hp_is, hsh'⟩, Hel, Hfr, Hw⟩
    · iframe Hown' Hfrac
    iexists t', p_el?, τ_sub, v_sub, repl; isplitr; · ipureintro; exact ⟨hc', htr', hp_is, hsh'⟩
    isplitl [Hel]; · iexact Hel; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
    icases Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr' with ⟨Hout, Hfr_out⟩
    isplitl [Hout]
    · cases p? with | none => iapply (hfNa γt (repl vs')).2; iexact Hout | some p => iapply (hfOwn γt p (repl vs')).2; iexact Hout
    · iexact Hfr_out
  | @patternSym base pat _ _ _ ih =>
    intro htr; iintro ⟨Hown, Hfrac⟩
    icases (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F (C_step.plug v_hole) base pat v_llbc hnot).1 $$ Hfrac with Hfrac_b
    icases (ih htr) $$ [Hown Hfrac_b] with ⟨%t', %p_el?, %τ_sub, %v_sub, %repl, %⟨hc', htr', hp_is, hsh'⟩, Hel, Hfr, Hw⟩
    · iframe Hown Hfrac_b
    iexists t', p_el?, τ_sub, v_sub, repl; isplitr; · ipureintro; exact ⟨hc', htr', hp_is, .pattern hsh'⟩
    isplitl [Hel]; · iexact Hel; isplitl [Hfr]; · iexact Hfr
    iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
    icases Hw $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr' with ⟨Hout, Hfr_out⟩
    isplitl [Hout]; · iexact Hout
    · iapply (OwnValLoanFrac_pattern_iff env L' Γ' ΓB' S' γt _ (C_step.plug vh') base pat (repl vs') (hnot_out vh')).2; iexact Hfr_out
  | @box innerTy id tyApps cArgs trArgs _ _ _ inner _ _ _ hres hrl htrs hgp _ hcomp_in =>
    intro htr; rcases hstep with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · have htr_in : TyApp.TraitRefsWf T pc.env.prog (.poly inner tyApps cArgs trArgs) := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
      iintro ⟨Hown, Hfrac⟩; cases v_llbc with
      | box p_heap inner_v =>
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F v_hole innerTy p_heap inner_v).1 $$ Hfrac with Hfr_in
        have Hstep_box :
            OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt (.poly id tyApps cArgs trArgs) p? (.box p_heap inner_v) ⊢@{IProp GF}
              (evalTyAppPreds env.hκ.toInstCtx (.poly inner tyApps cArgs trArgs)).ownPlace γt p_heap inner_v ∗
              (∀ u, (evalTyAppPreds env.hκ.toInstCtx (.poly inner tyApps cArgs trArgs)).ownPlace γt p_heap u -∗
                OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt (.poly id tyApps cArgs trArgs) p? (.box p_heap u)) := by
          cases p? with
          | none =>
            rw [OwnValAtPlaceOrNoAddr, evalTyAppPreds_poly_ownNoAddr_box env.hκ.toInstCtx hres hrl htrs hgp]
            iintro ⟨%bid, %sz, %al, %hp, Htok, Hin⟩; isplitl [Hin]; · iexact Hin
            iintro %u Hu; rw [OwnValAtPlaceOrNoAddr, evalTyAppPreds_poly_ownNoAddr_box env.hκ.toInstCtx hres hrl htrs hgp]
            iexists bid, sz, al; isplitr; · ipureintro; exact hp; iframe Htok Hu
          | some p => exact evalTyAppPreds_box_acc_own env.hκ.toInstCtx hres hrl htrs hgp γt p p_heap inner_v
        icases Hstep_box $$ Hown with ⟨Hpl_in, Hwand⟩
        iexists (.poly inner tyApps cArgs trArgs), some p_heap, innerTy, inner_v, (fun u => .box p_heap u)
        isplitr; · ipureintro; exact ⟨hcomp_in, htr_in, (fun _ => rfl), .box (.hole innerTy inner_v)⟩
        isplitl [Hpl_in]; · iexact Hpl_in; isplitl [Hfr_in]; · simpa [BorShrFracMap.atCtx_box] using Hfr_in
        iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hpl' Hfr'
        isplitl [Hwand Hpl']; · iapply Hwand; iexact Hpl'
        · iapply (OwnValLoanFrac_box_iff env L' Γ' ΓB' S' γt _ vh' innerTy p_heap vs').2
          simpa [BorShrFracMap.plugCtx, symValCtxPath] using Hfr'
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
    all_goals (unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf)
  | @adtBox innerTy id tyApps cArgs trArgs _ _ _ declId tArgs cArgs' trArgs' adt mConsts' rTraits' inner _ _
      hres hrl htrs hgp hadt hna hct hnone hbox ht0 _ hcomp_in =>
    intro htr; rcases hstep with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · have htr_in : TyApp.TraitRefsWf T pc.env.prog (.poly inner tyApps cArgs trArgs) := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
      iintro ⟨Hown, Hfrac⟩; cases v_llbc with
      | box p_heap inner_v =>
        icases (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F v_hole innerTy p_heap inner_v).1 $$ Hfrac with Hfr_in
        have Hstep_box :
            OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt (.poly id tyApps cArgs trArgs) p? (.box p_heap inner_v) ⊢@{IProp GF}
              (evalTyAppPreds env.hκ.toInstCtx (.poly inner tyApps cArgs trArgs)).ownPlace γt p_heap inner_v ∗
              (∀ u, (evalTyAppPreds env.hκ.toInstCtx (.poly inner tyApps cArgs trArgs)).ownPlace γt p_heap u -∗
                OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt (.poly id tyApps cArgs trArgs) p? (.box p_heap u)) := by
          cases p? with
          | none =>
            rw [OwnValAtPlaceOrNoAddr, evalTyAppPreds_poly_ownNoAddr_adtBox env.hκ.toInstCtx hres hrl htrs hgp hadt hna hct hnone hbox ht0]
            iintro ⟨%bid, %sz, %al, %hp, Htok, Hin⟩; isplitl [Hin]; · iexact Hin
            iintro %u Hu; rw [OwnValAtPlaceOrNoAddr, evalTyAppPreds_poly_ownNoAddr_adtBox env.hκ.toInstCtx hres hrl htrs hgp hadt hna hct hnone hbox ht0]
            iexists bid, sz, al; isplitr; · ipureintro; exact hp; iframe Htok Hu
          | some p => exact evalTyAppPreds_adtBox_acc_own env.hκ.toInstCtx hres hrl htrs hgp hadt hna hct hnone hbox ht0 γt p p_heap inner_v
        icases Hstep_box $$ Hown with ⟨Hpl_in, Hwand⟩
        iexists (.poly inner tyApps cArgs trArgs), some p_heap, innerTy, inner_v, (fun u => .box p_heap u)
        isplitr; · ipureintro; exact ⟨hcomp_in, htr_in, (fun _ => rfl), .box (.hole innerTy inner_v)⟩
        isplitl [Hpl_in]; · iexact Hpl_in; isplitl [Hfr_in]; · simpa [BorShrFracMap.atCtx_box] using Hfr_in
        iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hpl' Hfr'
        isplitl [Hwand Hpl']; · iapply Hwand; iexact Hpl'
        · iapply (OwnValLoanFrac_box_iff env L' Γ' ΓB' S' γt _ vh' innerTy p_heap vs').2
          simpa [BorShrFracMap.plugCtx, symValCtxPath] using Hfr'
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
    all_goals (unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf)
  | @structTuple τs id tyApps cArgs trArgs rty rTys rTrs declId tArgs cArgs' trArgs'
      adt fields mConsts' rTraits' sizedFields head hres hrl htrs hgp hadt hkind hct
      hnone hnotBox hnotUC htup hnp hlen1 hlen2 hlay_fields hcompat_fields =>
    intro htr; rcases hstep with rfl | ⟨pre, post, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
    · iintro ⟨Hown, Hfrac⟩
      have htp := (TyApp.traitRefsWf_poly).mp htr
      have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
      have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
        (TyApp.resolveList?_wf pc env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
      have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
      have htr_subTrs := TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt
      cases v_llbc with
      | tuple vs =>
        icases (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F (pre ++ v_hole :: post) τs vs).1 $$ Hfrac with ⟨%⟨hτs_len, hvs_len⟩, Hlist⟩
        have hlt : pre.length < τs.length := by rw [← hτs_len]; simp
        obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, τs[pre.length]? = some m := ⟨τs[pre.length], List.getElem?_eq_getElem hlt⟩
        obtain ⟨τ_pre, τ_post, rfl, hτ_pre⟩ := ovs_split_list_eq hτ_mid
        have hτ_post : τ_post.length = post.length := by simp only [List.length_append, List.length_cons] at hτs_len; omega
        have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
        obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m := ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
        obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := ovs_split_list_eq hv_mid
        have hvs_post : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvs_len; omega
        let fieldApps := fields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
        have hlt_f : pre.length < fields.length := hlen2 ▸ hlt
        have hlt_fa : pre.length < fieldApps.length := by simp [fieldApps, hlt_f]
        let ti := fieldApps[pre.length]; have hti : fieldApps[pre.length]? = some ti := List.getElem?_eq_getElem hlt_fa
        have htr_ti : TyApp.TraitRefsWf T pc.env.prog ti := by
          have hm := List.mem_of_getElem? hti; simp only [fieldApps, List.mem_map] at hm
          rcases hm with ⟨fid, _, rfl⟩; exact (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, htr_subTrs⟩
        have hcomp_i := hcompat_fields pre.length τ_mid ti (by simp [hτ_pre]) hti
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre v_hole post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).1 $$ Hlist with
          ⟨Hfr_mid, Hfr_pre, Hfr_post⟩
        irevert Hfr_mid; rw [Nat.zero_add]; iintro Hfr_mid
        cases p? with
        | none =>
          have hfa_sp : fieldApps = fieldApps.take pre.length ++ ti :: fieldApps.drop (pre.length + 1) := by
            have := List.take_append_drop pre.length fieldApps; rw [List.drop_eq_getElem_cons hlt_fa] at this; exact this.symm
          have hfpre_len : (fieldApps.take pre.length).length = vs_pre.length := by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_fa), hvs_pre]
          irevert Hown; rw [OwnValAtPlaceOrNoAddr, sp_evalTyAppPreds_poly_ownNoAddr_struct env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup]
          iintro ⟨%hlen_f, HnoList⟩
          change evalOwnNoAddrList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx) fieldApps γt (vs_pre ++ v_mid :: vs_post) 64 at HnoList
          irevert HnoList; conv => lhs; rw [hfa_sp]
          iintro HnoList; icases (sp_evalOwnNoAddrList_focus env.hκ.toInstCtx γt hfpre_len) $$ HnoList with ⟨Hown_mid, Hwand_outer⟩
          iexists ti, none, τ_mid, v_mid, (fun u => .tuple (vs_pre ++ u :: vs_post))
          isplitr; · ipureintro; exact ⟨hcomp_i, htr_ti, (fun h => by simp [SymValCtx.hasBoxHop] at h), .tuple hτ_pre hτ_post hvs_pre hvs_post (.hole τ_mid v_mid)⟩
          isplitl [Hown_mid]; · iexact Hown_mid; isplitl [Hfr_mid]; · simpa [BorShrFracMap.atCtx_tuple] using Hfr_mid
          iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
          have ⟨hl_list, _⟩ := ⟨ovs_list_hctx_of_ctx hpr, ovs_inner_hctx_of_list hpr⟩
          isplitl [Hwand_outer Hel']
          · rw [OwnValAtPlaceOrNoAddr, sp_evalTyAppPreds_poly_ownNoAddr_struct env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup]
            isplitr; · ipureintro; simpa [hvs_pre] using hlen_f
            change evalOwnNoAddrList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx) fieldApps γt (vs_pre ++ vs' :: vs_post) 64
            rw [hfa_sp]; iapply Hwand_outer; iexact Hel'
          · iapply (OwnValLoanFrac_tuple_iff env L' Γ' ΓB' S' γt _ (pre ++ vh' :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ vs' :: vs_post)).2
            isplitr; · ipureintro; exact ⟨hτs_len, by simpa [hvs_pre] using hvs_len⟩
            iapply (ovsOwnValLoanFracList_focus_at env L' Γ' ΓB' S' γt (F.plugCtx (.tuple pre .hole post) Fh') 0 pre vh' post τ_pre τ_mid τ_post vs_pre vs' vs_post hτ_pre hvs_pre).2
            have hpre' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.tuple pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
              env γt 0 pre τ_pre vs_pre hτ_pre hvs_pre (fun i hi => by simp [BorShrFracMap.plugCtx_atIdx_lt _ _ _ _ hi]) hl_list.1) $$ Hfr_pre
            have hpost' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.tuple pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
              env γt (pre.length + 1) post τ_post vs_post hτ_post hvs_post (fun i _ => by simp [BorShrFracMap.plugCtx_atIdx_gt _ _ _ _ (by omega : pre.length < pre.length + 1 + i)]) hl_list.2) $$ Hfr_post
            have hmid_f : (F.plugCtx (.tuple pre .hole post) Fh').atIdx (0 + pre.length) = Fh' := by simp [BorShrFracMap.plugCtx, symValCtxPath]
            rw [hmid_f]; iframe Hfr' hpre' hpost'
        | some p =>
          have hlen_p : (vs_pre ++ v_mid :: vs_post).length = sizedFields.length ∧ (vs_pre ++ v_mid :: vs_post).length = fields.length :=
            ⟨hvs_len.trans (hτs_len.trans hlen1), hvs_len.trans (hτs_len.trans hlen2)⟩
          have hal : tupleFieldsAligned T p sizedFields = true := by
            by_cases ha : tupleFieldsAligned T p sizedFields = true; exact ha
            have hfal : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr ha
            exfalso; ihave %hf : False := by
              irevert Hown; rw [OwnValAtPlaceOrNoAddr, evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
              simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC, htup, Bool.false_eq_true, ↓reduceIte, hlen_p.1, hlen_p.1.symm.trans hlen_p.2, List.length_map, beq_self_eq_true, Bool.and_self, hfal]
              iintro ⟨%mvs, _, Hpts, _⟩; icases live_place_pts_tuple_aligned pc.env p (.own 1) (.Tuple mvs) sizedFields head $$ Hpts with %hh
              ipureintro; have h2 := tupleFieldsAligned_of_nonPacked T p sizedFields head (htup ▸ hnp) hh; rw [h2] at ha; exact ha rfl
            exact hf
          have hlt_sf : pre.length < sizedFields.length := hlen1 ▸ hlt
          let off := sizedFields[pre.length].1; let fty := sizedFields[pre.length].2
          have hsfi : sizedFields[pre.length]? = some (off, fty) := List.getElem?_eq_getElem hlt_sf
          have hvi : (vs_pre ++ v_mid :: vs_post)[pre.length]? = some v_mid := by simp [hvs_pre]
          icases (evalTyAppPreds_field_focus_own env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup γt p (vs_pre ++ v_mid :: vs_post) hlen_p hal hti hsfi hvi) $$ Hown with ⟨Hown_mid, Hwand_outer⟩
          iexists ti, some (placeOffset p off), τ_mid, v_mid, (fun u => .tuple (vs_pre ++ u :: vs_post))
          isplitr; · ipureintro; exact ⟨hcomp_i, htr_ti, (fun _ => rfl), .tuple hτ_pre hτ_post hvs_pre hvs_post (.hole τ_mid v_mid)⟩
          isplitl [Hown_mid]; · iexact Hown_mid; isplitl [Hfr_mid]; · simpa [BorShrFracMap.atCtx_tuple] using Hfr_mid
          iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
          have ⟨hl_list, _⟩ := ⟨ovs_list_hctx_of_ctx hpr, ovs_inner_hctx_of_list hpr⟩
          isplitl [Hwand_outer Hel']
          · ihave Ho := Hwand_outer $$ %vs' Hel'; irevert Ho
            rw [show (vs_pre ++ v_mid :: vs_post).set pre.length vs' = vs_pre ++ vs' :: vs_post from by simp [hvs_pre]]; iintro Ho; iexact Ho
          · iapply (OwnValLoanFrac_tuple_iff env L' Γ' ΓB' S' γt _ (pre ++ vh' :: post) (τ_pre ++ τ_mid :: τ_post) (vs_pre ++ vs' :: vs_post)).2
            isplitr; · ipureintro; exact ⟨hτs_len, by simpa [hvs_pre] using hvs_len⟩
            iapply (ovsOwnValLoanFracList_focus_at env L' Γ' ΓB' S' γt (F.plugCtx (.tuple pre .hole post) Fh') 0 pre vh' post τ_pre τ_mid τ_post vs_pre vs' vs_post hτ_pre hvs_pre).2
            have hpre' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.tuple pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
              env γt 0 pre τ_pre vs_pre hτ_pre hvs_pre (fun i hi => by simp [BorShrFracMap.plugCtx_atIdx_lt _ _ _ _ hi]) hl_list.1) $$ Hfr_pre
            have hpost' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.tuple pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
              env γt (pre.length + 1) post τ_post vs_post hτ_post hvs_post (fun i _ => by simp [BorShrFracMap.plugCtx_atIdx_gt _ _ _ _ (by omega : pre.length < pre.length + 1 + i)]) hl_list.2) $$ Hfr_post
            have hmid_f : (F.plugCtx (.tuple pre .hole post) Fh').atIdx (0 + pre.length) = Fh' := by simp [BorShrFracMap.plugCtx, symValCtxPath]
            rw [hmid_f]; iframe Hfr' hpre' hpost'
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    all_goals (unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf)
  | @structAdt id_s rs ts cs trs fTys id tyApps cArgs trArgs rty rTys rTrs declId tArgs
      cArgs' trArgs' adt fields mConsts' rTraits' sizedFields head hstruct hres hrl htrs
      hgp hadt hkind hct hnone hnotBox hnotUC htup hnp hlen1 hlen2 _ hlay_fields hcompat_fields =>
    intro htr; rcases hstep with rfl | ⟨pre, post, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
    · iintro ⟨Hown, Hfrac⟩
      have htp := (TyApp.traitRefsWf_poly).mp htr
      have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
      have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
        (TyApp.resolveList?_wf pc env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
      have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
      have htr_subTrs := TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt
      cases v_llbc with
      | tuple vs =>
        icases (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F (pre ++ v_hole :: post) id_s rs ts cs trs vs hstruct).1 $$ Hfrac with ⟨%⟨hf_len, hvs_len⟩, Hlist⟩
        have hlt : pre.length < fTys.length := by rw [← hf_len]; simp
        obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, fTys[pre.length]? = some m := ⟨fTys[pre.length], List.getElem?_eq_getElem hlt⟩
        obtain ⟨τ_pre, τ_post, hft_eq, hτ_pre⟩ := ovs_split_list_eq hτ_mid
        have hstruct' := hstruct; rw [hft_eq] at hstruct'
        have hτ_post : τ_post.length = post.length := by rw [hft_eq] at hf_len; simp only [List.length_append, List.length_cons] at hf_len; omega
        have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
        obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m := ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
        obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := ovs_split_list_eq hv_mid
        have hvs_post : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvs_len; omega
        let fieldApps := fields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
          (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
        have hlt_f : pre.length < fields.length := hlen2 ▸ hlt
        have hlt_fa : pre.length < fieldApps.length := by simp [fieldApps, hlt_f]
        let ti := fieldApps[pre.length]; have hti : fieldApps[pre.length]? = some ti := List.getElem?_eq_getElem hlt_fa
        have htr_ti : TyApp.TraitRefsWf T pc.env.prog ti := by
          have hm := List.mem_of_getElem? hti; simp only [fieldApps, List.mem_map] at hm
          rcases hm with ⟨fid, _, rfl⟩; exact (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, htr_subTrs⟩
        have hcomp_i := hcompat_fields pre.length τ_mid ti hτ_mid hti
        irevert Hlist; rw [hft_eq]; iintro Hlist
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre v_hole post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).1 $$ Hlist with
          ⟨Hfr_mid, Hfr_pre, Hfr_post⟩
        irevert Hfr_mid; rw [Nat.zero_add]; iintro Hfr_mid
        cases p? with
        | none =>
          have hfa_sp : fieldApps = fieldApps.take pre.length ++ ti :: fieldApps.drop (pre.length + 1) := by
            have := List.take_append_drop pre.length fieldApps; rw [List.drop_eq_getElem_cons hlt_fa] at this; exact this.symm
          have hfpre_len : (fieldApps.take pre.length).length = vs_pre.length := by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_fa), hvs_pre]
          irevert Hown; rw [OwnValAtPlaceOrNoAddr, sp_evalTyAppPreds_poly_ownNoAddr_struct env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup]
          iintro ⟨%hlen_f, HnoList⟩
          change evalOwnNoAddrList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx) fieldApps γt (vs_pre ++ v_mid :: vs_post) 64 at HnoList
          irevert HnoList; conv => lhs; rw [hfa_sp]
          iintro HnoList; icases (sp_evalOwnNoAddrList_focus env.hκ.toInstCtx γt hfpre_len) $$ HnoList with ⟨Hown_mid, Hwand_outer⟩
          iexists ti, none, τ_mid, v_mid, (fun u => .tuple (vs_pre ++ u :: vs_post))
          isplitr; · ipureintro; exact ⟨hcomp_i, htr_ti, (fun h => by simp [SymValCtx.hasBoxHop] at h), .struct hstruct' hτ_pre hτ_post hvs_pre hvs_post (.hole τ_mid v_mid)⟩
          isplitl [Hown_mid]; · iexact Hown_mid; isplitl [Hfr_mid]; · simpa [BorShrFracMap.atCtx_tuple] using Hfr_mid
          iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
          have ⟨hl_list, _⟩ := ⟨ovs_list_hctx_of_ctx hpr, ovs_inner_hctx_of_list hpr⟩
          isplitl [Hwand_outer Hel']
          · rw [OwnValAtPlaceOrNoAddr, sp_evalTyAppPreds_poly_ownNoAddr_struct env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup]
            isplitr; · ipureintro; simpa [hvs_pre] using hlen_f
            change evalOwnNoAddrList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx) fieldApps γt (vs_pre ++ vs' :: vs_post) 64
            rw [hfa_sp]; iapply Hwand_outer; iexact Hel'
          · iapply (OwnValLoanFrac_struct_iff env L' Γ' ΓB' S' γt _ (pre ++ vh' :: post) id_s rs ts cs trs (vs_pre ++ vs' :: vs_post) hstruct').2
            isplitr; · ipureintro; exact ⟨by simpa [hft_eq] using hf_len, by simpa [hvs_pre] using hvs_len⟩
            iapply (ovsOwnValLoanFracList_focus_at env L' Γ' ΓB' S' γt (F.plugCtx (.tuple pre .hole post) Fh') 0 pre vh' post τ_pre τ_mid τ_post vs_pre vs' vs_post hτ_pre hvs_pre).2
            have hpre' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.tuple pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
              env γt 0 pre τ_pre vs_pre hτ_pre hvs_pre (fun i hi => by simp [BorShrFracMap.plugCtx_atIdx_lt _ _ _ _ hi]) hl_list.1) $$ Hfr_pre
            have hpost' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.tuple pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
              env γt (pre.length + 1) post τ_post vs_post hτ_post hvs_post (fun i _ => by simp [BorShrFracMap.plugCtx_atIdx_gt _ _ _ _ (by omega : pre.length < pre.length + 1 + i)]) hl_list.2) $$ Hfr_post
            have hmid_f : (F.plugCtx (.tuple pre .hole post) Fh').atIdx (0 + pre.length) = Fh' := by simp [BorShrFracMap.plugCtx, symValCtxPath]
            rw [hmid_f]; iframe Hfr' hpre' hpost'
        | some p =>
          have hlen_p : (vs_pre ++ v_mid :: vs_post).length = sizedFields.length ∧ (vs_pre ++ v_mid :: vs_post).length = fields.length :=
            ⟨hvs_len.trans (hf_len.trans hlen1), hvs_len.trans (hf_len.trans hlen2)⟩
          have hal : tupleFieldsAligned T p sizedFields = true := by
            by_cases ha : tupleFieldsAligned T p sizedFields = true; exact ha
            have hfal : tupleFieldsAligned T p sizedFields = false := Bool.eq_false_iff.mpr ha
            exfalso; ihave %hf : False := by
              irevert Hown; rw [OwnValAtPlaceOrNoAddr, evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
              simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC, htup, Bool.false_eq_true, ↓reduceIte, hlen_p.1, hlen_p.1.symm.trans hlen_p.2, List.length_map, beq_self_eq_true, Bool.and_self, hfal]
              iintro ⟨%mvs, _, Hpts, _⟩; icases live_place_pts_tuple_aligned pc.env p (.own 1) (.Tuple mvs) sizedFields head $$ Hpts with %hh
              ipureintro; have h2 := tupleFieldsAligned_of_nonPacked T p sizedFields head (htup ▸ hnp) hh; rw [h2] at ha; exact ha rfl
            exact hf
          have hlt_sf : pre.length < sizedFields.length := hlen1 ▸ hlt
          let off := sizedFields[pre.length].1; let fty := sizedFields[pre.length].2
          have hsfi : sizedFields[pre.length]? = some (off, fty) := List.getElem?_eq_getElem hlt_sf
          have hvi : (vs_pre ++ v_mid :: vs_post)[pre.length]? = some v_mid := by simp [hvs_pre]
          icases (evalTyAppPreds_field_focus_own env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC htup γt p (vs_pre ++ v_mid :: vs_post) hlen_p hal hti hsfi hvi) $$ Hown with ⟨Hown_mid, Hwand_outer⟩
          iexists ti, some (placeOffset p off), τ_mid, v_mid, (fun u => .tuple (vs_pre ++ u :: vs_post))
          isplitr; · ipureintro; exact ⟨hcomp_i, htr_ti, (fun _ => rfl), .struct hstruct' hτ_pre hτ_post hvs_pre hvs_post (.hole τ_mid v_mid)⟩
          isplitl [Hown_mid]; · iexact Hown_mid; isplitl [Hfr_mid]; · simpa [BorShrFracMap.atCtx_tuple] using Hfr_mid
          iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
          have ⟨hl_list, _⟩ := ⟨ovs_list_hctx_of_ctx hpr, ovs_inner_hctx_of_list hpr⟩
          isplitl [Hwand_outer Hel']
          · ihave Ho := Hwand_outer $$ %vs' Hel'; irevert Ho
            rw [show (vs_pre ++ v_mid :: vs_post).set pre.length vs' = vs_pre ++ vs' :: vs_post from by simp [hvs_pre]]; iintro Ho; iexact Ho
          · iapply (OwnValLoanFrac_struct_iff env L' Γ' ΓB' S' γt _ (pre ++ vh' :: post) id_s rs ts cs trs (vs_pre ++ vs' :: vs_post) hstruct').2
            isplitr; · ipureintro; exact ⟨by simpa [hft_eq] using hf_len, by simpa [hvs_pre] using hvs_len⟩
            iapply (ovsOwnValLoanFracList_focus_at env L' Γ' ΓB' S' γt (F.plugCtx (.tuple pre .hole post) Fh') 0 pre vh' post τ_pre τ_mid τ_post vs_pre vs' vs_post hτ_pre hvs_pre).2
            have hpre' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.tuple pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
              env γt 0 pre τ_pre vs_pre hτ_pre hvs_pre (fun i hi => by simp [BorShrFracMap.plugCtx_atIdx_lt _ _ _ _ hi]) hl_list.1) $$ Hfr_pre
            have hpost' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.tuple pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
              env γt (pre.length + 1) post τ_post vs_post hτ_post hvs_post (fun i _ => by simp [BorShrFracMap.plugCtx_atIdx_gt _ _ _ _ (by omega : pre.length < pre.length + 1 + i)]) hl_list.2) $$ Hfr_post
            have hmid_f : (F.plugCtx (.tuple pre .hole post) Fh').atIdx (0 + pre.length) = Fh' := by simp [BorShrFracMap.plugCtx, symValCtxPath]
            rw [hmid_f]; iframe Hfr' hpre' hpost'
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    all_goals (unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf)
  | @enumAdt id_s rs ts cs trs id tyApps cArgs trArgs rty rTys rTrs declId tArgs
      cArgs' trArgs' adt variants mConsts' rTraits' vmap dt disc_m size align
      hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hnp _ hex_v hlay_v hcompat_v =>
    intro htr; rcases hstep with rfl | ⟨_, _, rfl⟩ | ⟨tid, vid, disc, pre, post, rfl⟩ | ⟨_, _, _, rfl⟩
    · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
    · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    · iintro ⟨Hown, Hfrac⟩
      have htp := (TyApp.traitRefsWf_poly).mp htr
      have htr_sub := TyApp.mkAdtSubApps_traitRefsWf pc.bundle adt tArgs htp.1 htp.2
      have henv_wf := LLBC.Poly.MonoEnvWf.of_empty_parents rfl
        (TyApp.resolveList?_wf pc env.hκ.toInstCtx htp.1 hrl) (TyApp.resolveTraitArgs?_wf pc env.hκ.toInstCtx htp.2 htrs) (fun _ h => by cases h)
      have htr_rt := TyApp.resolveConstsAndTraitsLocal_traitsWf _ henv_wf cArgs' trArgs' mConsts' rTraits' hct
      have htr_subTrs := TyApp.buildTraitArgs_traitRefsWf htp.1 htp.2 htr_rt
      cases v_llbc with
      | variant d' vs =>
        by_cases htid : tid = id_s
        · subst htid; by_cases hd : disc = d'
          · subst hd; cases hef : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
            | none => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [hef] at Hfrac
            | some vTys =>
              obtain ⟨vName, vFields, var, vSized, vHead, hvf, hvm, hvty, hlen1, hlen2⟩ := hex_v vid disc vTys hef
              icases (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc (pre ++ v_hole :: post) rs ts cs trs vs hef).1 $$ Hfrac with ⟨%⟨hf_len, hvs_len⟩, Hlist⟩
              have hlt : pre.length < vTys.length := by rw [← hf_len]; simp
              obtain ⟨τ_mid, hτ_mid⟩ : ∃ m, vTys[pre.length]? = some m := ⟨vTys[pre.length], List.getElem?_eq_getElem hlt⟩
              obtain ⟨τ_pre, τ_post, hvt_eq, hτ_pre⟩ := ovs_split_list_eq hτ_mid
              have hef' := hef; rw [hvt_eq] at hef'
              have hτ_post : τ_post.length = post.length := by rw [hvt_eq] at hf_len; simp only [List.length_append, List.length_cons] at hf_len; omega
              have hlt_v : pre.length < vs.length := by rw [hvs_len]; simp
              obtain ⟨v_mid, hv_mid⟩ : ∃ m, vs[pre.length]? = some m := ⟨vs[pre.length], List.getElem?_eq_getElem hlt_v⟩
              obtain ⟨vs_pre, vs_post, rfl, hvs_pre⟩ := ovs_split_list_eq hv_mid
              have hvs_post : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hvs_len; omega
              let vFieldApps := vFields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
              have hlt_f : pre.length < vFields.length := hlen2 ▸ hlt
              have hlt_fa : pre.length < vFieldApps.length := by simp [vFieldApps, hlt_f]
              let ti := vFieldApps[pre.length]; have hti : vFieldApps[pre.length]? = some ti := List.getElem?_eq_getElem hlt_fa
              have htr_ti : TyApp.TraitRefsWf T pc.env.prog ti := by
                have hm := List.mem_of_getElem? hti; simp only [vFieldApps, List.mem_map] at hm
                rcases hm with ⟨fid, _, rfl⟩; exact (TyApp.traitRefsWf_poly).mpr ⟨htr_sub, htr_subTrs⟩
              have hcomp_i := hcompat_v vid disc vTys vName vFields var vSized vHead hef hvf hvm hvty pre.length τ_mid ti hτ_mid hti
              irevert Hlist; rw [hvt_eq]; iintro Hlist
              icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre v_hole post τ_pre τ_mid τ_post vs_pre v_mid vs_post hτ_pre hvs_pre).1 $$ Hlist with
                ⟨Hfr_mid, Hfr_pre, Hfr_post⟩
              irevert Hfr_mid; rw [Nat.zero_add]; iintro Hfr_mid
              cases p? with
              | none =>
                have hfa_sp : vFieldApps = vFieldApps.take pre.length ++ ti :: vFieldApps.drop (pre.length + 1) := by
                  have := List.take_append_drop pre.length vFieldApps; rw [List.drop_eq_getElem_cons hlt_fa] at this; exact this.symm
                have hfpre_len : (vFieldApps.take pre.length).length = vs_pre.length := by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt_fa), hvs_pre]
                irevert Hown; rw [OwnValAtPlaceOrNoAddr, sp_evalTyAppPreds_poly_ownNoAddr_enum env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hvf hvm]
                iintro ⟨%hlen_f, HnoList⟩
                change evalOwnNoAddrList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx) vFieldApps γt (vs_pre ++ v_mid :: vs_post) 64 at HnoList
                irevert HnoList; conv => lhs; rw [hfa_sp]
                iintro HnoList; icases (sp_evalOwnNoAddrList_focus env.hκ.toInstCtx γt hfpre_len) $$ HnoList with ⟨Hown_mid, Hwand_outer⟩
                iexists ti, none, τ_mid, v_mid, (fun u => .variant disc (vs_pre ++ u :: vs_post))
                isplitr; · ipureintro; exact ⟨hcomp_i, htr_ti, (fun h => by simp [SymValCtx.hasBoxHop] at h), .variant hef' hτ_pre hτ_post hvs_pre hvs_post (.hole τ_mid v_mid)⟩
                isplitl [Hown_mid]; · iexact Hown_mid; isplitl [Hfr_mid]; · simpa [BorShrFracMap.atCtx_variant] using Hfr_mid
                iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
                have ⟨hl_list, _⟩ := ⟨ovs_list_hctx_of_ctx hpr, ovs_inner_hctx_of_list hpr⟩
                isplitl [Hwand_outer Hel']
                · rw [OwnValAtPlaceOrNoAddr, sp_evalTyAppPreds_poly_ownNoAddr_enum env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hvf hvm]
                  isplitr; · ipureintro; simpa [hvs_pre] using hlen_f
                  change evalOwnNoAddrList env.hκ.toInstCtx (evalTyAppPreds env.hκ.toInstCtx) vFieldApps γt (vs_pre ++ vs' :: vs_post) 64
                  rw [hfa_sp]; iapply Hwand_outer; iexact Hel'
                · iapply (OwnValLoanFrac_variant_iff env L' Γ' ΓB' S' γt _ tid vid disc (pre ++ vh' :: post) rs ts cs trs (vs_pre ++ vs' :: vs_post) hef').2
                  isplitr; · ipureintro; exact ⟨by simpa [hvt_eq] using hf_len, by simpa [hvs_pre] using hvs_len⟩
                  iapply (ovsOwnValLoanFracList_focus_at env L' Γ' ΓB' S' γt (F.plugCtx (.variant tid vid disc pre .hole post) Fh') 0 pre vh' post τ_pre τ_mid τ_post vs_pre vs' vs_post hτ_pre hvs_pre).2
                  have hpre' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.variant tid vid disc pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
                    env γt 0 pre τ_pre vs_pre hτ_pre hvs_pre (fun i hi => by simp [BorShrFracMap.plugCtx_atIdx_lt _ _ _ _ hi]) hl_list.1) $$ Hfr_pre
                  have hpost' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.variant tid vid disc pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
                    env γt (pre.length + 1) post τ_post vs_post hτ_post hvs_post (fun i _ => by simp [BorShrFracMap.plugCtx_atIdx_gt _ _ _ _ (by omega : pre.length < pre.length + 1 + i)]) hl_list.2) $$ Hfr_post
                  have hmid_f : (F.plugCtx (.variant tid vid disc pre .hole post) Fh').atIdx (0 + pre.length) = Fh' := by simp [BorShrFracMap.plugCtx, symValCtxPath]
                  rw [hmid_f]; iframe Hfr' hpre' hpost'
              | some p =>
                have hlen_p : (vs_pre ++ v_mid :: vs_post).length = vSized.length ∧ (vs_pre ++ v_mid :: vs_post).length = vFields.length :=
                  ⟨hvs_len.trans (hf_len.trans hlen1), hvs_len.trans (hf_len.trans hlen2)⟩
                have ⟨hdisj, hal⟩ : intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) = true ∧ tupleFieldsAligned T p vSized = true := by
                  by_cases hsp : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = true
                  · exact Bool.and_eq_true _ _ |>.mp hsp
                  · have hfal : (intervalsDisjoint (tupleFieldIntervals T vSized) (taggerIntervals var.tagger) && tupleFieldsAligned T p vSized) = false := Bool.eq_false_iff.mpr hsp
                    exfalso; ihave %hf : False := by
                      irevert Hown; rw [OwnValAtPlaceOrNoAddr, evalTyAppPreds_ownPlace, evalOwnPlace_poly]; unfold evalOwnPlacePoly
                      simp only [TyApp.polyWith_true, hres, hrl, htrs, hgp, hadt, hct, hkind, hnone, hnotBox, hnotUC, henum, hvf, hvm, hvty, Bool.false_eq_true, ↓reduceIte, hlen_p.1, hlen_p.1.symm.trans hlen_p.2, List.length_map, beq_self_eq_true, Bool.and_self, hfal]
                      iintro ⟨%mvs, _, Hpts, _⟩; icases live_place_pts_enum_aligned pc.env p (.own 1) (.Variant disc (.Tuple mvs)) vmap dt disc_m size align $$ Hpts with %hh
                      ipureintro; exact hsp (enumVariant_splittable_of_nonPacked T p vmap dt disc_m size align disc var vSized vHead (henum ▸ hnp) hh hvm hvty)
                    exact hf
                have hlt_sf : pre.length < vSized.length := hlen1 ▸ hlt
                let off := vSized[pre.length].1; let fty := vSized[pre.length].2
                have hsfi : vSized[pre.length]? = some (off, fty) := List.getElem?_eq_getElem hlt_sf
                have hvi : (vs_pre ++ v_mid :: vs_post)[pre.length]? = some v_mid := by simp [hvs_pre]
                icases (evalTyAppPreds_enumField_focus_own env.hκ.toInstCtx hres hrl htrs hgp hadt hkind hct hnone hnotBox hnotUC henum hvf hvm hvty γt p (vs_pre ++ v_mid :: vs_post) hlen_p hdisj hal hti hsfi hvi) $$ Hown with ⟨Hown_mid, Hwand_outer⟩
                iexists ti, some (placeOffset p off), τ_mid, v_mid, (fun u => .variant disc (vs_pre ++ u :: vs_post))
                isplitr; · ipureintro; exact ⟨hcomp_i, htr_ti, (fun _ => rfl), .variant hef' hτ_pre hτ_post hvs_pre hvs_post (.hole τ_mid v_mid)⟩
                isplitl [Hown_mid]; · iexact Hown_mid; isplitl [Hfr_mid]; · simpa [BorShrFracMap.atCtx_variant] using Hfr_mid
                iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
                have ⟨hl_list, _⟩ := ⟨ovs_list_hctx_of_ctx hpr, ovs_inner_hctx_of_list hpr⟩
                isplitl [Hwand_outer Hel']
                · ihave Ho := Hwand_outer $$ %vs' Hel'; irevert Ho
                  rw [show (vs_pre ++ v_mid :: vs_post).set pre.length vs' = vs_pre ++ vs' :: vs_post from by simp [hvs_pre]]; iintro Ho; iexact Ho
                · iapply (OwnValLoanFrac_variant_iff env L' Γ' ΓB' S' γt _ tid vid disc (pre ++ vh' :: post) rs ts cs trs (vs_pre ++ vs' :: vs_post) hef').2
                  isplitr; · ipureintro; exact ⟨by simpa [hvt_eq] using hf_len, by simpa [hvs_pre] using hvs_len⟩
                  iapply (ovsOwnValLoanFracList_focus_at env L' Γ' ΓB' S' γt (F.plugCtx (.variant tid vid disc pre .hole post) Fh') 0 pre vh' post τ_pre τ_mid τ_post vs_pre vs' vs_post hτ_pre hvs_pre).2
                  have hpre' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.variant tid vid disc pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
                    env γt 0 pre τ_pre vs_pre hτ_pre hvs_pre (fun i hi => by simp [BorShrFracMap.plugCtx_atIdx_lt _ _ _ _ hi]) hl_list.1) $$ Hfr_pre
                  have hpost' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.variant tid vid disc pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
                    env γt (pre.length + 1) post τ_post vs_post hτ_post hvs_post (fun i _ => by simp [BorShrFracMap.plugCtx_atIdx_gt _ _ _ _ (by omega : pre.length < pre.length + 1 + i)]) hl_list.2) $$ Hfr_post
                  have hmid_f : (F.plugCtx (.variant tid vid disc pre .hole post) Fh').atIdx (0 + pre.length) = Fh' := by simp [BorShrFracMap.plugCtx, symValCtxPath]
                  rw [hmid_f]; iframe Hfr' hpre' hpost'
          · unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [hd] at Hfrac
        · unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne htid] at Hfrac
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | @array elemTy len id tyApps cArgs trArgs rty rty_el rTys rTrs elem count mElem mCount
      arrSz elemSz elemAl hres hrl htrs hgp harr hlay_a hlay_e _ _ _ _ hlen_eq hcomp_el =>
    intro htr; rcases hstep with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨et, pre, post, rfl⟩
    · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro ⟨_, %hf⟩; exact False.elim hf
    · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
    · iintro ⟨Hown, Hfrac⟩
      have htr_el : TyApp.TraitRefsWf T pc.env.prog (.poly elem tyApps cArgs trArgs) := (TyApp.traitRefsWf_poly).mpr ((TyApp.traitRefsWf_poly).mp htr)
      cases v_llbc with
      | array vs =>
        icases (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F et elemTy (pre ++ v_hole :: post) len vs).1 $$ Hfrac with ⟨%⟨hl1, hl2⟩, Hl⟩
        have hlen_p : vs.length = mCount.toNat := by rw [hl2, hl1, hlen_eq]
        have hlt_v : pre.length < vs.length := by rw [hl2]; simp
        obtain ⟨vs_pre, v_mid, vs_post, rfl, hvsp⟩ := by
          obtain ⟨vm, hvm⟩ := List.getElem?_eq_some_iff.mpr ⟨hlt_v, rfl⟩
          obtain ⟨vp, vq, h1, h2⟩ := ovs_split_list_eq hvm; exact ⟨vp, vs[pre.length], vq, h1, h2⟩
        have hvsp_post : vs_post.length = post.length := by simp only [List.length_append, List.length_cons] at hl2; omega
        have hrep : (pre ++ v_hole :: post).length = pre.length + 1 + post.length := by simp; omega
        have hlen_eq' : len = pre.length + 1 + post.length := hl1.symm.trans hrep
        irevert Hl; rw [hrep, ovs_replicate_split elemTy pre.length post.length]; iintro Hl
        icases (ovsOwnValLoanFracList_focus_at env L Γ Γ_symB S γt F 0 pre v_hole post
          (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy) vs_pre v_mid vs_post (by simp) hvsp).1 $$ Hl with ⟨Hm, Hp, Hq⟩
        irevert Hm; rw [Nat.zero_add]; iintro Hm
        cases p? with
        | none =>
          irevert Hown; rw [OwnValAtPlaceOrNoAddr, sp_evalTyAppPreds_poly_ownNoAddr_array env.hκ.toInstCtx hres hrl htrs hgp harr γt (vs_pre ++ v_mid :: vs_post)]
          iintro ⟨%hlen_mC, HnoList⟩
          have hvs_len' : (vs_pre ++ v_mid :: vs_post).length = pre.length + 1 + post.length := by simp [hvsp, hvsp_post]; omega
          irevert HnoList; rw [hvs_len', ovs_replicate_split (TyApp.poly elem tyApps cArgs trArgs) pre.length post.length]; iintro HnoList
          icases (sp_evalOwnNoAddrList_focus env.hκ.toInstCtx γt (by simp [hvsp])) $$ HnoList with ⟨Hown_mid, Hwand_outer⟩
          iexists (.poly elem tyApps cArgs trArgs), none, elemTy, v_mid, (fun u => .array (vs_pre ++ u :: vs_post))
          isplitr; · ipureintro; refine ⟨hcomp_el, htr_el, (fun h => by simp [SymValCtx.hasBoxHop] at h), ?_⟩; rw [hlen_eq']; exact .array hvsp hvsp_post (.hole elemTy v_mid)
          isplitl [Hown_mid]; · iexact Hown_mid; isplitl [Hm]; · simpa [BorShrFracMap.atCtx_array] using Hm
          iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
          have ⟨hl_list, _⟩ := ⟨ovs_list_hctx_of_ctx hpr, ovs_inner_hctx_of_list hpr⟩
          isplitl [Hwand_outer Hel']
          · rw [OwnValAtPlaceOrNoAddr, sp_evalTyAppPreds_poly_ownNoAddr_array env.hκ.toInstCtx hres hrl htrs hgp harr γt (vs_pre ++ vs' :: vs_post)]
            isplitr; · ipureintro; simpa [hvsp] using hlen_mC
            have hlen_u : (vs_pre ++ vs' :: vs_post).length = pre.length + 1 + post.length := by simp [hvsp, hvsp_post]; omega
            rw [hlen_u, ovs_replicate_split (TyApp.poly elem tyApps cArgs trArgs) pre.length post.length]; iapply Hwand_outer; iexact Hel'
          · iapply (OwnValLoanFrac_array_iff env L' Γ' ΓB' S' γt _ et elemTy (pre ++ vh' :: post) len (vs_pre ++ vs' :: vs_post)).2
            isplitr; · ipureintro; exact ⟨by simp [hvsp, hvsp_post]; omega, by simp [hvsp, hvsp_post]⟩
            rw [show (pre ++ vh' :: post).length = pre.length + 1 + post.length by simp; omega, ovs_replicate_split elemTy pre.length post.length]
            iapply (ovsOwnValLoanFracList_focus_at env L' Γ' ΓB' S' γt (F.plugCtx (.array et pre .hole post) Fh') 0 pre vh' post
              (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy) vs_pre vs' vs_post (by simp) hvsp).2
            have hpre' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.array et pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
              env γt 0 pre (List.replicate pre.length elemTy) vs_pre (by simp) (by simp) (fun i hi => by simp [BorShrFracMap.plugCtx_atIdx_lt _ _ _ _ hi]) hl_list.1) $$ Hp
            have hpost' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.array et pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
              env γt (pre.length + 1) post (List.replicate post.length elemTy) vs_post (by simp) (by simp [hvsp_post]) (fun i _ => by simp [BorShrFracMap.plugCtx_atIdx_gt _ _ _ _ (by omega : pre.length < pre.length + 1 + i)]) hl_list.2) $$ Hq
            have hmid_f : (F.plugCtx (.array et pre .hole post) Fh').atIdx (0 + pre.length) = Fh' := by simp [BorShrFracMap.plugCtx, symValCtxPath]
            rw [hmid_f]; iframe Hfr' hpre' hpost'
        | some p =>
          have hvi : (vs_pre ++ v_mid :: vs_post)[pre.length]? = some v_mid := by simp [hvsp]
          icases (evalTyAppPreds_index_focus_own env.hκ.toInstCtx hres hrl htrs hgp harr hlay_e γt p (vs_pre ++ v_mid :: vs_post) hlen_p hvi) $$ Hown with ⟨Hown_mid, Hwand_outer⟩
          iexists (.poly elem tyApps cArgs trArgs), some (placeOffset p ⟨pre.length * elemSz.raw⟩), elemTy, v_mid, (fun u => .array (vs_pre ++ u :: vs_post))
          isplitr; · ipureintro; refine ⟨hcomp_el, htr_el, (fun _ => rfl), ?_⟩; rw [hlen_eq']; exact .array hvsp hvsp_post (.hole elemTy v_mid)
          isplitl [Hown_mid]; · iexact Hown_mid; isplitl [Hm]; · simpa [BorShrFracMap.atCtx_array] using Hm
          iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hel' Hfr'
          have ⟨hl_list, _⟩ := ⟨ovs_list_hctx_of_ctx hpr, ovs_inner_hctx_of_list hpr⟩
          isplitl [Hwand_outer Hel']
          · ihave Ho := Hwand_outer $$ %vs' Hel'; irevert Ho
            rw [show (vs_pre ++ v_mid :: vs_post).set pre.length vs' = vs_pre ++ vs' :: vs_post from by simp [hvsp]]; iintro Ho; iexact Ho
          · iapply (OwnValLoanFrac_array_iff env L' Γ' ΓB' S' γt _ et elemTy (pre ++ vh' :: post) len (vs_pre ++ vs' :: vs_post)).2
            isplitr; · ipureintro; exact ⟨by simp [hvsp, hvsp_post]; omega, by simp [hvsp, hvsp_post]⟩
            rw [show (pre ++ vh' :: post).length = pre.length + 1 + post.length by simp; omega, ovs_replicate_split elemTy pre.length post.length]
            iapply (ovsOwnValLoanFracList_focus_at env L' Γ' ΓB' S' γt (F.plugCtx (.array et pre .hole post) Fh') 0 pre vh' post
              (List.replicate pre.length elemTy) elemTy (List.replicate post.length elemTy) vs_pre vs' vs_post (by simp) hvsp).2
            have hpre' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.array et pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
              env γt 0 pre (List.replicate pre.length elemTy) vs_pre (by simp) (by simp) (fun i hi => by simp [BorShrFracMap.plugCtx_atIdx_lt _ _ _ _ hi]) hl_list.1) $$ Hp
            have hpost' := (ovsOwnValLoanFracList_preserves (F := F) (F' := F.plugCtx (.array et pre .hole post) Fh') (L := L) (L' := L') (Γ := Γ) (Γ' := Γ') (Γ_symB := Γ_symB) (Γ_symB' := ΓB') (S := S) (S' := S')
              env γt (pre.length + 1) post (List.replicate post.length elemTy) vs_post (by simp) (by simp [hvsp_post]) (fun i _ => by simp [BorShrFracMap.plugCtx_atIdx_gt _ _ _ _ (by omega : pre.length < pre.length + 1 + i)]) hl_list.2) $$ Hq
            have hmid_f : (F.plugCtx (.array et pre .hole post) Fh').atIdx (0 + pre.length) = Fh' := by simp [BorShrFracMap.plugCtx, symValCtxPath]
            rw [hmid_f]; iframe Hfr' hpre' hpost'
      | _ => unfold OwnValLoanFrac at *; rw [ownValLoanFracCore.eq_def]; iintro %hf; exact False.elim hf
  | refMut | slice | refShr | rawPtr | fnPtr | never | unsafeCell | hiResolved =>
    intro _; iintro ⟨_, Hfrac⟩; iexfalso
    rcases hstep with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      first
      | (unfold OwnValLoanFrac at Hfrac; rw [ownValLoanFracCore.eq_def] at Hfrac; iexact Hfrac)
      | (rename_i hleaf _; cases ‹SymTy› <;> first
          | (unfold OwnValLoanFrac at Hfrac; rw [ownValLoanFracCore.eq_def] at Hfrac; iexact Hfrac)
          | cases hleaf)

private theorem sp_noneSlice_focus_tr
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (C : SymValCtx) (τ : SymTy) (t_root : TyApp) (p? : Option MrPlace)
      (F : BorShrFracMap) (v_hole : SymVal) (v_llbc : LLBCVal),
      spSplitFirstSlice? C = none → C.insideBorrowMut = false → C.insideLoanShr = false →
      SymTyAppCompat env τ t_root → TyApp.TraitRefsWf T pc.env.prog t_root →
      OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t_root p? v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F (C.plug v_hole) τ v_llbc ⊢@{IProp GF}
      ∃ (t' : TyApp) (p_out? : Option MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧ TyApp.TraitRefsWf T pc.env.prog t' ∧
          (p?.isSome = true ∨ C.hasBoxHop = true → p_out?.isSome = true) ∧
          CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl⌝ ∗
        OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p_out? v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p_out? v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t_root p? (repl v_sub') ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ (repl v_sub'))
  | .hole, τ, t_root, p?, F, v_hole, v_llbc, _, _, _, hcomp, htr => by
    iintro ⟨Hown, Hfr⟩
    iexists t_root, p?, τ, v_llbc, id
    isplitr; · ipureintro; exact ⟨hcomp, htr, (fun h => h.elim (fun x => x) (by simp [SymValCtx.hasBoxHop])), .hole τ v_llbc⟩
    isplitl [Hown]; · iexact Hown; isplitl [Hfr]; · simpa [BorShrFracMap.atCtx_hole] using Hfr
    iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' _ Hpl' Hfr'
    simp [BorShrFracMap.plugCtx_hole, SymValCtx.plug]; iframe Hpl' Hfr'
  | .borrowMut _ _, _, _, _, _, _, _, _, hnb, _ => by simp [SymValCtx.insideBorrowMut] at hnb
  | .loanShr _ _, _, _, _, _, _, _, _, _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .slice _ _ _ _, _, _, _, _, _, _, hsp => by simp [spSplitFirstSlice?] at hsp
  | .box C_i, τ, t_root, p?, F, v_hole, v_llbc, hsp, hnb, hns, hcomp, htr => by
    have hstep : _ := Or.inl rfl
    have hcomp_eq : SymValCtx.box C_i = (SymValCtx.box .hole).comp C_i := rfl
    have hplug_eq : (SymValCtx.box C_i).plug v_hole = (SymValCtx.box .hole).plug (C_i.plug v_hole) := rfl
    iintro ⟨Hown, Hfr⟩; irevert Hfr; rw [hplug_eq]; iintro Hfr
    icases (sp_noneSlice_step_focus_tr env L Γ Γ_symB S γt hstep hcomp htr) $$ [Hown Hfr] with
      ⟨%t_m, %p_m?, %τ_m, %v_m, %repl₁, %⟨hc_m, htr_m, hp_m, hsh₁⟩, Hpl_m, Hfr_m, Hw₁⟩
    · iframe Hown Hfr
    icases (sp_noneSlice_focus_tr env L Γ Γ_symB S γt C_i τ_m t_m p_m? (F.atCtx (.box .hole)) v_hole v_m
        (by simpa [spSplitFirstSlice?] using hsp) (by simpa [SymValCtx.insideBorrowMut] using hnb)
        (by simpa [SymValCtx.insideLoanShr] using hns) hc_m htr_m) $$ [Hpl_m Hfr_m] with
      ⟨%t', %p_out?, %τ_sub, %v_sub, %repl₂, %⟨hc', htr', hp_out, hsh₂⟩, Hpl', Hfr', Hw₂⟩
    · iframe Hpl_m Hfr_m
    iexists t', p_out?, τ_sub, v_sub, (fun u => repl₁ (repl₂ u))
    isplitr; · ipureintro; exact ⟨hc', htr', (fun _ => hp_out (Or.inl (hp_m (Or.inr rfl)))), by rw [hcomp_eq]; exact sp_cbReplShape_comp hsh₁ hsh₂⟩
    isplitl [Hpl']; · iexact Hpl'; isplitl [Hfr']; · simpa [← BorShrFracMap.atCtx_comp, ← hcomp_eq] using Hfr'
    iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hu_pl Hu_fr
    rw [hcomp_eq] at hpr; obtain ⟨hpr₁, hpr₂⟩ := OvsCtxPreserves_comp_split hpr
    icases Hw₂ $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr₂ Hu_pl Hu_fr with ⟨Hm_pl, Hm_fr⟩
    icases Hw₁ $$ %L' %Γ' %ΓB' %S' %((F.atCtx (.box .hole)).plugCtx C_i Fh') %(C_i.plug vh') %(repl₂ vs') %hpr₁ Hm_pl Hm_fr with ⟨Ho_pl, Ho_fr⟩
    rw [BorShrFracMap.plugCtx_comp, ← hcomp_eq, SymValCtx.plug_comp] at Ho_fr; iframe Ho_pl Ho_fr
  | .tuple pre C_i post, τ, t_root, p?, F, v_hole, v_llbc, hsp, hnb, hns, hcomp, htr
  | .variant _ _ _ pre C_i post, τ, t_root, p?, F, v_hole, v_llbc, hsp, hnb, hns, hcomp, htr
  | .array _ pre C_i post, τ, t_root, p?, F, v_hole, v_llbc, hsp, hnb, hns, hcomp, htr => by
    have hstep : _ := by first | exact Or.inr (Or.inl ⟨pre, post, rfl⟩) | exact Or.inr (Or.inr (Or.inl ⟨_, _, _, pre, post, rfl⟩)) | exact Or.inr (Or.inr (Or.inr ⟨_, pre, post, rfl⟩))
    have hcomp_eq : _ := by
      first | exact (rfl : SymValCtx.tuple pre C_i post = (SymValCtx.tuple pre .hole post).comp C_i)
            | exact (rfl : SymValCtx.variant _ _ _ pre C_i post = (SymValCtx.variant _ _ _ pre .hole post).comp C_i)
            | exact (rfl : SymValCtx.array _ pre C_i post = (SymValCtx.array _ pre .hole post).comp C_i)
    iintro ⟨Hown, Hfr⟩; irevert Hfr; rw [hcomp_eq, SymValCtx.plug_comp]; iintro Hfr
    icases (sp_noneSlice_step_focus_tr env L Γ Γ_symB S γt hstep hcomp htr) $$ [Hown Hfr] with
      ⟨%t_m, %p_m?, %τ_m, %v_m, %repl₁, %⟨hc_m, htr_m, hp_m, hsh₁⟩, Hpl_m, Hfr_m, Hw₁⟩
    · iframe Hown Hfr
    icases (sp_noneSlice_focus_tr env L Γ Γ_symB S γt C_i τ_m t_m p_m? _ v_hole v_m
        (by simp [spSplitFirstSlice?, Option.map_eq_none_iff] at hsp; exact hsp)
        (by simpa [SymValCtx.insideBorrowMut] using hnb) (by simpa [SymValCtx.insideLoanShr] using hns) hc_m htr_m) $$ [Hpl_m Hfr_m] with
      ⟨%t', %p_out?, %τ_sub, %v_sub, %repl₂, %⟨hc', htr', hp_out, hsh₂⟩, Hpl', Hfr', Hw₂⟩
    · iframe Hpl_m Hfr_m
    iexists t', p_out?, τ_sub, v_sub, (fun u => repl₁ (repl₂ u))
    isplitr
    · ipureintro; refine ⟨hc', htr', fun h => hp_out ?_, by rw [hcomp_eq]; exact sp_cbReplShape_comp hsh₁ hsh₂⟩
      rcases h with h1 | h2; exact Or.inl (hp_m (Or.inl h1)); exact Or.inr (by simpa [SymValCtx.hasBoxHop] using h2)
    isplitl [Hpl']; · iexact Hpl'; isplitl [Hfr']; · simpa [← BorShrFracMap.atCtx_comp, ← hcomp_eq] using Hfr'
    iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hu_pl Hu_fr
    rw [hcomp_eq] at hpr; obtain ⟨hpr₁, hpr₂⟩ := OvsCtxPreserves_comp_split hpr
    icases Hw₂ $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr₂ Hu_pl Hu_fr with ⟨Hm_pl, Hm_fr⟩
    icases Hw₁ $$ %L' %Γ' %ΓB' %S' %((F.atCtx _).plugCtx C_i Fh') %(C_i.plug vh') %(repl₂ vs') %hpr₁ Hm_pl Hm_fr with ⟨Ho_pl, Ho_fr⟩
    rw [BorShrFracMap.plugCtx_comp, ← hcomp_eq, SymValCtx.plug_comp] at Ho_fr; iframe Ho_pl Ho_fr

theorem sp_focus_hole_unrestricted
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ (n : Nat) (C : SymValCtx) (τ : SymTy) (t_root : TyApp) (p? : Option MrPlace)
      (F : BorShrFracMap) (v_sym v_hole : SymVal) (v_llbc : LLBCVal),
      sizeOf C ≤ n →
      C.insideBorrowMut = false → C.insideLoanShr = false →
      SymTyAppCompat env τ t_root → TyApp.TraitRefsWf T pc.env.prog t_root → v_sym = C.plug v_hole →
      OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t_root p? v_llbc ∗
        OwnValLoanFrac env L Γ Γ_symB S γt F v_sym τ v_llbc ⊢@{IProp GF}
      ∃ (t' : TyApp) (p_out? : Option MrPlace) (τ_sub : SymTy) (v_sub : LLBCVal) (repl : LLBCVal → LLBCVal),
        ⌜SymTyAppCompat env τ_sub t' ∧ TyApp.TraitRefsWf T pc.env.prog t' ∧
          (p?.isSome = true ∨ C.hasBoxHop = true → p_out?.isSome = true) ∧
          CbReplShape (krate := env.krate) C τ v_llbc τ_sub v_sub repl⌝ ∗
        OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p_out? v_sub ∗
        OwnValLoanFrac env L Γ Γ_symB S γt (F.atCtx C) v_hole τ_sub v_sub ∗
        (∀ (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
           (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc)
           (F_hole' : BorShrFracMap) (v_hole' : SymVal) (v_sub' : LLBCVal),
          ⌜OvsCtxPreserves C L L' Γ Γ' Γ_symB Γ_symB' S S'⌝ -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t' p_out? v_sub' -∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_hole' v_hole' τ_sub v_sub' -∗
          OwnValAtPlaceOrNoAddr env.hκ.toInstCtx γt t_root p? (repl v_sub') ∗
          OwnValLoanFrac env L' Γ' Γ_symB' S' γt (F.plugCtx C F_hole') (C.plug v_hole') τ (repl v_sub')) := by
  intro n; induction n using Nat.strongRecOn with
  | _ n ih =>
    intro C τ t_root p? F v_sym v_hole v_llbc hsz_n hnb hns hcomp htr hplug
    subst hplug
    cases hsp : spSplitFirstSlice? C with
    | none => exact sp_noneSlice_focus_tr env L Γ Γ_symB S γt C τ t_root p? F v_hole v_llbc hsp hnb hns hcomp htr
    | some ⟨C_pre, et, pre, C_post, post⟩ =>
      obtain ⟨rfl, hsp_pre, hnb_pre, hns_pre, hlt_post⟩ := spSplitFirstSlice?_some_spec hsp
      have hnb_pre' : C_pre.insideBorrowMut = false := hnb_pre.trans hnb
      have hns_pre' : C_pre.insideLoanShr = false := hns_pre.trans hns
      have hnb_post : C_post.insideBorrowMut = false := by simpa [SymValCtx.insideBorrowMut_comp, SymValCtx.insideBorrowMut] using hnb
      have hns_post : C_post.insideLoanShr = false := by simpa [SymValCtx.insideLoanShr_comp, SymValCtx.insideLoanShr] using hns
      have hplug_pre : (C_pre.comp (.slice et pre C_post post)).plug v_hole = C_pre.plug (.slice et (pre ++ C_post.plug v_hole :: post)) := by rw [SymValCtx.plug_comp]; rfl
      iintro ⟨Hown, Hfrac⟩; irevert Hfrac; rw [hplug_pre]; iintro Hfrac
      icases (sp_noneSlice_focus_tr env L Γ Γ_symB S γt C_pre τ t_root p? F (.slice et (pre ++ C_post.plug v_hole :: post)) v_llbc
          hsp_pre hnb_pre' hns_pre' hcomp htr) $$ [Hown Hfrac] with
        ⟨%t_m, %p_m?, %τ_m, %v_m, %repl₁, %⟨hc_m, htr_m, hp_m, hsh₁⟩, Hpl_m, Hfr_m, Hw_m⟩
      · iframe Hown Hfrac
      icases (sp_sliceStep_focus_acc env L Γ Γ_symB S γt hc_m htr_m) $$ [Hpl_m Hfr_m] with
        ⟨%t_el, %p_el?, %τ_el, %v_el, %repl₂, %⟨hc_el, htr_el, hp_el, hsh₂⟩, Hpl_el, Hfr_el, Hw_sl⟩
      · iframe Hpl_m Hfr_m
      icases (ih (sizeOf C_post) (by omega) C_post τ_el t_el p_el? ((F.atCtx C_pre).atIdx pre.length)
          (C_post.plug v_hole) v_hole v_el (Nat.le_refl _) hnb_post hns_post hc_el htr_el rfl) $$ [Hpl_el Hfr_el] with
        ⟨%t', %p_out?, %τ_sub, %v_sub, %repl₃, %⟨hc_sub, htr_sub, hp_out, hsh₃⟩, Hpl_sub, Hfr_sub, Hw_post⟩
      · iframe Hpl_el Hfr_el
      have hsh_sl_post : CbReplShape (krate := env.krate) (.slice et pre C_post post) τ_m v_m τ_sub v_sub (fun u => repl₂ (repl₃ u)) := by
        simpa [SymValCtx.comp] using sp_cbReplShape_comp hsh₂ hsh₃
      have hsh_all := sp_cbReplShape_comp hsh₁ hsh_sl_post
      have hat_eq : ((F.atCtx C_pre).atIdx pre.length).atCtx C_post = F.atCtx (C_pre.comp (.slice et pre C_post post)) := by
        have h1 : (F.atCtx C_pre).atIdx pre.length = (F.atCtx C_pre).atCtx (.slice et pre .hole post) := by simp [BorShrFracMap.atCtx_slice]
        rw [h1, BorShrFracMap.atCtx_comp, BorShrFracMap.atCtx_comp]; rfl
      irevert Hfr_sub; rw [hat_eq]; iintro Hfr_sub
      iexists t', p_out?, τ_sub, v_sub, (fun u => repl₁ (repl₂ (repl₃ u)))
      isplitr
      · ipureintro; refine ⟨hc_sub, htr_sub, fun h => hp_out ?_, hsh_all⟩
        rw [SymValCtx.hasBoxHop_comp, SymValCtx.hasBoxHop] at h
        rcases h with h1 | h2; exact Or.inl (hp_el (hp_m (Or.inl h1)))
        rcases Bool.or_eq_true _ _ |>.mp h2 with h2a | h2b; exact Or.inl (hp_el (hp_m (Or.inr h2a))); exact Or.inr h2b
      isplitl [Hpl_sub]; · iexact Hpl_sub; isplitl [Hfr_sub]; · iexact Hfr_sub
      iintro %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr Hpl_s' Hfr_s'
      obtain ⟨hpr_pre, hpr_rest⟩ := OvsCtxPreserves_comp_split hpr
      have hsl_comp : SymValCtx.slice et pre C_post post = (SymValCtx.slice et pre .hole post).comp C_post := rfl
      rw [hsl_comp] at hpr_rest; obtain ⟨hpr_sl, hpr_post⟩ := OvsCtxPreserves_comp_split hpr_rest
      icases Hw_post $$ %L' %Γ' %ΓB' %S' %Fh' %vh' %vs' %hpr_post Hpl_s' Hfr_s' with ⟨Hpl_el', Hfr_el'⟩
      icases Hw_sl $$ %L' %Γ' %ΓB' %S' %(((F.atCtx C_pre).atIdx pre.length).plugCtx C_post Fh') %(C_post.plug vh') %(repl₃ vs') %hpr_sl Hpl_el' Hfr_el' with ⟨Hpl_m', Hfr_m'⟩
      have hplug_eq : F.plugCtx C_pre ((F.atCtx C_pre).plugCtx (.slice et pre .hole post) (((F.atCtx C_pre).atIdx pre.length).plugCtx C_post Fh')) =
          F.plugCtx (C_pre.comp (.slice et pre C_post post)) Fh' := by
        have h1 : ((F.atCtx C_pre).atIdx pre.length) = (F.atCtx C_pre).atCtx (.slice et pre .hole post) := by simp [BorShrFracMap.atCtx_slice]
        rw [BorShrFracMap.plugCtx_comp, BorShrFracMap.plugCtx_comp]; congr 1
      icases Hw_m $$ %L' %Γ' %ΓB' %S' %((F.atCtx C_pre).plugCtx (.slice et pre .hole post) (((F.atCtx C_pre).atIdx pre.length).plugCtx C_post Fh'))
        %(.slice et (pre ++ C_post.plug vh' :: post)) %(repl₂ (repl₃ vs')) %hpr_pre Hpl_m' Hfr_m' with ⟨Hout, Hfr_out⟩
      rw [hplug_eq, ← SymValCtx.plug_comp] at Hfr_out; iframe Hout Hfr_out

private theorem sp_valSymBShrFracSumList_swap_at
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (m₁ m₂ : SymVal) :
    ∀ (pre post : List SymVal),
      valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys (pre ++ m₁ :: post) +
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys m₂ =
      valSymBShrFracSumList ownsSnap Γ_symB L ℓ_phys (pre ++ m₂ :: post) +
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys m₁
  | [], post => by simp only [List.nil_append]; rw [valSymBShrFracSumList.eq_def (fs := m₁ :: post), valSymBShrFracSumList.eq_def (fs := m₂ :: post)]; grind
  | p :: ps, post => by
    simp only [List.cons_append]
    rw [valSymBShrFracSumList.eq_def (fs := p :: (ps ++ m₁ :: post)), valSymBShrFracSumList.eq_def (fs := p :: (ps ++ m₂ :: post))]
    have ih := sp_valSymBShrFracSumList_swap_at ownsSnap Γ_symB L ℓ_phys m₁ m₂ ps post; grind

theorem sp_valSymBShrFracSum_plug_swap
    (ownsSnap : LLBC.Loan → Bool) (Γ_symB : SymBValEnv) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (m₁ m₂ : SymVal) :
    ∀ (C : SymValCtx), C.insideLoanShr = false →
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug m₁) +
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys m₂ =
      valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys (C.plug m₂) +
        valSymBShrFracSum ownsSnap Γ_symB L ℓ_phys m₁
  | .hole, _ => by simp [SymValCtx.plug]; grind
  | .loanShr _ _, hns => by simp [SymValCtx.insideLoanShr] at hns
  | .box C_i, hns | .borrowMut _ C_i, hns => by
    have ih := sp_valSymBShrFracSum_plug_swap ownsSnap Γ_symB L ℓ_phys m₁ m₂ C_i (by simpa [SymValCtx.insideLoanShr] using hns)
    simp only [SymValCtx.plug]
    first | rw [valSymBShrFracSum.eq_def (v := .box _), valSymBShrFracSum.eq_def (v := .box _)]
          | rw [valSymBShrFracSum.eq_def (v := .borrowMut _ _), valSymBShrFracSum.eq_def (v := .borrowMut _ _)]
    exact ih
  | .tuple pre C_i post, hns | .variant _ _ _ pre C_i post, hns | .array _ pre C_i post, hns | .slice _ pre C_i post, hns => by
    have ih := sp_valSymBShrFracSum_plug_swap ownsSnap Γ_symB L ℓ_phys m₁ m₂ C_i (by simpa [SymValCtx.insideLoanShr] using hns)
    have hsw := sp_valSymBShrFracSumList_swap_at ownsSnap Γ_symB L ℓ_phys (C_i.plug m₁) (C_i.plug m₂) pre post
    simp only [SymValCtx.plug]
    first | rw [valSymBShrFracSum.eq_def (v := .tuple _), valSymBShrFracSum.eq_def (v := .tuple _)]
          | rw [valSymBShrFracSum.eq_def (v := .variant _ _ _ _), valSymBShrFracSum.eq_def (v := .variant _ _ _ _)]
          | rw [valSymBShrFracSum.eq_def (v := .array _ _), valSymBShrFracSum.eq_def (v := .array _ _)]
          | rw [valSymBShrFracSum.eq_def (v := .slice _ _), valSymBShrFracSum.eq_def (v := .slice _ _)]
    grind

private theorem sp_valResFracSum_zero_of_noRes (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) :
    ∀ (v : SymVal) (F : BorShrFracMap), (∀ ℓ_r, v.containsBorrowRes ℓ_r = false) →
      valResFracSum ownsSnap L F ℓ_p v = 0 := by
  intro v; induction v using SymVal.ind with
  | borrowRes ℓ_r _ => intro _ h; have := h ℓ_r; simp [SymVal.containsBorrowRes] at this
  | box inner ih | borrowMut _ inner ih =>
    intro F h; rw [valResFracSum.eq_def]; exact ih F.atInner fun ℓ_r => by simpa [SymVal.containsBorrowRes] using h ℓ_r
  | loanShr _ snap ih =>
    intro F h; rw [valResFracSum.eq_def]; exact ih F.atInner fun ℓ_r => by simpa [SymVal.containsBorrowRes] using h ℓ_r
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro F h
    have hf : ∀ f ∈ fs, ∀ ℓ_r, f.containsBorrowRes ℓ_r = false := fun f hf ℓ_r => by
      have h0 := h ℓ_r; rw [SymVal.containsBorrowRes, List.any_eq_false] at h0
      exact Bool.eq_false_iff.mpr fun ht => h0 ⟨f, hf⟩ (List.mem_attach _ _) ht
    have hl : ∀ (k : Nat) (gs : List SymVal), (∀ g ∈ gs, ∀ F', valResFracSum ownsSnap L F' ℓ_p g = 0) →
        valResFracSumList ownsSnap L F ℓ_p k gs = 0 := by
      intro k gs hg; induction gs generalizing k with | nil => rw [valResFracSumList.eq_def] | cons g gs ihg =>
        rw [valResFracSumList.eq_def]; simp [hg g (.head _) (F.atIdx k), ihg (k + 1) fun z hz => hg z (.tail _ hz)]
    rw [valResFracSum.eq_def]; exact hl 0 fs fun f hfm F' => ih f hfm F' (hf f hfm)
  | _ => intro F _; rw [valResFracSum.eq_def]

theorem sp_valResFracSum_plug_eq_bot (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_p : LLBC.Loan) {v_old : SymVal} {ty_bot : SymTy}
    (hnr : ∀ ℓ_r, v_old.containsBorrowRes ℓ_r = false) :
    ∀ (C : SymValCtx) (F : BorShrFracMap), C.insideLoanShr = false →
      valResFracSum ownsSnap L F ℓ_p (C.plug v_old) = valResFracSum ownsSnap L F ℓ_p (C.plug (.bot ty_bot)) := by
  have hsw : ∀ (m₁ m₂ : SymVal) (C : SymValCtx) (F : BorShrFracMap), C.insideLoanShr = false →
      valResFracSum ownsSnap L F ℓ_p (C.plug m₁) + valResFracSum ownsSnap L (F.atCtx C) ℓ_p m₂ =
      valResFracSum ownsSnap L F ℓ_p (C.plug m₂) + valResFracSum ownsSnap L (F.atCtx C) ℓ_p m₁ := by
    intro m₁ m₂ C; induction C with
    | hole => intro F _; simp [SymValCtx.plug, BorShrFracMap.atCtx_hole]; grind
    | loanShr _ _ => intro _ h; simp [SymValCtx.insideLoanShr] at h
    | box C_i ih | borrowMut _ C_i ih =>
      intro F hns; have ih' := ih F.atInner (by simpa [SymValCtx.insideLoanShr] using hns)
      simp only [SymValCtx.plug]
      first | rw [valResFracSum.eq_def (v := .box _), valResFracSum.eq_def (v := .box _), BorShrFracMap.atCtx_box]
            | rw [valResFracSum.eq_def (v := .borrowMut _ _), valResFracSum.eq_def (v := .borrowMut _ _), BorShrFracMap.atCtx_borrowMut]
      exact ih'
    | tuple pre C_i post ih | variant _ _ _ pre C_i post ih | array _ pre C_i post ih | slice _ pre C_i post ih =>
      intro F hns
      have hls : ∀ (gs : List SymVal) (k : Nat),
          valResFracSumList ownsSnap L F ℓ_p k (gs ++ C_i.plug m₁ :: post) +
            valResFracSum ownsSnap L (F.atIdx (k + gs.length)) ℓ_p (C_i.plug m₂) =
          valResFracSumList ownsSnap L F ℓ_p k (gs ++ C_i.plug m₂ :: post) +
            valResFracSum ownsSnap L (F.atIdx (k + gs.length)) ℓ_p (C_i.plug m₁) := fun gs k => by
        induction gs generalizing k with
        | nil => simp only [List.nil_append, List.length_nil, Nat.add_zero]; rw [valResFracSumList.eq_def, valResFracSumList.eq_def]; grind
        | cons g gs ihg =>
          simp only [List.cons_append, List.length_cons]; rw [valResFracSumList.eq_def, valResFracSumList.eq_def]
          have hidx : k + (gs.length + 1) = (k + 1) + gs.length := by omega
          have ig := ihg (k + 1); rw [hidx]; grind
      have ih' := ih (F.atIdx pre.length) (by simpa [SymValCtx.insideLoanShr] using hns)
      have hs0 := hls pre 0; simp only [Nat.zero_add] at hs0
      simp only [SymValCtx.plug]
      first | rw [valResFracSum.eq_def (v := .tuple _), valResFracSum.eq_def (v := .tuple _), BorShrFracMap.atCtx_tuple]
            | rw [valResFracSum.eq_def (v := .variant _ _ _ _), valResFracSum.eq_def (v := .variant _ _ _ _), BorShrFracMap.atCtx_variant]
            | rw [valResFracSum.eq_def (v := .array _ _), valResFracSum.eq_def (v := .array _ _), BorShrFracMap.atCtx_array]
            | rw [valResFracSum.eq_def (v := .slice _ _), valResFracSum.eq_def (v := .slice _ _), BorShrFracMap.atCtx_slice]
      grind
  intro C F hns
  have hz1 := sp_valResFracSum_zero_of_noRes ownsSnap L ℓ_p v_old (F.atCtx C) hnr
  have hz2 : valResFracSum ownsSnap L (F.atCtx C) ℓ_p (.bot ty_bot) = 0 := by rw [valResFracSum.eq_def]
  have h1 := hsw v_old (.bot ty_bot) C F hns
  rw [hz1, hz2, Rat.add_zero, Rat.add_zero] at h1; exact h1

theorem sp_holeMutCompat_of_cbReplShape {krate : Crate} {ty_in : SymTy}
    {C : SymValCtx} {τ : SymTy} {v_llbc : LLBCVal} {τ_sub : SymTy} {v_sub : LLBCVal} {repl : LLBCVal → LLBCVal}
    (hsh : CbReplShape (krate := krate) C τ v_llbc τ_sub v_sub repl)
    (hcompat : spHoleMutBorrowCompat krate ty_in C τ) :
    ∃ ρ_m τ_m, ovsStripPatternsCore τ_sub = .ref ρ_m τ_m .Mut ∧ mutBorrowLoanTyCompat τ_m ty_in = true := by
  induction hsh with
  | hole _ _ => exact hcompat
  | @pattern C' base pat _ _ _ _ _ ih =>
    apply ih; cases C' <;> simpa [spHoleMutBorrowCompat, ovsStripPatternsCore] using hcompat
  | @tuple pre post _ τ_pre τ_mid _ _ _ _ hτp _ _ _ _ ih =>
    rcases hcompat with ⟨τ_m, hm, hc⟩
    have hm' : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτp]
    rw [hm'] at hm; cases hm; exact ih hc
  | @struct _ _ _ _ _ pre post _ τ_pre τ_mid _ _ _ _ hst hτp _ _ _ _ ih =>
    rcases hcompat with ⟨fs, τ_m, hsf, hm, hc⟩; rw [hst] at hsf; cases hsf
    have hm' : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτp]
    rw [hm'] at hm; cases hm; exact ih hc
  | @variant tyId vid disc _ _ _ _ pre post _ τ_pre τ_mid _ _ _ _ hen hτp _ _ _ _ ih =>
    rcases hcompat with ⟨_, fs, τ_m, hef, hm, hc⟩; rw [hen] at hef; cases hef
    have hm' : (τ_pre ++ τ_mid :: τ_post)[pre.length]? = some τ_mid := by simp [hτp]
    rw [hm'] at hm; cases hm; exact ih hc
  | array _ _ _ ih | slice _ _ _ ih | sliceArray _ _ _ ih | box _ ih => exact ih hcompat
  | borrowMut _ ih => cases hcompat

theorem sp_eqUpToRegions_strip : ∀ {τ₁ τ₂ : SymTy},
    τ₁.eqUpToRegions τ₂ = true → (ovsStripPatternsCore τ₁).eqUpToRegions (ovsStripPatternsCore τ₂) = true
  | .pattern b₁ _, .pattern b₂ _, h => by
    rw [SymTy.eqUpToRegions.eq_def] at h; simp only [Bool.and_eq_true] at h
    exact sp_eqUpToRegions_strip h.1
  | .pattern _ _, _, h | _, .pattern _ _, h => by
    cases ‹SymTy› <;> (rw [SymTy.eqUpToRegions.eq_def] at h; cases h)
  | τ₁, τ₂, h => by cases τ₁ <;> cases τ₂ <;> first | exact h | (rw [SymTy.eqUpToRegions.eq_def] at h; cases h)

theorem sp_eqUpToRegions_hasBorrows : ∀ {τ₁ τ₂ : SymTy},
    τ₁.eqUpToRegions τ₂ = true → τ₁.hasBorrows = τ₂.hasBorrows :=
  fun h => os_hasBorrows_eq_of_eqUpToRegions h

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Borrow-mut leaves emitted into `A_pipe` at region `r` by `splitPendingByTy{,Dag}`. -/
def spPipeBorrowMutsAt (r : RegionVar) : SymVal → SymTy → List (LLBC.Loan × SymTy)
  | .borrowMut ℓ_in w, .ref ρ' ty' .Mut =>
    if ρ' == r then [(ℓ_in, ty')] else spPipeBorrowMutsAt r w ty'
  | .box w, .box ty' => spPipeBorrowMutsAt r w ty'
  | .tuple vs, .tuple ts => (vs.zip ts).flatMap fun p => spPipeBorrowMutsAt r p.1 p.2
  | .array _ vs, .array ty' _ | .slice _ vs, .slice ty' => vs.flatMap fun vᵢ => spPipeBorrowMutsAt r vᵢ ty'
  | _, _ => []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
/-- Symbolic projector leaves emitted into `A_pipe` whose `giveBackSlotTy? [r]` is `some _`. -/
def spPipeProjSymsAt (r : RegionVar) : SymVal → SymTy → List (SymId × SymTy)
  | .symB σ _, ty => if (ty.giveBackSlotTy? [r]).isSome then [(σ, ty)] else []
  | .borrowMut _ w, .ref ρ' ty' .Mut => if ρ' == r then [] else spPipeProjSymsAt r w ty'
  | .box w, .box ty' => spPipeProjSymsAt r w ty'
  | .tuple vs, .tuple ts => (vs.zip ts).flatMap fun p => spPipeProjSymsAt r p.1 p.2
  | .array _ vs, .array ty' _ | .slice _ vs, .slice ty' => vs.flatMap fun vᵢ => spPipeProjSymsAt r vᵢ ty'
  | _, _ => []

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_spPipeBorrowMutsAt_mem_mutBorrowsInVal {r : RegionVar} :
    ∀ {v : SymVal} {ty : SymTy} {ℓ_in : LLBC.Loan} {ty' : SymTy},
      (ℓ_in, ty') ∈ spPipeBorrowMutsAt r v ty → ℓ_in ∈ mutBorrowsInVal v := by
  intro v; induction v using SymVal.ind with
  | borrowMut _ w ih =>
    intro ty ℓ_in ty' hm; cases ty with
    | ref ρ' inner rk => cases rk with | Shared => simp [spPipeBorrowMutsAt] at hm | Mut =>
      simp only [spPipeBorrowMutsAt] at hm; split at hm
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩
        rw [mutBorrowsInVal, collectInVal_borrowMut]; exact .head _
      · rw [mutBorrowsInVal, collectInVal_borrowMut]; exact .tail _ (ih hm)
    | _ => simp [spPipeBorrowMutsAt] at hm
  | box w ih =>
    intro ty ℓ_in ty' hm; cases ty with | box inner =>
      rw [mutBorrowsInVal, collectInVal_box]; exact ih hm
    | _ => simp [spPipeBorrowMutsAt] at hm
  | tuple vs ih =>
    intro ty ℓ_in ty' hm; cases ty with | tuple ts =>
      simp only [spPipeBorrowMutsAt, List.mem_flatMap] at hm; rcases hm with ⟨⟨vᵢ, tᵢ⟩, hmem, hmᵢ⟩
      rw [mutBorrowsInVal, collectInVal_tuple, List.mem_flatMap]
      exact ⟨vᵢ, (List.of_mem_zip hmem).1, ih vᵢ (List.of_mem_zip hmem).1 hmᵢ⟩
    | _ => simp [spPipeBorrowMutsAt] at hm
  | array _ es ih =>
    intro ty ℓ_in ty' hm; cases ty with | array el _ =>
      simp only [spPipeBorrowMutsAt, List.mem_flatMap] at hm; rcases hm with ⟨e, he, hme⟩
      rw [mutBorrowsInVal, collectInVal_array, List.mem_flatMap]; exact ⟨e, he, ih e he hme⟩
    | _ => simp [spPipeBorrowMutsAt] at hm
  | slice _ es ih =>
    intro ty ℓ_in ty' hm; cases ty with | slice el =>
      simp only [spPipeBorrowMutsAt, List.mem_flatMap] at hm; rcases hm with ⟨e, he, hme⟩
      rw [mutBorrowsInVal, collectInVal_slice, List.mem_flatMap]; exact ⟨e, he, ih e he hme⟩
    | _ => simp [spPipeBorrowMutsAt] at hm
  | _ => intro ty _ _ hm; cases ty <;> simp [spPipeBorrowMutsAt] at hm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_spPipeProjSymsAt_mem_symBsInVal {r : RegionVar} :
    ∀ {v : SymVal} {ty : SymTy} {σ : SymId} {τ_s : SymTy},
      (σ, τ_s) ∈ spPipeProjSymsAt r v ty → σ ∈ symBsInVal v := by
  intro v; induction v using SymVal.ind with
  | symB _ _ =>
    intro ty σ τ_s hm; simp only [spPipeProjSymsAt] at hm; split at hm
    · simp only [List.mem_singleton, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, _⟩; simp [symBsInVal, collectInVal]
    · cases hm
  | borrowMut _ w ih =>
    intro ty σ τ_s hm; cases ty with
    | ref ρ' inner rk => cases rk with | Shared => simp [spPipeProjSymsAt] at hm | Mut =>
      simp only [spPipeProjSymsAt] at hm; split at hm
      · cases hm
      · rw [symBsInVal, collectInVal_borrowMut]; exact ih hm
    | _ => simp [spPipeProjSymsAt] at hm
  | box w ih =>
    intro ty σ τ_s hm; cases ty with | box inner =>
      rw [symBsInVal, collectInVal_box]; exact ih hm
    | _ => simp [spPipeProjSymsAt] at hm
  | tuple vs ih =>
    intro ty σ τ_s hm; cases ty with | tuple ts =>
      simp only [spPipeProjSymsAt, List.mem_flatMap] at hm; rcases hm with ⟨⟨vᵢ, tᵢ⟩, hmem, hmᵢ⟩
      rw [symBsInVal, collectInVal_tuple, List.mem_flatMap]
      exact ⟨vᵢ, (List.of_mem_zip hmem).1, ih vᵢ (List.of_mem_zip hmem).1 hmᵢ⟩
    | _ => simp [spPipeProjSymsAt] at hm
  | array _ es ih =>
    intro ty σ τ_s hm; cases ty with | array el _ =>
      simp only [spPipeProjSymsAt, List.mem_flatMap] at hm; rcases hm with ⟨e, he, hme⟩
      rw [symBsInVal, collectInVal_array, List.mem_flatMap]; exact ⟨e, he, ih e he hme⟩
    | _ => simp [spPipeProjSymsAt] at hm
  | slice _ es ih =>
    intro ty σ τ_s hm; cases ty with | slice el =>
      simp only [spPipeProjSymsAt, List.mem_flatMap] at hm; rcases hm with ⟨e, he, hme⟩
      rw [symBsInVal, collectInVal_slice, List.mem_flatMap]; exact ⟨e, he, ih e he hme⟩
    | _ => simp [spPipeProjSymsAt] at hm
  | _ => intro ty _ _ hm; cases ty <;> simp [spPipeProjSymsAt] at hm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_symValFuel_mono {v : SymVal} :
    (∀ w ty, v = .box w → symValFuelSize w < symValFuelSize v) ∧
    (∀ ℓ w, v = .borrowMut ℓ w → symValFuelSize w < symValFuelSize v) ∧
    (∀ vs f, v = .tuple vs → f ∈ vs → symValFuelSize f < symValFuelSize v) ∧
    (∀ et vs f, (v = .array et vs ∨ v = .slice et vs) → f ∈ vs → symValFuelSize f < symValFuelSize v) := by
  have hl : ∀ {f : SymVal} {fs : List SymVal}, f ∈ fs → symValFuelSize f ≤ symValListFuelSize fs := by
    intro f fs hf; induction fs with | nil => cases hf | cons x xs ih =>
      simp only [symValListFuelSize]; rcases List.mem_cons.mp hf with rfl | htl; omega; have := ih htl; omega
  refine ⟨fun w _ h => by subst h; simp [symValFuelSize], fun ℓ w h => by subst h; simp [symValFuelSize],
    fun vs f h hf => by subst h; simp [symValFuelSize]; have := hl hf; omega,
    fun et vs f h hf => by rcases h with rfl | rfl <;> (simp [symValFuelSize]; have := hl hf; omega)⟩

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem sph_symTyFuel_mono :
    (∀ i : SymTy, symTyFuelSize i < symTyFuelSize (.box i)) ∧
    (∀ ρ (i : SymTy) rk, symTyFuelSize i < symTyFuelSize (.ref ρ i rk)) ∧
    (∀ ts (t : SymTy), t ∈ ts → symTyFuelSize t < symTyFuelSize (.tuple ts)) ∧
    (∀ (el : SymTy) len, symTyFuelSize el < symTyFuelSize (.array el len)) ∧
    (∀ el : SymTy, symTyFuelSize el < symTyFuelSize (.slice el)) := by
  have hl : ∀ {t : SymTy} {ts : List SymTy}, t ∈ ts → symTyFuelSize t ≤ symTyListFuelSize ts := by
    intro t ts ht; induction ts with | nil => cases ht | cons x xs ih =>
      simp only [symTyListFuelSize]; rcases List.mem_cons.mp ht with rfl | htl; omega; have := ih htl; omega
  refine ⟨fun i => by simp [symTyFuelSize], fun ρ i rk => by simp [symTyFuelSize],
    fun ts t ht => by simp [symTyFuelSize]; have := hl ht; omega,
    fun el len => by simp [symTyFuelSize], fun el => by simp [symTyFuelSize]⟩

end DetachMutBorrowHoleSection

end Aeneas.IrisWP