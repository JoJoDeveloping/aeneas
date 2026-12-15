/-
  Wave-3A Explicit Fraction Tracking (`InterpAbsEntryF`, `InterpAbsEntriesF`) &
  Pure `Rat` Fraction-Conservation Lemmas (`Aeneas.IrisWP.OwnValSplitFrac`).

  Companion module to `Proofs.Aeneas.IrisWP.OwnValSplitAbs` (`RV1-P0-1`), providing:
  - **Section 1**: Explicit-fraction entry/list interpretation (`InterpAbsEntryF`,
      `InterpAbsEntriesF`), round-trip bridges to `InterpAbsEntries`, structural lemmas,
      context congruence, and `substLoan` preservation.
  - **Section 2**: Pure `Rat` fraction extractors (`optQpVal`, `typedValShrFracSum`,
      `symBInnerFracSumCore` / `symBInnerFracSum`, `valShrFracSum`, `absEntriesShrFracSum`)
      and algebraic splitting/conservation lemmas (`[P1-1]`).
  - **Section 3**: `.erased`-region complement token bags (`symValErasedComplBagWith`,
      `symValErasedComplBag`, `symValEntriesComplBag`) and fraction-conserving
      `InterpAbsEntriesF` theorems for `valToSymB` (`OwnValLoanFrac_valToSymB_toAbsF`),
      `valToAbsEntries?` (`OwnValLoanFrac_valToAbsEntriesF`, `[P2-1]`), and `ToAbs`
      (`OwnValLoanFrac_toAbsF`).
-/
import Proofs.Aeneas.IrisWP.OwnValSplitAbs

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

/-! ## Section 1: `InterpAbsEntryF`, `InterpAbsEntriesF`, & Structural Bridges -/

section InterpAbsEntriesFSection

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Explicit fraction / inner-map witness for a single `AbsProjEntry` (`[P1-1]`):
    - `none`: entries holding no shared-borrow fraction (`loanMut`, `projLoans`, `projBorrows`,
      `symProj`, `.ignored` `borrowMut`, `ownsSnap = true` `loanShr`),
    - `parked`: `.borrowShr ℓ _` entry whose token is parked inside `CallShrWandsBag` (`emp`),
    - `shr q`: `.borrowShr ℓ _` holding `pin.tokOf γt q (L ℓ)`,
    - `sub F`: `.loanShr ℓ snap` (when `!ownsSnap (L ℓ)`) or non-`.ignored` `.borrowMut _ v`
      holding inner `OwnValLoanFrac` at `F`. -/
inductive AbsEntryFrac where
  | none
  | parked
  | shr (q : Qp)
  | sub (F : BorShrFracMap)

/-- Explicit-fraction resource interpretation for a single `AbsProjEntry`:
    - `.borrowShr ℓ _`: requires `S.get? (L ℓ) = some pin`; `.shr q` holds `pin.tokOf γt q (L ℓ)`,
      `.parked` holds `emp` (parked inside `CallShrWandsBag`).
    - `.borrowMut _ v`: `.none` for `.ignored _`, otherwise `.sub F_in` holding inner `OwnValLoanFrac`.
    - `.loanShr ℓ snap`: `.none` when pinned with `ownsSnap = true`, otherwise `.sub F_in` holding inner `OwnValLoanFrac`.
    - All other entries (`loanMut`, `projLoans`, `projBorrows`, `symProj`): require `⌜f = .none⌝` paired with `InterpAbsEntry`. -/
noncomputable def InterpAbsEntryF (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (e : AbsProjEntry) (f : AbsEntryFrac) : IProp GF :=
  match e with
  | .borrowShr ℓ _ =>
    match S.get? (L ℓ), f with
    | some pin, .shr q => pin.tokOf γt q (L ℓ)
    | some _, .parked => iprop(emp)
    | _, _ => iprop(⌜False⌝)
  | .borrowMut _ v =>
    match v with
    | .ignored _ => iprop(⌜f = .none⌝)
    | _ =>
      match f with
      | .sub F_in => iprop(∃ (τ_v : SymTy) (v_llbc : LLBCVal),
          OwnValLoanFrac env L Γ Γ_symB S γt F_in v τ_v v_llbc)
      | _ => iprop(⌜False⌝)
  | .loanShr ℓ snap =>
    match S.get? (L ℓ) with
    | some pin =>
      if pin.ownsSnap then iprop(⌜f = .none⌝)
      else
        match f with
        | .sub F_in => iprop(∃ τ_s : SymTy,
            OwnValLoanFrac env L Γ Γ_symB S γt F_in snap τ_s pin.valLlbc)
        | _ => iprop(⌜False⌝)
    | none =>
      match f with
      | .sub F_in => iprop(∃ (τ_s : SymTy) (u_snap : LLBCVal),
          OwnValLoanFrac env L Γ Γ_symB S γt F_in snap τ_s u_snap)
      | _ => iprop(⌜False⌝)
  | _ => iprop(⌜f = .none⌝ ∗ InterpAbsEntry env L Γ Γ_symB S γt e)

/-- List-level explicit-fraction `InterpAbsEntriesF` pairing `es : List AbsProjEntry`
    in lockstep with `fs : List AbsEntryFrac`. -/
noncomputable def InterpAbsEntriesF (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (es : List AbsProjEntry) (fs : List AbsEntryFrac) : IProp GF :=
  iprop(⌜es.length = fs.length⌝ ∗
    [∗list] p ∈ es.zip fs, InterpAbsEntryF env L Γ Γ_symB S γt p.1 p.2)

theorem InterpAbsEntryF_to_InterpAbsEntry (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (e : AbsProjEntry) (f : AbsEntryFrac)
    (hnp : f ≠ .parked) :
    InterpAbsEntryF env L Γ Γ_symB S γt e f ⊢@{IProp GF}
      InterpAbsEntry env L Γ Γ_symB S γt e := by
  cases e with
  | borrowShr ℓ ty =>
    unfold InterpAbsEntryF InterpAbsEntry; dsimp only
    cases S.get? (L ℓ) with
    | none => iintro %hf; cases hf
    | some pin =>
      cases f with
      | shr q => iintro H; iexists q; iexact H
      | parked => exact absurd rfl hnp
      | none | sub _ => iintro %hf; cases hf
  | borrowMut ℓ v =>
    by_cases hig : ∃ t, v = .ignored t
    · obtain ⟨t, rfl⟩ := hig; unfold InterpAbsEntryF InterpAbsEntry; iintro _; itrivial
    · have hne : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
      rw [ovs_interpAbsEntry_borrowMut_ne_ignored env L Γ Γ_symB S γt ℓ v hne]
      have hsub : InterpAbsEntryF env L Γ Γ_symB S γt (.borrowMut ℓ v) f =
          match f with
          | .sub F_in => iprop(∃ (τ_v : SymTy) (v_llbc : LLBCVal),
              OwnValLoanFrac env L Γ Γ_symB S γt F_in v τ_v v_llbc)
          | _ => iprop(⌜False⌝) := by
        cases v
        case ignored t => exact absurd rfl (hne t)
        all_goals cases f <;> rfl
      rw [hsub]
      cases f with
      | sub F_in => iintro ⟨%τ_v, %v_llbc, H⟩; iexists F_in, τ_v, v_llbc; iexact H
      | none | parked | shr _ => iintro %hf; cases hf
  | loanShr ℓ snap =>
    unfold InterpAbsEntryF InterpAbsEntry; dsimp only
    cases S.get? (L ℓ) with
    | none =>
      cases f with
      | sub F_in => iintro ⟨%τ_s, %u_snap, H⟩; iexists F_in, τ_s, u_snap; iexact H
      | none | parked | shr _ => iintro %hf; cases hf
    | some pin =>
      cases hos : pin.ownsSnap
      · simp only [hos, Bool.false_eq_true, ↓reduceIte]
        cases f with
        | sub F_in => iintro ⟨%τ_s, H⟩; iexists F_in, τ_s; iexact H
        | none | parked | shr _ => iintro %hf; cases hf
      · simp only [hos, ↓reduceIte]; iintro _; itrivial
  | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    unfold InterpAbsEntryF; dsimp only; iintro ⟨_, H⟩; iexact H

theorem InterpAbsEntry_to_exists_InterpAbsEntryF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (e : AbsProjEntry) :
    InterpAbsEntry env L Γ Γ_symB S γt e ⊢@{IProp GF}
      ∃ f : AbsEntryFrac, InterpAbsEntryF env L Γ Γ_symB S γt e f := by
  cases e with
  | borrowShr ℓ ty =>
    unfold InterpAbsEntry; dsimp only
    cases hp : S.get? (L ℓ) with
    | none => iintro %hf; cases hf
    | some pin =>
      iintro ⟨%q, Htok⟩
      iexists (.shr q)
      unfold InterpAbsEntryF; dsimp only; rw [hp]; iexact Htok
  | borrowMut ℓ v =>
    by_cases hig : ∃ t, v = .ignored t
    · obtain ⟨t, rfl⟩ := hig
      iintro _; iexists .none; unfold InterpAbsEntryF; dsimp only; ipureintro; rfl
    · have hne : ∀ t, v ≠ .ignored t := fun t h => hig ⟨t, h⟩
      rw [ovs_interpAbsEntry_borrowMut_ne_ignored env L Γ Γ_symB S γt ℓ v hne]
      iintro ⟨%F_in, %τ_v, %v_llbc, H⟩
      iexists (.sub F_in)
      have hsub : InterpAbsEntryF env L Γ Γ_symB S γt (.borrowMut ℓ v) (.sub F_in) =
          iprop(∃ (τ_v : SymTy) (v_llbc : LLBCVal),
            OwnValLoanFrac env L Γ Γ_symB S γt F_in v τ_v v_llbc) := by
        cases v
        case ignored t => exact absurd rfl (hne t)
        all_goals rfl
      rw [hsub]; iexists τ_v, v_llbc; iexact H
  | loanShr ℓ snap =>
    unfold InterpAbsEntry; dsimp only
    cases hp : S.get? (L ℓ) with
    | none =>
      iintro ⟨%F_in, %τ_s, %u_snap, H⟩
      iexists (.sub F_in); unfold InterpAbsEntryF; dsimp only; rw [hp]
      iexists τ_s, u_snap; iexact H
    | some pin =>
      cases hos : pin.ownsSnap with
      | true =>
        simp only [hos, ↓reduceIte]; iintro _; iexists .none
        unfold InterpAbsEntryF; dsimp only; rw [hp]; dsimp only; simp only [hos, ↓reduceIte]; ipureintro; trivial
      | false =>
        simp only [hos, Bool.false_eq_true, ↓reduceIte]
        iintro ⟨%F_in, %τ_s, H⟩
        iexists (.sub F_in)
        unfold InterpAbsEntryF; dsimp only; rw [hp]; dsimp only; simp only [hos, Bool.false_eq_true, ↓reduceIte]
        iexists τ_s; iexact H
  | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    iintro H; iexists .none; unfold InterpAbsEntryF; dsimp only
    isplitr; · ipureintro; rfl
    iexact H

theorem InterpAbsEntriesF_length_eq (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (es : List AbsProjEntry) (fs : List AbsEntryFrac) :
    InterpAbsEntriesF env L Γ Γ_symB S γt es fs ⊢@{IProp GF} ⌜es.length = fs.length⌝ := by
  unfold InterpAbsEntriesF; iintro ⟨%hl, _⟩; ipureintro; exact hl

@[simp] theorem InterpAbsEntriesF_nil (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) :
    InterpAbsEntriesF env L Γ Γ_symB S γt [] [] ⊣⊢@{IProp GF} emp := by
  unfold InterpAbsEntriesF
  simp only [List.length_nil, List.zip_nil_left]
  isplit
  · iintro ⟨_, _⟩; itrivial
  · iintro _; isplitr; · ipureintro; trivial
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).mpr; itrivial

theorem InterpAbsEntriesF_cons (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (e : AbsProjEntry) (es : List AbsProjEntry)
    (f : AbsEntryFrac) (fs : List AbsEntryFrac) :
    InterpAbsEntriesF env L Γ Γ_symB S γt (e :: es) (f :: fs) ⊣⊢@{IProp GF}
      InterpAbsEntryF env L Γ Γ_symB S γt e f ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt es fs := by
  unfold InterpAbsEntriesF
  simp only [List.length_cons, Nat.succ.injEq, List.zip_cons_cons]
  isplit
  · iintro ⟨%hl, H⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).mp $$ H with ⟨Hhd, Htl⟩
    isplitl [Hhd]; · iexact Hhd
    isplitr; · ipureintro; exact hl
    iexact Htl
  · iintro ⟨Hhd, ⟨%hl, Htl⟩⟩
    isplitr; · ipureintro; exact hl
    iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).mpr; iframe Hhd Htl

theorem InterpAbsEntriesF_append (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac)
    (hlen : es₁.length = fs₁.length) :
    InterpAbsEntriesF env L Γ Γ_symB S γt (es₁ ++ es₂) (fs₁ ++ fs₂) ⊣⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt es₁ fs₁ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt es₂ fs₂ := by
  induction es₁ generalizing fs₁ with
  | nil =>
    cases fs₁ with
    | nil =>
      simp only [List.nil_append]
      exact (BI.sep_congr (InterpAbsEntriesF_nil env L Γ Γ_symB S γt) .rfl).trans BI.emp_sep |>.symm
    | cons _ _ => simp at hlen
  | cons e es₁ ih =>
    cases fs₁ with
    | nil => simp at hlen
    | cons f fs₁ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append]
      refine (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e (es₁ ++ es₂) f (fs₁ ++ fs₂)).trans ?_
      refine BI.BiEntails.trans (BI.sep_congr .rfl (ih fs₁ hlen)) ?_
      refine BI.sep_assoc.symm.trans ?_
      exact BI.sep_congr (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e es₁ f fs₁).symm .rfl

theorem InterpAbsEntriesF_append_split (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (es₁ es₂ : List AbsProjEntry) (fs : List AbsEntryFrac) :
    InterpAbsEntriesF env L Γ Γ_symB S γt (es₁ ++ es₂) fs ⊢@{IProp GF}
      ∃ fs₁ fs₂ : List AbsEntryFrac,
        ⌜fs = fs₁ ++ fs₂ ∧ es₁.length = fs₁.length ∧ es₂.length = fs₂.length⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt es₁ fs₁ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt es₂ fs₂ := by
  iintro H
  ihave %hlen := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt (es₁ ++ es₂) fs $$ H
  simp only [List.length_append] at hlen
  let fs₁ := fs.take es₁.length
  let fs₂ := fs.drop es₁.length
  have htake : fs₁.length = es₁.length := by simp [fs₁]; omega
  have hdrop : fs₂.length = es₂.length := by simp [fs₂]; omega
  have hsplit : fs = fs₁ ++ fs₂ := (List.take_append_drop es₁.length fs).symm
  iexists fs₁, fs₂
  isplitr; · ipureintro; exact ⟨hsplit, htake.symm, hdrop.symm⟩
  irevert H; rw [hsplit]; iintro H
  iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt es₁ es₂ fs₁ fs₂ htake.symm).mp
  iexact H

theorem InterpAbsEntriesF_extract_mid (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (pre : List AbsProjEntry) (e : AbsProjEntry) (suf : List AbsProjEntry)
    (fsp : List AbsEntryFrac) (f : AbsEntryFrac) (fss : List AbsEntryFrac)
    (hlen : pre.length = fsp.length) :
    InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ [e] ++ suf) (fsp ++ [f] ++ fss) ⊣⊢@{IProp GF}
      InterpAbsEntryF env L Γ Γ_symB S γt e f ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt (pre ++ suf) (fsp ++ fss) := by
  have h1 : pre ++ [e] ++ suf = pre ++ (e :: suf) := by simp [List.append_assoc]
  have h2 : fsp ++ [f] ++ fss = fsp ++ (f :: fss) := by simp [List.append_assoc]
  rw [h1, h2]
  refine (InterpAbsEntriesF_append env L Γ Γ_symB S γt pre (e :: suf) fsp (f :: fss) hlen).trans ?_
  refine (BI.sep_congr .rfl (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e suf f fss)).trans ?_
  isplit
  · iintro ⟨Hpre, ⟨He, Hsuf⟩⟩
    isplitl [He]; · iexact He
    iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt pre suf fsp fss hlen).mpr
    iframe Hpre Hsuf
  · iintro ⟨He, Hrest⟩
    icases (InterpAbsEntriesF_append env L Γ Γ_symB S γt pre suf fsp fss hlen).mp $$ Hrest with ⟨Hpre, Hsuf⟩
    isplitl [Hpre]; · iexact Hpre
    iframe He Hsuf

theorem InterpAbsEntriesF_to_InterpAbsEntries (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (es : List AbsProjEntry) (fs : List AbsEntryFrac)
    (hnp : ∀ f ∈ fs, f ≠ .parked) :
    InterpAbsEntriesF env L Γ Γ_symB S γt es fs ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt es := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => exact (InterpAbsEntriesF_nil ..).1.trans (InterpAbsEntries_nil ..).2
    | cons _ _ => unfold InterpAbsEntriesF; iintro ⟨%hl, _⟩; simp at hl
  | cons e es ih =>
    cases fs with
    | nil => unfold InterpAbsEntriesF; iintro ⟨%hl, _⟩; simp at hl
    | cons f fs =>
      refine (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e es f fs).1.trans ?_
      refine .trans ?_ (InterpAbsEntries_cons env L Γ Γ_symB S γt e es).2
      exact BI.sep_mono
        (InterpAbsEntryF_to_InterpAbsEntry env L Γ Γ_symB S γt e f (hnp f (.head _)))
        (ih fs (fun g hg => hnp g (.tail _ hg)))

theorem InterpAbsEntries_to_exists_InterpAbsEntriesF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (es : List AbsProjEntry) :
    InterpAbsEntries env L Γ Γ_symB S γt es ⊢@{IProp GF}
      ∃ fs : List AbsEntryFrac, InterpAbsEntriesF env L Γ Γ_symB S γt es fs := by
  induction es with
  | nil =>
    iintro _; iexists []; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
  | cons e es ih =>
    refine (InterpAbsEntries_cons env L Γ Γ_symB S γt e es).1.trans ?_
    iintro ⟨He, Hes⟩
    icases (InterpAbsEntry_to_exists_InterpAbsEntryF env L Γ Γ_symB S γt e) $$ He with ⟨%f, HeF⟩
    icases ih $$ Hes with ⟨%fs, HesF⟩
    iexists (f :: fs)
    iapply (InterpAbsEntriesF_cons env L Γ Γ_symB S γt e es f fs).mpr
    iframe HeF HesF

theorem InterpAbsEntriesF_emp_of_forall (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
    ∀ es : List AbsProjEntry,
      (∀ e ∈ es, InterpAbsEntry env L Γ Γ_symB S γt e = iprop(emp) ∧
        (∀ ℓ ty, e ≠ .borrowShr ℓ ty) ∧
        (∀ ℓ v, e = .borrowMut ℓ v → ∃ t, v = .ignored t) ∧
        (∀ ℓ snap, e = .loanShr ℓ snap → ∃ pin, S.get? (L ℓ) = some pin ∧ pin.ownsSnap = true)) →
      ⊢@{IProp GF} InterpAbsEntriesF env L Γ Γ_symB S γt es (List.replicate es.length .none)
  | [], _ => by simp only [List.length_nil, List.replicate_zero]; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
  | e :: es, h => by
    simp only [List.length_cons, List.replicate_succ]
    iapply (InterpAbsEntriesF_cons ..).mpr
    have ⟨he, hne, hbm, hls⟩ := h e (.head _)
    isplitl []
    · cases e with
      | borrowShr ℓ ty => exact absurd rfl (hne ℓ ty)
      | borrowMut ℓ v =>
        obtain ⟨t, rfl⟩ := hbm ℓ v rfl
        unfold InterpAbsEntryF; dsimp only; ipureintro; rfl
      | loanShr ℓ snap =>
        obtain ⟨pin, hp, hos⟩ := hls ℓ snap rfl
        unfold InterpAbsEntryF; dsimp only; rw [hp]; dsimp only; simp only [hos, ↓reduceIte]; ipureintro; trivial
      | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
        unfold InterpAbsEntryF; dsimp only
        isplitr; · ipureintro; rfl
        rw [he]; itrivial
    · iapply (InterpAbsEntriesF_emp_of_forall env L Γ Γ_symB S γt es (fun x hx => h x (.tail _ hx)))

/-- Context congruence for a single explicit-fraction `(e, f)` pair (`[P1-1]`). -/
theorem InterpAbsEntryF_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) {e : AbsProjEntry} (f : AbsEntryFrac)
    (hL : ∀ ℓ, e.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ σ, e.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ σ, ovsAbsEntryContainsSymB e σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ σ entry, ovsAbsEntryContainsSymB e σ = true → Γ_symB₁.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
        Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
          entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    InterpAbsEntryF env L₁ Γ₁ Γ_symB₁ S₁ γt e f ⊣⊢@{IProp GF}
      InterpAbsEntryF env L₂ Γ₂ Γ_symB₂ S₂ γt e f := by
  cases e with
  | borrowShr ℓ _ =>
    dsimp only [InterpAbsEntryF]
    rw [hS ℓ (Or.inr (by simp [AbsProjEntry.containsBorrowShrRes])),
        hL ℓ (by simp [AbsProjEntry.containsLoan])]
    exact .rfl
  | borrowMut ℓ val =>
    by_cases hig : ∃ t, val = .ignored t
    · obtain ⟨t, rfl⟩ := hig; unfold InterpAbsEntryF; exact .rfl
    · have hne : ∀ t, val ≠ .ignored t := fun t h => hig ⟨t, h⟩
      have hrw (L' : LLBC.Loan → LLBC.Loan) (Γ' : SymValTypedEnv T GF Eff pc)
          (Γ_symB' : SymBValEnv) (S' : ShrLoanPin T GF Eff pc) :
          InterpAbsEntryF env L' Γ' Γ_symB' S' γt (.borrowMut ℓ val) f =
            match f with
            | .sub F_in => iprop(∃ (τ_v : SymTy) (v_llbc : LLBCVal),
                OwnValLoanFrac env L' Γ' Γ_symB' S' γt F_in val τ_v v_llbc)
            | _ => iprop(⌜False⌝) := by
        cases val <;> try rfl
        exact absurd rfl (hne _)
      rw [hrw L₁ Γ₁ Γ_symB₁ S₁, hrw L₂ Γ₂ Γ_symB₂ S₂]
      cases f with
      | none | parked | shr _ => exact .rfl
      | sub F_in =>
        have hcongr (τ_v : SymTy) (v_llbc : LLBCVal) :
            OwnValLoanFrac env L₁ Γ₁ Γ_symB₁ S₁ γt F_in val τ_v v_llbc ⊣⊢@{IProp GF}
              OwnValLoanFrac env L₂ Γ₂ Γ_symB₂ S₂ γt F_in val τ_v v_llbc :=
          OwnValLoanFrac_congr_ctx env γt
            (fun ℓ' hl => hL ℓ' (by simp [AbsProjEntry.containsLoan, hl]))
            (fun σ hs => hΓ σ (by simp [AbsProjEntry.containsSym, hs]))
            (fun σ hs => hΓ_symB σ (by simpa [ovsAbsEntryContainsSymB] using hs))
            (fun σ entry hs => hSymB_ext σ entry (by simpa [ovsAbsEntryContainsSymB] using hs))
            (fun ℓ' ho => hS ℓ' (ho.elim
              (fun h => Or.inl (by simp [AbsProjEntry.containsLoanShr, h]))
              (fun h => Or.inr (by simp [AbsProjEntry.containsBorrowShrRes, h]))))
            (fun _ _ => rfl)
        isplit <;> iintro ⟨%τ_v, %v_llbc, H⟩ <;> iexists τ_v, v_llbc
        · iapply (hcongr τ_v v_llbc).mp; iexact H
        · iapply (hcongr τ_v v_llbc).mpr; iexact H
  | loanShr ℓ snap =>
    dsimp only [InterpAbsEntryF]
    have hcongr (F_in : BorShrFracMap) (τ_s : SymTy) (u_s : LLBCVal) :
        OwnValLoanFrac env L₁ Γ₁ Γ_symB₁ S₁ γt F_in snap τ_s u_s ⊣⊢@{IProp GF}
          OwnValLoanFrac env L₂ Γ₂ Γ_symB₂ S₂ γt F_in snap τ_s u_s :=
      OwnValLoanFrac_congr_ctx env γt
        (fun ℓ' hl => hL ℓ' (by simp [AbsProjEntry.containsLoan, hl]))
        (fun σ hs => hΓ σ (by simp [AbsProjEntry.containsSym, hs]))
        (fun σ hs => hΓ_symB σ (by simpa [ovsAbsEntryContainsSymB] using hs))
        (fun σ entry hs => hSymB_ext σ entry (by simpa [ovsAbsEntryContainsSymB] using hs))
        (fun ℓ' ho => hS ℓ' (ho.elim
          (fun h => Or.inl (by simp [AbsProjEntry.containsLoanShr, h]))
          (fun h => Or.inr (by simp [AbsProjEntry.containsBorrowShrRes, h]))))
        (fun _ _ => rfl)
    rw [hS ℓ (Or.inl (by simp [AbsProjEntry.containsLoanShr]))]
    cases S₂.get? (L₂ ℓ) with
    | none =>
      cases f with
      | none | parked | shr _ => exact .rfl
      | sub F_in =>
        isplit <;> iintro ⟨%τ_s, %u_s, H⟩ <;> iexists τ_s, u_s
        · iapply (hcongr F_in τ_s u_s).mp; iexact H
        · iapply (hcongr F_in τ_s u_s).mpr; iexact H
    | some pin =>
      cases hos : pin.ownsSnap with
      | true => simp only [hos, ↓reduceIte]; exact .rfl
      | false =>
        simp only [hos, Bool.false_eq_true, ↓reduceIte]
        cases f with
        | none | parked | shr _ => exact .rfl
        | sub F_in =>
          isplit <;> iintro ⟨%τ_s, H⟩ <;> iexists τ_s
          · iapply (hcongr F_in τ_s pin.valLlbc).mp; iexact H
          · iapply (hcongr F_in τ_s pin.valLlbc).mpr; iexact H
  | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    dsimp only [InterpAbsEntryF]
    exact BI.sep_congr .rfl (InterpAbsEntry_congr_ctx env γt hL hΓ hΓ_symB hSymB_ext hS)

theorem InterpAbsEntriesF_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) {es : List AbsProjEntry} (fs : List AbsEntryFrac)
    (hL : ∀ e ∈ es, ∀ ℓ, e.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ e ∈ es, ∀ σ, e.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ e ∈ es, ∀ σ, ovsAbsEntryContainsSymB e σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ e ∈ es, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = some entry →
      (∀ ℓ, (entry.valSym.containsLoan ℓ = true ∨ entry.inner.containsLoan ℓ = true) → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', (entry.valSym.containsSym σ' = true ∨ entry.inner.containsPlainSym σ' = true) →
        Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true ∨
          entry.inner.containsLoanShr ℓ = true ∨ entry.inner.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ e ∈ es, ∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    InterpAbsEntriesF env L₁ Γ₁ Γ_symB₁ S₁ γt es fs ⊣⊢@{IProp GF}
      InterpAbsEntriesF env L₂ Γ₂ Γ_symB₂ S₂ γt es fs := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => exact (InterpAbsEntriesF_nil ..).trans (InterpAbsEntriesF_nil ..).symm
    | cons _ _ =>
      unfold InterpAbsEntriesF; isplit <;> iintro ⟨%hl, _⟩ <;> simp at hl
  | cons e es ih =>
    cases fs with
    | nil =>
      unfold InterpAbsEntriesF; isplit <;> iintro ⟨%hl, _⟩ <;> simp at hl
    | cons f fs =>
      refine (InterpAbsEntriesF_cons ..).trans ?_
      refine BI.BiEntails.trans (BI.sep_congr
        (InterpAbsEntryF_congr_ctx env γt f (hL e (.head _)) (hΓ e (.head _))
          (hΓ_symB e (.head _)) (hSymB_ext e (.head _)) (hS e (.head _)))
        (ih fs (fun g hg => hL g (.tail _ hg)) (fun g hg => hΓ g (.tail _ hg))
          (fun g hg => hΓ_symB g (.tail _ hg)) (fun g hg => hSymB_ext g (.tail _ hg))
          (fun g hg => hS g (.tail _ hg)))) ?_
      exact (InterpAbsEntriesF_cons ..).symm

/-- Fraction/sub-map substitution along `AbsProjEntry.substLoan ℓ_new ℓ_old`. -/
def AbsEntryFrac.substLoan (ℓ_new ℓ_old : LLBC.Loan) : AbsEntryFrac → AbsEntryFrac
  | .none => .none
  | .parked => .parked
  | .shr q => .shr q
  | .sub F => .sub (F.renameLoan ℓ_new ℓ_old)

theorem InterpAbsEntryF_substLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (e : AbsProjEntry) (f : AbsEntryFrac) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : e.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) :
    InterpAbsEntryF env L' Γ Γ_symB S γt (e.substLoan ℓ_new ℓ_old)
        (f.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      InterpAbsEntryF env L Γ Γ_symB S γt e f := by
  cases e with
  | borrowShr ℓ ty =>
    dsimp only [AbsProjEntry.substLoan, AbsEntryFrac.substLoan, InterpAbsEntryF]
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; simp [AbsProjEntry.containsLoan] at hfresh
    rw [ovs_substLoan_loan_eq hL_new hL_ne hne]
    cases f with
    | none | parked | shr _ => exact .rfl
    | sub _ => dsimp only [AbsEntryFrac.substLoan]; cases S.get? (L ℓ) <;> exact .rfl
  | borrowMut ℓ val =>
    dsimp only [AbsProjEntry.substLoan]
    by_cases hig : ∃ t, val = .ignored t
    · obtain ⟨t, rfl⟩ := hig
      simp only [SymVal.substLoan, InterpAbsEntryF]
      cases f with
      | none | parked | shr _ => exact .rfl
      | sub _ => isplit <;> iintro %hf <;> cases hf
    · have hne_ig : ∀ t, val ≠ .ignored t := fun t h => hig ⟨t, h⟩
      have hne_sub : ∀ t, val.substLoan ℓ_new ℓ_old ≠ .ignored t := fun t heq => by
        rw [ovs_substLoan_eq_ignored_iff] at heq; exact hne_ig t heq
      have hrwL (val' : SymVal) (hne' : ∀ t, val' ≠ .ignored t)
          (L'' : LLBC.Loan → LLBC.Loan) (f' : AbsEntryFrac) (ℓ' : LLBC.Loan) :
          InterpAbsEntryF env L'' Γ Γ_symB S γt (.borrowMut ℓ' val') f' =
            match f' with
            | .sub F_in => iprop(∃ (τ_v : SymTy) (v_llbc : LLBCVal),
                OwnValLoanFrac env L'' Γ Γ_symB S γt F_in val' τ_v v_llbc)
            | _ => iprop(⌜False⌝) := by
        cases val' <;> try rfl
        exact absurd rfl (hne' _)
      rw [hrwL (val.substLoan ℓ_new ℓ_old) hne_sub L' (f.substLoan ℓ_new ℓ_old), hrwL val hne_ig L f]
      simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfresh
      have hfr_symB : ∀ σ entry, val.containsSymB σ = true →
          Γ_symB.get? σ = some entry →
          entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false :=
        fun σ entry hs => hfresh_symB σ entry (by simpa [ovsAbsEntryContainsSymB] using hs)
      cases f with
      | none | parked | shr _ => exact .rfl
      | sub F_in =>
        dsimp only [AbsEntryFrac.substLoan]
        isplit <;> iintro ⟨%τ_v, %v_llbc, H⟩ <;> iexists τ_v, v_llbc
        · iapply (OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt F_in val τ_v v_llbc ℓ_new ℓ_old
            hL_new hL_ne hfresh.2 hfr_symB).mp
          iexact H
        · iapply (OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt F_in val τ_v v_llbc ℓ_new ℓ_old
            hL_new hL_ne hfresh.2 hfr_symB).mpr
          iexact H
  | loanShr ℓ snap =>
    dsimp only [AbsProjEntry.substLoan, InterpAbsEntryF]
    simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfresh
    have hL_eq := ovs_substLoan_loan_eq hL_new hL_ne hfresh.1.symm
    have hfr_symB : ∀ σ entry, snap.containsSymB σ = true →
        Γ_symB.get? σ = some entry →
        entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false :=
      fun σ entry hs => hfresh_symB σ entry (by simpa [ovsAbsEntryContainsSymB] using hs)
    rw [hL_eq]
    cases S.get? (L ℓ) with
    | none =>
      cases f with
      | none | parked | shr _ => exact .rfl
      | sub F_in =>
        dsimp only [AbsEntryFrac.substLoan]
        isplit <;> iintro ⟨%τ_s, %u_s, H⟩ <;> iexists τ_s, u_s
        · iapply (OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt F_in snap τ_s u_s ℓ_new ℓ_old
            hL_new hL_ne hfresh.2 hfr_symB).mp; iexact H
        · iapply (OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt F_in snap τ_s u_s ℓ_new ℓ_old
            hL_new hL_ne hfresh.2 hfr_symB).mpr; iexact H
    | some pin =>
      cases hos : pin.ownsSnap with
      | true =>
        simp only [hos, ↓reduceIte]
        cases f with
        | none | parked | shr _ => exact .rfl
        | sub _ => isplit <;> iintro %hf <;> cases hf
      | false =>
        simp only [hos, Bool.false_eq_true, ↓reduceIte]
        cases f with
        | none | parked | shr _ => exact .rfl
        | sub F_in =>
          dsimp only [AbsEntryFrac.substLoan]
          isplit <;> iintro ⟨%τ_s, H⟩ <;> iexists τ_s
          · iapply (OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt F_in snap τ_s pin.valLlbc
              ℓ_new ℓ_old hL_new hL_ne hfresh.2 hfr_symB).mp; iexact H
          · iapply (OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt F_in snap τ_s pin.valLlbc
              ℓ_new ℓ_old hL_new hL_ne hfresh.2 hfr_symB).mpr; iexact H
  | loanMut _ _ | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    have hcongr := InterpAbsEntry_substLoan env Γ Γ_symB S γt _ ℓ_new ℓ_old
      hL_new hL_ne hfresh hfresh_symB
    dsimp only [AbsProjEntry.substLoan, InterpAbsEntryF]
    cases f with
    | none => exact BI.sep_congr .rfl hcongr
    | parked | shr _ | sub _ => isplit <;> iintro ⟨%hf, _⟩ <;> cases hf

theorem InterpAbsEntriesF_substLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (es : List AbsProjEntry) (fs : List AbsEntryFrac) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : ∀ e ∈ es, e.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ e ∈ es, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB.get? σ = some entry →
      entry.valSym.containsLoan ℓ_new = false ∧ entry.inner.containsLoan ℓ_new = false) :
    InterpAbsEntriesF env L' Γ Γ_symB S γt (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old))
        (fs.map (AbsEntryFrac.substLoan ℓ_new ℓ_old)) ⊣⊢@{IProp GF}
      InterpAbsEntriesF env L Γ Γ_symB S γt es fs := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => simp only [List.map_nil]; exact .rfl
    | cons _ _ => simp only [List.map_nil]; unfold InterpAbsEntriesF; isplit <;> iintro ⟨%hl, _⟩ <;> simp at hl
  | cons e es ih =>
    cases fs with
    | nil => simp only [List.map_cons]; unfold InterpAbsEntriesF; isplit <;> iintro ⟨%hl, _⟩ <;> simp at hl
    | cons f fs =>
      simp only [List.map_cons]
      refine (InterpAbsEntriesF_cons ..).trans ?_
      refine BI.BiEntails.trans (BI.sep_congr
        (InterpAbsEntryF_substLoan env Γ Γ_symB S γt e f ℓ_new ℓ_old hL_new hL_ne
          (hfresh e (.head _)) (hfresh_symB e (.head _)))
        (ih fs (fun g hg => hfresh g (.tail _ hg)) (fun g hg => hfresh_symB g (.tail _ hg)))) ?_
      exact (InterpAbsEntriesF_cons ..).symm

end InterpAbsEntriesFSection

/-! ## Section 2: Pure `Rat` Fraction Extractors & Algebraic Conservation Laws -/

section PureFracExtractors

/-- Pure `Rat` value of an optional `Qp` fraction (`none ↦ 0`, `some q ↦ q.val`). -/
def optQpVal : Option Qp → Rat
  | some q => q.val
  | none => 0

@[simp] theorem optQpVal_none : optQpVal none = 0 := rfl
@[simp] theorem optQpVal_some (q : Qp) : optQpVal (some q) = q.val := rfl

theorem optQpVal_add (q₁ q₂ : Qp) :
    optQpVal (some (q₁ + q₂)) = optQpVal (some q₁) + optQpVal (some q₂) := rfl

theorem optQpVal_half (q : Qp) :
    optQpVal (some q.half) + optQpVal (some q.half) = optQpVal (some q) := by
  simp only [optQpVal_some, Qp.half]
  grind

mutual
  /-- Pure `Rat` fraction sum matching `typedValShrTokBag`, summing `F.get? [] ℓ` for every
      `.borrowShr ℓ _` leaf whose reference region `ρ` is in `R` and `L ℓ = ℓ_phys`. -/
  def typedValShrFracSum (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (R : List RegionVar) (F : BorShrFracMap) (ℓ_phys : LLBC.Loan)
      (v : SymVal) (τ : SymTy) : Rat :=
    match v with
    | .borrowShr ℓ _ =>
      match ovsStripPatterns τ with
      | .ref ρ _ .Shared =>
        if R.contains ρ && (L ℓ == ℓ_phys) then optQpVal (F.get? [] ℓ) else 0
      | _ => 0
    | .box inner =>
      match ovsStripPatterns τ with
      | .box innerTy => typedValShrFracSum krate L R F.atInner ℓ_phys inner innerTy
      | _ => 0
    | .tuple fs =>
      match ovsStripPatterns τ with
      | .tuple τs => typedValShrFracSumList krate L R F ℓ_phys 0 fs τs
      | .adt id rs ts cs trs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => typedValShrFracSumList krate L R F ℓ_phys 0 fs fTys
        | none => 0
      | _ => 0
    | .variant tyId vid disc fs =>
      match ovsStripPatterns τ with
      | .adt tyId' rs ts cs trs =>
        if tyId == tyId' then
          match enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | some vTys => typedValShrFracSumList krate L R F ℓ_phys 0 fs vTys
          | none => 0
        else 0
      | _ => 0
    | .array _ es =>
      match ovsStripPatterns τ with
      | .array elemTy' _ =>
        typedValShrFracSumList krate L R F ℓ_phys 0 es (List.replicate es.length elemTy')
      | _ => 0
    | .slice _ es =>
      match ovsStripPatterns τ with
      | .slice elemTy' | .array elemTy' _ =>
        typedValShrFracSumList krate L R F ℓ_phys 0 es (List.replicate es.length elemTy')
      | _ => 0
    | _ => 0
  termination_by (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def typedValShrFracSumList (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (R : List RegionVar) (F : BorShrFracMap) (ℓ_phys : LLBC.Loan)
      (k : Nat) : List SymVal → List SymTy → Rat
    | [], [] => 0
    | f :: fs, t :: ts =>
      typedValShrFracSum krate L R (F.atIdx k) ℓ_phys f t +
        typedValShrFracSumList krate L R F ℓ_phys (k + 1) fs ts
    | _, _ => 0
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  /-- Recursive pure `Rat` fraction sum matching `symBInnerTokBagCore` for `SymBInnerSnap` (`[P1-1]`). -/
  def symBInnerFracSumCore (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (R : List RegionVar) (ℓ_phys : LLBC.Loan)
      (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy) : Rat :=
    match snap with
    | .none => 0
    | .shr v_in F_in sub _ _ _ =>
      match ovsStripPatterns τ with
      | .ref _ innerTy .Shared =>
        typedValShrFracSum krate L R F_in ℓ_phys v_in innerTy +
          symBInnerFracSumCore krate L R ℓ_phys sub v_in innerTy
      | _ => 0
    | .fields ss =>
      match v_sym, ovsStripPatterns τ with
      | .box inner, .box innerTy =>
        match ss with
        | [s] => symBInnerFracSumCore krate L R ℓ_phys s inner innerTy
        | _ => 0
      | .borrowMut _ inner, .ref _ innerTy .Mut =>
        match ss with
        | [s] => symBInnerFracSumCore krate L R ℓ_phys s inner innerTy
        | _ => 0
      | .tuple fs, .tuple τs =>
        if ss.length == fs.length && fs.length == τs.length then
          symBInnerFracSumListCore krate L R ℓ_phys ss fs τs
        else 0
      | .tuple fs, .adt id rs ts cs trs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys =>
          if ss.length == fs.length && fs.length == fTys.length then
            symBInnerFracSumListCore krate L R ℓ_phys ss fs fTys
          else 0
        | none => 0
      | .variant tyId vid disc fs, .adt tyId' rs ts cs trs =>
        if tyId == tyId' then
          match enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | some vTys =>
            if ss.length == fs.length && fs.length == vTys.length then
              symBInnerFracSumListCore krate L R ℓ_phys ss fs vTys
            else 0
          | none => 0
        else 0
      | .array _ es, .array elemTy' _ =>
        if ss.length == es.length then
          symBInnerFracSumListCore krate L R ℓ_phys ss es (List.replicate es.length elemTy')
        else 0
      | .slice _ es, .slice elemTy' | .slice _ es, .array elemTy' _ =>
        if ss.length == es.length then
          symBInnerFracSumListCore krate L R ℓ_phys ss es (List.replicate es.length elemTy')
        else 0
      | _, _ => 0
  termination_by (sizeOf snap, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def symBInnerFracSumListCore (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (R : List RegionVar) (ℓ_phys : LLBC.Loan) :
      List SymBInnerSnap → List SymVal → List SymTy → Rat
    | [], [], [] => 0
    | s :: ss, f :: fs, t :: ts =>
      symBInnerFracSumCore krate L R ℓ_phys s f t +
        symBInnerFracSumListCore krate L R ℓ_phys ss fs ts
    | _, _, _ => 0
  termination_by ss => (sizeOf ss, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- Pure `Rat` fraction sum matching `symBInnerTokBag` for `e.inner : SymBInnerSnap` (`[P1-1]`). -/
def symBInnerFracSum (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (R : List RegionVar) (ℓ_phys : LLBC.Loan) (e : SymBValEntry) : Rat :=
  symBInnerFracSumCore krate L R ℓ_phys e.inner e.valSym e.origTy

mutual
  /-- Unified pure `Rat` fraction sum (`[P1-1]`) of all `.borrowShr ℓ _` and `.borrowRes ℓ _`
      leaves plus `!ownsSnap (L ℓ)` compound `.loanShr ℓ snap` snapshots inside `(v, F)` with `L ℓ = ℓ_phys`. -/
  def valShrFracSum (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) (v : SymVal) : Rat :=
    match v with
    | .borrowShr ℓ _ | .borrowRes ℓ _ =>
      if L ℓ == ℓ_phys then optQpVal (F.get? [] ℓ) else 0
    | .loanShr ℓ snap =>
      if ownsSnap (L ℓ) then 0 else valShrFracSum ownsSnap L F.atInner ℓ_phys snap
    | .box inner | .borrowMut _ inner => valShrFracSum ownsSnap L F.atInner ℓ_phys inner
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      valShrFracSumList ownsSnap L F ℓ_phys 0 fs
    | _ => 0
  termination_by (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def valShrFracSumList (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) (k : Nat) : List SymVal → Rat
    | [] => 0
    | f :: fs =>
      valShrFracSum ownsSnap L (F.atIdx k) ℓ_phys f +
        valShrFracSumList ownsSnap L F ℓ_phys (k + 1) fs
  termination_by fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- Pure `Rat` fraction contribution of a single `(e : AbsProjEntry, f : AbsEntryFrac)` pair. -/
def absEntryFracVal (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (e : AbsProjEntry) (f : AbsEntryFrac) : Rat :=
  match e, f with
  | .borrowShr ℓ _, .shr q => if L ℓ == ℓ_phys then q.val else 0
  | .borrowMut _ v, .sub F_in =>
    match v with
    | .ignored _ => 0
    | _ => valShrFracSum ownsSnap L F_in ℓ_phys v
  | .loanShr ℓ snap, .sub F_in =>
    if ownsSnap (L ℓ) then 0 else valShrFracSum ownsSnap L F_in ℓ_phys snap
  | _, _ => 0

/-- Pure `Rat` fraction sum over explicit-fraction `AbsProjEntry` pairs `(es, fs)`. -/
def absEntriesShrFracSum (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (es : List AbsProjEntry) (fs : List AbsEntryFrac) (ℓ_phys : LLBC.Loan) : Rat :=
  ((es.zip fs).map fun p => absEntryFracVal ownsSnap L ℓ_phys p.1 p.2).sum

@[simp] theorem absEntriesShrFracSum_nil (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (ℓ_phys : LLBC.Loan) :
    absEntriesShrFracSum ownsSnap L [] [] ℓ_phys = 0 := rfl

theorem absEntriesShrFracSum_cons (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (e : AbsProjEntry) (es : List AbsProjEntry) (f : AbsEntryFrac) (fs : List AbsEntryFrac)
    (ℓ_phys : LLBC.Loan) :
    absEntriesShrFracSum ownsSnap L (e :: es) (f :: fs) ℓ_phys =
      absEntryFracVal ownsSnap L ℓ_phys e f + absEntriesShrFracSum ownsSnap L es fs ℓ_phys := by
  simp only [absEntriesShrFracSum, List.zip_cons_cons, List.map_cons, List.sum_cons]

theorem absEntriesShrFracSum_append (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (es₁ es₂ : List AbsProjEntry) (fs₁ fs₂ : List AbsEntryFrac) (ℓ_phys : LLBC.Loan)
    (hlen : es₁.length = fs₁.length) :
    absEntriesShrFracSum ownsSnap L (es₁ ++ es₂) (fs₁ ++ fs₂) ℓ_phys =
      absEntriesShrFracSum ownsSnap L es₁ fs₁ ℓ_phys +
        absEntriesShrFracSum ownsSnap L es₂ fs₂ ℓ_phys := by
  induction es₁ generalizing fs₁ with
  | nil =>
    cases fs₁ with
    | nil => simp [absEntriesShrFracSum, Rat.zero_add]
    | cons _ _ => simp at hlen
  | cons e es₁ ih =>
    cases fs₁ with
    | nil => simp at hlen
    | cons f fs₁ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, absEntriesShrFracSum_cons, ih fs₁ hlen, Rat.add_assoc]

theorem absEntriesShrFracSum_replicate_none (ownsSnap : LLBC.Loan → Bool)
    (L : LLBC.Loan → LLBC.Loan) (es : List AbsProjEntry) (ℓ_phys : LLBC.Loan) :
    absEntriesShrFracSum ownsSnap L es (List.replicate es.length .none) ℓ_phys = 0 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.length_cons, List.replicate_succ, absEntriesShrFracSum_cons]
    have he : absEntryFracVal ownsSnap L ℓ_phys e .none = 0 := by
      cases e <;> rfl
    rw [he, Rat.zero_add, ih]

private theorem ovsF_hasNoLoansOrBorrows_list {fs : List SymVal}
    (h1 : (fs.attach.any fun ⟨f, _⟩ => f.hasLoans) = false)
    (h2 : (fs.attach.any fun ⟨f, _⟩ => f.hasBorrows) = false) :
    ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := by
  intro f hf
  rw [List.any_eq_false] at h1 h2
  simp [SymVal.hasNoLoansOrBorrows,
    Bool.eq_false_iff.mpr (h1 ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩)),
    Bool.eq_false_iff.mpr (h2 ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))]

mutual
  theorem valShrFracSum_zero_of_noLB (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (v : SymVal),
        v.hasNoLoansOrBorrows = true → valShrFracSum ownsSnap L F ℓ_phys v = 0
    | _, .bot _, _ | _, .ignored _, _ | _, .sym _ _, _ | _, .bool _, _ | _, .int _ _, _
    | _, .char _, _ | _, .fnDef _, _ | _, .boxDerefPtr _ _, _ => by rw [valShrFracSum.eq_def]
    | _, .loanMut _ _, h | _, .loanShr _ _, h | _, .borrowMut _ _, h | _, .borrowShr _ _, h
    | _, .borrowRes _ _, h | _, .borrowFake _, h | _, .symB _ _, h => by
      simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at h
    | F, .box inner, h => by
      rw [valShrFracSum.eq_def]; dsimp only
      exact valShrFracSum_zero_of_noLB ownsSnap L ℓ_phys F.atInner inner
        (by simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using h)
    | F, .tuple fs, h | F, .variant _ _ _ fs, h | F, .array _ fs, h | F, .slice _ fs, h => by
      simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
        Bool.and_eq_true, Bool.not_eq_true'] at h
      rw [valShrFracSum.eq_def]; dsimp only
      exact valShrFracSumList_zero_of_noLB ownsSnap L ℓ_phys F 0 fs (ovsF_hasNoLoansOrBorrows_list h.1 h.2)
  termination_by _ v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem valShrFracSumList_zero_of_noLB (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal),
        (∀ f ∈ fs, f.hasNoLoansOrBorrows = true) → valShrFracSumList ownsSnap L F ℓ_phys k fs = 0
    | _, _, [], _ => by rw [valShrFracSumList.eq_def]
    | F, k, f :: fs, hm => by
      rw [valShrFracSumList.eq_def]; dsimp only
      rw [valShrFracSum_zero_of_noLB ownsSnap L ℓ_phys (F.atIdx k) f (hm f (.head _)),
          valShrFracSumList_zero_of_noLB ownsSnap L ℓ_phys F (k + 1) fs (fun g hg => hm g (.tail _ hg)),
          Rat.add_zero]
  termination_by _ _ fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem valShrFracSum_zero_of_noLB' (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) (v : SymVal) (h : v.hasNoLoansOrBorrows = true) :
    valShrFracSum ownsSnap L F ℓ_phys v = 0 :=
  valShrFracSum_zero_of_noLB ownsSnap L ℓ_phys F v h

theorem valShrFracSum_zero_of_isPlain (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
    (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) (v : SymVal) (hp : v.isPlain = true) :
    valShrFracSum ownsSnap L F ℓ_phys v = 0 :=
  valShrFracSum_zero_of_noLB ownsSnap L ℓ_phys F v (SymVal.isPlain_imp_hasNoLoansOrBorrows v hp)

mutual
  theorem valShrFracSum_half (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (v : SymVal),
        valShrFracSum ownsSnap L F ℓ_phys v =
          valShrFracSum ownsSnap L F.half ℓ_phys v + valShrFracSum ownsSnap L F.half ℓ_phys v
    | F, .borrowShr ℓ _ | F, .borrowRes ℓ _ => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]
      dsimp only
      split
      · cases hq : F.get? [] ℓ with
        | none => simp [BorShrFracMap.half, hq, Rat.add_zero]
        | some q =>
          simp only [BorShrFracMap.half, hq, Option.map_some, optQpVal_some]
          exact (optQpVal_half q).symm
      · exact (Rat.add_zero 0).symm
    | F, .loanShr ℓ snap => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
      split
      · exact (Rat.add_zero 0).symm
      · rw [← BorShrFracMap.half_atInner]
        exact valShrFracSum_half ownsSnap L ℓ_phys F.atInner snap
    | F, .box inner => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
      rw [← BorShrFracMap.half_atInner]
      exact valShrFracSum_half ownsSnap L ℓ_phys F.atInner inner
    | F, .borrowMut _ inner => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
      rw [← BorShrFracMap.half_atInner]
      exact valShrFracSum_half ownsSnap L ℓ_phys F.atInner inner
    | F, .tuple fs | F, .variant _ _ _ fs | F, .array _ fs | F, .slice _ fs => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; dsimp only
      exact valShrFracSumList_half ownsSnap L ℓ_phys F 0 fs
    | F, .bot _ | F, .loanMut _ _ | F, .ignored _ | F, .sym _ _ | F, .symB _ _
    | F, .bool _ | F, .int _ _ | F, .char _ | F, .fnDef _
    | F, .boxDerefPtr _ _ | F, .borrowFake _ => by
      rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; exact (Rat.add_zero 0).symm
  termination_by _ v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem valShrFracSumList_half (ownsSnap : LLBC.Loan → Bool) (L : LLBC.Loan → LLBC.Loan)
      (ℓ_phys : LLBC.Loan) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal),
        valShrFracSumList ownsSnap L F ℓ_phys k fs =
          valShrFracSumList ownsSnap L F.half ℓ_phys k fs +
            valShrFracSumList ownsSnap L F.half ℓ_phys k fs
    | F, k, [] => by rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; exact (Rat.add_zero 0).symm
    | F, k, f :: fs => by
      rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; dsimp only
      have h1 := valShrFracSum_half ownsSnap L ℓ_phys (F.atIdx k) f
      have h2 := valShrFracSumList_half ownsSnap L ℓ_phys F (k + 1) fs
      rw [BorShrFracMap.half_atIdx] at h1
      rw [h1, h2]; grind
  termination_by _ _ fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem typedValShrFracSum_split_append (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      {R₁ R₂ : List RegionVar} (hdisj : R₁.Disjoint R₂) (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
      ∀ (v : SymVal) (τ : SymTy),
        typedValShrFracSum krate L (R₁ ++ R₂) F ℓ_phys v τ =
          typedValShrFracSum krate L R₁ F ℓ_phys v τ +
            typedValShrFracSum krate L R₂ F ℓ_phys v τ
    | .borrowShr ℓ _, τ => by
      rw [typedValShrFracSum.eq_def (R := R₁ ++ R₂), typedValShrFracSum.eq_def (R := R₁),
        typedValShrFracSum.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | ref ρ _ k =>
        cases k; · exact (Rat.add_zero 0).symm
        dsimp only
        by_cases h1 : R₁.contains ρ = true
        · have h2 : R₂.contains ρ = false := Bool.eq_false_iff.mpr fun hm =>
            hdisj (List.contains_iff_mem.mp h1) (List.contains_iff_mem.mp hm)
          have h12 : (R₁ ++ R₂).contains ρ = true :=
            List.contains_iff_mem.mpr (List.mem_append_left _ (List.contains_iff_mem.mp h1))
          simp only [h1, h2, h12, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            Rat.add_zero]
        · have h1f : R₁.contains ρ = false := Bool.eq_false_iff.mpr h1
          by_cases h2 : R₂.contains ρ = true
          · have h12 : (R₁ ++ R₂).contains ρ = true :=
              List.contains_iff_mem.mpr (List.mem_append_right _ (List.contains_iff_mem.mp h2))
            simp only [h1f, h2, h12, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              Rat.zero_add]
          · have h2f : R₂.contains ρ = false := Bool.eq_false_iff.mpr h2
            have h12 : (R₁ ++ R₂).contains ρ = false := Bool.eq_false_iff.mpr fun hm => by
              rcases List.mem_append.mp (List.contains_iff_mem.mp hm) with hm1 | hm2
              · exact h1 (List.contains_iff_mem.mpr hm1)
              · exact h2 (List.contains_iff_mem.mpr hm2)
            simp only [h1f, h2f, h12, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]
      | _ => exact (Rat.add_zero 0).symm
    | .box inner, τ => by
      rw [typedValShrFracSum.eq_def (R := R₁ ++ R₂), typedValShrFracSum.eq_def (R := R₁),
        typedValShrFracSum.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | box innerTy => exact typedValShrFracSum_split_append krate L hdisj F.atInner ℓ_phys inner innerTy
      | _ => exact (Rat.add_zero 0).symm
    | .tuple fs, τ => by
      rw [typedValShrFracSum.eq_def (R := R₁ ++ R₂), typedValShrFracSum.eq_def (R := R₁),
        typedValShrFracSum.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | tuple τs => exact typedValShrFracSumList_split_append krate L hdisj F ℓ_phys 0 fs τs
      | adt id rs ts cs trs =>
        dsimp only
        cases structFieldSymTys? krate id rs ts cs trs with
        | none => exact (Rat.add_zero 0).symm
        | some _ => exact typedValShrFracSumList_split_append krate L hdisj F ℓ_phys 0 fs _
      | _ => exact (Rat.add_zero 0).symm
    | .variant tyId vid disc fs, τ => by
      rw [typedValShrFracSum.eq_def (R := R₁ ++ R₂), typedValShrFracSum.eq_def (R := R₁),
        typedValShrFracSum.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => exact (Rat.add_zero 0).symm
          | some _ => exact typedValShrFracSumList_split_append krate L hdisj F ℓ_phys 0 fs _
        · exact (Rat.add_zero 0).symm
      | _ => exact (Rat.add_zero 0).symm
    | .array _ es, τ => by
      rw [typedValShrFracSum.eq_def (R := R₁ ++ R₂), typedValShrFracSum.eq_def (R := R₁),
        typedValShrFracSum.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | array elemTy' _ => exact typedValShrFracSumList_split_append krate L hdisj F ℓ_phys 0 es _
      | _ => exact (Rat.add_zero 0).symm
    | .slice _ es, τ => by
      rw [typedValShrFracSum.eq_def (R := R₁ ++ R₂), typedValShrFracSum.eq_def (R := R₁),
        typedValShrFracSum.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | slice elemTy' | array elemTy' _ => exact typedValShrFracSumList_split_append krate L hdisj F ℓ_phys 0 es _
      | _ => exact (Rat.add_zero 0).symm
    | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
    | .bot _, _ | .loanMut _ _, _ | .borrowMut _ _, _ | .loanShr _ _, _
    | .borrowRes _ _, _ | .borrowFake _, _ | .sym _ _, _ | .symB _ _, _
    | .ignored _, _ => by
      rw [typedValShrFracSum.eq_def (R := R₁ ++ R₂), typedValShrFracSum.eq_def (R := R₁),
        typedValShrFracSum.eq_def (R := R₂)]
      exact (Rat.add_zero 0).symm
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem typedValShrFracSumList_split_append (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      {R₁ R₂ : List RegionVar} (hdisj : R₁.Disjoint R₂) (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
        typedValShrFracSumList krate L (R₁ ++ R₂) F ℓ_phys k fs τs =
          typedValShrFracSumList krate L R₁ F ℓ_phys k fs τs +
            typedValShrFracSumList krate L R₂ F ℓ_phys k fs τs
    | _, [], [] | _, [], _ :: _ | _, _ :: _, [] => by
      rw [typedValShrFracSumList.eq_def (R := R₁ ++ R₂), typedValShrFracSumList.eq_def (R := R₁),
        typedValShrFracSumList.eq_def (R := R₂)]
      exact (Rat.add_zero 0).symm
    | k, f :: fs, t :: ts => by
      rw [typedValShrFracSumList.eq_def (R := R₁ ++ R₂), typedValShrFracSumList.eq_def (R := R₁),
        typedValShrFracSumList.eq_def (R := R₂)]
      dsimp only
      rw [typedValShrFracSum_split_append krate L hdisj (F.atIdx k) ℓ_phys f t,
          typedValShrFracSumList_split_append krate L hdisj F ℓ_phys (k + 1) fs ts]
      grind
  termination_by _ fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem typedValShrFracSum_empty (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (F : BorShrFracMap) (ℓ_phys : LLBC.Loan) :
    ∀ (v : SymVal) (τ : SymTy), typedValShrFracSum krate L [] F ℓ_phys v τ = 0 := by
  intro v τ
  have h := typedValShrFracSum_split_append krate L (List.disjoint_nil_left []) F ℓ_phys v τ
  simp only [List.nil_append] at h
  grind

mutual
  theorem symBInnerFracSumCore_split_append (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      {R₁ R₂ : List RegionVar} (hdisj : R₁.Disjoint R₂) (ℓ_phys : LLBC.Loan) :
      ∀ (snap : SymBInnerSnap) (v_sym : SymVal) (τ : SymTy),
        symBInnerFracSumCore krate L (R₁ ++ R₂) ℓ_phys snap v_sym τ =
          symBInnerFracSumCore krate L R₁ ℓ_phys snap v_sym τ +
            symBInnerFracSumCore krate L R₂ ℓ_phys snap v_sym τ
    | .none, _, _ => by
      rw [symBInnerFracSumCore.eq_def (R := R₁ ++ R₂), symBInnerFracSumCore.eq_def (R := R₁),
        symBInnerFracSumCore.eq_def (R := R₂)]
      exact (Rat.add_zero 0).symm
    | .shr v_in F_in sub _ _ _, _, τ => by
      rw [symBInnerFracSumCore.eq_def (R := R₁ ++ R₂), symBInnerFracSumCore.eq_def (R := R₁),
        symBInnerFracSumCore.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | ref _ innerTy k =>
        cases k with
        | Mut => exact (Rat.add_zero 0).symm
        | Shared =>
          dsimp only
          rw [typedValShrFracSum_split_append krate L hdisj F_in ℓ_phys v_in innerTy,
              symBInnerFracSumCore_split_append krate L hdisj ℓ_phys sub v_in innerTy]
          grind
      | _ => exact (Rat.add_zero 0).symm
    | .fields ss, v_sym, τ => by
      rw [symBInnerFracSumCore.eq_def (R := R₁ ++ R₂), symBInnerFracSumCore.eq_def (R := R₁),
        symBInnerFracSumCore.eq_def (R := R₂)]
      dsimp only
      cases v_sym with
      | tuple fs =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try exact (Rat.add_zero 0).symm
        · rename_i τs
          split
          · exact symBInnerFracSumListCore_split_append krate L hdisj ℓ_phys ss fs τs
          · exact (Rat.add_zero 0).symm
        · rename_i id rs ts cs trs
          cases structFieldSymTys? krate id rs ts cs trs with
          | none => exact (Rat.add_zero 0).symm
          | some fTys =>
            dsimp only
            split
            · exact symBInnerFracSumListCore_split_append krate L hdisj ℓ_phys ss fs fTys
            · exact (Rat.add_zero 0).symm
      | variant tyId vid disc fs =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try exact (Rat.add_zero 0).symm
        rename_i tyId' rs ts cs trs
        split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => exact (Rat.add_zero 0).symm
          | some vTys =>
            dsimp only
            split
            · exact symBInnerFracSumListCore_split_append krate L hdisj ℓ_phys ss fs vTys
            · exact (Rat.add_zero 0).symm
        · exact (Rat.add_zero 0).symm
      | array _ es =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try exact (Rat.add_zero 0).symm
        rename_i elemTy' _
        split
        · exact symBInnerFracSumListCore_split_append krate L hdisj ℓ_phys ss es _
        · exact (Rat.add_zero 0).symm
      | slice _ es =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try exact (Rat.add_zero 0).symm
        · rename_i elemTy' _
          split
          · exact symBInnerFracSumListCore_split_append krate L hdisj ℓ_phys ss es _
          · exact (Rat.add_zero 0).symm
        · rename_i elemTy'
          split
          · exact symBInnerFracSumListCore_split_append krate L hdisj ℓ_phys ss es _
          · exact (Rat.add_zero 0).symm
      | box inner =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try exact (Rat.add_zero 0).symm
        rename_i innerTy
        cases hss : ss with
        | nil => exact (Rat.add_zero 0).symm
        | cons s ss' =>
          cases hss' : ss' with
          | nil =>
            have _hsz : sizeOf s < sizeOf ss := by subst hss' hss; simp_wf; omega
            exact symBInnerFracSumCore_split_append krate L hdisj ℓ_phys s inner innerTy
          | cons _ _ => exact (Rat.add_zero 0).symm
      | borrowMut _ inner =>
        cases ovsStripPatterns τ <;> (try dsimp only) <;> try exact (Rat.add_zero 0).symm
        rename_i _ innerTy k
        cases k <;> (try dsimp only) <;> try exact (Rat.add_zero 0).symm
        cases hss : ss with
        | nil => exact (Rat.add_zero 0).symm
        | cons s ss' =>
          cases hss' : ss' with
          | nil =>
            have _hsz : sizeOf s < sizeOf ss := by subst hss' hss; simp_wf; omega
            exact symBInnerFracSumCore_split_append krate L hdisj ℓ_phys s inner innerTy
          | cons _ _ => exact (Rat.add_zero 0).symm
      | _ => exact (Rat.add_zero 0).symm
  termination_by snap _ _ => (sizeOf snap, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | omega
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; omega)

  theorem symBInnerFracSumListCore_split_append (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      {R₁ R₂ : List RegionVar} (hdisj : R₁.Disjoint R₂) (ℓ_phys : LLBC.Loan) :
      ∀ (ss : List SymBInnerSnap) (fs : List SymVal) (τs : List SymTy),
        symBInnerFracSumListCore krate L (R₁ ++ R₂) ℓ_phys ss fs τs =
          symBInnerFracSumListCore krate L R₁ ℓ_phys ss fs τs +
            symBInnerFracSumListCore krate L R₂ ℓ_phys ss fs τs
    | [], [], [] | [], _ :: _, _ | [], [], _ :: _ | _ :: _, [], _ | _ :: _, _ :: _, [] => by
      rw [symBInnerFracSumListCore.eq_def (R := R₁ ++ R₂), symBInnerFracSumListCore.eq_def (R := R₁),
        symBInnerFracSumListCore.eq_def (R := R₂)]
      exact (Rat.add_zero 0).symm
    | s :: ss, f :: fs, t :: ts => by
      rw [symBInnerFracSumListCore.eq_def (R := R₁ ++ R₂), symBInnerFracSumListCore.eq_def (R := R₁),
        symBInnerFracSumListCore.eq_def (R := R₂)]
      dsimp only
      rw [symBInnerFracSumCore_split_append krate L hdisj ℓ_phys s f t,
          symBInnerFracSumListCore_split_append krate L hdisj ℓ_phys ss fs ts]
      grind
  termination_by ss => (sizeOf ss, 1)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | omega
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; omega)
end

theorem symBInnerFracSum_split_append (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    {R₁ R₂ : List RegionVar} (hdisj : R₁.Disjoint R₂) (ℓ_phys : LLBC.Loan) (e : SymBValEntry) :
    symBInnerFracSum krate L (R₁ ++ R₂) ℓ_phys e =
      symBInnerFracSum krate L R₁ ℓ_phys e + symBInnerFracSum krate L R₂ ℓ_phys e :=
  symBInnerFracSumCore_split_append krate L hdisj ℓ_phys e.inner e.valSym e.origTy

theorem symBInnerFracSum_empty (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (ℓ_phys : LLBC.Loan) (e : SymBValEntry) :
    symBInnerFracSum krate L [] ℓ_phys e = 0 := by
  have h := symBInnerFracSum_split_append krate L (List.disjoint_nil_left []) ℓ_phys e
  simp only [List.nil_append] at h
  grind

end PureFracExtractors

/-! ## Section 3: Complement Token Bags & Fraction-Conserving `valToSymB` / `ToAbs` (`InterpAbsEntriesF`) -/

section ValToSymBAndToAbsFrac

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

mutual
  /-- `.erased`-region complement `typedValShrTokBag` + `symBInnerTokBag` collected from
      `.symB σ _` leaves of `v`, parameterized by `unpackMut : Bool` (`[P2-1]`):
      - `unpackMut = true` (`symValErasedComplBag`): descends into `.borrowMut _ inner` (used by
        `ToAbs` / `splitPending`, which unpack `.borrowMut`).
      - `unpackMut = false` (`symValEntriesComplBag`): stops at `.borrowMut _ inner` (`emp`), since
        `valToAbsEntries?` keeps `val` inside `.borrowMut ℓ val` (`[P2-1]`). -/
  noncomputable def symValErasedComplBagWith (unpackMut : Bool) (krate : Crate)
      (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (Γ_symB : SymBValEnv) : SymVal → IProp GF
    | .symB σ _ =>
      match Γ_symB.get? σ with
      | some e =>
        iprop(typedValShrTokBag krate L S γt [.erased] e.fracMap e.valSym e.origTy ∗
          symBInnerTokBag krate L S γt [.erased] e)
      | none => iprop(⌜False⌝)
    | .box inner => symValErasedComplBagWith unpackMut krate L S γt Γ_symB inner
    | .borrowMut _ inner =>
      if unpackMut then symValErasedComplBagWith unpackMut krate L S γt Γ_symB inner
      else iprop(emp)
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      symValErasedComplBagListWith unpackMut krate L S γt Γ_symB fs
    | _ => iprop(emp)
  termination_by v => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  noncomputable def symValErasedComplBagListWith (unpackMut : Bool) (krate : Crate)
      (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (Γ_symB : SymBValEnv) : List SymVal → IProp GF
    | [] => iprop(emp)
    | f :: fs =>
      iprop(symValErasedComplBagWith unpackMut krate L S γt Γ_symB f ∗
        symValErasedComplBagListWith unpackMut krate L S γt Γ_symB fs)
  termination_by fs => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- Unpacking complement bag (`unpackMut = true`) for `ToAbs` / `splitPending`. -/
noncomputable abbrev symValErasedComplBag (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv) :
    SymVal → IProp GF :=
  symValErasedComplBagWith true krate L S γt Γ_symB

noncomputable abbrev symValErasedComplBagList (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv) :
    List SymVal → IProp GF :=
  symValErasedComplBagListWith true krate L S γt Γ_symB

/-- Non-unpacking complement bag (`unpackMut = false`) for `valToAbsEntries?` (`[P2-1]`). -/
noncomputable abbrev symValEntriesComplBag (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv) :
    SymVal → IProp GF :=
  symValErasedComplBagWith false krate L S γt Γ_symB

noncomputable abbrev symValEntriesComplBagList (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv) :
    List SymVal → IProp GF :=
  symValErasedComplBagListWith false krate L S γt Γ_symB

private theorem symValErasedComplBagWith_box (unpackMut : Bool) (krate : Crate)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (Γ_symB : SymBValEnv) (inner : SymVal) :
    symValErasedComplBagWith unpackMut krate L S γt Γ_symB (.box inner) =
      symValErasedComplBagWith unpackMut krate L S γt Γ_symB inner := by
  rw [symValErasedComplBagWith.eq_def]

private theorem symValErasedComplBag_box (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv)
    (inner : SymVal) :
    symValErasedComplBag krate L S γt Γ_symB (.box inner) =
      symValErasedComplBag krate L S γt Γ_symB inner :=
  symValErasedComplBagWith_box true krate L S γt Γ_symB inner

private theorem symValErasedComplBag_borrowMut (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv)
    (ℓ : LLBC.Loan) (inner : SymVal) :
    symValErasedComplBag krate L S γt Γ_symB (.borrowMut ℓ inner) =
      symValErasedComplBag krate L S γt Γ_symB inner := by
  rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; rfl

private theorem symValErasedComplBagListWith_cons (unpackMut : Bool) (krate : Crate)
    (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (Γ_symB : SymBValEnv) (f : SymVal) (fs : List SymVal) :
    symValErasedComplBagListWith unpackMut krate L S γt Γ_symB (f :: fs) =
      iprop(symValErasedComplBagWith unpackMut krate L S γt Γ_symB f ∗
        symValErasedComplBagListWith unpackMut krate L S γt Γ_symB fs) := by
  rw [symValErasedComplBagListWith.eq_def]

private theorem symValErasedComplBagList_cons (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv)
    (f : SymVal) (fs : List SymVal) :
    symValErasedComplBagList krate L S γt Γ_symB (f :: fs) =
      iprop(symValErasedComplBag krate L S γt Γ_symB f ∗
        symValErasedComplBagList krate L S γt Γ_symB fs) :=
  symValErasedComplBagListWith_cons true krate L S γt Γ_symB f fs

mutual
  theorem symValErasedComplBagWith_of_hasNoSymB (unpackMut : Bool) (krate : Crate)
      (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (Γ_symB : SymBValEnv) :
      ∀ v : SymVal, v.hasNoSymB = true →
        symValErasedComplBagWith unpackMut krate L S γt Γ_symB v ⊣⊢@{IProp GF} emp
    | .symB _ _, h => by simp [SymVal.hasNoSymB] at h
    | .box inner, h => by
      rw [symValErasedComplBagWith.eq_def]
      exact symValErasedComplBagWith_of_hasNoSymB unpackMut krate L S γt Γ_symB inner
        (by simpa [SymVal.hasNoSymB] using h)
    | .borrowMut _ inner, h => by
      rw [symValErasedComplBagWith.eq_def]
      cases unpackMut
      · exact .rfl
      · exact symValErasedComplBagWith_of_hasNoSymB true krate L S γt Γ_symB inner
          (by simpa [SymVal.hasNoSymB] using h)
    | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
      have hm := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h)
      rw [symValErasedComplBagWith.eq_def]
      exact symValErasedComplBagListWith_of_hasNoSymB unpackMut krate L S γt Γ_symB fs hm
    | .bot _, _ | .loanMut _ _, _ | .ignored _, _ | .sym _ _, _ | .loanShr _ _, _
    | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
    | .borrowShr _ _, _ | .borrowRes _ _, _ | .borrowFake _, _ => by
      rw [symValErasedComplBagWith.eq_def]; exact .rfl
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem symValErasedComplBagListWith_of_hasNoSymB (unpackMut : Bool) (krate : Crate)
      (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (Γ_symB : SymBValEnv) :
      ∀ fs : List SymVal, (∀ f ∈ fs, f.hasNoSymB = true) →
        symValErasedComplBagListWith unpackMut krate L S γt Γ_symB fs ⊣⊢@{IProp GF} emp
    | [], _ => by rw [symValErasedComplBagListWith.eq_def]; exact .rfl
    | f :: fs, hm => by
      rw [symValErasedComplBagListWith.eq_def]
      exact (BI.sep_congr
        (symValErasedComplBagWith_of_hasNoSymB unpackMut krate L S γt Γ_symB f (hm f (.head _)))
        (symValErasedComplBagListWith_of_hasNoSymB unpackMut krate L S γt Γ_symB fs
          (fun x hx => hm x (.tail _ hx)))).trans BI.emp_sep
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem symValErasedComplBag_of_hasNoSymB (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (Γ_symB : SymBValEnv)
    (v : SymVal) (h : v.hasNoSymB = true) :
    symValErasedComplBag krate L S γt Γ_symB v ⊣⊢@{IProp GF} emp :=
  symValErasedComplBagWith_of_hasNoSymB true krate L S γt Γ_symB v h

/-- Boolean check that every `.borrowMut _ inner` payload inside `v` has `inner.hasNoSymB = true`. -/
def symValMutBorrowPayloadsNoSymB : SymVal → Bool
  | .borrowMut _ inner => inner.hasNoSymB
  | .loanShr _ inner | .box inner => symValMutBorrowPayloadsNoSymB inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; symValMutBorrowPayloadsNoSymB f
  | _ => true
termination_by v => sizeOf v

private theorem ovs_hasNoSymB_of_hasBorrows_false (v : SymVal)
    (h : v.hasBorrows = false) : v.hasNoSymB = true := by
  induction v using SymVal.ind with
  | symB _ _ | borrowMut _ _ => simp [SymVal.hasBorrows] at h
  | box inner ih | loanShr _ inner ih =>
    simpa [SymVal.hasNoSymB] using ih (by simpa [SymVal.hasBorrows] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [SymVal.hasNoSymB, Bool.not_eq_true', List.any_eq_false, List.mem_attach, Bool.not_eq_false, true_implies]
    exact fun ⟨f, hf⟩ => ih f hf (h ⟨f, hf⟩)
  | _ => simp [SymVal.hasNoSymB]

theorem symValMutBorrowPayloadsNoSymB_of_mutBorrowPayloadsPlain (v : SymVal)
    (h : v.mutBorrowPayloadsPlain = true) : symValMutBorrowPayloadsNoSymB v = true := by
  induction v using SymVal.ind with
  | borrowMut _ inner =>
    simp only [SymVal.mutBorrowPayloadsPlain] at h
    simpa [symValMutBorrowPayloadsNoSymB] using
      ovs_hasNoSymB_of_hasBorrows_false inner ((SymVal.hasNoLoansOrBorrows_iff inner).mp
        (SymVal.isPlain_imp_hasNoLoansOrBorrows inner h)).2
  | loanShr _ inner ih | box inner ih =>
    simpa [symValMutBorrowPayloadsNoSymB] using ih (by simpa [SymVal.mutBorrowPayloadsPlain] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.mutBorrowPayloadsPlain, List.all_eq_true, List.mem_attach, true_implies] at h
    simp only [symValMutBorrowPayloadsNoSymB, List.all_eq_true, List.mem_attach, true_implies]
    exact fun ⟨f, hf⟩ => ih f hf (h ⟨f, hf⟩)
  | _ => simp [symValMutBorrowPayloadsNoSymB]

mutual
  /-- Equivalence between `symValEntriesComplBag` and `symValErasedComplBag` when
      `symValMutBorrowPayloadsNoSymB v = true` (`[P2-1]`). -/
  theorem symValEntriesComplBag_of_mutBorrowPayloadsNoSymB (krate : Crate)
      (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (Γ_symB : SymBValEnv) :
      ∀ v : SymVal, symValMutBorrowPayloadsNoSymB v = true →
        symValEntriesComplBag krate L S γt Γ_symB v ⊣⊢@{IProp GF}
          symValErasedComplBag krate L S γt Γ_symB v
    | .borrowMut ℓ inner, h => by
      have hno : inner.hasNoSymB = true := by simpa [symValMutBorrowPayloadsNoSymB] using h
      rw [symValEntriesComplBag, symValErasedComplBag,
        symValErasedComplBagWith.eq_def, symValErasedComplBagWith.eq_def]
      dsimp only
      exact (symValErasedComplBag_of_hasNoSymB krate L S γt Γ_symB inner hno).symm
    | .box inner, h => by
      rw [symValEntriesComplBag, symValErasedComplBag,
        symValErasedComplBagWith.eq_def, symValErasedComplBagWith.eq_def]
      exact symValEntriesComplBag_of_mutBorrowPayloadsNoSymB krate L S γt Γ_symB inner
        (by simpa [symValMutBorrowPayloadsNoSymB] using h)
    | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
      have hm : ∀ f ∈ fs, symValMutBorrowPayloadsNoSymB f = true := fun f hf => by
        simp only [symValMutBorrowPayloadsNoSymB, List.all_eq_true, List.mem_attach, true_implies] at h
        exact h ⟨f, hf⟩
      rw [symValEntriesComplBag, symValErasedComplBag,
        symValErasedComplBagWith.eq_def, symValErasedComplBagWith.eq_def]
      exact symValEntriesComplBagList_of_mutBorrowPayloadsNoSymB krate L S γt Γ_symB fs hm
    | .symB _ _, _ | .bot _, _ | .loanMut _ _, _ | .ignored _, _ | .sym _ _, _
    | .loanShr _ _, _ | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _
    | .boxDerefPtr _ _, _ | .borrowShr _ _, _ | .borrowRes _ _, _ | .borrowFake _, _ => by
      rw [symValEntriesComplBag, symValErasedComplBag,
        symValErasedComplBagWith.eq_def, symValErasedComplBagWith.eq_def]
      exact .rfl
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem symValEntriesComplBagList_of_mutBorrowPayloadsNoSymB (krate : Crate)
      (L : LLBC.Loan → LLBC.Loan) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
      (Γ_symB : SymBValEnv) :
      ∀ fs : List SymVal, (∀ f ∈ fs, symValMutBorrowPayloadsNoSymB f = true) →
        symValEntriesComplBagList krate L S γt Γ_symB fs ⊣⊢@{IProp GF}
          symValErasedComplBagList krate L S γt Γ_symB fs
    | [], _ => by
      rw [symValEntriesComplBagList, symValErasedComplBagList,
        symValErasedComplBagListWith.eq_def, symValErasedComplBagListWith.eq_def]; exact .rfl
    | f :: fs, hm => by
      rw [symValEntriesComplBagList, symValErasedComplBagList,
        symValErasedComplBagListWith.eq_def, symValErasedComplBagListWith.eq_def]
      exact BI.sep_congr
        (symValEntriesComplBag_of_mutBorrowPayloadsNoSymB krate L S γt Γ_symB f (hm f (.head _)))
        (symValEntriesComplBagList_of_mutBorrowPayloadsNoSymB krate L S γt Γ_symB fs (fun x hx => hm x (.tail _ hx)))
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  private theorem ovs_ownValLoanFrac_to_symValErasedComplBag_of_noLB
      (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v.hasNoLoansOrBorrows = true →
        SymBOrigTyOk env.krate Γ_symB v τ →
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
          symValErasedComplBag env.krate L S γt Γ_symB v
    | F, .symB σ _, τ, v_llbc, _, hOrig => by
      refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ _ τ v_llbc).1.trans ?_
      iintro ⟨%e, %hget, Hval, Hinner⟩
      rw [SymBOrigTyOk] at hOrig
      have horig : e.origTy = τ := hOrig e hget
      rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [hget]; dsimp only
      isplitl [Hval]
      · rw [horig]; iapply ownValLoanFracCore_to_typedValShrTokBag; iexact Hval
      · iapply OwnSymBInner_to_symBInnerTokBag; iexact Hinner
    | F, .box inner, τ, v_llbc, hno, hOrig => by
      have hno' : inner.hasNoLoansOrBorrows = true := by
        simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hno
      have hnot : ∀ t ℓ' σ snap, SymVal.box inner ≠ .bot t ∧ SymVal.box inner ≠ .loanMut ℓ' t ∧
          SymVal.box inner ≠ .ignored t ∧ SymVal.box inner ≠ .sym σ t ∧
          SymVal.box inner ≠ .symB σ t ∧ SymVal.box inner ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box inner) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        have hOrig' : SymBOrigTyOk env.krate Γ_symB inner innerTy := by simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).1.trans ?_
          rw [symValErasedComplBag_box]
          exact ovs_ownValLoanFrac_to_symValErasedComplBag_of_noLB env L Γ Γ_symB S γt F.atInner
            inner innerTy inner_v hno' hOrig'
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | F, .tuple fs, τ, v_llbc, hno, hOrig => by
      simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
        Bool.and_eq_true, Bool.not_eq_true'] at hno
      have hm := ovsF_hasNoLoansOrBorrows_list hno.1 hno.2
      have hnot : ∀ t ℓ' σ snap, SymVal.tuple fs ≠ .bot t ∧ SymVal.tuple fs ≠ .loanMut ℓ' t ∧
          SymVal.tuple fs ≠ .ignored t ∧ SymVal.tuple fs ≠ .sym σ t ∧
          SymVal.tuple fs ≠ .symB σ t ∧ SymVal.tuple fs ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | tuple τs =>
        have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs τs := by simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
          iintro ⟨_, Hlist⟩; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]
          iapply (ovs_ownValLoanFracList_to_symValErasedComplBag_of_noLB env L Γ Γ_symB S γt F 0
            fs τs vs hm hOrig'); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          cases hst : structFieldSymTys? env.krate id rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hst]; iintro %hf; cases hf
          | some fTys =>
            have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs fTys := by
              simpa [SymBOrigTyOk, hs, hst] using hOrig
            refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).1.trans ?_
            iintro ⟨_, Hlist⟩; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]
            iapply (ovs_ownValLoanFracList_to_symValErasedComplBag_of_noLB env L Γ Γ_symB S γt F 0
              fs fTys vs hm hOrig'); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | F, .variant tyId vid disc fs, τ, v_llbc, hno, hOrig => by
      simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
        Bool.and_eq_true, Bool.not_eq_true'] at hno
      have hm := ovsF_hasNoLoansOrBorrows_list hno.1 hno.2
      have hnot : ∀ t ℓ' σ snap, SymVal.variant tyId vid disc fs ≠ .bot t ∧
          SymVal.variant tyId vid disc fs ≠ .loanMut ℓ' t ∧ SymVal.variant tyId vid disc fs ≠ .ignored t ∧
          SymVal.variant tyId vid disc fs ≠ .sym σ t ∧ SymVal.variant tyId vid disc fs ≠ .symB σ t ∧
          SymVal.variant tyId vid disc fs ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tyId vid disc fs) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          by_cases h1 : tyId = tyId'
          · by_cases h2 : disc = d'
            · subst h1 h2
              cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
              | some vTys =>
                have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs vTys := by
                  simpa [SymBOrigTyOk, hs, hen] using hOrig
                refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).1.trans ?_
                iintro ⟨_, Hlist⟩; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]
                iapply (ovs_ownValLoanFracList_to_symValErasedComplBag_of_noLB env L Γ Γ_symB S γt F 0
                  fs vTys vs hm hOrig'); iexact Hlist
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h2]; iintro %hf; cases hf
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h1]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | F, .array elemTy fs, τ, v_llbc, hno, hOrig => by
      simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
        Bool.and_eq_true, Bool.not_eq_true'] at hno
      have hm := ovsF_hasNoLoansOrBorrows_list hno.1 hno.2
      have hnot : ∀ t ℓ' σ snap, SymVal.array elemTy fs ≠ .bot t ∧
          SymVal.array elemTy fs ≠ .loanMut ℓ' t ∧ SymVal.array elemTy fs ≠ .ignored t ∧
          SymVal.array elemTy fs ≠ .sym σ t ∧ SymVal.array elemTy fs ≠ .symB σ t ∧
          SymVal.array elemTy fs ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.array elemTy fs) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | array elemTy' len =>
        have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
          simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
          iintro ⟨_, Hlist⟩; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]
          iapply (ovs_ownValLoanFracList_to_symValErasedComplBag_of_noLB env L Γ Γ_symB S γt F 0
            fs (List.replicate fs.length elemTy') vs hm hOrig'); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | F, .slice elemTy fs, τ, v_llbc, hno, hOrig => by
      simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
        Bool.and_eq_true, Bool.not_eq_true'] at hno
      have hm := ovsF_hasNoLoansOrBorrows_list hno.1 hno.2
      have hnot : ∀ t ℓ' σ snap, SymVal.slice elemTy fs ≠ .bot t ∧
          SymVal.slice elemTy fs ≠ .loanMut ℓ' t ∧ SymVal.slice elemTy fs ≠ .ignored t ∧
          SymVal.slice elemTy fs ≠ .sym σ t ∧ SymVal.slice elemTy fs ≠ .symB σ t ∧
          SymVal.slice elemTy fs ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.slice elemTy fs) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | slice elemTy' =>
        have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
          simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' fs vs).1.trans ?_
          iintro ⟨_, Hlist⟩; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]
          iapply (ovs_ownValLoanFracList_to_symValErasedComplBag_of_noLB env L Γ Γ_symB S γt F 0
            fs (List.replicate fs.length elemTy') vs hm hOrig'); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | array elemTy' len =>
        have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
          simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
          iintro ⟨_, Hlist⟩; rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]
          iapply (ovs_ownValLoanFracList_to_symValErasedComplBag_of_noLB env L Γ Γ_symB S γt F 0
            fs (List.replicate fs.length elemTy') vs hm hOrig'); iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | _, .loanMut _ _, _, _, hno, _ | _, .loanShr _ _, _, _, hno, _
    | _, .borrowMut _ _, _, _, hno, _ | _, .borrowShr _ _, _, _, hno, _
    | _, .borrowRes _ _, _, _, hno, _ | _, .borrowFake _, _, _, hno, _ => by
      simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hno
    | _, .bot _, _, _, _, _ | _, .ignored _, _, _, _, _ | _, .sym _ _, _, _, _, _
    | _, .bool _, _, _, _, _ | _, .int _ _, _, _, _, _ | _, .char _, _, _, _, _
    | _, .fnDef _, _, _, _, _ | _, .boxDerefPtr _ _, _, _, _, _ => by
      rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iintro _; itrivial
  termination_by _ v _ _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem ovs_ownValLoanFracList_to_symValErasedComplBag_of_noLB
      (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.hasNoLoansOrBorrows = true) →
        SymBOrigTyOkList env.krate Γ_symB fs τs →
        OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
          symValErasedComplBagList env.krate L S γt Γ_symB fs
    | _, _, [], _, _, _, _ => by
      rw [symValErasedComplBagList, symValErasedComplBagListWith.eq_def]; iintro _; itrivial
    | F, k, f :: fs, [], vs, _, _ => by
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs) [] vs (by simp)).1.trans ?_
      iintro %hf; cases hf
    | F, k, f :: fs, t :: ts, [], _, _ => by
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs) (t :: ts) [] (by simp)).1.trans ?_
      iintro %hf; cases hf
    | F, k, f :: fs, t :: ts, v :: vs, hm, hOrig => by
      rw [SymBOrigTyOkList] at hOrig
      refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs t ts v vs).1.trans ?_
      iintro ⟨Hhd, Htl⟩
      rw [symValErasedComplBagList_cons]
      isplitl [Hhd]
      · iapply (ovs_ownValLoanFrac_to_symValErasedComplBag_of_noLB env L Γ Γ_symB S γt (F.atIdx k)
          f t v (hm f (.head _)) hOrig.1); iexact Hhd
      · iapply (ovs_ownValLoanFracList_to_symValErasedComplBag_of_noLB env L Γ Γ_symB S γt F (k + 1)
          fs ts vs (fun g hg => hm g (.tail _ hg)) hOrig.2); iexact Htl
  termination_by _ _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem ovs_interpAbsEntriesF_projBorrows_map (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ : SymId) (ty : SymTy)
    {e : SymBValEntry} (hget : Γ_symB.get? σ = some e) :
    ∀ rs : List RegionVar,
      ([∗list] r ∈ rs, typedValShrTokBag env.krate L S γt [r] e.fracMap e.valSym e.origTy) ∗
        ([∗list] r ∈ rs, symBInnerTokBag env.krate L S γt [r] e) ⊢@{IProp GF}
        InterpAbsEntriesF env L Γ Γ_symB S γt
          (rs.map fun r => .projBorrows σ ty [r]) (List.replicate rs.length .none)
  | [] => by
    simp only [List.map_nil, List.length_nil, List.replicate_zero]
    iintro _; iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
  | r :: rs => by
    simp only [List.map_cons, List.length_cons, List.replicate_succ]
    iintro ⟨H1, H2⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H1 with ⟨Hh1, Ht1⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ H2 with ⟨Hh2, Ht2⟩
    iapply (InterpAbsEntriesF_cons ..).mpr
    isplitl [Hh1 Hh2]
    · unfold InterpAbsEntryF InterpAbsEntry; dsimp only; rw [hget]; dsimp only
      isplitr; · ipureintro; rfl
      iframe Hh1 Hh2
    · iapply (ovs_interpAbsEntriesF_projBorrows_map env L Γ Γ_symB S γt σ ty hget rs)
      iframe Ht1 Ht2

mutual
  private theorem ovs_split_valToSymB_toAbsF (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (F : BorShrFracMap) {krate : Crate} {opaqueAdts : List TypeDeclId}
      {v : SymVal} {As : List RegionAbs} (hto : ToAbs krate opaqueAdts v As)
      (τ : SymTy) (v_llbc : LLBCVal)
      (hnsb : v.hasNoSymB = true) (hnl : v.hasNoLoans = true) (hmp : v.mutBorrowPayloadsPlain = true) :
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
        ∃ fs_new : List AbsEntryFrac,
          ⌜∀ ℓ_phys : LLBC.Loan,
            valShrFracSum S.ownsSnapFn L F ℓ_phys v =
              valShrFracSum S.ownsSnapFn L F.half ℓ_phys v +
                absEntriesShrFracSum S.ownsSnapFn L (As.flatMap RegionAbs.entries) fs_new ℓ_phys⌝ ∗
          OwnValLoanFrac env L Γ Γ_symB S γt F.half v τ v_llbc ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) fs_new := by
    cases hto with
    | empty hplain =>
      simp only [List.flatMap_nil]
      rw [ovs_OwnValLoanFrac_frac_irrel_of_noLB env L Γ Γ_symB S γt F F.half _ τ v_llbc hplain]
      iintro H
      iexists []
      isplitr
      · ipureintro; intro ℓ_phys
        simp [valShrFracSum_zero_of_noLB S.ownsSnapFn L ℓ_phys _ _ hplain, Rat.add_zero]
      isplitl [H]; · iexact H
      iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    | borrowFake ty_b =>
      simp only [List.flatMap_nil]
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowFake ty_b ≠ .bot t ∧ SymVal.borrowFake ty_b ≠ .loanMut ℓ' t ∧
          SymVal.borrowFake ty_b ≠ .ignored t ∧ SymVal.borrowFake ty_b ≠ .sym σ t ∧
          SymVal.borrowFake ty_b ≠ .symB σ t ∧ SymVal.borrowFake ty_b ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowFake ty_b) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        iintro H
        icases (OwnValLoanFrac_borrowFake_iff env L Γ Γ_symB S γt F ty_b ρ innerTy k v_llbc).1 $$ H with
          ⟨%ℓ_f, %p_f, %hv, #Haddr⟩
        iexists []
        isplitr
        · ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def, valShrFracSum.eq_def]; simp [Rat.add_zero]
        isplitl []
        · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.borrowFake ty_b) v_llbc hnot τ).2
          rw [hs]
          iapply (OwnValLoanFrac_borrowFake_iff env L Γ Γ_symB S γt F.half ty_b ρ innerTy k v_llbc).2
          iexists ℓ_f, p_f; isplitr; · { ipureintro; exact hv }; iexact Haddr
        · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | sharedLoan _ _ _ _ _ => simp [SymVal.hasNoLoans, SymVal.hasLoans] at hnl
    | mutLoan _ _ _ _ _ => simp [SymVal.hasNoLoans, SymVal.hasLoans] at hnl
    | symB _ _ _ _ _ _ => simp [SymVal.hasNoSymB] at hnsb
    | sharedBorrow aid regions ℓ ty_b _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowShr ℓ ty_b ≠ .bot t ∧ SymVal.borrowShr ℓ ty_b ≠ .loanMut ℓ' t ∧
          SymVal.borrowShr ℓ ty_b ≠ .ignored t ∧ SymVal.borrowShr ℓ ty_b ≠ .sym σ t ∧
          SymVal.borrowShr ℓ ty_b ≠ .symB σ t ∧ SymVal.borrowShr ℓ ty_b ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowShr ℓ ty_b) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Mut => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Shared =>
          cases hp : S.get? (L ℓ) with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hp]; iintro %hf; cases hf
          | some pin =>
            refine (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F ℓ ty_b ρ innerTy v_llbc hp).1.trans ?_
            iintro ⟨%ℓ_w, %q, %⟨hv, hq⟩, Hdisj, Htok⟩
            icases (pin.tokOf_half γt q (L ℓ)).1 $$ Htok with ⟨H1, H2⟩
            have hqh : F.half.get? [] ℓ = some q.half := by simp [BorShrFracMap.half, hq]
            iexists [.shr q.half]
            isplitr
            · ipureintro; intro ℓ_phys
              simp only [valShrFracSum, absEntriesShrFracSum_cons, absEntryFracVal, absEntriesShrFracSum_nil,
                Rat.add_zero]
              rw [hq, hqh]
              split
              · simp only [optQpVal_some, Qp.half]; grind
              · exact (Rat.add_zero 0).symm
            isplitl [Hdisj H1]
            · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.borrowShr ℓ ty_b) v_llbc hnot τ).2
              rw [hs]
              iapply (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F.half ℓ ty_b ρ innerTy v_llbc hp).2
              iexists ℓ_w, q.half
              isplitr; · ipureintro; exact ⟨hv, hqh⟩
              isplitl [Hdisj]; · iexact Hdisj
              iexact H1
            · iapply (InterpAbsEntriesF_cons ..).mpr
              isplitl [H2]
              · unfold InterpAbsEntryF; dsimp only; rw [hp]; iexact H2
              · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @box v_in As_in hinner =>
      have hnot : ∀ t ℓ' σ snap, SymVal.box v_in ≠ .bot t ∧ SymVal.box v_in ≠ .loanMut ℓ' t ∧
          SymVal.box v_in ≠ .ignored t ∧ SymVal.box v_in ≠ .sym σ t ∧
          SymVal.box v_in ≠ .symB σ t ∧ SymVal.box v_in ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box v_in) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F v_in innerTy p_heap inner_v).1.trans ?_
          icases (ovs_split_valToSymB_toAbsF env L Γ Γ_symB S γt F.atInner hinner innerTy inner_v
            (by simpa [SymVal.hasNoSymB] using hnsb)
            (by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hnl)
            (by simpa [SymVal.mutBorrowPayloadsPlain] using hmp)) with Hstep
          iintro Hbox
          icases Hstep $$ Hbox with ⟨%fs_new, %hsum, Hin', Habs⟩
          iexists fs_new
          isplitr
          · ipureintro; intro ℓ_phys
            rw [valShrFracSum.eq_def, valShrFracSum.eq_def (F := F.half)]
            simpa [BorShrFracMap.half_atInner] using hsum ℓ_phys
          isplitl [Hin']
          · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.box v_in) (.box p_heap inner_v) hnot τ).2
            rw [hs]
            iapply (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F.half v_in innerTy p_heap inner_v).2
            irevert Hin'
            rw [BorShrFracMap.half_atInner]
            iintro Hin'
            iexact Hin'
          · iexact Habs
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @mutBorrow ℓ v_in As_in aid regions ty_in hinner _ _ _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hplain : v_in.isPlain = true := by simpa [SymVal.mutBorrowPayloadsPlain] using hmp
      have hnolb : v_in.hasNoLoansOrBorrows = true := SymVal.isPlain_imp_hasNoLoansOrBorrows v_in hplain
      have hnil : As_in.flatMap RegionAbs.entries = [] := ovs_toAbs_flatMap_nil_of_noLB hinner hnolb
      rw [hnil]
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowMut ℓ v_in ≠ .bot t ∧ SymVal.borrowMut ℓ v_in ≠ .loanMut ℓ' t ∧
          SymVal.borrowMut ℓ v_in ≠ .ignored t ∧ SymVal.borrowMut ℓ v_in ≠ .sym σ t ∧
          SymVal.borrowMut ℓ v_in ≠ .symB σ t ∧ SymVal.borrowMut ℓ v_in ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Mut =>
          have hirr := ovs_OwnValLoanFrac_frac_irrel_of_noLB env L Γ Γ_symB S γt F.atInner F.half.atInner v_in innerTy
          have hsum_mut : ∀ ℓ_phys, valShrFracSum S.ownsSnapFn L F ℓ_phys (.borrowMut ℓ v_in) =
              valShrFracSum S.ownsSnapFn L F.half ℓ_phys (.borrowMut ℓ v_in) +
                absEntriesShrFracSum S.ownsSnapFn L [.borrowMut ℓ (.ignored ty_in)] [.none] ℓ_phys := by
            intro ℓ_phys
            simp only [valShrFracSum, valShrFracSum_zero_of_noLB S.ownsSnapFn L ℓ_phys _ v_in hnolb,
              absEntriesShrFracSum_cons, absEntryFracVal, absEntriesShrFracSum_nil]; grind
          cases hsz : isUnsizedTarget env innerTy with
          | false =>
            iintro H
            iexists [.none]
            isplitr; · ipureintro; exact hsum_mut
            isplitl [H]
            · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.borrowMut ℓ v_in) v_llbc hnot τ).2
              rw [hs]
              icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ v_in ρ innerTy v_llbc hsz).1 $$ H with
                ⟨%v_in_v, %hv, Hin⟩
              iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F.half ℓ v_in ρ innerTy v_llbc hsz).2
              iexists v_in_v; isplitr; · { ipureintro; exact hv }
              rw [← hirr v_in_v hnolb]; iexact Hin
            · iapply (InterpAbsEntriesF_cons ..).mpr
              isplitl []
              · unfold InterpAbsEntryF; dsimp only; ipureintro; rfl
              · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
          | true =>
            cases hsem : env.resolveSem? innerTy with
            | none =>
              unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hsz, hsem]; iintro %hf; cases hf
            | some I =>
              have huns' : I.resolvedTy.pointee.layout.isSized = false := by
                simp [isUnsizedTarget, hsem] at hsz; exact hsz
              iintro H
              iexists [.none]
              isplitr; · ipureintro; exact hsum_mut
              isplitl [H]
              · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.borrowMut ℓ v_in) v_llbc hnot τ).2
                rw [hs]
                icases (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ v_in ρ innerTy v_llbc hsem huns').1 $$ H with
                  ⟨%ℓ_w, %p', %v_in_v, %hv, #Ha, Hdisj, Hpl, Hin⟩
                iapply (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F.half ℓ v_in ρ innerTy v_llbc hsem huns').2
                iexists ℓ_w, p', v_in_v; isplitr; · { ipureintro; exact hv }; isplitr; · iexact Ha
                isplitl [Hdisj]; · iexact Hdisj
                isplitl [Hpl]; · iexact Hpl
                rw [← hirr v_in_v hnolb]; iexact Hin
              · iapply (InterpAbsEntriesF_cons ..).mpr
                isplitl []
                · unfold InterpAbsEntryF; ipureintro; rfl
                · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @container _ fs _ hfs hinner =>
      have hnot : ∀ t ℓ' σ snap, v ≠ .bot t ∧ v ≠ .loanMut ℓ' t ∧ v ≠ .ignored t ∧
          v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ' snap := by
        rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F v v_llbc hnot τ).1.trans ?_
      have hm_nsb : ∀ f ∈ fs, f.hasNoSymB = true := by
        rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hnsb)
      have hm_nl : ∀ f ∈ fs, f.hasNoLoans = true := by
        rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact fun f hf => by simp [SymVal.hasNoLoans, ovs_hasLoans_false_list_mem (by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hnl) f hf]
      have hm_mp : ∀ f ∈ fs, f.mutBorrowPayloadsPlain = true := by
        rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact fun f hf => by
            simp only [SymVal.mutBorrowPayloadsPlain, List.all_eq_true, List.mem_attach, true_implies] at hmp
            exact hmp ⟨f, hf⟩
      rcases hfs with rfl | ⟨tid, vid, disc, rfl⟩ | ⟨elemTy, rfl⟩ | ⟨elemTy, rfl⟩
      · cases hs : ovsStripPatterns τ with
        | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
        | tuple τs =>
          cases v_llbc with
          | tuple vs =>
            refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
            iintro ⟨%hl, Hlist⟩
            icases (ovs_splitList_valToSymB_toAbsF env L Γ Γ_symB S γt F 0 hinner τs vs hm_nsb hm_nl hm_mp) $$ Hlist with
              ⟨%qs_new, %hsum, Hlist', Habs⟩
            iexists qs_new
            isplitr
            · ipureintro; intro ℓ_phys
              simpa [valShrFracSum] using hsum ℓ_phys
            isplitl [Hlist']
            · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.tuple fs) (.tuple vs) hnot τ).2
              rw [hs]
              iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F.half fs τs vs).2
              isplitr; · { ipureintro; exact hl }; iexact Hlist'
            · iexact Habs
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | adt id rs ts cs trs =>
          cases v_llbc with
          | tuple vs =>
            cases hst : structFieldSymTys? env.krate id rs ts cs trs with
            | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; cases hf
            | some fTys =>
              refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).1.trans ?_
              iintro ⟨%hl, Hlist⟩
              icases (ovs_splitList_valToSymB_toAbsF env L Γ Γ_symB S γt F 0 hinner fTys vs hm_nsb hm_nl hm_mp) $$ Hlist with
                ⟨%qs_new, %hsum, Hlist', Habs⟩
              iexists qs_new
              isplitr
              · ipureintro; intro ℓ_phys
                simpa [valShrFracSum] using hsum ℓ_phys
              isplitl [Hlist']
              · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.tuple fs) (.tuple vs) hnot τ).2
                rw [hs]
                iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F.half fs id rs ts cs trs vs hst).2
                isplitr; · { ipureintro; exact hl }; iexact Hlist'
              · iexact Habs
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      · cases hs : ovsStripPatterns τ with
        | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
        | adt tyId' rs ts cs trs =>
          cases v_llbc with
          | variant d' vs =>
            by_cases h1 : tid = tyId'
            · by_cases h2 : disc = d'
              · subst h1 h2
                cases hen : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
                | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
                | some vTys =>
                  refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc fs rs ts cs trs vs hen).1.trans ?_
                  iintro ⟨%hl, Hlist⟩
                  icases (ovs_splitList_valToSymB_toAbsF env L Γ Γ_symB S γt F 0 hinner vTys vs hm_nsb hm_nl hm_mp) $$ Hlist with
                    ⟨%qs_new, %hsum, Hlist', Habs⟩
                  iexists qs_new
                  isplitr
                  · ipureintro; intro ℓ_phys
                    simpa [valShrFracSum] using hsum ℓ_phys
                  isplitl [Hlist']
                  · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.variant tid vid disc fs) (.variant disc vs) hnot τ).2
                    rw [hs]
                    iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F.half tid vid disc fs rs ts cs trs vs hen).2
                    isplitr; · { ipureintro; exact hl }; iexact Hlist'
                  · iexact Habs
              · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h2]; iintro %hf; cases hf
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h1]; iintro %hf; cases hf
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      · cases hs : ovsStripPatterns τ with
        | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
        | array elemTy' len =>
          cases v_llbc with
          | array vs =>
            refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
            iintro ⟨%hl, Hlist⟩
            icases (ovs_splitList_valToSymB_toAbsF env L Γ Γ_symB S γt F 0 hinner (List.replicate fs.length elemTy') vs hm_nsb hm_nl hm_mp) $$ Hlist with
              ⟨%qs_new, %hsum, Hlist', Habs⟩
            iexists qs_new
            isplitr
            · ipureintro; intro ℓ_phys
              simpa [valShrFracSum] using hsum ℓ_phys
            isplitl [Hlist']
            · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.array elemTy fs) (.array vs) hnot τ).2
              rw [hs]
              iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F.half elemTy elemTy' fs len vs).2
              isplitr; · { ipureintro; exact hl }; iexact Hlist'
            · iexact Habs
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      · cases hs : ovsStripPatterns τ with
        | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
        | slice elemTy' =>
          cases v_llbc with
          | slice vs =>
            refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' fs vs).1.trans ?_
            iintro ⟨%hl, Hlist⟩
            icases (ovs_splitList_valToSymB_toAbsF env L Γ Γ_symB S γt F 0 hinner (List.replicate fs.length elemTy') vs hm_nsb hm_nl hm_mp) $$ Hlist with
              ⟨%qs_new, %hsum, Hlist', Habs⟩
            iexists qs_new
            isplitr
            · ipureintro; intro ℓ_phys
              simpa [valShrFracSum] using hsum ℓ_phys
            isplitl [Hlist']
            · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.slice elemTy fs) (.slice vs) hnot τ).2
              rw [hs]
              iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F.half elemTy elemTy' fs vs).2
              isplitr; · { ipureintro; exact hl }; iexact Hlist'
            · iexact Habs
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | array elemTy' len =>
          cases v_llbc with
          | array vs =>
            refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
            iintro ⟨%hl, Hlist⟩
            icases (ovs_splitList_valToSymB_toAbsF env L Γ Γ_symB S γt F 0 hinner (List.replicate fs.length elemTy') vs hm_nsb hm_nl hm_mp) $$ Hlist with
              ⟨%qs_new, %hsum, Hlist', Habs⟩
            iexists qs_new
            isplitr
            · ipureintro; intro ℓ_phys
              simpa [valShrFracSum] using hsum ℓ_phys
            isplitl [Hlist']
            · iapply (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half (.slice elemTy fs) (.array vs) hnot τ).2
              rw [hs]
              iapply (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F.half elemTy elemTy' fs len vs).2
              isplitr; · { ipureintro; exact hl }; iexact Hlist'
            · iexact Habs
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

  private theorem ovs_splitList_valToSymB_toAbsF (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (k : Nat)
      {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fs : List SymVal} {As : List RegionAbs} (hto : ToAbsList krate opaqueAdts fs As)
      (τs : List SymTy) (vs : List LLBCVal)
      (hnsb : ∀ f ∈ fs, f.hasNoSymB = true) (hnl : ∀ f ∈ fs, f.hasNoLoans = true)
      (hmp : ∀ f ∈ fs, f.mutBorrowPayloadsPlain = true) :
      OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
        ∃ fs_new : List AbsEntryFrac,
          ⌜∀ ℓ_phys : LLBC.Loan,
            valShrFracSumList S.ownsSnapFn L F ℓ_phys k fs =
              valShrFracSumList S.ownsSnapFn L F.half ℓ_phys k fs +
                absEntriesShrFracSum S.ownsSnapFn L (As.flatMap RegionAbs.entries) fs_new ℓ_phys⌝ ∗
          OwnValLoanFracList env L Γ Γ_symB S γt F.half k fs τs vs ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) fs_new := by
    cases hto with
    | nil =>
      cases τs with
      | cons _ _ =>
        refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] _ _ (by simp)).1.trans ?_
        iintro %hf; cases hf
      | nil =>
        cases vs with
        | cons _ _ =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] [] _ (by simp)).1.trans ?_
          iintro %hf; cases hf
        | nil =>
          simp only [List.flatMap_nil]
          refine (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F k).1.trans ?_
          iintro _
          iexists []
          isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def]; simp [Rat.add_zero]
          isplitl []
          · iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F.half k).2; itrivial
          · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
    | @cons f fs' As₁ As₂ hd tl _ =>
      cases τs with
      | nil =>
        refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs') [] vs (by simp)).1.trans ?_
        iintro %hf; cases hf
      | cons t ts =>
        cases vs with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs') (t :: ts) [] (by simp)).1.trans ?_
          iintro %hf; cases hf
        | cons v vs' =>
          simp only [List.flatMap_append]
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').1.trans ?_
          iintro ⟨Hhd, Htl⟩
          icases (ovs_split_valToSymB_toAbsF env L Γ Γ_symB S γt (F.atIdx k) hd t v
            (hnsb f (.head _)) (hnl f (.head _)) (hmp f (.head _))) $$ Hhd with
            ⟨%fs1, %hsum1, Hhd', Habs1⟩
          icases (ovs_splitList_valToSymB_toAbsF env L Γ Γ_symB S γt F (k + 1) tl ts vs'
            (fun g hg => hnsb g (.tail _ hg)) (fun g hg => hnl g (.tail _ hg)) (fun g hg => hmp g (.tail _ hg))) $$ Htl with
            ⟨%fs2, %hsum2, Htl', Habs2⟩
          ihave %hlen1 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt
            (As₁.flatMap RegionAbs.entries) fs1 $$ Habs1
          iexists (fs1 ++ fs2)
          isplitr
          · ipureintro; intro ℓ_phys
            rw [valShrFracSumList.eq_def, valShrFracSumList.eq_def (F := F.half)]
            rw [absEntriesShrFracSum_append S.ownsSnapFn L _ _ _ _ ℓ_phys hlen1]
            have h1 := hsum1 ℓ_phys
            have h2 := hsum2 ℓ_phys
            rw [BorShrFracMap.half_atIdx] at h1
            dsimp only
            rw [h1, h2]; grind
          isplitl [Hhd' Htl']
          · iapply (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F.half k f fs' t ts v vs').2
            rw [BorShrFracMap.half_atIdx]; iframe Hhd' Htl'
          · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt _ _ fs1 fs2 hlen1).mpr
            iframe Habs1 Habs2
end

/-- Fraction-conserving `StateRelStepRel.valToSymB` (`[P1-1]`): splits `F ↦ F.half + fs_new`
    with explicit `Rat` conservation `valShrFracSum S.ownsSnapFn L F = valShrFracSum S.ownsSnapFn L F.half + absEntriesShrFracSum S.ownsSnapFn L _ fs_new`. -/
theorem OwnValLoanFrac_valToSymB_toAbsF (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (v : SymVal) (σ : SymId) (τ_b ty : SymTy)
    (v_llbc : LLBCVal) {krate : Crate} {opaqueAdts : List TypeDeclId} {As : List RegionAbs}
    (hnoSymB : v.hasNoSymB = true) (hnoLoans : v.hasNoLoans = true)
    (hcanMove : v.canMove = true) (hmutPlain : v.mutBorrowPayloadsPlain = true)
    (hto : ToAbs krate opaqueAdts v As) :
    let hnl_false : v.hasLoans = false := by simpa [SymVal.hasNoLoans] using hnoLoans
    let Γ_symB' := Γ_symB.insert σ ⟨v, ty, F.half, hnoSymB, hnl_false, hcanMove, .none⟩
    OwnValLoanFrac env L Γ Γ_symB S γt F v ty v_llbc ⊢@{IProp GF}
      ∃ fs_new : List AbsEntryFrac,
        ⌜∀ ℓ_phys : LLBC.Loan,
          valShrFracSum S.ownsSnapFn L F ℓ_phys v =
            valShrFracSum S.ownsSnapFn L F.half ℓ_phys v +
              absEntriesShrFracSum S.ownsSnapFn L (As.flatMap RegionAbs.entries) fs_new ℓ_phys⌝ ∗
        OwnValLoanFrac env L Γ Γ_symB' S γt F' (.symB σ τ_b) ty v_llbc ∗
        InterpAbsEntriesF env L Γ Γ_symB' S γt (As.flatMap RegionAbs.entries) fs_new := by
  intro hnl_false Γ_symB'
  refine (ovs_split_valToSymB_toAbsF env L Γ Γ_symB S γt F hto ty v_llbc hnoSymB hnoLoans hmutPlain).trans ?_
  iintro ⟨%fs_new, %hsum, Hv, Habs⟩
  iexists fs_new
  isplitr; · ipureintro; exact hsum
  isplitl [Hv]
  · iapply (OwnValLoanFrac_valToSymB env L Γ Γ_symB S γt F.half F' v σ τ_b ty v_llbc hnoSymB hnl_false hcanMove)
    iexact Hv
  · iapply (InterpAbsEntriesF_congr_ctx env γt fs_new
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun e he σ' hs' => by
        simp [ovs_toAbs_noSymB_entries hto hnoSymB e he σ'] at hs')
      (fun e he σ' _ hs' _ => by
        simp [ovs_toAbs_noSymB_entries hto hnoSymB e he σ'] at hs')
      (fun _ _ _ _ => rfl)).mpr
    iexact Habs

theorem ovs_OwnValLoanFrac_to_borrowShr_entryF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (ty : SymTy) (τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty) τ v_llbc ⊢@{IProp GF}
      ∃ q : Qp,
        ⌜F.get? [] ℓ = some q⌝ ∗
        InterpAbsEntryF env L Γ Γ_symB S γt (.borrowShr ℓ ty) (.shr q) := by
  have hnot : ∀ t ℓ' σ snap, SymVal.borrowShr ℓ ty ≠ .bot t ∧ SymVal.borrowShr ℓ ty ≠ .loanMut ℓ' t ∧
      SymVal.borrowShr ℓ ty ≠ .ignored t ∧ SymVal.borrowShr ℓ ty ≠ .sym σ t ∧
      SymVal.borrowShr ℓ ty ≠ .symB σ t ∧ SymVal.borrowShr ℓ ty ≠ .loanShr ℓ' snap :=
    fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowShr ℓ ty) v_llbc hnot τ).1.trans ?_
  cases hs : ovsStripPatterns τ with
  | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
  | ref ρ innerTy k =>
    cases k with
    | Mut => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | Shared =>
      cases hp : S.get? (L ℓ) with
      | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hp]; iintro %hf; cases hf
      | some pin =>
        refine (OwnValLoanFrac_borrowShr_tokOf env L Γ Γ_symB S γt F ℓ ty ρ innerTy v_llbc hp).trans ?_
        iintro ⟨%ℓ_w, %q, %⟨_, hq⟩, Htok⟩
        iexists q
        isplitr; · ipureintro; exact hq
        unfold InterpAbsEntryF; dsimp only; rw [hp]; iexact Htok
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

theorem ovs_OwnValLoanFrac_to_loanShr_entryF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (snap : SymVal) (τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.loanShr ℓ snap) τ v_llbc ⊢@{IProp GF}
      ∃ f : AbsEntryFrac,
        ⌜∀ ℓ_phys : LLBC.Loan,
          absEntryFracVal S.ownsSnapFn L ℓ_phys (.loanShr ℓ snap) f =
            valShrFracSum S.ownsSnapFn L F ℓ_phys (.loanShr ℓ snap)⌝ ∗
        InterpAbsEntryF env L Γ Γ_symB S γt (.loanShr ℓ snap) f := by
  cases hp : S.get? (L ℓ) with
  | none =>
    refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp).1.trans ?_
    iintro ⟨%u_s, _, Hs⟩
    iexists (.sub F.atInner)
    isplitr
    · ipureintro; intro ℓ_phys
      dsimp only [absEntryFracVal]; rw [valShrFracSum.eq_def (v := .loanShr ℓ snap)]
    · unfold InterpAbsEntryF; dsimp only; rw [hp]; iexists τ, u_s; iexact Hs
  | some pin =>
    cases hos : pin.ownsSnap with
    | true =>
      iintro _
      iexists .none
      isplitr
      · ipureintro; intro ℓ_phys
        have ho : S.ownsSnapFn (L ℓ) = true := by simp [ShrLoanPin.ownsSnapFn, hp, hos]
        dsimp only [absEntryFracVal]; rw [valShrFracSum.eq_def (v := .loanShr ℓ snap)]
        simp [ho]
      · unfold InterpAbsEntryF; dsimp only; rw [hp]; dsimp only; simp only [hos, ↓reduceIte]; ipureintro; trivial
    | false =>
      refine (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).1.trans ?_
      iintro ⟨_, Hs⟩
      iexists (.sub F.atInner)
      isplitr
      · ipureintro; intro ℓ_phys
        dsimp only [absEntryFracVal]; rw [valShrFracSum.eq_def (v := .loanShr ℓ snap)]
      · unfold InterpAbsEntryF; dsimp only; rw [hp]; dsimp only
        simp only [hos, Bool.false_eq_true, ↓reduceIte]; iexists τ; iexact Hs

theorem ovs_OwnValLoanFrac_to_borrowMut_entryF (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (val : SymVal) (τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ val) τ v_llbc ⊢@{IProp GF}
      ∃ f : AbsEntryFrac,
        ⌜∀ ℓ_phys : LLBC.Loan,
          absEntryFracVal S.ownsSnapFn L ℓ_phys (.borrowMut ℓ val) f =
            valShrFracSum S.ownsSnapFn L F ℓ_phys (.borrowMut ℓ val)⌝ ∗
        InterpAbsEntryF env L Γ Γ_symB S γt (.borrowMut ℓ val) f := by
  have hnot : ∀ t ℓ' σ snap, SymVal.borrowMut ℓ val ≠ .bot t ∧ SymVal.borrowMut ℓ val ≠ .loanMut ℓ' t ∧
      SymVal.borrowMut ℓ val ≠ .ignored t ∧ SymVal.borrowMut ℓ val ≠ .sym σ t ∧
      SymVal.borrowMut ℓ val ≠ .symB σ t ∧ SymVal.borrowMut ℓ val ≠ .loanShr ℓ' snap :=
    fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowMut ℓ val) v_llbc hnot τ).1.trans ?_
  by_cases hig : ∃ t, val = .ignored t
  · obtain ⟨t, rfl⟩ := hig
    iintro _; iexists .none
    isplitr
    · ipureintro; intro ℓ_phys
      dsimp only [absEntryFracVal]
      rw [valShrFracSum.eq_def (v := .borrowMut ℓ (.ignored t))]; dsimp only
      rw [valShrFracSum.eq_def]
    · unfold InterpAbsEntryF; ipureintro; rfl
  · have hne : ∀ t, val ≠ .ignored t := fun t h => hig ⟨t, h⟩
    have hsub : InterpAbsEntryF env L Γ Γ_symB S γt (.borrowMut ℓ val) (.sub F.atInner) =
        iprop(∃ (τ_v : SymTy) (v_llbc : LLBCVal),
          OwnValLoanFrac env L Γ Γ_symB S γt F.atInner val τ_v v_llbc) := by
      cases val <;> try rfl
      exact absurd rfl (hne _)
    have hsum : ∀ ℓ_phys : LLBC.Loan,
        absEntryFracVal S.ownsSnapFn L ℓ_phys (.borrowMut ℓ val) (.sub F.atInner) =
          valShrFracSum S.ownsSnapFn L F ℓ_phys (.borrowMut ℓ val) := by
      intro ℓ_phys
      have h1 : absEntryFracVal S.ownsSnapFn L ℓ_phys (.borrowMut ℓ val) (.sub F.atInner) =
          valShrFracSum S.ownsSnapFn L F.atInner ℓ_phys val := by
        cases val <;> try rfl
        exact absurd rfl (hne _)
      rw [h1, valShrFracSum.eq_def (v := .borrowMut ℓ val)]
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | ref ρ innerTy k =>
      cases k with
      | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | Mut =>
        refine (ovs_OwnValLoanFrac_borrowMut_inner env L Γ Γ_symB S γt F ℓ val ρ innerTy v_llbc).trans ?_
        iintro ⟨%v_in, Hin⟩
        iexists (.sub F.atInner)
        isplitr; · ipureintro; exact hsum
        rw [hsub]; iexists innerTy, v_in; iexact Hin
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

mutual
  /-- Explicit-fraction `OwnValLoanFrac_valToAbsEntries` (`[P1-1]`, `[P2-1]`): converts `OwnValLoanFrac`
      into `InterpAbsEntriesF` when `valToAbsEntries? v = some es`, conserving `valShrFracSum S.ownsSnapFn`
      and preserving `.erased`-region `.symB` tokens inside `symValEntriesComplBag` (without requiring
      `hnoIn` or `symValMutBorrowPayloadsNoSymB v = true`). -/
  theorem OwnValLoanFrac_valToAbsEntriesF (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (F : BorShrFracMap) :
      ∀ (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal) (es : List AbsProjEntry),
        SymBOrigTyOk env.krate Γ_symB v τ →
        valToAbsEntries? v = some es →
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
          ∃ fs : List AbsEntryFrac,
            ⌜∀ ℓ_phys : LLBC.Loan,
              absEntriesShrFracSum S.ownsSnapFn L es fs ℓ_phys =
                valShrFracSum S.ownsSnapFn L F ℓ_phys v⌝ ∗
            InterpAbsEntriesF env L Γ Γ_symB S γt es fs ∗
            symValEntriesComplBag env.krate L S γt Γ_symB v
    | .bool _, _, _, es, _, hve | .int _ _, _, _, es, _, hve | .char _, _, _, es, _, hve
    | .fnDef _, _, _, es, _, hve | .boxDerefPtr _ _, _, _, es, _, hve | .bot _, _, _, es, _, hve
    | .sym _ _, _, _, es, _, hve | .ignored _, _, _, es, _, hve | .borrowFake _, _, _, es, _, hve => by
      simp only [valToAbsEntries?, Option.some.injEq] at hve; subst hve
      iintro _; iexists []
      isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def]; rfl
      isplitl []
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | .loanMut ℓ ty, _, _, es, _, hve => by
      simp only [valToAbsEntries?, Option.some.injEq] at hve; subst hve
      iintro _; iexists [.none]
      isplitr
      · ipureintro; intro ℓ_phys
        rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, valShrFracSum.eq_def (v := .loanMut ℓ ty)]
        dsimp only [absEntryFracVal]; exact Rat.add_zero 0
      isplitl []
      · iapply (InterpAbsEntriesF_cons ..).mpr
        isplitl []
        · unfold InterpAbsEntryF InterpAbsEntry; isplitr; · { ipureintro; rfl }; · itrivial
        · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | .borrowMut ℓ val, τ, v_llbc, es, _, hve => by
      simp only [valToAbsEntries?, Option.some.injEq] at hve; subst hve
      refine (ovs_OwnValLoanFrac_to_borrowMut_entryF env L Γ Γ_symB S γt F ℓ val τ v_llbc).trans ?_
      iintro ⟨%f, %hsum, Hf⟩
      iexists [f]
      isplitr; · ipureintro; intro ℓ_phys; rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, hsum ℓ_phys, Rat.add_zero]
      isplitl [Hf]
      · iapply (InterpAbsEntriesF_cons ..).mpr
        isplitl [Hf]; · iexact Hf
        iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]
        simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    | .loanShr ℓ snap, τ, v_llbc, es, _, hve => by
      simp only [valToAbsEntries?, Option.some.injEq] at hve; subst hve
      refine (ovs_OwnValLoanFrac_to_loanShr_entryF env L Γ Γ_symB S γt F ℓ snap τ v_llbc).trans ?_
      iintro ⟨%f, %hsum, Hf⟩
      iexists [f]
      isplitr; · ipureintro; intro ℓ_phys; rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, hsum ℓ_phys, Rat.add_zero]
      isplitl [Hf]
      · iapply (InterpAbsEntriesF_cons ..).mpr
        isplitl [Hf]; · iexact Hf
        iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | .borrowShr ℓ ty, τ, v_llbc, es, _, hve => by
      simp only [valToAbsEntries?, Option.some.injEq] at hve; subst hve
      refine (ovs_OwnValLoanFrac_to_borrowShr_entryF env L Γ Γ_symB S γt F ℓ ty τ v_llbc).trans ?_
      iintro ⟨%q, %hq, Hf⟩
      iexists [.shr q]
      isplitr; · ipureintro; intro ℓ_phys; simp [absEntriesShrFracSum_cons, absEntryFracVal, valShrFracSum, hq, Rat.add_zero]
      isplitl [Hf]
      · iapply (InterpAbsEntriesF_cons ..).mpr
        isplitl [Hf]; · iexact Hf
        iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | .symB σ ty, τ, v_llbc, es, hOrig, hve => by
      simp only [valToAbsEntries?] at hve
      split at hve
      · simp only [Option.some.injEq] at hve; subst hve
        refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ ty τ v_llbc).1.trans ?_
        iintro ⟨%e, %hget, Hval, Hinner⟩
        rw [SymBOrigTyOk] at hOrig
        have horig : e.origTy = τ := hOrig e hget
        iexists []
        isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def]; rfl
        isplitl []
        · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [hget]; dsimp only
          isplitl [Hval]
          · rw [horig]; iapply ownValLoanFracCore_to_typedValShrTokBag; iexact Hval
          · iapply OwnSymBInner_to_symBInnerTokBag; iexact Hinner
      · simp only [Option.some.injEq] at hve; subst hve
        refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ ty τ v_llbc).1.trans ?_
        iintro ⟨%e, %hget, Hval, Hinner⟩
        rw [SymBOrigTyOk] at hOrig
        have horig : e.origTy = τ := hOrig e hget
        have hdisj : [RegionVar.erased].Disjoint (ty.allRegions.eraseDups.filter (· != .erased)) := by
          intro r hr1 hr2
          simp only [List.mem_singleton] at hr1; subst hr1
          simp only [List.mem_filter, bne_iff_ne, ne_eq, not_true_eq_false] at hr2
          exact hr2.2
        iexists [.none]
        isplitr
        · ipureintro; intro ℓ_phys
          rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, valShrFracSum.eq_def (v := .symB σ ty)]
          dsimp only [absEntryFracVal]; exact Rat.add_zero 0
        icases (typedValShrTokBag_split_append env.krate L S γt hdisj e.fracMap e.valSym e.origTy).1 $$
          [Hval] with ⟨Hcomp_v, Hproj_v⟩
        · rw [horig]; iapply ownValLoanFracCore_to_typedValShrTokBag; iexact Hval
        icases (symBInnerTokBag_split_append env.krate L S γt hdisj e).1 $$ [Hinner] with ⟨Hcomp_i, Hproj_i⟩
        · iapply OwnSymBInner_to_symBInnerTokBag; iexact Hinner
        isplitl [Hproj_v Hproj_i]
        · iapply (InterpAbsEntriesF_cons ..).mpr
          isplitl [Hproj_v Hproj_i]
          · unfold InterpAbsEntryF InterpAbsEntry; dsimp only; rw [hget]; dsimp only
            isplitr; · ipureintro; rfl
            iframe Hproj_v Hproj_i
          · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
        · rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [hget]; dsimp only
          iframe Hcomp_v Hcomp_i
    | .borrowRes _ _, _, _, _, _, hve => by simp [valToAbsEntries?] at hve
    | .box inner, τ, v_llbc, es, hOrig, hve => by
      simp only [valToAbsEntries?] at hve
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box inner) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        have hOrig' : SymBOrigTyOk env.krate Γ_symB inner innerTy := by simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).1.trans ?_
          refine (OwnValLoanFrac_valToAbsEntriesF env L Γ Γ_symB S γt F.atInner inner innerTy inner_v es
            hOrig' hve).trans ?_
          iintro ⟨%fs, %hsum, Habs, Hc⟩; iexists fs
          isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def]; exact hsum ℓ_phys
          isplitl [Habs]; · iexact Habs
          rw [symValEntriesComplBag, symValErasedComplBagWith_box]; iexact Hc
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .tuple fs, τ, v_llbc, es, hOrig, hve => by
      simp only [valToAbsEntries?] at hve
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | tuple τs =>
        have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs τs := by simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (ovs_OwnValLoanFracList_valToAbsEntriesF env L Γ Γ_symB S γt F 0 fs τs vs es hOrig' hve) $$
            Hlist with ⟨%fs_ab, %hsum, Habs, Hc⟩
          iexists fs_ab
          isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def]; exact hsum ℓ_phys
          isplitl [Habs]; · iexact Habs
          rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          cases hst : structFieldSymTys? env.krate id rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; cases hf
          | some fTys =>
            have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs fTys := by simpa [SymBOrigTyOk, hs, hst] using hOrig
            refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).1.trans ?_
            iintro ⟨_, Hlist⟩
            icases (ovs_OwnValLoanFracList_valToAbsEntriesF env L Γ Γ_symB S γt F 0 fs fTys vs es hOrig' hve) $$
              Hlist with ⟨%fs_ab, %hsum, Habs, Hc⟩
            iexists fs_ab
            isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def]; exact hsum ℓ_phys
            isplitl [Habs]; · iexact Habs
            rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .variant tyId vid disc fs, τ, v_llbc, es, hOrig, hve => by
      simp only [valToAbsEntries?] at hve
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tyId vid disc fs) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          by_cases h1 : tyId = tyId'
          · by_cases h2 : disc = d'
            · subst h1 h2
              cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
              | some vTys =>
                have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs vTys := by simpa [SymBOrigTyOk, hs, hen] using hOrig
                refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).1.trans ?_
                iintro ⟨_, Hlist⟩
                icases (ovs_OwnValLoanFracList_valToAbsEntriesF env L Γ Γ_symB S γt F 0 fs vTys vs es hOrig' hve) $$
                  Hlist with ⟨%fs_ab, %hsum, Habs, Hc⟩
                iexists fs_ab
                isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def]; exact hsum ℓ_phys
                isplitl [Habs]; · iexact Habs
                rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h2]; iintro %hf; cases hf
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h1]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .array elemTy fs, τ, v_llbc, es, hOrig, hve => by
      simp only [valToAbsEntries?] at hve
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.array elemTy fs) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | array elemTy' len =>
        have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
          simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (ovs_OwnValLoanFracList_valToAbsEntriesF env L Γ Γ_symB S γt F 0
            fs (List.replicate fs.length elemTy') vs es hOrig' hve) $$ Hlist with
            ⟨%fs_ab, %hsum, Habs, Hc⟩
          iexists fs_ab
          isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def]; exact hsum ℓ_phys
          isplitl [Habs]; · iexact Habs
          rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .slice elemTy fs, τ, v_llbc, es, hOrig, hve => by
      simp only [valToAbsEntries?] at hve
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.slice elemTy fs) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | slice elemTy' =>
        have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
          simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' fs vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (ovs_OwnValLoanFracList_valToAbsEntriesF env L Γ Γ_symB S γt F 0
            fs (List.replicate fs.length elemTy') vs es hOrig' hve) $$ Hlist with
            ⟨%fs_ab, %hsum, Habs, Hc⟩
          iexists fs_ab
          isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def]; exact hsum ℓ_phys
          isplitl [Habs]; · iexact Habs
          rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | array elemTy' len =>
        have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
          simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (ovs_OwnValLoanFracList_valToAbsEntriesF env L Γ Γ_symB S γt F 0
            fs (List.replicate fs.length elemTy') vs es hOrig' hve) $$ Hlist with
            ⟨%fs_ab, %hsum, Habs, Hc⟩
          iexists fs_ab
          isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def]; exact hsum ℓ_phys
          isplitl [Habs]; · iexact Habs
          rw [symValEntriesComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  termination_by v _ _ _ => sizeOf v
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem ovs_OwnValLoanFracList_valToAbsEntriesF (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal) (es : List AbsProjEntry),
        SymBOrigTyOkList env.krate Γ_symB fs τs →
        valListToAbsEntries? fs = some es →
        OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
          ∃ fs_ab : List AbsEntryFrac,
            ⌜∀ ℓ_phys : LLBC.Loan,
              absEntriesShrFracSum S.ownsSnapFn L es fs_ab ℓ_phys =
                valShrFracSumList S.ownsSnapFn L F ℓ_phys k fs⌝ ∗
            InterpAbsEntriesF env L Γ Γ_symB S γt es fs_ab ∗
            symValEntriesComplBagList env.krate L S γt Γ_symB fs
    | _, [], _, _, es, _, hve => by
      simp only [valListToAbsEntries?, Option.some.injEq] at hve; subst hve
      iintro _; iexists []
      isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSumList.eq_def]; rfl
      isplitl []
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValEntriesComplBagList, symValErasedComplBagListWith.eq_def]; itrivial
    | _, _ :: _, [], _, _, _, _ => by
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F _ (_ :: _) [] _
        (by simp)).1.trans ?_
      iintro %hf; cases hf
    | _, _ :: _, _ :: _, [], _, _, _ => by
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F _ (_ :: _) (_ :: _) []
        (by simp)).1.trans ?_
      iintro %hf; cases hf
    | k, f :: fs', t :: ts, v :: vs', es, hOrig, hve => by
      simp only [valListToAbsEntries?, bind, Option.bind] at hve
      cases hf_e : valToAbsEntries? f with
      | none => rw [hf_e] at hve; cases hve
      | some ex =>
        rw [hf_e] at hve; dsimp only at hve
        cases hfs_e : valListToAbsEntries? fs' with
        | none => rw [hfs_e] at hve; cases hve
        | some exs =>
          rw [hfs_e] at hve; cases hve
          rw [SymBOrigTyOkList] at hOrig
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').1.trans ?_
          iintro ⟨Hhd, Htl⟩
          icases (OwnValLoanFrac_valToAbsEntriesF env L Γ Γ_symB S γt (F.atIdx k) f t v ex
            hOrig.1 hf_e) $$ Hhd with ⟨%fs1, %hsum1, Habs1, Hc1⟩
          icases (ovs_OwnValLoanFracList_valToAbsEntriesF env L Γ Γ_symB S γt F (k + 1)
            fs' ts vs' exs hOrig.2 hfs_e) $$ Htl with ⟨%fs2, %hsum2, Habs2, Hc2⟩
          ihave %hlen1 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt ex fs1 $$ Habs1
          iexists (fs1 ++ fs2)
          isplitr
          · ipureintro; intro ℓ_phys
            rw [absEntriesShrFracSum_append S.ownsSnapFn L ex exs fs1 fs2 ℓ_phys hlen1,
                valShrFracSumList.eq_def, hsum1 ℓ_phys, hsum2 ℓ_phys]
          isplitl [Habs1 Habs2]
          · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt ex exs fs1 fs2 hlen1).mpr
            iframe Habs1 Habs2
          · rw [symValEntriesComplBagList, symValErasedComplBagListWith_cons]; iframe Hc1 Hc2
  termination_by _ fs _ _ _ => sizeOf fs
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem ovs_toAbsF_tuple_aux (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (fs : List SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (As_flat : List AbsProjEntry)
    (hOrig : SymBOrigTyOk env.krate Γ_symB (.tuple fs) τ)
    (hlist : ∀ τs vs, SymBOrigTyOkList env.krate Γ_symB fs τs →
      OwnValLoanFracList env L Γ Γ_symB S γt F 0 fs τs vs ⊢@{IProp GF}
        ∃ fs_ab : List AbsEntryFrac,
          ⌜∀ ℓ_phys, absEntriesShrFracSum S.ownsSnapFn L As_flat fs_ab ℓ_phys =
            valShrFracSumList S.ownsSnapFn L F ℓ_phys 0 fs⌝ ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt As_flat fs_ab ∗
          symValErasedComplBagList env.krate L S γt Γ_symB fs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.tuple fs) τ v_llbc ⊢@{IProp GF}
      ∃ fs_ab : List AbsEntryFrac,
        ⌜∀ ℓ_phys, absEntriesShrFracSum S.ownsSnapFn L As_flat fs_ab ℓ_phys =
          valShrFracSum S.ownsSnapFn L F ℓ_phys (.tuple fs)⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt As_flat fs_ab ∗
        symValErasedComplBag env.krate L S γt Γ_symB (.tuple fs) := by
  have hnot : ∀ t ℓ' σ snap, SymVal.tuple fs ≠ .bot t ∧ SymVal.tuple fs ≠ .loanMut ℓ' t ∧
      SymVal.tuple fs ≠ .ignored t ∧ SymVal.tuple fs ≠ .sym σ t ∧
      SymVal.tuple fs ≠ .symB σ t ∧ SymVal.tuple fs ≠ .loanShr ℓ' snap :=
    fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc hnot τ).1.trans ?_
  cases hs : ovsStripPatterns τ with
  | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
  | tuple τs =>
    have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs τs := by simpa [SymBOrigTyOk, hs] using hOrig
    cases v_llbc with
    | tuple vs =>
      refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
      iintro ⟨_, Hlist⟩
      icases (hlist τs vs hOrig') $$ Hlist with ⟨%fs_ab, %hsum, Habs, Hc⟩
      iexists fs_ab; isplitr; · { ipureintro; intro ℓ_phys; simpa [valShrFracSum] using hsum ℓ_phys }
      isplitl [Habs]; · iexact Habs
      rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | adt id rs ts cs trs =>
    cases v_llbc with
    | tuple vs =>
      cases hst : structFieldSymTys? env.krate id rs ts cs trs with
      | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; cases hf
      | some fTys =>
        have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs fTys := by simpa [SymBOrigTyOk, hs, hst] using hOrig
        refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).1.trans ?_
        iintro ⟨_, Hlist⟩
        icases (hlist fTys vs hOrig') $$ Hlist with ⟨%fs_ab, %hsum, Habs, Hc⟩
        iexists fs_ab; isplitr; · { ipureintro; intro ℓ_phys; simpa [valShrFracSum] using hsum ℓ_phys }
        isplitl [Habs]; · iexact Habs
        rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem ovs_toAbsF_variant_aux (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (tid : TypeDeclId) (vid : VariantId) (disc : Int)
    (fs : List SymVal) (τ : SymTy) (v_llbc : LLBCVal) (As_flat : List AbsProjEntry)
    (hOrig : SymBOrigTyOk env.krate Γ_symB (.variant tid vid disc fs) τ)
    (hlist : ∀ τs vs, SymBOrigTyOkList env.krate Γ_symB fs τs →
      OwnValLoanFracList env L Γ Γ_symB S γt F 0 fs τs vs ⊢@{IProp GF}
        ∃ fs_ab : List AbsEntryFrac,
          ⌜∀ ℓ_phys, absEntriesShrFracSum S.ownsSnapFn L As_flat fs_ab ℓ_phys =
            valShrFracSumList S.ownsSnapFn L F ℓ_phys 0 fs⌝ ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt As_flat fs_ab ∗
          symValErasedComplBagList env.krate L S γt Γ_symB fs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.variant tid vid disc fs) τ v_llbc ⊢@{IProp GF}
      ∃ fs_ab : List AbsEntryFrac,
        ⌜∀ ℓ_phys, absEntriesShrFracSum S.ownsSnapFn L As_flat fs_ab ℓ_phys =
          valShrFracSum S.ownsSnapFn L F ℓ_phys (.variant tid vid disc fs)⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt As_flat fs_ab ∗
        symValErasedComplBag env.krate L S γt Γ_symB (.variant tid vid disc fs) := by
  have hnot : ∀ t ℓ' σ snap, SymVal.variant tid vid disc fs ≠ .bot t ∧
      SymVal.variant tid vid disc fs ≠ .loanMut ℓ' t ∧ SymVal.variant tid vid disc fs ≠ .ignored t ∧
      SymVal.variant tid vid disc fs ≠ .sym σ t ∧ SymVal.variant tid vid disc fs ≠ .symB σ t ∧
      SymVal.variant tid vid disc fs ≠ .loanShr ℓ' snap :=
    fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tid vid disc fs) v_llbc hnot τ).1.trans ?_
  cases hs : ovsStripPatterns τ with
  | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
  | adt tyId' rs ts cs trs =>
    cases v_llbc with
    | variant d' vs =>
      by_cases h1 : tid = tyId'
      · by_cases h2 : disc = d'
        · subst h1 h2
          cases hen : enumVariantFieldSymTys? env.krate tid vid disc rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
          | some vTys =>
            have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs vTys := by simpa [SymBOrigTyOk, hs, hen] using hOrig
            refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc fs rs ts cs trs vs hen).1.trans ?_
            iintro ⟨_, Hlist⟩
            icases (hlist vTys vs hOrig') $$ Hlist with ⟨%fs_ab, %hsum, Habs, Hc⟩
            iexists fs_ab; isplitr; · { ipureintro; intro ℓ_phys; simpa [valShrFracSum] using hsum ℓ_phys }
            isplitl [Habs]; · iexact Habs
            rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
        · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h2]; iintro %hf; cases hf
      · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h1]; iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem ovs_toAbsF_array_aux (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (elemTy : SymTy) (fs : List SymVal)
    (τ : SymTy) (v_llbc : LLBCVal) (As_flat : List AbsProjEntry)
    (hOrig : SymBOrigTyOk env.krate Γ_symB (.array elemTy fs) τ)
    (hlist : ∀ τs vs, SymBOrigTyOkList env.krate Γ_symB fs τs →
      OwnValLoanFracList env L Γ Γ_symB S γt F 0 fs τs vs ⊢@{IProp GF}
        ∃ fs_ab : List AbsEntryFrac,
          ⌜∀ ℓ_phys, absEntriesShrFracSum S.ownsSnapFn L As_flat fs_ab ℓ_phys =
            valShrFracSumList S.ownsSnapFn L F ℓ_phys 0 fs⌝ ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt As_flat fs_ab ∗
          symValErasedComplBagList env.krate L S γt Γ_symB fs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.array elemTy fs) τ v_llbc ⊢@{IProp GF}
      ∃ fs_ab : List AbsEntryFrac,
        ⌜∀ ℓ_phys, absEntriesShrFracSum S.ownsSnapFn L As_flat fs_ab ℓ_phys =
          valShrFracSum S.ownsSnapFn L F ℓ_phys (.array elemTy fs)⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt As_flat fs_ab ∗
        symValErasedComplBag env.krate L S γt Γ_symB (.array elemTy fs) := by
  have hnot : ∀ t ℓ' σ snap, SymVal.array elemTy fs ≠ .bot t ∧
      SymVal.array elemTy fs ≠ .loanMut ℓ' t ∧ SymVal.array elemTy fs ≠ .ignored t ∧
      SymVal.array elemTy fs ≠ .sym σ t ∧ SymVal.array elemTy fs ≠ .symB σ t ∧
      SymVal.array elemTy fs ≠ .loanShr ℓ' snap :=
    fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.array elemTy fs) v_llbc hnot τ).1.trans ?_
  cases hs : ovsStripPatterns τ with
  | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
  | array elemTy' len =>
    have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
      simpa [SymBOrigTyOk, hs] using hOrig
    cases v_llbc with
    | array vs =>
      refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
      iintro ⟨_, Hlist⟩
      icases (hlist (List.replicate fs.length elemTy') vs hOrig') $$ Hlist with ⟨%fs_ab, %hsum, Habs, Hc⟩
      iexists fs_ab; isplitr; · { ipureintro; intro ℓ_phys; simpa [valShrFracSum] using hsum ℓ_phys }
      isplitl [Habs]; · iexact Habs
      rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem ovs_toAbsF_slice_aux (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (elemTy : SymTy) (fs : List SymVal)
    (τ : SymTy) (v_llbc : LLBCVal) (As_flat : List AbsProjEntry)
    (hOrig : SymBOrigTyOk env.krate Γ_symB (.slice elemTy fs) τ)
    (hlist : ∀ τs vs, SymBOrigTyOkList env.krate Γ_symB fs τs →
      OwnValLoanFracList env L Γ Γ_symB S γt F 0 fs τs vs ⊢@{IProp GF}
        ∃ fs_ab : List AbsEntryFrac,
          ⌜∀ ℓ_phys, absEntriesShrFracSum S.ownsSnapFn L As_flat fs_ab ℓ_phys =
            valShrFracSumList S.ownsSnapFn L F ℓ_phys 0 fs⌝ ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt As_flat fs_ab ∗
          symValErasedComplBagList env.krate L S γt Γ_symB fs) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.slice elemTy fs) τ v_llbc ⊢@{IProp GF}
      ∃ fs_ab : List AbsEntryFrac,
        ⌜∀ ℓ_phys, absEntriesShrFracSum S.ownsSnapFn L As_flat fs_ab ℓ_phys =
          valShrFracSum S.ownsSnapFn L F ℓ_phys (.slice elemTy fs)⌝ ∗
        InterpAbsEntriesF env L Γ Γ_symB S γt As_flat fs_ab ∗
        symValErasedComplBag env.krate L S γt Γ_symB (.slice elemTy fs) := by
  have hnot : ∀ t ℓ' σ snap, SymVal.slice elemTy fs ≠ .bot t ∧
      SymVal.slice elemTy fs ≠ .loanMut ℓ' t ∧ SymVal.slice elemTy fs ≠ .ignored t ∧
      SymVal.slice elemTy fs ≠ .sym σ t ∧ SymVal.slice elemTy fs ≠ .symB σ t ∧
      SymVal.slice elemTy fs ≠ .loanShr ℓ' snap :=
    fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.slice elemTy fs) v_llbc hnot τ).1.trans ?_
  cases hs : ovsStripPatterns τ with
  | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
  | slice elemTy' =>
    have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
      simpa [SymBOrigTyOk, hs] using hOrig
    cases v_llbc with
    | slice vs =>
      refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' fs vs).1.trans ?_
      iintro ⟨_, Hlist⟩
      icases (hlist (List.replicate fs.length elemTy') vs hOrig') $$ Hlist with ⟨%fs_ab, %hsum, Habs, Hc⟩
      iexists fs_ab; isplitr; · { ipureintro; intro ℓ_phys; simpa [valShrFracSum] using hsum ℓ_phys }
      isplitl [Habs]; · iexact Habs
      rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | array elemTy' len =>
    have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
      simpa [SymBOrigTyOk, hs] using hOrig
    cases v_llbc with
    | array vs =>
      refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
      iintro ⟨_, Hlist⟩
      icases (hlist (List.replicate fs.length elemTy') vs hOrig') $$ Hlist with ⟨%fs_ab, %hsum, Habs, Hc⟩
      iexists fs_ab; isplitr; · { ipureintro; intro ℓ_phys; simpa [valShrFracSum] using hsum ℓ_phys }
      isplitl [Habs]; · iexact Habs
      rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; iexact Hc
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

mutual
  /-- Fraction-conserving `ToAbs` (`borToAbs` / `anonToAbs`, `[P1-1]`): converts `OwnValLoanFrac` at `v` into
      explicit-fraction `InterpAbsEntriesF` alongside `.erased`-region complement tokens
      `symValErasedComplBag` for any `.symB σ ty` leaves, conserving `valShrFracSum S.ownsSnapFn` exactly
      (no `hnoIn` required). -/
  theorem OwnValLoanFrac_toAbsF (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (F : BorShrFracMap) {krate : Crate} {opaqueAdts : List TypeDeclId}
      {v : SymVal} {As : List RegionAbs} (hto : ToAbs krate opaqueAdts v As)
      (τ : SymTy) (v_llbc : LLBCVal)
      (hOrig : SymBOrigTyOk env.krate Γ_symB v τ) :
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
        ∃ fs_ab : List AbsEntryFrac,
          ⌜∀ ℓ_phys : LLBC.Loan,
            absEntriesShrFracSum S.ownsSnapFn L (As.flatMap RegionAbs.entries) fs_ab ℓ_phys =
              valShrFracSum S.ownsSnapFn L F ℓ_phys v⌝ ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) fs_ab ∗
          symValErasedComplBag env.krate L S γt Γ_symB v := by
    cases hto with
    | empty hplain =>
      simp only [List.flatMap_nil]
      iintro H
      iexists []
      isplitr
      · ipureintro; intro ℓ_phys
        simp [valShrFracSum_zero_of_noLB S.ownsSnapFn L ℓ_phys F _ hplain]
      isplitl []
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · iapply (ovs_ownValLoanFrac_to_symValErasedComplBag_of_noLB env L Γ Γ_symB S γt F _ τ
          v_llbc hplain hOrig); iexact H
    | borrowFake _ =>
      simp only [List.flatMap_nil]
      iintro _
      iexists []
      isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def]; simp
      isplitl []
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | sharedBorrow aid regions ℓ ty _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine (ovs_OwnValLoanFrac_to_borrowShr_entryF env L Γ Γ_symB S γt F ℓ ty τ v_llbc).trans ?_
      iintro ⟨%q, %hq, H⟩
      iexists [.shr q]
      isplitr
      · ipureintro; intro ℓ_phys
        simp [absEntriesShrFracSum_cons, absEntryFracVal, valShrFracSum, hq, Rat.add_zero]
      isplitl [H]
      · iapply (InterpAbsEntriesF_cons ..).mpr
        isplitl [H]; · iexact H
        iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | sharedLoan aid regions ℓ snap _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine (ovs_OwnValLoanFrac_to_loanShr_entryF env L Γ Γ_symB S γt F ℓ snap τ v_llbc).trans ?_
      iintro ⟨%f, %hsum, H⟩
      iexists [f]
      isplitr; · ipureintro; intro ℓ_phys; rw [absEntriesShrFracSum_cons, absEntriesShrFracSum_nil, hsum ℓ_phys, Rat.add_zero]
      isplitl [H]
      · iapply (InterpAbsEntriesF_cons ..).mpr
        isplitl [H]; · iexact H
        iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | mutLoan aid regions ℓ ty _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      iintro _
      iexists [.none]
      isplitr; · ipureintro; intro ℓ_phys; simp [absEntriesShrFracSum_cons, absEntryFracVal, valShrFracSum, Rat.add_zero]
      isplitl []
      · iapply (InterpAbsEntriesF_cons ..).mpr
        isplitl []
        · unfold InterpAbsEntryF InterpAbsEntry; isplitr; · { ipureintro; rfl }; · itrivial
        · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; itrivial
    | symB aid regions σ ty _ _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ ty τ v_llbc).1.trans ?_
      iintro ⟨%e, %hget, Hval, Hinner⟩
      rw [SymBOrigTyOk] at hOrig
      have horig : e.origTy = τ := hOrig e hget
      have hdisj : [RegionVar.erased].Disjoint ty.projRegions := by
        intro r hr1 hr2
        simp only [List.mem_singleton] at hr1; subst hr1
        exact SymTy.not_erased_mem_projRegions ty hr2
      iexists (List.replicate ty.projRegions.length .none)
      isplitr
      · ipureintro; intro ℓ_phys
        rw [← List.length_map (f := fun r => AbsProjEntry.projBorrows σ ty [r])]
        rw [absEntriesShrFracSum_replicate_none S.ownsSnapFn L _ ℓ_phys]
        rw [valShrFracSum.eq_def]
      icases (typedValShrTokBag_split_append env.krate L S γt hdisj e.fracMap e.valSym e.origTy).1 $$
        [Hval] with ⟨Hcomp_v, Hproj_v⟩
      · rw [horig]; iapply ownValLoanFracCore_to_typedValShrTokBag; iexact Hval
      icases (symBInnerTokBag_split_append env.krate L S γt hdisj e).1 $$ [Hinner] with ⟨Hcomp_i, Hproj_i⟩
      · iapply OwnSymBInner_to_symBInnerTokBag; iexact Hinner
      isplitl [Hproj_v Hproj_i]
      · iapply (ovs_interpAbsEntriesF_projBorrows_map env L Γ Γ_symB S γt σ ty hget ty.projRegions)
        isplitl [Hproj_v]
        · iapply (typedValShrTokBag_split_nodup env.krate L S γt e.fracMap e.valSym e.origTy
            ty.projRegions ty.projRegions_nodup).1; iexact Hproj_v
        · iapply (symBInnerTokBag_split_nodup env.krate L S γt e
            ty.projRegions ty.projRegions_nodup).1; iexact Hproj_i
      · rw [symValErasedComplBag, symValErasedComplBagWith.eq_def]; dsimp only; rw [hget]; dsimp only
        iframe Hcomp_v Hcomp_i
    | @box v_in As_in hinner =>
      have hnot : ∀ t ℓ' σ snap, SymVal.box v_in ≠ .bot t ∧ SymVal.box v_in ≠ .loanMut ℓ' t ∧
          SymVal.box v_in ≠ .ignored t ∧ SymVal.box v_in ≠ .sym σ t ∧
          SymVal.box v_in ≠ .symB σ t ∧ SymVal.box v_in ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box v_in) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        have hOrig' : SymBOrigTyOk env.krate Γ_symB v_in innerTy := by
          simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F v_in innerTy p_heap inner_v).1.trans ?_
          icases (OwnValLoanFrac_toAbsF env L Γ Γ_symB S γt F.atInner hinner innerTy inner_v hOrig') with Hstep
          iintro Hin
          icases Hstep $$ Hin with ⟨%fs_ab, %hsum, Habs, Hc⟩
          iexists fs_ab
          isplitr; · { ipureintro; intro ℓ_phys; simpa [valShrFracSum] using hsum ℓ_phys }
          isplitl [Habs]; · iexact Habs
          rw [symValErasedComplBag_box]; iexact Hc
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @mutBorrow ℓ v_in As_in aid regions ty_in hinner _ _ _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowMut ℓ v_in ≠ .bot t ∧
          SymVal.borrowMut ℓ v_in ≠ .loanMut ℓ' t ∧ SymVal.borrowMut ℓ v_in ≠ .ignored t ∧
          SymVal.borrowMut ℓ v_in ≠ .sym σ t ∧ SymVal.borrowMut ℓ v_in ≠ .symB σ t ∧
          SymVal.borrowMut ℓ v_in ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Mut =>
          have hOrig' : SymBOrigTyOk env.krate Γ_symB v_in innerTy := by
            simpa [SymBOrigTyOk, hs] using hOrig
          iintro H
          icases (ovs_OwnValLoanFrac_borrowMut_inner env L Γ Γ_symB S γt F ℓ v_in ρ innerTy v_llbc) $$ H with
            ⟨%v_in_v, Hin⟩
          icases (OwnValLoanFrac_toAbsF env L Γ Γ_symB S γt F.atInner hinner innerTy v_in_v hOrig') $$ Hin with
            ⟨%fs_in, %hsum, Habs, Hc⟩
          iexists (.none :: fs_in)
          isplitr
          · ipureintro; intro ℓ_phys
            rw [absEntriesShrFracSum_cons, valShrFracSum.eq_def]
            simpa [absEntryFracVal, Rat.zero_add] using hsum ℓ_phys
          isplitl [Habs]
          · iapply (InterpAbsEntriesF_cons ..).mpr
            isplitl []
            · unfold InterpAbsEntryF; ipureintro; rfl
            · iexact Habs
          · rw [symValErasedComplBag_borrowMut]; iexact Hc
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @container _ fs _ hfs hinner =>
      rcases hfs with rfl | ⟨tid, vid, disc, rfl⟩ | ⟨elemTy, rfl⟩ | ⟨elemTy, rfl⟩
      · exact ovs_toAbsF_tuple_aux env L Γ Γ_symB S γt F fs τ v_llbc (List.flatMap RegionAbs.entries As) hOrig
          (fun τs vs hO => ovs_OwnValLoanFracList_toAbsListF env L Γ Γ_symB S γt F 0 hinner τs vs hO)
      · exact ovs_toAbsF_variant_aux env L Γ Γ_symB S γt F tid vid disc fs τ v_llbc (List.flatMap RegionAbs.entries As) hOrig
          (fun τs vs hO => ovs_OwnValLoanFracList_toAbsListF env L Γ Γ_symB S γt F 0 hinner τs vs hO)
      · exact ovs_toAbsF_array_aux env L Γ Γ_symB S γt F elemTy fs τ v_llbc (List.flatMap RegionAbs.entries As) hOrig
          (fun τs vs hO => ovs_OwnValLoanFracList_toAbsListF env L Γ Γ_symB S γt F 0 hinner τs vs hO)
      · exact ovs_toAbsF_slice_aux env L Γ Γ_symB S γt F elemTy fs τ v_llbc (List.flatMap RegionAbs.entries As) hOrig
          (fun τs vs hO => ovs_OwnValLoanFracList_toAbsListF env L Γ Γ_symB S γt F 0 hinner τs vs hO)

  private theorem ovs_OwnValLoanFracList_toAbsListF (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (k : Nat)
      {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fs : List SymVal} {As : List RegionAbs} (hto : ToAbsList krate opaqueAdts fs As)
      (τs : List SymTy) (vs : List LLBCVal)
      (hOrig : SymBOrigTyOkList env.krate Γ_symB fs τs) :
      OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
        ∃ fs_ab : List AbsEntryFrac,
          ⌜∀ ℓ_phys : LLBC.Loan,
            absEntriesShrFracSum S.ownsSnapFn L (As.flatMap RegionAbs.entries) fs_ab ℓ_phys =
              valShrFracSumList S.ownsSnapFn L F ℓ_phys k fs⌝ ∗
          InterpAbsEntriesF env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) fs_ab ∗
          symValErasedComplBagList env.krate L S γt Γ_symB fs := by
    cases hto with
    | nil =>
      simp only [List.flatMap_nil]
      iintro _
      iexists []
      isplitr; · ipureintro; intro ℓ_phys; rw [valShrFracSumList.eq_def]; rfl
      isplitl []
      · iapply (InterpAbsEntriesF_nil ..).mpr; itrivial
      · rw [symValErasedComplBagList, symValErasedComplBagListWith.eq_def]; itrivial
    | @cons f fs' As₁ As₂ hd tl _ =>
      cases τs with
      | nil =>
        refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs') [] vs (by simp)).1.trans ?_
        iintro %hf; cases hf
      | cons t ts =>
        cases vs with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs') (t :: ts) [] (by simp)).1.trans ?_
          iintro %hf; cases hf
        | cons v vs' =>
          rw [SymBOrigTyOkList] at hOrig
          simp only [List.flatMap_append]
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').1.trans ?_
          iintro ⟨Hhd, Htl⟩
          icases (OwnValLoanFrac_toAbsF env L Γ Γ_symB S γt (F.atIdx k) hd t v
            hOrig.1) $$ Hhd with ⟨%fs1, %hsum1, Habs1, Hc1⟩
          icases (ovs_OwnValLoanFracList_toAbsListF env L Γ Γ_symB S γt F (k + 1) tl ts vs'
            hOrig.2) $$ Htl with ⟨%fs2, %hsum2, Habs2, Hc2⟩
          ihave %hlen1 := InterpAbsEntriesF_length_eq env L Γ Γ_symB S γt
            (As₁.flatMap RegionAbs.entries) fs1 $$ Habs1
          iexists (fs1 ++ fs2)
          isplitr
          · ipureintro; intro ℓ_phys
            rw [absEntriesShrFracSum_append S.ownsSnapFn L _ _ _ _ ℓ_phys hlen1,
              valShrFracSumList.eq_def, hsum1 ℓ_phys, hsum2 ℓ_phys]
          isplitl [Habs1 Habs2]
          · iapply (InterpAbsEntriesF_append env L Γ Γ_symB S γt _ _ fs1 fs2 hlen1).mpr; iframe Habs1 Habs2
          · rw [symValErasedComplBagList_cons]; iframe Hc1 Hc2
end

/-- Region-closedness for ADT struct/enum field types resolved from `krate`:
    every region occurring in any resolved field type is `.erased` or present in the ADT's regions. -/
def AdtFieldRegionsClosed (krate : Crate) : Prop :=
  (∀ id rs ts cs trs fTys, structFieldSymTys? krate id rs ts cs trs = some fTys →
    ∀ ft ∈ fTys, ∀ ρ ∈ ft.allRegions,
      ρ = .erased ∨ ρ ∈ (SymTy.adt id rs ts cs trs).allRegions) ∧
  (∀ id vid disc rs ts cs trs vTys,
    enumVariantFieldSymTys? krate id vid disc rs ts cs trs = some vTys →
    ∀ vt ∈ vTys, ∀ ρ ∈ vt.allRegions,
      ρ = .erased ∨ ρ ∈ (SymTy.adt id rs ts cs trs).allRegions)

private theorem ovs_allRegions_stripPatterns : ∀ τ : SymTy, (ovsStripPatterns τ).allRegions = τ.allRegions
  | .pattern base _ => by simpa [ovsStripPatterns, SymTy.allRegions] using ovs_allRegions_stripPatterns base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _
  | .box _ | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _
  | .typeVar _ | .traitType _ _ | .never => rfl

private theorem ovs_mem_allRegions_tuple {t : SymTy} {τs : List SymTy} (ht : t ∈ τs)
    {ρ : RegionVar} (hρ : ρ ∈ t.allRegions) : ρ ∈ (SymTy.tuple τs).allRegions := by
  rw [SymTy.allRegions, List.mem_flatMap]; exact ⟨⟨t, ht⟩, List.mem_attach τs ⟨t, ht⟩, hρ⟩

private theorem ovs_hasResBorrow_false_list_mem {fs : List SymVal}
    (h : (fs.attach.any fun ⟨f, _⟩ => f.hasResBorrow) = false) :
    ∀ f ∈ fs, f.hasResBorrow = false := by
  simp only [List.any_eq_false, List.mem_attach, true_implies] at h
  exact fun f hf => Bool.eq_false_iff.mpr (h ⟨f, hf⟩)

private theorem ovs_mutPlain_list_mem {fs : List SymVal}
    (h : (fs.attach.all fun ⟨f, _⟩ => f.mutBorrowPayloadsPlain) = true) :
    ∀ f ∈ fs, f.mutBorrowPayloadsPlain = true := by
  simp only [List.all_eq_true, List.mem_attach, true_implies] at h
  exact fun f hf => h ⟨f, hf⟩

mutual
  private theorem ovs_valShrFracSum_eq_typedValShrFracSum_aux
      (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (R : List RegionVar)
      (hadt : AdtFieldRegionsClosed env.krate) (hEr : R.contains .erased = true) :
      ∀ (F : BorShrFracMap) (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v.hasLoans = false → v.mutBorrowPayloadsPlain = true → v.hasResBorrow = false →
        (∀ ρ ∈ τ.allRegions, R.contains ρ = true) →
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
          ⌜∀ ℓ_phys : LLBC.Loan,
            valShrFracSum S.ownsSnapFn L F ℓ_phys v =
              typedValShrFracSum env.krate L R F ℓ_phys v τ⌝
    | _, .bool _, _, _, _, _, _, _ | _, .int _ _, _, _, _, _, _, _ | _, .char _, _, _, _, _, _, _
    | _, .fnDef _, _, _, _, _, _, _ | _, .boxDerefPtr _ _, _, _, _, _, _, _ | _, .bot _, _, _, _, _, _, _
    | _, .sym _ _, _, _, _, _, _, _ | _, .symB _ _, _, _, _, _, _, _ | _, .ignored _, _, _, _, _, _, _
    | _, .borrowFake _, _, _, _, _, _, _ => by
      iintro _; ipureintro; intro _; rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]
    | _, .loanMut _ _, _, _, hnl, _, _, _ | _, .loanShr _ _, _, _, hnl, _, _, _ => by simp [SymVal.hasLoans] at hnl
    | _, .borrowRes _ _, _, _, _, _, hnr, _ => by simp [SymVal.hasResBorrow] at hnr
    | F, .borrowMut _ inner, _, _, _, hpl, _, _ => by
      iintro _; ipureintro; intro ℓ_phys
      rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only
      exact valShrFracSum_zero_of_isPlain S.ownsSnapFn L F.atInner ℓ_phys inner (by simpa [SymVal.mutBorrowPayloadsPlain] using hpl)
    | F, .borrowShr ℓ tb, τ, v_llbc, _, _, _, hcov => by
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowShr ℓ tb) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
      | ref ρ _ k =>
        cases k with
        | Mut => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Shared =>
          have hR := hcov ρ (by rw [← ovs_allRegions_stripPatterns τ, hs]; simp [SymTy.allRegions])
          iintro _; ipureintro; intro _; rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; rw [hs]; dsimp only; rw [hR]
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | F, .box inner, τ, v_llbc, hnl, hpl, hnr, hcov => by
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box inner) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
      | box innerTy =>
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).1.trans ?_
          refine (ovs_valShrFracSum_eq_typedValShrFracSum_aux env L Γ Γ_symB S γt R hadt hEr F.atInner
            inner innerTy inner_v (by simpa [SymVal.hasLoans] using hnl) (by simpa [SymVal.mutBorrowPayloadsPlain] using hpl)
            (by simpa [SymVal.hasResBorrow] using hnr)
            (fun ρ hρ => hcov ρ (by rw [← ovs_allRegions_stripPatterns τ, hs]; simpa [SymTy.allRegions] using hρ))).trans ?_
          iintro %heq; ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; rw [hs]; exact heq ℓ_phys
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | F, .tuple fs, τ, v_llbc, hnl, hpl, hnr, hcov => by
      have hnl' := ovs_hasLoans_false_list_mem (by simpa [SymVal.hasLoans] using hnl)
      have hpl' := ovs_mutPlain_list_mem (by simpa [SymVal.mutBorrowPayloadsPlain] using hpl)
      have hnr' := ovs_hasResBorrow_false_list_mem (by simpa [SymVal.hasResBorrow] using hnr)
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (ovs_valShrFracSumList_eq_typedValShrFracSumList_aux env L Γ Γ_symB S γt R hadt hEr F 0 fs τs vs hnl' hpl' hnr'
            (fun t ht ρ hρ => hcov ρ (by rw [← ovs_allRegions_stripPatterns τ, hs]; exact ovs_mem_allRegions_tuple ht hρ))) $$ Hlist with %heq
          ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; rw [hs]; exact heq ℓ_phys
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          cases hst : structFieldSymTys? env.krate id rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; cases hf
          | some fTys =>
            refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).1.trans ?_
            iintro ⟨_, Hlist⟩
            icases (ovs_valShrFracSumList_eq_typedValShrFracSumList_aux env L Γ Γ_symB S γt R hadt hEr F 0 fs fTys vs hnl' hpl' hnr'
              (fun t ht ρ hρ => (hadt.1 id rs ts cs trs fTys hst t ht ρ hρ).elim (· ▸ hEr)
                (fun hm => hcov ρ (by rw [← ovs_allRegions_stripPatterns τ, hs]; exact hm)))) $$ Hlist with %heq
            ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; rw [hs]; dsimp only; rw [hst]; exact heq ℓ_phys
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | F, .variant tyId vid disc fs, τ, v_llbc, hnl, hpl, hnr, hcov => by
      have hnl' := ovs_hasLoans_false_list_mem (by simpa [SymVal.hasLoans] using hnl)
      have hpl' := ovs_mutPlain_list_mem (by simpa [SymVal.mutBorrowPayloadsPlain] using hpl)
      have hnr' := ovs_hasResBorrow_false_list_mem (by simpa [SymVal.hasResBorrow] using hnr)
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tyId vid disc fs) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          by_cases h1 : tyId = tyId'
          · by_cases h2 : disc = d'
            · subst h1 h2
              cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]; iintro %hf; cases hf
              | some vTys =>
                refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).1.trans ?_
                iintro ⟨_, Hlist⟩
                icases (ovs_valShrFracSumList_eq_typedValShrFracSumList_aux env L Γ Γ_symB S γt R hadt hEr F 0 fs vTys vs hnl' hpl' hnr'
                  (fun t ht ρ hρ => (hadt.2 tyId vid disc rs ts cs trs vTys hen t ht ρ hρ).elim (· ▸ hEr)
                    (fun hm => hcov ρ (by rw [← ovs_allRegions_stripPatterns τ, hs]; exact hm)))) $$ Hlist with %heq
                ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; rw [hs]
                simp only [beq_self_eq_true, ↓reduceIte, hen]; exact heq ℓ_phys
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h2]; iintro %hf; cases hf
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h1]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | F, .array elemTy fs, τ, v_llbc, hnl, hpl, hnr, hcov => by
      have hnl' := ovs_hasLoans_false_list_mem (by simpa [SymVal.hasLoans] using hnl)
      have hpl' := ovs_mutPlain_list_mem (by simpa [SymVal.mutBorrowPayloadsPlain] using hpl)
      have hnr' := ovs_hasResBorrow_false_list_mem (by simpa [SymVal.hasResBorrow] using hnr)
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.array elemTy fs) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (ovs_valShrFracSumList_eq_typedValShrFracSumList_aux env L Γ Γ_symB S γt R hadt hEr F 0 fs (List.replicate fs.length elemTy') vs hnl' hpl' hnr'
            (fun t ht ρ hρ => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht; exact hcov ρ (by rw [← ovs_allRegions_stripPatterns τ, hs]; simpa [SymTy.allRegions] using hρ))) $$ Hlist with %heq
          ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; rw [hs]; exact heq ℓ_phys
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | F, .slice elemTy fs, τ, v_llbc, hnl, hpl, hnr, hcov => by
      have hnl' := ovs_hasLoans_false_list_mem (by simpa [SymVal.hasLoans] using hnl)
      have hpl' := ovs_mutPlain_list_mem (by simpa [SymVal.mutBorrowPayloadsPlain] using hpl)
      have hnr' := ovs_hasResBorrow_false_list_mem (by simpa [SymVal.hasResBorrow] using hnr)
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.slice elemTy fs) v_llbc
        (fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩) τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' fs vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (ovs_valShrFracSumList_eq_typedValShrFracSumList_aux env L Γ Γ_symB S γt R hadt hEr F 0 fs (List.replicate fs.length elemTy') vs hnl' hpl' hnr'
            (fun t ht ρ hρ => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht; exact hcov ρ (by rw [← ovs_allRegions_stripPatterns τ, hs]; simpa [SymTy.allRegions] using hρ))) $$ Hlist with %heq
          ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; rw [hs]; exact heq ℓ_phys
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          icases (ovs_valShrFracSumList_eq_typedValShrFracSumList_aux env L Γ Γ_symB S γt R hadt hEr F 0 fs (List.replicate fs.length elemTy') vs hnl' hpl' hnr'
            (fun t ht ρ hρ => by obtain ⟨_, rfl⟩ := List.mem_replicate.mp ht; exact hcov ρ (by rw [← ovs_allRegions_stripPatterns τ, hs]; simpa [SymTy.allRegions] using hρ))) $$ Hlist with %heq
          ipureintro; intro ℓ_phys; rw [valShrFracSum.eq_def, typedValShrFracSum.eq_def]; dsimp only; rw [hs]; exact heq ℓ_phys
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  termination_by _ v _ _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  private theorem ovs_valShrFracSumList_eq_typedValShrFracSumList_aux
      (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (R : List RegionVar)
      (hadt : AdtFieldRegionsClosed env.krate) (hEr : R.contains .erased = true) :
      ∀ (F : BorShrFracMap) (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.hasLoans = false) → (∀ f ∈ fs, f.mutBorrowPayloadsPlain = true) →
        (∀ f ∈ fs, f.hasResBorrow = false) → (∀ t ∈ τs, ∀ ρ ∈ t.allRegions, R.contains ρ = true) →
        OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
          ⌜∀ ℓ_phys : LLBC.Loan,
            valShrFracSumList S.ownsSnapFn L F ℓ_phys k fs =
              typedValShrFracSumList env.krate L R F ℓ_phys k fs τs⌝
    | _, _, [], [], [], _, _, _, _ => by
      iintro _; ipureintro; intro _; rw [valShrFracSumList.eq_def, typedValShrFracSumList.eq_def]
    | F, k, [], t :: ts, vs, _, _, _, _ => by
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] (t :: ts) vs (by simp)).1.trans ?_; iintro %hf; cases hf
    | F, k, [], [], v :: vs, _, _, _, _ => by
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] [] (v :: vs) (by simp)).1.trans ?_; iintro %hf; cases hf
    | F, k, f :: fs, [], vs, _, _, _, _ => by
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs) [] vs (by simp)).1.trans ?_; iintro %hf; cases hf
    | F, k, f :: fs, t :: ts, [], _, _, _, _ => by
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs) (t :: ts) [] (by simp)).1.trans ?_; iintro %hf; cases hf
    | F, k, f :: fs, t :: ts, v :: vs, hnl, hpl, hnr, hcov => by
      refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs t ts v vs).1.trans ?_
      iintro ⟨Hhd, Htl⟩
      icases (ovs_valShrFracSum_eq_typedValShrFracSum_aux env L Γ Γ_symB S γt R hadt hEr
        (F.atIdx k) f t v (hnl f (.head _)) (hpl f (.head _)) (hnr f (.head _)) (hcov t (.head _))) $$ Hhd with %heq1
      icases (ovs_valShrFracSumList_eq_typedValShrFracSumList_aux env L Γ Γ_symB S γt R hadt hEr
        F (k + 1) fs ts vs (fun g hg => hnl g (.tail _ hg)) (fun g hg => hpl g (.tail _ hg))
        (fun g hg => hnr g (.tail _ hg)) (fun s hs => hcov s (.tail _ hs))) $$ Htl with %heq2
      ipureintro; intro ℓ_phys
      rw [valShrFracSumList.eq_def, typedValShrFracSumList.eq_def]; dsimp only; rw [heq1 ℓ_phys, heq2 ℓ_phys]
  termination_by _ _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- Pure `Rat` fraction-extractor bridge (`[P2-1b]`): for loan-free, borrowRes-free, plain-mut-payload
    symbolic values `v` typed by `OwnValLoanFrac` at `τ` (under `AdtFieldRegionsClosed env.krate`),
    `valShrFracSum S.ownsSnapFn L F ℓ_phys v` equals
    `typedValShrFracSum env.krate L (.erased :: τ.projRegions) F ℓ_phys v τ` for every `ℓ_phys`. -/
theorem OwnValLoanFrac_valShrFracSum_eq_typedValShrFracSum
    (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (hadt : AdtFieldRegionsClosed env.krate)
    (hnoLoans : v.hasLoans = false)
    (hplain : v.mutBorrowPayloadsPlain = true)
    (hnoRes : v.hasResBorrow = false) :
    OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
      ⌜∀ ℓ_phys : LLBC.Loan,
        valShrFracSum S.ownsSnapFn L F ℓ_phys v =
          typedValShrFracSum env.krate L (.erased :: τ.projRegions) F ℓ_phys v τ⌝ := by
  have hEr : (.erased :: τ.projRegions).contains .erased = true := by simp
  have hcov : ∀ ρ ∈ τ.allRegions, (.erased :: τ.projRegions).contains ρ = true := by
    intro ρ hρ
    by_cases h : ρ = .erased
    · subst h; simp
    · have hm : ρ ∈ τ.projRegions := List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hρ, by simp [h]⟩)
      exact List.contains_iff_mem.mpr (List.mem_cons_of_mem _ hm)
  exact ovs_valShrFracSum_eq_typedValShrFracSum_aux env L Γ Γ_symB S γt (.erased :: τ.projRegions)
    hadt hEr F v τ v_llbc hnoLoans hplain hnoRes hcov

end ValToSymBAndToAbsFrac

end Aeneas.IrisWP