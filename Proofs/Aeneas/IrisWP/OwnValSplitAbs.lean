/-
  Wave-3A Shared Reborrowing, Symbolic Coarsening, & Projector Splitting
  (`Aeneas.IrisWP.OwnValSplit`).

  Builds on `Proofs.Aeneas.IrisWP.OwnValSplitCore` (Section 1: `SymValCtx` 1-hole
  focus/plug & `OwnValPlace` placed sub-accessors):
  - **Section 2**: Fractional shared-loan creation (`OwnValPlace_share_to_loanShr`,
      `OwnVal_create_loanShr`, and Layer-3 `shrValPlace`-backed `.compound` sharing
      with `ownsSnap = false`), shared reborrow/splitting, dead shared/reserved/fake
      borrow absorption (`endShrBorHole`), and shared-loan unsharing (`endShrLoan`).
  - **Section 3**: Symbolic coarsening (`valToSym`, `valToSymB`), `AbsProjEntry`
      resource interpretation (`InterpAbsEntry`, `InterpAbsEntries`), `OwnValSplitProj`
      (`splitPendingByTy` / `splitPendingByTyDag`, Stage 3b-1 linear `.borrowShr`
      transfer), and `MergeAbs` / `splitProjTuple` / `splitProjAdt` / `splitProjRegions`.
  - **Section 4**: Silent `private example` surface canaries (`0` `#check`).
-/
import Proofs.Aeneas.IrisWP.OwnValSplitShr

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.MiniRust.LLBC
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree


/-! ### 3.2 `InterpAbsEntry`, `InterpAbsEntries`, `substLoan`, `valToAbsEntries?`, & `ToAbs` Bridges -/

section AbsEntryInterpretation

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}

/-- Strip outer `.pattern` constructors from `τ : SymTy`. -/
def ovsStripPatterns : SymTy → SymTy
  | .pattern base _ => ovsStripPatterns base
  | τ => τ

theorem ovsStripPatterns_not_pattern :
    ∀ (τ : SymTy) base pat, ovsStripPatterns τ ≠ .pattern base pat
  | .pattern base _ => ovsStripPatterns_not_pattern base
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _
  | .box _ | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _
  | .typeVar _ | .traitType _ _ | .never => fun _ _ h => by cases h

private theorem ovs_containsBorrowShrRes_list {fs : List SymVal} {f : SymVal} (hf : f ∈ fs)
    {ℓ : LLBC.Loan} (h : f.containsBorrowShrRes ℓ = true) :
    (fs.attach.any fun ⟨g, _⟩ => g.containsBorrowShrRes ℓ) = true :=
  List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, h⟩

private theorem ovs_hasNoLoansOrBorrows_list {fs : List SymVal}
    (h1 : (fs.attach.any fun ⟨f, _⟩ => f.hasLoans) = false)
    (h2 : (fs.attach.any fun ⟨f, _⟩ => f.hasBorrows) = false) :
    ∀ f ∈ fs, f.hasNoLoansOrBorrows = true := by
  intro f hf
  rw [List.any_eq_false] at h1 h2
  simp [SymVal.hasNoLoansOrBorrows,
    Bool.eq_false_iff.mpr (h1 ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩)),
    Bool.eq_false_iff.mpr (h2 ⟨f, hf⟩ (List.mem_attach fs ⟨f, hf⟩))]

mutual
  /-- Shared-borrow token bag walking `(v, ovsStripPatterns τ)` in lockstep and collecting
      `pin.tokOf γt q (L ℓ)` for every `.borrowShr ℓ _` leaf whose reference region `ρ` is in `R`. -/
  noncomputable def typedValShrTokBag (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
      (F : BorShrFracMap) (v : SymVal) (τ : SymTy) : IProp GF :=
    match v with
    | .borrowShr ℓ _ =>
      match ovsStripPatterns τ with
      | .ref ρ _ .Shared =>
        if R.contains ρ then
          match S.get? (L ℓ), F.get? [] ℓ with
          | some pin, some q => pin.tokOf γt q (L ℓ)
          | _, _ => iprop(⌜False⌝)
        else iprop(emp)
      | _ => iprop(emp)
    | .box inner =>
      match ovsStripPatterns τ with
      | .box innerTy => typedValShrTokBag krate L S γt R F.atInner inner innerTy
      | _ => iprop(emp)
    | .tuple fs =>
      match ovsStripPatterns τ with
      | .tuple τs => typedValShrTokBagList krate L S γt R F 0 fs τs
      | .adt id rs ts cs trs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => typedValShrTokBagList krate L S γt R F 0 fs fTys
        | none => iprop(emp)
      | _ => iprop(emp)
    | .variant tyId vid disc fs =>
      match ovsStripPatterns τ with
      | .adt tyId' rs ts cs trs =>
        if tyId == tyId' then
          match enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | some vTys => typedValShrTokBagList krate L S γt R F 0 fs vTys
          | none => iprop(emp)
        else iprop(emp)
      | _ => iprop(emp)
    | .array _ es =>
      match ovsStripPatterns τ with
      | .array elemTy' _ =>
        typedValShrTokBagList krate L S γt R F 0 es (List.replicate es.length elemTy')
      | _ => iprop(emp)
    | .slice _ es =>
      match ovsStripPatterns τ with
      | .slice elemTy' | .array elemTy' _ =>
        typedValShrTokBagList krate L S γt R F 0 es (List.replicate es.length elemTy')
      | _ => iprop(emp)
    | _ => iprop(emp)
  termination_by (sizeOf v, 0)
  decreasing_by
    all_goals simp_wf
    all_goals omega

  noncomputable def typedValShrTokBagList (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
      (F : BorShrFracMap) (k : Nat) : List SymVal → List SymTy → IProp GF
    | [], [] => iprop(emp)
    | f :: fs, t :: ts =>
      iprop(typedValShrTokBag krate L S γt R (F.atIdx k) f t ∗
        typedValShrTokBagList krate L S γt R F (k + 1) fs ts)
    | _, _ => iprop(emp)
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

mutual
  theorem typedValShrTokBag_congr (krate : Crate)
      {L₁ L₂ : LLBC.Loan → LLBC.Loan} {S₁ S₂ : ShrLoanPin T GF Eff pc}
      (γt : LLBCThreadId) (R : List RegionVar) (F : BorShrFracMap) :
      ∀ (v : SymVal) (τ : SymTy),
        (∀ ℓ, v.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ ∧ S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) →
        typedValShrTokBag krate L₁ S₁ γt R F v τ = typedValShrTokBag krate L₂ S₂ γt R F v τ
    | .borrowShr ℓ _, τ, hLS => by
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
      dsimp only
      cases ovsStripPatterns τ with
      | ref _ _ k =>
        cases k with
        | Mut => rfl
        | Shared =>
          have hℓ := hLS ℓ (by simp [SymVal.containsBorrowShrRes]); dsimp only; rw [hℓ.2, hℓ.1]
      | _ => rfl
    | .box inner, τ, hLS => by
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
      dsimp only
      cases ovsStripPatterns τ with
      | box innerTy =>
        exact typedValShrTokBag_congr krate γt R F.atInner inner innerTy
          (fun ℓ h => hLS ℓ (by simpa [SymVal.containsBorrowShrRes] using h))
      | _ => rfl
    | .tuple fs, τ, hLS => by
      have hm : ∀ f ∈ fs, ∀ ℓ, f.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ ∧ S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ) :=
        fun f hf ℓ h => hLS ℓ (by rw [SymVal.containsBorrowShrRes]; exact ovs_containsBorrowShrRes_list hf h)
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
      dsimp only
      cases ovsStripPatterns τ with
      | tuple τs => exact typedValShrTokBagList_congr krate γt R F 0 fs τs hm
      | adt id rs ts cs trs =>
        dsimp only
        cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl
        | some _ => exact typedValShrTokBagList_congr krate γt R F 0 fs _ hm
      | _ => rfl
    | .variant tyId vid disc fs, τ, hLS => by
      have hm : ∀ f ∈ fs, ∀ ℓ, f.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ ∧ S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ) :=
        fun f hf ℓ h => hLS ℓ (by rw [SymVal.containsBorrowShrRes]; exact ovs_containsBorrowShrRes_list hf h)
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
      dsimp only
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl
          | some _ => exact typedValShrTokBagList_congr krate γt R F 0 fs _ hm
        · rfl
      | _ => rfl
    | .array _ es, τ, hLS => by
      have hm : ∀ f ∈ es, ∀ ℓ, f.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ ∧ S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ) :=
        fun f hf ℓ h => hLS ℓ (by rw [SymVal.containsBorrowShrRes]; exact ovs_containsBorrowShrRes_list hf h)
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
      dsimp only
      cases ovsStripPatterns τ with
      | array elemTy' _ => exact typedValShrTokBagList_congr krate γt R F 0 es _ hm
      | _ => rfl
    | .slice _ es, τ, hLS => by
      have hm : ∀ f ∈ es, ∀ ℓ, f.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ ∧ S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ) :=
        fun f hf ℓ h => hLS ℓ (by rw [SymVal.containsBorrowShrRes]; exact ovs_containsBorrowShrRes_list hf h)
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
      dsimp only
      cases ovsStripPatterns τ with
      | slice elemTy' | array elemTy' _ => exact typedValShrTokBagList_congr krate γt R F 0 es _ hm
      | _ => rfl
    | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _ | .boxDerefPtr _ _, _, _
    | .bot _, _, _ | .loanMut _ _, _, _ | .borrowMut _ _, _, _ | .loanShr _ _, _, _
    | .borrowRes _ _, _, _ | .borrowFake _, _, _ | .sym _ _, _, _ | .symB _ _, _, _
    | .ignored _, _, _ => by
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
  termination_by v _ _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem typedValShrTokBagList_congr (krate : Crate)
      {L₁ L₂ : LLBC.Loan → LLBC.Loan} {S₁ S₂ : ShrLoanPin T GF Eff pc}
      (γt : LLBCThreadId) (R : List RegionVar) (F : BorShrFracMap) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
        (∀ f ∈ fs, ∀ ℓ, f.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ ∧ S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) →
        typedValShrTokBagList krate L₁ S₁ γt R F k fs τs =
          typedValShrTokBagList krate L₂ S₂ γt R F k fs τs
    | _, [], [], _ | _, [], _ :: _, _ | _, _ :: _, [], _ => by
      conv => lhs; rw [typedValShrTokBagList.eq_def]
      conv => rhs; rw [typedValShrTokBagList.eq_def]
    | k, f :: fs, t :: ts, hLS => by
      conv => lhs; rw [typedValShrTokBagList.eq_def]
      conv => rhs; rw [typedValShrTokBagList.eq_def]
      dsimp only
      congr 1
      · exact typedValShrTokBag_congr krate γt R (F.atIdx k) f t (hLS f (.head _))
      · exact typedValShrTokBagList_congr krate γt R F (k + 1) fs ts (fun g hg => hLS g (.tail _ hg))
  termination_by _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem typedValShrTokBag_eq_of_set_eq (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) {R₁ R₂ : List RegionVar}
      (heq : ∀ r, R₁.contains r = R₂.contains r) (F : BorShrFracMap) :
      ∀ (v : SymVal) (τ : SymTy),
        typedValShrTokBag krate L S γt R₁ F v τ = typedValShrTokBag krate L S γt R₂ F v τ
    | .borrowShr _ _, τ => by
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
      dsimp only
      cases ovsStripPatterns τ with
      | ref ρ _ k =>
        cases k with
        | Mut => rfl
        | Shared => dsimp only; simp only [heq ρ]
      | _ => rfl
    | .box inner, τ => by
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
      dsimp only
      cases ovsStripPatterns τ with
      | box innerTy => exact typedValShrTokBag_eq_of_set_eq krate L S γt heq F.atInner inner innerTy
      | _ => rfl
    | .tuple fs, τ => by
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
      dsimp only
      cases ovsStripPatterns τ with
      | tuple τs => exact typedValShrTokBagList_eq_of_set_eq krate L S γt heq F 0 fs τs
      | adt id rs ts cs trs =>
        dsimp only
        cases structFieldSymTys? krate id rs ts cs trs with
        | none => rfl
        | some _ => exact typedValShrTokBagList_eq_of_set_eq krate L S γt heq F 0 fs _
      | _ => rfl
    | .variant tyId vid disc fs, τ => by
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
      dsimp only
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => rfl
          | some _ => exact typedValShrTokBagList_eq_of_set_eq krate L S γt heq F 0 fs _
        · rfl
      | _ => rfl
    | .array _ es, τ => by
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
      dsimp only
      cases ovsStripPatterns τ with
      | array elemTy' _ => exact typedValShrTokBagList_eq_of_set_eq krate L S γt heq F 0 es _
      | _ => rfl
    | .slice _ es, τ => by
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
      dsimp only
      cases ovsStripPatterns τ with
      | slice elemTy' | array elemTy' _ => exact typedValShrTokBagList_eq_of_set_eq krate L S γt heq F 0 es _
      | _ => rfl
    | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
    | .bot _, _ | .loanMut _ _, _ | .borrowMut _ _, _ | .loanShr _ _, _
    | .borrowRes _ _, _ | .borrowFake _, _ | .sym _ _, _ | .symB _ _, _
    | .ignored _, _ => by
      conv => lhs; rw [typedValShrTokBag.eq_def]
      conv => rhs; rw [typedValShrTokBag.eq_def]
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem typedValShrTokBagList_eq_of_set_eq (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) {R₁ R₂ : List RegionVar}
      (heq : ∀ r, R₁.contains r = R₂.contains r) (F : BorShrFracMap) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
        typedValShrTokBagList krate L S γt R₁ F k fs τs =
          typedValShrTokBagList krate L S γt R₂ F k fs τs
    | _, [], [] | _, [], _ :: _ | _, _ :: _, [] => by
      conv => lhs; rw [typedValShrTokBagList.eq_def]
      conv => rhs; rw [typedValShrTokBagList.eq_def]
    | k, f :: fs, t :: ts => by
      conv => lhs; rw [typedValShrTokBagList.eq_def]
      conv => rhs; rw [typedValShrTokBagList.eq_def]
      dsimp only
      congr 1
      · exact typedValShrTokBag_eq_of_set_eq krate L S γt heq (F.atIdx k) f t
      · exact typedValShrTokBagList_eq_of_set_eq krate L S γt heq F (k + 1) fs ts
  termination_by _ fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

private theorem ovs_emp_sep_emp_iff {GF : BundledGFunctors} :
    (iprop(emp) : IProp GF) ⊣⊢@{IProp GF} emp ∗ emp := by
  isplit <;> iintro _
  · isplitl [] <;> itrivial
  · itrivial

mutual
  theorem typedValShrTokBag_split_append (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) {R₁ R₂ : List RegionVar}
      (hdisj : R₁.Disjoint R₂) (F : BorShrFracMap) :
      ∀ (v : SymVal) (τ : SymTy),
        typedValShrTokBag krate L S γt (R₁ ++ R₂) F v τ ⊣⊢@{IProp GF}
          typedValShrTokBag krate L S γt R₁ F v τ ∗ typedValShrTokBag krate L S γt R₂ F v τ
    | .borrowShr _ _, τ => by
      rw [typedValShrTokBag.eq_def (R := R₁ ++ R₂), typedValShrTokBag.eq_def (R := R₁),
        typedValShrTokBag.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | ref ρ _ k =>
        cases k; · exact ovs_emp_sep_emp_iff
        dsimp only
        by_cases h1 : R₁.contains ρ = true
        · have h2 : R₂.contains ρ = false := Bool.eq_false_iff.mpr fun hm =>
            hdisj (List.contains_iff_mem.mp h1) (List.contains_iff_mem.mp hm)
          have h12 : (R₁ ++ R₂).contains ρ = true :=
            List.contains_iff_mem.mpr (List.mem_append_left _ (List.contains_iff_mem.mp h1))
          simp only [h1, h2, h12, Bool.false_eq_true, ↓reduceIte]; exact BI.sep_emp.symm
        · have h1f : R₁.contains ρ = false := Bool.eq_false_iff.mpr h1
          by_cases h2 : R₂.contains ρ = true
          · have h12 : (R₁ ++ R₂).contains ρ = true :=
              List.contains_iff_mem.mpr (List.mem_append_right _ (List.contains_iff_mem.mp h2))
            simp only [h1f, h2, h12, Bool.false_eq_true, ↓reduceIte]; exact BI.emp_sep.symm
          · have h2f : R₂.contains ρ = false := Bool.eq_false_iff.mpr h2
            have h12 : (R₁ ++ R₂).contains ρ = false := Bool.eq_false_iff.mpr fun hm => by
              rcases List.mem_append.mp (List.contains_iff_mem.mp hm) with hm1 | hm2
              · exact h1 (List.contains_iff_mem.mpr hm1)
              · exact h2 (List.contains_iff_mem.mpr hm2)
            simp only [h1f, h2f, h12, Bool.false_eq_true, ↓reduceIte]; exact ovs_emp_sep_emp_iff
      | _ => exact ovs_emp_sep_emp_iff
    | .box inner, τ => by
      rw [typedValShrTokBag.eq_def (R := R₁ ++ R₂), typedValShrTokBag.eq_def (R := R₁),
        typedValShrTokBag.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | box innerTy => exact typedValShrTokBag_split_append krate L S γt hdisj F.atInner inner innerTy
      | _ => exact ovs_emp_sep_emp_iff
    | .tuple fs, τ => by
      rw [typedValShrTokBag.eq_def (R := R₁ ++ R₂), typedValShrTokBag.eq_def (R := R₁),
        typedValShrTokBag.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | tuple τs => exact typedValShrTokBagList_split_append krate L S γt hdisj F 0 fs τs
      | adt id rs ts cs trs =>
        dsimp only
        cases structFieldSymTys? krate id rs ts cs trs with
        | none => exact ovs_emp_sep_emp_iff
        | some _ => exact typedValShrTokBagList_split_append krate L S γt hdisj F 0 fs _
      | _ => exact ovs_emp_sep_emp_iff
    | .variant tyId vid disc fs, τ => by
      rw [typedValShrTokBag.eq_def (R := R₁ ++ R₂), typedValShrTokBag.eq_def (R := R₁),
        typedValShrTokBag.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => exact ovs_emp_sep_emp_iff
          | some _ => exact typedValShrTokBagList_split_append krate L S γt hdisj F 0 fs _
        · exact ovs_emp_sep_emp_iff
      | _ => exact ovs_emp_sep_emp_iff
    | .array _ es, τ => by
      rw [typedValShrTokBag.eq_def (R := R₁ ++ R₂), typedValShrTokBag.eq_def (R := R₁),
        typedValShrTokBag.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | array elemTy' _ => exact typedValShrTokBagList_split_append krate L S γt hdisj F 0 es _
      | _ => exact ovs_emp_sep_emp_iff
    | .slice _ es, τ => by
      rw [typedValShrTokBag.eq_def (R := R₁ ++ R₂), typedValShrTokBag.eq_def (R := R₁),
        typedValShrTokBag.eq_def (R := R₂)]
      dsimp only
      cases ovsStripPatterns τ with
      | slice elemTy' | array elemTy' _ => exact typedValShrTokBagList_split_append krate L S γt hdisj F 0 es _
      | _ => exact ovs_emp_sep_emp_iff
    | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
    | .bot _, _ | .loanMut _ _, _ | .borrowMut _ _, _ | .loanShr _ _, _
    | .borrowRes _ _, _ | .borrowFake _, _ | .sym _ _, _ | .symB _ _, _
    | .ignored _, _ => by
      rw [typedValShrTokBag.eq_def (R := R₁ ++ R₂), typedValShrTokBag.eq_def (R := R₁),
        typedValShrTokBag.eq_def (R := R₂)]
      exact ovs_emp_sep_emp_iff
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem typedValShrTokBagList_split_append (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) {R₁ R₂ : List RegionVar}
      (hdisj : R₁.Disjoint R₂) (F : BorShrFracMap) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
        typedValShrTokBagList krate L S γt (R₁ ++ R₂) F k fs τs ⊣⊢@{IProp GF}
          typedValShrTokBagList krate L S γt R₁ F k fs τs ∗
            typedValShrTokBagList krate L S γt R₂ F k fs τs
    | _, [], [] | _, [], _ :: _ | _, _ :: _, [] => by
      rw [typedValShrTokBagList.eq_def (R := R₁ ++ R₂), typedValShrTokBagList.eq_def (R := R₁),
        typedValShrTokBagList.eq_def (R := R₂)]
      exact ovs_emp_sep_emp_iff
    | k, f :: fs, t :: ts => by
      rw [typedValShrTokBagList.eq_def (R := R₁ ++ R₂), typedValShrTokBagList.eq_def (R := R₁),
        typedValShrTokBagList.eq_def (R := R₂)]
      dsimp only
      have hhd := typedValShrTokBag_split_append krate L S γt hdisj (F.atIdx k) f t
      have htl := typedValShrTokBagList_split_append krate L S γt hdisj F (k + 1) fs ts
      isplit
      · iintro ⟨Hh, Ht⟩; icases hhd.mp $$ Hh with ⟨Hh1, Hh2⟩; icases htl.mp $$ Ht with ⟨Ht1, Ht2⟩
        isplitl [Hh1 Ht1]
        · iframe Hh1 Ht1
        · iframe Hh2 Ht2
      · iintro ⟨⟨Hh1, Ht1⟩, ⟨Hh2, Ht2⟩⟩; isplitl [Hh1 Hh2]
        · iapply hhd.mpr; iframe Hh1 Hh2
        · iapply htl.mpr; iframe Ht1 Ht2
  termination_by _ fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem typedValShrTokBag_empty (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) :
      ∀ (v : SymVal) (τ : SymTy),
        typedValShrTokBag krate L S γt [] F v τ ⊣⊢@{IProp GF} emp
    | .borrowShr _ _, τ => by
      rw [typedValShrTokBag.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | ref _ _ k =>
        cases k with
        | Mut => exact .rfl
        | Shared => dsimp only; simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte]; exact .rfl
      | _ => exact .rfl
    | .box inner, τ => by
      rw [typedValShrTokBag.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | box innerTy => exact typedValShrTokBag_empty krate L S γt F.atInner inner innerTy
      | _ => exact .rfl
    | .tuple fs, τ => by
      rw [typedValShrTokBag.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | tuple τs => exact typedValShrTokBagList_empty krate L S γt F 0 fs τs
      | adt id rs ts cs trs =>
        dsimp only
        cases structFieldSymTys? krate id rs ts cs trs with
        | none => exact .rfl
        | some _ => exact typedValShrTokBagList_empty krate L S γt F 0 fs _
      | _ => exact .rfl
    | .variant tyId vid disc fs, τ => by
      rw [typedValShrTokBag.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | adt tyId' rs ts cs trs =>
        dsimp only; split
        · cases enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | none => exact .rfl
          | some _ => exact typedValShrTokBagList_empty krate L S γt F 0 fs _
        · exact .rfl
      | _ => exact .rfl
    | .array _ es, τ => by
      rw [typedValShrTokBag.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | array elemTy' _ => exact typedValShrTokBagList_empty krate L S γt F 0 es _
      | _ => exact .rfl
    | .slice _ es, τ => by
      rw [typedValShrTokBag.eq_def]; dsimp only
      cases ovsStripPatterns τ with
      | slice elemTy' | array elemTy' _ => exact typedValShrTokBagList_empty krate L S γt F 0 es _
      | _ => exact .rfl
    | .bool _, _ | .int _ _, _ | .char _, _ | .fnDef _, _ | .boxDerefPtr _ _, _
    | .bot _, _ | .loanMut _ _, _ | .borrowMut _ _, _ | .loanShr _ _, _
    | .borrowRes _ _, _ | .borrowFake _, _ | .sym _ _, _ | .symB _ _, _
    | .ignored _, _ => by rw [typedValShrTokBag.eq_def]; exact .rfl
  termination_by v _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem typedValShrTokBagList_empty (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy),
        typedValShrTokBagList krate L S γt [] F k fs τs ⊣⊢@{IProp GF} emp
    | _, [], [] | _, [], _ :: _ | _, _ :: _, [] => by rw [typedValShrTokBagList.eq_def]; exact .rfl
    | k, f :: fs, t :: ts => by
      rw [typedValShrTokBagList.eq_def]; dsimp only
      exact (BI.sep_congr (typedValShrTokBag_empty krate L S γt (F.atIdx k) f t)
        (typedValShrTokBagList_empty krate L S γt F (k + 1) fs ts)).trans BI.emp_sep
  termination_by _ fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

theorem typedValShrTokBag_split_nodup (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v : SymVal) (τ : SymTy) :
    ∀ (R : List RegionVar), R.Nodup →
      typedValShrTokBag krate L S γt R F v τ ⊣⊢@{IProp GF}
        [∗list] r ∈ R, typedValShrTokBag krate L S γt [r] F v τ := by
  intro R hnd
  induction R with
  | nil => exact (typedValShrTokBag_empty krate L S γt F v τ).trans BigSepL.bigSepL_nil.symm
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    have hdisj : [r].Disjoint rs := fun x hx hm => hnd.1 ((List.mem_singleton.mp hx) ▸ hm)
    refine (typedValShrTokBag_split_append krate L S γt hdisj F v τ).trans ?_
    refine (BI.sep_congr .rfl (ih hnd.2)).trans ?_
    isplit
    · iintro ⟨H0, Htl⟩; iapply BigSepL.bigSepL_cons.mpr; iframe H0 Htl
    · iintro H; iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ r => typedValShrTokBag krate L S γt [r] F v τ)).mp; iexact H

theorem typedValShrTokBag_split_pairwise (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v : SymVal) (τ : SymTy) :
    ∀ (Rs : List (List RegionVar)), Rs.Pairwise List.Disjoint →
      typedValShrTokBag krate L S γt Rs.flatten F v τ ⊣⊢@{IProp GF}
        [∗list] R ∈ Rs, typedValShrTokBag krate L S γt R F v τ
  | [], _ => (typedValShrTokBag_empty krate L S γt F v τ).trans BigSepL.bigSepL_nil.symm
  | R :: Rs, hp => by
    rw [List.pairwise_cons] at hp
    have hdisj : R.Disjoint Rs.flatten := fun x hx hm => by
      obtain ⟨R', hR', hm'⟩ := List.mem_flatten.mp hm
      exact hp.1 R' hR' hx hm'
    simp only [List.flatten_cons]
    refine (typedValShrTokBag_split_append krate L S γt hdisj F v τ).trans ?_
    refine (BI.sep_congr .rfl (typedValShrTokBag_split_pairwise krate L S γt F v τ Rs hp.2)).trans ?_
    isplit
    · iintro ⟨H0, Htl⟩; iapply BigSepL.bigSepL_cons.mpr; iframe H0 Htl
    · iintro H; iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => typedValShrTokBag krate L S γt R F v τ)).mp; iexact H

theorem typedValShrTokBag_split_of_set_union (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v : SymVal) (τ : SymTy) {rs R₁ R₂ : List RegionVar}
    (hdisj : R₁.Disjoint R₂)
    (hcov : ∀ r, rs.contains r = (R₁.contains r || R₂.contains r)) :
    typedValShrTokBag krate L S γt rs F v τ ⊣⊢@{IProp GF}
      typedValShrTokBag krate L S γt R₁ F v τ ∗ typedValShrTokBag krate L S γt R₂ F v τ := by
  have heq : ∀ r, rs.contains r = (R₁ ++ R₂).contains r := fun r => by
    simpa [List.contains_eq_mem, List.mem_append] using hcov r
  rw [typedValShrTokBag_eq_of_set_eq krate L S γt heq F v τ]
  exact typedValShrTokBag_split_append krate L S γt hdisj F v τ

theorem ovsStripPatterns_idem (τ : SymTy) :
    ovsStripPatterns (ovsStripPatterns τ) = ovsStripPatterns τ := by
  cases τ with
  | pattern base _ => exact ovsStripPatterns_idem base
  | _ => rfl

theorem ovs_OwnValLoanFrac_stripPatterns (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (v : SymVal) (v_llbc : LLBCVal)
    (hnot : ∀ t ℓ σ snap, v ≠ .bot t ∧ v ≠ .loanMut ℓ t ∧ v ≠ .ignored t ∧
      v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ snap) :
    ∀ τ : SymTy,
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊣⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F v (ovsStripPatterns τ) v_llbc
  | .pattern base pat =>
    (OwnValLoanFrac_pattern_iff env L Γ Γ_symB S γt F v base pat v_llbc hnot).trans
      (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F v v_llbc hnot base)
  | .scalar _ | .tuple _ | .array _ _ | .slice _ | .adt _ _ _ _ _
  | .box _ | .ref _ _ _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _
  | .typeVar _ | .traitType _ _ | .never => .rfl

mutual
  theorem OwnValLoanFrac_to_typedValShrTokBag (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
      (F : BorShrFracMap) :
      ∀ (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
          typedValShrTokBag env.krate L S γt R F v τ
    | .borrowShr ℓ tb, τ, v_llbc => by
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowShr ℓ tb ≠ .bot t ∧ SymVal.borrowShr ℓ tb ≠ .loanMut ℓ' t ∧
          SymVal.borrowShr ℓ tb ≠ .ignored t ∧ SymVal.borrowShr ℓ tb ≠ .sym σ t ∧
          SymVal.borrowShr ℓ tb ≠ .symB σ t ∧ SymVal.borrowShr ℓ tb ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowShr ℓ tb) v_llbc hnot τ).1.trans ?_
      rw [typedValShrTokBag.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
      | ref ρ innerTy k =>
        cases k with
        | Mut => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Shared =>
          dsimp only; split
          · cases hp : S.get? (L ℓ) with
            | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hp]; iintro %hf; cases hf
            | some pin =>
              refine (OwnValLoanFrac_borrowShr_tokOf env L Γ Γ_symB S γt F ℓ tb ρ innerTy v_llbc hp).trans ?_
              iintro ⟨%ℓ_w, %q, %⟨_, hq⟩, Htok⟩; rw [hq]; dsimp only; iexact Htok
          · iintro _; itrivial
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .box inner, τ, v_llbc => by
      have hnot : ∀ t ℓ' σ snap, SymVal.box inner ≠ .bot t ∧ SymVal.box inner ≠ .loanMut ℓ' t ∧
          SymVal.box inner ≠ .ignored t ∧ SymVal.box inner ≠ .sym σ t ∧
          SymVal.box inner ≠ .symB σ t ∧ SymVal.box inner ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box inner) v_llbc hnot τ).1.trans ?_
      rw [typedValShrTokBag.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
      | box innerTy =>
        cases v_llbc with
        | box p_heap inner_v =>
          exact (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).1.trans
            (OwnValLoanFrac_to_typedValShrTokBag env L Γ Γ_symB S γt R F.atInner inner innerTy inner_v)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .tuple fs, τ, v_llbc => by
      have hnot : ∀ t ℓ' σ snap, SymVal.tuple fs ≠ .bot t ∧ SymVal.tuple fs ≠ .loanMut ℓ' t ∧
          SymVal.tuple fs ≠ .ignored t ∧ SymVal.tuple fs ≠ .sym σ t ∧
          SymVal.tuple fs ≠ .symB σ t ∧ SymVal.tuple fs ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc hnot τ).1.trans ?_
      rw [typedValShrTokBag.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
          iintro ⟨_, Hlist⟩; iapply OwnValLoanFracList_to_typedValShrTokBagList; iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          cases hst : structFieldSymTys? env.krate id rs ts cs trs with
          | none => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]; iintro %hf; cases hf
          | some fTys =>
            dsimp only; rw [hst]; dsimp only
            refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).1.trans ?_
            iintro ⟨_, Hlist⟩; iapply OwnValLoanFracList_to_typedValShrTokBagList; iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .variant tyId vid disc fs, τ, v_llbc => by
      have hnot : ∀ t ℓ' σ snap, SymVal.variant tyId vid disc fs ≠ .bot t ∧
          SymVal.variant tyId vid disc fs ≠ .loanMut ℓ' t ∧ SymVal.variant tyId vid disc fs ≠ .ignored t ∧
          SymVal.variant tyId vid disc fs ≠ .sym σ t ∧ SymVal.variant tyId vid disc fs ≠ .symB σ t ∧
          SymVal.variant tyId vid disc fs ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tyId vid disc fs) v_llbc hnot τ).1.trans ?_
      rw [typedValShrTokBag.eq_def]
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
                simp only [beq_self_eq_true, ↓reduceIte, hen]
                refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs vs hen).1.trans ?_
                iintro ⟨_, Hlist⟩; iapply OwnValLoanFracList_to_typedValShrTokBagList; iexact Hlist
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h2]; iintro %hf; cases hf
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [beq_false_of_ne h1]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .array elemTy es, τ, v_llbc => by
      have hnot : ∀ t ℓ' σ snap, SymVal.array elemTy es ≠ .bot t ∧ SymVal.array elemTy es ≠ .loanMut ℓ' t ∧
          SymVal.array elemTy es ≠ .ignored t ∧ SymVal.array elemTy es ≠ .sym σ t ∧
          SymVal.array elemTy es ≠ .symB σ t ∧ SymVal.array elemTy es ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.array elemTy es) v_llbc hnot τ).1.trans ?_
      rw [typedValShrTokBag.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).1.trans ?_
          iintro ⟨_, Hlist⟩; iapply OwnValLoanFracList_to_typedValShrTokBagList; iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .slice elemTy es, τ, v_llbc => by
      have hnot : ∀ t ℓ' σ snap, SymVal.slice elemTy es ≠ .bot t ∧ SymVal.slice elemTy es ≠ .loanMut ℓ' t ∧
          SymVal.slice elemTy es ≠ .ignored t ∧ SymVal.slice elemTy es ≠ .sym σ t ∧
          SymVal.slice elemTy es ≠ .symB σ t ∧ SymVal.slice elemTy es ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.slice elemTy es) v_llbc hnot τ).1.trans ?_
      rw [typedValShrTokBag.eq_def]
      cases hs : ovsStripPatterns τ with
      | pattern b p => exact absurd hs (ovsStripPatterns_not_pattern τ b p)
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          refine (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F elemTy elemTy' es vs).1.trans ?_
          iintro ⟨_, Hlist⟩; iapply OwnValLoanFracList_to_typedValShrTokBagList; iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' es len vs).1.trans ?_
          iintro ⟨_, Hlist⟩; iapply OwnValLoanFracList_to_typedValShrTokBagList; iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _ | .boxDerefPtr _ _, _, _
    | .bot _, _, _ | .loanMut _ _, _, _ | .borrowMut _ _, _, _ | .loanShr _ _, _, _
    | .borrowRes _ _, _, _ | .borrowFake _, _, _ | .sym _ _, _, _ | .symB _ _, _, _
    | .ignored _, _, _ => by
      rw [typedValShrTokBag.eq_def]; iintro _; itrivial
  termination_by v _ _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem OwnValLoanFracList_to_typedValShrTokBagList (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
      (F : BorShrFracMap) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
          typedValShrTokBagList env.krate L S γt R F k fs τs
    | _, [], [], [] => by rw [typedValShrTokBagList.eq_def]; iintro _; itrivial
    | k, f :: fs, t :: ts, v :: vs => by
      rw [typedValShrTokBagList.eq_def]
      refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs t ts v vs).1.trans ?_
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]
      · iapply OwnValLoanFrac_to_typedValShrTokBag; iexact Hhd
      · iapply OwnValLoanFracList_to_typedValShrTokBagList; iexact Htl
    | k, [], t :: ts, vs => by
      iintro H; iexfalso
      iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] (t :: ts) vs (by simp)).1
      iexact H
    | k, [], [], v :: vs => by
      iintro H; iexfalso
      iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k [] [] (v :: vs) (by simp)).1
      iexact H
    | k, f :: fs, [], vs => by
      iintro H; iexfalso
      iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs) [] vs (by simp)).1
      iexact H
    | k, f :: fs, t :: ts, [] => by
      iintro H; iexfalso
      iapply (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs) (t :: ts) [] (by simp)).1
      iexact H
  termination_by _ fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  /-- Coincidence invariant ensuring every `.symB σ _` leaf inside `(v, τ)` has `e.origTy = τ`. -/
  def SymBOrigTyOk (krate : Crate) (Γ_symB : SymBValEnv) (v : SymVal) (τ : SymTy) : Prop :=
    match v with
    | .symB σ _ => ∀ e, Γ_symB.get? σ = some e → e.origTy = τ
    | .box inner =>
      match ovsStripPatterns τ with
      | .box innerTy => SymBOrigTyOk krate Γ_symB inner innerTy
      | _ => True
    | .borrowMut _ inner =>
      match ovsStripPatterns τ with
      | .ref _ innerTy .Mut => SymBOrigTyOk krate Γ_symB inner innerTy
      | _ => True
    | .loanShr _ snap => SymBOrigTyOk krate Γ_symB snap τ
    | .tuple fs =>
      match ovsStripPatterns τ with
      | .tuple τs => SymBOrigTyOkList krate Γ_symB fs τs
      | .adt id rs ts cs trs =>
        match structFieldSymTys? krate id rs ts cs trs with
        | some fTys => SymBOrigTyOkList krate Γ_symB fs fTys
        | none => True
      | _ => True
    | .variant tyId vid disc fs =>
      match ovsStripPatterns τ with
      | .adt tyId' rs ts cs trs =>
        if tyId == tyId' then
          match enumVariantFieldSymTys? krate tyId vid disc rs ts cs trs with
          | some vTys => SymBOrigTyOkList krate Γ_symB fs vTys
          | none => True
        else True
      | _ => True
    | .array _ es =>
      match ovsStripPatterns τ with
      | .array elemTy' _ => SymBOrigTyOkList krate Γ_symB es (List.replicate es.length elemTy')
      | _ => True
    | .slice _ es =>
      match ovsStripPatterns τ with
      | .slice elemTy' | .array elemTy' _ => SymBOrigTyOkList krate Γ_symB es (List.replicate es.length elemTy')
      | _ => True
    | _ => True
  termination_by (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  def SymBOrigTyOkList (krate : Crate) (Γ_symB : SymBValEnv) : List SymVal → List SymTy → Prop
    | [], [] => True
    | f :: fs, t :: ts => SymBOrigTyOk krate Γ_symB f t ∧ SymBOrigTyOkList krate Γ_symB fs ts
    | _, _ => True
  termination_by fs _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

mutual
  theorem symBOrigTyOk_of_hasNoSymB (krate : Crate) (Γ_symB : SymBValEnv) :
      ∀ (v : SymVal) (τ : SymTy), v.hasNoSymB = true → SymBOrigTyOk krate Γ_symB v τ
    | .symB _ _, _, h => by simp [SymVal.hasNoSymB] at h
    | .box inner, τ, h => by
      have h' : inner.hasNoSymB = true := by simpa [SymVal.hasNoSymB] using h
      rw [SymBOrigTyOk]; cases ovsStripPatterns τ <;> try trivial
      exact symBOrigTyOk_of_hasNoSymB krate Γ_symB inner _ h'
    | .borrowMut ℓ inner, τ, h => by
      have h' : inner.hasNoSymB = true := by simpa [SymVal.hasNoSymB] using h
      rw [SymBOrigTyOk]; cases ovsStripPatterns τ <;> try trivial
      rename_i k; cases k <;> try trivial
      exact symBOrigTyOk_of_hasNoSymB krate Γ_symB inner _ h'
    | .loanShr _ snap, τ, h => by
      rw [SymBOrigTyOk]; exact symBOrigTyOk_of_hasNoSymB krate Γ_symB snap τ (by simpa [SymVal.hasNoSymB] using h)
    | .tuple fs, τ, h => by
      have hm := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h)
      rw [SymBOrigTyOk]; cases ovsStripPatterns τ <;> try trivial
      · exact symBOrigTyOkList_of_hasNoSymB krate Γ_symB fs _ hm
      · dsimp only; cases structFieldSymTys? krate _ _ _ _ _ <;> try trivial
        exact symBOrigTyOkList_of_hasNoSymB krate Γ_symB fs _ hm
    | .variant tyId vid disc fs, τ, h => by
      have hm := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h)
      rw [SymBOrigTyOk]; cases ovsStripPatterns τ <;> try trivial
      dsimp only; split <;> try trivial
      cases enumVariantFieldSymTys? krate tyId vid disc _ _ _ _ <;> try trivial
      exact symBOrigTyOkList_of_hasNoSymB krate Γ_symB fs _ hm
    | .array elemTy es, τ, h => by
      have hm := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h)
      rw [SymBOrigTyOk]; cases ovsStripPatterns τ <;> try trivial
      exact symBOrigTyOkList_of_hasNoSymB krate Γ_symB es _ hm
    | .slice elemTy es, τ, h => by
      have hm := ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using h)
      rw [SymBOrigTyOk]; cases ovsStripPatterns τ <;> try trivial
      all_goals exact symBOrigTyOkList_of_hasNoSymB krate Γ_symB es _ hm
    | .bool _, _, _ | .int _ _, _, _ | .char _, _, _ | .fnDef _, _, _ | .boxDerefPtr _ _, _, _
    | .bot _, _, _ | .loanMut _ _, _, _ | .borrowShr _ _, _, _ | .borrowRes _ _, _, _
    | .borrowFake _, _, _ | .sym _ _, _, _ | .ignored _, _, _ => by rw [SymBOrigTyOk.eq_def]; trivial
  termination_by v _ _ => (sizeOf v, 0)
  decreasing_by all_goals simp_wf; all_goals omega

  theorem symBOrigTyOkList_of_hasNoSymB (krate : Crate) (Γ_symB : SymBValEnv) :
      ∀ (fs : List SymVal) (τs : List SymTy),
        (∀ f ∈ fs, f.hasNoSymB = true) → SymBOrigTyOkList krate Γ_symB fs τs
    | [], [], _ => by rw [SymBOrigTyOkList.eq_def]; trivial
    | [], _ :: _, _ => by rw [SymBOrigTyOkList.eq_def]; trivial
    | _ :: _, [], _ => by rw [SymBOrigTyOkList.eq_def]; trivial
    | f :: fs, t :: ts, hm => by
      rw [SymBOrigTyOkList]
      exact ⟨symBOrigTyOk_of_hasNoSymB krate Γ_symB f t (hm f (.head _)),
        symBOrigTyOkList_of_hasNoSymB krate Γ_symB fs ts (fun g hg => hm g (.tail _ hg))⟩
  termination_by fs _ _ => (sizeOf fs, 1)
  decreasing_by all_goals simp_wf; all_goals omega
end

/-- Detached inner shared-borrow token bag for nested `&'a &'b T` inside `SymBValEntry.innerSnap?` (`[P1-4]`). -/
noncomputable def symBInnerTokBag (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (R : List RegionVar)
    (e : SymBValEntry) : IProp GF :=
  match e.innerSnap?, ovsStripPatterns e.origTy with
  | some (v_in, F_in), .ref _ innerTy .Shared =>
    typedValShrTokBag krate L S γt R F_in v_in innerTy
  | _, _ => iprop(emp)

theorem symBInnerTokBag_congr (krate : Crate)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) (R : List RegionVar) (e : SymBValEntry)
    (hLS : ∀ v_in F_in, e.innerSnap? = some (v_in, F_in) →
      ∀ ℓ, v_in.containsBorrowShrRes ℓ = true → L₁ ℓ = L₂ ℓ ∧ S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    symBInnerTokBag krate L₁ S₁ γt R e = symBInnerTokBag krate L₂ S₂ γt R e := by
  unfold symBInnerTokBag
  cases hs : e.innerSnap? with
  | none => rfl
  | some p =>
    rcases p with ⟨v_in, F_in⟩
    cases ovsStripPatterns e.origTy <;> try rfl
    rename_i k; cases k <;> try rfl
    exact typedValShrTokBag_congr krate γt R F_in v_in _ (hLS v_in F_in hs)

theorem symBInnerTokBag_eq_of_set_eq (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) {R₁ R₂ : List RegionVar}
    (heq : ∀ r, R₁.contains r = R₂.contains r) (e : SymBValEntry) :
    symBInnerTokBag krate L S γt R₁ e = symBInnerTokBag krate L S γt R₂ e := by
  unfold symBInnerTokBag
  cases e.innerSnap? <;> try rfl
  cases ovsStripPatterns e.origTy <;> try rfl
  rename_i k; cases k <;> try rfl
  exact typedValShrTokBag_eq_of_set_eq krate L S γt heq _ _ _

theorem symBInnerTokBag_split_append (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) {R₁ R₂ : List RegionVar}
    (hdisj : R₁.Disjoint R₂) (e : SymBValEntry) :
    symBInnerTokBag krate L S γt (R₁ ++ R₂) e ⊣⊢@{IProp GF}
      symBInnerTokBag krate L S γt R₁ e ∗ symBInnerTokBag krate L S γt R₂ e := by
  unfold symBInnerTokBag
  cases e.innerSnap? with
  | none => exact ovs_emp_sep_emp_iff
  | some _ =>
    cases ovsStripPatterns e.origTy <;> try exact ovs_emp_sep_emp_iff
    rename_i k; cases k <;> try exact ovs_emp_sep_emp_iff
    exact typedValShrTokBag_split_append krate L S γt hdisj _ _ _

theorem symBInnerTokBag_empty (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (e : SymBValEntry) :
    symBInnerTokBag krate L S γt [] e ⊣⊢@{IProp GF} emp := by
  unfold symBInnerTokBag
  cases e.innerSnap? <;> try exact .rfl
  cases ovsStripPatterns e.origTy <;> try exact .rfl
  rename_i k; cases k <;> try exact .rfl
  exact typedValShrTokBag_empty krate L S γt _ _ _

theorem symBInnerTokBag_split_nodup (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (e : SymBValEntry) :
    ∀ (R : List RegionVar), R.Nodup →
      symBInnerTokBag krate L S γt R e ⊣⊢@{IProp GF}
        [∗list] r ∈ R, symBInnerTokBag krate L S γt [r] e := by
  intro R hnd
  induction R with
  | nil => exact (symBInnerTokBag_empty krate L S γt e).trans BigSepL.bigSepL_nil.symm
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    have hdisj : [r].Disjoint rs := fun x hx hm => hnd.1 ((List.mem_singleton.mp hx) ▸ hm)
    refine (symBInnerTokBag_split_append krate L S γt hdisj e).trans ?_
    refine (BI.sep_congr .rfl (ih hnd.2)).trans ?_
    isplit
    · iintro ⟨H0, Htl⟩; iapply BigSepL.bigSepL_cons.mpr; iframe H0 Htl
    · iintro H; iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ r => symBInnerTokBag krate L S γt [r] e)).mp; iexact H

theorem symBInnerTokBag_split_pairwise (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (e : SymBValEntry) :
    ∀ (Rs : List (List RegionVar)), Rs.Pairwise List.Disjoint →
      symBInnerTokBag krate L S γt Rs.flatten e ⊣⊢@{IProp GF}
        [∗list] R ∈ Rs, symBInnerTokBag krate L S γt R e
  | [], _ => (symBInnerTokBag_empty krate L S γt e).trans BigSepL.bigSepL_nil.symm
  | R :: Rs, hp => by
    rw [List.pairwise_cons] at hp
    have hdisj : R.Disjoint Rs.flatten := fun x hx hm => by
      obtain ⟨R', hR', hm'⟩ := List.mem_flatten.mp hm
      exact hp.1 R' hR' hx hm'
    simp only [List.flatten_cons]
    refine (symBInnerTokBag_split_append krate L S γt hdisj e).trans ?_
    refine (BI.sep_congr .rfl (symBInnerTokBag_split_pairwise krate L S γt e Rs hp.2)).trans ?_
    isplit
    · iintro ⟨H0, Htl⟩; iapply BigSepL.bigSepL_cons.mpr; iframe H0 Htl
    · iintro H; iapply (BigSepL.bigSepL_cons (PROP := IProp GF) (Φ := fun _ R => symBInnerTokBag krate L S γt R e)).mp; iexact H

theorem symBInnerTokBag_split_of_set_union (krate : Crate) (L : LLBC.Loan → LLBC.Loan)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (e : SymBValEntry)
    {rs R₁ R₂ : List RegionVar} (hdisj : R₁.Disjoint R₂)
    (hcov : ∀ r, rs.contains r = (R₁.contains r || R₂.contains r)) :
    symBInnerTokBag krate L S γt rs e ⊣⊢@{IProp GF}
      symBInnerTokBag krate L S γt R₁ e ∗ symBInnerTokBag krate L S γt R₂ e := by
  have heq : ∀ r, rs.contains r = (R₁ ++ R₂).contains r := fun r => by
    simpa [List.contains_eq_mem, List.mem_append] using hcov r
  rw [symBInnerTokBag_eq_of_set_eq krate L S γt heq e]
  exact symBInnerTokBag_split_append krate L S γt hdisj e

/-- Semantic Iris resource invariant for a single `AbsProjEntry` inside `RegionAbs.entries`:
    - `.borrowMut ℓ v`: `emp` for `.ignored _`, otherwise existential `OwnValLoanFrac` at `v`.
    - `.loanShr ℓ snap`: mirrors `OwnValLoanFrac (.loanShr ℓ snap)` (retaining inner
      `OwnValLoanFrac` when unpinned or `.compound` with `ownsSnap = false`).
    - `.borrowShr ℓ _`: existential fractional pin token `e.tokOf γt q (L ℓ)`.
    - `.projBorrows σ _ R`: `typedValShrTokBag` at `(e.valSym, e.origTy)` when `Γ_symB.get? σ = some e`,
      `emp` when `σ` is an external caller symbolic variable (`!A.canEnd`).
    - `.loanMut` / `.projLoans` / `.symProj`: `emp`. -/
noncomputable def InterpAbsEntry (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) : AbsProjEntry → IProp GF
  | .loanMut _ _ => iprop(emp)
  | .borrowMut _ v =>
    match v with
    | .ignored _ => iprop(emp)
    | _ => iprop(∃ (F : BorShrFracMap) (τ_v : SymTy) (v_llbc : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ_v v_llbc)
  | .loanShr ℓ snap =>
    match S.get? (L ℓ) with
    | some e =>
      if e.ownsSnap then iprop(emp)
      else iprop(∃ (F_in : BorShrFracMap) (τ_s : SymTy),
        OwnValLoanFrac env L Γ Γ_symB S γt F_in snap τ_s e.valLlbc)
    | none => iprop(∃ (F_in : BorShrFracMap) (τ_s : SymTy) (u_snap : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt F_in snap τ_s u_snap)
  | .borrowShr ℓ _ =>
    match S.get? (L ℓ) with
    | some e => iprop(∃ q : Qp, e.tokOf γt q (L ℓ))
    | none => iprop(⌜False⌝)
  | .projLoans _ _ _ => iprop(emp)
  | .projBorrows σ _ R =>
    match Γ_symB.get? σ with
    | some e =>
      iprop(typedValShrTokBag env.krate L S γt R e.fracMap e.valSym e.origTy ∗
        symBInnerTokBag env.krate L S γt R e)
    | none => iprop(emp)
  | .symProj _ _ _ _ => iprop(emp)

/-- List-level `InterpAbsEntry` (`[∗list]`) for `RegionAbs.entries`. -/
noncomputable def InterpAbsEntries (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (es : List AbsProjEntry) : IProp GF :=
  [∗list] e ∈ es, InterpAbsEntry env L Γ Γ_symB S γt e

@[simp] theorem InterpAbsEntries_nil (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) :
    InterpAbsEntries env L Γ Γ_symB S γt [] ⊣⊢@{IProp GF} emp := by
  unfold InterpAbsEntries; exact BigSepL.bigSepL_nil

theorem InterpAbsEntries_cons (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (e : AbsProjEntry) (es : List AbsProjEntry) :
    InterpAbsEntries env L Γ Γ_symB S γt (e :: es) ⊣⊢@{IProp GF}
      InterpAbsEntry env L Γ Γ_symB S γt e ∗ InterpAbsEntries env L Γ Γ_symB S γt es := by
  unfold InterpAbsEntries; exact BigSepL.bigSepL_cons

theorem InterpAbsEntries_append (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (es₁ es₂ : List AbsProjEntry) :
    InterpAbsEntries env L Γ Γ_symB S γt (es₁ ++ es₂) ⊣⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt es₁ ∗ InterpAbsEntries env L Γ Γ_symB S γt es₂ := by
  induction es₁ with
  | nil =>
    simp only [List.nil_append]
    exact (BI.sep_congr (InterpAbsEntries_nil env L Γ Γ_symB S γt) .rfl).trans BI.emp_sep |>.symm
  | cons e es₁ ih =>
    simp only [List.cons_append]
    refine (InterpAbsEntries_cons env L Γ Γ_symB S γt e (es₁ ++ es₂)).trans ?_
    refine BI.BiEntails.trans (BI.sep_congr .rfl ih) ?_
    refine BI.sep_assoc.symm.trans ?_
    exact BI.sep_congr (InterpAbsEntries_cons env L Γ Γ_symB S γt e es₁).symm .rfl

theorem InterpAbsEntries_perm (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) {es₁ es₂ : List AbsProjEntry} (hperm : es₁.Perm es₂) :
    InterpAbsEntries env L Γ Γ_symB S γt es₁ ⊣⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt es₂ := by
  unfold InterpAbsEntries; exact BigSepL.bigSepL_perm hperm

def ovsAbsEntryContainsSymB : AbsProjEntry → SymId → Bool
  | .borrowMut _ v, σ | .loanShr _ v, σ => v.containsSymB σ
  | .projBorrows σ' _ _, σ => σ == σ'
  | _, _ => false

theorem ovs_interpAbsEntry_borrowMut_ne_ignored (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (ℓ : LLBC.Loan) (v : SymVal)
    (hne : ∀ t, v ≠ .ignored t) :
    InterpAbsEntry env L Γ Γ_symB S γt (.borrowMut ℓ v) =
      iprop(∃ (F : BorShrFracMap) (τ_v : SymTy) (v_llbc : LLBCVal),
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ_v v_llbc) := by
  cases v <;> try rfl
  exact absurd rfl (hne _)

/-- Context congruence for a single `AbsProjEntry`. -/
theorem InterpAbsEntry_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) {e : AbsProjEntry}
    (hL : ∀ ℓ, e.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ σ, e.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ σ, ovsAbsEntryContainsSymB e σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ σ entry, ovsAbsEntryContainsSymB e σ = true → Γ_symB₁.get? σ = some entry →
      (∀ ℓ, entry.valSym.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', entry.valSym.containsSym σ' = true → Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hSymB_inner : ∀ σ entry v_in F_in, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = some entry → entry.innerSnap? = some (v_in, F_in) →
      (∀ ℓ, v_in.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) ∧
      (∀ ℓ, (v_in.containsLoanShr ℓ = true ∨ v_in.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    InterpAbsEntry env L₁ Γ₁ Γ_symB₁ S₁ γt e ⊣⊢@{IProp GF}
      InterpAbsEntry env L₂ Γ₂ Γ_symB₂ S₂ γt e := by
  cases e with
  | loanMut _ _ | projLoans _ _ _ | symProj _ _ _ _ => exact .rfl
  | projBorrows σ ty R =>
    dsimp only [InterpAbsEntry]
    have hget : Γ_symB₁.get? σ = Γ_symB₂.get? σ := hΓ_symB σ (by simp [ovsAbsEntryContainsSymB])
    cases h1 : Γ_symB₁.get? σ with
    | none => rw [← hget, h1]; exact .rfl
    | some entry =>
      rw [← hget, h1]; dsimp only
      obtain ⟨hL', _, hS'⟩ := hSymB_ext σ entry (by simp [ovsAbsEntryContainsSymB]) h1
      rw [typedValShrTokBag_congr env.krate γt R entry.fracMap entry.valSym entry.origTy
        (fun ℓ hℓ => ⟨hL' ℓ (SymVal.containsLoan_of_containsBorrowShrRes hℓ), hS' ℓ (Or.inr hℓ)⟩)]
      rw [symBInnerTokBag_congr env.krate γt R entry (fun v_in F_in hsn ℓ hℓ =>
        let h := hSymB_inner σ entry v_in F_in (by simp [ovsAbsEntryContainsSymB]) h1 hsn
        ⟨h.1 ℓ (SymVal.containsLoan_of_containsBorrowShrRes hℓ), h.2 ℓ (Or.inr hℓ)⟩)]
      exact .rfl
  | borrowMut ℓ val =>
    by_cases hig : ∃ t, val = .ignored t
    · obtain ⟨t, rfl⟩ := hig
      dsimp only [InterpAbsEntry]; exact .rfl
    · have hne : ∀ t, val ≠ .ignored t := fun t h => hig ⟨t, h⟩
      rw [ovs_interpAbsEntry_borrowMut_ne_ignored env L₁ Γ₁ Γ_symB₁ S₁ γt ℓ val hne,
          ovs_interpAbsEntry_borrowMut_ne_ignored env L₂ Γ₂ Γ_symB₂ S₂ γt ℓ val hne]
      have hcongr (F : BorShrFracMap) (τ_v : SymTy) (v_llbc : LLBCVal) :
          OwnValLoanFrac env L₁ Γ₁ Γ_symB₁ S₁ γt F val τ_v v_llbc ⊣⊢@{IProp GF}
            OwnValLoanFrac env L₂ Γ₂ Γ_symB₂ S₂ γt F val τ_v v_llbc :=
        OwnValLoanFrac_congr_ctx env γt
          (fun ℓ' hl => hL ℓ' (by simp [AbsProjEntry.containsLoan, hl]))
          (fun σ hs => hΓ σ (by simp [AbsProjEntry.containsSym, hs]))
          (fun σ hs => hΓ_symB σ (by simpa [ovsAbsEntryContainsSymB] using hs))
          (fun σ entry hs => hSymB_ext σ entry (by simpa [ovsAbsEntryContainsSymB] using hs))
          (fun ℓ' ho => hS ℓ' (ho.elim
            (fun h => Or.inl (by simp [AbsProjEntry.containsLoanShr, h]))
            (fun h => Or.inr (by simp [AbsProjEntry.containsBorrowShrRes, h]))))
          (fun _ _ => rfl)
      isplit <;> iintro ⟨%F, %τ_v, %v_llbc, H⟩ <;> iexists F, τ_v, v_llbc
      · iapply (hcongr F τ_v v_llbc).mp; iexact H
      · iapply (hcongr F τ_v v_llbc).mpr; iexact H
  | loanShr ℓ snap =>
    dsimp only [InterpAbsEntry]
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
      isplit <;> iintro ⟨%F_in, %τ_s, %u_s, H⟩ <;> iexists F_in, τ_s, u_s
      · iapply (hcongr F_in τ_s u_s).mp; iexact H
      · iapply (hcongr F_in τ_s u_s).mpr; iexact H
    | some pin =>
      cases hos : pin.ownsSnap with
      | false =>
        simp only [hos, Bool.false_eq_true, ↓reduceIte]
        isplit <;> iintro ⟨%F_in, %τ_s, H⟩ <;> iexists F_in, τ_s
        · iapply (hcongr F_in τ_s pin.valLlbc).mp; iexact H
        · iapply (hcongr F_in τ_s pin.valLlbc).mpr; iexact H
      | true => simp only [hos, ↓reduceIte]; exact .rfl
  | borrowShr ℓ _ =>
    dsimp only [InterpAbsEntry]
    rw [hS ℓ (Or.inr (by simp [AbsProjEntry.containsBorrowShrRes])),
        hL ℓ (by simp [AbsProjEntry.containsLoan])]
    exact .rfl

/-- Context congruence for `InterpAbsEntries` (`es : List AbsProjEntry`). -/
theorem InterpAbsEntries_congr_ctx (env : HiTypeEnv T GF Eff pc)
    {L₁ L₂ : LLBC.Loan → LLBC.Loan} {Γ₁ Γ₂ : SymValTypedEnv T GF Eff pc}
    {Γ_symB₁ Γ_symB₂ : SymBValEnv} {S₁ S₂ : ShrLoanPin T GF Eff pc}
    (γt : LLBCThreadId) {es : List AbsProjEntry}
    (hL : ∀ e ∈ es, ∀ ℓ, e.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ)
    (hΓ : ∀ e ∈ es, ∀ σ, e.containsSym σ = true → Γ₁.get? σ = Γ₂.get? σ)
    (hΓ_symB : ∀ e ∈ es, ∀ σ, ovsAbsEntryContainsSymB e σ = true → Γ_symB₁.get? σ = Γ_symB₂.get? σ)
    (hSymB_ext : ∀ e ∈ es, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = some entry →
      (∀ ℓ, entry.valSym.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) ∧
      (∀ σ', entry.valSym.containsSym σ' = true → Γ₁.get? σ' = Γ₂.get? σ') ∧
      (∀ ℓ, (entry.valSym.containsLoanShr ℓ = true ∨ entry.valSym.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hSymB_inner : ∀ e ∈ es, ∀ σ entry v_in F_in, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB₁.get? σ = some entry → entry.innerSnap? = some (v_in, F_in) →
      (∀ ℓ, v_in.containsLoan ℓ = true → L₁ ℓ = L₂ ℓ) ∧
      (∀ ℓ, (v_in.containsLoanShr ℓ = true ∨ v_in.containsBorrowShrRes ℓ = true) →
        S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)))
    (hS : ∀ e ∈ es, ∀ ℓ, (e.containsLoanShr ℓ = true ∨ e.containsBorrowShrRes ℓ = true) →
      S₁.get? (L₁ ℓ) = S₂.get? (L₂ ℓ)) :
    InterpAbsEntries env L₁ Γ₁ Γ_symB₁ S₁ γt es ⊣⊢@{IProp GF}
      InterpAbsEntries env L₂ Γ₂ Γ_symB₂ S₂ γt es := by
  induction es with
  | nil => exact (InterpAbsEntries_nil ..).trans (InterpAbsEntries_nil ..).symm
  | cons e es ih =>
    refine (InterpAbsEntries_cons ..).trans ?_
    refine BI.BiEntails.trans (BI.sep_congr
      (InterpAbsEntry_congr_ctx env γt (hL e (.head _)) (hΓ e (.head _))
        (hΓ_symB e (.head _)) (hSymB_ext e (.head _)) (hSymB_inner e (.head _)) (hS e (.head _)))
      (ih (fun g hg => hL g (.tail _ hg)) (fun g hg => hΓ g (.tail _ hg))
        (fun g hg => hΓ_symB g (.tail _ hg)) (fun g hg => hSymB_ext g (.tail _ hg))
        (fun g hg => hSymB_inner g (.tail _ hg)) (fun g hg => hS g (.tail _ hg)))) ?_
    exact (InterpAbsEntries_cons ..).symm

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_substLoan_eq_ignored_iff (ℓ_new ℓ_old : LLBC.Loan) (v : SymVal) (t : SymTy) :
    v.substLoan ℓ_new ℓ_old = .ignored t ↔ v = .ignored t := by
  cases v <;> simp [SymVal.substLoan]

omit [Target T] [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] in
theorem ovs_substLoan_loan_eq {L L' : LLBC.Loan → LLBC.Loan} {ℓ_new ℓ_old ℓ : LLBC.Loan}
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ', ℓ' ≠ ℓ_new → L' ℓ' = L ℓ')
    (hne : ℓ ≠ ℓ_new) : L' (if ℓ == ℓ_old then ℓ_new else ℓ) = L ℓ := by
  by_cases h : ℓ = ℓ_old
  · subst h; simp [hL_new]
  · simp [beq_false_of_ne h, hL_ne ℓ hne]

/-- 0-step loan substitution (`AbsProjEntry.substLoan ℓ_new ℓ_old`) preservation on `InterpAbsEntry`. -/
theorem InterpAbsEntry_substLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (e : AbsProjEntry) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : e.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false)
    (hfresh_symB_inner : ∀ σ entry v_in F_in, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB.get? σ = some entry → entry.innerSnap? = some (v_in, F_in) →
      v_in.containsLoan ℓ_new = false) :
    InterpAbsEntry env L' Γ Γ_symB S γt (e.substLoan ℓ_new ℓ_old) ⊣⊢@{IProp GF}
      InterpAbsEntry env L Γ Γ_symB S γt e := by
  cases e with
  | loanMut _ _ | projLoans _ _ _ | symProj _ _ _ _ =>
    dsimp only [AbsProjEntry.substLoan, InterpAbsEntry]; exact .rfl
  | projBorrows σ ty R =>
    dsimp only [AbsProjEntry.substLoan, InterpAbsEntry]
    cases hget : Γ_symB.get? σ with
    | none => exact .rfl
    | some entry =>
      dsimp only
      have hfr := hfresh_symB σ entry (by simp [ovsAbsEntryContainsSymB]) hget
      rw [typedValShrTokBag_congr env.krate γt R entry.fracMap entry.valSym entry.origTy
        (fun ℓ hℓ => by
          have hne : ℓ ≠ ℓ_new := fun heq => by
            subst heq
            have hcl := SymVal.containsLoan_of_containsBorrowShrRes hℓ
            rw [hfr] at hcl; cases hcl
          exact ⟨hL_ne ℓ hne, by rw [hL_ne ℓ hne]⟩)]
      rw [symBInnerTokBag_congr env.krate γt R entry (fun v_in F_in hsn ℓ hℓ => by
        have hfr_in := hfresh_symB_inner σ entry v_in F_in (by simp [ovsAbsEntryContainsSymB]) hget hsn
        have hne : ℓ ≠ ℓ_new := fun heq => by
          subst heq
          have hcl := SymVal.containsLoan_of_containsBorrowShrRes hℓ
          rw [hfr_in] at hcl; cases hcl
        exact ⟨hL_ne ℓ hne, by rw [hL_ne ℓ hne]⟩)]
      exact .rfl
  | borrowMut ℓ val =>
    dsimp only [AbsProjEntry.substLoan]
    by_cases hig : ∃ t, val = .ignored t
    · obtain ⟨t, rfl⟩ := hig
      simp [SymVal.substLoan, InterpAbsEntry]
    · have hne_ig : ∀ t, val ≠ .ignored t := fun t h => hig ⟨t, h⟩
      have hne_sub : ∀ t, val.substLoan ℓ_new ℓ_old ≠ .ignored t := fun t heq => by
        rw [ovs_substLoan_eq_ignored_iff] at heq; exact hne_ig t heq
      rw [ovs_interpAbsEntry_borrowMut_ne_ignored env L' Γ Γ_symB S γt _ _ hne_sub,
          ovs_interpAbsEntry_borrowMut_ne_ignored env L Γ Γ_symB S γt _ _ hne_ig]
      have hfr_v : val.containsLoan ℓ_new = false := by
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfresh
        exact hfresh.2
      have hfr_symB : ∀ σ entry, val.containsSymB σ = true →
          Γ_symB.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false :=
        fun σ entry hs => hfresh_symB σ entry (by simpa [ovsAbsEntryContainsSymB] using hs)
      isplit
      · iintro ⟨%F', %τ_v, %v_llbc, H⟩
        let F_un : BorShrFracMap := ⟨fun p ℓ' => F'.get? p (if ℓ' == ℓ_old then ℓ_new else ℓ')⟩
        iexists F_un, τ_v, v_llbc
        iapply (OwnValLoanFrac_substLoan env Γ Γ_symB S γt (F := F_un) (F' := F') val τ_v v_llbc
          ℓ_new ℓ_old hL_new hL_ne hfr_v hfr_symB (fun _ _ _ => rfl)).mp
        iexact H
      · iintro ⟨%F, %τ_v, %v_llbc, H⟩
        iexists F.renameLoan ℓ_new ℓ_old, τ_v, v_llbc
        iapply (OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt F val τ_v v_llbc ℓ_new ℓ_old
          hL_new hL_ne hfr_v hfr_symB).mpr
        iexact H
  | loanShr ℓ snap =>
    dsimp only [AbsProjEntry.substLoan, InterpAbsEntry]
    simp only [AbsProjEntry.containsLoan, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hfresh
    have hL_eq := ovs_substLoan_loan_eq hL_new hL_ne hfresh.1.symm
    have hfr_symB : ∀ σ entry, snap.containsSymB σ = true →
        Γ_symB.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false :=
      fun σ entry hs => hfresh_symB σ entry (by simpa [ovsAbsEntryContainsSymB] using hs)
    rw [hL_eq]
    cases S.get? (L ℓ) with
    | none =>
      isplit
      · iintro ⟨%F', %τ_s, %u_s, H⟩
        let F_un : BorShrFracMap := ⟨fun p ℓ' => F'.get? p (if ℓ' == ℓ_old then ℓ_new else ℓ')⟩
        iexists F_un, τ_s, u_s
        iapply (OwnValLoanFrac_substLoan env Γ Γ_symB S γt (F := F_un) (F' := F') snap τ_s u_s
          ℓ_new ℓ_old hL_new hL_ne hfresh.2 hfr_symB (fun _ _ _ => rfl)).mp
        iexact H
      · iintro ⟨%F_in, %τ_s, %u_s, H⟩
        iexists F_in.renameLoan ℓ_new ℓ_old, τ_s, u_s
        iapply (OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt F_in snap τ_s u_s ℓ_new ℓ_old
          hL_new hL_ne hfresh.2 hfr_symB).mpr
        iexact H
    | some pin =>
      cases hos : pin.ownsSnap with
      | false =>
        simp only [hos, Bool.false_eq_true, ↓reduceIte]
        isplit
        · iintro ⟨%F', %τ_s, H⟩
          let F_un : BorShrFracMap := ⟨fun p ℓ' => F'.get? p (if ℓ' == ℓ_old then ℓ_new else ℓ')⟩
          iexists F_un, τ_s
          iapply (OwnValLoanFrac_substLoan env Γ Γ_symB S γt (F := F_un) (F' := F') snap τ_s
            pin.valLlbc ℓ_new ℓ_old hL_new hL_ne hfresh.2 hfr_symB (fun _ _ _ => rfl)).mp
          iexact H
        · iintro ⟨%F_in, %τ_s, H⟩
          iexists F_in.renameLoan ℓ_new ℓ_old, τ_s
          iapply (OwnValLoanFrac_substLoan_rename env Γ Γ_symB S γt F_in snap τ_s pin.valLlbc
            ℓ_new ℓ_old hL_new hL_ne hfresh.2 hfr_symB).mpr
          iexact H
      | true => simp only [hos, ↓reduceIte]; exact .rfl
  | borrowShr ℓ ty =>
    dsimp only [AbsProjEntry.substLoan, InterpAbsEntry]
    have hne : ℓ ≠ ℓ_new := fun heq => by subst heq; simp [AbsProjEntry.containsLoan] at hfresh
    rw [ovs_substLoan_loan_eq hL_new hL_ne hne]
    exact .rfl

/-- List-level `substLoan` preservation on `InterpAbsEntries`. -/
theorem InterpAbsEntries_substLoan (env : HiTypeEnv T GF Eff pc)
    {L L' : LLBC.Loan → LLBC.Loan} (Γ : SymValTypedEnv T GF Eff pc)
    (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId)
    (es : List AbsProjEntry) (ℓ_new ℓ_old : LLBC.Loan)
    (hL_new : L' ℓ_new = L ℓ_old) (hL_ne : ∀ ℓ, ℓ ≠ ℓ_new → L' ℓ = L ℓ)
    (hfresh : ∀ e ∈ es, e.containsLoan ℓ_new = false)
    (hfresh_symB : ∀ e ∈ es, ∀ σ entry, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB.get? σ = some entry → entry.valSym.containsLoan ℓ_new = false)
    (hfresh_symB_inner : ∀ e ∈ es, ∀ σ entry v_in F_in, ovsAbsEntryContainsSymB e σ = true →
      Γ_symB.get? σ = some entry → entry.innerSnap? = some (v_in, F_in) →
      v_in.containsLoan ℓ_new = false) :
    InterpAbsEntries env L' Γ Γ_symB S γt (es.map (AbsProjEntry.substLoan ℓ_new ℓ_old)) ⊣⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt es := by
  induction es with
  | nil => simp only [List.map_nil]; exact .rfl
  | cons e es ih =>
    simp only [List.map_cons]
    refine (InterpAbsEntries_cons ..).trans ?_
    refine BI.BiEntails.trans (BI.sep_congr
      (InterpAbsEntry_substLoan env Γ Γ_symB S γt e ℓ_new ℓ_old hL_new hL_ne
        (hfresh e (.head _)) (hfresh_symB e (.head _)) (hfresh_symB_inner e (.head _)))
      (ih (fun g hg => hfresh g (.tail _ hg)) (fun g hg => hfresh_symB g (.tail _ hg))
        (fun g hg => hfresh_symB_inner g (.tail _ hg)))) ?_
    exact (InterpAbsEntries_cons ..).symm

theorem ovs_OwnValLoanFrac_borrowMut_inner (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (val : SymVal) (ρ : RegionVar) (innerTy : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ val) (.ref ρ innerTy .Mut) v_llbc ⊢@{IProp GF}
      ∃ v_in : LLBCVal, OwnValLoanFrac env L Γ Γ_symB S γt F.atInner val innerTy v_in := by
  cases hr : env.resolveSem? innerTy with
  | none =>
    by_cases huns : isUnsizedTarget env innerTy = true
    · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
      simp only [huns, ↓reduceIte, hr]
      iintro %hf; cases hf
    · have hsized : isUnsizedTarget env innerTy = false := Bool.eq_false_iff.mpr huns
      refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ val ρ innerTy v_llbc hsized).1.trans ?_
      iintro ⟨%v_in, _, Hin⟩
      iexists v_in; iexact Hin
  | some I =>
    by_cases hunsized : I.resolvedTy.pointee.layout.isSized = false
    · refine (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ val ρ innerTy v_llbc
        hr hunsized).1.trans ?_
      iintro ⟨%ℓ_w, %p', %v_in, _, _, _, _, Hin⟩
      iexists v_in; iexact Hin
    · have hsized : isUnsizedTarget env innerTy = false := by
        cases hsz : I.resolvedTy.pointee.layout.isSized
        · exact absurd hsz hunsized
        · simp [isUnsizedTarget, hr, hsz]
      refine (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ val ρ innerTy v_llbc hsized).1.trans ?_
      iintro ⟨%v_in, _, Hin⟩
      iexists v_in; iexact Hin

theorem ovs_OwnValLoanFrac_to_borrowMut_entry (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (val : SymVal) (τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowMut ℓ val) τ v_llbc ⊢@{IProp GF}
      InterpAbsEntry env L Γ Γ_symB S γt (.borrowMut ℓ val) := by
  have hnot : ∀ t ℓ' σ snap, SymVal.borrowMut ℓ val ≠ .bot t ∧ SymVal.borrowMut ℓ val ≠ .loanMut ℓ' t ∧
      SymVal.borrowMut ℓ val ≠ .ignored t ∧ SymVal.borrowMut ℓ val ≠ .sym σ t ∧
      SymVal.borrowMut ℓ val ≠ .symB σ t ∧ SymVal.borrowMut ℓ val ≠ .loanShr ℓ' snap := by
    intro _ _ _ _; exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowMut ℓ val) v_llbc hnot τ).1.trans ?_
  by_cases hig : ∃ t, val = .ignored t
  · obtain ⟨t, rfl⟩ := hig
    unfold InterpAbsEntry; iintro _; itrivial
  · have hne : ∀ t, val ≠ .ignored t := fun t h => hig ⟨t, h⟩
    rw [ovs_interpAbsEntry_borrowMut_ne_ignored env L Γ Γ_symB S γt ℓ val hne]
    cases hs : ovsStripPatterns τ with
    | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
    | ref ρ innerTy k =>
      cases k with
      | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | Mut =>
        refine (ovs_OwnValLoanFrac_borrowMut_inner env L Γ Γ_symB S γt F ℓ val ρ innerTy v_llbc).trans ?_
        iintro ⟨%v_in, Hin⟩
        iexists F.atInner, innerTy, v_in; iexact Hin
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

theorem ovs_OwnValLoanFrac_to_loanShr_entry (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (snap : SymVal) (τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.loanShr ℓ snap) τ v_llbc ⊢@{IProp GF}
      InterpAbsEntry env L Γ Γ_symB S γt (.loanShr ℓ snap) := by
  unfold InterpAbsEntry; dsimp only
  cases hp : S.get? (L ℓ) with
  | none =>
    dsimp only
    refine (OwnValLoanFrac_loanShr_unfolded_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp).1.trans ?_
    iintro ⟨%u_s, _, Hs⟩
    iexists F.atInner, τ, u_s; iexact Hs
  | some pin =>
    dsimp only
    cases hos : pin.ownsSnap with
    | true =>
      simp only [↓reduceIte]; iintro _; itrivial
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine (OwnValLoanFrac_loanShr_compound_iff env L Γ Γ_symB S γt F ℓ snap τ v_llbc hp hos).1.trans ?_
      iintro ⟨_, Hs⟩
      iexists F.atInner, τ; iexact Hs

theorem ovs_OwnValLoanFrac_to_borrowShr_entry (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap)
    (ℓ : LLBC.Loan) (ty : SymTy) (τ : SymTy) (v_llbc : LLBCVal) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.borrowShr ℓ ty) τ v_llbc ⊢@{IProp GF}
      InterpAbsEntry env L Γ Γ_symB S γt (.borrowShr ℓ ty) := by
  have hnot : ∀ t ℓ' σ snap, SymVal.borrowShr ℓ ty ≠ .bot t ∧ SymVal.borrowShr ℓ ty ≠ .loanMut ℓ' t ∧
      SymVal.borrowShr ℓ ty ≠ .ignored t ∧ SymVal.borrowShr ℓ ty ≠ .sym σ t ∧
      SymVal.borrowShr ℓ ty ≠ .symB σ t ∧ SymVal.borrowShr ℓ ty ≠ .loanShr ℓ' snap := by
    intro _ _ _ _; exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowShr ℓ ty) v_llbc hnot τ).1.trans ?_
  cases hs : ovsStripPatterns τ with
  | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
  | ref ρ innerTy k =>
    cases k with
    | Mut => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | Shared =>
      unfold InterpAbsEntry; dsimp only
      cases hp : S.get? (L ℓ) with
      | none =>
        dsimp only
        unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hp]; exact .rfl
      | some pin =>
        dsimp only
        refine (OwnValLoanFrac_borrowShr_tokOf env L Γ Γ_symB S γt F ℓ ty ρ innerTy v_llbc hp).trans ?_
        iintro ⟨%ℓ_w, %q, _, Htok⟩
        iexists q; iexact Htok
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

mutual
  /-- Convert `OwnValLoanFrac` at `v` into `InterpAbsEntries` for `valToAbsEntries? v = some es`. -/
  theorem OwnValLoanFrac_valToAbsEntries (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (F : BorShrFracMap) :
      ∀ (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal) (es : List AbsProjEntry),
        SymBOrigTyOk env.krate Γ_symB v τ →
        (∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) →
        valToAbsEntries? v = some es →
        OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
          InterpAbsEntries env L Γ Γ_symB S γt es
    | .bool _, _, _, es, _, _, hve | .int _ _, _, _, es, _, _, hve | .char _, _, _, es, _, _, hve
    | .fnDef _, _, _, es, _, _, hve | .boxDerefPtr _ _, _, _, es, _, _, hve | .bot _, _, _, es, _, _, hve
    | .sym _ _, _, _, es, _, _, hve | .ignored _, _, _, es, _, _, hve | .borrowFake _, _, _, es, _, _, hve => by
      simp only [valToAbsEntries?, Option.some.injEq] at hve; subst hve
      iintro _; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | .loanMut ℓ ty, _, _, es, _, _, hve => by
      simp only [valToAbsEntries?, Option.some.injEq] at hve; subst hve
      iintro _
      iapply (InterpAbsEntries_cons ..).mpr
      isplitl []; · { unfold InterpAbsEntry; itrivial }
      iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | .borrowMut ℓ val, τ, v_llbc, es, _, _, hve => by
      simp only [valToAbsEntries?, Option.some.injEq] at hve; subst hve
      refine (ovs_OwnValLoanFrac_to_borrowMut_entry env L Γ Γ_symB S γt F ℓ val τ v_llbc).trans ?_
      iintro H
      iapply (InterpAbsEntries_cons ..).mpr
      isplitl [H]; · iexact H
      iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | .loanShr ℓ snap, τ, v_llbc, es, _, _, hve => by
      simp only [valToAbsEntries?, Option.some.injEq] at hve; subst hve
      refine (ovs_OwnValLoanFrac_to_loanShr_entry env L Γ Γ_symB S γt F ℓ snap τ v_llbc).trans ?_
      iintro H
      iapply (InterpAbsEntries_cons ..).mpr
      isplitl [H]; · iexact H
      iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | .borrowShr ℓ ty, τ, v_llbc, es, _, _, hve => by
      simp only [valToAbsEntries?, Option.some.injEq] at hve; subst hve
      refine (ovs_OwnValLoanFrac_to_borrowShr_entry env L Γ Γ_symB S γt F ℓ ty τ v_llbc).trans ?_
      iintro H
      iapply (InterpAbsEntries_cons ..).mpr
      isplitl [H]; · iexact H
      iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | .symB σ ty, τ, v_llbc, es, hOrig, hnoIn, hve => by
      simp only [valToAbsEntries?] at hve
      split at hve
      · simp only [Option.some.injEq] at hve; subst hve
        iintro _; iapply (InterpAbsEntries_nil ..).mpr; itrivial
      · simp only [Option.some.injEq] at hve; subst hve
        refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ ty τ v_llbc).1.trans ?_
        iintro ⟨%e, %hget, Hval⟩
        rw [SymBOrigTyOk] at hOrig
        have horig : e.origTy = τ := hOrig e hget
        have hnone : e.innerSnap? = none := hnoIn σ e (by simp [SymVal.containsSymB]) hget
        iapply (InterpAbsEntries_cons ..).mpr
        isplitl [Hval]
        · dsimp only [InterpAbsEntry]; rw [hget]; dsimp only; rw [horig]
          isplitl [Hval]
          · iapply OwnValLoanFrac_to_typedValShrTokBag; iexact Hval
          · unfold symBInnerTokBag; rw [hnone]; itrivial
        · iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | .borrowRes _ _, _, _, _, _, _, hve => by simp [valToAbsEntries?] at hve
    | .box inner, τ, v_llbc, es, hOrig, hnoIn, hve => by
      simp only [valToAbsEntries?] at hve
      have hnot : ∀ t ℓ' σ snap, SymVal.box inner ≠ .bot t ∧ SymVal.box inner ≠ .loanMut ℓ' t ∧
          SymVal.box inner ≠ .ignored t ∧ SymVal.box inner ≠ .sym σ t ∧
          SymVal.box inner ≠ .symB σ t ∧ SymVal.box inner ≠ .loanShr ℓ' snap := by
        intro _ _ _ _; exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box inner) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        have hOrig' : SymBOrigTyOk env.krate Γ_symB inner innerTy := by
          simpa [SymBOrigTyOk, hs] using hOrig
        have hnoIn' : ∀ σ e, inner.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
          fun σ e h => hnoIn σ e (by simpa [SymVal.containsSymB] using h)
        cases v_llbc with
        | box p_heap inner_v =>
          exact (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F inner innerTy p_heap inner_v).1.trans
            (OwnValLoanFrac_valToAbsEntries env L Γ Γ_symB S γt F.atInner inner innerTy inner_v es hOrig' hnoIn' hve)
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .tuple fs, τ, v_llbc, es, hOrig, hnoIn, hve => by
      simp only [valToAbsEntries?] at hve
      have hnot : ∀ t ℓ' σ snap, SymVal.tuple fs ≠ .bot t ∧ SymVal.tuple fs ≠ .loanMut ℓ' t ∧
          SymVal.tuple fs ≠ .ignored t ∧ SymVal.tuple fs ≠ .sym σ t ∧
          SymVal.tuple fs ≠ .symB σ t ∧ SymVal.tuple fs ≠ .loanShr ℓ' snap := by
        intro _ _ _ _; exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      have hnoIn' : ∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
        fun f hf σ e hs => hnoIn σ e (by
          simp only [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, hs⟩)
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | tuple τs =>
        have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs τs := by
          simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | tuple vs =>
          refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          iapply (ovs_OwnValLoanFracList_valToAbsEntries env L Γ Γ_symB S γt F 0 fs τs vs es hOrig' hnoIn' hve)
          iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          cases hst : structFieldSymTys? env.krate id rs ts cs trs with
          | none =>
            unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]
            iintro %hf; cases hf
          | some fTys =>
            have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs fTys := by
              simpa [SymBOrigTyOk, hs, hst] using hOrig
            refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).1.trans ?_
            iintro ⟨_, Hlist⟩
            iapply (ovs_OwnValLoanFracList_valToAbsEntries env L Γ Γ_symB S γt F 0 fs fTys vs es hOrig' hnoIn' hve)
            iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .variant tyId vid disc fs, τ, v_llbc, es, hOrig, hnoIn, hve => by
      simp only [valToAbsEntries?] at hve
      have hnot : ∀ t ℓ' σ snap, SymVal.variant tyId vid disc fs ≠ .bot t ∧
          SymVal.variant tyId vid disc fs ≠ .loanMut ℓ' t ∧
          SymVal.variant tyId vid disc fs ≠ .ignored t ∧
          SymVal.variant tyId vid disc fs ≠ .sym σ t ∧
          SymVal.variant tyId vid disc fs ≠ .symB σ t ∧
          SymVal.variant tyId vid disc fs ≠ .loanShr ℓ' snap := by
        intro _ _ _ _; exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      have hnoIn' : ∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
        fun f hf σ e hs => hnoIn σ e (by
          simp only [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, hs⟩)
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.variant tyId vid disc fs)
        v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          by_cases h1 : tyId = tyId'
          · by_cases h2 : disc = d'
            · subst h1 h2
              cases hen : enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs with
              | none =>
                unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]
                iintro %hf; cases hf
              | some vTys =>
                have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs vTys := by
                  simpa [SymBOrigTyOk, hs, hen] using hOrig
                refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tyId vid disc fs rs ts cs trs
                  vs hen).1.trans ?_
                iintro ⟨_, Hlist⟩
                iapply (ovs_OwnValLoanFracList_valToAbsEntries env L Γ Γ_symB S γt F 0 fs vTys vs es hOrig' hnoIn' hve)
                iexact Hlist
            · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
              simp only [beq_false_of_ne h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              iintro %hf; cases hf
          · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
            simp only [beq_false_of_ne h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .array elemTy fs, τ, v_llbc, es, hOrig, hnoIn, hve => by
      simp only [valToAbsEntries?] at hve
      have hnot : ∀ t ℓ' σ snap, SymVal.array elemTy fs ≠ .bot t ∧
          SymVal.array elemTy fs ≠ .loanMut ℓ' t ∧ SymVal.array elemTy fs ≠ .ignored t ∧
          SymVal.array elemTy fs ≠ .sym σ t ∧ SymVal.array elemTy fs ≠ .symB σ t ∧
          SymVal.array elemTy fs ≠ .loanShr ℓ' snap := by
        intro _ _ _ _; exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      have hnoIn' : ∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
        fun f hf σ e hs => hnoIn σ e (by
          simp only [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, hs⟩)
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
          iapply (ovs_OwnValLoanFracList_valToAbsEntries env L Γ Γ_symB S γt F 0
            fs (List.replicate fs.length elemTy') vs es hOrig' hnoIn' hve)
          iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | .slice elemTy fs, τ, v_llbc, es, hOrig, hnoIn, hve => by
      simp only [valToAbsEntries?] at hve
      have hnot : ∀ t ℓ' σ snap, SymVal.slice elemTy fs ≠ .bot t ∧
          SymVal.slice elemTy fs ≠ .loanMut ℓ' t ∧ SymVal.slice elemTy fs ≠ .ignored t ∧
          SymVal.slice elemTy fs ≠ .sym σ t ∧ SymVal.slice elemTy fs ≠ .symB σ t ∧
          SymVal.slice elemTy fs ≠ .loanShr ℓ' snap := by
        intro _ _ _ _; exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      have hnoIn' : ∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
        fun f hf σ e hs => hnoIn σ e (by
          simp only [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, hs⟩)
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
          iapply (ovs_OwnValLoanFracList_valToAbsEntries env L Γ Γ_symB S γt F 0
            fs (List.replicate fs.length elemTy') vs es hOrig' hnoIn' hve)
          iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | array elemTy' len =>
        have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
          simpa [SymBOrigTyOk, hs] using hOrig
        cases v_llbc with
        | array vs =>
          refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
          iintro ⟨_, Hlist⟩
          iapply (ovs_OwnValLoanFracList_valToAbsEntries env L Γ Γ_symB S γt F 0
            fs (List.replicate fs.length elemTy') vs es hOrig' hnoIn' hve)
          iexact Hlist
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  termination_by v _ _ _ => sizeOf v
  decreasing_by
    all_goals simp_wf
    all_goals omega

  private theorem ovs_OwnValLoanFracList_valToAbsEntries (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) :
      ∀ (k : Nat) (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal) (es : List AbsProjEntry),
        SymBOrigTyOkList env.krate Γ_symB fs τs →
        (∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) →
        valListToAbsEntries? fs = some es →
        OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
          InterpAbsEntries env L Γ Γ_symB S γt es
    | _, [], _, _, es, _, _, hve => by
      simp only [valListToAbsEntries?, Option.some.injEq] at hve; subst hve
      iintro _; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | _, _ :: _, [], _, _, _, _, _ => by
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F _ (_ :: _) [] _
        (by simp)).1.trans ?_
      iintro %hf; cases hf
    | _, _ :: _, _ :: _, [], _, _, _, _ => by
      refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F _ (_ :: _) (_ :: _) []
        (by simp)).1.trans ?_
      iintro %hf; cases hf
    | k, f :: fs', t :: ts, v :: vs', es, hOrig, hnoIn, hve => by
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
          iapply (InterpAbsEntries_append ..).mpr
          isplitl [Hhd]
          · iapply (OwnValLoanFrac_valToAbsEntries env L Γ Γ_symB S γt (F.atIdx k) f t v ex
              hOrig.1 (hnoIn f (.head _)) hf_e)
            iexact Hhd
          · iapply (ovs_OwnValLoanFracList_valToAbsEntries env L Γ Γ_symB S γt F (k + 1)
              fs' ts vs' exs hOrig.2 (fun g hg => hnoIn g (.tail _ hg)) hfs_e)
            iexact Htl
  termination_by _ fs _ _ _ => sizeOf fs
  decreasing_by
    all_goals simp_wf
    all_goals omega
end

private theorem ovs_interpAbsEntries_projBorrows_map (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (σ : SymId) (ty : SymTy)
    {e : SymBValEntry} (hget : Γ_symB.get? σ = some e) (hnone : e.innerSnap? = none) :
    ∀ rs : List RegionVar,
      ([∗list] r ∈ rs, typedValShrTokBag env.krate L S γt [r] e.fracMap e.valSym e.origTy) ⊢@{IProp GF}
        InterpAbsEntries env L Γ Γ_symB S γt (rs.map fun r => .projBorrows σ ty [r])
  | [] => by simp only [List.map_nil]; exact BigSepL.bigSepL_nil.1.trans (InterpAbsEntries_nil ..).2
  | r :: rs => by
    simp only [List.map_cons]
    refine BigSepL.bigSepL_cons.1.trans ?_
    iintro ⟨Hh, Ht⟩
    iapply (InterpAbsEntries_cons ..).mpr
    isplitl [Hh]
    · dsimp only [InterpAbsEntry]; rw [hget]; dsimp only
      isplitl [Hh]; · iexact Hh
      unfold symBInnerTokBag; rw [hnone]; itrivial
    · iapply (ovs_interpAbsEntries_projBorrows_map env L Γ Γ_symB S γt σ ty hget hnone rs); iexact Ht

private theorem ovs_toAbs_tuple_aux (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (fs : List SymVal) (τ : SymTy) (v_llbc : LLBCVal)
    (As_flat : List AbsProjEntry)
    (hOrig : SymBOrigTyOk env.krate Γ_symB (.tuple fs) τ)
    (hlist : ∀ τs vs, SymBOrigTyOkList env.krate Γ_symB fs τs →
      OwnValLoanFracList env L Γ Γ_symB S γt F 0 fs τs vs ⊢@{IProp GF}
        InterpAbsEntries env L Γ Γ_symB S γt (As_flat)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.tuple fs) τ v_llbc ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (As_flat) := by
  have hnot : ∀ t ℓ' σ snap, SymVal.tuple fs ≠ .bot t ∧ SymVal.tuple fs ≠ .loanMut ℓ' t ∧
      SymVal.tuple fs ≠ .ignored t ∧ SymVal.tuple fs ≠ .sym σ t ∧
      SymVal.tuple fs ≠ .symB σ t ∧ SymVal.tuple fs ≠ .loanShr ℓ' snap :=
    fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.tuple fs) v_llbc hnot τ).1.trans ?_
  cases hs : ovsStripPatterns τ with
  | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
  | tuple τs =>
    have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs τs := by
      simpa [SymBOrigTyOk, hs] using hOrig
    cases v_llbc with
    | tuple vs =>
      refine (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F fs τs vs).1.trans ?_
      iintro ⟨_, Hlist⟩
      iapply (hlist τs vs hOrig'); iexact Hlist
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | adt id rs ts cs trs =>
    cases v_llbc with
    | tuple vs =>
      cases hst : structFieldSymTys? env.krate id rs ts cs trs with
      | none =>
        unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp only [hst]
        iintro %hf; cases hf
      | some fTys =>
        have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs fTys := by
          simpa [SymBOrigTyOk, hs, hst] using hOrig
        refine (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F fs id rs ts cs trs vs hst).1.trans ?_
        iintro ⟨_, Hlist⟩
        iapply (hlist fTys vs hOrig'); iexact Hlist
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem ovs_toAbs_variant_aux (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (tid : TypeDeclId) (vid : VariantId) (disc : Int)
    (fs : List SymVal) (τ : SymTy) (v_llbc : LLBCVal) (As_flat : List AbsProjEntry)
    (hOrig : SymBOrigTyOk env.krate Γ_symB (.variant tid vid disc fs) τ)
    (hlist : ∀ τs vs, SymBOrigTyOkList env.krate Γ_symB fs τs →
      OwnValLoanFracList env L Γ Γ_symB S γt F 0 fs τs vs ⊢@{IProp GF}
        InterpAbsEntries env L Γ Γ_symB S γt (As_flat)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.variant tid vid disc fs) τ v_llbc ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (As_flat) := by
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
          | none =>
            unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hen]
            iintro %hf; cases hf
          | some vTys =>
            have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs vTys := by
              simpa [SymBOrigTyOk, hs, hen] using hOrig
            refine (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F tid vid disc fs rs ts cs trs
              vs hen).1.trans ?_
            iintro ⟨_, Hlist⟩
            iapply (hlist vTys vs hOrig'); iexact Hlist
        · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
          simp only [beq_false_of_ne h2, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          iintro %hf; cases hf
      · unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]
        simp only [beq_false_of_ne h1, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        iintro %hf; cases hf
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem ovs_toAbs_array_aux (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (elemTy : SymTy) (fs : List SymVal)
    (τ : SymTy) (v_llbc : LLBCVal) (As_flat : List AbsProjEntry)
    (hOrig : SymBOrigTyOk env.krate Γ_symB (.array elemTy fs) τ)
    (hlist : ∀ τs vs, SymBOrigTyOkList env.krate Γ_symB fs τs →
      OwnValLoanFracList env L Γ Γ_symB S γt F 0 fs τs vs ⊢@{IProp GF}
        InterpAbsEntries env L Γ Γ_symB S γt (As_flat)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.array elemTy fs) τ v_llbc ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (As_flat) := by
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
      iapply (hlist (List.replicate fs.length elemTy') vs hOrig'); iexact Hlist
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

private theorem ovs_toAbs_slice_aux (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F : BorShrFracMap) (elemTy : SymTy) (fs : List SymVal)
    (τ : SymTy) (v_llbc : LLBCVal) (As_flat : List AbsProjEntry)
    (hOrig : SymBOrigTyOk env.krate Γ_symB (.slice elemTy fs) τ)
    (hlist : ∀ τs vs, SymBOrigTyOkList env.krate Γ_symB fs τs →
      OwnValLoanFracList env L Γ Γ_symB S γt F 0 fs τs vs ⊢@{IProp GF}
        InterpAbsEntries env L Γ Γ_symB S γt (As_flat)) :
    OwnValLoanFrac env L Γ Γ_symB S γt F (.slice elemTy fs) τ v_llbc ⊢@{IProp GF}
      InterpAbsEntries env L Γ Γ_symB S γt (As_flat) := by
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
      iapply (hlist (List.replicate fs.length elemTy') vs hOrig'); iexact Hlist
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | array elemTy' len =>
    have hOrig' : SymBOrigTyOkList env.krate Γ_symB fs (List.replicate fs.length elemTy') := by
      simpa [SymBOrigTyOk, hs] using hOrig
    cases v_llbc with
    | array vs =>
      refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
      iintro ⟨_, Hlist⟩
      iapply (hlist (List.replicate fs.length elemTy') vs hOrig'); iexact Hlist
    | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
  | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

mutual
  /-- Convert `OwnValLoanFrac` at `v` into `InterpAbsEntries` along `ToAbs krate opaqueAdts v As`. -/
  theorem OwnValLoanFrac_toAbs (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (F : BorShrFracMap) {krate : Crate} {opaqueAdts : List TypeDeclId}
      {v : SymVal} {As : List RegionAbs} (hto : ToAbs krate opaqueAdts v As)
      (τ : SymTy) (v_llbc : LLBCVal)
      (hOrig : SymBOrigTyOk env.krate Γ_symB v τ)
      (hnoIn : ∀ σ e, v.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
        InterpAbsEntries env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) := by
    cases hto with
    | empty _ | borrowFake _ =>
      simp only [List.flatMap_nil]
      iintro _; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | sharedBorrow aid regions ℓ ty _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine (ovs_OwnValLoanFrac_to_borrowShr_entry env L Γ Γ_symB S γt F ℓ ty τ v_llbc).trans ?_
      iintro H; iapply (InterpAbsEntries_cons ..).mpr
      isplitl [H]; · iexact H
      iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | sharedLoan aid regions ℓ snap _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine (ovs_OwnValLoanFrac_to_loanShr_entry env L Γ Γ_symB S γt F ℓ snap τ v_llbc).trans ?_
      iintro H; iapply (InterpAbsEntries_cons ..).mpr
      isplitl [H]; · iexact H
      iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | mutLoan aid regions ℓ ty _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      iintro _; iapply (InterpAbsEntries_cons ..).mpr
      isplitl []; · { unfold InterpAbsEntry; itrivial }
      iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | symB aid regions σ ty _ _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      refine (OwnValLoanFrac_symB_iff env L Γ Γ_symB S γt F σ ty τ v_llbc).1.trans ?_
      iintro ⟨%e, %hget, Hval⟩
      rw [SymBOrigTyOk] at hOrig
      have horig : e.origTy = τ := hOrig e hget
      have hnone : e.innerSnap? = none := hnoIn σ e (by simp [SymVal.containsSymB]) hget
      iapply (ovs_interpAbsEntries_projBorrows_map env L Γ Γ_symB S γt σ ty hget hnone ty.projRegions)
      iapply (typedValShrTokBag_split_nodup env.krate L S γt e.fracMap e.valSym e.origTy
        ty.projRegions ty.projRegions_nodup).1
      rw [horig]
      iapply OwnValLoanFrac_to_typedValShrTokBag; iexact Hval
    | @box v_in As_in hinner =>
      have hnot : ∀ t ℓ' σ snap, SymVal.box v_in ≠ .bot t ∧ SymVal.box v_in ≠ .loanMut ℓ' t ∧
          SymVal.box v_in ≠ .ignored t ∧ SymVal.box v_in ≠ .sym σ t ∧
          SymVal.box v_in ≠ .symB σ t ∧ SymVal.box v_in ≠ .loanShr ℓ' snap := by
        intro _ _ _ _; exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box v_in) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        have hOrig' : SymBOrigTyOk env.krate Γ_symB v_in innerTy := by
          simpa [SymBOrigTyOk, hs] using hOrig
        have hnoIn' : ∀ σ e, v_in.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
          fun σ e hs' => hnoIn σ e (by simpa [SymVal.containsSymB] using hs')
        cases v_llbc with
        | box p_heap inner_v =>
          exact (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F v_in innerTy p_heap inner_v).1.trans
            (OwnValLoanFrac_toAbs env L Γ Γ_symB S γt F.atInner hinner innerTy inner_v hOrig' hnoIn')
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @mutBorrow ℓ v_in As_in aid regions ty_in hinner _ _ _ =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowMut ℓ v_in ≠ .bot t ∧
          SymVal.borrowMut ℓ v_in ≠ .loanMut ℓ' t ∧ SymVal.borrowMut ℓ v_in ≠ .ignored t ∧
          SymVal.borrowMut ℓ v_in ≠ .sym σ t ∧ SymVal.borrowMut ℓ v_in ≠ .symB σ t ∧
          SymVal.borrowMut ℓ v_in ≠ .loanShr ℓ' snap := by
        intro _ _ _ _; exact ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowMut ℓ v_in) v_llbc hnot τ).1.trans ?_
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Mut =>
          have hOrig' : SymBOrigTyOk env.krate Γ_symB v_in innerTy := by
            simpa [SymBOrigTyOk, hs] using hOrig
          have hnoIn' : ∀ σ e, v_in.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none :=
            fun σ e hs' => hnoIn σ e (by simpa [SymVal.containsSymB] using hs')
          iintro H
          iapply (InterpAbsEntries_cons ..).mpr
          isplitl []; · { unfold InterpAbsEntry; itrivial }
          icases (ovs_OwnValLoanFrac_borrowMut_inner env L Γ Γ_symB S γt F ℓ v_in ρ innerTy v_llbc) $$ H with
            ⟨%v_in_v, Hin⟩
          iapply (OwnValLoanFrac_toAbs env L Γ Γ_symB S γt F.atInner hinner innerTy v_in_v hOrig' hnoIn')
          iexact Hin
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @container _ fs _ hfs hinner =>
      have hnoIn' : ∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none := by
        rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact fun f hf σ e hs' => hnoIn σ e (by
            simp only [SymVal.containsSymB]; exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach fs ⟨f, hf⟩, hs'⟩)
      rcases hfs with rfl | ⟨tid, vid, disc, rfl⟩ | ⟨elemTy, rfl⟩ | ⟨elemTy, rfl⟩
      · exact ovs_toAbs_tuple_aux env L Γ Γ_symB S γt F fs τ v_llbc (List.flatMap RegionAbs.entries As) hOrig
          (fun τs vs hO => ovs_OwnValLoanFracList_toAbsList env L Γ Γ_symB S γt F 0 hinner τs vs hO hnoIn')
      · exact ovs_toAbs_variant_aux env L Γ Γ_symB S γt F tid vid disc fs τ v_llbc (List.flatMap RegionAbs.entries As) hOrig
          (fun τs vs hO => ovs_OwnValLoanFracList_toAbsList env L Γ Γ_symB S γt F 0 hinner τs vs hO hnoIn')
      · exact ovs_toAbs_array_aux env L Γ Γ_symB S γt F elemTy fs τ v_llbc (List.flatMap RegionAbs.entries As) hOrig
          (fun τs vs hO => ovs_OwnValLoanFracList_toAbsList env L Γ Γ_symB S γt F 0 hinner τs vs hO hnoIn')
      · exact ovs_toAbs_slice_aux env L Γ Γ_symB S γt F elemTy fs τ v_llbc (List.flatMap RegionAbs.entries As) hOrig
          (fun τs vs hO => ovs_OwnValLoanFracList_toAbsList env L Γ Γ_symB S γt F 0 hinner τs vs hO hnoIn')

  private theorem ovs_OwnValLoanFracList_toAbsList (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (k : Nat)
      {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fs : List SymVal} {As : List RegionAbs} (hto : ToAbsList krate opaqueAdts fs As)
      (τs : List SymTy) (vs : List LLBCVal)
      (hOrig : SymBOrigTyOkList env.krate Γ_symB fs τs)
      (hnoIn : ∀ f ∈ fs, ∀ σ e, f.containsSymB σ = true → Γ_symB.get? σ = some e → e.innerSnap? = none) :
      OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
        InterpAbsEntries env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) := by
    cases hto with
    | nil =>
      simp only [List.flatMap_nil]
      iintro _; iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | @cons f fs' As₁ As₂ hd tl _ =>
      cases τs with
      | nil =>
        refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs') [] vs
          (by simp)).1.trans ?_
        iintro %hf; cases hf
      | cons t ts =>
        cases vs with
        | nil =>
          refine (OwnValLoanFracList_mismatch_len_false env L Γ Γ_symB S γt F k (f :: fs') (t :: ts) []
            (by simp)).1.trans ?_
          iintro %hf; cases hf
        | cons v vs' =>
          rw [SymBOrigTyOkList] at hOrig
          simp only [List.flatMap_append]
          refine (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F k f fs' t ts v vs').1.trans ?_
          iintro ⟨Hhd, Htl⟩
          iapply (InterpAbsEntries_append ..).mpr
          isplitl [Hhd]
          · iapply (OwnValLoanFrac_toAbs env L Γ Γ_symB S γt (F.atIdx k) hd t v hOrig.1 (hnoIn f (.head _))); iexact Hhd
          · iapply (ovs_OwnValLoanFracList_toAbsList env L Γ Γ_symB S γt F (k + 1) tl ts vs' hOrig.2
              (fun g hg => hnoIn g (.tail _ hg)))
            iexact Htl
end

mutual
  private theorem ovs_ownValLoanFracCore_frac_irrel_of_noLB (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (allowSymB : Bool) (F₁ F₂ : BorShrFracMap) (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal),
        v.hasNoLoansOrBorrows = true →
        ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F₁ v τ v_llbc =
          ownValLoanFracCore env L Γ Γ_symB S γt allowSymB F₂ v τ v_llbc
    | _, _, _, .bot _, _, _, _ | _, _, _, .ignored _, _, _, _ | _, _, _, .sym _ _, _, _, _ => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
    | _, _, _, .loanMut _ _, _, _, hno | _, _, _, .loanShr _ _, _, _, hno
    | _, _, _, .borrowMut _ _, _, _, hno | _, _, _, .borrowShr _ _, _, _, hno
    | _, _, _, .borrowRes _ _, _, _, hno | _, _, _, .borrowFake _, _, _, hno
    | _, _, _, .symB _ _, _, _, hno => by
      simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hno
    | allowSymB, F₁, F₂, .bool b, τ, v_llbc, hno => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      cases τ with
      | pattern base _ => exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ (.bool b) base v_llbc hno
      | scalar s => cases s <;> rfl
      | _ => rfl
    | allowSymB, F₁, F₂, .int it n, τ, v_llbc, hno => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      cases τ with
      | pattern base _ => exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ (.int it n) base v_llbc hno
      | scalar s => cases s <;> rfl
      | _ => rfl
    | allowSymB, F₁, F₂, .char c, τ, v_llbc, hno => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      cases τ with
      | pattern base _ => exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ (.char c) base v_llbc hno
      | scalar s => cases s <;> rfl
      | _ => rfl
    | allowSymB, F₁, F₂, .fnDef fp, τ, v_llbc, hno => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      cases τ with
      | pattern base _ => exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ (.fnDef fp) base v_llbc hno
      | _ => rfl
    | allowSymB, F₁, F₂, .boxDerefPtr bp it, τ, v_llbc, hno => by
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      cases τ with
      | pattern base _ => exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ (.boxDerefPtr bp it) base v_llbc hno
      | _ => rfl
    | allowSymB, F₁, F₂, .box inner, τ, v_llbc, hno => by
      have hno' : inner.hasNoLoansOrBorrows = true := by
        simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hno
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      cases τ with
      | pattern base _ => exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ (.box inner) base v_llbc hno
      | box innerTy =>
        cases v_llbc with
        | box _ inner_v => exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁.atInner F₂.atInner inner innerTy inner_v hno'
        | _ => rfl
      | _ => rfl
    | allowSymB, F₁, F₂, .tuple fs, τ, v_llbc, hno => by
      simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hno
      have hm := ovs_hasNoLoansOrBorrows_list hno.1 hno.2
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      cases τ with
      | pattern base _ => exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ (.tuple fs) base v_llbc (by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, hno.1, hno.2])
      | tuple τs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only; split
          · exact ovs_ownValLoanFracListCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ 0 fs τs vs hm
          · rfl
        | _ => rfl
      | adt id rs ts cs trs =>
        cases v_llbc with
        | tuple vs =>
          dsimp only; cases structFieldSymTys? env.krate id rs ts cs trs <;> try rfl
          dsimp only; split
          · exact ovs_ownValLoanFracListCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ 0 fs _ vs hm
          · rfl
        | _ => rfl
      | _ => rfl
    | allowSymB, F₁, F₂, .variant tyId vid disc fs, τ, v_llbc, hno => by
      simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hno
      have hm := ovs_hasNoLoansOrBorrows_list hno.1 hno.2
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      cases τ with
      | pattern base _ => exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ (.variant tyId vid disc fs) base v_llbc (by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, hno.1, hno.2])
      | adt tyId' rs ts cs trs =>
        cases v_llbc with
        | variant d' vs =>
          dsimp only; split <;> try rfl
          cases enumVariantFieldSymTys? env.krate tyId vid disc rs ts cs trs <;> try rfl
          dsimp only; split
          · exact ovs_ownValLoanFracListCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ 0 fs _ vs hm
          · rfl
        | _ => rfl
      | _ => rfl
    | allowSymB, F₁, F₂, .array elemTy es, τ, v_llbc, hno => by
      simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hno
      have hm := ovs_hasNoLoansOrBorrows_list hno.1 hno.2
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      cases τ with
      | pattern base _ => exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ (.array elemTy es) base v_llbc (by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, hno.1, hno.2])
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          dsimp only; split
          · exact ovs_ownValLoanFracListCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ 0 es _ vs hm
          · rfl
        | _ => rfl
      | _ => rfl
    | allowSymB, F₁, F₂, .slice elemTy es, τ, v_llbc, hno => by
      simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, Bool.and_eq_true, Bool.not_eq_true'] at hno
      have hm := ovs_hasNoLoansOrBorrows_list hno.1 hno.2
      rw [ownValLoanFracCore.eq_def, ownValLoanFracCore.eq_def]
      cases τ with
      | pattern base _ => exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ (.slice elemTy es) base v_llbc (by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, hno.1, hno.2])
      | slice elemTy' =>
        cases v_llbc with
        | slice vs =>
          dsimp only; split
          · exact ovs_ownValLoanFracListCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ 0 es _ vs hm
          · rfl
        | _ => rfl
      | array elemTy' len =>
        cases v_llbc with
        | array vs =>
          dsimp only; split
          · exact ovs_ownValLoanFracListCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ 0 es _ vs hm
          · rfl
        | _ => rfl
      | _ => rfl
  termination_by _ _ _ v τ _ => (sizeOf v, sizeOf τ, 0)
  decreasing_by
    all_goals simp_wf
    all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; apply Prod.Lex.left; omega)

  private theorem ovs_ownValLoanFracListCore_frac_irrel_of_noLB (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc)
      (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) :
      ∀ (allowSymB : Bool) (F₁ F₂ : BorShrFracMap) (k : Nat)
        (fs : List SymVal) (τs : List SymTy) (vs : List LLBCVal),
        (∀ f ∈ fs, f.hasNoLoansOrBorrows = true) →
        ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F₁ k fs τs vs =
          ownValLoanFracListCore env L Γ Γ_symB S γt allowSymB F₂ k fs τs vs
    | _, _, _, _, [], [], [], _ | _, _, _, _, [], _ :: _, _, _ | _, _, _, _, [], [], _ :: _, _
    | _, _, _, _, _ :: _, [], _, _ | _, _, _, _, _ :: _, _ :: _, [], _ => by
      conv => lhs; rw [ownValLoanFracListCore.eq_def]
      conv => rhs; rw [ownValLoanFracListCore.eq_def]
    | allowSymB, F₁, F₂, k, f :: fs, t :: ts, v :: vs, hm => by
      conv => lhs; rw [ownValLoanFracListCore.eq_def]
      conv => rhs; rw [ownValLoanFracListCore.eq_def]
      dsimp only
      congr 1
      · exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB (F₁.atIdx k) (F₂.atIdx k) f t v (hm f (.head _))
      · exact ovs_ownValLoanFracListCore_frac_irrel_of_noLB env L Γ Γ_symB S γt allowSymB F₁ F₂ (k + 1) fs ts vs
          (fun g hg => hm g (.tail _ hg))
  termination_by _ _ _ _ fs τs _ => (sizeOf fs, sizeOf τs, 1)
  decreasing_by all_goals simp_wf; all_goals (apply Prod.Lex.left; omega)
end

theorem ovs_OwnValLoanFrac_frac_irrel_of_noLB (env : HiTypeEnv T GF Eff pc)
    (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
    (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F₁ F₂ : BorShrFracMap)
    (v : SymVal) (τ : SymTy) (v_llbc : LLBCVal) (hno : v.hasNoLoansOrBorrows = true) :
    OwnValLoanFrac env L Γ Γ_symB S γt F₁ v τ v_llbc =
      OwnValLoanFrac env L Γ Γ_symB S γt F₂ v τ v_llbc := by
  unfold OwnValLoanFrac
  exact ovs_ownValLoanFracCore_frac_irrel_of_noLB env L Γ Γ_symB S γt true F₁ F₂ v τ v_llbc hno

mutual
  theorem ovs_toAbs_flatMap_nil_of_noLB {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {v : SymVal} {As : List RegionAbs},
        ToAbs krate opaqueAdts v As → v.hasNoLoansOrBorrows = true →
        As.flatMap RegionAbs.entries = []
    | _, _, .empty _, _ | _, _, .borrowFake _, _ => rfl
    | _, _, .sharedBorrow _ _ _ _ _, h | _, _, .sharedLoan _ _ _ _ _ _, h
    | _, _, .mutLoan _ _ _ _ _, h | _, _, .mutBorrow _ _ _ _ _ _ _, h
    | _, _, .symB _ _ _ _ _ _ _, h => by
      simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at h
    | _, _, .box hinner, h => by
      exact ovs_toAbs_flatMap_nil_of_noLB hinner
        (by simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using h)
    | _, _, .container hfs hinner, h => by
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      · simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows,
          Bool.and_eq_true, Bool.not_eq_true'] at h
        exact ovs_toAbsList_flatMap_nil_of_noLB hinner (ovs_hasNoLoansOrBorrows_list h.1 h.2)

  theorem ovs_toAbsList_flatMap_nil_of_noLB {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {fs : List SymVal} {As : List RegionAbs},
        ToAbsList krate opaqueAdts fs As → (∀ f ∈ fs, f.hasNoLoansOrBorrows = true) →
        As.flatMap RegionAbs.entries = []
    | _, _, .nil, _ => rfl
    | _, _, .cons hd tl _, hm => by
      simp [List.flatMap_append,
        ovs_toAbs_flatMap_nil_of_noLB hd (hm _ (.head _)),
        ovs_toAbsList_flatMap_nil_of_noLB tl (fun g hg => hm g (.tail _ hg))]
end

mutual
  theorem ovs_toAbs_noSymB_entries {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {v : SymVal} {As : List RegionAbs},
        ToAbs krate opaqueAdts v As → v.hasNoSymB = true →
        ∀ e ∈ As.flatMap RegionAbs.entries, ∀ σ, ovsAbsEntryContainsSymB e σ = false
    | _, _, .empty _, _ | _, _, .borrowFake _, _ => fun _ he => by simp at he
    | _, _, .sharedBorrow _ _ _ _ _, _ | _, _, .mutLoan _ _ _ _ _, _ => fun e he σ => by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
      rcases he with rfl; rfl
    | _, _, .sharedLoan _ _ _ snap _ _, hno => fun e he σ => by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
      rcases he with rfl; exact ovs_containsSymB_false_of_hasNoSymB snap (by simpa [SymVal.hasNoSymB] using hno) σ
    | _, _, .symB _ _ _ _ _ _ _, hno => by simp [SymVal.hasNoSymB] at hno
    | _, _, .box hinner, hno =>
      ovs_toAbs_noSymB_entries hinner (by simpa [SymVal.hasNoSymB] using hno)
    | _, _, .mutBorrow _ _ _ hinner _ _ _, hno => fun e he σ => by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons] at he
      rcases he with rfl | hm
      · simp [ovsAbsEntryContainsSymB, SymVal.containsSymB]
      · exact ovs_toAbs_noSymB_entries hinner (by simpa [SymVal.hasNoSymB] using hno) e hm σ
    | _, _, .container hfs hinner, hno => by
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact ovs_toAbsList_noSymB_entries hinner (ovs_hasNoSymB_list_mem (by simpa [SymVal.hasNoSymB] using hno))

  theorem ovs_toAbsList_noSymB_entries {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {fs : List SymVal} {As : List RegionAbs},
        ToAbsList krate opaqueAdts fs As → (∀ f ∈ fs, f.hasNoSymB = true) →
        ∀ e ∈ As.flatMap RegionAbs.entries, ∀ σ, ovsAbsEntryContainsSymB e σ = false
    | _, _, .nil, _ => fun _ he => by simp at he
    | _, _, .cons hd tl _, hm => fun e he σ => by
      simp only [List.flatMap_append, List.mem_append] at he
      rcases he with h1 | h2
      · exact ovs_toAbs_noSymB_entries hd (hm _ (.head _)) e h1 σ
      · exact ovs_toAbsList_noSymB_entries tl (fun g hg => hm g (.tail _ hg)) e h2 σ
end

mutual
  private theorem ovs_split_valToSymB_toAbs (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
      (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
      (γt : LLBCThreadId) (F : BorShrFracMap) {krate : Crate} {opaqueAdts : List TypeDeclId}
      {v : SymVal} {As : List RegionAbs} (hto : ToAbs krate opaqueAdts v As)
      (τ : SymTy) (v_llbc : LLBCVal)
      (hnsb : v.hasNoSymB = true) (hnl : v.hasNoLoans = true) (hmp : v.mutBorrowPayloadsPlain = true) :
      OwnValLoanFrac env L Γ Γ_symB S γt F v τ v_llbc ⊢@{IProp GF}
        OwnValLoanFrac env L Γ Γ_symB S γt F.half v τ v_llbc ∗
          InterpAbsEntries env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) := by
    cases hto with
    | empty hplain =>
      simp only [List.flatMap_nil]
      rw [ovs_OwnValLoanFrac_frac_irrel_of_noLB env L Γ Γ_symB S γt F F.half _ τ v_llbc hplain]
      iintro H; isplitl [H]; · iexact H
      iapply (InterpAbsEntries_nil ..).mpr; itrivial
    | borrowFake ty_b =>
      simp only [List.flatMap_nil]
      have hnot : ∀ t ℓ' σ snap, SymVal.borrowFake ty_b ≠ .bot t ∧ SymVal.borrowFake ty_b ≠ .loanMut ℓ' t ∧
          SymVal.borrowFake ty_b ≠ .ignored t ∧ SymVal.borrowFake ty_b ≠ .sym σ t ∧
          SymVal.borrowFake ty_b ≠ .symB σ t ∧ SymVal.borrowFake ty_b ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.borrowFake ty_b) v_llbc hnot τ).1.trans ?_
      refine .trans ?_ (BI.sep_mono (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half
        (.borrowFake ty_b) v_llbc hnot τ).2 .rfl)
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        iintro H
        isplitl [H]
        · icases (OwnValLoanFrac_borrowFake_iff env L Γ Γ_symB S γt F ty_b ρ innerTy k v_llbc).1 $$ H with ⟨%ℓ_f, %p_f, %hv, #Haddr⟩
          iapply (OwnValLoanFrac_borrowFake_iff env L Γ Γ_symB S γt F.half ty_b ρ innerTy k v_llbc).2
          iexists ℓ_f, p_f; isplitr; · { ipureintro; exact hv }; iexact Haddr
        · iapply (InterpAbsEntries_nil ..).mpr; itrivial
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
      refine .trans ?_ (BI.sep_mono (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half
        (.borrowShr ℓ ty_b) v_llbc hnot τ).2 .rfl)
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
            isplitl [Hdisj H1]
            · iapply (OwnValLoanFrac_borrowShr_pinned_iff env L Γ Γ_symB S γt F.half ℓ ty_b ρ innerTy v_llbc hp).2
              iexists ℓ_w, q.half
              isplitr; · ipureintro; exact ⟨hv, hqh⟩
              isplitl [Hdisj]; · iexact Hdisj
              iexact H1
            · iapply (InterpAbsEntries_cons ..).mpr
              isplitl [H2]
              · unfold InterpAbsEntry; simp only [hp]; iexists q.half; iexact H2
              · iapply (InterpAbsEntries_nil ..).mpr; itrivial
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @box v_in As_in hinner =>
      have hnot : ∀ t ℓ' σ snap, SymVal.box v_in ≠ .bot t ∧ SymVal.box v_in ≠ .loanMut ℓ' t ∧
          SymVal.box v_in ≠ .ignored t ∧ SymVal.box v_in ≠ .sym σ t ∧
          SymVal.box v_in ≠ .symB σ t ∧ SymVal.box v_in ≠ .loanShr ℓ' snap :=
        fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F (.box v_in) v_llbc hnot τ).1.trans ?_
      refine .trans ?_ (BI.sep_mono (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half
        (.box v_in) v_llbc hnot τ).2 .rfl)
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | box innerTy =>
        cases v_llbc with
        | box p_heap inner_v =>
          refine (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F v_in innerTy p_heap inner_v).1.trans ?_
          refine (ovs_split_valToSymB_toAbs env L Γ Γ_symB S γt F.atInner hinner innerTy inner_v
            (by simpa [SymVal.hasNoSymB] using hnsb)
            (by simpa [SymVal.hasNoLoans, SymVal.hasLoans] using hnl)
            (by simpa [SymVal.mutBorrowPayloadsPlain] using hmp)).trans ?_
          rw [BorShrFracMap.half_atInner]
          exact BI.sep_mono (OwnValLoanFrac_box_iff env L Γ Γ_symB S γt F.half v_in innerTy p_heap inner_v).2 .rfl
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
      refine .trans ?_ (BI.sep_mono (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half
        (.borrowMut ℓ v_in) v_llbc hnot τ).2 .rfl)
      cases hs : ovsStripPatterns τ with
      | pattern base pat => exact absurd hs (ovsStripPatterns_not_pattern τ base pat)
      | ref ρ innerTy k =>
        cases k with
        | Shared => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | Mut =>
          have hirr := ovs_OwnValLoanFrac_frac_irrel_of_noLB env L Γ Γ_symB S γt F.atInner F.half.atInner v_in innerTy
          cases hsz : isUnsizedTarget env innerTy with
          | false =>
            iintro H; isplitl [H]
            · icases (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F ℓ v_in ρ innerTy v_llbc hsz).1 $$ H with ⟨%v_in_v, %hv, Hin⟩
              iapply (OwnValLoanFrac_borrowMut_sized_iff env L Γ Γ_symB S γt F.half ℓ v_in ρ innerTy v_llbc hsz).2
              iexists v_in_v; isplitr; · { ipureintro; exact hv }; rw [← hirr v_in_v hnolb]; iexact Hin
            · iapply (InterpAbsEntries_cons ..).mpr
              isplitl []; · { unfold InterpAbsEntry; itrivial }
              iapply (InterpAbsEntries_nil ..).mpr; itrivial
          | true =>
            cases hsem : env.resolveSem? innerTy with
            | none =>
              unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; simp [hsz, hsem]; iintro %hf; cases hf
            | some I =>
              have huns' : I.resolvedTy.pointee.layout.isSized = false := by
                simp [isUnsizedTarget, hsem] at hsz; exact hsz
              iintro H; isplitl [H]
              · icases (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F ℓ v_in ρ innerTy v_llbc hsem huns').1 $$ H with
                  ⟨%ℓ_w, %p', %v_in_v, %hv, #Ha, Hdisj, Hpl, Hin⟩
                iapply (OwnValLoanFrac_borrowMut_unsized_iff env L Γ Γ_symB S γt F.half ℓ v_in ρ innerTy v_llbc hsem huns').2
                iexists ℓ_w, p', v_in_v; isplitr; · { ipureintro; exact hv }; isplitr; · iexact Ha
                isplitl [Hdisj]; · iexact Hdisj
                isplitl [Hpl]; · iexact Hpl
                rw [← hirr v_in_v hnolb]; iexact Hin
              · iapply (InterpAbsEntries_cons ..).mpr
                isplitl []; · { unfold InterpAbsEntry; itrivial }
                iapply (InterpAbsEntries_nil ..).mpr; itrivial
      | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
    | @container _ fs As_c hfs hinner =>
      have hnot : ∀ t ℓ' σ snap, v ≠ .bot t ∧ v ≠ .loanMut ℓ' t ∧ v ≠ .ignored t ∧
          v ≠ .sym σ t ∧ v ≠ .symB σ t ∧ v ≠ .loanShr ℓ' snap := by
        rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
          exact fun _ _ _ _ => ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
      refine (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F v v_llbc hnot τ).1.trans ?_
      refine .trans ?_ (BI.sep_mono (ovs_OwnValLoanFrac_stripPatterns env L Γ Γ_symB S γt F.half
        v v_llbc hnot τ).2 .rfl)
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
            icases (ovs_splitList_valToSymB_toAbs env L Γ Γ_symB S γt F 0 hinner τs vs hm_nsb hm_nl hm_mp) $$ Hlist with ⟨Hlist', Habs⟩
            isplitl [Hlist']
            · iapply (OwnValLoanFrac_tuple_iff env L Γ Γ_symB S γt F.half fs τs vs).2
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
              icases (ovs_splitList_valToSymB_toAbs env L Γ Γ_symB S γt F 0 hinner fTys vs hm_nsb hm_nl hm_mp) $$ Hlist with ⟨Hlist', Habs⟩
              isplitl [Hlist']
              · iapply (OwnValLoanFrac_struct_iff env L Γ Γ_symB S γt F.half fs id rs ts cs trs vs hst).2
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
                  icases (ovs_splitList_valToSymB_toAbs env L Γ Γ_symB S γt F 0 hinner vTys vs hm_nsb hm_nl hm_mp) $$ Hlist with ⟨Hlist', Habs⟩
                  isplitl [Hlist']
                  · iapply (OwnValLoanFrac_variant_iff env L Γ Γ_symB S γt F.half tid vid disc fs rs ts cs trs vs hen).2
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
            icases (ovs_splitList_valToSymB_toAbs env L Γ Γ_symB S γt F 0 hinner (List.replicate fs.length elemTy') vs hm_nsb hm_nl hm_mp) $$ Hlist with ⟨Hlist', Habs⟩
            isplitl [Hlist']
            · iapply (OwnValLoanFrac_array_iff env L Γ Γ_symB S γt F.half elemTy elemTy' fs len vs).2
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
            icases (ovs_splitList_valToSymB_toAbs env L Γ Γ_symB S γt F 0 hinner (List.replicate fs.length elemTy') vs hm_nsb hm_nl hm_mp) $$ Hlist with ⟨Hlist', Habs⟩
            isplitl [Hlist']
            · iapply (OwnValLoanFrac_slice_iff env L Γ Γ_symB S γt F.half elemTy elemTy' fs vs).2
              isplitr; · { ipureintro; exact hl }; iexact Hlist'
            · iexact Habs
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | array elemTy' len =>
          cases v_llbc with
          | array vs =>
            refine (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F elemTy elemTy' fs len vs).1.trans ?_
            iintro ⟨%hl, Hlist⟩
            icases (ovs_splitList_valToSymB_toAbs env L Γ Γ_symB S γt F 0 hinner (List.replicate fs.length elemTy') vs hm_nsb hm_nl hm_mp) $$ Hlist with ⟨Hlist', Habs⟩
            isplitl [Hlist']
            · iapply (OwnValLoanFrac_slice_at_array_iff env L Γ Γ_symB S γt F.half elemTy elemTy' fs len vs).2
              isplitr; · { ipureintro; exact hl }; iexact Hlist'
            · iexact Habs
          | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf
        | _ => unfold OwnValLoanFrac; rw [ownValLoanFracCore.eq_def]; iintro %hf; cases hf

  private theorem ovs_splitList_valToSymB_toAbs (env : HiTypeEnv T GF Eff pc)
      (L : LLBC.Loan → LLBC.Loan) (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv)
      (S : ShrLoanPin T GF Eff pc) (γt : LLBCThreadId) (F : BorShrFracMap) (k : Nat)
      {krate : Crate} {opaqueAdts : List TypeDeclId}
      {fs : List SymVal} {As : List RegionAbs} (hto : ToAbsList krate opaqueAdts fs As)
      (τs : List SymTy) (vs : List LLBCVal)
      (hnsb : ∀ f ∈ fs, f.hasNoSymB = true) (hnl : ∀ f ∈ fs, f.hasNoLoans = true)
      (hmp : ∀ f ∈ fs, f.mutBorrowPayloadsPlain = true) :
      OwnValLoanFracList env L Γ Γ_symB S γt F k fs τs vs ⊢@{IProp GF}
        OwnValLoanFracList env L Γ Γ_symB S γt F.half k fs τs vs ∗
          InterpAbsEntries env L Γ Γ_symB S γt (As.flatMap RegionAbs.entries) := by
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
          isplitl []
          · iapply (OwnValLoanFracList_nil_iff env L Γ Γ_symB S γt F.half k).2; itrivial
          · iapply (InterpAbsEntries_nil ..).mpr; itrivial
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
          icases (ovs_split_valToSymB_toAbs env L Γ Γ_symB S γt (F.atIdx k) hd t v
            (hnsb f (.head _)) (hnl f (.head _)) (hmp f (.head _))) $$ Hhd with ⟨Hhd', Habs1⟩
          icases (ovs_splitList_valToSymB_toAbs env L Γ Γ_symB S γt F (k + 1) tl ts vs'
            (fun g hg => hnsb g (.tail _ hg)) (fun g hg => hnl g (.tail _ hg)) (fun g hg => hmp g (.tail _ hg))) $$ Htl with
            ⟨Htl', Habs2⟩
          isplitl [Hhd' Htl']
          · iapply (OwnValLoanFracList_cons_iff env L Γ Γ_symB S γt F.half k f fs' t ts v vs').2
            rw [BorShrFracMap.half_atIdx]; iframe Hhd' Htl'
          · iapply (InterpAbsEntries_append ..).mpr; iframe Habs1 Habs2
end

/-- `StateRelStepRel.valToSymB` (`[P1-1]`): splits `F ↦ F.half + F.half` (without needing
    `[HiCopy]` on `.sym` leaves) into `.symB σ ty` bound to `⟨v, ty, F.half, ...⟩` plus
    `InterpAbsEntries` for `As.flatMap RegionAbs.entries`. -/
theorem OwnValLoanFrac_valToSymB_toAbs (env : HiTypeEnv T GF Eff pc) (L : LLBC.Loan → LLBC.Loan)
    (Γ : SymValTypedEnv T GF Eff pc) (Γ_symB : SymBValEnv) (S : ShrLoanPin T GF Eff pc)
    (γt : LLBCThreadId) (F F' : BorShrFracMap) (v : SymVal) (σ : SymId) (τ_b ty : SymTy)
    (v_llbc : LLBCVal) {krate : Crate} {opaqueAdts : List TypeDeclId} {As : List RegionAbs}
    (hnoSymB : v.hasNoSymB = true) (hnoLoans : v.hasNoLoans = true)
    (hcanMove : v.canMove = true) (hmutPlain : v.mutBorrowPayloadsPlain = true)
    (hto : ToAbs krate opaqueAdts v As) :
    let hnl_false : v.hasLoans = false := by simpa [SymVal.hasNoLoans] using hnoLoans
    let Γ_symB' := Γ_symB.insert σ ⟨v, ty, F.half, hnoSymB, hnl_false, hcanMove, none⟩
    OwnValLoanFrac env L Γ Γ_symB S γt F v ty v_llbc ⊢@{IProp GF}
      OwnValLoanFrac env L Γ Γ_symB' S γt F' (.symB σ τ_b) ty v_llbc ∗
        InterpAbsEntries env L Γ Γ_symB' S γt (As.flatMap RegionAbs.entries) := by
  intro hnl_false Γ_symB'
  refine (ovs_split_valToSymB_toAbs env L Γ Γ_symB S γt F hto ty v_llbc hnoSymB hnoLoans hmutPlain).trans ?_
  iintro ⟨Hv, Habs⟩
  isplitl [Hv]
  · iapply (OwnValLoanFrac_valToSymB env L Γ Γ_symB S γt F.half F' v σ τ_b ty v_llbc hnoSymB hnl_false hcanMove)
    iexact Hv
  · iapply (InterpAbsEntries_congr_ctx env γt
      (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun e he σ' hs' => by
        simp [ovs_toAbs_noSymB_entries hto hnoSymB e he σ'] at hs')
      (fun e he σ' _ hs' _ => by
        simp [ovs_toAbs_noSymB_entries hto hnoSymB e he σ'] at hs')
      (fun e he σ' _ _ _ hs' _ => by
        simp [ovs_toAbs_noSymB_entries hto hnoSymB e he σ'] at hs')
      (fun _ _ _ _ => rfl)).mpr
    iexact Habs

end AbsEntryInterpretation

end Aeneas.IrisWP
