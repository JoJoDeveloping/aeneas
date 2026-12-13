import Proofs.Aeneas.Elab.TranslateStepCongruence

/-!
# Call, Drop, Control-Flow, & Function Body `ITreeRel` Congruence (`M75`)

Completes the statement- and body-level `ITreeRel` congruence layer atop
`Proofs.Aeneas.Elab.TranslateStepCongruence` in a companion module (`≤ 2,500` LoC):

1. **Section 1 (`CallAndDropCongruence`)**:
   - Typed-symbol invariants for `dagPrep_callArgsToAbs?`, `projOutputDagBuild?`,
     `extractCallSiteMatch?`, `bindProjOutput`, and `registerCallBacks`.
   - `extractStraightStepITree?_congr` and `extractShallowBoxDropITree?_congr`.
2. **Section 2 (`CompatCheckers`)**:
   - `tebCheckSymStmtsCompat?`, `tebCheckSymIntArmsCompat?`, `tebCheckSymEnumArmsCompat?`,
     `tebCheckCharonExtractCompat?`, and `tebCheckDropGlueExtractCompat?`.
3. **Section 3 (`BodyEvalCongruence`)**:
   - `tebCheckSymStmtsCompat?_to_checkSymStmts?`, `extractArmWithJoinITree?_congr`,
     mutual `evalSymStmtsITree?_congr` / `evalSymIntArmsITree?_congr` / `evalSymEnumArmsITree?_congr`,
     `evalFinalRetAndBacks_congr`, and `tebDropGlueInit_agrees`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open Aeneas.Sym
open Aeneas.Sym.Checker
open MiniRust.LLBC
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree ITreeF)
open _root_.MiniRust.Iris (termE)

/-! ## Section 1: Call, Drop, & Straight-Step Congruence -/

section CallAndDropCongruence

theorem tebDagPrep_callArgToAbs?_noTypedSym {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω_in : SymState} :
    ∀ (τ : SymTy) (v : SymVal) (A P : RegionVar → List AbsProjEntry),
      dagPrep_callArgToAbs? krate opaqueAdts Ω_in τ v = some (A, P) →
      (∀ ρ e, e ∈ A ρ → ∀ s t, tebEntryHasTypedSym s t e = false) ∧
      (∀ ρ e, e ∈ P ρ → ∀ s t, tebEntryHasTypedSym s t e = false) := by
  have aux : ∀ (sz : Nat),
      (∀ (τ : SymTy) (v : SymVal) (A P : RegionVar → List AbsProjEntry),
        sizeOf τ ≤ sz → dagPrep_callArgToAbs? krate opaqueAdts Ω_in τ v = some (A, P) →
        (∀ ρ e, e ∈ A ρ → ∀ s t, tebEntryHasTypedSym s t e = false) ∧
        (∀ ρ e, e ∈ P ρ → ∀ s t, tebEntryHasTypedSym s t e = false)) ∧
      (∀ (τs : List SymTy) (vs : List SymVal) (A P : RegionVar → List AbsProjEntry),
        sizeOf τs ≤ sz → dagPrep_callArgsToAbs? krate opaqueAdts Ω_in τs vs = some (A, P) →
        (∀ ρ e, e ∈ A ρ → ∀ s t, tebEntryHasTypedSym s t e = false) ∧
        (∀ ρ e, e ∈ P ρ → ∀ s t, tebEntryHasTypedSym s t e = false)) := by
    intro sz
    induction sz using WellFounded.induction Nat.lt_wfRel.wf with
    | h sz ih =>
      constructor
      · intro τ v A P hsz h
        rw [dagPrep_callArgToAbs?.eq_def] at h
        cases hnb : τ.hasBorrows
        · simp only [hnb, Bool.not_false, ↓reduceIte] at h
          split at h <;> try contradiction
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          exact ⟨(fun _ _ hc => (by cases hc)), (fun _ _ hc => (by cases hc))⟩
        · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases τ with
          | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never =>
            simp [SymTy.hasBorrows] at hnb
          | array _ _ | slice _ =>
            cases v <;> simp only at h <;> try contradiction
            split at h <;> try contradiction
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            refine ⟨fun ρ e hm _ _ => ?_, fun _ _ hc => by cases hc⟩
            dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
            subst hm; rfl
          | tuple τs =>
            cases v with
            | tuple vs =>
              exact (ih (sizeOf τs) (Nat.lt_of_lt_of_le (by simp +arith) hsz)).2 τs vs A P (Nat.le_refl _) h
            | symB _ _ =>
              dsimp only at h; split at h <;> try contradiction
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              refine ⟨fun ρ e hm _ _ => ?_, fun _ _ hc => by cases hc⟩
              dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
              subst hm; rfl
            | _ => cases h
          | box τ_in =>
            cases v with
            | box v_in =>
              exact (ih (sizeOf τ_in) (Nat.lt_of_lt_of_le (by simp +arith) hsz)).1 τ_in v_in A P (Nat.le_refl _) h
            | symB _ _ =>
              dsimp only at h; split at h <;> try contradiction
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              refine ⟨fun ρ e hm _ _ => ?_, fun _ _ hc => by cases hc⟩
              dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
              subst hm; rfl
            | _ => cases h
          | pattern τ_in _ =>
            exact (ih (sizeOf τ_in) (Nat.lt_of_lt_of_le (by simp +arith) hsz)).1 τ_in v A P (Nat.le_refl _) h
          | ref ρ τ_in rk =>
            cases rk with
            | Shared =>
              cases v with
              | borrowShr ℓ ty' =>
                dsimp only at h
                by_cases her : (ρ == .erased) = true
                · simp only [her, ↓reduceIte] at h
                  split at h <;> try contradiction
                  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                  exact ⟨(fun _ _ hc => (by cases hc)), (fun _ _ hc => (by cases hc))⟩
                · simp only [her, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hc1 : (!τ_in.hasBorrows && τ_in.eqUpToRegions ty') = true
                  · simp only [hc1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    refine ⟨fun ρ' e hm _ _ => ?_, fun _ _ hc => by cases hc⟩
                    dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
                    subst hm; rfl
                  · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h
                    split at h <;> try contradiction
                    cases hf : findLoanShr? Ω_in ℓ with
                    | none => rw [hf] at h; cases h
                    | some t_loan =>
                      rw [hf] at h; dsimp only at h; split at h <;> try contradiction
                      cases hrt : t_loan.read? Ω_in with
                      | none => rw [hrt] at h; cases h
                      | some vr =>
                        cases vr with
                        | loanShr _ snap =>
                          rw [hrt] at h; dsimp only at h; split at h <;> try contradiction
                          rw [Option.map_eq_some_iff] at h
                          rcases h with ⟨⟨A_in, P_in⟩, hin, hEq⟩
                          rw [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
                          obtain ⟨ihA, ihP⟩ := (ih (sizeOf τ_in) (Nat.lt_of_lt_of_le (by simp +arith) hsz)).1 τ_in snap A_in P_in (Nat.le_refl _) hin
                          refine ⟨fun ρ' e hm s t => ?_, ihP⟩
                          rcases List.mem_append.mp hm with h1 | h2
                          · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1
                            subst h1; rfl
                          · exact ihA ρ' e (List.mem_filter.mp h2).1 s t
                        | _ => rw [hrt] at h; cases h
              | symB _ _ =>
                dsimp only at h; split at h <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                refine ⟨fun ρ e hm _ _ => ?_, fun _ _ hc => by cases hc⟩
                dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
                subst hm; rfl
              | _ => cases h
            | Mut =>
              cases v with
              | borrowMut ℓ v_in =>
                dsimp only at h
                by_cases her : (ρ == .erased) = true
                · simp [her] at h
                · simp only [her, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hbi : τ_in.hasBorrows = true
                  · simp only [hbi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    cases v_in with
                    | symB _ _ =>
                      dsimp only at h; split at h <;> try contradiction
                      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                      constructor
                      · intro r e hm s t
                        rcases List.mem_append.mp hm with h1 | h2
                        · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1
                          subst h1; simp [tebEntryHasTypedSym, tebValHasTypedSym]
                        · split at h2 <;> simp only [List.mem_singleton, List.not_mem_nil] at h2
                          subst h2; rfl
                      · intro r e hm _ _
                        dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
                        subst hm; rfl
                    | _ => cases h
                  · simp only [hbi, Bool.not_false, ↓reduceIte] at h
                    split at h <;> try contradiction
                    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                    refine ⟨fun r e hm _ _ => ?_, fun _ _ hc => by cases hc⟩
                    dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
                    subst hm; simp [tebEntryHasTypedSym, tebValHasTypedSym]
              | symB _ _ =>
                dsimp only at h; split at h <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                refine ⟨fun ρ e hm _ _ => ?_, fun _ _ hc => by cases hc⟩
                dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
                subst hm; rfl
              | _ => cases h
          | adt _ _ _ _ _ | traitType _ _ =>
            cases v with
            | symB _ _ =>
              dsimp only at h; split at h <;> try contradiction
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
              refine ⟨fun r e hm _ _ => ?_, fun _ _ hc => by cases hc⟩
              dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
              subst hm; rfl
            | _ => cases h
      · intro τs vs A P hsz h
        rw [dagPrep_callArgsToAbs?.eq_def] at h
        cases τs with
        | nil =>
          cases vs with
          | nil =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            exact ⟨(fun _ _ hc => (by cases hc)), (fun _ _ hc => (by cases hc))⟩
          | cons _ _ => cases h
        | cons τ τs' =>
          cases vs with
          | nil => cases h
          | cons v vs' =>
            dsimp only at h
            cases hh : dagPrep_callArgToAbs? krate opaqueAdts Ω_in τ v with
            | none => rw [hh] at h; cases h
            | some p1 =>
              rcases p1 with ⟨Ah, Ph⟩; rw [hh] at h; dsimp only at h
              rw [Option.map_eq_some_iff] at h
              rcases h with ⟨⟨At, Pt⟩, htl, hEq⟩
              rw [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
              obtain ⟨hAh, hPh⟩ := (ih (sizeOf τ) (Nat.lt_of_lt_of_le (by simp +arith) hsz)).1 τ v Ah Ph (Nat.le_refl _) hh
              obtain ⟨hAt, hPt⟩ := (ih (sizeOf τs') (Nat.lt_of_lt_of_le (by simp +arith) hsz)).2 τs' vs' At Pt (Nat.le_refl _) htl
              exact ⟨fun r e hm => by rcases List.mem_append.mp hm with h1 | h2; exact hAh r e h1; exact hAt r e h2,
                     fun r e hm => by rcases List.mem_append.mp hm with h1 | h2; exact hPh r e h1; exact hPt r e h2⟩
  intro τ v A P; exact (aux (sizeOf τ)).1 τ v A P (Nat.le_refl _)

theorem tebDagPrep_callArgsToAbs?_noTypedSym {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω_in : SymState} :
    ∀ (τs : List SymTy) (vs : List SymVal) (A P : RegionVar → List AbsProjEntry),
      dagPrep_callArgsToAbs? krate opaqueAdts Ω_in τs vs = some (A, P) →
      (∀ ρ e, e ∈ A ρ → ∀ s t, tebEntryHasTypedSym s t e = false) ∧
      (∀ ρ e, e ∈ P ρ → ∀ s t, tebEntryHasTypedSym s t e = false)
  | [], [], A, P, h => by
    simp only [dagPrep_callArgsToAbs?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨(fun _ _ hc => (by cases hc)), (fun _ _ hc => (by cases hc))⟩
  | τ :: τs, v :: vs, A, P, h => by
    rw [dagPrep_callArgsToAbs?.eq_def] at h; dsimp only at h
    cases hh : dagPrep_callArgToAbs? krate opaqueAdts Ω_in τ v with
    | none => rw [hh] at h; cases h
    | some p1 =>
      rcases p1 with ⟨Ah, Ph⟩; rw [hh] at h; dsimp only at h
      rw [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨At, Pt⟩, htl, hEq⟩; rw [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
      obtain ⟨hAh, hPh⟩ := tebDagPrep_callArgToAbs?_noTypedSym τ v Ah Ph hh
      obtain ⟨hAt, hPt⟩ := tebDagPrep_callArgsToAbs?_noTypedSym τs vs At Pt htl
      exact ⟨fun r e hm => by rcases List.mem_append.mp hm with h1 | h2; exact hAh r e h1; exact hAt r e h2,
             fun r e hm => by rcases List.mem_append.mp hm with h1 | h2; exact hPh r e h1; exact hPt r e h2⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [dagPrep_callArgsToAbs?] at h

private theorem tebEmpty_symFresh (σ : SymId) : SymState.empty.SymFresh σ := by
  simp [SymState.SymFresh, SymState.containsSym, SymState.empty, SymState.getLocal?, SymState.getAnon?]

private theorem tebEmpty_loanFresh (ℓ : LLBC.Loan) : SymState.empty.LoanFresh ℓ := by
  simp [SymState.LoanFresh, SymState.containsLoan, SymState.empty, SymState.getLocal?, SymState.getAnon?, SymState.getStaticLoan?]

private theorem tebProjOutputDagBuild?_props :
    ∀ (sz : Nat) (τ : SymTy) (st st' : InitGenState) (v : SymVal)
      (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy)),
      sizeOf τ ≤ sz →
      projOutputDagBuild? τ st = some (v, A, P, S, st') →
      (∀ ρ, P ρ = []) ∧
      (∀ ρ₁ ρ₂ ℓ s₁ s₂, .loanShr ℓ s₁ ∈ A ρ₁ → .loanShr ℓ s₂ ∈ A ρ₂ → s₁ = s₂) := by
  intro sz
  induction sz using WellFounded.induction Nat.lt_wfRel.wf with
  | h sz ih =>
    have ihList : ∀ (τs : List SymTy) (st st' : InitGenState) (vs : List SymVal)
        (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy)),
        (∀ t ∈ τs, sizeOf t < sz) →
        projOutputDagListBuild? τs st = some (vs, A, P, S, st') →
        (∀ ρ, P ρ = []) ∧
        (∀ ρ₁ ρ₂ ℓ s₁ s₂, .loanShr ℓ s₁ ∈ A ρ₁ → .loanShr ℓ s₂ ∈ A ρ₂ → s₁ = s₂) := by
      intro τs
      induction τs with
      | nil =>
        intro st st' vs A P S _ h
        rw [projOutputDagListBuild?.eq_def] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨fun _ => rfl, fun _ _ _ _ _ hm => by cases hm⟩
      | cons t ts ih_ts =>
        intro st st' vs A P S hlt h
        rw [projOutputDagListBuild?.eq_def] at h; dsimp only at h
        cases hb1 : projOutputDagBuild? t st with
        | none => rw [hb1] at h; cases h
        | some res1 =>
          rcases res1 with ⟨vh, Ah, Ph, Sh, st₁⟩; rw [hb1] at h; dsimp only at h
          cases hb2 : projOutputDagListBuild? ts st₁ with
          | none => rw [hb2] at h; cases h
          | some res2 =>
            rcases res2 with ⟨vt, At, Pt, St, st₂⟩
            rw [hb2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            obtain ⟨hPh, hu1⟩ := ih (sizeOf t) (hlt t (.head _)) t st st₁ vh Ah Ph Sh (Nat.le_refl _) hb1
            obtain ⟨hPt, hu2⟩ := ih_ts st₁ st₂ vt At Pt St (fun x hx => hlt x (.tail _ hx)) hb2
            have hr1 := (dagPrep_projOutputDagBuild?_sound (Ω := SymState.empty) t st st₁ vh Ah Ph Sh
              (fun σ _ => tebEmpty_symFresh σ) (fun ℓ _ => tebEmpty_loanFresh ℓ) hb1).2.1
            have hr2 := (dagPrep_projOutputDagListBuild?_sound (Ω := SymState.empty) ts st₁ st₂ vt At Pt St
              (fun σ _ => tebEmpty_symFresh σ) (fun ℓ _ => tebEmpty_loanFresh ℓ) hb2).2.1
            refine ⟨fun ρ => by simp [hPh ρ, hPt ρ], fun ρ₁ ρ₂ ℓ s₁ s₂ h1 h2 => ?_⟩
            rcases List.mem_append.mp h1 with h1a | h1b <;> rcases List.mem_append.mp h2 with h2a | h2b
            · exact hu1 ρ₁ ρ₂ ℓ s₁ s₂ h1a h2a
            · exfalso
              have ha := (hr1.loanBound ℓ (Or.inr (Or.inl ⟨ρ₁, .loanShr ℓ s₁, h1a, by simp [AbsProjEntry.containsLoan]⟩))).2
              have hb := (hr2.loanBound ℓ (Or.inr (Or.inl ⟨ρ₂, .loanShr ℓ s₂, h2b, by simp [AbsProjEntry.containsLoan]⟩))).1
              exact Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le ha hb)
            · exfalso
              have ha := (hr2.loanBound ℓ (Or.inr (Or.inl ⟨ρ₁, .loanShr ℓ s₁, h1b, by simp [AbsProjEntry.containsLoan]⟩))).1
              have hb := (hr1.loanBound ℓ (Or.inr (Or.inl ⟨ρ₂, .loanShr ℓ s₂, h2a, by simp [AbsProjEntry.containsLoan]⟩))).2
              exact Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le hb ha)
            · exact hu2 ρ₁ ρ₂ ℓ s₁ s₂ h1b h2b
    intro τ st st' v A P S hsz h
    rw [projOutputDagBuild?.eq_def] at h
    cases hnb : τ.hasBorrows
    · simp only [hnb, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨fun _ => rfl, fun _ _ _ _ _ hm => by cases hm⟩
    · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases τ with
      | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never => simp [SymTy.hasBorrows] at hnb
      | array _ _ | slice _ => simp at h
      | tuple elems =>
        rw [Option.map_eq_some_iff] at h
        rcases h with ⟨⟨vs, A', P', S', st₁⟩, hb, hEq⟩
        simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact ihList elems st st₁ vs A' P' S' (fun x hx => by
          have := SymTy.mem_tuple_sizeOf_lt hx; omega) hb
      | box inner =>
        rw [Option.map_eq_some_iff] at h
        rcases h with ⟨⟨v', A', P', S', st₁⟩, hb, hEq⟩
        simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact ih (sizeOf inner) (Nat.lt_of_lt_of_le (by simp +arith) hsz) inner st st₁ v' A' P' S' (Nat.le_refl _) hb
      | pattern base _ =>
        exact ih (sizeOf base) (Nat.lt_of_lt_of_le (by simp +arith) hsz) base st st' v A P S (Nat.le_refl _) h
      | ref ρ inner rk =>
        cases rk with
        | Shared =>
          dsimp only at h
          by_cases her : (ρ == .erased) = true
          · simp only [her, ↓reduceIte] at h
            split at h <;> try contradiction
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            exact ⟨fun _ => rfl, fun _ _ _ _ _ hm => by cases hm⟩
          · simp only [her, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hunf : (inner.hasBorrows && inner.canUnfoldShared) = true
            · simp only [hunf, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at h
              rcases h with ⟨⟨vi, Ai, Pi, Si, st₂⟩, hb, rfl, rfl, rfl, rfl, rfl⟩
              obtain ⟨hPi, hu⟩ := ih (sizeOf inner) (Nat.lt_of_lt_of_le (by simp +arith) hsz) inner
                { st with nextLoan := st.nextLoan + 1 } st₂ vi Ai Pi Si (Nat.le_refl _) hb
              have hri := (dagPrep_projOutputDagBuild?_sound (Ω := SymState.empty) inner
                { st with nextLoan := st.nextLoan + 1 } st₂ vi Ai Pi Si
                (fun σ _ => tebEmpty_symFresh σ) (fun ℓ _ => tebEmpty_loanFresh ℓ) hb).2.1
              refine ⟨hPi, fun ρ₁ ρ₂ ℓ s₁ s₂ h1 h2 => ?_⟩
              rcases List.mem_append.mp h1 with h1a | h1b <;> rcases List.mem_append.mp h2 with h2a | h2b
              · split at h1a <;> simp only [List.mem_singleton, List.not_mem_nil] at h1a
                split at h2a <;> simp only [List.mem_singleton, List.not_mem_nil] at h2a
                cases h1a; cases h2a; rfl
              · exfalso; split at h1a <;> simp only [List.mem_singleton, List.not_mem_nil] at h1a
                injection h1a with hle _; subst hle
                have hb' := (hri.loanBound st.nextLoan (Or.inr (Or.inl ⟨ρ₂, .loanShr st.nextLoan s₂, h2b, by simp [AbsProjEntry.containsLoan]⟩))).1
                exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hb')
              · exfalso; split at h2a <;> simp only [List.mem_singleton, List.not_mem_nil] at h2a
                injection h2a with hle _; subst hle
                have hb' := (hri.loanBound st.nextLoan (Or.inr (Or.inl ⟨ρ₁, .loanShr st.nextLoan s₁, h1b, by simp [AbsProjEntry.containsLoan]⟩))).1
                exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hb')
              · exact hu ρ₁ ρ₂ ℓ s₁ s₂ h1b h2b
            · simp only [hunf, Bool.false_eq_true, ↓reduceIte] at h
              split at h <;> try contradiction
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              refine ⟨fun _ => rfl, fun ρ₁ ρ₂ ℓ s₁ s₂ h1 h2 => ?_⟩
              dsimp only at h1 h2
              split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1
              split at h2 <;> simp only [List.mem_singleton, List.not_mem_nil] at h2
              cases h1; cases h2; rfl
        | Mut =>
          dsimp only at h
          split at h <;> try contradiction
          by_cases hbi : inner.hasBorrows = true
          · simp only [hbi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            split at h <;> try contradiction
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            refine ⟨fun _ => rfl, fun ρ₁ ρ₂ ℓ s₁ s₂ h1 _ => ?_⟩
            dsimp only at h1
            rcases List.mem_append.mp h1 with h1x | h1x <;>
              (split at h1x <;> (simp only [List.mem_singleton, List.not_mem_nil] at h1x; try cases h1x))
          · simp only [hbi, Bool.not_false, ↓reduceIte] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            refine ⟨fun _ => rfl, fun ρ₁ ρ₂ ℓ s₁ s₂ h1 _ => ?_⟩
            dsimp only at h1
            split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1; cases h1
      | adt _ _ _ _ _ | traitType _ _ =>
        dsimp only at h
        split at h <;> try contradiction
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        refine ⟨fun _ => rfl, fun ρ₁ ρ₂ ℓ s₁ s₂ h1 _ => ?_⟩
        dsimp only at h1
        split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1; cases h1

private theorem tebFindSome_loanShr_eq {A_list : List AbsProjEntry} {ℓ : LLBC.Loan} {v_in : SymVal}
    (hmem : AbsProjEntry.loanShr ℓ v_in ∈ A_list)
    (huniq : ∀ s₁ s₂, AbsProjEntry.loanShr ℓ s₁ ∈ A_list → AbsProjEntry.loanShr ℓ s₂ ∈ A_list → s₁ = s₂) :
    A_list.findSome? (fun | .loanShr ℓ' snap => if ℓ' == ℓ then some snap else none | _ => none) =
      some v_in := by
  cases hfs : A_list.findSome? (fun | .loanShr ℓ' snap => if ℓ' == ℓ then some snap else none | _ => none) with
  | none =>
    have hnone := List.findSome?_eq_none_iff.mp hfs (.loanShr ℓ v_in) hmem
    simp at hnone
  | some snap =>
    obtain ⟨e, he, hfe⟩ := dagPrep_findSome?_mem hfs
    cases e <;> simp only at hfe <;> try cases hfe
    rename_i ℓ' s'
    split at hfe <;> try cases hfe
    rename_i hbeq
    have rflℓ := beq_iff_eq.mp hbeq; subst rflℓ
    rw [huniq snap v_in he hmem]

def tebSymTyHasNoPattern : SymTy → Bool
  | .pattern _ _ => false
  | .tuple ts => ts.attach.all fun ⟨t, ht⟩ => have := list_mem_sizeOf_lt ht; tebSymTyHasNoPattern t
  | .box inner | .ref _ inner _ => tebSymTyHasNoPattern inner
  | _ => true
termination_by τ => sizeOf τ

private theorem tebBindProjOutput_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (mainPairs : List (RegionVar × AbsId))
    (A_full : RegionVar → List AbsProjEntry)
    (huniq : ∀ ρ₁ ρ₂ ℓ s₁ s₂, .loanShr ℓ s₁ ∈ A_full ρ₁ → .loanShr ℓ s₂ ∈ A_full ρ₂ → s₁ = s₂) :
    ∀ (sz : Nat) (Q : SymId → SymTy → Prop) (Γ₁ Γ₂ : SymValEnv ctx)
      (τ : SymTy) (st st' : InitGenState) (v : SymVal)
      (A_sub P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
      (a : ctx.carrier τ),
      sizeOf τ ≤ sz →
      tebSymTyHasNoPattern τ = true →
      EnvValsAgreePred Q Γ₁ Γ₂ →
      projOutputDagBuild? τ st = some (v, A_sub, P, S, st') →
      (∀ ρ e, e ∈ A_sub ρ → e ∈ A_full ρ) →
      EnvValsAgreePred (fun s t => Q s t ∨ tebValHasTypedSym s t v = true ∨
          ∃ ρ e, e ∈ A_sub ρ ∧ tebEntryHasTypedSym s t e = true)
        (bindProjOutput ctx mainPairs A_full τ v a Γ₁)
        (bindProjOutput ctx mainPairs A_full τ v a Γ₂) := by
  intro sz
  induction sz using WellFounded.induction Nat.lt_wfRel.wf with
  | h sz ih =>
    have ihList : ∀ (Q : SymId → SymTy → Prop) (Γ₁ Γ₂ : SymValEnv ctx)
        (τs : List SymTy) (st st' : InitGenState) (vs : List SymVal)
        (A_sub P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
        (tup : rightProdType (τs.map ctx.carrier)),
        (∀ t ∈ τs, sizeOf t < sz) →
        (∀ t ∈ τs, tebSymTyHasNoPattern t = true) →
        EnvValsAgreePred Q Γ₁ Γ₂ →
        projOutputDagListBuild? τs st = some (vs, A_sub, P, S, st') →
        (∀ ρ e, e ∈ A_sub ρ → e ∈ A_full ρ) →
        EnvValsAgreePred (fun s t => Q s t ∨ (∃ v ∈ vs, tebValHasTypedSym s t v = true) ∨
            ∃ ρ e, e ∈ A_sub ρ ∧ tebEntryHasTypedSym s t e = true)
          (bindProjOutput.bindProjOutputList ctx mainPairs A_full τs vs (unpackRightProd ctx τs tup) Γ₁)
          (bindProjOutput.bindProjOutputList ctx mainPairs A_full τs vs (unpackRightProd ctx τs tup) Γ₂) := by
      intro Q Γ₁ Γ₂ τs
      induction τs generalizing Q Γ₁ Γ₂ with
      | nil =>
        intro st st' vs A_sub P S tup _ _ hQ h _
        rw [projOutputDagListBuild?.eq_def] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        simp only [bindProjOutput.bindProjOutputList]
        exact hQ.mono fun s t ht => by
          rcases ht with h0 | ⟨_, hc, _⟩ | ⟨_, _, hc, _⟩; exact h0; cases hc; cases hc
      | cons t ts ih_ts =>
        intro st st' vs A_sub P S tup hlt hnpL hQ h hsub
        rw [projOutputDagListBuild?.eq_def] at h; dsimp only at h
        cases hb1 : projOutputDagBuild? t st with
        | none => rw [hb1] at h; cases h
        | some res1 =>
          rcases res1 with ⟨vh, Ah, Ph, Sh, st₁⟩; rw [hb1] at h; dsimp only at h
          cases hb2 : projOutputDagListBuild? ts st₁ with
          | none => rw [hb2] at h; cases h
          | some res2 =>
            rcases res2 with ⟨vt, At, Pt, St, st₂⟩
            rw [hb2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            cases ts with
            | nil =>
              rw [projOutputDagListBuild?.eq_def] at hb2
              simp only [Option.some.injEq, Prod.mk.injEq] at hb2; rcases hb2 with ⟨rfl, rfl, rfl, rfl, rfl⟩
              dsimp only [unpackRightProd, bindProjOutput.bindProjOutputList]
              simp only [↓reduceDIte, cast_eq]
              have h1 := ih (sizeOf t) (hlt t (.head _)) Q Γ₁ Γ₂ t st st₁ vh Ah Ph Sh tup
                (Nat.le_refl _) (hnpL t (.head _)) hQ hb1 (fun ρ e hm => hsub ρ e (by simpa using hm))
              exact h1.mono fun s t' hm => by
                rcases hm with h0 | ⟨v', hv', hv'T⟩ | ⟨ρ, e, he, heT⟩
                · exact Or.inl h0
                · simp only [List.mem_singleton] at hv'; subst hv'
                  exact Or.inr (Or.inl hv'T)
                · exact Or.inr (Or.inr ⟨ρ, e, by simpa using he, heT⟩)
            | cons t₂ ts' =>
              rcases tup with ⟨a', tl⟩
              dsimp only [unpackRightProd, bindProjOutput.bindProjOutputList]
              simp only [↓reduceDIte, cast_eq]
              have h1 := ih (sizeOf t) (hlt t (.head _)) Q Γ₁ Γ₂ t st st₁ vh Ah Ph Sh a'
                (Nat.le_refl _) (hnpL t (.head _)) hQ hb1 (fun ρ e hm => hsub ρ e (List.mem_append_left _ hm))
              have h2 := ih_ts _ _ _ st₁ st₂ vt At Pt St tl
                (fun x hx => hlt x (.tail _ hx)) (fun x hx => hnpL x (.tail _ hx)) h1 hb2
                (fun ρ e hm => hsub ρ e (List.mem_append_right _ hm))
              refine h2.mono fun s t' hm => ?_
              rcases hm with h0 | ⟨v', hv', hv'T⟩ | ⟨ρ, e, he, heT⟩
              · exact .inl (.inl h0)
              · rcases List.mem_cons.mp hv' with rfl | htl
                · exact .inl (.inr (.inl hv'T))
                · exact .inr (.inl ⟨v', htl, hv'T⟩)
              · rcases List.mem_append.mp he with h1a | h1b
                · exact .inl (.inr (.inr ⟨ρ, e, h1a, heT⟩))
                · exact .inr (.inr ⟨ρ, e, h1b, heT⟩)
    intro Q Γ₁ Γ₂ τ st st' v A_sub P S a hsz hnp hQ h hsub
    rw [projOutputDagBuild?.eq_def] at h
    cases hnb : τ.hasBorrows
    · simp only [hnb, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      simp only [bindProjOutput]
      refine (hQ.insert st.nextSym τ a).mono fun s t ht => ?_
      rcases ht with h0 | hv | ⟨_, _, hc, _⟩
      · exact .inl h0
      · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hv
        exact .inr ⟨hv.1.symm, hv.2.symm⟩
      · cases hc
    · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases τ with
      | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never =>
        simp [SymTy.hasBorrows] at hnb
      | array _ _ | slice _ => simp at h
      | tuple elems =>
        rw [Option.map_eq_some_iff] at h
        rcases h with ⟨⟨vs, A', P', S', st₁⟩, hb, hEq⟩
        simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
        rw [bindProjOutput.eq_def]; dsimp only
        have hnpE : ∀ x ∈ elems, tebSymTyHasNoPattern x = true := fun x hx => by
          rw [tebSymTyHasNoPattern] at hnp
          simp only [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at hnp
          exact hnp x hx
        have hL := ihList Q Γ₁ Γ₂ elems st st₁ vs A' P' S' (cast (ctx.carrier_tuple elems) a)
          (fun x hx => by have := SymTy.mem_tuple_sizeOf_lt hx; omega) hnpE hQ hb hsub
        exact hL.mono fun s t ht => by
          rcases ht with h0 | hv | hA
          · exact .inl h0
          · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
            rcases hv with ⟨w, hw, hwt⟩
            exact .inr (.inl ⟨w, hw, hwt⟩)
          · exact .inr (.inr hA)
      | box inner =>
        rw [Option.map_eq_some_iff] at h
        rcases h with ⟨⟨vi, A', P', S', st₁⟩, hb, hEq⟩
        simp only [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl⟩
        rw [bindProjOutput.eq_def]; dsimp only
        have hnpI : tebSymTyHasNoPattern inner = true := by simpa [tebSymTyHasNoPattern] using hnp
        have hI := ih (sizeOf inner) (Nat.lt_of_lt_of_le (by simp +arith) hsz) Q Γ₁ Γ₂ inner st st₁ vi A' P' S'
          (cast (ctx.carrier_box inner) a) (Nat.le_refl _) hnpI hQ hb hsub
        exact hI.mono fun s t ht => by
          rcases ht with h0 | hv | hA
          · exact .inl h0
          · exact .inr (.inl (by simpa [tebValHasTypedSym] using hv))
          · exact .inr (.inr hA)
      | pattern _ _ => simp [tebSymTyHasNoPattern] at hnp
      | ref ρ inner rk =>
        have hnpI : tebSymTyHasNoPattern inner = true := by simpa [tebSymTyHasNoPattern] using hnp
        cases rk with
        | Shared =>
          dsimp only at h
          by_cases her : (ρ == .erased) = true
          · simp only [her, ↓reduceIte] at h
            split at h <;> try contradiction
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            rw [bindProjOutput.eq_def]; rw [bindProjOutput.eq_def]
            simp only [her, ↓reduceIte]
            exact hQ.mono fun s t ht => by
              rcases ht with h0 | hv | ⟨_, _, hc, _⟩; exact h0; simp [tebValHasTypedSym] at hv; cases hc
          · simp only [her, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hunf : (inner.hasBorrows && inner.canUnfoldShared) = true
            · simp only [hunf, ↓reduceIte, Option.map_eq_some_iff, Prod.mk.injEq] at h
              rcases h with ⟨⟨vi, Ai, Pi, Si, st₂⟩, hb, rfl, rfl, rfl, rfl, rfl⟩
              have hmem : AbsProjEntry.loanShr st.nextLoan vi ∈ A_full ρ :=
                hsub ρ _ (List.mem_append_left _ (by simp))
              have hfs := tebFindSome_loanShr_eq hmem (huniq ρ ρ st.nextLoan)
              rw [bindProjOutput.eq_def]; rw [bindProjOutput.eq_def]; dsimp only
              simp only [her, Bool.false_eq_true, ↓reduceIte]
              erw [hfs]; dsimp only
              have hI := ih (sizeOf inner) (Nat.lt_of_lt_of_le (by simp +arith) hsz) Q Γ₁ Γ₂ inner
                { st with nextLoan := st.nextLoan + 1 } st₂ vi Ai Pi Si
                (cast (ctx.carrier_ref ρ inner .Shared) a) (Nat.le_refl _) hnpI hQ hb
                (fun r e hm => hsub r e (List.mem_append_right _ hm))
              refine hI.mono fun s t ht => ?_
              rcases ht with h0 | hvi | ⟨r, e, he, heT⟩
              · exact .inl h0
              · simp [tebValHasTypedSym] at hvi
              · rcases List.mem_append.mp he with h1 | h2
                · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1
                  subst h1; exact .inr (.inl (by simpa [tebEntryHasTypedSym] using heT))
                · exact .inr (.inr ⟨r, e, h2, heT⟩)
            · simp only [hunf, Bool.false_eq_true, ↓reduceIte] at h
              split at h <;> try contradiction
              simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              have hmem : AbsProjEntry.loanShr st.nextLoan (.sym st.nextSym inner) ∈ A_full ρ :=
                hsub ρ _ (by simp)
              have hfs := tebFindSome_loanShr_eq hmem (huniq ρ ρ st.nextLoan)
              rw [bindProjOutput.eq_def]; rw [bindProjOutput.eq_def]; dsimp only
              simp only [her, Bool.false_eq_true, ↓reduceIte]
              erw [hfs]; dsimp only
              rw [bindProjOutput.eq_def]; rw [bindProjOutput.eq_def]; dsimp only
              refine (hQ.insert st.nextSym inner (cast (ctx.carrier_ref ρ inner .Shared) a)).mono fun s t ht => ?_
              rcases ht with h0 | hv | ⟨r, e, he, heT⟩
              · exact .inl h0
              · simp [tebValHasTypedSym] at hv
              · split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he
                subst he; simp only [tebEntryHasTypedSym, tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at heT
                exact .inr ⟨heT.1.symm, heT.2.symm⟩
        | Mut =>
          dsimp only at h
          split at h <;> try contradiction
          by_cases hbi : inner.hasBorrows = true
          · simp only [hbi, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            split at h <;> try contradiction
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            rw [bindProjOutput.eq_def]; rw [bindProjOutput.eq_def]; dsimp only
            rw [bindProjOutput.eq_def]; rw [bindProjOutput.eq_def]; dsimp only
            refine (hQ.insert st.nextSym inner (cast (ctx.carrier_ref ρ inner .Mut) a)).mono fun s t ht => ?_
            rcases ht with h0 | hv | ⟨r, e, he, heT⟩
            · exact .inl h0
            · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hv
              exact .inr ⟨hv.1.symm, hv.2.symm⟩
            · rcases List.mem_append.mp he with h1 | h2
              · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1
                subst h1; cases heT
              · split at h2 <;> simp only [List.mem_singleton, List.not_mem_nil] at h2
                subst h2; simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at heT
                exact .inr ⟨heT.1.symm, heT.2.symm⟩
          · simp only [hbi, Bool.not_false, ↓reduceIte] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            rw [bindProjOutput.eq_def]; rw [bindProjOutput.eq_def]; dsimp only
            rw [bindProjOutput.eq_def]; rw [bindProjOutput.eq_def]; dsimp only
            refine (hQ.insert st.nextSym inner (cast (ctx.carrier_ref ρ inner .Mut) a)).mono fun s t ht => ?_
            rcases ht with h0 | hv | ⟨r, e, he, heT⟩
            · exact .inl h0
            · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hv
              exact .inr ⟨hv.1.symm, hv.2.symm⟩
            · split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he
              subst he; cases heT
      | adt _ _ _ _ _ | traitType _ _ =>
        dsimp only at h
        split at h <;> try contradiction
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        rw [bindProjOutput.eq_def]; rw [bindProjOutput.eq_def]; dsimp only
        refine (hQ.insert st.nextSym _ a).mono fun s t ht => ?_
        rcases ht with h0 | hv | ⟨r, e, he, heT⟩
        · exact .inl h0
        · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hv
          exact .inr ⟨hv.1.symm, hv.2.symm⟩
        · split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he
          subst he; simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at heT
          exact .inr ⟨heT.1.symm, heT.2.symm⟩

private theorem tebExtractCallSiteMatch?_props {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {Ω_in Ω_mid : SymState} {info : InferredSigSlots} {argVals : List SymVal}
    {v_ret : SymVal} {mainPairs pipePairs : List (RegionVar × AbsId)}
    {A_in P_in A_out P_out : RegionVar → List AbsProjEntry}
    (hex : extractCallSiteMatch? krate opaqueAdts fd Ω_in info argVals =
      some (v_ret, Ω_mid, mainPairs, pipePairs, A_in, P_in, A_out, P_out)) :
    (∃ S_ret st', projOutputDagBuild? info.sig.output { nextSym := Ω_in.freshSym, nextLoan := Ω_in.freshLoan } =
        some (v_ret, A_out, P_out, S_ret, st')) ∧
    (∀ ρ₁ ρ₂ ℓ s₁ s₂, .loanShr ℓ s₁ ∈ A_out ρ₁ → .loanShr ℓ s₂ ∈ A_out ρ₂ → s₁ = s₂) ∧
    (∀ s t, tebStateHasTypedSym Ω_mid s t = true →
      tebStateHasTypedSym Ω_in s t = true ∨
        ∃ ρ e, e ∈ A_out ρ ∧ tebEntryHasTypedSym s t e = true) := by
  dsimp only [extractCallSiteMatch?] at hex
  split at hex <;> try contradiction
  cases ha : dagPrep_callArgsToAbs? krate opaqueAdts Ω_in info.sig.inputs argVals with
  | none => rw [ha] at hex; cases hex
  | some p =>
    rcases p with ⟨Ai, Pi⟩; rw [ha] at hex; dsimp only at hex
    cases ho : projOutputDagBuild? info.sig.output { nextSym := Ω_in.freshSym, nextLoan := Ω_in.freshLoan } with
    | none => rw [ho] at hex; cases hex
    | some q =>
      rcases q with ⟨vr, Ao, Po, S_ret, st'⟩; rw [ho] at hex; dsimp only at hex
      split at hex <;> try contradiction
      split at hex <;> try contradiction
      simp only [Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨hPo, huniq⟩ := tebProjOutputDagBuild?_props (sizeOf info.sig.output) info.sig.output
        { nextSym := Ω_in.freshSym, nextLoan := Ω_in.freshLoan } st' vr Ao Po S_ret
        (Nat.le_refl _) ho
      obtain ⟨hnoAi, hnoPi⟩ := tebDagPrep_callArgsToAbs?_noTypedSym info.sig.inputs argVals Ai Pi ha
      refine ⟨⟨S_ret, st', rfl⟩, huniq, fun s t ht => ?_⟩
      simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at ht ⊢
      rcases ht with hlocan | ⟨A, hAm, e, he, heT⟩
      · exact .inl (.inl hlocan)
      · rcases List.mem_append.mp hAm with hOld | hNew
        · exact .inl (.inr ⟨A, hOld, e, he, heT⟩)
        · rcases buildDagAbsList_mem_cases hNew with ⟨ρ, _, _, hEq⟩ | ⟨ρ, _, hEq⟩
          · rw [hEq] at he
            rcases List.mem_append.mp he with h1 | h2
            · rw [hnoPi ρ e h1 s t] at heT; cases heT
            · rw [hPo ρ] at h2; cases h2
          · rw [hEq] at he
            rcases List.mem_append.mp he with h1 | h2
            · rw [hnoAi ρ e h1 s t] at heT; cases heT
            · exact .inr ⟨ρ, e, (List.mem_filter.mp h2).1, heT⟩

private theorem tebRegisterCallBacksAux_nil {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots)
    (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal)
    (br : rightProdType (([] : List RegionVar).map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
    (env : SymExecEnv ctx) :
    registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? [] br env = env := by
  rw [registerCallBacksAux.eq_def]

private theorem tebRegisterCallBacksAux_cons2 {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots)
    (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal)
    (ρ₁ ρ₂ : RegionVar) (rest : List RegionVar)
    (br₁ : BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info ρ₁ ctx.adtMap)
    (tl : rightProdType ((ρ₂ :: rest).map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
    (env : SymExecEnv ctx) :
    registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? (ρ₁ :: ρ₂ :: rest) (br₁, tl) env =
      registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? (ρ₂ :: rest) tl
        (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? [ρ₁] br₁ env) := by
  rw [registerCallBacksAux.eq_def]

private theorem tebRegisterCallBacks_slots_backs {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (info : InferredSigSlots)
    (mainPairs pipePairs : List (RegionVar × AbsId))
    (A_in P_in A_out P_out : RegionVar → List AbsProjEntry)
    (argVals? : Option (List SymVal)) (retVal? : Option SymVal) :
    ∀ (regs : List RegionVar)
      (backs : rightProdType (regs.map (BackRegionClosure Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts info · ctx.adtMap)))
      {e₁ e₂ : SymExecEnv ctx},
      e₁.slots = e₂.slots → e₁.backs = e₂.backs →
      (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs e₁).slots =
        (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs e₂).slots ∧
      (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs e₁).backs =
        (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs e₂).backs ∧
      (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs e₁).vals = e₁.vals ∧
      (registerCallBacksAux ctx info mainPairs pipePairs A_in P_in A_out P_out argVals? retVal? regs backs e₂).vals = e₂.vals
  | [], _, _, _, hs, hb => by
    simp only [tebRegisterCallBacksAux_nil]
    exact ⟨hs, hb, trivial, trivial⟩
  | [ρ], br, e₁, e₂, hs, hb => by
    iterate 2 (rw [registerCallBacksAux.eq_def]; dsimp only)
    cases lookupDagAbsId? mainPairs ρ with
    | none => exact ⟨hs, hb, rfl, rfl⟩
    | some id_m =>
      by_cases hni : info.sig.nestedInnerRegions.contains ρ
      · simp only [hni, ↓reduceDIte]
        cases lookupDagAbsId? pipePairs ρ with
        | none =>
          refine ⟨hs, ?_, rfl, rfl⟩
          funext k; simp only [SymExecEnv.insertBack]; split <;> simp [hb]
        | some id_p =>
          refine ⟨hs, ?_, rfl, rfl⟩
          funext k; simp only [SymExecEnv.insertBack]; split <;> try rfl
          split <;> simp [hb]
      · simp only [dite_eq_right hni]
        refine ⟨hs, ?_, rfl, rfl⟩
        funext k; simp only [SymExecEnv.insertBack]; split <;> simp [hb]
  | ρ₁ :: ρ₂ :: rest, (br₁, tl), e₁, e₂, hs, hb => by
    simp only [tebRegisterCallBacksAux_cons2]
    obtain ⟨h1, h2, h3, h4⟩ := tebRegisterCallBacks_slots_backs ctx info mainPairs pipePairs A_in P_in A_out P_out
      argVals? retVal? [ρ₁] br₁ hs hb
    obtain ⟨h1', h2', h3', h4'⟩ := tebRegisterCallBacks_slots_backs ctx info mainPairs pipePairs A_in P_in A_out P_out
      argVals? retVal? (ρ₂ :: rest) tl h1 h2
    exact ⟨h1', h2', h3'.trans h3, h4'.trans h4⟩
  termination_by regs _ _ _ _ _ => regs.length

theorem tebWrapPostWeaken_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {p₁ p₂ : SymPost}
    {xf : SymOutcome → SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hxf : ∀ o Ω₁, p₁.get o = some Ω₁ →
      ∃ Ω₂, p₂.get o = some Ω₂ ∧
        ∀ e₁ e₂, EnvStateAgree Ω₁ e₁ e₂ → ITreeRel (EnvStateAgree Ω₂) (xf o e₁) (xf o e₂))
    {it₁ it₂ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    {env₁ env₂ : SymExecEnv ctx}
    (hit : ITreeRel (SymExitValRel p₁) (it₁ env₁) (it₂ env₂)) :
    ITreeRel (SymExitValRel p₂)
      (tebWrapPostWeaken ctx xf it₁ env₁) (tebWrapPostWeaken ctx xf it₂ env₂) := by
  dsimp only [tebWrapPostWeaken]
  refine ITreeRel.bind hit fun x y hxy => ?_
  cases x <;> cases y <;> simp only [SymExitValRel] at hxy <;> try exact False.elim hxy
  · rcases hxy with ⟨Ω₁, hget, h1⟩
    obtain ⟨Ω₂, hget₂, hxf₂⟩ := hxf .cont_normal Ω₁ hget
    exact ITreeRel.bind (hxf₂ _ _ h1) fun _ _ h2 => ITreeRel.pure ⟨Ω₂, hget₂, h2⟩
  · rcases hxy with ⟨rfl, Ω₁, hget, h1⟩
    obtain ⟨Ω₂, hget₂, hxf₂⟩ := hxf (.brk _) Ω₁ hget
    exact ITreeRel.bind (hxf₂ _ _ h1) fun _ _ h2 => ITreeRel.pure ⟨rfl, Ω₂, hget₂, h2⟩
  · rcases hxy with ⟨rfl, Ω₁, hget, h1⟩
    obtain ⟨Ω₂, hget₂, hxf₂⟩ := hxf (.cont_loop _) Ω₁ hget
    exact ITreeRel.bind (hxf₂ _ _ h1) fun _ _ h2 => ITreeRel.pure ⟨rfl, Ω₂, hget₂, h2⟩
  · rcases hxy with ⟨Ω₁, hget, h1⟩
    obtain ⟨Ω₂, hget₂, hxf₂⟩ := hxf .ret Ω₁ hget
    exact ITreeRel.bind (hxf₂ _ _ h1) fun _ _ h2 => ITreeRel.pure ⟨Ω₂, hget₂, h2⟩

theorem tebWrapPostWeaken_normal_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {post₀ : SymPost} {Ω_mid Ω_fin : SymState}
    {xf_rel : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hxf : ∀ e₁ e₂, EnvStateAgree Ω_mid e₁ e₂ → ITreeRel (EnvStateAgree Ω_fin) (xf_rel e₁) (xf_rel e₂))
    {it₁ it₂ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    {env₁ env₂ : SymExecEnv ctx}
    (hit : ITreeRel (SymExitValRel (post₀.withNormal Ω_mid)) (it₁ env₁) (it₂ env₂)) :
    ITreeRel (SymExitValRel (post₀.withNormal Ω_fin))
      (tebWrapPostWeaken ctx (fun | .cont_normal => xf_rel | _ => fun env => pure env) it₁ env₁)
      (tebWrapPostWeaken ctx (fun | .cont_normal => xf_rel | _ => fun env => pure env) it₂ env₂) :=
  tebWrapPostWeaken_congr ctx (fun o Ω₁ hget => by
    cases o with
    | cont_normal =>
      simp only [SymPost.get_withNormal_normal, Option.some.injEq] at hget; subst hget
      exact ⟨Ω_fin, SymPost.get_withNormal_normal _ _, hxf⟩
    | brk d => exact ⟨Ω₁, hget, fun _ _ h => ITreeRel.pure h⟩
    | cont_loop d => exact ⟨Ω₁, hget, fun _ _ h => ITreeRel.pure h⟩
    | ret => exact ⟨Ω₁, hget, fun _ _ h => ITreeRel.pure h⟩) hit

theorem extractStraightStepITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (dropOracle : DropSpecOracle Eff krate ctx) (callOracle : CallSpecOracle Eff krate ctx)
    {spec : SymOracleSpec}
    (hcall : ∀ fnOp, (callOracle fnOp).map (fun e => e.info) = spec.callSig? fnOp)
    {argCount : Nat} {Ω Ω_mid Ω_fin : SymState} {s : Statement} {postRel : List StateRelStep}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (post₀ : SymPost)
    (hs : dagPrep_checkStraightStep? krate opaqueAdts ctx.aliasFuel fd spec argCount Ω s = some Ω_mid)
    (hmono : tebStaticLoansMonoB Ω Ω_mid = true)
    (hrelAgree : tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω_mid postRel = true)
    (hrel : checkStateRelTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω_mid postRel = some Ω_fin)
    (hcallOutNoPat : ∀ c' dest' uw' info', s = .Call c' dest' uw' → spec.callSig? c'.func = some info' →
      tebSymTyHasNoPattern info'.sig.output = true)
    (hex : extractStraightStepITree? krate opaqueAdts ctx dropOracle callOracle spec argCount Ω s postRel = some (Ω_fin, it))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂) :
    ITreeRel (SymExitValRel (post₀.withNormal Ω_fin)) (it env₁) (it env₂) := by
  have hsglob := StaticGlobalSig.empty_valid ctx Ω
  obtain ⟨xf_rel, hex_rel, _, _⟩ :=
    extractStateRelTraceITree?_sound ctx (StaticGlobalSig.empty_valid ctx Ω_mid) hrel
  have hxf_congr : ∀ e₁ e₂, EnvStateAgree Ω_mid e₁ e₂ →
      ITreeRel (EnvStateAgree Ω_fin) (xf_rel e₁) (xf_rel e₂) :=
    fun e₁ e₂ h => extractStateRelTraceITree?_congr ctx hrelAgree hex_rel h
  cases s with
  | Assign dest rv =>
    dsimp only [dagPrep_checkStraightStep?] at hs
    cases hrv : dagPrep_evalRval? krate opaqueAdts ctx.aliasFuel Ω rv (placeSymTy? krate ctx.aliasFuel dest) with
    | none => rw [hrv] at hs; cases hs
    | some p =>
      rcases p with ⟨v_new, τ_new, Ω₁⟩; rw [hrv] at hs; dsimp only at hs
      cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω₁ dest with
      | none => rw [hp] at hs; cases hs
      | some q =>
        rcases q with ⟨sp, Ω₂⟩; rw [hp] at hs; dsimp only at hs
        obtain ⟨hbnd', hs⟩ := dp_ite_none_some hs
        have hbnd : dagPrep_checkPlaceBounds Ω₂ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₂ sp <;> simp_all
        cases hres : resolvePlace? Ω₂ sp 16 with
        | none => rw [hres] at hs; cases hs
        | some h_dest =>
          rw [hres] at hs; dsimp only at hs
          obtain ⟨hal, hs⟩ := dp_ite_none_some hs
          have hal' : noAliasedBoxDerefPtr Ω₂ sp = true ∧ h_dest.insideLoanShr = false := by
            cases h1 : noAliasedBoxDerefPtr Ω₂ sp <;> cases h2 : h_dest.insideLoanShr <;> simp_all
          cases hread : h_dest.read? Ω₂ with
          | none => rw [hread] at hs; cases hs
          | some v_old =>
            cases hty : placeSymTy? krate ctx.aliasFuel dest with
            | none => rw [hread, hty] at hs; cases hs
            | some τ_dest =>
              rw [hread, hty] at hs; dsimp only at hs
              obtain ⟨hc, hw⟩ := dp_ite_some hs; simp only [Bool.and_eq_true] at hc
              obtain ⟨it_rv, hex_rv, hm1, _⟩ := extractRvalITree?_sound ctx hsglob hrv
              obtain ⟨it_pl, hex_pl, _, _⟩ := extractPlaceExprITree?_sound ctx (StaticGlobalSig.empty_valid ctx Ω₁) hp
              dsimp only [extractStraightStepITree?] at hex
              rw [hex_rv] at hex; dsimp only at hex; rw [hex_pl] at hex
              simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hal'.1, hal'.2,
                Bool.or_self, hread, hty, hc.1, hc.2, Bool.and_self, hw, hmono, hex_rel, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨_, rfl⟩
              refine ITreeRel.bind (extractRvalITree?_congr ctx (fun _ _ => False) hex_rv hagree.to_P)
                fun ⟨e₁, _⟩ ⟨e₂, _⟩ ⟨h1, _⟩ => ?_
              refine ITreeRel.bind (extractPlaceExprITree?_congr ctx
                (fun s t => False ∨ tebValHasTypedSym s t v_new = true) hex_pl h1)
                fun e₁' e₂' h2 => ?_
              have h2mid : EnvStateAgree Ω_mid e₁' e₂' :=
                ⟨h2.1, h2.2.1, fun s t ht => h2.2.2 s t (by
                  rcases tebSymHole_write?_hasTypedSym hw ht with h0 | hv
                  · exact .inl h0
                  · exact .inr (.inr hv))⟩
              refine ITreeRel.bind (hxf_congr e₁' e₂' h2mid) fun e₁'' e₂'' h3 => ?_
              exact ITreeRel.pure ⟨Ω_fin, SymPost.get_withNormal_normal _ _, h3⟩
  | SetDiscriminant dest vid =>
    dsimp only [dagPrep_checkStraightStep?] at hs
    cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω dest with
    | none => rw [hp] at hs; cases hs
    | some p =>
      rcases p with ⟨sp, Ω₁⟩; rw [hp] at hs; dsimp only at hs
      obtain ⟨hbnd', hs⟩ := dp_ite_none_some hs
      have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
      cases hres : resolvePlace? Ω₁ sp 16 with
      | none => rw [hres] at hs; cases hs
      | some h_dest =>
        rw [hres] at hs; dsimp only at hs
        obtain ⟨hal, hs⟩ := dp_ite_none_some hs
        have hal' : noAliasedBoxDerefPtr Ω₁ sp = true ∧ h_dest.insideLoanShr = false := by
          cases h1 : noAliasedBoxDerefPtr Ω₁ sp <;> cases h2 : h_dest.insideLoanShr <;> simp_all
        cases hread : h_dest.read? Ω₁ with
        | none => rw [hread] at hs; cases hs
        | some v_old =>
          cases hty : placeSymTy? krate ctx.aliasFuel dest with
          | none => rw [hread, hty] at hs; cases hs
          | some tyD =>
            cases tyD with
            | adt tid rs ts cs trs =>
              rw [hread, hty] at hs; dsimp only at hs
              obtain ⟨hcond, hs⟩ := dp_ite_none_some hs
              have hcond' : v_old.hasNoLoansOrBorrows = true ∧ opaqueAdts.contains tid = false := by
                cases h1 : v_old.hasNoLoansOrBorrows <;> cases h2 : opaqueAdts.contains tid <;> simp_all
              cases htd : (krate.typeDecls[tid]?).join with
              | none => rw [htd] at hs; cases hs
              | some td =>
                rw [htd] at hs; dsimp only at hs
                cases hkind : td.kind with
                | Enum variants =>
                  rw [hkind] at hs; dsimp only at hs
                  cases hvd : variants[vid]? with
                  | none => rw [hvd] at hs; cases hs
                  | some vd =>
                    rw [hvd] at hs; dsimp only at hs
                    obtain ⟨hfl, hw⟩ := dp_ite_some hs
                    obtain ⟨it_pl, hex_pl, _, _⟩ := extractPlaceExprITree?_sound ctx hsglob hp
                    simp only [extractStraightStepITree?, hex_pl, hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                      hres, hal'.1, hal'.2, Bool.or_self, hread, hty, hcond'.1, hcond'.2, htd, hkind, hvd, hfl,
                      hw, hmono, hex_rel, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hex
                    rcases hex with ⟨_, rfl⟩
                    refine ITreeRel.bind (extractPlaceExprITree?_congr ctx (fun _ _ => False) hex_pl hagree.to_P)
                      fun e₁ e₂ h1 => ?_
                    have h1mid : EnvStateAgree Ω_mid e₁ e₂ :=
                      ⟨h1.1, h1.2.1, fun s t ht => h1.2.2 s t (by
                        rcases tebSymHole_write?_hasTypedSym hw ht with h0 | hvar
                        · exact .inl h0
                        · simp [tebValHasTypedSym] at hvar)⟩
                    refine ITreeRel.bind (hxf_congr e₁ e₂ h1mid) fun e₁' e₂' h2 => ?_
                    exact ITreeRel.pure ⟨Ω_fin, SymPost.get_withNormal_normal _ _, h2⟩
                | _ => rw [hkind] at hs; cases hs
            | _ => rw [hread, hty] at hs; cases hs
  | StorageLive loc =>
    dsimp only [dagPrep_checkStraightStep?] at hs
    by_cases hgt : loc > argCount
    · simp only [hgt, ↓reduceIte] at hs
      cases hl : Ω.getLocal? loc with
      | none => rw [hl] at hs; cases hs
      | some sl =>
        cases sl with
        | dead ty =>
          rw [hl] at hs; simp only [Option.some.injEq] at hs; subst hs
          simp only [extractStraightStepITree?, hgt, ↓reduceIte, hl, hex_rel, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨_, rfl⟩
          have hagree0 : EnvStateAgree (Ω.storageLive loc ty) env₁ env₂ :=
            hagree.mono (fun s t ht => tebStateHasTypedSym_storageLive ht)
          refine ITreeRel.bind (hxf_congr env₁ env₂ hagree0) fun e₁ e₂ h1 => ?_
          exact ITreeRel.pure ⟨Ω_fin, SymPost.get_withNormal_normal _ _, h1⟩
        | live v =>
          cases v with
          | bot ty =>
            rw [hl] at hs; simp only [Option.some.injEq] at hs; subst hs
            simp only [extractStraightStepITree?, hgt, ↓reduceIte, hl, hex_rel, Option.map_some,
              Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨_, rfl⟩
            have hagree0 : EnvStateAgree (Ω.storageLive loc ty) env₁ env₂ :=
              hagree.mono (fun s t ht => tebStateHasTypedSym_storageLive ht)
            refine ITreeRel.bind (hxf_congr env₁ env₂ hagree0) fun e₁ e₂ h1 => ?_
            exact ITreeRel.pure ⟨Ω_fin, SymPost.get_withNormal_normal _ _, h1⟩
          | _ => rw [hl] at hs; cases hs
    · simp only [hgt, ↓reduceIte] at hs
      cases hl : Ω.getLocal? loc with
      | none => rw [hl] at hs; cases hs
      | some sl =>
        cases sl with
        | dead _ => rw [hl] at hs; cases hs
        | live v =>
          rw [hl] at hs; simp only [Option.some.injEq] at hs; subst hs
          simp only [extractStraightStepITree?, hgt, ↓reduceIte, hl, hex_rel, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨_, rfl⟩
          exact tebWrapPostWeaken_normal_congr ctx hxf_congr
            (ITreeRel.pure ⟨Ω, SymPost.get_withNormal_normal _ _, hagree⟩)
  | StorageDead loc =>
    dsimp only [dagPrep_checkStraightStep?] at hs
    by_cases hgt : loc > argCount
    · simp only [hgt, ↓reduceIte] at hs
      obtain ⟨hbox', hs⟩ := dp_ite_none_some hs
      have hbox : noAliasedBoxDerefPtr Ω (.ofLocal loc) = true := by
        cases hb : noAliasedBoxDerefPtr Ω (.ofLocal loc) <;> simp_all
      cases hty : Ω.localSymTy? loc with
      | none => rw [hty] at hs; cases hs
      | some ty =>
        rw [hty] at hs
        simp only [extractStraightStepITree?, hgt, ↓reduceIte, hbox, Bool.not_true, Bool.false_eq_true,
          hty, hs, hmono, hex_rel, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨_, rfl⟩
        have hagree0 : EnvStateAgree Ω_mid env₁ env₂ :=
          hagree.mono (fun s t ht => tebStateHasTypedSym_storageDead hs ht)
        refine ITreeRel.bind (hxf_congr env₁ env₂ hagree0) fun e₁ e₂ h1 => ?_
        exact ITreeRel.pure ⟨Ω_fin, SymPost.get_withNormal_normal _ _, h1⟩
    · simp only [hgt, ↓reduceIte, Option.some.injEq] at hs; subst hs
      simp only [extractStraightStepITree?, hgt, ↓reduceIte, hex_rel, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨_, rfl⟩
      exact tebWrapPostWeaken_normal_congr ctx hxf_congr
        (ITreeRel.pure ⟨Ω, SymPost.get_withNormal_normal _ _, hagree⟩)
  | PlaceMention pl =>
    dsimp only [dagPrep_checkStraightStep?] at hs
    cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω pl with
    | none => rw [hp] at hs; cases hs
    | some p =>
      rcases p with ⟨sp, Ω₁⟩; rw [hp] at hs; dsimp only at hs
      obtain ⟨hbnd, hs⟩ := dp_ite_some hs; simp only [Option.some.injEq] at hs; subst hs
      obtain ⟨it_pl, hex_pl, _, _⟩ := extractPlaceExprITree?_sound ctx hsglob hp
      dsimp only [extractStraightStepITree?] at hex; rw [hex_pl] at hex
      simp only [hbnd, hmono, Bool.and_self, ↓reduceIte, hex_rel, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨_, rfl⟩
      refine tebWrapPostWeaken_normal_congr ctx hxf_congr ?_
      refine ITreeRel.bind (extractPlaceExprITree?_congr ctx (fun _ _ => False) hex_pl hagree.to_P)
        fun e₁ e₂ h1 => ?_
      exact ITreeRel.pure ⟨Ω₁, SymPost.get_withNormal_normal _ _, h1.to_agree⟩
  | Drop pl fnPtr kind uw =>
    dsimp only [dagPrep_checkStraightStep?] at hs
    cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω pl with
    | none => rw [hp] at hs; cases hs
    | some p =>
      rcases p with ⟨sp, Ω₁⟩; rw [hp] at hs; dsimp only at hs
      obtain ⟨hbnd', hs⟩ := dp_ite_none_some hs
      have hbnd : dagPrep_checkPlaceBounds Ω₁ sp = true := by cases hb : dagPrep_checkPlaceBounds Ω₁ sp <;> simp_all
      cases hres : resolvePlace? Ω₁ sp 16 with
      | none => rw [hres] at hs; cases hs
      | some h_pl =>
        rw [hres] at hs; dsimp only at hs
        obtain ⟨hbox', hs⟩ := dp_ite_none_some hs
        have hbox : noAliasedBoxDerefPtr Ω₁ sp = true := by cases hb : noAliasedBoxDerefPtr Ω₁ sp <;> simp_all
        obtain ⟨it_pl, hex_pl, _, _⟩ := extractPlaceExprITree?_sound ctx hsglob hp
        cases hread : h_pl.read? Ω₁ with
        | none => cases kind <;> rw [hread] at hs <;> cases hs
        | some v =>
          have doActive : ∀ hcond_inner :
              (if h_pl.insideLoanShr then none
               else match placeSymTy? krate ctx.aliasFuel pl with
               | some ty =>
                 if v.hasNoLoansOrBorrows && !v.isBot &&
                    (spec.isNoopDrop fnPtr ty || (v.srHasNoBot && valMatchesErasedTy krate opaqueAdts v ty)) &&
                    dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty then
                   h_pl.write? Ω₁ (.bot ty)
                 else none
               | none => none) = some Ω_mid,
              (match placeSymTy? krate ctx.aliasFuel pl with
               | some ty =>
                 if v.hasNoLoansOrBorrows && !v.isBot &&
                    (spec.isNoopDrop fnPtr ty || (v.srHasNoBot && valMatchesErasedTy krate opaqueAdts v ty)) &&
                    dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty then
                   match h_pl.write? Ω₁ (.bot ty) with
                   | none => none
                   | some Ω_mid' =>
                     if tebStaticLoansMonoB Ω Ω_mid' then
                       (extractStateRelTraceITree? krate opaqueAdts ctx Ω_mid' postRel).map fun (Ω_fin', xf_rel') =>
                         let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v ty
                         (Ω_fin', fun env => do
                           let env₁ ← it_pl env
                           if dropOracle.isNoopDrop fnPtr ty then do
                             let env₂ ← xf_rel' env₁
                             pure (SymExitVal.normal env₂)
                           else
                             match valOf env₁ with
                             | none => Aeneas.ITree.ub "missing sym drop val"
                             | some a => do
                               dropOracle.dropItree fnPtr ty a
                               let env₂ ← xf_rel' env₁
                               pure (SymExitVal.normal env₂))
                     else none
                 else none
               | none => none) = some (Ω_fin, it) →
              ITreeRel (SymExitValRel (post₀.withNormal Ω_fin)) (it env₁) (it env₂) := by
            intro ha hExA
            obtain ⟨hns, ha⟩ := dp_ite_none_some ha
            cases hty : placeSymTy? krate ctx.aliasFuel pl with
            | none => rw [hty] at ha; cases ha
            | some ty =>
              rw [hty] at ha; dsimp only at ha
              obtain ⟨hcond, hw⟩ := dp_ite_some ha
              simp only [hty, hcond, ↓reduceIte, hw, hmono, hex_rel, Option.map_some,
                Option.some.injEq, Prod.mk.injEq] at hExA
              rcases hExA with ⟨_, rfl⟩
              refine ITreeRel.bind (extractPlaceExprITree?_congr ctx (fun _ _ => False) hex_pl hagree.to_P)
                fun e₁ e₂ h1 => ?_
              have h1ag := h1.to_agree
              have h1mid : EnvStateAgree Ω_mid e₁ e₂ :=
                h1ag.mono (fun s t ht => by
                  rcases tebSymHole_write?_hasTypedSym hw ht with h0 | hbot
                  · exact h0
                  · simp [tebValHasTypedSym] at hbot)
              by_cases hnd : dropOracle.isNoopDrop fnPtr ty = true
              · simp only [hnd, ↓reduceIte]
                refine ITreeRel.bind (hxf_congr e₁ e₂ h1mid) fun e₁' e₂' h2 => ?_
                exact ITreeRel.pure ⟨Ω_fin, SymPost.get_withNormal_normal _ _, h2⟩
              · have hndF : dropOracle.isNoopDrop fnPtr ty = false := Bool.eq_false_iff.mpr hnd
                simp only [hndF, Bool.false_eq_true, ↓reduceIte]
                have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω₁ h1ag.2.2 32 v ty
                  (fun s t ht => h1ag.2.2 s t (tebSymHole_read?_hasTypedSym hread ht))
                rw [hev]
                cases evalSymValFn? krate opaqueAdts ctx Ω₁ e₂.vals 32 v ty with
                | none => exact ITreeRel.ub _ _
                | some a =>
                  refine ITreeRel.bind (ITreeRel.refl_eq _) fun _ _ hu => ?_
                  refine ITreeRel.bind (hxf_congr e₁ e₂ h1mid) fun e₁' e₂' h2 => ?_
                  exact ITreeRel.pure ⟨Ω_fin, SymPost.get_withNormal_normal _ _, h2⟩
          cases kind with
          | Precise =>
            rw [hread] at hs
            have hns : h_pl.insideLoanShr = false := by dsimp only at hs; split at hs <;> simp_all
            dsimp only [extractStraightStepITree?] at hex
            rw [hex_pl] at hex
            simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hbox, hread, hns] at hex
            exact doActive hs hex
          | Conditional =>
            by_cases hbot : v.isBot = true
            · cases v <;> try (simp [SymVal.isBot] at hbot; done)
              rw [hread] at hs; simp only [Option.some.injEq] at hs; subst hs
              dsimp only [extractStraightStepITree?] at hex
              rw [hex_pl] at hex
              simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hbox, hread,
                hmono, hex_rel, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨_, rfl⟩
              refine tebWrapPostWeaken_normal_congr ctx hxf_congr ?_
              refine ITreeRel.bind (extractPlaceExprITree?_congr ctx (fun _ _ => False) hex_pl hagree.to_P)
                fun e₁ e₂ h1 => ?_
              exact ITreeRel.pure ⟨Ω₁, SymPost.get_withNormal_normal _ _, h1.to_agree⟩
            · have hbotF : v.isBot = false := Bool.eq_false_iff.mpr hbot
              have hs' : (if h_pl.insideLoanShr = true then none
                  else match placeSymTy? krate ctx.aliasFuel pl with
                  | some ty =>
                    if (v.hasNoLoansOrBorrows && !v.isBot &&
                        (spec.isNoopDrop fnPtr ty || v.srHasNoBot && valMatchesErasedTy krate opaqueAdts v ty) &&
                        dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty) = true then
                      h_pl.write? Ω₁ (.bot ty)
                    else none
                  | none => none) = some Ω_mid := by
                rw [hread] at hs; cases v <;> simp [SymVal.isBot] at hbotF <;> exact hs
              have hns : h_pl.insideLoanShr = false := by split at hs' <;> simp_all
              dsimp only [extractStraightStepITree?] at hex
              rw [hex_pl] at hex
              simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hres, hbox, hread] at hex
              have hexA : (if h_pl.insideLoanShr = true then none
                  else match placeSymTy? krate ctx.aliasFuel pl with
                  | some ty =>
                    if (v.hasNoLoansOrBorrows && !v.isBot &&
                        (spec.isNoopDrop fnPtr ty || v.srHasNoBot && valMatchesErasedTy krate opaqueAdts v ty) &&
                        dagPrep_canEvalFn krate opaqueAdts Ω₁ ctx.aliasFuel 32 v ty) = true then
                      match h_pl.write? Ω₁ (.bot ty) with
                      | none => none
                      | some Ω_mid' =>
                        if tebStaticLoansMonoB Ω Ω_mid' = true then
                          (extractStateRelTraceITree? krate opaqueAdts ctx Ω_mid' postRel).map fun (Ω_fin', xf_rel') =>
                            let valOf := fun env : SymExecEnv ctx => evalSymValFn? krate opaqueAdts ctx Ω₁ env.vals 32 v ty
                            (Ω_fin', fun env => do
                              let env₁ ← it_pl env
                              if dropOracle.isNoopDrop fnPtr ty then do
                                let env₂ ← xf_rel' env₁
                                pure (SymExitVal.normal env₂)
                              else
                                match valOf env₁ with
                                | none => Aeneas.ITree.ub "missing sym drop val"
                                | some a => do
                                  dropOracle.dropItree fnPtr ty a
                                  let env₂ ← xf_rel' env₁
                                  pure (SymExitVal.normal env₂))
                        else none
                    else none
                  | none => none) = some (Ω_fin, it) := by
                cases v <;> simp [SymVal.isBot] at hbotF <;> exact hex
              simp only [hns, Bool.false_eq_true, ↓reduceIte] at hexA
              exact doActive hs' hexA
  | Assert data uw =>
    dsimp only [dagPrep_checkStraightStep?] at hs
    cases ho : dagPrep_evalOperand? krate opaqueAdts ctx.aliasFuel Ω data.cond with
    | none => rw [ho] at hs; cases hs
    | some p =>
      rcases p with ⟨vc, τc, Ω₁⟩; cases τc with
      | scalar sc =>
        cases sc with
        | Bool =>
          simp only [ho, Option.some.injEq] at hs; subst hs
          obtain ⟨it_c, hex_c, _, _⟩ := extractOperandITree?_sound ctx hsglob ho
          dsimp only [extractStraightStepITree?] at hex; rw [hex_c] at hex
          simp only [hmono, ↓reduceIte, hex_rel, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨_, rfl⟩
          refine tebWrapPostWeaken_normal_congr ctx hxf_congr ?_
          refine ITreeRel.bind (extractOperandITree?_congr ctx (fun _ _ => False) hex_c hagree.to_P)
            fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
          subst ha; dsimp only
          split
          · exact ITreeRel.pure ⟨Ω₁, SymPost.get_withNormal_normal _ _,
              ⟨h1.1, h1.2.1, fun s t ht => h1.2.2 s t (.inl ht)⟩⟩
          · split
            · exact ITreeRel.ub _ _
            · exact ITreeRel.panic _
        | _ => rw [ho] at hs; cases hs
      | _ => rw [ho] at hs; cases hs
  | Call c dest uw =>
    dsimp only [dagPrep_checkStraightStep?] at hs
    cases hsig : spec.callSig? c.func with
    | none => rw [hsig] at hs; cases hs
    | some info =>
      rw [hsig] at hs; dsimp only at hs
      have hcallEq := hcall c.func
      rw [hsig, Option.map_eq_some_iff] at hcallEq
      rcases hcallEq with ⟨entry, hentry, hinfo⟩
      cases hp : dagPrep_evalPlaceExpr? krate opaqueAdts ctx.aliasFuel Ω dest with
      | none => rw [hp] at hs; cases hs
      | some p =>
        rcases p with ⟨sp_dest, Ω_destPre⟩; rw [hp] at hs; dsimp only at hs
        obtain ⟨_, hs⟩ := dp_ite_none_some hs
        have hbnd : dagPrep_checkPlaceBounds Ω_destPre sp_dest = true := by
          cases hb : dagPrep_checkPlaceBounds Ω_destPre sp_dest <;> simp_all
        cases hresPre : resolvePlace? Ω_destPre sp_dest 16 with
        | none => rw [hresPre] at hs; cases hs
        | some h_destPre =>
          rw [hresPre] at hs; dsimp only at hs
          obtain ⟨hal, hs⟩ := dp_ite_none_some hs
          have hal' : noAliasedBoxDerefPtr Ω_destPre sp_dest = true ∧ h_destPre.insideLoanShr = false := by
            cases h1 : noAliasedBoxDerefPtr Ω_destPre sp_dest <;> cases h2 : h_destPre.insideLoanShr <;> simp_all
          cases hread : h_destPre.read? Ω_destPre with
          | none => rw [hread] at hs; cases hs
          | some v_old =>
            cases hty : placeSymTy? krate ctx.aliasFuel dest with
            | none => rw [hread, hty] at hs; cases hs
            | some τ_dest =>
              rw [hread, hty] at hs; dsimp only at hs
              obtain ⟨hc, hs⟩ := dp_ite_some hs; simp only [Bool.and_eq_true] at hc
              cases hdeinit : h_destPre.write? Ω_destPre (.bot τ_dest) with
              | none => rw [hdeinit] at hs; cases hs
              | some Ω_preArgs =>
                rw [hdeinit] at hs; dsimp only at hs
                cases hargs : dagPrep_evalOperands? krate opaqueAdts ctx.aliasFuel Ω_preArgs c.args info.sig.inputs with
                | none => rw [hargs] at hs; cases hs
                | some q =>
                  rcases q with ⟨argVals, Ω_args⟩; rw [hargs] at hs; dsimp only at hs
                  cases hcs : dagPrep_checkCallSite? krate opaqueAdts fd Ω_args info argVals with
                  | none => rw [hcs] at hs; cases hs
                  | some r =>
                    rcases r with ⟨v_ret, Ω_mid'⟩; rw [hcs] at hs; dsimp only at hs
                    cases hresPost : resolvePlace? Ω_mid' sp_dest 16 with
                    | none => rw [hresPost] at hs; cases hs
                    | some h_destPost =>
                      rw [hresPost] at hs; dsimp only at hs
                      obtain ⟨hnsPost', hw⟩ := dp_ite_none_some hs
                      have hnsPost : h_destPost.insideLoanShr = false := by
                        cases hns : h_destPost.insideLoanShr <;> simp_all
                      obtain ⟨it_dest, hex_dest, hm1, _⟩ := extractPlaceExprITree?_sound ctx hsglob hp
                      have hargs' : dagPrep_evalOperands? krate opaqueAdts ctx.aliasFuel Ω_preArgs c.args entry.inputTys =
                          some (argVals, Ω_args) := by rw [← entry.hsigIn, hinfo]; exact hargs
                      obtain ⟨it_args, hex_args, _, _⟩ := extractOperandsITree?_sound ctx c.args entry.inputTys Ω_preArgs Ω_args argVals
                        (StaticGlobalSig.empty_valid ctx Ω_preArgs) hargs'
                      have hcs' : dagPrep_checkCallSite? krate opaqueAdts fd Ω_args entry.info argVals = some (v_ret, Ω_mid') := by
                        rw [hinfo]; exact hcs
                      obtain ⟨mainPairs, pipePairs, A_in, P_in, A_out, P_out, hex_cs, _, _⟩ :=
                        extractCallSiteMatch?_sound hcs'
                      have htyEq : entry.outputTy.eqUpToRegions τ_dest = true := by
                        rw [← entry.hsigOut, hinfo]; exact hc.2
                      dsimp only [extractStraightStepITree?] at hex
                      rw [hentry] at hex; dsimp only at hex
                      rw [hex_dest] at hex; dsimp only at hex
                      simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hresPre, hal'.1, hal'.2,
                        Bool.or_self, hread, hty, hc.1, htyEq, Bool.and_self, hdeinit, hex_args, hex_cs,
                        hresPost, hnsPost, hw, hmono, hex_rel, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hex
                      rcases hex with ⟨_, rfl⟩
                      obtain ⟨⟨S_ret, st', hpo⟩, huniq, hmid⟩ := tebExtractCallSiteMatch?_props hex_cs
                      refine ITreeRel.bind (extractPlaceExprITree?_congr ctx (fun _ _ => False) hex_dest hagree.to_P)
                        fun e₀₁ e₀₂ h0 => ?_
                      have h0pre : EnvStateAgree Ω_preArgs e₀₁ e₀₂ :=
                        h0.to_agree.mono (fun s t ht => by
                          rcases tebSymHole_write?_hasTypedSym hdeinit ht with ha | hbot
                          · exact ha
                          · simp [tebValHasTypedSym] at hbot)
                      refine ITreeRel.bind (extractOperandsITree?_congr ctx c.args entry.inputTys Ω_preArgs Ω_args
                          argVals (fun _ _ => False) hex_args h0pre.to_P)
                        fun ⟨e₁₁, argTup₁⟩ ⟨e₁₂, argTup₂⟩ ⟨h1, hargEq⟩ => ?_
                      subst hargEq
                      refine ITreeRel.bind (ITreeRel.refl_eq _) fun cr₁ cr₂ hcr => ?_
                      subst hcr
                      have h1ag : EnvStateAgree Ω_args e₁₁ e₁₂ :=
                        ⟨h1.1, h1.2.1, fun s t ht => h1.2.2 s t (.inl ht)⟩
                      have heqCall : ∀ (a_ret : ctx.carrier entry.outputTy),
                          EnvStateAgree Ω_mid
                            (e₁₁.withVals (bindProjOutput ctx mainPairs A_out entry.outputTy v_ret a_ret))
                            (e₁₂.withVals (bindProjOutput ctx mainPairs A_out entry.outputTy v_ret a_ret)) := fun a_ret => by
                        have hbp := tebBindProjOutput_congr ctx mainPairs A_out huniq (sizeOf entry.info.sig.output)
                          (fun s t => tebStateHasTypedSym Ω_args s t = true) e₁₁.vals e₁₂.vals
                          entry.info.sig.output { nextSym := Ω_args.freshSym, nextLoan := Ω_args.freshLoan } st'
                          v_ret A_out P_out S_ret (cast (congrArg ctx.carrier entry.hsigOut.symm) a_ret)
                          (Nat.le_refl _) (hinfo ▸ hcallOutNoPat c dest uw info rfl hsig) h1ag.2.2 hpo (fun _ _ hm => hm)
                        have hcastBind : ∀ (τ₁ τ₂ : SymTy) (he : τ₁ = τ₂) (a : ctx.carrier τ₂) Γ,
                            bindProjOutput ctx mainPairs A_out τ₁ v_ret (cast (congrArg ctx.carrier he.symm) a) Γ =
                              bindProjOutput ctx mainPairs A_out τ₂ v_ret a Γ := fun _ _ he a Γ => by subst he; rfl
                        have hbp' : EnvValsAgreePred (fun s t => tebStateHasTypedSym Ω_args s t = true ∨
                              tebValHasTypedSym s t v_ret = true ∨
                              ∃ ρ e, e ∈ A_out ρ ∧ tebEntryHasTypedSym s t e = true)
                            (bindProjOutput ctx mainPairs A_out entry.outputTy v_ret a_ret e₁₁.vals)
                            (bindProjOutput ctx mainPairs A_out entry.outputTy v_ret a_ret e₁₂.vals) := by
                          simpa only [hcastBind entry.info.sig.output entry.outputTy entry.hsigOut] using hbp
                        refine ⟨h1ag.1, h1ag.2.1, fun s t ht => hbp' s t ?_⟩
                        rcases tebSymHole_write?_hasTypedSym hw ht with hmid_st | hv_ret
                        · rcases hmid s t hmid_st with hargs_st | hA_st
                          · exact .inl hargs_st
                          · exact .inr (.inr hA_st)
                        · exact .inr (.inl hv_ret)
                      have hcallEnv : EnvStateAgree Ω_mid
                          (if hmut : entry.info.sig.hasNonStaticMutSignature then
                            let resPair : ctx.carrier entry.outputTy ×
                                BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts entry.info ctx.adtMap :=
                              cast (by simp [CallSpecResult, hmut]) cr₁
                            let env₁' := e₁₁.withVals
                              (bindProjOutput ctx mainPairs A_out entry.outputTy v_ret resPair.1)
                            registerCallBacks ctx entry.info mainPairs pipePairs A_in P_in A_out P_out resPair.2 env₁'
                              (some argVals) (some v_ret)
                          else
                            let a_ret : ctx.carrier entry.outputTy := cast (by simp [CallSpecResult, hmut]) cr₁
                            e₁₁.withVals (bindProjOutput ctx mainPairs A_out entry.outputTy v_ret a_ret))
                          (if hmut : entry.info.sig.hasNonStaticMutSignature then
                            let resPair : ctx.carrier entry.outputTy ×
                                BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts entry.info ctx.adtMap :=
                              cast (by simp [CallSpecResult, hmut]) cr₁
                            let env₁' := e₁₂.withVals
                              (bindProjOutput ctx mainPairs A_out entry.outputTy v_ret resPair.1)
                            registerCallBacks ctx entry.info mainPairs pipePairs A_in P_in A_out P_out resPair.2 env₁'
                              (some argVals) (some v_ret)
                          else
                            let a_ret : ctx.carrier entry.outputTy := cast (by simp [CallSpecResult, hmut]) cr₁
                            e₁₂.withVals (bindProjOutput ctx mainPairs A_out entry.outputTy v_ret a_ret)) := by
                        by_cases hmut : entry.info.sig.hasNonStaticMutSignature
                        · simp only [hmut, ↓reduceDIte]
                          let resPair := (cast (by simp [CallSpecResult, hmut]) cr₁ :
                            ctx.carrier entry.outputTy ×
                              BackClosureTuple Eff krate fd ctx.tyCarriers ctx.constVals ctx.dicts entry.info ctx.adtMap)
                          have hbase := heqCall resPair.1
                          have hreg := tebRegisterCallBacks_slots_backs ctx entry.info mainPairs pipePairs
                            A_in P_in A_out P_out (some argVals) (some v_ret) entry.info.outlivesDagOrder resPair.2
                            hbase.1 hbase.2.1
                          refine ⟨hreg.1, hreg.2.1, ?_⟩
                          dsimp only [registerCallBacks]
                          rw [hreg.2.2.1, hreg.2.2.2]; exact hbase.2.2
                        · simp only [hmut]
                          exact heqCall _
                      refine ITreeRel.bind (hxf_congr _ _ hcallEnv) fun e₂₁ e₂₂ h2 => ?_
                      exact ITreeRel.pure ⟨Ω_fin, SymPost.get_withNormal_normal _ _, h2⟩
  | Nop =>
    simp only [dagPrep_checkStraightStep?, Option.some.injEq] at hs; subst hs
    simp only [extractStraightStepITree?, hex_rel, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hex
    rcases hex with ⟨_, rfl⟩
    exact tebWrapPostWeaken_normal_congr ctx hxf_congr
      (ITreeRel.pure ⟨Ω, SymPost.get_withNormal_normal _ _, hagree⟩)
  | Return | Break _ | Continue _ | Panic _ _ | UnwindTerminate _ | UnwindResume
  | UndefinedBehavior | Unsupported _ | Switch _ _ | Loop _ =>
    simp [dagPrep_checkStraightStep?] at hs

theorem extractShallowBoxDropITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω₃ : SymState} {tmpPl bPl destPl : MiniRust.LLBC.Place} {c : Call}
    {it_b it_tmp it_dest : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hex : extractShallowBoxDropITree? krate opaqueAdts ctx Ω tmpPl bPl destPl c = some (Ω₃, it_b, it_tmp, it_dest))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂) :
    ITreeRel (EnvStateAgree Ω₃)
      (do let env' ← it_b env₁; let env'' ← it_tmp env'; it_dest env'')
      (do let env' ← it_b env₂; let env'' ← it_tmp env'; it_dest env'') := by
  dsimp only [extractShallowBoxDropITree?] at hex
  have hsd : isShallowBoxDropCall krate c.func = true := by
    cases hb : isShallowBoxDropCall krate c.func
    · simp [hb] at hex
    · rfl
  simp only [hsd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
  cases hc : c.args with
  | nil => rw [hc] at hex; cases hex
  | cons a₀ as' =>
    cases a₀ with
    | Const _ | Copy _ => rw [hc] at hex; cases hex
    | Move tmpPl' =>
      cases as' with
      | cons _ _ => rw [hc] at hex; cases hex
      | nil =>
        rw [hc] at hex; dsimp only at hex
        split at hex <;> try contradiction
        cases hb : extractPlaceExprITree? krate opaqueAdts ctx Ω bPl with
        | none => rw [hb] at hex; cases hex
        | some pb =>
          rcases pb with ⟨sp_b, Ω_b, it_b'⟩; rw [hb] at hex; dsimp only at hex
          split at hex <;> try contradiction
          cases hrb : resolvePlace? Ω_b sp_b 16 with
          | none => rw [hrb] at hex; cases hex
          | some h_b =>
            rw [hrb] at hex; dsimp only at hex
            split at hex <;> try contradiction
            cases htyb : placeSymTy? krate ctx.aliasFuel bPl with
            | none => rw [htyb] at hex; cases hex
            | some tyb =>
              cases tyb with
              | box innerTy =>
                cases hrdb : h_b.read? Ω_b with
                | none => rw [htyb, hrdb] at hex; cases hex
                | some vb =>
                  cases vb with
                  | box vbi =>
                    cases vbi with
                    | bot innerTy' =>
                      rw [htyb, hrdb] at hex; dsimp only at hex
                      split at hex <;> try contradiction
                      cases htmp : extractPlaceExprITree? krate opaqueAdts ctx Ω_b tmpPl with
                      | none => rw [htmp] at hex; cases hex
                      | some ptmp =>
                        rcases ptmp with ⟨⟨r_tmp, proj_tmp⟩, Ω_tmp, it_tmp'⟩
                        cases r_tmp with
                        | global _ => rw [htmp] at hex; cases hex
                        | loc tmpLoc =>
                          cases proj_tmp with
                          | cons _ _ => rw [htmp] at hex; cases hex
                          | nil =>
                            rw [htmp] at hex; dsimp only at hex
                            split at hex <;> try contradiction
                            cases hrtmp : resolvePlace? Ω_tmp (.ofLocal tmpLoc) 16 with
                            | none => rw [hrtmp] at hex; cases hex
                            | some h_tmp =>
                              rw [hrtmp] at hex; dsimp only at hex
                              split at hex <;> try contradiction
                              cases htyt : placeSymTy? krate ctx.aliasFuel tmpPl with
                              | none => rw [htyt] at hex; cases hex
                              | some tyt =>
                                cases tyt with
                                | ref _ inner_t rk_t =>
                                  cases inner_t with
                                  | box _ =>
                                    cases rk_t with
                                    | Shared => rw [htyt] at hex; cases hex
                                    | Mut =>
                                      cases hrdt : h_tmp.read? Ω_tmp with
                                      | none => rw [htyt, hrdt] at hex; cases hex
                                      | some v_tmp_old =>
                                        rw [htyt, hrdt] at hex; dsimp only at hex
                                        split at hex <;> try contradiction
                                        cases hw1 : h_b.write? Ω_tmp (.bot (.box innerTy)) with
                                        | none => rw [hw1] at hex; cases hex
                                        | some Ω₁ =>
                                          rw [hw1] at hex; dsimp only at hex
                                          cases hw2 : h_tmp.write? Ω₁ (.bot (.ref .erased (.box innerTy) .Mut)) with
                                          | none => rw [hw2] at hex; cases hex
                                          | some Ω₂ =>
                                            rw [hw2] at hex; dsimp only at hex
                                            cases hd : extractPlaceExprITree? krate opaqueAdts ctx Ω₂ destPl with
                                            | none => rw [hd] at hex; cases hex
                                            | some pd =>
                                              rcases pd with ⟨sp_dest, Ω_destPre, it_dest'⟩; rw [hd] at hex; dsimp only at hex
                                              split at hex <;> try contradiction
                                              cases hrd : resolvePlace? Ω_destPre sp_dest 16 with
                                              | none => rw [hrd] at hex; cases hex
                                              | some h_dest =>
                                                rw [hrd] at hex; dsimp only at hex
                                                split at hex <;> try contradiction
                                                cases htyd : placeSymTy? krate ctx.aliasFuel destPl with
                                                | none => rw [htyd] at hex; cases hex
                                                | some tyd =>
                                                  cases tyd with
                                                  | tuple ts_u =>
                                                    cases ts_u with
                                                    | cons _ _ => rw [htyd] at hex; cases hex
                                                    | nil =>
                                                      cases hrdd : h_dest.read? Ω_destPre with
                                                      | none => rw [htyd, hrdd] at hex; cases hex
                                                      | some v_dest_old =>
                                                        rw [htyd, hrdd] at hex; dsimp only at hex
                                                        split at hex <;> try contradiction
                                                        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
                                                        rcases hex with ⟨Ωw, hw3, rfl, rfl, rfl, rfl⟩
                                                        refine ITreeRel.bind (extractPlaceExprITree?_congr ctx (fun _ _ => False) hb hagree.to_P)
                                                          fun e₁ e₂ h1 => ?_
                                                        refine ITreeRel.bind (extractPlaceExprITree?_congr ctx (fun _ _ => False) htmp h1.to_agree.to_P)
                                                          fun e₁' e₂' h2 => ?_
                                                        have h2_1 : EnvStateAgree Ω₁ e₁' e₂' := h2.to_agree.mono fun s t ht => by
                                                          rcases tebSymHole_write?_hasTypedSym hw1 ht with h0 | hbot
                                                          · exact h0
                                                          · simp [tebValHasTypedSym] at hbot
                                                        have h2_2 : EnvStateAgree Ω₂ e₁' e₂' := h2_1.mono fun s t ht => by
                                                          rcases tebSymHole_write?_hasTypedSym hw2 ht with h0 | hbot
                                                          · exact h0
                                                          · simp [tebValHasTypedSym] at hbot
                                                        exact ITreeRel.mono (fun e₁'' e₂'' h3 =>
                                                          h3.to_agree.mono fun s t ht => by
                                                            rcases tebSymHole_write?_hasTypedSym hw3 ht with h0 | htup
                                                            · exact h0
                                                            · simp [tebValHasTypedSym] at htup)
                                                          (extractPlaceExprITree?_congr ctx (fun _ _ => False) hd h2_2.to_P)
                                                  | _ => rw [htyd] at hex; cases hex
                                  | _ => rw [htyt] at hex; cases hex
                                | _ => rw [htyt] at hex; cases hex
                    | _ => rw [htyb, hrdb] at hex; cases hex
                  | _ => rw [htyb, hrdb] at hex; cases hex
              | _ => rw [htyb] at hex; cases hex

end CallAndDropCongruence

/-! ## Section 2: Compatibility Checkers (`CompatCheckers`) -/

section CompatCheckers

/-- Decidable check witnessing `hdisj` for `buildSymValEnvFromVal_eq_of_eval` in `drop_glue`. -/
def tebStateStaticDisjLoanShrB (Ω : SymState) : Bool :=
  Ω.staticLoans.toList.all fun (ℓ, _) =>
    match findLoanShr? Ω ℓ with
    | some t => !t.isHoleTarget
    | none => true

theorem tebStateStaticDisjLoanShrB_sound {Ω : SymState}
    (h : tebStateStaticDisjLoanShrB Ω = true) :
    ∀ ℓ t, findLoanShr? Ω ℓ = some t → t.isHoleTarget = true → Ω.getStaticLoan? ℓ = none := by
  intro ℓ t hf ht
  cases hs : Ω.getStaticLoan? ℓ with
  | none => rfl
  | some ty =>
    exfalso
    have hm := (Ω.getStaticLoan?_eq_some_iff_mem_toList ℓ ty).mp hs
    have h1 := List.all_eq_true.mp h (ℓ, ty) hm
    simp only [hf, ht, Bool.not_true] at h1
    cases h1

/-- Collect all `(σ, τ)` typed-symbol pairs occurring in a `SymVal`. -/
def tebValTypedSyms : SymVal → List (SymId × SymTy)
  | .sym σ τ | .symB σ τ => [(σ, τ)]
  | .box inner | .borrowMut _ inner | .loanShr _ inner => tebValTypedSyms inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.flatMap fun ⟨f, hf⟩ =>
      have := list_mem_sizeOf_lt hf
      tebValTypedSyms f
  | _ => []
termination_by v => sizeOf v

/-- Collect all `(σ, τ)` typed-symbol pairs occurring in an `AbsProjEntry`. -/
def tebEntryTypedSyms : AbsProjEntry → List (SymId × SymTy)
  | .loanShr _ snap | .borrowMut _ snap => tebValTypedSyms snap
  | .projLoans σ τ _ => [(σ, τ)]
  | _ => []

/-- Collect all `(σ, τ)` typed-symbol pairs occurring anywhere in `Ω`. -/
def tebStateTypedSyms (Ω : SymState) : List (SymId × SymTy) :=
  (Ω.locals.toList.flatMap fun (_, sl) => match sl with | .live v => tebValTypedSyms v | .dead _ => []) ++
  (Ω.anons.toList.flatMap fun (_, v) => tebValTypedSyms v) ++
  (Ω.abs.flatMap fun A => A.entries.flatMap tebEntryTypedSyms)

/-- Decidable check ensuring every typed symbol of `Ω` is reachable at `fuel = 1` in `v_init`. -/
def tebStateTypedSymsIn (Ω : SymState) (v_init : SymVal) : Bool :=
  (tebStateTypedSyms Ω).all fun p => ReachableTypedSym Ω p.1 p.2 1 v_init

private theorem tebValTypedSyms_complete {σ : SymId} {τ : SymTy} :
    ∀ (v : SymVal), tebValHasTypedSym σ τ v = true → (σ, τ) ∈ tebValTypedSyms v
  | .sym σ' τ', h | .symB σ' τ', h => by
    simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at h
    rw [tebValTypedSyms.eq_def]; simp [h.1, h.2]
  | .box inner, h | .borrowMut _ inner, h | .loanShr _ inner, h => by
    have ih := tebValTypedSyms_complete inner (by simpa [tebValHasTypedSym] using h)
    rw [tebValTypedSyms.eq_def]; exact ih
  | .tuple fs, h | .variant _ _ _ fs, h | .array _ fs, h | .slice _ fs, h => by
    rw [tebValHasTypedSym] at h
    simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    obtain ⟨f, hf, hfv⟩ := h
    have hflt := list_mem_sizeOf_lt hf
    have ih := tebValTypedSyms_complete f hfv
    rw [tebValTypedSyms.eq_def]; dsimp only
    exact List.mem_flatMap.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, ih⟩
  | .bool _, h | .int _ _, h | .char _, h | .fnDef _, h | .boxDerefPtr _ _, h
  | .borrowShr _ _, h | .borrowRes _ _, h | .borrowFake _, h | .loanMut _ _, h
  | .ignored _, h | .bot _, h => by simp [tebValHasTypedSym] at h
termination_by v => sizeOf v
decreasing_by
  all_goals (simp_wf; try omega)

private theorem tebEntryTypedSyms_complete {σ : SymId} {τ : SymTy} {e : AbsProjEntry}
    (h : tebEntryHasTypedSym σ τ e = true) : (σ, τ) ∈ tebEntryTypedSyms e := by
  cases e with
  | loanShr _ snap | borrowMut _ snap =>
    exact tebValTypedSyms_complete snap h
  | projLoans σ' τ' _ =>
    simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at h
    simp [tebEntryTypedSyms, h.1, h.2]
  | loanMut _ _ | borrowShr _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp [tebEntryHasTypedSym] at h

theorem tebStateTypedSymsIn_sound {Ω : SymState} {v_init : SymVal} {σ : SymId} {τ : SymTy}
    (hin : tebStateTypedSymsIn Ω v_init = true) (h : tebStateHasTypedSym Ω σ τ = true) :
    ReachableTypedSym Ω σ τ 1 v_init = true := by
  apply List.all_eq_true.mp hin (σ, τ)
  simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at h
  simp only [tebStateTypedSyms, List.mem_append, List.mem_flatMap]
  rcases h with (⟨⟨x, sl⟩, hm, hsl⟩ | ⟨⟨u, v⟩, hm, hv⟩) | ⟨A, hA, e, he, hte⟩
  · refine .inl (.inl ⟨(x, sl), hm, ?_⟩)
    cases sl with
    | dead _ => cases hsl
    | live v => exact tebValTypedSyms_complete v hsl
  · exact .inl (.inr ⟨(u, v), hm, tebValTypedSyms_complete v hv⟩)
  · exact .inr ⟨A, hA, e, he, tebEntryTypedSyms_complete hte⟩

def tebCheckPreRelAgree? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (preReorg : List ReorgStep) (preRel : List StateRelStep) : Option SymState :=
  match checkReorgTraceWithEnv? krate opaqueAdts aliasFuel Ω preReorg with
  | none => none
  | some Ω₁ =>
    if tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω₁ preRel then
      checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel Ω₁ preRel
    else none

def tebCheckArmCompat? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω_in : SymState) (joinState? armEnd? : Option SymState) (joinRel : List StateRelStep)
    (post : SymPost) (compatArm : SymPost → Bool) : Bool :=
  match joinState?, armEnd? with
  | some Ω_join, some Ω_e =>
    Ω_e.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω_in Ω_e &&
    compatArm (post.withNormal Ω_e) &&
    tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω_e joinRel &&
    match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel Ω_e joinRel with
    | some Ω_end => Ω_end.beq Ω_join
    | none => false
  | _, _ => compatArm { post with normal? := none }

mutual
  def tebCheckSymStmtsCompat? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
      (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
      (Ω : SymState) (ss : List Statement) (cs : List SymStmtCert) (post : SymPost) : Bool :=
    match ss, cs with
    | [], [] =>
      match post.normal? with
      | some Ω_tgt => Ω.beq Ω_tgt
      | none => false
    | s :: ss', c :: cs' =>
      match tebCheckPreRelAgree? krate opaqueAdts aliasFuel Ω (tebPreReorgOf c) (tebPreRelOf c) with
      | none => false
      | some Ω₀ =>
        match s with
        | .Assign tmpPl rv =>
          match c with
          | .shallowBoxDrop _ _ =>
            match rv, ss' with
            | .Ref bPl .Mut, .Call cCall destPl _ :: rest =>
              match tebCheckShallowBoxDrop? krate opaqueAdts aliasFuel Ω₀ tmpPl bPl destPl cCall with
              | some Ω₃ =>
                tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₃ rest cs' post
              | none => false
            | _, _ => false
          | .plain _ _ postRel =>
            match dagPrep_checkStraightStep? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s with
            | some Ω_mid =>
              tebStaticLoansMonoB Ω₀ Ω_mid &&
              tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω_mid postRel &&
              match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel Ω_mid postRel with
              | some Ω_fin =>
                tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_fin ss' cs' post
              | none => false
            | none => false
          | _ => false
        | .SetDiscriminant _ _ | .StorageLive _ | .StorageDead _
        | .PlaceMention _ | .Drop _ _ _ _ | .Assert _ _ | .Call _ _ _ | .Nop =>
          (match s with
           | .Call cCall _ _ =>
             match spec.callSig? cCall.func with
             | some info => tebSymTyHasNoPattern info.sig.output
             | none => false
           | _ => true) &&
          match c with
          | .plain _ _ postRel =>
            match dagPrep_checkStraightStep? krate opaqueAdts aliasFuel fd spec argCount Ω₀ s with
            | some Ω_mid =>
              tebStaticLoansMonoB Ω₀ Ω_mid &&
              tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω_mid postRel &&
              match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel Ω_mid postRel with
              | some Ω_fin =>
                tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_fin ss' cs' post
              | none => false
            | none => false
          | _ => false
        | .Return =>
          if !cs'.isEmpty then false
          else match c with
          | .plain _ _ postRel =>
            tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω₀ postRel &&
            checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω [s] [c] post
          | .retPrep _ _ prepFuel =>
            match initRes?, post.ret? with
            | some initRes, some Ω_end =>
              match prepFinalSymDag? krate opaqueAdts initRes Ω₀ prepFuel with
              | some prepRes =>
                prepRes.endState.beq Ω_end &&
                tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel prepRes.midState prepRes.stateRelTrace &&
                checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω [s] [c] post
              | none => false
            | _, _ => false
          | _ => false
        | .Break _ | .Continue _ | .Panic _ _ | .UnwindTerminate _ | .UnwindResume
        | .UndefinedBehavior | .Unsupported _ =>
          checkSymStmts? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω (s :: ss') (c :: cs') post
        | .Switch data branches =>
          let checkCont (joinState? : Option SymState) : Bool :=
            match joinState? with
            | some Ω_j =>
              Ω_j.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_j &&
              tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_j ss' cs' post
            | none => cs'.isEmpty
          match c with
          | .switchConcrete _ _ armCerts armEnd? joinState? joinRel =>
            let tryBool : Option Bool :=
              match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
              | some (.bool b, .scalar .Bool, Ω₁) =>
                let idx := switchTargetIdx data.branches data.fallback fun ce =>
                  match constExprMatchInt? ce with | some n => (n != 0) == b | none => false
                match hblk : branches[idx]? with
                | some blk =>
                  have : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hblk
                  some (checkCont joinState? &&
                    tebCheckArmCompat? krate opaqueAdts aliasFuel Ω₁ joinState? armEnd? joinRel post
                      (tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts))
                | none => none
              | _ => none
            let tryEnum : Bool :=
              match data.scrutinee with
              | .Copy pl =>
                match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω₀ pl with
                | some (sp, Ω₁) =>
                  if !dagPrep_checkPlaceBounds Ω₁ sp then false
                  else match resolvePlaceRead? Ω₁ sp 16 with
                  | some t =>
                    if !t.isHoleTarget then false
                    else match t.read? Ω₁, placeSymTy? krate aliasFuel pl with
                    | some v_raw, some adtTy =>
                      match v_raw.stripLoans with
                      | .variant tyId vid disc fs =>
                        if !valMatchesErasedTy krate opaqueAdts (.variant tyId vid disc fs) adtTy then false
                        else
                          let idx := switchTargetIdx data.branches data.fallback fun ce =>
                            match constExprMatchInt? ce with | some n => n == disc | none => false
                          match hblk : branches[idx]? with
                          | some blk =>
                            have : sizeOf blk.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hblk
                            checkCont joinState? &&
                            tebCheckArmCompat? krate opaqueAdts aliasFuel Ω₁ joinState? armEnd? joinRel post
                              (tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁ blk.statements armCerts)
                          | none => false
                      | _ => false
                    | _, _ => false
                  | none => false
                | none => false
              | _ => false
            match tryBool with
            | some b => b
            | none => tryEnum
          | .switchSym _ _ tCerts fCerts tEnd? fEnd? joinState? tRel fRel =>
            match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
            | some (.sym _ (.scalar .Bool), .scalar .Bool, Ω₁) =>
              let idxT := switchTargetIdx data.branches data.fallback fun ce =>
                match constExprMatchInt? ce with | some n => n != 0 | none => false
              let idxF := switchTargetIdx data.branches data.fallback fun ce =>
                match constExprMatchInt? ce with | some n => n == 0 | none => false
              match hT : branches[idxT]?, hF : branches[idxF]? with
              | some blkT, some blkF =>
                have : sizeOf blkT.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hT
                have : sizeOf blkF.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hF
                checkCont joinState? &&
                tebCheckArmCompat? krate opaqueAdts aliasFuel Ω₁ joinState? tEnd? tRel post
                  (tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁ blkT.statements tCerts) &&
                tebCheckArmCompat? krate opaqueAdts aliasFuel Ω₁ joinState? fEnd? fRel post
                  (tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁ blkF.statements fCerts)
              | _, _ => false
            | _ => false
          | .switchInt _ _ armCerts defCerts armEnds? defEnd? joinState? armRels defRel =>
            match dagPrep_evalOperand? krate opaqueAdts aliasFuel Ω₀ data.scrutinee with
            | some (_, .scalar (.Integer _), Ω₁) =>
              match hD : branches[data.fallback]? with
              | some blkD =>
                have : sizeOf blkD.statements < 1 + sizeOf data + sizeOf branches := teb_sizeOf_blk_lt_stmt hD
                have : sizeOf branches < 1 + sizeOf data + sizeOf branches := by omega
                checkCont joinState? &&
                tebCheckSymIntArmsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes?
                  Ω₁ data.branches branches armCerts armEnds? joinState? armRels post &&
                tebCheckArmCompat? krate opaqueAdts aliasFuel Ω₁ joinState? defEnd? defRel post
                  (tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁ blkD.statements defCerts)
              | none => false
            | _ => false
          | .switchEnumSym _ _ armCerts armEnds? joinState? armRels =>
            match data.scrutinee with
            | .Copy pl =>
              match dagPrep_evalPlaceExpr? krate opaqueAdts aliasFuel Ω₀ pl with
              | some (sp, Ω₁) =>
                if !dagPrep_checkPlaceBounds Ω₁ sp then false
                else match resolvePlace? Ω₁ sp 16 with
                | some h_scrut =>
                  match h_scrut.read? Ω₁ with
                  | some (.sym _ (.adt tyId _ _ _ _)) | some (.symB _ (.adt tyId _ _ _ _)) =>
                    match expandSymEnum? krate opaqueAdts Ω₁ (.symHole h_scrut) tyId with
                    | some enumBranches =>
                      have : sizeOf branches < 1 + sizeOf data + sizeOf branches := by omega
                      checkCont joinState? &&
                      tebCheckSymEnumArmsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes?
                        Ω₁ enumBranches data.branches data.fallback branches armCerts armEnds? joinState? armRels post
                    | none => false
                  | _ => false
                | none => false
              | none => false
            | _ => false
          | _ => false
        | .Loop body =>
          have h1 := teb_sizeOf_loop_lt_stmt body
          match c with
          | .loop _ _ invState initRel bodyCerts brk0Join? =>
            tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω₀ initRel &&
            match checkStateRelTraceWithEnv? krate opaqueAdts aliasFuel Ω₀ initRel with
            | some Ω_i =>
              Ω_i.beq invState &&
              (match brk0Join? with
               | some Ω_a =>
                 Ω_a.checkBoxDerefPtrsAlive 16 && tebStaticLoansMonoB Ω₀ Ω_a &&
                 tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω_a ss' cs' post
               | none => cs'.isEmpty) &&
              (let postLoop := match brk0Join? with | some Ω_a => post.withNormal Ω_a | none => { post with normal? := none }
               tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes?
                 invState body.statements bodyCerts (postLoop.enterLoop invState))
            | none => false
          | _ => false
    | _, _ => false
  termination_by (sizeOf ss, 0)
  decreasing_by
    all_goals (simp_wf; try simp +arith at *; exact Prod.Lex.left _ _ (by omega))

  def tebCheckSymIntArmsCompat? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
      (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
      (Ω₁ : SymState) (rem : List (ConstExpr × Nat)) (allBranches : List Block)
      (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost) : Bool :=
    match rem, armCerts, armEnds?, armRels with
    | [], [], [], [] => true
    | (c, brIdx) :: rest, ac :: acs, ae :: aes, ar :: ars =>
      match constExprMatchInt? c, hblk : allBranches[brIdx]? with
      | some _, some blk =>
        have : sizeOf blk.statements < sizeOf allBranches := by
          have := teb_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
        tebCheckArmCompat? krate opaqueAdts aliasFuel Ω₁ joinState? ae ar post
          (tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? Ω₁ blk.statements ac) &&
        tebCheckSymIntArmsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes?
          Ω₁ rest allBranches acs aes joinState? ars post
      | _, _ => false
    | _, _, _, _ => false
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))

  def tebCheckSymEnumArmsCompat? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
      (fd : FunDecl) (spec : SymOracleSpec) (argCount : Nat) (initRes? : Option InitSymResult)
      (Ω₁ : SymState) (rem : List ExpandEnumBranch) (dataBranches : List (ConstExpr × Nat)) (fallback : Nat)
      (allBranches : List Block) (armCerts : List (List SymStmtCert)) (armEnds? : List (Option SymState))
      (joinState? : Option SymState) (armRels : List (List StateRelStep)) (post : SymPost) : Bool :=
    match rem, armCerts, armEnds?, armRels with
    | [], [], [], [] => true
    | br :: rest, ac :: acs, ae :: aes, ar :: ars =>
      let idx := switchTargetIdx dataBranches fallback fun c =>
        match constExprMatchInt? c with | some n => n == br.disc | none => false
      match hblk : allBranches[idx]? with
      | some blk =>
        have : sizeOf blk.statements < sizeOf allBranches := by
          have := teb_sizeOf_getElem?_lt hblk; cases blk; simp +arith at *; omega
        tebStaticLoansMonoB Ω₁ br.state &&
        tebCheckArmCompat? krate opaqueAdts aliasFuel br.state joinState? ae ar post
          (tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes? br.state blk.statements ac) &&
        tebCheckSymEnumArmsCompat? krate opaqueAdts aliasFuel fd spec argCount initRes?
          Ω₁ rest dataBranches fallback allBranches acs aes joinState? ars post
      | none => false
    | _, _, _, _ => false
  termination_by (sizeOf allBranches, sizeOf rem + 1)
  decreasing_by
    all_goals (simp_wf; first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega))
end

/-- Top-level compatibility check for `mkCanonicalBorrowChecksCharonGen`. -/
def tebCheckCharonExtractCompat? (krate : Crate) (fd : FunDecl)
    (opaqueAdts : List TypeDeclId := []) (aliasFuel : Nat := 64)
    (spec : SymOracleSpec := {}) (cert : SymBodyCert) : Bool :=
  match fd.body with
  | none => false
  | some sb =>
    match mkInitSymResult? krate fd aliasFuel with
    | none => false
    | some initRes =>
      match prepFinalSymDag? krate opaqueAdts initRes cert.preRetState cert.prepFuel with
      | none => false
      | some prepRes =>
        tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec sb.argCount (some initRes)
          initRes.state sb.body.statements cert.stmts (SymPost.ofRet prepRes.endState)

/-- Top-level compatibility check for `mkCanonicalBorrowChecksDropGlue`. -/
def tebCheckDropGlueExtractCompat? (krate : Crate) (fd : FunDecl)
    (v_init : SymVal) (Ω₀ : SymState) (opaqueAdts : List TypeDeclId := [])
    (aliasFuel : Nat := 64) (spec : SymOracleSpec := {}) (cert : SymDropGlueCert) : Bool :=
  match fd.body with
  | none => false
  | some sb =>
    tebNoLoanShr v_init &&
    tebStateStaticDisjLoanShrB Ω₀ &&
    tebStateTypedSymsIn Ω₀ v_init &&
    tebCheckSymStmtsCompat? krate opaqueAdts aliasFuel fd spec sb.argCount none
      Ω₀ sb.body.statements cert.stmts (SymPost.ofRet cert.endState)

end CompatCheckers

end Aeneas.Elab
