import Proofs.Aeneas.Elab.TranslateCongruence

/-!
# StateRel, Place, Operand, & Rvalue `ITreeRel` Congruence (`Aeneas.Elab.TranslateStepCongruence`)

Splits the middle congruence layer (`2C.3`–`2C.5`) out of `TranslateExprAndBody.lean` /
`TranslateCongruence.lean` into a fast companion module (`≤ 2,600` LoC):

1. **Section 1 (`StateRelCongruence`)**:
   - `extractToAbsBackSyncAux?_congr`, `extractStateRelStepITree?_congr`,
     `extractStateRelTraceITree?_congr`, and `extractPreITree?_congr`.
2. **Section 2 (`PlaceOperandRvalCongruence`)**:
   - `tebApplyCopyUpd_congr`, `extractPlaceExprAtITree?_congr`, `extractOperandAtITree?_congr`,
     `extractPlaceExprITree?_congr`, `extractOperandITree?_congr`, `extractOperandsITree?_congr`,
     and `extractRval*ITree?_congr`.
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

/-! ## Section 1: `ToAbsBackSync`, `StateRelStep`, & `StateRel` Congruence -/

section StateRelCongruence

private theorem tebBoolIte_some_eq {b : Bool} {α : Type _} {x y : α}
    (h : (if b = true then some x else none) = some y) : x = y := by
  by_cases hb : b = true <;> simp_all

private theorem tebSplitProjEntriesForTys_true_hasTypedSym {σ : SymId} {rs : List RegionVar}
    {tys : List SymTy} {e' : AbsProjEntry}
    (h : e' ∈ splitProjEntriesForTys true σ rs tys) {s : SymId} {t : SymTy}
    (ht : tebEntryHasTypedSym s t e' = true) :
    ∃ regions, e' = .projLoans s t regions := by
  rw [splitProjEntriesForTys, List.mem_filterMap] at h
  rcases h with ⟨w, _, hw⟩
  by_cases hc : (w.hasBorrows && !(rs.filter (fun r => w.containsRegion r)).isEmpty) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hw; subst hw
    simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at ht
    exact ⟨_, by rw [ht.1, ht.2]⟩
  · simp [hc] at hw

private theorem tebSplitProjEntriesForTys_false_noTypedSym {σ : SymId} {rs : List RegionVar}
    {tys : List SymTy} {e' : AbsProjEntry}
    (h : e' ∈ splitProjEntriesForTys false σ rs tys) (s : SymId) (t : SymTy) :
    tebEntryHasTypedSym s t e' = false := by
  rw [splitProjEntriesForTys, List.mem_filterMap] at h
  rcases h with ⟨w, _, hw⟩
  by_cases hc : (w.hasBorrows && !(rs.filter (fun r => w.containsRegion r)).isEmpty) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq] at hw; subst hw; rfl
  · simp [hc] at hw

private theorem tebFoldl_insertBack_vals_slots_backs {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {α : Type _} (xs : List α)
    (step : SymExecEnv ctx → α → SymExecEnv ctx)
    (hstep : ∀ (a₁ a₂ : SymExecEnv ctx) (x : α),
      a₁.slots = a₂.slots → a₁.backs = a₂.backs →
      (step a₁ x).slots = (step a₂ x).slots ∧
      (step a₁ x).backs = (step a₂ x).backs ∧
      (step a₁ x).vals = a₁.vals ∧
      (step a₂ x).vals = a₂.vals)
    {e₁ e₂ : SymExecEnv ctx} (hs : e₁.slots = e₂.slots) (hb : e₁.backs = e₂.backs) :
    (xs.foldl step e₁).slots = (xs.foldl step e₂).slots ∧
    (xs.foldl step e₁).backs = (xs.foldl step e₂).backs ∧
    (xs.foldl step e₁).vals = e₁.vals ∧
    (xs.foldl step e₂).vals = e₂.vals := by
  induction xs generalizing e₁ e₂ with
  | nil => exact ⟨hs, hb, rfl, rfl⟩
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4⟩ := hstep e₁ e₂ x hs hb
    have ih' := ih h1 h2
    exact ⟨ih'.1, ih'.2.1, ih'.2.2.1.trans h3, ih'.2.2.2.trans h4⟩

private theorem tebFoldl_composeAbsBacks_eq {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (As : List RegionAbs)
    {b₁ b₂ : AbsId → SlotValMap ctx → ITree (termE ⊕ₑ Eff) (SlotValMap ctx)}
    (hb : b₁ = b₂) :
    (As.foldl (fun acc A_i => fun m => do let m₁ ← acc m; b₁ A_i.id m₁) (fun m => pure m)) =
      (As.foldl (fun acc A_i => fun m => do let m₁ ← acc m; b₂ A_i.id m₁) (fun m => pure m)) := by
  subst hb; rfl

theorem extractToAbsBackSyncAux?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {Ω : SymState} :
    ∀ (fuel : Nat) (v : SymVal) (As rest : List RegionAbs)
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {env₁ env₂ : SymExecEnv ctx},
      extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v As = some (rest, xf) →
      env₁.slots = env₂.slots → env₁.backs = env₂.backs →
      EnvValsAgreePred (fun σ τ => tebStateHasTypedSym Ω σ τ = true) env₁.vals env₂.vals →
      (∀ σ τ, tebValHasTypedSym σ τ v = true → tebStateHasTypedSym Ω σ τ = true) →
      ITreeRel (fun e₁ e₂ => e₁.slots = e₂.slots ∧ e₁.backs = e₂.backs ∧
        e₁.vals = env₁.vals ∧ e₂.vals = env₂.vals) (xf env₁) (xf env₂)
  | 0, _, _, _, _, _, _, hex, _, _, _, _ => by simp [extractToAbsBackSyncAux?] at hex
  | fuel' + 1, v, As, rest, xf, env₁, env₂, hex, hs, hb, hv, htv => by
    have hpure : ITreeRel (E := termE ⊕ₑ Eff) (fun e₁ e₂ => e₁.slots = e₂.slots ∧ e₁.backs = e₂.backs ∧
        e₁.vals = env₁.vals ∧ e₂.vals = env₂.vals) (_root_.Pure.pure env₁) (_root_.Pure.pure env₂) :=
      ITreeRel.pure ⟨hs, hb, rfl, rfl⟩
    cases v with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
    | bot _ | sym _ _ | ignored _ | borrowFake _ =>
      simp only [extractToAbsBackSyncAux?, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl⟩; exact hpure
    | borrowRes _ _ => simp [extractToAbsBackSyncAux?] at hex
    | borrowShr _ _ | loanShr _ _ | loanMut _ _ =>
      cases As with
      | nil => simp [extractToAbsBackSyncAux?] at hex
      | cons _ _ =>
        simp only [extractToAbsBackSyncAux?, Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, rfl⟩; exact hpure
    | symB σ ty =>
      cases As with
      | nil => simp [extractToAbsBackSyncAux?] at hex
      | cons A _ =>
        simp only [extractToAbsBackSyncAux?, Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, rfl⟩
        have hst : tebStateHasTypedSym Ω σ ty = true := htv σ ty (by simp [tebValHasTypedSym])
        dsimp only; rw [hv σ ty hst]
        cases env₂.vals σ ty with
        | none => exact ITreeRel.ub _ _
        | some a =>
          exact ITreeRel.pure ⟨hs, by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hb], rfl, rfl⟩
    | box inner =>
      exact extractToAbsBackSyncAux?_congr ctx fuel' inner As rest hex hs hb hv
        (fun σ τ ht => htv σ τ (by simpa [tebValHasTypedSym] using ht))
    | borrowMut ℓ inner =>
      cases As with
      | nil => simp [extractToAbsBackSyncAux?] at hex
      | cons A _ =>
        cases hes : A.entries with
        | nil => simp [extractToAbsBackSyncAux?, hes] at hex
        | cons e₀ subEntries =>
          cases e₀ with
          | borrowMut ℓ₀ v₀ =>
            cases v₀ with
            | ignored ty =>
              rw [extractToAbsBackSyncAux?.eq_def, ← Nat.succ_eq_add_one] at hex
              dsimp only at hex; rw [hes] at hex; dsimp only at hex
              by_cases hnl : inner.hasNoLoansOrBorrows = true
              · simp only [hnl, ↓reduceIte] at hex
                split at hex <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
                have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω hv 32 inner ty
                  (fun σ τ ht => hv σ τ (htv σ τ (by simpa [tebValHasTypedSym] using ht)))
                dsimp only; rw [hev]
                cases evalSymValFn? krate opaqueAdts ctx Ω env₂.vals 32 inner ty with
                | none => exact ITreeRel.ub _ _
                | some a =>
                  exact ITreeRel.pure ⟨hs, by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hb], rfl, rfl⟩
              · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hex
                cases inner with
                | loanMut ℓ_in ty' =>
                  dsimp only at hex; split at hex <;> try contradiction
                  simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
                  exact ITreeRel.pure ⟨hs, by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hb], rfl, rfl⟩
                | borrowMut ℓ_in inner' =>
                  dsimp only at hex
                  cases hsub : extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' (.borrowMut ℓ_in inner')
                      [{ id := A.id + 1, regions := A.regions, entries := subEntries }] <;>
                    rw [hsub] at hex <;> try contradiction
                  rename_i p; rcases p with ⟨rem, xf_in⟩
                  cases rem with
                  | cons _ _ => cases hex
                  | nil =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
                    refine ITreeRel.bind (extractToAbsBackSyncAux?_congr ctx fuel' (.borrowMut ℓ_in inner')
                        [{ id := A.id + 1, regions := A.regions, entries := subEntries }] []
                        hsub hs hb hv (fun σ τ ht => htv σ τ (by simpa [tebValHasTypedSym] using ht)))
                      fun e₁ e₂ ⟨hs₁, hb₁, hv₁, hv₂⟩ => ?_
                    have hrm := tebFoldl_insertBack_vals_slots_backs
                      ([{ id := A.id + 1, regions := A.regions, entries := subEntries }] : List RegionAbs)
                      (fun (e : SymExecEnv ctx) (A_i : RegionAbs) => e.removeBack A_i.id)
                      (fun a₁ a₂ A_i hs' hb' =>
                        ⟨hs', by funext k; dsimp only [SymExecEnv.removeBack]; split <;> simp [hb'], rfl, rfl⟩)
                      hs₁ hb₁
                    have hfb := tebFoldl_composeAbsBacks_eq
                      ([{ id := A.id + 1, regions := A.regions, entries := subEntries }] : List RegionAbs) hb₁
                    refine ITreeRel.pure ⟨hrm.1, ?_, hrm.2.2.1.trans hv₁, hrm.2.2.2.trans hv₂⟩
                    · funext k; dsimp only [SymExecEnv.insertBack]
                      split
                      · rw [hfb]
                      · exact congrFun hrm.2.1 k
                | _ => simp at hex
            | _ => simp [extractToAbsBackSyncAux?, hes] at hex
          | _ => simp [extractToAbsBackSyncAux?, hes] at hex
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      have htv' : ∀ f ∈ fs, ∀ σ τ, tebValHasTypedSym σ τ f = true → tebStateHasTypedSym Ω σ τ = true := by
        intro f hf σ τ hft
        exact htv σ τ (by
          simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨f, hf, hft⟩)
      dsimp only [extractToAbsBackSyncAux?] at hex
      clear htv
      suffices hlist : ∀ (xs : List SymVal) (As₀ rest₀ : List RegionAbs)
          (xf₀ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
          (e₁ e₂ : SymExecEnv ctx),
          extractToAbsBackSyncAux?.extractToAbsBackSyncListAux? krate opaqueAdts ctx Ω fuel' xs As₀ = some (rest₀, xf₀) →
          e₁.slots = e₂.slots → e₁.backs = e₂.backs →
          EnvValsAgreePred (fun σ τ => tebStateHasTypedSym Ω σ τ = true) e₁.vals e₂.vals →
          (∀ f ∈ xs, ∀ σ τ, tebValHasTypedSym σ τ f = true → tebStateHasTypedSym Ω σ τ = true) →
          ITreeRel (fun a₁ a₂ => a₁.slots = a₂.slots ∧ a₁.backs = a₂.backs ∧
            a₁.vals = e₁.vals ∧ a₂.vals = e₂.vals) (xf₀ e₁) (xf₀ e₂) from
        hlist fs As rest xf env₁ env₂ hex hs hb hv htv'
      intro xs; induction xs with
      | nil =>
        intro As₀ rest₀ xf₀ e₁ e₂ h₁ hs₀ hb₀ _ _
        simp only [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?, Option.some.injEq, Prod.mk.injEq] at h₁
        rcases h₁ with ⟨rfl, rfl⟩; exact ITreeRel.pure ⟨hs₀, hb₀, rfl, rfl⟩
      | cons x xs' ihL =>
        intro As₀ rest₀ xf₀ e₁ e₂ h₁ hs₀ hb₀ hv₀ hxvs
        dsimp only [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?] at h₁
        cases hx : extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' x As₀ with
        | none => rw [hx] at h₁; cases h₁
        | some p₁ =>
          rcases p₁ with ⟨As₁, xf₁⟩
          rw [hx, Option.map_eq_some_iff] at h₁
          rcases h₁ with ⟨⟨As₂, xf₂⟩, htl, hEq⟩
          injection hEq with hr₁ hr₂; subst hr₁; subst hr₂
          refine ITreeRel.bind (extractToAbsBackSyncAux?_congr ctx fuel' x As₀ As₁ hx hs₀ hb₀ hv₀ (hxvs x (.head _)))
            fun m₁ m₂ ⟨hsm, hbm, hvm1, hvm2⟩ => ?_
          have hvm : EnvValsAgreePred (fun σ τ => tebStateHasTypedSym Ω σ τ = true) m₁.vals m₂.vals := by
            rw [hvm1, hvm2]; exact hv₀
          refine ITreeRel.mono (fun a₁ a₂ ⟨hsf, hbf, hvf1, hvf2⟩ =>
              ⟨hsf, hbf, hvf1.trans hvm1, hvf2.trans hvm2⟩)
            (ihL As₁ As₂ xf₂ m₁ m₂ htl hsm hbm hvm (fun g hg => hxvs g (.tail _ hg)))

private theorem tebEraseAllAnons_mem {xs : List (LLBC.Unnamed × SymVal)}
    {m : Std.ExtTreeMap LLBC.Unnamed SymVal compare} {u : LLBC.Unnamed} {v : SymVal}
    (h : (xs.foldl (fun acc (p : LLBC.Unnamed × SymVal) =>
      if p.2.hasNoLoansOrBorrows then acc.erase p.1 else acc) m)[u]? = some v) :
    m[u]? = some v := by
  induction xs generalizing m with
  | nil => exact h
  | cons p xs' ih =>
    dsimp only [List.foldl_cons] at h
    have hm := ih h
    split at hm
    · by_cases hu : u = p.1
      · subst hu; simp at hm
      · have hne : p.1 ≠ u := fun hc => hu hc.symm
        simpa [Std.ExtTreeMap.getElem?_erase, hne] using hm
    · exact hm

private theorem tebSplitProjRegionsEntry?_hasTypedSym {R₁ R₂ : List RegionVar}
    {e : AbsProjEntry} {repl : List AbsProjEntry} {s : SymId} {t : SymTy}
    (hsp : splitProjRegionsEntry? R₁ R₂ e = some repl)
    {e' : AbsProjEntry} (he' : e' ∈ repl) (ht : tebEntryHasTypedSym s t e' = true) :
    tebEntryHasTypedSym s t e = true := by
  cases e <;> simp only [splitProjRegionsEntry?] at hsp <;> try cases hsp
  · split at hsp <;> cases hsp
    rcases List.mem_cons.mp he' with rfl | htl
    · exact ht
    · simp only [List.mem_singleton] at htl; subst htl; exact ht
  · split at hsp <;> cases hsp
    rcases List.mem_cons.mp he' with rfl | htl <;> (try simp only [List.mem_singleton] at htl; try subst htl) <;>
      exact absurd ht (by simp [tebEntryHasTypedSym])

theorem extractStateRelStepITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {step : StateRelStep}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hagreeOk : tebStateRelStepAgreeOk krate opaqueAdts Ω step = true)
    (hex : extractStateRelStepITree? krate opaqueAdts ctx Ω step = some (Ω', xf))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂) :
    ITreeRel (EnvStateAgree Ω') (xf env₁) (xf env₂) := by
  rcases hagree with ⟨hs, hb, hv⟩
  dsimp only [extractStateRelStepITree?] at hex
  split at hex <;> try contradiction
  cases happ : applyStateRelStep? krate opaqueAdts Ω step with
  | none => rw [happ] at hex; cases hex
  | some Ω_app =>
    rw [happ] at hex; dsimp only at hex
    have hrel := applyStateRelStep?_sound happ
    cases step with
    | valToSym h_hole σ ty =>
      cases hrel with | valToSym hread _ _ _ _ _ hwrite =>
      dsimp only at hex; rw [hread] at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω hv 32 _ ty
        (fun s t ht => hv s t (tebSymHole_read?_hasTypedSym hread (by simpa [tebValHasTypedSym] using ht)))
      dsimp only; rw [hev]
      cases evalSymValFn? krate opaqueAdts ctx Ω env₂.vals 32 _ ty with
      | none => exact ITreeRel.ub _ _
      | some a =>
        refine ITreeRel.pure ⟨hs, hb, ?_⟩
        apply (hv.insert σ ty a).mono
        intro s t ht
        rcases tebSymHole_write?_hasTypedSym hwrite ht with h0 | hnew
        · exact .inl h0
        · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
          exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
    | valToSymB h_hole σ ty aid regions =>
      cases hrel with | valToSymB hread _ _ _ _ _ _ _ _ _ _ _ _ _ htoAbs hwrite =>
      dsimp only at hex; rw [hread] at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω hv 32 _ ty
        (fun s t ht => hv s t (tebSymHole_read?_hasTypedSym hread (by simpa [tebValHasTypedSym] using ht)))
      dsimp only; rw [hev]
      cases evalSymValFn? krate opaqueAdts ctx Ω env₂.vals 32 _ ty with
      | none => exact ITreeRel.ub _ _
      | some a =>
        refine ITreeRel.pure ⟨hs, by funext k; dsimp only [SymExecEnv.insertBack, SymExecEnv.insertVal]; split <;> simp [hb], ?_⟩
        apply (hv.insert σ ty a).mono
        intro s t ht
        rcases tebStateHasTypedSym_pushAbs ht with hmid | ⟨e, he, het⟩
        · rcases tebSymHole_write?_hasTypedSym hwrite hmid with h0 | hnew
          · exact .inl h0
          · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
            exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
        · rcases List.mem_append.mp he with hA | hP
          · rw [List.mem_flatMap] at hA; rcases hA with ⟨A, hAm, heA⟩
            exact .inl (tebSymHole_read?_hasTypedSym hread
              (by simpa [tebValHasTypedSym] using tebToAbs_hasTypedSym htoAbs ⟨A, hAm, e, heA, het⟩))
          · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hP
            simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at het
            exact .inr ⟨het.1.symm, het.2.symm⟩
    | weakenToBot h_hole ty =>
      cases hrel with | weakenToBot hread _ _ _ _ hwrite =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t ?_⟩
      rcases tebSymHole_write?_hasTypedSym hwrite ht with h0 | hbot
      · exact h0
      · simp [tebValHasTypedSym] at hbot
    | substSymB σ_new σ_old =>
      cases hrel with | substSymB _ _ _ =>
      dsimp only at hex
      dsimp only [tebStateRelStepAgreeOk] at hagreeOk
      cases hf : dagPrep_findSymBTy? Ω σ_old with
      | none => rw [hf] at hex; cases hex
      | some ty =>
        rw [hf] at hex hagreeOk
        simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
        have hst := tebFindSymBTy?_hasTypedSym hf
        dsimp only; rw [hv σ_old ty hst]
        cases env₂.vals σ_old ty with
        | none => exact ITreeRel.ub _ _
        | some a =>
          refine ITreeRel.pure ⟨by simp [SymExecEnv.renameSymBKey, SymExecEnv.insertVal, hs],
            by funext id m; dsimp only [SymExecEnv.renameSymBKey, SymExecEnv.insertVal]; rw [hb], ?_⟩
          apply (hv.insert σ_new ty a).mono
          intro s t ht
          rcases tebStateHasTypedSym_substSymB ht with h0 | ⟨rfl, hold⟩
          · exact .inl h0
          · exact .inr ⟨rfl, tebStateSameTyForSym_spec hagreeOk hold⟩
    | moveToAnon h_hole u ty =>
      cases hrel with | moveToAnon hread _ _ _ _ _ _ hwrite =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_setAnon ht with h1 | hv'
      · rcases tebSymHole_write?_hasTypedSym hwrite h1 with h0 | hbot
        · exact h0
        · simp [tebValHasTypedSym] at hbot
      · exact tebSymHole_read?_hasTypedSym hread hv'
    | eraseAnon u =>
      cases hrel with | eraseAnon _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      exact ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t (tebStateHasTypedSym_eraseAnon ht)⟩
    | eraseAllAnons =>
      cases hrel with | eraseAllAnons hclean =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t ?_⟩
      rw [hclean] at ht
      simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at ht ⊢
      rcases ht with (hloc | ⟨⟨u, v⟩, hm, hv'⟩) | habs
      · exact .inl (.inl hloc)
      · have hget : (Ω.anons.toList.foldl (fun acc (u, v) =>
            if v.hasNoLoansOrBorrows then acc.erase u else acc) Ω.anons)[u]? = some v :=
          Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm
        exact .inl (.inr ⟨(u, v), (Ω.getAnon?_eq_some_iff_mem_toList u v).mp (tebEraseAllAnons_mem hget), hv'⟩)
      · exact .inr habs
    | anonToAbs u aidBase regions =>
      cases hrel with | anonToAbs hlook _ htoAbs _ =>
      dsimp only at hex
      cases hga : Ω.getAnon? u with
      | none => rw [hga] at hlook; cases hlook
      | some v =>
        rw [hga] at hlook hex; injection hlook with hvEq; subst hvEq; dsimp only at hex
        cases hto : toAbs? krate opaqueAdts aidBase regions v none with
        | none => rw [hto] at hex; cases hex
        | some p =>
          rcases p with ⟨As', nextId⟩
          rw [hto] at hex; dsimp only at hex
          cases hsync : extractToAbsBackSyncAux? krate opaqueAdts ctx Ω 32 v As' with
          | none => rw [hsync] at hex; cases hex
          | some q =>
            rcases q with ⟨rem, xf'⟩
            cases rem with
            | cons _ _ => rw [hsync] at hex; cases hex
            | nil =>
              rw [hsync] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, rfl⟩
              have hanon : ∀ σ τ, tebValHasTypedSym σ τ v = true → tebStateHasTypedSym Ω σ τ = true :=
                fun σ τ hv' => by
                  simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
                  exact .inl (.inr ⟨(u, v), (Ω.getAnon?_eq_some_iff_mem_toList u v).mp hga, hv'⟩)
              refine ITreeRel.mono (fun e₁ e₂ ⟨hs', hb', hv1, hv2⟩ => ⟨hs', hb', fun σ τ ht => ?_⟩)
                (extractToAbsBackSyncAux?_congr ctx 32 v As' [] hsync hs hb hv hanon)
              rw [hv1, hv2]; refine hv σ τ ?_
              rcases tebStateHasTypedSym_pushAbsList ht with h1 | ⟨A, hA, e, he, het⟩
              · exact tebStateHasTypedSym_eraseAnon h1
              · exact hanon σ τ (tebToAbs_hasTypedSym htoAbs ⟨A, hA, e, he, het⟩)
    | borToAbs h_bor aidBase regions ty =>
      cases hrel with | borToAbs hread _ _ _ _ _ _ htoAbs _ hwrite =>
      dsimp only at hex
      cases hrb : h_bor.read? Ω with
      | none => rw [hrb] at hread; cases hread
      | some v =>
        rw [hrb] at hread hex; injection hread with hvEq; subst hvEq; dsimp only at hex
        cases hto : toAbs? krate opaqueAdts aidBase regions v (some ty) with
        | none => rw [hto] at hex; cases hex
        | some p =>
          rcases p with ⟨As', nextId⟩
          rw [hto] at hex; dsimp only at hex
          cases hsync : extractToAbsBackSyncAux? krate opaqueAdts ctx Ω 32 v As' with
          | none => rw [hsync] at hex; cases hex
          | some q =>
            rcases q with ⟨rem, xf'⟩
            cases rem with
            | cons _ _ => rw [hsync] at hex; cases hex
            | nil =>
              rw [hsync] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, rfl⟩
              have hvr : ∀ σ τ, tebValHasTypedSym σ τ v = true → tebStateHasTypedSym Ω σ τ = true :=
                fun σ τ hv' => tebSymHole_read?_hasTypedSym hrb hv'
              refine ITreeRel.mono (fun e₁ e₂ ⟨hs', hb', hv1, hv2⟩ => ⟨hs', hb', fun σ τ ht => ?_⟩)
                (extractToAbsBackSyncAux?_congr ctx 32 v As' [] hsync hs hb hv hvr)
              rw [hv1, hv2]; refine hv σ τ ?_
              rcases tebStateHasTypedSym_pushAbsList ht with h1 | ⟨A, hA, e, he, het⟩
              · rcases tebSymHole_write?_hasTypedSym hwrite h1 with h0 | hbot
                · exact h0
                · simp [tebValHasTypedSym] at hbot
              · exact hvr σ τ (tebToAbs_hasTypedSym htoAbs ⟨A, hA, e, he, het⟩)
    | freshMutLoanAbs h_hole ℓ_new aid regions ty? =>
      cases hrel with | freshMutLoanAbs _ _ _ _ _ _ _ _ _ _ hwrite =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hb],
        fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_pushAbs ht with h1 | ⟨e, he, het⟩
      · rcases tebSymHole_write?_hasTypedSym hwrite h1 with h0 | hlm
        · exact h0
        · simp [tebValHasTypedSym] at hlm
      · simp only [List.mem_singleton] at he; subst he; simp [tebEntryHasTypedSym, tebValHasTypedSym] at het
    | reborrowMutBorAbs h_bor ℓ_new aid regions ty? =>
      cases hrel with | reborrowMutBorAbs hread _ _ hty _ _ _ _ _ hwrite =>
      dsimp only at hex; rw [hread] at hex; dsimp only at hex
      rw [hty] at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hb],
        fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_pushAbs ht with h1 | ⟨e, he, het⟩
      · rcases tebSymHole_write?_hasTypedSym hwrite h1 with h0 | hbm
        · exact h0
        · exact tebSymHole_read?_hasTypedSym hread (by simpa [tebValHasTypedSym] using hbm)
      · rcases List.mem_cons.mp he with rfl | htl
        · simp [tebEntryHasTypedSym, tebValHasTypedSym] at het
        · simp only [List.mem_singleton] at htl; subst htl; simp [tebEntryHasTypedSym] at het
    | reborrowMutLoanAbs h_hole ℓ_new aid regions =>
      cases hrel with | reborrowMutLoanAbs hread _ _ _ _ _ _ hwrite =>
      dsimp only at hex; rw [hread] at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hb],
        fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_pushAbs ht with h1 | ⟨e, he, het⟩
      · rcases tebSymHole_write?_hasTypedSym hwrite h1 with h0 | hlm
        · exact h0
        · simp [tebValHasTypedSym] at hlm
      · rcases List.mem_cons.mp he with rfl | htl
        · simp [tebEntryHasTypedSym, tebValHasTypedSym] at het
        · simp only [List.mem_singleton] at htl; subst htl; simp [tebEntryHasTypedSym] at het
    | freshSharedLoan h_hole ℓ_new =>
      cases hrel with | freshSharedLoan hread _ _ _ _ _ _ _ _ _ hwrite =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t ?_⟩
      rcases tebSymHole_write?_hasTypedSym hwrite ht with h0 | hls
      · exact h0
      · exact tebSymHole_read?_hasTypedSym hread (by simpa [tebValHasTypedSym] using hls)
    | freshSharedBorrow h_hole ℓ u ty =>
      cases hrel with | freshSharedBorrow _ _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_setAnon ht with h0 | hbs
      · exact h0
      · simp [tebValHasTypedSym] at hbs
    | splitProjTuple aid idx =>
      cases hfa : Ω.findAbs? aid with
      | none => cases hrel with | splitProjTuple hA _ _ _ _ => rw [hfa] at hA; cases hA
      | some A =>
        cases he_get : A.entries[idx]? with
        | none => cases hrel with | splitProjTuple hA _ hes hlen _ => rw [hfa] at hA; injection hA with hAEq; subst hAEq; rw [hes, ← hlen] at he_get; simp at he_get
        | some e =>
          cases hrel with | splitProjTuple hA _ hes hlen hsplit =>
          rw [hfa] at hA; injection hA with hAEq; subst hAEq
          have hidx := he_get
          rw [hes, ← hlen] at hidx; simp only [List.append_assoc, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hidx
          rw [hidx] at hsplit
          dsimp only at hex
          simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
          refine ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t ?_⟩
          rcases tebStateHasTypedSym_updateAbsEntries ht with h0 | ⟨e', he', he'T⟩
          · exact h0
          · have hA_mem := List.mem_of_find?_eq_some hfa
            rcases List.mem_append.mp he' with hpr | hsuf
            · rcases List.mem_append.mp hpr with hpre | hrepl
              · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
                exact .inr ⟨A, hA_mem, e', by rw [hes]; exact List.mem_append_left _ (List.mem_append_left _ hpre), he'T⟩
              · dsimp only [tebStateRelStepAgreeOk] at hagreeOk
                rw [hfa] at hagreeOk; dsimp only at hagreeOk; rw [he_get] at hagreeOk
                cases e with
                | projLoans σ_e ty_e rs_e =>
                  cases ty_e with
                  | tuple elems =>
                    simp only [splitProjTupleEntry?] at hsplit
                    split at hsplit <;> try contradiction
                    simp only [Option.some.injEq] at hsplit; subst hsplit
                    obtain ⟨regions, rfl⟩ := tebSplitProjEntriesForTys_true_hasTypedSym hrepl he'T
                    exact List.all_eq_true.mp hagreeOk (.projLoans s t regions) hrepl
                  | _ => simp [splitProjTupleEntry?] at hsplit
                | projBorrows _ ty_e _ =>
                  cases ty_e with
                  | tuple elems =>
                    simp only [splitProjTupleEntry?] at hsplit
                    split at hsplit <;> try contradiction
                    simp only [Option.some.injEq] at hsplit; subst hsplit
                    rw [tebSplitProjEntriesForTys_false_noTypedSym hrepl s t] at he'T; cases he'T
                  | _ => simp [splitProjTupleEntry?] at hsplit
                | _ => simp [splitProjTupleEntry?] at hsplit
            · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
              exact .inr ⟨A, hA_mem, e', by rw [hes]; exact List.mem_append_right _ hsuf, he'T⟩
    | splitProjAdt aid idx =>
      cases hrel with | splitProjAdt hA _ hes hlen hsplit =>
      dsimp only at hex; dsimp only [tebStateRelStepAgreeOk] at hagreeOk
      split at hex <;> try contradiction
      rename_i A hfa
      split at hex <;> try contradiction
      rename_i e he_get
      rw [hfa] at hA; injection hA with hAEq; subst hAEq
      have hidx := he_get
      rw [hes, ← hlen] at hidx; simp only [List.append_assoc, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at hidx
      rw [hidx] at hsplit
      rw [hfa] at hagreeOk; dsimp only at hagreeOk; rw [he_get] at hagreeOk
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨hΩ', rfl⟩
      have hagreeΩ' : ∀ (e₁ e₂ : SymExecEnv ctx),
          e₁.slots = e₂.slots → e₁.backs = e₂.backs →
          EnvValsAgreePred (fun σ τ => tebStateHasTypedSym Ω σ τ = true) e₁.vals e₂.vals →
          EnvStateAgree Ω' e₁ e₂ := by
        intro e₁ e₂ hs₁ hb₁ hv₁
        rw [← hΩ']
        refine ⟨hs₁, hb₁, fun s t ht => hv₁ s t ?_⟩
        rcases tebStateHasTypedSym_updateAbsEntries ht with h0 | ⟨e', he', he'T⟩
        · exact h0
        · have hA_mem := List.mem_of_find?_eq_some hfa
          rcases List.mem_append.mp he' with hpr | hsuf
          · rcases List.mem_append.mp hpr with hpre | hrepl
            · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
              exact .inr ⟨A, hA_mem, e', by rw [hes]; exact List.mem_append_left _ (List.mem_append_left _ hpre), he'T⟩
            · cases e with
              | projLoans σ_e ty_e rs_e =>
                cases ty_e with
                | adt id_e rs_a ts_a cs_a trs_a =>
                  simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit
                  rcases hsplit with ⟨fieldTys, hfTys, hsp⟩
                  split at hsp <;> try contradiction
                  simp only [Option.some.injEq] at hsp; subst hsp
                  dsimp only at hagreeOk; rw [hfTys] at hagreeOk
                  obtain ⟨regions, rfl⟩ := tebSplitProjEntriesForTys_true_hasTypedSym hrepl he'T
                  exact List.all_eq_true.mp hagreeOk (.projLoans s t regions) hrepl
                | _ => simp [splitProjAdtEntry?] at hsplit
              | projBorrows _ ty_e _ =>
                cases ty_e with
                | adt id_e rs_a ts_a cs_a trs_a =>
                  simp only [splitProjAdtEntry?, Option.bind_eq_some_iff] at hsplit
                  rcases hsplit with ⟨fieldTys, _, hsp⟩
                  split at hsp <;> try contradiction
                  simp only [Option.some.injEq] at hsp; subst hsp
                  rw [tebSplitProjEntriesForTys_false_noTypedSym hrepl s t] at he'T; cases he'T
                | _ => simp [splitProjAdtEntry?] at hsplit
              | _ => simp [splitProjAdtEntry?] at hsplit
          · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨A, hA_mem, e', by rw [hes]; exact List.mem_append_right _ hsuf, he'T⟩
      dsimp only [splitProjAdtBackWrap]
      rw [hb]
      cases e with
      | projLoans σ_e ty_e rs_e =>
        cases ty_e with
        | adt id_e rs_a ts_a cs_a trs_a =>
          dsimp only
          have hst : tebStateHasTypedSym Ω σ_e (.adt id_e rs_a ts_a cs_a trs_a) = true := by
            simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨A, List.mem_of_find?_eq_some hfa, .projLoans σ_e (.adt id_e rs_a ts_a cs_a trs_a) rs_e,
              by rw [hes, hidx]; simp, by simp [tebEntryHasTypedSym]⟩
          rw [hv σ_e (.adt id_e rs_a ts_a cs_a trs_a) hst]
          cases structFieldSymTys? krate opaqueAdts 16 id_e rs_a ts_a cs_a trs_a with
          | none => dsimp only; exact ITreeRel.pure (hagreeΩ' env₁ env₂ hs hb hv)
          | some _ =>
            cases env₂.vals σ_e (.adt id_e rs_a ts_a cs_a trs_a) with
            | none => dsimp only; exact ITreeRel.pure (hagreeΩ' env₁ env₂ hs hb hv)
            | some a_orig =>
              dsimp only
              cases ctx.adtCodec.unpackStruct? id_e rs_a ts_a cs_a trs_a _ a_orig with
              | none => dsimp only; exact ITreeRel.pure (hagreeΩ' env₁ env₂ hs hb hv)
              | some _ =>
                dsimp only
                refine ITreeRel.pure (hagreeΩ' _ _ hs ?_ hv)
                funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hb]
        | _ => exact ITreeRel.pure (hagreeΩ' env₁ env₂ hs hb hv)
      | projBorrows σ_e ty_e rs_e =>
        cases ty_e with
        | adt id_e rs_a ts_a cs_a trs_a =>
          dsimp only
          cases structFieldSymTys? krate opaqueAdts 16 id_e rs_a ts_a cs_a trs_a with
          | none => dsimp only; exact ITreeRel.pure (hagreeΩ' env₁ env₂ hs hb hv)
          | some _ =>
            dsimp only
            refine ITreeRel.pure (hagreeΩ' _ _ hs ?_ hv)
            funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hb]
        | _ => exact ITreeRel.pure (hagreeΩ' env₁ env₂ hs hb hv)
      | _ => exact ITreeRel.pure (hagreeΩ' env₁ env₂ hs hb hv)
    | splitProjRegions aid idx R₁ R₂ =>
      cases hrel with | splitProjRegions hA _ hes _ hsplit =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_updateAbsEntries ht with h0 | ⟨e', he', he'T⟩
      · exact h0
      · have hA_mem := List.mem_of_find?_eq_some hA
        rcases List.mem_append.mp he' with hpr | hsuf
        · rcases List.mem_append.mp hpr with hpre | hrepl
          · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨_, hA_mem, e', by rw [hes]; exact List.mem_append_left _ (List.mem_append_left _ hpre), he'T⟩
          · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨_, hA_mem, _, by rw [hes]; simp, tebSplitProjRegionsEntry?_hasTypedSym hsplit hrepl he'T⟩
        · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨_, hA_mem, e', by rw [hes]; exact List.mem_append_right _ hsuf, he'T⟩
    | mergeAbs aid₁ aid₂ newAid =>
      cases hrel with | mergeAbs hA₁ hA₂ _ _ _ _ _ hmerge _ _ _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, by funext id; dsimp only [SymExecEnv.composeBacks]; rw [hb],
        fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_pushAbs ht with h1 | ⟨e, he, het⟩
      · rw [tebStateHasTypedSym_dedupParentsAll, tebStateHasTypedSym_rewriteParentAll, tebStateHasTypedSym_rewriteParentAll] at h1
        exact tebStateHasTypedSym_removeAbs (tebStateHasTypedSym_removeAbs h1)
      · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        rcases tebMergeAbs_mem_entries hmerge e he with hm₁ | hm₂
        · exact .inr ⟨_, List.mem_of_find?_eq_some hA₁, e, hm₁, het⟩
        · exact .inr ⟨_, List.mem_of_find?_eq_some hA₂, e, hm₂, het⟩
    | mergeParentChild aid₁ aid₂ newAid =>
      cases hrel with | mergeParentChild hA₁ hA₂ _ _ _ _ _ _ _ _ hmerge _ _ _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, by funext id; dsimp only [SymExecEnv.composeBacks]; rw [hb],
        fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_pushAbs ht with h1 | ⟨e, he, het⟩
      · rw [tebStateHasTypedSym_dedupParentsAll, tebStateHasTypedSym_rewriteParentAll, tebStateHasTypedSym_rewriteParentAll] at h1
        exact tebStateHasTypedSym_removeAbs (tebStateHasTypedSym_removeAbs h1)
      · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        rcases tebMergeAbs_mem_entries hmerge e he with hm₁ | hm₂
        · exact .inr ⟨_, List.mem_of_find?_eq_some hA₁, e, hm₁, het⟩
        · exact .inr ⟨_, List.mem_of_find?_eq_some hA₂, e, hm₂, het⟩
    | absEndSharedLoanDrop aid idx =>
      cases hrel with | absEndSharedLoanDrop hA _ hes _ _ _ _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_updateAbsEntries ht with h0 | ⟨e', he', he'T⟩
      · exact h0
      · have hA_mem := List.mem_of_find?_eq_some hA
        simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        refine .inr ⟨_, hA_mem, e', ?_, he'T⟩
        rw [hes]; rcases List.mem_append.mp he' with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_right _ h
    | absEndDupSharedBorrow aid idx =>
      cases hrel with | absEndDupSharedBorrow hA _ hes _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_updateAbsEntries ht with h0 | ⟨e', he', he'T⟩
      · exact h0
      · have hA_mem := List.mem_of_find?_eq_some hA
        simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        refine .inr ⟨_, hA_mem, e', ?_, he'T⟩
        rw [hes]; rcases List.mem_append.mp he' with h | h
        · rcases List.mem_append.mp h with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ h1)
          · simp only [List.mem_singleton] at h2; subst h2; simp [tebEntryHasTypedSym] at he'T
        · exact List.mem_append_right _ h
    | absPerm aid es' =>
      cases hrel with | absPerm hA _ hperm =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_updateAbsEntries ht with h0 | ⟨e', he', he'T⟩
      · exact h0
      · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, List.mem_of_find?_eq_some hA, e', hperm.mem_iff.mpr he', he'T⟩
    | clearAbs aid =>
      cases hrel with | clearAbs _ _ _ _ _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      exact ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t (tebStateHasTypedSym_removeAbs ht)⟩
    | pushEmptyAbs aid regions =>
      cases hrel with | pushEmptyAbs _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hs, hb, fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_pushAbs ht with h0 | ⟨_, he, _⟩
      · exact h0
      · cases he
    | substLoan ℓ_new ℓ_old =>
      cases hrel with | substLoan _ _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨by simp [SymExecEnv.renameLoanKey, hs],
        by funext id m; dsimp only [SymExecEnv.renameLoanKey]; rw [hb],
        fun s t ht => hv s t ?_⟩
      simpa [tebStateHasTypedSym_substLoan] using ht

theorem extractStateRelTraceITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
    ∀ {tr : List StateRelStep} {Ω Ω' : SymState}
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
      tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω tr = true →
      extractStateRelTraceITree? krate opaqueAdts ctx Ω tr = some (Ω', xf) →
      ∀ {env₁ env₂ : SymExecEnv ctx}, EnvStateAgree Ω env₁ env₂ →
        ITreeRel (EnvStateAgree Ω') (xf env₁) (xf env₂)
  | [], Ω, Ω', xf, _, hex, env₁, env₂, hagree => by
    simp only [extractStateRelTraceITree?] at hex
    split at hex <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
    exact ITreeRel.pure hagree
  | step :: rest, Ω, Ω', xf, hok, hex, env₁, env₂, hagree => by
    dsimp only [tebCheckStateRelTraceAgree?] at hok
    split at hok <;> try contradiction
    rename_i hstepOk
    dsimp only [extractStateRelTraceITree?] at hex
    cases hs : extractStateRelStepITree? krate opaqueAdts ctx Ω step with
    | none => rw [hs] at hex; cases hex
    | some p =>
      rcases p with ⟨Ω₁, xf₁⟩
      rw [hs, Option.map_eq_some_iff] at hex
      rcases hex with ⟨⟨Ω₂, xf₂⟩, hrest, hEq⟩
      injection hEq with h1 h2; subst h1; subst h2
      have hchk1 : checkStateRelStepWithEnv? krate opaqueAdts ctx.aliasFuel Ω step = some Ω₁ := by
        dsimp only [extractStateRelStepITree?] at hs
        split at hs <;> try contradiction
        rename_i hok1
        cases happ : applyStateRelStep? krate opaqueAdts Ω step with
        | none => rw [happ] at hs; cases hs
        | some Ωa =>
          rw [happ] at hs
          have hEqA : Ωa = Ω₁ := by
            cases step <;> dsimp only at hs <;>
              first
              | (simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.1)
              | (repeat (first | (split at hs <;> try contradiction) | (simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.1)))
          subst hEqA; simp [checkStateRelStepWithEnv?, happ]; simpa using hok1
      rw [hchk1] at hok
      exact ITreeRel.bind (extractStateRelStepITree?_congr ctx hstepOk hs hagree) fun e₁ e₂ h1 =>
        extractStateRelTraceITree?_congr ctx hok hrest h1

theorem extractPreITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω₀ : SymState} {preReorg : List ReorgStep} {preRel : List StateRelStep}
    {xfR xfS : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {R : SymExitVal (SymExecEnv ctx) → SymExitVal (SymExecEnv ctx) → Prop}
    (hpreOk : (match checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω preReorg with
      | some Ω₁ => tebCheckStateRelTraceAgree? krate opaqueAdts ctx.aliasFuel Ω₁ preRel
      | none => false) = true)
    (hex : extractPreITree? krate opaqueAdts ctx Ω preReorg preRel = some (Ω₀, xfR, xfS))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂)
    {it₁ it₂ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExitVal (SymExecEnv ctx))}
    (hit : ∀ e₁ e₂, EnvStateAgree Ω₀ e₁ e₂ → ITreeRel R (it₁ e₁) (it₂ e₂)) :
    ITreeRel R (xfR env₁ >>= fun e => xfS e >>= it₁) (xfR env₂ >>= fun e => xfS e >>= it₂) := by
  dsimp only [extractPreITree?] at hex
  cases hcR : checkReorgTraceWithEnv? krate opaqueAdts ctx.aliasFuel Ω preReorg with
  | none => rw [hcR] at hpreOk; cases hpreOk
  | some Ω₁ =>
    rw [hcR] at hpreOk
    obtain ⟨xfR', hexR', _, _⟩ := extractReorgTraceITree?_sound ctx (StaticGlobalSig.empty_valid ctx Ω) hcR
    rw [hexR'] at hex; dsimp only at hex
    rw [Option.map_eq_some_iff] at hex
    rcases hex with ⟨⟨Ω₂, xfS'⟩, hs, hEq⟩
    cases hEq
    exact ITreeRel.bind (extractReorgTraceITree?_congr ctx hexR' hagree) fun e₁ e₂ h1 =>
      ITreeRel.bind (extractStateRelTraceITree?_congr ctx hpreOk hs h1) fun e₁' e₂' h2 => hit e₁' e₂' h2

end StateRelCongruence

/-! ## Section 2: `Place`, `Operand`, `Operands`, & `Rvalue` Congruence -/

section PlaceOperandRvalCongruence

private theorem tebApplyCopyUpd_isSome {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (v v' : SymVal) (nextSym nextSym' : SymId) (ns : List SymId) (Γ : SymValEnv ctx),
      dagPrep_refreshCopyVal? nextSym v = some (v', ns, nextSym') →
      (∀ s t, tebValHasTypedSym s t v = true → (Γ s t).isSome = true) →
      (∀ s t, (Γ s t).isSome = true → ((tebApplyCopyUpd ctx nextSym v Γ) s t).isSome = true) ∧
      (∀ s t, tebValHasTypedSym s t v' = true → ((tebApplyCopyUpd ctx nextSym v Γ) s t).isSome = true) := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | borrowShr _ _ | borrowFake _ =>
    intro v' ns₀ ns₁ ns Γ href _
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at href
    rcases href with ⟨rfl, _, _⟩
    exact ⟨fun _ _ h => h, fun _ _ h => by simp [tebValHasTypedSym] at h⟩
  | sym σ τ =>
    intro v' ns₀ ns₁ ns Γ href hsom
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at href
    rcases href with ⟨rfl, _, _⟩
    have hσ := hsom σ τ (by simp [tebValHasTypedSym])
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hσ
    have hupd : tebApplyCopyUpd ctx ns₀ (.sym σ τ) Γ = Γ.insert ns₀ τ a := by
      simp [tebApplyCopyUpd, ha]
    rw [hupd]
    refine ⟨fun s t h => ?_, fun s t ht => ?_⟩
    · by_cases he : s = ns₀ ∧ t = τ
      · rcases he with ⟨rfl, rfl⟩; simp
      · have hne : s ≠ ns₀ ∨ t ≠ τ := by by_cases h1 : s = ns₀; right; exact fun h2 => he ⟨h1, h2⟩; left; exact h1
        rw [SymValEnv.insert_ne _ _ _ _ hne]; exact h
    · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with ⟨rfl, rfl⟩; simp
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih =>
    have hL : ∀ (xs : List SymVal)
        (ihxs : ∀ x ∈ xs, ∀ v' ns₀ ns₁ ns Γ,
          dagPrep_refreshCopyVal? ns₀ x = some (v', ns, ns₁) →
          (∀ s t, tebValHasTypedSym s t x = true → (Γ s t).isSome = true) →
          (∀ s t, (Γ s t).isSome = true → ((tebApplyCopyUpd ctx ns₀ x Γ) s t).isSome = true) ∧
          (∀ s t, tebValHasTypedSym s t v' = true → ((tebApplyCopyUpd ctx ns₀ x Γ) s t).isSome = true))
        (xs' : List SymVal) (ns₀ ns₁ : SymId) (ns : List SymId) (Γ : SymValEnv ctx),
        dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? ns₀ xs = some (xs', ns, ns₁) →
        (∀ f ∈ xs, ∀ s t, tebValHasTypedSym s t f = true → (Γ s t).isSome = true) →
        (∀ s t, (Γ s t).isSome = true → ((tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ xs Γ) s t).isSome = true) ∧
        (∀ f' ∈ xs', ∀ s t, tebValHasTypedSym s t f' = true → ((tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ xs Γ) s t).isSome = true) := by
      intro xs; induction xs with
      | nil =>
        intro _ xs' ns₀ ns₁ ns Γ href _
        simp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?, Option.some.injEq, Prod.mk.injEq] at href
        rcases href with ⟨rfl, _, _⟩
        exact ⟨fun _ _ h => h, fun _ hm => by cases hm⟩
      | cons x xs' ihL =>
        intro ihxs xs_out ns₀ ns₂ ns Γ href hsom
        dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at href
        cases hx : dagPrep_refreshCopyVal? ns₀ x with
        | none => rw [hx] at href; cases href
        | some px =>
          rcases px with ⟨x', ns₁x, n₁⟩; rw [hx] at href; dsimp only at href
          cases hxs : dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? n₁ xs' with
          | none => rw [hxs] at href; cases href
          | some pxs =>
            rcases pxs with ⟨xs'', ns₂x, n₂⟩
            rw [hxs] at href; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at href
            rcases href with ⟨rfl, _, _⟩
            obtain ⟨hpres1, hnew1⟩ := ihxs x (.head _) x' ns₀ n₁ ns₁x Γ hx (hsom x (.head _))
            have hsom_tl : ∀ f ∈ xs', ∀ s t, tebValHasTypedSym s t f = true → ((tebApplyCopyUpd ctx ns₀ x Γ) s t).isSome = true :=
              fun f hf s t hft => hpres1 s t (hsom f (.tail _ hf) s t hft)
            obtain ⟨hpres2, hnew2⟩ := ihL (fun y hy => ihxs y (.tail _ hy)) xs'' n₁ n₂ ns₂x
              (tebApplyCopyUpd ctx ns₀ x Γ) hxs hsom_tl
            have hstepEq : tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ (x :: xs') Γ =
                tebApplyCopyUpd.tebApplyCopyUpdList ctx n₁ xs' (tebApplyCopyUpd ctx ns₀ x Γ) := by
              simp [tebApplyCopyUpd.tebApplyCopyUpdList, hx]
            rw [hstepEq]
            refine ⟨fun s t h => hpres2 s t (hpres1 s t h), fun f' hf' s t hft => ?_⟩
            rcases List.mem_cons.mp hf' with rfl | htl
            · exact hpres2 s t (hnew1 s t hft)
            · exact hnew2 f' htl s t hft
    all_goals
      intro v' ns₀ ns₁ ns Γ href hsom
      dsimp only [dagPrep_refreshCopyVal?] at href
      rw [Option.map_eq_some_iff] at href
      rcases href with ⟨⟨fs', nsa, na⟩, hlist, hmk⟩; cases hmk
      have hsom' : ∀ f ∈ fs, ∀ s t, tebValHasTypedSym s t f = true → (Γ s t).isSome = true :=
        fun f hf s t hft => hsom s t (by
          simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨f, hf, hft⟩)
      obtain ⟨h1, h2⟩ := hL fs ih fs' ns₀ na nsa Γ hlist hsom'
      refine ⟨h1, fun s t ht => ?_⟩
      simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at ht
      rcases ht with ⟨f', hf', hft⟩
      exact h2 f' hf' s t hft
  | _ => intro _ _ _ _ _ h; simp [dagPrep_refreshCopyVal?] at h

theorem tebApplyCopyUpd_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (Q : SymId → SymTy → Prop) :
    ∀ (v v' : SymVal) (nextSym nextSym' : SymId) (ns : List SymId) {Γ₁ Γ₂ : SymValEnv ctx},
      dagPrep_refreshCopyVal? nextSym v = some (v', ns, nextSym') →
      EnvValsAgreePred Q Γ₁ Γ₂ →
      (∀ s t, tebValHasTypedSym s t v = true → Q s t) →
      (∀ s t, tebValHasTypedSym s t v = true → (Γ₁ s t).isSome = true) →
      EnvValsAgreePred (fun s t => Q s t ∨ tebValHasTypedSym s t v' = true)
        (tebApplyCopyUpd ctx nextSym v Γ₁) (tebApplyCopyUpd ctx nextSym v Γ₂) := by
  intro v
  induction v using SymVal.ind generalizing Q with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | borrowShr _ _ | borrowFake _ =>
    intro v' ns₀ ns₁ ns Γ₁ Γ₂ href hQ _ _
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at href
    rcases href with ⟨rfl, _, _⟩
    exact hQ.mono fun s t h => by
      rcases h with h0 | h1; exact h0
      simp [tebValHasTypedSym] at h1
  | sym σ τ =>
    intro v' ns₀ ns₁ ns Γ₁ Γ₂ href hQ hvQ hsom
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at href
    rcases href with ⟨rfl, _, _⟩
    have hσQ : Q σ τ := hvQ σ τ (by simp [tebValHasTypedSym])
    have hEq := hQ σ τ hσQ
    have hσS := hsom σ τ (by simp [tebValHasTypedSym])
    obtain ⟨a, ha₁⟩ := Option.isSome_iff_exists.mp hσS
    have ha₂ : Γ₂ σ τ = some a := hEq ▸ ha₁
    have hu1 : tebApplyCopyUpd ctx ns₀ (.sym σ τ) Γ₁ = Γ₁.insert ns₀ τ a := by simp [tebApplyCopyUpd, ha₁]
    have hu2 : tebApplyCopyUpd ctx ns₀ (.sym σ τ) Γ₂ = Γ₂.insert ns₀ τ a := by simp [tebApplyCopyUpd, ha₂]
    rw [hu1, hu2]
    refine (hQ.insert ns₀ τ a).mono fun s t ht => ?_
    rcases ht with h0 | h1
    · exact .inl h0
    · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at h1
      exact .inr ⟨h1.1.symm, h1.2.symm⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih =>
    have hL : ∀ (xs : List SymVal)
        (ihxs : ∀ x ∈ xs, ∀ (Q₀ : SymId → SymTy → Prop) v' ns₀ ns₁ ns {Γ₁ Γ₂ : SymValEnv ctx},
          dagPrep_refreshCopyVal? ns₀ x = some (v', ns, ns₁) →
          EnvValsAgreePred Q₀ Γ₁ Γ₂ →
          (∀ s t, tebValHasTypedSym s t x = true → Q₀ s t) →
          (∀ s t, tebValHasTypedSym s t x = true → (Γ₁ s t).isSome = true) →
          EnvValsAgreePred (fun s t => Q₀ s t ∨ tebValHasTypedSym s t v' = true)
            (tebApplyCopyUpd ctx ns₀ x Γ₁) (tebApplyCopyUpd ctx ns₀ x Γ₂))
        (Q₀ : SymId → SymTy → Prop) (xs' : List SymVal) (ns₀ ns₁ : SymId) (ns : List SymId)
        {Γ₁ Γ₂ : SymValEnv ctx},
        dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? ns₀ xs = some (xs', ns, ns₁) →
        EnvValsAgreePred Q₀ Γ₁ Γ₂ →
        (∀ f ∈ xs, ∀ s t, tebValHasTypedSym s t f = true → Q₀ s t) →
        (∀ f ∈ xs, ∀ s t, tebValHasTypedSym s t f = true → (Γ₁ s t).isSome = true) →
        EnvValsAgreePred (fun s t => Q₀ s t ∨ ∃ f' ∈ xs', tebValHasTypedSym s t f' = true)
          (tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ xs Γ₁)
          (tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ xs Γ₂) := by
      intro xs; induction xs with
      | nil =>
        intro _ Q₀ xs' ns₀ ns₁ ns Γ₁ Γ₂ href hQ₀ _ _
        simp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?, Option.some.injEq, Prod.mk.injEq] at href
        rcases href with ⟨rfl, _, _⟩
        exact hQ₀.mono fun s t h => by rcases h with h0 | ⟨_, hc, _⟩; exact h0; cases hc
      | cons x xs' ihL =>
        intro ihxs Q₀ xs_out ns₀ ns₂ ns Γ₁ Γ₂ href hQ₀ hvQ hsom
        dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at href
        cases hx : dagPrep_refreshCopyVal? ns₀ x with
        | none => rw [hx] at href; cases href
        | some px =>
          rcases px with ⟨x', ns₁x, n₁⟩; rw [hx] at href; dsimp only at href
          cases hxs : dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? n₁ xs' with
          | none => rw [hxs] at href; cases href
          | some pxs =>
            rcases pxs with ⟨xs'', ns₂x, n₂⟩
            rw [hxs] at href; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at href
            rcases href with ⟨rfl, _, _⟩
            have h1 := ihxs x (.head _) Q₀ x' ns₀ n₁ ns₁x hx hQ₀ (hvQ x (.head _)) (hsom x (.head _))
            have hpres := (tebApplyCopyUpd_isSome ctx x x' ns₀ n₁ ns₁x Γ₁ hx (hsom x (.head _))).1
            have h2 := ihL (fun y hy => ihxs y (.tail _ hy))
              (fun s t => Q₀ s t ∨ tebValHasTypedSym s t x' = true) xs'' n₁ n₂ ns₂x hxs h1
              (fun f hf s t hft => .inl (hvQ f (.tail _ hf) s t hft))
              (fun f hf s t hft => hpres s t (hsom f (.tail _ hf) s t hft))
            have hstepEq1 : tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ (x :: xs') Γ₁ =
                tebApplyCopyUpd.tebApplyCopyUpdList ctx n₁ xs' (tebApplyCopyUpd ctx ns₀ x Γ₁) := by
              simp [tebApplyCopyUpd.tebApplyCopyUpdList, hx]
            have hstepEq2 : tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ (x :: xs') Γ₂ =
                tebApplyCopyUpd.tebApplyCopyUpdList ctx n₁ xs' (tebApplyCopyUpd ctx ns₀ x Γ₂) := by
              simp [tebApplyCopyUpd.tebApplyCopyUpdList, hx]
            rw [hstepEq1, hstepEq2]
            refine h2.mono fun s t hm => ?_
            rcases hm with h0 | ⟨f', hf', hft⟩
            · exact .inl (.inl h0)
            · rcases List.mem_cons.mp hf' with rfl | htl
              · exact .inl (.inr hft)
              · exact .inr ⟨f', htl, hft⟩
    all_goals
      intro v' ns₀ ns₁ ns Γ₁ Γ₂ href hQ hvQ hsom
      dsimp only [dagPrep_refreshCopyVal?] at href
      rw [Option.map_eq_some_iff] at href
      rcases href with ⟨⟨fs', nsa, na⟩, hlist, hmk⟩; cases hmk
      have hvQ' : ∀ f ∈ fs, ∀ s t, tebValHasTypedSym s t f = true → Q s t :=
        fun f hf s t hft => hvQ s t (by
          simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨f, hf, hft⟩)
      have hsom' : ∀ f ∈ fs, ∀ s t, tebValHasTypedSym s t f = true → (Γ₁ s t).isSome = true :=
        fun f hf s t hft => hsom s t (by
          simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨f, hf, hft⟩)
      have hres := hL fs ih Q fs' ns₀ na nsa hlist hQ hvQ' hsom'
      refine hres.mono fun s t ht => ?_
      rcases ht with h0 | hnew
      · exact .inl h0
      · right; simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnew ⊢
        obtain ⟨f', hf', hft⟩ := hnew; exact ⟨f', hf', hft⟩
  | _ => intro _ _ _ _ _ _ h; simp [dagPrep_refreshCopyVal?] at h

private theorem tebApplyCopyUpd_leaf_isSome {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {v v' : SymVal} {nextSym nextSym' : SymId} {ns : List SymId}
    {Γ : SymValEnv ctx}
    (href : dagPrep_refreshCopyVal? nextSym v = some (v', ns, nextSym'))
    (hsom : ∀ s t, tebValHasTypedSym s t v = true → (Γ s t).isSome = true) :
    ∀ s t, tebValHasTypedSym s t v' = true → ((tebApplyCopyUpd ctx nextSym v Γ) s t).isSome = true :=
  (tebApplyCopyUpd_isSome ctx v v' nextSym nextSym' ns Γ href hsom).2

private theorem teb_ite_none_some {b : Bool} {α : Type _} {x y : Option α}
    (h : (if b then none else x) = y) (hy : y ≠ none) : b = false ∧ x = y := by
  cases b <;> simp_all

private theorem teb_ite_some {b : Bool} {α : Type _} {x : Option α} {a : α}
    (h : (if b then x else none) = some a) : b = true ∧ x = some a := by
  cases b <;> simp_all

mutual
  theorem extractPlaceExprAtITree?_congr {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      ∀ (n : Nat) (Ω : SymState) (pl : MiniRust.LLBC.Place) (sp : SymPlace) (Ω' : SymState)
        {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} (P : SymId → SymTy → Prop),
        extractPlaceExprAtITree? krate opaqueAdts ctx n Ω pl = some (sp, Ω', it) →
        ∀ {env₁ env₂ : SymExecEnv ctx}, EnvStateAgreeP Ω P env₁ env₂ →
          ITreeRel (EnvStateAgreeP Ω' P) (it env₁) (it env₂)
    | 0, _, _, _, _, _, P, hex, _, _, _ => by simp [extractPlaceExprAtITree?] at hex
    | _ + 1, Ω, ⟨.Local x, _⟩, sp, Ω', it, P, hex, env₁, env₂, hagree => by
      simp only [extractPlaceExprAtITree?, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl⟩; exact ITreeRel.pure hagree
    | _ + 1, Ω, ⟨.Global gid _, _⟩, sp, Ω', it, P, hex, env₁, env₂, hagree => by
      simp only [extractPlaceExprAtITree?, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl⟩; exact ITreeRel.pure hagree
    | n + 1, Ω, ⟨.Projection base .Deref, _⟩, sp, Ω', it, P, hex, env₁, env₂, hagree => by
      simp only [extractPlaceExprAtITree?, Option.map_eq_some_iff, Prod.mk.injEq] at hex
      rcases hex with ⟨⟨sp₀, Ω₀, it₀⟩, hb, rfl, rfl, rfl⟩
      exact extractPlaceExprAtITree?_congr ctx (n + 1) Ω base sp₀ Ω₀ P hb hagree
    | n + 1, Ω, ⟨.Projection base (.Field vid? fid), _⟩, sp, Ω', it, P, hex, env₁, env₂, hagree => by
      simp only [extractPlaceExprAtITree?, Option.map_eq_some_iff, Prod.mk.injEq] at hex
      rcases hex with ⟨⟨sp₀, Ω₀, it₀⟩, hb, rfl, rfl, rfl⟩
      exact extractPlaceExprAtITree?_congr ctx (n + 1) Ω base sp₀ Ω₀ P hb hagree
    | n + 1, Ω, ⟨.Projection base (.Index op fromEnd), _⟩, sp, Ω', it, P, hex, env₁, env₂, hagree => by
      rw [extractPlaceExprAtITree?.eq_def] at hex
      rw [← Nat.succ_eq_add_one] at hex; dsimp only at hex
      cases hb : extractPlaceExprAtITree? krate opaqueAdts ctx (n + 1) Ω base with
      | none => rw [hb] at hex; cases hex
      | some p =>
        rcases p with ⟨sp₀, Ω₁, it_base⟩; rw [hb] at hex; dsimp only at hex
        cases ho : extractOperandAtITree? krate opaqueAdts ctx n Ω₁ op with
        | none => rw [ho] at hex; cases hex
        | some q =>
          rcases q with ⟨v_idx, ⟨τ_idx, Ω₂, it_idx⟩⟩
          cases τ_idx with
          | scalar sc =>
            cases sc with
            | Integer it =>
              cases it with
              | Unsigned u =>
                cases u <;> rw [ho] at hex <;> dsimp only at hex <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at hex
                rcases hex with ⟨rfl, rfl, rfl⟩
                refine ITreeRel.bind (extractPlaceExprAtITree?_congr ctx (n + 1) Ω base sp₀ Ω₁ P hb hagree)
                  fun e₁ e₂ h1 => ?_
                refine ITreeRel.bind (extractOperandAtITree?_congr ctx n Ω₁ op v_idx (.scalar (.Integer (.Unsigned .Usize))) Ω₂ P ho h1)
                  fun ⟨e₁', _⟩ ⟨e₂', _⟩ ⟨h2, _, _⟩ => ?_
                exact ITreeRel.pure (h2.mono fun s t ht => by
                  rcases ht with hst | hP; exact .inl hst; exact .inr (.inl hP))
              | Signed _ => rw [ho] at hex; cases hex
            | _ => rw [ho] at hex; cases hex
          | _ => rw [ho] at hex; cases hex
    | n + 1, Ω, ⟨.Projection base (.Subslice fOp tOp fromEnd), _⟩, sp, Ω', it, P, hex, env₁, env₂, hagree => by
      rw [extractPlaceExprAtITree?.eq_def] at hex
      rw [← Nat.succ_eq_add_one] at hex; dsimp only at hex
      cases hb : extractPlaceExprAtITree? krate opaqueAdts ctx (n + 1) Ω base with
      | none => rw [hb] at hex; cases hex
      | some p =>
        rcases p with ⟨sp₀, Ω₁, it_base⟩; rw [hb] at hex; dsimp only at hex
        cases hf : extractOperandAtITree? krate opaqueAdts ctx n Ω₁ fOp with
        | none => rw [hf] at hex; cases hex
        | some q₁ =>
          rcases q₁ with ⟨vf, ⟨τf, Ω₂, it_f⟩⟩
          cases τf with
          | scalar sf =>
            cases sf with
            | Integer itf =>
              cases itf with
              | Unsigned uf =>
                cases uf <;> rw [hf] at hex <;> dsimp only at hex <;> try contradiction
                cases ht : extractOperandAtITree? krate opaqueAdts ctx n Ω₂ tOp with
                | none => rw [ht] at hex; cases hex
                | some q₂ =>
                  rcases q₂ with ⟨vt, ⟨τt, Ω₃, it_t⟩⟩
                  cases τt with
                  | scalar st =>
                    cases st with
                    | Integer itt =>
                      cases itt with
                      | Unsigned ut =>
                        cases ut <;> rw [ht] at hex <;> dsimp only at hex <;> try contradiction
                        simp only [Option.some.injEq, Prod.mk.injEq] at hex
                        rcases hex with ⟨rfl, rfl, rfl⟩
                        refine ITreeRel.bind (extractPlaceExprAtITree?_congr ctx (n + 1) Ω base sp₀ Ω₁ P hb hagree)
                          fun e₁ e₂ h1 => ?_
                        refine ITreeRel.bind (extractOperandAtITree?_congr ctx n Ω₁ fOp vf (.scalar (.Integer (.Unsigned .Usize))) Ω₂ P hf h1)
                          fun ⟨e₁', _⟩ ⟨e₂', _⟩ ⟨h2, _, _⟩ => ?_
                        have h2' := h2.mono fun s t hm => by rcases hm with hst | hP; exact .inl hst; exact .inr (.inl hP)
                        refine ITreeRel.bind (extractOperandAtITree?_congr ctx n Ω₂ tOp vt (.scalar (.Integer (.Unsigned .Usize))) Ω₃ P ht h2')
                          fun ⟨e₁'', _⟩ ⟨e₂'', _⟩ ⟨h3, _, _⟩ => ?_
                        exact ITreeRel.pure (h3.mono fun s t hm => by rcases hm with hst | hP; exact .inl hst; exact .inr (.inl hP))
                      | Signed _ => rw [ht] at hex; cases hex
                    | _ => rw [ht] at hex; cases hex
                  | _ => rw [ht] at hex; cases hex
              | Signed _ => rw [hf] at hex; cases hex
            | _ => rw [hf] at hex; cases hex
          | _ => rw [hf] at hex; cases hex
    | n + 1, Ω, ⟨.Projection base .PtrMetadata, _⟩, sp, Ω', it, P, hex, env₁, env₂, hagree => by
      simp only [extractPlaceExprAtITree?, Option.map_eq_some_iff, Prod.mk.injEq] at hex
      rcases hex with ⟨⟨sp₀, Ω₀, it₀⟩, hb, rfl, rfl, rfl⟩
      exact extractPlaceExprAtITree?_congr ctx (n + 1) Ω base sp₀ Ω₀ P hb hagree
    | _ + 1, _, ⟨.Projection _ (.Offset _ _), _⟩, _, _, _, _, hex, _, _, _ => by
      simp [extractPlaceExprAtITree?] at hex
  termination_by n _ pl => (n, sizeOf pl)

  theorem extractOperandAtITree?_congr {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      ∀ (n : Nat) (Ω : SymState) (op : Operand) (v : SymVal) (τ : SymTy) (Ω' : SymState)
        {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
        (P : SymId → SymTy → Prop),
        extractOperandAtITree? krate opaqueAdts ctx n Ω op = some (v, ⟨τ, Ω', it⟩) →
        ∀ {env₁ env₂ : SymExecEnv ctx}, EnvStateAgreeP Ω P env₁ env₂ →
          ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
            EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧
            a₁ = a₂ ∧
            (∀ s t, tebValHasTypedSym s t v = true → (e₁.vals s t).isSome = true))
          (it env₁) (it env₂)
    | _, Ω, .Const c, v, τ, Ω', it, P, hex, env₁, env₂, hagree => by
      rcases c with ⟨kd, ty⟩
      have hfin : ∀ {τ₀ : SymTy} {v₀ : SymVal} {a₀ : ctx.carrier τ₀},
          (∀ s t, tebValHasTypedSym s t v₀ = true → False) →
          ITreeRel (E := termE ⊕ₑ Eff) (fun (e₁, a₁) (e₂, a₂) =>
            EnvStateAgreeP Ω (fun s t => P s t ∨ tebValHasTypedSym s t v₀ = true) e₁ e₂ ∧
            a₁ = a₂ ∧
            (∀ s t, tebValHasTypedSym s t v₀ = true → (e₁.vals s t).isSome = true))
            (_root_.Pure.pure (env₁, a₀)) (_root_.Pure.pure (env₂, a₀)) := fun hno =>
        ITreeRel.pure (E := termE ⊕ₑ Eff) ⟨hagree.mono (fun s t ht => by
          rcases ht with h0 | (hP | hV); exact .inl h0; exact .inr hP; exact False.elim (hno s t hV)),
          rfl, fun s t ht => False.elim (hno s t ht)⟩
      cases kd with
      | Bool b =>
        rw [extractOperandAtITree?.eq_def] at hex; dsimp only at hex
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, hsig⟩; cases hsig; exact hfin (fun _ _ h => by simp [tebValHasTypedSym] at h)
      | Integer iv =>
        rcases iv with ⟨ity, val⟩
        cases ity with
        | Unsigned uty =>
          rw [extractOperandAtITree?.eq_def] at hex; dsimp only at hex
          cases hu : UScalar.ofInt? 64 uty val with
          | none => rw [hu] at hex; cases hex
          | some u =>
            rw [hu] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, hsig⟩; cases hsig; exact hfin (fun _ _ h => by simp [tebValHasTypedSym] at h)
        | Signed ity =>
          rw [extractOperandAtITree?.eq_def] at hex; dsimp only at hex
          cases hi : IScalar.ofInt? 64 ity val with
          | none => rw [hi] at hex; cases hex
          | some i =>
            rw [hi] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, hsig⟩; cases hsig; exact hfin (fun _ _ h => by simp [tebValHasTypedSym] at h)
      | Char ch =>
        rw [extractOperandAtITree?.eq_def] at hex; dsimp only at hex
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, hsig⟩; cases hsig; exact hfin (fun _ _ h => by simp [tebValHasTypedSym] at h)
      | FnDef fp =>
        rw [extractOperandAtITree?.eq_def] at hex; dsimp only at hex
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, hsig⟩; cases hsig; exact hfin (fun _ _ h => by simp [tebValHasTypedSym] at h)
      | Adt var? args =>
        rw [extractOperandAtITree?.eq_def] at hex; dsimp only at hex
        cases var? with
        | some _ => cases hex
        | none =>
          cases args with
          | cons _ _ => cases hex
          | nil =>
            dsimp only at hex
            simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, hsig⟩; cases hsig; exact hfin (fun _ _ h => by simp [tebValHasTypedSym] at h)
      | _ => rw [extractOperandAtITree?.eq_def] at hex; dsimp only at hex; cases hex
    | n, Ω, .Copy pl, v_copy, τ, Ω', it, P, hex, env₁, env₂, hagree => by
      rw [extractOperandAtITree?.eq_def] at hex; dsimp only at hex
      cases hp : extractPlaceExprAtITree? krate opaqueAdts ctx n Ω pl with
      | none => rw [hp] at hex; cases hex
      | some p =>
        rcases p with ⟨sp, Ω_pl, it_pl⟩; rw [hp] at hex; dsimp only at hex
        split at hex <;> try contradiction
        cases hres : resolvePlaceRead? Ω_pl sp 16 with
        | none => rw [hres] at hex; cases hex
        | some t =>
          rw [hres] at hex; dsimp only at hex
          by_cases htg : t.isHoleTarget
          · simp only [htg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
            cases hread : t.read? Ω_pl with
            | none => rw [hread] at hex; cases hex
            | some v_raw =>
              cases hty : placeSymTy? krate ctx.aliasFuel pl with
              | none => rw [hread, hty] at hex; cases hex
              | some τ₀ =>
                rw [hread, hty] at hex; dsimp only at hex
                split at hex <;> try contradiction
                simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
                rcases hex with ⟨⟨v_c, ns, n'⟩, href, rfl, hsig⟩
                cases hsig
                refine ITreeRel.bind (extractPlaceExprAtITree?_congr ctx n Ω pl sp Ω' P hp hagree)
                  fun e₁ e₂ h1 => ?_
                have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω'
                  (fun s t ht' => h1.2.2 s t (.inl ht')) 32 v_raw.stripLoans τ
                  (fun s t ht' => h1.2.2 s t (.inl (tebReadTarget_read?_hasTypedSym htg hread (tebValHasTypedSym_stripLoans ht'))))
                dsimp only; rw [hev]
                cases heval : evalSymValFn? krate opaqueAdts ctx Ω' e₂.vals 32 v_raw.stripLoans τ with
                | none => exact ITreeRel.ub _ _
                | some a =>
                  have hsom1 : ∀ s t, tebValHasTypedSym s t v_raw.stripLoans = true → (e₁.vals s t).isSome = true :=
                    evalSymValFn?_some_hasTypedSym_isSome ctx Ω' e₁.vals 32 v_raw.stripLoans τ a (hev.trans heval)
                  have hcongr := tebApplyCopyUpd_congr ctx (fun s t => tebStateHasTypedSym Ω' s t = true ∨ P s t)
                    v_raw.stripLoans v_c Ω'.freshSym n' ns href h1.2.2
                    (fun s t ht' => .inl (tebReadTarget_read?_hasTypedSym htg hread (tebValHasTypedSym_stripLoans ht'))) hsom1
                  refine ITreeRel.pure ⟨⟨h1.1, h1.2.1, ?_⟩, rfl, ?_⟩
                  · exact hcongr.mono fun s t hm => by
                      rcases hm with hst | (hP | hnew)
                      · exact .inl (.inl hst)
                      · exact .inl (.inr hP)
                      · exact .inr hnew
                  · exact tebApplyCopyUpd_leaf_isSome ctx href hsom1
          · simp [htg] at hex
    | n, Ω, .Move pl, v, τ, Ω', it, P, hex, env₁, env₂, hagree => by
      rw [extractOperandAtITree?.eq_def] at hex; dsimp only at hex
      cases hp : extractPlaceExprAtITree? krate opaqueAdts ctx n Ω pl with
      | none => rw [hp] at hex; cases hex
      | some p =>
        rcases p with ⟨sp, Ω_pl, it_pl⟩; rw [hp] at hex; dsimp only at hex
        split at hex <;> try contradiction
        cases hres : resolvePlace? Ω_pl sp 16 with
        | none => rw [hres] at hex; cases hex
        | some hHole =>
          rw [hres] at hex; dsimp only at hex
          split at hex <;> try contradiction
          cases hread : hHole.read? Ω_pl with
          | none => rw [hread] at hex; cases hex
          | some v₀ =>
            cases hty : placeSymTy? krate ctx.aliasFuel pl with
            | none => rw [hread, hty] at hex; cases hex
            | some τ₀ =>
              rw [hread, hty] at hex; dsimp only at hex
              split at hex <;> try contradiction
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
              rcases hex with ⟨Ωw, hw, rfl, hsig⟩
              cases hsig
              refine ITreeRel.bind (extractPlaceExprAtITree?_congr ctx n Ω pl sp Ω_pl P hp hagree)
                fun e₁ e₂ h1 => ?_
              have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω_pl
                (fun s t ht' => h1.2.2 s t (.inl ht')) 32 v₀ τ
                (fun s t ht' => h1.2.2 s t (.inl (tebSymHole_read?_hasTypedSym hread ht')))
              dsimp only; rw [hev]
              cases heval : evalSymValFn? krate opaqueAdts ctx Ω_pl e₂.vals 32 v₀ τ with
              | none => exact ITreeRel.ub _ _
              | some a =>
                have hsom1 : ∀ s t, tebValHasTypedSym s t v₀ = true → (e₁.vals s t).isSome = true :=
                  evalSymValFn?_some_hasTypedSym_isSome ctx Ω_pl e₁.vals 32 v₀ τ a (hev.trans heval)
                refine ITreeRel.pure ⟨h1.mono (fun s t ht => ?_), rfl, hsom1⟩
                rcases ht with hw' | (hP | hv')
                · rcases tebSymHole_write?_hasTypedSym hw hw' with h0 | hbot
                  · exact .inl h0
                  · simp [tebValHasTypedSym] at hbot
                · exact .inr hP
                · exact .inl (tebSymHole_read?_hasTypedSym hread hv')
  termination_by n _ op => (n, sizeOf op)
end

theorem extractPlaceExprITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {pl : MiniRust.LLBC.Place} {sp : SymPlace}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} (P : SymId → SymTy → Prop)
    (hex : extractPlaceExprITree? krate opaqueAdts ctx Ω pl = some (sp, Ω', it))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (EnvStateAgreeP Ω' P) (it env₁) (it env₂) :=
  extractPlaceExprAtITree?_congr ctx 16 Ω pl sp Ω' P hex hagree

theorem extractOperandITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {op : Operand} {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hex : extractOperandITree? krate opaqueAdts ctx Ω op = some (v, ⟨τ, Ω', it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧
      a₁ = a₂ ∧
      (∀ s t, tebValHasTypedSym s t v = true → (e₁.vals s t).isSome = true))
      (it env₁) (it env₂) :=
  extractOperandAtITree?_congr ctx 16 Ω op v τ Ω' P hex hagree

theorem extractOperandsITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
    ∀ (ops : List Operand) (τs : List SymTy) (Ω Ω' : SymState) (vs : List SymVal)
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
      (P : SymId → SymTy → Prop),
      extractOperandsITree? krate opaqueAdts ctx Ω ops τs = some (vs, Ω', it) →
      ∀ {env₁ env₂ : SymExecEnv ctx}, EnvStateAgreeP Ω P env₁ env₂ →
        ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
          EnvStateAgreeP Ω' (fun s t => P s t ∨ ∃ v ∈ vs, tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
          (it env₁) (it env₂)
  | [], [], Ω, Ω', vs, it, P, hex, env₁, env₂, hagree => by
    simp only [extractOperandsITree?, Option.some.injEq, Prod.mk.injEq] at hex
    rcases hex with ⟨rfl, rfl, rfl⟩
    exact ITreeRel.pure ⟨hagree.mono (fun s t ht => by rcases ht with h0 | (hP | ⟨_, hc, _⟩); exact .inl h0; exact .inr hP; cases hc), rfl⟩
  | [op], [τ], Ω, Ω', vs, it, P, hex, env₁, env₂, hagree => by
    dsimp only [extractOperandsITree?] at hex
    cases ho : extractOperandITree? krate opaqueAdts ctx Ω op with
    | none => rw [ho] at hex; cases hex
    | some p =>
      rcases p with ⟨v, ⟨τ', Ω₁, it_op⟩⟩; rw [ho] at hex; dsimp only at hex
      split at hex <;> try contradiction
      rename_i hEq; subst hEq
      simp only [Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl⟩
      refine ITreeRel.mono (fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ⟨h1.mono (fun s t ht => ?_), ha⟩)
        (extractOperandITree?_congr ctx P ho hagree)
      rcases ht with h0 | (hP | ⟨w, hw, hwt⟩)
      · exact .inl h0
      · exact .inr (.inl hP)
      · simp only [List.mem_singleton] at hw; subst hw; exact .inr (.inr hwt)
  | op₁ :: op₂ :: ops, τ₁ :: τ₂ :: τs, Ω, Ω', vs, it, P, hex, env₁, env₂, hagree => by
    dsimp only [extractOperandsITree?] at hex
    cases ho : extractOperandITree? krate opaqueAdts ctx Ω op₁ with
    | none => rw [ho] at hex; cases hex
    | some p =>
      rcases p with ⟨v₁, ⟨τ₁', Ω₁, it₁⟩⟩; rw [ho] at hex; dsimp only at hex
      split at hex <;> try contradiction
      rename_i hEq; subst hEq
      rw [Option.map_eq_some_iff] at hex
      rcases hex with ⟨⟨vs', Ω₂, it₂⟩, hrest, hEq2⟩
      cases hEq2
      refine ITreeRel.bind (extractOperandITree?_congr ctx P ho hagree) fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha1, _⟩ => ?_
      subst ha1
      refine ITreeRel.bind (extractOperandsITree?_congr ctx (op₂ :: ops) (τ₂ :: τs) Ω₁ Ω₂ vs'
          (fun s t => P s t ∨ tebValHasTypedSym s t v₁ = true) hrest h1) fun ⟨e₁', tl₁⟩ ⟨e₂', tl₂⟩ ⟨h2, ha2⟩ => ?_
      subst ha2
      refine ITreeRel.pure ⟨h2.mono (fun s t ht => ?_), rfl⟩
      rcases ht with h0 | (hP | ⟨w, hw, hwt⟩)
      · exact .inl h0
      · exact .inr (.inl (.inl hP))
      · rcases List.mem_cons.mp hw with rfl | htl
        · exact .inr (.inl (.inr hwt))
        · exact .inr (.inr ⟨w, htl, hwt⟩)
  | [], _ :: _, _, _, _, _, _, hex, _, _, _ | _ :: _, [], _, _, _, _, _, hex, _, _, _ => by
    simp [extractOperandsITree?] at hex
  | [_], _ :: _ :: _, _, _, _, _, _, hex, _, _, _ | _ :: _ :: _, [_], _, _, _, _, _, hex, _, _, _ => by
    simp [extractOperandsITree?] at hex

theorem extractRvalRefITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {pl : MiniRust.LLBC.Place} {bk : BorrowKind} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hex : extractRvalRefITree? krate opaqueAdts ctx Ω pl bk destTy? = some (v, ⟨τ, Ω', it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  cases bk with
  | Shared =>
    dsimp only [extractRvalRefITree?] at hex
    cases hp : extractPlaceExprITree? krate opaqueAdts ctx Ω pl with
    | none => rw [hp] at hex; cases hex
    | some p =>
      rcases p with ⟨sp, Ω₁, it_pl⟩; rw [hp] at hex; dsimp only at hex
      by_cases hbnd : dagPrep_checkPlaceBounds Ω₁ sp
      · simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
        cases hreuse : extractRefSharedReuseITree? krate opaqueAdts ctx Ω₁ sp pl destTy? it_pl with
        | some q =>
          rcases q with ⟨v_q, ⟨τ_q, Ω_q, it_q⟩⟩
          rw [hreuse, Option.orElse_some, Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, hsig⟩; cases hsig
          dsimp only [extractRefSharedReuseITree?] at hreuse
          cases hres : resolvePlaceRead? Ω₁ sp 16 with
          | none => rw [hres] at hreuse; cases hreuse
          | some t =>
            rw [hres] at hreuse; dsimp only at hreuse
            by_cases htg : t.isHoleTarget
            · simp only [htg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hreuse
              cases hrd : t.read? Ω₁ with
              | none => rw [hrd] at hreuse; cases hreuse
              | some v_r =>
                cases hpt : placeSymTy? krate ctx.aliasFuel pl with
                | none => rw [hrd, hpt] at hreuse; cases v_r <;> cases hreuse
                | some ty_pl =>
                  rw [hrd, hpt] at hreuse
                  cases v_r with
                  | loanShr ℓ snap =>
                    dsimp only at hreuse
                    have hreuseEq := tebBoolIte_some_eq hreuse
                    cases hreuseEq
                    clear hreuse
                    refine ITreeRel.bind (extractPlaceExprITree?_congr ctx P hp hagree) fun e₁ e₂ h1 => ?_
                    dsimp only
                    rw [evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω'
                      (fun s t ht' => h1.2.2 s t (.inl ht')) 32 snap _
                      (fun s t ht' => h1.2.2 s t (.inl (tebReadTarget_read?_hasTypedSym htg hrd (by simpa [tebValHasTypedSym] using ht'))))]
                    cases evalSymValFn? krate opaqueAdts ctx Ω' e₂.vals 32 snap
                        (match destTy? with | some (.ref _ t_d .Shared) => t_d | _ => ty_pl) with
                    | none => exact ITreeRel.ub _ _
                    | some a =>
                      exact ITreeRel.pure ⟨h1.mono (fun s t hm => by rcases hm with h0 | (hP | hV); exact .inl h0; exact .inr hP; simp [tebValHasTypedSym] at hV), rfl⟩
                  | _ => cases hreuse
            · simp [htg] at hreuse
        | none =>
          rw [hreuse, Option.orElse_none] at hex
          dsimp only [extractRefSharedAllocITree?] at hex
          cases hres : resolvePlace? Ω₁ sp 16 with
          | none => rw [hres] at hex; cases hex
          | some h =>
            rw [hres] at hex; dsimp only at hex
            obtain ⟨_, hex⟩ := teb_ite_none_some hex (by simp)
            cases hrd : h.read? Ω₁ <;> cases hpt : placeSymTy? krate ctx.aliasFuel pl <;>
              rw [hrd, hpt] at hex <;> try cases hex
            rename_i v_h ty_pl; dsimp only at hex
            obtain ⟨_, hex⟩ := teb_ite_some hex
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
            rcases hex with ⟨Ωw, hw, rfl, hsig⟩; cases hsig
            refine ITreeRel.bind (extractPlaceExprITree?_congr ctx P hp hagree) fun e₁ e₂ h1 => ?_
            dsimp only
            rw [evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω₁
              (fun s t ht' => h1.2.2 s t (.inl ht')) 32 v_h _
              (fun s t ht' => h1.2.2 s t (.inl (tebSymHole_read?_hasTypedSym hrd ht')))]
            cases evalSymValFn? krate opaqueAdts ctx Ω₁ e₂.vals 32 v_h _ with
            | none => exact ITreeRel.ub _ _
            | some a =>
              refine ITreeRel.pure ⟨h1.mono (fun s t hm => ?_), rfl⟩
              rcases hm with hw' | (hP | hV)
              · rcases tebSymHole_write?_hasTypedSym hw hw' with h0 | hls
                · exact .inl h0
                · exact .inl (tebSymHole_read?_hasTypedSym hrd (by simpa [tebValHasTypedSym] using hls))
              · exact .inr hP
              · simp [tebValHasTypedSym] at hV
      · simp [hbnd] at hex
  | Mut | UniqueImmutable =>
    dsimp only [extractRvalRefITree?] at hex
    cases hp : extractPlaceExprITree? krate opaqueAdts ctx Ω pl with
    | none => rw [hp] at hex; cases hex
    | some p =>
      rcases p with ⟨sp, Ω₁, it_pl⟩; rw [hp] at hex; dsimp only at hex
      obtain ⟨_, hex⟩ := teb_ite_none_some hex (by simp)
      cases hres : resolvePlace? Ω₁ sp 16 with
      | none => rw [hres] at hex; cases hex
      | some h =>
        rw [hres] at hex; dsimp only at hex
        obtain ⟨_, hex⟩ := teb_ite_none_some hex (by simp)
        cases hrd : h.read? Ω₁ <;> cases hpt : placeSymTy? krate ctx.aliasFuel pl <;>
          rw [hrd, hpt] at hex <;> try cases hex
        rename_i v_h ty_pl; dsimp only at hex
        obtain ⟨_, hex⟩ := teb_ite_some hex
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
        rcases hex with ⟨Ωw, hw, rfl, hsig⟩; cases hsig
        refine ITreeRel.bind (extractPlaceExprITree?_congr ctx P hp hagree) fun e₁ e₂ h1 => ?_
        dsimp only
        rw [evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω₁
          (fun s t ht' => h1.2.2 s t (.inl ht')) 32 v_h _
          (fun s t ht' => h1.2.2 s t (.inl (tebSymHole_read?_hasTypedSym hrd ht')))]
        cases evalSymValFn? krate opaqueAdts ctx Ω₁ e₂.vals 32 v_h _ with
        | none => exact ITreeRel.ub _ _
        | some a =>
          refine ITreeRel.pure ⟨h1.mono (fun s t hm => ?_), rfl⟩
          rcases hm with hw' | (hP | hV)
          · rcases tebSymHole_write?_hasTypedSym hw hw' with h0 | hlm
            · exact .inl h0
            · simp [tebValHasTypedSym] at hlm
          · exact .inr hP
          · exact .inl (tebSymHole_read?_hasTypedSym hrd (by simpa [tebValHasTypedSym] using hV))
  | TwoPhaseMut =>
    dsimp only [extractRvalRefITree?] at hex
    cases hp : extractPlaceExprITree? krate opaqueAdts ctx Ω pl with
    | none => rw [hp] at hex; cases hex
    | some p =>
      rcases p with ⟨sp, Ω₁, it_pl⟩; rw [hp] at hex; dsimp only at hex
      obtain ⟨_, hex⟩ := teb_ite_none_some hex (by simp)
      cases hres : resolvePlace? Ω₁ sp 16 with
      | none => rw [hres] at hex; cases hex
      | some h =>
        rw [hres] at hex; dsimp only at hex
        obtain ⟨_, hex⟩ := teb_ite_none_some hex (by simp)
        cases hrd : h.read? Ω₁ <;> cases hpt : placeSymTy? krate ctx.aliasFuel pl <;>
          rw [hrd, hpt] at hex <;> try cases hex
        rename_i v_h ty_pl; dsimp only at hex
        obtain ⟨_, hex⟩ := teb_ite_some hex
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
        rcases hex with ⟨Ωw, hw, rfl, hsig⟩; cases hsig
        refine ITreeRel.bind (extractPlaceExprITree?_congr ctx P hp hagree) fun e₁ e₂ h1 => ?_
        dsimp only
        rw [evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω₁
          (fun s t ht' => h1.2.2 s t (.inl ht')) 32 v_h _
          (fun s t ht' => h1.2.2 s t (.inl (tebSymHole_read?_hasTypedSym hrd ht')))]
        cases evalSymValFn? krate opaqueAdts ctx Ω₁ e₂.vals 32 v_h _ with
        | none => exact ITreeRel.ub _ _
        | some a =>
          refine ITreeRel.pure ⟨h1.mono (fun s t hm => ?_), rfl⟩
          rcases hm with hw' | (hP | hV)
          · rcases tebSymHole_write?_hasTypedSym hw hw' with h0 | hls
            · exact .inl h0
            · exact .inl (tebSymHole_read?_hasTypedSym hrd (by simpa [tebValHasTypedSym] using hls))
          · exact .inr hP
          · simp [tebValHasTypedSym] at hV
  | Shallow | Fake =>
    dsimp only [extractRvalRefITree?] at hex
    cases hp : extractPlaceExprITree? krate opaqueAdts ctx Ω pl with
    | none => rw [hp] at hex; cases hex
    | some p =>
      rcases p with ⟨sp, Ω₁, it_pl⟩; rw [hp] at hex; dsimp only at hex
      by_cases hbnd : dagPrep_checkPlaceBounds Ω₁ sp
      · simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
        cases hres : resolvePlaceRead? Ω₁ sp 16 with
        | none => rw [hres] at hex; cases hex
        | some t =>
          rw [hres] at hex; dsimp only at hex
          by_cases htg : t.isHoleTarget
          · simp only [htg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
            cases hrd : t.read? Ω₁ with
            | none => rw [hrd] at hex; cases hex
            | some v_raw =>
              cases hpt : placeSymTy? krate ctx.aliasFuel pl with
              | none => rw [hrd, hpt] at hex; cases hex
              | some ty_pl =>
                rw [hrd, hpt] at hex; dsimp only at hex
                have hexEq := tebBoolIte_some_eq hex
                cases hexEq
                refine ITreeRel.bind (extractPlaceExprITree?_congr ctx P hp hagree) fun e₁ e₂ h1 => ?_
                dsimp only
                rw [evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω'
                  (fun s t ht' => h1.2.2 s t (.inl ht')) 32 v_raw.stripLoans _
                  (fun s t ht' => h1.2.2 s t (.inl (tebReadTarget_read?_hasTypedSym htg hrd (tebValHasTypedSym_stripLoans ht'))))]
                cases evalSymValFn? krate opaqueAdts ctx Ω' e₂.vals 32 v_raw.stripLoans _ with
                | none => exact ITreeRel.ub _ _
                | some a =>
                  exact ITreeRel.pure ⟨h1.mono (fun s t hm => by rcases hm with h0 | (hP | hV); exact .inl h0; exact .inr hP; simp [tebValHasTypedSym] at hV), rfl⟩
          · simp [htg] at hex
      · simp [hbnd] at hex

theorem extractRvalUnaryITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {unop : UnOp} {op : Operand} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hex : extractRvalUnaryITree? krate opaqueAdts ctx Ω unop op destTy? = some (v, ⟨τ, Ω', it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  cases unop with
  | Cast kind =>
    dsimp only [extractRvalUnaryITree?] at hex
    cases hbx : extractBoxPlaceAndTy? krate ctx.aliasFuel op with
    | some bp =>
      rcases bp with ⟨_, boxSp, innerTy⟩; rw [hbx] at hex; dsimp only at hex
      split at hex <;> try contradiction
      split at hex <;> try contradiction
      cases hres : resolvePlace? Ω boxSp 16 with
      | none => rw [hres] at hex; cases hex
      | some h_box =>
        rw [hres] at hex; dsimp only at hex
        cases hrd : h_box.read? Ω <;> rw [hrd] at hex <;> try contradiction
        rename_i vb; cases vb <;> try contradiction
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, hsig⟩; cases hsig
        exact ITreeRel.pure ⟨hagree.mono (fun s t hm => by rcases hm with h0 | (hP | hV); exact .inl h0; exact .inr hP; simp [tebValHasTypedSym] at hV), rfl⟩
    | none =>
      rw [hbx] at hex; dsimp only at hex
      cases kind with
      | Unsize _ _ _ =>
        cases ho : extractOperandITree? krate opaqueAdts ctx Ω op with
        | none => rw [ho] at hex; cases hex
        | some p =>
          rcases p with ⟨vo, ⟨τo, Ω₁, it_op⟩⟩; rw [ho] at hex; dsimp only at hex
          cases vo with
          | borrowShr ℓ_v v_inner =>
            cases v_inner <;> try contradiction
            cases τo <;> try contradiction
            rename_i _ innerTy rk_o
            cases innerTy <;> try contradiction
            cases rk_o with
            | Shared =>
              dsimp only at hex; split at hex <;> try contradiction
              simp only [Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, hsig⟩; cases hsig
              refine ITreeRel.bind (extractOperandITree?_congr ctx P ho hagree) fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
              subst ha
              exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
                rcases hm with h0 | (hP | hV); exact .inl h0; exact .inr (.inl hP); exact .inr (.inr (by simp [tebValHasTypedSym] at hV))), rfl⟩
            | Mut => contradiction
          | borrowMut ℓ_v v_inner =>
            cases v_inner <;> try contradiction
            cases τo <;> try contradiction
            rename_i _ innerTy rk_o
            cases innerTy <;> try contradiction
            cases rk_o with
            | Mut =>
              dsimp only at hex; split at hex <;> try contradiction
              simp only [Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, hsig⟩; cases hsig
              refine ITreeRel.bind (extractOperandITree?_congr ctx P ho hagree) fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
              subst ha
              exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
                rcases hm with h0 | (hP | hV); exact .inl h0; exact .inr (.inl hP); exact .inr (.inr (by simpa [tebValHasTypedSym] using hV))), rfl⟩
            | Shared => contradiction
          | _ => contradiction
      | Scalar s_out =>
        cases ho : extractOperandITree? krate opaqueAdts ctx Ω op with
        | none => rw [ho] at hex; cases hex
        | some p =>
          rcases p with ⟨vo, ⟨τo, Ω₁, it_op⟩⟩; rw [ho] at hex; dsimp only at hex
          cases τo <;> try contradiction
          simp only [Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, hsig⟩; cases hsig
          refine ITreeRel.bind (extractOperandITree?_congr ctx P ho hagree) fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
          subst ha
          dsimp only
          cases carrierToScalarVal? ctx _ a₁ with
          | none => exact ITreeRel.ub _ _
          | some sv_in =>
            refine ITreeRel.bind (ITreeRel.refl_eq _) fun sv₁ sv₂ hsv => ?_
            subst hsv
            cases scalarValToCarrier? ctx s_out sv₁ with
            | none => exact ITreeRel.ub _ _
            | some a_out =>
              refine ITreeRel.pure ⟨⟨h1.1, h1.2.1, (h1.2.2.insert Ω'.freshSym (.scalar s_out) a_out).mono fun s t hm => ?_⟩, rfl⟩
              rcases hm with hst | (hP | hnew)
              · exact .inl (.inl hst)
              · exact .inl (.inr (.inl hP))
              · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
                exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
      | _ => simp at hex
  | Not | Neg _ =>
    dsimp only [extractRvalUnaryITree?] at hex
    cases ho : extractOperandITree? krate opaqueAdts ctx Ω op with
    | none => rw [ho] at hex; cases hex
    | some p =>
      rcases p with ⟨vo, ⟨τo, Ω₁, it_op⟩⟩; rw [ho] at hex
      cases τo <;> try contradiction
      rename_i s_in
      simp only [Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, hsig⟩; cases hsig
      refine ITreeRel.bind (extractOperandITree?_congr ctx P ho hagree) fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
      subst ha; dsimp only
      cases carrierToScalarVal? ctx s_in a₁ with
      | none => exact ITreeRel.ub _ _
      | some sv_in =>
        refine ITreeRel.bind (ITreeRel.refl_eq _) fun sv₁ sv₂ hsv => ?_
        subst hsv
        cases scalarValToCarrier? ctx s_in sv₁ with
        | none => exact ITreeRel.ub _ _
        | some a_out =>
          refine ITreeRel.pure ⟨⟨h1.1, h1.2.1, (h1.2.2.insert Ω'.freshSym (.scalar s_in) a_out).mono fun s t hm => ?_⟩, rfl⟩
          rcases hm with hst | (hP | hnew)
          · exact .inl (.inl hst)
          · exact .inl (.inr (.inl hP))
          · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
            exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
  | _ => simp [extractRvalUnaryITree?] at hex

theorem extractRvalBinaryITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {binop : BinOp} {lhs rhs : Operand} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hex : extractRvalBinaryITree? krate opaqueAdts ctx Ω binop lhs rhs destTy? = some (v, ⟨τ, Ω', it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  dsimp only [extractRvalBinaryITree?] at hex
  by_cases hoff : binop == .Offset
  · simp [hoff] at hex
  · simp only [hoff, Bool.false_eq_true, ↓reduceIte] at hex
    by_cases hchk : (binop == .AddChecked || binop == .SubChecked || binop == .MulChecked) = true
    · simp only [hchk, ↓reduceIte] at hex
      cases hl : extractOperandITree? krate opaqueAdts ctx Ω lhs with
      | none => rw [hl] at hex; cases hex
      | some pl =>
        rcases pl with ⟨vl, ⟨τl, Ω₁, it_l⟩⟩; rw [hl] at hex
        cases τl <;> try cases hex
        rename_i scl; cases scl <;> try cases hex
        rename_i ity; dsimp only at hex
        cases hr : extractOperandITree? krate opaqueAdts ctx Ω₁ rhs with
        | none => rw [hr] at hex; cases hex
        | some pr =>
          rcases pr with ⟨vr, ⟨τr, Ω₂, it_r⟩⟩; rw [hr] at hex
          cases τr <;> try cases hex
          rename_i scr; cases scr <;> try cases hex
          rename_i ity'; dsimp only at hex
          split at hex <;> try contradiction
          rename_i heq; subst heq
          simp only [Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, hsig⟩; cases hsig
          refine ITreeRel.bind (extractOperandITree?_congr ctx P hl hagree) fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha1, _⟩ => ?_
          subst ha1
          have h1' := h1.mono (fun s t hm => by rcases hm with hst | hP; exact .inl hst; exact .inr (.inl hP))
          refine ITreeRel.bind (extractOperandITree?_congr ctx P hr h1') fun ⟨e₁', a₁'⟩ ⟨e₂', a₂'⟩ ⟨h2, ha2, _⟩ => ?_
          subst ha2; dsimp only
          cases carrierToScalarVal? ctx (.Integer ity) a₁ <;> cases carrierToScalarVal? ctx (.Integer ity) a₁' <;>
            dsimp only <;> try exact ITreeRel.ub _ _
          refine ITreeRel.bind (ITreeRel.refl_eq _) fun sv₁ sv₂ hsv => ?_
          subst hsv
          cases sv₁ with
          | intWithOverflow _ val ov =>
            dsimp only
            cases scalarValToCarrier? ctx (.Integer ity) val.toScalarVal with
            | none => exact ITreeRel.ub _ _
            | some a_v =>
              refine ITreeRel.pure ⟨⟨h2.1, h2.2.1, ((h2.2.2.insert Ω'.freshSym (.scalar (.Integer ity)) a_v).insert
                (Ω'.freshSym + 1) (.scalar .Bool) (cast ctx.carrier_bool.symm ov)).mono fun s t hm => ?_⟩, rfl⟩
              rcases hm with hst | (hP | hnew)
              · exact .inl (.inl (.inl hst))
              · exact .inl (.inl (.inr (.inl hP)))
              · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnew
                rcases hnew with ⟨w, hw, hwt⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hwt
                  exact .inl (.inr ⟨hwt.1.symm, hwt.2.symm⟩)
                · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hwt
                  exact .inr ⟨hwt.1.symm, hwt.2.symm⟩
          | _ => exact ITreeRel.ub _ _
    · have hchkF : (binop == .AddChecked || binop == .SubChecked || binop == .MulChecked) = false :=
        Bool.eq_false_iff.mpr hchk
      simp only [hchkF, Bool.false_eq_true, ↓reduceIte] at hex
      cases hl : extractOperandITree? krate opaqueAdts ctx Ω lhs with
      | none => rw [hl] at hex; cases hex
      | some pl =>
        rcases pl with ⟨vl, ⟨τl, Ω₁, it_l⟩⟩; rw [hl] at hex
        cases τl with
        | scalar s_l =>
          dsimp only at hex
          cases hr : extractOperandITree? krate opaqueAdts ctx Ω₁ rhs with
          | none => rw [hr] at hex; cases hex
          | some pr =>
            rcases pr with ⟨vr, ⟨τr, Ω₂, it_r⟩⟩; rw [hr] at hex
            cases τr with
            | scalar s_r =>
              dsimp only at hex
              simp only [Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, hsig⟩; cases hsig
              refine ITreeRel.bind (extractOperandITree?_congr ctx P hl hagree) fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha1, _⟩ => ?_
              subst ha1
              have h1' := h1.mono (fun s t hm => by rcases hm with hst | hP; exact .inl hst; exact .inr (.inl hP))
              refine ITreeRel.bind (extractOperandITree?_congr ctx P hr h1') fun ⟨e₁', a₁'⟩ ⟨e₂', a₂'⟩ ⟨h2, ha2, _⟩ => ?_
              subst ha2; dsimp only
              cases carrierToScalarVal? ctx s_l a₁ <;> cases carrierToScalarVal? ctx s_r a₁' <;>
                dsimp only <;> try exact ITreeRel.ub _ _
              refine ITreeRel.bind (ITreeRel.refl_eq _) fun sv₁ sv₂ hsv => ?_
              subst hsv
              cases scalarValToCarrier? ctx _ sv₁ with
              | none => exact ITreeRel.ub _ _
              | some a_out =>
                refine ITreeRel.pure ⟨⟨h2.1, h2.2.1, (h2.2.2.insert Ω'.freshSym (.scalar _) a_out).mono fun s t hm => ?_⟩, rfl⟩
                rcases hm with hst | (hP | hnew)
                · exact .inl (.inl hst)
                · exact .inl (.inr (.inl hP))
                · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
                  exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
            | _ => dsimp only at hex; cases hex
        | _ => dsimp only at hex; cases hex

theorem extractRvalAggITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {kind : AggregateKind} {ops : List Operand} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hex : extractRvalAggITree? krate opaqueAdts ctx Ω kind ops destTy? = some (v, ⟨τ, Ω', it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  cases kind with
  | Adt tref vid? fn? =>
    cases fn? with
    | some _ => simp [extractRvalAggITree?] at hex
    | none =>
      cases vid? with
      | none =>
        dsimp only [extractRvalAggITree?] at hex
        cases hbi : tref.builtin with
        | some bi =>
          cases bi with
          | Tuple _ =>
            rw [hbi] at hex; dsimp only at hex
            cases destTy? with
            | none => cases hex
            | some dt =>
              cases dt with
              | tuple τs =>
                dsimp only at hex; rw [Option.map_eq_some_iff] at hex
                rcases hex with ⟨⟨vs, Ω₁, it_ops⟩, hops, hEq⟩
                injection hEq with hv hsig; subst hv; cases hsig
                refine ITreeRel.bind (extractOperandsITree?_congr ctx ops τs Ω Ω₁ vs P hops hagree)
                  fun ⟨e₁, tup₁⟩ ⟨e₂, tup₂⟩ ⟨h1, htup⟩ => ?_
                subst htup
                exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
                  rcases hm with h0 | (hP | hV)
                  · exact .inl h0
                  · exact .inr (.inl hP)
                  · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hV
                    obtain ⟨w, hw, hwt⟩ := hV; exact .inr (.inr ⟨w, hw, hwt⟩)), rfl⟩
              | _ => cases hex
          | _ => rw [hbi] at hex; cases hex
        | none =>
          rw [hbi] at hex; dsimp only at hex
          split at hex <;> try contradiction
          cases hty : (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map
              (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
          | none => rw [hty] at hex; cases hex
          | some tyA =>
            rw [hty] at hex; cases tyA <;> try cases hex
            rename_i tid rs ts cs trs
            dsimp only at hex; split at hex <;> try contradiction
            cases hsf : structAdtFields? krate opaqueAdts tid rs ts cs trs ctx.aliasFuel with
            | none => rw [hsf] at hex; cases hex
            | some p =>
              rcases p with ⟨var?, fieldTys⟩; cases var? with
              | some _ => rw [hsf] at hex; cases hex
              | none =>
                rw [hsf] at hex; dsimp only at hex
                rw [Option.map_eq_some_iff] at hex
                rcases hex with ⟨⟨vs, Ω₁, it_ops⟩, hops, hEq⟩
                injection hEq with hv hsig; subst hv; cases hsig
                refine ITreeRel.bind (extractOperandsITree?_congr ctx ops fieldTys Ω Ω₁ vs P hops hagree)
                  fun ⟨e₁, tup₁⟩ ⟨e₂, tup₂⟩ ⟨h1, htup⟩ => ?_
                subst htup; dsimp only
                cases ctx.adtCodec.packStruct? tid rs ts cs trs fieldTys tup₁ with
                | none => exact ITreeRel.ub _ _
                | some a =>
                  exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
                    rcases hm with h0 | (hP | hV)
                    · exact .inl h0
                    · exact .inr (.inl hP)
                    · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hV
                      obtain ⟨w, hw, hwt⟩ := hV; exact .inr (.inr ⟨w, hw, hwt⟩)), rfl⟩
      | some vid =>
        dsimp only [extractRvalAggITree?] at hex
        split at hex <;> try contradiction
        cases hty : (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map
            (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
        | none => rw [hty] at hex; cases hex
        | some tyA =>
          rw [hty] at hex; cases tyA <;> try cases hex
          rename_i tid rs ts cs trs
          dsimp only at hex; split at hex <;> try contradiction
          cases hef : enumAdtVariantFields? krate opaqueAdts tid rs ts cs trs vid none ctx.aliasFuel with
          | none => rw [hef] at hex; cases hex
          | some p =>
            rcases p with ⟨vd, fieldTys⟩
            rw [hef] at hex; dsimp only at hex
            rw [Option.map_eq_some_iff] at hex
            rcases hex with ⟨⟨vs, Ω₁, it_ops⟩, hops, hEq⟩
            injection hEq with hv hsig; subst hv; cases hsig
            refine ITreeRel.bind (extractOperandsITree?_congr ctx ops fieldTys Ω Ω₁ vs P hops hagree)
              fun ⟨e₁, tup₁⟩ ⟨e₂, tup₂⟩ ⟨h1, htup⟩ => ?_
            subst htup; dsimp only
            cases ctx.adtCodec.packVariant? tid rs ts cs trs vid fieldTys tup₁ with
            | none => exact ITreeRel.ub _ _
            | some a =>
              exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
                rcases hm with h0 | (hP | hV)
                · exact .inl h0
                · exact .inr (.inl hP)
                · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hV
                  obtain ⟨w, hw, hwt⟩ := hV; exact .inr (.inr ⟨w, hw, hwt⟩)), rfl⟩
  | Array llbcElem _ =>
    dsimp only [extractRvalAggITree?] at hex
    cases hty : (SymTy.ofLLBCTy? krate ctx.aliasFuel llbcElem 0).map
        (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
    | none => rw [hty] at hex; cases hex
    | some elemTy =>
      rw [hty] at hex; dsimp only at hex
      rw [Option.map_eq_some_iff] at hex
      rcases hex with ⟨⟨vs, Ω₁, it_ops⟩, hops, hEq⟩
      injection hEq with hv hsig; subst hv; cases hsig
      refine ITreeRel.bind (extractOperandsITree?_congr ctx ops (List.replicate ops.length elemTy) Ω Ω₁ vs P hops hagree)
        fun ⟨e₁, tup₁⟩ ⟨e₂, tup₂⟩ ⟨h1, htup⟩ => ?_
      subst htup
      exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
        rcases hm with h0 | (hP | hV)
        · exact .inl h0
        · exact .inr (.inl hP)
        · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hV
          obtain ⟨w, hw, hwt⟩ := hV; exact .inr (.inr ⟨w, hw, hwt⟩)), rfl⟩
  | _ => simp [extractRvalAggITree?] at hex

theorem extractRvalDiscLenRepITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {rv : Rvalue} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hex : extractRvalDiscLenRepITree? krate opaqueAdts ctx Ω rv destTy? = some (v, ⟨τ, Ω', it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  cases rv with
  | Discriminant pl =>
    dsimp only [extractRvalDiscLenRepITree?] at hex
    cases hp : extractPlaceExprITree? krate opaqueAdts ctx Ω pl with
    | none => rw [hp] at hex; cases hex
    | some p =>
      rcases p with ⟨sp, Ω₁, it_pl⟩; rw [hp] at hex; dsimp only at hex
      split at hex <;> try contradiction
      cases hres : resolvePlaceRead? Ω₁ sp 16 with
      | none => rw [hres] at hex; cases hex
      | some t =>
        rw [hres] at hex; dsimp only at hex
        by_cases htg : t.isHoleTarget
        · simp only [htg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
          cases hrd : t.read? Ω₁ with
          | none => rw [hrd] at hex; cases hex
          | some v_raw =>
            rw [hrd] at hex; dsimp only at hex
            cases hs : v_raw.stripLoans with
            | variant tyId vid disc fs =>
              rw [hs] at hex; dsimp only at hex
              cases hpt : placeSymTy? krate ctx.aliasFuel pl with
              | none => rw [hpt] at hex; cases hex
              | some adtTy =>
                rw [hpt] at hex; dsimp only at hex; split at hex <;> try contradiction
                rw [Option.map_eq_some_iff] at hex
                rcases hex with ⟨a_d, _, hEq⟩
                injection hEq with hv hsig; subst hv; cases hsig
                refine ITreeRel.bind (extractPlaceExprITree?_congr ctx P hp hagree) fun e₁ e₂ h1 => ?_
                exact ITreeRel.pure ⟨h1.mono (fun s t hm => by rcases hm with h0 | (hP | hV); exact .inl h0; exact .inr hP; simp [tebValHasTypedSym] at hV), rfl⟩
            | sym σ tyA | symB σ tyA =>
              cases tyA with
              | adt id rs ts cs trs =>
                rw [hs] at hex; dsimp only at hex; split at hex <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at hex
                rcases hex with ⟨rfl, hsig⟩; cases hsig
                refine ITreeRel.bind (extractPlaceExprITree?_congr ctx P hp hagree) fun e₁ e₂ h1 => ?_
                have hmem : tebStateHasTypedSym Ω' σ (.adt id rs ts cs trs) = true := by
                  refine tebReadTarget_read?_hasTypedSym htg hrd ?_
                  have hs' : tebValHasTypedSym σ (.adt id rs ts cs trs) v_raw.stripLoans = true := by
                    rw [hs]; simp [tebValHasTypedSym]
                  exact tebValHasTypedSym_stripLoans hs'
                dsimp only; rw [h1.2.2 σ (.adt id rs ts cs trs) (.inl hmem)]
                cases e₂.vals σ (.adt id rs ts cs trs) with
                | none => dsimp only; exact ITreeRel.ub _ _
                | some a_enum =>
                  dsimp only
                  cases ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum with
                  | none => dsimp only; exact ITreeRel.ub _ _
                  | some varRes =>
                    rcases varRes with ⟨_, disc, _⟩; dsimp only
                    cases intToIntegerCarrier? ctx _ disc with
                    | none => dsimp only; exact ITreeRel.ub _ _
                    | some a_d =>
                      dsimp only
                      refine ITreeRel.pure ⟨⟨h1.1, h1.2.1, (h1.2.2.insert Ω'.freshSym (.scalar (.Integer _)) a_d).mono fun s t hm => ?_⟩, rfl⟩
                      rcases hm with hst | (hP | hnew)
                      · exact .inl (.inl hst)
                      · exact .inl (.inr hP)
                      · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
                        exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
              | _ => rw [hs] at hex; cases hex
            | _ => rw [hs] at hex; cases hex
        · simp [htg] at hex
  | Len pl _ _ =>
    dsimp only [extractRvalDiscLenRepITree?] at hex
    cases hp : extractPlaceExprITree? krate opaqueAdts ctx Ω pl with
    | none => rw [hp] at hex; cases hex
    | some p =>
      rcases p with ⟨sp, Ω₁, it_pl⟩; rw [hp] at hex; dsimp only at hex
      obtain ⟨_, hex⟩ := teb_ite_none_some hex (by simp)
      cases hres : resolvePlaceRead? Ω₁ sp 16 with
      | none => rw [hres] at hex; cases hex
      | some t =>
        rw [hres] at hex; dsimp only at hex
        by_cases htg : t.isHoleTarget
        · simp only [htg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
          cases hrd : t.read? Ω₁ <;> cases hpt : placeSymTy? krate ctx.aliasFuel pl <;>
            rw [hrd, hpt] at hex <;> try cases hex
          rename_i v_raw ty_pl
          cases ty_pl with
          | array elemTy len =>
            dsimp only at hex; split at hex <;> try contradiction
            simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, hsig⟩; cases hsig
            refine ITreeRel.bind (extractPlaceExprITree?_congr ctx P hp hagree) fun e₁ e₂ h1 => ?_
            refine ITreeRel.bind (ITreeRel.refl_eq _) fun a₁ a₂ ha => ?_
            subst ha
            exact ITreeRel.pure ⟨h1.mono (fun s t hm => by rcases hm with h0 | (hP | hV); exact .inl h0; exact .inr hP; simp [tebValHasTypedSym] at hV), rfl⟩
          | slice elemTy =>
            dsimp only at hex; split at hex <;> try contradiction
            simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, hsig⟩; cases hsig
            refine ITreeRel.bind (extractPlaceExprITree?_congr ctx P hp hagree) fun e₁ e₂ h1 => ?_
            have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω'
              (fun s t ht' => h1.2.2 s t (.inl ht')) 32 v_raw.stripLoans (.slice elemTy)
              (fun s t ht' => h1.2.2 s t (.inl (tebReadTarget_read?_hasTypedSym htg hrd (tebValHasTypedSym_stripLoans ht'))))
            dsimp only; rw [hev]
            cases evalSymValFn? krate opaqueAdts ctx Ω' e₂.vals 32 v_raw.stripLoans (.slice elemTy) with
            | none => exact ITreeRel.ub _ _
            | some a =>
              refine ITreeRel.bind (ITreeRel.refl_eq _) fun a₁ a₂ ha => ?_
              subst ha
              refine ITreeRel.pure ⟨⟨h1.1, h1.2.1, (h1.2.2.insert Ω'.freshSym (.scalar (.Integer (.Unsigned .Usize))) a₁).mono fun s t hm => ?_⟩, rfl⟩
              rcases hm with hst | (hP | hnew)
              · exact .inl (.inl hst)
              · exact .inl (.inr hP)
              · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
                exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
          | _ => cases hex
        · simp [htg] at hex
  | Repeat op _ cnt =>
    dsimp only [extractRvalDiscLenRepITree?] at hex
    cases hcnt : constNatVal? cnt with
    | none => rw [hcnt] at hex; cases hex
    | some n =>
      rw [hcnt] at hex; dsimp only at hex
      cases ho : extractOperandITree? krate opaqueAdts ctx Ω op with
      | none => rw [ho] at hex; cases hex
      | some p =>
        rcases p with ⟨v₀, ⟨elemTy, Ω₁, it_op⟩⟩; rw [ho] at hex; dsimp only at hex
        by_cases hn1 : n ≤ 1
        · simp only [hn1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, hsig⟩; cases hsig
          refine ITreeRel.bind (extractOperandITree?_congr ctx P ho hagree) fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
          subst ha
          exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
            rcases hm with h0 | (hP | hV)
            · exact .inl h0
            · exact .inr (.inl hP)
            · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hV
              rcases hV with ⟨f, hf, hft⟩
              have := List.eq_of_mem_replicate hf; subst this
              exact .inr (.inr hft)), rfl⟩
        · simp only [hn1, ↓reduceIte] at hex
          obtain ⟨_, hex⟩ := teb_ite_some hex
          rw [Option.map_eq_some_iff] at hex
          rcases hex with ⟨⟨vs, ns, n'⟩, href, hEq⟩
          injection hEq with hv hsig; subst hv; cases hsig
          refine ITreeRel.bind (extractOperandITree?_congr ctx P ho hagree) fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, hsom⟩ => ?_
          subst ha
          have hcongr := tebApplyCopyUpd_congr ctx (fun s t => tebStateHasTypedSym Ω' s t = true ∨ P s t ∨ tebValHasTypedSym s t v₀ = true)
            (.array elemTy (List.replicate n v₀)) (.array elemTy vs) Ω'.freshSym n' ns
            (by dsimp only [dagPrep_refreshCopyVal?]; rw [href]; rfl)
            h1.2.2
            (fun s t ht => by
              simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at ht
              rcases ht with ⟨f, hf, hft⟩; rw [List.eq_of_mem_replicate hf] at hft
              exact .inr (.inr hft))
            (fun s t ht => by
              simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at ht
              rcases ht with ⟨f, hf, hft⟩; rw [List.eq_of_mem_replicate hf] at hft
              exact hsom s t hft)
          have hupdEq : tebApplyCopyUpd ctx Ω'.freshSym (.array elemTy (List.replicate n v₀)) =
              tebApplyCopyUpd.tebApplyCopyUpdList ctx Ω'.freshSym (List.replicate n v₀) := rfl
          rw [hupdEq] at hcongr
          refine ITreeRel.pure ⟨⟨h1.1, h1.2.1, hcongr.mono fun s t ht => ?_⟩, rfl⟩
          rcases ht with hst | (hP | hVnew)
          · exact .inl (.inl hst)
          · exact .inl (.inr (.inl hP))
          · exact .inr hVnew
  | _ => dsimp only [extractRvalDiscLenRepITree?] at hex; cases hex

theorem extractRvalITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {rv : Rvalue} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hex : extractRvalITree? krate opaqueAdts ctx Ω rv destTy? = some (v, ⟨τ, Ω', it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  cases rv with
  | Use op _ =>
    exact ITreeRel.mono (fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h, ha, _⟩ => ⟨h, ha⟩)
      (extractOperandITree?_congr ctx P hex hagree)
  | Ref pl bk => exact extractRvalRefITree?_congr ctx P hex hagree
  | UnaryOp unop op => exact extractRvalUnaryITree?_congr ctx P hex hagree
  | BinaryOp binop lhs rhs => exact extractRvalBinaryITree?_congr ctx P hex hagree
  | Aggregate kind ops => exact extractRvalAggITree?_congr ctx P hex hagree
  | Discriminant _ | Len _ _ _ | Repeat _ _ _ =>
    dsimp only [extractRvalITree?] at hex
    exact extractRvalDiscLenRepITree?_congr ctx P hex hagree
  | RawPtr _ _ | NullaryOp _ _ | ShallowInitBox _ _ | Unsupported =>
    simp [extractRvalITree?] at hex

end PlaceOperandRvalCongruence

end Aeneas.Elab
