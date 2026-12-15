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
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg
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

private theorem tebValHasTypedSym_imp_containsSym {σ : SymId} {τ : SymTy} :
    ∀ {v : SymVal}, tebValHasTypedSym σ τ v = true → v.containsSym σ = true := by
  intro v; induction v using SymVal.ind with
  | sym σ' τ' | symB σ' τ' =>
    intro h; simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at h
    simp [SymVal.containsSym, h.1]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    intro h; simp only [tebValHasTypedSym] at h; simpa [SymVal.containsSym] using ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    intro h
    simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    rcases h with ⟨f, hf, hft⟩
    rw [SymVal.containsSym.eq_def]; dsimp only
    exact List.any_eq_true.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, ih f hf hft⟩
  | _ => intro h; simp [tebValHasTypedSym] at h

private theorem tebFoldl_insertBack_vals_backs_origins {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {α : Type _} (xs : List α)
    (step : SymExecEnv ctx → α → SymExecEnv ctx)
    (hstep : ∀ (a₁ a₂ : SymExecEnv ctx) (x : α),
      a₁.backs = a₂.backs → a₁.innerOrigin = a₂.innerOrigin → a₁.usedOrigins = a₂.usedOrigins →
      (step a₁ x).backs = (step a₂ x).backs ∧
      (step a₁ x).innerOrigin = (step a₂ x).innerOrigin ∧
      (step a₁ x).usedOrigins = (step a₂ x).usedOrigins ∧
      (step a₁ x).vals = a₁.vals ∧
      (step a₂ x).vals = a₂.vals)
    {e₁ e₂ : SymExecEnv ctx} (hb : e₁.backs = e₂.backs)
    (hi : e₁.innerOrigin = e₂.innerOrigin) (hu : e₁.usedOrigins = e₂.usedOrigins) :
    (xs.foldl step e₁).backs = (xs.foldl step e₂).backs ∧
    (xs.foldl step e₁).innerOrigin = (xs.foldl step e₂).innerOrigin ∧
    (xs.foldl step e₁).usedOrigins = (xs.foldl step e₂).usedOrigins ∧
    (xs.foldl step e₁).vals = e₁.vals ∧
    (xs.foldl step e₂).vals = e₂.vals := by
  induction xs generalizing e₁ e₂ with
  | nil => exact ⟨hb, hi, hu, rfl, rfl⟩
  | cons x xs ih =>
    dsimp only [List.foldl_cons]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hstep e₁ e₂ x hb hi hu
    have ih' := ih h1 h2 h3
    exact ⟨ih'.1, ih'.2.1, ih'.2.2.1, ih'.2.2.2.1.trans h4, ih'.2.2.2.2.trans h5⟩

private theorem tebAliasInnerLoan_agree {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {e₁ e₂ : SymExecEnv ctx} (ℓ_new ℓ₀ : LLBC.Loan)
    (hb : e₁.backs = e₂.backs) (hi : e₁.innerOrigin = e₂.innerOrigin) (hu : e₁.usedOrigins = e₂.usedOrigins) :
    (e₁.aliasInnerLoan ℓ_new ℓ₀).backs = (e₂.aliasInnerLoan ℓ_new ℓ₀).backs ∧
    (e₁.aliasInnerLoan ℓ_new ℓ₀).innerOrigin = (e₂.aliasInnerLoan ℓ_new ℓ₀).innerOrigin ∧
    (e₁.aliasInnerLoan ℓ_new ℓ₀).usedOrigins = (e₂.aliasInnerLoan ℓ_new ℓ₀).usedOrigins ∧
    (e₁.aliasInnerLoan ℓ_new ℓ₀).vals = e₁.vals ∧
    (e₂.aliasInnerLoan ℓ_new ℓ₀).vals = e₂.vals := by
  dsimp only [SymExecEnv.aliasInnerLoan]
  rw [hb, hi, hu]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem tebMintFreshLoan_agree' {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {e₁ e₂ : SymExecEnv ctx} (used : List LLBC.Loan) (ℓ : LLBC.Loan)
    (hb : e₁.backs = e₂.backs) (hi : e₁.innerOrigin = e₂.innerOrigin) (hu : e₁.usedOrigins = e₂.usedOrigins) :
    (e₁.mintFreshLoan used ℓ).backs = (e₂.mintFreshLoan used ℓ).backs ∧
    (e₁.mintFreshLoan used ℓ).innerOrigin = (e₂.mintFreshLoan used ℓ).innerOrigin ∧
    (e₁.mintFreshLoan used ℓ).usedOrigins = (e₂.mintFreshLoan used ℓ).usedOrigins ∧
    (e₁.mintFreshLoan used ℓ).vals = e₁.vals ∧
    (e₂.mintFreshLoan used ℓ).vals = e₂.vals := by
  dsimp only [SymExecEnv.mintFreshLoan]
  simp only [hb, hi, hu]
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem tebRenameLoanKey_agree {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {e₁ e₂ : SymExecEnv ctx} (live : List LLBC.Loan) (ℓ_new ℓ_old : LLBC.Loan)
    (hb : e₁.backs = e₂.backs) (hi : e₁.innerOrigin = e₂.innerOrigin) (hu : e₁.usedOrigins = e₂.usedOrigins) :
    (e₁.renameLoanKey live ℓ_new ℓ_old).backs = (e₂.renameLoanKey live ℓ_new ℓ_old).backs ∧
    (e₁.renameLoanKey live ℓ_new ℓ_old).innerOrigin = (e₂.renameLoanKey live ℓ_new ℓ_old).innerOrigin ∧
    (e₁.renameLoanKey live ℓ_new ℓ_old).usedOrigins = (e₂.renameLoanKey live ℓ_new ℓ_old).usedOrigins ∧
    (e₁.renameLoanKey live ℓ_new ℓ_old).vals = e₁.vals ∧
    (e₂.renameLoanKey live ℓ_new ℓ_old).vals = e₂.vals := by
  dsimp only [SymExecEnv.renameLoanKey]
  split
  · exact ⟨hb, hi, hu, rfl, rfl⟩
  · simp only [hi]
    split
    · exact ⟨by funext id m; dsimp only; rw [hb], rfl, hu, rfl, rfl⟩
    · have hm := tebMintFreshLoan_agree' live ℓ_new hb hi hu
      exact ⟨by funext id m; dsimp only; rw [hm.1], by funext ℓ; dsimp only; rw [hm.2.1], by dsimp only; rw [hm.2.2.1],
        hm.2.2.2.1, hm.2.2.2.2⟩

private theorem tebExtractToAbsBackSyncAux?_rem {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {Ω : SymState} :
    ∀ (fuel : Nat) (v : SymVal) (As rest : List RegionAbs) {forbiddenIds : List AbsId}
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
      extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v As forbiddenIds = some (rest, xf) →
      dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel v (As.map RegionAbs.entries) =
        some (rest.map RegionAbs.entries)
  | 0, _, _, _, _, _, hex => by simp [extractToAbsBackSyncAux?] at hex
  | fuel' + 1, v, As, rest, forbiddenIds, xf, hex => by
    cases v with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ | borrowFake _ =>
      simp only [extractToAbsBackSyncAux?, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, _⟩; rfl
    | borrowRes _ _ => simp [extractToAbsBackSyncAux?] at hex
    | loanShr _ snap =>
      dsimp only [extractToAbsBackSyncAux?] at hex; split at hex <;> try contradiction
      cases As with
      | nil => cases hex
      | cons _ _ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, _⟩
        simp [dagPrep_toAbsBackSyncRem?, *]
    | borrowShr _ _ | loanMut _ _ | symB _ _ =>
      cases As with
      | nil => simp [extractToAbsBackSyncAux?] at hex
      | cons _ _ =>
        simp only [extractToAbsBackSyncAux?, Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, _⟩; rfl
    | box inner => exact tebExtractToAbsBackSyncAux?_rem ctx fuel' inner As rest hex
    | borrowMut _ inner =>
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
              rw [dagPrep_toAbsBackSyncRem?.eq_def]; dsimp only [List.map]; rw [hes]; dsimp only
              by_cases hnl : inner.hasNoLoansOrBorrows = true
              · simp only [hnl, ↓reduceIte] at hex ⊢
                split at hex <;> try contradiction
                rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, _⟩
                simp [hc]
              · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hex ⊢
                cases inner with
                | loanMut _ ty' =>
                  dsimp only at hex ⊢; split at hex <;> try contradiction
                  rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, _⟩
                  simp [hc]
                | borrowMut ℓ_in inner' =>
                  dsimp only at hex ⊢
                  split at hex <;> try contradiction
                  rw [‹ty.stripPatterns = _›]; dsimp only
                  split at hex <;> try contradiction
                  rename_i hcond; simp only [hcond, ↓reduceIte] at hex ⊢
                  let tmpId := ((Ω.abs.map RegionAbs.id ++ forbiddenIds).foldl max A.id) + 1
                  cases hsub : extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' (.borrowMut ℓ_in inner')
                      [{ id := tmpId, regions := A.regions, entries := _ }] (A.id :: forbiddenIds) with
                  | none => rw [hsub] at hex; cases hex
                  | some p =>
                    rcases p with ⟨rem, xf_in⟩; rw [hsub] at hex
                    cases rem with
                    | cons _ _ => cases hex
                    | nil =>
                      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, _⟩
                      have hrem := tebExtractToAbsBackSyncAux?_rem ctx fuel' (.borrowMut ℓ_in inner')
                        [{ id := tmpId, regions := A.regions, entries := _ }] [] hsub
                      dsimp only [List.map] at hrem; rw [hrem]
                | _ => simp at hex
            | _ => simp [extractToAbsBackSyncAux?, hes] at hex
          | _ => simp [extractToAbsBackSyncAux?, hes] at hex
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      dsimp only [extractToAbsBackSyncAux?] at hex
      dsimp only [dagPrep_toAbsBackSyncRem?]
      suffices hlist : ∀ (xs : List SymVal) (As₀ rest₀ : List RegionAbs) (fids : List AbsId)
          {xf₀ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
          extractToAbsBackSyncAux?.extractToAbsBackSyncListAux? krate opaqueAdts ctx Ω fuel' xs As₀ fids = some (rest₀, xf₀) →
          xs.foldlM (fun acc f => dagPrep_toAbsBackSyncRem? krate opaqueAdts Ω ctx.aliasFuel fuel' f acc)
            (As₀.map RegionAbs.entries) = some (rest₀.map RegionAbs.entries) from
        hlist fs As rest forbiddenIds hex
      intro xs; induction xs with
      | nil =>
        intro As₀ rest₀ _ xf₀ h₁
        simp only [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?, Option.some.injEq, Prod.mk.injEq] at h₁
        rcases h₁ with ⟨rfl, _⟩; rfl
      | cons x xs' ihL =>
        intro As₀ rest₀ fids xf₀ h₁
        dsimp only [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?] at h₁
        cases hx : extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' x As₀ fids with
        | none => rw [hx] at h₁; cases h₁
        | some p₁ =>
          rcases p₁ with ⟨As₁, xf₁⟩
          rw [hx, Option.map_eq_some_iff] at h₁
          rcases h₁ with ⟨⟨As₂, xf₂⟩, htl, hEq⟩
          injection hEq with hr₁ _; subst hr₁
          have hx_rem := tebExtractToAbsBackSyncAux?_rem ctx fuel' x As₀ As₁ hx
          simp only [List.foldlM_cons, hx_rem, bind, Option.bind_some]
          exact ihL As₁ As₂ _ htl

theorem extractToAbsBackSyncAux?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) {Ω : SymState} :
    ∀ (fuel : Nat) (v : SymVal) (As rest : List RegionAbs) {forbiddenIds : List AbsId}
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {env₁ env₂ : SymExecEnv ctx},
      tebToAbsBackSyncAgreeOk krate opaqueAdts ctx.aliasFuel Ω fuel v (As.map RegionAbs.entries) = true →
      extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel v As forbiddenIds = some (rest, xf) →
      env₁.backs = env₂.backs → env₁.innerOrigin = env₂.innerOrigin → env₁.usedOrigins = env₂.usedOrigins →
      EnvValsAgreePred (fun σ τ => tebStateHasTypedSym Ω σ τ = true) env₁.vals env₂.vals →
      (∀ σ τ, tebValHasTypedSym σ τ v = true → tebStateHasTypedSym Ω σ τ = true) →
      ITreeRel (fun e₁ e₂ => e₁.backs = e₂.backs ∧ e₁.innerOrigin = e₂.innerOrigin ∧
        e₁.usedOrigins = e₂.usedOrigins ∧ e₁.vals = env₁.vals ∧ e₂.vals = env₂.vals) (xf env₁) (xf env₂)
  | 0, _, _, _, _, _, _, _, _, hex, _, _, _, _, _ => by simp [extractToAbsBackSyncAux?] at hex
  | fuel' + 1, v, As, rest, forbiddenIds, xf, env₁, env₂, hagreeOk, hex, hb, hi, hu, hv, htv => by
    have hpure : ITreeRel (E := termE ⊕ₑ Eff) (fun e₁ e₂ => e₁.backs = e₂.backs ∧ e₁.innerOrigin = e₂.innerOrigin ∧
        e₁.usedOrigins = e₂.usedOrigins ∧ e₁.vals = env₁.vals ∧ e₂.vals = env₂.vals)
        (_root_.Pure.pure env₁) (_root_.Pure.pure env₂) :=
      ITreeRel.pure ⟨hb, hi, hu, rfl, rfl⟩
    cases v with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
    | bot _ | sym _ _ | ignored _ | borrowFake _ =>
      simp only [extractToAbsBackSyncAux?, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl⟩; exact hpure
    | borrowRes _ _ => simp [extractToAbsBackSyncAux?] at hex
    | loanShr _ snap =>
      dsimp only [extractToAbsBackSyncAux?] at hex; split at hex <;> try contradiction
      cases As with
      | nil => cases hex
      | cons _ _ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩; exact hpure
    | borrowShr _ _ | loanMut _ _ =>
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
          exact ITreeRel.pure ⟨by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hb], hi, hu, rfl, rfl⟩
    | box inner =>
      exact extractToAbsBackSyncAux?_congr ctx fuel' inner As rest hagreeOk hex hb hi hu hv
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
              rw [tebToAbsBackSyncAgreeOk.eq_def, ← Nat.succ_eq_add_one] at hagreeOk
              dsimp only [List.map] at hagreeOk; rw [hes] at hagreeOk; dsimp only at hagreeOk
              by_cases hnl : inner.hasNoLoansOrBorrows = true
              · simp only [hnl, ↓reduceIte] at hex hagreeOk
                split at hex <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
                have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω hv 32 inner ty hagreeOk
                  (fun σ τ ht => hv σ τ (htv σ τ (by simpa [tebValHasTypedSym] using ht)))
                dsimp only; rw [hev]
                cases evalSymValFn? krate opaqueAdts ctx Ω env₂.vals 32 inner ty with
                | none => exact ITreeRel.ub _ _
                | some a =>
                  exact ITreeRel.pure ⟨by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hb], hi, hu, rfl, rfl⟩
              · simp only [hnl, Bool.false_eq_true, ↓reduceIte] at hex hagreeOk
                cases inner with
                | loanMut ℓ_in ty' =>
                  dsimp only at hex; split at hex <;> try contradiction
                  simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
                  dsimp only
                  have hBase : ∀ (e₁ e₂ : SymExecEnv ctx),
                      e₁.backs = e₂.backs → e₁.innerOrigin = e₂.innerOrigin → e₁.usedOrigins = e₂.usedOrigins →
                      e₁.vals = env₁.vals → e₂.vals = env₂.vals →
                      ITreeRel (E := termE ⊕ₑ Eff) (fun a₁ a₂ => a₁.backs = a₂.backs ∧
                        a₁.innerOrigin = a₂.innerOrigin ∧ a₁.usedOrigins = a₂.usedOrigins ∧
                        a₁.vals = env₁.vals ∧ a₂.vals = env₂.vals)
                        (_root_.Pure.pure (e₁.insertBack A.id fun m_in =>
                          match m_in.getTyped? (.loan ℓ_in) ty with
                          | some a => _root_.Pure.pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)
                          | none => Aeneas.ITree.ub "missing ToAbs mutBorrowLoan input"))
                        (_root_.Pure.pure (e₂.insertBack A.id fun m_in =>
                          match m_in.getTyped? (.loan ℓ_in) ty with
                          | some a => _root_.Pure.pure ((SlotValMap.empty ctx).insert (.loan ℓ) ty a)
                          | none => Aeneas.ITree.ub "missing ToAbs mutBorrowLoan input")) :=
                    fun _ _ hb' hi' hu' hv1 hv2 =>
                      ITreeRel.pure ⟨by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hb'], hi', hu', hv1, hv2⟩
                  split
                  · split
                    · have ha := tebAliasInnerLoan_agree ℓ_in ℓ hb hi hu
                      exact hBase _ _ ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
                    · have hm := tebMintFreshLoan_agree' (Ω.allLoans.filter (· != ℓ_in)) ℓ_in hb hi hu
                      exact hBase _ _ hm.1 hm.2.1 hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2
                  · exact hBase _ _ hb hi hu rfl rfl
                | borrowMut ℓ_in inner' =>
                  dsimp only at hex hagreeOk
                  split at hex <;> try contradiction
                  rw [‹ty.stripPatterns = _›] at hagreeOk; dsimp only at hagreeOk
                  split at hex <;> try contradiction
                  rename_i hcond; simp only [hcond, ↓reduceIte] at hagreeOk
                  let tmpId := ((Ω.abs.map RegionAbs.id ++ forbiddenIds).foldl max A.id) + 1
                  cases hsub : extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' (.borrowMut ℓ_in inner')
                      [{ id := tmpId, regions := A.regions, entries := _ }] (A.id :: forbiddenIds) <;>
                    rw [hsub] at hex <;> try contradiction
                  rename_i p; rcases p with ⟨rem, xf_in⟩
                  cases rem with
                  | cons _ _ => cases hex
                  | nil =>
                    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
                    refine ITreeRel.bind (extractToAbsBackSyncAux?_congr ctx fuel' (.borrowMut ℓ_in inner')
                        [{ id := tmpId, regions := A.regions, entries := _ }] [] hagreeOk
                        hsub hb hi hu hv (fun σ τ ht => htv σ τ (by simpa [tebValHasTypedSym] using ht)))
                      fun e₁ e₂ ⟨hb₁, hi₁, hu₁, hv₁, hv₂⟩ => ?_
                    let step_rm := fun (e : SymExecEnv ctx) (A_i : RegionAbs) => e.removeBack A_i.id
                    have hrm : ∀ xs : List RegionAbs,
                        (xs.foldl step_rm e₁).backs = (xs.foldl step_rm e₂).backs ∧
                        (xs.foldl step_rm e₁).innerOrigin = (xs.foldl step_rm e₂).innerOrigin ∧
                        (xs.foldl step_rm e₁).usedOrigins = (xs.foldl step_rm e₂).usedOrigins ∧
                        (xs.foldl step_rm e₁).vals = e₁.vals ∧
                        (xs.foldl step_rm e₂).vals = e₂.vals := fun xs =>
                      tebFoldl_insertBack_vals_backs_origins xs step_rm
                        (fun a₁ a₂ A_i hb' hi' hu' =>
                          ⟨by funext k'; dsimp only [step_rm, SymExecEnv.removeBack, SymExecEnv.insertBack]; split <;> simp [hb'],
                           hi', hu', rfl, rfl⟩)
                        hb₁ hi₁ hu₁
                    refine ITreeRel.pure ⟨?_, (hrm _).2.1, (hrm _).2.2.1, (hrm _).2.2.2.1.trans hv₁, (hrm _).2.2.2.2.trans hv₂⟩
                    funext k; dsimp only [SymExecEnv.insertBack]; split
                    · funext m_in; dsimp only [List.foldl]; rw [hb₁]
                    · exact congrFun (hrm _).1 k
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
      dsimp only [tebToAbsBackSyncAgreeOk] at hagreeOk
      clear htv
      suffices hlist : ∀ (xs : List SymVal) (As₀ rest₀ : List RegionAbs) (fids : List AbsId)
          (xf₀ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
          (e₁ e₂ : SymExecEnv ctx),
          tebToAbsBackSyncAgreeOk.tebToAbsBackSyncListAgreeOk krate opaqueAdts ctx.aliasFuel Ω fuel' xs (As₀.map RegionAbs.entries) = true →
          extractToAbsBackSyncAux?.extractToAbsBackSyncListAux? krate opaqueAdts ctx Ω fuel' xs As₀ fids = some (rest₀, xf₀) →
          e₁.backs = e₂.backs → e₁.innerOrigin = e₂.innerOrigin → e₁.usedOrigins = e₂.usedOrigins →
          EnvValsAgreePred (fun σ τ => tebStateHasTypedSym Ω σ τ = true) e₁.vals e₂.vals →
          (∀ f ∈ xs, ∀ σ τ, tebValHasTypedSym σ τ f = true → tebStateHasTypedSym Ω σ τ = true) →
          ITreeRel (fun a₁ a₂ => a₁.backs = a₂.backs ∧ a₁.innerOrigin = a₂.innerOrigin ∧
            a₁.usedOrigins = a₂.usedOrigins ∧ a₁.vals = e₁.vals ∧ a₂.vals = e₂.vals) (xf₀ e₁) (xf₀ e₂) from
        hlist fs As rest forbiddenIds xf env₁ env₂ hagreeOk hex hb hi hu hv htv'
      intro xs; induction xs with
      | nil =>
        intro As₀ rest₀ _ xf₀ e₁ e₂ _ h₁ hb₀ hi₀ hu₀ _ _
        simp only [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?, Option.some.injEq, Prod.mk.injEq] at h₁
        rcases h₁ with ⟨rfl, rfl⟩; exact ITreeRel.pure ⟨hb₀, hi₀, hu₀, rfl, rfl⟩
      | cons x xs' ihL =>
        intro As₀ rest₀ fids xf₀ e₁ e₂ hokL h₁ hb₀ hi₀ hu₀ hv₀ hxvs
        dsimp only [tebToAbsBackSyncAgreeOk.tebToAbsBackSyncListAgreeOk] at hokL
        split at hokL <;> try contradiction
        rename_i hokX
        have hremEq := hokL
        dsimp only [extractToAbsBackSyncAux?.extractToAbsBackSyncListAux?] at h₁
        cases hx : extractToAbsBackSyncAux? krate opaqueAdts ctx Ω fuel' x As₀ fids with
        | none => rw [hx] at h₁; cases h₁
        | some p₁ =>
          rcases p₁ with ⟨As₁, xf₁⟩
          rw [hx, Option.map_eq_some_iff] at h₁
          rcases h₁ with ⟨⟨As₂, xf₂⟩, htl, hEq⟩
          injection hEq with hr₁ hr₂; subst hr₁; subst hr₂
          have hrem := tebExtractToAbsBackSyncAux?_rem ctx fuel' x As₀ As₁ hx
          rw [hrem] at hremEq; dsimp only at hremEq
          refine ITreeRel.bind (extractToAbsBackSyncAux?_congr ctx fuel' x As₀ As₁ hokX hx hb₀ hi₀ hu₀ hv₀ (hxvs x (.head _)))
            fun m₁ m₂ ⟨hbm, him, hum, hvm1, hvm2⟩ => ?_
          have hvm : EnvValsAgreePred (fun σ τ => tebStateHasTypedSym Ω σ τ = true) m₁.vals m₂.vals := by
            rw [hvm1, hvm2]; exact hv₀
          refine ITreeRel.mono (fun a₁ a₂ ⟨hbf, hif, huf, hvf1, hvf2⟩ =>
              ⟨hbf, hif, huf, hvf1.trans hvm1, hvf2.trans hvm2⟩)
            (ihL As₁ As₂ _ xf₂ m₁ m₂ hremEq htl hbm him hum hvm (fun g hg => hxvs g (.tail _ hg)))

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

private theorem tebComposeBacks_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {e₁ e₂ : SymExecEnv ctx}
    (hb : e₁.backs = e₂.backs) (hi : e₁.innerOrigin = e₂.innerOrigin) (hu : e₁.usedOrigins = e₂.usedOrigins)
    (a₁ a₂ a_m : AbsId) (childIds parentIds : List AbsId) (keep : BackSlotKey → Bool) :
    (e₁.composeBacks a₁ a₂ a_m childIds parentIds keep).backs =
      (e₂.composeBacks a₁ a₂ a_m childIds parentIds keep).backs ∧
    (e₁.composeBacks a₁ a₂ a_m childIds parentIds keep).innerOrigin =
      (e₂.composeBacks a₁ a₂ a_m childIds parentIds keep).innerOrigin ∧
    (e₁.composeBacks a₁ a₂ a_m childIds parentIds keep).usedOrigins =
      (e₂.composeBacks a₁ a₂ a_m childIds parentIds keep).usedOrigins ∧
    (e₁.composeBacks a₁ a₂ a_m childIds parentIds keep).vals = e₁.vals ∧
    (e₂.composeBacks a₁ a₂ a_m childIds parentIds keep).vals = e₂.vals := by
  dsimp only [SymExecEnv.composeBacks]
  have hc1 := tebFoldl_insertBack_vals_backs_origins childIds
    (fun e cid => e.preMapBack cid (SlotValMap.remapChildEdgeIn a₁ a₂ a_m cid))
    (fun x₁ x₂ cid hb' hi' hu' => ⟨by funext k; dsimp only [SymExecEnv.preMapBack, SymExecEnv.insertBack]; split <;> simp [hb'], hi', hu', rfl, rfl⟩)
    (e₁ := ((e₁.removeBack a₁).removeBack a₂).insertBack a_m (fun m_in => do
      let m_out₂ ← e₁.backs a₂ (SlotValMap.remapMergedIn a₁ a₂ a_m false m_in)
      let m_out₁ ← e₁.backs a₁ (m_out₂.union (SlotValMap.remapMergedIn a₁ a₂ a_m true m_in))
      pure (SlotValMap.mergeEdgeOut a₁ a₂ a_m m_out₁ m_out₂ keep)))
    (e₂ := ((e₂.removeBack a₁).removeBack a₂).insertBack a_m (fun m_in => do
      let m_out₂ ← e₂.backs a₂ (SlotValMap.remapMergedIn a₁ a₂ a_m false m_in)
      let m_out₁ ← e₂.backs a₁ (m_out₂.union (SlotValMap.remapMergedIn a₁ a₂ a_m true m_in))
      pure (SlotValMap.mergeEdgeOut a₁ a₂ a_m m_out₁ m_out₂ keep)))
    (by funext k; dsimp only [SymExecEnv.insertBack, SymExecEnv.removeBack]; split <;> rw [hb])
    hi hu
  have hc2 := tebFoldl_insertBack_vals_backs_origins parentIds
    (fun e pid => e.postMapBack pid (SlotValMap.remapParentEdgeOut pid a₁ a₂ a_m))
    (fun x₁ x₂ pid hb' hi' hu' => ⟨by funext k; dsimp only [SymExecEnv.postMapBack, SymExecEnv.insertBack]; split <;> simp [hb'], hi', hu', rfl, rfl⟩)
    hc1.1 hc1.2.1 hc1.2.2.1
  exact ⟨hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1.trans hc1.2.2.2.1, hc2.2.2.2.2.trans hc1.2.2.2.2⟩

theorem extractStateRelStepITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {step : StateRelStep}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hagreeOk : tebStateRelStepAgreeOk krate opaqueAdts ctx.aliasFuel Ω step = true)
    (hex : extractStateRelStepITree? krate opaqueAdts ctx Ω step = some (Ω', xf))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂) :
    ITreeRel (EnvStateAgree Ω') (xf env₁) (xf env₂) := by
  rcases hagree with ⟨hb, hi, hu, hv⟩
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
      dsimp only [tebStateRelStepAgreeOk] at hagreeOk; rw [hread] at hagreeOk
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω hv 32 _ ty hagreeOk
        (fun s t ht => hv s t (tebSymHole_read?_hasTypedSym hread (by simpa [tebValHasTypedSym] using ht)))
      dsimp only; rw [hev]
      cases evalSymValFn? krate opaqueAdts ctx Ω env₂.vals 32 _ ty with
      | none => exact ITreeRel.ub _ _
      | some a =>
        refine ITreeRel.pure ⟨hb, hi, hu, ?_⟩
        apply (hv.insert σ ty a).mono
        intro s t ht
        rcases tebSymHole_write?_hasTypedSym hwrite ht with h0 | hnew
        · exact .inl h0
        · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
          exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
    | valToSymB h_hole σ ty aid regions =>
      cases hrel with | valToSymB hread _ _ _ _ _ _ _ _ _ _ _ _ _ htoAbs hwrite =>
      dsimp only at hex; rw [hread] at hex
      dsimp only [tebStateRelStepAgreeOk] at hagreeOk; rw [hread] at hagreeOk
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω hv 32 _ ty hagreeOk
        (fun s t ht => hv s t (tebSymHole_read?_hasTypedSym hread (by simpa [tebValHasTypedSym] using ht)))
      dsimp only; rw [hev]
      cases evalSymValFn? krate opaqueAdts ctx Ω env₂.vals 32 _ ty with
      | none => exact ITreeRel.ub _ _
      | some a =>
        refine ITreeRel.pure ⟨by funext k; dsimp only [SymExecEnv.insertBack, SymExecEnv.insertVal]; split <;> simp [hb],
          hi, hu, ?_⟩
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
      refine ITreeRel.pure ⟨hb, hi, hu, fun s t ht => hv s t ?_⟩
      rcases tebSymHole_write?_hasTypedSym hwrite ht with h0 | hbot
      · exact h0
      · simp [tebValHasTypedSym] at hbot
    | substSymB σ_new σ_old =>
      cases hrel with | substSymB _ hfresh _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨by funext id m; dsimp only [SymExecEnv.renameSymBKey, SymExecEnv.copySymBindings, SymExecEnv.withVals]; split <;> simp [hb],
        by simp only [SymExecEnv.renameSymBKey, SymExecEnv.copySymBindings, SymExecEnv.withVals]; split <;> exact hi,
        by simp only [SymExecEnv.renameSymBKey, SymExecEnv.copySymBindings, SymExecEnv.withVals]; split <;> exact hu, ?_⟩
      intro s t ht
      have hcp : (env₁.copySymBindings σ_new σ_old).vals s t = (env₂.copySymBindings σ_new σ_old).vals s t := by
        dsimp only [SymExecEnv.copySymBindings, SymExecEnv.withVals, SymValEnv.copyKey]
        rcases tebStateHasTypedSym_substSymB ht with h0 | ⟨rfl, hold⟩
        · by_cases heq : s = σ_new
          · subst heq
            exfalso; apply hfresh
            simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at h0
            simp only [SymState.containsSym]
            rcases h0 with (⟨⟨x, sl⟩, hm, hsl⟩ | ⟨⟨u, v⟩, hm, hv0⟩) | ⟨A, hA, e, he, het⟩
            · cases sl with
              | dead _ => cases hsl
              | live v => exact .inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x _).mpr hm, tebValHasTypedSym_imp_containsSym hsl⟩
            · exact .inr (.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm, tebValHasTypedSym_imp_containsSym hv0⟩)
            · refine .inr (.inr ⟨A, hA, ?_⟩)
              simp only [RegionAbs.containsSym, List.any_eq_true]
              refine ⟨e, he, ?_⟩
              cases e with
              | loanShr _ snap | borrowMut _ snap => simpa [AbsProjEntry.containsSym] using tebValHasTypedSym_imp_containsSym het
              | projLoans σ' τ' _ =>
                simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at het
                simp [AbsProjEntry.containsSym, het.1]
              | _ => simp [tebEntryHasTypedSym] at het
          · simp only [beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
            exact hv s t h0
        · simp only [beq_self_eq_true, ↓reduceIte]
          exact hv σ_old t hold
      dsimp only [SymExecEnv.renameSymBKey]
      split <;> exact hcp
    | moveToAnon h_hole u ty =>
      cases hrel with | moveToAnon hread _ _ _ _ _ _ hwrite =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hb, hi, hu, fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_setAnon ht with h1 | hv'
      · rcases tebSymHole_write?_hasTypedSym hwrite h1 with h0 | hbot
        · exact h0
        · simp [tebValHasTypedSym] at hbot
      · exact tebSymHole_read?_hasTypedSym hread hv'
    | eraseAnon u =>
      cases hrel with | eraseAnon _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      exact ITreeRel.pure ⟨hb, hi, hu, fun s t ht => hv s t (tebStateHasTypedSym_eraseAnon ht)⟩
    | eraseAllAnons =>
      cases hrel with | eraseAllAnons hclean =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hb, hi, hu, fun s t ht => hv s t ?_⟩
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
          dsimp only [tebStateRelStepAgreeOk] at hagreeOk; rw [hga] at hagreeOk; dsimp only at hagreeOk; rw [hto] at hagreeOk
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
              refine ITreeRel.mono (fun e₁ e₂ ⟨hb', hi', hu', hv1, hv2⟩ => ⟨hb', hi', hu', fun σ τ ht => ?_⟩)
                (extractToAbsBackSyncAux?_congr ctx 32 v As' [] hagreeOk hsync hb hi hu hv hanon)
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
          dsimp only [tebStateRelStepAgreeOk] at hagreeOk; rw [hrb] at hagreeOk; dsimp only at hagreeOk; rw [hto] at hagreeOk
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
              refine ITreeRel.mono (fun e₁ e₂ ⟨hb', hi', hu', hv1, hv2⟩ => ⟨hb', hi', hu', fun σ τ ht => ?_⟩)
                (extractToAbsBackSyncAux?_congr ctx 32 v As' [] hagreeOk hsync hb hi hu hv hvr)
              rw [hv1, hv2]; refine hv σ τ ?_
              rcases tebStateHasTypedSym_pushAbsList ht with h1 | ⟨A, hA, e, he, het⟩
              · rcases tebSymHole_write?_hasTypedSym hwrite h1 with h0 | hbot
                · exact h0
                · simp [tebValHasTypedSym] at hbot
              · exact hvr σ τ (tebToAbs_hasTypedSym htoAbs ⟨A, hA, e, he, het⟩)
    | freshMutLoanAbs h_hole ℓ_new aid regions ty? =>
      cases hrel with | freshMutLoanAbs hread _ _ _ hty _ _ _ _ _ hwrite =>
      dsimp only at hex; rw [hread] at hex; dsimp only at hex; rw [hty] at hex
      dsimp only [tebStateRelStepAgreeOk] at hagreeOk; rw [hread] at hagreeOk; dsimp only at hagreeOk; rw [hty] at hagreeOk
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω hv 32 _ _ hagreeOk
        (fun s t ht => hv s t (tebSymHole_read?_hasTypedSym hread ht))
      dsimp only; rw [hev]
      cases evalSymValFn? krate opaqueAdts ctx Ω env₂.vals 32 _ _ with
      | none => exact ITreeRel.ub _ _
      | some a =>
        have hm := tebMintFreshLoan_agree' Ω.allLoans ℓ_new hb hi hu
        refine ITreeRel.pure ⟨by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hm.1],
          hm.2.1, hm.2.2.1, fun s t ht => ?_⟩
        dsimp only [SymExecEnv.insertBack]
        rw [hm.2.2.2.1, hm.2.2.2.2]
        apply hv s t
        rcases tebStateHasTypedSym_pushAbs ht with h1 | ⟨e, he, het⟩
        · rcases tebSymHole_write?_hasTypedSym hwrite h1 with h0 | hlm
          · exact h0
          · simp [tebValHasTypedSym] at hlm
        · simp only [List.mem_singleton] at he; subst he; simp [tebEntryHasTypedSym, tebValHasTypedSym] at het
    | reborrowMutBorAbs h_bor ℓ_new aid regions ty? =>
      cases hrel with | reborrowMutBorAbs hread _ _ hty _ _ _ _ _ hwrite =>
      cases hrb : h_bor.read? Ω with
      | none => rw [hrb] at hread; cases hread
      | some v_rd =>
        cases v_rd with
        | borrowMut _ v_r =>
          cases hty_rd : ty?.orElse (fun _ => v_r.ty?) with
          | none => rw [hrb] at hread; injection hread with hEq; cases hEq; rw [hty_rd] at hty; cases hty
          | some _ =>
            rw [hrb] at hread; injection hread with hEq; cases hEq
            rw [hty_rd] at hty; injection hty with hEqT; subst hEqT
            dsimp only at hex; rw [hrb] at hex; dsimp only at hex; rw [hty_rd] at hex
            simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
            have hm := tebMintFreshLoan_agree' Ω.allLoans ℓ_new hb hi hu
            have hΩ_out : ∀ {Ω₁_p : SymState} {ℓ_a ℓ_b : LLBC.Loan} {ty_p : SymTy} {v_p : SymVal},
                h_bor.read? Ω = some (.borrowMut ℓ_a v_p) →
                h_bor.write? Ω (.borrowMut ℓ_b v_p) = some Ω₁_p →
                ∀ s t, tebStateHasTypedSym (Ω₁_p.pushAbs ({ id := aid, regions := regions, entries := [.borrowMut ℓ_a (.ignored ty_p), .loanMut ℓ_b ty_p] })) s t = true →
                  tebStateHasTypedSym Ω s t = true := by
              intro Ω₁_p ℓ_a ℓ_b ty_p v_p hrb_p hw_p s t ht
              rcases tebStateHasTypedSym_pushAbs ht with h1 | ⟨e, he, het⟩
              · rcases tebSymHole_write?_hasTypedSym hw_p h1 with h0 | hbm
                · exact h0
                · exact tebSymHole_read?_hasTypedSym hrb_p (by simpa [tebValHasTypedSym] using hbm)
              · rcases List.mem_cons.mp he with rfl | htl
                · simp [tebEntryHasTypedSym, tebValHasTypedSym] at het
                · simp only [List.mem_singleton] at htl; subst htl; simp [tebEntryHasTypedSym] at het
            dsimp only; split
            · have ha : ∀ ℓ_a, (env₁.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).backs =
                  (env₂.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).backs ∧
                  (env₁.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).innerOrigin =
                    (env₂.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).innerOrigin ∧
                  (env₁.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).usedOrigins =
                    (env₂.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).usedOrigins ∧
                  (env₁.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).vals = env₁.vals ∧
                  (env₂.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).vals = env₂.vals :=
                fun ℓ_a =>
                  have ha' := tebAliasInnerLoan_agree ℓ_new ℓ_a hm.1 hm.2.1 hm.2.2.1
                  ⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.1.trans hm.2.2.2.1, ha'.2.2.2.2.trans hm.2.2.2.2⟩
              refine ITreeRel.pure ⟨by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [(ha _).1],
                (ha _).2.1, (ha _).2.2.1, fun s t ht => by
                  dsimp only [SymExecEnv.insertBack]; rw [(ha _).2.2.2.1, (ha _).2.2.2.2]
                  exact hv s t (hΩ_out hrb hwrite s t ht)⟩
            · refine ITreeRel.pure ⟨by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hm.1],
                hm.2.1, hm.2.2.1, fun s t ht => by
                  dsimp only [SymExecEnv.insertBack]; rw [hm.2.2.2.1, hm.2.2.2.2]
                  exact hv s t (hΩ_out hrb hwrite s t ht)⟩
        | _ => rw [hrb] at hread; cases hread
    | reborrowMutLoanAbs h_hole ℓ_new aid regions =>
      cases hrel with | reborrowMutLoanAbs hread _ _ _ _ _ _ hwrite =>
      cases hrl : h_hole.read? Ω with
      | none => rw [hrl] at hread; cases hread
      | some v_rd =>
        cases v_rd with
        | loanMut _ _ =>
          rw [hrl] at hread; injection hread with hEq; cases hEq
          dsimp only at hex; rw [hrl] at hex
          simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
          have hm := tebMintFreshLoan_agree' Ω.allLoans ℓ_new hb hi hu
          have hΩ_out : ∀ {Ω₁_p : SymState} {ℓ_a ℓ_b : LLBC.Loan} {ty_p : SymTy},
              h_hole.write? Ω (.loanMut ℓ_b ty_p) = some Ω₁_p →
              ∀ s t, tebStateHasTypedSym (Ω₁_p.pushAbs ({ id := aid, regions := regions, entries := [.borrowMut ℓ_b (.ignored ty_p), .loanMut ℓ_a ty_p] })) s t = true →
                tebStateHasTypedSym Ω s t = true := by
            intro Ω₁_p ℓ_a ℓ_b ty_p hw_p s t ht
            rcases tebStateHasTypedSym_pushAbs ht with h1 | ⟨e, he, het⟩
            · rcases tebSymHole_write?_hasTypedSym hw_p h1 with h0 | hlm
              · exact h0
              · simp [tebValHasTypedSym] at hlm
            · rcases List.mem_cons.mp he with rfl | htl
              · simp [tebEntryHasTypedSym, tebValHasTypedSym] at het
              · simp only [List.mem_singleton] at htl; subst htl; simp [tebEntryHasTypedSym] at het
          dsimp only; split
          · have ha : ∀ ℓ_a, (env₁.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).backs =
                (env₂.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).backs ∧
                (env₁.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).innerOrigin =
                  (env₂.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).innerOrigin ∧
                (env₁.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).usedOrigins =
                  (env₂.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).usedOrigins ∧
                (env₁.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).vals = env₁.vals ∧
                (env₂.mintFreshLoan Ω.allLoans ℓ_new |>.aliasInnerLoan ℓ_new ℓ_a).vals = env₂.vals :=
              fun ℓ_a =>
                have ha' := tebAliasInnerLoan_agree ℓ_new ℓ_a hm.1 hm.2.1 hm.2.2.1
                ⟨ha'.1, ha'.2.1, ha'.2.2.1, ha'.2.2.2.1.trans hm.2.2.2.1, ha'.2.2.2.2.trans hm.2.2.2.2⟩
            refine ITreeRel.pure ⟨by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [(ha _).1],
              (ha _).2.1, (ha _).2.2.1, fun s t ht => by
                dsimp only [SymExecEnv.insertBack]; rw [(ha _).2.2.2.1, (ha _).2.2.2.2]
                exact hv s t (hΩ_out hwrite s t ht)⟩
          · refine ITreeRel.pure ⟨by funext k; dsimp only [SymExecEnv.insertBack]; split <;> simp [hm.1],
              hm.2.1, hm.2.2.1, fun s t ht => by
                dsimp only [SymExecEnv.insertBack]; rw [hm.2.2.2.1, hm.2.2.2.2]
                exact hv s t (hΩ_out hwrite s t ht)⟩
        | _ => rw [hrl] at hread; cases hread
    | freshSharedLoan h_hole ℓ_new =>
      cases hrel with | freshSharedLoan hread _ _ _ _ _ _ _ _ _ hwrite =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      have hm := tebMintFreshLoan_agree' Ω.allLoans ℓ_new hb hi hu
      refine ITreeRel.pure ⟨hm.1, hm.2.1, hm.2.2.1, fun s t ht => ?_⟩
      rw [hm.2.2.2.1, hm.2.2.2.2]; apply hv s t
      rcases tebSymHole_write?_hasTypedSym hwrite ht with h0 | hls
      · exact h0
      · exact tebSymHole_read?_hasTypedSym hread (by simpa [tebValHasTypedSym] using hls)
    | freshSharedBorrow h_hole ℓ u ty =>
      cases hrel with | freshSharedBorrow hread _ _ =>
      dsimp only at hex; rw [hread] at hex
      dsimp only [tebStateRelStepAgreeOk] at hagreeOk; rw [hread] at hagreeOk
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω hv 32 _ ty hagreeOk
        (fun s t ht => hv s t (tebSymHole_read?_hasTypedSym hread (by simpa [tebValHasTypedSym] using ht)))
      dsimp only; rw [hev]
      cases evalSymValFn? krate opaqueAdts ctx Ω env₂.vals 32 _ ty with
      | none => exact ITreeRel.ub _ _
      | some _ =>
        refine ITreeRel.pure ⟨hb, hi, hu, fun s t ht => hv s t ?_⟩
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
          refine ITreeRel.pure ⟨hb, hi, hu, fun s t ht => hv s t ?_⟩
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
          e₁.backs = e₂.backs → e₁.innerOrigin = e₂.innerOrigin → e₁.usedOrigins = e₂.usedOrigins →
          EnvValsAgreePred (fun σ τ => tebStateHasTypedSym Ω σ τ = true) e₁.vals e₂.vals →
          EnvStateAgree Ω' e₁ e₂ := by
        intro e₁ e₂ hb₁ hi₁ hu₁ hv₁
        rw [← hΩ']
        refine ⟨hb₁, hi₁, hu₁, fun s t ht => hv₁ s t ?_⟩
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
          | none => dsimp only; exact ITreeRel.pure (hagreeΩ' env₁ env₂ hb hi hu hv)
          | some _ =>
            cases env₂.vals σ_e (.adt id_e rs_a ts_a cs_a trs_a) with
            | none => dsimp only; exact ITreeRel.pure (hagreeΩ' env₁ env₂ hb hi hu hv)
            | some a_orig =>
              dsimp only
              cases ctx.adtCodec.unpackStruct? id_e rs_a ts_a cs_a trs_a _ a_orig with
              | none => dsimp only; exact ITreeRel.pure (hagreeΩ' env₁ env₂ hb hi hu hv)
              | some _ =>
                dsimp only
                refine ITreeRel.pure (hagreeΩ' _ _ ?_ hi hu hv)
                funext k; dsimp only [SymExecEnv.preMapBack, SymExecEnv.insertBack]; split
                · simp [hb]
                · exact congrFun hb k
        | _ => exact ITreeRel.pure (hagreeΩ' env₁ env₂ hb hi hu hv)
      | projBorrows σ_e ty_e rs_e =>
        cases ty_e with
        | adt id_e rs_a ts_a cs_a trs_a =>
          dsimp only
          cases structFieldSymTys? krate opaqueAdts 16 id_e rs_a ts_a cs_a trs_a with
          | none => dsimp only; exact ITreeRel.pure (hagreeΩ' env₁ env₂ hb hi hu hv)
          | some _ =>
            dsimp only
            refine ITreeRel.pure (hagreeΩ' _ _ ?_ hi hu hv)
            funext k; dsimp only [SymExecEnv.postMapBack, SymExecEnv.insertBack]; split
            · simp [hb]
            · exact congrFun hb k
        | _ => exact ITreeRel.pure (hagreeΩ' env₁ env₂ hb hi hu hv)
      | _ => exact ITreeRel.pure (hagreeΩ' env₁ env₂ hb hi hu hv)
    | splitProjRegions aid idx R₁ R₂ =>
      cases hrel with | splitProjRegions hA _ hes _ hsplit =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hb, hi, hu, fun s t ht => hv s t ?_⟩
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
      dsimp only at hex
      split at hex <;> try contradiction
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      cases hrel with | mergeAbs hA₁ hA₂ _ _ _ _ _ hmerge _ _ _ _ =>
      refine ITreeRel.pure ⟨(tebComposeBacks_congr hb hi hu _ _ _ _ _ _).1,
        (tebComposeBacks_congr hb hi hu _ _ _ _ _ _).2.1,
        (tebComposeBacks_congr hb hi hu _ _ _ _ _ _).2.2.1, fun s t ht => ?_⟩
      rw [(tebComposeBacks_congr hb hi hu _ _ _ _ _ _).2.2.2.1,
        (tebComposeBacks_congr hb hi hu _ _ _ _ _ _).2.2.2.2]
      apply hv s t
      rcases tebStateHasTypedSym_pushAbs ht with h1 | ⟨e, he, het⟩
      · rw [tebStateHasTypedSym_dedupParentsAll, tebStateHasTypedSym_rewriteParentAll, tebStateHasTypedSym_rewriteParentAll] at h1
        exact tebStateHasTypedSym_removeAbs (tebStateHasTypedSym_removeAbs h1)
      · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        rcases tebMergeAbs_mem_entries hmerge e he with hm₁ | hm₂
        · exact .inr ⟨_, List.mem_of_find?_eq_some hA₁, e, hm₁, het⟩
        · exact .inr ⟨_, List.mem_of_find?_eq_some hA₂, e, hm₂, het⟩
    | mergeParentChild aid₁ aid₂ newAid =>
      dsimp only at hex
      split at hex <;> try contradiction
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      cases hrel with | mergeParentChild hA₁ hA₂ _ _ _ _ _ _ _ _ hmerge _ _ _ _ =>
      refine ITreeRel.pure ⟨(tebComposeBacks_congr hb hi hu _ _ _ _ _ _).1,
        (tebComposeBacks_congr hb hi hu _ _ _ _ _ _).2.1,
        (tebComposeBacks_congr hb hi hu _ _ _ _ _ _).2.2.1, fun s t ht => ?_⟩
      rw [(tebComposeBacks_congr hb hi hu _ _ _ _ _ _).2.2.2.1,
        (tebComposeBacks_congr hb hi hu _ _ _ _ _ _).2.2.2.2]
      apply hv s t
      rcases tebStateHasTypedSym_pushAbs ht with h1 | ⟨e, he, het⟩
      · rw [tebStateHasTypedSym_dedupParentsAll, tebStateHasTypedSym_rewriteParentAll, tebStateHasTypedSym_rewriteParentAll] at h1
        exact tebStateHasTypedSym_removeAbs (tebStateHasTypedSym_removeAbs h1)
      · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        rcases tebMergeAbs_mem_entries hmerge e he with hm₁ | hm₂
        · exact .inr ⟨_, List.mem_of_find?_eq_some hA₁, e, hm₁, het⟩
        · exact .inr ⟨_, List.mem_of_find?_eq_some hA₂, e, hm₂, het⟩
    | absEndSharedLoanDrop aid idx =>
      cases hrel with | absEndSharedLoanDrop hA _ hes _ _ _ _ _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hb, hi, hu, fun s t ht => hv s t ?_⟩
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
      refine ITreeRel.pure ⟨hb, hi, hu, fun s t ht => hv s t ?_⟩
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
      refine ITreeRel.pure ⟨hb, hi, hu, fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_updateAbsEntries ht with h0 | ⟨e', he', he'T⟩
      · exact h0
      · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        exact .inr ⟨_, List.mem_of_find?_eq_some hA, e', hperm.mem_iff.mpr he', he'T⟩
    | clearAbs aid =>
      cases hrel with | clearAbs _ _ _ _ _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.mono (fun e₁ e₂ h => ⟨h.1, h.2.1, h.2.2.1, fun s t ht => h.2.2.2 s t ?_⟩)
        (tebExecEndAbsBack_congr ctx _ [] [] [] hb hi hu hv)
      exact .inl (tebStateHasTypedSym_removeAbs ht)
    | pushEmptyAbs aid regions =>
      cases hrel with | pushEmptyAbs _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      refine ITreeRel.pure ⟨hb, hi, hu, fun s t ht => hv s t ?_⟩
      rcases tebStateHasTypedSym_pushAbs ht with h0 | ⟨_, he, _⟩
      · exact h0
      · cases he
    | substLoan ℓ_new ℓ_old =>
      cases hrel with | substLoan _ _ _ =>
      dsimp only at hex
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      have hrn := tebRenameLoanKey_agree Ω.allLoans ℓ_new ℓ_old hb hi hu
      refine ITreeRel.pure ⟨hrn.1, hrn.2.1, hrn.2.2.1, fun s t ht => ?_⟩
      rw [hrn.2.2.2.1, hrn.2.2.2.2]
      exact hv s t (by simpa [tebStateHasTypedSym_substLoan] using ht)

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
      have happ1 : applyStateRelStep? krate opaqueAdts Ω step = some Ω₁ := by
        dsimp only [extractStateRelStepITree?] at hs
        split at hs <;> try contradiction
        cases happ : applyStateRelStep? krate opaqueAdts Ω step with
        | none => rw [happ] at hs; cases hs
        | some Ωa =>
          rw [happ] at hs
          have hEqA : Ωa = Ω₁ := by
            cases step <;> dsimp only at hs <;>
              first
              | (simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.1)
              | (repeat (first | (split at hs <;> try contradiction) | (simp only [Option.some.injEq, Prod.mk.injEq] at hs; exact hs.1)))
          subst hEqA; rfl
      rw [happ1] at hok
      exact ITreeRel.bind (extractStateRelStepITree?_congr ctx hstepOk hs hagree) fun e₁ e₂ h1 =>
        extractStateRelTraceITree?_congr ctx hok hrest h1

theorem extractPreITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω₀ : SymState} {preReorg : List ReorgStep} {preRel : List StateRelStep}
    {xfR xfS : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {R : SymExitVal (SymExecEnv ctx) → SymExitVal (SymExecEnv ctx) → Prop}
    (hreorgOk : tebCheckReorgTraceAgree? krate opaqueAdts ctx.aliasFuel Ω preReorg = true)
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
    exact ITreeRel.bind (extractReorgTraceITree?_congr ctx hreorgOk hexR' hagree) fun e₁ e₂ h1 =>
      ITreeRel.bind (extractStateRelTraceITree?_congr ctx hpreOk hs h1) fun e₁' e₂' h2 => hit e₁' e₂' h2

end StateRelCongruence

/-! ## Section 2: `Place`, `Operand`, `Operands`, & `Rvalue` Congruence -/

section PlaceOperandRvalCongruence

private theorem tebApplyCopyUpdList_lt_eq {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (xs xs' : List SymVal) (n₀ n₁ : SymId) (ns : List SymId) (Γ : SymValEnv ctx),
      dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? n₀ xs = some (xs', ns, n₁) →
      ∀ s t, s < n₀ → tebApplyCopyUpd.tebApplyCopyUpdList ctx n₀ xs Γ s t = Γ s t
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | x :: xs, _, n₀, _, _, Γ, href, s, t, hlt => by
    dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at href
    cases hx : dagPrep_refreshCopyVal? n₀ x with
    | none => rw [hx] at href; cases href
    | some p₁ =>
      rcases p₁ with ⟨x', ns₁, n_mid⟩; rw [hx] at href; dsimp only at href
      rw [Option.map_eq_some_iff] at href
      rcases href with ⟨⟨xs'', ns₂, n₂⟩, htl, rfl, rfl, rfl⟩
      have hle := (tebRefreshCopyVal?_syms_bound x x' n₀ n_mid ns₁ hx).1
      dsimp only [tebApplyCopyUpd.tebApplyCopyUpdList]; rw [hx]
      rw [tebApplyCopyUpdList_lt_eq ctx xs xs'' n_mid n₂ ns₂ (tebApplyCopyUpd ctx n₀ x Γ) htl s t
        (Nat.lt_of_lt_of_le hlt hle)]
      exact tebApplyCopyUpd_lt_eq ctx x n₀ n_mid x' ns₁ Γ hx s t hlt

private theorem tebApplyCopyUpd_out_isSome {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (v v' : SymVal) (nextSym nextSym' : SymId) (ns : List SymId) (Γ : SymValEnv ctx),
      (∀ s t, tebValHasTypedSym s t v = true → s < nextSym) →
      dagPrep_refreshCopyVal? nextSym v = some (v', ns, nextSym') →
      (∀ s t, tebValHasTypedSym s t v = true → (Γ s t).isSome = true) →
      ∀ s t, tebValHasTypedSym s t v' = true → ((tebApplyCopyUpd ctx nextSym v Γ) s t).isSome = true := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | borrowShr _ _ | borrowFake _ =>
    intro v' ns₀ ns₁ ns Γ _ href _ s t h
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at href
    rcases href with ⟨rfl, _, _⟩; simp [tebValHasTypedSym] at h
  | sym σ τ =>
    intro v' ns₀ ns₁ ns Γ _ href hsom s t ht
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at href
    rcases href with ⟨rfl, _, _⟩
    simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at ht
    rcases ht with ⟨rfl, rfl⟩
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hsom σ τ (by simp [tebValHasTypedSym]))
    simp [tebApplyCopyUpd, SymValEnv.aliasSymTyped_sym, SymTy.eqUpToErasedRegions, ha]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih =>
    have hL : ∀ (xs xs' : List SymVal) (ns₀ ns₁ : SymId) (ns : List SymId) (Γ : SymValEnv ctx),
        (∀ f ∈ xs, ∀ v' n₀ n₁ ns' G, (∀ s t, tebValHasTypedSym s t f = true → s < n₀) →
          dagPrep_refreshCopyVal? n₀ f = some (v', ns', n₁) →
          (∀ s t, tebValHasTypedSym s t f = true → (G s t).isSome = true) →
          ∀ s t, tebValHasTypedSym s t v' = true → ((tebApplyCopyUpd ctx n₀ f G) s t).isSome = true) →
        (∀ f ∈ xs, ∀ s t, tebValHasTypedSym s t f = true → s < ns₀) →
        dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? ns₀ xs = some (xs', ns, ns₁) →
        (∀ f ∈ xs, ∀ s t, tebValHasTypedSym s t f = true → (Γ s t).isSome = true) →
        ∀ f' ∈ xs', ∀ s t, tebValHasTypedSym s t f' = true →
          ((tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ xs Γ) s t).isSome = true := by
      intro xs; induction xs with
      | nil =>
        intro xs' ns₀ ns₁ ns Γ _ _ href _ f' hm
        simp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?, Option.some.injEq, Prod.mk.injEq] at href
        rcases href with ⟨rfl, _, _⟩; cases hm
      | cons x xs' ihL =>
        intro xs_out ns₀ ns₂ ns Γ ihxs hfr href hsom f' hf' s t hft
        dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at href
        cases hx : dagPrep_refreshCopyVal? ns₀ x with
        | none => rw [hx] at href; cases href
        | some px =>
          rcases px with ⟨x', ns₁x, n₁⟩; rw [hx] at href; dsimp only at href
          rw [Option.map_eq_some_iff] at href
          rcases href with ⟨⟨xs'', ns₂x, n₂⟩, hxs, rfl, _, _⟩
          have hb1 := tebRefreshCopyVal?_syms_bound x x' ns₀ n₁ ns₁x hx
          have hnew1 := ihxs x (.head _) x' ns₀ n₁ ns₁x Γ (hfr x (.head _)) hx (hsom x (.head _))
          have hfr_tl : ∀ f ∈ xs', ∀ s₀ t₀, tebValHasTypedSym s₀ t₀ f = true → s₀ < n₁ :=
            fun f hf s₀ t₀ hlt => Nat.lt_of_lt_of_le (hfr f (.tail _ hf) s₀ t₀ hlt) hb1.1
          have hsom_tl : ∀ f ∈ xs', ∀ s₀ t₀, tebValHasTypedSym s₀ t₀ f = true → ((tebApplyCopyUpd ctx ns₀ x Γ) s₀ t₀).isSome = true := by
            intro f hf s₀ t₀ hlt
            rw [tebApplyCopyUpd_lt_eq ctx x ns₀ n₁ x' ns₁x Γ hx s₀ t₀ (hfr f (.tail _ hf) s₀ t₀ hlt)]
            exact hsom f (.tail _ hf) s₀ t₀ hlt
          dsimp only [tebApplyCopyUpd.tebApplyCopyUpdList]; rw [hx]
          rcases List.mem_cons.mp hf' with rfl | htl
          · rw [tebApplyCopyUpdList_lt_eq ctx xs' xs'' n₁ n₂ ns₂x (tebApplyCopyUpd ctx ns₀ x Γ) hxs s t (hb1.2 s t hft).2]
            exact hnew1 s t hft
          · exact ihL xs'' n₁ n₂ ns₂x (tebApplyCopyUpd ctx ns₀ x Γ) (fun y hy => ihxs y (.tail _ hy)) hfr_tl hxs hsom_tl f' htl s t hft
    all_goals
      intro v' ns₀ ns₁ ns Γ hfr href hsom s t ht
      dsimp only [dagPrep_refreshCopyVal?] at href
      rw [Option.map_eq_some_iff] at href
      rcases href with ⟨⟨fs', nsa, na⟩, hlist, rfl, _, _⟩
      have hfr' : ∀ f ∈ fs, ∀ s₀ t₀, tebValHasTypedSym s₀ t₀ f = true → s₀ < ns₀ :=
        fun f hf s₀ t₀ hft => hfr s₀ t₀ (by
          simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨f, hf, hft⟩)
      have hsom' : ∀ f ∈ fs, ∀ s₀ t₀, tebValHasTypedSym s₀ t₀ f = true → (Γ s₀ t₀).isSome = true :=
        fun f hf s₀ t₀ hft => hsom s₀ t₀ (by
          simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨f, hf, hft⟩)
      simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at ht
      rcases ht with ⟨f', hf', hft⟩
      exact hL fs fs' ns₀ na nsa Γ ih hfr' hlist hsom' f' hf' s t hft
  | _ => intro _ _ _ _ _ _ h; simp [dagPrep_refreshCopyVal?] at h

theorem tebStateHasTypedSym_lt_freshSym {Ω : SymState} {σ : SymId} {τ : SymTy}
    (h : tebStateHasTypedSym Ω σ τ = true) : σ < Ω.freshSym := by
  apply Ω.freshSym_gt_allSyms
  rw [mem_allSyms_iff_containsSym]
  simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at h
  simp only [SymState.containsSym]
  rcases h with (⟨⟨x, sl⟩, hm, hsl⟩ | ⟨⟨u, v⟩, hm, hv⟩) | ⟨A, hA, e, he, het⟩
  · cases sl with
    | dead _ => cases hsl
    | live v => exact .inl ⟨x, v, (Ω.getLocal?_eq_some_iff_mem_toList x _).mpr hm, tebValHasTypedSym_imp_containsSym hsl⟩
  · exact .inr (.inl ⟨u, v, (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm, tebValHasTypedSym_imp_containsSym hv⟩)
  · refine .inr (.inr ⟨A, hA, ?_⟩)
    simp only [RegionAbs.containsSym, List.any_eq_true]
    refine ⟨e, he, ?_⟩
    cases e with
    | loanShr _ snap | borrowMut _ snap => simpa [AbsProjEntry.containsSym] using tebValHasTypedSym_imp_containsSym het
    | projLoans σ' τ' _ =>
      simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at het
      simp [AbsProjEntry.containsSym, het.1]
    | _ => simp [tebEntryHasTypedSym] at het

mutual
  def tebPlaceExprAtRangeAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) :
      Nat → SymId → SymState → MiniRust.LLBC.Reg.Place → Bool
    | 0, _, _, _ => false
    | n + 1, s₀, Ω, ⟨.Projection base (.Index op _), _⟩ =>
      tebPlaceExprAtRangeAgreeOk krate opaqueAdts aliasFuel (n + 1) s₀ Ω base &&
      match dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel (n + 1) s₀ Ω base with
      | some (_, Ω₁, s_b) => tebOperandAtRangeAgreeOk krate opaqueAdts aliasFuel n s_b Ω₁ op
      | none => true
    | n + 1, s₀, Ω, ⟨.Projection base (.Subslice fOp tOp _), _⟩ =>
      tebPlaceExprAtRangeAgreeOk krate opaqueAdts aliasFuel (n + 1) s₀ Ω base &&
      match dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel (n + 1) s₀ Ω base with
      | some (_, Ω₁, s_b) =>
        tebOperandAtRangeAgreeOk krate opaqueAdts aliasFuel n s_b Ω₁ fOp &&
        match dagPrep_evalOperandAtRange? krate opaqueAdts aliasFuel n s_b Ω₁ fOp with
        | some (_, _, Ω₂, s_f) => tebOperandAtRangeAgreeOk krate opaqueAdts aliasFuel n s_f Ω₂ tOp
        | none => true
      | none => true
    | n + 1, s₀, Ω, ⟨.Projection base _, _⟩ =>
      tebPlaceExprAtRangeAgreeOk krate opaqueAdts aliasFuel (n + 1) s₀ Ω base
    | _ + 1, _, _, _ => true
  termination_by n _ _ pl => (n, sizeOf pl)

  def tebOperandAtRangeAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) :
      Nat → SymId → SymState → Operand → Bool
    | _, _, _, .Const _ => true
    | n, s₀, Ω, .Copy pl =>
      tebPlaceExprAtRangeAgreeOk krate opaqueAdts aliasFuel n s₀ Ω pl &&
      match dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel n s₀ Ω pl with
      | some (sp, Ω_pl, _) =>
        match resolvePlaceRead? Ω_pl sp 16 with
        | some t =>
          match t.read? Ω_pl, placeSymTy? krate aliasFuel pl with
          | some v_raw, some τ => tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω_pl 32 v_raw.stripLoans τ
          | _, _ => true
        | none => true
      | none => true
    | n, s₀, Ω, .Move pl =>
      tebPlaceExprAtRangeAgreeOk krate opaqueAdts aliasFuel n s₀ Ω pl &&
      match dagPrep_evalPlaceExprAtRange? krate opaqueAdts aliasFuel n s₀ Ω pl with
      | some (sp, Ω_pl, _) =>
        match resolvePlace? Ω_pl sp 16 with
        | some h =>
          match h.read? Ω_pl, placeSymTy? krate aliasFuel pl with
          | some v, some τ => tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω_pl 32 v τ
          | _, _ => true
        | none => true
      | none => true
  termination_by n _ _ op => (n, sizeOf op)
end

def tebPlaceExprAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) : Bool :=
  tebPlaceExprAtRangeAgreeOk krate opaqueAdts aliasFuel 16 Ω.freshSym Ω pl

def tebOperandAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (op : Operand) : Bool :=
  tebOperandAtRangeAgreeOk krate opaqueAdts aliasFuel 16 Ω.freshSym Ω op

def tebOperandsRangeAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat) :
    SymId → SymState → List Operand → List SymTy → Bool
  | _, _, [], [] => true
  | s₀, Ω, [op], [_] => tebOperandAtRangeAgreeOk krate opaqueAdts aliasFuel 16 s₀ Ω op
  | s₀, Ω, op₁ :: op₂ :: ops, _ :: τ₂ :: τs =>
    tebOperandAtRangeAgreeOk krate opaqueAdts aliasFuel 16 s₀ Ω op₁ &&
    match dagPrep_evalOperandAtRange? krate opaqueAdts aliasFuel 16 s₀ Ω op₁ with
    | some (_, _, Ω₁, s₁) => tebOperandsRangeAgreeOk krate opaqueAdts aliasFuel s₁ Ω₁ (op₂ :: ops) (τ₂ :: τs)
    | none => true
  | _, _, _, _ => true

def tebOperandsAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (ops : List Operand) (τs : List SymTy) : Bool :=
  tebOperandsRangeAgreeOk krate opaqueAdts aliasFuel Ω.freshSym Ω ops τs

def tebRvalRefRangeAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (s₀ : SymId) (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) (bk : BorrowKind) (destTy? : Option SymTy) : Bool :=
  tebPlaceExprAtRangeAgreeOk krate opaqueAdts aliasFuel 16 s₀ Ω pl &&
  match dagPrep_evalPlaceExprRange? krate opaqueAdts aliasFuel s₀ Ω pl with
  | none => true
  | some (sp, Ω₁, _) =>
    match bk with
    | .Shared =>
      match dagPrep_evalRefSharedReuse? krate opaqueAdts aliasFuel Ω₁ sp pl destTy? with
      | some _ =>
        match resolvePlaceRead? Ω₁ sp 16 with
        | some t =>
          match t.read? Ω₁, placeSymTy? krate aliasFuel pl with
          | some (.loanShr _ snap), some ty_pl =>
            let ty := match destTy? with | some (.ref _ t_d .Shared) => t_d | _ => ty_pl
            tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω₁ 32 snap ty
          | _, _ => true
        | none => true
      | none =>
        match resolvePlace? Ω₁ sp 16 with
        | some h =>
          match h.read? Ω₁, placeSymTy? krate aliasFuel pl with
          | some v, some ty_pl =>
            let ty := match destTy? with | some (.ref _ t_d .Shared) => t_d | _ => ty_pl
            tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω₁ 32 v ty
          | _, _ => true
        | none => true
    | .Mut | .UniqueImmutable | .TwoPhaseMut =>
      match resolvePlace? Ω₁ sp 16 with
      | some h =>
        match h.read? Ω₁, placeSymTy? krate aliasFuel pl with
        | some v, some ty_pl =>
          let ty := match destTy? with | some (.ref _ t_d .Mut) => t_d | _ => ty_pl
          tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω₁ 32 v ty
        | _, _ => true
      | none => true
    | .Shallow | .Fake =>
      match resolvePlaceRead? Ω₁ sp 16 with
      | some t =>
        match t.read? Ω₁, placeSymTy? krate aliasFuel pl with
        | some v_raw, some ty_pl =>
          let ty := match destTy? with | some (.ref _ t_d .Shared) => t_d | _ => ty_pl
          tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω₁ 32 v_raw.stripLoans ty
        | _, _ => true
      | none => true

def tebRvalUnaryRangeAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (s₀ : SymId) (Ω : SymState) (unop : UnOp) (op : Operand) : Bool :=
  match unop with
  | .Cast kind =>
    match extractBoxPlaceAndTy? krate aliasFuel op with
    | some _ => true
    | none =>
      match kind with
      | .Unsize _ _ _ | .Scalar _ => tebOperandAtRangeAgreeOk krate opaqueAdts aliasFuel 16 s₀ Ω op
      | _ => true
  | .Not | .Neg _ => tebOperandAtRangeAgreeOk krate opaqueAdts aliasFuel 16 s₀ Ω op
  | _ => true

def tebRvalBinaryRangeAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (s₀ : SymId) (Ω : SymState) (binop : BinOp) (lhs rhs : Operand) : Bool :=
  if binop == .Offset then true
  else
    tebOperandAtRangeAgreeOk krate opaqueAdts aliasFuel 16 s₀ Ω lhs &&
    match dagPrep_evalOperandRange? krate opaqueAdts aliasFuel s₀ Ω lhs with
    | some (_, _, Ω₁, s_l) => tebOperandAtRangeAgreeOk krate opaqueAdts aliasFuel 16 s_l Ω₁ rhs
    | none => true

def tebRvalAggRangeAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (s₀ : SymId) (Ω : SymState) (kind : AggregateKind) (ops : List Operand) (destTy? : Option SymTy) : Bool :=
  match kind with
  | .Adt tref none none =>
    match tref.builtin with
    | some (.Tuple _) =>
      match destTy? with
      | some (.tuple τs) => tebOperandsRangeAgreeOk krate opaqueAdts aliasFuel s₀ Ω ops τs
      | _ => true
    | none =>
      match (SymTy.ofLLBCTy? krate aliasFuel (.Adt tref) 0).map (SymTy.substRegion RegionVar.normalizeSig) with
      | some (.adt tid rs ts cs trs) =>
        match structAdtFields? krate opaqueAdts tid rs ts cs trs aliasFuel with
        | some (none, fieldTys) => tebOperandsRangeAgreeOk krate opaqueAdts aliasFuel s₀ Ω ops fieldTys
        | _ => true
      | _ => true
    | _ => true
  | .Adt tref (some vid) none =>
    match (SymTy.ofLLBCTy? krate aliasFuel (.Adt tref) 0).map (SymTy.substRegion RegionVar.normalizeSig) with
    | some (.adt tid rs ts cs trs) =>
      match enumAdtVariantFields? krate opaqueAdts tid rs ts cs trs vid none aliasFuel with
      | some (_, fieldTys) => tebOperandsRangeAgreeOk krate opaqueAdts aliasFuel s₀ Ω ops fieldTys
      | none => true
    | _ => true
  | .Array llbcElem _ =>
    match (SymTy.ofLLBCTy? krate aliasFuel llbcElem 0).map (SymTy.substRegion RegionVar.normalizeSig) with
    | some elemTy => tebOperandsRangeAgreeOk krate opaqueAdts aliasFuel s₀ Ω ops (List.replicate ops.length elemTy)
    | none => true
  | _ => true

def tebRvalDiscLenRepRangeAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (s₀ : SymId) (Ω : SymState) (rv : Rvalue) : Bool :=
  match rv with
  | .Discriminant pl => tebPlaceExprAtRangeAgreeOk krate opaqueAdts aliasFuel 16 s₀ Ω pl
  | .Len pl _ _ =>
    tebPlaceExprAtRangeAgreeOk krate opaqueAdts aliasFuel 16 s₀ Ω pl &&
    match dagPrep_evalPlaceExprRange? krate opaqueAdts aliasFuel s₀ Ω pl with
    | some (sp, Ω₁, _) =>
      match resolvePlaceRead? Ω₁ sp 16 with
      | some t =>
        match t.read? Ω₁, placeSymTy? krate aliasFuel pl with
        | some v_raw, some (.slice elemTy) =>
          tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω₁ 32 v_raw.stripLoans (.slice elemTy)
        | _, _ => true
      | none => true
    | none => true
  | .Repeat op _ _ => tebOperandAtRangeAgreeOk krate opaqueAdts aliasFuel 16 s₀ Ω op
  | _ => true

def tebRvalRangeAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (s₀ : SymId) (Ω : SymState) (rv : Rvalue) (destTy? : Option SymTy := none) : Bool :=
  match rv with
  | .Use op _ => tebOperandAtRangeAgreeOk krate opaqueAdts aliasFuel 16 s₀ Ω op
  | .Ref pl bk => tebRvalRefRangeAgreeOk krate opaqueAdts aliasFuel s₀ Ω pl bk destTy?
  | .UnaryOp unop op => tebRvalUnaryRangeAgreeOk krate opaqueAdts aliasFuel s₀ Ω unop op
  | .BinaryOp binop lhs rhs => tebRvalBinaryRangeAgreeOk krate opaqueAdts aliasFuel s₀ Ω binop lhs rhs
  | .Aggregate kind ops => tebRvalAggRangeAgreeOk krate opaqueAdts aliasFuel s₀ Ω kind ops destTy?
  | .Discriminant _ | .Len _ _ _ | .Repeat _ _ _ => tebRvalDiscLenRepRangeAgreeOk krate opaqueAdts aliasFuel s₀ Ω rv
  | _ => true

def tebRvalAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) (rv : Rvalue) (destTy? : Option SymTy := none) : Bool :=
  tebRvalRangeAgreeOk krate opaqueAdts aliasFuel Ω.freshSym Ω rv destTy?

theorem teb_ite_none_some {b : Bool} {α : Type _} {x y : Option α}
    (h : (if b then none else x) = y) (hy : y ≠ none) : b = false ∧ x = y := by
  cases b <;> simp_all

theorem teb_ite_some {b : Bool} {α : Type _} {x : Option α} {a : α}
    (h : (if b then x else none) = some a) : b = true ∧ x = some a := by
  cases b <;> simp_all

mutual
  theorem extractPlaceExprAtRangeITree?_props {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      ∀ (n : Nat) (s₀ : SymId) (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place)
        (sp : SymPlace) (Ω' : SymState) (s₁ : SymId)
        {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
        (∀ s t, tebStateHasTypedSym Ω s t = true → s < s₀) →
        extractPlaceExprAtRangeITree? krate opaqueAdts ctx n s₀ Ω pl = some (sp, Ω', s₁, it) →
        dagPrep_evalPlaceExprAtRange? krate opaqueAdts ctx.aliasFuel n s₀ Ω pl = some (sp, Ω', s₁) ∧
        s₀ ≤ s₁ ∧ (∀ s t, tebStateHasTypedSym Ω' s t = true → tebStateHasTypedSym Ω s t = true)
    | 0, _, _, _, _, _, _, _, _, hex => by simp [extractPlaceExprAtRangeITree?] at hex
    | _ + 1, s₀, Ω, ⟨.Local x, _⟩, sp, Ω', s₁, it, _, hex => by
      simp only [extractPlaceExprAtRangeITree?, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl, _⟩
      exact ⟨by simp [dagPrep_evalPlaceExprAtRange?], Nat.le_refl _, fun _ _ h => h⟩
    | _ + 1, s₀, Ω, ⟨.Global gid _, _⟩, sp, Ω', s₁, it, _, hex => by
      simp only [extractPlaceExprAtRangeITree?, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl, _⟩
      exact ⟨by simp [dagPrep_evalPlaceExprAtRange?], Nat.le_refl _, fun _ _ h => h⟩
    | n + 1, s₀, Ω, ⟨.Projection base .Deref, _⟩, sp, Ω', s₁, it, hs₀, hex => by
      simp only [extractPlaceExprAtRangeITree?, Option.map_eq_some_iff, Prod.mk.injEq] at hex
      rcases hex with ⟨⟨sp₀, Ω₀, s₀', it₀⟩, hb, rfl, rfl, rfl, _⟩
      obtain ⟨hdp, hle, hsub⟩ := extractPlaceExprAtRangeITree?_props ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' hs₀ hb
      exact ⟨by simp [dagPrep_evalPlaceExprAtRange?, hdp], hle, hsub⟩
    | n + 1, s₀, Ω, ⟨.Projection base (.Field vid? fid), _⟩, sp, Ω', s₁, it, hs₀, hex => by
      simp only [extractPlaceExprAtRangeITree?, Option.map_eq_some_iff, Prod.mk.injEq] at hex
      rcases hex with ⟨⟨sp₀, Ω₀, s₀', it₀⟩, hb, rfl, rfl, rfl, _⟩
      obtain ⟨hdp, hle, hsub⟩ := extractPlaceExprAtRangeITree?_props ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' hs₀ hb
      exact ⟨by simp [dagPrep_evalPlaceExprAtRange?, hdp], hle, hsub⟩
    | n + 1, s₀, Ω, ⟨.Projection base (.Index op fromEnd), _⟩, sp, Ω', s₁, it, hs₀, hex => by
      rw [extractPlaceExprAtRangeITree?.eq_def] at hex; rw [← Nat.succ_eq_add_one] at hex; dsimp only at hex
      cases hb : extractPlaceExprAtRangeITree? krate opaqueAdts ctx (n + 1) s₀ Ω base with
      | none => rw [hb] at hex; cases hex
      | some p =>
        rcases p with ⟨sp₀, Ω₁, s_b, it_b⟩; rw [hb] at hex; dsimp only at hex
        cases ho : extractOperandAtRangeITree? krate opaqueAdts ctx n s_b Ω₁ op with
        | none => rw [ho] at hex; cases hex
        | some q =>
          rcases q with ⟨v_i, ⟨τ_i, Ω₂, s₁', it_i⟩⟩
          cases τ_i with
          | scalar sc =>
            cases sc with
            | Integer itg =>
              cases itg with
              | Unsigned u =>
                cases u <;> rw [ho] at hex <;> dsimp only at hex <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl, rfl, _⟩
                obtain ⟨hdpB, hleB, hsubB⟩ := extractPlaceExprAtRangeITree?_props ctx (n + 1) s₀ Ω base sp₀ Ω₁ s_b hs₀ hb
                have hs_b : ∀ s t, tebStateHasTypedSym Ω₁ s t = true → s < s_b := fun s t ht =>
                  Nat.lt_of_lt_of_le (hs₀ s t (hsubB s t ht)) hleB
                obtain ⟨hdpO, hleO, hsubO, _⟩ := extractOperandAtRangeITree?_props ctx n s_b Ω₁ op v_i _ Ω₂ s₁' hs_b ho
                refine ⟨?_, Nat.le_trans hleB hleO, fun s t ht => hsubB s t (hsubO s t ht)⟩
                rw [dagPrep_evalPlaceExprAtRange?.eq_def]; simp [hdpB, hdpO]; rfl
              | Signed _ => rw [ho] at hex; cases hex
            | _ => rw [ho] at hex; cases hex
          | _ => rw [ho] at hex; cases hex
    | n + 1, s₀, Ω, ⟨.Projection base (.Subslice fOp tOp fromEnd), _⟩, sp, Ω', s₁, it, hs₀, hex => by
      rw [extractPlaceExprAtRangeITree?.eq_def] at hex; rw [← Nat.succ_eq_add_one] at hex; dsimp only at hex
      cases hb : extractPlaceExprAtRangeITree? krate opaqueAdts ctx (n + 1) s₀ Ω base with
      | none => rw [hb] at hex; cases hex
      | some p =>
        rcases p with ⟨sp₀, Ω₁, s_b, it_b⟩; rw [hb] at hex; dsimp only at hex
        cases hf : extractOperandAtRangeITree? krate opaqueAdts ctx n s_b Ω₁ fOp with
        | none => rw [hf] at hex; cases hex
        | some q₁ =>
          rcases q₁ with ⟨vf, ⟨τf, Ω₂, s_f, it_f⟩⟩
          cases τf with
          | scalar sf =>
            cases sf with
            | Integer itf =>
              cases itf with
              | Unsigned uf =>
                cases uf <;> rw [hf] at hex <;> dsimp only at hex <;> try contradiction
                cases ht : extractOperandAtRangeITree? krate opaqueAdts ctx n s_f Ω₂ tOp with
                | none => rw [ht] at hex; cases hex
                | some q₂ =>
                  rcases q₂ with ⟨vt, ⟨τt, Ω₃, s₁', it_t⟩⟩
                  cases τt with
                  | scalar st =>
                    cases st with
                    | Integer itt =>
                      cases itt with
                      | Unsigned ut =>
                        cases ut <;> rw [ht] at hex <;> dsimp only at hex <;> try contradiction
                        simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl, rfl, _⟩
                        obtain ⟨hdpB, hleB, hsubB⟩ := extractPlaceExprAtRangeITree?_props ctx (n + 1) s₀ Ω base sp₀ Ω₁ s_b hs₀ hb
                        have hs_b : ∀ s t, tebStateHasTypedSym Ω₁ s t = true → s < s_b := fun s t ht' =>
                          Nat.lt_of_lt_of_le (hs₀ s t (hsubB s t ht')) hleB
                        obtain ⟨hdpF, hleF, hsubF, _⟩ := extractOperandAtRangeITree?_props ctx n s_b Ω₁ fOp vf _ Ω₂ s_f hs_b hf
                        have hs_f : ∀ s t, tebStateHasTypedSym Ω₂ s t = true → s < s_f := fun s t ht' =>
                          Nat.lt_of_lt_of_le (hs_b s t (hsubF s t ht')) hleF
                        obtain ⟨hdpT, hleT, hsubT, _⟩ := extractOperandAtRangeITree?_props ctx n s_f Ω₂ tOp vt _ Ω₃ s₁' hs_f ht
                        refine ⟨?_, Nat.le_trans hleB (Nat.le_trans hleF hleT), fun s t ht' => hsubB s t (hsubF s t (hsubT s t ht'))⟩
                        rw [dagPrep_evalPlaceExprAtRange?.eq_def]; simp [hdpB, hdpF, hdpT]; rfl
                      | Signed _ => rw [ht] at hex; cases hex
                    | _ => rw [ht] at hex; cases hex
                  | _ => rw [ht] at hex; cases hex
              | Signed _ => rw [hf] at hex; cases hex
            | _ => rw [hf] at hex; cases hex
          | _ => rw [hf] at hex; cases hex
    | n + 1, s₀, Ω, ⟨.Projection base .PtrMetadata, _⟩, sp, Ω', s₁, it, hs₀, hex => by
      simp only [extractPlaceExprAtRangeITree?, Option.map_eq_some_iff, Prod.mk.injEq] at hex
      rcases hex with ⟨⟨sp₀, Ω₀, s₀', it₀⟩, hb, rfl, rfl, rfl, _⟩
      obtain ⟨hdp, hle, hsub⟩ := extractPlaceExprAtRangeITree?_props ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' hs₀ hb
      exact ⟨by simp [dagPrep_evalPlaceExprAtRange?, hdp], hle, hsub⟩
    | _ + 1, _, _, ⟨.Projection _ (.Offset _ _), _⟩, _, _, _, _, _, hex => by
      simp [extractPlaceExprAtRangeITree?] at hex
  termination_by n _ _ pl => (n, sizeOf pl)

  theorem extractOperandAtRangeITree?_props {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      ∀ (n : Nat) (s₀ : SymId) (Ω : SymState) (op : Operand)
        (v : SymVal) (τ : SymTy) (Ω' : SymState) (s₁ : SymId)
        {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)},
        (∀ s t, tebStateHasTypedSym Ω s t = true → s < s₀) →
        extractOperandAtRangeITree? krate opaqueAdts ctx n s₀ Ω op = some (v, ⟨τ, Ω', s₁, it⟩) →
        dagPrep_evalOperandAtRange? krate opaqueAdts ctx.aliasFuel n s₀ Ω op = some (v, τ, Ω', s₁) ∧
        s₀ ≤ s₁ ∧ (∀ s t, tebStateHasTypedSym Ω' s t = true → tebStateHasTypedSym Ω s t = true) ∧
        (∀ s t, tebValHasTypedSym s t v = true → s < s₁)
    | _, s₀, Ω, .Const c, v, τ, Ω', s₁, it, _, hex => by
      rcases c with ⟨kd, ty⟩
      cases kd with
      | Bool b =>
        cases ty with
        | Scalar sc =>
          cases sc <;> simp only [extractOperandAtRangeITree?, Option.some.injEq, Prod.mk.injEq] at hex <;>
            try contradiction
          rcases hex with ⟨rfl, hsig⟩; cases hsig
          exact ⟨by simp [dagPrep_evalOperandAtRange?], Nat.le_refl _, fun _ _ h => h, fun _ _ h => by simp [tebValHasTypedSym] at h⟩
        | _ => simp [extractOperandAtRangeITree?] at hex
      | Integer iv =>
        rcases iv with ⟨ity, val⟩; cases ity with
        | Unsigned uty =>
          rw [extractOperandAtRangeITree?.eq_def] at hex; dsimp only at hex
          cases hu : UScalar.ofInt? 64 uty val with
          | none => rw [hu] at hex; cases hex
          | some u =>
            rw [hu] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, hsig⟩; cases hsig
            exact ⟨by simp [dagPrep_evalOperandAtRange?, hu], Nat.le_refl _, fun _ _ h => h, fun _ _ h => by simp [tebValHasTypedSym] at h⟩
        | Signed ity =>
          rw [extractOperandAtRangeITree?.eq_def] at hex; dsimp only at hex
          cases hi : IScalar.ofInt? 64 ity val with
          | none => rw [hi] at hex; cases hex
          | some i =>
            rw [hi] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, hsig⟩; cases hsig
            exact ⟨by simp [dagPrep_evalOperandAtRange?, hi], Nat.le_refl _, fun _ _ h => h, fun _ _ h => by simp [tebValHasTypedSym] at h⟩
      | Char ch =>
        cases ty with
        | Scalar sc =>
          cases sc <;> simp only [extractOperandAtRangeITree?, Option.some.injEq, Prod.mk.injEq] at hex <;>
            try contradiction
          rcases hex with ⟨rfl, hsig⟩; cases hsig
          exact ⟨by simp [dagPrep_evalOperandAtRange?], Nat.le_refl _, fun _ _ h => h, fun _ _ h => by simp [tebValHasTypedSym] at h⟩
        | _ => simp [extractOperandAtRangeITree?] at hex
      | FnDef fp =>
        rw [extractOperandAtRangeITree?.eq_def] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, hsig⟩; cases hsig
        exact ⟨by simp [dagPrep_evalOperandAtRange?], Nat.le_refl _, fun _ _ h => h, fun _ _ h => by simp [tebValHasTypedSym] at h⟩
      | Adt var? args =>
        rw [extractOperandAtRangeITree?.eq_def] at hex
        cases var? with | some _ => cases hex | none => cases args with
        | cons _ _ => cases hex
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, hsig⟩; cases hsig
          exact ⟨by simp [dagPrep_evalOperandAtRange?], Nat.le_refl _, fun _ _ h => h, fun _ _ h => by simp [tebValHasTypedSym] at h⟩
      | _ => rw [extractOperandAtRangeITree?.eq_def] at hex; dsimp only at hex; cases hex
    | n, s₀, Ω, .Copy pl, v_copy, τ, Ω', s₁, it, hs₀, hex => by
      rw [extractOperandAtRangeITree?.eq_def] at hex; dsimp only at hex
      cases hp : extractPlaceExprAtRangeITree? krate opaqueAdts ctx n s₀ Ω pl with
      | none => rw [hp] at hex; cases hex
      | some p =>
        rcases p with ⟨sp, Ω_pl, s_pl, it_pl⟩; rw [hp] at hex; dsimp only at hex
        obtain ⟨hbnd', hex⟩ := teb_ite_none_some hex (by simp)
        have hbnd : dagPrep_checkPlaceBounds Ω_pl sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω_pl sp <;> simp_all
        cases hres : resolvePlaceRead? Ω_pl sp 16 with
        | none => rw [hres] at hex; cases hex
        | some t =>
          rw [hres] at hex; dsimp only at hex
          obtain ⟨htg', hex⟩ := teb_ite_none_some hex (by simp)
          have htg : t.isHoleTarget = true := by cases htc : t.isHoleTarget <;> simp_all
          cases hread : t.read? Ω_pl with
          | none => rw [hread] at hex; cases hex
          | some v_raw =>
            cases hty : placeSymTy? krate ctx.aliasFuel pl with
            | none => rw [hread, hty] at hex; cases hex
            | some τ₀ =>
              rw [hread, hty] at hex; dsimp only at hex
              obtain ⟨hcond, hex⟩ := teb_ite_some hex
              rw [Option.map_eq_some_iff] at hex
              rcases hex with ⟨⟨v_c, ns, n'⟩, href, hEq⟩
              obtain ⟨hdpP, hleP, hsubP⟩ := extractPlaceExprAtRangeITree?_props ctx n s₀ Ω pl sp Ω_pl s_pl hs₀ hp
              injection hEq with hv hsig; subst hv; cases hsig
              have hrb := tebRefreshCopyVal?_syms_bound v_raw.stripLoans v_c s_pl n' ns href
              refine ⟨?_, Nat.le_trans hleP hrb.1, hsubP, fun s t ht => ?_⟩
              · rw [dagPrep_evalOperandAtRange?.eq_def]; simp [hdpP, hbnd, hres, htg, hread, hty, hcond, href]
              · exact (hrb.2 s t ht).2
    | n, s₀, Ω, .Move pl, v, τ, Ω', s₁, it, hs₀, hex => by
      rw [extractOperandAtRangeITree?.eq_def] at hex; dsimp only at hex
      cases hp : extractPlaceExprAtRangeITree? krate opaqueAdts ctx n s₀ Ω pl with
      | none => rw [hp] at hex; cases hex
      | some p =>
        rcases p with ⟨sp, Ω_pl, s_pl, it_pl⟩; rw [hp] at hex; dsimp only at hex
        obtain ⟨hbnd', hex⟩ := teb_ite_none_some hex (by simp)
        have hbnd : dagPrep_checkPlaceBounds Ω_pl sp = true := by cases hbc : dagPrep_checkPlaceBounds Ω_pl sp <;> simp_all
        cases hres : resolvePlace? Ω_pl sp 16 with
        | none => rw [hres] at hex; cases hex
        | some hHole =>
          rw [hres] at hex; dsimp only at hex
          obtain ⟨hal', hex⟩ := teb_ite_none_some hex (by simp)
          have hal : noAliasedBoxDerefPtr Ω_pl sp = true ∧ hHole.insideLoanShr = false := by
            cases h1 : noAliasedBoxDerefPtr Ω_pl sp <;> cases h2 : hHole.insideLoanShr <;> simp_all
          cases hread : hHole.read? Ω_pl with
          | none => rw [hread] at hex; cases hex
          | some v₀ =>
            cases hty : placeSymTy? krate ctx.aliasFuel pl with
            | none => rw [hread, hty] at hex; cases hex
            | some τ₀ =>
              rw [hread, hty] at hex; dsimp only at hex
              obtain ⟨hcond, hex⟩ := teb_ite_some hex
              rw [Option.map_eq_some_iff] at hex
              rcases hex with ⟨Ωw, hw, hEq⟩
              obtain ⟨hdpP, hleP, hsubP⟩ := extractPlaceExprAtRangeITree?_props ctx n s₀ Ω pl sp Ω_pl s_pl hs₀ hp
              injection hEq with hv hsig; subst hv; cases hsig
              refine ⟨?_, hleP, fun s t ht => ?_, fun s t ht => ?_⟩
              · rw [dagPrep_evalOperandAtRange?.eq_def]; simp [hdpP, hbnd, hres, hal.1, hal.2, hread, hty, hcond, hw]
              · rcases tebSymHole_write?_hasTypedSym hw ht with h0 | hbot
                · exact hsubP s t h0
                · simp [tebValHasTypedSym] at hbot
              · exact Nat.lt_of_lt_of_le (hs₀ s t (hsubP s t (tebSymHole_read?_hasTypedSym hread ht))) hleP
  termination_by n _ _ op => (n, sizeOf op)
end

mutual
  theorem extractPlaceExprAtRangeITree?_congr {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      ∀ (n : Nat) (s₀ : SymId) (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (Ω' : SymState) (s₁ : SymId)
        {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} (P : SymId → SymTy → Prop),
        tebPlaceExprAtRangeAgreeOk krate opaqueAdts ctx.aliasFuel n s₀ Ω pl = true →
        (∀ s t, tebStateHasTypedSym Ω s t = true → s < s₀) →
        (∀ s t, P s t → s < s₀) →
        extractPlaceExprAtRangeITree? krate opaqueAdts ctx n s₀ Ω pl = some (sp, Ω', s₁, it) →
        ∀ {env₁ env₂ : SymExecEnv ctx}, EnvStateAgreeP Ω P env₁ env₂ →
          ITreeRel (EnvStateAgreeP Ω' P) (it env₁) (it env₂)
    | 0, _, _, _, _, _, _, _, P, _, _, _, hex, _, _, _ => by simp [extractPlaceExprAtRangeITree?] at hex
    | _ + 1, _, Ω, ⟨.Local x, _⟩, sp, Ω', s₁, it, P, _, _, _, hex, env₁, env₂, hagree => by
      simp only [extractPlaceExprAtRangeITree?, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl, rfl⟩; exact ITreeRel.pure hagree
    | _ + 1, _, Ω, ⟨.Global gid _, _⟩, sp, Ω', s₁, it, P, _, _, _, hex, env₁, env₂, hagree => by
      simp only [extractPlaceExprAtRangeITree?, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl, rfl⟩; exact ITreeRel.pure hagree
    | n + 1, s₀, Ω, ⟨.Projection base .Deref, _⟩, sp, Ω', s₁, it, P, hok, hΩ, hP, hex, env₁, env₂, hagree => by
      rw [tebPlaceExprAtRangeAgreeOk.eq_def, ← Nat.succ_eq_add_one] at hok
      simp only [extractPlaceExprAtRangeITree?, Option.map_eq_some_iff, Prod.mk.injEq] at hex
      rcases hex with ⟨⟨sp₀, Ω₀, s₀', it₀⟩, hb, rfl, rfl, rfl, rfl⟩
      exact extractPlaceExprAtRangeITree?_congr ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' P hok hΩ hP hb hagree
    | n + 1, s₀, Ω, ⟨.Projection base (.Field vid? fid), _⟩, sp, Ω', s₁, it, P, hok, hΩ, hP, hex, env₁, env₂, hagree => by
      rw [tebPlaceExprAtRangeAgreeOk.eq_def, ← Nat.succ_eq_add_one] at hok
      simp only [extractPlaceExprAtRangeITree?, Option.map_eq_some_iff, Prod.mk.injEq] at hex
      rcases hex with ⟨⟨sp₀, Ω₀, s₀', it₀⟩, hb, rfl, rfl, rfl, rfl⟩
      exact extractPlaceExprAtRangeITree?_congr ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' P hok hΩ hP hb hagree
    | n + 1, s₀, Ω, ⟨.Projection base (.Index op fromEnd), _⟩, sp, Ω', s₁, it, P, hok, hΩ, hP, hex, env₁, env₂, hagree => by
      rw [extractPlaceExprAtRangeITree?.eq_def] at hex; rw [← Nat.succ_eq_add_one] at hex; dsimp only at hex
      rw [tebPlaceExprAtRangeAgreeOk.eq_def] at hok; rw [← Nat.succ_eq_add_one] at hok
      simp only [Bool.and_eq_true] at hok; rcases hok with ⟨hokB, hokO⟩
      cases hb : extractPlaceExprAtRangeITree? krate opaqueAdts ctx (n + 1) s₀ Ω base with
      | none => rw [hb] at hex; cases hex
      | some p =>
        rcases p with ⟨sp₀, Ω₁, s_b, it_base⟩; rw [hb] at hex; dsimp only at hex
        obtain ⟨hdpB, hleB, hsubB⟩ := extractPlaceExprAtRangeITree?_props ctx (n + 1) s₀ Ω base sp₀ Ω₁ s_b hΩ hb
        rw [hdpB] at hokO; dsimp only at hokO
        cases ho : extractOperandAtRangeITree? krate opaqueAdts ctx n s_b Ω₁ op with
        | none => rw [ho] at hex; cases hex
        | some q =>
          rcases q with ⟨v_idx, ⟨τ_idx, Ω₂, s₁', it_idx⟩⟩
          cases τ_idx with
          | scalar sc =>
            cases sc with
            | Integer it =>
              cases it with
              | Unsigned u =>
                cases u <;> rw [ho] at hex <;> dsimp only at hex <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at hex
                rcases hex with ⟨rfl, rfl, rfl, rfl⟩
                have hΩ₁ : ∀ s t, tebStateHasTypedSym Ω₁ s t = true → s < s_b :=
                  fun s t ht => Nat.lt_of_lt_of_le (hΩ s t (hsubB s t ht)) hleB
                have hP₁ : ∀ s t, P s t → s < s_b := fun s t ht => Nat.lt_of_lt_of_le (hP s t ht) hleB
                refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx (n + 1) s₀ Ω base sp₀ Ω₁ s_b P hokB hΩ hP hb hagree)
                  fun e₁ e₂ h1 => ?_
                refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx n s_b Ω₁ op v_idx (.scalar (.Integer (.Unsigned .Usize))) Ω₂ s₁' P hokO hΩ₁ hP₁ ho h1)
                  fun ⟨e₁', _⟩ ⟨e₂', _⟩ ⟨h2, _, _⟩ => ?_
                exact ITreeRel.pure (h2.mono fun s t ht => by rcases ht with hst | hP'; exact .inl hst; exact .inr (.inl hP'))
              | Signed _ => rw [ho] at hex; cases hex
            | _ => rw [ho] at hex; cases hex
          | _ => rw [ho] at hex; cases hex
    | n + 1, s₀, Ω, ⟨.Projection base (.Subslice fOp tOp fromEnd), _⟩, sp, Ω', s₁, it, P, hok, hΩ, hP, hex, env₁, env₂, hagree => by
      rw [extractPlaceExprAtRangeITree?.eq_def] at hex; rw [← Nat.succ_eq_add_one] at hex; dsimp only at hex
      rw [tebPlaceExprAtRangeAgreeOk.eq_def] at hok; rw [← Nat.succ_eq_add_one] at hok
      simp only [Bool.and_eq_true] at hok; rcases hok with ⟨hokB, hokRest⟩
      cases hb : extractPlaceExprAtRangeITree? krate opaqueAdts ctx (n + 1) s₀ Ω base with
      | none => rw [hb] at hex; cases hex
      | some p =>
        rcases p with ⟨sp₀, Ω₁, s_b, it_base⟩; rw [hb] at hex; dsimp only at hex
        obtain ⟨hdpB, hleB, hsubB⟩ := extractPlaceExprAtRangeITree?_props ctx (n + 1) s₀ Ω base sp₀ Ω₁ s_b hΩ hb
        rw [hdpB] at hokRest; dsimp only [Bool.and_eq_true] at hokRest
        simp only [Bool.and_eq_true] at hokRest; rcases hokRest with ⟨hokF, hokT⟩
        cases hf : extractOperandAtRangeITree? krate opaqueAdts ctx n s_b Ω₁ fOp with
        | none => rw [hf] at hex; cases hex
        | some q₁ =>
          rcases q₁ with ⟨vf, ⟨τf, Ω₂, s_f, it_f⟩⟩
          cases τf with
          | scalar sf =>
            cases sf with
            | Integer itf =>
              cases itf with
              | Unsigned uf =>
                cases uf <;> rw [hf] at hex <;> dsimp only at hex <;> try contradiction
                have hΩ₁ : ∀ s t, tebStateHasTypedSym Ω₁ s t = true → s < s_b :=
                  fun s t ht => Nat.lt_of_lt_of_le (hΩ s t (hsubB s t ht)) hleB
                have hP₁ : ∀ s t, P s t → s < s_b := fun s t ht => Nat.lt_of_lt_of_le (hP s t ht) hleB
                obtain ⟨hdpF, hleF, hsubF, _⟩ := extractOperandAtRangeITree?_props ctx n s_b Ω₁ fOp vf _ Ω₂ s_f hΩ₁ hf
                rw [hdpF] at hokT; dsimp only at hokT
                cases ht : extractOperandAtRangeITree? krate opaqueAdts ctx n s_f Ω₂ tOp with
                | none => rw [ht] at hex; cases hex
                | some q₂ =>
                  rcases q₂ with ⟨vt, ⟨τt, Ω₃, s₁', it_t⟩⟩
                  cases τt with
                  | scalar st =>
                    cases st with
                    | Integer itt =>
                      cases itt with
                      | Unsigned ut =>
                        cases ut <;> rw [ht] at hex <;> dsimp only at hex <;> try contradiction
                        simp only [Option.some.injEq, Prod.mk.injEq] at hex
                        rcases hex with ⟨rfl, rfl, rfl, rfl⟩
                        have hΩ₂ : ∀ s t, tebStateHasTypedSym Ω₂ s t = true → s < s_f :=
                          fun s t ht' => Nat.lt_of_lt_of_le (hΩ₁ s t (hsubF s t ht')) hleF
                        have hP₂ : ∀ s t, P s t → s < s_f := fun s t ht' => Nat.lt_of_lt_of_le (hP₁ s t ht') hleF
                        refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx (n + 1) s₀ Ω base sp₀ Ω₁ s_b P hokB hΩ hP hb hagree)
                          fun e₁ e₂ h1 => ?_
                        refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx n s_b Ω₁ fOp vf (.scalar (.Integer (.Unsigned .Usize))) Ω₂ s_f P hokF hΩ₁ hP₁ hf h1)
                          fun ⟨e₁', _⟩ ⟨e₂', _⟩ ⟨h2, _, _⟩ => ?_
                        have h2' := h2.mono fun s t hm => by rcases hm with hst | hP'; exact .inl hst; exact .inr (.inl hP')
                        refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx n s_f Ω₂ tOp vt (.scalar (.Integer (.Unsigned .Usize))) Ω₃ s₁' P hokT hΩ₂ hP₂ ht h2')
                          fun ⟨e₁'', _⟩ ⟨e₂'', _⟩ ⟨h3, _, _⟩ => ?_
                        exact ITreeRel.pure (h3.mono fun s t hm => by rcases hm with hst | hP'; exact .inl hst; exact .inr (.inl hP'))
                      | Signed _ => rw [ht] at hex; cases hex
                    | _ => rw [ht] at hex; cases hex
                  | _ => rw [ht] at hex; cases hex
              | Signed _ => rw [hf] at hex; cases hex
            | _ => rw [hf] at hex; cases hex
          | _ => rw [hf] at hex; cases hex
    | n + 1, s₀, Ω, ⟨.Projection base .PtrMetadata, _⟩, sp, Ω', s₁, it, P, hok, hΩ, hP, hex, env₁, env₂, hagree => by
      rw [tebPlaceExprAtRangeAgreeOk.eq_def, ← Nat.succ_eq_add_one] at hok
      simp only [extractPlaceExprAtRangeITree?, Option.map_eq_some_iff, Prod.mk.injEq] at hex
      rcases hex with ⟨⟨sp₀, Ω₀, s₀', it₀⟩, hb, rfl, rfl, rfl, rfl⟩
      exact extractPlaceExprAtRangeITree?_congr ctx (n + 1) s₀ Ω base sp₀ Ω₀ s₀' P hok hΩ hP hb hagree
    | _ + 1, _, _, ⟨.Projection _ (.Offset _ _), _⟩, _, _, _, _, _, _, _, _, hex, _, _, _ => by
      simp [extractPlaceExprAtRangeITree?] at hex
  termination_by n _ _ pl => (n, sizeOf pl)

  theorem extractOperandAtRangeITree?_congr {Eff : Effect.{0}} {krate : Crate}
      {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
      ∀ (n : Nat) (s₀ : SymId) (Ω : SymState) (op : Operand) (v : SymVal) (τ : SymTy) (Ω' : SymState) (s₁ : SymId)
        {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
        (P : SymId → SymTy → Prop),
        tebOperandAtRangeAgreeOk krate opaqueAdts ctx.aliasFuel n s₀ Ω op = true →
        (∀ s t, tebStateHasTypedSym Ω s t = true → s < s₀) →
        (∀ s t, P s t → s < s₀) →
        extractOperandAtRangeITree? krate opaqueAdts ctx n s₀ Ω op = some (v, ⟨τ, Ω', s₁, it⟩) →
        ∀ {env₁ env₂ : SymExecEnv ctx}, EnvStateAgreeP Ω P env₁ env₂ →
          ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
            EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧
            a₁ = a₂ ∧
            (∀ s t, tebValHasTypedSym s t v = true → (e₁.vals s t).isSome = true))
          (it env₁) (it env₂)
    | _, _, Ω, .Const c, v, τ, Ω', s₁, it, P, _, _, _, hex, env₁, env₂, hagree => by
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
        cases ty with
        | Scalar sc =>
          cases sc <;> simp only [extractOperandAtRangeITree?, Option.some.injEq, Prod.mk.injEq] at hex <;>
            try contradiction
          rcases hex with ⟨rfl, hsig⟩; cases hsig; exact hfin (fun _ _ h => by simp [tebValHasTypedSym] at h)
        | _ => simp [extractOperandAtRangeITree?] at hex
      | Integer iv =>
        rcases iv with ⟨ity, val⟩; cases ity with
        | Unsigned uty =>
          rw [extractOperandAtRangeITree?.eq_def] at hex; dsimp only at hex
          cases hu : UScalar.ofInt? 64 uty val with
          | none => rw [hu] at hex; cases hex
          | some u =>
            rw [hu] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, hsig⟩; cases hsig; exact hfin (fun _ _ h => by simp [tebValHasTypedSym] at h)
        | Signed ity =>
          rw [extractOperandAtRangeITree?.eq_def] at hex; dsimp only at hex
          cases hi : IScalar.ofInt? 64 ity val with
          | none => rw [hi] at hex; cases hex
          | some i =>
            rw [hi] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, hsig⟩; cases hsig; exact hfin (fun _ _ h => by simp [tebValHasTypedSym] at h)
      | Char ch =>
        cases ty with
        | Scalar sc =>
          cases sc <;> simp only [extractOperandAtRangeITree?, Option.some.injEq, Prod.mk.injEq] at hex <;>
            try contradiction
          rcases hex with ⟨rfl, hsig⟩; cases hsig; exact hfin (fun _ _ h => by simp [tebValHasTypedSym] at h)
        | _ => simp [extractOperandAtRangeITree?] at hex
      | FnDef fp =>
        rw [extractOperandAtRangeITree?.eq_def] at hex; dsimp only at hex
        simp only [Option.some.injEq, Prod.mk.injEq] at hex
        rcases hex with ⟨rfl, hsig⟩; cases hsig; exact hfin (fun _ _ h => by simp [tebValHasTypedSym] at h)
      | Adt var? args =>
        rw [extractOperandAtRangeITree?.eq_def] at hex; dsimp only at hex
        cases var? with
        | some _ => cases hex
        | none =>
          cases args with
          | cons _ _ => cases hex
          | nil =>
            dsimp only at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, hsig⟩; cases hsig; exact hfin (fun _ _ h => by simp [tebValHasTypedSym] at h)
      | _ => rw [extractOperandAtRangeITree?.eq_def] at hex; dsimp only at hex; cases hex
    | n, s₀, Ω, .Copy pl, v_copy, τ, Ω', s₁, it, P, hok, hΩ, hP, hex, env₁, env₂, hagree => by
      rw [extractOperandAtRangeITree?.eq_def] at hex; dsimp only at hex
      rw [tebOperandAtRangeAgreeOk.eq_def] at hok; simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hokP, hokNosa⟩
      cases hp : extractPlaceExprAtRangeITree? krate opaqueAdts ctx n s₀ Ω pl with
      | none => rw [hp] at hex; cases hex
      | some p =>
        rcases p with ⟨sp, Ω_pl, s_pl, it_pl⟩; rw [hp] at hex; dsimp only at hex
        obtain ⟨hdpP, hleP, hsubP⟩ := extractPlaceExprAtRangeITree?_props ctx n s₀ Ω pl sp Ω_pl s_pl hΩ hp
        rw [hdpP] at hokNosa; dsimp only at hokNosa
        split at hex <;> try contradiction
        cases hres : resolvePlaceRead? Ω_pl sp 16 with
        | none => rw [hres] at hex; cases hex
        | some t =>
          rw [hres] at hex hokNosa; dsimp only at hex hokNosa
          by_cases htg : t.isHoleTarget
          · simp only [htg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
            cases hread : t.read? Ω_pl with
            | none => rw [hread] at hex; cases hex
            | some v_raw =>
              cases hty : placeSymTy? krate ctx.aliasFuel pl with
              | none => rw [hread, hty] at hex; cases hex
              | some τ₀ =>
                rw [hread, hty] at hex hokNosa; dsimp only at hex hokNosa
                split at hex <;> try contradiction
                simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
                rcases hex with ⟨⟨v_c, ns, n'⟩, href, rfl, hsig⟩
                cases hsig
                refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx n s₀ Ω pl sp Ω' s_pl P hokP hΩ hP hp hagree)
                  fun e₁ e₂ h1 => ?_
                have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω'
                  (fun s t ht' => h1.2.2.2 s t (.inl ht')) 32 v_raw.stripLoans τ hokNosa
                  (fun s t ht' => h1.2.2.2 s t (.inl (tebReadTarget_read?_hasTypedSym htg hread (tebValHasTypedSym_stripLoans ht'))))
                dsimp only; rw [hev]
                cases heval : evalSymValFn? krate opaqueAdts ctx Ω' e₂.vals 32 v_raw.stripLoans τ with
                | none => exact ITreeRel.ub _ _
                | some a =>
                  have hsom1 : ∀ s t, tebValHasTypedSym s t v_raw.stripLoans = true → (e₁.vals s t).isSome = true :=
                    evalSymValFn?_some_hasTypedSym_isSome ctx Ω' e₁.vals 32 v_raw.stripLoans τ a hokNosa (hev.trans heval)
                  have hQPfr : ∀ σ τ', (tebStateHasTypedSym Ω' σ τ' = true ∨ P σ τ') → σ < s_pl := fun σ τ' hm =>
                    Nat.lt_of_lt_of_le (hm.elim (fun hs => hΩ σ τ' (hsubP σ τ' hs)) (hP σ τ')) hleP
                  have hvFr : ∀ σ τ', tebValHasTypedSym σ τ' v_raw.stripLoans = true → σ < s_pl := fun σ τ' hm =>
                    Nat.lt_of_lt_of_le (hΩ σ τ' (hsubP σ τ' (tebReadTarget_read?_hasTypedSym htg hread (tebValHasTypedSym_stripLoans hm)))) hleP
                  have hcongr := tebApplyCopyUpd_agree ctx v_raw.stripLoans
                    (fun s t => tebStateHasTypedSym Ω' s t = true ∨ P s t) h1.2.2.2 v_c s_pl n' ns
                    hQPfr hvFr href
                    (fun s t ht' => ⟨h1.2.2.2 s t (.inl (tebReadTarget_read?_hasTypedSym htg hread (tebValHasTypedSym_stripLoans ht'))), hsom1 s t ht'⟩)
                  refine ITreeRel.pure ⟨⟨h1.1, h1.2.1, h1.2.2.1, ?_⟩, rfl, ?_⟩
                  · exact hcongr.mono fun s t hm => by
                      rcases hm with hst | hP' | hnew
                      · exact .inl (.inl hst)
                      · exact .inl (.inr hP')
                      · exact .inr hnew
                  · exact tebApplyCopyUpd_out_isSome ctx v_raw.stripLoans v_c s_pl n' ns e₁.vals hvFr href hsom1
          · simp [htg] at hex
    | n, s₀, Ω, .Move pl, v, τ, Ω', s₁, it, P, hok, hΩ, hP, hex, env₁, env₂, hagree => by
      rw [extractOperandAtRangeITree?.eq_def] at hex; dsimp only at hex
      rw [tebOperandAtRangeAgreeOk.eq_def] at hok; simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hokP, hokNosa⟩
      cases hp : extractPlaceExprAtRangeITree? krate opaqueAdts ctx n s₀ Ω pl with
      | none => rw [hp] at hex; cases hex
      | some p =>
        rcases p with ⟨sp, Ω_pl, s_pl, it_pl⟩; rw [hp] at hex; dsimp only at hex
        obtain ⟨hdpP, hleP, hsubP⟩ := extractPlaceExprAtRangeITree?_props ctx n s₀ Ω pl sp Ω_pl s_pl hΩ hp
        rw [hdpP] at hokNosa; dsimp only at hokNosa
        split at hex <;> try contradiction
        cases hres : resolvePlace? Ω_pl sp 16 with
        | none => rw [hres] at hex; cases hex
        | some hHole =>
          rw [hres] at hex hokNosa; dsimp only at hex hokNosa
          split at hex <;> try contradiction
          cases hread : hHole.read? Ω_pl with
          | none => rw [hread] at hex; cases hex
          | some v₀ =>
            cases hty : placeSymTy? krate ctx.aliasFuel pl with
            | none => rw [hread, hty] at hex; cases hex
            | some τ₀ =>
              rw [hread, hty] at hex hokNosa; dsimp only at hex hokNosa
              split at hex <;> try contradiction
              simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
              rcases hex with ⟨Ωw, hw, rfl, hsig⟩
              cases hsig
              refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx n s₀ Ω pl sp Ω_pl s₁ P hokP hΩ hP hp hagree)
                fun e₁ e₂ h1 => ?_
              have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω_pl
                (fun s t ht' => h1.2.2.2 s t (.inl ht')) 32 v₀ τ hokNosa
                (fun s t ht' => h1.2.2.2 s t (.inl (tebSymHole_read?_hasTypedSym hread ht')))
              dsimp only; rw [hev]
              cases heval : evalSymValFn? krate opaqueAdts ctx Ω_pl e₂.vals 32 v₀ τ with
              | none => exact ITreeRel.ub _ _
              | some a =>
                have hsom1 : ∀ s t, tebValHasTypedSym s t v₀ = true → (e₁.vals s t).isSome = true :=
                  evalSymValFn?_some_hasTypedSym_isSome ctx Ω_pl e₁.vals 32 v₀ τ a hokNosa (hev.trans heval)
                refine ITreeRel.pure ⟨h1.mono (fun s t ht => ?_), rfl, hsom1⟩
                rcases ht with hw' | (hP' | hv')
                · rcases tebSymHole_write?_hasTypedSym hw hw' with h0 | hbot
                  · exact .inl h0
                  · simp [tebValHasTypedSym] at hbot
                · exact .inr hP'
                · exact .inl (tebSymHole_read?_hasTypedSym hread hv')
  termination_by n _ _ op => (n, sizeOf op)
end

theorem extractPlaceExprITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)} (P : SymId → SymTy → Prop)
    (hok : tebPlaceExprAgreeOk krate opaqueAdts ctx.aliasFuel Ω pl = true)
    (hP : ∀ s t, P s t → s < Ω.freshSym)
    (hex : extractPlaceExprITree? krate opaqueAdts ctx Ω pl = some (sp, Ω', it))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (EnvStateAgreeP Ω' P) (it env₁) (it env₂) := by
  simp only [extractPlaceExprITree?, Option.map_eq_some_iff, Prod.mk.injEq] at hex
  rcases hex with ⟨⟨sp', Ω'', s₁, it'⟩, h, rfl, rfl, rfl⟩
  exact extractPlaceExprAtRangeITree?_congr ctx 16 Ω.freshSym Ω pl sp' Ω'' s₁ P hok
    (fun _ _ ht => tebStateHasTypedSym_lt_freshSym ht) hP h hagree

theorem extractOperandITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {op : Operand} {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hok : tebOperandAgreeOk krate opaqueAdts ctx.aliasFuel Ω op = true)
    (hP : ∀ s t, P s t → s < Ω.freshSym)
    (hex : extractOperandITree? krate opaqueAdts ctx Ω op = some (v, ⟨τ, Ω', it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧
      a₁ = a₂ ∧
      (∀ s t, tebValHasTypedSym s t v = true → (e₁.vals s t).isSome = true))
      (it env₁) (it env₂) := by
  simp only [extractOperandITree?, Option.map_eq_some_iff] at hex
  rcases hex with ⟨⟨v', ⟨τ', Ω'', s₁, it'⟩⟩, h, hEq⟩
  injection hEq with hv hsig; subst hv; cases hsig
  exact extractOperandAtRangeITree?_congr ctx 16 Ω.freshSym Ω op v' τ' Ω'' s₁ P hok
    (fun _ _ ht => tebStateHasTypedSym_lt_freshSym ht) hP h hagree

theorem extractOperandsRangeITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
    ∀ (ops : List Operand) (τs : List SymTy) (s₀ s₁ : SymId) (Ω Ω' : SymState) (vs : List SymVal)
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
      (P : SymId → SymTy → Prop),
      tebOperandsRangeAgreeOk krate opaqueAdts ctx.aliasFuel s₀ Ω ops τs = true →
      (∀ s t, tebStateHasTypedSym Ω s t = true → s < s₀) →
      (∀ s t, P s t → s < s₀) →
      extractOperandsRangeITree? krate opaqueAdts ctx s₀ Ω ops τs = some (vs, Ω', s₁, it) →
      ∀ {env₁ env₂ : SymExecEnv ctx}, EnvStateAgreeP Ω P env₁ env₂ →
        ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
          EnvStateAgreeP Ω' (fun s t => P s t ∨ ∃ v ∈ vs, tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
          (it env₁) (it env₂)
  | [], [], s₀, s₁, Ω, Ω', vs, it, P, _, _, _, hex, env₁, env₂, hagree => by
    simp only [extractOperandsRangeITree?, Option.some.injEq, Prod.mk.injEq] at hex
    rcases hex with ⟨rfl, rfl, rfl, rfl⟩
    exact ITreeRel.pure ⟨hagree.mono (fun s t ht => by rcases ht with h0 | (hP' | ⟨_, hc, _⟩); exact .inl h0; exact .inr hP'; cases hc), rfl⟩
  | [op], [τ], s₀, s₁, Ω, Ω', vs, it, P, hok, hΩ, hP, hex, env₁, env₂, hagree => by
    dsimp only [extractOperandsRangeITree?] at hex
    cases ho : extractOperandRangeITree? krate opaqueAdts ctx s₀ Ω op with
    | none => rw [ho] at hex; cases hex
    | some p =>
      rcases p with ⟨v, ⟨τ', Ω₁, s₁', it_op⟩⟩; rw [ho] at hex; dsimp only at hex
      split at hex <;> try contradiction
      rename_i heq
      simp only [Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, rfl, rfl, rfl⟩
      have hopCongr := extractOperandAtRangeITree?_congr ctx 16 s₀ Ω op v τ' Ω₁ s₁' P hok hΩ hP ho hagree
      have hmonoP : ∀ {e₁ e₂ : SymExecEnv ctx},
          EnvStateAgreeP Ω₁ (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ →
          EnvStateAgreeP Ω₁ (fun s t => P s t ∨ ∃ w ∈ [v], tebValHasTypedSym s t w = true) e₁ e₂ :=
        fun h1 => h1.mono fun s t ht => by
          rcases ht with h0 | (hP' | ⟨w, hw, hwt⟩)
          · exact .inl h0
          · exact .inr (.inl hP')
          · simp only [List.mem_singleton] at hw; subst hw; exact .inr (.inr hwt)
      by_cases hEq : τ' = τ
      · subst hEq; simp only [↓reduceDIte]
        exact ITreeRel.mono (fun ⟨_, _⟩ ⟨_, _⟩ ⟨h1, ha, _⟩ => ⟨hmonoP h1, ha⟩) hopCongr
      · simp only [hEq, ↓reduceDIte]
        refine ITreeRel.bind hopCongr fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
        subst ha; exact ITreeRel.pure ⟨hmonoP h1, rfl⟩
  | op₁ :: op₂ :: ops, τ₁ :: τ₂ :: τs, s₀, s₂, Ω, Ω', vs, it, P, hok, hΩ, hP, hex, env₁, env₂, hagree => by
    dsimp only [extractOperandsRangeITree?] at hex
    dsimp only [tebOperandsRangeAgreeOk] at hok
    simp only [Bool.and_eq_true] at hok; rcases hok with ⟨hok1, hokRest⟩
    cases ho : extractOperandRangeITree? krate opaqueAdts ctx s₀ Ω op₁ with
    | none => rw [ho] at hex; cases hex
    | some p =>
      rcases p with ⟨v₁, ⟨τ₁', Ω₁, s₁, it₁⟩⟩; rw [ho] at hex; dsimp only at hex
      split at hex <;> try contradiction
      rename_i heq
      rw [Option.map_eq_some_iff] at hex
      rcases hex with ⟨⟨vs', Ω₂, s₂', it₂⟩, hrest, hEq2⟩
      injection hEq2 with hvs hEq3; injection hEq3 with hΩ2 hEq4; injection hEq4 with hs2 hit2
      subst hvs hΩ2 hs2 hit2
      obtain ⟨hdp1, hle1, hsub1, hbv1⟩ := extractOperandAtRangeITree?_props ctx 16 s₀ Ω op₁ v₁ τ₁' Ω₁ s₁ hΩ ho
      rw [hdp1] at hokRest; dsimp only at hokRest
      have hΩ₁ : ∀ s t, tebStateHasTypedSym Ω₁ s t = true → s < s₁ :=
        fun s t ht => Nat.lt_of_lt_of_le (hΩ s t (hsub1 s t ht)) hle1
      have hP₁ : ∀ s t, (P s t ∨ tebValHasTypedSym s t v₁ = true) → s < s₁ := fun s t ht =>
        ht.elim (fun h0 => Nat.lt_of_lt_of_le (hP s t h0) hle1) (hbv1 s t)
      let hc := ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq heq.2)
      have hit₁ : ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
            EnvStateAgreeP Ω₁ (fun s t => P s t ∨ tebValHasTypedSym s t v₁ = true) e₁ e₂ ∧ a₁ = a₂)
          ((if h : τ₁' = τ₁ then h ▸ it₁ else fun env => do let (e, a) ← it₁ env; pure (e, cast hc a)) env₁)
          ((if h : τ₁' = τ₁ then h ▸ it₁ else fun env => do let (e, a) ← it₁ env; pure (e, cast hc a)) env₂) := by
        have hc1 := extractOperandAtRangeITree?_congr ctx 16 s₀ Ω op₁ v₁ τ₁' Ω₁ s₁ P hok1 hΩ hP ho hagree
        by_cases hEq : τ₁' = τ₁
        · subst hEq; simp only [↓reduceDIte]
          exact ITreeRel.mono (fun ⟨_, _⟩ ⟨_, _⟩ ⟨h1, ha, _⟩ => ⟨h1, ha⟩) hc1
        · simp only [hEq, ↓reduceDIte]
          refine ITreeRel.bind hc1 fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
          subst ha; exact ITreeRel.pure ⟨h1, rfl⟩
      refine ITreeRel.bind hit₁ fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha1⟩ => ?_
      subst ha1
      refine ITreeRel.bind (extractOperandsRangeITree?_congr ctx (op₂ :: ops) (τ₂ :: τs) s₁ s₂' Ω₁ Ω₂ vs'
          (fun s t => P s t ∨ tebValHasTypedSym s t v₁ = true) hokRest hΩ₁ hP₁ hrest h1)
        fun ⟨e₁', tl₁⟩ ⟨e₂', tl₂⟩ ⟨h2, ha2⟩ => ?_
      subst ha2
      refine ITreeRel.pure ⟨h2.mono (fun s t ht => ?_), rfl⟩
      rcases ht with h0 | (hP' | ⟨w, hw, hwt⟩)
      · exact .inl h0
      · exact .inr (.inl (.inl hP'))
      · rcases List.mem_cons.mp hw with rfl | htl
        · exact .inr (.inl (.inr hwt))
        · exact .inr (.inr ⟨w, htl, hwt⟩)
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, hex, _, _, _
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, hex, _, _, _ => by
    simp [extractOperandsRangeITree?] at hex
  | [_], _ :: _ :: _, _, _, _, _, _, _, _, _, _, _, hex, _, _, _
  | _ :: _ :: _, [_], _, _, _, _, _, _, _, _, _, _, hex, _, _, _ => by
    simp [extractOperandsRangeITree?] at hex

theorem extractOperandsITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {ops : List Operand} {τs : List SymTy} {Ω Ω' : SymState} {vs : List SymVal}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
    (P : SymId → SymTy → Prop)
    (hok : tebOperandsAgreeOk krate opaqueAdts ctx.aliasFuel Ω ops τs = true)
    (hP : ∀ s t, P s t → s < Ω.freshSym)
    (hex : extractOperandsITree? krate opaqueAdts ctx Ω ops τs = some (vs, Ω', it))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ ∃ v ∈ vs, tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  simp only [extractOperandsITree?, Option.map_eq_some_iff, Prod.mk.injEq] at hex
  rcases hex with ⟨⟨vs', Ω'', s₁, it'⟩, h, rfl, hΩeq, rfl⟩
  subst hΩeq
  exact extractOperandsRangeITree?_congr ctx ops τs Ω.freshSym s₁ Ω Ω'' vs' P hok
    (fun _ _ ht => tebStateHasTypedSym_lt_freshSym ht) hP h hagree

private theorem tebEvalSymVal_eq_of_match {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    {Γ₁ Γ₂ : SymValEnv ctx} (hv : EnvValsAgreePred (fun s t => tebStateHasTypedSym Ω s t = true) Γ₁ Γ₂)
    (v : SymVal) {ty₁ ty₂ : SymTy} (heq : ty₁ = ty₂)
    (hnosa : tebNoSliceAsArrayFn krate opaqueAdts ctx.aliasFuel Ω 32 v ty₁ = true)
    (hvt : ∀ s t, tebValHasTypedSym s t v = true → tebStateHasTypedSym Ω s t = true) :
    evalSymValFn? krate opaqueAdts ctx Ω Γ₁ 32 v ty₂ =
      evalSymValFn? krate opaqueAdts ctx Ω Γ₂ 32 v ty₂ := by
  subst heq; exact evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω hv 32 v ty₁ hnosa (fun s t ht => hv s t (hvt s t ht))

theorem extractRvalRefRangeITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {bk : BorrowKind} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hok : tebRvalRefRangeAgreeOk krate opaqueAdts ctx.aliasFuel s₀ Ω pl bk destTy? = true)
    (hΩ : ∀ s t, tebStateHasTypedSym Ω s t = true → s < s₀)
    (hP : ∀ s t, P s t → s < s₀)
    (hex : extractRvalRefRangeITree? krate opaqueAdts ctx s₀ Ω pl bk destTy? = some (v, ⟨τ, Ω', s₁, it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  dsimp only [tebRvalRefRangeAgreeOk] at hok
  simp only [Bool.and_eq_true] at hok; rcases hok with ⟨hokP, hokRest⟩
  cases bk with
  | Shared =>
    dsimp only [extractRvalRefRangeITree?] at hex
    cases hp : extractPlaceExprRangeITree? krate opaqueAdts ctx s₀ Ω pl with
    | none => rw [hp] at hex; cases hex
    | some p =>
      rcases p with ⟨sp, Ω₁, s_pl, it_pl⟩; rw [hp] at hex; dsimp only at hex
      obtain ⟨hdpP, _, _⟩ := extractPlaceExprAtRangeITree?_props ctx 16 s₀ Ω pl sp Ω₁ s_pl hΩ hp
      rw [show dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl = some (sp, Ω₁, s_pl) from hdpP] at hokRest; dsimp only at hokRest
      by_cases hbnd : dagPrep_checkPlaceBounds Ω₁ sp
      · simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
        cases hreuse : extractRefSharedReuseITree? krate opaqueAdts ctx Ω₁ sp pl destTy? it_pl with
        | some q =>
          rcases q with ⟨v_q, ⟨τ_q, Ω_q, it_q⟩⟩
          rw [hreuse, Option.orElse_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hex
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
                    have hdpReuse : dagPrep_evalRefSharedReuse? krate opaqueAdts ctx.aliasFuel Ω₁ sp pl destTy? ≠ none := by
                      dsimp only [dagPrep_evalRefSharedReuse?]
                      simp only [hres, htg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrd, hpt]
                      split at hreuse <;> simp_all
                    cases hdr : dagPrep_evalRefSharedReuse? krate opaqueAdts ctx.aliasFuel Ω₁ sp pl destTy? with
                    | none => exact absurd hdr hdpReuse
                    | some _ =>
                      rw [hdr] at hokRest; dsimp only at hokRest
                      rw [hres] at hokRest; dsimp only at hokRest
                      rw [hrd, hpt] at hokRest; dsimp only at hokRest
                      clear hreuse
                      refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx 16 s₀ Ω pl sp Ω₁ s₁ P hokP hΩ hP hp hagree) fun e₁ e₂ h1 => ?_
                      dsimp only
                      rw [tebEvalSymVal_eq_of_match ctx Ω₁ (fun s t ht' => h1.2.2.2 s t (.inl ht')) snap ?_ hokRest
                        (fun s t ht' => tebReadTarget_read?_hasTypedSym htg hrd (by simpa [tebValHasTypedSym] using ht'))]
                      rotate_left; cases destTy? with | none => rfl | some dt => cases dt with | ref _ _ rk => cases rk <;> rfl | _ => rfl
                      cases evalSymValFn? krate opaqueAdts ctx Ω₁ e₂.vals 32 snap _ with
                      | none => exact ITreeRel.ub _ _
                      | some a =>
                        have hm' := tebMintFreshLoan_agree' Ω₁.allLoans ℓ h1.1 h1.2.1 h1.2.2.1
                        refine ITreeRel.pure ⟨⟨hm'.1, hm'.2.1, hm'.2.2.1, fun s t hm => by
                          rw [hm'.2.2.2.1, hm'.2.2.2.2]
                          exact h1.2.2.2 s t (by
                            rcases hm with h0 | (hP' | hV)
                            · exact .inl h0
                            · exact .inr hP'
                            · simp [tebValHasTypedSym] at hV)⟩, rfl⟩
                  | _ => cases hreuse
            · simp [htg] at hreuse
        | none =>
          rw [hreuse, Option.orElse_none, Option.map_eq_some_iff] at hex
          rcases hex with ⟨⟨v₀, ⟨τ₀, Ω₀, it₀⟩⟩, hexA, hEq⟩
          injection hEq with hv hsig; subst hv; cases hsig
          have hdpReuseNone : dagPrep_evalRefSharedReuse? krate opaqueAdts ctx.aliasFuel Ω₁ sp pl destTy? = none := by
            dsimp only [dagPrep_evalRefSharedReuse?]; dsimp only [extractRefSharedReuseITree?] at hreuse
            cases hrr : resolvePlaceRead? Ω₁ sp 16 with
            | none => rfl
              | some t =>
                rw [hrr] at hreuse; dsimp only at hreuse ⊢
                cases htg : t.isHoleTarget with
                | false => rfl
                | true =>
                  simp only [htg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hreuse ⊢
                  cases hrd : t.read? Ω₁ with
                  | none => rfl
                  | some vr =>
                    cases hpt : placeSymTy? krate ctx.aliasFuel pl with
                    | none => cases vr <;> rfl
                    | some _ => rw [hrd, hpt] at hreuse; cases vr <;> first | rfl | (dsimp only at hreuse ⊢; split at hreuse <;> simp_all)
          rw [hdpReuseNone] at hokRest; dsimp only at hokRest
          dsimp only [extractRefSharedAllocITree?] at hexA
          cases hres : resolvePlace? Ω₁ sp 16 with
          | none => rw [hres] at hexA; cases hexA
          | some h =>
            rw [hres] at hexA hokRest; dsimp only at hexA hokRest
            obtain ⟨_, hexA⟩ := teb_ite_none_some hexA (by simp)
            cases hrd : h.read? Ω₁ <;> cases hpt : placeSymTy? krate ctx.aliasFuel pl <;>
              rw [hrd, hpt] at hexA <;> try cases hexA
            rename_i v_h ty_pl; rw [hrd, hpt] at hokRest; dsimp only at hexA hokRest
            obtain ⟨_, hexA⟩ := teb_ite_some hexA
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hexA
            rcases hexA with ⟨Ωw, hw, rfl, hsig⟩; cases hsig
            refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx 16 s₀ Ω pl sp Ω₁ s₁ P hokP hΩ hP hp hagree) fun e₁ e₂ h1 => ?_
            dsimp only
            rw [tebEvalSymVal_eq_of_match ctx Ω₁ (fun s t ht' => h1.2.2.2 s t (.inl ht')) v_h ?_ hokRest
              (fun s t ht' => tebSymHole_read?_hasTypedSym hrd ht')]
            rotate_left; cases destTy? with | none => rfl | some dt => cases dt with | ref _ _ rk => cases rk <;> rfl | _ => rfl
            cases evalSymValFn? krate opaqueAdts ctx Ω₁ e₂.vals 32 v_h _ with
            | none => exact ITreeRel.ub _ _
            | some a =>
              have hm' := tebMintFreshLoan_agree' Ω₁.allLoans Ω₁.freshLoan h1.1 h1.2.1 h1.2.2.1
              refine ITreeRel.pure ⟨⟨hm'.1, hm'.2.1, hm'.2.2.1, fun s t hm => by
                rw [hm'.2.2.2.1, hm'.2.2.2.2]
                refine h1.2.2.2 s t ?_
                rcases hm with hw' | (hP' | hV)
                · rcases tebSymHole_write?_hasTypedSym hw hw' with h0 | hls
                  · exact .inl h0
                  · exact .inl (tebSymHole_read?_hasTypedSym hrd (by simpa [tebValHasTypedSym] using hls))
                · exact .inr hP'
                · simp [tebValHasTypedSym] at hV⟩, rfl⟩
      · simp [hbnd] at hex
  | Mut | UniqueImmutable =>
    dsimp only [extractRvalRefRangeITree?] at hex
    cases hp : extractPlaceExprRangeITree? krate opaqueAdts ctx s₀ Ω pl with
    | none => rw [hp] at hex; cases hex
    | some p =>
      rcases p with ⟨sp, Ω₁, s_pl, it_pl⟩; rw [hp] at hex; dsimp only at hex
      obtain ⟨hdpP, _, _⟩ := extractPlaceExprAtRangeITree?_props ctx 16 s₀ Ω pl sp Ω₁ s_pl hΩ hp
      rw [show dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl = some (sp, Ω₁, s_pl) from hdpP] at hokRest; dsimp only at hokRest
      obtain ⟨_, hex⟩ := teb_ite_none_some hex (by simp)
      cases hres : resolvePlace? Ω₁ sp 16 with
      | none => rw [hres] at hex; cases hex
      | some h =>
        rw [hres] at hex hokRest; dsimp only at hex hokRest
        obtain ⟨_, hex⟩ := teb_ite_none_some hex (by simp)
        cases hrd : h.read? Ω₁ <;> cases hpt : placeSymTy? krate ctx.aliasFuel pl <;>
          rw [hrd, hpt] at hex <;> try cases hex
        rename_i v_h ty_pl; rw [hrd, hpt] at hokRest; dsimp only at hex hokRest
        obtain ⟨_, hex⟩ := teb_ite_some hex
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
        rcases hex with ⟨Ωw, hw, rfl, hsig⟩; cases hsig
        refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx 16 s₀ Ω pl sp Ω₁ s₁ P hokP hΩ hP hp hagree) fun e₁ e₂ h1 => ?_
        dsimp only
        rw [tebEvalSymVal_eq_of_match ctx Ω₁ (fun s t ht' => h1.2.2.2 s t (.inl ht')) v_h ?_ hokRest
          (fun s t ht' => tebSymHole_read?_hasTypedSym hrd ht')]
        rotate_left; cases destTy? with | none => rfl | some dt => cases dt with | ref _ _ rk => cases rk <;> rfl | _ => rfl
        cases evalSymValFn? krate opaqueAdts ctx Ω₁ e₂.vals 32 v_h _ with
        | none => exact ITreeRel.ub _ _
        | some a =>
          have hm' := tebMintFreshLoan_agree' Ω₁.allLoans Ω₁.freshLoan h1.1 h1.2.1 h1.2.2.1
          refine ITreeRel.pure ⟨⟨hm'.1, hm'.2.1, hm'.2.2.1, fun s t hm => by
            rw [hm'.2.2.2.1, hm'.2.2.2.2]
            refine h1.2.2.2 s t ?_
            rcases hm with hw' | (hP' | hV)
            · rcases tebSymHole_write?_hasTypedSym hw hw' with h0 | hlm
              · exact .inl h0
              · simp [tebValHasTypedSym] at hlm
            · exact .inr hP'
            · exact .inl (tebSymHole_read?_hasTypedSym hrd (by simpa [tebValHasTypedSym] using hV))⟩, rfl⟩
  | TwoPhaseMut =>
    dsimp only [extractRvalRefRangeITree?] at hex
    cases hp : extractPlaceExprRangeITree? krate opaqueAdts ctx s₀ Ω pl with
    | none => rw [hp] at hex; cases hex
    | some p =>
      rcases p with ⟨sp, Ω₁, s_pl, it_pl⟩; rw [hp] at hex; dsimp only at hex
      obtain ⟨hdpP, _, _⟩ := extractPlaceExprAtRangeITree?_props ctx 16 s₀ Ω pl sp Ω₁ s_pl hΩ hp
      rw [show dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl = some (sp, Ω₁, s_pl) from hdpP] at hokRest; dsimp only at hokRest
      obtain ⟨_, hex⟩ := teb_ite_none_some hex (by simp)
      cases hres : resolvePlace? Ω₁ sp 16 with
      | none => rw [hres] at hex; cases hex
      | some h =>
        rw [hres] at hex hokRest; dsimp only at hex hokRest
        obtain ⟨_, hex⟩ := teb_ite_none_some hex (by simp)
        cases hrd : h.read? Ω₁ <;> cases hpt : placeSymTy? krate ctx.aliasFuel pl <;>
          rw [hrd, hpt] at hex <;> try cases hex
        rename_i v_h ty_pl; rw [hrd, hpt] at hokRest; dsimp only at hex hokRest
        obtain ⟨_, hex⟩ := teb_ite_some hex
        simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
        rcases hex with ⟨Ωw, hw, rfl, hsig⟩; cases hsig
        refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx 16 s₀ Ω pl sp Ω₁ s₁ P hokP hΩ hP hp hagree) fun e₁ e₂ h1 => ?_
        dsimp only
        rw [tebEvalSymVal_eq_of_match ctx Ω₁ (fun s t ht' => h1.2.2.2 s t (.inl ht')) v_h ?_ hokRest
          (fun s t ht' => tebSymHole_read?_hasTypedSym hrd ht')]
        rotate_left; cases destTy? with | none => rfl | some dt => cases dt with | ref _ _ rk => cases rk <;> rfl | _ => rfl
        cases evalSymValFn? krate opaqueAdts ctx Ω₁ e₂.vals 32 v_h _ with
        | none => exact ITreeRel.ub _ _
        | some a =>
          have hm' := tebMintFreshLoan_agree' Ω₁.allLoans Ω₁.freshLoan h1.1 h1.2.1 h1.2.2.1
          refine ITreeRel.pure ⟨⟨hm'.1, hm'.2.1, hm'.2.2.1, fun s t hm => by
            rw [hm'.2.2.2.1, hm'.2.2.2.2]
            refine h1.2.2.2 s t ?_
            rcases hm with hw' | (hP' | hV)
            · rcases tebSymHole_write?_hasTypedSym hw hw' with h0 | hls
              · exact .inl h0
              · exact .inl (tebSymHole_read?_hasTypedSym hrd (by simpa [tebValHasTypedSym] using hls))
            · exact .inr hP'
            · simp [tebValHasTypedSym] at hV⟩, rfl⟩
  | Shallow | Fake =>
    dsimp only [extractRvalRefRangeITree?] at hex
    cases hp : extractPlaceExprRangeITree? krate opaqueAdts ctx s₀ Ω pl with
    | none => rw [hp] at hex; cases hex
    | some p =>
      rcases p with ⟨sp, Ω₁, s_pl, it_pl⟩; rw [hp] at hex; dsimp only at hex
      obtain ⟨hdpP, _, _⟩ := extractPlaceExprAtRangeITree?_props ctx 16 s₀ Ω pl sp Ω₁ s_pl hΩ hp
      rw [show dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl = some (sp, Ω₁, s_pl) from hdpP] at hokRest; dsimp only at hokRest
      by_cases hbnd : dagPrep_checkPlaceBounds Ω₁ sp
      · simp only [hbnd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
        cases hres : resolvePlaceRead? Ω₁ sp 16 with
        | none => rw [hres] at hex; cases hex
        | some t =>
          rw [hres] at hex hokRest; dsimp only at hex hokRest
          by_cases htg : t.isHoleTarget
          · simp only [htg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
            cases hrd : t.read? Ω₁ with
            | none => rw [hrd] at hex; cases hex
            | some v_raw =>
              cases hpt : placeSymTy? krate ctx.aliasFuel pl with
              | none => rw [hrd, hpt] at hex; cases hex
              | some ty_pl =>
                rw [hrd, hpt] at hex hokRest; dsimp only at hex hokRest
                have hexEq := tebBoolIte_some_eq hex
                cases hexEq
                refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx 16 s₀ Ω pl sp Ω' s₁ P hokP hΩ hP hp hagree) fun e₁ e₂ h1 => ?_
                dsimp only
                rw [tebEvalSymVal_eq_of_match ctx Ω' (fun s t ht' => h1.2.2.2 s t (.inl ht')) v_raw.stripLoans ?_ hokRest
                  (fun s t ht' => tebReadTarget_read?_hasTypedSym htg hrd (tebValHasTypedSym_stripLoans ht'))]
                rotate_left; cases destTy? with | none => rfl | some dt => cases dt with | ref _ _ rk => cases rk <;> rfl | _ => rfl
                cases evalSymValFn? krate opaqueAdts ctx Ω' e₂.vals 32 v_raw.stripLoans _ with
                | none => exact ITreeRel.ub _ _
                | some a =>
                  exact ITreeRel.pure ⟨h1.mono (fun s t hm => by rcases hm with h0 | (hP' | hV); exact .inl h0; exact .inr hP'; simp [tebValHasTypedSym] at hV), rfl⟩
          · simp [htg] at hex
      · simp [hbnd] at hex

theorem extractRvalUnaryRangeITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {unop : UnOp} {op : Operand} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hok : tebRvalUnaryRangeAgreeOk krate opaqueAdts ctx.aliasFuel s₀ Ω unop op = true)
    (hΩ : ∀ s t, tebStateHasTypedSym Ω s t = true → s < s₀)
    (hP : ∀ s t, P s t → s < s₀)
    (hex : extractRvalUnaryRangeITree? krate opaqueAdts ctx s₀ Ω unop op destTy? = some (v, ⟨τ, Ω', s₁, it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  cases unop with
  | Cast kind =>
    dsimp only [extractRvalUnaryRangeITree?] at hex
    dsimp only [tebRvalUnaryRangeAgreeOk] at hok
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
        exact ITreeRel.pure ⟨hagree.mono (fun s t hm => by rcases hm with h0 | (hP' | hV); exact .inl h0; exact .inr hP'; simp [tebValHasTypedSym] at hV), rfl⟩
    | none =>
      rw [hbx] at hex hok; dsimp only at hex hok
      cases kind with
      | Unsize _ _ _ =>
        cases ho : extractOperandRangeITree? krate opaqueAdts ctx s₀ Ω op with
        | none => rw [ho] at hex; cases hex
        | some p =>
          rcases p with ⟨vo, ⟨τo, Ω₁, s_op, it_op⟩⟩; rw [ho] at hex; dsimp only at hex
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
              refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx 16 s₀ Ω op (.borrowShr ℓ_v (.array _ _)) _ Ω' s₁ P hok hΩ hP ho hagree)
                fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
              subst ha
              exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
                rcases hm with h0 | (hP' | hV); exact .inl h0; exact .inr (.inl hP'); exact .inr (.inr (by simp [tebValHasTypedSym] at hV))), rfl⟩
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
              refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx 16 s₀ Ω op (.borrowMut ℓ_v (.array _ _)) _ Ω' s₁ P hok hΩ hP ho hagree)
                fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
              subst ha
              exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
                rcases hm with h0 | (hP' | hV); exact .inl h0; exact .inr (.inl hP'); exact .inr (.inr (by simpa [tebValHasTypedSym] using hV))), rfl⟩
            | Shared => contradiction
          | borrowRes ℓ_v v_inner =>
            cases v_inner <;> try contradiction
            cases τo <;> try contradiction
            rename_i _ innerTy rk_o
            cases innerTy <;> try contradiction
            cases rk_o with
            | Mut =>
              dsimp only at hex; split at hex <;> try contradiction
              simp only [Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, hsig⟩; cases hsig
              refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx 16 s₀ Ω op (.borrowRes ℓ_v (.array _ _)) _ Ω' s₁ P hok hΩ hP ho hagree)
                fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
              subst ha
              exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
                rcases hm with h0 | (hP' | hV); exact .inl h0; exact .inr (.inl hP'); exact .inr (.inr (by simp [tebValHasTypedSym] at hV))), rfl⟩
            | Shared => contradiction
          | _ => contradiction
      | Scalar s_out =>
        cases ho : extractOperandRangeITree? krate opaqueAdts ctx s₀ Ω op with
        | none => rw [ho] at hex; cases hex
        | some p =>
          rcases p with ⟨vo, ⟨τo, Ω₁, s_op, it_op⟩⟩; rw [ho] at hex; dsimp only at hex
          cases τo <;> try contradiction
          simp only [Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, hsig⟩; cases hsig
          refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx 16 s₀ Ω op vo (.scalar _) Ω' s_op P hok hΩ hP ho hagree)
            fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
          subst ha; dsimp only
          cases carrierToScalarVal? ctx _ a₁ with
          | none => exact ITreeRel.ub _ _
          | some sv_in =>
            refine ITreeRel.bind (ITreeRel.refl_eq _) fun sv₁ sv₂ hsv => ?_
            subst hsv
            cases scalarValToCarrier? ctx s_out sv₁ with
            | none => exact ITreeRel.ub _ _
            | some a_out =>
              refine ITreeRel.pure ⟨⟨h1.1, h1.2.1, h1.2.2.1, (h1.2.2.2.insert s_op (.scalar s_out) a_out).mono fun s t hm => ?_⟩, rfl⟩
              rcases hm with hst | (hP' | hnew)
              · exact .inl (.inl hst)
              · exact .inl (.inr (.inl hP'))
              · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
                exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
      | _ => simp at hex
  | Not | Neg _ =>
    dsimp only [extractRvalUnaryRangeITree?] at hex
    dsimp only [tebRvalUnaryRangeAgreeOk] at hok
    cases ho : extractOperandRangeITree? krate opaqueAdts ctx s₀ Ω op with
    | none => rw [ho] at hex; cases hex
    | some p =>
      rcases p with ⟨vo, ⟨τo, Ω₁, s_op, it_op⟩⟩; rw [ho] at hex
      cases τo <;> try contradiction
      rename_i s_in
      simp only [Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨rfl, hsig⟩; cases hsig
      refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx 16 s₀ Ω op vo (.scalar s_in) Ω' s_op P hok hΩ hP ho hagree)
        fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
      subst ha; dsimp only
      cases carrierToScalarVal? ctx s_in a₁ with
      | none => exact ITreeRel.ub _ _
      | some sv_in =>
        refine ITreeRel.bind (ITreeRel.refl_eq _) fun sv₁ sv₂ hsv => ?_
        subst hsv
        cases scalarValToCarrier? ctx s_in sv₁ with
        | none => exact ITreeRel.ub _ _
        | some a_out =>
          refine ITreeRel.pure ⟨⟨h1.1, h1.2.1, h1.2.2.1, (h1.2.2.2.insert s_op (.scalar s_in) a_out).mono fun s t hm => ?_⟩, rfl⟩
          rcases hm with hst | (hP' | hnew)
          · exact .inl (.inl hst)
          · exact .inl (.inr (.inl hP'))
          · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
            exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
  | _ => simp [extractRvalUnaryRangeITree?] at hex

theorem extractRvalBinaryRangeITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {binop : BinOp} {lhs rhs : Operand} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hok : tebRvalBinaryRangeAgreeOk krate opaqueAdts ctx.aliasFuel s₀ Ω binop lhs rhs = true)
    (hΩ : ∀ s t, tebStateHasTypedSym Ω s t = true → s < s₀)
    (hP : ∀ s t, P s t → s < s₀)
    (hex : extractRvalBinaryRangeITree? krate opaqueAdts ctx s₀ Ω binop lhs rhs destTy? = some (v, ⟨τ, Ω', s₁, it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  dsimp only [extractRvalBinaryRangeITree?] at hex
  dsimp only [tebRvalBinaryRangeAgreeOk] at hok
  by_cases hoff : binop == .Offset
  · simp [hoff] at hex
  · simp only [hoff, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hex hok
    rcases hok with ⟨hokL, hokR⟩
    by_cases hchk : (binop == .AddChecked || binop == .SubChecked || binop == .MulChecked) = true
    · simp only [hchk, ↓reduceIte] at hex
      cases hl : extractOperandRangeITree? krate opaqueAdts ctx s₀ Ω lhs with
      | none => rw [hl] at hex; cases hex
      | some pl =>
        rcases pl with ⟨vl, ⟨τl, Ω₁, s_l, it_l⟩⟩; rw [hl] at hex
        cases τl <;> try cases hex
        rename_i scl; cases scl <;> try cases hex
        rename_i ity; dsimp only at hex
        obtain ⟨hdpL, hleL, hsubL, hbvL⟩ := extractOperandAtRangeITree?_props ctx 16 s₀ Ω lhs vl _ Ω₁ s_l hΩ hl
        rw [show dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω lhs = some (vl, _, Ω₁, s_l) from hdpL] at hokR; dsimp only at hokR
        cases hr : extractOperandRangeITree? krate opaqueAdts ctx s_l Ω₁ rhs with
        | none => rw [hr] at hex; cases hex
        | some pr =>
          rcases pr with ⟨vr, ⟨τr, Ω₂, s_r, it_r⟩⟩; rw [hr] at hex
          cases τr <;> try cases hex
          rename_i scr; cases scr <;> try cases hex
          rename_i ity'; dsimp only at hex
          split at hex <;> try contradiction
          rename_i heq; subst heq
          simp only [Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, hsig⟩; cases hsig
          have hΩ₁ : ∀ s t, tebStateHasTypedSym Ω₁ s t = true → s < s_l :=
            fun s t ht => Nat.lt_of_lt_of_le (hΩ s t (hsubL s t ht)) hleL
          have hP₁ : ∀ s t, P s t → s < s_l := fun s t ht => Nat.lt_of_lt_of_le (hP s t ht) hleL
          refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx 16 s₀ Ω lhs vl (.scalar (.Integer ity)) Ω₁ s_l P hokL hΩ hP hl hagree)
            fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha1, _⟩ => ?_
          subst ha1
          have h1' := h1.mono (fun s t hm => by rcases hm with hst | hP'; exact .inl hst; exact .inr (.inl hP'))
          refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx 16 s_l Ω₁ rhs vr (.scalar (.Integer ity)) Ω' s_r P hokR hΩ₁ hP₁ hr h1')
            fun ⟨e₁', a₁'⟩ ⟨e₂', a₂'⟩ ⟨h2, ha2, _⟩ => ?_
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
              refine ITreeRel.pure ⟨⟨h2.1, h2.2.1, h2.2.2.1, ((h2.2.2.2.insert s_r (.scalar (.Integer ity)) a_v).insert
                (s_r + 1) (.scalar .Bool) (cast ctx.carrier_bool.symm ov)).mono fun s t hm => ?_⟩, rfl⟩
              rcases hm with hst | (hP' | hnew)
              · exact .inl (.inl (.inl hst))
              · exact .inl (.inl (.inr (.inl hP')))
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
      cases hl : extractOperandRangeITree? krate opaqueAdts ctx s₀ Ω lhs with
      | none => rw [hl] at hex; cases hex
      | some pl =>
        rcases pl with ⟨vl, ⟨τl, Ω₁, s_l, it_l⟩⟩; rw [hl] at hex
        cases τl with
        | scalar s_l_ty =>
          dsimp only at hex
          obtain ⟨hdpL, hleL, hsubL, hbvL⟩ := extractOperandAtRangeITree?_props ctx 16 s₀ Ω lhs vl _ Ω₁ s_l hΩ hl
          rw [show dagPrep_evalOperandRange? krate opaqueAdts ctx.aliasFuel s₀ Ω lhs = some (vl, _, Ω₁, s_l) from hdpL] at hokR; dsimp only at hokR
          cases hr : extractOperandRangeITree? krate opaqueAdts ctx s_l Ω₁ rhs with
          | none => rw [hr] at hex; cases hex
          | some pr =>
            rcases pr with ⟨vr, ⟨τr, Ω₂, s_r, it_r⟩⟩; rw [hr] at hex
            cases τr with
            | scalar s_r_ty =>
              dsimp only at hex
              simp only [Option.some.injEq, Prod.mk.injEq] at hex
              rcases hex with ⟨rfl, hsig⟩; cases hsig
              have hΩ₁ : ∀ s t, tebStateHasTypedSym Ω₁ s t = true → s < s_l :=
                fun s t ht => Nat.lt_of_lt_of_le (hΩ s t (hsubL s t ht)) hleL
              have hP₁ : ∀ s t, P s t → s < s_l := fun s t ht => Nat.lt_of_lt_of_le (hP s t ht) hleL
              refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx 16 s₀ Ω lhs vl (.scalar s_l_ty) Ω₁ s_l P hokL hΩ hP hl hagree)
                fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha1, _⟩ => ?_
              subst ha1
              have h1' := h1.mono (fun s t hm => by rcases hm with hst | hP'; exact .inl hst; exact .inr (.inl hP'))
              refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx 16 s_l Ω₁ rhs vr (.scalar s_r_ty) Ω' s_r P hokR hΩ₁ hP₁ hr h1')
                fun ⟨e₁', a₁'⟩ ⟨e₂', a₂'⟩ ⟨h2, ha2, _⟩ => ?_
              subst ha2; dsimp only
              cases carrierToScalarVal? ctx s_l_ty a₁ <;> cases carrierToScalarVal? ctx s_r_ty a₁' <;>
                dsimp only <;> try exact ITreeRel.ub _ _
              refine ITreeRel.bind (ITreeRel.refl_eq _) fun sv₁ sv₂ hsv => ?_
              subst hsv
              cases scalarValToCarrier? ctx _ sv₁ with
              | none => exact ITreeRel.ub _ _
              | some a_out =>
                refine ITreeRel.pure ⟨⟨h2.1, h2.2.1, h2.2.2.1, (h2.2.2.2.insert s_r (.scalar _) a_out).mono fun s t hm => ?_⟩, rfl⟩
                rcases hm with hst | (hP' | hnew)
                · exact .inl (.inl hst)
                · exact .inl (.inr (.inl hP'))
                · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
                  exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
            | _ => dsimp only at hex; cases hex
        | _ => dsimp only at hex; cases hex

theorem extractRvalAggRangeITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {kind : AggregateKind} {ops : List Operand} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hok : tebRvalAggRangeAgreeOk krate opaqueAdts ctx.aliasFuel s₀ Ω kind ops destTy? = true)
    (hΩ : ∀ s t, tebStateHasTypedSym Ω s t = true → s < s₀)
    (hP : ∀ s t, P s t → s < s₀)
    (hex : extractRvalAggRangeITree? krate opaqueAdts ctx s₀ Ω kind ops destTy? = some (v, ⟨τ, Ω', s₁, it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  cases kind with
  | Adt tref vid? fn? =>
    cases fn? with
    | some _ => simp [extractRvalAggRangeITree?] at hex
    | none =>
      cases vid? with
      | none =>
        dsimp only [extractRvalAggRangeITree?] at hex
        dsimp only [tebRvalAggRangeAgreeOk] at hok
        cases hbi : tref.builtin with
        | some bi =>
          cases bi with
          | Tuple _ =>
            rw [hbi] at hex hok; dsimp only at hex hok
            cases destTy? with
            | none => cases hex
            | some dt =>
              cases dt with
              | tuple τs =>
                dsimp only at hex hok; rw [Option.map_eq_some_iff] at hex
                rcases hex with ⟨⟨vs, Ω₁, s_ops, it_ops⟩, hops, hEq⟩
                injection hEq with hv hsig; subst hv; cases hsig
                refine ITreeRel.bind (extractOperandsRangeITree?_congr ctx ops τs s₀ s_ops Ω Ω₁ vs P hok hΩ hP hops hagree)
                  fun ⟨e₁, tup₁⟩ ⟨e₂, tup₂⟩ ⟨h1, htup⟩ => ?_
                subst htup
                exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
                  rcases hm with h0 | (hP' | hV)
                  · exact .inl h0
                  · exact .inr (.inl hP')
                  · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hV
                    obtain ⟨w, hw, hwt⟩ := hV; exact .inr (.inr ⟨w, hw, hwt⟩)), rfl⟩
              | _ => cases hex
          | _ => rw [hbi] at hex; cases hex
        | none =>
          rw [hbi] at hex hok; dsimp only at hex hok
          split at hex <;> try contradiction
          cases hty : (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map
              (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
          | none => rw [hty] at hex; cases hex
          | some tyA =>
            rw [hty] at hex hok; cases tyA <;> try cases hex
            rename_i tid rs ts cs trs
            dsimp only at hex hok; split at hex <;> try contradiction
            cases hsf : structAdtFields? krate opaqueAdts tid rs ts cs trs ctx.aliasFuel with
            | none => rw [hsf] at hex; cases hex
            | some p =>
              rcases p with ⟨var?, fieldTys⟩; cases var? with
              | some _ => rw [hsf] at hex; cases hex
              | none =>
                rw [hsf] at hex hok; dsimp only at hex hok
                rw [Option.map_eq_some_iff] at hex
                rcases hex with ⟨⟨vs, Ω₁, s_ops, it_ops⟩, hops, hEq⟩
                injection hEq with hv hsig; subst hv; cases hsig
                refine ITreeRel.bind (extractOperandsRangeITree?_congr ctx ops fieldTys s₀ s_ops Ω Ω₁ vs P hok hΩ hP hops hagree)
                  fun ⟨e₁, tup₁⟩ ⟨e₂, tup₂⟩ ⟨h1, htup⟩ => ?_
                subst htup; dsimp only
                cases ctx.adtCodec.packStruct? tid rs ts cs trs fieldTys tup₁ with
                | none => exact ITreeRel.ub _ _
                | some a =>
                  exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
                    rcases hm with h0 | (hP' | hV)
                    · exact .inl h0
                    · exact .inr (.inl hP')
                    · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hV
                      obtain ⟨w, hw, hwt⟩ := hV; exact .inr (.inr ⟨w, hw, hwt⟩)), rfl⟩
      | some vid =>
        dsimp only [extractRvalAggRangeITree?] at hex
        dsimp only [tebRvalAggRangeAgreeOk] at hok
        split at hex <;> try contradiction
        cases hty : (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map
            (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
        | none => rw [hty] at hex; cases hex
        | some tyA =>
          rw [hty] at hex hok; cases tyA <;> try cases hex
          rename_i tid rs ts cs trs
          dsimp only at hex hok; split at hex <;> try contradiction
          cases hef : enumAdtVariantFields? krate opaqueAdts tid rs ts cs trs vid none ctx.aliasFuel with
          | none => rw [hef] at hex; cases hex
          | some p =>
            rcases p with ⟨vd, fieldTys⟩
            rw [hef] at hex hok; dsimp only at hex hok
            rw [Option.map_eq_some_iff] at hex
            rcases hex with ⟨⟨vs, Ω₁, s_ops, it_ops⟩, hops, hEq⟩
            injection hEq with hv hsig; subst hv; cases hsig
            refine ITreeRel.bind (extractOperandsRangeITree?_congr ctx ops fieldTys s₀ s_ops Ω Ω₁ vs P hok hΩ hP hops hagree)
              fun ⟨e₁, tup₁⟩ ⟨e₂, tup₂⟩ ⟨h1, htup⟩ => ?_
            subst htup; dsimp only
            cases ctx.adtCodec.packVariant? tid rs ts cs trs vid fieldTys tup₁ with
            | none => exact ITreeRel.ub _ _
            | some a =>
              exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
                rcases hm with h0 | (hP' | hV)
                · exact .inl h0
                · exact .inr (.inl hP')
                · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hV
                  obtain ⟨w, hw, hwt⟩ := hV; exact .inr (.inr ⟨w, hw, hwt⟩)), rfl⟩
  | Array llbcElem _ =>
    dsimp only [extractRvalAggRangeITree?] at hex
    dsimp only [tebRvalAggRangeAgreeOk] at hok
    cases hty : (SymTy.ofLLBCTy? krate ctx.aliasFuel llbcElem 0).map
        (fun (x : SymTy) => x.substRegion RegionVar.normalizeSig) with
    | none => rw [hty] at hex; cases hex
    | some elemTy =>
      rw [hty] at hex hok; dsimp only at hex hok
      rw [Option.map_eq_some_iff] at hex
      rcases hex with ⟨⟨vs, Ω₁, s_ops, it_ops⟩, hops, hEq⟩
      injection hEq with hv hsig; subst hv; cases hsig
      refine ITreeRel.bind (extractOperandsRangeITree?_congr ctx ops (List.replicate ops.length elemTy) s₀ s_ops Ω Ω₁ vs P hok hΩ hP hops hagree)
        fun ⟨e₁, tup₁⟩ ⟨e₂, tup₂⟩ ⟨h1, htup⟩ => ?_
      subst htup
      exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
        rcases hm with h0 | (hP' | hV)
        · exact .inl h0
        · exact .inr (.inl hP')
        · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hV
          obtain ⟨w, hw, hwt⟩ := hV; exact .inr (.inr ⟨w, hw, hwt⟩)), rfl⟩
  | _ => simp [extractRvalAggRangeITree?] at hex

theorem extractRvalDiscLenRepRangeITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv : Rvalue} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hok : tebRvalDiscLenRepRangeAgreeOk krate opaqueAdts ctx.aliasFuel s₀ Ω rv = true)
    (hΩ : ∀ s t, tebStateHasTypedSym Ω s t = true → s < s₀)
    (hP : ∀ s t, P s t → s < s₀)
    (hex : extractRvalDiscLenRepRangeITree? krate opaqueAdts ctx s₀ Ω rv destTy? = some (v, ⟨τ, Ω', s₁, it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  cases rv with
  | Discriminant pl =>
    dsimp only [extractRvalDiscLenRepRangeITree?] at hex
    dsimp only [tebRvalDiscLenRepRangeAgreeOk] at hok
    cases hp : extractPlaceExprRangeITree? krate opaqueAdts ctx s₀ Ω pl with
    | none => rw [hp] at hex; cases hex
    | some p =>
      rcases p with ⟨sp, Ω₁, s_pl, it_pl⟩; rw [hp] at hex; dsimp only at hex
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
                refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx 16 s₀ Ω pl sp Ω' s₁ P hok hΩ hP hp hagree) fun e₁ e₂ h1 => ?_
                exact ITreeRel.pure ⟨h1.mono (fun s t hm => by rcases hm with h0 | (hP' | hV); exact .inl h0; exact .inr hP'; simp [tebValHasTypedSym] at hV), rfl⟩
            | sym σ tyA | symB σ tyA =>
              cases tyA with
              | adt id rs ts cs trs =>
                rw [hs] at hex; dsimp only at hex; split at hex <;> try contradiction
                simp only [Option.some.injEq, Prod.mk.injEq] at hex
                rcases hex with ⟨rfl, hsig⟩; cases hsig
                refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx 16 s₀ Ω pl sp Ω' s_pl P hok hΩ hP hp hagree) fun e₁ e₂ h1 => ?_
                have hmem : tebStateHasTypedSym Ω' σ (.adt id rs ts cs trs) = true := by
                  refine tebReadTarget_read?_hasTypedSym htg hrd ?_
                  have hs' : tebValHasTypedSym σ (.adt id rs ts cs trs) v_raw.stripLoans = true := by
                    rw [hs]; simp [tebValHasTypedSym]
                  exact tebValHasTypedSym_stripLoans hs'
                dsimp only; rw [h1.2.2.2 σ (.adt id rs ts cs trs) (.inl hmem)]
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
                      refine ITreeRel.pure ⟨⟨h1.1, h1.2.1, h1.2.2.1, (h1.2.2.2.insert s_pl (.scalar (.Integer _)) a_d).mono fun s t hm => ?_⟩, rfl⟩
                      rcases hm with hst | (hP' | hnew)
                      · exact .inl (.inl hst)
                      · exact .inl (.inr hP')
                      · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
                        exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
              | _ => rw [hs] at hex; cases hex
            | _ => rw [hs] at hex; cases hex
        · simp [htg] at hex
  | Len pl _ _ =>
    dsimp only [extractRvalDiscLenRepRangeITree?] at hex
    dsimp only [tebRvalDiscLenRepRangeAgreeOk] at hok
    simp only [Bool.and_eq_true] at hok; rcases hok with ⟨hokP, hokNosa⟩
    cases hp : extractPlaceExprRangeITree? krate opaqueAdts ctx s₀ Ω pl with
    | none => rw [hp] at hex; cases hex
    | some p =>
      rcases p with ⟨sp, Ω₁, s_pl, it_pl⟩; rw [hp] at hex; dsimp only at hex
      obtain ⟨hdpP, _, _⟩ := extractPlaceExprAtRangeITree?_props ctx 16 s₀ Ω pl sp Ω₁ s_pl hΩ hp
      rw [show dagPrep_evalPlaceExprRange? krate opaqueAdts ctx.aliasFuel s₀ Ω pl = some (sp, Ω₁, s_pl) from hdpP] at hokNosa
      dsimp only at hokNosa
      obtain ⟨_, hex⟩ := teb_ite_none_some hex (by simp)
      cases hres : resolvePlaceRead? Ω₁ sp 16 with
      | none => rw [hres] at hex; cases hex
      | some t =>
        rw [hres] at hex hokNosa; dsimp only at hex hokNosa
        by_cases htg : t.isHoleTarget
        · simp only [htg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
          cases hrd : t.read? Ω₁ <;> cases hpt : placeSymTy? krate ctx.aliasFuel pl <;>
            rw [hrd, hpt] at hex <;> try cases hex
          rename_i v_raw ty_pl; rw [hrd, hpt] at hokNosa
          cases ty_pl with
          | array elemTy len =>
            obtain ⟨_, hex⟩ := teb_ite_some hex
            simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, hsig⟩; cases hsig
            refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx 16 s₀ Ω pl sp Ω' s₁ P hokP hΩ hP hp hagree) fun e₁ e₂ h1 => ?_
            refine ITreeRel.bind (ITreeRel.refl_eq _) fun a₁ a₂ ha => ?_
            subst ha
            exact ITreeRel.pure ⟨h1.mono (fun s t hm => by rcases hm with h0 | (hP' | hV); exact .inl h0; exact .inr hP'; simp [tebValHasTypedSym] at hV), rfl⟩
          | slice elemTy =>
            dsimp only at hex; split at hex <;> try contradiction
            simp only [Option.some.injEq, Prod.mk.injEq] at hex
            rcases hex with ⟨rfl, hsig⟩; cases hsig
            refine ITreeRel.bind (extractPlaceExprAtRangeITree?_congr ctx 16 s₀ Ω pl sp Ω' s_pl P hokP hΩ hP hp hagree) fun e₁ e₂ h1 => ?_
            have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω'
              (fun s t ht' => h1.2.2.2 s t (.inl ht')) 32 v_raw.stripLoans (.slice elemTy) hokNosa
              (fun s t ht' => h1.2.2.2 s t (.inl (tebReadTarget_read?_hasTypedSym htg hrd (tebValHasTypedSym_stripLoans ht'))))
            dsimp only; rw [hev]
            cases evalSymValFn? krate opaqueAdts ctx Ω' e₂.vals 32 v_raw.stripLoans (.slice elemTy) with
            | none => exact ITreeRel.ub _ _
            | some a =>
              refine ITreeRel.bind (ITreeRel.refl_eq _) fun a₁ a₂ ha => ?_
              subst ha
              refine ITreeRel.pure ⟨⟨h1.1, h1.2.1, h1.2.2.1, (h1.2.2.2.insert s_pl (.scalar (.Integer (.Unsigned .Usize))) a₁).mono fun s t hm => ?_⟩, rfl⟩
              rcases hm with hst | (hP' | hnew)
              · exact .inl (.inl hst)
              · exact .inl (.inr hP')
              · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
                exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
          | _ => cases hex
        · simp [htg] at hex
  | Repeat op _ cnt =>
    dsimp only [extractRvalDiscLenRepRangeITree?] at hex
    dsimp only [tebRvalDiscLenRepRangeAgreeOk] at hok
    cases hcnt : constNatVal? cnt with
    | none => rw [hcnt] at hex; cases hex
    | some n =>
      rw [hcnt] at hex; dsimp only at hex
      cases ho : extractOperandRangeITree? krate opaqueAdts ctx s₀ Ω op with
      | none => rw [ho] at hex; cases hex
      | some p =>
        rcases p with ⟨v₀, ⟨elemTy, Ω₁, s_op, it_op⟩⟩; rw [ho] at hex; dsimp only at hex
        obtain ⟨_, hleOp, hsubOp, hbvOp⟩ := extractOperandAtRangeITree?_props ctx 16 s₀ Ω op v₀ elemTy Ω₁ s_op hΩ ho
        by_cases hn1 : n == 1
        · simp only [hn1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hex
          rcases hex with ⟨rfl, hsig⟩; cases hsig
          refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx 16 s₀ Ω op v₀ elemTy Ω' s₁ P hok hΩ hP ho hagree)
            fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, _⟩ => ?_
          subst ha
          exact ITreeRel.pure ⟨h1.mono (fun s t hm => by
            rcases hm with h0 | (hP' | hV)
            · exact .inl h0
            · exact .inr (.inl hP')
            · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists,
                List.mem_singleton] at hV
              rcases hV with ⟨f, hf, hft⟩; subst hf
              exact .inr (.inr hft)), rfl⟩
        · have hn1F : (n == 1) = false := Bool.eq_false_iff.mpr hn1
          simp only [hn1F, Bool.false_eq_true, ↓reduceIte] at hex
          obtain ⟨_, hex⟩ := teb_ite_some hex
          rw [Option.map_eq_some_iff] at hex
          rcases hex with ⟨⟨vs, ns, n'⟩, href, hEq⟩
          injection hEq with hv hsig; subst hv; cases hsig
          refine ITreeRel.bind (extractOperandAtRangeITree?_congr ctx 16 s₀ Ω op v₀ elemTy Ω' s_op P hok hΩ hP ho hagree)
            fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h1, ha, hsom⟩ => ?_
          subst ha
          have hPfr : ∀ σ τ', (tebStateHasTypedSym Ω' σ τ' = true ∨ P σ τ' ∨ tebValHasTypedSym σ τ' v₀ = true) → σ < s_op :=
            fun σ τ' hm => hm.elim (fun hs => Nat.lt_of_lt_of_le (hΩ σ τ' (hsubOp σ τ' hs)) hleOp)
              (fun hm' => hm'.elim (fun hp' => Nat.lt_of_lt_of_le (hP σ τ' hp') hleOp) (hbvOp σ τ'))
          have hvFr : ∀ σ τ', tebValHasTypedSym σ τ' (.array elemTy (List.replicate n v₀)) = true → σ < s_op := by
            intro σ τ' ht
            simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at ht
            rcases ht with ⟨f, hf, hft⟩; rw [List.eq_of_mem_replicate hf] at hft; exact hbvOp σ τ' hft
          have hcongr := tebApplyCopyUpd_agree ctx (.array elemTy (List.replicate n v₀))
            (fun s t => tebStateHasTypedSym Ω' s t = true ∨ P s t ∨ tebValHasTypedSym s t v₀ = true)
            h1.2.2.2 (.array elemTy vs) s_op n' ns hPfr hvFr
            (by dsimp only [dagPrep_refreshCopyVal?]; rw [href]; rfl)
            (fun s t ht => by
              simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at ht
              rcases ht with ⟨f, hf, hft⟩; rw [List.eq_of_mem_replicate hf] at hft
              exact ⟨h1.2.2.2 s t (.inr (.inr hft)), hsom s t hft⟩)
          have hupdEq : tebApplyCopyUpd ctx s_op (.array elemTy (List.replicate n v₀)) =
              tebApplyCopyUpd.tebApplyCopyUpdList ctx s_op (List.replicate n v₀) := rfl
          rw [hupdEq] at hcongr
          refine ITreeRel.pure ⟨⟨h1.1, h1.2.1, h1.2.2.1, hcongr.mono fun s t ht => ?_⟩, rfl⟩
          rcases ht with hst | (hP' | hVnew)
          · exact .inl (.inl hst)
          · exact .inl (.inr (.inl hP'))
          · exact .inr hVnew
  | _ => dsimp only [extractRvalDiscLenRepRangeITree?] at hex; cases hex

theorem extractRvalRangeITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {s₀ s₁ : SymId} {Ω Ω' : SymState} {rv : Rvalue} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hok : tebRvalRangeAgreeOk krate opaqueAdts ctx.aliasFuel s₀ Ω rv destTy? = true)
    (hΩ : ∀ s t, tebStateHasTypedSym Ω s t = true → s < s₀)
    (hP : ∀ s t, P s t → s < s₀)
    (hex : extractRvalRangeITree? krate opaqueAdts ctx s₀ Ω rv destTy? = some (v, ⟨τ, Ω', s₁, it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  cases rv with
  | Use op _ =>
    exact ITreeRel.mono (fun ⟨e₁, a₁⟩ ⟨e₂, a₂⟩ ⟨h, ha, _⟩ => ⟨h, ha⟩)
      (extractOperandAtRangeITree?_congr ctx 16 s₀ Ω op v τ Ω' s₁ P hok hΩ hP hex hagree)
  | Ref pl bk => exact extractRvalRefRangeITree?_congr ctx P hok hΩ hP hex hagree
  | UnaryOp unop op => exact extractRvalUnaryRangeITree?_congr ctx P hok hΩ hP hex hagree
  | BinaryOp binop lhs rhs => exact extractRvalBinaryRangeITree?_congr ctx P hok hΩ hP hex hagree
  | Aggregate kind ops => exact extractRvalAggRangeITree?_congr ctx P hok hΩ hP hex hagree
  | Discriminant _ | Len _ _ _ | Repeat _ _ _ =>
    dsimp only [extractRvalRangeITree?] at hex
    dsimp only [tebRvalRangeAgreeOk] at hok
    exact extractRvalDiscLenRepRangeITree?_congr ctx P hok hΩ hP hex hagree
  | RawPtr _ _ | NullaryOp _ _ | ShallowInitBox _ _ | Unsupported =>
    simp [extractRvalRangeITree?] at hex

theorem extractRvalITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {rv : Rvalue} {destTy? : Option SymTy}
    {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (P : SymId → SymTy → Prop)
    (hok : tebRvalAgreeOk krate opaqueAdts ctx.aliasFuel Ω rv destTy? = true)
    (hP : ∀ s t, P s t → s < Ω.freshSym)
    (hex : extractRvalITree? krate opaqueAdts ctx Ω rv destTy? = some (v, ⟨τ, Ω', it⟩))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgreeP Ω P env₁ env₂) :
    ITreeRel (fun (e₁, a₁) (e₂, a₂) =>
      EnvStateAgreeP Ω' (fun s t => P s t ∨ tebValHasTypedSym s t v = true) e₁ e₂ ∧ a₁ = a₂)
      (it env₁) (it env₂) := by
  simp only [extractRvalITree?, Option.map_eq_some_iff] at hex
  rcases hex with ⟨⟨v', ⟨τ', Ω'', s₁, it'⟩⟩, h, hEq⟩
  injection hEq with hv hsig; subst hv; cases hsig
  exact extractRvalRangeITree?_congr ctx P hok (fun _ _ ht => tebStateHasTypedSym_lt_freshSym ht) hP h hagree

end PlaceOperandRvalCongruence

end Aeneas.Elab
