import Proofs.Aeneas.Elab.TranslateBodyExtract

/-!
# Typed-Symbol Environment Agreement & `InitParamEnv` Uniqueness (`Aeneas.Elab.TranslateEnvAgree`)

Splits Section 2A (`EnvAgree`) and Section 2B (`InitParamEnv` uniqueness) out of
`Proofs/Aeneas/Elab/TranslateExprAndBody.lean` into a fast companion module (`≤ 2,650` LoC):

1. **Section 2A (`EnvAgree`)**: `tebValHasTypedSym`, `tebEntryHasTypedSym`, `tebStateHasTypedSym`,
   `EnvValsAgreePred`, `EnvStateAgree`, and congruence lemmas for `evalSymValFn?`,
   `bindSymPairsTyped?`, `bindSymsRightProd?`, and `tebApplyCopyUpd`.
2. **Section 2B (`InitParamEnvUniqueness`)**: computable `buildSymValEnvFromVal`,
   `buildInitParamValEnv`, `mkInitSymResult?_disj`, `projOutputDagBuild?_eval_reachable`,
   and `initParamEnv_agrees` (proving `InitParamEnv` uniqueness on live state typed symbols
   with zero `Classical.choose` and zero `sorry`).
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

/-! ## Section 2: `InitParamEnv` Uniqueness, `ITreeRel` Congruence, & Universal Packagers -/

/-! ### 2A. Typed Symbol Membership & `EnvStateAgree` Lemmas -/

section EnvAgree

/-- Whether `(σ, τ)` occurs as a typed symbolic leaf `.sym σ τ` or `.symB σ τ` in `v`. -/
def tebValHasTypedSym (σ : SymId) (τ : SymTy) : SymVal → Bool
  | .sym σ' τ' | .symB σ' τ' => (σ' == σ) && (τ' == τ)
  | .box inner | .borrowMut _ inner | .loanShr _ inner => tebValHasTypedSym σ τ inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ =>
      have := list_mem_sizeOf_lt hf
      tebValHasTypedSym σ τ f
  | _ => false
termination_by v => sizeOf v

/-- Whether `(σ, τ)` occurs inside a value-carrying abstraction entry (`.loanShr`, `.borrowMut`, or `.projLoans`). -/
def tebEntryHasTypedSym (σ : SymId) (τ : SymTy) : AbsProjEntry → Bool
  | .loanShr _ snap | .borrowMut _ snap => tebValHasTypedSym σ τ snap
  | .projLoans σ' τ' _ => (σ' == σ) && (τ' == τ)
  | _ => false

/-- Whether `(σ, τ)` occurs anywhere in live locals, anons, or value-carrying abs entries of `Ω`. -/
def tebStateHasTypedSym (Ω : SymState) (σ : SymId) (τ : SymTy) : Bool :=
  Ω.locals.toList.any (fun (_, s) => match s with | .live v => tebValHasTypedSym σ τ v | .dead _ => false) ||
  Ω.anons.toList.any (fun (_, v) => tebValHasTypedSym σ τ v) ||
  Ω.abs.any (fun A => A.entries.any (tebEntryHasTypedSym σ τ))

/-- Pointwise typed-symbol agreement between two `SymValEnv ctx`s on predicate `P`. -/
def EnvValsAgreePred {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (P : SymId → SymTy → Prop) (Γ₁ Γ₂ : SymValEnv ctx) : Prop :=
  ∀ σ τ, P σ τ → Γ₁ σ τ = Γ₂ σ τ

/-- Two `SymExecEnv ctx`s agree wrt `Ω` iff they share identical `slots`, `backs`, and
    equal `vals σ τ` on every `(σ, τ)` occurring in `Ω`. -/
def EnvStateAgree {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (Ω : SymState) (env₁ env₂ : SymExecEnv ctx) : Prop :=
  env₁.slots = env₂.slots ∧
  env₁.backs = env₂.backs ∧
  EnvValsAgreePred (fun σ τ => tebStateHasTypedSym Ω σ τ = true) env₁.vals env₂.vals

theorem EnvValsAgreePred.insert {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {P : SymId → SymTy → Prop} {Γ₁ Γ₂ : SymValEnv ctx}
    (h : EnvValsAgreePred P Γ₁ Γ₂) (σ₀ : SymId) (τ₀ : SymTy) (a : ctx.carrier τ₀) :
    EnvValsAgreePred (fun σ τ => P σ τ ∨ (σ = σ₀ ∧ τ = τ₀)) (Γ₁.insert σ₀ τ₀ a) (Γ₂.insert σ₀ τ₀ a) := by
  intro σ τ hP
  by_cases he : σ = σ₀ ∧ τ = τ₀
  · rcases he with ⟨rfl, rfl⟩; simp
  · have hne : σ ≠ σ₀ ∨ τ ≠ τ₀ := by
      by_cases h1 : σ = σ₀
      · right; exact fun h2 => he ⟨h1, h2⟩
      · left; exact h1
    rw [SymValEnv.insert_ne _ _ _ _ hne, SymValEnv.insert_ne _ _ _ _ hne]
    rcases hP with hP0 | hEq
    · exact h σ τ hP0
    · exact absurd hEq he

theorem EnvValsAgreePred.mono {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {P Q : SymId → SymTy → Prop} {Γ₁ Γ₂ : SymValEnv ctx}
    (hsub : ∀ σ τ, Q σ τ → P σ τ) (h : EnvValsAgreePred P Γ₁ Γ₂) :
    EnvValsAgreePred Q Γ₁ Γ₂ :=
  fun σ τ hq => h σ τ (hsub σ τ hq)

theorem EnvStateAgree.symm {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {env₁ env₂ : SymExecEnv ctx}
    (h : EnvStateAgree Ω env₁ env₂) : EnvStateAgree Ω env₂ env₁ :=
  ⟨h.1.symm, h.2.1.symm, fun σ τ ht => (h.2.2 σ τ ht).symm⟩

theorem EnvStateAgree.mono {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv ctx}
    (hsub : ∀ σ τ, tebStateHasTypedSym Ω₂ σ τ = true → tebStateHasTypedSym Ω₁ σ τ = true)
    (h : EnvStateAgree Ω₁ env₁ env₂) : EnvStateAgree Ω₂ env₁ env₂ :=
  ⟨h.1, h.2.1, h.2.2.mono hsub⟩

theorem tebValHasTypedSym_stripLoans {v : SymVal} {σ : SymId} {τ : SymTy} :
    tebValHasTypedSym σ τ v.stripLoans = true → tebValHasTypedSym σ τ v = true := by
  intro h
  induction v using SymVal.ind with
  | loanShr _ snap ih =>
    simp only [SymVal.stripLoans] at h
    simpa [tebValHasTypedSym] using ih h
  | _ => exact h

theorem tebValHasTypedSym_of_extract {C : SymValCtx} {root v : SymVal} {σ : SymId} {τ : SymTy}
    (hex : C.extract? root = some v) (hv : tebValHasTypedSym σ τ v = true) :
    tebValHasTypedSym σ τ root = true := by
  rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
  induction C with
  | hole => exact hv
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    simp only [SymValCtx.plug, tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨C.plug v, by simp, ih⟩
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simpa [SymValCtx.plug, tebValHasTypedSym] using ih

theorem tebValHasTypedSym_plug {C : SymValCtx} {root mid w : SymVal} {σ : SymId} {τ : SymTy}
    (hex : C.extract? root = some mid)
    (hw : tebValHasTypedSym σ τ (C.plug w) = true) :
    tebValHasTypedSym σ τ root = true ∨ tebValHasTypedSym σ τ w = true := by
  rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
  induction C with
  | hole => exact .inr hw
  | tuple pre C post ih | variant _ _ _ pre C post ih | array _ pre C post ih | slice _ pre C post ih =>
    simp only [SymValCtx.plug, tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hw
    obtain ⟨x, hx, hxt⟩ := hw
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hpre | rfl | hpost
    · left; simp only [SymValCtx.plug, tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      exact ⟨x, by simp [hpre], hxt⟩
    · rcases ih hxt with hL | hR
      · left; simp only [SymValCtx.plug, tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨C.plug mid, by simp, hL⟩
      · exact .inr hR
    · left; simp only [SymValCtx.plug, tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      exact ⟨x, by simp [hpost], hxt⟩
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [SymValCtx.plug, tebValHasTypedSym] at hw ⊢
    exact ih hw

theorem tebSymHole_read?_hasTypedSym {Ω : SymState} {h : SymHole} {v : SymVal} {σ : SymId} {τ : SymTy}
    (hread : h.read? Ω = some v) (hv : tebValHasTypedSym σ τ v = true) :
    tebStateHasTypedSym Ω σ τ = true := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread
    cases hx : Ω.getLocal? x with
    | none => simp [hx] at hread
    | some sl =>
      cases sl with
      | dead _ => simp [hx] at hread
      | live root =>
        simp only [hx] at hread
        have hmem := (Ω.getLocal?_eq_some_iff_mem_toList x (.live root)).mp hx
        simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl (.inl ⟨(x, .live root), hmem, tebValHasTypedSym_of_extract hread hv⟩)
  | anonHole u C =>
    simp only [SymHole.read?] at hread
    cases hu : Ω.getAnon? u with
    | none => simp [hu] at hread
    | some root =>
      simp only [hu] at hread
      have hmem := (Ω.getAnon?_eq_some_iff_mem_toList u root).mp hu
      simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
      exact .inl (.inr ⟨(u, root), hmem, tebValHasTypedSym_of_extract hread hv⟩)

theorem tebReadTarget_read?_hasTypedSym {Ω : SymState} {t : SymReadTarget} {v : SymVal}
    {σ : SymId} {τ : SymTy} (ht : t.isHoleTarget = true) (hread : t.read? Ω = some v)
    (hv : tebValHasTypedSym σ τ v = true) : tebStateHasTypedSym Ω σ τ = true := by
  cases t with
  | symHole h => exact tebSymHole_read?_hasTypedSym hread hv
  | absHole aid idx C =>
    simp only [SymReadTarget.read?] at hread
    cases hA : Ω.findAbs? aid with
    | none => simp [hA] at hread
    | some A =>
      simp only [hA] at hread
      cases he : A.entries[idx]? with
      | none => simp [he] at hread
      | some e =>
        have hAm : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
        have hem := List.mem_of_getElem? he
        simp only [he] at hread
        match e with
        | .borrowMut ℓ val =>
          dsimp only [AbsProjEntry.val?, Option.bind] at hread
          have hr : tebValHasTypedSym σ τ (.borrowMut ℓ val) = true := tebValHasTypedSym_of_extract hread hv
          have hr' : tebEntryHasTypedSym σ τ (.borrowMut ℓ val) = true := by
            simpa [tebEntryHasTypedSym, tebValHasTypedSym] using hr
          simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨A, hAm, _, hem, hr'⟩
        | .loanShr ℓ snap =>
          dsimp only [AbsProjEntry.val?, Option.bind] at hread
          have hr : tebValHasTypedSym σ τ (.loanShr ℓ snap) = true := tebValHasTypedSym_of_extract hread hv
          have hr' : tebEntryHasTypedSym σ τ (.loanShr ℓ snap) = true := by
            simpa [tebEntryHasTypedSym, tebValHasTypedSym] using hr
          simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨A, hAm, _, hem, hr'⟩
        | .loanMut _ _ | .borrowShr _ _ => simp [AbsProjEntry.val?] at hread
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

theorem tebLoanTarget_read?_hasTypedSym {Ω : SymState} {lt : SymLoanTarget} {v : SymVal}
    {σ : SymId} {τ : SymTy} (hread : lt.read? Ω = some v)
    (hv : tebValHasTypedSym σ τ v = true) : tebStateHasTypedSym Ω σ τ = true := by
  cases lt with
  | symHole h => exact tebSymHole_read?_hasTypedSym hread hv
  | absHole aid idx C =>
    simp only [SymLoanTarget.read?] at hread
    cases hA : Ω.findAbs? aid with
    | none => simp [hA] at hread
    | some A =>
      simp only [hA] at hread
      cases he : A.entries[idx]? with
      | none => simp [he] at hread
      | some e =>
        have hAm : A ∈ Ω.abs := List.mem_of_find?_eq_some hA
        have hem := List.mem_of_getElem? he
        simp only [he] at hread
        match e with
        | .loanMut _ _ =>
          cases C <;> simp [AbsProjEntry.loanVal?, SymValCtx.extract?] at hread
          cases hread; simp [tebValHasTypedSym] at hv
        | .loanShr ℓ snap =>
          dsimp only [AbsProjEntry.loanVal?, Option.bind] at hread
          have hr : tebValHasTypedSym σ τ (.loanShr ℓ snap) = true := tebValHasTypedSym_of_extract hread hv
          have hr' : tebEntryHasTypedSym σ τ (.loanShr ℓ snap) = true := by
            simpa [tebEntryHasTypedSym, tebValHasTypedSym] using hr
          simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨A, hAm, _, hem, hr'⟩
        | .borrowMut ℓ val =>
          dsimp only [AbsProjEntry.loanVal?, Option.bind] at hread
          have hr : tebValHasTypedSym σ τ (.borrowMut ℓ val) = true := tebValHasTypedSym_of_extract hread hv
          have hr' : tebEntryHasTypedSym σ τ (.borrowMut ℓ val) = true := by
            simpa [tebEntryHasTypedSym, tebValHasTypedSym] using hr
          simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨A, hAm, _, hem, hr'⟩
        | .borrowShr _ _ =>
          cases C <;> simp [AbsProjEntry.loanVal?, SymValCtx.extract?] at hread
          cases hread; simp [tebValHasTypedSym] at hv

theorem tebStateHasTypedSym_setLocal {Ω : SymState} {x : LocalId} {sl : LocalSlot}
    {σ : SymId} {τ : SymTy} (h : tebStateHasTypedSym (Ω.setLocal x sl) σ τ = true) :
    tebStateHasTypedSym Ω σ τ = true ∨
      (match sl with | .live v => tebValHasTypedSym σ τ v = true | .dead _ => False) := by
  simp only [tebStateHasTypedSym, SymState.setLocal, Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with (⟨⟨y, s⟩, hm, hs⟩ | han) | habs
  · have hm' : (Ω.setLocal x sl).getLocal? y = some s :=
      (SymState.getLocal?_eq_some_iff_mem_toList (Ω.setLocal x sl) y s).mpr hm
    by_cases hyx : y = x
    · subst hyx
      rw [SymState.getLocal?_setLocal_self] at hm'; injection hm' with hEq; subst hEq
      cases sl with | dead _ => cases hs | live v => exact .inr hs
    · rw [SymState.getLocal?_setLocal_ne Ω sl (Ne.symm hyx)] at hm'
      exact .inl (.inl (.inl ⟨(y, s), (SymState.getLocal?_eq_some_iff_mem_toList Ω y s).mp hm', hs⟩))
  · exact .inl (.inl (.inr han))
  · exact .inl (.inr habs)

theorem tebStateHasTypedSym_setAnon {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal}
    {σ : SymId} {τ : SymTy} (h : tebStateHasTypedSym (Ω.setAnon u v) σ τ = true) :
    tebStateHasTypedSym Ω σ τ = true ∨ tebValHasTypedSym σ τ v = true := by
  simp only [tebStateHasTypedSym, SymState.setAnon, Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with (hloc | ⟨⟨u', v'⟩, hm, hv⟩) | habs
  · exact .inl (.inl (.inl hloc))
  · have hm' : (Ω.setAnon u v).getAnon? u' = some v' :=
      (SymState.getAnon?_eq_some_iff_mem_toList (Ω.setAnon u v) u' v').mpr hm
    by_cases hu : u' = u
    · subst hu
      rw [SymState.getAnon?_setAnon_self] at hm'; injection hm' with hEq; subst hEq; exact .inr hv
    · rw [SymState.getAnon?_setAnon_ne Ω v (Ne.symm hu)] at hm'
      exact .inl (.inl (.inr ⟨(u', v'), (SymState.getAnon?_eq_some_iff_mem_toList Ω u' v').mp hm', hv⟩))
  · exact .inl (.inr habs)

theorem tebSymHole_write?_hasTypedSym {Ω Ω' : SymState} {h : SymHole} {w : SymVal}
    {σ : SymId} {τ : SymTy} (hw : h.write? Ω w = some Ω')
    (ht : tebStateHasTypedSym Ω' σ τ = true) :
    tebStateHasTypedSym Ω σ τ = true ∨ tebValHasTypedSym σ τ w = true := by
  cases h with
  | localHole x C =>
    simp only [SymHole.write?] at hw
    cases hx : Ω.getLocal? x <;> simp only [hx] at hw <;> try contradiction
    rename_i sl; cases sl <;> simp only at hw <;> try contradiction
    rename_i root
    split at hw <;> try contradiction
    rename_i hex; obtain ⟨mid, hmid⟩ := Option.isSome_iff_exists.mp hex
    injection hw with hEq; subst hEq
    rcases tebStateHasTypedSym_setLocal ht with h0 | hnew
    · exact .inl h0
    · rcases tebValHasTypedSym_plug hmid hnew with hroot | hw'
      · left; simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl (.inl ⟨(x, .live root), (SymState.getLocal?_eq_some_iff_mem_toList Ω x (.live root)).mp hx, hroot⟩)
      · exact .inr hw'
  | anonHole u C =>
    simp only [SymHole.write?] at hw
    cases hu : Ω.getAnon? u <;> simp only [hu] at hw <;> try contradiction
    rename_i root
    split at hw <;> try contradiction
    rename_i hex; obtain ⟨mid, hmid⟩ := Option.isSome_iff_exists.mp hex
    injection hw with hEq; subst hEq
    rcases tebStateHasTypedSym_setAnon ht with h0 | hnew
    · exact .inl h0
    · rcases tebValHasTypedSym_plug hmid hnew with hroot | hw'
      · left; simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl (.inr ⟨(u, root), (SymState.getAnon?_eq_some_iff_mem_toList Ω u root).mp hu, hroot⟩)
      · exact .inr hw'

theorem tebStateHasTypedSym_storageDead {Ω Ω' : SymState} {x : LocalId} {ty : SymTy}
    {σ : SymId} {τ : SymTy} (hd : Ω.storageDead x ty = some Ω')
    (ht : tebStateHasTypedSym Ω' σ τ = true) : tebStateHasTypedSym Ω σ τ = true := by
  rcases SymState.storageDead_eq_some_cases hd with
      ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨v, u, _, hx, _, _, _, rfl⟩
  · exact ht
  · rcases tebStateHasTypedSym_setLocal ht with h0 | hdead
    · exact h0
    · cases hdead
  · rcases tebStateHasTypedSym_setLocal ht with h1 | hdead
    · rcases tebStateHasTypedSym_setAnon h1 with h0 | hv
      · exact h0
      · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
        exact .inl (.inl ⟨(x, .live v), (SymState.getLocal?_eq_some_iff_mem_toList Ω x (.live v)).mp hx, hv⟩)
    · cases hdead

theorem tebStateHasTypedSym_storageLive {Ω : SymState} {x : LocalId} {ty : SymTy}
    {σ : SymId} {τ : SymTy} (ht : tebStateHasTypedSym (Ω.storageLive x ty) σ τ = true) :
    tebStateHasTypedSym Ω σ τ = true := by
  rcases tebStateHasTypedSym_setLocal ht with h0 | hbot
  · exact h0
  · simp [tebValHasTypedSym] at hbot

theorem evalSymValFn?_congr {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    {Γ₁ Γ₂ : SymValEnv ctx}
    (hΩ : ∀ σ τ', tebStateHasTypedSym Ω σ τ' = true → Γ₁ σ τ' = Γ₂ σ τ') :
    ∀ (fuel : Nat) (v : SymVal) (τ : SymTy),
      (∀ σ τ', tebValHasTypedSym σ τ' v = true → Γ₁ σ τ' = Γ₂ σ τ') →
      evalSymValFn? krate opaqueAdts ctx Ω Γ₁ fuel v τ =
        evalSymValFn? krate opaqueAdts ctx Ω Γ₂ fuel v τ
  | 0, _, _, _ => rfl
  | fuel' + 1, v, τ, hv => by
    have ihVal : ∀ (v' : SymVal) (τ' : SymTy),
        (∀ σ τ₀, tebValHasTypedSym σ τ₀ v' = true → Γ₁ σ τ₀ = Γ₂ σ τ₀) →
        evalSymValFn? krate opaqueAdts ctx Ω Γ₁ fuel' v' τ' =
          evalSymValFn? krate opaqueAdts ctx Ω Γ₂ fuel' v' τ' :=
      fun v' τ' hv' => evalSymValFn?_congr ctx Ω hΩ fuel' v' τ' hv'
    have ihList : ∀ (vs : List SymVal) (elemTy : SymTy),
        (∀ f ∈ vs, ∀ σ τ₀, tebValHasTypedSym σ τ₀ f = true → Γ₁ σ τ₀ = Γ₂ σ τ₀) →
        evalSymValListWith? ctx (fun x t => evalSymValFn? krate opaqueAdts ctx Ω Γ₁ fuel' x t) vs elemTy =
          evalSymValListWith? ctx (fun x t => evalSymValFn? krate opaqueAdts ctx Ω Γ₂ fuel' x t) vs elemTy := by
      intro vs elemTy hvs
      induction vs with
      | nil => rfl
      | cons x xs ihxs =>
        simp only [evalSymValListWith?]
        rw [ihVal x elemTy (hvs x (.head _)), ihxs (fun y hy => hvs y (.tail _ hy))]
    have ihTup : ∀ (vs : List SymVal) (τs : List SymTy),
        (∀ f ∈ vs, ∀ σ τ₀, tebValHasTypedSym σ τ₀ f = true → Γ₁ σ τ₀ = Γ₂ σ τ₀) →
        evalSymValTupleWith? ctx (fun x t => evalSymValFn? krate opaqueAdts ctx Ω Γ₁ fuel' x t) vs τs =
          evalSymValTupleWith? ctx (fun x t => evalSymValFn? krate opaqueAdts ctx Ω Γ₂ fuel' x t) vs τs := by
      intro vs
      induction vs with
      | nil => intro τs _; cases τs <;> rfl
      | cons x xs ihxs =>
        intro τs hvs
        cases τs with
        | nil => simp only [evalSymValTupleWith?]
        | cons t ts =>
          cases xs <;> cases ts <;> simp only [evalSymValTupleWith?]
          · exact ihVal x t (hvs x (.head _))
          · rw [ihVal x t (hvs x (.head _)), ihxs _ (fun y hy => hvs y (.tail _ hy))]
    have hmem : ∀ {fs : List SymVal} {f : SymVal}, f ∈ fs →
        (v = .tuple fs ∨ (∃ a b c, v = .variant a b c fs) ∨ (∃ a, v = .array a fs) ∨ (∃ a, v = .slice a fs)) →
        ∀ σ τ₀, tebValHasTypedSym σ τ₀ f = true → Γ₁ σ τ₀ = Γ₂ σ τ₀ := by
      intro fs f hf hc σ τ₀ hft
      rcases hc with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact hv σ τ₀ (by
          simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨f, hf, hft⟩)
    have hshr : ∀ (ℓ : LLBC.Loan) (innerTy : SymTy) (ρ : RegionVar) (rk : RefKind),
        (match findLoanShr? Ω ℓ with
         | some t_loan =>
           if t_loan.isHoleTarget then
             match t_loan.read? Ω with
             | some (.loanShr ℓ' snap) =>
               if ℓ' == ℓ then Option.map (cast (ctx.carrier_ref ρ innerTy rk).symm)
                 (evalSymValFn? krate opaqueAdts ctx Ω Γ₁ fuel' snap innerTy) else none
             | _ => none
           else none
         | none => none) =
        (match findLoanShr? Ω ℓ with
         | some t_loan =>
           if t_loan.isHoleTarget then
             match t_loan.read? Ω with
             | some (.loanShr ℓ' snap) =>
               if ℓ' == ℓ then Option.map (cast (ctx.carrier_ref ρ innerTy rk).symm)
                 (evalSymValFn? krate opaqueAdts ctx Ω Γ₂ fuel' snap innerTy) else none
             | _ => none
           else none
         | none => none) := by
      intro ℓ innerTy ρ rk
      cases hf : findLoanShr? Ω ℓ
      · rfl
      · rename_i t_loan
        dsimp only
        cases ht : t_loan.isHoleTarget
        · rfl
        · cases hr : t_loan.read? Ω
          · rfl
          · rename_i v_r
            cases v_r <;> try rfl
            rename_i ℓ' snap
            dsimp only
            cases (ℓ' == ℓ)
            · rfl
            · simp only [↓reduceIte]; congr 1; apply ihVal
              intro σ τ₀ hs
              exact hΩ σ τ₀ (tebReadTarget_read?_hasTypedSym ht hr (by simpa [tebValHasTypedSym] using hs))
    cases τ with
    | pattern base pat =>
      cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only
      all_goals (first | rfl | exact congrArg _ (ihVal _ _ hv))
    | scalar st =>
      cases st with
      | Bool | Char | Float =>
        cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
          (first
            | rfl
            | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
            | exact ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h)))
      | Integer it' =>
        cases it' with
        | Unsigned u' =>
          cases v with
          | int it n =>
            cases it with
            | Unsigned u => rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]
            | Signed _ => rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]
          | sym _ _ | symB _ _ =>
            rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
            split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym]))
          | loanShr _ _ =>
            rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
            exact ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
          | _ => rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]
        | Signed i' =>
          cases v with
          | int it n =>
            cases it with
            | Unsigned _ => rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]
            | Signed i => rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]
          | sym _ _ | symB _ _ =>
            rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
            split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym]))
          | loanShr _ _ =>
            rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
            exact ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
          | _ => rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]
    | never | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ =>
      cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
        (first
          | rfl
          | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
          | exact ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h)))
    | box innerTy =>
      cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
        (first
          | rfl
          | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
          | exact congrArg _ (ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h)))
          | exact ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h)))
    | ref ρ innerTy rk =>
      cases rk with
      | Shared =>
        cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
          (first
            | rfl
            | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])) | exact hshr _ innerTy ρ .Shared)
            | exact ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h)))
      | Mut =>
        cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
          (first
            | rfl
            | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
            | exact congrArg _ (ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h)))
            | exact ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
            | exact hshr _ innerTy ρ .Mut)
    | array elemTy' len =>
      cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
        (first
          | rfl
          | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
          | exact ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
          | (congr 2; exact ihList _ _ (fun f hf => hmem hf (.inr (.inr (.inl ⟨_, rfl⟩)))))
          | (congr 2; exact ihList _ _ (fun f hf => hmem hf (.inr (.inr (.inr ⟨_, rfl⟩))))))
    | slice elemTy' =>
      cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
        (first
          | rfl
          | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
          | exact ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
          | (split
             · exact congrArg (Option.map _) (ihList _ _ (fun f hf => hmem hf (.inr (.inr (.inl ⟨_, rfl⟩)))))
             · rfl)
          | (split
             · exact congrArg (Option.map _) (ihList _ _ (fun f hf => hmem hf (.inr (.inr (.inr ⟨_, rfl⟩)))))
             · rfl))
    | tuple τs =>
      cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
        (first
          | rfl
          | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
          | exact ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
          | (congr 1; exact ihTup _ _ (fun f hf => hmem hf (.inl rfl))))
    | adt id rs ts cs trs =>
      cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
        (first
          | rfl
          | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
          | exact ihVal _ _ (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
          | (split
             · rw [ihTup _ _ (fun f hf => hmem hf (.inl rfl))]
             · rfl)
          | (split
             · split
               · rw [ihTup _ _ (fun f hf => hmem hf (.inr (.inl ⟨_, _, _, rfl⟩)))]
               · rfl
             · rfl))

theorem bindSymPairsTyped?_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (P : SymId → SymTy → Prop)
    {pairs : List (SymId × SymTy)} {vs : List (Σ τ : SymTy, ctx.carrier τ)}
    {Γ₁ Γ₂ : SymValEnv ctx} (hP : EnvValsAgreePred P Γ₁ Γ₂) :
    ∀ Γ₁' Γ₂',
      bindSymPairsTyped? ctx pairs vs Γ₁ = some Γ₁' →
      bindSymPairsTyped? ctx pairs vs Γ₂ = some Γ₂' →
      EnvValsAgreePred (fun σ τ => P σ τ ∨ (σ, τ) ∈ pairs) Γ₁' Γ₂' := by
  induction pairs generalizing P vs Γ₁ Γ₂ with
  | nil =>
    intro Γ₁' Γ₂' h1 h2 σ τ hmem
    cases vs <;> simp only [bindSymPairsTyped?, Option.some.injEq] at h1 h2 <;> try contradiction
    subst h1; subst h2
    rcases hmem with h0 | h0
    · exact hP σ τ h0
    · cases h0
  | cons p ps ih =>
    intro Γ₁' Γ₂' h1 h2 σ τ hmem
    cases vs with
    | nil => simp [bindSymPairsTyped?] at h1
    | cons v vs' =>
      rcases p with ⟨σ₀, τ₀⟩; rcases v with ⟨τv, a⟩
      dsimp only [bindSymPairsTyped?] at h1 h2
      split at h1 <;> try contradiction
      rename_i heq; subst heq; simp only [↓reduceDIte] at h2
      have hins := hP.insert σ₀ τv a
      have ihRes := ih (fun s t => P s t ∨ (s = σ₀ ∧ t = τv)) hins Γ₁' Γ₂' h1 h2
      refine ihRes σ τ ?_
      rcases hmem with h0 | hm
      · exact .inl (.inl h0)
      · rcases List.mem_cons.mp hm with hEq | htl
        · cases hEq; exact .inl (.inr ⟨rfl, rfl⟩)
        · exact .inr htl

theorem bindSymsRightProd?_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (P : SymId → SymTy → Prop)
    {σs : List SymId} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)}
    {Γ₁ Γ₂ : SymValEnv ctx} (hP : EnvValsAgreePred P Γ₁ Γ₂) :
    ∀ Γ₁' Γ₂',
      bindSymsRightProd? ctx σs τs tup Γ₁ = some Γ₁' →
      bindSymsRightProd? ctx σs τs tup Γ₂ = some Γ₂' →
      EnvValsAgreePred (fun σ τ => P σ τ ∨ (σ, τ) ∈ σs.zip τs) Γ₁' Γ₂' := by
  induction σs generalizing P τs Γ₁ Γ₂ with
  | nil =>
    intro Γ₁' Γ₂' h1 h2 σ τ hmem
    cases τs <;> simp only [bindSymsRightProd?, Option.some.injEq] at h1 h2 <;> try contradiction
    subst h1; subst h2
    rcases hmem with h0 | h0
    · exact hP σ τ h0
    · cases h0
  | cons σ₀ σs' ih =>
    intro Γ₁' Γ₂' h1 h2 σ τ hmem
    cases τs with
    | nil => simp [bindSymsRightProd?] at h1
    | cons τ₀ τs' =>
      cases σs' with
      | nil =>
        cases τs' with
        | nil =>
          simp only [bindSymsRightProd?, Option.some.injEq] at h1 h2
          subst h1; subst h2
          have hins := hP.insert σ₀ τ₀ tup
          refine hins σ τ ?_
          rcases hmem with h0 | hm
          · exact .inl h0
          · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hm
            cases hm; exact .inr ⟨rfl, rfl⟩
        | cons _ _ => simp [bindSymsRightProd?] at h1
      | cons σ₁ σs'' =>
        cases τs' with
        | nil => simp [bindSymsRightProd?] at h1
        | cons τ₁ τs'' =>
          rcases tup with ⟨a₀, tl⟩
          dsimp only [bindSymsRightProd?] at h1 h2
          have hins := hP.insert σ₀ τ₀ a₀
          have ihRes := ih (fun s t => P s t ∨ (s = σ₀ ∧ t = τ₀)) (τs := τ₁ :: τs'') (tup := tl) hins Γ₁' Γ₂' h1 h2
          refine ihRes σ τ ?_
          rcases hmem with h0 | hm
          · exact .inl (.inl h0)
          · rcases List.mem_cons.mp hm with hEq | htl
            · cases hEq; exact .inl (.inr ⟨rfl, rfl⟩)
            · exact .inr htl

theorem evalSymValFn?_some_hasTypedSym_isSome {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (Ω : SymState) (Γ : SymValEnv ctx) :
    ∀ (fuel : Nat) (v : SymVal) (τ : SymTy) (a : ctx.carrier τ),
      evalSymValFn? krate opaqueAdts ctx Ω Γ fuel v τ = some a →
      ∀ σ τ', tebValHasTypedSym σ τ' v = true → (Γ σ τ').isSome = true := by
  intro fuel
  induction fuel with
  | zero => intro v τ a h; rw [evalSymValFn?.eq_def] at h; cases h
  | succ fuel' ih =>
    have ihList : ∀ (vs : List SymVal) (elemTy : SymTy) (as' : List (ctx.carrier elemTy)),
        evalSymValListWith? ctx (fun x t => evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' x t) vs elemTy = some as' →
        ∀ f ∈ vs, ∀ σ τ', tebValHasTypedSym σ τ' f = true → (Γ σ τ').isSome = true := by
      intro vs elemTy as' hl f hf σ τ' hft
      induction vs generalizing as' with
      | nil => cases hf
      | cons x xs ihxs =>
        dsimp only [evalSymValListWith?] at hl
        cases hx : evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' x elemTy <;> rw [hx] at hl <;> try contradiction
        cases hxs : evalSymValListWith? ctx (fun x t => evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' x t) xs elemTy <;>
          rw [hxs] at hl <;> try contradiction
        rcases List.mem_cons.mp hf with hfx | htl
        · subst hfx; exact ih f elemTy _ hx σ τ' hft
        · exact ihxs _ hxs htl
    have ihTup : ∀ (vs : List SymVal) (τs : List SymTy) (tup : rightProdType (τs.map ctx.carrier)),
        evalSymValTupleWith? ctx (fun x t => evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' x t) vs τs = some tup →
        ∀ f ∈ vs, ∀ σ τ', tebValHasTypedSym σ τ' f = true → (Γ σ τ').isSome = true := by
      intro vs
      induction vs with
      | nil => intro τs tup _ f hf; cases hf
      | cons x xs ihxs =>
        intro τs tup ht f hf σ τ' hft
        cases τs with
        | nil => simp only [evalSymValTupleWith?] at ht; cases ht
        | cons t ts =>
          cases xs with
          | nil =>
            cases ts with
            | nil =>
              rcases List.mem_cons.mp hf with hfx | htl
              · subst hfx; exact ih f t tup ht σ τ' hft
              · cases htl
            | cons _ _ => simp only [evalSymValTupleWith?] at ht; cases ht
          | cons y ys =>
            cases ts with
            | nil => simp only [evalSymValTupleWith?] at ht; cases ht
            | cons t₂ ts' =>
              dsimp only [evalSymValTupleWith?] at ht
              cases hx : evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' x t <;> rw [hx] at ht <;> try contradiction
              cases htl : evalSymValTupleWith? ctx (fun x t => evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' x t)
                  (y :: ys) (t₂ :: ts') <;> rw [htl] at ht <;> try contradiction
              rcases List.mem_cons.mp hf with hfx | hmem
              · subst hfx; exact ih f t _ hx σ τ' hft
              · exact ihxs (t₂ :: ts') _ htl f hmem σ τ' hft
    have hsymLeaf : ∀ (σ₀ : SymId) (ty₀ τ : SymTy) (a : ctx.carrier τ),
        (if h : ty₀.eqUpToErasedRegions τ = true then Option.map (cast (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq h))) (Γ σ₀ ty₀) else none) = some a →
        ∀ σ τ', (σ₀ == σ && ty₀ == τ') = true → (Γ σ τ').isSome = true := by
      intro σ₀ ty₀ τ a hs σ τ' hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hv; rcases hv with ⟨rfl, rfl⟩
      split at hs <;> try cases hs
      rw [Option.map_eq_some_iff] at hs; rcases hs with ⟨a', ha', _⟩; simp [ha']
    intro v τ a h σ τ' hv
    cases τ with
    | pattern base pat =>
      cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (rw [Option.map_eq_some_iff] at h; rcases h with ⟨a', ha', _⟩; exact ih _ _ a' ha' σ τ' hv)
    | scalar st =>
      cases st with
      | Bool | Char | Float =>
        cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
        all_goals (first
          | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
          | exact ih _ _ _ h σ τ' (by simpa [tebValHasTypedSym] using hv)
          | simp [tebValHasTypedSym] at hv)
      | Integer it' =>
        cases it' <;> cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
        all_goals (first
          | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
          | exact ih _ _ _ h σ τ' (by simpa [tebValHasTypedSym] using hv)
          | simp [tebValHasTypedSym] at hv)
    | never | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ =>
      cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (first
        | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
        | exact ih _ _ _ h σ τ' (by simpa [tebValHasTypedSym] using hv)
        | simp [tebValHasTypedSym] at hv)
    | box innerTy =>
      cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (first
        | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
        | (rw [Option.map_eq_some_iff] at h; rcases h with ⟨a', ha', _⟩; exact ih _ _ a' ha' σ τ' (by simpa [tebValHasTypedSym] using hv))
        | exact ih _ _ _ h σ τ' (by simpa [tebValHasTypedSym] using hv))
    | ref ρ innerTy rk =>
      cases rk <;> cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (first
        | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
        | (rw [Option.map_eq_some_iff] at h; rcases h with ⟨a', ha', _⟩; exact ih _ _ a' ha' σ τ' (by simpa [tebValHasTypedSym] using hv))
        | exact ih _ _ _ h σ τ' (by simpa [tebValHasTypedSym] using hv)
        | simp [tebValHasTypedSym] at hv)
    | array elemTy' len =>
      cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (first
        | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
        | exact ih _ _ _ h σ τ' (by simpa [tebValHasTypedSym] using hv)
        | (split at h <;> try cases h
           rw [Option.map_eq_some_iff] at h; rcases h with ⟨as', has', _⟩
           simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
           rcases hv with ⟨f, hf, hft⟩; exact ihList _ _ as' has' f hf σ τ' hft))
    | slice elemTy' =>
      cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (first
        | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
        | exact ih _ _ _ h σ τ' (by simpa [tebValHasTypedSym] using hv)
        | ((try (split at h <;> try cases h))
           rw [Option.map_eq_some_iff] at h; rcases h with ⟨as', has', _⟩
           simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
           rcases hv with ⟨f, hf, hft⟩; exact ihList _ _ as' has' f hf σ τ' hft))
    | tuple τs =>
      cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (first
        | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
        | exact ih _ _ _ h σ τ' (by simpa [tebValHasTypedSym] using hv)
        | (rw [Option.map_eq_some_iff] at h; rcases h with ⟨tup, htup, _⟩
           simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
           rcases hv with ⟨f, hf, hft⟩; exact ihTup _ _ tup htup f hf σ τ' hft))
    | adt id rs ts cs trs =>
      cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (first
        | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
        | exact ih _ _ _ h σ τ' (by simpa [tebValHasTypedSym] using hv)
        | (split at h <;> try cases h
           simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨tup, htup, _⟩
           simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
           rcases hv with ⟨f, hf, hft⟩; exact ihTup _ _ tup htup f hf σ τ' hft)
        | (split at h <;> try cases h
           split at h <;> try cases h
           simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨tup, htup, _⟩
           simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
           rcases hv with ⟨f, hf, hft⟩; exact ihTup _ _ tup htup f hf σ τ' hft))

private theorem tebApplyCopyUpd_pres {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (y : SymVal) (n₀ n₁ : SymId) (y' : SymVal) (nsy : List SymId) (E₁ E₂ : SymValEnv ctx),
      dagPrep_refreshCopyVal? n₀ y = some (y', nsy, n₁) →
      (∀ s t, tebValHasTypedSym s t y = true → E₁ s t = E₂ s t ∧ (E₁ s t).isSome = true) →
      ∀ s t, E₁ s t = E₂ s t ∧ (E₁ s t).isSome = true →
        tebApplyCopyUpd ctx n₀ y E₁ s t = tebApplyCopyUpd ctx n₀ y E₂ s t ∧
        (tebApplyCopyUpd ctx n₀ y E₁ s t).isSome = true := by
  intro y
  induction y using SymVal.ind with
  | sym s₀ t₀ =>
    intro n₀ n₁ y' nsy E₁ E₂ hry hy s t ⟨hsEq, hsSome⟩
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at hry
    rcases hry with ⟨rfl, rfl, rfl⟩
    obtain ⟨he₀, hs₀⟩ := hy s₀ t₀ (by simp [tebValHasTypedSym])
    obtain ⟨a₀, ha₀⟩ := Option.isSome_iff_exists.mp hs₀
    have ha₀' := he₀.symm.trans ha₀
    dsimp only [tebApplyCopyUpd]; rw [ha₀, ha₀']; dsimp only
    by_cases hc : s = n₀ ∧ t = t₀
    · rcases hc with ⟨rfl, rfl⟩; simp
    · have hne : s ≠ n₀ ∨ t ≠ t₀ := by
        by_cases h1 : s = n₀
        · right; exact fun h2 => hc ⟨h1, h2⟩
        · left; exact h1
      rw [SymValEnv.insert_ne _ _ _ _ hne, SymValEnv.insert_ne _ _ _ _ hne]
      exact ⟨hsEq, hsSome⟩
  | tuple ys ihy | variant _ _ _ ys ihy | array _ ys ihy =>
    intro n₀ n₁ y' nsy E₁ E₂ hry hy s t hst
    have auxL : ∀ (zs zs' : List SymVal) (m₀ m₁ : SymId) (nsz : List SymId) (F₁ F₂ : SymValEnv ctx),
        dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? m₀ zs = some (zs', nsz, m₁) →
        (∀ z ∈ zs, ∀ s' t', tebValHasTypedSym s' t' z = true → F₁ s' t' = F₂ s' t' ∧ (F₁ s' t').isSome = true) →
        (∀ z ∈ zs, ∀ n₀ n₁ y' nsy E₁ E₂, dagPrep_refreshCopyVal? n₀ z = some (y', nsy, n₁) →
          (∀ s' t', tebValHasTypedSym s' t' z = true → E₁ s' t' = E₂ s' t' ∧ (E₁ s' t').isSome = true) →
          ∀ s' t', E₁ s' t' = E₂ s' t' ∧ (E₁ s' t').isSome = true →
            tebApplyCopyUpd ctx n₀ z E₁ s' t' = tebApplyCopyUpd ctx n₀ z E₂ s' t' ∧
            (tebApplyCopyUpd ctx n₀ z E₁ s' t').isSome = true) →
        (F₁ s t = F₂ s t ∧ (F₁ s t).isSome = true) →
        tebApplyCopyUpd.tebApplyCopyUpdList ctx m₀ zs F₁ s t =
          tebApplyCopyUpd.tebApplyCopyUpdList ctx m₀ zs F₂ s t ∧
        (tebApplyCopyUpd.tebApplyCopyUpdList ctx m₀ zs F₁ s t).isSome = true := by
      intro zs; induction zs with
      | nil => intro _ _ _ _ F₁ F₂ _ _ _ h; exact h
      | cons z zs ihzs =>
        intro zs' m₀ m₁ nsz F₁ F₂ hrz hz ihz h
        dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at hrz
        cases hz1 : dagPrep_refreshCopyVal? m₀ z with
        | none => rw [hz1] at hrz; cases hrz
        | some p1 =>
          rcases p1 with ⟨z', _, m_mid⟩; rw [hz1] at hrz; dsimp only at hrz
          rw [Option.map_eq_some_iff] at hrz; rcases hrz with ⟨⟨zs'', _, _⟩, hztl, _⟩
          dsimp only [tebApplyCopyUpd.tebApplyCopyUpdList]; rw [hz1]
          have hz_pres : ∀ s' t', F₁ s' t' = F₂ s' t' ∧ (F₁ s' t').isSome = true →
              tebApplyCopyUpd ctx m₀ z F₁ s' t' = tebApplyCopyUpd ctx m₀ z F₂ s' t' ∧
              (tebApplyCopyUpd ctx m₀ z F₁ s' t').isSome = true :=
            ihz z (.head _) m₀ m_mid z' _ F₁ F₂ hz1 (fun s' t' ht' => hz z (.head _) s' t' ht')
          exact ihzs zs'' m_mid _ _ (tebApplyCopyUpd ctx m₀ z F₁) (tebApplyCopyUpd ctx m₀ z F₂) hztl
            (fun w hw s' t' ht' => hz_pres s' t' (hz w (.tail _ hw) s' t' ht'))
            (fun w hw => ihz w (.tail _ hw)) (hz_pres s t h)
    dsimp only [dagPrep_refreshCopyVal?] at hry
    rw [Option.map_eq_some_iff] at hry; rcases hry with ⟨⟨ys', nsy', na⟩, hys, _⟩
    exact auxL ys ys' n₀ na nsy' E₁ E₂ hys
      (fun y hy0 s' t' ht' => hy s' t' (by
        simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        exact ⟨y, hy0, ht'⟩))
      ihy hst
  | _ =>
    intro n₀ n₁ y' nsy E₁ E₂ hry _ s t hst
    exact hst

theorem tebApplyCopyUpd_agree {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (v : SymVal) (P : SymId → SymTy → Prop) {Γ₁ Γ₂ : SymValEnv ctx}
      (_hP : EnvValsAgreePred P Γ₁ Γ₂)
      (v' : SymVal) (nextSym nextSym' : SymId) (ns : List SymId),
      dagPrep_refreshCopyVal? nextSym v = some (v', ns, nextSym') →
      (∀ σ τ, tebValHasTypedSym σ τ v = true → Γ₁ σ τ = Γ₂ σ τ ∧ (Γ₁ σ τ).isSome = true) →
      EnvValsAgreePred (fun σ τ => P σ τ ∨ tebValHasTypedSym σ τ v' = true)
        (tebApplyCopyUpd ctx nextSym v Γ₁) (tebApplyCopyUpd ctx nextSym v Γ₂) := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | borrowShr _ _ | borrowFake _ =>
    intro P Γ₁ Γ₂ hP v' ns₀ ns₁ ns hr _ σ τ hmem
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl, rfl⟩
    rcases hmem with h0 | h1
    · exact hP σ τ h0
    · simp [tebValHasTypedSym] at h1
  | sym σ₀ τ₀ =>
    intro P Γ₁ Γ₂ hP v' ns₀ ns₁ ns hr hv
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl, rfl⟩
    obtain ⟨heq, hsome⟩ := hv σ₀ τ₀ (by simp [tebValHasTypedSym])
    obtain ⟨a, ha1⟩ := Option.isSome_iff_exists.mp hsome
    have ha2 : Γ₂ σ₀ τ₀ = some a := heq.symm.trans ha1
    dsimp only [tebApplyCopyUpd]; rw [ha1, ha2]
    intro σ τ hmem
    rcases hmem with h0 | h1
    · exact hP.insert ns₀ τ₀ a σ τ (.inl h0)
    · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at h1
      exact hP.insert ns₀ τ₀ a σ τ (.inr ⟨h1.1.symm, h1.2.symm⟩)
  | tuple fs ih | variant tid vid disc fs ih | array elemTy fs ih =>
    have hL : ∀ (xs xs' : List SymVal) (ns₀ ns₁ : SymId) (ns : List SymId)
        (P₀ : SymId → SymTy → Prop) (G₁ G₂ : SymValEnv ctx),
        EnvValsAgreePred P₀ G₁ G₂ →
        (∀ x ∈ xs, ∀ (P' : SymId → SymTy → Prop) (G₁' G₂' : SymValEnv ctx),
          EnvValsAgreePred P' G₁' G₂' →
          ∀ v' n₀ n₁ ns',
            dagPrep_refreshCopyVal? n₀ x = some (v', ns', n₁) →
            (∀ σ τ, tebValHasTypedSym σ τ x = true → G₁' σ τ = G₂' σ τ ∧ (G₁' σ τ).isSome = true) →
            EnvValsAgreePred (fun σ τ => P' σ τ ∨ tebValHasTypedSym σ τ v' = true)
              (tebApplyCopyUpd ctx n₀ x G₁') (tebApplyCopyUpd ctx n₀ x G₂')) →
        dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? ns₀ xs = some (xs', ns, ns₁) →
        (∀ σ τ, tebValHasTypedSym σ τ (SymVal.tuple xs) = true → G₁ σ τ = G₂ σ τ ∧ (G₁ σ τ).isSome = true) →
        EnvValsAgreePred (fun σ τ => P₀ σ τ ∨ tebValHasTypedSym σ τ (SymVal.tuple xs') = true)
          (tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ xs G₁)
          (tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ xs G₂) := by
      intro xs
      induction xs with
      | nil =>
        intro xs' ns₀ ns₁ ns P₀ G₁ G₂ hP₀ _ hr _ σ τ hmem
        simp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?, Option.some.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl⟩
        rcases hmem with h0 | h1
        · exact hP₀ σ τ h0
        · simp [tebValHasTypedSym] at h1
      | cons x xs ihxs =>
        intro xs' ns₀ ns₁ ns P₀ G₁ G₂ hP₀ ihx hr hv
        dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at hr
        cases hx : dagPrep_refreshCopyVal? ns₀ x with
        | none => rw [hx] at hr; cases hr
        | some p1 =>
          rcases p1 with ⟨x', ns₁x, n₁⟩; rw [hx] at hr; dsimp only at hr
          rw [Option.map_eq_some_iff] at hr
          rcases hr with ⟨⟨xs'', ns₂x, n₂⟩, htl, rfl, rfl, rfl⟩
          have hP1 := ihx x (.head _) P₀ G₁ G₂ hP₀ x' ns₀ n₁ ns₁x hx fun σ τ hx' =>
            hv σ τ (by
              simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
              exact ⟨x, .head _, hx'⟩)
          have htlPres : ∀ σ τ, tebValHasTypedSym σ τ (SymVal.tuple xs) = true →
              tebApplyCopyUpd ctx ns₀ x G₁ σ τ = tebApplyCopyUpd ctx ns₀ x G₂ σ τ ∧
              (tebApplyCopyUpd ctx ns₀ x G₁ σ τ).isSome = true := fun σ τ hxs => by
            have hmem_xs : tebValHasTypedSym σ τ (SymVal.tuple (x :: xs)) = true := by
              simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hxs ⊢
              rcases hxs with ⟨f, hf, hft⟩; exact ⟨f, .tail _ hf, hft⟩
            exact tebApplyCopyUpd_pres ctx x ns₀ n₁ x' ns₁x G₁ G₂ hx
              (fun s' t' hx' => hv s' t' (by
                simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                exact ⟨x, .head _, hx'⟩))
              σ τ (hv σ τ hmem_xs)
          have hP2 := ihxs xs'' n₁ n₂ ns₂x (fun σ τ => P₀ σ τ ∨ tebValHasTypedSym σ τ x' = true)
            (tebApplyCopyUpd ctx ns₀ x G₁) (tebApplyCopyUpd ctx ns₀ x G₂) hP1
            (fun y hy => ihx y (.tail _ hy)) htl htlPres
          dsimp only [tebApplyCopyUpd.tebApplyCopyUpdList]; rw [hx]
          intro σ τ hmem
          rcases hmem with h0 | h1
          · exact hP2 σ τ (.inl (.inl h0))
          · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h1
            rcases h1 with ⟨f, hf, hft⟩
            rcases List.mem_cons.mp hf with rfl | htlF
            · exact hP2 σ τ (.inl (.inr hft))
            · exact hP2 σ τ (.inr (by
                simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
                exact ⟨f, htlF, hft⟩))
    all_goals
      intro P Γ₁ Γ₂ hP v' ns₀ ns₁ ns hr hv
      dsimp only [dagPrep_refreshCopyVal?] at hr
      rw [Option.map_eq_some_iff] at hr
      rcases hr with ⟨⟨fs', nsa, na⟩, hlist, hEq⟩
      injection hEq with hvEq _; subst hvEq
      have hRes := hL fs fs' ns₀ na nsa P Γ₁ Γ₂ hP ih hlist
        (fun σ τ hxs => hv σ τ (by simpa [tebValHasTypedSym] using hxs))
      intro σ τ hmem
      rcases hmem with h0 | h1
      · exact hRes σ τ (.inl h0)
      · exact hRes σ τ (.inr (by simpa [tebValHasTypedSym] using h1))
  | _ =>
    intro P Γ₁ Γ₂ _ v' ns₀ ns₁ ns hr _
    simp [dagPrep_refreshCopyVal?] at hr

end EnvAgree

/-! ### 2B. `buildSymValEnvFromVal`, `buildInitParamValEnv`, & `InitParamEnv` Uniqueness -/

section InitParamEnvUniqueness

mutual
  /-- Build a partial `SymValEnv ctx` from a symbolic value `v`, its `SymTy` `τ`, and its Layer-1
      value `a : ctx.carrier τ`, descending through `.box`, `.borrowMut`, `.tuple`, `AdtCodec`,
      arrays/slices, and `.loanShr` snapshots in `Ω` (zero `Classical.choose`). -/
  def buildSymValEnvFromVal {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) :
      Nat → (v : SymVal) → (τ : SymTy) → ctx.carrier τ → SymValEnv ctx → SymValEnv ctx
    | 0, _, _, _, Γ => Γ
    | fuel + 1, .sym σ τ', .pattern base pat, a, Γ =>
      if h : τ'.eqUpToErasedRegions (.pattern base pat) = true then
        Γ.insert σ τ' (cast (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq h)).symm a)
      else
        buildSymValEnvFromVal krate opaqueAdts ctx Ω (fuel + 1) (.sym σ τ') base (cast (ctx.carrier_pattern base pat) a) Γ
    | _fuel + 1, .sym σ τ', τ, a, Γ =>
      if h : τ'.eqUpToErasedRegions τ = true then
        Γ.insert σ τ' (cast (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq h)).symm a)
      else Γ
    | fuel + 1, .symB σ τ', .pattern base pat, a, Γ =>
      if h : τ'.eqUpToErasedRegions (.pattern base pat) = true then
        Γ.insert σ τ' (cast (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq h)).symm a)
      else
        buildSymValEnvFromVal krate opaqueAdts ctx Ω (fuel + 1) (.symB σ τ') base (cast (ctx.carrier_pattern base pat) a) Γ
    | _fuel + 1, .symB σ τ', τ, a, Γ =>
      if h : τ'.eqUpToErasedRegions τ = true then
        Γ.insert σ τ' (cast (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq h)).symm a)
      else Γ
    | fuel + 1, .loanShr _ snap, τ, a, Γ =>
      buildSymValEnvFromVal krate opaqueAdts ctx Ω (fuel + 1) snap τ a Γ
    | fuel + 1, v, .pattern base pat, a, Γ =>
      buildSymValEnvFromVal krate opaqueAdts ctx Ω (fuel + 1) v base (cast (ctx.carrier_pattern base pat) a) Γ
    | fuel + 1, .box inner, .box innerTy, a, Γ =>
      buildSymValEnvFromVal krate opaqueAdts ctx Ω (fuel + 1) inner innerTy (cast (ctx.carrier_box innerTy) a) Γ
    | fuel + 1, .borrowMut _ inner, .ref ρ innerTy .Mut, a, Γ =>
      buildSymValEnvFromVal krate opaqueAdts ctx Ω (fuel + 1) inner innerTy (cast (ctx.carrier_ref ρ innerTy .Mut) a) Γ
    | fuel + 1, .borrowShr ℓ _, .ref ρ innerTy .Shared, a, Γ =>
      match findLoanShr? Ω ℓ with
      | some t_loan =>
        if t_loan.isHoleTarget then
          match t_loan.read? Ω with
          | some (.loanShr ℓ' snap) =>
            if ℓ' == ℓ then
              buildSymValEnvFromVal krate opaqueAdts ctx Ω fuel snap innerTy
                (cast (ctx.carrier_ref ρ innerTy .Shared) a) Γ
            else Γ
          | _ => Γ
        else Γ
      | none => Γ
    | fuel + 1, .tuple vs, .tuple τs, a, Γ =>
      buildSymValEnvTuple krate opaqueAdts ctx Ω (fuel + 1) vs τs
        (unpackRightProd ctx τs (cast (ctx.carrier_tuple τs) a)) Γ
    | fuel + 1, .array _ es, .array elemTy' len, a, Γ =>
      buildSymValEnvList krate opaqueAdts ctx Ω (fuel + 1) es elemTy' (cast (ctx.carrier_array elemTy' len) a) Γ
    | fuel + 1, .slice _ es, .array elemTy' len, a, Γ =>
      buildSymValEnvList krate opaqueAdts ctx Ω (fuel + 1) es elemTy' (cast (ctx.carrier_array elemTy' len) a) Γ
    | fuel + 1, .slice _ es, .slice elemTy', a, Γ =>
      buildSymValEnvList krate opaqueAdts ctx Ω (fuel + 1) es elemTy' (cast (ctx.carrier_slice elemTy') a) Γ
    | fuel + 1, .array _ es, .slice elemTy', a, Γ =>
      buildSymValEnvList krate opaqueAdts ctx Ω (fuel + 1) es elemTy' (cast (ctx.carrier_slice elemTy') a) Γ
    | fuel + 1, .tuple vs, .adt id rs ts cs trs, a, Γ =>
      match structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel with
      | some (none, fieldTys) =>
        match ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a with
        | some tup => buildSymValEnvTuple krate opaqueAdts ctx Ω (fuel + 1) vs fieldTys (unpackRightProd ctx fieldTys tup) Γ
        | none => Γ
      | _ => Γ
    | fuel + 1, .variant id' vid disc vs, .adt id rs ts cs trs, a, Γ =>
      if id' == id then
        match enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel with
        | some (_, _fieldTys) =>
          match ctx.adtCodec.unpackVariant? id rs ts cs trs a with
          | some (vid', _, ⟨fts, tup⟩) =>
            if vid' == vid then
              buildSymValEnvTuple krate opaqueAdts ctx Ω (fuel + 1) vs fts (unpackRightProd ctx fts tup) Γ
            else Γ
          | none => Γ
        | none => Γ
      else Γ
    | _, _, _, _, Γ => Γ
  termination_by fuel v τ _ _ => (fuel, sizeOf v, sizeOf τ)
  decreasing_by
    all_goals (simp_wf; first
      | (apply Prod.Lex.left; omega; done)
      | (apply Prod.Lex.right; apply Prod.Lex.left; simp +arith; done)
      | (apply Prod.Lex.right; apply Prod.Lex.right; simp +arith; done))

  def buildSymValEnvList {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (fuel : Nat)
      (vs : List SymVal) (elemTy : SymTy) (as' : List (ctx.carrier elemTy)) (Γ : SymValEnv ctx) : SymValEnv ctx :=
    match vs, as' with
    | v :: vs', a :: as'' =>
      buildSymValEnvList krate opaqueAdts ctx Ω fuel vs' elemTy as''
        (buildSymValEnvFromVal krate opaqueAdts ctx Ω fuel v elemTy a Γ)
    | _, _ => Γ
  termination_by (fuel, sizeOf vs, 0)
  decreasing_by
    all_goals (simp_wf; apply Prod.Lex.right; apply Prod.Lex.left; omega)

  def buildSymValEnvTuple {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) (fuel : Nat)
      (vs : List SymVal) (τs : List SymTy) (as' : List (Σ τ : SymTy, ctx.carrier τ)) (Γ : SymValEnv ctx) :
      SymValEnv ctx :=
    match vs, τs, as' with
    | v :: vs', τ :: τs', ⟨τ', a⟩ :: as'' =>
      let Γ₁ := if h : τ' = τ then
        buildSymValEnvFromVal krate opaqueAdts ctx Ω fuel v τ (cast (congrArg ctx.carrier h) a) Γ else Γ
      buildSymValEnvTuple krate opaqueAdts ctx Ω fuel vs' τs' as'' Γ₁
    | _, _, _ => Γ
  termination_by (fuel, sizeOf vs, 0)
  decreasing_by
    all_goals (simp_wf; apply Prod.Lex.right; apply Prod.Lex.left; simp +arith; try omega)
end

/-- Computable fuel bound for `buildInitParamValEnv` (zero `sizeOf SymTy` dependency). -/
def initParamEnvFuel (initRes : InitSymResult) : Nat :=
  initRes.state.abs.foldl (fun acc A => acc + A.entries.length) 0 + 16

/-- Canonical initial `SymValEnv` built deterministically from `(initRes, args)` (`0` `Classical.choose`). -/
def buildInitParamValEnv {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (initRes : InitSymResult)
    (args : rightProdType (initRes.info.sig.inputs.map ctx.carrier)) : SymValEnv ctx :=
  buildSymValEnvTuple krate opaqueAdts ctx initRes.state (initParamEnvFuel initRes)
    initRes.paramVals initRes.info.sig.inputs
    (unpackRightProd ctx initRes.info.sig.inputs args) (SymValEnv.empty ctx)

/-- Whether `(σ, τ)` is reachable by traversing `v` and any `findLoanShr? Ω` snapshot. -/
def ReachableTypedSym (Ω : SymState) (σ : SymId) (τ : SymTy) : Nat → (v : SymVal) → Bool
  | 0, _ => false
  | fuel + 1, v =>
    match v with
    | .sym σ' τ' | .symB σ' τ' => (σ' == σ) && (τ' == τ)
    | .box inner | .borrowMut _ inner | .loanShr _ inner => ReachableTypedSym Ω σ τ (fuel + 1) inner
    | .borrowShr ℓ _ =>
      match findLoanShr? Ω ℓ with
      | some t_loan =>
        if t_loan.isHoleTarget then
          match t_loan.read? Ω with
          | some (.loanShr ℓ' snap) => (ℓ' == ℓ) && ReachableTypedSym Ω σ τ fuel snap
          | _ => false
        else false
      | none => false
    | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
      fs.attach.any fun ⟨f, hf⟩ =>
        have := list_mem_sizeOf_lt hf
        ReachableTypedSym Ω σ τ (fuel + 1) f
    | _ => false
termination_by fuel v => (fuel, sizeOf v)
decreasing_by
  all_goals (simp_wf; first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; simp +arith at *; try omega))

private theorem SymTy.sizeOf_eraseAllRegions_pattern (base : SymTy) (pat : TypePattern) :
    sizeOf base.eraseAllRegions < sizeOf (SymTy.pattern base pat).eraseAllRegions := by
  simp only [SymTy.eraseAllRegions, SymTy.substRegion, SymTy.pattern.sizeOf_spec]
  omega

private theorem evalSymVal_sym_sizeOf_le {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {Γ₀ : SymValEnv ctx}
    {σ₀ : SymId} {τ₀ : SymTy} :
    ∀ (τ₁ : SymTy) (a₁ : ctx.carrier τ₁),
      EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ (.sym σ₀ τ₀) τ₁ a₁ →
      sizeOf τ₀.eraseAllRegions ≤ sizeOf τ₁.eraseAllRegions
  | τ₁, a₁, h₁ => by
    cases h₁ with
    | sym _ hc₁ _ =>
      have hiff := (eqUpToErasedRegions_iff _ _).mp hc₁
      rw [hiff]
    | pattern hb₁ _ =>
      exact Nat.le_trans (evalSymVal_sym_sizeOf_le _ _ hb₁)
        (Nat.le_of_lt (SymTy.sizeOf_eraseAllRegions_pattern _ _))
termination_by τ₁ _ _ => sizeOf τ₁

private theorem evalSymVal_symB_sizeOf_le {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {Γ₀ : SymValEnv ctx}
    {σ₀ : SymId} {τ₀ : SymTy} :
    ∀ (τ₁ : SymTy) (a₁ : ctx.carrier τ₁),
      EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ (.symB σ₀ τ₀) τ₁ a₁ →
      sizeOf τ₀.eraseAllRegions ≤ sizeOf τ₁.eraseAllRegions
  | τ₁, a₁, h₁ => by
    cases h₁ with
    | symB _ hc₁ _ =>
      have hiff := (eqUpToErasedRegions_iff _ _).mp hc₁
      rw [hiff]
    | pattern hb₁ _ =>
      exact Nat.le_trans (evalSymVal_symB_sizeOf_le _ _ hb₁)
        (Nat.le_of_lt (SymTy.sizeOf_eraseAllRegions_pattern _ _))
termination_by τ₁ _ _ => sizeOf τ₁

private theorem evalSymVal_sym_eq {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ₀ : SymValEnv ctx} {σ₀ : SymId} {τ₀ : SymTy} :
    ∀ (τ : SymTy) (a : ctx.carrier τ)
      (hc : τ₀.eqUpToErasedRegions τ = true),
      EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ (.sym σ₀ τ₀) τ a →
      Γ₀ σ₀ τ₀ = some (cast (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq hc)).symm a)
  | τ, a, hc, hEval => by
    cases hEval with
    | sym hget _ _ => simpa using hget
    | pattern hbase _ =>
      rename_i b p _ _
      have hle := evalSymVal_sym_sizeOf_le b _ hbase
      have hlt := SymTy.sizeOf_eraseAllRegions_pattern b p
      have hiff := (eqUpToErasedRegions_iff _ _).mp hc
      unfold EqUpToRegions at hiff; rw [hiff] at hle; omega

private theorem evalSymVal_symB_eq {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {Γ₀ : SymValEnv ctx} {σ₀ : SymId} {τ₀ : SymTy} :
    ∀ (τ : SymTy) (a : ctx.carrier τ)
      (hc : τ₀.eqUpToErasedRegions τ = true),
      EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ (.symB σ₀ τ₀) τ a →
      Γ₀ σ₀ τ₀ = some (cast (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq hc)).symm a)
  | τ, a, hc, hEval => by
    cases hEval with
    | symB hget _ _ => simpa using hget
    | pattern hbase _ =>
      rename_i b p _ _
      have hle := evalSymVal_symB_sizeOf_le b _ hbase
      have hlt := SymTy.sizeOf_eraseAllRegions_pattern b p
      have hiff := (eqUpToErasedRegions_iff _ _).mp hc
      unfold EqUpToRegions at hiff; rw [hiff] at hle; omega

private theorem evalSymValList_eq_length {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {Γ : SymValEnv ctx} :
    ∀ {vs : List SymVal} {elemTy : SymTy} {as' : List (ctx.carrier elemTy)},
      EvalSymValList krate opaqueAdts ctx sglob Ω Γ vs elemTy as' → vs.length = as'.length
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ htl => congrArg Nat.succ (evalSymValList_eq_length htl)

private theorem evalSymValTuple_eq_length {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {Γ : SymValEnv ctx} :
    ∀ {vs : List SymVal} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)},
      EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ vs τs tup → vs.length = τs.length
  | _, _, _, .nil => rfl
  | _, _, _, .single _ => rfl
  | _, _, _, .cons _ htl => congrArg Nat.succ (evalSymValTuple_eq_length htl)

private theorem unpackRightProd_cons2 {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (τ₁ τ₂ : SymTy) (τs : List SymTy)
    (a₁ : ctx.carrier τ₁) (tl : rightProdType ((τ₂ :: τs).map ctx.carrier)) :
    unpackRightProd ctx (τ₁ :: τ₂ :: τs) (a₁, tl) =
      ⟨τ₁, a₁⟩ :: unpackRightProd ctx (τ₂ :: τs) tl := rfl

private theorem buildSymValEnvFromVal_plain {Eff : Effect.{0}} (krate : Crate)
    (opaqueAdts : List TypeDeclId) {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (Ω : SymState) (vp : SymVal)
    (hpl : (match vp with
      | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _
      | .bot _ | .loanMut _ _ | .borrowRes _ _ | .borrowFake _ | .ignored _ => true
      | _ => false) = true) :
    ∀ (fp : Nat) (τp : SymTy) (ap : ctx.carrier τp) (Gp : SymValEnv ctx),
      buildSymValEnvFromVal krate opaqueAdts ctx Ω fp vp τp ap Gp = Gp := by
  intro fp
  induction fp with
  | zero => intro _ _ _; rw [buildSymValEnvFromVal.eq_def]
  | succ fp' _ =>
    intro τp ap Gp
    have aux : ∀ (sz : Nat) (τ : SymTy) (a : ctx.carrier τ), sizeOf τ = sz →
        buildSymValEnvFromVal krate opaqueAdts ctx Ω (fp' + 1) vp τ a Gp = Gp := by
      intro sz
      induction sz using WellFounded.induction Nat.lt_wfRel.wf with
      | h sz ih =>
        intro τ a hsz
        subst hsz
        cases τ with
        | pattern base pat =>
          have hsub := ih (sizeOf base) (by dsimp [WellFoundedRelation.rel]; simp +arith) base (cast (ctx.carrier_pattern base pat) a) rfl
          cases vp <;> simp at hpl <;> rw [buildSymValEnvFromVal.eq_def] <;> exact hsub
        | ref _ _ rk => cases rk <;> cases vp <;> simp at hpl <;> rw [buildSymValEnvFromVal.eq_def]
        | _ => cases vp <;> simp at hpl <;> rw [buildSymValEnvFromVal.eq_def]
    exact aux (sizeOf τp) τp ap rfl

private theorem evalSymVal_loanShr_inv {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState} {Γ₀ : SymValEnv ctx}
    {ℓ : LLBC.Loan} {snap : SymVal} :
    ∀ (τ : SymTy) (a : ctx.carrier τ),
      EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ (.loanShr ℓ snap) τ a →
      EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ snap τ a
  | τ, a, h => by
    cases h with
    | loanShr hs => exact hs
    | pattern hb he => exact .pattern (evalSymVal_loanShr_inv _ _ hb) he
termination_by τ _ _ => sizeOf τ

theorem buildSymValEnvFromVal_eq_of_eval {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hdisj : ∀ ℓ t, findLoanShr? Ω ℓ = some t → t.isHoleTarget = true → Ω.getStaticLoan? ℓ = none)
    {Γ₀ : SymValEnv ctx} :
    ∀ (key : Nat × Nat × Nat) (fuel : Nat) (v : SymVal) (τ : SymTy) (a : ctx.carrier τ)
      (Γ_acc : SymValEnv ctx),
      key = (fuel, sizeOf v, sizeOf τ) →
      EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ v τ a →
      ∀ σ τ',
        (ReachableTypedSym Ω σ τ' fuel v = true →
          buildSymValEnvFromVal krate opaqueAdts ctx Ω fuel v τ a Γ_acc σ τ' = Γ₀ σ τ') ∧
        (ReachableTypedSym Ω σ τ' fuel v = false →
          buildSymValEnvFromVal krate opaqueAdts ctx Ω fuel v τ a Γ_acc σ τ' = Γ_acc σ τ') := by
  intro key
  induction key using WellFounded.induction (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf with
  | h key ih =>
    intro fuel v τ a Γ_acc hkey hEval σ τ'
    subst hkey
    have ihVal : ∀ (f' : Nat) (v' : SymVal) (τ₁ : SymTy) (a₁ : ctx.carrier τ₁) (G : SymValEnv ctx),
        Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (f', sizeOf v', sizeOf τ₁) (fuel, sizeOf v, sizeOf τ) →
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ v' τ₁ a₁ →
        (ReachableTypedSym Ω σ τ' f' v' = true →
          buildSymValEnvFromVal krate opaqueAdts ctx Ω f' v' τ₁ a₁ G σ τ' = Γ₀ σ τ') ∧
        (ReachableTypedSym Ω σ τ' f' v' = false →
          buildSymValEnvFromVal krate opaqueAdts ctx Ω f' v' τ₁ a₁ G σ τ' = G σ τ') :=
      fun f' v' τ₁ a₁ G hlt he => ih (f', sizeOf v', sizeOf τ₁) hlt f' v' τ₁ a₁ G rfl he σ τ'
    cases fuel with
    | zero => exact ⟨fun h => (by rw [ReachableTypedSym.eq_def] at h; cases h), fun _ => by rw [buildSymValEnvFromVal.eq_def]⟩
    | succ fuel' =>
      have ihList : ∀ (vs : List SymVal) (elemTy : SymTy) (as' : List (ctx.carrier elemTy)) (G : SymValEnv ctx),
          sizeOf vs < sizeOf v →
          EvalSymValList krate opaqueAdts ctx sglob Ω Γ₀ vs elemTy as' →
          (vs.any (ReachableTypedSym Ω σ τ' (fuel' + 1)) = true →
            buildSymValEnvList krate opaqueAdts ctx Ω (fuel' + 1) vs elemTy as' G σ τ' = Γ₀ σ τ') ∧
          (vs.any (ReachableTypedSym Ω σ τ' (fuel' + 1)) = false →
            buildSymValEnvList krate opaqueAdts ctx Ω (fuel' + 1) vs elemTy as' G σ τ' = G σ τ') := by
        intro vs
        induction vs with
        | nil =>
          intro elemTy as' G _ hl; cases hl
          exact ⟨fun h => (by simp at h), fun _ => by rw [buildSymValEnvList.eq_def]⟩
        | cons x xs ih_xs =>
          intro elemTy as' G hsz hl
          cases hl with | cons hhd htl =>
          rename_i ax axs
          have hxsz : sizeOf x < sizeOf v := by simp +arith at hsz; omega
          have hxssz : sizeOf xs < sizeOf v := by simp +arith at hsz; omega
          have ih_x := ihVal (fuel' + 1) x elemTy ax G (.right _ (.left _ _ hxsz)) hhd
          have ih_rest := ih_xs elemTy axs (buildSymValEnvFromVal krate opaqueAdts ctx Ω (fuel' + 1) x elemTy ax G) hxssz htl
          rw [buildSymValEnvList.eq_def]; dsimp only
          constructor
          · intro hmem
            simp only [List.any_cons, Bool.or_eq_true] at hmem
            cases hr : ReachableTypedSym Ω σ τ' (fuel' + 1) x <;> cases hrt : xs.any (ReachableTypedSym Ω σ τ' (fuel' + 1))
            · rw [hr, hrt] at hmem; cases hmem with | inl c => cases c | inr c => cases c
            · exact ih_rest.1 hrt
            · rw [ih_rest.2 hrt]; exact ih_x.1 hr
            · exact ih_rest.1 hrt
          · intro hnot
            simp only [List.any_cons, Bool.or_eq_false_iff] at hnot
            rw [ih_rest.2 hnot.2, ih_x.2 hnot.1]
      have ihTup : ∀ (vs : List SymVal) (τs : List SymTy) (tup : rightProdType (τs.map ctx.carrier)) (G : SymValEnv ctx),
          sizeOf vs < sizeOf v →
          EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ₀ vs τs tup →
          (vs.any (ReachableTypedSym Ω σ τ' (fuel' + 1)) = true →
            buildSymValEnvTuple krate opaqueAdts ctx Ω (fuel' + 1) vs τs (unpackRightProd ctx τs tup) G σ τ' = Γ₀ σ τ') ∧
          (vs.any (ReachableTypedSym Ω σ τ' (fuel' + 1)) = false →
            buildSymValEnvTuple krate opaqueAdts ctx Ω (fuel' + 1) vs τs (unpackRightProd ctx τs tup) G σ τ' = G σ τ') := by
        intro vs
        induction vs with
        | nil =>
          intro τs tup G _ htup; cases htup
          exact ⟨fun h => (by simp at h), fun _ => by rw [buildSymValEnvTuple.eq_def]⟩
        | cons x xs ih_xs =>
          intro τs tup G hsz htup
          cases htup with
          | single ha =>
            have hxsz : sizeOf x < sizeOf v := by simp +arith at hsz; omega
            have ih_x := ihVal (fuel' + 1) x _ _ G (.right _ (.left _ _ hxsz)) ha
            simp only [unpackRightProd]
            rw [buildSymValEnvTuple.eq_def]; dsimp only; rw [buildSymValEnvTuple.eq_def]; simp only [↓reduceDIte, cast_eq]
            constructor
            · intro hm; simp only [List.any_cons, List.any_nil, Bool.or_false] at hm; exact ih_x.1 hm
            · intro hm; simp only [List.any_cons, List.any_nil, Bool.or_false] at hm; exact ih_x.2 hm
          | cons hhd htl =>
            rename_i x₂ xs' t₁ t₂ ts ax₁ tl
            have hxsz : sizeOf x < sizeOf v := by simp +arith at hsz; omega
            have hxssz : sizeOf (x₂ :: xs') < sizeOf v := by
              have hlt : sizeOf (x₂ :: xs') < sizeOf (x :: x₂ :: xs') := by simp +arith
              exact Nat.lt_trans hlt hsz
            have ih_x := ihVal (fuel' + 1) x t₁ ax₁ G (.right _ (.left _ _ hxsz)) hhd
            have ih_rest := ih_xs (t₂ :: ts) tl (buildSymValEnvFromVal krate opaqueAdts ctx Ω (fuel' + 1) x t₁ ax₁ G) hxssz htl
            rw [unpackRightProd_cons2, buildSymValEnvTuple.eq_def]; simp only [↓reduceDIte, cast_eq]
            constructor
            · intro hmem
              rw [List.any_cons, Bool.or_eq_true] at hmem
              cases hr : ReachableTypedSym Ω σ τ' (fuel' + 1) x <;>
                cases hrt : (x₂ :: xs').any (ReachableTypedSym Ω σ τ' (fuel' + 1))
              · rw [hr, hrt] at hmem; cases hmem with | inl c => cases c | inr c => cases c
              · exact ih_rest.1 hrt
              · rw [ih_rest.2 hrt]; exact ih_x.1 hr
              · exact ih_rest.1 hrt
            · intro hnot
              rw [List.any_cons, Bool.or_eq_false_iff] at hnot
              rw [ih_rest.2 hnot.2, ih_x.2 hnot.1]
      have hListAny_eq : ∀ (fs : List SymVal),
          (fs.attach.any fun ⟨f, _⟩ => ReachableTypedSym Ω σ τ' (fuel' + 1) f) =
            fs.any (ReachableTypedSym Ω σ τ' (fuel' + 1)) := by
        intro fs; induction fs with
        | nil => rfl
        | cons f fs ihf => simp [List.attach_cons, List.any_cons]
      cases v with
      | sym σ₀ τ₀ =>
        cases τ with
        | pattern base pat =>
          rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only
          by_cases heqTy : τ₀.eqUpToErasedRegions (.pattern base pat) = true
          · simp only [heqTy, ↓reduceDIte]
            have hget := evalSymVal_sym_eq (.pattern base pat) a heqTy hEval
            constructor
            · intro hr
              simp only [Bool.and_eq_true, beq_iff_eq] at hr
              rcases hr with ⟨rfl, rfl⟩
              simp [hget]
            · intro hr
              have hne : σ ≠ σ₀ ∨ τ' ≠ τ₀ := by
                by_cases h1 : σ = σ₀
                · right; intro h2; subst h1 h2; simp at hr
                · left; exact h1
              exact SymValEnv.insert_ne Γ_acc τ₀ τ' _ hne
          · simp only [heqTy, Bool.false_eq_true, ↓reduceDIte]
            cases hEval with
            | sym _ hc _ => exact absurd hc heqTy
            | pattern hbase _ =>
              have hcast : ∀ (heq : ctx.carrier base = ctx.carrier (.pattern base pat)) (ab : ctx.carrier base),
                  cast (ctx.carrier_pattern base pat) (cast heq ab) = ab := fun _ _ => by simp
              rw [hcast]
              have hR := ihVal (fuel' + 1) (.sym σ₀ τ₀) base _ Γ_acc
                (.right _ (.right _ (by simp +arith))) hbase
              simpa only [ReachableTypedSym.eq_def] using hR
        | _ =>
          cases hEval with
          | sym hget hc _ =>
            rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only
            simp only [hc, ↓reduceDIte]
            constructor
            · intro hr
              simp only [Bool.and_eq_true, beq_iff_eq] at hr
              rcases hr with ⟨rfl, rfl⟩
              simpa using hget.symm
            · intro hr
              have hne : σ ≠ σ₀ ∨ τ' ≠ τ₀ := by
                by_cases h1 : σ = σ₀
                · right; intro h2; subst h1 h2; simp at hr
                · left; exact h1
              exact SymValEnv.insert_ne Γ_acc τ₀ τ' _ hne
      | symB σ₀ τ₀ =>
        cases τ with
        | pattern base pat =>
          rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only
          by_cases heqTy : τ₀.eqUpToErasedRegions (.pattern base pat) = true
          · simp only [heqTy, ↓reduceDIte]
            have hget := evalSymVal_symB_eq (.pattern base pat) a heqTy hEval
            constructor
            · intro hr
              simp only [Bool.and_eq_true, beq_iff_eq] at hr
              rcases hr with ⟨rfl, rfl⟩
              simp [hget]
            · intro hr
              have hne : σ ≠ σ₀ ∨ τ' ≠ τ₀ := by
                by_cases h1 : σ = σ₀
                · right; intro h2; subst h1 h2; simp at hr
                · left; exact h1
              exact SymValEnv.insert_ne Γ_acc τ₀ τ' _ hne
          · simp only [heqTy, Bool.false_eq_true, ↓reduceDIte]
            cases hEval with
            | symB _ hc _ => exact absurd hc heqTy
            | pattern hbase _ =>
              have hcast : ∀ (heq : ctx.carrier base = ctx.carrier (.pattern base pat)) (ab : ctx.carrier base),
                  cast (ctx.carrier_pattern base pat) (cast heq ab) = ab := fun _ _ => by simp
              rw [hcast]
              have hR := ihVal (fuel' + 1) (.symB σ₀ τ₀) base _ Γ_acc
                (.right _ (.right _ (by simp +arith))) hbase
              simpa only [ReachableTypedSym.eq_def] using hR
        | _ =>
          cases hEval with
          | symB hget hc _ =>
            rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only
            simp only [hc, ↓reduceDIte]
            constructor
            · intro hr
              simp only [Bool.and_eq_true, beq_iff_eq] at hr
              rcases hr with ⟨rfl, rfl⟩
              simpa using hget.symm
            · intro hr
              have hne : σ ≠ σ₀ ∨ τ' ≠ τ₀ := by
                by_cases h1 : σ = σ₀
                · right; intro h2; subst h1 h2; simp at hr
                · left; exact h1
              exact SymValEnv.insert_ne Γ_acc τ₀ τ' _ hne
      | loanShr ℓ snap =>
        rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only
        exact ihVal (fuel' + 1) snap τ a Γ_acc (.right _ (.left _ _ (by simp +arith)))
          (evalSymVal_loanShr_inv τ a hEval)
      | box inner =>
        cases τ with
        | pattern base pat =>
          cases hEval with | pattern hbase _ =>
            rw [buildSymValEnvFromVal.eq_def]; dsimp only
            have hcast : ∀ (heq : ctx.carrier base = ctx.carrier (.pattern base pat)) (ab : ctx.carrier base),
                cast (ctx.carrier_pattern base pat) (cast heq ab) = ab := fun _ _ => by simp
            rw [hcast]
            exact ihVal (fuel' + 1) (.box inner) base _ Γ_acc (.right _ (.right _ (by simp +arith))) hbase
        | box innerTy =>
          cases hEval with | box hinner =>
            rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only
            have hcast : ∀ (heq : ctx.carrier innerTy = ctx.carrier innerTy.box) (ab : ctx.carrier innerTy),
                cast (ctx.carrier_box innerTy) (cast heq ab) = ab := fun _ _ => by simp
            rw [hcast]
            exact ihVal (fuel' + 1) inner innerTy _ Γ_acc (.right _ (.left _ _ (by simp +arith))) hinner
        | _ => cases hEval
      | borrowMut ℓ inner =>
        cases τ with
        | pattern base pat =>
          cases hEval with | pattern hbase _ =>
            rw [buildSymValEnvFromVal.eq_def]; dsimp only
            have hcast : ∀ (heq : ctx.carrier base = ctx.carrier (.pattern base pat)) (ab : ctx.carrier base),
                cast (ctx.carrier_pattern base pat) (cast heq ab) = ab := fun _ _ => by simp
            rw [hcast]
            exact ihVal (fuel' + 1) (.borrowMut ℓ inner) base _ Γ_acc (.right _ (.right _ (by simp +arith))) hbase
        | ref ρ innerTy rk =>
          cases rk with
          | Shared => cases hEval
          | Mut =>
            cases hEval with | borrowMut hinner =>
              rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only
              have hcast : ∀ (heq : ctx.carrier innerTy = ctx.carrier (.ref ρ innerTy .Mut)) (ab : ctx.carrier innerTy),
                  cast (ctx.carrier_ref ρ innerTy .Mut) (cast heq ab) = ab := fun _ _ => by simp
              rw [hcast]
              exact ihVal (fuel' + 1) inner innerTy _ Γ_acc (.right _ (.left _ _ (by simp +arith))) hinner
        | _ => cases hEval
      | borrowShr ℓ ty_b =>
        cases τ with
        | pattern base pat =>
          cases hEval with | pattern hbase _ =>
            rw [buildSymValEnvFromVal.eq_def]; dsimp only
            have hcast : ∀ (heq : ctx.carrier base = ctx.carrier (.pattern base pat)) (ab : ctx.carrier base),
                cast (ctx.carrier_pattern base pat) (cast heq ab) = ab := fun _ _ => by simp
            rw [hcast]
            exact ihVal (fuel' + 1) (.borrowShr ℓ ty_b) base _ Γ_acc (.right _ (.right _ (by simp +arith))) hbase
        | ref ρ innerTy rk =>
          cases rk with
          | Mut => cases hEval
          | Shared =>
            rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only
            cases hf : findLoanShr? Ω ℓ with
            | none => exact ⟨fun h => (by cases h), fun _ => rfl⟩
            | some t_loan =>
              dsimp only
              cases ht : t_loan.isHoleTarget with
              | false => exact ⟨fun h => (by cases h), fun _ => rfl⟩
              | true =>
                cases hr : t_loan.read? Ω with
                | none => exact ⟨fun h => (by cases h), fun _ => rfl⟩
                | some vr =>
                  cases vr with
                  | loanShr ℓ' snap =>
                    dsimp only
                    by_cases hleq : ℓ' = ℓ
                    · subst hleq
                      simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and]
                      cases hEval with
                      | borrowShrStatic hsg hl _ _ =>
                        have hst := (hsglob _ _ hsg).1; rw [hl, hdisj ℓ' t_loan hf ht] at hst; cases hst
                      | borrowShrLocal hf' ht' hr' hsnap =>
                        rw [hf, Option.some.injEq] at hf'; subst hf'
                        rw [hr, Option.some.injEq, SymVal.loanShr.injEq] at hr'; rcases hr' with ⟨_, rfl⟩
                        have hcast : ∀ (heq : ctx.carrier innerTy = ctx.carrier (.ref ρ innerTy .Shared)) (ab : ctx.carrier innerTy),
                            cast (ctx.carrier_ref ρ innerTy .Shared) (cast heq ab) = ab := fun _ _ => by simp
                        rw [hcast]
                        exact ihVal fuel' snap innerTy _ Γ_acc (.left _ _ (Nat.lt_succ_self _)) hsnap
                    · have hbf : (ℓ' == ℓ) = false := beq_false_of_ne hleq
                      rw [hbf]
                      exact ⟨fun h => (by cases h), fun _ => rfl⟩
                  | _ => exact ⟨fun h => (by cases h), fun _ => rfl⟩
        | _ => cases hEval
      | tuple vs =>
        cases τ with
        | pattern base pat =>
          cases hEval with | pattern hbase _ =>
            rw [buildSymValEnvFromVal.eq_def]; dsimp only
            have hcast : ∀ (heq : ctx.carrier base = ctx.carrier (.pattern base pat)) (ab : ctx.carrier base),
                cast (ctx.carrier_pattern base pat) (cast heq ab) = ab := fun _ _ => by simp
            rw [hcast]
            exact ihVal (fuel' + 1) (.tuple vs) base _ Γ_acc (.right _ (.right _ (by simp +arith))) hbase
        | tuple τs =>
          cases hEval with
          | tuple htup heq ha =>
            rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only
            simp only [hListAny_eq]
            have hcast : ∀ (heq' : rightProdType (τs.map ctx.carrier) = ctx.carrier (.tuple τs))
                (ab : rightProdType (τs.map ctx.carrier)),
                cast (ctx.carrier_tuple τs) (cast heq' ab) = ab := fun _ _ => by simp
            subst ha; rw [hcast]
            exact ihTup vs τs _ Γ_acc (by simp +arith) htup
        | adt id rs ts cs trs =>
          cases hEval with
          | structAdt hfields htup hpack =>
            rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only
            rw [hfields]; dsimp only
            rw [ctx.adtCodec.struct_roundtrip id rs ts cs trs _ _ a hpack]; dsimp only
            simp only [hListAny_eq]
            exact ihTup vs _ _ Γ_acc (by simp +arith) htup
        | _ => cases hEval
      | variant id vid disc vs =>
        cases τ with
        | pattern base pat =>
          cases hEval with | pattern hbase _ =>
            rw [buildSymValEnvFromVal.eq_def]; dsimp only
            have hcast : ∀ (heq : ctx.carrier base = ctx.carrier (.pattern base pat)) (ab : ctx.carrier base),
                cast (ctx.carrier_pattern base pat) (cast heq ab) = ab := fun _ _ => by simp
            rw [hcast]
            exact ihVal (fuel' + 1) (.variant id vid disc vs) base _ Γ_acc (.right _ (.right _ (by simp +arith))) hbase
        | adt id' rs ts cs trs =>
          cases hEval with
          | enumAdt hfields htup hpack =>
            rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only
            obtain ⟨disc', hunp⟩ := ctx.adtCodec.variant_roundtrip id rs ts cs trs vid _ _ a hpack
            simp only [beq_self_eq_true, ↓reduceIte]; rw [hfields]; dsimp only; rw [hunp]; dsimp only
            simp only [beq_self_eq_true, ↓reduceIte, hListAny_eq]
            exact ihTup vs _ _ Γ_acc (by simp +arith) htup
        | _ => cases hEval
      | array elemTy es =>
        cases τ with
        | pattern base pat =>
          cases hEval with | pattern hbase _ =>
            rw [buildSymValEnvFromVal.eq_def]; dsimp only
            have hcast : ∀ (heq : ctx.carrier base = ctx.carrier (.pattern base pat)) (ab : ctx.carrier base),
                cast (ctx.carrier_pattern base pat) (cast heq ab) = ab := fun _ _ => by simp
            rw [hcast]
            exact ihVal (fuel' + 1) (.array elemTy es) base _ Γ_acc (.right _ (.right _ (by simp +arith))) hbase
        | array elemTy' len =>
          cases hEval with | array _ _ helems =>
            rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only; simp only [hListAny_eq]
            have hcast : ∀ (heq : List (ctx.carrier elemTy') = ctx.carrier (elemTy'.array len))
                (ab : List (ctx.carrier elemTy')),
                cast (ctx.carrier_array elemTy' len) (cast heq ab) = ab := fun _ _ => by simp
            rw [hcast]; exact ihList es elemTy' _ Γ_acc (by simp +arith) helems
        | slice elemTy' =>
          cases hEval with | arrayAsSlice _ helems =>
            rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only; simp only [hListAny_eq]
            have hcast : ∀ (heq : List (ctx.carrier elemTy') = ctx.carrier elemTy'.slice)
                (ab : List (ctx.carrier elemTy')),
                cast (ctx.carrier_slice elemTy') (cast heq ab) = ab := fun _ _ => by simp
            rw [hcast]; exact ihList es elemTy' _ Γ_acc (by simp +arith) helems
        | _ => cases hEval
      | slice elemTy es =>
        cases τ with
        | pattern base pat =>
          cases hEval with | pattern hbase _ =>
            rw [buildSymValEnvFromVal.eq_def]; dsimp only
            have hcast : ∀ (heq : ctx.carrier base = ctx.carrier (.pattern base pat)) (ab : ctx.carrier base),
                cast (ctx.carrier_pattern base pat) (cast heq ab) = ab := fun _ _ => by simp
            rw [hcast]
            exact ihVal (fuel' + 1) (.slice elemTy es) base _ Γ_acc (.right _ (.right _ (by simp +arith))) hbase
        | slice elemTy' =>
          cases hEval with | slice _ helems =>
            rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only; simp only [hListAny_eq]
            have hcast : ∀ (heq : List (ctx.carrier elemTy') = ctx.carrier elemTy'.slice)
                (ab : List (ctx.carrier elemTy')),
                cast (ctx.carrier_slice elemTy') (cast heq ab) = ab := fun _ _ => by simp
            rw [hcast]; exact ihList es elemTy' _ Γ_acc (by simp +arith) helems
        | array elemTy' len =>
          cases hEval with | sliceAsArray _ _ helems =>
            rw [buildSymValEnvFromVal.eq_def, ReachableTypedSym.eq_def]; dsimp only; simp only [hListAny_eq]
            have hcast : ∀ (heq : List (ctx.carrier elemTy') = ctx.carrier (elemTy'.array len))
                (ab : List (ctx.carrier elemTy')),
                cast (ctx.carrier_array elemTy' len) (cast heq ab) = ab := fun _ _ => by simp
            rw [hcast]; exact ihList es elemTy' _ Γ_acc (by simp +arith) helems
        | _ => cases hEval
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
      | borrowRes _ _ | borrowFake _ | ignored _ =>
        exact ⟨fun h => (by rw [ReachableTypedSym.eq_def] at h; cases h),
               fun _ => (by rw [buildSymValEnvFromVal_plain krate opaqueAdts ctx Ω _ rfl])⟩

/-- Whether `v` contains no `.loanShr` subterm anywhere. -/
def tebNoLoanShr : SymVal → Bool
  | .loanShr _ _ => false
  | .box v | .borrowMut _ v => tebNoLoanShr v
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ =>
      have := list_mem_sizeOf_lt hf
      tebNoLoanShr f
  | _ => true
termination_by v => sizeOf v

private theorem tebNoLoanShr_extract? {C : SymValCtx} {w : SymVal} {ℓ : LLBC.Loan} {snap : SymVal}
    (hno : tebNoLoanShr w = true) (hex : C.extract? w = some (.loanShr ℓ snap)) : False := by
  rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
  induction C with
  | hole => simp [SymValCtx.plug, tebNoLoanShr] at hno
  | box _ ih | borrowMut _ _ ih =>
    exact ih (by simpa [SymValCtx.plug, tebNoLoanShr] using hno)
  | loanShr _ _ _ => simp [SymValCtx.plug, tebNoLoanShr] at hno
  | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
    simp only [SymValCtx.plug, tebNoLoanShr, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at hno
    exact ih (hno _ (by simp))

private theorem tebDagWellScoped_ty_allRegions {nt nc : Nat} {regOk : RegionVar → Bool} :
    ∀ (sz : Nat) (τ : SymTy), sizeOf τ = sz → τ.dagWellScoped nt nc regOk = true →
      ∀ r ∈ τ.allRegions, regOk r = true := by
  have aux : ∀ (sz : Nat),
      (∀ (tr : SymTraitRef), sizeOf tr ≤ sz → tr.dagWellScoped nt nc regOk = true →
        ∀ r ∈ tr.allRegions, regOk r = true) ∧
      (∀ (τ : SymTy), sizeOf τ ≤ sz → τ.dagWellScoped nt nc regOk = true →
        ∀ r ∈ τ.allRegions, regOk r = true) := by
    intro sz
    induction sz using WellFounded.induction Nat.lt_wfRel.wf with
    | h sz ih =>
      constructor
      · intro tr hsz h r hr
        cases tr with
        | clause _ | selfId => simp [SymTraitRef.allRegions] at hr
        | parentClause b _ | itemClause b _ _ =>
          have hsb : sizeOf b < sz := by simp +arith at hsz; omega
          exact (ih (sizeOf b) hsb).1 b (Nat.le_refl _) (by simpa [SymTraitRef.dagWellScoped] using h) r (by simpa [SymTraitRef.allRegions] using hr)
        | traitImpl id rs ts cs trs =>
          rw [SymTraitRef.dagWellScoped] at h
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at h
          simp only [SymTraitRef.allRegions, List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
          rcases hr with (h1 | ⟨t, ht, hrt⟩) | ⟨tr', htr', hrtr⟩
          · exact h.1.1 r h1
          · have hlt := SymTraitRef.mem_traitImpl_types_sizeOf_lt (implId := id) (rs := rs) (cs := cs) (trs := trs) ht
            exact (ih (sizeOf t) (Nat.lt_of_lt_of_le hlt hsz)).2 t (Nat.le_refl _) (h.1.2 ⟨t, ht⟩) r hrt
          · have hlt := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt (implId := id) (rs := rs) (ts := ts) (cs := cs) htr'
            exact (ih (sizeOf tr') (Nat.lt_of_lt_of_le hlt hsz)).1 tr' (Nat.le_refl _) (h.2 ⟨tr', htr'⟩) r hrtr
        | builtinOrAuto tid assocTys =>
          rw [SymTraitRef.dagWellScoped] at h
          simp only [List.all_eq_true, List.mem_attach, true_implies] at h
          simp only [SymTraitRef.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, Prod.exists] at hr
          obtain ⟨aid, t, ht, hrt⟩ := hr
          have hlt := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          exact (ih (sizeOf t) (Nat.lt_of_lt_of_le hlt hsz)).2 t (Nat.le_refl _) (h ⟨(aid, t), ht⟩) r hrt
      · intro τ hsz h r hr
        cases τ with
        | scalar _ | typeVar _ | never => simp [SymTy.allRegions] at hr
        | tuple elems =>
          rw [SymTy.dagWellScoped] at h
          simp only [List.all_eq_true, List.mem_attach, true_implies] at h
          simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
          obtain ⟨e, he, hre⟩ := hr
          have hlt := SymTy.mem_tuple_sizeOf_lt he
          exact (ih (sizeOf e) (Nat.lt_of_lt_of_le hlt hsz)).2 e (Nat.le_refl _) (h ⟨e, he⟩) r hre
        | array elem _ | slice elem | box elem | rawPtr elem _ | pattern elem _ =>
          have hlt : sizeOf elem < sz := by simp +arith at hsz; omega
          exact (ih (sizeOf elem) hlt).2 elem (Nat.le_refl _)
            (by simpa [SymTy.dagWellScoped] using h) r (by simpa [SymTy.allRegions] using hr)
        | ref ρ inner kind =>
          rw [SymTy.dagWellScoped] at h; simp only [Bool.and_eq_true] at h
          rw [SymTy.allRegions] at hr; rcases List.mem_cons.mp hr with rfl | htl
          · exact h.1
          · have hlt : sizeOf inner < sizeOf (SymTy.ref ρ inner kind) := by simp +arith
            exact (ih (sizeOf inner) (Nat.lt_of_lt_of_le hlt hsz)).2 inner (Nat.le_refl _) h.2 r htl
        | fnDef _ rs =>
          rw [SymTy.dagWellScoped] at h; simp only [List.all_eq_true] at h
          rw [SymTy.allRegions] at hr; exact h r hr
        | fnPtr inputs output =>
          rw [SymTy.dagWellScoped] at h
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at h
          simp only [SymTy.allRegions, List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
          rcases hr with ⟨e, he, hre⟩ | hro
          · have hlt := SymTy.mem_fnPtr_inputs_sizeOf_lt (output := output) he
            exact (ih (sizeOf e) (Nat.lt_of_lt_of_le hlt hsz)).2 e (Nat.le_refl _) (h.1 ⟨e, he⟩) r hre
          · have hlt : sizeOf output < sizeOf (SymTy.fnPtr inputs output) := by simp +arith
            exact (ih (sizeOf output) (Nat.lt_of_lt_of_le hlt hsz)).2 output (Nat.le_refl _) h.2 r hro
        | adt id rs ts cs trs =>
          rw [SymTy.dagWellScoped] at h
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at h
          simp only [SymTy.allRegions, List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
          rcases hr with (h1 | ⟨e, he, hre⟩) | ⟨tr, htr, hrtr⟩
          · exact h.1.1 r h1
          · have hlt := SymTy.mem_adt_types_sizeOf_lt (id := id) (rs := rs) (cs := cs) (trs := trs) he
            exact (ih (sizeOf e) (Nat.lt_of_lt_of_le hlt hsz)).2 e (Nat.le_refl _) (h.1.2 ⟨e, he⟩) r hre
          · have hlt := SymTy.mem_adt_traitRefs_sizeOf_lt (id := id) (rs := rs) (ts := ts) (cs := cs) htr
            exact (ih (sizeOf tr) (Nat.lt_of_lt_of_le hlt hsz)).1 tr (Nat.le_refl _) (h.2 ⟨tr, htr⟩) r hrtr
        | traitType tr aid =>
          have hlt : sizeOf tr < sizeOf (SymTy.traitType tr aid) := by simp +arith
          exact (ih (sizeOf tr) (Nat.lt_of_lt_of_le hlt hsz)).1 tr (Nat.le_refl _)
            (by simpa [SymTy.dagWellScoped] using h) r (by simpa [SymTy.allRegions] using hr)
  intro sz τ hsz h r hr; subst hsz; exact (aux (sizeOf τ)).2 τ (Nat.le_refl _) h r hr

private theorem tebDagWellScopedFor_inputs_activeRegions {fd : FunDecl} {sig : SymFunSig}
    {extraTys : List SymTy} (h : sig.dagWellScopedFor fd extraTys = true) :
    ∀ τ ∈ sig.inputs, ∀ r ∈ τ.allRegions, r ≠ .erased → r ∈ sig.activeRegions := by
  simp only [SymFunSig.dagWellScopedFor, Bool.and_eq_true, List.all_eq_true] at h
  intro τ hτ r hr hne
  have hok := tebDagWellScoped_ty_allRegions (sizeOf τ) τ rfl (h.1.1.2 τ hτ) r hr
  cases r with
  | erased => exact absurd rfl hne
  | bound _ _ | body _ => simp at hok
  | free rid =>
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hok
    exact hok.2

private theorem teb_mem_if_eq {α : Type _} [BEq α] {r ρ : α} {x y : AbsProjEntry}
    (h : y ∈ (if r == ρ then [x] else [])) : (r == ρ) = true ∧ y = x := by
  by_cases hc : (r == ρ) = true
  · simp only [hc, ↓reduceIte, List.mem_singleton] at h; exact ⟨hc, h⟩
  · simp [hc] at h

private theorem teb_mem_if_cond_eq {c : Bool} {x y : AbsProjEntry}
    (h : y ∈ (if c then [x] else [])) : c = true ∧ y = x := by
  by_cases hc : c = true
  · simp only [hc, ↓reduceIte, List.mem_singleton] at h; exact ⟨hc, h⟩
  · simp [hc] at h

mutual
  private theorem initExternDagBuild?_tebProps (τ : SymTy) (st st' : InitGenState)
      (A P : RegionVar → List AbsProjEntry) (h : initExternDagBuild? τ st = some (A, P, st')) :
      (∀ ρ e, e ∈ A ρ → (∀ σ τ₀, tebEntryHasTypedSym σ τ₀ e = false) ∧
        (match e.val? with | some w => tebNoLoanShr w = true | none => True)) ∧
      (∀ ρ e, e ∈ P ρ → (∀ σ τ₀, tebEntryHasTypedSym σ τ₀ e = false) ∧
        (match e.val? with | some w => tebNoLoanShr w = true | none => True)) := by
    rw [initExternDagBuild?.eq_def] at h
    cases hnb : τ.hasBorrows
    · simp only [hnb, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨fun _ _ hm => (by cases hm), fun _ _ hm => (by cases hm)⟩
    · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases τ with
      | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never => simp [SymTy.hasBorrows] at hnb
      | array _ _ | slice _ => simp at h
      | tuple elems => exact initExternDagListBuild?_tebProps elems st st' A P h
      | box inner => exact initExternDagBuild?_tebProps inner st st' A P h
      | pattern base _ => exact initExternDagBuild?_tebProps base st st' A P h
      | ref ρ inner kind =>
        cases kind with
        | Shared =>
          dsimp only at h
          cases her : (ρ == .erased) <;> simp only [her, ↓reduceIte, Bool.false_eq_true] at h
          · cases hunf : (inner.hasBorrows && inner.canUnfoldShared) <;>
              simp only [hunf, Bool.false_eq_true, ↓reduceIte] at h
            · cases hbi : inner.hasBorrows <;>
                simp only [hbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                refine ⟨fun ρ' e hm => ?_, fun _ _ hm => (by cases hm)⟩
                dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
                subst hm; exact ⟨fun _ _ => rfl, trivial⟩
              · cases h
            · simp only [Option.map_eq_some_iff, Prod.exists] at h
              rcases h with ⟨A_in, P_in, st₂, hb, rfl, rfl, rfl⟩
              obtain ⟨hA, hP⟩ := initExternDagBuild?_tebProps inner { st with nextLoan := st.nextLoan + 1 } st' A_in P hb
              refine ⟨fun ρ' e hm => ?_, hP⟩
              dsimp only at hm; rcases List.mem_append.mp hm with hm1 | hm2
              · split at hm1 <;> simp only [List.mem_singleton, List.not_mem_nil] at hm1
                subst hm1; exact ⟨fun _ _ => rfl, trivial⟩
              · exact hA ρ' e hm2
          · cases hnbi : inner.hasBorrows <;>
              simp only [hnbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
              exact ⟨fun _ _ hm => (by cases hm), fun _ _ hm => (by cases hm)⟩
            · cases h
        | Mut =>
          dsimp only at h
          cases hne_b : (ρ == .erased) <;> simp only [hne_b, ↓reduceIte, Bool.false_eq_true] at h
          · cases hbi : inner.hasBorrows <;>
              simp only [hbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
              refine ⟨fun ρ' e hm => ?_, fun _ _ hm => (by cases hm)⟩
              dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
              subst hm; exact ⟨fun _ _ => (by simp [tebEntryHasTypedSym, tebValHasTypedSym]),
                (by simp [AbsProjEntry.val?, tebNoLoanShr])⟩
            · cases hcond : (inner.nestedMutShapeOk && !inner.containsRegion ρ && inner.dagNoSelfNestedMut && inner.noRefInRef) <;>
                simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
              · cases h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                refine ⟨fun ρ' e hm => ?_, fun ρ' e hm => ?_⟩
                · dsimp only at hm; rcases List.mem_append.mp hm with hm1 | hm2
                  · split at hm1 <;> simp only [List.mem_singleton, List.not_mem_nil] at hm1
                    subst hm1; exact ⟨fun _ _ => (by simp [tebEntryHasTypedSym, tebValHasTypedSym]),
                      (by simp [AbsProjEntry.val?, tebNoLoanShr])⟩
                  · split at hm2 <;> simp only [List.mem_singleton, List.not_mem_nil] at hm2
                    subst hm2; exact ⟨fun _ _ => rfl, trivial⟩
                · dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
                  subst hm; exact ⟨fun _ _ => rfl, trivial⟩
          · cases h
      | adt id rs ts cs trs =>
        dsimp only at h
        cases hc : ((SymTy.adt id rs ts cs trs).flatMut && (SymTy.adt id rs ts cs trs).noRefInRef) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨fun ρ' e hm => ?_, fun _ _ hm => (by cases hm)⟩
          dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
          subst hm; exact ⟨fun _ _ => rfl, trivial⟩
      | traitType tr aid =>
        dsimp only at h
        cases hc : ((SymTy.traitType tr aid).flatMut && (SymTy.traitType tr aid).noRefInRef) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨fun ρ' e hm => ?_, fun _ _ hm => (by cases hm)⟩
          dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
          subst hm; exact ⟨fun _ _ => rfl, trivial⟩
  termination_by sizeOf τ

  private theorem initExternDagListBuild?_tebProps (τs : List SymTy) (st st' : InitGenState)
      (A P : RegionVar → List AbsProjEntry) (h : initExternDagListBuild? τs st = some (A, P, st')) :
      (∀ ρ e, e ∈ A ρ → (∀ σ τ₀, tebEntryHasTypedSym σ τ₀ e = false) ∧
        (match e.val? with | some w => tebNoLoanShr w = true | none => True)) ∧
      (∀ ρ e, e ∈ P ρ → (∀ σ τ₀, tebEntryHasTypedSym σ τ₀ e = false) ∧
        (match e.val? with | some w => tebNoLoanShr w = true | none => True)) := by
    rw [initExternDagListBuild?.eq_def] at h
    cases τs with
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨fun _ _ hm => (by cases hm), fun _ _ hm => (by cases hm)⟩
    | cons t ts =>
      cases hb1 : initExternDagBuild? t st with
      | none => simp [hb1] at h
      | some res1 =>
        rcases res1 with ⟨Ah, Ph, st₁⟩; simp only [hb1] at h
        cases hb2 : initExternDagListBuild? ts st₁ with
        | none => simp [hb2] at h
        | some res2 =>
          rcases res2 with ⟨At, Pt, st₂⟩
          simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          obtain ⟨hAh, hPh⟩ := initExternDagBuild?_tebProps t st st₁ Ah Ph hb1
          obtain ⟨hAt, hPt⟩ := initExternDagListBuild?_tebProps ts st₁ st₂ At Pt hb2
          refine ⟨fun ρ e hm => ?_, fun ρ e hm => ?_⟩
          · rcases List.mem_append.mp hm with hm1 | hm2
            · exact hAh ρ e hm1
            · exact hAt ρ e hm2
          · rcases List.mem_append.mp hm with hm1 | hm2
            · exact hPh ρ e hm1
            · exact hPt ρ e hm2
  termination_by sizeOf τs
end

mutual
  private theorem projOutputDagBuild?_tebProps (τ : SymTy) (st st' : InitGenState)
      (v : SymVal) (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
      (h : projOutputDagBuild? τ st = some (v, A, P, S, st')) :
      st.nextLoan ≤ st'.nextLoan ∧
      (∀ ρ, P ρ = []) ∧
      tebNoLoanShr v = true ∧
      (∀ ℓ', v.containsLoan ℓ' = true → st.nextLoan ≤ ℓ' ∧ ℓ' < st'.nextLoan) ∧
      (∀ ℓ ∈ S.map Prod.fst, st.nextLoan ≤ ℓ ∧ ℓ < st'.nextLoan) ∧
      (∀ ρ e, e ∈ A ρ → ∀ ℓ', e.containsLoan ℓ' = true → st.nextLoan ≤ ℓ' ∧ ℓ' < st'.nextLoan) ∧
      (∀ ρ e, e ∈ A ρ →
        (∃ ℓ snap, e = .loanShr ℓ snap ∧ tebNoLoanShr snap = true ∧ ℓ ∉ S.map Prod.fst) ∨
        (∃ ℓ ty, e = .loanMut ℓ ty) ∨ (∃ σ ty r, e = .projLoans σ ty [r])) ∧
      (∀ ρ₁ ρ₂ e₁ e₂ ℓ snap₁ snap₂, e₁ ∈ A ρ₁ → e₂ ∈ A ρ₂ →
        e₁ = .loanShr ℓ snap₁ → e₂ = .loanShr ℓ snap₂ → snap₁ = snap₂) ∧
      (∀ ρ e, e ∈ A ρ → ∀ r ∈ (match e with | .loanShr _ _ => [ρ] | _ => []), r ∈ τ.allRegions ∧ r ≠ .erased) := by
    rw [projOutputDagBuild?.eq_def] at h
    cases hnb : τ.hasBorrows
    · simp only [hnb, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨Nat.le_refl _, fun _ => rfl, by simp [tebNoLoanShr], fun _ hc => (by simp [SymVal.containsLoan] at hc),
             fun _ hm => (by cases hm), fun _ _ hm => (by cases hm),
             fun _ _ hm => (by cases hm), fun _ _ _ _ _ _ _ hm => (by cases hm), fun _ _ hm => (by cases hm)⟩
    · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases τ with
      | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never => simp [SymTy.hasBorrows] at hnb
      | array _ _ | slice _ => simp at h
      | tuple elems =>
        simp only [Option.map_eq_some_iff, Prod.exists] at h
        rcases h with ⟨vs, A', P', S', st₁, hb, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hlm, hP, hv, hvl, hS, hAl, hA, huniq, hreg⟩ := projOutputDagListBuild?_tebProps elems st st' vs A P S hb
        refine ⟨hlm, hP, ?_, fun ℓ' hcl => ?_, hS, hAl, hA, huniq, fun ρ e hm r hr => ?_⟩
        · simp only [tebNoLoanShr, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]
          exact hv
        · simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hcl
          rcases hcl with ⟨f, hf, hfl⟩; exact hvl f hf ℓ' hfl
        · obtain ⟨⟨t, ht, hrt⟩, hr2⟩ := hreg ρ e hm r hr
          exact ⟨by simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]; exact ⟨t, ht, hrt⟩, hr2⟩
      | box inner =>
        simp only [Option.map_eq_some_iff, Prod.exists] at h
        rcases h with ⟨vi, A', P', S', st₁, hb, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hlm, hP, hv, hvl, hS, hAl, hA, huniq, hreg⟩ := projOutputDagBuild?_tebProps inner st st' vi A P S hb
        exact ⟨hlm, hP, by simpa [tebNoLoanShr] using hv, fun ℓ' hcl => hvl ℓ' (by simpa [SymVal.containsLoan] using hcl),
               hS, hAl, hA, huniq, fun ρ e hm r hr => by simpa [SymTy.allRegions] using hreg ρ e hm r hr⟩
      | pattern base pat =>
        obtain ⟨hlm, hP, hv, hvl, hS, hAl, hA, huniq, hreg⟩ := projOutputDagBuild?_tebProps base st st' v A P S h
        exact ⟨hlm, hP, hv, hvl, hS, hAl, hA, huniq, fun ρ e hm r hr => by simpa [SymTy.allRegions] using hreg ρ e hm r hr⟩
      | ref ρ inner kind =>
        cases kind with
        | Shared =>
          dsimp only at h
          cases her : (ρ == .erased) <;> simp only [her, ↓reduceIte, Bool.false_eq_true] at h
          · have hne : ρ ≠ .erased := fun he => by subst he; simp at her
            cases hunf : (inner.hasBorrows && inner.canUnfoldShared) <;>
              simp only [hunf, Bool.false_eq_true, ↓reduceIte] at h
            · cases hbi : inner.hasBorrows <;>
                simp only [hbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                refine ⟨Nat.le_succ _, fun _ => rfl, by simp [tebNoLoanShr],
                  fun ℓ' hcl => (by simp only [SymVal.containsLoan, beq_iff_eq] at hcl; subst hcl; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩),
                  fun _ hm => (by cases hm), fun ρ' e hm ℓ' hcl => ?_,
                  fun ρ' e hm => ?_, fun _ _ _ _ _ s₁ s₂ hm1 hm2 he1 he2 => ?_, fun ρ' e hm r hr => ?_⟩
                · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm
                  simp only [AbsProjEntry.containsLoan, SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl
                  subst hcl; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
                · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm
                  exact .inl ⟨st.nextLoan, _, rfl, (by simp [tebNoLoanShr]), by simp⟩
                · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm1
                  obtain ⟨_, rfl⟩ := teb_mem_if_eq hm2
                  rw [he1] at he2; injection he2
                · obtain ⟨hreq, rfl⟩ := teb_mem_if_eq hm
                  simp only [List.mem_singleton] at hr; subst hr
                  have hreq' : r = ρ := beq_iff_eq.mp hreq
                  rw [hreq']; exact ⟨by simp [SymTy.allRegions], fun hc => hne (hreq' ▸ hc)⟩
              · cases h
            · simp only [Option.map_eq_some_iff, Prod.exists] at h
              rcases h with ⟨vi, A_in, P_in, S_in, st₂, hb, rfl, rfl, rfl, rfl, rfl⟩
              obtain ⟨hlm, hP, hvi, hvl, hS, hAl, hA_in, huniq_in, hreg_in⟩ :=
                projOutputDagBuild?_tebProps inner { st with nextLoan := st.nextLoan + 1 } st' vi A_in P S hb
              have hlm' : st.nextLoan + 1 ≤ st'.nextLoan := hlm
              have hvl' : ∀ ℓ', vi.containsLoan ℓ' = true → st.nextLoan + 1 ≤ ℓ' ∧ ℓ' < st'.nextLoan := hvl
              have hS' : ∀ ℓ ∈ S.map Prod.fst, st.nextLoan + 1 ≤ ℓ ∧ ℓ < st'.nextLoan := hS
              have hAl' : ∀ ρ e, e ∈ A_in ρ → ∀ ℓ', e.containsLoan ℓ' = true → st.nextLoan + 1 ≤ ℓ' ∧ ℓ' < st'.nextLoan := hAl
              refine ⟨Nat.le_trans (Nat.le_succ _) hlm', hP, by simp [tebNoLoanShr],
                fun ℓ' hcl => (by simp only [SymVal.containsLoan, beq_iff_eq] at hcl; subst hcl
                                  exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlm'⟩),
                fun ℓ hm => (by have h := hS' ℓ hm; exact ⟨Nat.le_trans (Nat.le_succ _) h.1, h.2⟩), fun ρ' e hm ℓ' hcl => ?_,
                fun ρ' e hm => ?_, fun ρ₁ ρ₂ e₁ e₂ ℓ s₁ s₂ hm1 hm2 he1 he2 => ?_, fun ρ' e hm r hr => ?_⟩
              · rcases List.mem_append.mp hm with hm1 | hm2
                · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm1
                  simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcl
                  rcases hcl with rfl | hcl'
                  · exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hlm'⟩
                  · have h := hvl' ℓ' hcl'; exact ⟨Nat.le_trans (Nat.le_succ _) h.1, h.2⟩
                · have h := hAl' ρ' e hm2 ℓ' hcl; exact ⟨Nat.le_trans (Nat.le_succ _) h.1, h.2⟩
              · rcases List.mem_append.mp hm with hm1 | hm2
                · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm1
                  exact .inl ⟨st.nextLoan, vi, rfl, hvi, fun hmS =>
                    Nat.lt_irrefl st.nextLoan (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hS' _ hmS).1)⟩
                · exact hA_in ρ' e hm2
              · rcases List.mem_append.mp hm1 with h1a | h1b <;> rcases List.mem_append.mp hm2 with h2a | h2b
                · obtain ⟨_, rfl⟩ := teb_mem_if_eq h1a
                  obtain ⟨_, rfl⟩ := teb_mem_if_eq h2a
                  rw [he1] at he2; injection he2
                · obtain ⟨_, rfl⟩ := teb_mem_if_eq h1a
                  cases he1; exfalso
                  have h := (hAl' ρ₂ e₂ h2b st.nextLoan (by subst he2; simp [AbsProjEntry.containsLoan])).1
                  exact Nat.lt_irrefl st.nextLoan (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h)
                · obtain ⟨_, rfl⟩ := teb_mem_if_eq h2a
                  cases he2; exfalso
                  have h := (hAl' ρ₁ e₁ h1b st.nextLoan (by subst he1; simp [AbsProjEntry.containsLoan])).1
                  exact Nat.lt_irrefl st.nextLoan (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h)
                · exact huniq_in ρ₁ ρ₂ e₁ e₂ ℓ s₁ s₂ h1b h2b he1 he2
              · rcases List.mem_append.mp hm with hm1 | hm2
                · obtain ⟨hreq, rfl⟩ := teb_mem_if_eq hm1
                  simp only [List.mem_singleton] at hr; subst hr
                  have hreq' : r = ρ := beq_iff_eq.mp hreq
                  rw [hreq']; exact ⟨by simp [SymTy.allRegions], fun hc => hne (hreq' ▸ hc)⟩
                · obtain ⟨hr1, hr2⟩ := hreg_in ρ' e hm2 r hr
                  exact ⟨by simp [SymTy.allRegions, hr1], hr2⟩
          · cases hnbi : inner.hasBorrows <;>
              simp only [hnbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              exact ⟨Nat.le_succ _, fun _ => rfl, by simp [tebNoLoanShr],
                fun ℓ' hcl => (by simp only [SymVal.containsLoan, beq_iff_eq] at hcl; subst hcl; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩),
                fun ℓ hm => (by simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm; subst hm; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩),
                fun _ _ hm => (by cases hm), fun _ _ hm => (by cases hm),
                fun _ _ _ _ _ _ _ hm => (by cases hm), fun _ _ hm => (by cases hm)⟩
            · cases h
        | Mut =>
          dsimp only at h
          cases hne_b : (ρ == .erased) <;> simp only [hne_b, ↓reduceIte, Bool.false_eq_true] at h
          · cases hbi : inner.hasBorrows <;>
              simp only [hbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              refine ⟨Nat.le_succ _, fun _ => rfl, by simp [tebNoLoanShr],
                fun ℓ' hcl => (by simp only [SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; subst hcl; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩),
                fun _ hm => (by cases hm), fun ρ' e hm ℓ' hcl => ?_,
                fun ρ' e hm => ?_, fun _ _ e₁ _ _ _ _ hm1 _ he1 _ => ?_, fun ρ' e hm _ hr => ?_⟩
              · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm
                simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; subst hcl; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
              · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm
                exact .inr (.inl ⟨_, _, rfl⟩)
              · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm1; cases he1
              · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm; cases hr
            · cases hcond : (inner.nestedMutShapeOk && !inner.containsRegion ρ && inner.dagNoSelfNestedMut && inner.noRefInRef) <;>
                simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
              · cases h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                refine ⟨Nat.le_succ _, fun _ => rfl, by simp [tebNoLoanShr],
                  fun ℓ' hcl => (by simp only [SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; subst hcl; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩),
                  fun _ hm => (by cases hm), fun ρ' e hm ℓ' hcl => ?_,
                  fun ρ' e hm => ?_, fun _ _ e₁ _ _ _ _ hm1 _ he1 _ => ?_, fun ρ' e hm _ hr => ?_⟩
                · rcases List.mem_append.mp hm with hm1 | hm2
                  · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm1
                    simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; subst hcl; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
                  · obtain ⟨_, rfl⟩ := teb_mem_if_cond_eq hm2
                    simp [AbsProjEntry.containsLoan] at hcl
                · rcases List.mem_append.mp hm with hm1 | hm2
                  · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm1; exact .inr (.inl ⟨_, _, rfl⟩)
                  · obtain ⟨_, rfl⟩ := teb_mem_if_cond_eq hm2; exact .inr (.inr ⟨_, _, _, rfl⟩)
                · rcases List.mem_append.mp hm1 with h1 | h1
                  · obtain ⟨_, rfl⟩ := teb_mem_if_eq h1; cases he1
                  · obtain ⟨_, rfl⟩ := teb_mem_if_cond_eq h1; cases he1
                · rcases List.mem_append.mp hm with h1 | h1
                  · obtain ⟨_, rfl⟩ := teb_mem_if_eq h1; cases hr
                  · obtain ⟨_, rfl⟩ := teb_mem_if_cond_eq h1; cases hr
          · cases h
      | adt id rs ts cs trs =>
        dsimp only at h
        cases hc : ((SymTy.adt id rs ts cs trs).flatMut && (SymTy.adt id rs ts cs trs).noRefInRef) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨Nat.le_refl _, fun _ => rfl, by simp [tebNoLoanShr],
            fun _ hc => (by simp [SymVal.containsLoan] at hc),
            fun _ hm => (by cases hm), fun ρ' e hm ℓ' hcl => ?_,
            fun ρ' e hm => ?_, fun _ _ e₁ _ _ _ _ hm1 _ he1 _ => ?_, fun ρ' e hm _ hr => ?_⟩
          · dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
            subst hm; simp [AbsProjEntry.containsLoan] at hcl
          · dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
            subst hm; exact .inr (.inr ⟨_, _, _, rfl⟩)
          · dsimp only at hm1; split at hm1 <;> simp only [List.mem_singleton, List.not_mem_nil] at hm1; subst hm1; cases he1
          · dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm; subst hm; cases hr
      | traitType tr aid =>
        dsimp only at h
        cases hc : ((SymTy.traitType tr aid).flatMut && (SymTy.traitType tr aid).noRefInRef) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨Nat.le_refl _, fun _ => rfl, by simp [tebNoLoanShr],
            fun _ hc => (by simp [SymVal.containsLoan] at hc),
            fun _ hm => (by cases hm), fun ρ' e hm ℓ' hcl => ?_,
            fun ρ' e hm => ?_, fun _ _ e₁ _ _ _ _ hm1 _ he1 _ => ?_, fun ρ' e hm _ hr => ?_⟩
          · dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
            subst hm; simp [AbsProjEntry.containsLoan] at hcl
          · dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm
            subst hm; exact .inr (.inr ⟨_, _, _, rfl⟩)
          · dsimp only at hm1; split at hm1 <;> simp only [List.mem_singleton, List.not_mem_nil] at hm1; subst hm1; cases he1
          · dsimp only at hm; split at hm <;> simp only [List.mem_singleton, List.not_mem_nil] at hm; subst hm; cases hr
  termination_by sizeOf τ

  private theorem projOutputDagListBuild?_tebProps (τs : List SymTy) (st st' : InitGenState)
      (vs : List SymVal) (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
      (h : projOutputDagListBuild? τs st = some (vs, A, P, S, st')) :
      st.nextLoan ≤ st'.nextLoan ∧
      (∀ ρ, P ρ = []) ∧
      (∀ v ∈ vs, tebNoLoanShr v = true) ∧
      (∀ v ∈ vs, ∀ ℓ', v.containsLoan ℓ' = true → st.nextLoan ≤ ℓ' ∧ ℓ' < st'.nextLoan) ∧
      (∀ ℓ ∈ S.map Prod.fst, st.nextLoan ≤ ℓ ∧ ℓ < st'.nextLoan) ∧
      (∀ ρ e, e ∈ A ρ → ∀ ℓ', e.containsLoan ℓ' = true → st.nextLoan ≤ ℓ' ∧ ℓ' < st'.nextLoan) ∧
      (∀ ρ e, e ∈ A ρ →
        (∃ ℓ snap, e = .loanShr ℓ snap ∧ tebNoLoanShr snap = true ∧ ℓ ∉ S.map Prod.fst) ∨
        (∃ ℓ ty, e = .loanMut ℓ ty) ∨ (∃ σ ty r, e = .projLoans σ ty [r])) ∧
      (∀ ρ₁ ρ₂ e₁ e₂ ℓ snap₁ snap₂, e₁ ∈ A ρ₁ → e₂ ∈ A ρ₂ →
        e₁ = .loanShr ℓ snap₁ → e₂ = .loanShr ℓ snap₂ → snap₁ = snap₂) ∧
      (∀ ρ e, e ∈ A ρ → ∀ r ∈ (match e with | .loanShr _ _ => [ρ] | _ => []),
        (∃ τ ∈ τs, r ∈ τ.allRegions) ∧ r ≠ .erased) := by
    rw [projOutputDagListBuild?.eq_def] at h
    cases τs with
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨Nat.le_refl _, fun _ => rfl, fun _ hm => (by cases hm), fun _ hm => (by cases hm),
             fun _ hm => (by cases hm), fun _ _ hm => (by cases hm), fun _ _ hm => (by cases hm),
             fun _ _ _ _ _ _ _ hm => (by cases hm), fun _ _ hm => (by cases hm)⟩
    | cons t ts =>
      cases hb1 : projOutputDagBuild? t st with
      | none => simp [hb1] at h
      | some res1 =>
        rcases res1 with ⟨vh, Ah, Ph, Sh, st₁⟩; simp only [hb1] at h
        cases hb2 : projOutputDagListBuild? ts st₁ with
        | none => simp [hb2] at h
        | some res2 =>
          rcases res2 with ⟨vt, At, Pt, St, st₂⟩
          simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨hlm1, hPh, hvh, hvhL, hSh, hAl1, hAh, huniq_h, hreg_h⟩ :=
            projOutputDagBuild?_tebProps t st st₁ vh Ah Ph Sh hb1
          obtain ⟨hlm2, hPt, hvt, hvtL, hSt, hAl2, hAt, huniq_t, hreg_t⟩ :=
            projOutputDagListBuild?_tebProps ts st₁ st₂ vt At Pt St hb2
          dsimp only
          refine ⟨Nat.le_trans hlm1 hlm2, fun ρ => by simp [hPh ρ, hPt ρ], fun v hv => ?_,
            fun v hv ℓ' hcl => ?_, fun ℓ hm => ?_, fun ρ e hm ℓ' hcl => ?_, fun ρ e hm => ?_,
            fun ρ₁ ρ₂ e₁ e₂ ℓ s₁ s₂ hm1 hm2 he1 he2 => ?_, fun ρ e hm r hr => ?_⟩
          · rcases List.mem_cons.mp hv with rfl | htl; exact hvh; exact hvt v htl
          · rcases List.mem_cons.mp hv with rfl | htl
            · have h := hvhL ℓ' hcl; exact ⟨h.1, Nat.lt_of_lt_of_le h.2 hlm2⟩
            · have h := hvtL v htl ℓ' hcl; exact ⟨Nat.le_trans hlm1 h.1, h.2⟩
          · simp only [List.map_append, List.mem_append] at hm
            rcases hm with hm1 | hm2
            · have h := hSh ℓ hm1; exact ⟨h.1, Nat.lt_of_lt_of_le h.2 hlm2⟩
            · have h := hSt ℓ hm2; exact ⟨Nat.le_trans hlm1 h.1, h.2⟩
          · rcases List.mem_append.mp hm with hm1 | hm2
            · have h := hAl1 ρ e hm1 ℓ' hcl; exact ⟨h.1, Nat.lt_of_lt_of_le h.2 hlm2⟩
            · have h := hAl2 ρ e hm2 ℓ' hcl; exact ⟨Nat.le_trans hlm1 h.1, h.2⟩
          · rcases List.mem_append.mp hm with hm1 | hm2
            · rcases hAh ρ e hm1 with ⟨ℓ, snap, rfl, hns, hnotS⟩ | hm | hm
              · refine .inl ⟨ℓ, snap, rfl, hns, fun hmAll => ?_⟩
                simp only [List.map_append, List.mem_append] at hmAll
                rcases hmAll with hS1 | hS2
                · exact hnotS hS1
                · have h1 := (hAl1 ρ (.loanShr ℓ snap) hm1 ℓ (by simp [AbsProjEntry.containsLoan])).2
                  have h2 := (hSt ℓ hS2).1
                  exact Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le h1 h2)
              · exact .inr (.inl hm)
              · exact .inr (.inr hm)
            · rcases hAt ρ e hm2 with ⟨ℓ, snap, rfl, hns, hnotS⟩ | hm | hm
              · refine .inl ⟨ℓ, snap, rfl, hns, fun hmAll => ?_⟩
                simp only [List.map_append, List.mem_append] at hmAll
                rcases hmAll with hS1 | hS2
                · have h1 := (hSh ℓ hS1).2
                  have h2 := (hAl2 ρ (.loanShr ℓ snap) hm2 ℓ (by simp [AbsProjEntry.containsLoan])).1
                  exact Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le h1 h2)
                · exact hnotS hS2
              · exact .inr (.inl hm)
              · exact .inr (.inr hm)
          · rcases List.mem_append.mp hm1 with h1a | h1b <;> rcases List.mem_append.mp hm2 with h2a | h2b
            · exact huniq_h ρ₁ ρ₂ e₁ e₂ ℓ s₁ s₂ h1a h2a he1 he2
            · exfalso; subst he1 he2
              have h1 := (hAl1 ρ₁ (.loanShr ℓ s₁) h1a ℓ (by simp [AbsProjEntry.containsLoan])).2
              have h2 := (hAl2 ρ₂ (.loanShr ℓ s₂) h2b ℓ (by simp [AbsProjEntry.containsLoan])).1
              exact Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le h1 h2)
            · exfalso; subst he1 he2
              have h1 := (hAl2 ρ₁ (.loanShr ℓ s₁) h1b ℓ (by simp [AbsProjEntry.containsLoan])).1
              have h2 := (hAl1 ρ₂ (.loanShr ℓ s₂) h2a ℓ (by simp [AbsProjEntry.containsLoan])).2
              exact Nat.lt_irrefl ℓ (Nat.lt_of_lt_of_le h2 h1)
            · exact huniq_t ρ₁ ρ₂ e₁ e₂ ℓ s₁ s₂ h1b h2b he1 he2
          · rcases List.mem_append.mp hm with hm1 | hm2
            · obtain ⟨hr1', hr2'⟩ := hreg_h ρ e hm1 r hr; exact ⟨⟨t, .head _, hr1'⟩, hr2'⟩
            · obtain ⟨⟨t', ht', hrt'⟩, hr2'⟩ := hreg_t ρ e hm2 r hr; exact ⟨⟨t', .tail _ ht', hrt'⟩, hr2'⟩
  termination_by sizeOf τs
end

private def tebCountLoanShr : AbsProjEntry → Nat
  | .loanShr _ _ => 1
  | _ => 0

private def tebMapLoanShrCount (regs : List RegionVar) (A : RegionVar → List AbsProjEntry) : Nat :=
  (regs.map fun ρ => ((A ρ).map tebCountLoanShr).sum).sum

private theorem tebMapLoanShrCount_nil (rs : List RegionVar) :
    tebMapLoanShrCount rs (fun _ => []) = 0 := by
  induction rs with
  | nil => rfl
  | cons _ _ ih =>
    simp only [tebMapLoanShrCount, List.map_cons, List.map_nil, List.sum_nil, List.sum_cons, Nat.zero_add] at ih ⊢
    exact ih

private theorem teb_projOutputDagBuild?_sym_inv (τ : SymTy) (st st' : InitGenState)
    (σ' : SymId) (t' : SymTy) (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
    (h : projOutputDagBuild? τ st = some (.sym σ' t', A, P, S, st')) :
    ∀ ρ, A ρ = [] := by
  rw [projOutputDagBuild?.eq_def] at h
  cases hnb : τ.hasBorrows
  · simp only [hnb, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, _⟩; exact fun _ => rfl
  · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases τ with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never => simp [SymTy.hasBorrows] at hnb
    | array _ _ | slice _ => simp at h
    | tuple _ | box _ => simp [Option.map_eq_some_iff] at h
    | pattern base _ => exact teb_projOutputDagBuild?_sym_inv base st st' σ' t' A P S h
    | ref _ _ kind =>
      cases kind <;> dsimp only at h <;> repeat (split at h <;> simp [Option.map_eq_some_iff] at h)
    | adt _ _ _ _ _ | traitType _ _ =>
      dsimp only at h; split at h <;> simp at h
termination_by sizeOf τ

private theorem teb_projOutputDagBuild?_symB_inv (τ : SymTy) (st st' : InitGenState)
    (σ' : SymId) (t' : SymTy) (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
    (h : projOutputDagBuild? τ st = some (.symB σ' t', A, P, S, st')) :
    ∀ ρ e, e ∈ A ρ → ∃ r, e = .projLoans σ' t' [r] := by
  rw [projOutputDagBuild?.eq_def] at h
  cases hnb : τ.hasBorrows
  · simp only [hnb, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨h1, _⟩; cases h1
  · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases τ with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never => simp [SymTy.hasBorrows] at hnb
    | array _ _ | slice _ => simp at h
    | tuple _ | box _ => simp [Option.map_eq_some_iff] at h
    | pattern base _ => exact teb_projOutputDagBuild?_symB_inv base st st' σ' t' A P S h
    | ref _ _ kind =>
      cases kind <;> dsimp only at h <;> repeat (split at h <;> simp [Option.map_eq_some_iff] at h)
    | adt _ _ _ _ _ | traitType _ _ =>
      dsimp only at h; split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨h1, rfl, _⟩; cases h1
        intro ρ e hm; obtain ⟨_, rfl⟩ := teb_mem_if_cond_eq hm; exact ⟨ρ, rfl⟩
      · cases h
termination_by sizeOf τ

private theorem tebMapLoanShrCount_append (regs : List RegionVar)
    (A₁ A₂ : RegionVar → List AbsProjEntry) :
    tebMapLoanShrCount regs (fun r => A₁ r ++ A₂ r) =
      tebMapLoanShrCount regs A₁ + tebMapLoanShrCount regs A₂ := by
  induction regs with
  | nil => rfl
  | cons r rs ih =>
    simp only [tebMapLoanShrCount, List.map_cons, List.map_append, List.sum_append, List.sum_cons] at ih ⊢
    omega

private theorem tebMapLoanShrCount_singleton_cons {regs : List RegionVar} (hnd : regs.Nodup)
    {ρ : RegionVar} (hρ : ρ ∈ regs) (e₀ : AbsProjEntry) (A_in : RegionVar → List AbsProjEntry) :
    tebMapLoanShrCount regs (fun ρ' => (if ρ' == ρ then [e₀] else []) ++ A_in ρ') =
      tebCountLoanShr e₀ + tebMapLoanShrCount regs A_in := by
  induction regs with
  | nil => cases hρ
  | cons r rs ih =>
    simp only [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hρ with rfl | htl
    · have hnotin : ∀ ρ' ∈ rs, (ρ' == ρ) = false := fun ρ' hmem => beq_false_of_ne (fun h => hnd.1 (h ▸ hmem))
      have hrest : (rs.map fun ρ_1 => (List.map tebCountLoanShr (if (ρ_1 == ρ) = true then [e₀] else [])).sum +
            (List.map tebCountLoanShr (A_in ρ_1)).sum).sum =
          (rs.map fun ρ' => (List.map tebCountLoanShr (A_in ρ')).sum).sum := by
        congr 1; exact List.map_congr_left fun ρ' hmem => by simp [hnotin ρ' hmem]
      simp only [tebMapLoanShrCount, List.map_cons, List.sum_cons, beq_self_eq_true, ↓reduceIte,
        List.map_append, List.sum_append]
      rw [hrest]; simp; omega
    · have hne : (r == ρ) = false := beq_false_of_ne (fun h => hnd.1 (h ▸ htl))
      have ih' := ih hnd.2 htl
      simp only [tebMapLoanShrCount, List.map_cons, List.sum_cons, hne, Bool.false_eq_true, ↓reduceIte,
        List.nil_append] at ih' ⊢
      omega

private theorem tebReachableTypedSym_mono {Ω : SymState} {σ : SymId} {τ : SymTy} :
    ∀ {f₁ f₂ : Nat} {v : SymVal},
      f₁ ≤ f₂ → ReachableTypedSym Ω σ τ f₁ v = true → ReachableTypedSym Ω σ τ f₂ v = true := by
  intro f₁ f₂ v hle h
  induction f₁ generalizing f₂ v with
  | zero => rw [ReachableTypedSym.eq_def] at h; cases h
  | succ f₁' ihf =>
    have hf₂ : ∃ f₂', f₂ = f₂' + 1 ∧ f₁' ≤ f₂' := ⟨f₂ - 1, by omega, by omega⟩
    rcases hf₂ with ⟨f₂', rfl, hle'⟩
    have aux : ∀ (sz : Nat) (v : SymVal), sizeOf v = sz →
        ReachableTypedSym Ω σ τ (f₁' + 1) v = true →
        ReachableTypedSym Ω σ τ (f₂' + 1) v = true := by
      intro sz
      induction sz using WellFounded.induction Nat.lt_wfRel.wf with
      | h sz ihv =>
        intro v hsz hv
        subst hsz
        rw [ReachableTypedSym.eq_def] at hv ⊢
        cases v with
        | sym _ _ | symB _ _ => exact hv
        | box inner | borrowMut _ inner | loanShr _ inner =>
          exact ihv (sizeOf inner) (by dsimp [WellFoundedRelation.rel]; simp +arith) inner rfl hv
        | borrowShr ℓ _ =>
          dsimp only at hv ⊢
          cases hf : findLoanShr? Ω ℓ with
          | none => simp [hf] at hv
          | some t_loan =>
            simp only [hf] at hv ⊢
            cases ht : t_loan.isHoleTarget with
            | false => simp [ht] at hv
            | true =>
              simp only [ht, ↓reduceIte] at hv ⊢
              cases hr : t_loan.read? Ω with
              | none => simp [hr] at hv
              | some vr =>
                simp only [hr] at hv ⊢
                cases vr with
                | loanShr ℓ' snap =>
                  simp only [Bool.and_eq_true] at hv ⊢
                  exact ⟨hv.1, ihf hle' hv.2⟩
                | _ => simp at hv
        | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
          simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv ⊢
          rcases hv with ⟨f, hf, hft⟩
          exact ⟨f, hf, ihv (sizeOf f) (by
            dsimp [WellFoundedRelation.rel]
            have h1 := list_mem_sizeOf_lt hf
            simp +arith; omega) f rfl hft⟩
        | _ => cases hv
    exact aux (sizeOf v) v rfl h

private theorem projOutputDagBuild?_eval_reachable {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Γ₀ : SymValEnv ctx}
    (Ω : SymState) (hsglob : StaticGlobalSigValid Ω sglob)
    (regs : List RegionVar) (hnd : regs.Nodup) (σ : SymId) (τ₀ : SymTy) :
    ∀ (sz : Nat) (τ : SymTy) (st st' : InitGenState) (v : SymVal)
      (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy)),
      sizeOf τ ≤ sz →
      projOutputDagBuild? τ st = some (v, A, P, S, st') →
      (∀ r ∈ τ.allRegions, r ≠ .erased → r ∈ regs) →
      (∀ ρ ∈ regs, ∀ ℓ snap snap', .loanShr ℓ snap ∈ A ρ →
        ∀ t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
          t_loan.read? Ω = some (.loanShr ℓ snap') → snap' = snap) →
      (∀ ρ ∈ regs, ∀ ℓ snap, .loanShr ℓ snap ∈ A ρ → Ω.getStaticLoan? ℓ = none) →
      ∀ {a : ctx.carrier τ}, EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ v τ a →
      ∀ {fuel : Nat}, tebMapLoanShrCount regs A + 1 ≤ fuel →
      (tebValHasTypedSym σ τ₀ v = true ∨ ∃ ρ ∈ regs, ∃ e ∈ A ρ, tebEntryHasTypedSym σ τ₀ e = true) →
      ReachableTypedSym Ω σ τ₀ fuel v = true := by
  intro sz
  induction sz using WellFounded.induction Nat.lt_wfRel.wf with
  | h sz ih =>
    have ihList : ∀ (τs : List SymTy) (st st' : InitGenState) (vs : List SymVal)
        (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy)),
        (∀ t ∈ τs, sizeOf t < sz) →
        projOutputDagListBuild? τs st = some (vs, A, P, S, st') →
        (∀ τ ∈ τs, ∀ r ∈ τ.allRegions, r ≠ .erased → r ∈ regs) →
        (∀ ρ ∈ regs, ∀ ℓ snap snap', .loanShr ℓ snap ∈ A ρ →
          ∀ t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
            t_loan.read? Ω = some (.loanShr ℓ snap') → snap' = snap) →
        (∀ ρ ∈ regs, ∀ ℓ snap, .loanShr ℓ snap ∈ A ρ → Ω.getStaticLoan? ℓ = none) →
        ∀ {tup : rightProdType (τs.map ctx.carrier)},
          EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ₀ vs τs tup →
        ∀ {fuel : Nat}, tebMapLoanShrCount regs A + 1 ≤ fuel →
        ((∃ v ∈ vs, tebValHasTypedSym σ τ₀ v = true) ∨
          ∃ ρ ∈ regs, ∃ e ∈ A ρ, tebEntryHasTypedSym σ τ₀ e = true) →
        ∃ (i : Nat) (v : SymVal), vs[i]? = some v ∧ ReachableTypedSym Ω σ τ₀ fuel v = true := by
      intro τs
      induction τs with
      | nil =>
        intro st st' vs A P S _ h _ _ _ _ _ _ _ ht
        rw [projOutputDagListBuild?.eq_def] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        rcases ht with ⟨_, hm, _⟩ | ⟨_, _, _, hm, _⟩ <;> cases hm
      | cons t ts ih_ts =>
        intro st st' vs A P S hlt h hregs hΩ_snap hΩ_stat tup heval fuel hfuel ht
        rw [projOutputDagListBuild?.eq_def] at h
        cases hb1 : projOutputDagBuild? t st with
        | none => simp [hb1] at h
        | some res1 =>
          rcases res1 with ⟨vh, Ah, Ph, Sh, st₁⟩; simp only [hb1] at h
          cases hb2 : projOutputDagListBuild? ts st₁ with
          | none => simp [hb2] at h
          | some res2 =>
            rcases res2 with ⟨vt, At, Pt, St, st₂⟩
            simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            have hcnt := tebMapLoanShrCount_append regs Ah At
            have hΩ_snap_h : ∀ ρ ∈ regs, ∀ ℓ snap snap', .loanShr ℓ snap ∈ Ah ρ →
                ∀ t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
                  t_loan.read? Ω = some (.loanShr ℓ snap') → snap' = snap :=
              fun ρ hr ℓ s s' hm => hΩ_snap ρ hr ℓ s s' (List.mem_append_left _ hm)
            have hΩ_snap_t : ∀ ρ ∈ regs, ∀ ℓ snap snap', .loanShr ℓ snap ∈ At ρ →
                ∀ t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
                  t_loan.read? Ω = some (.loanShr ℓ snap') → snap' = snap :=
              fun ρ hr ℓ s s' hm => hΩ_snap ρ hr ℓ s s' (List.mem_append_right _ hm)
            have hΩ_stat_h : ∀ ρ ∈ regs, ∀ ℓ snap, .loanShr ℓ snap ∈ Ah ρ → Ω.getStaticLoan? ℓ = none :=
              fun ρ hr ℓ s hm => hΩ_stat ρ hr ℓ s (List.mem_append_left _ hm)
            have hΩ_stat_t : ∀ ρ ∈ regs, ∀ ℓ snap, .loanShr ℓ snap ∈ At ρ → Ω.getStaticLoan? ℓ = none :=
              fun ρ hr ℓ s hm => hΩ_stat ρ hr ℓ s (List.mem_append_right _ hm)
            have hin_h : (tebValHasTypedSym σ τ₀ vh = true ∨ ∃ ρ ∈ regs, ∃ e ∈ Ah ρ, tebEntryHasTypedSym σ τ₀ e = true) ∨
                ((∃ v ∈ vt, tebValHasTypedSym σ τ₀ v = true) ∨ ∃ ρ ∈ regs, ∃ e ∈ At ρ, tebEntryHasTypedSym σ τ₀ e = true) := by
              rcases ht with ⟨v, hv, hvt⟩ | ⟨ρ, hρ, e, hm, he⟩
              · rcases List.mem_cons.mp hv with rfl | htl
                · exact .inl (.inl hvt)
                · exact .inr (.inl ⟨v, htl, hvt⟩)
              · rcases List.mem_append.mp hm with h1 | h2
                · exact .inl (.inr ⟨ρ, hρ, e, h1, he⟩)
                · exact .inr (.inr ⟨ρ, hρ, e, h2, he⟩)
            have hsplit : ∃ (ah : ctx.carrier t) (eh : EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ vh t ah)
                (tup_t : rightProdType (ts.map ctx.carrier)) (et : EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ₀ vt ts tup_t),
                True := by
              cases ts with
              | nil =>
                cases heval with
                | single ha => exact ⟨tup, ha, (), .nil, trivial⟩
              | cons t₂ ts' =>
                cases heval with
                | cons hhd htl => exact ⟨_, hhd, _, htl, trivial⟩
            obtain ⟨ah, heh, tup_t, het, _⟩ := hsplit
            rcases hin_h with hh | htl
            · exact ⟨0, vh, rfl, ih (sizeOf t) (hlt t (.head _)) t st st₁ vh Ah Ph Sh (Nat.le_refl _) hb1
                (hregs t (.head _)) hΩ_snap_h hΩ_stat_h heh (fuel := fuel) (by rw [hcnt] at hfuel; omega) hh⟩
            · obtain ⟨i, w, hwi, hreach⟩ := ih_ts st₁ st₂ vt At Pt St
                (fun t' ht' => hlt t' (.tail _ ht')) hb2
                (fun t' ht' => hregs t' (.tail _ ht')) hΩ_snap_t hΩ_stat_t het
                (fuel := fuel) (by rw [hcnt] at hfuel; omega) htl
              exact ⟨i + 1, w, by simpa using hwi, hreach⟩
    intro τ st st' v A P S hsz h hregs hΩ_snap hΩ_stat a heval fuel hfuel ht
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    rw [projOutputDagBuild?.eq_def] at h
    cases hnb : τ.hasBorrows
    · simp only [hnb, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      rcases ht with hv | ⟨_, _, _, hm, _⟩
      · rw [ReachableTypedSym.eq_def]; simpa [tebValHasTypedSym] using hv
      · cases hm
    · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases τ with
      | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never => simp [SymTy.hasBorrows] at hnb
      | array _ _ | slice _ => simp at h
      | tuple elems =>
        simp only [Option.map_eq_some_iff, Prod.exists] at h
        rcases h with ⟨vs, A', P', S', st₁, hb, rfl, rfl, rfl, rfl, rfl⟩
        have hregs' : ∀ t ∈ elems, ∀ r ∈ t.allRegions, r ≠ .erased → r ∈ regs := fun t ht' r hr hne =>
          hregs r (by simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]; exact ⟨t, ht', hr⟩) hne
        have hlt_elems : ∀ t ∈ elems, sizeOf t < sz := fun t ht' =>
          Nat.lt_of_lt_of_le (SymTy.mem_tuple_sizeOf_lt ht') hsz
        cases heval with
        | tuple htup _ _ =>
          have ht' : (∃ v ∈ vs, tebValHasTypedSym σ τ₀ v = true) ∨ ∃ ρ ∈ regs, ∃ e ∈ A ρ, tebEntryHasTypedSym σ τ₀ e = true := by
            rcases ht with hv | ha
            · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
              rcases hv with ⟨w, hw, hwt⟩
              exact .inl ⟨w, hw, hwt⟩
            · exact .inr ha
          obtain ⟨i, w, hwi, hreach⟩ := ihList elems st st' vs A P S hlt_elems hb hregs' hΩ_snap hΩ_stat htup hfuel ht'
          rw [ReachableTypedSym.eq_def]; dsimp only
          simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
          exact ⟨w, List.mem_of_getElem? hwi, hreach⟩
      | box inner =>
        simp only [Option.map_eq_some_iff, Prod.exists] at h
        rcases h with ⟨vi, A', P', S', st₁, hb, rfl, rfl, rfl, rfl, rfl⟩
        have hregs' : ∀ r ∈ inner.allRegions, r ≠ .erased → r ∈ regs := fun r hr => hregs r (by simpa [SymTy.allRegions] using hr)
        have hlt_in : sizeOf inner < sz := by simp +arith at hsz; omega
        cases heval with
        | box hinner =>
          rw [ReachableTypedSym.eq_def]; dsimp only
          have ht' : tebValHasTypedSym σ τ₀ vi = true ∨ ∃ ρ ∈ regs, ∃ e ∈ A ρ, tebEntryHasTypedSym σ τ₀ e = true := by
            rcases ht with hv | ha
            · exact .inl (by simpa [tebValHasTypedSym] using hv)
            · exact .inr ha
          exact ih (sizeOf inner) hlt_in inner st st' vi A P S (Nat.le_refl _) hb hregs' hΩ_snap hΩ_stat hinner hfuel ht'
      | pattern base pat =>
        have hregs' : ∀ r ∈ base.allRegions, r ≠ .erased → r ∈ regs := fun r hr => hregs r (by simpa [SymTy.allRegions] using hr)
        have hlt_b : sizeOf base < sz := by simp +arith at hsz; omega
        have aux : ∀ (v' : SymVal) (t' : SymTy) (a' : ctx.carrier t'),
            t' = .pattern base pat →
            projOutputDagBuild? base st = some (v', A, P, S, st') →
            EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ v' t' a' →
            (tebValHasTypedSym σ τ₀ v' = true ∨ ∃ ρ ∈ regs, ∃ e ∈ A ρ, tebEntryHasTypedSym σ τ₀ e = true) →
            ReachableTypedSym Ω σ τ₀ (f' + 1) v' = true := by
          intro v' t' a' ht' hb hev ht_in
          subst ht'
          cases hev with
          | pattern hbase _ =>
            exact ih (sizeOf base) hlt_b base st st' v' A P S (Nat.le_refl _) hb hregs'
              hΩ_snap hΩ_stat hbase hfuel ht_in
          | sym _ hc _ =>
            rcases ht_in with hv | ⟨ρ', _, e, hm, _⟩
            · rw [ReachableTypedSym.eq_def]; simpa [tebValHasTypedSym] using hv
            · exfalso; rw [teb_projOutputDagBuild?_sym_inv base st st' _ _ A P S hb ρ'] at hm; cases hm
          | symB _ hc _ =>
            rcases ht_in with hv | ⟨ρ', _, e, hm, he⟩
            · rw [ReachableTypedSym.eq_def]; simpa [tebValHasTypedSym] using hv
            · obtain ⟨r, rfl⟩ := teb_projOutputDagBuild?_symB_inv base st st' _ _ A P S hb ρ' e hm
              rw [ReachableTypedSym.eq_def]; simp only [tebEntryHasTypedSym] at he; exact he
          | loanShr _ =>
            exfalso
            obtain ⟨_, _, hv_no, _⟩ := projOutputDagBuild?_tebProps base st st' _ A P S hb
            simp [tebNoLoanShr] at hv_no
        exact aux v (.pattern base pat) a rfl h heval ht
      | ref ρ inner kind =>
        cases kind with
        | Shared =>
          dsimp only at h
          cases her : (ρ == .erased) <;> simp only [her, ↓reduceIte, Bool.false_eq_true] at h
          · have hne : ρ ≠ .erased := fun he => by subst he; simp at her
            have hρ : ρ ∈ regs := hregs ρ (by simp [SymTy.allRegions]) hne
            cases hunf : (inner.hasBorrows && inner.canUnfoldShared) <;>
              simp only [hunf, Bool.false_eq_true, ↓reduceIte] at h
            · cases hbi : inner.hasBorrows <;>
                simp only [hbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                have hcnt : tebMapLoanShrCount regs (fun ρ' => if ρ' == ρ then [.loanShr st.nextLoan (.sym st.nextSym inner)] else []) = 1 := by
                  have h1 := tebMapLoanShrCount_singleton_cons hnd hρ (.loanShr st.nextLoan (.sym st.nextSym inner)) (fun _ => [])
                  simpa [tebMapLoanShrCount_nil, tebCountLoanShr] using h1
                have hfpos : 1 ≤ f' := by omega
                rcases ht with hv | ⟨ρ', hρ', e, hm, he⟩
                · simp [tebValHasTypedSym] at hv
                · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm
                  simp only [tebEntryHasTypedSym] at he
                  cases heval with
                  | borrowShrStatic hsg hl _ _ =>
                    have hst := (hsglob _ _ hsg).1; rw [hl, hΩ_stat ρ hρ st.nextLoan (.sym st.nextSym inner) (by simp)] at hst; cases hst
                  | borrowShrLocal hf hhole hr hsnap =>
                    have hsp := hΩ_snap ρ hρ st.nextLoan (.sym st.nextSym inner) _ (by simp) _ hf hhole hr
                    subst hsp
                    rw [ReachableTypedSym.eq_def]; dsimp only
                    simp only [hf, hhole, ↓reduceIte, hr, beq_self_eq_true, Bool.true_and]
                    obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
                    rw [ReachableTypedSym.eq_def]; simpa [tebValHasTypedSym] using he
              · cases h
            · simp only [Option.map_eq_some_iff, Prod.exists] at h
              rcases h with ⟨vi, A_in, P_in, S_in, st₂, hb, rfl, rfl, rfl, rfl, rfl⟩
              have hcnt := tebMapLoanShrCount_singleton_cons hnd hρ (.loanShr st.nextLoan vi) A_in
              simp only [tebCountLoanShr] at hcnt
              have hfuel_in : tebMapLoanShrCount regs A_in + 1 ≤ f' := by omega
              have hΩ_snap_in : ∀ r ∈ regs, ∀ ℓ' s s', .loanShr ℓ' s ∈ A_in r →
                  ∀ t_loan, findLoanShr? Ω ℓ' = some t_loan → t_loan.isHoleTarget = true →
                    t_loan.read? Ω = some (.loanShr ℓ' s') → s' = s :=
                fun r hr ℓ' s s' hm' => hΩ_snap r hr ℓ' s s' (List.mem_append_right _ hm')
              have hΩ_stat_in : ∀ r ∈ regs, ∀ ℓ' s, .loanShr ℓ' s ∈ A_in r → Ω.getStaticLoan? ℓ' = none :=
                fun r hr ℓ' s hm' => hΩ_stat r hr ℓ' s (List.mem_append_right _ hm')
              have hregs_in : ∀ r ∈ inner.allRegions, r ≠ .erased → r ∈ regs := fun r hr => hregs r (by simp [SymTy.allRegions, hr])
              have hlt_in : sizeOf inner < sz := by simp +arith at hsz; omega
              have htin : tebValHasTypedSym σ τ₀ vi = true ∨ ∃ r ∈ regs, ∃ e ∈ A_in r, tebEntryHasTypedSym σ τ₀ e = true := by
                rcases ht with hv | ⟨ρ', hρ', e, hm, he⟩
                · simp [tebValHasTypedSym] at hv
                · rcases List.mem_append.mp hm with hm1 | hm2
                  · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm1
                    exact .inl (by simpa [tebEntryHasTypedSym] using he)
                  · exact .inr ⟨ρ', hρ', e, hm2, he⟩
              cases heval with
              | borrowShrStatic hsg hl _ _ =>
                have hst := (hsglob _ _ hsg).1; rw [hl, hΩ_stat ρ hρ st.nextLoan vi (by simp)] at hst; cases hst
              | borrowShrLocal hf hhole hr hsnap =>
                have hsp := hΩ_snap ρ hρ st.nextLoan vi _ (by simp) _ hf hhole hr
                subst hsp
                rw [ReachableTypedSym.eq_def]; dsimp only
                simp only [hf, hhole, ↓reduceIte, hr, beq_self_eq_true, Bool.true_and]
                exact ih (sizeOf inner) hlt_in inner { st with nextLoan := st.nextLoan + 1 } st'
                  _ A_in P S (Nat.le_refl _) hb hregs_in hΩ_snap_in hΩ_stat_in hsnap (fuel := f') hfuel_in htin
          · cases hnbi : inner.hasBorrows <;>
              simp only [hnbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              rcases ht with hv | ⟨_, _, _, hm, _⟩
              · simp [tebValHasTypedSym] at hv
              · cases hm
            · cases h
        | Mut =>
          dsimp only at h
          cases hne_b : (ρ == .erased) <;> simp only [hne_b, ↓reduceIte, Bool.false_eq_true] at h
          · cases hbi : inner.hasBorrows <;>
              simp only [hbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              rcases ht with hv | ⟨_, _, e, hm, he⟩
              · rw [ReachableTypedSym.eq_def]; dsimp only; rw [ReachableTypedSym.eq_def]; simpa [tebValHasTypedSym] using hv
              · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm; cases he
            · cases hcond : (inner.nestedMutShapeOk && !inner.containsRegion ρ && inner.dagNoSelfNestedMut && inner.noRefInRef) <;>
                simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
              · cases h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                rcases ht with hv | ⟨_, _, e, hm, he⟩
                · rw [ReachableTypedSym.eq_def]; dsimp only; rw [ReachableTypedSym.eq_def]; simpa [tebValHasTypedSym] using hv
                · rcases List.mem_append.mp hm with hm1 | hm2
                  · obtain ⟨_, rfl⟩ := teb_mem_if_eq hm1; cases he
                  · obtain ⟨_, rfl⟩ := teb_mem_if_cond_eq hm2
                    rw [ReachableTypedSym.eq_def]; dsimp only; rw [ReachableTypedSym.eq_def]
                    simp only [tebEntryHasTypedSym] at he; exact he
          · cases h
      | adt id rs ts cs trs =>
        dsimp only at h
        cases hc : ((SymTy.adt id rs ts cs trs).flatMut && (SymTy.adt id rs ts cs trs).noRefInRef) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          rcases ht with hv | ⟨_, _, e, hm, he⟩
          · rw [ReachableTypedSym.eq_def]; simpa [tebValHasTypedSym] using hv
          · obtain ⟨_, rfl⟩ := teb_mem_if_cond_eq hm
            rw [ReachableTypedSym.eq_def]; simp only [tebEntryHasTypedSym] at he; exact he
      | traitType tr aid =>
        dsimp only at h
        cases hc : ((SymTy.traitType tr aid).flatMut && (SymTy.traitType tr aid).noRefInRef) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          rcases ht with hv | ⟨_, _, e, hm, he⟩
          · rw [ReachableTypedSym.eq_def]; simpa [tebValHasTypedSym] using hv
          · obtain ⟨_, rfl⟩ := teb_mem_if_cond_eq hm
            rw [ReachableTypedSym.eq_def]; simp only [tebEntryHasTypedSym] at he; exact he

private theorem projOutputDagListBuild?_eval_reachable {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    {sglob : StaticGlobalSig Eff krate fd ctx} {Γ₀ : SymValEnv ctx}
    (Ω : SymState) (hsglob : StaticGlobalSigValid Ω sglob)
    (regs : List RegionVar) (hnd : regs.Nodup) (σ : SymId) (τ₀ : SymTy)
    (τs : List SymTy) (st st' : InitGenState) (vs : List SymVal)
    (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
    (h : projOutputDagListBuild? τs st = some (vs, A, P, S, st'))
    (hregs : ∀ τ ∈ τs, ∀ r ∈ τ.allRegions, r ≠ .erased → r ∈ regs)
    (hΩ_snap : ∀ ρ ∈ regs, ∀ ℓ snap snap', .loanShr ℓ snap ∈ A ρ →
      ∀ t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
        t_loan.read? Ω = some (.loanShr ℓ snap') → snap' = snap)
    (hΩ_stat : ∀ ρ ∈ regs, ∀ ℓ snap, .loanShr ℓ snap ∈ A ρ → Ω.getStaticLoan? ℓ = none)
    {tup : rightProdType (τs.map ctx.carrier)}
    (heval : EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ₀ vs τs tup)
    {fuel : Nat} (hfuel : tebMapLoanShrCount regs A + 1 ≤ fuel)
    (ht : (∃ v ∈ vs, tebValHasTypedSym σ τ₀ v = true) ∨
      ∃ ρ ∈ regs, ∃ e ∈ A ρ, tebEntryHasTypedSym σ τ₀ e = true) :
    ∃ (i : Nat) (v : SymVal), vs[i]? = some v ∧ ReachableTypedSym Ω σ τ₀ fuel v = true := by
  induction τs generalizing st st' vs A P S with
  | nil =>
    rw [projOutputDagListBuild?.eq_def] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    rcases ht with ⟨_, hm, _⟩ | ⟨_, _, _, hm, _⟩ <;> cases hm
  | cons t ts ih =>
    rw [projOutputDagListBuild?.eq_def] at h
    cases hb1 : projOutputDagBuild? t st with
    | none => simp [hb1] at h
    | some res1 =>
      rcases res1 with ⟨vh, Ah, Ph, Sh, st₁⟩; simp only [hb1] at h
      cases hb2 : projOutputDagListBuild? ts st₁ with
      | none => simp [hb2] at h
      | some res2 =>
        rcases res2 with ⟨vt, At, Pt, St, st₂⟩
        simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hcnt := tebMapLoanShrCount_append regs Ah At
        have hΩ_snap_h : ∀ ρ ∈ regs, ∀ ℓ snap snap', .loanShr ℓ snap ∈ Ah ρ →
            ∀ t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
              t_loan.read? Ω = some (.loanShr ℓ snap') → snap' = snap :=
          fun ρ hr ℓ s s' hm => hΩ_snap ρ hr ℓ s s' (List.mem_append_left _ hm)
        have hΩ_snap_t : ∀ ρ ∈ regs, ∀ ℓ snap snap', .loanShr ℓ snap ∈ At ρ →
            ∀ t_loan, findLoanShr? Ω ℓ = some t_loan → t_loan.isHoleTarget = true →
              t_loan.read? Ω = some (.loanShr ℓ snap') → snap' = snap :=
          fun ρ hr ℓ s s' hm => hΩ_snap ρ hr ℓ s s' (List.mem_append_right _ hm)
        have hΩ_stat_h : ∀ ρ ∈ regs, ∀ ℓ snap, .loanShr ℓ snap ∈ Ah ρ → Ω.getStaticLoan? ℓ = none :=
          fun ρ hr ℓ s hm => hΩ_stat ρ hr ℓ s (List.mem_append_left _ hm)
        have hΩ_stat_t : ∀ ρ ∈ regs, ∀ ℓ snap, .loanShr ℓ snap ∈ At ρ → Ω.getStaticLoan? ℓ = none :=
          fun ρ hr ℓ s hm => hΩ_stat ρ hr ℓ s (List.mem_append_right _ hm)
        have hin_h : (tebValHasTypedSym σ τ₀ vh = true ∨ ∃ ρ ∈ regs, ∃ e ∈ Ah ρ, tebEntryHasTypedSym σ τ₀ e = true) ∨
            ((∃ v ∈ vt, tebValHasTypedSym σ τ₀ v = true) ∨ ∃ ρ ∈ regs, ∃ e ∈ At ρ, tebEntryHasTypedSym σ τ₀ e = true) := by
          rcases ht with ⟨v, hv, hvt⟩ | ⟨ρ, hρ, e, hm, he⟩
          · rcases List.mem_cons.mp hv with rfl | htl
            · exact .inl (.inl hvt)
            · exact .inr (.inl ⟨v, htl, hvt⟩)
          · rcases List.mem_append.mp hm with h1 | h2
            · exact .inl (.inr ⟨ρ, hρ, e, h1, he⟩)
            · exact .inr (.inr ⟨ρ, hρ, e, h2, he⟩)
        have hsplit : ∃ (ah : ctx.carrier t) (eh : EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ vh t ah)
            (tup_t : rightProdType (ts.map ctx.carrier)) (et : EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ₀ vt ts tup_t),
            True := by
          cases ts with
          | nil =>
            cases heval with
            | single ha => exact ⟨tup, ha, (), .nil, trivial⟩
          | cons t₂ ts' =>
            cases heval with
            | cons hhd htl => exact ⟨_, hhd, _, htl, trivial⟩
        obtain ⟨ah, heh, tup_t, het, _⟩ := hsplit
        rcases hin_h with hh | htl
        · exact ⟨0, vh, rfl, projOutputDagBuild?_eval_reachable Ω hsglob regs hnd σ τ₀ (sizeOf t) t st st₁ vh Ah Ph Sh
            (Nat.le_refl _) hb1 (hregs t (.head _)) hΩ_snap_h hΩ_stat_h heh (fuel := fuel) (by rw [hcnt] at hfuel; omega) hh⟩
        · obtain ⟨i, w, hwi, hreach⟩ := ih st₁ st₂ vt At Pt St hb2
            (fun t' ht' => hregs t' (.tail _ ht')) hΩ_snap_t hΩ_stat_t het (by rw [hcnt] at hfuel; omega) htl
          exact ⟨i + 1, w, by simpa using hwi, hreach⟩

private theorem teb_foldl_insert_dead_live {extra : List (LocalId × SymTy)}
    {m : Std.ExtTreeMap LocalId LocalSlot compare} {x : LocalId} {v : SymVal}
    (h : (extra.foldl (fun acc (i, ty) => acc.insert i (.dead ty)) m)[x]? = some (.live v)) :
    m[x]? = some (.live v) := by
  induction extra generalizing m with
  | nil => exact h
  | cons p ps ih =>
    have h1 := ih h
    by_cases hx : x = p.1
    · subst hx; simp at h1
    · have hne : p.1 ≠ x := fun hc => hx hc.symm
      simpa [Std.ExtTreeMap.getElem?_insert, hne] using h1

private theorem teb_foldl_insert_live_mem {vs : List (SymVal × Nat)}
    {m : Std.ExtTreeMap LocalId LocalSlot compare} {x : LocalId} {v : SymVal}
    (h : (vs.foldl (fun acc (w, i) => acc.insert i (.live w)) m)[x]? = some (.live v)) :
    (∃ i, (v, i) ∈ vs) ∨ m[x]? = some (.live v) := by
  induction vs generalizing m with
  | nil => exact .inr h
  | cons p ps ih =>
    rcases ih h with ⟨i, hi⟩ | hm
    · exact .inl ⟨i, .tail _ hi⟩
    · by_cases hx : x = p.2
      · subst hx; simp only [Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq, LocalSlot.live.injEq] at hm
        subst hm; exact .inl ⟨p.2, .head _⟩
      · have hne : p.2 ≠ x := fun hc => hx hc.symm
        exact .inr (by simpa [Std.ExtTreeMap.getElem?_insert, hne] using hm)

private theorem teb_foldl_insert_static_mem {S : List (LLBC.Loan × SymTy)}
    {m : Std.ExtTreeMap LLBC.Loan SymTy compare} {ℓ : LLBC.Loan} {ty : SymTy}
    (h : (S.foldl (fun acc (ℓ', t) => acc.insert ℓ' t) m)[ℓ]? = some ty) :
    ℓ ∈ S.map Prod.fst ∨ m[ℓ]? = some ty := by
  induction S generalizing m with
  | nil => exact .inr h
  | cons p ps ih =>
    rcases ih h with hp | hm
    · exact .inl (.tail _ hp)
    · by_cases hl : ℓ = p.1
      · subst hl; exact .inl (.head _)
      · have hne : p.1 ≠ ℓ := fun hc => hl hc.symm
        exact .inr (by simpa [Std.ExtTreeMap.getElem?_insert, hne] using hm)

private theorem tebBuildDagAbsList_sum_ge_append (info : InferredSigSlots)
    (mainPairs pipePairs : List (RegionVar × AbsId))
    (pipeEntries A_ext A_out : RegionVar → List AbsProjEntry) :
    tebMapLoanShrCount info.outlivesDagOrder A_out ≤
      (buildDagAbsList info mainPairs pipePairs pipeEntries (fun ρ => A_ext ρ ++ A_out ρ) false).foldl
        (fun acc A => acc + A.entries.length) 0 := by
  have hfold : ∀ (l : List RegionAbs) (b : Nat),
      l.foldl (fun acc A => acc + A.entries.length) b = b + (l.map fun A => A.entries.length).sum := by
    intro l; induction l with
    | nil => intro b; simp
    | cons A As ih => intro b; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [hfold _ 0, Nat.zero_add]
  dsimp only [tebMapLoanShrCount, buildDagAbsList]
  induction info.outlivesDagOrder with
  | nil => simp
  | cons ρ rs ih =>
    have h1 : ((A_out ρ).map tebCountLoanShr).sum ≤ (A_ext ρ ++ A_out ρ).length := by
      have hs : ((A_out ρ).map tebCountLoanShr).sum ≤ (A_out ρ).length := by
        induction (A_out ρ) with
        | nil => simp
        | cons e es ih' => cases e <;> simp [tebCountLoanShr] <;> omega
      rw [List.length_append]; omega
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append]
    split <;> simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;> omega

private theorem unpackRightProd_length {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (τs : List SymTy) (args : rightProdType (τs.map ctx.carrier)),
      (unpackRightProd ctx τs args).length = τs.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: t₂ :: ts, (_, tl) => congrArg Nat.succ (unpackRightProd_length ctx (t₂ :: ts) tl)

private theorem buildSymValEnvTuple_agrees {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {sglob : StaticGlobalSig Eff krate fd ctx} {Ω : SymState}
    (hsglob : StaticGlobalSigValid Ω sglob)
    (hdisj : ∀ ℓ t, findLoanShr? Ω ℓ = some t → t.isHoleTarget = true → Ω.getStaticLoan? ℓ = none)
    {Γ₀ : SymValEnv ctx} (fuel : Nat) :
    ∀ (vs : List SymVal) (τs : List SymTy) (as' : List (Σ τ : SymTy, ctx.carrier τ))
      (Γ_acc : SymValEnv ctx),
      vs.length = τs.length → τs.length = as'.length →
      (∀ (i : Nat) (v : SymVal) (τ : SymTy) (p : Σ τ' : SymTy, ctx.carrier τ'),
        vs[i]? = some v → τs[i]? = some τ → as'[i]? = some p →
        ∃ hτ : p.1 = τ, EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ v τ (cast (congrArg ctx.carrier hτ) p.2)) →
      ∀ σ τ',
        (vs.any (ReachableTypedSym Ω σ τ' fuel) = true →
          buildSymValEnvTuple krate opaqueAdts ctx Ω fuel vs τs as' Γ_acc σ τ' = Γ₀ σ τ') ∧
        (vs.any (ReachableTypedSym Ω σ τ' fuel) = false →
          buildSymValEnvTuple krate opaqueAdts ctx Ω fuel vs τs as' Γ_acc σ τ' = Γ_acc σ τ') := by
  intro vs
  induction vs with
  | nil =>
    intro τs as' Γ_acc hlen1 hlen2 _ σ τ'
    cases τs <;> cases as' <;> simp at hlen1 hlen2
    exact ⟨fun h => by simp at h, fun _ => by rw [buildSymValEnvTuple.eq_def]⟩
  | cons v vs' ih =>
    intro τs as' Γ_acc hlen1 hlen2 hmatch σ τ'
    cases τs with
    | nil => simp at hlen1
    | cons τ τs' =>
      cases as' with
      | nil => simp at hlen2
      | cons p as'' =>
        rcases p with ⟨τp, ap⟩
        obtain ⟨hτ, heval⟩ := hmatch 0 v τ ⟨τp, ap⟩ rfl rfl rfl
        have hlen1' : vs'.length = τs'.length := by simp at hlen1; exact hlen1
        have hlen2' : τs'.length = as''.length := by simp at hlen2; exact hlen2
        have hm' : ∀ (i : Nat) (w : SymVal) (t : SymTy) (q : Σ τ' : SymTy, ctx.carrier τ'),
            vs'[i]? = some w → τs'[i]? = some t → as''[i]? = some q →
            ∃ hq : q.1 = t, EvalSymVal krate opaqueAdts ctx sglob Ω Γ₀ w t (cast (congrArg ctx.carrier hq) q.2) :=
          fun i => hmatch (i + 1)
        dsimp only at hτ
        subst hτ
        simp only [cast_eq] at heval
        have h1 := buildSymValEnvFromVal_eq_of_eval ctx hsglob hdisj (fuel, sizeOf v, sizeOf τp) fuel v τp
          ap Γ_acc rfl heval σ τ'
        have h2 := ih τs' as'' (if h : τp = τp then
            buildSymValEnvFromVal krate opaqueAdts ctx Ω fuel v τp ap Γ_acc else Γ_acc)
          hlen1' hlen2' hm' σ τ'
        rw [buildSymValEnvTuple.eq_def]; simp only [↓reduceDIte, cast_eq] at h2 ⊢
        constructor
        · intro hm
          rw [List.any_cons, Bool.or_eq_true] at hm
          cases hr : ReachableTypedSym Ω σ τ' fuel v <;> cases hrt : vs'.any (ReachableTypedSym Ω σ τ' fuel)
          · rw [hr, hrt] at hm; cases hm with | inl c => cases c | inr c => cases c
          · exact h2.1 hrt
          · rw [h2.2 hrt]; exact h1.1 hr
          · exact h2.1 hrt
        · intro hnot
          rw [List.any_cons, Bool.or_eq_false_iff] at hnot
          rw [h2.2 hnot.2, h1.2 hnot.1]

private theorem teb_projOutputDagListBuild?_length (τs : List SymTy) (st st' : InitGenState)
    (vs : List SymVal) (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
    (h : projOutputDagListBuild? τs st = some (vs, A, P, S, st')) : vs.length = τs.length := by
  induction τs generalizing st st' vs A P S with
  | nil =>
    rw [projOutputDagListBuild?.eq_def] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl
  | cons t ts ih =>
    rw [projOutputDagListBuild?.eq_def] at h
    cases hb1 : projOutputDagBuild? t st with
    | none => simp [hb1] at h
    | some res1 =>
      rcases res1 with ⟨vh, Ah, Ph, Sh, st₁⟩; simp only [hb1] at h
      cases hb2 : projOutputDagListBuild? ts st₁ with
      | none => simp [hb2] at h
      | some res2 =>
        rcases res2 with ⟨vt, At, Pt, St, st₂⟩
        simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
        simp [ih _ _ _ _ _ _ hb2]

/-- Canonical `buildInitParamValEnv` agrees with any `InitParamEnv`-satisfying `env₀`
    on every typed symbol in `initRes.state` (`Part 2B` uniqueness, `0` `Classical.choose`). -/
theorem initParamEnv_agrees {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {initRes : InitSymResult} (hinit : mkInitSymResult? krate fd ctx.aliasFuel = some initRes)
    (hsglob : StaticGlobalSigValid initRes.state sglob)
    {args : rightProdType (initRes.info.sig.inputs.map ctx.carrier)}
    {env₀ : SymExecEnv ctx} (hslots : env₀.slots = SlotValMap.empty ctx)
    (hbacks : env₀.backs = initParamBacks ctx initRes)
    (hparam : InitParamEnv krate opaqueAdts ctx sglob initRes.state initRes.info initRes.paramVals args env₀.vals) :
    EnvStateAgree initRes.state env₀
      { vals := buildInitParamValEnv krate opaqueAdts ctx initRes args,
        slots := SlotValMap.empty ctx,
        backs := initParamBacks ctx initRes } := by
  rcases hparam with ⟨hmatch⟩
  refine ⟨hslots, hbacks, fun σ τ₀ hst => ?_⟩
  have hraw := hinit
  dsimp only [mkInitSymResult?] at hraw
  cases hinf : inferSigSlots? krate ctx.aliasFuel fd <;> rw [hinf] at hraw <;> try contradiction
  rename_i info
  cases hdag : info.isDag <;> simp only [hdag, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hraw <;>
    try contradiction
  cases hex : extractExtraBodyLocals? krate ctx.aliasFuel fd info.sig.inputs.length <;>
    rw [hex] at hraw <;> try contradiction
  rename_i extraLocals
  cases hsc : info.sig.dagWellScopedFor fd (extraLocals.map Prod.snd) <;>
    simp only [hsc, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hraw <;>
    try contradiction
  cases hextB : initExternDagListBuild? info.sig.inputs { nextSym := 1, nextLoan := 1 } <;>
    simp only [hextB] at hraw <;> try contradiction
  rename_i extR; rcases extR with ⟨A_ext, P_ext, st₁⟩
  cases hparB : projOutputDagListBuild? info.sig.inputs st₁ <;>
    simp only [hparB] at hraw <;> try contradiction
  rename_i parR; rcases parR with ⟨paramVals, A_out, P_out, staticLoans, st₂⟩
  simp only [Option.some.injEq] at hraw; subst hraw
  have hdagSym := mkInitSymResult?_sound hinit
  obtain ⟨hExtA, hExtP⟩ := initExternDagListBuild?_tebProps info.sig.inputs _ st₁ A_ext P_ext hextB
  obtain ⟨_, hOutP, hOutV, _, _, _, hOutA, hOutUniq, _⟩ :=
    projOutputDagListBuild?_tebProps info.sig.inputs st₁ st₂ paramVals A_out P_out staticLoans hparB
  have hnd : info.outlivesDagOrder.Nodup := inferSigSlots?_outlivesDagOrder_nodup hinf
  have hcov : ∀ τ ∈ info.sig.inputs, ∀ r ∈ τ.allRegions, r ≠ .erased → r ∈ info.outlivesDagOrder := by
    intro τ hτ r hr hne
    have hact := tebDagWellScopedFor_inputs_activeRegions hsc τ hτ r hr hne
    obtain ⟨sig0, _, hinfo_eq⟩ := Option.map_eq_some_iff.mp hinf
    have hdag' : isDagSig sig0 = true := by
      have h0 : info = inferSigSlots sig0 := hinfo_eq.symm
      rw [h0] at hdag; exact hdag
    have hord : info.outlivesDagOrder = outlivesDagOrder info.sig := by rw [← hinfo_eq]; rfl
    rw [hord]; exact outlivesDagOrder_complete_of_isDag (by rw [← hinfo_eq]; exact hdag') r hact
  let mainIds := info.outlivesDagOrder.zipIdx.map fun (ρ, i) => (ρ, i)
  let pipeIds := info.sig.nestedInnerRegions.zipIdx.map fun (ρ, i) => (ρ, info.outlivesDagOrder.length + i)
  let Ω₀ := mkInitSymState info mainIds pipeIds paramVals extraLocals staticLoans
    (fun ρ => P_ext ρ ++ P_out ρ) (fun ρ => A_ext ρ ++ A_out ρ)
  have hΩ_loc : ∀ x v, Ω₀.getLocal? x = some (.live v) → v = .bot info.sig.output ∨ v ∈ paramVals := by
    intro x v hx
    dsimp only [Ω₀, mkInitSymState, SymState.getLocal?] at hx
    rcases teb_foldl_insert_live_mem (teb_foldl_insert_dead_live hx) with ⟨i, hi⟩ | h0
    · exact .inr (by
        have : ∀ (l : List SymVal) (k : Nat), (v, i) ∈ l.zipIdx k → v ∈ l := by
          intro l; induction l with | nil => intro _ hm; cases hm | cons a xs ih =>
            intro k hm; rcases List.mem_cons.mp hm with h1 | h2
            · cases h1; exact .head _
            · exact .tail _ (ih (k + 1) h2)
        exact this paramVals 1 hi)
    · by_cases hx0 : x = 0
      · subst hx0; simp at h0; exact .inl h0.symm
      · have hne : (0 : LocalId) ≠ x := fun hc => hx0 hc.symm
        simp [hne] at h0
  have hΩ_stat : ∀ ℓ ty, Ω₀.getStaticLoan? ℓ = some ty → ℓ ∈ staticLoans.map Prod.fst := by
    intro ℓ ty hl
    dsimp only [Ω₀, mkInitSymState, SymState.getStaticLoan?] at hl
    rcases teb_foldl_insert_static_mem hl with hm | h0
    · exact hm
    · simp at h0
  have hΩ_abs : ∀ A ∈ Ω₀.abs,
      (∃ ρ ∈ info.outlivesDagOrder, ρ ∈ info.sig.nestedInnerRegions ∧ A.entries = P_ext ρ ++ P_out ρ) ∨
      (∃ ρ ∈ info.outlivesDagOrder, A.entries = A_ext ρ ++ A_out ρ) := by
    intro A hA
    rcases buildDagAbsList_mem_cases hA with ⟨ρ, hρ, hni, hEq⟩ | ⟨ρ, hρ, hEq⟩
    · exact .inl ⟨ρ, hρ, hni, by rw [hEq]⟩
    · exact .inr ⟨ρ, hρ, by rw [hEq]⟩
  have hread_in_A_out : ∀ t ℓ snap_r, findLoanShr? Ω₀ ℓ = some t → t.isHoleTarget = true →
      t.read? Ω₀ = some (.loanShr ℓ snap_r) → ∃ ρ, .loanShr ℓ snap_r ∈ A_out ρ := by
    intro t ℓ snap_r hf ht hread
    cases t with
    | staticLoan _ _ _ | global _ _ => cases ht
    | symHole sh =>
      cases sh with
      | anonHole u C => simp [SymReadTarget.read?, SymHole.read?, Ω₀, mkInitSymState, SymState.getAnon?] at hread
      | localHole x C =>
        simp only [SymReadTarget.read?, SymHole.read?] at hread
        cases hx : Ω₀.getLocal? x <;> rw [hx] at hread <;> try contradiction
        rename_i sl; cases sl <;> simp only at hread <;> try contradiction
        rename_i v
        have hno : tebNoLoanShr v = true := by
          rcases hΩ_loc x v hx with rfl | hv
          · simp [tebNoLoanShr]
          · exact hOutV v hv
        exact absurd hread (fun hr => tebNoLoanShr_extract? hno hr)
    | absHole aid idx C =>
      simp only [SymReadTarget.read?] at hread
      cases hA : Ω₀.findAbs? aid <;> simp only [hA] at hread <;> try contradiction
      rename_i A
      cases he : A.entries[idx]? <;> simp only [he] at hread <;> try contradiction
      rename_i e
      have hAm : A ∈ Ω₀.abs := List.mem_of_find?_eq_some hA
      have hem : e ∈ A.entries := List.mem_of_getElem? he
      rcases hΩ_abs A hAm with ⟨ρ, _, _, hEq⟩ | ⟨ρ, _, hEq⟩
      · rw [hEq, hOutP ρ, List.append_nil] at hem
        have hno := (hExtP ρ e hem).2
        cases hv : e.val? <;> rw [hv] at hread hno <;> simp at hread
        exact absurd hread (fun hr => tebNoLoanShr_extract? hno hr)
      · rw [hEq] at hem
        rcases List.mem_append.mp hem with hm_ext | hm_out
        · have hno := (hExtA ρ e hm_ext).2
          cases hv : e.val? <;> rw [hv] at hread hno <;> simp at hread
          exact absurd hread (fun hr => tebNoLoanShr_extract? hno hr)
        · rcases hOutA ρ e hm_out with ⟨ℓ', snap', rfl, hno', _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · dsimp only [AbsProjEntry.val?, Option.bind] at hread
            cases C with
            | hole =>
              simp only [SymValCtx.extract?, Option.some.injEq, SymVal.loanShr.injEq] at hread
              rcases hread with ⟨rfl, rfl⟩; exact ⟨ρ, hm_out⟩
            | loanShr ℓc C' =>
              simp only [SymValCtx.extract?] at hread
              by_cases hll : ℓ' = ℓc
              · subst hll; simp only [beq_self_eq_true, ↓reduceIte] at hread
                exact absurd hread (fun hr => tebNoLoanShr_extract? hno' hr)
              · have hne : (ℓc == ℓ') = false := beq_false_of_ne (fun hc => hll hc.symm)
                simp [hne] at hread
            | box _ | borrowMut _ _ | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ =>
              simp [SymValCtx.extract?] at hread
          · simp [AbsProjEntry.val?] at hread
          · simp [AbsProjEntry.val?] at hread
  have hdisj : ∀ ℓ t, findLoanShr? Ω₀ ℓ = some t → t.isHoleTarget = true → Ω₀.getStaticLoan? ℓ = none := by
    intro ℓ t hf ht
    cases hs : Ω₀.getStaticLoan? ℓ with
    | none => rfl
    | some sty =>
      exfalso
      rcases findLoanShr?_sound hf with ⟨_, snap, hread⟩ | ⟨_, _, rfl⟩
      · obtain ⟨ρ, hmem⟩ := hread_in_A_out t ℓ snap hf ht hread
        rcases hOutA ρ (.loanShr ℓ snap) hmem with ⟨_, _, h1, _, hnotS⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, h1⟩
        · cases h1; exact hnotS (hΩ_stat ℓ sty hs)
        · cases h1
        · cases h1
      · cases ht
  have hΩ_snap : ∀ ρ ∈ info.outlivesDagOrder, ∀ ℓ snap snap', .loanShr ℓ snap ∈ A_out ρ →
      ∀ t_loan, findLoanShr? Ω₀ ℓ = some t_loan → t_loan.isHoleTarget = true →
        t_loan.read? Ω₀ = some (.loanShr ℓ snap') → snap' = snap := by
    intro ρ _ ℓ snap snap' hm1 t_loan hf ht hr
    obtain ⟨ρ₂, hm2⟩ := hread_in_A_out t_loan ℓ snap' hf ht hr
    exact hOutUniq ρ₂ ρ (.loanShr ℓ snap') (.loanShr ℓ snap) ℓ snap' snap hm2 hm1 rfl rfl
  have hΩ_stat_A : ∀ ρ ∈ info.outlivesDagOrder, ∀ ℓ snap, .loanShr ℓ snap ∈ A_out ρ → Ω₀.getStaticLoan? ℓ = none := by
    intro ρ _ ℓ snap hm
    cases hs : Ω₀.getStaticLoan? ℓ with
    | none => rfl
    | some sty =>
      exfalso
      rcases hOutA ρ (.loanShr ℓ snap) hm with ⟨_, _, h1, _, hnotS⟩ | ⟨_, _, h1⟩ | ⟨_, _, _, h1⟩
      · cases h1; exact hnotS (hΩ_stat ℓ sty hs)
      · cases h1
      · cases h1
  have ht_in : (∃ v ∈ paramVals, tebValHasTypedSym σ τ₀ v = true) ∨
      ∃ ρ ∈ info.outlivesDagOrder, ∃ e ∈ A_out ρ, tebEntryHasTypedSym σ τ₀ e = true := by
    simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at hst
    rcases hst with (⟨⟨x, sl⟩, hm, hsl⟩ | ⟨⟨u, _⟩, hm, _⟩) | ⟨A, hAm, ⟨e, hem, he⟩⟩
    · have hx : Ω₀.getLocal? x = some sl := (Ω₀.getLocal?_eq_some_iff_mem_toList x sl).mpr hm
      cases sl with
      | dead _ => cases hsl
      | live v =>
        rcases hΩ_loc x v hx with rfl | hv
        · simp [tebValHasTypedSym] at hsl
        · exact .inl ⟨v, hv, hsl⟩
    · simp [mkInitSymState] at hm
    · rcases hΩ_abs A hAm with ⟨ρ, hρ, _, hEq⟩ | ⟨ρ, hρ, hEq⟩
      · rw [hEq, hOutP ρ, List.append_nil] at hem
        have h0 := (hExtP ρ e hem).1 σ τ₀; rw [h0] at he; cases he
      · rw [hEq] at hem
        rcases List.mem_append.mp hem with hm_ext | hm_out
        · have h0 := (hExtA ρ e hm_ext).1 σ τ₀; rw [h0] at he; cases he
        · exact .inr ⟨ρ, hρ, e, hm_out, he⟩
  have hlen1 : paramVals.length = info.sig.inputs.length :=
    teb_projOutputDagListBuild?_length info.sig.inputs st₁ st₂ paramVals A_out P_out staticLoans hparB
  have hlen2 : info.sig.inputs.length = (unpackRightProd ctx info.sig.inputs args).length :=
    (unpackRightProd_length ctx info.sig.inputs args).symm
  let res0 : InitSymResult :=
    { info := info,
      mainAbsIds := mainIds,
      pipeAbsIds := pipeIds,
      paramVals := paramVals,
      extEntries := A_ext,
      extEntriesPipe := P_ext,
      state := Ω₀ }
  have hfuel : tebMapLoanShrCount info.outlivesDagOrder A_out + 1 ≤ initParamEnvFuel res0 := by
    dsimp only [initParamEnvFuel, res0, Ω₀, mkInitSymState]
    have hsum := tebBuildDagAbsList_sum_ge_append info mainIds pipeIds
      (fun ρ => P_ext ρ ++ P_out ρ) A_ext A_out
    omega
  have htupEval : EvalSymValTuple krate opaqueAdts ctx sglob Ω₀ env₀.vals paramVals info.sig.inputs args := by
    have auxTup : ∀ (vs : List SymVal) (τs : List SymTy) (as_tup : rightProdType (τs.map ctx.carrier)),
        vs.length = τs.length →
        (∀ (i : Nat) (v : SymVal) (τ : SymTy) (p : Σ τ' : SymTy, ctx.carrier τ'),
          vs[i]? = some v → τs[i]? = some τ → (unpackRightProd ctx τs as_tup)[i]? = some p →
          ∃ hτ : p.1 = τ, EvalSymVal krate opaqueAdts ctx sglob Ω₀ env₀.vals v τ (cast (congrArg ctx.carrier hτ) p.2)) →
        EvalSymValTuple krate opaqueAdts ctx sglob Ω₀ env₀.vals vs τs as_tup := by
      intro vs
      induction vs with
      | nil => intro τs as_tup hlen _; cases τs <;> simp at hlen; exact .nil
      | cons w ws ih =>
        intro τs as_tup hlen hm
        cases τs with
        | nil => simp at hlen
        | cons t ts =>
          cases ts with
          | nil =>
            cases ws with
            | cons _ _ => simp at hlen
            | nil =>
              obtain ⟨ht, hev⟩ := hm 0 w t ⟨t, as_tup⟩ rfl rfl rfl
              simpa using EvalSymValTuple.single hev
          | cons t₂ ts' =>
            cases ws with
            | nil => simp at hlen
            | cons w₂ ws' =>
              rcases as_tup with ⟨ah, tl⟩
              obtain ⟨ht, hev⟩ := hm 0 w t ⟨t, ah⟩ rfl rfl rfl
              refine EvalSymValTuple.cons (by simpa using hev) (ih (t₂ :: ts') tl (by simpa using Nat.succ.inj hlen) ?_)
              intro i; exact hm (i + 1)
    exact auxTup paramVals info.sig.inputs args hlen1 hmatch
  obtain ⟨i, v, hvi, hreach⟩ := projOutputDagListBuild?_eval_reachable
    Ω₀ hsglob info.outlivesDagOrder hnd σ τ₀ info.sig.inputs st₁ st₂ paramVals A_out P_out staticLoans
    hparB hcov hΩ_snap hΩ_stat_A htupEval hfuel ht_in
  have hagree := buildSymValEnvTuple_agrees ctx hsglob hdisj (initParamEnvFuel res0)
    paramVals info.sig.inputs (unpackRightProd ctx info.sig.inputs args) (SymValEnv.empty ctx)
    hlen1 hlen2 hmatch σ τ₀
  have hany : paramVals.any (ReachableTypedSym Ω₀ σ τ₀ _) = true :=
    List.any_eq_true.mpr ⟨v, List.mem_of_getElem? hvi, hreach⟩
  exact (hagree.1 hany).symm

end InitParamEnvUniqueness

end Aeneas.Elab

