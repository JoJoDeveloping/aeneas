import Proofs.Aeneas.Elab.TranslateBodyExtract

/-!
# Typed-Symbol Environment Agreement & Copy-Update Lemmas (`Aeneas.Elab.TranslateEnvAgreeCore`)

Companion module to `Proofs/Aeneas/Elab/TranslateEnvAgree`:
contains Section 2A (`EnvAgree`): `tebValHasTypedSym`, `tebEntryHasTypedSym`,
`tebStateHasTypedSym`, `EnvValsAgreePred`, `EnvStateAgree`, `tebNoSliceAsArrayFn`,
and congruence lemmas for `evalSymValFn?`, `bindSymPairsTyped?`, `bindSymsRightProd?`,
and `tebApplyCopyUpd`.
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

/-- Two `SymExecEnv ctx`s agree wrt `Ω` iff they share identical `backs`, `innerOrigin`, `usedOrigins`,
    and equal `vals σ τ` on every `(σ, τ)` occurring in `Ω`. -/
def EnvStateAgree {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (Ω : SymState) (env₁ env₂ : SymExecEnv ctx) : Prop :=
  env₁.backs = env₂.backs ∧
  env₁.innerOrigin = env₂.innerOrigin ∧
  env₁.usedOrigins = env₂.usedOrigins ∧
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
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, fun σ τ ht => (h.2.2.2 σ τ ht).symm⟩

theorem EnvStateAgree.mono {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω₁ Ω₂ : SymState} {env₁ env₂ : SymExecEnv ctx}
    (hsub : ∀ σ τ, tebStateHasTypedSym Ω₂ σ τ = true → tebStateHasTypedSym Ω₁ σ τ = true)
    (h : EnvStateAgree Ω₁ env₁ env₂) : EnvStateAgree Ω₂ env₁ env₂ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.mono hsub⟩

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

mutual
  /-- Computable check that evaluating `(v, τ)` under `evalSymValFn?` (or `EvalSymVal`) does NOT hit
      `symSliceAsArray` / `symBSliceAsArray` (`.sym _ (.slice _)` or `.symB _ (.slice _)` at `.array _ _`). -/
  def tebNoSliceAsArrayFn (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
      (Ω : SymState) : Nat → SymVal → SymTy → Bool
    | 0, _, _ => true
    | fuel' + 1, v, τ =>
      match v, τ with
      | v, .pattern base _ => tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω (fuel' + 1) v base
      | .sym _ (.slice _), .array _ _ | .symB _ (.slice _), .array _ _ => false
      | .box inner, .box innerTy => tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω (fuel' + 1) inner innerTy
      | .borrowMut _ inner, .ref _ innerTy .Mut =>
        tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω (fuel' + 1) inner innerTy
      | .loanShr _ snap, τ₀ => tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω (fuel' + 1) snap τ₀
      | .borrowShr ℓ _, .ref _ τ_in .Shared =>
        match findLoanShr? Ω ℓ with
        | some t_loan =>
          if t_loan.isHoleTarget then
            match t_loan.read? Ω with
            | some (.loanShr ℓ' snap) =>
              if ℓ' == ℓ then tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω fuel' snap τ_in else true
            | _ => true
          else true
        | none => true
      | .borrowRes ℓ _, .ref _ τ_in .Mut =>
        match findLoanShr? Ω ℓ with
        | some t_loan =>
          if t_loan.isHoleTarget then
            match t_loan.read? Ω with
            | some (.loanShr ℓ' snap) =>
              if ℓ' == ℓ then tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω fuel' snap τ_in else true
            | _ => true
          else true
        | none => true
      | .array _ es, .array elemTy' _ | .slice _ es, .array elemTy' _
      | .slice _ es, .slice elemTy' | .array _ es, .slice elemTy' =>
        tebNoSliceAsArrayListFn krate opaqueAdts aliasFuel Ω (fuel' + 1) es elemTy'
      | .tuple vs, .tuple τs =>
        tebNoSliceAsArrayTupleFn krate opaqueAdts aliasFuel Ω (fuel' + 1) vs τs
      | .tuple vs, .adt id rs ts cs trs =>
        match structAdtFields? krate opaqueAdts id rs ts cs trs aliasFuel with
        | some (none, fieldTys) =>
          tebNoSliceAsArrayTupleFn krate opaqueAdts aliasFuel Ω (fuel' + 1) vs fieldTys
        | _ => true
      | .variant id vid disc vs, .adt id' rs ts cs trs =>
        if id == id' then
          match enumAdtVariantFields? krate opaqueAdts id' rs ts cs trs vid (some disc) aliasFuel with
          | some (_, fieldTys) =>
            tebNoSliceAsArrayTupleFn krate opaqueAdts aliasFuel Ω (fuel' + 1) vs fieldTys
          | none => true
        else true
      | _, _ => true
  termination_by fuel v τ => (fuel, sizeOf v, sizeOf τ)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.left; omega; done)
      | (apply Prod.Lex.right; apply Prod.Lex.left; omega; done)
      | (apply Prod.Lex.right; apply Prod.Lex.right; simp +arith; done)

  def tebNoSliceAsArrayListFn (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
      (Ω : SymState) (fuel : Nat) (es : List SymVal) (elemTy : SymTy) : Bool :=
    match es with
    | [] => true
    | e :: es' =>
      tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω fuel e elemTy &&
      tebNoSliceAsArrayListFn krate opaqueAdts aliasFuel Ω fuel es' elemTy
  termination_by (fuel, sizeOf es, 0)
  decreasing_by
    all_goals (simp_wf; apply Prod.Lex.right; apply Prod.Lex.left; omega)

  def tebNoSliceAsArrayTupleFn (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
      (Ω : SymState) (fuel : Nat) (vs : List SymVal) (τs : List SymTy) : Bool :=
    match vs, τs with
    | v :: vs', t :: ts' =>
      tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω fuel v t &&
      tebNoSliceAsArrayTupleFn krate opaqueAdts aliasFuel Ω fuel vs' ts'
    | _, _ => true
  termination_by (fuel, sizeOf vs, 0)
  decreasing_by
    all_goals (simp_wf; apply Prod.Lex.right; apply Prod.Lex.left; simp +arith; try omega)
end

theorem tebNoSliceAsArrayListFn_eq {krate : Crate} {opaqueAdts : List TypeDeclId}
    {aliasFuel : Nat} {Ω : SymState} {fuel : Nat} (es : List SymVal) (elemTy : SymTy) :
    tebNoSliceAsArrayListFn krate opaqueAdts aliasFuel Ω fuel es elemTy =
      es.all fun e => tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω fuel e elemTy := by
  induction es with
  | nil => rw [tebNoSliceAsArrayListFn.eq_def]; rfl
  | cons e es ih => rw [tebNoSliceAsArrayListFn.eq_def]; simp only [List.all_cons, ih]

theorem tebNoSliceAsArrayTupleFn_eq {krate : Crate} {opaqueAdts : List TypeDeclId}
    {aliasFuel : Nat} {Ω : SymState} {fuel : Nat} (vs : List SymVal) (τs : List SymTy) :
    tebNoSliceAsArrayTupleFn krate opaqueAdts aliasFuel Ω fuel vs τs =
      (vs.zip τs).all fun p => tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω fuel p.1 p.2 := by
  induction vs generalizing τs with
  | nil => rw [tebNoSliceAsArrayTupleFn.eq_def]; cases τs <;> rfl
  | cons v vs ih =>
    cases τs with
    | nil => rw [tebNoSliceAsArrayTupleFn.eq_def]; rfl
    | cons t ts => rw [tebNoSliceAsArrayTupleFn.eq_def]; simp only [List.zip_cons_cons, List.all_cons, ih]

private theorem tebNoSliceAsArrayFn_mono_aux {krate : Crate} {opaqueAdts : List TypeDeclId}
    {aliasFuel : Nat} {Ω : SymState} :
    ∀ (key : Nat × Nat × Nat) (f₁ f₂ : Nat) (v : SymVal) (τ : SymTy),
      key = (f₁, sizeOf v, sizeOf τ) →
      f₁ ≤ f₂ →
      tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω f₂ v τ = true →
      tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω f₁ v τ = true := by
  intro key
  induction key using WellFounded.induction (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel)).wf with
  | h key ih =>
    intro f₁ f₂ v τ hkey hle h
    subst hkey
    cases f₁ with
    | zero => rw [tebNoSliceAsArrayFn.eq_def]
    | succ f₁' =>
      cases f₂ with
      | zero => omega
      | succ f₂' =>
        have ihSub : ∀ (v' : SymVal) (τ' : SymTy),
            Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (f₁' + 1, sizeOf v', sizeOf τ') (f₁' + 1, sizeOf v, sizeOf τ) →
            tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω (f₂' + 1) v' τ' = true →
            tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω (f₁' + 1) v' τ' = true :=
          fun v' τ' hlex h' => ih (f₁' + 1, sizeOf v', sizeOf τ') hlex (f₁' + 1) (f₂' + 1) v' τ' rfl hle h'
        have ihFuel : ∀ (v' : SymVal) (τ' : SymTy),
            tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω f₂' v' τ' = true →
            tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω f₁' v' τ' = true :=
          fun v' τ' h' => ih (f₁', sizeOf v', sizeOf τ') (.left _ _ (Nat.lt_succ_self _))
            f₁' f₂' v' τ' rfl (Nat.le_of_succ_le_succ hle) h'
        cases τ with
        | pattern base pat =>
          cases v <;> rw [tebNoSliceAsArrayFn.eq_def] at h ⊢ <;> dsimp only at h ⊢ <;>
            exact ihSub _ _ (.right _ (.right _ (by simp +arith))) h
        | scalar _ | never | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ =>
          cases v with
          | sym _ ty | symB _ ty => cases ty <;> rw [tebNoSliceAsArrayFn.eq_def] at h ⊢
          | loanShr _ _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; exact ihSub _ _ (.right _ (.left _ _ (by simp +arith))) h
          | _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; (try exact h)
        | box innerTy =>
          cases v with
          | sym _ ty | symB _ ty => cases ty <;> rw [tebNoSliceAsArrayFn.eq_def] at h ⊢
          | loanShr _ _ | box _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; exact ihSub _ _ (.right _ (.left _ _ (by simp +arith))) h
          | _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; (try exact h)
        | ref ρ innerTy rk =>
          cases rk with
          | Shared =>
            cases v with
            | sym _ ty | symB _ ty => cases ty <;> rw [tebNoSliceAsArrayFn.eq_def] at h ⊢
            | loanShr _ _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; exact ihSub _ _ (.right _ (.left _ _ (by simp +arith))) h
            | borrowShr ℓ _ =>
              rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; dsimp only at h ⊢
              cases hf : findLoanShr? Ω ℓ with
              | none => rfl
              | some t_loan =>
                rw [hf] at h; dsimp only at h ⊢
                cases ht : t_loan.isHoleTarget with
                | false => rfl
                | true =>
                  rw [ht] at h
                  cases hr : t_loan.read? Ω with
                  | none => rfl
                  | some vr =>
                    rw [hr] at h
                    cases vr with
                    | loanShr ℓ' snap =>
                      dsimp only at h ⊢
                      cases heq : (ℓ' == ℓ) with
                      | false => rfl
                      | true =>
                        rw [heq] at h; simp only [↓reduceIte] at h ⊢
                        exact ihFuel snap innerTy h
                    | _ => rfl
            | _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; (try exact h)
          | Mut =>
            cases v with
            | sym _ ty | symB _ ty => cases ty <;> rw [tebNoSliceAsArrayFn.eq_def] at h ⊢
            | loanShr _ _ | borrowMut _ _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; exact ihSub _ _ (.right _ (.left _ _ (by simp +arith))) h
            | borrowRes ℓ _ =>
              rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; dsimp only at h ⊢
              cases hf : findLoanShr? Ω ℓ with
              | none => rfl
              | some t_loan =>
                rw [hf] at h; dsimp only at h ⊢
                cases ht : t_loan.isHoleTarget with
                | false => rfl
                | true =>
                  rw [ht] at h
                  cases hr : t_loan.read? Ω with
                  | none => rfl
                  | some vr =>
                    rw [hr] at h
                    cases vr with
                    | loanShr ℓ' snap =>
                      dsimp only at h ⊢
                      cases heq : (ℓ' == ℓ) with
                      | false => rfl
                      | true =>
                        rw [heq] at h; simp only [↓reduceIte] at h ⊢
                        exact ihFuel snap innerTy h
                    | _ => rfl
            | _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; (try exact h)
        | array elemTy' len =>
          cases v with
          | loanShr _ _ =>
            rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; exact ihSub _ _ (.right _ (.left _ _ (by simp +arith))) h
          | array _ es | slice _ es =>
            rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; dsimp only at h ⊢
            rw [tebNoSliceAsArrayListFn_eq] at h ⊢
            rw [List.all_eq_true] at h ⊢
            intro e he
            have hlt : sizeOf e < sizeOf es := list_mem_sizeOf_lt he
            exact ihSub e elemTy' (.right _ (.left _ _ (by simp +arith; omega))) (h e he)
          | sym _ ty | symB _ ty =>
            cases ty with
            | slice _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; exact h
            | _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢
          | _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; (try exact h)
        | slice elemTy' =>
          cases v with
          | loanShr _ _ =>
            rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; exact ihSub _ _ (.right _ (.left _ _ (by simp +arith))) h
          | array _ es | slice _ es =>
            rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; dsimp only at h ⊢
            rw [tebNoSliceAsArrayListFn_eq] at h ⊢
            rw [List.all_eq_true] at h ⊢
            intro e he
            have hlt : sizeOf e < sizeOf es := list_mem_sizeOf_lt he
            exact ihSub e elemTy' (.right _ (.left _ _ (by simp +arith; omega))) (h e he)
          | sym _ ty | symB _ ty =>
            cases ty <;> rw [tebNoSliceAsArrayFn.eq_def] at h ⊢
          | _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; (try exact h)
        | tuple τs =>
          cases v with
          | loanShr _ _ =>
            rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; exact ihSub _ _ (.right _ (.left _ _ (by simp +arith))) h
          | tuple vs =>
            rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; dsimp only at h ⊢
            rw [tebNoSliceAsArrayTupleFn_eq] at h ⊢
            rw [List.all_eq_true] at h ⊢
            intro ⟨e, t⟩ hp
            have hlt : sizeOf e < sizeOf vs := list_mem_sizeOf_lt (List.of_mem_zip hp).1
            exact ihSub e t (.right _ (.left _ _ (by simp +arith; omega))) (h (e, t) hp)
          | sym _ ty | symB _ ty =>
            cases ty <;> rw [tebNoSliceAsArrayFn.eq_def] at h ⊢
          | _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; (try exact h)
        | adt id rs ts cs trs =>
          cases v with
          | loanShr _ _ =>
            rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; exact ihSub _ _ (.right _ (.left _ _ (by simp +arith))) h
          | tuple vs =>
            rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; dsimp only at h ⊢
            cases hst : structAdtFields? krate opaqueAdts id rs ts cs trs aliasFuel with
            | none => rfl
            | some p =>
              rw [hst] at h
              rcases p with ⟨var?, fts⟩
              cases var? with
              | some _ => rfl
              | none =>
                dsimp only at h ⊢
                rw [tebNoSliceAsArrayTupleFn_eq] at h ⊢
                rw [List.all_eq_true] at h ⊢
                intro ⟨e, t⟩ hp
                have hlt : sizeOf e < sizeOf vs := list_mem_sizeOf_lt (List.of_mem_zip hp).1
                exact ihSub e t (.right _ (.left _ _ (by simp +arith; omega))) (h (e, t) hp)
          | variant id' vid disc vs =>
            rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; dsimp only at h ⊢
            cases hid : (id' == id) with
            | false => rfl
            | true =>
              rw [hid] at h
              cases hed : enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) aliasFuel with
              | none => rfl
              | some p =>
                rw [hed] at h; simp only [↓reduceIte] at h ⊢
                rcases p with ⟨_, fts⟩
                rw [tebNoSliceAsArrayTupleFn_eq] at h ⊢
                rw [List.all_eq_true] at h ⊢
                intro ⟨e, t⟩ hp
                have hlt : sizeOf e < sizeOf vs := list_mem_sizeOf_lt (List.of_mem_zip hp).1
                exact ihSub e t (.right _ (.left _ _ (by simp +arith; omega))) (h (e, t) hp)
          | sym _ ty | symB _ ty =>
            cases ty <;> rw [tebNoSliceAsArrayFn.eq_def] at h ⊢
          | _ => rw [tebNoSliceAsArrayFn.eq_def] at h ⊢; (try exact h)

theorem tebNoSliceAsArrayFn_mono {krate : Crate} {opaqueAdts : List TypeDeclId}
    {aliasFuel : Nat} {Ω : SymState}
    (f₁ f₂ : Nat) (v : SymVal) (τ : SymTy)
    (hle : f₁ ≤ f₂)
    (h : tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω f₂ v τ = true) :
    tebNoSliceAsArrayFn krate opaqueAdts aliasFuel Ω f₁ v τ = true :=
  tebNoSliceAsArrayFn_mono_aux (f₁, sizeOf v, sizeOf τ) f₁ f₂ v τ rfl hle h

theorem evalSymValFn?_congr {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    {Γ₁ Γ₂ : SymValEnv ctx}
    (hΩ : ∀ σ τ', tebStateHasTypedSym Ω σ τ' = true → Γ₁ σ τ' = Γ₂ σ τ') :
    ∀ (fuel : Nat) (v : SymVal) (τ : SymTy),
      tebNoSliceAsArrayFn krate opaqueAdts ctx.aliasFuel Ω fuel v τ = true →
      (∀ σ τ', tebValHasTypedSym σ τ' v = true → Γ₁ σ τ' = Γ₂ σ τ') →
      evalSymValFn? krate opaqueAdts ctx Ω Γ₁ fuel v τ =
        evalSymValFn? krate opaqueAdts ctx Ω Γ₂ fuel v τ
  | 0, _, _, _, _ => rfl
  | fuel' + 1, v, τ, hnosa, hv => by
    have ihVal : ∀ (v' : SymVal) (τ' : SymTy),
        tebNoSliceAsArrayFn krate opaqueAdts ctx.aliasFuel Ω (fuel' + 1) v' τ' = true →
        (∀ σ τ₀, tebValHasTypedSym σ τ₀ v' = true → Γ₁ σ τ₀ = Γ₂ σ τ₀) →
        evalSymValFn? krate opaqueAdts ctx Ω Γ₁ fuel' v' τ' =
          evalSymValFn? krate opaqueAdts ctx Ω Γ₂ fuel' v' τ' :=
      fun v' τ' hn hv' => evalSymValFn?_congr ctx Ω hΩ fuel' v' τ'
        (tebNoSliceAsArrayFn_mono fuel' (fuel' + 1) v' τ' (Nat.le_succ _) hn) hv'
    have ihValF : ∀ (v' : SymVal) (τ' : SymTy),
        tebNoSliceAsArrayFn krate opaqueAdts ctx.aliasFuel Ω fuel' v' τ' = true →
        (∀ σ τ₀, tebValHasTypedSym σ τ₀ v' = true → Γ₁ σ τ₀ = Γ₂ σ τ₀) →
        evalSymValFn? krate opaqueAdts ctx Ω Γ₁ fuel' v' τ' =
          evalSymValFn? krate opaqueAdts ctx Ω Γ₂ fuel' v' τ' :=
      fun v' τ' hn hv' => evalSymValFn?_congr ctx Ω hΩ fuel' v' τ' hn hv'
    have ihList : ∀ (vs : List SymVal) (elemTy : SymTy),
        vs.all (fun x => tebNoSliceAsArrayFn krate opaqueAdts ctx.aliasFuel Ω (fuel' + 1) x elemTy) = true →
        (∀ f ∈ vs, ∀ σ τ₀, tebValHasTypedSym σ τ₀ f = true → Γ₁ σ τ₀ = Γ₂ σ τ₀) →
        evalSymValListWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ₁ fuel') vs elemTy =
          evalSymValListWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ₂ fuel') vs elemTy := by
      intro vs elemTy hna hvs
      induction vs with
      | nil => rfl
      | cons x xs ihxs =>
        simp only [List.all_cons, Bool.and_eq_true] at hna
        simp only [evalSymValListWith?]
        rw [ihVal x elemTy hna.1 (hvs x (.head _)), ihxs hna.2 (fun y hy => hvs y (.tail _ hy))]
    have ihTup : ∀ (vs : List SymVal) (τs : List SymTy),
        (vs.zip τs).all (fun p => tebNoSliceAsArrayFn krate opaqueAdts ctx.aliasFuel Ω (fuel' + 1) p.1 p.2) = true →
        (∀ f ∈ vs, ∀ σ τ₀, tebValHasTypedSym σ τ₀ f = true → Γ₁ σ τ₀ = Γ₂ σ τ₀) →
        evalSymValTupleWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ₁ fuel') vs τs =
          evalSymValTupleWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ₂ fuel') vs τs := by
      intro vs
      induction vs with
      | nil => intro τs _ _; cases τs <;> rfl
      | cons x xs ihxs =>
        intro τs hna hvs
        cases τs with
        | nil => simp only [evalSymValTupleWith?]
        | cons t ts =>
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hna
          cases xs <;> cases ts <;> simp only [evalSymValTupleWith?]
          · exact ihVal x t hna.1 (hvs x (.head _))
          · rw [ihVal x t hna.1 (hvs x (.head _)), ihxs _ hna.2 (fun y hy => hvs y (.tail _ hy))]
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
               if ℓ' == ℓ then tebNoSliceAsArrayFn krate opaqueAdts ctx.aliasFuel Ω fuel' snap innerTy else true
             | _ => true
           else true
         | none => true) = true →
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
      intro ℓ innerTy ρ rk hn
      cases hf : findLoanShr? Ω ℓ
      · rfl
      · rename_i t_loan
        simp only [hf] at hn
        dsimp only at hn ⊢
        cases ht : t_loan.isHoleTarget
        · rfl
        · simp only [ht, ↓reduceIte] at hn
          cases hr : t_loan.read? Ω
          · rfl
          · rename_i v_r
            cases v_r <;> try rfl
            rename_i ℓ' snap
            simp only [hr] at hn
            dsimp only at hn ⊢
            cases heq : (ℓ' == ℓ)
            · rfl
            · simp only [heq, ↓reduceIte] at hn ⊢
              congr 1; apply ihValF _ _ hn
              intro σ τ₀ hs
              exact hΩ σ τ₀ (tebReadTarget_read?_hasTypedSym ht hr (by simpa [tebValHasTypedSym] using hs))
    cases τ with
    | pattern base pat =>
      cases v with
      | sym _ _ | symB _ _ | loanShr _ _ => rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]
      | _ =>
        rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
        exact congrArg _ (ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) hv)
    | scalar st =>
      cases st with
      | Bool | Char | Float =>
        cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
          (first
            | rfl
            | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
            | exact ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
                (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h)))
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
            exact ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
              (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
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
            exact ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
              (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
          | _ => rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]
    | never | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ =>
      cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
        (first
          | rfl
          | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
          | exact ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
              (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h)))
    | box innerTy =>
      cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
        (first
          | rfl
          | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
          | exact congrArg _ (ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
              (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h)))
          | exact ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
              (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h)))
    | ref ρ innerTy rk =>
      cases rk with
      | Shared =>
        cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
          (first
            | rfl
            | (split <;> first
                | rfl
                | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym]))
                | exact hshr _ innerTy ρ .Shared (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa))
            | exact ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
                (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h)))
      | Mut =>
        cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
          (first
            | rfl
            | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
            | exact congrArg _ (ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
                (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h)))
            | exact ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
                (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
            | exact hshr _ innerTy ρ .Mut (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa))
    | array elemTy' len =>
      cases v with
      | sym σ ty | symB σ ty =>
        cases ty with
        | slice _ => rw [tebNoSliceAsArrayFn.eq_def] at hnosa; cases hnosa
        | _ =>
          rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
          split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym]))
      | loanShr _ _ =>
        rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
        exact ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
          (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
      | array _ es =>
        rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
        split <;> try rfl
        congr 1; apply ihList _ _
        · rw [tebNoSliceAsArrayFn.eq_def] at hnosa; simpa [tebNoSliceAsArrayListFn_eq] using hnosa
        · exact fun f hf => hmem hf (.inr (.inr (.inl ⟨_, rfl⟩)))
      | slice _ es =>
        rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
        split <;> try rfl
        congr 1; apply ihList _ _
        · rw [tebNoSliceAsArrayFn.eq_def] at hnosa; simpa [tebNoSliceAsArrayListFn_eq] using hnosa
        · exact fun f hf => hmem hf (.inr (.inr (.inr ⟨_, rfl⟩)))
      | _ => rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]
    | slice elemTy' =>
      cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
        (first
          | rfl
          | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
          | exact ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
              (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
          | (split
             · exact congrArg (Option.map _) (ihList _ _
                 (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; simpa [tebNoSliceAsArrayListFn_eq] using hnosa)
                 (fun f hf => hmem hf (.inr (.inr (.inl ⟨_, rfl⟩)))))
             · rfl)
          | (split
             · exact congrArg (Option.map _) (ihList _ _
                 (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; simpa [tebNoSliceAsArrayListFn_eq] using hnosa)
                 (fun f hf => hmem hf (.inr (.inr (.inr ⟨_, rfl⟩)))))
             · rfl))
    | tuple τs =>
      cases v <;> rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def] <;> dsimp only <;>
        (first
          | rfl
          | (split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym])))
          | exact ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
              (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
          | (congr 1; exact ihTup _ _
              (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; simpa [tebNoSliceAsArrayTupleFn_eq] using hnosa)
              (fun f hf => hmem hf (.inl rfl))))
    | adt id rs ts cs trs =>
      cases v with
      | sym _ _ | symB _ _ =>
        rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
        split <;> first | rfl | exact congrArg _ (hv _ _ (by simp [tebValHasTypedSym]))
      | loanShr _ _ =>
        rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
        exact ihVal _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa)
          (fun σ τ₀ h => hv σ τ₀ (by simpa [tebValHasTypedSym] using h))
      | tuple vs =>
        rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
        cases hst : structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel with
        | none => rfl
        | some p =>
          rcases p with ⟨var?, fts⟩
          cases var? with
          | some _ => rfl
          | none =>
            dsimp only
            rw [ihTup _ _ (by
              rw [tebNoSliceAsArrayFn.eq_def] at hnosa; dsimp only at hnosa; rw [hst] at hnosa
              dsimp only at hnosa; rw [tebNoSliceAsArrayTupleFn_eq] at hnosa; exact hnosa)
              (fun f hf => hmem hf (.inl rfl))]
      | variant id' vid disc vs =>
        rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]; dsimp only
        by_cases hid : id' = id
        · subst hid
          simp only [↓reduceDIte]
          cases hed : enumAdtVariantFields? krate opaqueAdts id' rs ts cs trs vid (some disc) ctx.aliasFuel with
          | none => rfl
          | some p =>
            rcases p with ⟨vd, fts⟩; dsimp only
            rw [ihTup _ _ (by
              rw [tebNoSliceAsArrayFn.eq_def] at hnosa; dsimp only at hnosa
              simp only [beq_self_eq_true, ↓reduceIte, hed] at hnosa
              rw [tebNoSliceAsArrayTupleFn_eq] at hnosa; exact hnosa)
              (fun f hf => hmem hf (.inr (.inl ⟨_, _, _, rfl⟩)))]
        · simp only [hid, ↓reduceDIte]
      | _ => rw [evalSymValFn?.eq_def, evalSymValFn?.eq_def]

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
      tebNoSliceAsArrayFn krate opaqueAdts ctx.aliasFuel Ω fuel v τ = true →
      evalSymValFn? krate opaqueAdts ctx Ω Γ fuel v τ = some a →
      ∀ σ τ', tebValHasTypedSym σ τ' v = true → (Γ σ τ').isSome = true := by
  intro fuel
  induction fuel with
  | zero => intro v τ a _ h; rw [evalSymValFn?.eq_def] at h; cases h
  | succ fuel' ih =>
    have ih' : ∀ v' τ' a',
        tebNoSliceAsArrayFn krate opaqueAdts ctx.aliasFuel Ω (fuel' + 1) v' τ' = true →
        evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' v' τ' = some a' →
        ∀ σ τ', tebValHasTypedSym σ τ' v' = true → (Γ σ τ').isSome = true :=
      fun v' τ' a' hn he => ih v' τ' a' (tebNoSliceAsArrayFn_mono fuel' (fuel' + 1) v' τ' (Nat.le_succ _) hn) he
    have ihList : ∀ (vs : List SymVal) (elemTy : SymTy) (as' : List (ctx.carrier elemTy)),
        vs.all (fun x => tebNoSliceAsArrayFn krate opaqueAdts ctx.aliasFuel Ω (fuel' + 1) x elemTy) = true →
        evalSymValListWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') vs elemTy = some as' →
        ∀ f ∈ vs, ∀ σ τ', tebValHasTypedSym σ τ' f = true → (Γ σ τ').isSome = true := by
      intro vs elemTy as' hna hl f hf σ τ' hft
      induction vs generalizing as' with
      | nil => cases hf
      | cons x xs ihxs =>
        simp only [List.all_cons, Bool.and_eq_true] at hna
        dsimp only [evalSymValListWith?] at hl
        cases hx : evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' x elemTy <;> rw [hx] at hl <;> try contradiction
        cases hxs : evalSymValListWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') xs elemTy <;>
          rw [hxs] at hl <;> try contradiction
        rcases List.mem_cons.mp hf with hfx | htl
        · subst hfx; exact ih' f elemTy _ hna.1 hx σ τ' hft
        · exact ihxs _ hna.2 hxs htl
    have ihTup : ∀ (vs : List SymVal) (τs : List SymTy) (tup : rightProdType (τs.map ctx.carrier)),
        (vs.zip τs).all (fun p => tebNoSliceAsArrayFn krate opaqueAdts ctx.aliasFuel Ω (fuel' + 1) p.1 p.2) = true →
        evalSymValTupleWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel') vs τs = some tup →
        ∀ f ∈ vs, ∀ σ τ', tebValHasTypedSym σ τ' f = true → (Γ σ τ').isSome = true := by
      intro vs
      induction vs with
      | nil => intro τs tup _ _ f hf; cases hf
      | cons x xs ihxs =>
        intro τs tup hna ht f hf σ τ' hft
        cases τs with
        | nil => simp only [evalSymValTupleWith?] at ht; cases ht
        | cons t ts =>
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hna
          cases xs with
          | nil =>
            cases ts with
            | nil =>
              rcases List.mem_cons.mp hf with hfx | htl
              · subst hfx; exact ih' f t tup hna.1 ht σ τ' hft
              · cases htl
            | cons _ _ => simp only [evalSymValTupleWith?] at ht; cases ht
          | cons y ys =>
            cases ts with
            | nil => simp only [evalSymValTupleWith?] at ht; cases ht
            | cons t₂ ts' =>
              dsimp only [evalSymValTupleWith?] at ht
              cases hx : evalSymValFn? krate opaqueAdts ctx Ω Γ fuel' x t <;> rw [hx] at ht <;> try contradiction
              cases htl : evalSymValTupleWith? ctx (evalSymValFn? krate opaqueAdts ctx Ω Γ fuel')
                  (y :: ys) (t₂ :: ts') <;> rw [htl] at ht <;> try contradiction
              rcases List.mem_cons.mp hf with hfx | hmem
              · subst hfx; exact ih' f t _ hna.1 hx σ τ' hft
              · exact ihxs (t₂ :: ts') _ hna.2 htl f hmem σ τ' hft
    have hsymLeaf : ∀ (σ₀ : SymId) (ty₀ τ : SymTy) (a : ctx.carrier τ),
        (if h : ty₀.eqUpToErasedRegions τ = true then Option.map (cast (ctx.carrier_eq_of_eraseSlotTy_eq (eqUpToErasedRegions_imp_eraseSlotTy_eq h))) (Γ σ₀ ty₀) else none) = some a →
        ∀ σ τ', (σ₀ == σ && ty₀ == τ') = true → (Γ σ τ').isSome = true := by
      intro σ₀ ty₀ τ a hs σ τ' hv
      simp only [Bool.and_eq_true, beq_iff_eq] at hv; rcases hv with ⟨rfl, rfl⟩
      split at hs <;> try cases hs
      rw [Option.map_eq_some_iff] at hs; rcases hs with ⟨a', ha', _⟩; simp [ha']
    intro v τ a hnosa h σ τ' hv
    cases τ with
    | pattern base pat =>
      cases v with
      | sym _ _ | symB _ _ | loanShr _ _ => rw [evalSymValFn?.eq_def] at h; cases h
      | _ =>
        rw [evalSymValFn?.eq_def] at h; dsimp only at h
        rw [Option.map_eq_some_iff] at h; rcases h with ⟨a', ha', _⟩
        exact ih' _ _ a' (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) ha' σ τ' hv
    | scalar st =>
      cases st with
      | Bool | Char | Float =>
        cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
        all_goals (first
          | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
          | exact ih' _ _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) h σ τ'
              (by simpa [tebValHasTypedSym] using hv)
          | simp [tebValHasTypedSym] at hv)
      | Integer it' =>
        cases it' <;> cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
        all_goals (first
          | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
          | exact ih' _ _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) h σ τ'
              (by simpa [tebValHasTypedSym] using hv)
          | simp [tebValHasTypedSym] at hv)
    | never | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | traitType _ _ =>
      cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (first
        | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
        | exact ih' _ _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) h σ τ'
            (by simpa [tebValHasTypedSym] using hv)
        | simp [tebValHasTypedSym] at hv)
    | box innerTy =>
      cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (first
        | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
        | (rw [Option.map_eq_some_iff] at h; rcases h with ⟨a', ha', _⟩;
            exact ih' _ _ a' (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) ha' σ τ'
              (by simpa [tebValHasTypedSym] using hv))
        | exact ih' _ _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) h σ τ'
            (by simpa [tebValHasTypedSym] using hv))
    | ref ρ innerTy rk =>
      cases rk <;> cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (first
        | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
        | (rw [Option.map_eq_some_iff] at h; rcases h with ⟨a', ha', _⟩;
            exact ih' _ _ a' (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) ha' σ τ'
              (by simpa [tebValHasTypedSym] using hv))
        | exact ih' _ _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) h σ τ'
            (by simpa [tebValHasTypedSym] using hv)
        | simp [tebValHasTypedSym] at hv)
    | array elemTy' len =>
      cases v with
      | sym σ₀ ty₀ | symB σ₀ ty₀ =>
        cases ty₀ with
        | slice _ => rw [tebNoSliceAsArrayFn.eq_def] at hnosa; cases hnosa
        | _ =>
          rw [evalSymValFn?.eq_def] at h; dsimp only at h
          simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv
      | loanShr _ _ =>
        rw [evalSymValFn?.eq_def] at h; dsimp only at h
        exact ih' _ _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) h σ τ'
          (by simpa [tebValHasTypedSym] using hv)
      | array _ es | slice _ es =>
        rw [evalSymValFn?.eq_def] at h; dsimp only at h
        split at h <;> try cases h
        rw [Option.map_eq_some_iff] at h; rcases h with ⟨as', has', _⟩
        simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
        rcases hv with ⟨f, hf, hft⟩
        exact ihList _ _ as' (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; simpa [tebNoSliceAsArrayListFn_eq] using hnosa)
          has' f hf σ τ' hft
      | _ => rw [evalSymValFn?.eq_def] at h; dsimp only at h; cases h
    | slice elemTy' =>
      cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (first
        | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
        | exact ih' _ _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) h σ τ'
            (by simpa [tebValHasTypedSym] using hv)
        | ((try (split at h <;> try cases h))
           rw [Option.map_eq_some_iff] at h; rcases h with ⟨as', has', _⟩
           simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
           rcases hv with ⟨f, hf, hft⟩
           exact ihList _ _ as' (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; simpa [tebNoSliceAsArrayListFn_eq] using hnosa)
             has' f hf σ τ' hft))
    | tuple τs =>
      cases v <;> rw [evalSymValFn?.eq_def] at h <;> dsimp only at h <;> try cases h
      all_goals (first
        | (simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv)
        | exact ih' _ _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) h σ τ'
            (by simpa [tebValHasTypedSym] using hv)
        | (rw [Option.map_eq_some_iff] at h; rcases h with ⟨tup, htup, _⟩
           simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
           rcases hv with ⟨f, hf, hft⟩
           exact ihTup _ _ tup (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; simpa [tebNoSliceAsArrayTupleFn_eq] using hnosa)
             htup f hf σ τ' hft))
    | adt id rs ts cs trs =>
      cases v with
      | sym _ _ | symB _ _ =>
        rw [evalSymValFn?.eq_def] at h; dsimp only at h
        simp only [tebValHasTypedSym] at hv; exact hsymLeaf _ _ _ _ h σ τ' hv
      | loanShr _ _ =>
        rw [evalSymValFn?.eq_def] at h; dsimp only at h
        exact ih' _ _ _ (by rw [tebNoSliceAsArrayFn.eq_def] at hnosa; exact hnosa) h σ τ'
          (by simpa [tebValHasTypedSym] using hv)
      | tuple vs =>
        rw [evalSymValFn?.eq_def] at h; dsimp only at h
        cases hst : structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel with
        | none => rw [hst] at h; cases h
        | some p =>
          rcases p with ⟨var?, fts⟩
          cases var? with
          | some _ => rw [hst] at h; cases h
          | none =>
            rw [hst] at h; dsimp only at h
            simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨tup, htup, _⟩
            simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
            rcases hv with ⟨f, hf, hft⟩
            rw [tebNoSliceAsArrayFn.eq_def] at hnosa; dsimp only at hnosa; rw [hst] at hnosa
            dsimp only at hnosa; rw [tebNoSliceAsArrayTupleFn_eq] at hnosa
            exact ihTup _ _ tup hnosa htup f hf σ τ' hft
      | variant id' vid disc vs =>
        rw [evalSymValFn?.eq_def] at h; dsimp only at h
        by_cases hid : id' = id
        · subst hid; simp only [↓reduceDIte] at h
          cases hed : enumAdtVariantFields? krate opaqueAdts id' rs ts cs trs vid (some disc) ctx.aliasFuel with
          | none => rw [hed] at h; cases h
          | some p =>
            rcases p with ⟨vd, fts⟩; rw [hed] at h; dsimp only at h
            simp only [Option.bind_eq_some_iff] at h; rcases h with ⟨tup, htup, _⟩
            simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
            rcases hv with ⟨f, hf, hft⟩
            rw [tebNoSliceAsArrayFn.eq_def] at hnosa; dsimp only at hnosa
            simp only [beq_self_eq_true, ↓reduceIte, hed] at hnosa
            rw [tebNoSliceAsArrayTupleFn_eq] at hnosa
            exact ihTup _ _ tup hnosa htup f hf σ τ' hft
        · simp [hid] at h
      | _ => rw [evalSymValFn?.eq_def] at h; dsimp only at h; cases h

theorem tebApplyCopyUpd_lt_eq {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (y : SymVal) (n₀ n₁ : SymId) (y' : SymVal) (nsy : List SymId) (E : SymValEnv ctx),
      dagPrep_refreshCopyVal? n₀ y = some (y', nsy, n₁) →
      ∀ s t, s < n₀ → tebApplyCopyUpd ctx n₀ y E s t = E s t := by
  intro y
  induction y using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | borrowShr _ _ | borrowFake _ =>
    intro _ _ _ _ _ _ _ _ _; rfl
  | sym s₀ t₀ =>
    intro n₀ n₁ y' nsy E hry s t hlt
    dsimp only [tebApplyCopyUpd]
    have hne : (s == n₀) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
    simp [hne]
  | tuple ys ihy | variant _ _ _ ys ihy | array _ ys ihy =>
    have auxL : ∀ (zs zs' : List SymVal) (m₀ m₁ : SymId) (nsz : List SymId) (F : SymValEnv ctx),
        dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? m₀ zs = some (zs', nsz, m₁) →
        (∀ z ∈ zs, ∀ n₀ n₁ y' nsy E, dagPrep_refreshCopyVal? n₀ z = some (y', nsy, n₁) →
          ∀ s t, s < n₀ → tebApplyCopyUpd ctx n₀ z E s t = E s t) →
        ∀ s t, s < m₀ → tebApplyCopyUpd.tebApplyCopyUpdList ctx m₀ zs F s t = F s t := by
      intro zs; induction zs with
      | nil => intro _ _ _ _ _ _ _ _ _ _; rfl
      | cons z zs ihzs =>
        intro zs' m₀ m₁ nsz F hrz ihz s t hlt
        dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at hrz
        cases hz1 : dagPrep_refreshCopyVal? m₀ z with
        | none => rw [hz1] at hrz; cases hrz
        | some p1 =>
          rcases p1 with ⟨z', _, m_mid⟩; rw [hz1] at hrz; dsimp only at hrz
          rw [Option.map_eq_some_iff] at hrz; rcases hrz with ⟨⟨zs'', nsz2, m₂⟩, hztl, _, _, rfl⟩
          have hle : m₀ ≤ m_mid :=
            (tebRefreshCopyVal?_spec ctx z z' m₀ m_mid _ (Ω := SymState.empty) (fun σ _ h => by
              simp [SymState.empty, SymState.containsSym, SymState.getLocal?, SymState.getAnon?] at h) hz1).1
          dsimp only [tebApplyCopyUpd.tebApplyCopyUpdList]; rw [hz1]
          rw [ihzs zs'' m_mid m₂ nsz2 (tebApplyCopyUpd ctx m₀ z F) hztl (fun w hw => ihz w (.tail _ hw)) s t
              (Nat.lt_of_lt_of_le hlt hle)]
          exact ihz z (.head _) m₀ m_mid z' _ F hz1 s t hlt
    all_goals
      intro n₀ n₁ y' nsy E hry s t hlt
      dsimp only [dagPrep_refreshCopyVal?] at hry
      rw [Option.map_eq_some_iff] at hry; rcases hry with ⟨⟨ys', nsy', na⟩, hys, _⟩
      exact auxL ys ys' n₀ na nsy' E hys ihy s t hlt
  | _ => intro n₀ _ _ _ _ h; simp [dagPrep_refreshCopyVal?] at h

theorem tebApplyCopyUpd_pres {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (y : SymVal) (n₀ n₁ : SymId) (y' : SymVal) (nsy : List SymId) (E₁ E₂ : SymValEnv ctx),
      dagPrep_refreshCopyVal? n₀ y = some (y', nsy, n₁) →
      ∀ s t, s < n₀ → E₁ s t = E₂ s t ∧ (E₁ s t).isSome = true →
        tebApplyCopyUpd ctx n₀ y E₁ s t = tebApplyCopyUpd ctx n₀ y E₂ s t ∧
        (tebApplyCopyUpd ctx n₀ y E₁ s t).isSome = true := by
  intro y n₀ n₁ y' nsy E₁ E₂ hry s t hlt hst
  rw [tebApplyCopyUpd_lt_eq ctx y n₀ n₁ y' nsy E₁ hry s t hlt,
      tebApplyCopyUpd_lt_eq ctx y n₀ n₁ y' nsy E₂ hry s t hlt]
  exact hst

theorem tebRefreshCopyVal?_syms_bound :
    ∀ (v v' : SymVal) (nextSym nextSym' : SymId) (ns : List SymId),
      dagPrep_refreshCopyVal? nextSym v = some (v', ns, nextSym') →
      nextSym ≤ nextSym' ∧
      (∀ σ τ, tebValHasTypedSym σ τ v' = true → nextSym ≤ σ ∧ σ < nextSym') := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | borrowShr _ _ | borrowFake _ =>
    intro v' ns₀ ns₁ ns hr
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, fun σ τ h => by simp [tebValHasTypedSym] at h⟩
  | sym σ₀ τ₀ =>
    intro v' ns₀ ns₁ ns hr
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl, rfl⟩
    refine ⟨Nat.le_succ _, fun σ τ h => ?_⟩
    simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih =>
    have auxL : ∀ (xs xs' : List SymVal) (ns₀ ns₁ : SymId) (ns : List SymId),
        (∀ x ∈ xs, ∀ v' n₀ n₁ ns',
          dagPrep_refreshCopyVal? n₀ x = some (v', ns', n₁) →
          n₀ ≤ n₁ ∧ (∀ σ τ, tebValHasTypedSym σ τ v' = true → n₀ ≤ σ ∧ σ < n₁)) →
        dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? ns₀ xs = some (xs', ns, ns₁) →
        ns₀ ≤ ns₁ ∧ ∀ x' ∈ xs', ∀ σ τ, tebValHasTypedSym σ τ x' = true → ns₀ ≤ σ ∧ σ < ns₁ := by
      intro xs; induction xs with
      | nil =>
        intro xs' ns₀ ns₁ ns _ hr
        simp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?, Option.some.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl⟩
        exact ⟨Nat.le_refl _, fun _ hm => by cases hm⟩
      | cons x xs ihxs =>
        intro xs' ns₀ ns₁ ns ihx hr
        dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at hr
        cases hx : dagPrep_refreshCopyVal? ns₀ x with
        | none => rw [hx] at hr; cases hr
        | some p1 =>
          rcases p1 with ⟨x', _, n₁⟩; rw [hx] at hr; dsimp only at hr
          rw [Option.map_eq_some_iff] at hr
          rcases hr with ⟨⟨xs'', ns₂x, n₂⟩, htl, rfl, rfl, rfl⟩
          have b1 := ihx x (.head _) x' ns₀ n₁ _ hx
          have b2 := ihxs xs'' n₁ n₂ ns₂x (fun y hy => ihx y (.tail _ hy)) htl
          refine ⟨Nat.le_trans b1.1 b2.1, fun w hw σ τ hwt => ?_⟩
          rcases List.mem_cons.mp hw with rfl | htlw
          · exact ⟨(b1.2 σ τ hwt).1, Nat.lt_of_lt_of_le (b1.2 σ τ hwt).2 b2.1⟩
          · exact ⟨Nat.le_trans b1.1 (b2.2 w htlw σ τ hwt).1, (b2.2 w htlw σ τ hwt).2⟩
    all_goals
      intro v' ns₀ ns₁ ns hr
      dsimp only [dagPrep_refreshCopyVal?] at hr
      rw [Option.map_eq_some_iff] at hr
      rcases hr with ⟨⟨fs', nsa, na⟩, hlist, rfl, rfl, rfl⟩
      have b := auxL fs fs' ns₀ na nsa ih hlist
      refine ⟨b.1, fun σ τ h => ?_⟩
      simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
      rcases h with ⟨w, hw, hwt⟩
      exact b.2 w hw σ τ hwt
  | _ =>
    intro _ _ _ _ hr; simp [dagPrep_refreshCopyVal?] at hr

theorem tebApplyCopyUpd_agree {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (v : SymVal) (P : SymId → SymTy → Prop) {Γ₁ Γ₂ : SymValEnv ctx}
      (_hP : EnvValsAgreePred P Γ₁ Γ₂)
      (v' : SymVal) (nextSym nextSym' : SymId) (ns : List SymId),
      (∀ σ τ, P σ τ → σ < nextSym) →
      (∀ σ τ, tebValHasTypedSym σ τ v = true → σ < nextSym) →
      dagPrep_refreshCopyVal? nextSym v = some (v', ns, nextSym') →
      (∀ σ τ, tebValHasTypedSym σ τ v = true → Γ₁ σ τ = Γ₂ σ τ ∧ (Γ₁ σ τ).isSome = true) →
      EnvValsAgreePred (fun σ τ => P σ τ ∨ tebValHasTypedSym σ τ v' = true)
        (tebApplyCopyUpd ctx nextSym v Γ₁) (tebApplyCopyUpd ctx nextSym v Γ₂) := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | borrowShr _ _ | borrowFake _ =>
    intro P Γ₁ Γ₂ hP v' ns₀ ns₁ ns _ _ hr _ σ τ hmem
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl, rfl⟩
    rcases hmem with h0 | h1
    · exact hP σ τ h0
    · simp [tebValHasTypedSym] at h1
  | sym σ₀ τ₀ =>
    intro P Γ₁ Γ₂ hP v' ns₀ ns₁ ns hPfr _ hr hv
    simp only [dagPrep_refreshCopyVal?, Option.some.injEq, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl, rfl⟩
    intro σ τ hmem
    rcases hmem with h0 | h1
    · have hlt := hPfr σ τ h0
      rw [tebApplyCopyUpd_lt_eq ctx (.sym σ₀ τ₀) ns₀ (ns₀ + 1) (.sym ns₀ τ₀) [ns₀] Γ₁ rfl σ τ hlt,
          tebApplyCopyUpd_lt_eq ctx (.sym σ₀ τ₀) ns₀ (ns₀ + 1) (.sym ns₀ τ₀) [ns₀] Γ₂ rfl σ τ hlt]
      exact hP σ τ h0
    · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      dsimp only [tebApplyCopyUpd]
      simp only [SymValEnv.aliasSymTyped_sym, beq_self_eq_true, ↓reduceIte]
      split
      · exact (hv σ₀ τ₀ (by simp [tebValHasTypedSym])).1
      · simp_all [SymTy.eqUpToErasedRegions]
  | tuple fs ih | variant tid vid disc fs ih | array elemTy fs ih =>
    have hL : ∀ (xs xs' : List SymVal) (ns₀ ns₁ : SymId) (ns : List SymId)
        (P₀ : SymId → SymTy → Prop) (G₁ G₂ : SymValEnv ctx),
        EnvValsAgreePred P₀ G₁ G₂ →
        (∀ σ τ, P₀ σ τ → σ < ns₀) →
        (∀ σ τ, (xs.any fun x => tebValHasTypedSym σ τ x) = true → σ < ns₀) →
        (∀ x ∈ xs, ∀ (P' : SymId → SymTy → Prop) (G₁' G₂' : SymValEnv ctx),
          EnvValsAgreePred P' G₁' G₂' →
          ∀ v' n₀ n₁ ns',
            (∀ σ τ, P' σ τ → σ < n₀) →
            (∀ σ τ, tebValHasTypedSym σ τ x = true → σ < n₀) →
            dagPrep_refreshCopyVal? n₀ x = some (v', ns', n₁) →
            (∀ σ τ, tebValHasTypedSym σ τ x = true → G₁' σ τ = G₂' σ τ ∧ (G₁' σ τ).isSome = true) →
            EnvValsAgreePred (fun σ τ => P' σ τ ∨ tebValHasTypedSym σ τ v' = true)
              (tebApplyCopyUpd ctx n₀ x G₁') (tebApplyCopyUpd ctx n₀ x G₂')) →
        dagPrep_refreshCopyVal?.dagPrep_refreshCopyList? ns₀ xs = some (xs', ns, ns₁) →
        (∀ σ τ, (xs.any fun x => tebValHasTypedSym σ τ x) = true → G₁ σ τ = G₂ σ τ ∧ (G₁ σ τ).isSome = true) →
        EnvValsAgreePred (fun σ τ => P₀ σ τ ∨ (xs'.any fun x' => tebValHasTypedSym σ τ x') = true)
          (tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ xs G₁)
          (tebApplyCopyUpd.tebApplyCopyUpdList ctx ns₀ xs G₂) := by
      intro xs
      induction xs with
      | nil =>
        intro xs' ns₀ ns₁ ns P₀ G₁ G₂ hP₀ _ _ _ hr _ σ τ hmem
        simp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?, Option.some.injEq, Prod.mk.injEq] at hr
        rcases hr with ⟨rfl, rfl, rfl⟩
        rcases hmem with h0 | h1
        · exact hP₀ σ τ h0
        · simp at h1
      | cons x xs ihxs =>
        intro xs' ns₀ ns₁ ns P₀ G₁ G₂ hP₀ hP₀fr hxsFr ihx hr hv
        dsimp only [dagPrep_refreshCopyVal?.dagPrep_refreshCopyList?] at hr
        cases hx : dagPrep_refreshCopyVal? ns₀ x with
        | none => rw [hx] at hr; cases hr
        | some p1 =>
          rcases p1 with ⟨x', ns₁x, n₁⟩; rw [hx] at hr; dsimp only at hr
          rw [Option.map_eq_some_iff] at hr
          rcases hr with ⟨⟨xs'', ns₂x, n₂⟩, htl, rfl, rfl, rfl⟩
          have hB1 := tebRefreshCopyVal?_syms_bound x x' ns₀ n₁ ns₁x hx
          have hP1 := ihx x (.head _) P₀ G₁ G₂ hP₀ x' ns₀ n₁ ns₁x hP₀fr
            (fun σ τ hxt => hxsFr σ τ (by simp [hxt])) hx
            (fun σ τ hxt => hv σ τ (by simp [hxt]))
          have hP1fr : ∀ σ τ, (P₀ σ τ ∨ tebValHasTypedSym σ τ x' = true) → σ < n₁ := by
            intro σ τ hmem
            rcases hmem with h0 | h1
            · exact Nat.lt_of_lt_of_le (hP₀fr σ τ h0) hB1.1
            · exact (hB1.2 σ τ h1).2
          have htlFr : ∀ σ τ, (xs.any fun y => tebValHasTypedSym σ τ y) = true → σ < n₁ :=
            fun σ τ hmem => Nat.lt_of_lt_of_le (hxsFr σ τ (by simp [hmem])) hB1.1
          have htlPres : ∀ σ τ, (xs.any fun y => tebValHasTypedSym σ τ y) = true →
              tebApplyCopyUpd ctx ns₀ x G₁ σ τ = tebApplyCopyUpd ctx ns₀ x G₂ σ τ ∧
              (tebApplyCopyUpd ctx ns₀ x G₁ σ τ).isSome = true := by
            intro σ τ hmem
            have hlt : σ < ns₀ := hxsFr σ τ (by simp [hmem])
            rw [tebApplyCopyUpd_lt_eq ctx x ns₀ n₁ x' ns₁x G₁ hx σ τ hlt,
                tebApplyCopyUpd_lt_eq ctx x ns₀ n₁ x' ns₁x G₂ hx σ τ hlt]
            exact hv σ τ (by simp [hmem])
          have hP2 := ihxs xs'' n₁ n₂ ns₂x (fun σ τ => P₀ σ τ ∨ tebValHasTypedSym σ τ x' = true)
            (tebApplyCopyUpd ctx ns₀ x G₁) (tebApplyCopyUpd ctx ns₀ x G₂)
            hP1 hP1fr htlFr (fun y hy => ihx y (.tail _ hy)) htl htlPres
          dsimp only [tebApplyCopyUpd.tebApplyCopyUpdList]; rw [hx]
          refine hP2.mono fun σ τ hmem => ?_
          rcases hmem with h0 | h1
          · exact .inl (.inl h0)
          · simp only [List.any_cons, Bool.or_eq_true] at h1
            rcases h1 with hhd | hrest
            · exact .inl (.inr hhd)
            · exact .inr hrest
    all_goals
      intro P Γ₁ Γ₂ hP v' ns₀ ns₁ ns hPfr hvFr hr hv
      dsimp only [dagPrep_refreshCopyVal?] at hr
      rw [Option.map_eq_some_iff] at hr
      rcases hr with ⟨⟨fs', nsa, na⟩, hlist, rfl, rfl, rfl⟩
      have hfsFr : ∀ σ τ, (fs.any fun f => tebValHasTypedSym σ τ f) = true → σ < ns₀ := by
        intro σ τ hf; apply hvFr σ τ
        simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases List.any_eq_true.mp hf with ⟨w, hw, hwt⟩
        exact ⟨w, hw, hwt⟩
      have hfv : ∀ σ τ, (fs.any fun f => tebValHasTypedSym σ τ f) = true → Γ₁ σ τ = Γ₂ σ τ ∧ (Γ₁ σ τ).isSome = true := by
        intro σ τ hf; apply hv σ τ
        simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
        rcases List.any_eq_true.mp hf with ⟨w, hw, hwt⟩
        exact ⟨w, hw, hwt⟩
      have hres := hL fs fs' ns₀ na nsa P Γ₁ Γ₂ hP hPfr hfsFr ih hlist hfv
      refine hres.mono fun σ τ hmem => ?_
      rcases hmem with h0 | h1
      · exact .inl h0
      · right
        simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h1
        rcases h1 with ⟨w, hw, hwt⟩
        exact List.any_eq_true.mpr ⟨w, hw, hwt⟩
  | _ =>
    intro P Γ₁ Γ₂ _ v' ns₀ ns₁ ns _ _ hr _
    simp [dagPrep_refreshCopyVal?] at hr

end EnvAgree

end Aeneas.Elab
