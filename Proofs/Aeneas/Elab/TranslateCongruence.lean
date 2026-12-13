import Proofs.Aeneas.Elab.TranslateEnvAgree

/-!
# Canonical `ITree` Packagers, Straight/Switch Synthesizer, & Kernel Canaries (`M75`)

Implements Part 2C, Part 2D, Section 3, and Section 4 of `M75` atop
`Proofs.Aeneas.Elab.TranslateEnvAgree`:

1. **Part 2C (`ITreeRel` & `EnvStateAgree` Congruence)**:
   - `ITreeRel` (`eq_of_eq`, `refl`, `mono`, `bind`, `loop`), `SymExitValRel`, `EnvStateAgreeP`,
     and `EnvStateAgree` congruence across all extractors (`Reorg`, `StateRel`,
     `Place`/`Operand`/`Rval`, `StraightStep`, `ShallowBoxDrop`, `ArmWithJoin`,
     `evalSymStmtsITree?`, and `evalFinalRetAndBacks`).
2. **Part 2D (Universal Packagers)**:
   - `canonicalPolyFnITreeModel`, `canonicalDropGlueModel`,
     `mkCanonicalBorrowChecksCharonGen`, and `mkCanonicalBorrowChecksDropGlue`.
3. **Section 3 — Computable Straight-Line, Call, & Switch `SymStmtCert` Synthesizer**:
   - `synthNonLoopStmtCert?` and `synthStraightBodyCert?` (parameterized by `synthBlock` for `M76`).
4. **Section 4 — 3 Silent Kernel `by cbv` / `by decide` Canaries**:
   - Straight-line (`id_u64`), `&mut u64` call, and `Option<&mut u32>` `Switch` (`optionAdtCodec`).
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

/-! ### 2C. `ITreeRel`, `SymExitValRel`, & Extractor Congruence Lemmas -/

section ITreeRelCore

/-- Bounded step-indexed strong bisimulation relation on coinductive `ITree E`. -/
def ITreeRelN {E : Effect.{0}} {α β : Type} (R : α → β → Prop) : Nat → ITree E α → ITree E β → Prop
  | 0, _, _ => True
  | n + 1, t₁, t₂ =>
    match t₁.unfold, t₂.unfold with
    | .ret a, .ret b => R a b
    | .tau u₁, .tau u₂ => ITreeRelN R n u₁ u₂
    | .vis i k₁, .vis i' k₂ =>
      i = i' ∧ ∀ (o₁ : E.O i) (o₂ : E.O i'), HEq o₁ o₂ → ITreeRelN R n (k₁ o₁) (k₂ o₂)
    | _, _ => False

/-- Coinductive strong bisimulation on `ITree E` up to post-relation `R`. -/
def ITreeRel {E : Effect.{0}} {α β : Type} (R : α → β → Prop) (t₁ : ITree E α) (t₂ : ITree E β) : Prop :=
  ∀ n, ITreeRelN R n t₁ t₂

private theorem ITreeRelN.mono {E : Effect.{0}} {α β : Type} {R S : α → β → Prop}
    (hsub : ∀ a b, R a b → S a b) :
    ∀ {n : Nat} {t₁ : ITree E α} {t₂ : ITree E β}, ITreeRelN R n t₁ t₂ → ITreeRelN S n t₁ t₂
  | 0, _, _, _ => trivial
  | n + 1, t₁, t₂, h => by
    dsimp only [ITreeRelN] at h ⊢
    cases hu₁ : t₁.unfold <;> cases hu₂ : t₂.unfold <;> simp only [hu₁, hu₂] at h
    · exact hsub _ _ h
    · exact ITreeRelN.mono hsub h
    · rcases h with ⟨rfl, hk⟩; exact ⟨rfl, fun o₁ o₂ ho => ITreeRelN.mono hsub (hk o₁ o₂ ho)⟩

theorem ITreeRel.mono {E : Effect.{0}} {α β : Type} {R S : α → β → Prop}
    (hsub : ∀ a b, R a b → S a b) {t₁ : ITree E α} {t₂ : ITree E β}
    (h : ITreeRel R t₁ t₂) : ITreeRel S t₁ t₂ :=
  fun n => ITreeRelN.mono hsub (h n)

theorem ITreeRel.refl_eq {E : Effect.{0}} {α : Type} (t : ITree E α) : ITreeRel Eq t t := by
  intro n
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    induction t using _root_.ITree.ITree.cases with
    | ret a => simp [ITreeRelN]
    | tau u => simp only [ITreeRelN, _root_.ITree.unfold_tau]; exact ih u
    | vis i k =>
      dsimp only [ITreeRelN]
      rw [_root_.ITree.unfold_vis]
      exact ⟨rfl, fun o₁ o₂ ho => by cases ho; exact ih (k o₁)⟩

theorem ITreeRel.of_eq {E : Effect.{0}} {α : Type} {t₁ t₂ : ITree E α} (h : t₁ = t₂) :
    ITreeRel Eq t₁ t₂ := by
  subst h; exact ITreeRel.refl_eq t₁

theorem ITreeRel.pure {E : Effect.{0}} {α β : Type} {R : α → β → Prop} {a : α} {b : β}
    (h : R a b) : ITreeRel R (_root_.Pure.pure a : ITree E α) (_root_.Pure.pure b : ITree E β) := by
  intro n
  cases n with
  | zero => trivial
  | succ n => simpa [ITreeRelN] using h

theorem ITreeRel.ub {E : Effect.{0}} {α β : Type} (R : α → β → Prop) (msg : String) :
    ITreeRel R (Aeneas.ITree.ub msg : ITree (termE ⊕ₑ E) α)
      (Aeneas.ITree.ub msg : ITree (termE ⊕ₑ E) β) := by
  intro n
  cases n with
  | zero => trivial
  | succ _ =>
    rw [Aeneas.ITree.ub_sumE_inl, Aeneas.ITree.ub_sumE_inl]
    dsimp only [ITreeRelN]
    rw [_root_.ITree.unfold_vis, _root_.ITree.unfold_vis]
    exact ⟨rfl, fun o₁ => PEmpty.elim o₁⟩

theorem ITreeRel.panic {E : Effect.{0}} {α β : Type} (R : α → β → Prop) :
    ITreeRel R (Aeneas.ITree.panic : ITree (termE ⊕ₑ E) α)
      (Aeneas.ITree.panic : ITree (termE ⊕ₑ E) β) := by
  intro n
  cases n with
  | zero => trivial
  | succ _ =>
    rw [Aeneas.ITree.panic_sumE_inl, Aeneas.ITree.panic_sumE_inl]
    dsimp only [ITreeRelN]
    rw [_root_.ITree.unfold_vis, _root_.ITree.unfold_vis]
    exact ⟨rfl, fun o₁ => PEmpty.elim o₁⟩

private theorem ITreeRelN.approx_eq {E : Effect.{0}} {α : Type} :
    ∀ {n : Nat} {t₁ t₂ : ITree E α}, ITreeRelN Eq n t₁ t₂ → t₁.approx n = t₂.approx n
  | 0, _, _, _ => rfl
  | n + 1, t₁, t₂, h => by
    induction t₁ using _root_.ITree.ITree.cases with
    | ret a =>
      induction t₂ using _root_.ITree.ITree.cases with
      | ret b =>
        simp only [ITreeRelN, pure_eq_ret] at h ⊢
        subst h; rfl
      | tau _ => simp [ITreeRelN] at h
      | vis _ _ => simp [ITreeRelN] at h
    | tau u₁ =>
      induction t₂ using _root_.ITree.ITree.cases with
      | ret _ => simp [ITreeRelN] at h
      | tau u₂ =>
        simp only [ITreeRelN, _root_.ITree.unfold_tau] at h
        simp only [_root_.ITree.tau_approx_1]
        exact congrArg ITreeF.tau (ITreeRelN.approx_eq h)
      | vis _ _ => simp [ITreeRelN] at h
    | vis i k₁ =>
      induction t₂ using _root_.ITree.ITree.cases with
      | ret _ => simp [ITreeRelN] at h
      | tau _ => simp [ITreeRelN] at h
      | vis i' k₂ =>
        simp only [ITreeRelN, _root_.ITree.unfold_vis] at h
        rcases h with ⟨rfl, hk⟩
        simp only [_root_.ITree.vis_approx_1]
        exact congrArg (ITreeF.vis i) (funext fun o => ITreeRelN.approx_eq (hk o o HEq.rfl))

theorem ITreeRel.eq_of_eq {E : Effect.{0}} {α : Type} {t₁ t₂ : ITree E α}
    (h : ITreeRel Eq t₁ t₂) : t₁ = t₂ := by
  ext n; exact ITreeRelN.approx_eq (h n)

private theorem ITreeRelN.bind {E : Effect.{0}} {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop} :
    ∀ {n : Nat} {t₁ : ITree E α} {t₂ : ITree E β} {k₁ : α → ITree E γ} {k₂ : β → ITree E δ},
      ITreeRelN R n t₁ t₂ → (∀ a b, R a b → ITreeRel S (k₁ a) (k₂ b)) →
      ITreeRelN S n (t₁ >>= k₁) (t₂ >>= k₂)
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, t₁, t₂, k₁, k₂, h, hk => by
    induction t₁ using _root_.ITree.ITree.cases with
    | ret a =>
      induction t₂ using _root_.ITree.ITree.cases with
      | ret b =>
        simp only [ITreeRelN, _root_.ITree.unfold_pure] at h
        simp only [pure_bind]; exact hk a b h (n + 1)
      | tau _ => simp [ITreeRelN] at h
      | vis _ _ => simp [ITreeRelN] at h
    | tau u₁ =>
      induction t₂ using _root_.ITree.ITree.cases with
      | ret _ => simp [ITreeRelN] at h
      | tau u₂ =>
        simp only [ITreeRelN, _root_.ITree.unfold_tau] at h
        simp only [_root_.ITree.tau_bind, ITreeRelN, _root_.ITree.unfold_tau]
        exact ITreeRelN.bind h hk
      | vis _ _ => simp [ITreeRelN] at h
    | vis i c₁ =>
      induction t₂ using _root_.ITree.ITree.cases with
      | ret _ => simp [ITreeRelN] at h
      | tau _ => simp [ITreeRelN] at h
      | vis i' c₂ =>
        dsimp only [ITreeRelN] at h ⊢
        rw [_root_.ITree.unfold_vis] at h
        rcases h with ⟨rfl, hc⟩
        rw [_root_.ITree.vis_bind, _root_.ITree.vis_bind]
        rw [_root_.ITree.unfold_vis, _root_.ITree.unfold_vis]
        exact ⟨rfl, fun o₁ o₂ ho => ITreeRelN.bind (hc o₁ o₂ ho) hk⟩

theorem ITreeRel.bind {E : Effect.{0}} {α β γ δ : Type} {R : α → β → Prop} {S : γ → δ → Prop}
    {t₁ : ITree E α} {t₂ : ITree E β} {k₁ : α → ITree E γ} {k₂ : β → ITree E δ}
    (ht : ITreeRel R t₁ t₂) (hk : ∀ a b, R a b → ITreeRel S (k₁ a) (k₂ b)) :
    ITreeRel S (t₁ >>= k₁) (t₂ >>= k₂) :=
  fun n => ITreeRelN.bind (ht n) hk

private def SumRel {α₁ α₂ β₁ β₂ : Type} (R : α₁ → α₂ → Prop) (S : β₁ → β₂ → Prop) :
    α₁ ⊕ β₁ → α₂ ⊕ β₂ → Prop
  | .inl a₁, .inl a₂ => R a₁ a₂
  | .inr b₁, .inr b₂ => S b₁ b₂
  | _, _ => False

private theorem ITreeRelN.loopAux {E : Effect.{0}} {A₁ A₂ B₁ B₂ : Type}
    (R : A₁ → A₂ → Prop) (S : B₁ → B₂ → Prop)
    {b₁ : A₁ → ITree E (A₁ ⊕ B₁)} {b₂ : A₂ → ITree E (A₂ ⊕ B₂)}
    (hb : ∀ a₁ a₂, R a₁ a₂ → ITreeRel (SumRel R S) (b₁ a₁) (b₂ a₂)) :
    ∀ {n : Nat} {u₁ : ITree E (A₁ ⊕ B₁)} {u₂ : ITree E (A₂ ⊕ B₂)},
      ITreeRelN (SumRel R S) n u₁ u₂ →
      ITreeRelN S n (Aeneas.ITree.loopAux b₁ u₁) (Aeneas.ITree.loopAux b₂ u₂)
  | 0, _, _, _ => trivial
  | n + 1, u₁, u₂, hu => by
    dsimp only [ITreeRelN] at hu ⊢
    rw [loopAux_unfold, loopAux_unfold]
    cases hu₁ : u₁.unfold <;> cases hu₂ : u₂.unfold <;> simp only [hu₁, hu₂] at hu ⊢
    · rename_i r₁ r₂
      cases r₁ with
      | inl a₁ =>
        cases r₂ with
        | inl a₂ => exact ITreeRelN.loopAux R S hb (hb a₁ a₂ hu n)
        | inr _ => cases hu
      | inr c₁ =>
        cases r₂ with
        | inl _ => cases hu
        | inr c₂ => exact hu
    · exact ITreeRelN.loopAux R S hb hu
    · rcases hu with ⟨rfl, hk⟩; exact ⟨rfl, fun o₁ o₂ ho => ITreeRelN.loopAux R S hb (hk o₁ o₂ ho)⟩

theorem ITreeRel.loop {E : Effect.{0}} {A₁ A₂ B₁ B₂ : Type}
    (R : A₁ → A₂ → Prop) (S : B₁ → B₂ → Prop)
    {b₁ : A₁ → ITree E (A₁ ⊕ B₁)} {b₂ : A₂ → ITree E (A₂ ⊕ B₂)}
    (hb : ∀ a₁ a₂, R a₁ a₂ → ITreeRel (SumRel R S) (b₁ a₁) (b₂ a₂))
    {a₁ : A₁} {a₂ : A₂} (ha : R a₁ a₂) :
    ITreeRel S (Aeneas.ITree.loop b₁ a₁) (Aeneas.ITree.loop b₂ a₂) :=
  fun n => ITreeRelN.loopAux R S hb (hb a₁ a₂ ha n)

/-- Control-flow outcome relation lifting `EnvStateAgree` across `SymExitVal`. -/
def SymExitValRel {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (post : SymPost) (x y : SymExitVal (SymExecEnv ctx)) : Prop :=
  match x, y with
  | .normal e₁, .normal e₂ =>
    ∃ Ω, post.get .cont_normal = some Ω ∧ EnvStateAgree Ω e₁ e₂
  | .brk d₁ e₁, .brk d₂ e₂ =>
    d₁ = d₂ ∧ ∃ Ω, post.get (.brk d₁) = some Ω ∧ EnvStateAgree Ω e₁ e₂
  | .contLoop d₁ e₁, .contLoop d₂ e₂ =>
    d₁ = d₂ ∧ ∃ Ω, post.get (.cont_loop d₁) = some Ω ∧ EnvStateAgree Ω e₁ e₂
  | .ret e₁, .ret e₂ =>
    ∃ Ω, post.get .ret = some Ω ∧ EnvStateAgree Ω e₁ e₂
  | _, _ => False

/-- Framed `EnvStateAgree`: identical `slots`/`backs` and equal `vals` on `(tebStateHasTypedSym Ω ∨ P)`. -/
def EnvStateAgreeP {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (Ω : SymState) (P : SymId → SymTy → Prop) (env₁ env₂ : SymExecEnv ctx) : Prop :=
  env₁.slots = env₂.slots ∧
  env₁.backs = env₂.backs ∧
  EnvValsAgreePred (fun σ τ => tebStateHasTypedSym Ω σ τ = true ∨ P σ τ) env₁.vals env₂.vals

theorem EnvStateAgreeP.to_agree {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {env₁ env₂ : SymExecEnv ctx}
    (h : EnvStateAgreeP Ω (fun _ _ => False) env₁ env₂) : EnvStateAgree Ω env₁ env₂ :=
  ⟨h.1, h.2.1, fun σ τ ht => h.2.2 σ τ (.inl ht)⟩

theorem EnvStateAgree.to_P {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {env₁ env₂ : SymExecEnv ctx}
    (h : EnvStateAgree Ω env₁ env₂) : EnvStateAgreeP Ω (fun _ _ => False) env₁ env₂ :=
  ⟨h.1, h.2.1, fun σ τ ht => by rcases ht with ht | hf; exact h.2.2 σ τ ht; cases hf⟩

theorem EnvStateAgreeP.mono {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω₁ Ω₂ : SymState} {P Q : SymId → SymTy → Prop}
    {env₁ env₂ : SymExecEnv ctx}
    (hsub : ∀ σ τ, tebStateHasTypedSym Ω₂ σ τ = true ∨ Q σ τ →
      tebStateHasTypedSym Ω₁ σ τ = true ∨ P σ τ)
    (h : EnvStateAgreeP Ω₁ P env₁ env₂) :
    EnvStateAgreeP Ω₂ Q env₁ env₂ :=
  ⟨h.1, h.2.1, h.2.2.mono hsub⟩

end ITreeRelCore

section TypedSymPreservation

private theorem tebValHasTypedSym_substLoan {v : SymVal} {ℓ_new ℓ_old : LLBC.Loan}
    {σ : SymId} {τ : SymTy} :
    tebValHasTypedSym σ τ (v.substLoan ℓ_new ℓ_old) = tebValHasTypedSym σ τ v := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ => simp [SymVal.substLoan]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rw [SymVal.substLoan.eq_def]; simp only [tebValHasTypedSym]; exact ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.substLoan.eq_def]; dsimp only
    rw [tebValHasTypedSym.eq_def, tebValHasTypedSym.eq_def]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨f', hf', hft⟩
      rw [List.mem_map] at hf'; rcases hf' with ⟨⟨f, hf⟩, _, rfl⟩
      exact ⟨f, hf, by simpa [ih f hf] using hft⟩
    · rintro ⟨f, hf, hft⟩
      exact ⟨f.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨⟨f, hf⟩, List.mem_attach _ _, rfl⟩,
        by simpa [ih f hf] using hft⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    rw [SymVal.substLoan.eq_def]; try simp [tebValHasTypedSym]

private theorem tebEntryHasTypedSym_substLoan {e : AbsProjEntry} {ℓ_new ℓ_old : LLBC.Loan}
    {σ : SymId} {τ : SymTy} :
    tebEntryHasTypedSym σ τ (e.substLoan ℓ_new ℓ_old) = tebEntryHasTypedSym σ τ e := by
  cases e <;> simp [AbsProjEntry.substLoan, tebEntryHasTypedSym, tebValHasTypedSym_substLoan]

theorem tebStateHasTypedSym_substLoan {Ω : SymState} {ℓ_new ℓ_old : LLBC.Loan}
    {σ : SymId} {τ : SymTy} :
    tebStateHasTypedSym (Ω.substLoan ℓ_new ℓ_old) σ τ = tebStateHasTypedSym Ω σ τ := by
  simp only [tebStateHasTypedSym]
  congr 1
  · congr 1
    · apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨⟨x, sl⟩, hm, hsl⟩
        have hget : (Ω.substLoan ℓ_new ℓ_old).getLocal? x = some sl :=
          (SymState.getLocal?_eq_some_iff_mem_toList _ x sl).mpr hm
        simp only [SymState.getLocal?, SymState.substLoan, Std.ExtTreeMap.getElem?_map] at hget
        cases hox : Ω.locals[x]? with
        | none => rw [hox] at hget; cases hget
        | some sl0 =>
          rw [hox] at hget; simp only [Option.map_some, Option.some.injEq] at hget
          subst hget
          refine ⟨(x, sl0), (Ω.getLocal?_eq_some_iff_mem_toList x sl0).mp hox, ?_⟩
          cases sl0 with | dead _ => cases hsl | live v => simpa [LocalSlot.substLoan, tebValHasTypedSym_substLoan] using hsl
      · rintro ⟨⟨x, sl0⟩, hm, hsl⟩
        have hox : Ω.getLocal? x = some sl0 := (Ω.getLocal?_eq_some_iff_mem_toList x sl0).mpr hm
        have hget : (Ω.substLoan ℓ_new ℓ_old).getLocal? x = some (sl0.substLoan ℓ_new ℓ_old) := by
          simp only [SymState.getLocal?, SymState.substLoan, Std.ExtTreeMap.getElem?_map]
          have hox' : Ω.locals[x]? = some sl0 := hox
          simp [hox']
        refine ⟨(x, sl0.substLoan ℓ_new ℓ_old), (SymState.getLocal?_eq_some_iff_mem_toList _ x _).mp hget, ?_⟩
        cases sl0 with | dead _ => cases hsl | live v => simpa [LocalSlot.substLoan, tebValHasTypedSym_substLoan] using hsl
    · apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      constructor
      · rintro ⟨⟨u, v⟩, hm, hv⟩
        have hget : (Ω.substLoan ℓ_new ℓ_old).getAnon? u = some v :=
          (SymState.getAnon?_eq_some_iff_mem_toList _ u v).mpr hm
        simp only [SymState.getAnon?, SymState.substLoan, Std.ExtTreeMap.getElem?_map] at hget
        cases hou : Ω.anons[u]? with
        | none => rw [hou] at hget; cases hget
        | some v0 =>
          rw [hou] at hget; simp only [Option.map_some, Option.some.injEq] at hget
          subst hget
          exact ⟨(u, v0), (Ω.getAnon?_eq_some_iff_mem_toList u v0).mp hou, by simpa [tebValHasTypedSym_substLoan] using hv⟩
      · rintro ⟨⟨u, v0⟩, hm, hv⟩
        have hou : Ω.getAnon? u = some v0 := (Ω.getAnon?_eq_some_iff_mem_toList u v0).mpr hm
        have hget : (Ω.substLoan ℓ_new ℓ_old).getAnon? u = some (v0.substLoan ℓ_new ℓ_old) := by
          simp only [SymState.getAnon?, SymState.substLoan, Std.ExtTreeMap.getElem?_map]
          have hou' : Ω.anons[u]? = some v0 := hou
          simp [hou']
        exact ⟨(u, v0.substLoan ℓ_new ℓ_old), (SymState.getAnon?_eq_some_iff_mem_toList _ u _).mp hget,
          by simpa [tebValHasTypedSym_substLoan] using hv⟩
  · apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, SymState.substLoan, List.mem_map]
    constructor
    · rintro ⟨_, ⟨A, hA, rfl⟩, e', he', he'T⟩
      dsimp only [RegionAbs.substLoan] at he'
      rw [List.mem_map] at he'; rcases he' with ⟨e, he, rfl⟩
      exact ⟨A, hA, e, he, by simpa [tebEntryHasTypedSym_substLoan] using he'T⟩
    · rintro ⟨A, hA, e, he, heT⟩
      refine ⟨A.substLoan ℓ_new ℓ_old, ⟨A, hA, rfl⟩, e.substLoan ℓ_new ℓ_old, ?_,
        by simpa [tebEntryHasTypedSym_substLoan] using heT⟩
      dsimp only [RegionAbs.substLoan]; exact List.mem_map.mpr ⟨e, he, rfl⟩

private theorem tebValHasTypedSym_substSymB {v : SymVal} {σ_new σ_old : SymId}
    {σ : SymId} {τ : SymTy}
    (h : tebValHasTypedSym σ τ (v.substSymB σ_new σ_old) = true) :
    tebValHasTypedSym σ τ v = true ∨ (σ = σ_new ∧ tebValHasTypedSym σ_old τ v = true) := by
  induction v using SymVal.ind with
  | sym _ _ => rw [SymVal.substSymB.eq_def] at h; exact .inl h
  | symB s t =>
    rw [SymVal.substSymB.eq_def] at h; dsimp only at h
    simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at h ⊢
    by_cases hs : s = σ_old
    · subst hs; simp only [↓reduceIte] at h
      rcases h with ⟨rfl, rfl⟩; exact .inr ⟨rfl, rfl, rfl⟩
    · simp only [ite_eq_right hs] at h
      exact .inl h
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    rw [SymVal.substSymB.eq_def] at h; simp only [tebValHasTypedSym] at h ⊢; exact ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.substSymB.eq_def] at h; dsimp only at h
    simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h ⊢
    rcases h with ⟨f', hf', hft⟩
    rw [List.mem_map] at hf'; rcases hf' with ⟨⟨f, hf⟩, _, rfl⟩
    rcases ih f hf hft with h1 | ⟨rfl, h2⟩
    · exact .inl ⟨f, hf, h1⟩
    · exact .inr ⟨rfl, f, hf, h2⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    rw [SymVal.substSymB.eq_def] at h; simp [tebValHasTypedSym] at h

private theorem tebEntryHasTypedSym_substSymB {e : AbsProjEntry} {σ_new σ_old : SymId}
    {σ : SymId} {τ : SymTy}
    (h : tebEntryHasTypedSym σ τ (e.substSymB σ_new σ_old) = true) :
    tebEntryHasTypedSym σ τ e = true ∨ (σ = σ_new ∧ tebEntryHasTypedSym σ_old τ e = true) := by
  cases e with
  | projLoans σ' ty' _ =>
    simp only [AbsProjEntry.substSymB, tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at h ⊢
    rcases h with ⟨h1, rfl⟩
    by_cases hs : σ' = σ_old
    · subst hs; simp at h1; exact .inr ⟨h1.symm, rfl, rfl⟩
    · simp [hs] at h1; exact .inl ⟨h1, rfl⟩
  | borrowMut _ _ | loanShr _ _ =>
    simp only [AbsProjEntry.substSymB, tebEntryHasTypedSym] at h ⊢
    exact tebValHasTypedSym_substSymB h
  | _ => simp only [AbsProjEntry.substSymB, tebEntryHasTypedSym] at h; cases h

theorem tebStateHasTypedSym_substSymB {Ω : SymState} {σ_new σ_old : SymId}
    {σ : SymId} {τ : SymTy}
    (h : tebStateHasTypedSym (Ω.substSymB σ_new σ_old) σ τ = true) :
    tebStateHasTypedSym Ω σ τ = true ∨ (σ = σ_new ∧ tebStateHasTypedSym Ω σ_old τ = true) := by
  simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with (⟨⟨x, sl⟩, hm, hsl⟩ | ⟨⟨u, v⟩, hm, hv⟩) | ⟨A', hm, e', he', he⟩
  · have hget : (Ω.substSymB σ_new σ_old).getLocal? x = some sl :=
      (SymState.getLocal?_eq_some_iff_mem_toList _ x sl).mpr hm
    simp only [SymState.getLocal?, SymState.substSymB, Std.ExtTreeMap.getElem?_map] at hget
    cases hox : Ω.locals[x]? with
    | none => rw [hox] at hget; cases hget
    | some sl0 =>
      rw [hox] at hget; simp only [Option.map_some, Option.some.injEq] at hget
      subst hget
      cases sl0 with
      | dead _ => cases hsl
      | live v =>
        rcases tebValHasTypedSym_substSymB hsl with h1 | ⟨rfl, h2⟩
        · exact .inl (.inl (.inl ⟨(x, .live v), (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hox, h1⟩))
        · exact .inr ⟨rfl, .inl (.inl ⟨(x, .live v), (Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hox, h2⟩)⟩
  · have hget : (Ω.substSymB σ_new σ_old).getAnon? u = some v :=
      (SymState.getAnon?_eq_some_iff_mem_toList _ u v).mpr hm
    simp only [SymState.getAnon?, SymState.substSymB, Std.ExtTreeMap.getElem?_map] at hget
    cases hou : Ω.anons[u]? with
    | none => rw [hou] at hget; cases hget
    | some v0 =>
      rw [hou] at hget; simp only [Option.map_some, Option.some.injEq] at hget
      subst hget
      rcases tebValHasTypedSym_substSymB hv with h1 | ⟨rfl, h2⟩
      · exact .inl (.inl (.inr ⟨(u, v0), (Ω.getAnon?_eq_some_iff_mem_toList u v0).mp hou, h1⟩))
      · exact .inr ⟨rfl, .inl (.inr ⟨(u, v0), (Ω.getAnon?_eq_some_iff_mem_toList u v0).mp hou, h2⟩)⟩
  · simp only [SymState.substSymB, List.mem_map] at hm
    rcases hm with ⟨A, hA, rfl⟩
    dsimp only [RegionAbs.substSymB] at he'
    rw [List.mem_map] at he'; rcases he' with ⟨e, he0, rfl⟩
    rcases tebEntryHasTypedSym_substSymB he with h1 | ⟨rfl, h2⟩
    · exact .inl (.inr ⟨A, hA, e, he0, h1⟩)
    · exact .inr ⟨rfl, .inr ⟨A, hA, e, he0, h2⟩⟩

theorem tebStateHasTypedSym_updateAbsEntries {Ω : SymState} {aid : AbsId}
    {es : List AbsProjEntry} {σ : SymId} {τ : SymTy}
    (h : tebStateHasTypedSym (Ω.updateAbsEntries aid es) σ τ = true) :
    tebStateHasTypedSym Ω σ τ = true ∨ ∃ e ∈ es, tebEntryHasTypedSym σ τ e = true := by
  simp only [tebStateHasTypedSym, SymState.updateAbsEntries, Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with hloc | ⟨A', hA', e, he, heT⟩
  · exact .inl (.inl hloc)
  · rw [List.mem_map] at hA'; rcases hA' with ⟨A, hA, rfl⟩
    by_cases haid : (A.id == aid) = true
    · simp only [haid, ↓reduceIte] at he; exact .inr ⟨e, he, heT⟩
    · simp only [haid, Bool.false_eq_true, ↓reduceIte] at he; exact .inl (.inr ⟨A, hA, e, he, heT⟩)

theorem tebStateHasTypedSym_removeAbs {Ω : SymState} {aid : AbsId} {σ : SymId} {τ : SymTy}
    (h : tebStateHasTypedSym (Ω.removeAbs aid) σ τ = true) :
    tebStateHasTypedSym Ω σ τ = true := by
  simp only [tebStateHasTypedSym, SymState.removeAbs, Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with hloc | ⟨A, hA, he⟩
  · exact .inl hloc
  · exact .inr ⟨A, (List.mem_filter.mp hA).1, he⟩

theorem tebStateHasTypedSym_pushAbs {Ω : SymState} {A : RegionAbs} {σ : SymId} {τ : SymTy}
    (h : tebStateHasTypedSym (Ω.pushAbs A) σ τ = true) :
    tebStateHasTypedSym Ω σ τ = true ∨ ∃ e ∈ A.entries, tebEntryHasTypedSym σ τ e = true := by
  simp only [tebStateHasTypedSym, SymState.pushAbs, Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with hloc | ⟨B, hB, e, he, heT⟩
  · exact .inl (.inl hloc)
  · rcases List.mem_append.mp hB with h1 | h2
    · exact .inl (.inr ⟨B, h1, e, he, heT⟩)
    · simp only [List.mem_singleton] at h2; subst h2; exact .inr ⟨e, he, heT⟩

theorem tebStateHasTypedSym_pushAbsList {Ω : SymState} {As : List RegionAbs}
    {σ : SymId} {τ : SymTy} (h : tebStateHasTypedSym (Ω.pushAbsList As) σ τ = true) :
    tebStateHasTypedSym Ω σ τ = true ∨ ∃ A ∈ As, ∃ e ∈ A.entries, tebEntryHasTypedSym σ τ e = true := by
  simp only [tebStateHasTypedSym, SymState.pushAbsList, Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with hloc | ⟨B, hB, e, he, heT⟩
  · exact .inl (.inl hloc)
  · rcases List.mem_append.mp hB with h1 | h2
    · exact .inl (.inr ⟨B, h1, e, he, heT⟩)
    · exact .inr ⟨B, h2, e, he, heT⟩

theorem tebStateHasTypedSym_removeParentAll {Ω : SymState} {aid : AbsId}
    {σ : SymId} {τ : SymTy} :
    tebStateHasTypedSym (Ω.removeParentAll aid) σ τ = tebStateHasTypedSym Ω σ τ := by
  simp only [tebStateHasTypedSym, SymState.removeParentAll]
  congr 1; apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, e, he, heT⟩; exact ⟨A, hA, e, he, heT⟩
  · rintro ⟨A, hA, e, he, heT⟩; exact ⟨_, ⟨A, hA, rfl⟩, e, he, heT⟩

theorem tebStateHasTypedSym_rewriteParentAll {Ω : SymState} {a_new a_old : AbsId}
    {σ : SymId} {τ : SymTy} :
    tebStateHasTypedSym (Ω.rewriteParentAll a_new a_old) σ τ = tebStateHasTypedSym Ω σ τ := by
  simp only [tebStateHasTypedSym, SymState.rewriteParentAll]
  congr 1; apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, e, he, heT⟩; exact ⟨A, hA, e, he, heT⟩
  · rintro ⟨A, hA, e, he, heT⟩; exact ⟨_, ⟨A, hA, rfl⟩, e, he, heT⟩

theorem tebStateHasTypedSym_dedupParentsAll {Ω : SymState} {σ : SymId} {τ : SymTy} :
    tebStateHasTypedSym Ω.dedupParentsAll σ τ = tebStateHasTypedSym Ω σ τ := by
  simp only [tebStateHasTypedSym, SymState.dedupParentsAll]
  congr 1; apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, e, he, heT⟩; exact ⟨A, hA, e, he, heT⟩
  · rintro ⟨A, hA, e, he, heT⟩; exact ⟨_, ⟨A, hA, rfl⟩, e, he, heT⟩

theorem tebStateHasTypedSym_eraseAnon {Ω : SymState} {u : LLBC.Unnamed} {σ : SymId} {τ : SymTy}
    (h : tebStateHasTypedSym (Ω.eraseAnon u) σ τ = true) :
    tebStateHasTypedSym Ω σ τ = true := by
  simp only [tebStateHasTypedSym, SymState.eraseAnon, Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with (hloc | ⟨⟨u', v'⟩, hm, hv⟩) | habs
  · exact .inl (.inl hloc)
  · have hget : (Ω.eraseAnon u).getAnon? u' = some v' :=
      (SymState.getAnon?_eq_some_iff_mem_toList _ u' v').mpr hm
    by_cases hu : u' = u
    · subst hu; simp [SymState.getAnon?, SymState.eraseAnon] at hget
    · simp only [SymState.getAnon?, SymState.eraseAnon, Std.ExtTreeMap.getElem?_erase] at hget
      split at hget <;> try contradiction
      exact .inl (.inr ⟨(u', v'), (Ω.getAnon?_eq_some_iff_mem_toList u' v').mp hget, hv⟩)
  · exact .inr habs

private theorem teb_valToAbsEntries?_hasTypedSym :
    ∀ {w : SymVal} {es : List AbsProjEntry} (_h : valToAbsEntries? w = some es),
      ∀ σ τ e, e ∈ es → tebEntryHasTypedSym σ τ e = true → tebValHasTypedSym σ τ w = true := by
  intro w
  induction w using SymVal.ind with
  | symB _ _ =>
    intro es h σ τ e hm he
    rw [valToAbsEntries?.eq_def] at h; dsimp only at h
    split at h <;> simp only [Option.some.injEq] at h <;> subst h
    · cases hm
    · simp only [List.mem_singleton] at hm; subst hm; cases he
  | box inner ih =>
    intro es h σ τ e hm he
    rw [valToAbsEntries?.eq_def] at h; simpa [tebValHasTypedSym] using ih h σ τ e hm he
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have aux : ∀ (xs : List SymVal) {es' : List AbsProjEntry},
        valListToAbsEntries? xs = some es' →
        (∀ x ∈ xs, ∀ {esx}, valToAbsEntries? x = some esx →
          ∀ σ τ e, e ∈ esx → tebEntryHasTypedSym σ τ e = true → tebValHasTypedSym σ τ x = true) →
        ∀ σ τ e, e ∈ es' → tebEntryHasTypedSym σ τ e = true →
          ∃ x ∈ xs, tebValHasTypedSym σ τ x = true := by
      intro xs
      induction xs with
      | nil =>
        intro es' h' _ _ _ _ hm _
        rw [valListToAbsEntries?.eq_def] at h'
        simp only [Option.some.injEq] at h'; subst h'; cases hm
      | cons x xs' ihxs =>
        intro es' h' ihx σ τ e hm he
        rw [valListToAbsEntries?.eq_def] at h'; dsimp only [bind, Option.bind] at h'
        cases hex : valToAbsEntries? x with
        | none => rw [hex] at h'; cases h'
        | some ex =>
          rw [hex] at h'
          cases hexs : valListToAbsEntries? xs' with
          | none => rw [hexs] at h'; cases h'
          | some exs =>
            rw [hexs] at h'; simp only [pure, Option.some.injEq] at h'; subst h'
            rcases List.mem_append.mp hm with hm1 | hm2
            · exact ⟨x, .head _, ihx x (.head _) hex σ τ e hm1 he⟩
            · obtain ⟨y, hy, hyt⟩ := ihxs hexs (fun z hz => ihx z (.tail _ hz)) σ τ e hm2 he
              exact ⟨y, .tail _ hy, hyt⟩
    intro es h σ τ e hm he
    rw [valToAbsEntries?.eq_def] at h
    obtain ⟨x, hx, hxt⟩ := aux fs h ih σ τ e hm he
    simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨x, hx, hxt⟩
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
    intro es h σ τ e hm he
    rw [valToAbsEntries?.eq_def] at h; simp only [Option.some.injEq] at h; subst h
    simp only [List.mem_singleton] at hm; subst hm
    simp [tebEntryHasTypedSym, tebValHasTypedSym] at he ⊢; try exact he
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    intro es h σ τ e hm he
    rw [valToAbsEntries?.eq_def] at h
    try (simp only [Option.some.injEq] at h; subst h; cases hm)
    try cases h

private theorem tebLoanTarget_replaceWithVal?_hasTypedSym {Ω Ω' : SymState} {t : SymLoanTarget}
    {w : SymVal} {σ : SymId} {τ : SymTy}
    (hr : t.replaceWithVal? Ω w = some Ω')
    (ht : tebStateHasTypedSym Ω' σ τ = true) :
    tebStateHasTypedSym Ω σ τ = true ∨ tebValHasTypedSym σ τ w = true := by
  cases t with
  | symHole h₀ => exact tebSymHole_write?_hasTypedSym hr ht
  | absHole aid idx C =>
    dsimp only [SymLoanTarget.replaceWithVal?] at hr
    cases hfa : Ω.findAbs? aid with
    | none => rw [hfa] at hr; cases hr
    | some A =>
      rw [hfa] at hr; dsimp only at hr
      cases he : A.entries[idx]? with
      | none => rw [he] at hr; cases hr
      | some e =>
        rw [he] at hr; dsimp only at hr
        cases hv : e.loanVal? with
        | none => rw [hv] at hr; cases hr
        | some v_root =>
          rw [hv] at hr; dsimp only at hr
          split at hr <;> try contradiction
          rename_i hex
          obtain ⟨mid, hmid⟩ := Option.isSome_iff_exists.mp hex
          have hA_mem : A ∈ Ω.abs := List.mem_of_find?_eq_some hfa
          have he_mem : e ∈ A.entries := List.mem_of_getElem? he
          cases C with
          | hole =>
            simp only [Option.map_eq_some_iff] at hr
            rcases hr with ⟨es, hes, rfl⟩
            rcases tebStateHasTypedSym_updateAbsEntries ht with h0 | ⟨e', he', he'T⟩
            · exact .inl h0
            · rcases List.mem_append.mp he' with h12 | hdrop
              · rcases List.mem_append.mp h12 with htake | hin
                · exact .inl (by
                    simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
                    exact .inr ⟨A, hA_mem, e', List.mem_of_mem_take htake, he'T⟩)
                · exact .inr (teb_valToAbsEntries?_hasTypedSym hes σ τ e' hin he'T)
              · exact .inl (by
                  simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
                  exact .inr ⟨A, hA_mem, e', List.mem_of_mem_drop hdrop, he'T⟩)
          | borrowMut ℓ' C_in =>
            simp only [Option.map_eq_some_iff] at hr
            rcases hr with ⟨e', he', rfl⟩
            rcases tebStateHasTypedSym_updateAbsEntries ht with h0 | ⟨e'', he'', he''T⟩
            · exact .inl h0
            · rcases List.mem_or_eq_of_mem_set he'' with hmem | rfl
              · exact .inl (by
                  simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
                  exact .inr ⟨A, hA_mem, e'', hmem, he''T⟩)
              · have hplugT : tebValHasTypedSym σ τ (.borrowMut ℓ' (C_in.plug w)) = true := by
                  cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try cases hv
                  · simp [SymValCtx.plug] at he'
                  · dsimp only [SymValCtx.plug] at he'; injection he' with hEq; subst hEq
                    simpa [tebEntryHasTypedSym, tebValHasTypedSym] using he''T
                  · simp [SymValCtx.plug] at he'
                  · simp [SymValCtx.plug] at he'
                rcases tebValHasTypedSym_plug hmid hplugT with hroot | hw
                · left; simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
                  refine .inr ⟨A, hA_mem, e, he_mem, ?_⟩
                  cases e <;> simp [AbsProjEntry.loanVal?] at hv <;> subst hv <;>
                    simp [tebEntryHasTypedSym, tebValHasTypedSym] at hroot ⊢ <;> exact hroot
                · exact .inr hw
          | loanShr ℓ' C_in =>
            simp only [Option.map_eq_some_iff] at hr
            rcases hr with ⟨e', he', rfl⟩
            rcases tebStateHasTypedSym_updateAbsEntries ht with h0 | ⟨e'', he'', he''T⟩
            · exact .inl h0
            · rcases List.mem_or_eq_of_mem_set he'' with hmem | rfl
              · exact .inl (by
                  simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
                  exact .inr ⟨A, hA_mem, e'', hmem, he''T⟩)
              · have hplugT : tebValHasTypedSym σ τ (.loanShr ℓ' (C_in.plug w)) = true := by
                  cases e <;> simp only [AbsProjEntry.loanVal?] at hv <;> try cases hv
                  · simp [SymValCtx.plug] at he'
                  · simp [SymValCtx.plug] at he'
                  · dsimp only [SymValCtx.plug] at he'; injection he' with hEq; subst hEq
                    simpa [tebEntryHasTypedSym, tebValHasTypedSym] using he''T
                  · simp [SymValCtx.plug] at he'
                rcases tebValHasTypedSym_plug hmid hplugT with hroot | hw
                · left; simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
                  refine .inr ⟨A, hA_mem, e, he_mem, ?_⟩
                  cases e <;> simp [AbsProjEntry.loanVal?] at hv <;> subst hv <;>
                    simp [tebEntryHasTypedSym, tebValHasTypedSym] at hroot ⊢ <;> exact hroot
                · exact .inr hw
          | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _ | box _ =>
            simp only [Option.map_eq_some_iff] at hr
            rcases hr with ⟨e', he', rfl⟩
            rcases tebStateHasTypedSym_updateAbsEntries ht with h0 | ⟨e'', he'', he''T⟩
            · exact .inl h0
            · rcases List.mem_or_eq_of_mem_set he'' with hmem | rfl
              · exact .inl (by
                  simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
                  exact .inr ⟨A, hA_mem, e'', hmem, he''T⟩)
              · exfalso; cases e <;> simp [SymValCtx.plug] at he'

end TypedSymPreservation

/-! ### 2C.1 Typed-Symbol Preservation for `SymState` Ops, `ReorgStep`, & `StateRelStep` -/

section ReorgAndStateRelTypedSym

theorem coerceEndedMutVal_hasTypedSym {ty : SymTy} {v_in v_out : SymVal} {σ : SymId} {τ : SymTy}
    (h : coerceEndedMutVal ty v_in = some v_out)
    (ht : tebValHasTypedSym σ τ v_out = true) : tebValHasTypedSym σ τ v_in = true := by
  have hne : ∀ {x : SymVal}, (none : Option SymVal) = some x → False := fun h => by cases h
  cases ty <;> cases v_in <;> simp only [coerceEndedMutVal] at h <;>
    (try (split at h)) <;>
    first
    | exact False.elim (hne h)
    | (injection h with hEq; rw [← hEq] at ht; simp only [tebValHasTypedSym] at ht ⊢; exact ht)

theorem tebVal_mkSym_hasTypedSym (σ₀ σ : SymId) (τ₀ τ : SymTy) :
    tebValHasTypedSym σ τ (SymVal.mkSym σ₀ τ₀) = true → σ = σ₀ ∧ τ = τ₀ := by
  intro h
  dsimp only [SymVal.mkSym] at h
  split at h <;> simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at h <;> exact ⟨h.1.symm, h.2.symm⟩

theorem tebFindSymBTyInVal?_hasTypedSym {σ : SymId} :
    ∀ (fuel : Nat) (v : SymVal) {ty : SymTy},
      dagPrep_findSymBTyInVal? σ fuel v = some ty → tebValHasTypedSym σ ty v = true
  | 0, _, _, h => by simp [dagPrep_findSymBTyInVal?] at h
  | fuel' + 1, v, ty, h => by
    cases v with
    | symB σ' ty' =>
      simp only [dagPrep_findSymBTyInVal?] at h
      split at h <;> try contradiction
      rename_i heq; simp only [beq_iff_eq] at heq; subst heq
      simp only [Option.some.injEq] at h; subst h
      simp [tebValHasTypedSym]
    | box inner =>
      simpa [tebValHasTypedSym] using tebFindSymBTyInVal?_hasTypedSym fuel' inner h
    | borrowMut _ inner =>
      simpa [tebValHasTypedSym] using tebFindSymBTyInVal?_hasTypedSym fuel' inner h
    | loanShr _ inner =>
      simpa [tebValHasTypedSym] using tebFindSymBTyInVal?_hasTypedSym fuel' inner h
    | tuple fs | variant _ _ _ fs | array _ fs | slice _ fs =>
      simp only [dagPrep_findSymBTyInVal?] at h
      obtain ⟨f, hf, hcf⟩ := dagPrep_findSome?_mem h
      simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      exact ⟨f, hf, tebFindSymBTyInVal?_hasTypedSym fuel' f hcf⟩
    | _ => simp [dagPrep_findSymBTyInVal?] at h

theorem tebFindSymBTy?_hasTypedSym {Ω : SymState} {σ : SymId} {ty : SymTy}
    (h : dagPrep_findSymBTy? Ω σ = some ty) : tebStateHasTypedSym Ω σ ty = true := by
  dsimp only [dagPrep_findSymBTy?] at h
  cases hloc : Ω.locals.toList.findSome? (fun x =>
      match x.2 with | .dead _ => none | .live v => dagPrep_findSymBTyInVal? σ 32 v) with
  | some ty' =>
    have hloc' : (Ω.locals.toList.findSome? fun x =>
        match x.2 with | .dead _ => none | .live v => dagPrep_findSymBTyInVal? σ 32 v) = some ty' := hloc
    erw [hloc'] at h; simp only [Option.orElse_some, Option.some.injEq] at h; subst h
    obtain ⟨⟨x, s⟩, hm, hs⟩ := dagPrep_findSome?_mem hloc
    cases s with
    | dead _ => simp at hs
    | live v =>
      simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
      exact .inl (.inl ⟨(x, .live v), hm, tebFindSymBTyInVal?_hasTypedSym 32 v hs⟩)
  | none =>
    have hloc' : (Ω.locals.toList.findSome? fun x =>
        match x.2 with | .dead _ => none | .live v => dagPrep_findSymBTyInVal? σ 32 v) = none := hloc
    erw [hloc'] at h; simp only [Option.orElse_none] at h
    obtain ⟨⟨u, v⟩, hm, hs⟩ := dagPrep_findSome?_mem h
    simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
    exact .inl (.inr ⟨(u, v), hm, tebFindSymBTyInVal?_hasTypedSym 32 v hs⟩)

theorem tebExpandSymTupleInEntries_hasTypedSym (σ₀ : SymId) (σs : List SymId) (elemTys : List SymTy)
    (σ : SymId) (τ : SymTy) (es : List AbsProjEntry) {e' : AbsProjEntry}
    (hm : e' ∈ expandSymTupleInEntries σ₀ σs elemTys es) (he' : tebEntryHasTypedSym σ τ e' = true) :
    (∃ e ∈ es, tebEntryHasTypedSym σ τ e = true) ∨ (σ, τ) ∈ σs.zip elemTys := by
  dsimp only [expandSymTupleInEntries] at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨e, he, hm'⟩ := hm
  cases e with
  | projLoans _ ty _ =>
    cases ty with
    | tuple _ =>
      dsimp only at hm'; split at hm'
      · rw [List.mem_filterMap] at hm'
        obtain ⟨p, hp_mem, hp⟩ := hm'
        split at hp
        · simp only [Option.some.injEq] at hp; subst hp
          simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at he'
          rcases he' with ⟨rfl, rfl⟩
          exact .inr hp_mem
        · cases hp
      · simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩
    | _ => simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩
  | _ => simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩

theorem tebExpandSymStructInEntries_hasTypedSym (σ₀ : SymId) (σs : List SymId) (fieldTys : List SymTy)
    (σ : SymId) (τ : SymTy) (es : List AbsProjEntry) {e' : AbsProjEntry}
    (hm : e' ∈ expandSymStructInEntries σ₀ σs fieldTys es) (he' : tebEntryHasTypedSym σ τ e' = true) :
    (∃ e ∈ es, tebEntryHasTypedSym σ τ e = true) ∨ (σ, τ) ∈ σs.zip fieldTys := by
  dsimp only [expandSymStructInEntries] at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨e, he, hm'⟩ := hm
  cases e with
  | projLoans _ ty _ =>
    cases ty with
    | adt _ _ _ _ _ =>
      dsimp only at hm'; split at hm'
      · rw [List.mem_filterMap] at hm'
        obtain ⟨p, hp_mem, hp⟩ := hm'
        split at hp
        · simp only [Option.some.injEq] at hp; subst hp
          simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at he'
          rcases he' with ⟨rfl, rfl⟩
          exact .inr hp_mem
        · cases hp
      · simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩
    | _ => simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩
  | _ => simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩

theorem tebExpandSymBoxInEntries_hasTypedSym (σ₀ σ' : SymId) (innerTy : SymTy)
    (σ : SymId) (τ : SymTy) (es : List AbsProjEntry) {e' : AbsProjEntry}
    (hm : e' ∈ expandSymBoxInEntries σ₀ σ' innerTy es) (he' : tebEntryHasTypedSym σ τ e' = true) :
    (∃ e ∈ es, tebEntryHasTypedSym σ τ e = true) ∨ (σ = σ' ∧ τ = innerTy) := by
  dsimp only [expandSymBoxInEntries] at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨e, he, hm'⟩ := hm
  cases e with
  | projLoans _ ty _ =>
    cases ty with
    | box _ =>
      dsimp only at hm'; split at hm'
      · split at hm' <;> simp only [List.mem_singleton, List.not_mem_nil] at hm'
        subst hm'
        simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at he'
        exact .inr ⟨he'.1.symm, he'.2.symm⟩
      · simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩
    | _ => simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩
  | _ => simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩

theorem tebExpandSymRefShrInEntries_hasTypedSym (σ₀ σ_in : SymId) (ρ : RegionVar) (innerTy : SymTy)
    (σ : SymId) (τ : SymTy) (es : List AbsProjEntry) {e' : AbsProjEntry}
    (hm : e' ∈ expandSymRefShrInEntries σ₀ σ_in ρ innerTy es) (he' : tebEntryHasTypedSym σ τ e' = true) :
    (∃ e ∈ es, tebEntryHasTypedSym σ τ e = true) ∨ (σ = σ_in ∧ τ = innerTy) := by
  dsimp only [expandSymRefShrInEntries] at hm
  rw [List.mem_flatMap] at hm
  obtain ⟨e, he, hm'⟩ := hm
  cases e with
  | projLoans σ_e ty_e R_e =>
    dsimp only at hm'; split at hm'
    · rename_i hσ
      have hσ_eq : σ_e = σ₀ := beq_iff_eq.mp hσ
      subst hσ_eq
      rcases List.mem_append.mp hm' with h1 | h2
      · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1
        subst h1
        simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at he'
        rcases he' with ⟨rfl, rfl⟩
        exact .inl ⟨.projLoans σ_e ty_e R_e, he, by simp [tebEntryHasTypedSym]⟩
      · split at h2
        · split at h2 <;> simp only [List.mem_singleton, List.not_mem_nil] at h2
          subst h2
          simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at he'
          exact .inr ⟨he'.1.symm, he'.2.symm⟩
        · cases h2
    · simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩
  | symProj _ _ _ isLoan =>
    cases isLoan with
    | true =>
      dsimp only at hm'; split at hm'
      · rcases List.mem_append.mp hm' with h1 | h2
        · split at h1 <;> simp only [List.mem_singleton, List.not_mem_nil] at h1
          subst h1; simp [tebEntryHasTypedSym] at he'
        · split at h2
          · split at h2 <;> simp only [List.mem_singleton, List.not_mem_nil] at h2
            subst h2; simp [tebEntryHasTypedSym] at he'
          · cases h2
      · simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩
    | false => simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩
  | _ => simp only [List.mem_singleton] at hm'; subst hm'; exact .inl ⟨_, he, he'⟩

theorem tebSplitPendingByTy_hasTypedSym (R : List RegionVar) (v : SymVal) (ty : SymTy)
    (σ : SymId) (τ : SymTy) :
    splitPendingArgOK R v ty = true →
    (tebValHasTypedSym σ τ (splitPendingByTy R v ty).1 = true ∨
      ∃ e ∈ (splitPendingByTy R v ty).2, tebEntryHasTypedSym σ τ e = true) →
    tebValHasTypedSym σ τ v = true := by
  intro hok hmem
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _
  | sym _ _ | ignored _ | variant _ _ _ _ =>
    rw [splitPendingByTy.eq_def] at hmem
    cases ty <;> simp only at hmem <;>
      (rcases hmem with h1 | ⟨e, he, _⟩; exact h1; cases he)
  | borrowShr ℓ_v ty_v =>
    rw [splitPendingByTy.eq_def] at hmem
    cases ty with
    | ref ρ' ty' rk =>
      cases rk with
      | Mut =>
        simp only at hmem
        rcases hmem with h1 | ⟨e, he, _⟩
        · exact h1
        · cases he
      | Shared =>
        simp only at hmem
        by_cases hc : R.contains ρ' = true
        · simp only [hc, ↓reduceIte] at hmem
          rcases hmem with h1 | ⟨e, he, het⟩
          · simp [tebValHasTypedSym] at h1
          · simp only [List.mem_singleton] at he; subst he; simp [tebEntryHasTypedSym] at het
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hmem
          rcases hmem with h1 | ⟨e, he, _⟩
          · exact h1
          · cases he
    | _ =>
      simp only at hmem
      rcases hmem with h1 | ⟨e, he, _⟩
      · exact h1
      · cases he
  | symB σ₀ ty_s =>
    rcases hmem with h1 | ⟨e, he, het⟩
    · rw [splitPendingByTy.eq_def] at h1; dsimp only at h1
      split at h1
      · simp [tebValHasTypedSym] at h1
      · cases ty <;> simp only [splitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hok <;>
          try exact absurd hok (by decide)
        all_goals (rcases hok with ⟨rfl, _⟩; exact h1)
    · rw [splitPendingByTy.eq_def] at he; dsimp only at he
      split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he
      subst he; simp [tebEntryHasTypedSym] at het
  | borrowMut ℓ w =>
    cases ty with
    | ref ρ' ty' rk =>
      cases rk with
      | Shared => simp [splitPendingArgOK] at hok
      | Mut =>
        simp only [splitPendingArgOK, Bool.and_eq_true] at hok
        rw [splitPendingByTy.eq_def] at hmem; dsimp only at hmem
        by_cases hr : R.contains ρ' = true
        · simp only [hr, ↓reduceIte] at hmem
          rcases hmem with h1 | ⟨e, he, het⟩
          · have : sizeOf w < sizeOf (SymVal.borrowMut ℓ w) := by simp_wf; omega
            have ih := tebSplitPendingByTy_hasTypedSym R w ty' σ τ hok.2 (.inl h1)
            simpa [tebValHasTypedSym] using ih
          · simp only [List.mem_singleton] at he; subst he
            simp [tebEntryHasTypedSym, tebValHasTypedSym] at het
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hmem
          have : sizeOf w < sizeOf (SymVal.borrowMut ℓ w) := by simp_wf; omega
          simp only [tebValHasTypedSym] at hmem
          have ih := tebSplitPendingByTy_hasTypedSym R w ty' σ τ hok.2 hmem
          simpa [tebValHasTypedSym] using ih
    | _ => simp [splitPendingArgOK] at hok
  | box w =>
    cases ty with
    | box ty' =>
      simp only [splitPendingArgOK] at hok
      rw [splitPendingByTy.eq_def] at hmem; dsimp only at hmem
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      simp only [tebValHasTypedSym] at hmem
      have ih := tebSplitPendingByTy_hasTypedSym R w ty' σ τ hok hmem
      simpa [tebValHasTypedSym] using ih
    | _ => simp [splitPendingArgOK] at hok
  | tuple vs =>
    cases ty with
    | tuple ts =>
      simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at hok
      rw [splitPendingByTy.eq_def] at hmem; dsimp only at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      rcases hmem with h1 | ⟨e, ⟨es, h_in, hm_e⟩, heT⟩
      · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h1
        obtain ⟨f, hf, hft⟩ := h1
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
        obtain ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, hm, rfl⟩ := List.mem_map.mp hx
        have hok_i := hok.2 (⟨vᵢ, hv⟩, tᵢ) hm
        have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        exact ⟨vᵢ, hv, tebSplitPendingByTy_hasTypedSym R vᵢ tᵢ σ τ hok_i (.inl hft)⟩
      · obtain ⟨⟨vo, es'⟩, ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, hm, hsp⟩, hmk⟩ := h_in
        have hsub : (splitPendingByTy R vᵢ tᵢ).2 = es := by rw [hsp]; exact hmk
        rw [← hsub] at hm_e
        have hok_i := hok.2 (⟨vᵢ, hv⟩, tᵢ) hm
        have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        exact ⟨vᵢ, hv, tebSplitPendingByTy_hasTypedSym R vᵢ tᵢ σ τ hok_i (.inr ⟨e, hm_e, heT⟩)⟩
    | _ => simp [splitPendingArgOK] at hok
  | array elemTy vs =>
    cases ty with
    | array ty' len =>
      simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at hok
      rw [splitPendingByTy.eq_def] at hmem; dsimp only at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      rcases hmem with h1 | ⟨e, ⟨es, h_in, hm_e⟩, heT⟩
      · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h1
        obtain ⟨f, hf, hft⟩ := h1
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
        obtain ⟨⟨vᵢ, hv⟩, _, rfl⟩ := List.mem_map.mp hx
        have hok_i := hok.2 ⟨vᵢ, hv⟩ (List.mem_attach _ _)
        have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        exact ⟨vᵢ, hv, tebSplitPendingByTy_hasTypedSym R vᵢ ty' σ τ hok_i (.inl hft)⟩
      · obtain ⟨⟨vo, es'⟩, ⟨⟨vᵢ, hv⟩, _, hsp⟩, hmk⟩ := h_in
        have hsub : (splitPendingByTy R vᵢ ty').2 = es := by rw [hsp]; exact hmk
        rw [← hsub] at hm_e
        have hok_i := hok.2 ⟨vᵢ, hv⟩ (List.mem_attach _ _)
        have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        exact ⟨vᵢ, hv, tebSplitPendingByTy_hasTypedSym R vᵢ ty' σ τ hok_i (.inr ⟨e, hm_e, heT⟩)⟩
    | _ => simp [splitPendingArgOK] at hok
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      simp only [splitPendingArgOK, List.all_eq_true] at hok
      rw [splitPendingByTy.eq_def] at hmem; dsimp only at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      rcases hmem with h1 | ⟨e, ⟨es, h_in, hm_e⟩, heT⟩
      · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h1
        obtain ⟨f, hf, hft⟩ := h1
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
        obtain ⟨⟨vᵢ, hv⟩, _, rfl⟩ := List.mem_map.mp hx
        have hok_i := hok ⟨vᵢ, hv⟩ (List.mem_attach _ _)
        have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        exact ⟨vᵢ, hv, tebSplitPendingByTy_hasTypedSym R vᵢ ty' σ τ hok_i (.inl hft)⟩
      · obtain ⟨⟨vo, es'⟩, ⟨⟨vᵢ, hv⟩, _, hsp⟩, hmk⟩ := h_in
        have hsub : (splitPendingByTy R vᵢ ty').2 = es := by rw [hsp]; exact hmk
        rw [← hsub] at hm_e
        have hok_i := hok ⟨vᵢ, hv⟩ (List.mem_attach _ _)
        have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        exact ⟨vᵢ, hv, tebSplitPendingByTy_hasTypedSym R vᵢ ty' σ τ hok_i (.inr ⟨e, hm_e, heT⟩)⟩
    | _ => simp [splitPendingArgOK] at hok
termination_by sizeOf v

theorem tebSplitPendingByTyDag_hasTypedSym (R : List RegionVar) (v : SymVal) (ty : SymTy)
    (σ : SymId) (τ : SymTy) :
    splitPendingArgOKDag R v ty = true →
    (tebValHasTypedSym σ τ (splitPendingByTyDag R v ty).1 = true ∨
      ∃ e ∈ (splitPendingByTyDag R v ty).2, tebEntryHasTypedSym σ τ e = true) →
    tebValHasTypedSym σ τ v = true := by
  intro hok hmem
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _
  | sym _ _ | ignored _ | variant _ _ _ _ =>
    rw [splitPendingByTyDag.eq_def] at hmem
    cases ty <;> simp only at hmem <;>
      (rcases hmem with h1 | ⟨e, he, _⟩; exact h1; cases he)
  | borrowShr ℓ_v ty_v =>
    rw [splitPendingByTyDag.eq_def] at hmem
    cases ty with
    | ref ρ' ty' rk =>
      cases rk with
      | Mut =>
        simp only at hmem
        rcases hmem with h1 | ⟨e, he, _⟩
        · exact h1
        · cases he
      | Shared =>
        simp only at hmem
        by_cases hc : R.contains ρ' = true
        · simp only [hc, ↓reduceIte] at hmem
          rcases hmem with h1 | ⟨e, he, het⟩
          · simp [tebValHasTypedSym] at h1
          · simp only [List.mem_singleton] at he; subst he; simp [tebEntryHasTypedSym] at het
        · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hmem
          rcases hmem with h1 | ⟨e, he, _⟩
          · exact h1
          · cases he
    | _ =>
      simp only at hmem
      rcases hmem with h1 | ⟨e, he, _⟩
      · exact h1
      · cases he
  | symB σ₀ ty_s =>
    rcases hmem with h1 | ⟨e, he, het⟩
    · rw [splitPendingByTyDag.eq_def] at h1; dsimp only at h1
      split at h1
      · simp [tebValHasTypedSym] at h1
      · cases ty <;> simp only [splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hok <;>
          try exact absurd hok (by decide)
        all_goals (rcases hok with ⟨rfl, _⟩; exact h1)
    · rw [splitPendingByTyDag.eq_def] at he; dsimp only at he
      split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he
      subst he; simp [tebEntryHasTypedSym] at het
  | borrowMut ℓ w =>
    cases ty with
    | ref ρ' ty' rk =>
      cases rk with
      | Shared => simp [splitPendingArgOKDag] at hok
      | Mut =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at hok
        rw [splitPendingByTyDag.eq_def] at hmem; dsimp only at hmem
        by_cases hr : R.contains ρ' = true
        · simp only [hr, ↓reduceIte] at hmem
          rcases hmem with h1 | ⟨e, he, het⟩
          · have : sizeOf w < sizeOf (SymVal.borrowMut ℓ w) := by simp_wf; omega
            have ih := tebSplitPendingByTyDag_hasTypedSym R w ty' σ τ hok.2 (.inl h1)
            simpa [tebValHasTypedSym] using ih
          · rcases List.mem_cons.mp he with rfl | htl
            · simp [tebEntryHasTypedSym, tebValHasTypedSym] at het
            · have : sizeOf w < sizeOf (SymVal.borrowMut ℓ w) := by simp_wf; omega
              have ih := tebSplitPendingByTyDag_hasTypedSym R w ty' σ τ hok.2 (.inr ⟨e, htl, het⟩)
              simpa [tebValHasTypedSym] using ih
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hmem
          have : sizeOf w < sizeOf (SymVal.borrowMut ℓ w) := by simp_wf; omega
          simp only [tebValHasTypedSym] at hmem
          have ih := tebSplitPendingByTyDag_hasTypedSym R w ty' σ τ hok.2 hmem
          simpa [tebValHasTypedSym] using ih
    | _ => simp [splitPendingArgOKDag] at hok
  | box w =>
    cases ty with
    | box ty' =>
      simp only [splitPendingArgOKDag] at hok
      rw [splitPendingByTyDag.eq_def] at hmem; dsimp only at hmem
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      simp only [tebValHasTypedSym] at hmem
      have ih := tebSplitPendingByTyDag_hasTypedSym R w ty' σ τ hok hmem
      simpa [tebValHasTypedSym] using ih
    | _ => simp [splitPendingArgOKDag] at hok
  | tuple vs =>
    cases ty with
    | tuple ts =>
      simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok
      rw [splitPendingByTyDag.eq_def] at hmem; dsimp only at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      rcases hmem with h1 | ⟨e, ⟨es, h_in, hm_e⟩, heT⟩
      · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h1
        obtain ⟨f, hf, hft⟩ := h1
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
        obtain ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, hm, rfl⟩ := List.mem_map.mp hx
        have hok_i := hok.2 (⟨vᵢ, hv⟩, tᵢ) hm
        have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        exact ⟨vᵢ, hv, tebSplitPendingByTyDag_hasTypedSym R vᵢ tᵢ σ τ hok_i (.inl hft)⟩
      · obtain ⟨⟨vo, es'⟩, ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, hm, hsp⟩, hmk⟩ := h_in
        have hsub : (splitPendingByTyDag R vᵢ tᵢ).2 = es := by rw [hsp]; exact hmk
        rw [← hsub] at hm_e
        have hok_i := hok.2 (⟨vᵢ, hv⟩, tᵢ) hm
        have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        exact ⟨vᵢ, hv, tebSplitPendingByTyDag_hasTypedSym R vᵢ tᵢ σ τ hok_i (.inr ⟨e, hm_e, heT⟩)⟩
    | _ => simp [splitPendingArgOKDag] at hok
  | array elemTy vs =>
    cases ty with
    | array ty' len =>
      simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at hok
      rw [splitPendingByTyDag.eq_def] at hmem; dsimp only at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      rcases hmem with h1 | ⟨e, ⟨es, h_in, hm_e⟩, heT⟩
      · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h1
        obtain ⟨f, hf, hft⟩ := h1
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
        obtain ⟨⟨vᵢ, hv⟩, _, rfl⟩ := List.mem_map.mp hx
        have hok_i := hok.2 ⟨vᵢ, hv⟩ (List.mem_attach _ _)
        have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        exact ⟨vᵢ, hv, tebSplitPendingByTyDag_hasTypedSym R vᵢ ty' σ τ hok_i (.inl hft)⟩
      · obtain ⟨⟨vo, es'⟩, ⟨⟨vᵢ, hv⟩, _, hsp⟩, hmk⟩ := h_in
        have hsub : (splitPendingByTyDag R vᵢ ty').2 = es := by rw [hsp]; exact hmk
        rw [← hsub] at hm_e
        have hok_i := hok.2 ⟨vᵢ, hv⟩ (List.mem_attach _ _)
        have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        exact ⟨vᵢ, hv, tebSplitPendingByTyDag_hasTypedSym R vᵢ ty' σ τ hok_i (.inr ⟨e, hm_e, heT⟩)⟩
    | _ => simp [splitPendingArgOKDag] at hok
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      simp only [splitPendingArgOKDag, List.all_eq_true] at hok
      rw [splitPendingByTyDag.eq_def] at hmem; dsimp only at hmem
      simp only [List.mem_flatten, List.mem_map] at hmem
      simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
      rcases hmem with h1 | ⟨e, ⟨es, h_in, hm_e⟩, heT⟩
      · simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h1
        obtain ⟨f, hf, hft⟩ := h1
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hf
        obtain ⟨⟨vᵢ, hv⟩, _, rfl⟩ := List.mem_map.mp hx
        have hok_i := hok ⟨vᵢ, hv⟩ (List.mem_attach _ _)
        have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        exact ⟨vᵢ, hv, tebSplitPendingByTyDag_hasTypedSym R vᵢ ty' σ τ hok_i (.inl hft)⟩
      · obtain ⟨⟨vo, es'⟩, ⟨⟨vᵢ, hv⟩, _, hsp⟩, hmk⟩ := h_in
        have hsub : (splitPendingByTyDag R vᵢ ty').2 = es := by rw [hsp]; exact hmk
        rw [← hsub] at hm_e
        have hok_i := hok ⟨vᵢ, hv⟩ (List.mem_attach _ _)
        have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
        exact ⟨vᵢ, hv, tebSplitPendingByTyDag_hasTypedSym R vᵢ ty' σ τ hok_i (.inr ⟨e, hm_e, heT⟩)⟩
    | _ => simp [splitPendingArgOKDag] at hok
termination_by sizeOf v

private theorem tebSplitPendingByTyDag_snd_noTypedSym (R : List RegionVar)
    (v : SymVal) (ty : SymTy) (σ : SymId) (τ : SymTy) {e : AbsProjEntry}
    (he : e ∈ (splitPendingByTyDag R v ty).2) :
    tebEntryHasTypedSym σ τ e = false := by
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | variant _ _ _ _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    cases ty <;> simp [splitPendingByTyDag] at he
  | symB σ₀ _ =>
    rw [splitPendingByTyDag.eq_def] at he; dsimp only at he
    split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he
    subst he; rfl
  | borrowShr ℓ ty_v =>
    cases ty with
    | ref ρ' ty' rk =>
      cases rk with
      | Mut => simp [splitPendingByTyDag] at he
      | Shared =>
        rw [splitPendingByTyDag.eq_def] at he; dsimp only at he
        split at he <;> simp only [List.mem_singleton, List.not_mem_nil] at he
        subst he; rfl
    | _ => simp [splitPendingByTyDag] at he
  | borrowMut ℓ w =>
    cases ty with
    | ref ρ' ty' rk =>
      cases rk with
      | Shared => simp [splitPendingByTyDag] at he
      | Mut =>
        rw [splitPendingByTyDag.eq_def] at he; dsimp only at he
        have : sizeOf w < sizeOf (SymVal.borrowMut ℓ w) := by simp_wf; omega
        split at he
        · rcases List.mem_cons.mp he with rfl | htl
          · simp [tebEntryHasTypedSym, tebValHasTypedSym]
          · exact tebSplitPendingByTyDag_snd_noTypedSym R w ty' σ τ htl
        · exact tebSplitPendingByTyDag_snd_noTypedSym R w ty' σ τ he
    | _ => simp [splitPendingByTyDag] at he
  | box w =>
    cases ty with
    | box ty' =>
      rw [splitPendingByTyDag.eq_def] at he; dsimp only at he
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      exact tebSplitPendingByTyDag_snd_noTypedSym R w ty' σ τ he
    | _ => simp [splitPendingByTyDag] at he
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingByTyDag.eq_def] at he; dsimp only at he
      simp only [List.mem_flatten, List.mem_map] at he
      rcases he with ⟨es, ⟨⟨vo, es'⟩, ⟨⟨⟨vᵢ, hv⟩, tᵢ⟩, _, hsp⟩, hmk⟩, hm_e⟩
      have hsub : (splitPendingByTyDag R vᵢ tᵢ).2 = es := by rw [hsp]; exact hmk
      rw [← hsub] at hm_e
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      exact tebSplitPendingByTyDag_snd_noTypedSym R vᵢ tᵢ σ τ hm_e
    | _ => simp [splitPendingByTyDag] at he
  | array elemTy vs =>
    cases ty with
    | array ty' len =>
      rw [splitPendingByTyDag.eq_def] at he; dsimp only at he
      simp only [List.mem_flatten, List.mem_map] at he
      rcases he with ⟨es, ⟨⟨vo, es'⟩, ⟨⟨vᵢ, hv⟩, _, hsp⟩, hmk⟩, hm_e⟩
      have hsub : (splitPendingByTyDag R vᵢ ty').2 = es := by rw [hsp]; exact hmk
      rw [← hsub] at hm_e
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      exact tebSplitPendingByTyDag_snd_noTypedSym R vᵢ ty' σ τ hm_e
    | _ => simp [splitPendingByTyDag] at he
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingByTyDag.eq_def] at he; dsimp only at he
      simp only [List.mem_flatten, List.mem_map] at he
      rcases he with ⟨es, ⟨⟨vo, es'⟩, ⟨⟨vᵢ, hv⟩, _, hsp⟩, hmk⟩, hm_e⟩
      have hsub : (splitPendingByTyDag R vᵢ ty').2 = es := by rw [hsp]; exact hmk
      rw [← hsub] at hm_e
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hv; simp_wf; omega
      exact tebSplitPendingByTyDag_snd_noTypedSym R vᵢ ty' σ τ hm_e
    | _ => simp [splitPendingByTyDag] at he
termination_by sizeOf v

theorem tebExtractReleaseAbsEntriesSyms?_hasTypedSym (allowNested : Bool) (releasingAid : AbsId) :
    ∀ (es : List AbsProjEntry) (Ω Ω' : SymState) (outSyms : List (LLBC.Loan × SymId × SymTy))
      (σ : SymId) (τ : SymTy),
      tebExtractReleaseAbsEntriesSyms? allowNested releasingAid Ω es = some (outSyms, Ω') →
      tebStateHasTypedSym Ω' σ τ = true →
      tebStateHasTypedSym Ω σ τ = true ∨ ∃ ℓ, (ℓ, σ, τ) ∈ outSyms
  | [], Ω, Ω', outSyms, σ, τ, hex, ht => by
    simp only [tebExtractReleaseAbsEntriesSyms?, Option.some.injEq, Prod.mk.injEq] at hex
    rcases hex with ⟨rfl, rfl⟩; exact .inl ht
  | e :: es, Ω, Ω', outSyms, σ, τ, hex, ht => by
    cases e with
    | borrowShr ℓ ty =>
      rcases tebExtractReleaseAbsEntriesSyms?_hasTypedSym allowNested releasingAid es _ Ω' outSyms σ τ hex ht with h1 | h2
      · rcases tebStateHasTypedSym_setAnon h1 with h0 | hbs
        · exact .inl h0
        · simp [tebValHasTypedSym] at hbs
      · exact .inr h2
    | borrowMut ℓ v' =>
      dsimp only [tebExtractReleaseAbsEntriesSyms?] at hex
      cases hty : v'.absBorrowMutPointeeTy? with
      | none => rw [hty] at hex; cases hex
      | some ty =>
        rw [hty] at hex; dsimp only at hex
        split at hex <;> try contradiction
        rw [Option.map_eq_some_iff] at hex
        rcases hex with ⟨⟨os, Ω_mid⟩, hex', hEq⟩
        simp only [Prod.mk.injEq] at hEq
        rcases hEq with ⟨rfl, hΩ⟩
        rw [← hΩ] at ht
        rcases tebExtractReleaseAbsEntriesSyms?_hasTypedSym allowNested releasingAid es _ Ω_mid os σ τ hex' ht with h1 | h2
        · have hdep : ∀ (Ω₁ : SymState),
              tebStateHasTypedSym (if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans releasingAid Ω.freshSym ty Ω₁.abs } else Ω₁) σ τ = true →
              tebStateHasTypedSym Ω₁ σ τ = true ∨ (σ = Ω.freshSym ∧ τ = ty) := by
            intro Ω₁ hd
            split at hd
            · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at hd ⊢
              rcases hd with hloc | ⟨A, hA, e, he, het⟩
              · exact .inl (.inl hloc)
              · obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hA
                split at he
                · dsimp only at he; split at he
                  · exact .inl (.inr ⟨A₀, hA₀, e, he, het⟩)
                  · rcases List.mem_append.mp he with he1 | he2
                    · exact .inl (.inr ⟨A₀, hA₀, e, he1, het⟩)
                    · simp only [List.mem_singleton] at he2; subst he2
                      simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at het
                      exact .inr ⟨het.1.symm, het.2.symm⟩
                · exact .inl (.inr ⟨A₀, hA₀, e, he, het⟩)
            · exact .inl hd
          rcases hdep _ h1 with h1' | ⟨rfl, rfl⟩
          · rcases tebStateHasTypedSym_setAnon h1' with h0 | hsym
            · exact .inl h0
            · obtain ⟨rfl, rfl⟩ := tebVal_mkSym_hasTypedSym Ω.freshSym σ ty τ (by simpa [tebValHasTypedSym] using hsym)
              exact .inr ⟨ℓ, .head _⟩
          · exact .inr ⟨ℓ, .head _⟩
        · rcases h2 with ⟨ℓ', hmem⟩; exact .inr ⟨ℓ', .tail _ hmem⟩
    | projBorrows σ_p ty_p R_p =>
      dsimp only [tebExtractReleaseAbsEntriesSyms?] at hex
      split at hex <;> try contradiction
      rename_i Ω₁ hm
      obtain ⟨A_anc, _, hA⟩ := dagPrep_findSome?_mem hm
      obtain ⟨idx, _, hidx⟩ := dagPrep_findSome?_mem hA
      split at hidx <;> try contradiction
      split at hidx <;> try contradiction
      split at hidx <;> try contradiction
      rename_i hcond
      simp only [Option.some.injEq] at hidx; subst hidx
      rcases tebExtractReleaseAbsEntriesSyms?_hasTypedSym allowNested releasingAid es _ Ω' outSyms σ τ hex ht with h1 | h2
      · left
        have hA_mem : A_anc ∈ Ω.abs := List.mem_of_find?_eq_some (by
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1.1)
        rcases tebStateHasTypedSym_updateAbsEntries h1 with h0 | ⟨e', he', het⟩
        · exact h0
        · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
          exact .inr ⟨A_anc, hA_mem, e', by rcases List.mem_append.mp he' with h | h; exact List.mem_of_mem_take h; exact List.mem_of_mem_drop h, het⟩
      · exact .inr h2
    | symProj σ_p ty_p R_p isLoan =>
      cases isLoan with
      | true => simp [tebExtractReleaseAbsEntriesSyms?] at hex
      | false =>
        dsimp only [tebExtractReleaseAbsEntriesSyms?] at hex
        split at hex <;> try contradiction
        rename_i Ω₁ hm
        obtain ⟨A_anc, _, hA⟩ := dagPrep_findSome?_mem hm
        obtain ⟨idx, _, hidx⟩ := dagPrep_findSome?_mem hA
        split at hidx <;> try contradiction
        split at hidx <;> try contradiction
        split at hidx <;> try contradiction
        rename_i hcond
        simp only [Option.some.injEq] at hidx; subst hidx
        rcases tebExtractReleaseAbsEntriesSyms?_hasTypedSym allowNested releasingAid es _ Ω' outSyms σ τ hex ht with h1 | h2
        · left
          have hA_mem : A_anc ∈ Ω.abs := List.mem_of_find?_eq_some (by
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1.1)
          rcases tebStateHasTypedSym_updateAbsEntries h1 with h0 | ⟨e', he', het⟩
          · exact h0
          · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
            exact .inr ⟨A_anc, hA_mem, e', by rcases List.mem_append.mp he' with h | h; exact List.mem_of_mem_take h; exact List.mem_of_mem_drop h, het⟩
        · exact .inr h2
    | loanMut _ _ | loanShr _ _ | projLoans _ _ _ => simp [tebExtractReleaseAbsEntriesSyms?] at hex

mutual
  theorem tebToAbs_hasTypedSym {krate : Crate} {opaqueAdts : List TypeDeclId} {σ : SymId} {τ : SymTy} :
      ∀ {v : SymVal} {As : List RegionAbs},
        ToAbs krate opaqueAdts v As →
        (∃ A ∈ As, ∃ e ∈ A.entries, tebEntryHasTypedSym σ τ e = true) →
        tebValHasTypedSym σ τ v = true
    | _, _, .empty _, ⟨_, _, _, _, he⟩ => by cases ‹_ ∈ []›
    | _, _, .borrowFake _, ⟨_, _, _, _, _⟩ => by cases ‹_ ∈ []›
    | _, _, .box hinner, hmem => by
      simpa [tebValHasTypedSym] using tebToAbs_hasTypedSym hinner hmem
    | _, _, .container hfs hlist, hmem => by
      have hv := tebToAbsList_hasTypedSym hlist hmem
      rcases hv with ⟨f, hf, hft⟩
      rcases hfs with rfl | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact (by simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, hft⟩)
    | _, _, .sharedBorrow _ _ _ _ _, ⟨A, hA, e, he, het⟩ => by
      simp only [List.mem_singleton] at hA; subst hA
      simp only [List.mem_singleton] at he; subst he; simp [tebEntryHasTypedSym] at het
    | _, _, .sharedLoan _ _ _ snap _ _, ⟨A, hA, e, he, het⟩ => by
      simp only [List.mem_singleton] at hA; subst hA
      simp only [List.mem_singleton] at he; subst he
      simp only [tebEntryHasTypedSym] at het
      simpa [tebValHasTypedSym] using het
    | _, _, .mutLoan _ _ _ _ _, ⟨A, hA, e, he, het⟩ => by
      simp only [List.mem_singleton] at hA; subst hA
      simp only [List.mem_singleton] at he; subst he; simp [tebEntryHasTypedSym] at het
    | _, _, .mutBorrow aid regs ty hinner _ _ _, ⟨A, hA, e, he, het⟩ => by
      simp only [List.mem_singleton] at hA; subst hA
      rcases List.mem_cons.mp he with rfl | htl
      · simp [tebEntryHasTypedSym, tebValHasTypedSym] at het
      · simp only [List.mem_flatMap] at htl
        obtain ⟨A', hA', he'⟩ := htl
        simpa [tebValHasTypedSym] using tebToAbs_hasTypedSym hinner ⟨A', hA', e, he', het⟩
    | _, _, .symB _ _ _ _ _ _ _, ⟨A, hA, e, he, het⟩ => by
      simp only [List.mem_singleton] at hA; subst hA
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp he; simp [tebEntryHasTypedSym] at het

  theorem tebToAbsList_hasTypedSym {krate : Crate} {opaqueAdts : List TypeDeclId} {σ : SymId} {τ : SymTy} :
      ∀ {fs : List SymVal} {As : List RegionAbs},
        ToAbsList krate opaqueAdts fs As →
        (∃ A ∈ As, ∃ e ∈ A.entries, tebEntryHasTypedSym σ τ e = true) →
        ∃ f ∈ fs, tebValHasTypedSym σ τ f = true
    | _, _, .nil, ⟨_, hA, _⟩ => by cases hA
    | _, _, .cons hd tl _, ⟨A, hA, e, he, het⟩ => by
      rcases List.mem_append.mp hA with h1 | h2
      · exact ⟨_, .head _, tebToAbs_hasTypedSym hd ⟨A, h1, e, he, het⟩⟩
      · obtain ⟨f, hf, hft⟩ := tebToAbsList_hasTypedSym tl ⟨A, h2, e, he, het⟩
        exact ⟨f, .tail _ hf, hft⟩
end

theorem tebMergeAbs_mem_entries {A₁ A₂ A_merged : RegionAbs}
    (hm : MergeAbs A₁ A₂ A_merged) :
    ∀ e ∈ A_merged.entries, e ∈ A₁.entries ∨ e ∈ A₂.entries := by
  induction hm with
  | union _ _ _ _ _ _ =>
    intro e he; exact List.mem_append.mp he
  | mutCancel hes₁ hes₂ _ _ ih =>
    intro e he
    rcases ih e he with h1 | h2
    · rw [hes₁]; rcases List.mem_append.mp h1 with h_p | h_s
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ h_p))
      · exact .inl (List.mem_append_right _ h_s)
    · rw [hes₂]; rcases List.mem_append.mp h2 with h_p | h_s
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ h_p))
      · exact .inr (List.mem_append_right _ h_s)
  | shrCancel _ hes₂ _ ih =>
    intro e he
    rcases ih e he with h1 | h2
    · exact .inl h1
    · rw [hes₂]; rcases List.mem_append.mp h2 with h_p | h_s
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ h_p))
      · exact .inr (List.mem_append_right _ h_s)
  | projCancel hes₁ hes₂ _ _ ih =>
    intro e he
    rcases ih e he with h1 | h2
    · rw [hes₁]; rcases List.mem_append.mp h1 with h_p | h_s
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ h_p))
      · exact .inl (List.mem_append_right _ h_s)
    · rw [hes₂]; rcases List.mem_append.mp h2 with h_p | h_s
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ h_p))
      · exact .inr (List.mem_append_right _ h_s)

end ReorgAndStateRelTypedSym

/-! ### 2C.2 `[P1-3]` Extract-Compat Guard & `Reorg` Congruence -/

section ReorgCongruence

/-- Whether every typed symbolic occurrence of `σ₀` in `v` has exact type `ty₀`. -/
def tebValSameTyForSym (σ₀ : SymId) (ty₀ : SymTy) : SymVal → Bool
  | .sym σ' τ' | .symB σ' τ' => if σ' == σ₀ then τ' == ty₀ else true
  | .box inner | .borrowMut _ inner | .loanShr _ inner => tebValSameTyForSym σ₀ ty₀ inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ =>
      have := list_mem_sizeOf_lt hf
      tebValSameTyForSym σ₀ ty₀ f
  | _ => true
termination_by v => sizeOf v

/-- Whether every typed symbolic occurrence of `σ₀` in `e` has exact type `ty₀`. -/
def tebEntrySameTyForSym (σ₀ : SymId) (ty₀ : SymTy) : AbsProjEntry → Bool
  | .loanShr _ snap | .borrowMut _ snap => tebValSameTyForSym σ₀ ty₀ snap
  | .projLoans σ' τ' _ => if σ' == σ₀ then τ' == ty₀ else true
  | _ => true

/-- Whether every typed symbolic occurrence of `σ₀` in `Ω` has exact type `ty₀`. -/
def tebStateSameTyForSym (Ω : SymState) (σ₀ : SymId) (ty₀ : SymTy) : Bool :=
  Ω.locals.toList.all (fun (_, s) => match s with | .live v => tebValSameTyForSym σ₀ ty₀ v | .dead _ => true) &&
  Ω.anons.toList.all (fun (_, v) => tebValSameTyForSym σ₀ ty₀ v) &&
  Ω.abs.all (fun A => A.entries.all (tebEntrySameTyForSym σ₀ ty₀))

theorem tebValSameTyForSym_spec {σ₀ : SymId} {ty₀ τ : SymTy} :
    ∀ {v : SymVal}, tebValSameTyForSym σ₀ ty₀ v = true → tebValHasTypedSym σ₀ τ v = true → τ = ty₀
  | v, hs, ht => by
    induction v using SymVal.ind with
    | sym σ' τ' | symB σ' τ' =>
      simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with ⟨rfl, rfl⟩
      simpa [tebValSameTyForSym] using hs
    | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
      simp only [tebValSameTyForSym] at hs; simp only [tebValHasTypedSym] at ht; exact ih hs ht
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [tebValSameTyForSym, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at hs
      simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at ht
      rcases ht with ⟨f, hf, hft⟩; exact ih f hf (hs f hf) hft
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
    | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
      simp [tebValHasTypedSym] at ht

theorem tebEntrySameTyForSym_spec {σ₀ : SymId} {ty₀ τ : SymTy} {e : AbsProjEntry}
    (hs : tebEntrySameTyForSym σ₀ ty₀ e = true) (ht : tebEntryHasTypedSym σ₀ τ e = true) : τ = ty₀ := by
  cases e with
  | loanShr _ snap | borrowMut _ snap => exact tebValSameTyForSym_spec hs ht
  | projLoans σ' τ' _ =>
    simp only [tebEntryHasTypedSym, Bool.and_eq_true, beq_iff_eq] at ht
    rcases ht with ⟨rfl, rfl⟩
    simpa [tebEntrySameTyForSym] using hs
  | _ => simp [tebEntryHasTypedSym] at ht

theorem tebStateSameTyForSym_spec {Ω : SymState} {σ₀ : SymId} {ty₀ τ : SymTy}
    (hs : tebStateSameTyForSym Ω σ₀ ty₀ = true) (ht : tebStateHasTypedSym Ω σ₀ τ = true) : τ = ty₀ := by
  simp only [tebStateSameTyForSym, Bool.and_eq_true, List.all_eq_true] at hs
  simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at ht
  rcases ht with (⟨⟨x, s⟩, hm, hsl⟩ | ⟨⟨u, v⟩, hm, hv⟩) | ⟨A, hA, e, he, het⟩
  · cases s with
    | dead _ => cases hsl
    | live v => exact tebValSameTyForSym_spec (hs.1.1 (x, .live v) hm) hsl
  · exact tebValSameTyForSym_spec (hs.1.2 (u, v) hm) hv
  · exact tebEntrySameTyForSym_spec (hs.2 A hA e he) het

/-- `[P1-3]` Guard ensuring `StateRelStepWithEnv` preserves `EnvStateAgree` across
    `.splitProjTuple`, `.splitProjAdt`, and `.substSymB`. -/
def tebStateRelStepAgreeOk (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) : StateRelStep → Bool
  | .splitProjTuple aid idx =>
    match Ω.findAbs? aid with
    | some A =>
      match A.entries[idx]? with
      | some (.projLoans σ (.tuple elems) rs) =>
        (splitProjEntriesForTys true σ rs elems).all fun
          | .projLoans σ' τ' _ => tebStateHasTypedSym Ω σ' τ'
          | _ => true
      | _ => true
    | none => true
  | .splitProjAdt aid idx =>
    match Ω.findAbs? aid with
    | some A =>
      match A.entries[idx]? with
      | some (.projLoans σ (.adt id rsArgs tsArgs csArgs trsArgs) rs) =>
        match structFieldSymTys? krate opaqueAdts 16 id rsArgs tsArgs csArgs trsArgs with
        | some fieldTys =>
          (splitProjEntriesForTys true σ rs fieldTys).all fun
            | .projLoans σ' τ' _ => tebStateHasTypedSym Ω σ' τ'
            | _ => true
        | none => false
      | _ => true
    | none => true
  | .substSymB _ σ_old =>
    match dagPrep_findSymBTy? Ω σ_old with
    | some ty => tebStateSameTyForSym Ω σ_old ty
    | none => false
  | _ => true

/-- Check `tebStateRelStepAgreeOk` along every step of a `StateRelStep` trace. -/
def tebCheckStateRelTraceAgree? (krate : Crate) (opaqueAdts : List TypeDeclId) (aliasFuel : Nat)
    (Ω : SymState) : List StateRelStep → Bool
  | [] => true
  | step :: rest =>
    if tebStateRelStepAgreeOk krate opaqueAdts Ω step then
      match checkStateRelStepWithEnv? krate opaqueAdts aliasFuel Ω step with
      | some Ω' => tebCheckStateRelTraceAgree? krate opaqueAdts aliasFuel Ω' rest
      | none => false
    else false

private theorem tebBindReleasedMutSyms?_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (m : SlotValMap ctx) (P : SymId → SymTy → Prop) :
    ∀ (outSyms : List (LLBC.Loan × SymId × SymTy)) {Γ₁ Γ₂ : SymValEnv ctx},
      EnvValsAgreePred P Γ₁ Γ₂ →
      ∀ r₁ r₂,
        bindReleasedMutSyms? ctx m Γ₁ outSyms = r₁ →
        bindReleasedMutSyms? ctx m Γ₂ outSyms = r₂ →
        (r₁ = none ∧ r₂ = none) ∨
        (∃ m₁ Γ₁' Γ₂', r₁ = some (m₁, Γ₁') ∧ r₂ = some (m₁, Γ₂') ∧
          EnvValsAgreePred (fun σ τ => P σ τ ∨ ∃ ℓ, (ℓ, σ, τ) ∈ outSyms) Γ₁' Γ₂')
  | [], Γ₁, Γ₂, hP, r₁, r₂, h1, h2 => by
    simp only [bindReleasedMutSyms?] at h1 h2; subst h1; subst h2
    right; refine ⟨m, Γ₁, Γ₂, rfl, rfl, fun σ τ hm => ?_⟩
    rcases hm with h0 | ⟨ℓ, hc⟩
    · exact hP σ τ h0
    · cases hc
  | (ℓ, σ₀, ty₀) :: rest, Γ₁, Γ₂, hP, r₁, r₂, h1, h2 => by
    dsimp only [bindReleasedMutSyms?] at h1 h2
    cases hm : m.getTyped? (.loan ℓ) ty₀ with
    | none => rw [hm] at h1 h2; subst h1; subst h2; exact .inl ⟨rfl, rfl⟩
    | some a =>
      rw [hm] at h1 h2; dsimp only at h1 h2
      have hP' := hP.insert σ₀ ty₀ a
      rcases tebBindReleasedMutSyms?_congr ctx _ (fun σ τ => P σ τ ∨ (σ = σ₀ ∧ τ = ty₀))
          rest hP' r₁ r₂ h1 h2 with ⟨rfl, rfl⟩ | ⟨m₁, Γ₁', Γ₂', rfl, rfl, hfin⟩
      · exact .inl ⟨rfl, rfl⟩
      · right; refine ⟨m₁, Γ₁', Γ₂', rfl, rfl, fun σ τ hmem => hfin σ τ ?_⟩
        rcases hmem with h0 | ⟨ℓ', hmem'⟩
        · exact .inl (.inl h0)
        · rcases List.mem_cons.mp hmem' with hEq | htl
          · cases hEq; exact .inl (.inr ⟨rfl, rfl⟩)
          · exact .inr ⟨ℓ', htl⟩

private theorem tebFoldl_insertBack_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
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

private theorem tebExecEndAbsBack_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (aid : AbsId)
    (outSyms : List (LLBC.Loan × SymId × SymTy)) (childIds : List AbsId)
    {P : SymId → SymTy → Prop} {env₁ env₂ : SymExecEnv ctx}
    (hs : env₁.slots = env₂.slots) (hb : env₁.backs = env₂.backs) (hv : EnvValsAgreePred P env₁.vals env₂.vals) :
    ITreeRel (fun e₁ e₂ => e₁.slots = e₂.slots ∧ e₁.backs = e₂.backs ∧
        EnvValsAgreePred (fun σ τ => P σ τ ∨ ∃ ℓ, (ℓ, σ, τ) ∈ outSyms) e₁.vals e₂.vals)
      (execEndAbsBack ctx aid outSyms childIds env₁)
      (execEndAbsBack ctx aid outSyms childIds env₂) := by
  dsimp only [execEndAbsBack]
  rw [hs, hb]
  refine ITreeRel.bind (ITreeRel.refl_eq _) fun m₁ m₂ hm => ?_
  subst hm
  rcases tebBindReleasedMutSyms?_congr ctx m₁ P outSyms hv _ _ rfl rfl with ⟨h1, h2⟩ | ⟨m'', Γ₁', Γ₂', h1, h2, hP'⟩
  · rw [h1, h2]; exact ITreeRel.ub _ _
  · rw [h1, h2]; dsimp only
    split
    · exact ITreeRel.pure ⟨rfl, by simp [SymExecEnv.removeBack, hb], hP'⟩
    · have hf := tebFoldl_insertBack_congr childIds
        (fun eAcc cid =>
          let oldChildBack := eAcc.backs cid
          eAcc.insertBack cid fun m_child => do
            let m_routed ← env₂.backs aid (outSyms.foldl (fun acc (ℓ, σ, ty) =>
              if ty.hasBorrows then
                (ty.allRegions.eraseDups.filter (· != .erased)).foldl (fun acc₂ r =>
                  match ty.giveBackSlotTy? [r] with
                  | some ty_r =>
                    match acc₂.getTyped? (.proj σ r) ty_r with
                    | some a_r => acc₂.insert (.loanInner ℓ r) ty_r a_r
                    | none => acc₂
                  | none => acc₂) acc
              else acc) m_child)
            oldChildBack m_routed)
        (fun a₁ a₂ cid hs' hb' =>
          ⟨hs', by funext k; simp only [SymExecEnv.insertBack]; split <;> simp [hb'], rfl, rfl⟩)
        (e₁ := { vals := Γ₁', slots := m'', backs := (env₁.removeBack aid).backs })
        (e₂ := { vals := Γ₂', slots := m'', backs := (env₂.removeBack aid).backs })
        rfl (by simp [SymExecEnv.removeBack, hb])
      refine ITreeRel.pure ⟨hf.1, hf.2.1, ?_⟩
      have hagree : ∀ (g1 g2 : SymValEnv ctx), g1 = Γ₁' → g2 = Γ₂' →
          EnvValsAgreePred (fun σ τ => P σ τ ∨ ∃ ℓ, (ℓ, σ, τ) ∈ outSyms) g1 g2 := by
        rintro _ _ rfl rfl; exact hP'
      exact hagree _ _ hf.2.2.1 hf.2.2.2

private theorem tebPrePackBoxBacks_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (abs : List RegionAbs) (σ σ' : SymId) (innerTy : SymTy)
    {e₁ e₂ : SymExecEnv ctx} (hs : e₁.slots = e₂.slots) (hb : e₁.backs = e₂.backs) :
    (prePackBoxBacks ctx abs σ σ' innerTy e₁).slots = (prePackBoxBacks ctx abs σ σ' innerTy e₂).slots ∧
    (prePackBoxBacks ctx abs σ σ' innerTy e₁).backs = (prePackBoxBacks ctx abs σ σ' innerTy e₂).backs ∧
    (prePackBoxBacks ctx abs σ σ' innerTy e₁).vals = e₁.vals ∧
    (prePackBoxBacks ctx abs σ σ' innerTy e₂).vals = e₂.vals :=
  tebFoldl_insertBack_congr abs _
    (fun a₁ a₂ A hs' hb' => by
      dsimp only
      split
      · exact ⟨hs', hb', rfl, rfl⟩
      · exact ⟨hs', by funext k; simp only [SymExecEnv.insertBack]; split <;> simp [hb'], rfl, rfl⟩)
    hs hb

private theorem tebPrePackTupleBacks_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (abs : List RegionAbs) (σ : SymId)
    (σs : List SymId) (elemTys : List SymTy) (origTup : rightProdType (elemTys.map ctx.carrier))
    {e₁ e₂ : SymExecEnv ctx} (hs : e₁.slots = e₂.slots) (hb : e₁.backs = e₂.backs) :
    (prePackTupleBacks ctx abs σ σs elemTys origTup e₁).slots = (prePackTupleBacks ctx abs σ σs elemTys origTup e₂).slots ∧
    (prePackTupleBacks ctx abs σ σs elemTys origTup e₁).backs = (prePackTupleBacks ctx abs σ σs elemTys origTup e₂).backs ∧
    (prePackTupleBacks ctx abs σ σs elemTys origTup e₁).vals = e₁.vals ∧
    (prePackTupleBacks ctx abs σ σs elemTys origTup e₂).vals = e₂.vals :=
  tebFoldl_insertBack_congr abs _
    (fun a₁ a₂ A hs' hb' => by
      dsimp only
      split
      · exact ⟨hs', hb', rfl, rfl⟩
      · exact ⟨hs', by funext k; simp only [SymExecEnv.insertBack]; split <;> simp [hb'], rfl, rfl⟩)
    hs hb

private theorem tebPrePackAdtBacks_congr {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (abs : List RegionAbs) (σ : SymId)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
    (vid? : Option VariantId) (fieldTys : List SymTy) (origTup : rightProdType (fieldTys.map ctx.carrier))
    (fields : List (SymId × SymTy)) {e₁ e₂ : SymExecEnv ctx}
    (hs : e₁.slots = e₂.slots) (hb : e₁.backs = e₂.backs) :
    (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys origTup fields e₁).slots =
      (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys origTup fields e₂).slots ∧
    (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys origTup fields e₁).backs =
      (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys origTup fields e₂).backs ∧
    (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys origTup fields e₁).vals = e₁.vals ∧
    (prePackAdtBacks ctx abs σ id rs ts cs trs vid? fieldTys origTup fields e₂).vals = e₂.vals :=
  tebFoldl_insertBack_congr abs _
    (fun a₁ a₂ A hs' hb' => by
      dsimp only
      split
      · exact ⟨hs', hb', rfl, rfl⟩
      · exact ⟨hs', by funext k; simp only [SymExecEnv.insertBack]; split <;> simp [hb'], rfl, rfl⟩)
    hs hb

private theorem tebBindSymsRightProd?_isSome_iff {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (σs : List SymId) (τs : List SymTy) (tup : rightProdType (τs.map ctx.carrier))
      (Γ₁ Γ₂ : SymValEnv ctx),
      (bindSymsRightProd? ctx σs τs tup Γ₁).isSome ↔
        (bindSymsRightProd? ctx σs τs tup Γ₂).isSome
  | [], τs, _, _, _ => by cases τs <;> simp [bindSymsRightProd?]
  | σ₀ :: σs', τs, tup, Γ₁, Γ₂ => by
    cases τs with
    | nil => simp [bindSymsRightProd?]
    | cons τ₀ τs' =>
      cases σs' with
      | nil => cases τs' <;> simp [bindSymsRightProd?]
      | cons σ₁ σs'' =>
        cases τs' with
        | nil => simp [bindSymsRightProd?]
        | cons τ₁ τs'' =>
          rcases tup with ⟨a₀, tl⟩
          exact tebBindSymsRightProd?_isSome_iff ctx (σ₁ :: σs'') (τ₁ :: τs'') tl _ _

private theorem tebBindSymPairsTyped?_isSome_iff {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    ∀ (pairs : List (SymId × SymTy)) (vs : List (Σ τ : SymTy, ctx.carrier τ))
      (Γ₁ Γ₂ : SymValEnv ctx),
      (bindSymPairsTyped? ctx pairs vs Γ₁).isSome ↔
        (bindSymPairsTyped? ctx pairs vs Γ₂).isSome
  | [], vs, _, _ => by cases vs <;> simp [bindSymPairsTyped?]
  | (σ₀, τ₀) :: ps, vs, Γ₁, Γ₂ => by
    cases vs with
    | nil => simp [bindSymPairsTyped?]
    | cons p vs' =>
      rcases p with ⟨τv, a⟩
      dsimp only [bindSymPairsTyped?]
      split
      · exact tebBindSymPairsTyped?_isSome_iff ctx ps vs' _ _
      · simp

private theorem tebBindSymPairsTyped?_agree_of_list {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {P : SymId → SymTy → Prop} {Γ₁ Γ₂ : SymValEnv ctx}
    (hP : EnvValsAgreePred P Γ₁ Γ₂)
    {pairs : List (SymId × SymTy)} {vs : List (Σ τ : SymTy, ctx.carrier τ)}
    {Γ₁' : SymValEnv ctx}
    (h1 : bindSymPairsTyped? ctx pairs vs Γ₁ = some Γ₁') :
    ∃ Γ₂', bindSymPairsTyped? ctx pairs vs Γ₂ = some Γ₂' ∧
      EnvValsAgreePred (fun σ τ => P σ τ ∨ (σ, τ) ∈ pairs) Γ₁' Γ₂' := by
  have his := (tebBindSymPairsTyped?_isSome_iff ctx pairs vs Γ₁ Γ₂).mp (by simp [h1])
  obtain ⟨Γ₂', h2⟩ := Option.isSome_iff_exists.mp his
  exact ⟨Γ₂', h2, bindSymPairsTyped?_congr ctx P hP Γ₁' Γ₂' h1 h2⟩

private theorem tebBindSymsRightProd?_agree_of_list {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {P : SymId → SymTy → Prop} {Γ₁ Γ₂ : SymValEnv ctx}
    (hP : EnvValsAgreePred P Γ₁ Γ₂)
    {σs : List SymId} {τs : List SymTy} {tup : rightProdType (τs.map ctx.carrier)}
    {Γ₁' : SymValEnv ctx}
    (h1 : bindSymsRightProd? ctx σs τs tup Γ₁ = some Γ₁') :
    ∃ Γ₂', bindSymsRightProd? ctx σs τs tup Γ₂ = some Γ₂' ∧
      EnvValsAgreePred (fun σ τ => P σ τ ∨ (σ, τ) ∈ σs.zip τs) Γ₁' Γ₂' := by
  have his := (tebBindSymsRightProd?_isSome_iff ctx σs τs tup Γ₁ Γ₂).mp (by simp [h1])
  obtain ⟨Γ₂', h2⟩ := Option.isSome_iff_exists.mp his
  exact ⟨Γ₂', h2, bindSymsRightProd?_congr ctx P hP Γ₁' Γ₂' h1 h2⟩

theorem extractReorgStepITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    {Ω Ω' : SymState} {step : ReorgStep}
    {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hex : extractReorgStepITree? krate opaqueAdts ctx Ω step = some (Ω', xf))
    {env₁ env₂ : SymExecEnv ctx} (hagree : EnvStateAgree Ω env₁ env₂) :
    ITreeRel (EnvStateAgree Ω') (xf env₁) (xf env₂) := by
  rcases hagree with ⟨hs, hb, hv⟩
  dsimp only [extractReorgStepITree?] at hex
  split at hex <;> try contradiction
  cases step with
  | endMutLoan h_loan h_bor =>
    dsimp only at hex
    cases hr : reorgEndMutLoan? Ω h_loan h_bor <;> rw [hr] at hex <;> try contradiction
    rename_i Ω_end
    have hmemΩ : ∀ σ τ, tebStateHasTypedSym Ω_end σ τ = true → tebStateHasTypedSym Ω σ τ = true := by
      intro σ τ ht
      simp only [reorgEndMutLoan?] at hr
      split at hr <;> try contradiction
      rename_i ℓ₁ ty₁ ℓ₁' v_in₁ hloan hbor; split at hr <;> try contradiction
      split at hr <;> try contradiction
      rename_i v_out hco; split at hr <;> try contradiction
      rename_i Ω₁ hu₁; split at hr <;> try contradiction
      rcases tebLoanTarget_replaceWithVal?_hasTypedSym hr ht with h1 | hvo
      · rcases tebSymHole_write?_hasTypedSym hu₁ h1 with h0 | hbot
        · exact h0
        · simp [tebValHasTypedSym] at hbot
      · exact tebSymHole_read?_hasTypedSym hbor (by simpa [tebValHasTypedSym] using coerceEndedMutVal_hasTypedSym hco hvo)
    cases h_loan with
    | symHole h₀ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      exact ITreeRel.pure ⟨hs, hb, fun σ τ ht => hv σ τ (hmemΩ σ τ ht)⟩
    | absHole aid idx C =>
      dsimp only at hex
      cases hl : (SymLoanTarget.absHole aid idx C).read? Ω <;> rw [hl] at hex <;> try contradiction
      rename_i vl; cases vl <;> try contradiction
      cases hbr : h_bor.read? Ω <;> rw [hbr] at hex <;> try contradiction
      rename_i vb; cases vb <;> try contradiction
      rename_i ℓ ty ℓ' v_in
      simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
      have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω hv 32 v_in ty (fun σ τ₀ ht =>
        hv σ τ₀ (tebSymHole_read?_hasTypedSym hbr (by simpa [tebValHasTypedSym] using ht)))
      dsimp only; rw [hev]
      cases evalSymValFn? krate opaqueAdts ctx Ω env₂.vals 32 v_in ty with
      | none => exact ITreeRel.ub _ _
      | some a =>
        exact ITreeRel.pure ⟨by simp [SymExecEnv.insertSlot, hs], by simp [SymExecEnv.insertSlot, hb],
          fun σ τ ht => hv σ τ (hmemΩ σ τ ht)⟩
  | endShrLoan h_loan =>
    dsimp only at hex; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
    rcases hex with ⟨Ω₁, hr, rfl, rfl⟩
    refine ITreeRel.pure ⟨hs, hb, fun σ τ ht => hv σ τ ?_⟩
    simp only [reorgEndShrLoan?] at hr
    cases hl : h_loan.read? Ω <;> rw [hl] at hr <;> try contradiction
    rename_i vl; cases vl <;> try contradiction
    rename_i ℓ snap; dsimp only at hr; split at hr <;> try contradiction
    rcases tebLoanTarget_replaceWithVal?_hasTypedSym hr ht with h0 | hs'
    · exact h0
    · exact tebLoanTarget_read?_hasTypedSym hl (by simpa [tebValHasTypedSym] using hs')
  | endShrBorHole h_bor =>
    dsimp only at hex; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
    rcases hex with ⟨Ω₁, hr, rfl, rfl⟩
    refine ITreeRel.pure ⟨hs, hb, fun σ τ ht => hv σ τ ?_⟩
    simp only [reorgEndShrBorHole?] at hr; split at hr <;> try contradiction
    split at hr <;> try contradiction
    · split at hr <;> try contradiction
      rcases tebSymHole_write?_hasTypedSym hr ht with h0 | hbot; exact h0; simp [tebValHasTypedSym] at hbot
    · split at hr <;> try contradiction
      rcases tebSymHole_write?_hasTypedSym hr ht with h0 | hbot; exact h0; simp [tebValHasTypedSym] at hbot
    · rcases tebSymHole_write?_hasTypedSym hr ht with h0 | hbot; exact h0; simp [tebValHasTypedSym] at hbot
  | activateResBor h_loan h_bor =>
    dsimp only at hex; simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hex
    rcases hex with ⟨Ω₁, hr, rfl, rfl⟩
    refine ITreeRel.pure ⟨hs, hb, fun σ τ ht => hv σ τ ?_⟩
    simp only [reorgActivateResBor?] at hr; split at hr <;> try contradiction
    cases hl : h_loan.read? Ω <;> rw [hl] at hr <;> try contradiction
    rename_i vl; cases vl <;> try contradiction
    cases hb' : h_bor.read? Ω <;> rw [hb'] at hr <;> try contradiction
    rename_i vb; cases vb <;> try contradiction
    rename_i ℓ v ℓ' ty; dsimp only at hr; split at hr <;> try contradiction
    cases hw1 : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) <;> rw [hw1] at hr <;> try contradiction
    rename_i Ω_hw1; dsimp only at hr
    cases hw2 : h_loan.write? Ω_hw1 v <;> rw [hw2] at hr <;> try contradiction
    rename_i Ω_hw2; dsimp only at hr; split at hr <;> try contradiction
    cases hw3 : h_bor.write? Ω (.borrowMut ℓ v) <;> rw [hw3] at hr <;> try contradiction
    rcases tebSymHole_write?_hasTypedSym hr ht with h1 | hlmut
    · rcases tebSymHole_write?_hasTypedSym hw3 h1 with h0 | hbm
      · exact h0
      · exact tebSymHole_read?_hasTypedSym hl (by simpa [tebValHasTypedSym] using hbm)
    · simp [tebValHasTypedSym] at hlmut
  | expandSymTuple t =>
    dsimp only at hex
    cases hr : reorgExpandSymTuple? Ω t <;> rw [hr] at hex <;> try contradiction
    cases htr : t.read? Ω <;> rw [htr] at hex <;> try contradiction
    rename_i vt; cases vt <;> try contradiction
    rename_i σ ty_t; cases ty_t <;> try contradiction
    rename_i elemTys
    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
    have hst := tebLoanTarget_read?_hasTypedSym htr (by simp [tebValHasTypedSym] :
      tebValHasTypedSym σ (.tuple elemTys) (.sym σ (.tuple elemTys)) = true)
    dsimp only; rw [hv σ (.tuple elemTys) hst]
    cases env₂.vals σ (.tuple elemTys) with
    | none => exact ITreeRel.ub _ _
    | some a_tup =>
      dsimp only
      cases hbs : bindSymsRightProd? ctx (Ω.freshSymsList elemTys.length) elemTys (cast (ctx.carrier_tuple elemTys) a_tup) env₁.vals with
      | none =>
        have hbs2 : bindSymsRightProd? ctx (Ω.freshSymsList elemTys.length) elemTys (cast (ctx.carrier_tuple elemTys) a_tup) env₂.vals = none := by
          cases h₂ : bindSymsRightProd? ctx (Ω.freshSymsList elemTys.length) elemTys (cast (ctx.carrier_tuple elemTys) a_tup) env₂.vals with
          | none => rfl
          | some _ =>
            have hsome := (tebBindSymsRightProd?_isSome_iff ctx (Ω.freshSymsList elemTys.length) elemTys (cast (ctx.carrier_tuple elemTys) a_tup) env₁.vals env₂.vals).mpr (by simp [h₂])
            exact absurd hsome (by simp [hbs])
        rw [hbs2]; exact ITreeRel.ub _ _
      | some Γ₁' =>
        obtain ⟨Γ₂', hbs2, hagreeB⟩ := tebBindSymsRightProd?_agree_of_list ctx hv hbs
        rw [hbs2]
        refine ITreeRel.pure ⟨hs, hb, fun s t ht => hagreeB s t ?_⟩
        simp only [reorgExpandSymTuple?] at hr; split at hr <;> try contradiction
        rw [htr] at hr; dsimp only at hr; split at hr <;> try contradiction
        rcases tebLoanTarget_replaceWithVal?_hasTypedSym hr ht with h0 | hnew
        · exact .inl h0
        · right
          simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnew
          rcases hnew with ⟨f, hf, hft⟩
          obtain ⟨⟨σᵢ, τᵢ⟩, hm, rfl⟩ := List.mem_map.mp hf
          simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hft
          rcases hft with ⟨rfl, rfl⟩; exact hm
  | expandSymBTuple t =>
    dsimp only at hex
    cases hr : reorgExpandSymBTuple? Ω t <;> rw [hr] at hex <;> try contradiction
    cases htr : t.read? Ω <;> rw [htr] at hex <;> try contradiction
    rename_i vt; cases vt <;> try contradiction
    rename_i σ ty_t; cases ty_t <;> try contradiction
    rename_i elemTys
    dsimp only at hex
    cases hrep : t.replaceWithVal? Ω (.tuple (((Ω.freshSymsList elemTys.length).zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) <;>
      rw [hrep] at hex <;> try contradiction
    rename_i Ω₁
    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
    have hst := tebLoanTarget_read?_hasTypedSym htr (by simp [tebValHasTypedSym] :
      tebValHasTypedSym σ (.tuple elemTys) (.symB σ (.tuple elemTys)) = true)
    dsimp only; rw [hv σ (.tuple elemTys) hst]
    cases env₂.vals σ (.tuple elemTys) with
    | none => exact ITreeRel.ub _ _
    | some a_tup =>
      dsimp only
      cases hbs : bindSymsRightProd? ctx (Ω.freshSymsList elemTys.length) elemTys (cast (ctx.carrier_tuple elemTys) a_tup) env₁.vals with
      | none =>
        have hbs2 : bindSymsRightProd? ctx (Ω.freshSymsList elemTys.length) elemTys (cast (ctx.carrier_tuple elemTys) a_tup) env₂.vals = none := by
          cases h₂ : bindSymsRightProd? ctx (Ω.freshSymsList elemTys.length) elemTys (cast (ctx.carrier_tuple elemTys) a_tup) env₂.vals with
          | none => rfl
          | some _ =>
            have hsome := (tebBindSymsRightProd?_isSome_iff ctx (Ω.freshSymsList elemTys.length) elemTys (cast (ctx.carrier_tuple elemTys) a_tup) env₁.vals env₂.vals).mpr (by simp [h₂])
            exact absurd hsome (by simp [hbs])
        rw [hbs2]; exact ITreeRel.ub _ _
      | some Γ₁' =>
        obtain ⟨Γ₂', hbs2, hagreeB⟩ := tebBindSymsRightProd?_agree_of_list ctx hv hbs
        rw [hbs2]
        have hpp := tebPrePackTupleBacks_congr ctx Ω₁.abs σ (Ω.freshSymsList elemTys.length) elemTys
          (cast (ctx.carrier_tuple elemTys) a_tup) (e₁ := env₁.withVals (fun _ => Γ₁')) (e₂ := env₂.withVals (fun _ => Γ₂')) hs hb
        refine ITreeRel.pure ⟨hpp.1, hpp.2.1, fun s t ht => ?_⟩
        rw [hpp.2.2.1, hpp.2.2.2]
        apply hagreeB s t
        simp only [reorgExpandSymBTuple?] at hr; split at hr <;> try contradiction
        rw [htr] at hr; dsimp only at hr; split at hr <;> try contradiction
        simp only [hrep, Option.map_some, Option.some.injEq] at hr; subst hr
        simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at ht
        have hfrom1 : tebStateHasTypedSym Ω₁ s t = true ∨ (s, t) ∈ (Ω.freshSymsList elemTys.length).zip elemTys := by
          rcases ht with hlocan | ⟨A', hA', e', he', he'T⟩
          · exact .inl (by simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inl hlocan)
          · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
            rcases tebExpandSymTupleInEntries_hasTypedSym σ (Ω.freshSymsList elemTys.length) elemTys s t A.entries he' he'T with ⟨e, he, het⟩ | hm
            · exact .inl (by simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨A, hA, e, he, het⟩)
            · exact .inr hm
        rcases hfrom1 with h1 | hm
        · rcases tebLoanTarget_replaceWithVal?_hasTypedSym hrep h1 with h0 | hnew
          · exact .inl h0
          · right
            simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnew
            rcases hnew with ⟨f, hf, hft⟩
            obtain ⟨⟨σᵢ, τᵢ⟩, hm', rfl⟩ := List.mem_map.mp hf
            obtain ⟨rfl, rfl⟩ := tebVal_mkSym_hasTypedSym σᵢ s τᵢ t hft; exact hm'
        · exact .inr hm
  | expandSymStruct t =>
    dsimp only at hex
    cases hr : reorgExpandSymStruct? krate opaqueAdts Ω t <;> rw [hr] at hex <;> try contradiction
    cases htr : t.read? Ω <;> rw [htr] at hex <;> try contradiction
    rename_i vt; cases vt <;> try contradiction
    rename_i σ ty_t; cases ty_t <;> try contradiction
    rename_i id rs ts cs trs
    dsimp only at hex
    cases hadt : structAdtFields? krate opaqueAdts id rs ts cs trs <;> rw [hadt] at hex <;> try contradiction
    rename_i p; rcases p with ⟨var?, fieldTys⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
    rename_i Ω_end
    have hst := tebLoanTarget_read?_hasTypedSym htr (by simp [tebValHasTypedSym] :
      tebValHasTypedSym σ (.adt id rs ts cs trs) (.sym σ (.adt id rs ts cs trs)) = true)
    dsimp only; rw [hv σ (.adt id rs ts cs trs) hst]
    have hmemΩ' : ∀ s t, tebStateHasTypedSym Ω_end s t = true →
        tebStateHasTypedSym Ω s t = true ∨ (s, t) ∈ (Ω.freshSymsList fieldTys.length).zip fieldTys := by
      intro s t ht
      simp only [reorgExpandSymStruct?] at hr; split at hr <;> try contradiction
      rw [htr] at hr; dsimp only at hr; rw [hadt] at hr; dsimp only at hr; split at hr <;> try contradiction
      rcases tebLoanTarget_replaceWithVal?_hasTypedSym hr ht with h0 | hnew
      · exact .inl h0
      · right
        cases var? <;> dsimp only at hnew <;>
          simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnew <;>
          rcases hnew with ⟨f, hf, hft⟩ <;>
          obtain ⟨⟨σᵢ, τᵢ⟩, hm', rfl⟩ := List.mem_map.mp hf <;>
          (simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hft; rcases hft with ⟨rfl, rfl⟩; exact hm')
    cases env₂.vals σ (.adt id rs ts cs trs) with
    | none => exact ITreeRel.ub _ _
    | some a_adt =>
      cases var? with
      | none =>
        dsimp only
        cases hu : ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt with
        | none => exact ITreeRel.ub _ _
        | some tup =>
          dsimp only
          cases hbs : bindSymsRightProd? ctx (Ω.freshSymsList fieldTys.length) fieldTys tup env₁.vals with
          | none =>
            have hbs2 : bindSymsRightProd? ctx (Ω.freshSymsList fieldTys.length) fieldTys tup env₂.vals = none := by
              cases h₂ : bindSymsRightProd? ctx (Ω.freshSymsList fieldTys.length) fieldTys tup env₂.vals with
              | none => rfl
              | some _ =>
                have hsome := (tebBindSymsRightProd?_isSome_iff ctx (Ω.freshSymsList fieldTys.length) fieldTys tup env₁.vals env₂.vals).mpr (by simp [h₂])
                exact absurd hsome (by simp [hbs])
            rw [hbs2]; exact ITreeRel.ub _ _
          | some Γ₁' =>
            obtain ⟨Γ₂', hbs2, hagreeB⟩ := tebBindSymsRightProd?_agree_of_list ctx hv hbs
            rw [hbs2]; exact ITreeRel.pure ⟨hs, hb, fun s t ht => hagreeB s t (hmemΩ' s t ht)⟩
      | some vid =>
        dsimp only
        cases hu : ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt with
        | none => exact ITreeRel.ub _ _
        | some varRes =>
          rcases varRes with ⟨_, _, ⟨fts, tup⟩⟩
          dsimp only
          cases hbs : bindSymPairsTyped? ctx ((Ω.freshSymsList fieldTys.length).zip fieldTys) (unpackRightProd ctx fts tup) env₁.vals with
          | none =>
            have hbs2 : bindSymPairsTyped? ctx ((Ω.freshSymsList fieldTys.length).zip fieldTys) (unpackRightProd ctx fts tup) env₂.vals = none := by
              cases h₂ : bindSymPairsTyped? ctx ((Ω.freshSymsList fieldTys.length).zip fieldTys) (unpackRightProd ctx fts tup) env₂.vals with
              | none => rfl
              | some _ =>
                have hsome := (tebBindSymPairsTyped?_isSome_iff ctx ((Ω.freshSymsList fieldTys.length).zip fieldTys) (unpackRightProd ctx fts tup) env₁.vals env₂.vals).mpr (by simp [h₂])
                exact absurd hsome (by simp [hbs])
            rw [hbs2]; exact ITreeRel.ub _ _
          | some Γ₁' =>
            obtain ⟨Γ₂', hbs2, hagreeB⟩ := tebBindSymPairsTyped?_agree_of_list ctx hv hbs
            rw [hbs2]; exact ITreeRel.pure ⟨hs, hb, fun s t ht => hagreeB s t (hmemΩ' s t ht)⟩
  | expandSymBStruct t =>
    dsimp only at hex
    cases hr : reorgExpandSymBStruct? krate opaqueAdts Ω t <;> rw [hr] at hex <;> try contradiction
    rename_i Ω_end
    cases htr : t.read? Ω <;> rw [htr] at hex <;> try contradiction
    rename_i vt; cases vt <;> try contradiction
    rename_i σ ty_t; cases ty_t <;> try contradiction
    rename_i id rs ts cs trs
    dsimp only at hex
    cases hadt : structAdtFields? krate opaqueAdts id rs ts cs trs <;> rw [hadt] at hex <;> try contradiction
    rename_i p; rcases p with ⟨var?, fieldTys⟩
    dsimp only at hex
    split at hex <;> try contradiction
    rename_i Ω₁ hrep
    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
    have hst := tebLoanTarget_read?_hasTypedSym htr (by simp [tebValHasTypedSym] :
      tebValHasTypedSym σ (.adt id rs ts cs trs) (.symB σ (.adt id rs ts cs trs)) = true)
    dsimp only; rw [hv σ (.adt id rs ts cs trs) hst]
    have hmemΩ' : ∀ s t, tebStateHasTypedSym Ω_end s t = true →
        tebStateHasTypedSym Ω s t = true ∨ (s, t) ∈ (Ω.freshSymsList fieldTys.length).zip fieldTys := by
      intro s t ht
      simp only [reorgExpandSymBStruct?] at hr; split at hr <;> try contradiction
      rw [htr] at hr; dsimp only at hr; rw [hadt] at hr; dsimp only at hr; split at hr <;> try contradiction
      simp only [Option.map_eq_some_iff] at hr
      rcases hr with ⟨Ω₁', hrep', rfl⟩
      have hEq1 : Ω₁' = Ω₁ := by cases var? <;> (rw [hrep] at hrep'; cases hrep'; rfl)
      subst Ω₁'
      simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at ht
      have hfrom1 : tebStateHasTypedSym Ω₁ s t = true ∨ (s, t) ∈ (Ω.freshSymsList fieldTys.length).zip fieldTys := by
        rcases ht with hlocan | ⟨A', hA', e', he', he'T⟩
        · exact .inl (by simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inl hlocan)
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
          rcases tebExpandSymStructInEntries_hasTypedSym σ (Ω.freshSymsList fieldTys.length) fieldTys s t A.entries he' he'T with ⟨e, he, het⟩ | hm
          · exact .inl (by simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨A, hA, e, he, het⟩)
          · exact .inr hm
      rcases hfrom1 with h1 | hm
      · rcases tebLoanTarget_replaceWithVal?_hasTypedSym hrep h1 with h0 | hnew
        · exact .inl h0
        · right
          cases var? <;> dsimp only at hnew <;>
            simp only [tebValHasTypedSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hnew <;>
            rcases hnew with ⟨f, hf, hft⟩ <;>
            obtain ⟨⟨σᵢ, τᵢ⟩, hm', rfl⟩ := List.mem_map.mp hf <;>
            (obtain ⟨rfl, rfl⟩ := tebVal_mkSym_hasTypedSym σᵢ s τᵢ t hft; exact hm')
      · exact .inr hm
    cases env₂.vals σ (.adt id rs ts cs trs) with
    | none => exact ITreeRel.ub _ _
    | some a_adt =>
      cases var? with
      | none =>
        dsimp only
        cases hu : ctx.adtCodec.unpackStruct? id rs ts cs trs fieldTys a_adt with
        | none => exact ITreeRel.ub _ _
        | some tup =>
          dsimp only
          cases hbs : bindSymsRightProd? ctx (Ω.freshSymsList fieldTys.length) fieldTys tup env₁.vals with
          | none =>
            have hbs2 : bindSymsRightProd? ctx (Ω.freshSymsList fieldTys.length) fieldTys tup env₂.vals = none := by
              cases h₂ : bindSymsRightProd? ctx (Ω.freshSymsList fieldTys.length) fieldTys tup env₂.vals with
              | none => rfl
              | some _ =>
                have hsome := (tebBindSymsRightProd?_isSome_iff ctx (Ω.freshSymsList fieldTys.length) fieldTys tup env₁.vals env₂.vals).mpr (by simp [h₂])
                exact absurd hsome (by simp [hbs])
            rw [hbs2]; exact ITreeRel.ub _ _
          | some Γ₁' =>
            obtain ⟨Γ₂', hbs2, hagreeB⟩ := tebBindSymsRightProd?_agree_of_list ctx hv hbs
            rw [hbs2]
            have hpp := tebPrePackAdtBacks_congr ctx Ω₁.abs σ id rs ts cs trs none fieldTys tup
              ((Ω.freshSymsList fieldTys.length).zip fieldTys)
              (e₁ := env₁.withVals (fun _ => Γ₁')) (e₂ := env₂.withVals (fun _ => Γ₂')) hs hb
            refine ITreeRel.pure ⟨hpp.1, hpp.2.1, fun s t ht => ?_⟩
            rw [hpp.2.2.1, hpp.2.2.2]; exact hagreeB s t (hmemΩ' s t ht)
      | some p =>
        rcases p with ⟨vid, _⟩
        dsimp only
        cases hu : ctx.adtCodec.unpackVariant? id rs ts cs trs a_adt with
        | none => exact ITreeRel.ub _ _
        | some varRes =>
          rcases varRes with ⟨_, _, ⟨fts, tup⟩⟩
          dsimp only
          cases hbs : bindSymPairsTyped? ctx ((Ω.freshSymsList fieldTys.length).zip fieldTys) (unpackRightProd ctx fts tup) env₁.vals with
          | none =>
            have hbs2 : bindSymPairsTyped? ctx ((Ω.freshSymsList fieldTys.length).zip fieldTys) (unpackRightProd ctx fts tup) env₂.vals = none := by
              cases h₂ : bindSymPairsTyped? ctx ((Ω.freshSymsList fieldTys.length).zip fieldTys) (unpackRightProd ctx fts tup) env₂.vals with
              | none => rfl
              | some _ =>
                have hsome := (tebBindSymPairsTyped?_isSome_iff ctx ((Ω.freshSymsList fieldTys.length).zip fieldTys) (unpackRightProd ctx fts tup) env₁.vals env₂.vals).mpr (by simp [h₂])
                exact absurd hsome (by simp [hbs])
            rw [hbs2]; exact ITreeRel.ub _ _
          | some Γ₁' =>
            obtain ⟨Γ₂', hbs2, hagreeB⟩ := tebBindSymPairsTyped?_agree_of_list ctx hv hbs
            rw [hbs2]
            have hpp := tebPrePackAdtBacks_congr ctx Ω₁.abs σ id rs ts cs trs (some vid) fts tup
              ((Ω.freshSymsList fieldTys.length).zip fieldTys)
              (e₁ := env₁.withVals (fun _ => Γ₁')) (e₂ := env₂.withVals (fun _ => Γ₂')) hs hb
            refine ITreeRel.pure ⟨hpp.1, hpp.2.1, fun s t ht => ?_⟩
            rw [hpp.2.2.1, hpp.2.2.2]; exact hagreeB s t (hmemΩ' s t ht)
  | expandSymBox t =>
    dsimp only at hex
    cases hr : reorgExpandSymBox? Ω t <;> rw [hr] at hex <;> try contradiction
    cases htr : t.read? Ω <;> rw [htr] at hex <;> try contradiction
    rename_i vt; cases vt <;> try contradiction
    rename_i σ ty_t; cases ty_t <;> try contradiction
    rename_i innerTy
    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
    have hst := tebLoanTarget_read?_hasTypedSym htr (by simp [tebValHasTypedSym] :
      tebValHasTypedSym σ (.box innerTy) (.sym σ (.box innerTy)) = true)
    dsimp only; rw [hv σ (.box innerTy) hst]
    cases env₂.vals σ (.box innerTy) with
    | none => exact ITreeRel.ub _ _
    | some a_box =>
      refine ITreeRel.pure ⟨hs, hb, ?_⟩
      apply (hv.insert Ω.freshSym innerTy _).mono
      intro s t ht
      simp only [reorgExpandSymBox?] at hr; split at hr <;> try contradiction
      rw [htr] at hr; dsimp only at hr; split at hr <;> try contradiction
      rcases tebLoanTarget_replaceWithVal?_hasTypedSym hr ht with h0 | hnew
      · exact .inl h0
      · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hnew
        exact .inr ⟨hnew.1.symm, hnew.2.symm⟩
  | expandSymBBox t =>
    dsimp only at hex
    cases hr : reorgExpandSymBBox? Ω t <;> rw [hr] at hex <;> try contradiction
    cases htr : t.read? Ω <;> rw [htr] at hex <;> try contradiction
    rename_i vt; cases vt <;> try contradiction
    rename_i σ ty_t; cases ty_t <;> try contradiction
    rename_i innerTy
    dsimp only at hex
    cases hrep : t.replaceWithVal? Ω (.box (SymVal.mkSym Ω.freshSym innerTy)) <;>
      rw [hrep] at hex <;> try contradiction
    rename_i Ω₁
    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
    have hst := tebLoanTarget_read?_hasTypedSym htr (by simp [tebValHasTypedSym] :
      tebValHasTypedSym σ (.box innerTy) (.symB σ (.box innerTy)) = true)
    dsimp only; rw [hv σ (.box innerTy) hst]
    cases env₂.vals σ (.box innerTy) with
    | none => exact ITreeRel.ub _ _
    | some a_box =>
      have hpp := tebPrePackBoxBacks_congr ctx Ω₁.abs σ Ω.freshSym innerTy
        (e₁ := env₁.insertVal Ω.freshSym innerTy (cast (ctx.carrier_box innerTy) a_box))
        (e₂ := env₂.insertVal Ω.freshSym innerTy (cast (ctx.carrier_box innerTy) a_box)) hs hb
      refine ITreeRel.pure ⟨hpp.1, hpp.2.1, ?_⟩
      rw [hpp.2.2.1, hpp.2.2.2]
      apply (hv.insert Ω.freshSym innerTy _).mono
      intro s t ht
      simp only [reorgExpandSymBBox?] at hr; split at hr <;> try contradiction
      rw [htr] at hr; dsimp only at hr; split at hr <;> try contradiction
      simp only [hrep, Option.map_some, Option.some.injEq] at hr; subst hr
      simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at ht
      have hfrom1 : tebStateHasTypedSym Ω₁ s t = true ∨ (s = Ω.freshSym ∧ t = innerTy) := by
        rcases ht with hlocan | ⟨A', hA', e', he', he'T⟩
        · exact .inl (by simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inl hlocan)
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
          rcases tebExpandSymBoxInEntries_hasTypedSym σ Ω.freshSym innerTy s t A.entries he' he'T with ⟨e, he, het⟩ | hm
          · exact .inl (by simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨A, hA, e, he, het⟩)
          · exact .inr hm
      rcases hfrom1 with h1 | hm
      · rcases tebLoanTarget_replaceWithVal?_hasTypedSym hrep h1 with h0 | hnew
        · exact .inl h0
        · exact .inr (tebVal_mkSym_hasTypedSym Ω.freshSym s innerTy t (by simpa [tebValHasTypedSym] using hnew))
      · exact .inr hm
  | expandSymRefMut h =>
    dsimp only at hex
    cases hr : reorgExpandSymRefMut? Ω h <;> rw [hr] at hex <;> try contradiction
    cases htr : h.read? Ω <;> rw [htr] at hex <;> try contradiction
    rename_i vt; cases vt <;> try contradiction
    rename_i σ ty_t; cases ty_t <;> try contradiction
    rename_i ρ innerTy rk; cases rk <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
    have hst := tebSymHole_read?_hasTypedSym htr (by simp [tebValHasTypedSym] :
      tebValHasTypedSym σ (.ref ρ innerTy .Mut) (.symB σ (.ref ρ innerTy .Mut)) = true)
    dsimp only; rw [hv σ (.ref ρ innerTy .Mut) hst]
    cases env₂.vals σ (.ref ρ innerTy .Mut) with
    | none => exact ITreeRel.ub _ _
    | some a_ref =>
      refine ITreeRel.pure ⟨hs, by funext k; simp only [SymExecEnv.insertBack, SymExecEnv.insertVal]; split <;> simp [hb], ?_⟩
      apply (hv.insert Ω.freshSym innerTy _).mono
      intro s t ht
      simp only [reorgExpandSymRefMut?] at hr; split at hr <;> try contradiction
      rw [htr] at hr; dsimp only at hr; split at hr <;> try contradiction
      simp only [Option.map_eq_some_iff] at hr
      rcases hr with ⟨Ω₁, hw, rfl⟩
      rcases tebStateHasTypedSym_pushAbs ht with h1 | ⟨e, he, het⟩
      · rcases tebSymHole_write?_hasTypedSym hw h1 with h0 | hbm
        · exact .inl h0
        · simp only [tebValHasTypedSym, Bool.and_eq_true, beq_iff_eq] at hbm
          exact .inr ⟨hbm.1.symm, hbm.2.symm⟩
      · rcases List.mem_cons.mp he with rfl | htl
        · simp [tebEntryHasTypedSym] at het
        · simp only [List.mem_singleton] at htl; subst htl; simp [tebEntryHasTypedSym] at het
  | expandSymRefShr t =>
    dsimp only at hex
    cases hr : reorgExpandSymRefShr? Ω t <;> rw [hr] at hex <;> try contradiction
    cases htr : t.read? Ω <;> rw [htr] at hex <;> try contradiction
    rename_i vt; cases vt <;> try contradiction
    rename_i σ ty_t; cases ty_t <;> try contradiction
    rename_i ρ innerTy rk; cases rk <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
    have hst := tebLoanTarget_read?_hasTypedSym htr (by simp [tebValHasTypedSym] :
      tebValHasTypedSym σ (.ref ρ innerTy .Shared) (.symB σ (.ref ρ innerTy .Shared)) = true)
    dsimp only; rw [hv σ (.ref ρ innerTy .Shared) hst]
    cases env₂.vals σ (.ref ρ innerTy .Shared) with
    | none => exact ITreeRel.ub _ _
    | some a_ref =>
      refine ITreeRel.pure ⟨hs, hb, ?_⟩
      apply (hv.insert Ω.freshSym innerTy _).mono
      intro s t ht
      simp only [reorgExpandSymRefShr?] at hr; split at hr <;> try contradiction
      rw [htr] at hr; dsimp only at hr; split at hr <;> try contradiction
      simp only [Option.map_eq_some_iff] at hr
      rcases hr with ⟨Ω₁, hrep, rfl⟩
      rcases tebStateHasTypedSym_pushAbs ht with h2 | ⟨e, he, het⟩
      · simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true] at h2
        have hfrom1 : tebStateHasTypedSym Ω₁ s t = true ∨ (s = Ω.freshSym ∧ t = innerTy) := by
          rcases h2 with hlocan | ⟨A', hA', e', he', he'T⟩
          · exact .inl (by simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inl hlocan)
          · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
            rcases tebExpandSymRefShrInEntries_hasTypedSym σ Ω.freshSym ρ innerTy s t A.entries he' he'T with ⟨e, he, het⟩ | hm
            · exact .inl (by simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨A, hA, e, he, het⟩)
            · exact .inr hm
        rcases hfrom1 with h1 | hm
        · rcases tebLoanTarget_replaceWithVal?_hasTypedSym hrep h1 with h0 | hbsh
          · exact .inl h0
          · simp [tebValHasTypedSym] at hbsh
        · exact .inr hm
      · rcases List.mem_cons.mp he with rfl | htl
        · simp [tebEntryHasTypedSym] at het
        · simp only [List.mem_singleton] at htl; subst htl
          simp only [tebEntryHasTypedSym] at het
          exact .inr (tebVal_mkSym_hasTypedSym Ω.freshSym s innerTy t het)
  | splitPendingMutBorrow h_loan h_bor pipeId R_reg =>
    dsimp only at hex
    cases hr : reorgSplitPendingMutBorrow? Ω h_loan h_bor pipeId R_reg <;> rw [hr] at hex <;> try contradiction
    cases hl : h_loan.read? Ω <;> rw [hl] at hex <;> try contradiction
    rename_i vl; cases vl <;> try contradiction
    cases hb' : h_bor.read? Ω <;> rw [hb'] at hex <;> try contradiction
    rename_i vb; cases vb <;> try contradiction
    rename_i ℓ ty_in ℓ' v_inner
    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
    have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω hv 32 v_inner ty_in (fun s t ht =>
      hv s t (tebSymHole_read?_hasTypedSym hb' (by simpa [tebValHasTypedSym] using ht)))
    dsimp only; rw [hev]
    cases evalSymValFn? krate opaqueAdts ctx Ω env₂.vals 32 v_inner ty_in with
    | none => exact ITreeRel.ub _ _
    | some a =>
      refine ITreeRel.pure ⟨by simp [SymExecEnv.insertBack, SymExecEnv.insertSlot, hs],
        by funext k; simp only [SymExecEnv.insertBack, SymExecEnv.insertSlot]; split <;> simp [hb],
        fun s t ht => hv s t ?_⟩
      simp only [reorgSplitPendingMutBorrow?] at hr
      cases h_loan with
      | symHole _ => cases hr
      | absHole oId idx C =>
        cases C with
        | hole =>
          dsimp only at hr; rw [hl, hb'] at hr; dsimp only at hr; split at hr <;> try contradiction
          cases hw1 : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) <;> rw [hw1] at hr <;> try contradiction
          rename_i Ω₁; dsimp only at hr; split at hr <;> try contradiction
          cases hw2 : (SymLoanTarget.absHole oId idx .hole).replaceWithVal? Ω₁ (splitPendingByTy R_reg v_inner ty_in).1 <;>
            rw [hw2] at hr <;> try contradiction
          rename_i Ω₂; dsimp only at hr
          cases hAp : Ω₂.findAbs? pipeId <;> rw [hAp] at hr <;> try contradiction
          rename_i Ap; dsimp only at hr; split at hr <;> try contradiction
          injection hr with hEq; subst hEq
          rename_i hc1 _ hc2
          simp only [Bool.and_eq_true] at hc1
          have hokSP := hc1.1.1.2
          have hmem2 : tebStateHasTypedSym Ω₂ s t = true ∨ tebValHasTypedSym s t v_inner = true := by
            rcases tebStateHasTypedSym_updateAbsEntries ht with h2 | ⟨e', he', het⟩
            · exact .inl h2
            · rcases List.mem_append.mp he' with hAp' | hnew
              · exact .inl (by
                  simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]
                  exact .inr ⟨Ap, List.mem_of_find?_eq_some hAp, e', hAp', het⟩)
              · exact .inr (tebSplitPendingByTy_hasTypedSym R_reg v_inner ty_in s t hokSP (.inr ⟨e', hnew, het⟩))
          rcases hmem2 with h2 | hv_in
          · rcases tebLoanTarget_replaceWithVal?_hasTypedSym hw2 h2 with h1 | h1'
            · rcases tebSymHole_write?_hasTypedSym hw1 h1 with h0 | hbot
              · exact h0
              · simp [tebValHasTypedSym] at hbot
            · exact tebSymHole_read?_hasTypedSym hb' (by
                simpa [tebValHasTypedSym] using tebSplitPendingByTy_hasTypedSym R_reg v_inner ty_in s t hokSP (.inl h1'))
          · exact tebSymHole_read?_hasTypedSym hb' (by simpa [tebValHasTypedSym] using hv_in)
        | _ => cases hr
  | splitPendingMutBorrowMulti h_loan h_bor targets =>
    dsimp only at hex
    cases hr : reorgSplitPendingMutBorrowMulti? Ω h_loan h_bor targets <;> rw [hr] at hex <;> try contradiction
    rename_i Ω_end
    cases h_loan with
    | symHole _ => contradiction
    | absHole outerId idx C =>
      cases C with
      | hole =>
        cases hl : (SymLoanTarget.absHole outerId idx .hole).read? Ω <;> rw [hl] at hex <;> try contradiction
        rename_i vl; cases vl <;> try contradiction
        cases hb' : h_bor.read? Ω <;> rw [hb'] at hex <;> try contradiction
        rename_i vb; cases vb <;> try contradiction
        rename_i ℓ ty_in ℓ' v_inner
        simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
        have hev := evalSymValFn?_congr (opaqueAdts := opaqueAdts) ctx Ω hv 32 v_inner ty_in (fun s t ht =>
          hv s t (tebSymHole_read?_hasTypedSym hb' (by simpa [tebValHasTypedSym] using ht)))
        dsimp only; rw [hev]
        cases evalSymValFn? krate opaqueAdts ctx Ω env₂.vals 32 v_inner ty_in with
        | none => exact ITreeRel.ub _ _
        | some a =>
          have hbf := tebFoldl_insertBack_congr targets
            (fun envAcc t =>
              let oldPipe := envAcc.backs t.pipeId
              envAcc.insertBack t.pipeId fun m => do
                let m₁ ← oldPipe m
                pure (splitPendingRelay ctx ℓ t.R_reg v_inner ty_in m₁))
            (fun a₁ a₂ t hs' hb' =>
              ⟨hs', by funext k; simp only [SymExecEnv.insertBack]; split <;> simp [hb'], rfl, rfl⟩)
            (e₁ := env₁.insertSlot (.loan ℓ) ty_in a)
            (e₂ := env₂.insertSlot (.loan ℓ) ty_in a)
            (by simp [SymExecEnv.insertSlot, hs]) (by simp [SymExecEnv.insertSlot, hb])
          have hmemΩ' : ∀ s t, tebStateHasTypedSym Ω_end s t = true → tebStateHasTypedSym Ω s t = true := by
            intro s t ht
            simp only [reorgSplitPendingMutBorrowMulti?] at hr
            rw [hl, hb'] at hr; dsimp only at hr
            split at hr <;> try contradiction
            rename_i hc
            simp only [Bool.and_eq_true, List.all_eq_true] at hc
            have hokSP := hc.1.2
            cases hw1 : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) <;> rw [hw1] at hr <;> try contradiction
            rename_i Ω₁; dsimp only at hr; split at hr <;> try contradiction
            cases hw2 : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
                (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 <;>
              rw [hw2] at hr <;> try contradiction
            rename_i Ω₂; dsimp only at hr; split at hr <;> try contradiction
            injection hr with hEq; subst hEq
            have hupdM : tebStateHasTypedSym Ω₂ s t = true ∨ tebValHasTypedSym s t v_inner = true := by
              simp only [tebStateHasTypedSym, updateAbsListMultiSplit, Bool.or_eq_true, List.any_eq_true] at ht
              rcases ht with hlocan | ⟨A', hA', e', he', het⟩
              · exact .inl (by simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inl hlocan)
              · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
                cases hf : targets.find? (fun tg => tg.pipeId == A.id) with
                | none =>
                  rw [hf] at he'; dsimp only at he'
                  exact .inl (by simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨A, hA, e', he', het⟩)
                | some tg =>
                  rw [hf] at he'; dsimp only at he'
                  rcases List.mem_append.mp he' with h1 | h2
                  · exact .inl (by simp only [tebStateHasTypedSym, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨A, hA, e', h1, het⟩)
                  · exact False.elim (by simpa [het] using tebSplitPendingByTyDag_snd_noTypedSym tg.R_reg v_inner ty_in s t h2)
            rcases hupdM with h2 | hv_in
            · rcases tebLoanTarget_replaceWithVal?_hasTypedSym hw2 h2 with h1 | h1'
              · rcases tebSymHole_write?_hasTypedSym hw1 h1 with h0 | hbot
                · exact h0
                · simp [tebValHasTypedSym] at hbot
              · exact tebSymHole_read?_hasTypedSym hb' (by
                  simpa [tebValHasTypedSym] using tebSplitPendingByTyDag_hasTypedSym _ v_inner ty_in s t hokSP (.inl h1'))
            · exact tebSymHole_read?_hasTypedSym hb' (by simpa [tebValHasTypedSym] using hv_in)
          have hagreeV : ∀ (g1 g2 : SymValEnv ctx), g1 = env₁.vals → g2 = env₂.vals →
              EnvValsAgreePred (fun s t => tebStateHasTypedSym Ω_end s t = true) g1 g2 := by
            rintro _ _ rfl rfl; exact fun s t ht => hv s t (hmemΩ' s t ht)
          dsimp only; split
          · exact ITreeRel.pure ⟨hbf.1, hbf.2.1, hagreeV _ _ hbf.2.2.1 hbf.2.2.2⟩
          · refine ITreeRel.pure ⟨hbf.1, ?_, hagreeV _ _ hbf.2.2.1 hbf.2.2.2⟩
            funext k; dsimp only [SymExecEnv.insertBack]
            split
            · funext m; exact congrArg (fun fn => fn >>= fun m₁ => pure (splitPendingRelay ctx ℓ _ v_inner ty_in m₁))
                (congrFun (congrFun hbf.2.1 outerId) m)
            · exact congrFun hbf.2.1 k
      | _ => contradiction
  | endAbsFlat aid =>
    dsimp only at hex
    cases hA : Ω.findAbs? aid <;> rw [hA] at hex <;> try contradiction
    rename_i A; dsimp only at hex; split at hex <;> try contradiction
    rw [Option.map_eq_some_iff] at hex
    rcases hex with ⟨⟨outSyms, Ω''⟩, hexR, hEq⟩
    injection hEq with h1 h2; subst h1; subst h2
    refine ITreeRel.mono (fun e₁ e₂ h => ⟨h.1, h.2.1, fun s t ht => h.2.2 s t ?_⟩)
      (tebExecEndAbsBack_congr ctx aid outSyms [] hs hb hv)
    rcases tebExtractReleaseAbsEntriesSyms?_hasTypedSym false aid A.entries (Ω.removeAbs aid) Ω'' outSyms s t hexR ht with hrm | hout
    · exact .inl (tebStateHasTypedSym_removeAbs hrm)
    · exact .inr hout
  | endAbsDag aid =>
    dsimp only at hex
    cases hA : Ω.findAbs? aid <;> rw [hA] at hex <;> try contradiction
    rename_i A; dsimp only at hex; split at hex <;> try contradiction
    rw [Option.map_eq_some_iff] at hex
    rcases hex with ⟨⟨outSyms, Ω_mid⟩, hexR, hEq⟩
    injection hEq with h1 h2; subst h1; subst h2
    refine ITreeRel.mono (fun e₁ e₂ h => ⟨h.1, h.2.1, fun s t ht => h.2.2 s t ?_⟩)
      (tebExecEndAbsBack_congr ctx aid outSyms _ hs hb hv)
    dsimp only at ht
    rw [tebStateHasTypedSym_removeParentAll] at ht
    rcases tebExtractReleaseAbsEntriesSyms?_hasTypedSym true aid A.entries (Ω.removeAbs aid) Ω_mid outSyms s t hexR ht with hrm | hout
    · exact .inl (tebStateHasTypedSym_removeAbs hrm)
    · exact .inr hout

theorem extractReorgTraceITree?_congr {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) :
    ∀ {tr : List ReorgStep} {Ω Ω' : SymState}
      {xf : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
      extractReorgTraceITree? krate opaqueAdts ctx Ω tr = some (Ω', xf) →
      ∀ {env₁ env₂ : SymExecEnv ctx}, EnvStateAgree Ω env₁ env₂ →
        ITreeRel (EnvStateAgree Ω') (xf env₁) (xf env₂)
  | [], Ω, Ω', xf, hex, env₁, env₂, hagree => by
    simp only [extractReorgTraceITree?] at hex
    split at hex <;> try contradiction
    simp only [Option.some.injEq, Prod.mk.injEq] at hex; rcases hex with ⟨rfl, rfl⟩
    exact ITreeRel.pure hagree
  | step :: rest, Ω, Ω', xf, hex, env₁, env₂, hagree => by
    dsimp only [extractReorgTraceITree?] at hex
    cases hs : extractReorgStepITree? krate opaqueAdts ctx Ω step with
    | none => rw [hs] at hex; cases hex
    | some p =>
      rcases p with ⟨Ω₁, xf₁⟩
      rw [hs, Option.map_eq_some_iff] at hex
      rcases hex with ⟨⟨Ω₂, xf₂⟩, hrest, hEq⟩
      injection hEq with h1 h2; subst h1; subst h2
      exact ITreeRel.bind (extractReorgStepITree?_congr ctx hs hagree) fun e₁ e₂ h1 =>
        extractReorgTraceITree?_congr ctx hrest h1

