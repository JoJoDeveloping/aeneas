/-
  Iris-Style Notations, `liftScalarResult` / Control-Flow Step Rules, and Step Automation Tactics
  (`Aeneas.ITree.Tactics`).

  Wave-1 automation layer (`M09`) built on `Proofs.Aeneas.ITree.WeakestPreLaws` and
  `Proofs.Aeneas.Std.ScalarDefs`:
  1. Scoped `ITREE_WP` notations (`ITREE_WP[MSpecs; TermPost] t @ M {{ r, Q }}`,
     `ITREE_WP[MSpecs] t @ M {{ r, Q }}`, `ITREE_WP t @ M {{ r, Q }}`) and lightweight unexpander.
  2. Abbreviation lemmas for `wpPure`, `wpPureWith`, `wpM`, `wpMWith`, and `itree_wp_simp`.
  3. `wpWith` / `wp` step rules for `liftScalarResult r` and `liftScalarResult r >>= k`
     (`.ok a`, `.error .undef`, panicking `.error e`, and `allowAbort_of_ne_undef` under
     `⊢ TermPost .Abort` and `r ≠ .error .undef`).
  4. Control-flow split helpers (`ite`, `dite`, `cond`, `Option.elim`, `Option.casesOn`,
     `Sum.elim`, `Sum.casesOn`, `Except.casesOn`, `Bool.casesOn`, `Nat.casesOn`).
  5. Iris ProofMode / raw BI step tactics (`wp_simp`, `wp_finish_pure`, `wp_val`, `wp_pures`,
     `wp_bind`, `wp_tau`, `wp_step_tau`, `wp_pure_step`, `wp_bind_step`, `wp_ret_step`,
     `wp_tau_step`, `wp_scalar_step`, `wp_steps`) and self-contained smoke theorem tests.
-/
import Lean
import Proofs.Aeneas.ITree.WeakestPreLaws
import Proofs.Aeneas.Std.ScalarDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.ITree

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open _root_.Iris _root_.Iris.Std _root_.Iris.BI _root_.Iris.ProofMode
open _root_.ITree (Effect Subeffect ITree ITreeF)
open _root_.MiniRust (TerminationInfo)
open _root_.MiniRust.Iris (termE)
open _root_.Aeneas.Std

/-! ## 1. Scoped `ITREE_WP` Notations & Lightweight Pretty-Printer -/

declare_syntax_cat itreeWpPostcondInner
syntax ident ", " term : itreeWpPostcondInner
syntax "_" ", " term : itreeWpPostcondInner
syntax term : itreeWpPostcondInner

declare_syntax_cat itreeWpPostcond
syntax "{" noWs "{ " itreeWpPostcondInner " }" noWs "}" : itreeWpPostcond

scoped syntax "ITREE_WP[" term "; " term "] " term:max " @ " term:max ppSpace itreeWpPostcond : term
scoped syntax "ITREE_WP[" term "; " term "] " term:max ppSpace itreeWpPostcond : term
scoped syntax "ITREE_WP[" term "] " term:max " @ " term:max ppSpace itreeWpPostcond : term
scoped syntax "ITREE_WP[" term "] " term:max ppSpace itreeWpPostcond : term
scoped syntax "ITREE_WP " term:max " @ " term:max ppSpace itreeWpPostcond : term
scoped syntax "ITREE_WP " term:max ppSpace itreeWpPostcond : term

private def parseItreePost (stx : TSyntax `itreeWpPostcond) : MacroM (TSyntax `term) := do
  match stx with
  | `(itreeWpPostcond| {{ $inner:itreeWpPostcondInner }}) =>
    match inner with
    | `(itreeWpPostcondInner| $r:ident, $Q:term) => `(fun $r => iprop($Q))
    | `(itreeWpPostcondInner| _, $Q:term) => `(fun _ => iprop($Q))
    | `(itreeWpPostcondInner| $Φ:term) => return Φ
    | _ => Macro.throwUnsupported
  | _ => Macro.throwUnsupported

macro_rules
  | `(ITREE_WP[$ms; $tp] $t @ $M $post:itreeWpPostcond) => do
    ``(wpWith $ms $M $tp $t $(← parseItreePost post))
  | `(ITREE_WP[$ms; $tp] $t $post:itreeWpPostcond) => do
    ``(wpWith $ms ⊤ $tp $t $(← parseItreePost post))
  | `(ITREE_WP[$ms] $t @ $M $post:itreeWpPostcond) => do
    ``(wp $ms $M $t $(← parseItreePost post))
  | `(ITREE_WP[$ms] $t $post:itreeWpPostcond) => do
    ``(wp $ms ⊤ $t $(← parseItreePost post))
  | `(ITREE_WP $t @ $M $post:itreeWpPostcond) => do
    ``(wpPure $M $t $(← parseItreePost post))
  | `(ITREE_WP $t $post:itreeWpPostcond) => do
    ``(wpPure ⊤ $t $(← parseItreePost post))

@[app_unexpander wpWith]
meta def unexpandWpWith : PrettyPrinter.Unexpander
  | `($_ $ms $M $tp $t $Φ) => do
    let inner : TSyntax `itreeWpPostcondInner ← match Φ with
      | `(fun $r:ident => iprop($Q)) => `(itreeWpPostcondInner| $r:ident, $Q:term)
      | `(fun $r:ident => $Q) => `(itreeWpPostcondInner| $r:ident, $Q:term)
      | _ => `(itreeWpPostcondInner| $Φ:term)
    let post : TSyntax `itreeWpPostcond ← `(itreeWpPostcond| {{ $inner }})
    let isNoErr := match tp with
      | `(NoErrPost) | `(fun $_ => iprop(False)) | `(fun $_ => False) => true
      | _ => false
    let isEmptyMs := match ms with
      | `(MagicSpecs.empty) => true
      | _ => false
    let isTop := match M with
      | `(⊤) => true
      | _ => false
    match isEmptyMs, isNoErr, isTop with
    | true, true, true => `(ITREE_WP $t $post:itreeWpPostcond)
    | true, true, false => `(ITREE_WP $t @ $M $post:itreeWpPostcond)
    | false, true, true => `(ITREE_WP[$ms] $t $post:itreeWpPostcond)
    | false, true, false => `(ITREE_WP[$ms] $t @ $M $post:itreeWpPostcond)
    | _, false, true => `(ITREE_WP[$ms; $tp] $t $post:itreeWpPostcond)
    | _, false, false => `(ITREE_WP[$ms; $tp] $t @ $M $post:itreeWpPostcond)
  | _ => throw ()

/-! ## 2. Abbreviation Lemmas (`wpPure`, `wpPureWith`, `wpM`, `wpMWith`) -/

section AbbrevLemmas

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {M : CoPset} {TermPost : TerminationInfo → IProp GF} {R S : Type}

@[simp] theorem wpPure_ret (r : R) (Φ : R → IProp GF) :
    wpPure M (.ret r) Φ = iprop(|={M}=> Φ r) := wpWith_ret r Φ
@[simp] theorem wpPure_pure (r : R) (Φ : R → IProp GF) :
    wpPure M (pure r) Φ = iprop(|={M}=> Φ r) := wpWith_pure r Φ
@[simp] theorem wpPure_tau (t' : ITree (termE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPure M (.tau t') Φ = iprop(|={M}=> ▷ wpPure M t' Φ) := wpWith_tau t' Φ
@[simp] theorem wpPure_term_eq (info : TerminationInfo) (Φ : R → IProp GF) :
    wpPure M (_root_.MiniRust.Iris.TermE.term info) Φ = iprop(|={M}=> False) := wpWith_term_eq info Φ
@[simp] theorem wpPure_panic (Φ : R → IProp GF) :
    wpPure M (panic : ITree (termE ⊕ₑ EmptyE) R) Φ = iprop(|={M}=> False) := wpWith_panic Φ
@[simp] theorem wpPure_ub (msg : String) (Φ : R → IProp GF) :
    wpPure M (ub msg : ITree (termE ⊕ₑ EmptyE) R) Φ = iprop(|={M}=> False) := wpWith_ub msg Φ
@[simp] theorem wpPure_exitStop (Φ : R → IProp GF) :
    wpPure M (exitStop : ITree (termE ⊕ₑ EmptyE) R) Φ = iprop(|={M}=> False) := wpWith_exitStop Φ
theorem wpPure_bind_eq (t : ITree (termE ⊕ₑ EmptyE) R) (k : R → ITree (termE ⊕ₑ EmptyE) S)
    (Φ : S → IProp GF) :
    wpPure M (t >>= k) Φ = wpPure M t (fun r => wpPure M (k r) Φ) := wpWith_bind_eq t k Φ
@[simp] theorem wpPure_pure_bind (r : R) (k : R → ITree (termE ⊕ₑ EmptyE) S) (Φ : S → IProp GF) :
    wpPure M (pure r >>= k) Φ = wpPure M (k r) Φ := wpWith_pure_bind r k Φ
@[simp] theorem wpPure_ret_bind (r : R) (k : R → ITree (termE ⊕ₑ EmptyE) S) (Φ : S → IProp GF) :
    wpPure M (.ret r >>= k) Φ = wpPure M (k r) Φ := wpWith_ret_bind r k Φ
@[simp] theorem wpPure_tau_bind (t' : ITree (termE ⊕ₑ EmptyE) R)
    (k : R → ITree (termE ⊕ₑ EmptyE) S) (Φ : S → IProp GF) :
    wpPure M (.tau t' >>= k) Φ = iprop(|={M}=> ▷ wpPure M (t' >>= k) Φ) := wpWith_tau_bind t' k Φ
@[simp] theorem wpPure_panic_bind (k : R → ITree (termE ⊕ₑ EmptyE) S) (Φ : S → IProp GF) :
    wpPure M ((panic : ITree (termE ⊕ₑ EmptyE) R) >>= k) Φ = iprop(|={M}=> False) := wpWith_panic_bind k Φ
@[simp] theorem wpPure_ub_bind (msg : String) (k : R → ITree (termE ⊕ₑ EmptyE) S) (Φ : S → IProp GF) :
    wpPure M ((ub msg : ITree (termE ⊕ₑ EmptyE) R) >>= k) Φ = iprop(|={M}=> False) := wpWith_ub_bind msg k Φ
@[simp] theorem wpPure_exitStop_bind (k : R → ITree (termE ⊕ₑ EmptyE) S) (Φ : S → IProp GF) :
    wpPure M ((exitStop : ITree (termE ⊕ₑ EmptyE) R) >>= k) Φ = iprop(|={M}=> False) := wpWith_exitStop_bind k Φ
@[simp] theorem wpPure_fupd (t : ITree (termE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPure M t (fun r => iprop(|={M}=> Φ r)) = wpPure M t Φ := wpWith_fupd t Φ
@[simp] theorem fupd_wpPure (t : ITree (termE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpPure M t Φ) = wpPure M t Φ := fupd_wpWith t Φ

theorem wpPure_loop_unfold {A B : Type}
    (body : A → ITree (termE ⊕ₑ EmptyE) (A ⊕ B)) (init : A) (Φ : B → IProp GF) :
    wpPure M (loop body init) Φ =
      wpPure M (body init) (fun | .inl a' => iprop(▷ wpPure M (loop body a') Φ) | .inr b => Φ b) :=
  wpWith_loop_unfold body init Φ

@[simp] theorem wpPureWith_ret (r : R) (Φ : R → IProp GF) :
    wpPureWith M TermPost (.ret r) Φ = iprop(|={M}=> Φ r) := wpWith_ret r Φ
@[simp] theorem wpPureWith_pure (r : R) (Φ : R → IProp GF) :
    wpPureWith M TermPost (pure r) Φ = iprop(|={M}=> Φ r) := wpWith_pure r Φ
@[simp] theorem wpPureWith_tau (t' : ITree (termE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPureWith M TermPost (.tau t') Φ = iprop(|={M}=> ▷ wpPureWith M TermPost t' Φ) := wpWith_tau t' Φ
theorem wpPureWith_bind_eq (t : ITree (termE ⊕ₑ EmptyE) R)
    (k : R → ITree (termE ⊕ₑ EmptyE) S) (Φ : S → IProp GF) :
    wpPureWith M TermPost (t >>= k) Φ = wpPureWith M TermPost t (fun r => wpPureWith M TermPost (k r) Φ) :=
  wpWith_bind_eq t k Φ

@[simp] theorem wpM_ret [HasMagicSpecs GF Eff] (r : R) (Φ : R → IProp GF) :
    wpM (Eff := Eff) M (.ret r) Φ = iprop(|={M}=> Φ r) := wpWith_ret r Φ
@[simp] theorem wpM_pure [HasMagicSpecs GF Eff] (r : R) (Φ : R → IProp GF) :
    wpM (Eff := Eff) M (pure r) Φ = iprop(|={M}=> Φ r) := wpWith_pure r Φ
@[simp] theorem wpM_tau [HasMagicSpecs GF Eff] (t' : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpM M (.tau t') Φ = iprop(|={M}=> ▷ wpM M t' Φ) := wpWith_tau t' Φ
@[simp] theorem wpM_term_eq [HasMagicSpecs GF Eff] (info : TerminationInfo) (Φ : R → IProp GF) :
    wpM (Eff := Eff) M (_root_.MiniRust.Iris.TermE.term info) Φ = iprop(|={M}=> False) := wpWith_term_eq info Φ
@[simp] theorem wpM_panic [HasMagicSpecs GF Eff] (Φ : R → IProp GF) :
    wpM (Eff := Eff) M (panic : ITree (termE ⊕ₑ Eff) R) Φ = iprop(|={M}=> False) := wpWith_panic Φ
@[simp] theorem wpM_ub [HasMagicSpecs GF Eff] (msg : String) (Φ : R → IProp GF) :
    wpM (Eff := Eff) M (ub msg : ITree (termE ⊕ₑ Eff) R) Φ = iprop(|={M}=> False) := wpWith_ub msg Φ
@[simp] theorem wpM_exitStop [HasMagicSpecs GF Eff] (Φ : R → IProp GF) :
    wpM (Eff := Eff) M (exitStop : ITree (termE ⊕ₑ Eff) R) Φ = iprop(|={M}=> False) := wpWith_exitStop Φ
theorem wpM_bind_eq [HasMagicSpecs GF Eff] (t : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpM M (t >>= k) Φ = wpM M t (fun r => wpM M (k r) Φ) := wpWith_bind_eq t k Φ
@[simp] theorem wpM_pure_bind [HasMagicSpecs GF Eff] (r : R) (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpM M (pure r >>= k) Φ = wpM M (k r) Φ := wpWith_pure_bind r k Φ
@[simp] theorem wpM_ret_bind [HasMagicSpecs GF Eff] (r : R) (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpM M (.ret r >>= k) Φ = wpM M (k r) Φ := wpWith_ret_bind r k Φ
@[simp] theorem wpM_tau_bind [HasMagicSpecs GF Eff] (t' : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpM M (.tau t' >>= k) Φ = iprop(|={M}=> ▷ wpM M (t' >>= k) Φ) := wpWith_tau_bind t' k Φ
@[simp] theorem wpM_panic_bind [HasMagicSpecs GF Eff] (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpM M ((panic : ITree (termE ⊕ₑ Eff) R) >>= k) Φ = iprop(|={M}=> False) := wpWith_panic_bind k Φ
@[simp] theorem wpM_ub_bind [HasMagicSpecs GF Eff] (msg : String) (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpM M ((ub msg : ITree (termE ⊕ₑ Eff) R) >>= k) Φ = iprop(|={M}=> False) := wpWith_ub_bind msg k Φ
@[simp] theorem wpM_exitStop_bind [HasMagicSpecs GF Eff] (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpM M ((exitStop : ITree (termE ⊕ₑ Eff) R) >>= k) Φ = iprop(|={M}=> False) := wpWith_exitStop_bind k Φ
@[simp] theorem wpM_fupd [HasMagicSpecs GF Eff] (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpM M t (fun r => iprop(|={M}=> Φ r)) = wpM M t Φ := wpWith_fupd t Φ
@[simp] theorem fupd_wpM [HasMagicSpecs GF Eff] (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpM M t Φ) = wpM M t Φ := fupd_wpWith t Φ

theorem wpM_loop_unfold [HasMagicSpecs GF Eff] {A B : Type}
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (init : A) (Φ : B → IProp GF) :
    wpM M (loop body init) Φ =
      wpM M (body init) (fun | .inl a' => iprop(▷ wpM M (loop body a') Φ) | .inr b => Φ b) :=
  wpWith_loop_unfold body init Φ

@[simp] theorem wpMWith_ret [HasMagicSpecs GF Eff] (r : R) (Φ : R → IProp GF) :
    wpMWith (Eff := Eff) M TermPost (.ret r) Φ = iprop(|={M}=> Φ r) := wpWith_ret r Φ
@[simp] theorem wpMWith_pure [HasMagicSpecs GF Eff] (r : R) (Φ : R → IProp GF) :
    wpMWith (Eff := Eff) M TermPost (pure r) Φ = iprop(|={M}=> Φ r) := wpWith_pure r Φ
@[simp] theorem wpMWith_tau [HasMagicSpecs GF Eff] (t' : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpMWith M TermPost (.tau t') Φ = iprop(|={M}=> ▷ wpMWith M TermPost t' Φ) := wpWith_tau t' Φ
theorem wpMWith_bind_eq [HasMagicSpecs GF Eff] (t : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpMWith M TermPost (t >>= k) Φ = wpMWith M TermPost t (fun r => wpMWith M TermPost (k r) Φ) :=
  wpWith_bind_eq t k Φ

end AbbrevLemmas

/-! ## 3. Pure `ITree` & `ScalarResult` Normalization Lemmas (`itree_wp_simp`) -/

/-- Simp attribute for pure `ITree`, `ScalarResult`, and `wpWith` normalization rules. -/
register_simp_attr itree_wp_simp

section PureAndScalarNorm

@[simp] theorem itree_pure_bind {E : Effect.{0}} {R S : Type} (r : R) (k : R → ITree E S) :
    ((pure r : ITree E R) >>= k) = k r := LawfulMonad.pure_bind r k
@[simp] theorem itree_bind_assoc {E : Effect.{0}} {R S T : Type}
    (t : ITree E R) (k₁ : R → ITree E S) (k₂ : S → ITree E T) :
    ((t >>= k₁) >>= k₂) = (t >>= fun r => k₁ r >>= k₂) := LawfulMonad.bind_assoc t k₁ k₂
@[simp] theorem itree_ret_bind' {E : Effect.{0}} {R S : Type} (r : R) (k : R → ITree E S) :
    ((ITree.ret r : ITree E R) >>= k) = k r := _root_.ITree.itree_ret_bind r k
@[simp] theorem itree_bind_pure_right {E : Effect.{0}} {R : Type} (t : ITree E R) :
    (t >>= pure) = t := bind_ret_right t

theorem itree_ite_bind {E : Effect.{0}} {R S : Type}
    {c : Prop} [Decidable c] (t₁ t₂ : ITree E R) (k : R → ITree E S) :
    ((if c then t₁ else t₂) >>= k) = if c then (t₁ >>= k) else (t₂ >>= k) := by split <;> rfl
theorem itree_dite_bind {E : Effect.{0}} {R S : Type}
    {c : Prop} [Decidable c] (t₁ : c → ITree E R) (t₂ : ¬ c → ITree E R) (k : R → ITree E S) :
    ((if h : c then t₁ h else t₂ h) >>= k) = if h : c then (t₁ h >>= k) else (t₂ h >>= k) := by split <;> rfl
theorem itree_cond_bind {E : Effect.{0}} {R S : Type}
    (b : Bool) (t₁ t₂ : ITree E R) (k : R → ITree E S) :
    (cond b t₁ t₂ >>= k) = cond b (t₁ >>= k) (t₂ >>= k) := by cases b <;> rfl
theorem itree_option_elim_bind {E : Effect.{0}} {α R S : Type}
    (o : Option α) (t_none : ITree E R) (t_some : α → ITree E R) (k : R → ITree E S) :
    (Option.elim o t_none t_some >>= k) = Option.elim o (t_none >>= k) (fun a => t_some a >>= k) := by
  cases o <;> rfl
theorem itree_sum_elim_bind {E : Effect.{0}} {α β R S : Type}
    (f : α → ITree E R) (g : β → ITree E R) (s : α ⊕ β) (k : R → ITree E S) :
    (Sum.elim f g s >>= k) = Sum.elim (fun a => f a >>= k) (fun b => g b >>= k) s := by cases s <;> rfl

@[simp] theorem liftScalarResult_ok_bind {E : Effect.{0}} [termE -< E]
    {α β : Type} (a : α) (k : α → ITree E β) :
    (liftScalarResult (.ok a) : ITree E α) >>= k = k a := by
  rw [liftScalarResult_ok, LawfulMonad.pure_bind]

@[simp] theorem liftScalarResult_undef_bind {E : Effect.{0}} [termE -< E]
    {α β : Type} (k : α → ITree E β) :
    (liftScalarResult (.error .undef) : ITree E α) >>= k =
      MiniRust.Iris.TermE.term (.Ub "Aeneas undef") := by
  rw [liftScalarResult_undef, MiniRust.Iris.TermE.term_bind]

theorem liftScalarResult_error_ne_undef {E : Effect.{0}} [termE -< E]
    {α : Type} {e : ScalarError} (he : e ≠ .undef) :
    (liftScalarResult (.error e) : ITree E α) = panic := by
  cases e with
  | undef => exact absurd rfl he
  | integerOverflow | divisionByZero | outOfBounds | panic => rfl

theorem liftScalarResult_error_ne_undef_bind {E : Effect.{0}} [termE -< E]
    {α β : Type} {e : ScalarError} (he : e ≠ .undef) (k : α → ITree E β) :
    (liftScalarResult (.error e) : ITree E α) >>= k = panic := by
  rw [liftScalarResult_error_ne_undef he, panic_bind]

@[simp] theorem liftScalarResult_integerOverflow_bind {E : Effect.{0}} [termE -< E]
    {α β : Type} (k : α → ITree E β) :
    (liftScalarResult (.error .integerOverflow) : ITree E α) >>= k = panic :=
  liftScalarResult_error_ne_undef_bind (by decide) k
@[simp] theorem liftScalarResult_divisionByZero_bind {E : Effect.{0}} [termE -< E]
    {α β : Type} (k : α → ITree E β) :
    (liftScalarResult (.error .divisionByZero) : ITree E α) >>= k = panic :=
  liftScalarResult_error_ne_undef_bind (by decide) k
@[simp] theorem liftScalarResult_outOfBounds_bind {E : Effect.{0}} [termE -< E]
    {α β : Type} (k : α → ITree E β) :
    (liftScalarResult (.error .outOfBounds) : ITree E α) >>= k = panic :=
  liftScalarResult_error_ne_undef_bind (by decide) k
@[simp] theorem liftScalarResult_panic_bind {E : Effect.{0}} [termE -< E]
    {α β : Type} (k : α → ITree E β) :
    (liftScalarResult (.error .panic) : ITree E α) >>= k = panic :=
  liftScalarResult_error_ne_undef_bind (by decide) k

@[simp] theorem ScalarResult.ofOption_some {α : Type} (e : ScalarError) (a : α) :
    ScalarResult.ofOption e (some a) = .ok a := rfl
@[simp] theorem ScalarResult.ofOption_none {α : Type} (e : ScalarError) :
    (ScalarResult.ofOption e none : ScalarResult α) = .error e := rfl
theorem ScalarResult.ofOption_ne_undef {α : Type} {e : ScalarError} (he : e ≠ .undef)
    (opt : Option α) : ScalarResult.ofOption e opt ≠ .error .undef := by
  cases opt <;> simp [ScalarResult.ofOption, he]
@[simp] theorem ScalarResult.toUb_ok {α : Type} (a : α) : ScalarResult.toUb (.ok a) = .ok a := rfl
@[simp] theorem ScalarResult.toUb_error {α : Type} (e : ScalarError) :
    (ScalarResult.toUb (.error e) : ScalarResult α) = .error .undef := rfl

section ScalarNeUndef

variable {ptrBits : Nat}

theorem UScalar.add_ne_undef {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.add lhs rhs ≠ .error .undef := ScalarResult.ofOption_ne_undef (by decide) _
theorem UScalar.sub_ne_undef {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.sub lhs rhs ≠ .error .undef := ScalarResult.ofOption_ne_undef (by decide) _
theorem UScalar.mul_ne_undef {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.mul lhs rhs ≠ .error .undef := ScalarResult.ofOption_ne_undef (by decide) _
theorem UScalar.div_ne_undef {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.div lhs rhs ≠ .error .undef := by unfold UScalar.div; split <;> simp
theorem UScalar.rem_ne_undef {ty : MiniRust.LLBC.UIntTy} (lhs rhs : UScalar ptrBits ty) :
    UScalar.rem lhs rhs ≠ .error .undef := by unfold UScalar.rem; split <;> simp
theorem UScalar.neg_ne_undef {ty : MiniRust.LLBC.UIntTy} (x : UScalar ptrBits ty) :
    UScalar.neg x ≠ .error .undef := by unfold UScalar.neg; split <;> simp
theorem UScalar.shl_ne_undef {ty : MiniRust.LLBC.UIntTy} (lhs : UScalar ptrBits ty) (rhs : Nat) :
    UScalar.shl lhs rhs ≠ .error .undef := by unfold UScalar.shl; split <;> simp
theorem UScalar.shlInt_ne_undef {ty : MiniRust.LLBC.UIntTy} (lhs : UScalar ptrBits ty) (rhs : Int) :
    UScalar.shlInt lhs rhs ≠ .error .undef := by unfold UScalar.shlInt; split <;> simp
theorem UScalar.shr_ne_undef {ty : MiniRust.LLBC.UIntTy} (lhs : UScalar ptrBits ty) (rhs : Nat) :
    UScalar.shr lhs rhs ≠ .error .undef := by unfold UScalar.shr; split <;> simp
theorem UScalar.shrInt_ne_undef {ty : MiniRust.LLBC.UIntTy} (lhs : UScalar ptrBits ty) (rhs : Int) :
    UScalar.shrInt lhs rhs ≠ .error .undef := by unfold UScalar.shrInt; split <;> simp

theorem IScalar.add_ne_undef {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar.add lhs rhs ≠ .error .undef := ScalarResult.ofOption_ne_undef (by decide) _
theorem IScalar.sub_ne_undef {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar.sub lhs rhs ≠ .error .undef := ScalarResult.ofOption_ne_undef (by decide) _
theorem IScalar.mul_ne_undef {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar.mul lhs rhs ≠ .error .undef := ScalarResult.ofOption_ne_undef (by decide) _
theorem IScalar.div_ne_undef {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar.div lhs rhs ≠ .error .undef := by
  unfold IScalar.div; repeat (first | split | (intro h; cases h))
theorem IScalar.rem_ne_undef {ty : MiniRust.LLBC.IntTy} (lhs rhs : IScalar ptrBits ty) :
    IScalar.rem lhs rhs ≠ .error .undef := by
  unfold IScalar.rem; repeat (first | split | (intro h; cases h))
theorem IScalar.neg_ne_undef {ty : MiniRust.LLBC.IntTy} (x : IScalar ptrBits ty) :
    IScalar.neg x ≠ .error .undef := by unfold IScalar.neg; split <;> simp
theorem IScalar.shl_ne_undef {ty : MiniRust.LLBC.IntTy} (lhs : IScalar ptrBits ty) (rhs : Nat) :
    IScalar.shl lhs rhs ≠ .error .undef := by unfold IScalar.shl; split <;> simp
theorem IScalar.shlInt_ne_undef {ty : MiniRust.LLBC.IntTy} (lhs : IScalar ptrBits ty) (rhs : Int) :
    IScalar.shlInt lhs rhs ≠ .error .undef := by unfold IScalar.shlInt; split <;> simp
theorem IScalar.shr_ne_undef {ty : MiniRust.LLBC.IntTy} (lhs : IScalar ptrBits ty) (rhs : Nat) :
    IScalar.shr lhs rhs ≠ .error .undef := by unfold IScalar.shr; split <;> simp
theorem IScalar.shrInt_ne_undef {ty : MiniRust.LLBC.IntTy} (lhs : IScalar ptrBits ty) (rhs : Int) :
    IScalar.shrInt lhs rhs ≠ .error .undef := by unfold IScalar.shrInt; split <;> simp

end ScalarNeUndef

end PureAndScalarNorm

/-! ## 4. `wpWith` / `wp` `liftScalarResult` Step Rules -/

section LiftScalarResultRules

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF} {α β : Type}

/-! ### `r = .ok a` Step Rules -/

theorem wpWith_liftScalarResult_ok_eq {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult r) Φ = iprop(|={M}=> Φ a) := by
  subst hr; rw [liftScalarResult_ok, wpWith_pure]

theorem wp_liftScalarResult_ok_eq {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (Φ : α → IProp GF) :
    wp MSpecs M (liftScalarResult r) Φ = iprop(|={M}=> Φ a) :=
  wpWith_liftScalarResult_ok_eq hr Φ

theorem wpWith_liftScalarResult_ok {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (Φ : α → IProp GF) :
    Φ a ⊢ wpWith MSpecs M TermPost (liftScalarResult r) Φ := by
  rw [wpWith_liftScalarResult_ok_eq hr]; exact fupd_intro

theorem wp_liftScalarResult_ok {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (Φ : α → IProp GF) :
    Φ a ⊢ wp MSpecs M (liftScalarResult r) Φ :=
  wpWith_liftScalarResult_ok hr Φ

theorem wpWith_liftScalarResult_ok_bind_eq {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ =
      wpWith MSpecs M TermPost (k a) Φ := by
  subst hr; rw [liftScalarResult_ok_bind]

theorem wp_liftScalarResult_ok_bind_eq {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wp MSpecs M (liftScalarResult r >>= k) Φ = wp MSpecs M (k a) Φ :=
  wpWith_liftScalarResult_ok_bind_eq hr k Φ

theorem wpWith_liftScalarResult_ok_bind {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (k a) Φ ⊢
      wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ := by
  rw [wpWith_liftScalarResult_ok_bind_eq hr]

theorem wp_liftScalarResult_ok_bind {r : ScalarResult α} {a : α} (hr : r = .ok a)
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wp MSpecs M (k a) Φ ⊢ wp MSpecs M (liftScalarResult r >>= k) Φ :=
  wpWith_liftScalarResult_ok_bind hr k Φ

@[simp] theorem wpWith_liftScalarResult_ok_lit (a : α) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult (.ok a)) Φ = iprop(|={M}=> Φ a) :=
  wpWith_liftScalarResult_ok_eq rfl Φ
@[simp] theorem wp_liftScalarResult_ok_lit (a : α) (Φ : α → IProp GF) :
    wp MSpecs M (liftScalarResult (.ok a)) Φ = iprop(|={M}=> Φ a) :=
  wpWith_liftScalarResult_ok_lit a Φ
@[simp] theorem wpWith_liftScalarResult_ok_lit_bind (a : α)
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult (.ok a) >>= k) Φ =
      wpWith MSpecs M TermPost (k a) Φ :=
  wpWith_liftScalarResult_ok_bind_eq rfl k Φ
@[simp] theorem wp_liftScalarResult_ok_lit_bind (a : α)
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wp MSpecs M (liftScalarResult (.ok a) >>= k) Φ = wp MSpecs M (k a) Φ :=
  wpWith_liftScalarResult_ok_lit_bind a k Φ

/-! ### `.error .undef` and Panicking `.error e` Step Rules -/

theorem wpWith_liftScalarResult_undef_eq {r : ScalarResult α} (hr : r = .error .undef)
    (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult r) Φ =
      iprop(|={M}=> TermPost (.Ub "Aeneas undef")) := by
  subst hr; rw [liftScalarResult_undef, wpWith_term_eq]

theorem wpWith_liftScalarResult_undef {r : ScalarResult α} (hr : r = .error .undef)
    (Φ : α → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢ wpWith MSpecs M TermPost (liftScalarResult r) Φ := by
  rw [wpWith_liftScalarResult_undef_eq hr]; exact fupd_intro

theorem wpWith_liftScalarResult_undef_bind_eq {r : ScalarResult α} (hr : r = .error .undef)
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ =
      iprop(|={M}=> TermPost (.Ub "Aeneas undef")) := by
  subst hr; rw [liftScalarResult_undef_bind, wpWith_term_eq]

theorem wpWith_liftScalarResult_undef_bind {r : ScalarResult α} (hr : r = .error .undef)
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    TermPost (.Ub "Aeneas undef") ⊢ wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ := by
  rw [wpWith_liftScalarResult_undef_bind_eq hr]; exact fupd_intro

@[simp] theorem wpWith_liftScalarResult_undef_lit (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult (.error .undef)) Φ =
      iprop(|={M}=> TermPost (.Ub "Aeneas undef")) := wpWith_liftScalarResult_undef_eq rfl Φ
@[simp] theorem wpWith_liftScalarResult_undef_lit_bind
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult (.error .undef) >>= k) Φ =
      iprop(|={M}=> TermPost (.Ub "Aeneas undef")) := wpWith_liftScalarResult_undef_bind_eq rfl k Φ

theorem wpWith_liftScalarResult_panic_eq {r : ScalarResult α} {e : ScalarError}
    (hr : r = .error e) (he : e ≠ .undef) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult r) Φ = iprop(|={M}=> TermPost .Abort) := by
  subst hr; rw [liftScalarResult_error_ne_undef he, wpWith_panic]

theorem wpWith_liftScalarResult_panic {r : ScalarResult α} {e : ScalarError}
    (hr : r = .error e) (he : e ≠ .undef) (Φ : α → IProp GF) :
    TermPost .Abort ⊢ wpWith MSpecs M TermPost (liftScalarResult r) Φ := by
  rw [wpWith_liftScalarResult_panic_eq hr he]; exact fupd_intro

theorem wpWith_liftScalarResult_panic_bind_eq {r : ScalarResult α} {e : ScalarError}
    (hr : r = .error e) (he : e ≠ .undef) (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ = iprop(|={M}=> TermPost .Abort) := by
  subst hr; rw [liftScalarResult_error_ne_undef_bind he, wpWith_panic]

theorem wpWith_liftScalarResult_panic_bind {r : ScalarResult α} {e : ScalarError}
    (hr : r = .error e) (he : e ≠ .undef) (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    TermPost .Abort ⊢ wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ := by
  rw [wpWith_liftScalarResult_panic_bind_eq hr he]; exact fupd_intro

@[simp] theorem wpWith_liftScalarResult_integerOverflow_lit (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult (.error .integerOverflow)) Φ =
      iprop(|={M}=> TermPost .Abort) := wpWith_liftScalarResult_panic_eq rfl (by decide) Φ
@[simp] theorem wpWith_liftScalarResult_divisionByZero_lit (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult (.error .divisionByZero)) Φ =
      iprop(|={M}=> TermPost .Abort) := wpWith_liftScalarResult_panic_eq rfl (by decide) Φ
@[simp] theorem wpWith_liftScalarResult_outOfBounds_lit (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult (.error .outOfBounds)) Φ =
      iprop(|={M}=> TermPost .Abort) := wpWith_liftScalarResult_panic_eq rfl (by decide) Φ
@[simp] theorem wpWith_liftScalarResult_panic_lit (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult (.error .panic)) Φ =
      iprop(|={M}=> TermPost .Abort) := wpWith_liftScalarResult_panic_eq rfl (by decide) Φ
@[simp] theorem wpWith_liftScalarResult_integerOverflow_lit_bind
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult (.error .integerOverflow) >>= k) Φ =
      iprop(|={M}=> TermPost .Abort) := wpWith_liftScalarResult_panic_bind_eq rfl (by decide) k Φ
@[simp] theorem wpWith_liftScalarResult_divisionByZero_lit_bind
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult (.error .divisionByZero) >>= k) Φ =
      iprop(|={M}=> TermPost .Abort) := wpWith_liftScalarResult_panic_bind_eq rfl (by decide) k Φ
@[simp] theorem wpWith_liftScalarResult_outOfBounds_lit_bind
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult (.error .outOfBounds) >>= k) Φ =
      iprop(|={M}=> TermPost .Abort) := wpWith_liftScalarResult_panic_bind_eq rfl (by decide) k Φ
@[simp] theorem wpWith_liftScalarResult_panic_lit_bind
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    wpWith MSpecs M TermPost (liftScalarResult (.error .panic) >>= k) Φ =
      iprop(|={M}=> TermPost .Abort) := wpWith_liftScalarResult_panic_bind_eq rfl (by decide) k Φ

/-! ### Panic-Allowing `allowAbort_of_ne_undef` & General Split Rules -/

/-- Under panic-allowing `⊢ TermPost .Abort` and `r ≠ .error .undef`, steps any `ScalarResult`
    (automatically discharging all panicking `.error` variants while exposing `r = .ok a`
    to the continuation `k a`). -/
theorem wpWith_liftScalarResult_allowAbort_of_ne_undef
    (hpanic : ⊢ TermPost .Abort) {r : ScalarResult α} (hne : r ≠ .error .undef)
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    (∀ a, ⌜r = .ok a⌝ -∗ wpWith MSpecs M TermPost (k a) Φ) ⊢
      wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ := by
  cases hr : r with
  | ok a =>
    refine .trans ?_ (wpWith_liftScalarResult_ok_bind rfl k Φ)
    iintro H; iapply H $$ %a; ipureintro; rfl
  | error e =>
    have he : e ≠ .undef := fun h => hne (by subst h; exact hr)
    refine (affine.trans hpanic).trans (wpWith_liftScalarResult_panic_bind rfl he k Φ)

theorem wpWith_liftScalarResult_allowAbort_of_ne_undef_wand
    (hpanic : ⊢ TermPost .Abort) {r : ScalarResult α} (hne : r ≠ .error .undef)
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    ⊢@{IProp GF}
      (∀ a, ⌜r = .ok a⌝ -∗ wpWith MSpecs M TermPost (k a) Φ) -∗
      wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ :=
  entails_wand (wpWith_liftScalarResult_allowAbort_of_ne_undef hpanic hne k Φ)

/-- Non-bind variant of `wpWith_liftScalarResult_allowAbort_of_ne_undef`. -/
theorem wpWith_liftScalarResult_allowAbort_of_ne_undef_ret
    (hpanic : ⊢ TermPost .Abort) {r : ScalarResult α} (hne : r ≠ .error .undef)
    (Φ : α → IProp GF) :
    (∀ a, ⌜r = .ok a⌝ -∗ Φ a) ⊢ wpWith MSpecs M TermPost (liftScalarResult r) Φ := by
  cases hr : r with
  | ok a =>
    refine .trans ?_ (wpWith_liftScalarResult_ok rfl Φ)
    iintro H; iapply H $$ %a; ipureintro; rfl
  | error e =>
    have he : e ≠ .undef := fun h => hne (by subst h; exact hr)
    refine (affine.trans hpanic).trans (wpWith_liftScalarResult_panic rfl he Φ)

theorem wpWith_liftScalarResult_ofOption_allowAbort
    (hpanic : ⊢ TermPost .Abort) {e : ScalarError} (he : e ≠ .undef)
    (opt : Option α) (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    (∀ a, ⌜opt = some a⌝ -∗ wpWith MSpecs M TermPost (k a) Φ) ⊢
      wpWith MSpecs M TermPost (liftScalarResult (ScalarResult.ofOption e opt) >>= k) Φ := by
  refine .trans ?_
    (wpWith_liftScalarResult_allowAbort_of_ne_undef hpanic (ScalarResult.ofOption_ne_undef he opt) k Φ)
  iintro H %a %ha; iapply H $$ %a; ipureintro
  cases opt with
  | none => cases ha
  | some b => simp only [ScalarResult.ofOption, Except.ok.injEq] at ha; subst ha; rfl

/-- Unconditional 3-branch BI split for `liftScalarResult r >>= k`. -/
theorem wpWith_liftScalarResult_split (r : ScalarResult α)
    (k : α → ITree (termE ⊕ₑ Eff) β) (Φ : β → IProp GF) :
    iprop((∀ a, ⌜r = .ok a⌝ -∗ wpWith MSpecs M TermPost (k a) Φ) ∧
      (⌜r = .error .undef⌝ -∗ TermPost (.Ub "Aeneas undef")) ∧
      (⌜∃ e, r = .error e ∧ e ≠ .undef⌝ -∗ TermPost .Abort)) ⊢
      wpWith MSpecs M TermPost (liftScalarResult r >>= k) Φ := by
  cases hr : r with
  | ok a =>
    refine and_elim_l.trans (.trans ?_ (wpWith_liftScalarResult_ok_bind rfl k Φ))
    iintro H; iapply H $$ %a; ipureintro; rfl
  | error e =>
    cases e with
    | undef =>
      refine and_elim_r.trans (and_elim_l.trans (.trans ?_ (wpWith_liftScalarResult_undef_bind rfl k Φ)))
      iintro H; iapply H; ipureintro; rfl
    | integerOverflow | divisionByZero | outOfBounds | panic =>
      refine and_elim_r.trans (and_elim_r.trans (.trans ?_
        (wpWith_liftScalarResult_panic_bind rfl (by decide) k Φ)))
      iintro H; iapply H; ipureintro; exact ⟨_, rfl, by decide⟩

end LiftScalarResultRules

/-! ## 5. Conditional, `Option`, `Sum`, `Except`, and Match Split Helpers -/

section ControlFlowSplits

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF} {R : Type}

theorem wpWith_ite_eq {c : Prop} [Decidable c] (t₁ t₂ : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (if c then t₁ else t₂) Φ =
      if c then wpWith MSpecs M TermPost t₁ Φ else wpWith MSpecs M TermPost t₂ Φ := by split <;> rfl
theorem wp_ite_eq {c : Prop} [Decidable c] (t₁ t₂ : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wp MSpecs M (if c then t₁ else t₂) Φ = if c then wp MSpecs M t₁ Φ else wp MSpecs M t₂ Φ :=
  wpWith_ite_eq t₁ t₂ Φ

theorem wpWith_ite {c : Prop} [Decidable c] (t₁ t₂ : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((⌜c⌝ -∗ wpWith MSpecs M TermPost t₁ Φ) ∧ (⌜¬ c⌝ -∗ wpWith MSpecs M TermPost t₂ Φ)) ⊢
      wpWith MSpecs M TermPost (if c then t₁ else t₂) Φ := by
  by_cases hc : c
  · have heq : (if c then t₁ else t₂) = t₁ := by simp [hc]
    rw [heq]; refine and_elim_l.trans ?_; iintro H; iapply H; ipureintro; exact hc
  · have heq : (if c then t₁ else t₂) = t₂ := by simp [hc]
    rw [heq]; refine and_elim_r.trans ?_; iintro H; iapply H; ipureintro; exact hc

theorem wp_ite {c : Prop} [Decidable c] (t₁ t₂ : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((⌜c⌝ -∗ wp MSpecs M t₁ Φ) ∧ (⌜¬ c⌝ -∗ wp MSpecs M t₂ Φ)) ⊢
      wp MSpecs M (if c then t₁ else t₂) Φ := wpWith_ite t₁ t₂ Φ
theorem wpWith_ite_true {c : Prop} [Decidable c] (hc : c) (t₁ t₂ : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost t₁ Φ ⊢ wpWith MSpecs M TermPost (if c then t₁ else t₂) Φ := by
  simp only [hc, ↓reduceIte]; exact .rfl
theorem wpWith_ite_false {c : Prop} [Decidable c] (hc : ¬ c) (t₁ t₂ : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost t₂ Φ ⊢ wpWith MSpecs M TermPost (if c then t₁ else t₂) Φ := by
  simp only [hc, ↓reduceIte]; exact .rfl

theorem wpWith_dite_eq {c : Prop} [Decidable c]
    (t₁ : c → ITree (termE ⊕ₑ Eff) R) (t₂ : ¬ c → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (if h : c then t₁ h else t₂ h) Φ =
      if h : c then wpWith MSpecs M TermPost (t₁ h) Φ else wpWith MSpecs M TermPost (t₂ h) Φ := by
  split <;> rfl
theorem wp_dite_eq {c : Prop} [Decidable c]
    (t₁ : c → ITree (termE ⊕ₑ Eff) R) (t₂ : ¬ c → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wp MSpecs M (if h : c then t₁ h else t₂ h) Φ =
      if h : c then wp MSpecs M (t₁ h) Φ else wp MSpecs M (t₂ h) Φ := wpWith_dite_eq t₁ t₂ Φ

theorem wpWith_dite {c : Prop} [Decidable c]
    (t₁ : c → ITree (termE ⊕ₑ Eff) R) (t₂ : ¬ c → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((∀ h : c, wpWith MSpecs M TermPost (t₁ h) Φ) ∧
      (∀ h : ¬ c, wpWith MSpecs M TermPost (t₂ h) Φ)) ⊢
      wpWith MSpecs M TermPost (if h : c then t₁ h else t₂ h) Φ := by
  by_cases hc : c
  · simp only [hc, ↓reduceDIte]; refine and_elim_l.trans ?_; iintro H; iapply H $$ %hc
  · simp only [hc, ↓reduceDIte]; refine and_elim_r.trans ?_; iintro H; iapply H $$ %hc

theorem wp_dite {c : Prop} [Decidable c]
    (t₁ : c → ITree (termE ⊕ₑ Eff) R) (t₂ : ¬ c → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((∀ h : c, wp MSpecs M (t₁ h) Φ) ∧ (∀ h : ¬ c, wp MSpecs M (t₂ h) Φ)) ⊢
      wp MSpecs M (if h : c then t₁ h else t₂ h) Φ := wpWith_dite t₁ t₂ Φ

theorem wpWith_cond_eq (b : Bool) (t₁ t₂ : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (cond b t₁ t₂) Φ =
      cond b (wpWith MSpecs M TermPost t₁ Φ) (wpWith MSpecs M TermPost t₂ Φ) := by cases b <;> rfl
theorem wp_cond_eq (b : Bool) (t₁ t₂ : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wp MSpecs M (cond b t₁ t₂) Φ = cond b (wp MSpecs M t₁ Φ) (wp MSpecs M t₂ Φ) := wpWith_cond_eq b t₁ t₂ Φ
theorem wpWith_cond (b : Bool) (t₁ t₂ : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((⌜b = true⌝ -∗ wpWith MSpecs M TermPost t₁ Φ) ∧
      (⌜b = false⌝ -∗ wpWith MSpecs M TermPost t₂ Φ)) ⊢
      wpWith MSpecs M TermPost (cond b t₁ t₂) Φ := by
  cases b
  · refine and_elim_r.trans ?_; simp only [Bool.cond_false]; iintro H; iapply H; ipureintro; trivial
  · refine and_elim_l.trans ?_; simp only [Bool.cond_true]; iintro H; iapply H; ipureintro; trivial
theorem wp_cond (b : Bool) (t₁ t₂ : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((⌜b = true⌝ -∗ wp MSpecs M t₁ Φ) ∧ (⌜b = false⌝ -∗ wp MSpecs M t₂ Φ)) ⊢
      wp MSpecs M (cond b t₁ t₂) Φ := wpWith_cond b t₁ t₂ Φ

theorem wpWith_bool_casesOn_eq (b : Bool) (t_false t_true : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (Bool.casesOn b t_false t_true) Φ =
      Bool.casesOn b (wpWith MSpecs M TermPost t_false Φ) (wpWith MSpecs M TermPost t_true Φ) := by
  cases b <;> rfl
theorem wpWith_bool_casesOn (b : Bool) (t_false t_true : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((⌜b = false⌝ -∗ wpWith MSpecs M TermPost t_false Φ) ∧
      (⌜b = true⌝ -∗ wpWith MSpecs M TermPost t_true Φ)) ⊢
      wpWith MSpecs M TermPost (Bool.casesOn b t_false t_true) Φ := by
  cases b
  · refine and_elim_l.trans ?_; iintro H; iapply H; ipureintro; rfl
  · refine and_elim_r.trans ?_; iintro H; iapply H; ipureintro; rfl
theorem wp_bool_casesOn (b : Bool) (t_false t_true : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((⌜b = false⌝ -∗ wp MSpecs M t_false Φ) ∧ (⌜b = true⌝ -∗ wp MSpecs M t_true Φ)) ⊢
      wp MSpecs M (Bool.casesOn b t_false t_true) Φ := wpWith_bool_casesOn b t_false t_true Φ

theorem wpWith_option_elim_eq {α : Type} (o : Option α)
    (t_none : ITree (termE ⊕ₑ Eff) R) (t_some : α → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (Option.elim o t_none t_some) Φ =
      Option.elim o (wpWith MSpecs M TermPost t_none Φ) (fun a => wpWith MSpecs M TermPost (t_some a) Φ) := by
  cases o <;> rfl
theorem wp_option_elim_eq {α : Type} (o : Option α)
    (t_none : ITree (termE ⊕ₑ Eff) R) (t_some : α → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wp MSpecs M (Option.elim o t_none t_some) Φ =
      Option.elim o (wp MSpecs M t_none Φ) (fun a => wp MSpecs M (t_some a) Φ) :=
  wpWith_option_elim_eq o t_none t_some Φ

theorem wpWith_option_elim {α : Type} (o : Option α)
    (t_none : ITree (termE ⊕ₑ Eff) R) (t_some : α → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((⌜o = none⌝ -∗ wpWith MSpecs M TermPost t_none Φ) ∧
      (∀ a, ⌜o = some a⌝ -∗ wpWith MSpecs M TermPost (t_some a) Φ)) ⊢
      wpWith MSpecs M TermPost (Option.elim o t_none t_some) Φ := by
  cases ho : o with
  | none => refine and_elim_l.trans ?_; simp only [Option.elim_none]; iintro H; iapply H; ipureintro; trivial
  | some a => refine and_elim_r.trans ?_; simp only [Option.elim_some]; iintro H; iapply H $$ %a; ipureintro; rfl

theorem wp_option_elim {α : Type} (o : Option α)
    (t_none : ITree (termE ⊕ₑ Eff) R) (t_some : α → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((⌜o = none⌝ -∗ wp MSpecs M t_none Φ) ∧ (∀ a, ⌜o = some a⌝ -∗ wp MSpecs M (t_some a) Φ)) ⊢
      wp MSpecs M (Option.elim o t_none t_some) Φ := wpWith_option_elim o t_none t_some Φ
theorem wpWith_option_elim_none {α : Type} {o : Option α} (ho : o = none)
    (t_none : ITree (termE ⊕ₑ Eff) R) (t_some : α → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost t_none Φ ⊢ wpWith MSpecs M TermPost (Option.elim o t_none t_some) Φ := by
  subst ho; rfl
theorem wpWith_option_elim_some {α : Type} {o : Option α} {a : α} (ho : o = some a)
    (t_none : ITree (termE ⊕ₑ Eff) R) (t_some : α → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (t_some a) Φ ⊢ wpWith MSpecs M TermPost (Option.elim o t_none t_some) Φ := by
  subst ho; rfl

theorem wpWith_option_casesOn_eq {α : Type} (o : Option α)
    (t_none : ITree (termE ⊕ₑ Eff) R) (t_some : α → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (Option.casesOn o t_none t_some) Φ =
      Option.casesOn o (wpWith MSpecs M TermPost t_none Φ) (fun a => wpWith MSpecs M TermPost (t_some a) Φ) := by
  cases o <;> rfl
theorem wp_option_casesOn_eq {α : Type} (o : Option α)
    (t_none : ITree (termE ⊕ₑ Eff) R) (t_some : α → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wp MSpecs M (Option.casesOn o t_none t_some) Φ =
      Option.casesOn o (wp MSpecs M t_none Φ) (fun a => wp MSpecs M (t_some a) Φ) :=
  wpWith_option_casesOn_eq o t_none t_some Φ
theorem wpWith_option_casesOn {α : Type} (o : Option α)
    (t_none : ITree (termE ⊕ₑ Eff) R) (t_some : α → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((⌜o = none⌝ -∗ wpWith MSpecs M TermPost t_none Φ) ∧
      (∀ a, ⌜o = some a⌝ -∗ wpWith MSpecs M TermPost (t_some a) Φ)) ⊢
      wpWith MSpecs M TermPost (Option.casesOn o t_none t_some) Φ := by
  cases o with
  | none => refine and_elim_l.trans ?_; iintro H; iapply H; ipureintro; rfl
  | some a => refine and_elim_r.trans ?_; iintro H; iapply H $$ %a; ipureintro; rfl
theorem wp_option_casesOn {α : Type} (o : Option α)
    (t_none : ITree (termE ⊕ₑ Eff) R) (t_some : α → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((⌜o = none⌝ -∗ wp MSpecs M t_none Φ) ∧ (∀ a, ⌜o = some a⌝ -∗ wp MSpecs M (t_some a) Φ)) ⊢
      wp MSpecs M (Option.casesOn o t_none t_some) Φ := wpWith_option_casesOn o t_none t_some Φ

theorem wpWith_sum_elim_eq {α β : Type} (s : α ⊕ β)
    (f : α → ITree (termE ⊕ₑ Eff) R) (g : β → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (Sum.elim f g s) Φ =
      Sum.elim (fun a => wpWith MSpecs M TermPost (f a) Φ)
        (fun b => wpWith MSpecs M TermPost (g b) Φ) s := by cases s <;> rfl
theorem wpWith_sum_elim {α β : Type} (s : α ⊕ β)
    (f : α → ITree (termE ⊕ₑ Eff) R) (g : β → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((∀ a, ⌜s = .inl a⌝ -∗ wpWith MSpecs M TermPost (f a) Φ) ∧
      (∀ b, ⌜s = .inr b⌝ -∗ wpWith MSpecs M TermPost (g b) Φ)) ⊢
      wpWith MSpecs M TermPost (Sum.elim f g s) Φ := by
  cases hs : s with
  | inl a => refine and_elim_l.trans ?_; simp only [Sum.elim_inl]; iintro H; iapply H $$ %a; ipureintro; rfl
  | inr b => refine and_elim_r.trans ?_; simp only [Sum.elim_inr]; iintro H; iapply H $$ %b; ipureintro; rfl
theorem wp_sum_elim {α β : Type} (s : α ⊕ β)
    (f : α → ITree (termE ⊕ₑ Eff) R) (g : β → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((∀ a, ⌜s = .inl a⌝ -∗ wp MSpecs M (f a) Φ) ∧ (∀ b, ⌜s = .inr b⌝ -∗ wp MSpecs M (g b) Φ)) ⊢
      wp MSpecs M (Sum.elim f g s) Φ := wpWith_sum_elim s f g Φ
theorem wpWith_sum_casesOn {α β : Type} (s : α ⊕ β)
    (f : α → ITree (termE ⊕ₑ Eff) R) (g : β → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((∀ a, ⌜s = .inl a⌝ -∗ wpWith MSpecs M TermPost (f a) Φ) ∧
      (∀ b, ⌜s = .inr b⌝ -∗ wpWith MSpecs M TermPost (g b) Φ)) ⊢
      wpWith MSpecs M TermPost (Sum.casesOn s f g) Φ := wpWith_sum_elim s f g Φ
theorem wp_sum_casesOn {α β : Type} (s : α ⊕ β)
    (f : α → ITree (termE ⊕ₑ Eff) R) (g : β → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((∀ a, ⌜s = .inl a⌝ -∗ wp MSpecs M (f a) Φ) ∧ (∀ b, ⌜s = .inr b⌝ -∗ wp MSpecs M (g b) Φ)) ⊢
      wp MSpecs M (Sum.casesOn s f g) Φ := wpWith_sum_casesOn s f g Φ

theorem wpWith_except_casesOn {ε α : Type} (x : Except ε α)
    (f_err : ε → ITree (termE ⊕ₑ Eff) R) (f_ok : α → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((∀ e, ⌜x = .error e⌝ -∗ wpWith MSpecs M TermPost (f_err e) Φ) ∧
      (∀ a, ⌜x = .ok a⌝ -∗ wpWith MSpecs M TermPost (f_ok a) Φ)) ⊢
      wpWith MSpecs M TermPost (Except.casesOn x f_err f_ok) Φ := by
  cases hx : x with
  | error e => refine and_elim_l.trans ?_; iintro H; iapply H $$ %e; ipureintro; rfl
  | ok a => refine and_elim_r.trans ?_; iintro H; iapply H $$ %a; ipureintro; rfl
theorem wp_except_casesOn {ε α : Type} (x : Except ε α)
    (f_err : ε → ITree (termE ⊕ₑ Eff) R) (f_ok : α → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((∀ e, ⌜x = .error e⌝ -∗ wp MSpecs M (f_err e) Φ) ∧ (∀ a, ⌜x = .ok a⌝ -∗ wp MSpecs M (f_ok a) Φ)) ⊢
      wp MSpecs M (Except.casesOn x f_err f_ok) Φ := wpWith_except_casesOn x f_err f_ok Φ

theorem wpWith_nat_casesOn (n : Nat)
    (f_zero : ITree (termE ⊕ₑ Eff) R) (f_succ : Nat → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((⌜n = 0⌝ -∗ wpWith MSpecs M TermPost f_zero Φ) ∧
      (∀ m, ⌜n = m + 1⌝ -∗ wpWith MSpecs M TermPost (f_succ m) Φ)) ⊢
      wpWith MSpecs M TermPost (Nat.casesOn n f_zero f_succ) Φ := by
  cases n with
  | zero => refine and_elim_l.trans ?_; iintro H; iapply H; ipureintro; rfl
  | succ m => refine and_elim_r.trans ?_; iintro H; iapply H $$ %m; ipureintro; rfl
theorem wp_nat_casesOn (n : Nat)
    (f_zero : ITree (termE ⊕ₑ Eff) R) (f_succ : Nat → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop((⌜n = 0⌝ -∗ wp MSpecs M f_zero Φ) ∧ (∀ m, ⌜n = m + 1⌝ -∗ wp MSpecs M (f_succ m) Φ)) ⊢
      wp MSpecs M (Nat.casesOn n f_zero f_succ) Φ := wpWith_nat_casesOn n f_zero f_succ Φ

end ControlFlowSplits

/-! ## 6. Iris ProofMode & Raw BI Step Tactics -/

private def tryItreeWpSimpExt : TacticM Bool := do
  try
    evalTactic (← `(tactic| simp only [itree_wp_simp]))
    return true
  catch _ =>
    return false

/-- Normalize pure monadic `ITree` combinators in the goal without stepping `.tau` or `wpWith`. -/
elab "wp_simp" : tactic => do
  let c1 ← tryItreeWpSimpExt
  let c2 ← try
    evalTactic (← `(tactic|
      simp only [pure_eq_ret, bind_eq_bind,
        itree_pure_bind, itree_ret_bind', itree_bind_assoc, itree_bind_pure_right,
        _root_.ITree.itree_ret_bind, _root_.ITree.itree_tau_bind, _root_.ITree.itree_vis_bind,
        _root_.ITree.tau_bind, _root_.ITree.vis_bind,
        LawfulMonad.pure_bind, LawfulMonad.bind_assoc, bind_ret_right,
        panic_bind, ub_bind, exitStop_bind, MiniRust.Iris.TermE.term_bind,
        panic_map, ub_map, exitStop_map]))
    pure true
  catch _ => pure false
  if !c1 && !c2 then
    throwError "wp_simp: made no progress"

/-- Discharge `… ⊢ |={M}=> ⌜φ⌝` purely at the syntactic level (`FUpd.fupd ... (BIBase.pure ...)`)
    without invoking `isDefEq` / `FromPure` on arbitrary spatial or `▷` `IProp GF` goals. -/
private def wpFinishPureCore : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let (isPM, concl) ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    let fn := tgt.getAppFn
    let n := tgt.getAppNumArgs
    if fn.isConstOf ``_root_.Iris.ProofMode.Entails' && n == 4 then
      return (true, tgt.appArg!.consumeMData)
    else if fn.isConstOf ``_root_.Iris.BI.BIBase.Entails && n == 4 then
      return (false, tgt.appArg!.consumeMData)
    else if fn.isConstOf ``_root_.Iris.BI.BIBase.EmpValid && n == 3 then
      return (false, tgt.appArg!.consumeMData)
    else
      return (false, tgt)
  unless concl.isAppOfArity ``_root_.Iris.FUpd.fupd 5 do return
  let inner := (concl.getArg! 4).consumeMData
  unless inner.isAppOfArity ``_root_.Iris.BI.BIBase.pure 3 do return
  if isPM then
    evalTactic (← `(tactic|
      try (imodintro; ipureintro; first | done | rfl | trivial | decide | omega)))
  else
    evalTactic (← `(tactic|
      try (refine (_root_.Iris.BI.pure_intro ?_).trans _root_.Iris.fupd_intro;
           first | done | rfl | trivial | decide | omega)))

elab "wp_finish_pure" : tactic => wpFinishPureCore

/-- Enter Iris ProofMode if the main goal is raw `EmpValid` (`⊢ ...`) or raw `Entails` (`P ⊢ ...`). -/
private def wpEnterProofModeCore : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let kind ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    let fn := tgt.getAppFn
    let n := tgt.getAppNumArgs
    if fn.isConstOf ``_root_.Iris.ProofMode.Entails' && n == 4 then return 0
    else if fn.isConstOf ``_root_.Iris.BI.BIBase.EmpValid && n == 3 then return 1
    else if fn.isConstOf ``_root_.Iris.BI.BIBase.Entails && n == 4 then return 2
    else return 3
  if kind == 1 then evalTactic (← `(tactic| istart))
  else if kind == 2 then evalTactic (← `(tactic| iintro _Hpre))

/-- If the main goal conclusion is `⌜φ⌝` inside ProofMode, try discharging it via `iassumption`
    or `ipureintro`. -/
private def wpTryCloseLeafCore : TacticM Unit := do
  evalTactic (← `(tactic| try iassumption))
  if (← getGoals).isEmpty then return
  let g ← getMainGoal
  let isPureConcl ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    let fn := tgt.getAppFn
    let n := tgt.getAppNumArgs
    if fn.isConstOf ``_root_.Iris.ProofMode.Entails' && n == 4 then
      return tgt.appArg!.consumeMData.isAppOfArity ``_root_.Iris.BI.BIBase.pure 3
    else return false
  if isPureConcl then
    evalTactic (← `(tactic| try (ipureintro; first | done | rfl | trivial | decide | omega)))

/-- Reduce a `wpWith` / `wp` / `wpM` / `wpPure` leaf (`.ret`, `pure`, `panic`, `ub`, `exitStop`,
    `TermE.term`) and discharge trivial pure postconditions `|={M}=> ⌜φ⌝`. -/
macro "wp_val" : tactic =>
  `(tactic|
    (try simp only [wpWith_ret, wp_ret, wpPure_ret, wpPureWith_ret, wpM_ret, wpMWith_ret,
      wpWith_pure, wp_pure, wpPure_pure, wpPureWith_pure, wpM_pure, wpMWith_pure,
      wpWith_panic, wp_panic, wpPure_panic, wpM_panic,
      wpWith_ub, wp_ub, wpPure_ub, wpM_ub,
      wpWith_exitStop, wp_exitStop, wpPure_exitStop, wpM_exitStop,
      wpWith_term_eq, wp_term_eq, wpPure_term_eq, wpM_term_eq,
      fupd_wpWith, fupd_wp, fupd_wpPure, fupd_wpM, fupd_idem_eq];
     wp_finish_pure))

/-- Simplify pure monadic `ITree` steps (`pure`, `ret`, `bind`, `panic`, `ub`, `exitStop`) and
    `wp` leaf/absorption rules, automatically discharging trivial pure postconditions. -/
elab "wp_pures" : tactic => do
  let _ ← tryItreeWpSimpExt
  evalTactic (← `(tactic|
    (try simp only [pure_eq_ret, bind_eq_bind,
      itree_pure_bind, itree_ret_bind', itree_bind_assoc, itree_bind_pure_right,
      _root_.ITree.itree_ret_bind, _root_.ITree.itree_tau_bind, _root_.ITree.itree_vis_bind,
      _root_.ITree.tau_bind, _root_.ITree.vis_bind,
      LawfulMonad.pure_bind, LawfulMonad.bind_assoc, bind_ret_right,
      panic_bind, ub_bind, exitStop_bind, MiniRust.Iris.TermE.term_bind,
      panic_map, ub_map, exitStop_map,
      wpWith_ret, wp_ret, wpPure_ret, wpPureWith_ret, wpM_ret, wpMWith_ret,
      wpWith_pure, wp_pure, wpPure_pure, wpPureWith_pure, wpM_pure, wpMWith_pure,
      wpWith_panic, wp_panic, wpPure_panic, wpM_panic,
      wpWith_ub, wp_ub, wpPure_ub, wpM_ub,
      wpWith_exitStop, wp_exitStop, wpPure_exitStop, wpM_exitStop,
      wpWith_term_eq, wp_term_eq, wpPure_term_eq, wpM_term_eq,
      wpWith_pure_bind, wp_pure_bind, wpPure_pure_bind, wpM_pure_bind,
      wpWith_ret_bind, wp_ret_bind, wpPure_ret_bind, wpM_ret_bind,
      wpWith_panic_bind, wpWith_ub_bind, wpWith_exitStop_bind, wpWith_term_bind,
      wpPure_panic_bind, wpPure_ub_bind, wpPure_exitStop_bind,
      wpM_panic_bind, wpM_ub_bind, wpM_exitStop_bind,
      fupd_wpWith, fupd_wp, fupd_wpPure, fupd_wpM,
      wpWith_fupd, wp_fupd, wpPure_fupd, wpM_fupd, fupd_idem_eq];
     wp_finish_pure)))

/-- Normalize one pure monadic step (`pure a >>= k`, `.ret a >>= k`, `bind_assoc`, `bind_pure`,
    `panic >>= k`, `ub >>= k`, `exitStop >>= k`, `fupd` absorption) without splitting arbitrary
    `t >>= k` or stepping `.tau` / `liftScalarResult`. Fails if no reduction applies. -/
elab "wp_pure_step" : tactic => do
  let c1 ← tryItreeWpSimpExt
  let c2 ← try
    evalTactic (← `(tactic|
      simp only [
        itree_pure_bind, itree_ret_bind', itree_bind_assoc, itree_bind_pure_right,
        _root_.ITree.itree_ret_bind, _root_.ITree.itree_tau_bind, _root_.ITree.tau_bind,
        LawfulMonad.pure_bind, LawfulMonad.bind_assoc, bind_ret_right,
        panic_bind, ub_bind, exitStop_bind, MiniRust.Iris.TermE.term_bind,
        panic_map, ub_map, exitStop_map,
        wpWith_pure_bind, wp_pure_bind, wpPure_pure_bind, wpM_pure_bind,
        wpWith_ret_bind, wp_ret_bind, wpPure_ret_bind, wpM_ret_bind,
        wpWith_panic_bind, wpWith_ub_bind, wpWith_exitStop_bind, wpWith_term_bind,
        wpPure_panic_bind, wpPure_ub_bind, wpPure_exitStop_bind,
        wpM_panic_bind, wpM_ub_bind, wpM_exitStop_bind,
        fupd_wpWith, fupd_wp, fupd_wpPure, fupd_wpM,
        wpWith_fupd, wp_fupd, wpPure_fupd, wpM_fupd, fupd_idem_eq]))
    pure true
  catch _ => pure false
  if !c1 && !c2 then
    throwError "wp_pure_step: made no progress"

/-- Apply `WP-bind` to the outermost `t >>= k` in the WP goal (after associating nested binds). -/
macro "wp_bind_step" : tactic =>
  `(tactic|
    (try simp only [itree_bind_assoc, LawfulMonad.bind_assoc];
     first
       | rw [wp_bind_eq] | erw [wp_bind_eq]
       | rw [wpPure_bind_eq] | erw [wpPure_bind_eq]
       | rw [wpPureWith_bind_eq] | erw [wpPureWith_bind_eq]
       | rw [wpM_bind_eq] | erw [wpM_bind_eq]
       | rw [wpMWith_bind_eq] | erw [wpMWith_bind_eq]
       | rw [wpWith_bind_eq] | erw [wpWith_bind_eq]))

/-- Alias for `wp_bind_step`. -/
macro "wp_bind" : tactic => `(tactic| wp_bind_step)

/-- Unfold one `.tau` constructor in the WP goal to `|={M}=> ▷ wpWith ...`. -/
macro "wp_tau" : tactic =>
  `(tactic|
    (first
       | rw [wp_tau] | erw [wp_tau]
       | rw [wpPure_tau] | erw [wpPure_tau]
       | rw [wpPureWith_tau] | erw [wpPureWith_tau]
       | rw [wpM_tau] | erw [wpM_tau]
       | rw [wpMWith_tau] | erw [wpMWith_tau]
       | rw [wpWith_tau] | erw [wpWith_tau]
       | rw [wp_tau_bind] | erw [wp_tau_bind]
       | rw [wpPure_tau_bind] | erw [wpPure_tau_bind]
       | rw [wpM_tau_bind] | erw [wpM_tau_bind]
       | rw [wpWith_tau_bind] | erw [wpWith_tau_bind]
       | rw [wpWith_loopAux_tau] | erw [wpWith_loopAux_tau]
       | rw [wpWith_loopAux_ret_inl] | erw [wpWith_loopAux_ret_inl]))

/-- Unfold one `.tau` constructor and step past `|={M}=> ▷` inside Iris ProofMode (or raw BI). -/
elab "wp_tau_step" : tactic => do
  evalTactic (← `(tactic| wp_tau))
  wpEnterProofModeCore
  evalTactic (← `(tactic| imodintro))
  evalTactic (← `(tactic| inext))

/-- Alias for `wp_tau_step`. -/
macro "wp_step_tau" : tactic => `(tactic| wp_tau_step)

/-- Step a leaf `wpWith` / `wp` / `wpM` / `wpPure` (`.ret`, `pure`, `panic`, `ub`, `exitStop`,
    `TermE.term`), enter ProofMode if needed, strip `|={M}=>`, and discharge `iassumption` or
    trivial pure conclusions. Fails if the goal is not a WP leaf. -/
elab "wp_ret_step" : tactic => do
  evalTactic (← `(tactic|
    simp only [wpWith_ret, wp_ret, wpPure_ret, wpPureWith_ret, wpM_ret, wpMWith_ret,
      wpWith_pure, wp_pure, wpPure_pure, wpPureWith_pure, wpM_pure, wpMWith_pure,
      wpWith_panic, wp_panic, wpPure_panic, wpM_panic,
      wpWith_ub, wp_ub, wpPure_ub, wpM_ub,
      wpWith_exitStop, wp_exitStop, wpPure_exitStop, wpM_exitStop,
      wpWith_term_eq, wp_term_eq, wpPure_term_eq, wpM_term_eq,
      wpWith_loopAux_ret_inr]))
  wpEnterProofModeCore
  evalTactic (← `(tactic| try imodintro))
  wpTryCloseLeafCore

private def getBIWrapper? (tgt : Expr) : Option (Expr × Expr) :=
  let tgt := tgt.consumeMData
  let fn := tgt.getAppFn
  let n := tgt.getAppNumArgs
  if (fn.isConstOf ``_root_.Iris.ProofMode.Entails' && n == 4) ||
     (fn.isConstOf ``_root_.Iris.BI.BIBase.Entails && n == 4) ||
     (fn.isConstOf ``_root_.Iris.BI.BIBase.EmpValid && n == 3) then
    some (tgt.appFn!, tgt.appArg!.consumeMData)
  else
    none

private def applyBIEntailsGoal (g : MVarId) (Q : Expr) (pf : Expr) : TacticM Unit := do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let fn := tgt.getAppFn
  let n := tgt.getAppNumArgs
  if (fn.isConstOf ``_root_.Iris.ProofMode.Entails' && n == 4) ||
     (fn.isConstOf ``_root_.Iris.BI.BIBase.Entails && n == 4) ||
     (fn.isConstOf ``_root_.Iris.BI.BIBase.EmpValid && n == 3) then
    let newTgt := tgt.appFn!.app Q
    let m ← mkFreshExprSyntheticOpaqueMVar newTgt (← g.getTag)
    let transPf ← mkAppM ``_root_.Iris.BI.BIBase.Entails.trans #[m, pf]
    g.assign transPf
    replaceMainGoal [m.mvarId!]
  else
    throwError "wp_scalar_step: unsupported goal shape"

private def replaceBIConclEq (g : MVarId) (Q : Expr) (heq : Expr) : TacticM Unit := do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let newTgt := tgt.appFn!.app Q
  let tgtEq ← mkAppM ``congrArg #[tgt.appFn!, heq]
  let g' ← g.replaceTargetEq newTgt tgtEq
  replaceMainGoal [g']

/-- Step `liftScalarResult r` or `liftScalarResult r >>= k` in `wpWith` / `wp` / `wpM` / `wpPure`:
    1. Reduces literal `.ok`, `.error .undef`, and panicking `.error` constructors.
    2. Searches the local context for `h : r = .ok a`, `h : r = .error .undef`, or
       `h : r = .error e` (`e ≠ .undef`).
    3. Otherwise, under `hpanic : ⊢ TermPost .Abort` (in context or pure `True`) and
       `hne : r ≠ .error .undef` (in context, `ScalarResult.ofOption`, or `UScalar`/`IScalar` op),
       applies `wpWith_liftScalarResult_allowAbort_of_ne_undef`. -/
elab "wp_scalar_step" : tactic => do
  let litChanged ← try
    evalTactic (← `(tactic|
      simp only [wpWith_liftScalarResult_ok_lit_bind, wp_liftScalarResult_ok_lit_bind,
        wpWith_liftScalarResult_ok_lit, wp_liftScalarResult_ok_lit,
        wpWith_liftScalarResult_undef_lit_bind, wpWith_liftScalarResult_undef_lit,
        wpWith_liftScalarResult_integerOverflow_lit_bind,
        wpWith_liftScalarResult_divisionByZero_lit_bind,
        wpWith_liftScalarResult_outOfBounds_lit_bind,
        wpWith_liftScalarResult_panic_lit_bind,
        wpWith_liftScalarResult_integerOverflow_lit,
        wpWith_liftScalarResult_divisionByZero_lit,
        wpWith_liftScalarResult_outOfBounds_lit,
        wpWith_liftScalarResult_panic_lit]))
    pure true
  catch _ =>
    pure false
  if litChanged then return
  let g ← getMainGoal
  let matched ← g.withContext do
    let tgt := (← instantiateMVars (← g.getType)).consumeMData
    let some (_, concl) := getBIWrapper? tgt | return false
    let conclR ← withTransparency .reducible (whnf concl)
    let some #[_gf, _hlc, _inst, _eff, _retTy, mspecs, m, termPost, t, post] :=
        conclR.appM? ``wpWith | return false
    let tR ← instantiateMVars t
    let (isBind, rExpr, kExpr?) ← do
      if let some args := tR.appM? ``Bind.bind then
        let lhs ← instantiateMVars args[4]!
        let rhs ← instantiateMVars args[5]!
        if let some lArgs := lhs.appM? ``liftScalarResult then pure (true, lArgs[3]!, some rhs)
        else pure (false, lhs, none)
      else if let some args := tR.appM? ``_root_.ITree.ITree.bind then
        let lhs ← instantiateMVars args[3]!
        let rhs ← instantiateMVars args[4]!
        if let some lArgs := lhs.appM? ``liftScalarResult then pure (true, lArgs[3]!, some rhs)
        else pure (false, lhs, none)
      else if let some lArgs := tR.appM? ``liftScalarResult then
        pure (false, lArgs[3]!, none)
      else
        pure (false, tR, none)
    let isScalar ← if isBind then pure true else pure ((tR.appM? ``liftScalarResult).isSome)
    unless isScalar do return false
    let lctx ← getLCtx
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let lty ← instantiateMVars ldecl.type
      if let some eqArgs := lty.appM? ``Eq then
        let lhs := eqArgs[1]!
        let rhs := eqArgs[2]!
        if ← withNewMCtxDepth (isDefEq rExpr lhs) then
          if let some okArgs := rhs.appM? ``Except.ok then
            let aExpr := okArgs[2]!
            if let some kExpr := kExpr? then
              let heq ← mkAppOptM ``wpWith_liftScalarResult_ok_bind_eq
                #[none, none, none, none, mspecs, m, termPost, none, none, rExpr, aExpr,
                  ldecl.toExpr, kExpr, post]
              replaceBIConclEq g (← mkAppM ``wpWith #[mspecs, m, termPost, mkApp kExpr aExpr, post]) heq
              return true
            else
              let heq ← mkAppOptM ``wpWith_liftScalarResult_ok_eq
                #[none, none, none, none, mspecs, m, termPost, none, rExpr, aExpr, ldecl.toExpr, post]
              replaceBIConclEq g (← mkAppM ``_root_.Iris.FUpd.fupd #[m, m, mkApp post aExpr]) heq
              return true
          else if let some errArgs := rhs.appM? ``Except.error then
            let errCtor := errArgs[2]!
            if errCtor.isConstOf ``ScalarError.undef then
              let ubProp := mkApp termPost (← mkAppM ``TerminationInfo.Ub #[mkStrLit "Aeneas undef"])
              let fupdUb ← mkAppM ``_root_.Iris.FUpd.fupd #[m, m, ubProp]
              if let some kExpr := kExpr? then
                let heq ← mkAppOptM ``wpWith_liftScalarResult_undef_bind_eq
                  #[none, none, none, none, mspecs, m, termPost, none, none, rExpr, ldecl.toExpr, kExpr, post]
                replaceBIConclEq g fupdUb heq
                return true
              else
                let heq ← mkAppOptM ``wpWith_liftScalarResult_undef_eq
                  #[none, none, none, none, mspecs, m, termPost, none, rExpr, ldecl.toExpr, post]
                replaceBIConclEq g fupdUb heq
                return true
            else if errCtor.isConstOf ``ScalarError.integerOverflow ||
                    errCtor.isConstOf ``ScalarError.divisionByZero ||
                    errCtor.isConstOf ``ScalarError.outOfBounds ||
                    errCtor.isConstOf ``ScalarError.panic then
              let neType ← mkAppM ``Ne #[errCtor, mkConst ``ScalarError.undef]
              let neGoal ← mkFreshExprSyntheticOpaqueMVar neType
              let solved ← try
                let _ ← evalTacticAt (← `(tactic| decide)) neGoal.mvarId!
                neGoal.mvarId!.isAssigned
              catch _ => pure false
              if solved then
                let abortProp := mkApp termPost (mkConst ``TerminationInfo.Abort)
                let fupdAbort ← mkAppM ``_root_.Iris.FUpd.fupd #[m, m, abortProp]
                if let some kExpr := kExpr? then
                  let heq ← mkAppOptM ``wpWith_liftScalarResult_panic_bind_eq
                    #[none, none, none, none, mspecs, m, termPost, none, none, rExpr, errCtor,
                      ldecl.toExpr, neGoal, kExpr, post]
                  replaceBIConclEq g fupdAbort heq
                  return true
                else
                  let heq ← mkAppOptM ``wpWith_liftScalarResult_panic_eq
                    #[none, none, none, none, mspecs, m, termPost, none, rExpr, errCtor,
                      ldecl.toExpr, neGoal, post]
                  replaceBIConclEq g fupdAbort heq
                  return true
    let abortProp := mkApp termPost (mkConst ``TerminationInfo.Abort)
    let empAbort ← mkAppM ``_root_.Iris.BI.BIBase.EmpValid #[abortProp]
    let mut hpanic? : Option Expr := none
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let lty ← instantiateMVars ldecl.type
      if ← withNewMCtxDepth (isDefEq lty empAbort) then
        hpanic? := some ldecl.toExpr
        break
    if hpanic?.isNone then
      let mPanic ← mkFreshExprSyntheticOpaqueMVar empAbort
      let solved ← try
        let _ ← evalTacticAt
          (← `(tactic| first | exact _root_.Iris.BI.pure_intro trivial | exact _root_.Iris.BI.pure_intro (by decide)))
          mPanic.mvarId!
        mPanic.mvarId!.isAssigned
      catch _ => pure false
      if solved then hpanic? := some mPanic
    let some hpanicExpr := hpanic? | return false
    let mut hne? : Option Expr := none
    let rTy ← withTransparency .reducible (whnf (← inferType rExpr))
    let some #[_, αTy] := rTy.appM? ``Except | return false
    let errUndef ← mkAppOptM ``Except.error
      #[mkConst ``ScalarError, αTy, mkConst ``ScalarError.undef]
    let neUndefType ← mkAppM ``Ne #[rExpr, errUndef]
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let lty ← instantiateMVars ldecl.type
      if ← withNewMCtxDepth (isDefEq lty neUndefType) then
        hne? := some ldecl.toExpr
        break
    if hne?.isNone then
      if let some ofOptArgs := rExpr.appM? ``ScalarResult.ofOption then
        let errCtor := ofOptArgs[1]!
        if errCtor.isConstOf ``ScalarError.integerOverflow ||
           errCtor.isConstOf ``ScalarError.divisionByZero ||
           errCtor.isConstOf ``ScalarError.outOfBounds ||
           errCtor.isConstOf ``ScalarError.panic then
          let neType ← mkAppM ``Ne #[errCtor, mkConst ``ScalarError.undef]
          let neM ← mkFreshExprSyntheticOpaqueMVar neType
          let _ ← try evalTacticAt (← `(tactic| decide)) neM.mvarId! catch _ => pure []
          if ← neM.mvarId!.isAssigned then
            hne? := some (← mkAppM ``ScalarResult.ofOption_ne_undef #[neM, ofOptArgs[2]!])
    if hne?.isNone then
      let scalarNeLemmas : List (Name × Name) := [
        (``UScalar.add, ``UScalar.add_ne_undef), (``UScalar.sub, ``UScalar.sub_ne_undef),
        (``UScalar.mul, ``UScalar.mul_ne_undef), (``UScalar.div, ``UScalar.div_ne_undef),
        (``UScalar.rem, ``UScalar.rem_ne_undef), (``UScalar.neg, ``UScalar.neg_ne_undef),
        (``UScalar.shl, ``UScalar.shl_ne_undef), (``UScalar.shlInt, ``UScalar.shlInt_ne_undef),
        (``UScalar.shr, ``UScalar.shr_ne_undef), (``UScalar.shrInt, ``UScalar.shrInt_ne_undef),
        (``IScalar.add, ``IScalar.add_ne_undef), (``IScalar.sub, ``IScalar.sub_ne_undef),
        (``IScalar.mul, ``IScalar.mul_ne_undef), (``IScalar.div, ``IScalar.div_ne_undef),
        (``IScalar.rem, ``IScalar.rem_ne_undef), (``IScalar.neg, ``IScalar.neg_ne_undef),
        (``IScalar.shl, ``IScalar.shl_ne_undef), (``IScalar.shlInt, ``IScalar.shlInt_ne_undef),
        (``IScalar.shr, ``IScalar.shr_ne_undef), (``IScalar.shrInt, ``IScalar.shrInt_ne_undef)
      ]
      let rHead := rExpr.getAppFn
      for (fnName, lemName) in scalarNeLemmas do
        if rHead.isConstOf fnName then
          let neM ← mkFreshExprSyntheticOpaqueMVar neUndefType
          let solved ← try
            let rem ← neM.mvarId!.apply (mkConst lemName)
            pure rem.isEmpty
          catch _ => pure false
          if solved then hne? := some neM; break
    let some hneExpr := hne? | return false
    if let some kExpr := kExpr? then
      let pf ← mkAppOptM ``wpWith_liftScalarResult_allowAbort_of_ne_undef
        #[none, none, none, none, mspecs, m, termPost, none, none, hpanicExpr, rExpr, hneExpr, kExpr, post]
      let pfTy ← inferType pf
      let some #[_, _, newGoal, _] := pfTy.appM? ``_root_.Iris.BI.BIBase.Entails | return false
      applyBIEntailsGoal g newGoal pf
      return true
    else
      let pf ← mkAppOptM ``wpWith_liftScalarResult_allowAbort_of_ne_undef_ret
        #[none, none, none, none, mspecs, m, termPost, none, hpanicExpr, rExpr, hneExpr, post]
      let pfTy ← inferType pf
      let some #[_, _, newGoal, _] := pfTy.appM? ``_root_.Iris.BI.BIBase.Entails | return false
      applyBIEntailsGoal g newGoal pf
      return true
  unless matched do
    throwError "wp_scalar_step: no applicable `liftScalarResult` step found"

/-- Iteratively run pure, `.tau`, `liftScalarResult`, and leaf `wp` steps until reaching an
    effectful call, loop, branch, or finished goal. -/
macro "wp_steps" : tactic =>
  `(tactic|
    ((repeat (first | wp_pure_step | wp_tau_step | wp_scalar_step | wp_ret_step));
     wp_finish_pure))

/-! ## 7. Self-Contained Smoke Theorem Unit Tests -/

section SmokeTests

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF}

private theorem smoke_wp_steps_raw_pure :
    ⊢@{IProp GF} ITREE_WP[MSpecs] (do
        let x : Nat ← pure 20
        let y : Nat ← pure (x + 22)
        pure y) @ M {{ r, ⌜r = 42⌝ }} := by
  wp_steps

private theorem smoke_wp_steps_tau_chain (P : IProp GF) :
    P ⊢ wpWith MSpecs M TermPost
      (ITree.tau (pure 1 >>= fun x => ITree.tau (pure (x + 2))))
      (fun r => iprop(P ∗ ⌜r = 3⌝)) := by
  iintro HP
  wp_steps
  isplitl [HP]
  · iexact HP
  · ipureintro; trivial

private theorem smoke_wp_steps_proofmode_fupd (P Q : IProp GF) :
    ⊢@{IProp GF} P -∗ (P ={M}=∗ Q) -∗
      |={M}=> wp MSpecs M (pure 7 >>= fun x => ITree.tau (pure (x + 1)))
        (fun r => iprop(|={M}=> Q ∗ ⌜r = 8⌝)) := by
  iintro HP Hpq
  wp_pure_step
  ihave HQ := Hpq $$ HP
  imod HQ
  wp_steps
  isplitl [HQ]
  · iexact HQ
  · ipureintro; trivial

private theorem smoke_wp_individual_steps (P : IProp GF) :
    P ⊢ wpPure M (pure 10 >>= fun x => ITree.tau (pure (x + 32)))
      (fun r => iprop(P ∗ ⌜r = 42⌝)) := by
  iintro HP
  wp_pure_step
  wp_tau_step
  wp_ret_step
  isplitl [HP]
  · iexact HP
  · ipureintro; trivial

private theorem smoke_wp_pures_and_val :
    ⊢@{IProp GF} wpPure M (pure 20 >>= fun x => pure (x + 22))
      (fun r => iprop(⌜r = 42⌝)) := by
  wp_pures

private theorem smoke_wp_val_panic :
    ⊢@{IProp GF} ITREE_WP[MSpecs; fun _ => iprop(True)]
      (panic : ITree (termE ⊕ₑ Eff) Unit) @ M {{ _, False }} := by
  wp_val

private theorem smoke_wp_bind_step_explicit (t : ITree (termE ⊕ₑ Eff) Nat) (P : IProp GF) :
    (P ⊢ wp MSpecs M t (fun n => iprop(P ∗ ⌜n = 5⌝))) →
    P ⊢ wp MSpecs M (t >>= fun n => pure (n + 1)) (fun r => iprop(P ∗ ⌜r = 6⌝)) := by
  intro ht
  iintro HP
  wp_bind_step
  iapply (wp_wand (Φ₁ := fun n => iprop(P ∗ ⌜n = 5⌝))) $$ [] [HP]
  · iintro %n ⟨HP, %hn⟩
    subst hn
    wp_steps
    isplitl [HP]
    · iexact HP
    · ipureintro; trivial
  · iapply ht $$ HP

private theorem smoke_wp_scalar_step_ok_lit :
    ⊢@{IProp GF} wp MSpecs M
      (liftScalarResult (.ok 10) >>= fun x => liftScalarResult (.ok (x + 5)))
      (fun r => iprop(⌜r = 15⌝)) := by
  wp_steps

private theorem smoke_wp_scalar_step_hyp {r : ScalarResult Nat} {a : Nat}
    (hr : r = .ok a) :
    ⊢@{IProp GF} wp MSpecs M
      (liftScalarResult r >>= fun x => pure (x + 1))
      (fun y => iprop(⌜y = a + 1⌝)) := by
  wp_steps

private theorem smoke_wp_scalar_step_allowAbort
    (hpanic : ⊢ TermPost .Abort) {r : ScalarResult Nat} (hne : r ≠ .error .undef) :
    ⊢@{IProp GF} wpWith MSpecs M TermPost
      (liftScalarResult r >>= fun x => pure (x + 1))
      (fun y => iprop(⌜∃ a, r = .ok a ∧ y = a + 1⌝)) := by
  wp_scalar_step
  iintro %a %ha
  wp_steps
  ipureintro
  exact ⟨a, ha, rfl⟩

private theorem smoke_wp_scalar_step_uscalar_add_auto (P : IProp GF) (x y : U8) :
    ⊢@{IProp GF} P -∗
      wpWith MSpecs M (fun _ => iprop(True))
        (liftScalarResult (UScalar.add x y) >>= fun z => pure z.val)
        (fun v => iprop(P ∗ ⌜v = x.val + y.val⌝)) := by
  iintro HP
  wp_scalar_step
  iintro %z %hz
  wp_steps
  have hv : z.val = x.val + y.val := by
    unfold UScalar.add at hz
    cases hopt : UScalar.ofInt? 64 .U8 (x.val + y.val) with
    | none => simp [hopt] at hz
    | some u =>
      simp only [hopt, ScalarResult.ofOption_some, Except.ok.injEq] at hz
      subst hz
      exact UScalar.ofInt?_val hopt
  isplitl [HP]
  · iexact HP
  · ipureintro; exact hv

private theorem smoke_wp_scalar_step_ret_allowAbort
    (hpanic : ⊢ TermPost .Abort) {r : ScalarResult Nat} (hne : r ≠ .error .undef) :
    ⊢@{IProp GF} wpWith MSpecs M TermPost (liftScalarResult r)
      (fun y => iprop(⌜r = .ok y⌝)) := by
  wp_scalar_step
  iintro %a %ha
  ipureintro
  exact ha

private theorem smoke_wp_scalar_step_undef (hUb : ⊢ TermPost (.Ub "Aeneas undef")) :
    ⊢@{IProp GF} wpWith MSpecs M TermPost
      (liftScalarResult (.error .undef) >>= fun (x : Nat) => pure (x + 1))
      (fun _ => iprop(False)) := by
  wp_scalar_step
  exact hUb.trans fupd_intro

private theorem smoke_wp_scalar_step_panic (hAbort : ⊢ TermPost .Abort) :
    ⊢@{IProp GF} wpWith MSpecs M TermPost
      (liftScalarResult (.error .integerOverflow) >>= fun (x : Nat) => pure (x + 1))
      (fun _ => iprop(False)) := by
  wp_scalar_step
  exact hAbort.trans fupd_intro

private theorem smoke_wp_control_flow_splits (b : Bool) (o : Option Nat) :
    ⊢@{IProp GF} wp MSpecs M
      ((if b = true then pure 1 else pure 2) >>= fun x =>
        Option.elim o (pure x) (fun y => pure (x + y)))
      (fun r => iprop(⌜1 ≤ r⌝)) := by
  istart
  wp_bind_step
  iapply wp_ite
  isplit
  · iintro %hb
    wp_steps
    iapply wp_option_elim
    isplit
    · iintro %ho; wp_steps
    · iintro %y %ho; wp_steps
  · iintro %hb
    wp_steps
    iapply wp_option_elim
    isplit
    · iintro %ho; wp_steps
    · iintro %y %ho; wp_steps

end SmokeTests

end Aeneas.ITree
