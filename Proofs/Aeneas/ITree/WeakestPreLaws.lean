/-
  Weakest Precondition Reasoning Laws (`Aeneas.ITree.WeakestPreLaws`).

  Wave-1 reasoning laws (`M08`) built on top of `Proofs.Aeneas.ITree.WeakestPreDefs`:
  1. Monadic sequencing, bind, seq, and map laws (`wpWith_bind_eq`, `wpWith_bind`,
     `wpWith_bind_inv`, `wpWith_map_eq`, `wpWith_map`, `wpWith_seq`, and `wp_*` forms).
  2. Coinductive `.tau`-guarded `ITree.loop` laws (`wpWith_loopAux`, `wpWith_loop_unfold`,
     `wpWith_loop_step`, `wpWith_loop_later` via `iloeb`, `wpWith_loop`, and `wp_*` forms).
  3. Hoare and logically-atomic `MagicSpecs` introduction rules (`wpWith_hoare_*`,
     `wpWith_atomic_*`, `wpWith_sum_*`).
  4. Total-to-partial `IrisITree.wpi` bridge (`wpi_sum_to_wpWith`, `wpi_to_wpWith`, `wpi_to_wp`,
     `wpi_eff_to_wpWith`, `wpi_eff_to_wp`).
  5. Effect-sum / subeffect lifting (`wpWith_interp_trigger`, `wpWith_lift_left`,
     `wpWith_lift_right`, `wpWith_empty_lift`, `wpWith_emptyE_elim`).
  6. Ready-to-use `wpWith` / `wp` specs for `vec_push_itree` and `box_new_itree`.
-/
import Proofs.Aeneas.ITree.WeakestPreDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.ITree

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE
open _root_.Iris.OFE _root_.Iris.ProofMode
open _root_.ITree (Effect Subeffect ITree ITreeF)
open _root_.MiniRust (TerminationInfo)
open _root_.MiniRust.Iris (termE)

/-! ## 1. Sequencing, Bind, and Map Laws -/

section BindAndMapLaws

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF} {R S : Type}

private theorem wpWith_bind_mpr (t : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost t (fun r => wpWith MSpecs M TermPost (k r) Φ) ⊢
      wpWith MSpecs M TermPost (t >>= k) Φ := by
  let Inv : ITree (termE ⊕ₑ Eff) S → IProp GF := fun u =>
    iprop(∃ t' : ITree (termE ⊕ₑ Eff) R, ⌜u = (t' >>= k)⌝ ∗
      wpWith MSpecs M TermPost t' (fun r => wpWith MSpecs M TermPost (k r) Φ))
  iintro Ht
  iapply (wpWith_coind (MSpecs := MSpecs) (M := M) (TermPost := TermPost) (Φ := Φ) Inv)
    $$ [] %(t >>= k) [Ht]
  · iintro !> %u ⟨%t', %heq, Ht⟩
    cases hu : t'.unfold with
    | ret r =>
      have ht' : t' = ITree.ret r := by
        rw [← _root_.ITree.ITree.unfold_fold t', hu]
        rfl
      subst ht'
      subst heq
      have hbind : (ITree.ret r >>= k) = k r := _root_.ITree.itree_ret_bind r k
      rw [hbind]
      irevert Ht
      rw [wpWith_ret, fupd_wpWith, wpWith_unfold]
      iintro Ht
      letI : NonExpansive (fun w : ITree (termE ⊕ₑ Eff) S => wpWith MSpecs M TermPost w Φ) :=
        ⟨fun {_ _ _} h => by cases h; exact .rfl⟩
      letI : NonExpansive (fun w : ITree (termE ⊕ₑ Eff) S =>
          iprop(Inv w ∨ wpWith MSpecs M TermPost w Φ)) :=
        ⟨fun {_ _ _} h => by cases h; exact .rfl⟩
      iapply (mono_pred (F := wpWithPre MSpecs M TermPost Φ)) $$ [] Ht
      iintro !> %w Hw
      iright
      iexact Hw
    | tau t'' =>
      have ht' : t' = ITree.tau t'' := by
        rw [← _root_.ITree.ITree.unfold_fold t', hu]
        rfl
      subst ht'
      subst heq
      rw [_root_.ITree.tau_bind]
      dsimp only [wpWithPre]
      rw [_root_.ITree.unfold_tau]
      irevert Ht
      rw [wpWith_tau]
      iintro Ht
      imod Ht
      imodintro
      inext
      ileft
      dsimp only [Inv]
      iexists t''
      isplitr
      · ipureintro; rfl
      · iexact Ht
    | vis i k' =>
      have ht' : t' = ITree.vis i k' := by
        rw [← _root_.ITree.ITree.unfold_fold t', hu]
        rfl
      subst ht'
      subst heq
      rw [_root_.ITree.vis_bind]
      cases i with
      | inl info =>
        dsimp only [wpWithPre]
        erw [_root_.ITree.unfold_vis]
        irevert Ht
        erw [wpWith_vis_term]
        iintro Ht
        iexact Ht
      | inr q =>
        dsimp only [wpWithPre]
        erw [_root_.ITree.unfold_vis]
        irevert Ht
        erw [wpWith_vis_eff]
        iintro Ht
        iapply (MSpecs.wand q M) $$ [] Ht
        iintro %o Ho
        ileft
        dsimp only [Inv]
        iexists (k' o)
        isplitr
        · ipureintro; rfl
        · iexact Ho
  · dsimp only [Inv]
    iexists t
    isplitr
    · ipureintro; rfl
    · iexact Ht

private theorem wpWith_bind_mp (t : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost (t >>= k) Φ ⊢
      wpWith MSpecs M TermPost t (fun r => wpWith MSpecs M TermPost (k r) Φ) := by
  let Inv : ITree (termE ⊕ₑ Eff) R → IProp GF := fun t' =>
    wpWith MSpecs M TermPost (t' >>= k) Φ
  iintro Ht
  iapply (wpWith_coind (MSpecs := MSpecs) (M := M) (TermPost := TermPost)
    (Φ := fun r => wpWith MSpecs M TermPost (k r) Φ) Inv) $$ [] %t Ht
  iintro !> %t' Ht
  irevert Ht
  dsimp only [Inv]
  iintro Ht
  cases hu : t'.unfold with
  | ret r =>
    have ht' : t' = ITree.ret r := by
      rw [← _root_.ITree.ITree.unfold_fold t', hu]
      rfl
    subst ht'
    dsimp only [wpWithPre]
    rw [_root_.ITree.unfold_ret]
    have hbind : (ITree.ret r >>= k) = k r := _root_.ITree.itree_ret_bind r k
    irevert Ht
    rw [hbind]
    iintro Ht
    imodintro
    iexact Ht
  | tau t'' =>
    have ht' : t' = ITree.tau t'' := by
      rw [← _root_.ITree.ITree.unfold_fold t', hu]
      rfl
    subst ht'
    dsimp only [wpWithPre]
    rw [_root_.ITree.unfold_tau]
    irevert Ht
    rw [_root_.ITree.tau_bind, wpWith_tau]
    iintro Ht
    imod Ht
    imodintro
    inext
    ileft
    iexact Ht
  | vis i k' =>
    have ht' : t' = ITree.vis i k' := by
      rw [← _root_.ITree.ITree.unfold_fold t', hu]
      rfl
    subst ht'
    cases i with
    | inl info =>
      dsimp only [wpWithPre]
      erw [_root_.ITree.unfold_vis]
      irevert Ht
      erw [_root_.ITree.vis_bind, wpWith_vis_term]
      iintro Ht
      iexact Ht
    | inr q =>
      dsimp only [wpWithPre]
      erw [_root_.ITree.unfold_vis]
      irevert Ht
      erw [_root_.ITree.vis_bind, wpWith_vis_eff]
      iintro Ht
      iapply (MSpecs.wand q M) $$ [] Ht
      iintro %o Ho
      ileft
      iexact Ho

/-- Exact monadic bind equation for `wpWith`. -/
theorem wpWith_bind_eq (t : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost (t >>= k) Φ =
      wpWith MSpecs M TermPost t (fun r => wpWith MSpecs M TermPost (k r) Φ) :=
  BIBase.BiEntails.to_eq ⟨wpWith_bind_mp t k Φ, wpWith_bind_mpr t k Φ⟩

/-- **`WP-bind`** (`⊢` direction) for `wpWith`. -/
theorem wpWith_bind (t : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost t (fun r => wpWith MSpecs M TermPost (k r) Φ) ⊢
      wpWith MSpecs M TermPost (t >>= k) Φ :=
  wpWith_bind_mpr t k Φ

/-- **`WP-bind`** in curried wand form, convenient for `iapply wpWith_bind_wand`. -/
theorem wpWith_bind_wand (t : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Ψ : R → IProp GF) (Φ : S → IProp GF) :
    ⊢@{IProp GF}
      wpWith MSpecs M TermPost t Ψ -∗
      (∀ r, Ψ r -∗ wpWith MSpecs M TermPost (k r) Φ) -∗
      wpWith MSpecs M TermPost (t >>= k) Φ := by
  iintro Ht Hk
  iapply wpWith_bind
  iapply wpWith_wand $$ Hk Ht

/-- Bind inversion rule for `wpWith`: unpack `wpWith ... (t >>= k) Φ` into `t` then `k`. -/
theorem wpWith_bind_inv (t : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost (t >>= k) Φ ⊢
      wpWith MSpecs M TermPost t (fun r => wpWith MSpecs M TermPost (k r) Φ) :=
  wpWith_bind_mp t k Φ

/-- Exact monadic bind equation for `wp`. -/
theorem wp_bind_eq (t : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wp MSpecs M (t >>= k) Φ =
      wp MSpecs M t (fun r => wp MSpecs M (k r) Φ) :=
  wpWith_bind_eq t k Φ

/-- **`WP-bind`** (`⊢` direction) for `wp`. -/
theorem wp_bind (t : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wp MSpecs M t (fun r => wp MSpecs M (k r) Φ) ⊢
      wp MSpecs M (t >>= k) Φ :=
  wpWith_bind t k Φ

/-- **`WP-bind`** in curried wand form for `wp`. -/
theorem wp_bind_wand (t : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Ψ : R → IProp GF) (Φ : S → IProp GF) :
    ⊢@{IProp GF}
      wp MSpecs M t Ψ -∗
      (∀ r, Ψ r -∗ wp MSpecs M (k r) Φ) -∗
      wp MSpecs M (t >>= k) Φ :=
  wpWith_bind_wand t k Ψ Φ

/-- Bind inversion rule for `wp`. -/
theorem wp_bind_inv (t : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wp MSpecs M (t >>= k) Φ ⊢
      wp MSpecs M t (fun r => wp MSpecs M (k r) Φ) :=
  wpWith_bind_inv t k Φ

/-- Exact functor-map equation for `wpWith`. -/
theorem wpWith_map_eq (f : R → S) (t : ITree (termE ⊕ₑ Eff) R) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost (f <$> t) Φ =
      wpWith MSpecs M TermPost t (fun r => Φ (f r)) := by
  have hmap : (f <$> t) = (t >>= fun r => pure (f r)) := rfl
  rw [hmap, wpWith_bind_eq]
  simp only [wpWith_pure, wpWith_fupd]

/-- Functor-map rule for `wpWith`. -/
theorem wpWith_map (f : R → S) (t : ITree (termE ⊕ₑ Eff) R) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost t (fun r => Φ (f r)) ⊢
      wpWith MSpecs M TermPost (f <$> t) Φ := by
  rw [wpWith_map_eq]

/-- Exact functor-map equation for `wp`. -/
theorem wp_map_eq (f : R → S) (t : ITree (termE ⊕ₑ Eff) R) (Φ : S → IProp GF) :
    wp MSpecs M (f <$> t) Φ = wp MSpecs M t (fun r => Φ (f r)) :=
  wpWith_map_eq f t Φ

/-- Functor-map rule for `wp`. -/
theorem wp_map (f : R → S) (t : ITree (termE ⊕ₑ Eff) R) (Φ : S → IProp GF) :
    wp MSpecs M t (fun r => Φ (f r)) ⊢ wp MSpecs M (f <$> t) Φ :=
  wpWith_map f t Φ

/-- Exact sequencing equation for `wpWith` (`t₁ >>= fun _ => t₂`). -/
theorem wpWith_seq_eq (t₁ : ITree (termE ⊕ₑ Eff) R) (t₂ : ITree (termE ⊕ₑ Eff) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost (t₁ >>= fun _ => t₂) Φ =
      wpWith MSpecs M TermPost t₁ (fun _ => wpWith MSpecs M TermPost t₂ Φ) :=
  wpWith_bind_eq t₁ (fun _ => t₂) Φ

/-- Sequencing rule for `wpWith`. -/
theorem wpWith_seq (t₁ : ITree (termE ⊕ₑ Eff) R) (t₂ : ITree (termE ⊕ₑ Eff) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost t₁ (fun _ => wpWith MSpecs M TermPost t₂ Φ) ⊢
      wpWith MSpecs M TermPost (t₁ >>= fun _ => t₂) Φ :=
  wpWith_bind t₁ (fun _ => t₂) Φ

/-- Exact sequencing equation for `wp`. -/
theorem wp_seq_eq (t₁ : ITree (termE ⊕ₑ Eff) R) (t₂ : ITree (termE ⊕ₑ Eff) S)
    (Φ : S → IProp GF) :
    wp MSpecs M (t₁ >>= fun _ => t₂) Φ =
      wp MSpecs M t₁ (fun _ => wp MSpecs M t₂ Φ) :=
  wpWith_seq_eq t₁ t₂ Φ

/-- Sequencing rule for `wp`. -/
theorem wp_seq (t₁ : ITree (termE ⊕ₑ Eff) R) (t₂ : ITree (termE ⊕ₑ Eff) S)
    (Φ : S → IProp GF) :
    wp MSpecs M t₁ (fun _ => wp MSpecs M t₂ Φ) ⊢ wp MSpecs M (t₁ >>= fun _ => t₂) Φ :=
  wpWith_seq t₁ t₂ Φ

@[simp] theorem wpWith_pure_bind (r : R) (k : R → ITree (termE ⊕ₑ Eff) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost (pure r >>= k) Φ = wpWith MSpecs M TermPost (k r) Φ := by
  rw [LawfulMonad.pure_bind]

@[simp] theorem wp_pure_bind (r : R) (k : R → ITree (termE ⊕ₑ Eff) S)
    (Φ : S → IProp GF) :
    wp MSpecs M (pure r >>= k) Φ = wp MSpecs M (k r) Φ :=
  wpWith_pure_bind r k Φ

@[simp] theorem wpWith_ret_bind (r : R) (k : R → ITree (termE ⊕ₑ Eff) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost (.ret r >>= k) Φ = wpWith MSpecs M TermPost (k r) Φ := by
  change wpWith MSpecs M TermPost (ITree.bind (.ret r) k) Φ = _
  rw [_root_.ITree.itree_ret_bind]

@[simp] theorem wp_ret_bind (r : R) (k : R → ITree (termE ⊕ₑ Eff) S)
    (Φ : S → IProp GF) :
    wp MSpecs M (.ret r >>= k) Φ = wp MSpecs M (k r) Φ :=
  wpWith_ret_bind r k Φ

@[simp] theorem wpWith_tau_bind (t' : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost (.tau t' >>= k) Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M TermPost (t' >>= k) Φ) := by
  rw [_root_.ITree.tau_bind, wpWith_tau]

@[simp] theorem wp_tau_bind (t' : ITree (termE ⊕ₑ Eff) R)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wp MSpecs M (.tau t' >>= k) Φ = iprop(|={M}=> ▷ wp MSpecs M (t' >>= k) Φ) :=
  wpWith_tau_bind t' k Φ

@[simp] theorem wpWith_vis_eff_bind (q : Eff.I)
    (k₁ : Eff.O q → ITree (termE ⊕ₑ Eff) R) (k₂ : R → ITree (termE ⊕ₑ Eff) S)
    (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost (.vis (.inr q) k₁ >>= k₂) Φ =
      MSpecs.run q M (fun o => wpWith MSpecs M TermPost (k₁ o >>= k₂) Φ) := by
  rw [_root_.ITree.vis_bind, wpWith_vis_eff]

@[simp] theorem wp_vis_eff_bind (q : Eff.I)
    (k₁ : Eff.O q → ITree (termE ⊕ₑ Eff) R) (k₂ : R → ITree (termE ⊕ₑ Eff) S)
    (Φ : S → IProp GF) :
    wp MSpecs M (.vis (.inr q) k₁ >>= k₂) Φ =
      MSpecs.run q M (fun o => wp MSpecs M (k₁ o >>= k₂) Φ) :=
  wpWith_vis_eff_bind q k₁ k₂ Φ

@[simp] theorem wpWith_trigger_eff_bind (q : Eff.I)
    (k : Eff.O q → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost
        (Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q >>= k) Φ =
      MSpecs.run q M (fun o => wpWith MSpecs M TermPost (k o) Φ) := by
  rw [wpWith_bind_eq, wpWith_trigger_eff]

@[simp] theorem wp_trigger_eff_bind (q : Eff.I)
    (k : Eff.O q → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wp MSpecs M (Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q >>= k) Φ =
      MSpecs.run q M (fun o => wp MSpecs M (k o) Φ) :=
  wpWith_trigger_eff_bind q k Φ

@[simp] theorem wpWith_term_bind (info : TerminationInfo)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost
        ((_root_.MiniRust.Iris.TermE.term info : ITree (termE ⊕ₑ Eff) R) >>= k) Φ =
      iprop(|={M}=> TermPost info) := by
  rw [MiniRust.Iris.TermE.term_bind, wpWith_term_eq]

@[simp] theorem wpWith_panic_bind (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost ((panic : ITree (termE ⊕ₑ Eff) R) >>= k) Φ =
      iprop(|={M}=> TermPost .Abort) := by
  rw [panic_bind, wpWith_panic]

@[simp] theorem wpWith_ub_bind (msg : String)
    (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost ((ub msg : ITree (termE ⊕ₑ Eff) R) >>= k) Φ =
      iprop(|={M}=> TermPost (.Ub msg)) := by
  rw [ub_bind, wpWith_ub]

@[simp] theorem wpWith_exitStop_bind (k : R → ITree (termE ⊕ₑ Eff) S) (Φ : S → IProp GF) :
    wpWith MSpecs M TermPost ((exitStop : ITree (termE ⊕ₑ Eff) R) >>= k) Φ =
      iprop(|={M}=> TermPost .MachineStop) := by
  rw [exitStop_bind, wpWith_exitStop]

theorem wpWith_bind_assoc {T : Type}
    (t : ITree (termE ⊕ₑ Eff) R) (k₁ : R → ITree (termE ⊕ₑ Eff) S)
    (k₂ : S → ITree (termE ⊕ₑ Eff) T) (Φ : T → IProp GF) :
    wpWith MSpecs M TermPost ((t >>= k₁) >>= k₂) Φ =
      wpWith MSpecs M TermPost (t >>= fun r => k₁ r >>= k₂) Φ := by
  rw [LawfulMonad.bind_assoc]

theorem wpWith_bind_congr_right (t : ITree (termE ⊕ₑ Eff) R)
    {k₁ k₂ : R → ITree (termE ⊕ₑ Eff) S} (Φ : S → IProp GF)
    (hk : ∀ r, wpWith MSpecs M TermPost (k₁ r) Φ ⊢ wpWith MSpecs M TermPost (k₂ r) Φ) :
    wpWith MSpecs M TermPost (t >>= k₁) Φ ⊢ wpWith MSpecs M TermPost (t >>= k₂) Φ := by
  rw [wpWith_bind_eq, wpWith_bind_eq]
  exact wpWith_mono hk

end BindAndMapLaws

/-! ## 2. Coinductive `.tau`-Guarded `ITree.loop` Laws -/

section LoopLaws

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF}

/-- Exact unfolding of `wpWith` over `loopAux`: `.inl a'` inserts one `▷` before `loop body a'`. -/
theorem wpWith_loopAux_eq {A B : Type} (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B))
    (t : ITree (termE ⊕ₑ Eff) (A ⊕ B)) (Φ : B → IProp GF) :
    wpWith MSpecs M TermPost (loopAux body t) Φ =
      wpWith MSpecs M TermPost t (fun
        | .inl a' => iprop(▷ wpWith MSpecs M TermPost (loop body a') Φ)
        | .inr b => Φ b) := by
  rw [loopAux_eq_bind, wpWith_bind_eq]
  refine Eq.trans ?_ (wpWith_fupd t _)
  congr 1
  funext x
  cases x with
  | inl a' =>
    rw [wpWith_tau]
  | inr b =>
    rw [wpWith_ret]

/-- Exact unfolding of `wp` over `loopAux`. -/
theorem wp_loopAux_eq {A B : Type} (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B))
    (t : ITree (termE ⊕ₑ Eff) (A ⊕ B)) (Φ : B → IProp GF) :
    wp MSpecs M (loopAux body t) Φ =
      wp MSpecs M t (fun
        | .inl a' => iprop(▷ wp MSpecs M (loop body a') Φ)
        | .inr b => Φ b) :=
  wpWith_loopAux_eq body t Φ

/-- Exact unfolding of `wpWith` over `loop` (`body init` followed by one `▷` on `.inl` back-edges). -/
theorem wpWith_loop_unfold {A B : Type} (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B))
    (init : A) (Φ : B → IProp GF) :
    wpWith MSpecs M TermPost (loop body init) Φ =
      wpWith MSpecs M TermPost (body init) (fun
        | .inl a' => iprop(▷ wpWith MSpecs M TermPost (loop body a') Φ)
        | .inr b => Φ b) :=
  wpWith_loopAux_eq body (body init) Φ

/-- Exact unfolding of `wp` over `loop`. -/
theorem wp_loop_unfold {A B : Type} (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B))
    (init : A) (Φ : B → IProp GF) :
    wp MSpecs M (loop body init) Φ =
      wp MSpecs M (body init) (fun
        | .inl a' => iprop(▷ wp MSpecs M (loop body a') Φ)
        | .inr b => Φ b) :=
  wpWith_loop_unfold body init Φ

/-- One-iteration unfolding rule (`⊢`) for `wpWith` over `loop`. -/
theorem wpWith_loop_step {A B : Type} (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B))
    (init : A) (Φ : B → IProp GF) :
    wpWith MSpecs M TermPost (body init) (fun
        | .inl a' => iprop(▷ wpWith MSpecs M TermPost (loop body a') Φ)
        | .inr b => Φ b) ⊢
      wpWith MSpecs M TermPost (loop body init) Φ := by
  rw [wpWith_loop_unfold]

/-- One-iteration unfolding rule (`⊢`) for `wp` over `loop`. -/
theorem wp_loop_step {A B : Type} (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B))
    (init : A) (Φ : B → IProp GF) :
    wp MSpecs M (body init) (fun
        | .inl a' => iprop(▷ wp MSpecs M (loop body a') Φ)
        | .inr b => Φ b) ⊢
      wp MSpecs M (loop body init) Φ :=
  wpWith_loop_step body init Φ

/-- Strong step-indexed (Löb) loop invariant rule for `wpWith` over `.tau`-guarded `loop`:
    each `.inl a'` iteration only needs to re-establish `▷ I a'`. -/
theorem wpWith_loop_later {A B : Type} (I : A → IProp GF)
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (init : A) (Φ : B → IProp GF) :
    ⊢@{IProp GF}
      □ (∀ a, I a -∗ wpWith MSpecs M TermPost (body a) (fun res =>
          match res with
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b)) -∗
      I init -∗
      wpWith MSpecs M TermPost (loop body init) Φ := by
  iintro #Hbody Hinit
  iloeb as IH generalizing %init
  rw [wpWith_loop_unfold]
  ihave Hb := Hbody $$ %init Hinit
  iapply wpWith_wand $$ [] Hb
  iintro %res Hres
  cases res with
  | inl a' =>
    inext
    iapply IH $$ %a' Hres
  | inr b =>
    iexact Hres

/-- Standard un-latered loop invariant rule for `wpWith` over `loop`. -/
theorem wpWith_loop {A B : Type} (I : A → IProp GF)
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (init : A) (Φ : B → IProp GF) :
    ⊢@{IProp GF}
      □ (∀ a, I a -∗ wpWith MSpecs M TermPost (body a) (fun res =>
          match res with
          | .inl a' => I a'
          | .inr b => Φ b)) -∗
      I init -∗
      wpWith MSpecs M TermPost (loop body init) Φ := by
  iintro #Hbody Hinit
  iapply (wpWith_loop_later I body init Φ) $$ [] Hinit
  iintro !> %a Ha
  ihave Hb := Hbody $$ %a Ha
  iapply wpWith_wand $$ [] Hb
  iintro %res Hres
  cases res with
  | inl a' =>
    imodintro
    iexact Hres
  | inr b =>
    iexact Hres

/-- Continuation-tree loop invariant rule (`wpWith_loopAux`) for mid-iteration trees `t`. -/
theorem wpWith_loopAux {A B : Type} (I : A → IProp GF)
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B))
    (t : ITree (termE ⊕ₑ Eff) (A ⊕ B)) (Φ : B → IProp GF) :
    ⊢@{IProp GF}
      □ (∀ a, I a -∗ wpWith MSpecs M TermPost (body a) (fun res =>
          match res with
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b)) -∗
      wpWith MSpecs M TermPost t (fun res =>
          match res with
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b) -∗
      wpWith MSpecs M TermPost (loopAux body t) Φ := by
  iintro #Hbody Ht
  rw [wpWith_loopAux_eq]
  iapply wpWith_wand $$ [] Ht
  iintro %res Hres
  cases res with
  | inl a' =>
    inext
    iapply (wpWith_loop_later I body a' Φ) $$ Hbody Hres
  | inr b =>
    iexact Hres

/-- Strong step-indexed (Löb) loop invariant rule for `wp` (`NoErrPost`). -/
theorem wp_loop_later {A B : Type} (I : A → IProp GF)
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (init : A) (Φ : B → IProp GF) :
    ⊢@{IProp GF}
      □ (∀ a, I a -∗ wp MSpecs M (body a) (fun res =>
          match res with
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b)) -∗
      I init -∗
      wp MSpecs M (loop body init) Φ :=
  wpWith_loop_later I body init Φ

/-- Standard un-latered loop invariant rule for `wp` (`NoErrPost`). -/
theorem wp_loop {A B : Type} (I : A → IProp GF)
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (init : A) (Φ : B → IProp GF) :
    ⊢@{IProp GF}
      □ (∀ a, I a -∗ wp MSpecs M (body a) (fun res =>
          match res with
          | .inl a' => I a'
          | .inr b => Φ b)) -∗
      I init -∗
      wp MSpecs M (loop body init) Φ :=
  wpWith_loop I body init Φ

/-- Continuation-tree loop invariant rule (`wp_loopAux`) for `wp` (`NoErrPost`). -/
theorem wp_loopAux {A B : Type} (I : A → IProp GF)
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B))
    (t : ITree (termE ⊕ₑ Eff) (A ⊕ B)) (Φ : B → IProp GF) :
    ⊢@{IProp GF}
      □ (∀ a, I a -∗ wp MSpecs M (body a) (fun res =>
          match res with
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b)) -∗
      wp MSpecs M t (fun res =>
          match res with
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b) -∗
      wp MSpecs M (loopAux body t) Φ :=
  wpWith_loopAux I body t Φ

/-- Framed step-indexed loop rule when an additional persistent resource `P` is carried. -/
theorem wpWith_loop_later_persistent {A B : Type} (P : IProp GF) (I : A → IProp GF)
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (init : A) (Φ : B → IProp GF) :
    ⊢@{IProp GF}
      □ P -∗
      □ (∀ a, P -∗ I a -∗ wpWith MSpecs M TermPost (body a) (fun res =>
          match res with
          | .inl a' => iprop(▷ I a')
          | .inr b => Φ b)) -∗
      I init -∗
      wpWith MSpecs M TermPost (loop body init) Φ := by
  iintro #HP #Hbody Hinit
  iapply (wpWith_loop_later I body init Φ) $$ [] Hinit
  iintro !> %a Ha
  iapply Hbody $$ HP Ha

@[simp] theorem wpWith_loopAux_ret_inl {A B : Type}
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (a' : A) (Φ : B → IProp GF) :
    wpWith MSpecs M TermPost (loopAux body (.ret (.inl a'))) Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M TermPost (loop body a') Φ) := by
  rw [loopAux_ret_inl, wpWith_tau]

@[simp] theorem wpWith_loopAux_ret_inr {A B : Type}
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (b : B) (Φ : B → IProp GF) :
    wpWith MSpecs M TermPost (loopAux body (.ret (.inr b))) Φ = iprop(|={M}=> Φ b) := by
  rw [loopAux_ret_inr, wpWith_ret]

@[simp] theorem wpWith_loopAux_tau {A B : Type}
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B))
    (t : ITree (termE ⊕ₑ Eff) (A ⊕ B)) (Φ : B → IProp GF) :
    wpWith MSpecs M TermPost (loopAux body (.tau t)) Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M TermPost (loopAux body t) Φ) := by
  rw [loopAux_tau, wpWith_tau]

@[simp] theorem wpWith_loopAux_vis_eff {A B : Type}
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B))
    (q : Eff.I) (k : Eff.O q → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (Φ : B → IProp GF) :
    wpWith MSpecs M TermPost (loopAux body (.vis (.inr q) k)) Φ =
      MSpecs.run q M (fun o => wpWith MSpecs M TermPost (loopAux body (k o)) Φ) := by
  rw [loopAux_vis, wpWith_vis_eff]

theorem wpWith_loop_ret_inl {A B : Type}
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (init a' : A)
    (h : body init = ITree.ret (.inl a')) (Φ : B → IProp GF) :
    wpWith MSpecs M TermPost (loop body init) Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M TermPost (loop body a') Φ) := by
  rw [loop_ret_inl body init a' h, wpWith_tau]

theorem wpWith_loop_ret_inr {A B : Type}
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (init : A) (b : B)
    (h : body init = ITree.ret (.inr b)) (Φ : B → IProp GF) :
    wpWith MSpecs M TermPost (loop body init) Φ = iprop(|={M}=> Φ b) := by
  rw [loop_ret_inr body init b h, wpWith_ret]

theorem wpWith_loop_bind_body {A B C : Type}
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (init : A)
    (t : ITree (termE ⊕ₑ Eff) C) (f : C → ITree (termE ⊕ₑ Eff) (A ⊕ B))
    (h : body init = t >>= f) (Φ : B → IProp GF) :
    wpWith MSpecs M TermPost (loop body init) Φ =
      wpWith MSpecs M TermPost t (fun c => wpWith MSpecs M TermPost (loopAux body (f c)) Φ) := by
  rw [loop_bind_body body init t f h, wpWith_bind_eq]

theorem wpWith_loop_bind_cont {A B C : Type}
    (body : A → ITree (termE ⊕ₑ Eff) (A ⊕ B)) (init : A)
    (f : B → ITree (termE ⊕ₑ Eff) C) (Φ : C → IProp GF) :
    wpWith MSpecs M TermPost (loop body init >>= f) Φ =
      wpWith MSpecs M TermPost (body init) (fun
        | .inl a' => iprop(▷ wpWith MSpecs M TermPost (loop body a' >>= f) Φ)
        | .inr b => wpWith MSpecs M TermPost (f b) Φ) := by
  rw [wpWith_bind_eq, wpWith_loop_unfold]
  congr 1
  funext x
  cases x with
  | inl a' =>
    dsimp only
    rw [← wpWith_bind_eq]
  | inr b =>
    rfl

end LoopLaws

/-! ## 3. Hoare, Logically-Atomic, and Sum `MagicSpecs` Rules -/

section HoareAndAtomicRules

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {M : CoPset} {TermPost : TerminationInfo → IProp GF} {R : Type}

theorem wpWith_hoare_vis {tbl : ∀ q : Eff.I, Option (HoareMagicSpec GF Eff q)}
    {q : Eff.I} {s : HoareMagicSpec GF Eff q}
    (hfind : tbl q = some s) (hmask : s.mask ⊆ M)
    (idx : s.Idx) (k : Eff.O q → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    s.Pre idx ∗
        (∀ o, s.Post idx o ={M}=∗ wpWith (MagicSpecs.ofHoare tbl) M TermPost (k o) Φ) ⊢
      wpWith (MagicSpecs.ofHoare tbl) M TermPost (.vis (.inr q) k) Φ := by
  rw [wpWith_vis_eff]
  dsimp only [MagicSpecs.ofHoare]
  rw [hfind]
  iintro ⟨Hpre, Hpost⟩
  imodintro
  isplitr
  · ipureintro; exact hmask
  · iexists idx
    iframe Hpre Hpost

theorem wp_hoare_vis {tbl : ∀ q : Eff.I, Option (HoareMagicSpec GF Eff q)}
    {q : Eff.I} {s : HoareMagicSpec GF Eff q}
    (hfind : tbl q = some s) (hmask : s.mask ⊆ M)
    (idx : s.Idx) (k : Eff.O q → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    s.Pre idx ∗
        (∀ o, s.Post idx o ={M}=∗ wp (MagicSpecs.ofHoare tbl) M (k o) Φ) ⊢
      wp (MagicSpecs.ofHoare tbl) M (.vis (.inr q) k) Φ :=
  wpWith_hoare_vis hfind hmask idx k Φ

theorem wpWith_hoare_trigger {tbl : ∀ q : Eff.I, Option (HoareMagicSpec GF Eff q)}
    {q : Eff.I} {s : HoareMagicSpec GF Eff q}
    (hfind : tbl q = some s) (hmask : s.mask ⊆ M)
    (idx : s.Idx) (Φ : Eff.O q → IProp GF) :
    s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ Φ o) ⊢
      wpWith (MagicSpecs.ofHoare tbl) M TermPost
        (Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q) Φ := by
  rw [wpWith_trigger_eff]
  dsimp only [MagicSpecs.ofHoare]
  rw [hfind]
  iintro ⟨Hpre, Hpost⟩
  imodintro
  isplitr
  · ipureintro; exact hmask
  · iexists idx
    iframe Hpre Hpost

theorem wp_hoare_trigger {tbl : ∀ q : Eff.I, Option (HoareMagicSpec GF Eff q)}
    {q : Eff.I} {s : HoareMagicSpec GF Eff q}
    (hfind : tbl q = some s) (hmask : s.mask ⊆ M)
    (idx : s.Idx) (Φ : Eff.O q → IProp GF) :
    s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ Φ o) ⊢
      wp (MagicSpecs.ofHoare tbl) M
        (Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q) Φ :=
  wpWith_hoare_trigger hfind hmask idx Φ

theorem wpWith_hoareAll_vis (tbl : ∀ q : Eff.I, HoareMagicSpec GF Eff q)
    (q : Eff.I) (hmask : (tbl q).mask ⊆ M)
    (idx : (tbl q).Idx) (k : Eff.O q → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    (tbl q).Pre idx ∗
        (∀ o, (tbl q).Post idx o ={M}=∗ wpWith (MagicSpecs.ofHoareAll tbl) M TermPost (k o) Φ) ⊢
      wpWith (MagicSpecs.ofHoareAll tbl) M TermPost (.vis (.inr q) k) Φ :=
  wpWith_hoare_vis (tbl := fun q' => some (tbl q')) rfl hmask idx k Φ

theorem wp_hoareAll_vis (tbl : ∀ q : Eff.I, HoareMagicSpec GF Eff q)
    (q : Eff.I) (hmask : (tbl q).mask ⊆ M)
    (idx : (tbl q).Idx) (k : Eff.O q → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    (tbl q).Pre idx ∗
        (∀ o, (tbl q).Post idx o ={M}=∗ wp (MagicSpecs.ofHoareAll tbl) M (k o) Φ) ⊢
      wp (MagicSpecs.ofHoareAll tbl) M (.vis (.inr q) k) Φ :=
  wpWith_hoareAll_vis tbl q hmask idx k Φ

theorem wpWith_hoareAll_trigger (tbl : ∀ q : Eff.I, HoareMagicSpec GF Eff q)
    (q : Eff.I) (hmask : (tbl q).mask ⊆ M)
    (idx : (tbl q).Idx) (Φ : Eff.O q → IProp GF) :
    (tbl q).Pre idx ∗ (∀ o, (tbl q).Post idx o ={M}=∗ Φ o) ⊢
      wpWith (MagicSpecs.ofHoareAll tbl) M TermPost
        (Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q) Φ :=
  wpWith_hoare_trigger (tbl := fun q' => some (tbl q')) rfl hmask idx Φ

theorem wp_hoareAll_trigger (tbl : ∀ q : Eff.I, HoareMagicSpec GF Eff q)
    (q : Eff.I) (hmask : (tbl q).mask ⊆ M)
    (idx : (tbl q).Idx) (Φ : Eff.O q → IProp GF) :
    (tbl q).Pre idx ∗ (∀ o, (tbl q).Post idx o ={M}=∗ Φ o) ⊢
      wp (MagicSpecs.ofHoareAll tbl) M
        (Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q) Φ :=
  wpWith_hoareAll_trigger tbl q hmask idx Φ

theorem wpWith_atomic_vis (N : Eff.I → Namespace) (s : ∀ q : Eff.I, AtomicMagicSpec GF Eff q)
    (q : Eff.I) (idx : (s q).Idx) (k : Eff.O q → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop(|={M \ ↑(N q), ∅}=> (s q).Pre idx ∗
        (∀ o, (s q).Post idx o ={∅, M \ ↑(N q)}=∗ |={M}=>
          wpWith (MagicSpecs.ofAtomic N s) M TermPost (k o) Φ)) ⊢
      wpWith (MagicSpecs.ofAtomic N s) M TermPost (.vis (.inr q) k) Φ := by
  rw [wpWith_vis_eff]
  dsimp only [MagicSpecs.ofAtomic]
  iintro H
  imodintro
  iapply fupd_wand_left' $$ H
  iintro ⟨Hpre, Hpost⟩
  iexists idx
  iframe Hpre Hpost

theorem wpWith_atomic_trigger (N : Eff.I → Namespace)
    (s : ∀ q : Eff.I, AtomicMagicSpec GF Eff q)
    (q : Eff.I) (idx : (s q).Idx) (Φ : Eff.O q → IProp GF) :
    iprop(|={M \ ↑(N q), ∅}=> (s q).Pre idx ∗
        (∀ o, (s q).Post idx o ={∅, M \ ↑(N q)}=∗ |={M}=> Φ o)) ⊢
      wpWith (MagicSpecs.ofAtomic N s) M TermPost
        (Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q) Φ := by
  rw [wpWith_trigger_eff]
  dsimp only [MagicSpecs.ofAtomic]
  iintro H
  imodintro
  iapply fupd_wand_left' $$ H
  iintro ⟨Hpre, Hpost⟩
  iexists idx
  iframe Hpre Hpost

@[simp] theorem wpWith_sum_vis_inl {E₁ E₂ : Effect.{0}}
    (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (q : E₁.I) (k : E₁.O q → ITree (termE ⊕ₑ (E₁ ⊕ₑ E₂)) R) (Φ : R → IProp GF) :
    wpWith (ms₁.sum ms₂) M TermPost (.vis (.inr (.inl q)) k) Φ =
      ms₁.run q M (fun o => wpWith (ms₁.sum ms₂) M TermPost (k o) Φ) := by
  rw [wpWith_vis_eff, MagicSpecs.sum_run_inl]

@[simp] theorem wpWith_sum_vis_inr {E₁ E₂ : Effect.{0}}
    (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (q : E₂.I) (k : E₂.O q → ITree (termE ⊕ₑ (E₁ ⊕ₑ E₂)) R) (Φ : R → IProp GF) :
    wpWith (ms₁.sum ms₂) M TermPost (.vis (.inr (.inr q)) k) Φ =
      ms₂.run q M (fun o => wpWith (ms₁.sum ms₂) M TermPost (k o) Φ) := by
  rw [wpWith_vis_eff, MagicSpecs.sum_run_inr]

@[simp] theorem wpWith_sum_trigger_inl {E₁ E₂ : Effect.{0}}
    (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (q : E₁.I) (Φ : E₁.O q → IProp GF) :
    wpWith (ms₁.sum ms₂) M TermPost
        (Effect.trigger (E₁ := E₁) (E₂ := termE ⊕ₑ (E₁ ⊕ₑ E₂)) q) Φ =
      ms₁.run q M Φ := by
  have ht : (Effect.trigger (E₁ := E₁) (E₂ := termE ⊕ₑ (E₁ ⊕ₑ E₂)) q :
      ITree (termE ⊕ₑ (E₁ ⊕ₑ E₂)) (E₁.O q)) =
      ITree.vis (E := termE ⊕ₑ (E₁ ⊕ₑ E₂)) (Sum.inr (Sum.inl q)) (fun o => ITree.ret o) := by
    unfold Effect.trigger
    rfl
  rw [ht, wpWith_sum_vis_inl]
  simp only [wpWith_ret, ms₁.run_fupd]

@[simp] theorem wpWith_sum_trigger_inr {E₁ E₂ : Effect.{0}}
    (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (q : E₂.I) (Φ : E₂.O q → IProp GF) :
    wpWith (ms₁.sum ms₂) M TermPost
        (Effect.trigger (E₁ := E₂) (E₂ := termE ⊕ₑ (E₁ ⊕ₑ E₂)) q) Φ =
      ms₂.run q M Φ := by
  have ht : (Effect.trigger (E₁ := E₂) (E₂ := termE ⊕ₑ (E₁ ⊕ₑ E₂)) q :
      ITree (termE ⊕ₑ (E₁ ⊕ₑ E₂)) (E₂.O q)) =
      ITree.vis (E := termE ⊕ₑ (E₁ ⊕ₑ E₂)) (Sum.inr (Sum.inr q)) (fun o => ITree.ret o) := by
    unfold Effect.trigger
    rfl
  rw [ht, wpWith_sum_vis_inr]
  simp only [wpWith_ret, ms₂.run_fupd]

end HoareAndAtomicRules

/-! ## 4. Total-to-Partial `IrisITree.wpi` Bridge -/

section WpiBridge

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {TermPost : TerminationInfo → IProp GF}
  {R : Type}

/-- Lift a total-correctness `IrisITree.WPi` proof over `Hterm ⊕ₕ H` into `wpWith` at any mask `M`,
    whenever `Hterm` embeds into `TermPost` at mask `M` and `H` embeds into `MSpecs` at mask `M`. -/
theorem wpi_sum_to_wpWith_fupd_raw
    (Hterm : _root_.IrisITree.IHandler (IProp GF) termE)
    (H : _root_.IrisITree.IHandler (IProp GF) Eff)
    (M Ms : CoPset)
    (hTerm : ∀ (info : TerminationInfo) (s₁ s₂ : PEmpty → IProp GF),
      Hterm.ihandle info s₁ s₂ ⊢ |={∅, M}=> TermPost info)
    (hEmbed : ∀ (q : Eff.I) (Ψ : Eff.O q → IProp GF) (s : Eff.O q → IProp GF),
      H.ihandle q (fun o => iprop(|={∅, M}=> Ψ o)) s ⊢ |={∅, M}=> MSpecs.run q M Ψ)
    (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    _root_.IrisITree.wpi (Hterm ⊕ₕ H) Ms M t Φ ⊢
      |={Ms, M}=> wpWith MSpecs M TermPost t Φ := by
  let G : ITree (termE ⊕ₑ Eff) R → (R → IProp GF) → IProp GF := fun t' Ψ =>
    iprop(|={∅, M}=> wpWith MSpecs M TermPost t' Ψ)
  haveI : ∀ t', OFE.NonExpansive (G t') := fun t' =>
    ⟨fun {_ _ _} hΨ => BIFUpdate.ne.ne (OFE.NonExpansive.ne (f := wpWith MSpecs M TermPost t') hΨ)⟩
  iintro Hwp
  icases (_root_.IrisITree.fupd_wpi_empty (H := Hterm ⊕ₕ H) (Ms := Ms) (Me := M) Φ).mp $$ Hwp
    with >Hwp
  iapply BIFUpdate.trans
  iapply (_root_.IrisITree.wpi_iter' (H := Hterm ⊕ₕ H) (Me := M) G) $$ [] [] [] Hwp
  · iintro !> %Ψ %r Hret
    dsimp only [G]
    rw [wpWith_pure]
    iapply (fupd_mono (E1 := ∅) (E2 := M) fupd_intro) $$ Hret
  · iintro !> %Ψ %t' >Htau
    dsimp only [G]
    rw [wpWith_tau]
    iapply (BIFUpdate.trans (E1 := ∅) (E2 := M) (E3 := M))
    iapply fupd_wand_left' $$ Htau
    iintro Hw
    imodintro
    imodintro
    inext
    iexact Hw
  · iintro !> %Ψ %i %k >Hvis
    dsimp only [G]
    cases i with
    | inl info =>
      rw [wpWith_vis_term]
      irevert Hvis
      dsimp only [_root_.IrisITree.sumH]
      iintro Hvis
      iapply (fupd_mono (E1 := ∅) (E2 := M) fupd_intro)
      iapply (hTerm info) $$ Hvis
    | inr q =>
      rw [wpWith_vis_eff]
      irevert Hvis
      dsimp only [_root_.IrisITree.sumH]
      iintro Hvis
      iapply (hEmbed q (fun o => wpWith MSpecs M TermPost (k o) Ψ) _) $$ Hvis

/-- Lift a total-correctness `IrisITree.WPi` proof over `Hterm ⊕ₕ H` into `wpWith` at any mask `M`,
    assuming `[Sequential H]` and the standard `|={∅, M}=> ...` embedding with `s := fun _ => False`. -/
theorem wpi_sum_to_wpWith_fupd
    (Hterm : _root_.IrisITree.IHandler (IProp GF) termE)
    (H : _root_.IrisITree.IHandler (IProp GF) Eff)
    [_root_.IrisITree.Sequential H]
    (M Ms : CoPset)
    (hTerm : ∀ (info : TerminationInfo) (s₁ s₂ : PEmpty → IProp GF),
      Hterm.ihandle info s₁ s₂ ⊢ |={∅, M}=> TermPost info)
    (hEmbed : ∀ (q : Eff.I) (Ψ : Eff.O q → IProp GF),
      H.ihandle q (fun o => iprop(|={∅, M}=> Ψ o)) (fun _ => iprop(False)) ⊢
        |={∅, M}=> MSpecs.run q M Ψ)
    (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    _root_.IrisITree.wpi (Hterm ⊕ₕ H) Ms M t Φ ⊢
      |={Ms, M}=> wpWith MSpecs M TermPost t Φ := by
  refine wpi_sum_to_wpWith_fupd_raw Hterm H M Ms hTerm (fun q Ψ s => ?_) t Φ
  iintro Hh
  iapply hEmbed
  iapply (_root_.IrisITree.Sequential.is_seq q _ s) $$ Hh

/-- Lift a total-correctness `IrisITree.WPi` proof over `MiniRust.Iris.termH TermPost ⊕ₕ H`
    at mask `Ms, ⊤` into `|={Ms, ⊤}=> wpWith MSpecs ⊤ TermPost t Φ`. -/
theorem wpi_to_wpWith_fupd
    (H : _root_.IrisITree.IHandler (IProp GF) Eff)
    [_root_.IrisITree.Sequential H]
    (Ms : CoPset)
    (hEmbed : ∀ (q : Eff.I) (M : CoPset) (Ψ : Eff.O q → IProp GF),
      H.ihandle q (fun o => iprop(|={∅, M}=> Ψ o)) (fun _ => iprop(False)) ⊢
        |={∅, M}=> MSpecs.run q M Ψ)
    (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    _root_.IrisITree.wpi (_root_.MiniRust.Iris.termH TermPost ⊕ₕ H) Ms ⊤ t Φ ⊢
      |={Ms, ⊤}=> wpWith MSpecs ⊤ TermPost t Φ :=
  wpi_sum_to_wpWith_fupd (_root_.MiniRust.Iris.termH TermPost) H ⊤ Ms
    (fun _ _ _ => .rfl) (fun q Ψ => hEmbed q ⊤ Ψ) t Φ

/-- Lift a total-correctness `IrisITree.WPi` proof over `MiniRust.Iris.termH TermPost ⊕ₕ H`
    at mask `⊤` directly into `wpWith MSpecs ⊤ TermPost t Φ`. -/
theorem wpi_to_wpWith
    (H : _root_.IrisITree.IHandler (IProp GF) Eff)
    [_root_.IrisITree.Sequential H]
    (hEmbed : ∀ (q : Eff.I) (M : CoPset) (Ψ : Eff.O q → IProp GF),
      H.ihandle q (fun o => iprop(|={∅, M}=> Ψ o)) (fun _ => iprop(False)) ⊢
        |={∅, M}=> MSpecs.run q M Ψ)
    (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    _root_.IrisITree.wpi (_root_.MiniRust.Iris.termH TermPost ⊕ₕ H) ⊤ ⊤ t Φ ⊢
      wpWith MSpecs ⊤ TermPost t Φ := by
  refine (wpi_to_wpWith_fupd (MSpecs := MSpecs) (TermPost := TermPost) H ⊤ hEmbed t Φ).trans ?_
  rw [fupd_wpWith]

/-- Lift a total-correctness `IrisITree.WPi` proof over `termH NoErrPost ⊕ₕ H`
    at mask `⊤` directly into `wp MSpecs ⊤ t Φ`. -/
theorem wpi_to_wp
    (H : _root_.IrisITree.IHandler (IProp GF) Eff)
    [_root_.IrisITree.Sequential H]
    (hEmbed : ∀ (q : Eff.I) (M : CoPset) (Ψ : Eff.O q → IProp GF),
      H.ihandle q (fun o => iprop(|={∅, M}=> Ψ o)) (fun _ => iprop(False)) ⊢
        |={∅, M}=> MSpecs.run q M Ψ)
    (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    _root_.IrisITree.wpi (_root_.MiniRust.Iris.termH NoErrPost ⊕ₕ H) ⊤ ⊤ t Φ ⊢
      wp MSpecs ⊤ t Φ :=
  wpi_to_wpWith (MSpecs := MSpecs) (TermPost := NoErrPost) H hEmbed t Φ

/-- Lift a pure-effect `IrisITree.WPi` proof over `t : ITree Eff R` (without `termE`) into
    `wpWith` at ANY mask `M` and ANY `TermPost` via `ITree.interp (fun q => Effect.trigger q)`. -/
theorem wpi_eff_to_wpWith_fupd
    (H : _root_.IrisITree.IHandler (IProp GF) Eff)
    [_root_.IrisITree.Sequential H]
    (M Ms : CoPset)
    (hEmbed : ∀ (q : Eff.I) (M' : CoPset) (Ψ : Eff.O q → IProp GF),
      H.ihandle q (fun o => iprop(|={∅, M'}=> Ψ o)) (fun _ => iprop(False)) ⊢
        |={∅, M'}=> MSpecs.run q M' Ψ)
    (t : ITree Eff R) (Φ : R → IProp GF) :
    _root_.IrisITree.wpi H Ms M t Φ ⊢
      |={Ms, M}=> wpWith MSpecs M TermPost
        (_root_.ITree.ITree.interp
          (fun q => Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q) t) Φ := by
  let G : ITree Eff R → (R → IProp GF) → IProp GF := fun t' Ψ =>
    iprop(|={∅, M}=> wpWith MSpecs M TermPost
      (_root_.ITree.ITree.interp
        (fun q => Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q) t') Ψ)
  haveI : ∀ t', OFE.NonExpansive (G t') := fun t' =>
    ⟨fun {_ _ _} hΨ => BIFUpdate.ne.ne (OFE.NonExpansive.ne (f := wpWith MSpecs M TermPost _) hΨ)⟩
  iintro Hwp
  icases (_root_.IrisITree.fupd_wpi_empty (H := H) (Ms := Ms) (Me := M) Φ).mp $$ Hwp with >Hwp
  iapply BIFUpdate.trans
  iapply (_root_.IrisITree.wpi_iter' (H := H) (Me := M) G) $$ [] [] [] Hwp
  · iintro !> %Ψ %r Hret
    dsimp only [G]
    rw [_root_.ITree.interp_pure, wpWith_pure]
    iapply (fupd_mono (E1 := ∅) (E2 := M) fupd_intro) $$ Hret
  · iintro !> %Ψ %t' >Htau
    dsimp only [G]
    rw [_root_.ITree.interp_tau, wpWith_tau]
    iapply (BIFUpdate.trans (E1 := ∅) (E2 := M) (E3 := M))
    iapply fupd_wand_left' $$ Htau
    iintro Hw
    imodintro
    imodintro
    inext
    iexact Hw
  · iintro !> %Ψ %q %k >Hvis
    dsimp only [G]
    rw [_root_.ITree.interp_vis, wpWith_trigger_eff_bind]
    iapply hEmbed
    iapply (_root_.IrisITree.Sequential.is_seq q _ _) $$ Hvis

/-- Lift a pure-effect `IrisITree.WPi` proof over `t : ITree Eff R` directly into `wpWith` at `M`. -/
theorem wpi_eff_to_wpWith
    (H : _root_.IrisITree.IHandler (IProp GF) Eff)
    [_root_.IrisITree.Sequential H]
    (M : CoPset)
    (hEmbed : ∀ (q : Eff.I) (M' : CoPset) (Ψ : Eff.O q → IProp GF),
      H.ihandle q (fun o => iprop(|={∅, M'}=> Ψ o)) (fun _ => iprop(False)) ⊢
        |={∅, M'}=> MSpecs.run q M' Ψ)
    (t : ITree Eff R) (Φ : R → IProp GF) :
    _root_.IrisITree.wpi H M M t Φ ⊢
      wpWith MSpecs M TermPost
        (_root_.ITree.ITree.interp
          (fun q => Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q) t) Φ := by
  refine (wpi_eff_to_wpWith_fupd (MSpecs := MSpecs) (TermPost := TermPost) H M M hEmbed t Φ).trans ?_
  rw [fupd_wpWith]

/-- Lift a pure-effect `IrisITree.WPi` proof over `t : ITree Eff R` directly into `wp` at `M`. -/
theorem wpi_eff_to_wp
    (H : _root_.IrisITree.IHandler (IProp GF) Eff)
    [_root_.IrisITree.Sequential H]
    (M : CoPset)
    (hEmbed : ∀ (q : Eff.I) (M' : CoPset) (Ψ : Eff.O q → IProp GF),
      H.ihandle q (fun o => iprop(|={∅, M'}=> Ψ o)) (fun _ => iprop(False)) ⊢
        |={∅, M'}=> MSpecs.run q M' Ψ)
    (t : ITree Eff R) (Φ : R → IProp GF) :
    _root_.IrisITree.wpi H M M t Φ ⊢
      wp MSpecs M
        (_root_.ITree.ITree.interp
          (fun q => Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q) t) Φ :=
  wpi_eff_to_wpWith (MSpecs := MSpecs) (TermPost := NoErrPost) H M hEmbed t Φ

end WpiBridge

/-! ## 5. Effect-Sum / Subeffect Lifting & `EmptyE` Elimination -/

section SubeffectLifting

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {M : CoPset} {TermPost : TerminationInfo → IProp GF} {R : Type}

private theorem trigger_termE_sum_inl {E₁ E₂ : Effect.{0}} [sub : E₁ -< E₂]
    (info : TerminationInfo) :
    (Effect.trigger (E₁ := termE ⊕ₑ E₁) (E₂ := termE ⊕ₑ E₂) (Sum.inl info) :
        ITree (termE ⊕ₑ E₂) PEmpty) =
      ITree.vis (E := termE ⊕ₑ E₂) (Sum.inl info) (fun o : PEmpty => ITree.ret o) := by
  unfold Effect.trigger
  rfl

private theorem trigger_sub_sum_inr {E₁ E₂ : Effect.{0}} [sub : E₁ -< E₂]
    (q : E₁.I) :
    (Effect.trigger (E₁ := termE ⊕ₑ E₁) (E₂ := termE ⊕ₑ E₂) (Sum.inr q) :
        ITree (termE ⊕ₑ E₂) (E₁.O q)) =
      ITree.vis (E := termE ⊕ₑ E₂) (Sum.inr (sub.map q).1) (fun o => ITree.ret ((sub.map q).2 o)) := by
  unfold Effect.trigger
  rfl

/-- General subeffect lifting for `wpWith`: given `sub : E₁ -< E₂` and a compatible `MagicSpecs`
    embedding `hCompat`, lifting `t : ITree (termE ⊕ₑ E₁) R` via `ITree.interp Effect.trigger`
    preserves `wpWith`. -/
theorem wpWith_interp_trigger {E₁ E₂ : Effect.{0}} [sub : E₁ -< E₂]
    {ms₁ : MagicSpecs GF E₁} {ms₂ : MagicSpecs GF E₂}
    (hCompat : ∀ (q : E₁.I) (Ψ : E₁.O q → IProp GF),
      ms₁.run q M Ψ ⊢ ms₂.run (sub.map q).1 M (fun o => Ψ ((sub.map q).2 o)))
    (t : ITree (termE ⊕ₑ E₁) R) (Φ : R → IProp GF) :
    wpWith ms₁ M TermPost t Φ ⊢
      wpWith ms₂ M TermPost
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₁) (E₂ := termE ⊕ₑ E₂) i) t) Φ := by
  let lift : ITree (termE ⊕ₑ E₁) R → ITree (termE ⊕ₑ E₂) R :=
    _root_.ITree.ITree.interp
      (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₁) (E₂ := termE ⊕ₑ E₂) i)
  let Inv : ITree (termE ⊕ₑ E₂) R → IProp GF := fun u =>
    iprop(∃ t' : ITree (termE ⊕ₑ E₁) R, ⌜u = lift t'⌝ ∗ wpWith ms₁ M TermPost t' Φ)
  iintro Ht
  iapply (wpWith_coind (MSpecs := ms₂) (M := M) (TermPost := TermPost) (Φ := Φ) Inv)
    $$ [] %(lift t) [Ht]
  · iintro !> %u ⟨%t', %heq, Ht⟩
    subst heq
    cases hu : t'.unfold with
    | ret r =>
      have ht' : t' = ITree.ret r := by
        rw [← _root_.ITree.ITree.unfold_fold t', hu]
        rfl
      subst ht'
      dsimp only [lift]
      rw [show (ITree.ret r : ITree (termE ⊕ₑ E₁) R) = pure r from rfl, _root_.ITree.interp_pure]
      dsimp only [wpWithPre]
      rw [_root_.ITree.unfold_pure]
      irevert Ht
      rw [wpWith_pure]
      iintro Ht
      iexact Ht
    | tau t'' =>
      have ht' : t' = ITree.tau t'' := by
        rw [← _root_.ITree.ITree.unfold_fold t', hu]
        rfl
      subst ht'
      dsimp only [lift]
      rw [_root_.ITree.interp_tau]
      dsimp only [wpWithPre]
      rw [_root_.ITree.unfold_tau]
      irevert Ht
      rw [wpWith_tau]
      iintro Ht
      imod Ht
      imodintro
      inext
      ileft
      dsimp only [Inv]
      iexists t''
      isplitr
      · ipureintro; rfl
      · iexact Ht
    | vis i k' =>
      have ht' : t' = ITree.vis i k' := by
        rw [← _root_.ITree.ITree.unfold_fold t', hu]
        rfl
      subst ht'
      dsimp only [lift]
      rw [_root_.ITree.interp_vis]
      cases i with
      | inl info =>
        rw [trigger_termE_sum_inl (E₁ := E₁) (E₂ := E₂), _root_.ITree.vis_bind]
        dsimp only [wpWithPre]
        erw [_root_.ITree.unfold_vis]
        irevert Ht
        erw [wpWith_vis_term]
        iintro Ht
        iexact Ht
      | inr q =>
        rw [trigger_sub_sum_inr (E₁ := E₁) (E₂ := E₂), _root_.ITree.vis_bind]
        have hk : (fun o : E₂.O (sub.map q).1 =>
            ITree.ret ((sub.map q).2 o) >>= fun x => lift (k' x)) =
            (fun o : E₂.O (sub.map q).1 => lift (k' ((sub.map q).2 o))) := by
          funext o
          exact _root_.ITree.itree_ret_bind ((sub.map q).2 o) (fun x => lift (k' x))
        dsimp only [wpWithPre]
        erw [_root_.ITree.unfold_vis]
        rw [hk]
        irevert Ht
        erw [wpWith_vis_eff]
        iintro Ht
        ihave Hrun := hCompat q (fun x => wpWith ms₁ M TermPost (k' x) Φ) $$ Ht
        iapply (ms₂.wand (sub.map q).1 M) $$ [] Hrun
        iintro %o Ho
        ileft
        dsimp only [Inv]
        iexists (k' ((sub.map q).2 o))
        isplitr
        · ipureintro; rfl
        · iexact Ho
  · dsimp only [Inv]
    iexists t
    isplitr
    · ipureintro; rfl
    · iexact Ht

/-- Reverse subeffect lifting for `wpWith`: when `ms₂` embeds back into `ms₁` along `(sub.map q).2 = id`
    (or any `hCompatRev`), `wpWith` over the lifted tree entails `wpWith` over the original tree. -/
theorem wpWith_interp_trigger_inv {E₁ E₂ : Effect.{0}} [sub : E₁ -< E₂]
    {ms₁ : MagicSpecs GF E₁} {ms₂ : MagicSpecs GF E₂}
    (hCompatRev : ∀ (q : E₁.I) (Ψ : E₁.O q → IProp GF),
      ms₂.run (sub.map q).1 M (fun o => Ψ ((sub.map q).2 o)) ⊢ ms₁.run q M Ψ)
    (t : ITree (termE ⊕ₑ E₁) R) (Φ : R → IProp GF) :
    wpWith ms₂ M TermPost
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₁) (E₂ := termE ⊕ₑ E₂) i) t) Φ ⊢
      wpWith ms₁ M TermPost t Φ := by
  let lift : ITree (termE ⊕ₑ E₁) R → ITree (termE ⊕ₑ E₂) R :=
    _root_.ITree.ITree.interp
      (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₁) (E₂ := termE ⊕ₑ E₂) i)
  let Inv : ITree (termE ⊕ₑ E₁) R → IProp GF := fun t' =>
    wpWith ms₂ M TermPost (lift t') Φ
  iintro Ht
  iapply (wpWith_coind (MSpecs := ms₁) (M := M) (TermPost := TermPost) (Φ := Φ) Inv)
    $$ [] %t Ht
  iintro !> %t' Ht
  irevert Ht
  dsimp only [Inv]
  iintro Ht
  cases hu : t'.unfold with
  | ret r =>
    have ht' : t' = ITree.ret r := by
      rw [← _root_.ITree.ITree.unfold_fold t', hu]
      rfl
    subst ht'
    dsimp only [wpWithPre]
    rw [_root_.ITree.unfold_ret]
    irevert Ht
    dsimp only [lift]
    rw [show (ITree.ret r : ITree (termE ⊕ₑ E₁) R) = pure r from rfl,
      _root_.ITree.interp_pure, wpWith_pure]
    iintro Ht
    iexact Ht
  | tau t'' =>
    have ht' : t' = ITree.tau t'' := by
      rw [← _root_.ITree.ITree.unfold_fold t', hu]
      rfl
    subst ht'
    dsimp only [wpWithPre]
    rw [_root_.ITree.unfold_tau]
    irevert Ht
    dsimp only [lift]
    rw [_root_.ITree.interp_tau, wpWith_tau]
    iintro Ht
    imod Ht
    imodintro
    inext
    ileft
    iexact Ht
  | vis i k' =>
    have ht' : t' = ITree.vis i k' := by
      rw [← _root_.ITree.ITree.unfold_fold t', hu]
      rfl
    subst ht'
    cases i with
    | inl info =>
      dsimp only [wpWithPre]
      erw [_root_.ITree.unfold_vis]
      irevert Ht
      dsimp only [lift]
      rw [_root_.ITree.interp_vis, trigger_termE_sum_inl (E₁ := E₁) (E₂ := E₂),
        _root_.ITree.vis_bind]
      erw [wpWith_vis_term]
      iintro Ht
      iexact Ht
    | inr q =>
      dsimp only [wpWithPre]
      erw [_root_.ITree.unfold_vis]
      irevert Ht
      dsimp only [lift]
      rw [_root_.ITree.interp_vis, trigger_sub_sum_inr (E₁ := E₁) (E₂ := E₂),
        _root_.ITree.vis_bind]
      have hk : (fun o : E₂.O (sub.map q).1 =>
          ITree.ret ((sub.map q).2 o) >>= fun x => lift (k' x)) =
          (fun o : E₂.O (sub.map q).1 => lift (k' ((sub.map q).2 o))) := by
        funext o
        exact _root_.ITree.itree_ret_bind ((sub.map q).2 o) (fun x => lift (k' x))
      rw [hk]
      erw [wpWith_vis_eff]
      iintro Ht
      iapply (ms₁.wand q M) $$ [] [Ht]
      · iintro %x Hx
        ileft
        iexact Hx
      · iapply (hCompatRev q (fun x => wpWith ms₂ M TermPost (lift (k' x)) Φ))
        iexact Ht

/-- General subeffect lifting for `wp` (`NoErrPost`). -/
theorem wp_interp_trigger {E₁ E₂ : Effect.{0}} [sub : E₁ -< E₂]
    {ms₁ : MagicSpecs GF E₁} {ms₂ : MagicSpecs GF E₂}
    (hCompat : ∀ (q : E₁.I) (Ψ : E₁.O q → IProp GF),
      ms₁.run q M Ψ ⊢ ms₂.run (sub.map q).1 M (fun o => Ψ ((sub.map q).2 o)))
    (t : ITree (termE ⊕ₑ E₁) R) (Φ : R → IProp GF) :
    wp ms₁ M t Φ ⊢
      wp ms₂ M
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₁) (E₂ := termE ⊕ₑ E₂) i) t) Φ :=
  wpWith_interp_trigger hCompat t Φ

/-- Exact left sum-lifting equation for `MagicSpecs.sum`. -/
theorem wpWith_lift_left_eq {E₁ E₂ : Effect.{0}}
    (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (t : ITree (termE ⊕ₑ E₁) R) (Φ : R → IProp GF) :
    wpWith (ms₁.sum ms₂) M TermPost
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₁) (E₂ := termE ⊕ₑ (E₁ ⊕ₑ E₂)) i) t) Φ =
      wpWith ms₁ M TermPost t Φ := by
  apply BIBase.BiEntails.to_eq
  constructor
  · exact wpWith_interp_trigger_inv (E₁ := E₁) (E₂ := E₁ ⊕ₑ E₂)
      (ms₁ := ms₁) (ms₂ := ms₁.sum ms₂) (fun _ _ => .rfl) t Φ
  · exact wpWith_interp_trigger (E₁ := E₁) (E₂ := E₁ ⊕ₑ E₂)
      (ms₁ := ms₁) (ms₂ := ms₁.sum ms₂) (fun _ _ => .rfl) t Φ

/-- Left sum-lifting (`⊢`) for `wpWith` over `MagicSpecs.sum`. -/
theorem wpWith_lift_left {E₁ E₂ : Effect.{0}}
    (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (t : ITree (termE ⊕ₑ E₁) R) (Φ : R → IProp GF) :
    wpWith ms₁ M TermPost t Φ ⊢
      wpWith (ms₁.sum ms₂) M TermPost
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₁) (E₂ := termE ⊕ₑ (E₁ ⊕ₑ E₂)) i) t) Φ := by
  rw [wpWith_lift_left_eq]

/-- Exact left sum-lifting equation for `wp` (`NoErrPost`). -/
theorem wp_lift_left_eq {E₁ E₂ : Effect.{0}}
    (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (t : ITree (termE ⊕ₑ E₁) R) (Φ : R → IProp GF) :
    wp (ms₁.sum ms₂) M
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₁) (E₂ := termE ⊕ₑ (E₁ ⊕ₑ E₂)) i) t) Φ =
      wp ms₁ M t Φ :=
  wpWith_lift_left_eq ms₁ ms₂ t Φ

/-- Left sum-lifting (`⊢`) for `wp` over `MagicSpecs.sum`. -/
theorem wp_lift_left {E₁ E₂ : Effect.{0}}
    (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (t : ITree (termE ⊕ₑ E₁) R) (Φ : R → IProp GF) :
    wp ms₁ M t Φ ⊢
      wp (ms₁.sum ms₂) M
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₁) (E₂ := termE ⊕ₑ (E₁ ⊕ₑ E₂)) i) t) Φ :=
  wpWith_lift_left ms₁ ms₂ t Φ

/-- Exact right sum-lifting equation for `MagicSpecs.sum`. -/
theorem wpWith_lift_right_eq {E₁ E₂ : Effect.{0}}
    (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (t : ITree (termE ⊕ₑ E₂) R) (Φ : R → IProp GF) :
    wpWith (ms₁.sum ms₂) M TermPost
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₂) (E₂ := termE ⊕ₑ (E₁ ⊕ₑ E₂)) i) t) Φ =
      wpWith ms₂ M TermPost t Φ := by
  apply BIBase.BiEntails.to_eq
  constructor
  · exact wpWith_interp_trigger_inv (E₁ := E₂) (E₂ := E₁ ⊕ₑ E₂)
      (ms₁ := ms₂) (ms₂ := ms₁.sum ms₂) (fun _ _ => .rfl) t Φ
  · exact wpWith_interp_trigger (E₁ := E₂) (E₂ := E₁ ⊕ₑ E₂)
      (ms₁ := ms₂) (ms₂ := ms₁.sum ms₂) (fun _ _ => .rfl) t Φ

/-- Right sum-lifting (`⊢`) for `wpWith` over `MagicSpecs.sum`. -/
theorem wpWith_lift_right {E₁ E₂ : Effect.{0}}
    (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (t : ITree (termE ⊕ₑ E₂) R) (Φ : R → IProp GF) :
    wpWith ms₂ M TermPost t Φ ⊢
      wpWith (ms₁.sum ms₂) M TermPost
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₂) (E₂ := termE ⊕ₑ (E₁ ⊕ₑ E₂)) i) t) Φ := by
  rw [wpWith_lift_right_eq]

/-- Exact right sum-lifting equation for `wp` (`NoErrPost`). -/
theorem wp_lift_right_eq {E₁ E₂ : Effect.{0}}
    (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (t : ITree (termE ⊕ₑ E₂) R) (Φ : R → IProp GF) :
    wp (ms₁.sum ms₂) M
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₂) (E₂ := termE ⊕ₑ (E₁ ⊕ₑ E₂)) i) t) Φ =
      wp ms₂ M t Φ :=
  wpWith_lift_right_eq ms₁ ms₂ t Φ

/-- Right sum-lifting (`⊢`) for `wp` over `MagicSpecs.sum`. -/
theorem wp_lift_right {E₁ E₂ : Effect.{0}}
    (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (t : ITree (termE ⊕ₑ E₂) R) (Φ : R → IProp GF) :
    wp ms₂ M t Φ ⊢
      wp (ms₁.sum ms₂) M
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ E₂) (E₂ := termE ⊕ₑ (E₁ ⊕ₑ E₂)) i) t) Φ :=
  wpWith_lift_right ms₁ ms₂ t Φ

/-- Lift any `ITree (termE ⊕ₑ EmptyE) R` into `ITree (termE ⊕ₑ Eff) R` for arbitrary
    `Eff` and `MSpecs : MagicSpecs GF Eff` (independent of which `Subeffect EmptyE _` instance
    Lean synthesized). -/
theorem wpWith_empty_lift {Eff : Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    [sub : (termE ⊕ₑ EmptyE) -< (termE ⊕ₑ Eff)]
    (hSubInl : ∀ info, (sub.map (.inl info)).1 = Sum.inl info)
    (t : ITree (termE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpWith (MagicSpecs.empty (GF := GF)) M TermPost t Φ ⊢
      wpWith MSpecs M TermPost
        (_root_.ITree.ITree.interp
          (fun i => @Effect.trigger (termE ⊕ₑ EmptyE) (termE ⊕ₑ Eff) sub i) t) Φ := by
  have hEq :
      (fun i : (termE ⊕ₑ EmptyE).I =>
        @Effect.trigger (termE ⊕ₑ EmptyE) (termE ⊕ₑ Eff) sub i) =
      (fun i : (termE ⊕ₑ EmptyE).I =>
        @Effect.trigger (termE ⊕ₑ EmptyE) (termE ⊕ₑ Eff)
          (@_root_.ITree.instSubeffectSumE termE EmptyE (termE ⊕ₑ Eff)
            _root_.ITree.instSubSumL
            (@_root_.ITree.instSubSumR EmptyE Eff termE instSubeffectEmptyE)) i) := by
    funext i
    cases i with
    | inl info =>
      unfold Effect.trigger
      have hfst : (sub.map (Sum.inl info)).1 = Sum.inl info := hSubInl info
      rcases hmap : sub.map (Sum.inl info) with ⟨i₂, f⟩
      simp only [hmap] at hfst
      subst hfst
      dsimp only
      change ITree.vis (E := termE ⊕ₑ Eff) (Sum.inl info) (fun x => ITree.ret (f x)) =
        ITree.vis (E := termE ⊕ₑ Eff) (Sum.inl info) (fun x : PEmpty => ITree.ret x)
      congr 1
      funext x
      exact PEmpty.elim x
    | inr q => exact PEmpty.elim q
  rw [hEq]
  exact wpWith_interp_trigger (E₁ := EmptyE) (E₂ := Eff)
    (sub := instSubeffectEmptyE) (ms₁ := MagicSpecs.empty) (ms₂ := MSpecs)
    (fun q _ => PEmpty.elim q) t Φ

/-- Canonical `wpWith_empty_lift` for the default `Subeffect` instance. -/
theorem wpWith_empty_lift_default {Eff : Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (t : ITree (termE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpWith (MagicSpecs.empty (GF := GF)) M TermPost t Φ ⊢
      wpWith MSpecs M TermPost
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ EmptyE) (E₂ := termE ⊕ₑ Eff) i) t) Φ :=
  wpWith_empty_lift MSpecs (fun _ => rfl) t Φ

/-- Lift any `ITree (termE ⊕ₑ EmptyE) R` into `wp MSpecs M ... Φ` (`NoErrPost`). -/
theorem wp_empty_lift {Eff : Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (t : ITree (termE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wp (MagicSpecs.empty (GF := GF)) M t Φ ⊢
      wp MSpecs M
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ EmptyE) (E₂ := termE ⊕ₑ Eff) i) t) Φ :=
  wpWith_empty_lift_default MSpecs t Φ

/-- Lift a panic-free `wpPure` (`EmptyE`, `NoErrPost`) specification into `wpWith MSpecs M TermPost`
    over any effect stack `Eff` and `TermPost`. -/
theorem wp_empty_lift_wpWith {Eff : Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (t : ITree (termE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) :
    wpPure M t Φ ⊢
      wpWith MSpecs M TermPost
        (_root_.ITree.ITree.interp
          (fun i => Effect.trigger (E₁ := termE ⊕ₑ EmptyE) (E₂ := termE ⊕ₑ Eff) i) t) Φ :=
  (wp_to_wpWith (MSpecs := MagicSpecs.empty) TermPost).trans (wpWith_empty_lift_default MSpecs t Φ)

/-- `wpWith` over `EmptyE.elim` (lifting pure `ITree EmptyE R` into `ITree (termE ⊕ₑ Eff) R`). -/
theorem wpWith_emptyE_elim {Eff : Effect.{0}} (MSpecs : MagicSpecs GF Eff)
    (t : ITree EmptyE R) (Φ : R → IProp GF) :
    iprop(∀ r, Φ r) ⊢
      wpWith MSpecs M TermPost (EmptyE.elim (E := termE ⊕ₑ Eff) t) Φ := by
  let Inv : ITree (termE ⊕ₑ Eff) R → IProp GF := fun u =>
    iprop(∃ t' : ITree EmptyE R, ⌜u = EmptyE.elim (E := termE ⊕ₑ Eff) t'⌝ ∗ (∀ r, Φ r))
  iintro HΦ
  iapply (wpWith_coind (MSpecs := MSpecs) (M := M) (TermPost := TermPost) (Φ := Φ) Inv)
    $$ [] %(EmptyE.elim t) [HΦ]
  · iintro !> %u ⟨%t', %heq, Ht'⟩
    subst heq
    cases hu : t'.unfold with
    | ret r =>
      have ht' : t' = ITree.ret r := by
        rw [← _root_.ITree.ITree.unfold_fold t', hu]
        rfl
      subst ht'
      rw [EmptyE.elim_ret]
      dsimp only [wpWithPre]
      rw [_root_.ITree.unfold_ret]
      imodintro
      iapply Ht'
    | tau t'' =>
      have ht' : t' = ITree.tau t'' := by
        rw [← _root_.ITree.ITree.unfold_fold t', hu]
        rfl
      subst ht'
      rw [EmptyE.elim_tau]
      dsimp only [wpWithPre]
      rw [_root_.ITree.unfold_tau]
      imodintro
      inext
      ileft
      dsimp only [Inv]
      iexists t''
      isplitr
      · ipureintro; rfl
      · iexact Ht'
    | vis i k' =>
      exact PEmpty.elim i
  · dsimp only [Inv]
    iexists t
    isplitr
    · ipureintro; rfl
    · iexact HΦ

end SubeffectLifting

/-! ## 6. Stdlib Helper Specs (`vec_push_itree`, `box_new_itree`) -/

section StdlibHelperSpecs

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF}

/-- Exact `wpWith` equation for `vec_push_itree` under `vecPushSafeBound lay_T xs.length = true`. -/
theorem wpWith_vec_push_itree_safe_eq {α : Type}
    {lay_T : RustLayout} {xs : List α} {x : α}
    (hsafe : vecPushSafeBound lay_T xs.length = true)
    (Φ : Unit × List α → IProp GF) :
    wpWith MSpecs M TermPost (vec_push_itree (E := termE ⊕ₑ Eff) lay_T xs x) Φ =
      iprop(|={M}=> Φ ((), xs ++ [x])) := by
  rw [vec_push_itree_safe hsafe, wpWith_pure]

/-- `wpWith` introduction rule for `vec_push_itree` under `vecPushSafeBound = true`. -/
theorem wpWith_vec_push_itree_safe {α : Type}
    {lay_T : RustLayout} {xs : List α} {x : α}
    (hsafe : vecPushSafeBound lay_T xs.length = true)
    (Φ : Unit × List α → IProp GF) :
    Φ ((), xs ++ [x]) ⊢
      wpWith MSpecs M TermPost (vec_push_itree (E := termE ⊕ₑ Eff) lay_T xs x) Φ := by
  rw [wpWith_vec_push_itree_safe_eq hsafe]
  exact fupd_intro

/-- Exact `wp` (`NoErrPost`) equation for `vec_push_itree` under `vecPushSafeBound = true`. -/
theorem wp_vec_push_itree_safe_eq {α : Type}
    {lay_T : RustLayout} {xs : List α} {x : α}
    (hsafe : vecPushSafeBound lay_T xs.length = true)
    (Φ : Unit × List α → IProp GF) :
    wp MSpecs M (vec_push_itree (E := termE ⊕ₑ Eff) lay_T xs x) Φ =
      iprop(|={M}=> Φ ((), xs ++ [x])) :=
  wpWith_vec_push_itree_safe_eq hsafe Φ

/-- `wp` (`NoErrPost`) introduction rule for `vec_push_itree` under `vecPushSafeBound = true`. -/
theorem wp_vec_push_itree_safe {α : Type}
    {lay_T : RustLayout} {xs : List α} {x : α}
    (hsafe : vecPushSafeBound lay_T xs.length = true)
    (Φ : Unit × List α → IProp GF) :
    Φ ((), xs ++ [x]) ⊢
      wp MSpecs M (vec_push_itree (E := termE ⊕ₑ Eff) lay_T xs x) Φ :=
  wpWith_vec_push_itree_safe hsafe Φ

/-- Exact `wpWith` equation for `vec_push_itree` when `vecPushSafeBound = false`. -/
theorem wpWith_vec_push_itree_unsafe_eq {α : Type}
    {lay_T : RustLayout} {xs : List α} {x : α}
    (hunsafe : vecPushSafeBound lay_T xs.length = false)
    (Φ : Unit × List α → IProp GF) :
    wpWith MSpecs M TermPost (vec_push_itree (E := termE ⊕ₑ Eff) lay_T xs x) Φ =
      iprop(|={M}=> TermPost .Abort) := by
  rw [vec_push_itree_unsafe hunsafe, wpWith_panic]

/-- `wpWith` introduction rule for `vec_push_itree` when `vecPushSafeBound = false`. -/
theorem wpWith_vec_push_itree_unsafe {α : Type}
    {lay_T : RustLayout} {xs : List α} {x : α}
    (hunsafe : vecPushSafeBound lay_T xs.length = false)
    (Φ : Unit × List α → IProp GF) :
    TermPost .Abort ⊢
      wpWith MSpecs M TermPost (vec_push_itree (E := termE ⊕ₑ Eff) lay_T xs x) Φ := by
  rw [wpWith_vec_push_itree_unsafe_eq hunsafe]
  exact fupd_intro

/-- Unconditional panic-allowing `wpWith` spec for `vec_push_itree` whenever `⊢ TermPost .Abort`. -/
theorem wpWith_vec_push_itree_panic {α : Type}
    (lay_T : RustLayout) (xs : List α) (x : α) (Φ : Unit × List α → IProp GF)
    (hpanic : ⊢ TermPost .Abort) :
    Φ ((), xs ++ [x]) ⊢
      wpWith MSpecs M TermPost (vec_push_itree (E := termE ⊕ₑ Eff) lay_T xs x) Φ := by
  cases h : vecPushSafeBound lay_T xs.length
  · refine (affine.trans hpanic).trans (wpWith_vec_push_itree_unsafe h Φ)
  · exact wpWith_vec_push_itree_safe h Φ

/-- Branch-split BI spec for `vec_push_itree` without external side conditions. -/
theorem wpWith_vec_push_itree {α : Type}
    (lay_T : RustLayout) (xs : List α) (x : α) (Φ : Unit × List α → IProp GF) :
    iprop((⌜vecPushSafeBound lay_T xs.length = true⌝ -∗ Φ ((), xs ++ [x])) ∧ TermPost .Abort) ⊢
      wpWith MSpecs M TermPost (vec_push_itree (E := termE ⊕ₑ Eff) lay_T xs x) Φ := by
  cases h : vecPushSafeBound lay_T xs.length
  · refine and_elim_r.trans (wpWith_vec_push_itree_unsafe h Φ)
  · refine and_elim_l.trans ?_
    refine .trans ?_ (wpWith_vec_push_itree_safe h Φ)
    iintro H
    iapply H
    ipureintro
    rfl

/-- Exact `wpWith` equation for `box_new_itree` when `lay_T.size ≠ 0`. -/
theorem wpWith_box_new_itree_nonZst_eq {α : Type}
    {lay_T : RustLayout} (x : α) (hnz : lay_T.size ≠ 0) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (box_new_itree (E := termE ⊕ₑ Eff) lay_T x) Φ =
      iprop(|={M}=> Φ x) := by
  rw [box_new_itree_nonZst x hnz, wpWith_pure]

/-- `wpWith` introduction rule for `box_new_itree` when `lay_T.size ≠ 0`. -/
theorem wpWith_box_new_itree_nonZst {α : Type}
    {lay_T : RustLayout} (x : α) (hnz : lay_T.size ≠ 0) (Φ : α → IProp GF) :
    Φ x ⊢ wpWith MSpecs M TermPost (box_new_itree (E := termE ⊕ₑ Eff) lay_T x) Φ := by
  rw [wpWith_box_new_itree_nonZst_eq x hnz]
  exact fupd_intro

/-- `wpWith` introduction rule for `box_new_itree` when `0 < lay_T.size`. -/
theorem wpWith_box_new_itree_pos {α : Type}
    {lay_T : RustLayout} (x : α) (hpos : 0 < lay_T.size) (Φ : α → IProp GF) :
    Φ x ⊢ wpWith MSpecs M TermPost (box_new_itree (E := termE ⊕ₑ Eff) lay_T x) Φ :=
  wpWith_box_new_itree_nonZst x (Nat.ne_of_gt hpos) Φ

/-- Exact `wp` (`NoErrPost`) equation for `box_new_itree` when `lay_T.size ≠ 0`. -/
theorem wp_box_new_itree_nonZst_eq {α : Type}
    {lay_T : RustLayout} (x : α) (hnz : lay_T.size ≠ 0) (Φ : α → IProp GF) :
    wp MSpecs M (box_new_itree (E := termE ⊕ₑ Eff) lay_T x) Φ = iprop(|={M}=> Φ x) :=
  wpWith_box_new_itree_nonZst_eq x hnz Φ

/-- `wp` (`NoErrPost`) introduction rule for `box_new_itree` when `lay_T.size ≠ 0`. -/
theorem wp_box_new_itree_nonZst {α : Type}
    {lay_T : RustLayout} (x : α) (hnz : lay_T.size ≠ 0) (Φ : α → IProp GF) :
    Φ x ⊢ wp MSpecs M (box_new_itree (E := termE ⊕ₑ Eff) lay_T x) Φ :=
  wpWith_box_new_itree_nonZst x hnz Φ

/-- `wp` (`NoErrPost`) introduction rule for `box_new_itree` when `0 < lay_T.size`. -/
theorem wp_box_new_itree_pos {α : Type}
    {lay_T : RustLayout} (x : α) (hpos : 0 < lay_T.size) (Φ : α → IProp GF) :
    Φ x ⊢ wp MSpecs M (box_new_itree (E := termE ⊕ₑ Eff) lay_T x) Φ :=
  wpWith_box_new_itree_pos x hpos Φ

/-- Exact `wpWith` equation for `box_new_itree` on ZSTs (`lay_T.size = 0`). -/
theorem wpWith_box_new_itree_zst_eq {α : Type}
    {lay_T : RustLayout} (x : α) (hz : lay_T.size = 0) (Φ : α → IProp GF) :
    wpWith MSpecs M TermPost (box_new_itree (E := termE ⊕ₑ Eff) lay_T x) Φ =
      iprop(|={M}=> TermPost .Abort) := by
  rw [box_new_itree_zst x hz, wpWith_panic]

/-- `wpWith` introduction rule for `box_new_itree` on ZSTs (`lay_T.size = 0`). -/
theorem wpWith_box_new_itree_zst {α : Type}
    {lay_T : RustLayout} (x : α) (hz : lay_T.size = 0) (Φ : α → IProp GF) :
    TermPost .Abort ⊢
      wpWith MSpecs M TermPost (box_new_itree (E := termE ⊕ₑ Eff) lay_T x) Φ := by
  rw [wpWith_box_new_itree_zst_eq x hz]
  exact fupd_intro

/-- Unconditional panic-allowing `wpWith` spec for `box_new_itree` whenever `⊢ TermPost .Abort`. -/
theorem wpWith_box_new_itree_panic {α : Type}
    (lay_T : RustLayout) (x : α) (Φ : α → IProp GF) (hpanic : ⊢ TermPost .Abort) :
    Φ x ⊢ wpWith MSpecs M TermPost (box_new_itree (E := termE ⊕ₑ Eff) lay_T x) Φ := by
  by_cases hz : lay_T.size = 0
  · refine (affine.trans hpanic).trans (wpWith_box_new_itree_zst x hz Φ)
  · exact wpWith_box_new_itree_nonZst x hz Φ

/-- Branch-split BI spec for `box_new_itree` without external side conditions. -/
theorem wpWith_box_new_itree {α : Type}
    (lay_T : RustLayout) (x : α) (Φ : α → IProp GF) :
    iprop((⌜lay_T.size ≠ 0⌝ -∗ Φ x) ∧ TermPost .Abort) ⊢
      wpWith MSpecs M TermPost (box_new_itree (E := termE ⊕ₑ Eff) lay_T x) Φ := by
  by_cases hz : lay_T.size = 0
  · refine and_elim_r.trans (wpWith_box_new_itree_zst x hz Φ)
  · refine and_elim_l.trans ?_
    refine .trans ?_ (wpWith_box_new_itree_nonZst x hz Φ)
    iintro H
    iapply H
    ipureintro
    exact hz

end StdlibHelperSpecs

end Aeneas.ITree
