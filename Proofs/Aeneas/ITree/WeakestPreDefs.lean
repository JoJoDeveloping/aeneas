/-
  Greatest-Fixpoint Weakest Precondition Definitions & Fundamental Rules
  (`Aeneas.ITree.WeakestPreDefs`).

  Wave-0 contract (`M02`) defining partial-correctness weakest preconditions over
  `_root_.ITree.ITree (MiniRust.Iris.termE ⊕ₑ Eff) R`:
  1. `MagicSpecs`, `HoareMagicSpec` (`Pre`, `Post`, `mask`), `AtomicMagicSpec`,
     `HasMagicSpecs`, `MagicSpecs.empty`, `MagicSpecs.ofHoare`, `MagicSpecs.ofHoareAll`,
     `MagicSpecs.ofAtomic`, `MagicSpecs.sum`, and `OFE`/`IsCOFE` instances.
  2. Monotone pre-fixpoint functional `wpWithPre` (`BIMonoPred`) and greatest fixpoint
     `wpWith MSpecs M TermPost t Φ` (`bi_greatest_fixpoint`), plus `NoErrPost` and
     `abbrev wp MSpecs M t Φ := wpWith MSpecs M NoErrPost t Φ` (and `wpMWith`/`wpM`/`wpPure`).
  3. Unfolding equations (`wpWith_unfold`, `wpWith_ret`, `wpWith_pure`, `wpWith_tau`,
     `wpWith_vis_term`, `wpWith_term_eq`, `wpWith_term`, `wpWith_panic`, `wpWith_ub`,
     `wpWith_exitStop`, `wpWith_vis_eff`, `wpWith_trigger_eff`) and `fupd_wpWith`.
  4. Coinduction (`wpWith_coind`), structural weakening (`wpWith_wand_fupd`, `wpWith_wand`,
     `wpWith_mono`, `wpWith_mono_termPost`, `wp_to_wpWith`, `wpWith_fupd`,
     `wpWith_frame_l`/`_r`, `wpWith_mask_mono`), and Iris ProofMode instances.
-/
import Proofs.Aeneas.ITree.Effects
import Iris.BI.Lib.Fixpoint

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat

namespace Aeneas.ITree

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE
open _root_.Iris.OFE _root_.Iris.ProofMode
open _root_.ITree (Effect Subeffect ITree ITreeF)
open _root_.MiniRust (TerminationInfo)
open _root_.MiniRust.Iris (termE)

/-! ## 1. Fancy-Update Helpers -/

section FUpdHelpers

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {M : CoPset}

theorem fupd_idem_eq {P : IProp GF} :
    iprop(|={M}=> |={M}=> P) = iprop(|={M}=> P) :=
  BIBase.BiEntails.to_eq fupd_idem

theorem fupd_intro_wand {P : IProp GF} :
    ⊢@{IProp GF} P ={M}=∗ P :=
  entails_wand fupd_intro

theorem fupd_wand_wand {P Q : IProp GF} :
    ⊢@{IProp GF} (P -∗ Q) -∗ (|={M}=> P) ={M}=∗ Q :=
  entails_wand (wand_intro fupd_wand_left)

theorem fupd_wand_fupd_wand {P Q : IProp GF} :
    ⊢@{IProp GF} (P ={M}=∗ Q) -∗ (|={M}=> P) ={M}=∗ Q :=
  entails_wand (wand_intro (fupd_wand_left.trans fupd_trans))

theorem fupd_wand_left' {E1 E2 : CoPset} {P Q : IProp GF} :
    ⊢@{IProp GF} (|={E1, E2}=> P) -∗ (P -∗ Q) -∗ |={E1, E2}=> Q :=
  wand_intro (wand_intro ((sep_mono_left sep_elim_right).trans fupd_wand_right))

theorem fupd_false_wand {P : IProp GF} :
    P ⊢@{IProp GF} (|={M}=> False) ={M}=∗ False :=
  wand_intro sep_elim_right

end FUpdHelpers

/-! ## 2. Effect-Indexed Magic Specifications (`MagicSpecs`, `HoareMagicSpec`, `HasMagicSpecs`) -/

section MagicSpecsDef

/-- Predicate-transformer specifications for external effects `Eff : _root_.ITree.Effect.{0}`
    in `IProp GF`. Each effect query `q : Eff.I` at mask `M : CoPset` transforms a
    continuation postcondition `Ψ : Eff.O q → IProp GF` into `IProp GF`, satisfying
    non-expansiveness, fancy-update wand monotonicity, fancy-update absorption, and
    mask monotonicity. -/
structure MagicSpecs (GF : BundledGFunctors) {hlc : HasLC} [InvGS_gen hlc GF]
    (Eff : Effect.{0}) where
  run : (q : Eff.I) → (M : CoPset) → (Eff.O q → IProp GF) → IProp GF
  ne : ∀ (q : Eff.I) (M : CoPset) (n : Nat) {Ψ₁ Ψ₂ : Eff.O q → IProp GF},
    (∀ o, Ψ₁ o ≡{n}≡ Ψ₂ o) → run q M Ψ₁ ≡{n}≡ run q M Ψ₂
  wand_fupd : ∀ (q : Eff.I) (M : CoPset) (Ψ₁ Ψ₂ : Eff.O q → IProp GF),
    ⊢@{IProp GF} (∀ o, Ψ₁ o ={M}=∗ Ψ₂ o) -∗ run q M Ψ₁ ={M}=∗ run q M Ψ₂
  fupd_absorb : ∀ (q : Eff.I) (M : CoPset) (Ψ : Eff.O q → IProp GF),
    iprop(|={M}=> run q M Ψ) ⊢@{IProp GF} run q M Ψ
  mask_mono : ∀ (q : Eff.I) {M₁ M₂ : CoPset}, M₁ ⊆ M₂ → ∀ (Ψ : Eff.O q → IProp GF),
    run q M₁ Ψ ⊢@{IProp GF} run q M₂ Ψ

namespace MagicSpecs

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {Eff : Effect.{0}}

/-- Linear wand monotonicity for `MagicSpecs.run`. -/
theorem wand (MSpecs : MagicSpecs GF Eff) (q : Eff.I) (M : CoPset)
    (Ψ₁ Ψ₂ : Eff.O q → IProp GF) :
    ⊢@{IProp GF} (∀ o, Ψ₁ o -∗ Ψ₂ o) -∗ MSpecs.run q M Ψ₁ -∗ MSpecs.run q M Ψ₂ := by
  iintro Hw H
  ihave H' : (|={M}=> MSpecs.run q M Ψ₂) $$ [Hw H]
  · iapply (MSpecs.wand_fupd q M Ψ₁ Ψ₂) $$ [Hw] H
    iintro %o Ho
    iapply fupd_intro_wand
    iapply Hw $$ Ho
  exact MSpecs.fupd_absorb q M Ψ₂

/-- Entailment monotonicity for `MagicSpecs.run`. -/
theorem run_mono (MSpecs : MagicSpecs GF Eff) (q : Eff.I) (M : CoPset)
    {Ψ₁ Ψ₂ : Eff.O q → IProp GF} (h : ∀ o, Ψ₁ o ⊢ Ψ₂ o) :
    MSpecs.run q M Ψ₁ ⊢@{IProp GF} MSpecs.run q M Ψ₂ := by
  iintro H
  iapply (MSpecs.wand q M Ψ₁ Ψ₂) $$ [] H
  iintro %o Ho
  exact h o

/-- Exact equality for fancy-update absorption around `MagicSpecs.run`. -/
theorem fupd_absorb_eq (MSpecs : MagicSpecs GF Eff) (q : Eff.I) (M : CoPset)
    (Ψ : Eff.O q → IProp GF) :
    iprop(|={M}=> MSpecs.run q M Ψ) = MSpecs.run q M Ψ :=
  BIBase.BiEntails.to_eq ⟨MSpecs.fupd_absorb q M Ψ, fupd_intro⟩

/-- Fancy-update absorption inside the continuation postcondition of `MagicSpecs.run`. -/
theorem run_fupd (MSpecs : MagicSpecs GF Eff) (q : Eff.I) (M : CoPset)
    (Ψ : Eff.O q → IProp GF) :
    MSpecs.run q M (fun o => iprop(|={M}=> Ψ o)) = MSpecs.run q M Ψ := by
  apply BIBase.BiEntails.to_eq
  constructor
  · refine .trans ?_ (MSpecs.fupd_absorb q M Ψ)
    iintro H
    iapply (MSpecs.wand_fupd q M (fun o => iprop(|={M}=> Ψ o)) Ψ) $$ [] H
    iintro %o Ho
    iexact Ho
  · iintro H
    iapply (MSpecs.wand q M Ψ (fun o => iprop(|={M}=> Ψ o))) $$ [] H
    iintro %o Ho
    imodintro
    iexact Ho

/-- Empty effect specification table: every external query yields `|={M}=> False`
    (vacuously satisfied for `EmptyE`, where `EmptyE.I = PEmpty`). -/
def empty {Eff : Effect.{0}} : MagicSpecs GF Eff where
  run _ M _ := iprop(|={M}=> False)
  ne _ _ _ _ _ _ := .rfl
  wand_fupd _ _ _ _ :=
    wand_intro (sep_elim_right.trans (wand_intro (sep_elim_right.trans fupd_intro)))
  fupd_absorb _ _ _ := by rw [fupd_idem_eq]
  mask_mono _ _ _ hsub _ := fupd_mask_mono hsub

@[simp]
theorem empty_run {Eff : Effect.{0}} (q : Eff.I) (M : CoPset) (Ψ : Eff.O q → IProp GF) :
    (MagicSpecs.empty (GF := GF) (Eff := Eff)).run q M Ψ = iprop(|={M}=> False) := rfl

instance : Inhabited (MagicSpecs GF Eff) := ⟨MagicSpecs.empty⟩

/-- Combine two `MagicSpecs` tables over a sum effect `E₁ ⊕ₑ E₂`. -/
def sum {E₁ E₂ : Effect.{0}} (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂) :
    MagicSpecs GF (E₁ ⊕ₑ E₂) where
  run
    | .inl q, M, Ψ => ms₁.run q M Ψ
    | .inr q, M, Ψ => ms₂.run q M Ψ
  ne q M n {Ψ₁ Ψ₂} hΨ := by
    cases q with
    | inl q => exact ms₁.ne q M n hΨ
    | inr q => exact ms₂.ne q M n hΨ
  wand_fupd q M Ψ₁ Ψ₂ := by
    cases q with
    | inl q => exact ms₁.wand_fupd q M Ψ₁ Ψ₂
    | inr q => exact ms₂.wand_fupd q M Ψ₁ Ψ₂
  fupd_absorb q M Ψ := by
    cases q with
    | inl q => exact ms₁.fupd_absorb q M Ψ
    | inr q => exact ms₂.fupd_absorb q M Ψ
  mask_mono q {M₁ M₂} hsub Ψ := by
    cases q with
    | inl q => exact ms₁.mask_mono q hsub Ψ
    | inr q => exact ms₂.mask_mono q hsub Ψ

@[simp]
theorem sum_run_inl {E₁ E₂ : Effect.{0}} (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (q : E₁.I) (M : CoPset) (Ψ : E₁.O q → IProp GF) :
    (ms₁.sum ms₂).run (.inl q) M Ψ = ms₁.run q M Ψ := rfl

@[simp]
theorem sum_run_inr {E₁ E₂ : Effect.{0}} (ms₁ : MagicSpecs GF E₁) (ms₂ : MagicSpecs GF E₂)
    (q : E₂.I) (M : CoPset) (Ψ : E₂.O q → IProp GF) :
    (ms₁.sum ms₂).run (.inr q) M Ψ = ms₂.run q M Ψ := rfl

end MagicSpecs

/-- Hoare-pair specification of an effect operation `q : Eff.I`, quantified over `Idx : Type`,
    requiring invariant mask `mask ⊆ M` at invocation. -/
structure HoareMagicSpec (GF : BundledGFunctors) (Eff : Effect.{0}) (q : Eff.I) where
  Idx : Type := Unit
  Pre : Idx → IProp GF
  Post : Idx → Eff.O q → IProp GF
  mask : CoPset := ∅

namespace HoareMagicSpec

/-- Non-indexed Hoare-pair specification for an effect operation `q : Eff.I` (default `mask := ∅`). -/
def mkSimple {GF : BundledGFunctors} {Eff : Effect.{0}} {q : Eff.I}
    (Pre : IProp GF) (Post : Eff.O q → IProp GF) (mask : CoPset := ∅) :
    HoareMagicSpec GF Eff q where
  Idx := Unit
  Pre _ := Pre
  Post _ := Post
  mask := mask

/-- Pure non-indexed Hoare-pair specification for an effect operation `q : Eff.I`. -/
def mkPure {GF : BundledGFunctors} {Eff : Effect.{0}} {q : Eff.I}
    (pre : Prop) (post : Eff.O q → Prop) (mask : CoPset := ∅) :
    HoareMagicSpec GF Eff q :=
  mkSimple iprop(⌜pre⌝) (fun o => iprop(⌜post o⌝)) mask

end HoareMagicSpec

namespace MagicSpecs

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {Eff : Effect.{0}}

/-- Build a `MagicSpecs` table from a partial map of `HoareMagicSpec`s
    (unmapped operations yield `|={M}=> False`; mapped operations enforce `s.mask ⊆ M`). -/
def ofHoare (tbl : ∀ q : Eff.I, Option (HoareMagicSpec GF Eff q)) : MagicSpecs GF Eff where
  run q M Ψ :=
    match tbl q with
    | some s =>
      iprop(|={M}=> ⌜s.mask ⊆ M⌝ ∗ ∃ idx : s.Idx, s.Pre idx ∗ (∀ o, s.Post idx o ={M}=∗ Ψ o))
    | none => iprop(|={M}=> False)
  ne q M n Ψ₁ Ψ₂ hΨ := by
    cases tbl q with
    | none => exact .rfl
    | some s =>
      refine BIFUpdate.ne.ne (sep_ne.ne .rfl (exists_ne fun idx => sep_ne.ne .rfl ?_))
      exact forall_ne fun o => wand_ne.ne .rfl (BIFUpdate.ne.ne (hΨ o))
  wand_fupd q M Ψ₁ Ψ₂ := by
    cases tbl q with
    | none =>
      exact wand_intro (sep_elim_right.trans (wand_intro (sep_elim_right.trans fupd_intro)))
    | some s =>
      iintro Hw H
      imod H
      icases H with ⟨%hmask, %idx, HPre, HPost⟩
      imodintro
      imodintro
      isplitr
      · ipureintro; exact hmask
      · iexists idx
        isplitl [HPre]
        · iexact HPre
        · iintro %o HPo
          ihave Ho := HPost $$ %o HPo
          imod Ho
          iapply Hw $$ Ho
  fupd_absorb q M Ψ := by
    cases tbl q <;> simp only [fupd_idem_eq] <;> exact .rfl
  mask_mono q {M₁ M₂} hsub Ψ := by
    cases tbl q with
    | none => exact fupd_mask_mono hsub
    | some s =>
      refine (fupd_mask_mono hsub).trans (fupd_mono (sep_mono ?_ (exists_mono fun idx => sep_mono_right ?_)))
      · exact pure_mono fun h x hx => hsub x (h x hx)
      · exact forall_mono fun o => wand_mono_right (fupd_mask_mono hsub)

/-- Build a `MagicSpecs` table from a total family of `HoareMagicSpec`s. -/
def ofHoareAll (tbl : ∀ q : Eff.I, HoareMagicSpec GF Eff q) : MagicSpecs GF Eff :=
  ofHoare (fun q => some (tbl q))

end MagicSpecs

/-- Logically-atomic Hoare specification of an effect operation `q : Eff.I`, quantified over `Idx : Type`. -/
structure AtomicMagicSpec (GF : BundledGFunctors) (Eff : Effect.{0}) (q : Eff.I) where
  Idx : Type := Unit
  Pre : Idx → IProp GF
  Post : Idx → Eff.O q → IProp GF

namespace AtomicMagicSpec

/-- Non-indexed logically-atomic specification for an effect operation `q : Eff.I`. -/
def mkSimple {GF : BundledGFunctors} {Eff : Effect.{0}} {q : Eff.I}
    (Pre : IProp GF) (Post : Eff.O q → IProp GF) : AtomicMagicSpec GF Eff q where
  Idx := Unit
  Pre _ := Pre
  Post _ := Post

end AtomicMagicSpec

namespace MagicSpecs

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {Eff : Effect.{0}}

/-- Build a logically-atomic `MagicSpecs` table from namespace family `N` and `AtomicMagicSpec`s.
    Opens an atomic update around `(M \ ↑(N q), ∅)` so client invariants outside `N q` can be
    accessed inside the atomic step. -/
def ofAtomic (N : Eff.I → Namespace) (s : ∀ q : Eff.I, AtomicMagicSpec GF Eff q) :
    MagicSpecs GF Eff where
  run q M Ψ :=
    iprop(|={M}=> |={M \ ↑(N q), ∅}=> ∃ idx : (s q).Idx,
      (s q).Pre idx ∗ (∀ o, (s q).Post idx o ={∅, M \ ↑(N q)}=∗ |={M}=> Ψ o))
  ne q M n Ψ₁ Ψ₂ hΨ := by
    refine BIFUpdate.ne.ne (BIFUpdate.ne.ne (exists_ne fun idx => sep_ne.ne .rfl ?_))
    exact forall_ne fun o => wand_ne.ne .rfl (BIFUpdate.ne.ne (BIFUpdate.ne.ne (hΨ o)))
  wand_fupd q M Ψ₁ Ψ₂ := by
    iintro Hw H
    imod H
    imodintro
    imodintro
    iapply fupd_wand_left' $$ H
    iintro ⟨%idx, HPre, HPost⟩
    iexists idx
    isplitl [HPre]
    · iexact HPre
    · iintro %o HPo
      ihave H1 := HPost $$ %o HPo
      iapply fupd_wand_left' $$ H1
      iintro HΨ₁
      imod HΨ₁
      iapply Hw $$ HΨ₁
  fupd_absorb q M Ψ := by
    rw [fupd_idem_eq]
  mask_mono q {M₁ M₂} hsub Ψ := by
    have hsub' : M₁ \ ↑(N q) ⊆ M₂ \ ↑(N q) := fun x hx =>
      LawfulSet.mem_diff.mpr ⟨hsub x (LawfulSet.mem_diff.mp hx).1, (LawfulSet.mem_diff.mp hx).2⟩
    refine (fupd_mask_mono hsub).trans (fupd_mono ?_)
    iintro H
    iapply (fupd_mask_weaken (M₁ \ ↑(N q)) hsub')
    iintro Hback
    iapply fupd_wand_left' $$ H
    iintro ⟨%idx, HPre, HPost⟩
    iexists idx
    isplitl [HPre]
    · iexact HPre
    · iintro %o HPo
      ihave H1 := HPost $$ %o HPo
      iapply (BIFUpdate.trans (E1 := ∅) (E2 := M₁ \ ↑(N q)) (E3 := M₂ \ ↑(N q)))
      iapply fupd_wand_left' $$ H1
      iintro HΨ₁
      iapply fupd_wand_left' $$ Hback
      iintro _
      iapply (fupd_mask_mono hsub) $$ HΨ₁

end MagicSpecs

/-- Carrier typeclass for ambient `MagicSpecs` over `Eff : Effect.{0}` (intentionally has NO global
    instance). -/
class HasMagicSpecs (GF : BundledGFunctors) {hlc : HasLC} [InvGS_gen hlc GF]
    (Eff : Effect.{0}) where
  mspecs : MagicSpecs GF Eff

end MagicSpecsDef

/-! ## 3. `OFE` and `COFE` Instances for `MagicSpecs` -/

section MagicSpecsCOFE

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF] {Eff : Effect.{0}}

private def MagicSpecs.dist {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : Effect.{0}} (n : Nat) (ms₁ ms₂ : MagicSpecs GF Eff) : Prop :=
  ∀ q M Ψ, ms₁.run q M Ψ ≡{n}≡ ms₂.run q M Ψ

instance instOFEMagicSpecs : OFE (MagicSpecs GF Eff) where
  dist := MagicSpecs.dist
  dist_eqv := {
    refl _ _ _ _ := .rfl
    symm h q M Ψ := (h q M Ψ).symm
    trans h₁ h₂ q M Ψ := (h₁ q M Ψ).trans (h₂ q M Ψ)
  }
  eq_dist' {ms₁ ms₂} := by
    constructor
    · rintro rfl _ _ _ _; exact Dist.rfl
    · intro h
      have hrun : ms₁.run = ms₂.run := by
        funext q M Ψ
        exact OFE.eq_dist.mpr fun n => h n q M Ψ
      rcases ms₁ with ⟨r₁, _, _, _, _⟩
      rcases ms₂ with ⟨r₂, _, _, _, _⟩
      cases hrun
      rfl
  dist_lt h hlt q M Ψ := (h q M Ψ).lt hlt

theorem MagicSpecs.dist_run {ms₁ ms₂ : MagicSpecs GF Eff} {n : Nat}
    (h : ms₁ ≡{n}≡ ms₂) (q : Eff.I) (M : CoPset) (Ψ : Eff.O q → IProp GF) :
    ms₁.run q M Ψ ≡{n}≡ ms₂.run q M Ψ :=
  h q M Ψ

instance instNonExpansiveMagicSpecsRun (q : Eff.I) (M : CoPset) (Ψ : Eff.O q → IProp GF) :
    OFE.NonExpansive (fun ms : MagicSpecs GF Eff => ms.run q M Ψ) where
  ne _ _ _ h := MagicSpecs.dist_run h q M Ψ

private abbrev MagicSpecsRunFun (GF : BundledGFunctors) (Eff : Effect.{0}) :=
  (q : Eff.I) → CoPset → (Eff.O q → IProp GF) → IProp GF

private def MagicSpecs.complRun (c : Chain (MagicSpecs GF Eff)) : MagicSpecs GF Eff :=
  let cRun : Chain (MagicSpecsRunFun GF Eff) := {
    chain := fun n => (c n).run
    cauchy := fun h q M Ψ => MagicSpecs.dist_run (c.cauchy h) q M Ψ
  }
  let runCompl : MagicSpecsRunFun GF Eff := COFE.compl cRun
  {
    run := runCompl
    ne := fun q M n {Ψ₁ Ψ₂} hΨ => by
      refine (COFE.conv_compl (c := cRun) q M Ψ₁).trans ?_
      refine ((c n).ne q M n hΨ).trans ?_
      exact (COFE.conv_compl (c := cRun) q M Ψ₂).symm
    wand_fupd := fun q M Ψ₁ Ψ₂ => by
      let Φ : MagicSpecsRunFun GF Eff → IProp GF := fun _ => iprop(emp)
      let Ψ : MagicSpecsRunFun GF Eff → IProp GF := fun x =>
        iprop((∀ o, Ψ₁ o ={M}=∗ Ψ₂ o) -∗ x q M Ψ₁ ={M}=∗ x q M Ψ₂)
      letI : OFE.NonExpansive Ψ :=
        ⟨fun _ _ _ h => wand_ne.ne .rfl (wand_ne.ne (h q M Ψ₁) (BIFUpdate.ne.ne (h q M Ψ₂)))⟩
      exact (LimitPreserving.entails Φ Ψ).compl cRun
        (fun n => (c n).wand_fupd q M Ψ₁ Ψ₂)
    fupd_absorb := fun q M Ψ => by
      let Φ : MagicSpecsRunFun GF Eff → IProp GF := fun x => iprop(|={M}=> x q M Ψ)
      let Ψ' : MagicSpecsRunFun GF Eff → IProp GF := fun x => x q M Ψ
      letI : OFE.NonExpansive Φ := ⟨fun _ _ _ h => BIFUpdate.ne.ne (h q M Ψ)⟩
      letI : OFE.NonExpansive Ψ' := ⟨fun _ _ _ h => h q M Ψ⟩
      exact (LimitPreserving.entails Φ Ψ').compl cRun (fun n => (c n).fupd_absorb q M Ψ)
    mask_mono := fun q {M₁ M₂} hsub Ψ => by
      let Φ : MagicSpecsRunFun GF Eff → IProp GF := fun x => x q M₁ Ψ
      let Ψ' : MagicSpecsRunFun GF Eff → IProp GF := fun x => x q M₂ Ψ
      letI : OFE.NonExpansive Φ := ⟨fun _ _ _ h => h q M₁ Ψ⟩
      letI : OFE.NonExpansive Ψ' := ⟨fun _ _ _ h => h q M₂ Ψ⟩
      exact (LimitPreserving.entails Φ Ψ').compl cRun (fun n => (c n).mask_mono q hsub Ψ)
  }

instance instIsCOFEMagicSpecs : IsCOFE (MagicSpecs GF Eff) where
  compl := MagicSpecs.complRun
  conv_compl {n c} := by
    intro q M Ψ
    let cRun : Chain (MagicSpecsRunFun GF Eff) := {
      chain := fun k => (c k).run
      cauchy := fun h q' M' Ψ' => MagicSpecs.dist_run (c.cauchy h) q' M' Ψ'
    }
    exact COFE.conv_compl (c := cRun) q M Ψ
  lbcompl hn _ := absurd hn (SIdx.limit_finite _)
  conv_lbcompl hn := absurd hn (SIdx.limit_finite _)
  lbcompl_ne hn := absurd hn (SIdx.limit_finite _)

end MagicSpecsCOFE

/-! ## 4. Greatest-Fixpoint Weakest Precondition (`wpWithPre`, `wpWith`, `NoErrPost`, `wp`) -/

section FixpointDef

instance instOFEITree {E : Effect.{0}} {R : Type} : OFE (ITree E R) := OFE.ofDiscrete _

/-- One-step pre-fixpoint functional for `ITree (termE ⊕ₑ Eff) R` weakest precondition in `IProp GF`.
    Mask `M`, termination postcondition `TermPost : TerminationInfo → IProp GF`, and
    return postcondition `Φ : R → IProp GF` stay fixed across recursive steps. -/
def wpWithPre {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF Eff) (M : CoPset)
    (TermPost : TerminationInfo → IProp GF) (Φ : R → IProp GF)
    (X : ITree (termE ⊕ₑ Eff) R → IProp GF) (t : ITree (termE ⊕ₑ Eff) R) : IProp GF :=
  match t.unfold with
  | .ret r => iprop(|={M}=> Φ r)
  | .tau t' => iprop(|={M}=> ▷ X t')
  | .vis (.inl info) _ => iprop(|={M}=> TermPost info)
  | .vis (.inr q) k => MSpecs.run q M (fun o => X (k o))

instance instNonExpansiveWpWithPre {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF Eff) (M : CoPset)
    (TermPost : TerminationInfo → IProp GF) (Φ : R → IProp GF) :
    OFE.NonExpansive (wpWithPre (GF := GF) MSpecs M TermPost Φ) where
  ne {_ _ _} hX t := by
    dsimp only [wpWithPre]
    cases t.unfold with
    | ret r => exact .rfl
    | tau t' => exact BIFUpdate.ne.ne (later_ne.ne (hX t'))
    | vis i k =>
      cases i with
      | inl info => exact .rfl
      | inr q => exact MSpecs.ne q M _ (fun o => hX (k o))

instance instBIMonoPredWpWithPre {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF Eff) (M : CoPset)
    (TermPost : TerminationInfo → IProp GF) (Φ : R → IProp GF) :
    BIMonoPred (wpWithPre (GF := GF) MSpecs M TermPost Φ) where
  mono_pred {X Y _ _} := by
    iintro #HXY %t Ht
    dsimp only [wpWithPre]
    cases t.unfold with
    | ret r => iexact Ht
    | tau t' =>
      imod Ht
      imodintro
      inext
      iapply HXY $$ Ht
    | vis i k =>
      cases i with
      | inl info => iexact Ht
      | inr q =>
        iapply (MSpecs.wand q M) $$ [] Ht
        iintro %o Ho
        iapply HXY $$ Ho
  mono_pred_ne {X _} :=
    { ne := fun {_} t₁ t₂ ht => by
        obtain rfl : t₁ = t₂ := ht
        exact .rfl }

/-- Parameterized greatest-fixpoint partial-correctness weakest precondition for
    `ITree (termE ⊕ₑ Eff) R` in `IProp GF`. -/
def wpWith {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF Eff) (M : CoPset)
    (TermPost : TerminationInfo → IProp GF)
    (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) : IProp GF :=
  bi_greatest_fixpoint (wpWithPre MSpecs M TermPost Φ) t

instance instNonExpansiveWpWith {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF Eff) (M : CoPset)
    (TermPost : TerminationInfo → IProp GF) (t : ITree (termE ⊕ₑ Eff) R) :
    OFE.NonExpansive (wpWith (GF := GF) MSpecs M TermPost t) where
  ne {_ Φ₁ Φ₂} hΦ := by
    refine exists_ne fun _ => sep_ne.ne (intuitionistically_ne.ne (forall_ne fun t' => ?_)) .rfl
    refine wand_ne.ne .rfl ?_
    dsimp only [wpWithPre]
    cases t'.unfold with
    | ret r => exact BIFUpdate.ne.ne (hΦ r)
    | tau _ => exact .rfl
    | vis i _ => cases i with | inl _ => exact .rfl | inr _ => exact .rfl

instance instNonExpansiveWpWithTermPost {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF Eff) (M : CoPset)
    (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    OFE.NonExpansive (fun TermPost : TerminationInfo → IProp GF =>
      wpWith (GF := GF) MSpecs M TermPost t Φ) where
  ne {_ T₁ T₂} hT := by
    refine exists_ne fun _ => sep_ne.ne (intuitionistically_ne.ne (forall_ne fun t' => ?_)) .rfl
    refine wand_ne.ne .rfl ?_
    dsimp only [wpWithPre]
    cases t'.unfold with
    | ret _ => exact .rfl
    | tau _ => exact .rfl
    | vis i _ => cases i with | inl info => exact BIFUpdate.ne.ne (hT info) | inr _ => exact .rfl

instance instNonExpansiveWpWithMagicSpecs {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : Effect.{0}} {R : Type}
    (M : CoPset) (TermPost : TerminationInfo → IProp GF)
    (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    OFE.NonExpansive (fun MSpecs : MagicSpecs GF Eff =>
      wpWith (GF := GF) MSpecs M TermPost t Φ) where
  ne {_ MSpecs₁ MSpecs₂} hMS := by
    refine exists_ne fun X => sep_ne.ne (intuitionistically_ne.ne (forall_ne fun t' => ?_)) .rfl
    refine wand_ne.ne .rfl ?_
    dsimp only [wpWithPre]
    cases t'.unfold with
    | ret _ => exact .rfl
    | tau _ => exact .rfl
    | vis i k =>
      cases i with
      | inl _ => exact .rfl
      | inr q => exact MagicSpecs.dist_run hMS q M (fun o => X (k o))

/-- Strict error-forbidding termination postcondition (`fun _ => False`). -/
def NoErrPost {GF : BundledGFunctors} : TerminationInfo → IProp GF :=
  fun _ => iprop(False)

/-- Greatest-fixpoint weakest precondition disallowing any abnormal termination (`TermPost := NoErrPost`). -/
abbrev wp {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : Effect.{0}} {R : Type}
    (MSpecs : MagicSpecs GF Eff) (M : CoPset)
    (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) : IProp GF :=
  wpWith MSpecs M NoErrPost t Φ

/-- Ambient `[HasMagicSpecs GF Eff]` weakest precondition with explicit `TermPost`. -/
abbrev wpMWith {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : Effect.{0}} [HasMagicSpecs GF Eff] {R : Type}
    (M : CoPset) (TermPost : TerminationInfo → IProp GF)
    (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) : IProp GF :=
  wpWith HasMagicSpecs.mspecs M TermPost t Φ

/-- Ambient `[HasMagicSpecs GF Eff]` weakest precondition disallowing abnormal termination. -/
abbrev wpM {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {Eff : Effect.{0}} [HasMagicSpecs GF Eff] {R : Type}
    (M : CoPset) (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) : IProp GF :=
  wp HasMagicSpecs.mspecs M t Φ

/-- Pure (`EmptyE`) weakest precondition with explicit `TermPost`. -/
abbrev wpPureWith {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {R : Type} (M : CoPset) (TermPost : TerminationInfo → IProp GF)
    (t : ITree (termE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) : IProp GF :=
  wpWith MagicSpecs.empty M TermPost t Φ

/-- Pure (`EmptyE`) weakest precondition disallowing abnormal termination. -/
abbrev wpPure {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
    {R : Type} (M : CoPset)
    (t : ITree (termE ⊕ₑ EmptyE) R) (Φ : R → IProp GF) : IProp GF :=
  wp MagicSpecs.empty M t Φ

end FixpointDef

/-! ## 5. Unfolding Equations and Fancy-Update Absorption -/

section Unfolding

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset}
  {TermPost : TerminationInfo → IProp GF} {R : Type}

/-- Exact greatest-fixpoint unfolding of `wpWith`. -/
theorem wpWith_unfold (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost t Φ =
      wpWithPre MSpecs M TermPost Φ (fun t' => wpWith MSpecs M TermPost t' Φ) t :=
  greatest_fixpoint_unfold (F := wpWithPre MSpecs M TermPost Φ) (x := t)

@[simp] theorem wpWith_ret (r : R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (.ret r) Φ = iprop(|={M}=> Φ r) := by
  rw [wpWith_unfold]
  dsimp only [wpWithPre]
  rw [_root_.ITree.unfold_ret]

@[simp] theorem wp_ret (r : R) (Φ : R → IProp GF) :
    wp MSpecs M (.ret r) Φ = iprop(|={M}=> Φ r) :=
  wpWith_ret r Φ

@[simp] theorem wpWith_pure (r : R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (pure r) Φ = iprop(|={M}=> Φ r) :=
  wpWith_ret r Φ

@[simp] theorem wp_pure (r : R) (Φ : R → IProp GF) :
    wp MSpecs M (pure r) Φ = iprop(|={M}=> Φ r) :=
  wpWith_pure r Φ

@[simp] theorem wpWith_tau (t' : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (.tau t') Φ =
      iprop(|={M}=> ▷ wpWith MSpecs M TermPost t' Φ) := by
  rw [wpWith_unfold]
  dsimp only [wpWithPre]
  rw [_root_.ITree.unfold_tau]

@[simp] theorem wp_tau (t' : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wp MSpecs M (.tau t') Φ = iprop(|={M}=> ▷ wp MSpecs M t' Φ) :=
  wpWith_tau t' Φ

@[simp] theorem wpWith_vis_term (info : TerminationInfo)
    (k : (termE ⊕ₑ Eff).O (.inl info) → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (.vis (.inl info) k) Φ = iprop(|={M}=> TermPost info) := by
  rw [wpWith_unfold]
  dsimp only [wpWithPre]
  erw [_root_.ITree.unfold_vis]

@[simp] theorem wp_vis_term (info : TerminationInfo)
    (k : (termE ⊕ₑ Eff).O (.inl info) → ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wp MSpecs M (.vis (.inl info) k) Φ = iprop(|={M}=> False) :=
  wpWith_vis_term info k Φ

@[simp] theorem wpWith_term_eq (info : TerminationInfo) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (_root_.MiniRust.Iris.TermE.term info) Φ =
      iprop(|={M}=> TermPost info) := by
  rw [term_sumE_inl]
  exact wpWith_vis_term info PEmpty.elim Φ

theorem wpWith_term (info : TerminationInfo) (Φ : R → IProp GF) :
    iprop(|={M}=> TermPost info) ⊢
      wpWith MSpecs M TermPost (_root_.MiniRust.Iris.TermE.term info) Φ := by
  rw [wpWith_term_eq]

@[simp] theorem wp_term_eq (info : TerminationInfo) (Φ : R → IProp GF) :
    wp MSpecs M (_root_.MiniRust.Iris.TermE.term info) Φ = iprop(|={M}=> False) :=
  wpWith_term_eq info Φ

@[simp] theorem wpWith_panic (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (panic : ITree (termE ⊕ₑ Eff) R) Φ =
      iprop(|={M}=> TermPost .Abort) := by
  rw [panic_sumE_inl]
  exact wpWith_vis_term .Abort PEmpty.elim Φ

@[simp] theorem wp_panic (Φ : R → IProp GF) :
    wp MSpecs M (panic : ITree (termE ⊕ₑ Eff) R) Φ = iprop(|={M}=> False) :=
  wpWith_panic Φ

theorem wpWith_panic_intro (Φ : R → IProp GF) :
    iprop(|={M}=> TermPost .Abort) ⊢ wpWith MSpecs M TermPost (panic : ITree (termE ⊕ₑ Eff) R) Φ := by
  rw [wpWith_panic]

@[simp] theorem wpWith_ub (msg : String) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (ub msg : ITree (termE ⊕ₑ Eff) R) Φ =
      iprop(|={M}=> TermPost (.Ub msg)) := by
  rw [ub_sumE_inl]
  exact wpWith_vis_term (.Ub msg) PEmpty.elim Φ

@[simp] theorem wp_ub (msg : String) (Φ : R → IProp GF) :
    wp MSpecs M (ub msg : ITree (termE ⊕ₑ Eff) R) Φ = iprop(|={M}=> False) :=
  wpWith_ub msg Φ

theorem wpWith_ub_intro (msg : String) (Φ : R → IProp GF) :
    iprop(|={M}=> TermPost (.Ub msg)) ⊢
      wpWith MSpecs M TermPost (ub msg : ITree (termE ⊕ₑ Eff) R) Φ := by
  rw [wpWith_ub]

@[simp] theorem wpWith_exitStop (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (exitStop : ITree (termE ⊕ₑ Eff) R) Φ =
      iprop(|={M}=> TermPost .MachineStop) := by
  rw [exitStop_sumE_inl]
  exact wpWith_vis_term .MachineStop PEmpty.elim Φ

@[simp] theorem wp_exitStop (Φ : R → IProp GF) :
    wp MSpecs M (exitStop : ITree (termE ⊕ₑ Eff) R) Φ = iprop(|={M}=> False) :=
  wpWith_exitStop Φ

theorem wpWith_exitStop_intro (Φ : R → IProp GF) :
    iprop(|={M}=> TermPost .MachineStop) ⊢
      wpWith MSpecs M TermPost (exitStop : ITree (termE ⊕ₑ Eff) R) Φ := by
  rw [wpWith_exitStop]

@[simp] theorem wpWith_vis_eff (q : Eff.I) (k : Eff.O q → ITree (termE ⊕ₑ Eff) R)
    (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost (.vis (.inr q) k) Φ =
      MSpecs.run q M (fun o => wpWith MSpecs M TermPost (k o) Φ) := by
  rw [wpWith_unfold]
  dsimp only [wpWithPre]
  erw [_root_.ITree.unfold_vis]

@[simp] theorem wp_vis_eff (q : Eff.I) (k : Eff.O q → ITree (termE ⊕ₑ Eff) R)
    (Φ : R → IProp GF) :
    wp MSpecs M (.vis (.inr q) k) Φ =
      MSpecs.run q M (fun o => wp MSpecs M (k o) Φ) :=
  wpWith_vis_eff q k Φ

@[simp] theorem wpWith_trigger_eff (q : Eff.I) (Φ : Eff.O q → IProp GF) :
    wpWith MSpecs M TermPost (Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q) Φ =
      MSpecs.run q M Φ := by
  have ht : (Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q :
      ITree (termE ⊕ₑ Eff) (Eff.O q)) =
      ITree.vis (Sum.inr q : (termE ⊕ₑ Eff).I) (fun o : Eff.O q => ITree.ret o) := rfl
  rw [ht, wpWith_vis_eff]
  simp only [wpWith_ret, MSpecs.run_fupd]

@[simp] theorem wp_trigger_eff (q : Eff.I) (Φ : Eff.O q → IProp GF) :
    wp MSpecs M (Effect.trigger (E₁ := Eff) (E₂ := termE ⊕ₑ Eff) q) Φ = MSpecs.run q M Φ :=
  wpWith_trigger_eff q Φ

/-- Fancy-update absorption before `wpWith`:
    `(|={M}=> wpWith MSpecs M TermPost t Φ) = wpWith MSpecs M TermPost t Φ`. -/
@[simp] theorem fupd_wpWith (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wpWith MSpecs M TermPost t Φ) = wpWith MSpecs M TermPost t Φ := by
  apply BIBase.BiEntails.to_eq
  refine ⟨?_, fupd_intro⟩
  rw [wpWith_unfold]
  dsimp only [wpWithPre]
  cases t.unfold with
  | ret r => rw [fupd_idem_eq]
  | tau t' => rw [fupd_idem_eq]
  | vis i k =>
    cases i with
    | inl info => rw [fupd_idem_eq]
    | inr q => exact MSpecs.fupd_absorb q M _

@[simp] theorem fupd_wp (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    iprop(|={M}=> wp MSpecs M t Φ) = wp MSpecs M t Φ :=
  fupd_wpWith t Φ

end Unfolding

/-! ## 6. Coinduction, Structural Rules, and `TermPost` Monotonicity -/

section StructuralRules

variable {GF : BundledGFunctors} {hlc : HasLC} [InvGS_gen hlc GF]
  {Eff : Effect.{0}} {MSpecs : MagicSpecs GF Eff} {M : CoPset} {R : Type}

/-- Coinduction principle for `wpWith` (no `NonExpansive` requirement on `Inv`). -/
theorem wpWith_coind {TermPost : TerminationInfo → IProp GF} {Φ : R → IProp GF}
    (Inv : ITree (termE ⊕ₑ Eff) R → IProp GF) :
    ⊢@{IProp GF} □ (∀ t, Inv t -∗ wpWithPre MSpecs M TermPost Φ
        (fun t' => iprop(Inv t' ∨ wpWith MSpecs M TermPost t' Φ)) t) -∗
      ∀ t, Inv t -∗ wpWith MSpecs M TermPost t Φ := by
  letI : NonExpansive Inv := ⟨fun {_ _ _} h => by cases h; exact .rfl⟩
  exact greatest_fixpoint_coind (wpWithPre MSpecs M TermPost Φ) Inv

/-- Simultaneous fancy-update weakening of `TermPost` and postcondition `Φ`. -/
theorem wpWith_wand_fupd {TermPost₁ TermPost₂ : TerminationInfo → IProp GF}
    {Φ₁ Φ₂ : R → IProp GF} {t : ITree (termE ⊕ₑ Eff) R} :
    ⊢@{IProp GF} (∀ info, TermPost₁ info ={M}=∗ TermPost₂ info) -∗
      (∀ r, Φ₁ r ={M}=∗ Φ₂ r) -∗
      wpWith MSpecs M TermPost₁ t Φ₁ -∗
      wpWith MSpecs M TermPost₂ t Φ₂ := by
  let Inv : ITree (termE ⊕ₑ Eff) R → IProp GF := fun t' =>
    iprop((∀ info, TermPost₁ info ={M}=∗ TermPost₂ info) ∗
      (∀ r, Φ₁ r ={M}=∗ Φ₂ r) ∗ wpWith MSpecs M TermPost₁ t' Φ₁)
  iintro Hterm Hpost Hwp
  iapply (wpWith_coind (MSpecs := MSpecs) (M := M) (TermPost := TermPost₂) (Φ := Φ₂) Inv)
    $$ [] %t [Hterm Hpost Hwp]
  · iintro !> %u ⟨Hterm, Hpost, Hwp⟩
    irevert Hwp
    rw [wpWith_unfold]
    dsimp only [wpWithPre]
    cases u.unfold with
    | ret r =>
      iintro Hwp
      imod Hwp
      iapply Hpost $$ Hwp
    | tau u' =>
      iintro Hwp
      imod Hwp
      imodintro
      inext
      ileft
      dsimp only [Inv]
      iframe Hterm Hpost Hwp
    | vis i k =>
      cases i with
      | inl info =>
        iintro Hwp
        imod Hwp
        iapply Hterm $$ Hwp
      | inr q =>
        iintro Hwp
        iapply (MSpecs.wand q M) $$ [Hterm Hpost] Hwp
        iintro %o Ho
        ileft
        dsimp only [Inv]
        iframe Hterm Hpost Ho
  · dsimp only [Inv]
    iframe Hterm Hpost Hwp

/-- Simultaneous linear wand weakening of `TermPost` and postcondition `Φ`. -/
theorem wpWith_wand₂ {TermPost₁ TermPost₂ : TerminationInfo → IProp GF}
    {Φ₁ Φ₂ : R → IProp GF} {t : ITree (termE ⊕ₑ Eff) R} :
    ⊢@{IProp GF} (∀ info, TermPost₁ info -∗ TermPost₂ info) -∗
      (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpWith MSpecs M TermPost₁ t Φ₁ -∗
      wpWith MSpecs M TermPost₂ t Φ₂ := by
  iintro Hterm Hpost Hwp
  iapply (wpWith_wand_fupd (MSpecs := MSpecs) (M := M)) $$ [Hterm] [Hpost] Hwp
  · iintro %info Hinfo; imodintro; iapply Hterm $$ Hinfo
  · iintro %r Hr; imodintro; iapply Hpost $$ Hr

/-- **`WP-wand`**: linear postcondition weakening for `wpWith`. -/
theorem wpWith_wand {TermPost : TerminationInfo → IProp GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} :
    ⊢@{IProp GF} (∀ r, Φ₁ r -∗ Φ₂ r) -∗
      wpWith MSpecs M TermPost t Φ₁ -∗
      wpWith MSpecs M TermPost t Φ₂ := by
  iintro Hpost Hwp
  iapply (wpWith_wand₂ (MSpecs := MSpecs) (M := M)) $$ [] Hpost Hwp
  iintro %info Hinfo; iexact Hinfo

/-- Linear `TermPost` wand weakening for `wpWith`. -/
theorem wpWith_wand_termPost {TermPost₁ TermPost₂ : TerminationInfo → IProp GF}
    {Φ : R → IProp GF} {t : ITree (termE ⊕ₑ Eff) R} :
    ⊢@{IProp GF} (∀ info, TermPost₁ info -∗ TermPost₂ info) -∗
      wpWith MSpecs M TermPost₁ t Φ -∗
      wpWith MSpecs M TermPost₂ t Φ := by
  iintro Hterm Hwp
  iapply (wpWith_wand₂ (MSpecs := MSpecs) (M := M)) $$ Hterm [] Hwp
  iintro %r Hr; iexact Hr

/-- Coinductive monotonicity of `wpWith` in `TermPost`:
    allows `wp` (which uses `NoErrPost := fun _ => False`) to lift into any `TermPost` in 1 line. -/
theorem wpWith_mono_termPost {TermPost₁ TermPost₂ : TerminationInfo → IProp GF}
    (hTerm : ∀ info, TermPost₁ info ⊢ TermPost₂ info)
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    wpWith MSpecs M TermPost₁ t Φ ⊢ wpWith MSpecs M TermPost₂ t Φ := by
  iintro Hwp
  iapply (wpWith_wand_termPost (MSpecs := MSpecs) (M := M)) $$ [] Hwp
  iintro %info Hinfo
  exact hTerm info

/-- Coinductive monotonicity of `wpWith` in `TermPost` up to a fancy update at mask `M`. -/
theorem wpWith_mono_termPost_fupd {TermPost₁ TermPost₂ : TerminationInfo → IProp GF}
    (hTerm : ∀ info, TermPost₁ info ⊢ |={M}=> TermPost₂ info)
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    wpWith MSpecs M TermPost₁ t Φ ⊢ wpWith MSpecs M TermPost₂ t Φ := by
  iintro Hwp
  iapply (wpWith_wand_fupd (MSpecs := MSpecs) (M := M)) $$ [] [] Hwp
  · iintro %info Hinfo; exact hTerm info
  · iintro %r Hr; imodintro; iexact Hr

/-- Lift `wp` (`NoErrPost`) into `wpWith` at any `TermPost`. -/
theorem wp_to_wpWith (TermPost : TerminationInfo → IProp GF)
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    wp MSpecs M t Φ ⊢ wpWith MSpecs M TermPost t Φ :=
  wpWith_mono_termPost (fun _ => false_elim)

/-- Postcondition monotonicity for `wpWith`. -/
theorem wpWith_mono {TermPost : TerminationInfo → IProp GF} {Φ₁ Φ₂ : R → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wpWith MSpecs M TermPost t Φ₁ ⊢ wpWith MSpecs M TermPost t Φ₂ := by
  iintro Hwp
  iapply wpWith_wand $$ [] Hwp
  iintro %r Hr
  exact h r

theorem wp_wand_fupd {Φ₁ Φ₂ : R → IProp GF} {t : ITree (termE ⊕ₑ Eff) R} :
    ⊢@{IProp GF} (∀ r, Φ₁ r ={M}=∗ Φ₂ r) -∗ wp MSpecs M t Φ₁ -∗ wp MSpecs M t Φ₂ := by
  iintro Hpost Hwp
  iapply (wpWith_wand_fupd (MSpecs := MSpecs) (M := M)) $$ [] Hpost Hwp
  iintro %info Hfalse
  unfold NoErrPost
  iexfalso
  iexact Hfalse

theorem wp_wand {Φ₁ Φ₂ : R → IProp GF} {t : ITree (termE ⊕ₑ Eff) R} :
    ⊢@{IProp GF} (∀ r, Φ₁ r -∗ Φ₂ r) -∗ wp MSpecs M t Φ₁ -∗ wp MSpecs M t Φ₂ :=
  wpWith_wand

theorem wp_mono {Φ₁ Φ₂ : R → IProp GF} {t : ITree (termE ⊕ₑ Eff) R}
    (h : ∀ r, Φ₁ r ⊢ Φ₂ r) :
    wp MSpecs M t Φ₁ ⊢ wp MSpecs M t Φ₂ :=
  wpWith_mono h

/-- Fancy-update absorption in the postcondition of `wpWith`. -/
@[simp] theorem wpWith_fupd {TermPost : TerminationInfo → IProp GF}
    (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wpWith MSpecs M TermPost t (fun r => iprop(|={M}=> Φ r)) =
      wpWith MSpecs M TermPost t Φ := by
  apply BIBase.BiEntails.to_eq
  constructor
  · iintro Hwp
    iapply (wpWith_wand_fupd (MSpecs := MSpecs) (M := M)) $$ [] [] Hwp
    · iintro %info Hinfo; imodintro; iexact Hinfo
    · iintro %r Hr; iexact Hr
  · exact wpWith_mono fun _ => fupd_intro

@[simp] theorem wp_fupd (t : ITree (termE ⊕ₑ Eff) R) (Φ : R → IProp GF) :
    wp MSpecs M t (fun r => iprop(|={M}=> Φ r)) = wp MSpecs M t Φ :=
  wpWith_fupd t Φ

theorem wpWith_frame_l {TermPost : TerminationInfo → IProp GF} {P : IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    P ∗ wpWith MSpecs M TermPost t Φ ⊢ wpWith MSpecs M TermPost t (fun r => iprop(P ∗ Φ r)) := by
  iintro ⟨HP, Hwp⟩
  iapply wpWith_wand $$ [HP] Hwp
  iintro %r HΦ
  iframe HP HΦ

theorem wpWith_frame_r {TermPost : TerminationInfo → IProp GF} {P : IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    wpWith MSpecs M TermPost t Φ ∗ P ⊢ wpWith MSpecs M TermPost t (fun r => iprop(Φ r ∗ P)) := by
  iintro ⟨Hwp, HP⟩
  iapply wpWith_wand $$ [HP] Hwp
  iintro %r HΦ
  iframe HΦ HP

theorem wp_frame_l {P : IProp GF} {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    P ∗ wp MSpecs M t Φ ⊢ wp MSpecs M t (fun r => iprop(P ∗ Φ r)) :=
  wpWith_frame_l

theorem wp_frame_r {P : IProp GF} {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    wp MSpecs M t Φ ∗ P ⊢ wp MSpecs M t (fun r => iprop(Φ r ∗ P)) :=
  wpWith_frame_r

/-- Mask monotonicity for `wpWith`: if `M₁ ⊆ M₂`, then `wpWith` at `M₁` entails `wpWith` at `M₂`. -/
theorem wpWith_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {TermPost : TerminationInfo → IProp GF} {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    wpWith MSpecs M₁ TermPost t Φ ⊢ wpWith MSpecs M₂ TermPost t Φ := by
  dsimp only [wpWith]
  iintro Hwp
  iapply (greatest_fixpoint_strong_mono
      (wpWithPre MSpecs M₁ TermPost Φ) (wpWithPre MSpecs M₂ TermPost Φ))
    $$ [] %t Hwp
  iintro !> %X %u Hu
  dsimp only [wpWithPre]
  cases u.unfold with
  | ret r => exact fupd_mask_mono hM
  | tau u' => exact fupd_mask_mono hM
  | vis i k =>
    cases i with
    | inl info => exact fupd_mask_mono hM
    | inr q => exact MSpecs.mask_mono q hM _

theorem wp_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    wp MSpecs M₁ t Φ ⊢ wp MSpecs M₂ t Φ :=
  wpWith_mask_mono hM

/-- Lift a magic-free specification (`wp MagicSpecs.empty`) to any `MSpecs` and `TermPost`. -/
theorem wp_empty_to_wpWith {TermPost : TerminationInfo → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    wp MagicSpecs.empty M t Φ ⊢ wpWith MSpecs M TermPost t Φ := by
  dsimp only [wp, wpWith]
  iintro Hwp
  iapply (greatest_fixpoint_strong_mono
      (wpWithPre MagicSpecs.empty M NoErrPost Φ) (wpWithPre MSpecs M TermPost Φ))
    $$ [] %t Hwp
  iintro !> %X %u Hu
  dsimp only [wpWithPre]
  cases u.unfold with
  | ret r => exact .rfl
  | tau u' => exact .rfl
  | vis i k =>
    cases i with
    | inl info => exact fupd_mono false_elim
    | inr q =>
      dsimp only [MagicSpecs.empty]
      iapply (MSpecs.fupd_absorb q M)
      imod Hu
      iexfalso
      iexact Hu

theorem wpWith_spec_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {TermPost : TerminationInfo → IProp GF} {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF}
    (h : ⊢ wpWith MSpecs M₁ TermPost t Φ) : ⊢ wpWith MSpecs M₂ TermPost t Φ :=
  h.trans (wpWith_mask_mono hM)

theorem wp_spec_mask_mono {M₁ M₂ : CoPset} (hM : M₁ ⊆ M₂)
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF}
    (h : ⊢ wp MSpecs M₁ t Φ) : ⊢ wp MSpecs M₂ t Φ :=
  wpWith_spec_mask_mono hM h

/-! ## 7. Iris ProofMode Instances for `wpWith`, `wp`, `wpMWith`, `wpM` -/

instance frameWpWith {p : Bool} {P : IProp GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ Ψ : R → IProp GF}
    [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wpWith MSpecs M TermPost t Φ) (wpWith MSpecs M TermPost t Ψ) where
  frame :=
    wpWith_frame_l.trans (wpWith_mono fun r => (H r).frame_instantiatiate_exist_disabled.frame)

instance (priority := default + 10) elimModalFupdWpWith {p : Bool} {io : InOut}
    {P : IProp GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P
      (wpWith MSpecs M TermPost t Φ) (wpWith MSpecs M TermPost t Φ) where
  elim_modal _ := by
    calc
      iprop(□?p (|={M}=> P) ∗ (P -∗ wpWith MSpecs M TermPost t Φ))
        ⊢ (|={M}=> P) ∗ (P -∗ wpWith MSpecs M TermPost t Φ) := sep_mono_left intuitionisticallyIf_elim
      _ ⊢ |={M}=> wpWith MSpecs M TermPost t Φ := fupd_wand_right
      _ ⊢ wpWith MSpecs M TermPost t Φ := by rw [fupd_wpWith]

instance (priority := default + 10) elimModalBupdWpWith {p : Bool} {io : InOut}
    {P : IProp GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P
      (wpWith MSpecs M TermPost t Φ) (wpWith MSpecs M TermPost t Φ) where
  elim_modal _ :=
    (sep_mono_left (intuitionisticallyIf_mono (BIUpdateFUpdate.fupd_of_bupd (E := M)))).trans
      ((elimModalFupdWpWith (MSpecs := MSpecs) (io := io)).elim_modal trivial)

instance addModalFupdWpWith {P : IProp GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wpWith MSpecs M TermPost t Φ) where
  add_modal := by
    refine fupd_wand_right.trans ?_
    rw [fupd_wpWith]

instance isExcept0WpWith {TermPost : TerminationInfo → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    IsExcept0 (wpWith MSpecs M TermPost t Φ) where
  is_except0 := by
    calc
      iprop(◇ wpWith MSpecs M TermPost t Φ)
        ⊢ ◇ |={M}=> wpWith MSpecs M TermPost t Φ := except0_mono fupd_intro
      _ ⊢ |={M}=> wpWith MSpecs M TermPost t Φ := BIFUpdate.except0
      _ ⊢ wpWith MSpecs M TermPost t Φ := by rw [fupd_wpWith]

instance elimAccWpWith {X : Type _} (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {TermPost : TerminationInfo → IProp GF} {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wpWith MSpecs M TermPost t Φ)
      (fun x => wpWith MSpecs M TermPost t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) where
  elim_acc := by
    dsimp only [accessor]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    rw [← wpWith_fupd (MSpecs := MSpecs) (M := M) (TermPost := TermPost) t Φ]
    iapply (wpWith_wand (Φ₁ := fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) $$ [Hclose] [Hinner Hα]
    · iintro %r >⟨Hβ, HΦ⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      imodintro
      dsimp only [BIBase.wandM, Option.getD] at *
      cases γ x with
      | none => iexact HΦ
      | some Q => iapply HΦ $$ Hclose
    · iapply Hinner $$ Hα

instance (priority := default + 20) frameWp {p : Bool} {P : IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ Ψ : R → IProp GF}
    [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wp MSpecs M t Φ) (wp MSpecs M t Ψ) :=
  frameWpWith

instance (priority := default + 20) elimModalFupdWp {p : Bool} {io : InOut}
    {P : IProp GF} {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P (wp MSpecs M t Φ) (wp MSpecs M t Φ) :=
  elimModalFupdWpWith

instance (priority := default + 20) elimModalBupdWp {p : Bool} {io : InOut}
    {P : IProp GF} {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P (wp MSpecs M t Φ) (wp MSpecs M t Φ) :=
  elimModalBupdWpWith

instance (priority := default + 20) addModalFupdWp {P : IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wp MSpecs M t Φ) :=
  addModalFupdWpWith

instance (priority := default + 20) isExcept0Wp
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    IsExcept0 (wp MSpecs M t Φ) :=
  isExcept0WpWith

instance (priority := default + 20) elimAccWp {X : Type _} (α β : X → IProp GF)
    (γ : X → Option (IProp GF)) {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wp MSpecs M t Φ)
      (fun x => wp MSpecs M t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWith α β γ

instance (priority := default + 20) frameWpMWith [HasMagicSpecs GF Eff] {p : Bool}
    {P : IProp GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ Ψ : R → IProp GF}
    [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wpMWith M TermPost t Φ) (wpMWith M TermPost t Ψ) :=
  frameWpWith

instance (priority := default + 20) elimModalFupdWpMWith [HasMagicSpecs GF Eff] {p : Bool}
    {io : InOut} {P : IProp GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P
      (wpMWith M TermPost t Φ) (wpMWith M TermPost t Φ) :=
  elimModalFupdWpWith

instance (priority := default + 20) elimModalBupdWpMWith [HasMagicSpecs GF Eff] {p : Bool}
    {io : InOut} {P : IProp GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P
      (wpMWith M TermPost t Φ) (wpMWith M TermPost t Φ) :=
  elimModalBupdWpWith

instance (priority := default + 20) addModalFupdWpMWith [HasMagicSpecs GF Eff]
    {P : IProp GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wpMWith M TermPost t Φ) :=
  addModalFupdWpWith

instance (priority := default + 20) isExcept0WpMWith [HasMagicSpecs GF Eff]
    {TermPost : TerminationInfo → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    IsExcept0 (wpMWith M TermPost t Φ) :=
  isExcept0WpWith

instance (priority := default + 20) elimAccWpMWith [HasMagicSpecs GF Eff] {X : Type _}
    (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {TermPost : TerminationInfo → IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wpMWith M TermPost t Φ)
      (fun x => wpMWith M TermPost t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWith α β γ

instance (priority := default + 30) frameWpM [HasMagicSpecs GF Eff] {p : Bool} {P : IProp GF}
    {t : ITree (termE ⊕ₑ Eff) R} {Φ Ψ : R → IProp GF}
    [H : ∀ r, FrameInstantiateExistDisabled p P (Φ r) (Ψ r)] :
    Frame p P (wpM M t Φ) (wpM M t Ψ) :=
  frameWpWith

instance (priority := default + 30) elimModalFupdWpM [HasMagicSpecs GF Eff] {p : Bool}
    {io : InOut} {P : IProp GF} {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|={M}=> P) P (wpM M t Φ) (wpM M t Φ) :=
  elimModalFupdWpWith

instance (priority := default + 30) elimModalBupdWpM [HasMagicSpecs GF Eff] {p : Bool}
    {io : InOut} {P : IProp GF} {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    ElimModal True p io false iprop(|==> P) P (wpM M t Φ) (wpM M t Φ) :=
  elimModalBupdWpWith

instance (priority := default + 30) addModalFupdWpM [HasMagicSpecs GF Eff]
    {P : IProp GF} {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    AddModal iprop(|={M}=> P) P (wpM M t Φ) :=
  addModalFupdWpWith

instance (priority := default + 30) isExcept0WpM [HasMagicSpecs GF Eff]
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    IsExcept0 (wpM M t Φ) :=
  isExcept0WpWith

instance (priority := default + 30) elimAccWpM [HasMagicSpecs GF Eff] {X : Type _}
    (α β : X → IProp GF) (γ : X → Option (IProp GF))
    {t : ITree (termE ⊕ₑ Eff) R} {Φ : R → IProp GF} :
    ElimAcc True (fupd M M) (fupd M M) α β γ (wpM M t Φ)
      (fun x => wpM M t (fun r => iprop(|={M}=> β x ∗ (γ x -∗? Φ r)))) :=
  elimAccWpWith α β γ

end StructuralRules

end Aeneas.ITree
