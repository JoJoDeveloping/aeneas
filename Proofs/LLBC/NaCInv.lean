/-
  Thread-Pinned Cancelable Non-Atomic Invariants (`LLBC/NaCInv.lean`).

  Implements `NaCInv` over `iris-lean`'s `NonAtomicInvariant` (`NaInvG`) and a single
  product functor `NaCInvF`:
  - `NaCInvF`: `ProdOF (constOF (Option (Excl Unit))) (ProdOF (constOF (Option DFrac)) (constOF (Option (Prod Qp (Agree (DiscreteO Qp))))))`
  - `NaCInvG`: extends `NaInvG GF` with `slot : ElemG GF NaCInvF`
  - `own`, `excl`, `park`, `naTok`, `openState`, `na_cinv`
  - `alloc_strong`, `alloc_cofinite`, `alloc` (valid at any mask `E`)
  - `acc` (0-step checkout & 0-step checkin on thread pool `p`)
  - `cancel` (mask-respecting cancellation at `q = 1` without `NonAtomicInvariant.own`)
-/
import Iris.ProofMode
import Iris.Instances.IProp.Instance
import Iris.Instances.Lib.FUpd
import Iris.Instances.Lib.Invariants
import Iris.Instances.Lib.NaInvariants
import Iris.BI.Lib.Fractional
import Iris.Algebra.DFrac
import Iris.Algebra.Frac
import Iris.Algebra.Excl
import Iris.Algebra.Agree
import Iris.Std.Namespaces
import Iris.Std.CoPset

local stepindex Nat

namespace LLBC.NaCInv

open _root_.Iris _root_.Iris.BI _root_.Iris.ORA _root_.Iris.Op _root_.Iris.OFE _root_.Iris.Std
open _root_.Iris.Std.LawfulSet _root_.Iris.Excl _root_.Iris.COFE _root_.Iris.ProofMode

/-- Single product OFunctor for cancelable non-atomic invariants:
    `(Option (Excl Unit)) × (Option DFrac) × (Option (Qp × Agree (DiscreteO Qp)))`. -/
abbrev NaCInvF : OFunctorPre :=
  ProdOF (constOF (Option (Excl Unit)))
    (ProdOF (constOF (Option DFrac)) (constOF (Option (Prod Qp (Agree (DiscreteO Qp))))))

/-- Ghost state bundle supporting thread-pinned cancelable non-atomic invariants. -/
class NaCInvG (GF : BundledGFunctors) extends NaInvG GF where
  slot : ElemG GF NaCInvF

attribute [reducible, instance] NaCInvG.slot

section Definitions

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [W : NaCInvG GF]

/-- Fractional cancellation token for `na_cinv`. -/
def own (γ : GName) (q : Qp) : IProp GF :=
  iOwn (E := W.slot) γ (none, some (DFrac.own q), none)

/-- Exclusive invariant state token for `na_cinv`. -/
def excl (γ : GName) : IProp GF :=
  iOwn (E := W.slot) γ (some (Excl.excl ()), none, none)

/-- Parking agreement token holding fraction `q_f` and agreeing on parked cancellation fraction `q_p`. -/
def park (γ : GName) (q_f q_p : Qp) : IProp GF :=
  iOwn (E := W.slot) γ (none, none, some (q_f, toAgree (DiscreteO.mk q_p)))

/-- Non-atomic invariant pool name token for slot `i : Pos` in pool `p`. -/
def naTok (p : NaInvPoolName) (i : Pos) : IProp GF :=
  iOwn (E := W.inv) p (.valid ∅, .valid {i})

/-- Checked-out invariant state inside `na_cinv`. -/
@[reducible]
def openState (p : NaInvPoolName) (i : Pos) (γ : GName) : IProp GF :=
  iprop(∃ q_p : Qp, NonAtomicInvariant.own p {i} ∗ excl γ ∗ own γ q_p ∗ park γ (1 : Qp).half q_p)

/-- Thread-pinned cancelable non-atomic invariant in pool `p`, namespace `N`, name `γ`, body `P`. -/
def na_cinv (p : NaInvPoolName) (N : Namespace) (γ : GName) (P : IProp GF) : IProp GF :=
  iprop(∃ i : Pos, ⌜i ∈ (↑N : CoPset)⌝ ∗
    inv N iprop(
      (P ∗ excl γ ∗ (∃ q_idle, park γ 1 q_idle) ∗ naTok p i) ∨
      openState p i γ ∨
      (own γ 1 ∗ naTok p i)))

end Definitions

section InstancesAndLemmas

variable {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [W : NaCInvG GF]
local bi (IProp GF)

instance instTimelessOwn (γ : GName) (q : Qp) : Timeless (own (GF := GF) γ q) :=
  iOwn_timeless

instance instTimelessExcl (γ : GName) : Timeless (excl (GF := GF) γ) :=
  iOwn_timeless

instance instTimelessPark (γ : GName) (q_f q_p : Qp) : Timeless (park (GF := GF) γ q_f q_p) :=
  iOwn_timeless

instance instTimelessNaTok (p : NaInvPoolName) (i : Pos) : Timeless (naTok (GF := GF) p i) :=
  iOwn_timeless

instance instContractiveNaCinv (p : NaInvPoolName) (N : Namespace) (γ : GName) :
    Contractive (na_cinv (GF := GF) p N γ) where
  distLater_dist {n x y} H := by
    unfold na_cinv
    refine exists_ne fun i => sep_ne.ne .rfl ?_
    refine Contractive.distLater_dist fun m hm => ?_
    exact or_ne.ne (sep_ne.ne (H m hm) .rfl) .rfl

instance instNonExpansiveNaCinv (p : NaInvPoolName) (N : Namespace) (γ : GName) :
    NonExpansive (na_cinv (GF := GF) p N γ) :=
  ne_of_contractive _

instance instPersistentNaCinv (p : NaInvPoolName) (N : Namespace) (γ : GName) (P : IProp GF) :
    Persistent (na_cinv p N γ P) := by
  unfold na_cinv; infer_instance

theorem own_valid {γ : GName} {q1 q2 : Qp} :
    ⊢@{IProp GF} own γ q1 -∗ own γ q2 -∗ ⌜(q1 + q2).val ≤ 1⌝ := by
  unfold own
  iintro H1 H2
  icombine H1 H2 as H
  ihave %H := iOwn_cmraValid $$ H
  ipureintro
  exact H.2.1

instance instFractionalOwn (γ : GName) :
    Fractional (fun p : Qp => own (GF := GF) γ p) where
  fractional p q := by
    change iOwn (E := W.slot) γ (none, some (DFrac.own (p + q)), none) ⊣⊢ _
    refine .trans ?_ iOwn_op
    exact equiv_iff.mp rfl

instance instAsFractionalOwn {ioΦ ioq} (γ : GName) (q : Qp) :
    AsFractional (PROP := IProp GF) (own (GF := GF) γ q) ioΦ (fun p : Qp => own γ p) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := instFractionalOwn γ

theorem own_half {γ : GName} {q : Qp} :
    own (GF := GF) γ q ⊣⊢ own γ q.half ∗ own γ q.half := by
  have h := (instFractionalOwn (GF := GF) γ).fractional q.half q.half
  rw [Qp.half_add_half] at h
  exact h

theorem own_one_l {γ : GName} {q : Qp} :
    ⊢ own (GF := GF) γ (1 : Qp) -∗ own γ q -∗ False := by
  iintro H1 H2
  icases own_valid $$ H1 H2 with %H
  exact absurd H (by have := q.2; have : (1 : Qp).val = 1 := rfl; grind)

theorem excl_excl (γ : GName) :
    ⊢ excl (GF := GF) γ -∗ excl γ -∗ False := by
  iintro H1 H2
  ihave H := iOwn_op $$ [H1 H2]
  · unfold excl; iframe
  ihave H := iOwn_cmraValid $$ H
  icases internalCmraValid_discrete $$ H with %H
  exact H.1.elim

theorem park_agree {γ : GName} {q_f1 q_f2 q_p1 q_p2 : Qp} :
    ⊢ park (GF := GF) γ q_f1 q_p1 -∗ park γ q_f2 q_p2 -∗ ⌜q_p1 = q_p2⌝ := by
  unfold park
  iintro H1 H2
  icombine H1 H2 as H
  ihave %H := iOwn_cmraValid $$ H
  ipureintro
  have hagree : ✓ (toAgree (DiscreteO.mk q_p1) • toAgree (DiscreteO.mk q_p2)) := H.2.2.2
  exact DiscreteO.eqv_inj (toAgree_op_valid_iff_eq.mp hagree)

theorem park_combine {γ : GName} {q_f1 q_f2 q_p : Qp} :
    park (GF := GF) γ q_f1 q_p ∗ park γ q_f2 q_p ⊢ park γ (q_f1 + q_f2) q_p := by
  unfold park
  have heq : ((none, none, some (q_f1 + q_f2, toAgree (DiscreteO.mk q_p))) : NaCInvF.ap (IProp GF)) =
      ((none, none, some (q_f1, toAgree (DiscreteO.mk q_p))) : NaCInvF.ap (IProp GF)) •
      ((none, none, some (q_f2, toAgree (DiscreteO.mk q_p))) : NaCInvF.ap (IProp GF)) :=
    Prod.ext rfl (Prod.ext rfl (congrArg some (Prod.ext rfl Agree.idemp.symm)))
  rw [heq]
  exact iOwn_op.mpr

theorem park_update {γ : GName} {q_old q_new : Qp} :
    ⊢ park (GF := GF) γ (1 : Qp) q_old ==∗
        park γ (1 : Qp).half q_new ∗ park γ (1 : Qp).half q_new := by
  unfold park
  iintro Hpark
  have hupd_inner : ((1 : Qp), toAgree (DiscreteO.mk q_old)) ~~>
      ((1 : Qp), toAgree (DiscreteO.mk q_new)) := by
    refine Update.discrete.mpr fun mz hv => ?_
    match mz with
    | none => exact ⟨Qp.valid_one, Agree.toAgree_valid⟩
    | some z =>
      have hv1 : ✓ ((1 : Qp) • z.1) := hv.1
      exact absurd hv1.validN (Exclusive.exclusive0_l z.1)
  have hupd : ((none, none, some ((1 : Qp), toAgree (DiscreteO.mk q_old))) :
      NaCInvF.ap (IProp GF)) ~~>
      ((none, none, some ((1 : Qp), toAgree (DiscreteO.mk q_new))) : NaCInvF.ap (IProp GF)) :=
    Update.prod _ .id (.prod _ .id (.option _ _ hupd_inner))
  imod iOwn_update hupd $$ Hpark with Hpark'
  have heq : ((none, none, some ((1 : Qp), toAgree (DiscreteO.mk q_new))) :
      NaCInvF.ap (IProp GF)) =
      ((none, none, some ((1 : Qp).half, toAgree (DiscreteO.mk q_new))) : NaCInvF.ap (IProp GF)) •
      ((none, none, some ((1 : Qp).half, toAgree (DiscreteO.mk q_new))) : NaCInvF.ap (IProp GF)) :=
    Prod.ext rfl (Prod.ext rfl (congrArg some (Prod.ext (Qp.half_add_half 1).symm Agree.idemp.symm)))
  rw [heq]
  imodintro
  icases iOwn_op.mp $$ Hpark' with ⟨H1, H2⟩
  iframe

theorem naTok_excl {p : NaInvPoolName} {i : Pos} :
    ⊢ naTok (GF := GF) p i -∗ naTok p i -∗ False := by
  unfold naTok
  iintro H1 H2
  ihave H := iOwn_op (E := W.inv) $$ [H1 H2]
  · iframe
  ihave H := iOwn_cmraValid $$ H
  icases internalCmraValid_discrete $$ H with %Hbad
  have Hdisj := DisjointLeibnizSet.valid_op_iff_disj.mp Hbad.2
  exact (Hdisj i ⟨mem_singleton.mpr rfl, mem_singleton.mpr rfl⟩).elim

theorem own_excl_park_alloc (P : GName → Prop) (HP : PredInfinite P) :
    ⊢@{IProp GF} |==> ∃ γ, ⌜P γ⌝ ∗ excl γ ∗ own γ (1 : Qp) ∗ park γ (1 : Qp) (1 : Qp) := by
  let a_excl : NaCInvF.ap (IProp GF) := (some (Excl.excl ()), none, none)
  let a_own : NaCInvF.ap (IProp GF) := (none, some (DFrac.own 1), none)
  let a_park : NaCInvF.ap (IProp GF) := (none, none, some ((1 : Qp), toAgree (DiscreteO.mk (1 : Qp))))
  have hv : ✓ ((a_excl • a_own) • a_park) :=
    ⟨trivial, DFrac.valid_own_one, ⟨Qp.valid_one, Agree.toAgree_valid⟩⟩
  imod iOwn_alloc_strong (E := W.slot) ((a_excl • a_own) • a_park) P HP.exists_ge hv
    with ⟨%γ, %HPγ, Hown⟩
  imodintro
  iexists γ
  iframe %HPγ
  unfold excl own park
  icases iOwn_op.mp $$ Hown with ⟨Hrest, Hpark⟩
  icases iOwn_op.mp $$ Hrest with ⟨Hexcl, Hown1⟩
  iframe

/-- Allocate a cancelable non-atomic invariant name `γ` satisfying `P γ` and a constructor
    `∀ Q, ▷ Q ={E}=∗ na_cinv p N γ Q` valid at ANY mask `E`. -/
theorem alloc_strong (P : GName → Prop) (HP : PredInfinite P) (p : NaInvPoolName) (E : CoPset)
    (N : Namespace) :
    ⊢@{IProp GF} |={E}=> ∃ γ, ⌜P γ⌝ ∗ own γ (1 : Qp) ∗
      ∀ Q, ▷ Q ={E}=∗ na_cinv p N γ Q := by
  imod own_excl_park_alloc P HP with ⟨%γ, %HPγ, Hexcl, Hown, Hpark⟩
  imodintro
  iexists γ
  iframe %HPγ Hown
  iintro %Q HQ
  imod (iOwn_unit (E := W.inv) (γ := p) (ε := (.valid ∅, .valid ∅))) with Hempty
  have Hupd : (.valid (∅ : CoPset), .valid (∅ : PosSet)) ~~>:
      fun y : NaInvF.ap (IProp GF) => ∃ i, y = (.valid ∅, .valid {i}) ∧ i ∈ (↑N : CoPset) :=
    .prod (P := (· = .valid ∅)) (.id rfl)
      (DisjointLeibnizSet.alloc_empty_updateP_strong' (fresh_name · N))
      (fun _ _ ha ⟨i, hb, hi⟩ => ⟨i, Prod.ext ha hb, hi⟩)
  imod iOwn_updateP Hupd $$ Hempty with ⟨%y, %Hy, Htok⟩
  obtain ⟨i, rfl, Hi⟩ := Hy
  unfold na_cinv
  imod inv_alloc N E
    iprop((Q ∗ excl γ ∗ (∃ q_idle, park γ 1 q_idle) ∗ naTok p i) ∨
      openState p i γ ∨
      (own γ 1 ∗ naTok p i)) $$ [HQ Hexcl Hpark Htok] with HI
  · inext
    ileft
    iframe HQ Hexcl
    isplitl [Hpark]
    · iexists (1 : Qp); iexact Hpark
    · unfold naTok; iexact Htok
  imodintro
  iexists i
  iframe %Hi HI

/-- Cofinite allocation for `na_cinv` at ANY mask `E`. -/
theorem alloc_cofinite (G : List GName) (p : NaInvPoolName) (E : CoPset) (N : Namespace) :
    ⊢@{IProp GF} |={E}=> ∃ γ, ⌜γ ∉ G⌝ ∗ own γ (1 : Qp) ∗
      ∀ Q, ▷ Q ={E}=∗ na_cinv p N γ Q :=
  alloc_strong (· ∉ G) (PredInfinite.not_mem G) p E N

/-- Simple allocation of `na_cinv p N γ P` at ANY mask `E`. -/
theorem alloc {p : NaInvPoolName} {E : CoPset} {N : Namespace} {P : IProp GF} :
    ⊢ ▷ P ={E}=∗ ∃ γ, na_cinv p N γ P ∗ own γ (1 : Qp) := by
  iintro HP
  imod alloc_cofinite [] p E N with ⟨%γ, _, Hown, Halloc⟩
  imod Halloc $$ HP with HI
  imodintro
  iexists γ
  iframe

/-- Open `na_cinv p N γ P` in 0 steps using `own γ q` and thread-local pool `NonAtomicInvariant.own p F`,
    returning `▷ P`, remaining pool `NonAtomicInvariant.own p (F \ ↑N)`, and a 0-step closing wand. -/
theorem acc {p : NaInvPoolName} {E F : CoPset} {N : Namespace} {γ : GName} {q : Qp} {P : IProp GF}
    (HNE : ↑N ⊆ E) (HNF : ↑N ⊆ F) :
    ⊢ na_cinv p N γ P -∗ own γ q -∗ NonAtomicInvariant.own p F ={E}=∗
      ▷ P ∗ NonAtomicInvariant.own p (F \ ↑N) ∗
      (▷ P ∗ NonAtomicInvariant.own p (F \ ↑N) ={E}=∗ own γ q ∗ NonAtomicInvariant.own p F) := by
  unfold na_cinv
  iintro #⟨%i, %Hin, Hinv⟩ Hown Htoks
  have HNminusi : ↑N = {i} ∪ ((↑N : CoPset) \ {i}) := by
    refine (subset_union_diff ?_).symm
    intro x hx; rw [mem_singleton] at hx; exact hx ▸ Hin
  icases (NonAtomicInvariant.own_union disjoint_diff_right).mp $$ [Htoks] with
      ⟨HtokN, HtokRest⟩
  · rw [subset_union_diff HNF]; iexact Htoks
  icases (NonAtomicInvariant.own_union disjoint_diff_right).mp $$ [HtokN] with
      ⟨Htoki, HtokNdi⟩
  · rw [← HNminusi]; iexact HtokN
  imod inv_acc HNE $$ Hinv with ⟨Hcontent, Hclose⟩
  icases Hcontent with (⟨HP, >Hexcl, >⟨%q_idle, Hpark⟩, >HnaTok⟩ |
      >⟨%q_p, Htoki_bad, -, -, -⟩ | ⟨>Hown1, -⟩)
  · imod park_update (q_new := q) $$ Hpark with ⟨Hpark_inv, Hpark_keep⟩
    imod Hclose $$ [Htoki Hexcl Hown Hpark_inv] with _
    · inext
      iright; ileft
      iexists q
      iframe Htoki Hexcl Hown Hpark_inv
    imodintro
    iframe HP HtokRest
    iintro ⟨HPret, HtokFret⟩
    imod inv_acc HNE $$ Hinv with ⟨Hcontent2, Hclose2⟩
    icases Hcontent2 with (⟨_, _, _, >HnaTok_bad⟩ |
        >⟨%q_p, Htoki_back, Hexcl_back, Hown_back, Hpark_back⟩ | ⟨_, >HnaTok_bad⟩)
    · iexfalso
      iapply naTok_excl $$ HnaTok HnaTok_bad
    · icases park_agree $$ Hpark_back Hpark_keep with %hq_eq
      subst hq_eq
      ihave Hpark_full : park (GF := GF) γ 1 q_p $$ [Hpark_back Hpark_keep]
      · have hcomb := park_combine (GF := GF) (γ := γ) (q_f1 := (1 : Qp).half)
          (q_f2 := (1 : Qp).half) (q_p := q_p)
        rw [Qp.half_add_half] at hcomb
        iapply hcomb; iframe
      imod Hclose2 $$ [HPret Hexcl_back Hpark_full HnaTok] with _
      · inext
        ileft
        iframe HPret Hexcl_back
        isplitl [Hpark_full]
        · iexists q_p; iexact Hpark_full
        · iexact HnaTok
      imodintro
      iframe Hown_back
      ihave HtokN_new : NonAtomicInvariant.own (GF := GF) p (↑N : CoPset) $$ [Htoki_back HtokNdi]
      · conv => rhs; rw [HNminusi]
        iapply (NonAtomicInvariant.own_union disjoint_diff_right).mpr
        iframe
      conv => rhs; rw [← subset_union_diff HNF]
      iapply (NonAtomicInvariant.own_union disjoint_diff_right).mpr
      iframe
    · iexfalso
      iapply naTok_excl $$ HnaTok HnaTok_bad
  · iexfalso
    icases NonAtomicInvariant.own_disjoint $$ Htoki Htoki_bad with %Hbad
    exact (Hbad i ⟨mem_singleton.mpr rfl, mem_singleton.mpr rfl⟩).elim
  · iexfalso
    iapply own_one_l $$ Hown1 Hown

/-- Cancel `na_cinv p N γ P` using `own γ 1` without needing `NonAtomicInvariant.own`. -/
theorem cancel {p : NaInvPoolName} {E : CoPset} {N : Namespace} {γ : GName} {P : IProp GF}
    (HNE : ↑N ⊆ E) :
    ⊢ na_cinv p N γ P -∗ own γ (1 : Qp) ={E}=∗ ▷ P := by
  unfold na_cinv
  iintro #⟨%i, _, Hinv⟩ Hown1
  imod inv_acc HNE $$ Hinv with ⟨Hcontent, Hclose⟩
  icases Hcontent with (⟨HP, >Hexcl, >⟨%q_idle, Hpark⟩, >HnaTok⟩ |
      >⟨%q_p, -, -, Hown_p, -⟩ | ⟨>Hown1', -⟩)
  · imod Hclose $$ [Hown1 HnaTok] with _
    · inext
      iright; iright
      iframe Hown1 HnaTok
    imodintro
    iexact HP
  · iexfalso
    iapply own_one_l $$ Hown1 Hown_p
  · iexfalso
    iapply own_one_l $$ Hown1 Hown1'

instance intoInv_na_cinv (p : NaInvPoolName) (N : Namespace) (γ : GName) (P : IProp GF) :
    IntoInv (na_cinv p N γ P) N := {}

set_option synthInstance.checkSynthOrder false in
instance intoAcc_na_cinv (p : NaInvPoolName) (E F : CoPset) (N : Namespace) (γ : GName)
    (q : Qp) (P : IProp GF) :
    IntoAcc (X := Unit) (na_cinv p N γ P) (↑N ⊆ E ∧ ↑N ⊆ F)
      iprop(own γ q ∗ NonAtomicInvariant.own p F) (fupd E E) (fupd E E)
      (fun _ => iprop(▷ P ∗ NonAtomicInvariant.own p (F \ ↑N)))
      (fun _ => iprop(▷ P ∗ NonAtomicInvariant.own p (F \ ↑N)))
      (fun _ => some iprop(own γ q ∗ NonAtomicInvariant.own p F)) where
  into_acc := by
    dsimp only [accessor, Option.getD]
    rintro ⟨hE, hF⟩
    iintro #Hinv ⟨Hown, Htoks⟩
    imod acc hE hF $$ Hinv Hown Htoks with ⟨HP, Htoks', Hcl⟩
    iexists ()
    iframe

end InstancesAndLemmas

end LLBC.NaCInv
