/-
  Instantiation Context & Semantic Type Interface for LLBC over MiniRust (`LLBC/InstCtx.lean`).

  Implements:
  - Section 1: Program Context (`ProgCtx`) & Thread Pool (`NaPool`)
  - Section 2: Step-Indexed Predicate Carrier (`SemTyQuery`, `SemTyPreds`), Semantic Type
      Interpretation (`SemTyInterp`), Semantic `Send`/`Sync` (`IsSemSend`, `IsSemSync`),
      and Region Projection Specification (`RegionProjSpec`)
  - Section 3: Open Semantic ADTs (`SemAdtEntry`), Trait Clause Specs (`TraitClauseSpec`),
      Semantic Context (`SemCtx`), and Instantiation Context (`InstCtx`) with WF & Oracle
      Inversion Bridges
  - Section 4: Primitive `SemTyInterp` Smoke Builders (`mkPrimSemTyInterp`, `semTyInterp_bool`,
      `semTyInterp_int`, `semTyInterp_unit`, `semTyInterp_fnDef`)
-/
import Proofs.LLBC.GhostState
import Proofs.LLBC.LivePlaceAlgebra
import Proofs.LLBC.LivePlaceWP
import Proofs.LLBC.Poly.ResolvePolyWf
import Proofs.LLBC.Poly.ResolvePolyBeq
import Iris.BI.Lib.FixpointBanach

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

/-! ## Section 1: Program Context (`ProgCtx`) & Thread Pool (`NaPool`) -/

section ProgCtxAndNaPool

/-- Instantiation-independent program-level context bundling the polymorphic bundle,
    MiniRust global environment, layout-oracle validity, bundle type well-formedness,
    and exact non-legacy oracle conditions.
    Deliberately independent of `MonoBundleSound` so Waves 1–2 compile cleanly without
    waiting on monomorphization soundness. -/
structure ProgCtx (T : Type) [Target T] where
  bundle : MiniRust.Poly.PolyBundle
  env : MiniRust.GlobalEnv (MiniRust.BasicMem T)
  oracleValid : MiniRust.Poly.OracleValid T env.prog bundle
  polyTysWf : LLBC.Poly.BundlePolyTysWf T env.prog bundle
  oracleExact : ∀ declId, LLBC.Poly.OracleDeclExactNonLegacy T env.prog bundle declId
  noCycleStubs : LLBC.Poly.OracleNoCycleStubs bundle

/-- Thread-local non-atomic invariant pool permission `NaPool γt F`, wrapping
    `NonAtomicInvariant.own γt.naPool F`. -/
def NaPool {GF : BundledGFunctors} [LLBCBaseGS GF]
    (γt : LLBCThreadId) (F : CoPset) : IProp GF :=
  NonAtomicInvariant.own γt.naPool F

section NaPoolLemmas

variable {GF : BundledGFunctors} [LLBCBaseGS GF]

instance instTimelessNaPool (γt : LLBCThreadId) (F : CoPset) :
    Timeless (PROP := IProp GF) (NaPool γt F) := by
  unfold NaPool; infer_instance

instance instPersistentNaPoolEmpty (γt : LLBCThreadId) :
    Persistent (PROP := IProp GF) (NaPool γt ∅) := by
  unfold NaPool; infer_instance

theorem NaPool_disjoint {γt : LLBCThreadId} {F₁ F₂ : CoPset} :
    ⊢@{IProp GF} NaPool γt F₁ -∗ NaPool γt F₂ -∗ ⌜F₁ ## F₂⌝ := by
  unfold NaPool
  exact NonAtomicInvariant.own_disjoint

theorem NaPool_union {γt : LLBCThreadId} {F₁ F₂ : CoPset} (hdisj : F₁ ## F₂) :
    NaPool γt (F₁ ∪ F₂) ⊣⊢@{IProp GF} NaPool γt F₁ ∗ NaPool γt F₂ := by
  unfold NaPool
  exact NonAtomicInvariant.own_union hdisj

theorem NaPool_split {γt : LLBCThreadId} {F₁ F₂ : CoPset} (hsub : F₂ ⊆ F₁) :
    NaPool γt F₁ ⊣⊢@{IProp GF} NaPool γt F₂ ∗ NaPool γt (F₁ \ F₂) := by
  conv => lhs; rw [← LawfulSet.subset_union_diff hsub]
  exact NaPool_union LawfulSet.disjoint_diff_right

theorem NaPool_acc {γt : LLBCThreadId} {F₁ F₂ : CoPset} (hsub : F₂ ⊆ F₁) :
    ⊢@{IProp GF} NaPool γt F₁ -∗ NaPool γt F₂ ∗ (NaPool γt F₂ -∗ NaPool γt F₁) := by
  unfold NaPool
  exact NonAtomicInvariant.own_acc hsub

theorem NaPool_empty (γt : LLBCThreadId) :
    ⊢@{IProp GF} |==> NaPool γt ∅ := by
  unfold NaPool
  exact NonAtomicInvariant.own_empty γt.naPool

theorem NaPool_alloc :
    ⊢@{IProp GF} |==> ∃ γt : LLBCThreadId, NaPool γt ⊤ := by
  istart
  imod (NonAtomicInvariant.alloc (GF := GF)) with ⟨%p, Hown⟩
  imodintro
  iexists ⟨p⟩
  unfold NaPool
  iexact Hown

end NaPoolLemmas

end ProgCtxAndNaPool

/-! ## Section 2: `SemTyPreds`, `SemTyInterp`, `IsSemSend`, `IsSemSync`, & `RegionProjSpec` -/

section SemTyPredicates

/-- Discrete query tag indexing the four semantic predicates of a type interpretation,
    enabling direct use of `Iris.OFE.fixpoint` over `SemTyQuery → IProp GF`. -/
inductive SemTyQuery where
  | concretizes (v : LLBCVal) (mv : MrValue)
  | ownNoAddr   (γt : LLBCThreadId) (v : LLBCVal)
  | ownPlace    (γt : LLBCThreadId) (p : MrPlace) (v : LLBCVal)
  | shrPlace    (γt : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal)

/-- Bundled four-predicate semantic type carrier over `IProp GF`, equipped with
    a pointwise `OFE`/`COFE` structure and isomorphism with `SemTyQuery → IProp GF`. -/
structure SemTyPreds (GF : BundledGFunctors) where
  concretizes : LLBCVal → MrValue → IProp GF
  ownNoAddr   : LLBCThreadId → LLBCVal → IProp GF
  ownPlace    : LLBCThreadId → MrPlace → LLBCVal → IProp GF
  shrPlace    : LLBCThreadId → Qp → MrPlace → LLBCVal → IProp GF

namespace SemTyPreds

/-- Convert `SemTyPreds GF` to a function on `SemTyQuery`. -/
def toFun {GF : BundledGFunctors} (P : SemTyPreds GF) : SemTyQuery → IProp GF
  | .concretizes v mv => P.concretizes v mv
  | .ownNoAddr γt v => P.ownNoAddr γt v
  | .ownPlace γt p v => P.ownPlace γt p v
  | .shrPlace γt q p v => P.shrPlace γt q p v

/-- Convert a function on `SemTyQuery` to `SemTyPreds GF`. -/
def ofFun {GF : BundledGFunctors} (f : SemTyQuery → IProp GF) : SemTyPreds GF where
  concretizes v mv := f (.concretizes v mv)
  ownNoAddr γt v := f (.ownNoAddr γt v)
  ownPlace γt p v := f (.ownPlace γt p v)
  shrPlace γt q p v := f (.shrPlace γt q p v)

@[simp] theorem toFun_ofFun {GF : BundledGFunctors} (f : SemTyQuery → IProp GF) :
    (ofFun f).toFun = f := by
  funext q
  cases q <;> rfl

@[simp] theorem ofFun_toFun {GF : BundledGFunctors} (P : SemTyPreds GF) :
    ofFun (P.toFun) = P := by
  cases P; rfl

instance {GF : BundledGFunctors} : Inhabited (SemTyPreds GF) :=
  ⟨⟨fun _ _ => iprop(False), fun _ _ => iprop(False),
    fun _ _ _ => iprop(False), fun _ _ _ _ => iprop(False)⟩⟩

instance {GF : BundledGFunctors} : HasDist (SemTyPreds GF) where
  dist n P Q := P.toFun ≡{n}≡ Q.toFun

instance {GF : BundledGFunctors} : OFE (SemTyPreds GF) where
  dist_eqv := {
    refl _ _ := OFE.Dist.rfl
    symm h q := (h q).symm
    trans h1 h2 q := (h1 q).trans (h2 q)
  }
  eq_dist' {P Q} := by
    constructor
    · intro h n q; subst h; exact OFE.Dist.rfl
    · intro h
      have hfun : P.toFun = Q.toFun := OFE.eq_dist.mpr h
      rw [← ofFun_toFun P, ← ofFun_toFun Q, hfun]
  dist_lt h hm q := (h q).lt hm

theorem dist_iff {GF : BundledGFunctors} {n : Nat} {P Q : SemTyPreds GF} :
    P ≡{n}≡ Q ↔
      (∀ v mv, P.concretizes v mv ≡{n}≡ Q.concretizes v mv) ∧
      (∀ γt v, P.ownNoAddr γt v ≡{n}≡ Q.ownNoAddr γt v) ∧
      (∀ γt p v, P.ownPlace γt p v ≡{n}≡ Q.ownPlace γt p v) ∧
      (∀ γt q p v, P.shrPlace γt q p v ≡{n}≡ Q.shrPlace γt q p v) := by
  constructor
  · intro h
    exact ⟨fun v mv => h (.concretizes v mv), fun γt v => h (.ownNoAddr γt v),
      fun γt p v => h (.ownPlace γt p v), fun γt q p v => h (.shrPlace γt q p v)⟩
  · rintro ⟨hc, ho, hp, hs⟩ q
    cases q with
    | concretizes v mv => exact hc v mv
    | ownNoAddr γt v => exact ho γt v
    | ownPlace γt p v => exact hp γt p v
    | shrPlace γt q p v => exact hs γt q p v

def toFunHom {GF : BundledGFunctors} : SemTyPreds GF -n> (SemTyQuery → IProp GF) where
  f := toFun
  ne.ne _ _ _ h := h

instance {GF : BundledGFunctors} : OFE.NonExpansive (ofFun (GF := GF)) where
  ne _ _ _ h q := by cases q <;> exact h _

instance {GF : BundledGFunctors} : OFE.NonExpansive (toFun (GF := GF)) where
  ne _ _ _ h := h

instance {GF : BundledGFunctors} : IsCOFE (SemTyPreds GF) :=
  Iris.isoCofe ofFun toFunHom (fun _ _ _ => Iff.rfl) toFun_ofFun

/-- Guard the recursive predicates (`ownNoAddr`, `ownPlace`, `shrPlace`) with `▷`,
    while leaving the non-recursive pure-like `concretizes` predicate un-latered. -/
def later {GF : BundledGFunctors} (P : SemTyPreds GF) : SemTyPreds GF where
  concretizes := P.concretizes
  ownNoAddr γt v := iprop(▷ P.ownNoAddr γt v)
  ownPlace γt p v := iprop(▷ P.ownPlace γt p v)
  shrPlace γt q p v := iprop(▷ P.shrPlace γt q p v)

instance {GF : BundledGFunctors} : OFE.NonExpansive (later (GF := GF)) where
  ne _ _ _ h := by
    rw [dist_iff] at h ⊢
    refine ⟨h.1, ?_, ?_, ?_⟩
    · intro γt v; exact later_ne.ne (h.2.1 γt v)
    · intro γt p v; exact later_ne.ne (h.2.2.1 γt p v)
    · intro γt q p v; exact later_ne.ne (h.2.2.2 γt q p v)

theorem dist_later {GF : BundledGFunctors} {n : Nat} {P Q : SemTyPreds GF}
    (hc : ∀ v mv, P.concretizes v mv ≡{n}≡ Q.concretizes v mv)
    (hl : OFE.DistLater n P Q) :
    P.later ≡{n}≡ Q.later := by
  rw [dist_iff]
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro γt v
    exact (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist
      fun m hm => (dist_iff.mp (hl m hm)).2.1 γt v
  · intro γt p v
    exact (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist
      fun m hm => (dist_iff.mp (hl m hm)).2.2.1 γt p v
  · intro γt q p v
    exact (BILaterContractive.toContractive (PROP := IProp GF)).distLater_dist
      fun m hm => (dist_iff.mp (hl m hm)).2.2.2 γt q p v

theorem dist_later_eq_concretizes {GF : BundledGFunctors} {n : Nat} {P Q : SemTyPreds GF}
    (hc : P.concretizes = Q.concretizes) (hl : OFE.DistLater n P Q) :
    P.later ≡{n}≡ Q.later :=
  dist_later (fun v mv => by rw [hc]) hl

theorem distLater_iff {GF : BundledGFunctors} {n : Nat} {P Q : SemTyPreds GF} :
    OFE.DistLater n P Q ↔
      (∀ v mv, OFE.DistLater n (P.concretizes v mv) (Q.concretizes v mv)) ∧
      (∀ γt v, OFE.DistLater n (P.ownNoAddr γt v) (Q.ownNoAddr γt v)) ∧
      (∀ γt p v, OFE.DistLater n (P.ownPlace γt p v) (Q.ownPlace γt p v)) ∧
      (∀ γt q p v, OFE.DistLater n (P.shrPlace γt q p v) (Q.shrPlace γt q p v)) := by
  constructor
  · intro h
    refine ⟨fun v mv m hm => (dist_iff.mp (h m hm)).1 v mv,
      fun γt v m hm => (dist_iff.mp (h m hm)).2.1 γt v,
      fun γt p v m hm => (dist_iff.mp (h m hm)).2.2.1 γt p v,
      fun γt q p v m hm => (dist_iff.mp (h m hm)).2.2.2 γt q p v⟩
  · rintro ⟨hc, ho, hp, hs⟩ m hm
    exact dist_iff.mpr ⟨fun v mv => hc v mv m hm, fun γt v => ho γt v m hm,
      fun γt p v => hp γt p v m hm, fun γt q p v => hs γt q p v m hm⟩

end SemTyPreds

end SemTyPredicates

section SemTyInterpDef

/-- `true` iff `v` has no outer unshared `.unsafeCell` node outside pointer/box indirections
    (structural counterpart of `LLBCVal.hasNoBot` for the value-vs-raw bridge `ownValPlace_iff_ownVal`). -/
def LLBCVal.hasNoOuterUnsafeCell : LLBCVal → Bool
  | .unsafeCell _ _ => false
  | .tuple vs => vs.attach.all fun ⟨x, _⟩ => x.hasNoOuterUnsafeCell
  | .variant _ vs => vs.attach.all fun ⟨x, _⟩ => x.hasNoOuterUnsafeCell
  | .array vs => vs.attach.all fun ⟨x, _⟩ => x.hasNoOuterUnsafeCell
  | .slice vs => vs.attach.all fun ⟨x, _⟩ => x.hasNoOuterUnsafeCell
  | _ => true
termination_by v => sizeOf v
decreasing_by
  all_goals
    rename_i hmem
    try simp only [LLBCVal.tuple.sizeOf_spec, LLBCVal.variant.sizeOf_spec,
      LLBCVal.array.sizeOf_spec, LLBCVal.slice.sizeOf_spec] at *
    have hlt := List.sizeOf_lt_of_mem hmem
    omega

@[simp] theorem hasNoOuterUnsafeCell_box (p' : MrPlace) (inner : LLBCVal) :
    (LLBCVal.box p' inner).hasNoOuterUnsafeCell = true := by
  simp [LLBCVal.hasNoOuterUnsafeCell]

/-- `true` iff `v` has no outer unshared `.adt` node outside pointer/box indirections.
    Paired with `resolvedTy.pointee.freeze = true` in `SemTyInterp.ownPlace_iff_ownVal` so
    freeze open ADTs (`Vec<T>`, `Arc<T>`, `Arc<Mutex<T>>`) keep the value-vs-raw bridge while
    non-freeze open ADTs (`MyCell<T>`, `Mutex<T>`, `AtomicUsize`) are not over-constrained. -/
def LLBCVal.hasNoOuterAdt : LLBCVal → Bool
  | .adt _ _ => false
  | .tuple vs => vs.attach.all fun ⟨x, _⟩ => x.hasNoOuterAdt
  | .variant _ vs => vs.attach.all fun ⟨x, _⟩ => x.hasNoOuterAdt
  | .array vs => vs.attach.all fun ⟨x, _⟩ => x.hasNoOuterAdt
  | .slice vs => vs.attach.all fun ⟨x, _⟩ => x.hasNoOuterAdt
  | _ => true
termination_by v => sizeOf v
decreasing_by
  all_goals
    rename_i hmem
    try simp only [LLBCVal.tuple.sizeOf_spec, LLBCVal.variant.sizeOf_spec,
      LLBCVal.array.sizeOf_spec, LLBCVal.slice.sizeOf_spec] at *
    have hlt := List.sizeOf_lt_of_mem hmem
    omega

@[simp] theorem hasNoOuterAdt_box (p' : MrPlace) (inner : LLBCVal) :
    (LLBCVal.box p' inner).hasNoOuterAdt = true := by
  simp [LLBCVal.hasNoOuterAdt]

@[simp] theorem hasNoOuterAdt_adt (mv : AbsVal) (aux : AbsAux) :
    (LLBCVal.adt mv aux).hasNoOuterAdt = false := by
  simp [LLBCVal.hasNoOuterAdt]

/-- Full semantic type interpretation for a monomorphized, finalized MiniRust type `resolvedTy`
    under program context `pc : ProgCtx T`.
    - `isCycleStub_false` witnesses that `resolvedTy` is not a temporary Pass-1 cycle stub.
    - `ownPlace_bot` and `ownPlace_iff_ownVal` are guarded by `resolvedTy.pointee.layout.isSized = true`
      to accommodate dynamically sized types (`[T]`, `str`, `dyn Trait`, unsized structs).
    - `ownPlace_iff_ownVal` is additionally guarded by `resolvedTy.pointee.freeze = true ∨ v.hasNoOuterAdt = true`
      so non-freeze open ADTs (`MyCell<T>`, `Mutex<T>`) are not forced through `live_place_pts`.
    - `share_keyed` and `unshare_keyed` are step-indexed via `step_fupdN E ∅` with counts
      `shareSteps` / `unshareSteps` (defaulting to `0`, reducing definitionally to `|={E}=> ...`),
      supporting contractive/recursive ADTs and non-timeless generic open ADTs without requiring `WithLC`.
    - `unshareMask` is confined to `↑syncN` via `unshareMask_sub`; `unshareMask v = ∅` subsumes
      deep-freeze directly (unlike e.g. `&mut Cell<i32>`). -/
structure SemTyInterp (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] (pc : ProgCtx T) where
  resolvedTy : MiniRust.Poly.ResolvedTy
  tyWf : LLBC.Poly.ResolvedTyWf T pc.env.prog resolvedTy
  isCycleStub_false : resolvedTy.isCycleStub = false
  concretizes : LLBCVal → MrValue → IProp GF
  ownNoAddr : LLBCThreadId → LLBCVal → IProp GF
  ownPlace : LLBCThreadId → MrPlace → LLBCVal → IProp GF
  shrPlace : LLBCThreadId → Qp → MrPlace → LLBCVal → IProp GF
  unshareMask : LLBCVal → CoPset
  unshareMask_sub : ∀ v_sh, unshareMask v_sh ⊆ ↑syncN
  shareSteps : LLBCVal → Nat := fun _ => 0
  unshareSteps : LLBCVal → Nat := fun _ => 0
  concretizes_persistent : ∀ v mv, Persistent (concretizes v mv)
  concretizes_valid : ∀ v mv, concretizes v mv ⊢@{IProp GF} val_valid T pc.env mv resolvedTy.ty
  ownPlace_bot : ∀ γt p,
    resolvedTy.pointee.layout.isSized = true →
    ownPlace γt p .bot ⊣⊢@{IProp GF} live_place_pts_uninit T pc.env p (.own 1) resolvedTy.ty
  ownPlace_loanMut : ∀ γt p ℓ,
    ownPlace γt p (.loanMut ℓ) ⊣⊢@{IProp GF} (ℓ ↦addr p)
  ownPlace_loanShr : ∀ γt p ℓ snap,
    ownPlace γt p (.loanShr ℓ snap) ⊣⊢@{IProp GF} (ℓ ↦addr p)
  ownPlace_iff_ownVal : ∀ γt p v,
    resolvedTy.pointee.layout.isSized = true →
    v.hasOuterLoan = false →
    v.hasNoBot = true →
    v.hasNoOuterUnsafeCell = true →
    (resolvedTy.pointee.freeze = true ∨ v.hasNoOuterAdt = true) →
    ownPlace γt p v ⊣⊢@{IProp GF}
      iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv resolvedTy.ty ∗
        concretizes v mv ∗ ownNoAddr γt v)
  shrPlace_fractional : ∀ γt p v,
    Fractional (PROP := IProp GF) (fun q => shrPlace γt q p v)
  share_keyed : ∀ γt p v E F, v.hasNoLoans = true → v.hasNoBot = true →
    ownPlace γt p v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[shareSteps v] |={E}=>
        ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ shrPlace γt 1 p v_sh ∗ NaPool γt F
  unshare_keyed : ∀ γt p v_sh E F, unshareMask v_sh ⊆ E →
    shrPlace γt 1 p v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}[∅]▷=>^[unshareSteps v_sh] |={E}=>
        ∃ v, ⌜ShareRel v v_sh⌝ ∗ ownPlace γt p v ∗ NaPool γt F

attribute [instance] SemTyInterp.concretizes_persistent

namespace SemTyInterp

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}

/-- Derived shallow-freeze flag matching `I.resolvedTy.pointee.freeze` (no outer `UnsafeCell`). -/
def isFreeze (I : SemTyInterp T GF pc) : Bool :=
  I.resolvedTy.pointee.freeze

/-- Extract the underlying step-indexed predicate carrier `SemTyPreds GF`. -/
def preds (I : SemTyInterp T GF pc) : SemTyPreds GF where
  concretizes := I.concretizes
  ownNoAddr := I.ownNoAddr
  ownPlace := I.ownPlace
  shrPlace := I.shrPlace

/-- Step-indexed equivalence on `SemTyInterp`: matching `resolvedTy` and `n`-equivalent
    underlying predicate carriers. -/
def Dist (n : Nat) (I₁ I₂ : SemTyInterp T GF pc) : Prop :=
  I₁.resolvedTy = I₂.resolvedTy ∧ I₁.preds ≡{n}≡ I₂.preds

/-- Later-guarded step-indexed equivalence on `SemTyInterp`. -/
def DistLater (n : Nat) (I₁ I₂ : SemTyInterp T GF pc) : Prop :=
  I₁.resolvedTy = I₂.resolvedTy ∧ OFE.DistLater n I₁.preds I₂.preds

theorem shrPlace_split (I : SemTyInterp T GF pc) (γt : LLBCThreadId) (q₁ q₂ : Qp)
    (p : MrPlace) (v : LLBCVal) :
    I.shrPlace γt (q₁ + q₂) p v ⊣⊢@{IProp GF}
      I.shrPlace γt q₁ p v ∗ I.shrPlace γt q₂ p v :=
  (I.shrPlace_fractional γt p v).fractional q₁ q₂

theorem shrPlace_half (I : SemTyInterp T GF pc) (γt : LLBCThreadId) (q : Qp)
    (p : MrPlace) (v : LLBCVal) :
    I.shrPlace γt q p v ⊣⊢@{IProp GF}
      I.shrPlace γt q.half p v ∗ I.shrPlace γt q.half p v := by
  have h := I.shrPlace_split γt q.half q.half p v
  rw [Qp.half_add_half] at h
  exact h

instance instAsFractionalShrPlace {ioΦ ioq} (I : SemTyInterp T GF pc) (γt : LLBCThreadId)
    (q : Qp) (p : MrPlace) (v : LLBCVal) :
    AsFractional (PROP := IProp GF) (I.shrPlace γt q p v) ioΦ
      (fun r => I.shrPlace γt r p v) ioq q where
  as_fractional := BIBase.BiEntails.rfl
  as_fractional_fractional := I.shrPlace_fractional γt p v

theorem ownPlace_of_ownVal (I : SemTyInterp T GF pc) (γt : LLBCThreadId) (p : MrPlace)
    (v : LLBCVal) (hsized : I.resolvedTy.pointee.layout.isSized = true)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (huc : v.hasNoOuterUnsafeCell = true)
    (hadt : I.resolvedTy.pointee.freeze = true ∨ v.hasNoOuterAdt = true) :
    (∃ mv, live_place_pts T pc.env p (.own 1) mv I.resolvedTy.ty ∗
      I.concretizes v mv ∗ I.ownNoAddr γt v) ⊢@{IProp GF} I.ownPlace γt p v :=
  (I.ownPlace_iff_ownVal γt p v hsized hno hbot huc hadt).mpr

theorem ownPlace_to_ownVal (I : SemTyInterp T GF pc) (γt : LLBCThreadId) (p : MrPlace)
    (v : LLBCVal) (hsized : I.resolvedTy.pointee.layout.isSized = true)
    (hno : v.hasOuterLoan = false) (hbot : v.hasNoBot = true)
    (huc : v.hasNoOuterUnsafeCell = true)
    (hadt : I.resolvedTy.pointee.freeze = true ∨ v.hasNoOuterAdt = true) :
    I.ownPlace γt p v ⊢@{IProp GF}
      ∃ mv, live_place_pts T pc.env p (.own 1) mv I.resolvedTy.ty ∗
        I.concretizes v mv ∗ I.ownNoAddr γt v :=
  (I.ownPlace_iff_ownVal γt p v hsized hno hbot huc hadt).mp

/-- Zero-step specialization of `SemTyInterp.share_keyed` for freeze/primitive types. -/
theorem share_keyed_zero (I : SemTyInterp T GF pc) (γt : LLBCThreadId) (p : MrPlace)
    (v : LLBCVal) (E F : CoPset) (hno : v.hasNoLoans = true) (hbot : v.hasNoBot = true)
    (hz : I.shareSteps v = 0) :
    I.ownPlace γt p v ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v_sh, ⌜ShareRel v v_sh⌝ ∗ I.shrPlace γt 1 p v_sh ∗ NaPool γt F := by
  have h := I.share_keyed γt p v E F hno hbot
  rw [hz] at h
  exact h

/-- Zero-step specialization of `SemTyInterp.unshare_keyed` for freeze/primitive types. -/
theorem unshare_keyed_zero (I : SemTyInterp T GF pc) (γt : LLBCThreadId) (p : MrPlace)
    (v_sh : LLBCVal) (E F : CoPset) (hsub : I.unshareMask v_sh ⊆ E)
    (hz : I.unshareSteps v_sh = 0) :
    I.shrPlace γt 1 p v_sh ∗ NaPool γt F ⊢@{IProp GF}
      |={E}=> ∃ v, ⌜ShareRel v v_sh⌝ ∗ I.ownPlace γt p v ∗ NaPool γt F := by
  have h := I.unshare_keyed γt p v_sh E F hsub
  rw [hz] at h
  exact h

end SemTyInterp

/-- Semantic `Send`: owned representation (`ownPlace` and `ownNoAddr`) is invariant across
    threads `γt₁`, `γt₂`. -/
def IsSemSend {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (I : SemTyInterp T GF pc) : Prop :=
  (∀ γt₁ γt₂ p v, I.ownPlace γt₁ p v ⊢@{IProp GF} I.ownPlace γt₂ p v) ∧
  (∀ γt₁ γt₂ v, I.ownNoAddr γt₁ v ⊢@{IProp GF} I.ownNoAddr γt₂ v)

/-- Semantic `Sync`: shared representation (`shrPlace`) is invariant across threads `γt₁`, `γt₂`. -/
def IsSemSync {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}
    (I : SemTyInterp T GF pc) : Prop :=
  ∀ γt₁ γt₂ q p v, I.shrPlace γt₁ q p v ⊢@{IProp GF} I.shrPlace γt₂ q p v

section SendSyncCorollaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}

theorem IsSemSend.ownPlace_iff {I : SemTyInterp T GF pc} (h : IsSemSend I)
    (γt₁ γt₂ : LLBCThreadId) (p : MrPlace) (v : LLBCVal) :
    I.ownPlace γt₁ p v ⊣⊢@{IProp GF} I.ownPlace γt₂ p v :=
  ⟨h.1 γt₁ γt₂ p v, h.1 γt₂ γt₁ p v⟩

theorem IsSemSend.ownNoAddr_iff {I : SemTyInterp T GF pc} (h : IsSemSend I)
    (γt₁ γt₂ : LLBCThreadId) (v : LLBCVal) :
    I.ownNoAddr γt₁ v ⊣⊢@{IProp GF} I.ownNoAddr γt₂ v :=
  ⟨h.2 γt₁ γt₂ v, h.2 γt₂ γt₁ v⟩

theorem IsSemSync.shrPlace_iff {I : SemTyInterp T GF pc} (h : IsSemSync I)
    (γt₁ γt₂ : LLBCThreadId) (q : Qp) (p : MrPlace) (v : LLBCVal) :
    I.shrPlace γt₁ q p v ⊣⊢@{IProp GF} I.shrPlace γt₂ q p v :=
  ⟨h γt₁ γt₂ q p v, h γt₂ γt₁ q p v⟩

end SendSyncCorollaries

/-- Region-projection specification for open nominal ADTs carrying ghost projections,
    parameterized by the ADT's `mkPreds` builder.
    Note: `shrProjKeyOf` is retained because `LLBC/ValShare.lean` (`SemAdtEntryShareWf`) and
    `LLBC/Showcases/UnsafeCellAndArc.lean` tie shared and owned projection keys through it. -/
structure RegionProjSpec (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [LLBCBaseGS GF]
    (mkPreds : List (ResolvedTy × SemTyPreds GF) → List Int → ResolvedTy → SemTyPreds GF) where
  numRegions    : Nat := 0
  projKeyOf     : AbsVal → AbsAux → AbsVal := fun mv _ => mv
  /-- Projection key extractor for shared `.adtShr` values (used by `SemAdtEntryShareWf`). -/
  shrProjKeyOf  : AbsVal → AbsAux → AbsVal := fun mv _ => mv
  adtProj       : List (ResolvedTy × SemTyPreds GF) → List Int → ResolvedTy →
    (idx : Nat) → LLBCThreadId → (key : AbsVal) → (backVal : AbsVal) → IProp GF :=
    fun _ _ _ _ _ _ _ => iprop(⌜False⌝)
  forgetBackVal : (idx : Nat) → AbsVal → AbsVal := fun _ mv => mv
  hForget       :
    ∀ (args : List (ResolvedTy × SemTyPreds GF)) (cs : List Int) (rty : ResolvedTy)
      (γt : LLBCThreadId) (mv : AbsVal) (ownAux : AbsAux) (E F : CoPset),
      ↑syncN ⊆ E →
      (mkPreds args cs rty).ownNoAddr γt (.adt mv ownAux) ∗ NaPool γt F ⊢@{IProp GF}
        |={E}=> ([∗list] idx ∈ List.range numRegions,
          adtProj args cs rty idx γt (projKeyOf mv ownAux) (forgetBackVal idx mv)) ∗ NaPool γt F
  /-- Side condition under which the ADT's region projections may migrate between threads. -/
  projSendCond  : List (ResolvedTy × SemTyPreds GF) → List Int → ResolvedTy → Prop :=
    fun _ _ _ => True
  hProjSend     :
    ∀ args cs rty idx key bv γt₁ γt₂,
      projSendCond args cs rty →
      adtProj args cs rty idx γt₁ key bv ⊢@{IProp GF} adtProj args cs rty idx γt₂ key bv

/-- Default trivial `RegionProjSpec` for ADTs without custom region projections (`numRegions := 0`). -/
def RegionProjSpec.trivial {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [LLBCBaseGS GF]
    (mkPreds : List (ResolvedTy × SemTyPreds GF) → List Int → ResolvedTy → SemTyPreds GF) :
    RegionProjSpec GF mkPreds where
  numRegions := 0
  projKeyOf mv _ := mv
  shrProjKeyOf mv _ := mv
  adtProj _ _ _ _ _ _ _ := iprop(⌜False⌝)
  forgetBackVal _ mv := mv
  hForget := fun _ _ _ _ _ _ _ _ _ => by
    iintro ⟨_, Hpool⟩
    imodintro
    simp only [List.range_zero]
    isplitr [Hpool]
    · itrivial
    · iexact Hpool
  projSendCond _ _ _ := True
  hProjSend := fun _ _ _ _ _ _ _ _ _ => BIBase.Entails.rfl

end SemTyInterpDef

/-! ## Section 3: Open Semantic ADTs (`SemAdtEntry`), `TraitClauseSpec`, `SemCtx`, & `InstCtx` -/

section OpenAdtsAndCtx

/-- Open semantic ADT override entry for custom nominal ADTs (`Box`, `UnsafeCell`, `Vec`, `Mutex`,
    `Rc`, `Arc`, etc.).
    Provides both:
    - a predicate-level constructor `mkPreds` (for `Iris.OFE.fixpoint` in `ValOwn`), whose
      `concretizes` may depend on `args.map (fun a => (a.1, a.2.concretizes))` when
      `isContractive = false` (inline generic open ADTs like `MyCell<T>`, `Mutex<T>`), and
      must be independent of the argument `concretizes` components when `isContractive = true`
      (via `concretizes_indep_of_contractive`, keeping `concretizesApp` well-founded without `Φ`);
    - persistence and validity propagation for `concretizes` (non-expansiveness is derived in
      `SemAdtEntry.concretizes_ne` from `mkPreds_ne` and `mkPreds_concretizes`);
    - a full `SemTyInterp` constructor `mkInterp` coherent with `mkPreds` (guarded by `ResolvedTyWf`
      and `rty.isCycleStub = false`);
    - non-expansiveness (and optional contractiveness) in `argPreds` / `argInterps`;
    - conditional semantic `Send`/`Sync` rules and optional `RegionProjSpec`. -/
structure SemAdtEntry (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] (pc : ProgCtx T) where
  concretizes : List (ResolvedTy × (LLBCVal → MrValue → IProp GF)) →
    List Int → ResolvedTy → LLBCVal → MrValue → IProp GF
  isContractive : Bool := false
  concretizes_persistent : ∀ (args : List (ResolvedTy × (LLBCVal → MrValue → IProp GF)))
    (cs : List Int) (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
    (∀ a ∈ args, ∀ v' mv', Persistent (a.2 v' mv')) →
    Persistent (concretizes args cs rty v mv)
  concretizes_valid : ∀ (args : List (ResolvedTy × (LLBCVal → MrValue → IProp GF)))
    (cs : List Int) (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
    LLBC.Poly.ResolvedTyWf T pc.env.prog rty →
    rty.isCycleStub = false →
    (∀ a ∈ args, LLBC.Poly.ResolvedTyWf T pc.env.prog a.1 ∧
      a.1.isCycleStub = false ∧
      (∀ v' mv', Persistent (a.2 v' mv')) ∧
      (∀ v' mv', a.2 v' mv' ⊢@{IProp GF} val_valid T pc.env mv' a.1.ty)) →
    concretizes args cs rty v mv ⊢@{IProp GF} val_valid T pc.env mv rty.ty
  concretizes_indep_of_contractive : isContractive = true →
    ∀ {args₁ args₂ : List (ResolvedTy × (LLBCVal → MrValue → IProp GF))}
      {cs : List Int} {rty : ResolvedTy},
      args₁.map (·.1) = args₂.map (·.1) →
      concretizes args₁ cs rty = concretizes args₂ cs rty
  mkPreds : List (ResolvedTy × SemTyPreds GF) → List Int → ResolvedTy → SemTyPreds GF
  mkPreds_concretizes : ∀ args cs rty,
    (mkPreds args cs rty).concretizes =
      concretizes (args.map fun a => (a.1, a.2.concretizes)) cs rty
  mkPreds_ne : ∀ {n} {args₁ args₂ : List (ResolvedTy × SemTyPreds GF)} {cs rty},
    args₁.map (·.1) = args₂.map (·.1) →
    List.Forall₂ (fun a b => a.2 ≡{n}≡ b.2) args₁ args₂ →
    mkPreds args₁ cs rty ≡{n}≡ mkPreds args₂ cs rty
  mkPreds_contractive : isContractive = true →
    ∀ {n} {args₁ args₂ : List (ResolvedTy × SemTyPreds GF)} {cs rty},
      args₁.map (·.1) = args₂.map (·.1) →
      List.Forall₂ (fun a b => OFE.DistLater n a.2 b.2) args₁ args₂ →
      mkPreds args₁ cs rty ≡{n}≡ mkPreds args₂ cs rty
  mkInterp : (argInterps : List (SemTyInterp T GF pc)) → (constArgs : List Int) →
    (rty : ResolvedTy) → LLBC.Poly.ResolvedTyWf T pc.env.prog rty →
    rty.isCycleStub = false → SemTyInterp T GF pc
  mkInterp_resolvedTy : ∀ args cs rty hwf hns, (mkInterp args cs rty hwf hns).resolvedTy = rty
  mkInterp_preds : ∀ args cs rty hwf hns,
    (mkInterp args cs rty hwf hns).preds = mkPreds (args.map fun a => (a.resolvedTy, a.preds)) cs rty
  sendCond : List (SemTyInterp T GF pc) → Prop
  syncCond : List (SemTyInterp T GF pc) → Prop
  hSend : ∀ args cs rty hwf hns, sendCond args → IsSemSend (mkInterp args cs rty hwf hns)
  hSync : ∀ args cs rty hwf hns, syncCond args → IsSemSync (mkInterp args cs rty hwf hns)
  regionProj : RegionProjSpec GF mkPreds := RegionProjSpec.trivial mkPreds

namespace SemAdtEntry

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}

/-- Type-only `concretizes` projection for contractive open ADTs (independent of the placeholder
    argument predicates by `concretizes_indep_of_contractive`). -/
def concretizesOfTys (e : SemAdtEntry T GF pc) (rs : List ResolvedTy)
    (cs : List Int) (rty : ResolvedTy) : LLBCVal → MrValue → IProp GF :=
  e.concretizes (rs.map fun r => (r, fun _ _ => iprop(⌜False⌝))) cs rty

theorem concretizes_eq_concretizesOfTys (e : SemAdtEntry T GF pc)
    (hc : e.isContractive = true)
    (args : List (ResolvedTy × (LLBCVal → MrValue → IProp GF)))
    (cs : List Int) (rty : ResolvedTy) :
    e.concretizes args cs rty = e.concretizesOfTys (args.map (·.1)) cs rty :=
  e.concretizes_indep_of_contractive hc (by simp [List.map_map, Function.comp_def])

theorem concretizes_ne (e : SemAdtEntry T GF pc) {n : Nat}
    {args₁ args₂ : List (ResolvedTy × (LLBCVal → MrValue → IProp GF))}
    {cs : List Int} {rty : ResolvedTy}
    (htys : args₁.map (·.1) = args₂.map (·.1))
    (hdist : List.Forall₂ (fun a b => ∀ v mv, a.2 v mv ≡{n}≡ b.2 v mv) args₁ args₂)
    (v : LLBCVal) (mv : MrValue) :
    e.concretizes args₁ cs rty v mv ≡{n}≡ e.concretizes args₂ cs rty v mv := by
  let lift : ResolvedTy × (LLBCVal → MrValue → IProp GF) → ResolvedTy × SemTyPreds GF :=
    fun a => (a.1, { concretizes := a.2
                     ownNoAddr := fun _ _ => iprop(False)
                     ownPlace := fun _ _ _ => iprop(False)
                     shrPlace := fun _ _ _ _ => iprop(False) })
  have hpred : e.mkPreds (args₁.map lift) cs rty ≡{n}≡ e.mkPreds (args₂.map lift) cs rty := by
    refine e.mkPreds_ne ?_ ?_
    · simpa [lift, List.map_map, Function.comp_def] using htys
    · clear htys
      induction hdist with
      | nil => exact .nil
      | cons h _ ih =>
        refine .cons ?_ ih
        exact SemTyPreds.dist_iff.mpr
          ⟨h, fun _ _ => OFE.Dist.rfl, fun _ _ _ => OFE.Dist.rfl, fun _ _ _ _ => OFE.Dist.rfl⟩
  have hc := (SemTyPreds.dist_iff.mp hpred).1 v mv
  simpa [lift, e.mkPreds_concretizes, List.map_map, Function.comp_def] using hc

theorem mkInterp_concretizes (e : SemAdtEntry T GF pc)
    (args : List (SemTyInterp T GF pc)) (cs : List Int) (rty : ResolvedTy)
    (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
    (hns : rty.isCycleStub = false) :
    (e.mkInterp args cs rty hwf hns).concretizes =
      e.concretizes (args.map fun a => (a.resolvedTy, a.concretizes)) cs rty := by
  have hp := congrArg SemTyPreds.concretizes (e.mkInterp_preds args cs rty hwf hns)
  simpa [SemTyInterp.preds, e.mkPreds_concretizes, List.map_map, Function.comp_def] using hp

theorem mkInterp_concretizes_of_contractive (e : SemAdtEntry T GF pc)
    (hc : e.isContractive = true)
    (args : List (SemTyInterp T GF pc)) (cs : List Int) (rty : ResolvedTy)
    (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
    (hns : rty.isCycleStub = false) :
    (e.mkInterp args cs rty hwf hns).concretizes =
      e.concretizesOfTys (args.map (·.resolvedTy)) cs rty := by
  rw [e.mkInterp_concretizes args cs rty hwf hns, e.concretizes_eq_concretizesOfTys hc]
  simp [List.map_map, Function.comp_def]

theorem mkInterp_ne (e : SemAdtEntry T GF pc) {n : Nat}
    {args₁ args₂ : List (SemTyInterp T GF pc)} {cs : List Int} {rty : ResolvedTy}
    {hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty}
    {hns : rty.isCycleStub = false}
    (htys : args₁.map (·.resolvedTy) = args₂.map (·.resolvedTy))
    (hdist : List.Forall₂ (fun a b => a.preds ≡{n}≡ b.preds) args₁ args₂) :
    (e.mkInterp args₁ cs rty hwf hns).preds ≡{n}≡ (e.mkInterp args₂ cs rty hwf hns).preds := by
  rw [e.mkInterp_preds, e.mkInterp_preds]
  refine e.mkPreds_ne ?_ ?_
  · simp [List.map_map, Function.comp_def, htys]
  · clear htys
    induction hdist with
    | nil => exact .nil
    | cons h _ ih => exact .cons h ih

theorem mkInterp_dist_nonExpansive (e : SemAdtEntry T GF pc) {n : Nat}
    {args₁ args₂ : List (SemTyInterp T GF pc)} {cs : List Int} {rty : ResolvedTy}
    {hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty}
    {hns : rty.isCycleStub = false}
    (hdist : List.Forall₂ (SemTyInterp.Dist n) args₁ args₂) :
    SemTyInterp.Dist n (e.mkInterp args₁ cs rty hwf hns) (e.mkInterp args₂ cs rty hwf hns) := by
  refine ⟨by rw [e.mkInterp_resolvedTy, e.mkInterp_resolvedTy], e.mkInterp_ne ?_ ?_⟩
  · induction hdist with
    | nil => rfl
    | cons h _ ih => simp [h.1, ih]
  · induction hdist with
    | nil => exact .nil
    | cons h _ ih => exact .cons h.2 ih

theorem mkInterp_contractive (e : SemAdtEntry T GF pc) (hc : e.isContractive = true) {n : Nat}
    {args₁ args₂ : List (SemTyInterp T GF pc)} {cs : List Int} {rty : ResolvedTy}
    {hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty}
    {hns : rty.isCycleStub = false}
    (hdist : List.Forall₂ (SemTyInterp.DistLater n) args₁ args₂) :
    SemTyInterp.Dist n (e.mkInterp args₁ cs rty hwf hns) (e.mkInterp args₂ cs rty hwf hns) := by
  refine ⟨by rw [e.mkInterp_resolvedTy, e.mkInterp_resolvedTy], ?_⟩
  rw [e.mkInterp_preds, e.mkInterp_preds]
  refine e.mkPreds_contractive hc ?_ ?_
  · induction hdist with
    | nil => rfl
    | cons h _ ih => simp [h.1, ih]
  · induction hdist with
    | nil => exact .nil
    | cons h _ ih => exact .cons h.2 ih

end SemAdtEntry

/-- Associated-type coherence predicate for a resolved trait reference `resolvedRef` and its
    partial associated-type semantic map `assocSem`.
    Relates `.ty` and `.pointee` (instead of full 11-field `ResolvedTy` metadata), quantifies
    all 9 arguments of `ResolvedTraitRef.Dyn`, and matches `lookupDynAssocWithArgsKey?` from
    `MiniRust/Poly/Syntax.lean` and `MiniRust/Poly/Monomorphize.lean`. -/
def TraitAssocCoherent {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] (pc : ProgCtx T)
    (resolvedRef : MiniRust.Poly.ResolvedTraitRef)
    (assocSem : Nat → Option (SemTyInterp T GF pc)) : Prop :=
  ∀ aid semI, assocSem aid = some semI →
    (∀ tid assocs isCopyClone, resolvedRef = ResolvedTraitRef.Builtin tid assocs isCopyClone →
      ∃ r, List.find? (fun p => p.1 == aid) assocs = some (aid, r) ∧
        semI.resolvedTy.ty = r.ty ∧ semI.resolvedTy.pointee = r.pointee) ∧
    (∀ tid tys cs dynAssocs assocDestructs superPath assocArgKeys assocValKeys nonSelfArgKey?,
      resolvedRef = ResolvedTraitRef.Dyn tid tys cs dynAssocs assocDestructs superPath
        assocArgKeys assocValKeys nonSelfArgKey? →
      ∃ r valKey,
        lookupDynAssocWithArgsKey? ResolvedTy.beqExact dynAssocs assocArgKeys assocValKeys
          tid aid superPath nonSelfArgKey? = some (r, valKey) ∧
        semI.resolvedTy.ty = r.ty ∧ semI.resolvedTy.pointee = r.pointee) ∧
    (∀ implId implTys implConsts implTrs timpl assocPolyTy allowPo fuel
        needSelfTrees needNicheTree r,
      60 ≤ fuel →
      resolvedRef = ResolvedTraitRef.Impl implId implTys implConsts implTrs →
      findTraitImpl? pc.bundle implId = .ok timpl →
      timpl.types.find? (fun p => p.1 == aid) = some (aid, assocPolyTy) →
      MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
        assocPolyTy allowPo fuel needSelfTrees needNicheTree = .ok r →
      semI.resolvedTy.ty = r.ty ∧ semI.resolvedTy.pointee = r.pointee)

/-- Supertrait parent-clause coherence predicate relating `resolvedRef` to each resolved parent
    trait reference `pRef` at clause index `cid`, matching `MiniRust.Poly.resolveTraitRef?`'s
    `ParentClause` projection cases without introducing unsatisfiable constraints across distinct
    syntax sites. -/
def TraitParentCoherent {T : Type} [Target T] (pc : ProgCtx T)
    (resolvedRef : MiniRust.Poly.ResolvedTraitRef)
    (parentRefs : List MiniRust.Poly.ResolvedTraitRef) : Prop :=
  ∀ cid pRef, parentRefs[cid]? = some pRef →
    (∀ implId implTys implConsts implTrs timpl,
      resolvedRef = ResolvedTraitRef.Impl implId implTys implConsts implTrs →
      findTraitImpl? pc.bundle implId = .ok timpl →
      cid < timpl.impliedTraitRefs.length ∧
      (∀ parentId fuel rParent,
        60 ≤ fuel →
        timpl.impliedTraitRefs[cid]? = some parentId →
        MiniRust.Poly.resolveTraitRef? T pc.bundle
          { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
          parentId fuel = .ok rParent →
        pRef = rParent)) ∧
    (∀ baseTid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath
        dynAssocArgKeys dynAssocValKeys nonSelfArgKey?,
      resolvedRef = ResolvedTraitRef.Dyn baseTid dynTys dynConsts dynAssocs dynAssocDestructs
        dynSuperPath dynAssocArgKeys dynAssocValKeys nonSelfArgKey? →
      match pRef with
      | .Dyn _ supTys _ supAssocs supDestructs supPath supArgKeys supValKeys _ =>
        if (match pc.bundle.traits.find? (·.id == baseTid) with
            | some td => (td.impliedSelfClauseIds.map (·.contains cid)).getD false
            | none => false) && (supTys[0]?.map (·.ty) == dynTys[0]?.map (·.ty)) then
          supPath = dynSuperPath ++ [cid] ∧
          supAssocs = dynAssocs ∧
          supDestructs = dynAssocDestructs ∧
          supArgKeys = dynAssocArgKeys ∧
          supValKeys = dynAssocValKeys ∧
          (∀ r0 s0, dynTys[0]? = some r0 → supTys[0]? = some s0 →
            s0.ty = r0.ty ∧ s0.pointee = r0.pointee)
        else
          supPath = dynSuperPath ++ [cid] ∨ supPath = []
      | .Builtin _ [] false | .Impl _ [] [] [] | .NoopDestruct | .UnknownDestruct
      | .UnsupportedDynAssocBound _ => True
      | _ => False) ∧
    ((resolvedRef = ResolvedTraitRef.NoopDestruct ∨
      resolvedRef = ResolvedTraitRef.UnknownDestruct) →
      ∃ tid, pRef = ResolvedTraitRef.Builtin tid [] false) ∧
    (∀ tid0, resolvedRef = ResolvedTraitRef.UnsupportedDynAssocBound tid0 →
      (∃ tid, pRef = ResolvedTraitRef.Builtin tid [] false) ∨
      pRef = ResolvedTraitRef.UnknownDestruct ∨
      (∃ tid, pRef = ResolvedTraitRef.UnsupportedDynAssocBound tid))

mutual
  /-- Indexed semantic trait-clause witness keyed by `resolvedRef` so `parentSpecs_coherent`
      directly constrains the exact list of parent resolved trait references `parentRefs`. -/
  inductive TraitClauseSpecFor (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] (pc : ProgCtx T) :
      MiniRust.Poly.ResolvedTraitRef → Type where
    | mk
      {resolvedRef : MiniRust.Poly.ResolvedTraitRef}
      (refWf : LLBC.Poly.ResolvedTraitRefWf T pc.env.prog resolvedRef)
      (noCycleStubs : LLBC.Poly.TraitRefAllTy (fun r => r.isCycleStub = false) resolvedRef)
      (assocSem : Nat → Option (SemTyInterp T GF pc))
      (assocSem_coherent : TraitAssocCoherent pc resolvedRef assocSem)
      {parentRefs : List MiniRust.Poly.ResolvedTraitRef}
      (parentSpecs : TraitClauseSpecList T GF pc parentRefs)
      (parentSpecs_coherent : TraitParentCoherent pc resolvedRef parentRefs) :
      TraitClauseSpecFor T GF pc resolvedRef

  /-- Heterogeneous list of indexed `TraitClauseSpecFor` witnesses tracked by `parentRefs`. -/
  inductive TraitClauseSpecList (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] (pc : ProgCtx T) :
      List MiniRust.Poly.ResolvedTraitRef → Type where
    | nil : TraitClauseSpecList T GF pc []
    | cons {r : MiniRust.Poly.ResolvedTraitRef} {rs : List MiniRust.Poly.ResolvedTraitRef}
      (head : TraitClauseSpecFor T GF pc r)
      (tail : TraitClauseSpecList T GF pc rs) :
      TraitClauseSpecList T GF pc (r :: rs)
end

/-- Semantic trait-clause witness accompanying a resolved trait reference `resolvedRef`,
    with well-formedness (`refWf`), finalized non-cycle-stub invariant (`noCycleStubs`),
    associated-type semantic interpretations (`assocSem`), and coherent supertrait
    `parentSpecs` for `ParentClause` upcasts. -/
structure TraitClauseSpec (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] (pc : ProgCtx T) : Type where
  resolvedRef : MiniRust.Poly.ResolvedTraitRef
  core : TraitClauseSpecFor T GF pc resolvedRef

namespace TraitClauseSpec

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}

/-- Convert an indexed `TraitClauseSpecList` to a plain list of `TraitClauseSpec`s. -/
def listToSpecs : ∀ {rs : List MiniRust.Poly.ResolvedTraitRef},
    TraitClauseSpecList T GF pc rs → List (TraitClauseSpec T GF pc)
  | _, .nil => []
  | _, .cons h t => ⟨_, h⟩ :: listToSpecs t

theorem map_resolvedRef_listToSpecs : ∀ {rs : List MiniRust.Poly.ResolvedTraitRef}
    (ps : TraitClauseSpecList T GF pc rs),
    (listToSpecs ps).map (·.resolvedRef) = rs
  | _, .nil => rfl
  | _, .cons _ t => congrArg (_ :: ·) (map_resolvedRef_listToSpecs t)

/-- Convert a plain list of `TraitClauseSpec`s to an indexed `TraitClauseSpecList`. -/
def listOfSpecs : (ps : List (TraitClauseSpec T GF pc)) →
    TraitClauseSpecList T GF pc (ps.map (·.resolvedRef))
  | [] => .nil
  | p :: ps => .cons p.core (listOfSpecs ps)

@[simp] theorem listToSpecs_listOfSpecs :
    ∀ (ps : List (TraitClauseSpec T GF pc)), listToSpecs (listOfSpecs ps) = ps
  | [] => rfl
  | ⟨_, _⟩ :: ps => congrArg (_ :: ·) (listToSpecs_listOfSpecs ps)

theorem refWf (s : TraitClauseSpec T GF pc) :
    LLBC.Poly.ResolvedTraitRefWf T pc.env.prog s.resolvedRef := by
  rcases s with ⟨_, ⟨hwf, _, _, _, _, _⟩⟩
  exact hwf

theorem noCycleStubs (s : TraitClauseSpec T GF pc) :
    LLBC.Poly.TraitRefAllTy (fun r => r.isCycleStub = false) s.resolvedRef := by
  rcases s with ⟨_, ⟨_, hns, _, _, _, _⟩⟩
  exact hns

def assocSem (s : TraitClauseSpec T GF pc) : Nat → Option (SemTyInterp T GF pc) :=
  match s.core with
  | .mk _ _ f _ _ _ => f

theorem assocSem_coherent (s : TraitClauseSpec T GF pc) :
    TraitAssocCoherent pc s.resolvedRef s.assocSem := by
  rcases s with ⟨_, ⟨_, _, _, hcoh, _, _⟩⟩
  exact hcoh

def parentSpecs (s : TraitClauseSpec T GF pc) : List (TraitClauseSpec T GF pc) :=
  match s.core with
  | .mk _ _ _ _ ps _ => listToSpecs ps

theorem parentSpecs_coherent (s : TraitClauseSpec T GF pc) :
    TraitParentCoherent pc s.resolvedRef (s.parentSpecs.map (·.resolvedRef)) := by
  rcases s with ⟨_, ⟨_, _, _, _, ps, hpcoh⟩⟩
  simpa [parentSpecs, map_resolvedRef_listToSpecs] using hpcoh

/-- Construct a `TraitClauseSpec` directly from its unpacked fields and parent witnesses. -/
def build (resolvedRef : MiniRust.Poly.ResolvedTraitRef)
    (refWf : LLBC.Poly.ResolvedTraitRefWf T pc.env.prog resolvedRef)
    (noCycleStubs : LLBC.Poly.TraitRefAllTy (fun r => r.isCycleStub = false) resolvedRef)
    (assocSem : Nat → Option (SemTyInterp T GF pc))
    (assocSem_coherent : TraitAssocCoherent pc resolvedRef assocSem)
    (parentSpecs : List (TraitClauseSpec T GF pc))
    (parentSpecs_coherent :
      TraitParentCoherent pc resolvedRef (parentSpecs.map (·.resolvedRef))) :
    TraitClauseSpec T GF pc where
  resolvedRef := resolvedRef
  core := .mk refWf noCycleStubs assocSem assocSem_coherent
    (listOfSpecs parentSpecs) parentSpecs_coherent

@[simp] theorem build_resolvedRef
    (resolvedRef : MiniRust.Poly.ResolvedTraitRef)
    (refWf : LLBC.Poly.ResolvedTraitRefWf T pc.env.prog resolvedRef)
    (noCycleStubs : LLBC.Poly.TraitRefAllTy (fun r => r.isCycleStub = false) resolvedRef)
    (assocSem : Nat → Option (SemTyInterp T GF pc))
    (assocSem_coherent : TraitAssocCoherent pc resolvedRef assocSem)
    (parentSpecs : List (TraitClauseSpec T GF pc))
    (parentSpecs_coherent :
      TraitParentCoherent pc resolvedRef (parentSpecs.map (·.resolvedRef))) :
    (build resolvedRef refWf noCycleStubs assocSem assocSem_coherent
      parentSpecs parentSpecs_coherent).resolvedRef = resolvedRef := rfl

@[simp] theorem build_assocSem
    (resolvedRef : MiniRust.Poly.ResolvedTraitRef)
    (refWf : LLBC.Poly.ResolvedTraitRefWf T pc.env.prog resolvedRef)
    (noCycleStubs : LLBC.Poly.TraitRefAllTy (fun r => r.isCycleStub = false) resolvedRef)
    (assocSem : Nat → Option (SemTyInterp T GF pc))
    (assocSem_coherent : TraitAssocCoherent pc resolvedRef assocSem)
    (parentSpecs : List (TraitClauseSpec T GF pc))
    (parentSpecs_coherent :
      TraitParentCoherent pc resolvedRef (parentSpecs.map (·.resolvedRef))) :
    (build resolvedRef refWf noCycleStubs assocSem assocSem_coherent
      parentSpecs parentSpecs_coherent).assocSem = assocSem := rfl

@[simp] theorem build_parentSpecs
    (resolvedRef : MiniRust.Poly.ResolvedTraitRef)
    (refWf : LLBC.Poly.ResolvedTraitRefWf T pc.env.prog resolvedRef)
    (noCycleStubs : LLBC.Poly.TraitRefAllTy (fun r => r.isCycleStub = false) resolvedRef)
    (assocSem : Nat → Option (SemTyInterp T GF pc))
    (assocSem_coherent : TraitAssocCoherent pc resolvedRef assocSem)
    (parentSpecs : List (TraitClauseSpec T GF pc))
    (parentSpecs_coherent :
      TraitParentCoherent pc resolvedRef (parentSpecs.map (·.resolvedRef))) :
    (build resolvedRef refWf noCycleStubs assocSem assocSem_coherent
      parentSpecs parentSpecs_coherent).parentSpecs = parentSpecs := by
  simp [build, TraitClauseSpec.parentSpecs]

/-- Construct a `TraitClauseSpec` with no associated-type overrides and no parent specs. -/
def ofRef (r : MiniRust.Poly.ResolvedTraitRef)
    (hwf : LLBC.Poly.ResolvedTraitRefWf T pc.env.prog r)
    (hns : LLBC.Poly.TraitRefAllTy (fun ty => ty.isCycleStub = false) r) :
    TraitClauseSpec T GF pc :=
  build r hwf hns (fun _ => none) (fun _ _ h => by cases h) [] (fun _ _ h => by cases h)

/-- Canonical `TraitClauseSpec` for `.NoopDestruct`. -/
def noopDestruct : TraitClauseSpec T GF pc :=
  ofRef .NoopDestruct
    (by simp [LLBC.Poly.ResolvedTraitRefWf, LLBC.Poly.ResolvedTraitRefAll])
    (by simp [LLBC.Poly.TraitRefAllTy])

end TraitClauseSpec

/-- Semantic ADT context mapping `PolyAdtDecl.id` to custom `SemAdtEntry` overrides.
    `none` denotes a transparent structural ADT. -/
structure SemCtx (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] (pc : ProgCtx T) where
  adtEnv : Nat → Option (SemAdtEntry T GF pc)

namespace SemCtx

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF] {pc : ProgCtx T}

/-- Empty semantic ADT context (every ADT treated structurally). -/
def empty : SemCtx T GF pc where
  adtEnv _ := none

/-- Register or override a semantic ADT entry for `declId`. -/
def register (sem : SemCtx T GF pc) (declId : Nat) (entry : SemAdtEntry T GF pc) :
    SemCtx T GF pc where
  adtEnv id := if id == declId then some entry else sem.adtEnv id

end SemCtx

/-- Instantiation context carrying semantic interpretations for type parameters (`tyArgs`),
    const generic arguments (`constArgs`), and trait clause witnesses (`traitArgs`). -/
structure InstCtx (T : Type) [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (sem : SemCtx T GF pc) where
  tyArgs : List (SemTyInterp T GF pc)
  constArgs : List Int
  traitArgs : List (TraitClauseSpec T GF pc)

namespace InstCtx

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {pc : ProgCtx T} {sem : SemCtx T GF pc}

/-- Erase semantic interpretations down to MiniRust's `MonoEnv`. -/
def monoEnv (κ : InstCtx T GF pc sem) : MiniRust.Poly.MonoEnv where
  tyArgs := κ.tyArgs.map (·.resolvedTy)
  constArgs := κ.constArgs
  traitArgs := κ.traitArgs.map (·.resolvedRef)

/-- Well-formedness of `κ.monoEnv` under `pc.env.prog`. -/
theorem monoEnvWf (κ : InstCtx T GF pc sem) :
    LLBC.Poly.MonoEnvWf T pc.env.prog κ.monoEnv := by
  refine LLBC.Poly.MonoEnvWf.of_empty_parents rfl ?_ ?_ (fun _ h => by cases h)
  · intro r hr
    simp only [monoEnv, List.mem_map] at hr
    rcases hr with ⟨I, _, rfl⟩
    exact I.tyWf
  · intro tr htr
    simp only [monoEnv, List.mem_map] at htr
    rcases htr with ⟨s, _, rfl⟩
    exact s.refWf

private theorem traitRefAllTy_to_resolvedTraitRefAll {P : ResolvedTy → Prop} :
    ∀ {tr : ResolvedTraitRef},
      LLBC.Poly.TraitRefAllTy P tr → LLBC.Poly.ResolvedTraitRefAll P tr
  | .Impl _ _ _ _, h => by
    simp only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] at h ⊢
    exact ⟨h.1, fun tr htr => traitRefAllTy_to_resolvedTraitRefAll (h.2 tr htr)⟩
  | .Builtin _ _ _, h => by
    simpa only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] using h
  | .Dyn _ _ _ _ _ _ _ _ _, h => by
    simpa only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] using h
  | .NoopDestruct, _ => by simp only [LLBC.Poly.ResolvedTraitRefAll]
  | .UnknownDestruct, _ => by simp only [LLBC.Poly.ResolvedTraitRefAll]
  | .UnsupportedDynAssocBound _, _ => by simp only [LLBC.Poly.ResolvedTraitRefAll]
termination_by tr => sizeOf tr
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption)
  decreasing_trivial

/-- Every `ResolvedTy` reachable from `κ.monoEnv` is finalized (`isCycleStub = false`),
    packaged in both `LLBC.Poly.EnvNoCycleStubs` and `LLBC.Poly.MonoEnvAll` forms. -/
theorem monoEnv_noCycleStubs (κ : InstCtx T GF pc sem) :
    LLBC.Poly.EnvNoCycleStubs κ.monoEnv ∧
    LLBC.Poly.MonoEnvAll (fun r => r.isCycleStub = false) κ.monoEnv := by
  have hty : ∀ r ∈ κ.monoEnv.tyArgs, r.isCycleStub = false := by
    intro r hr
    simp only [monoEnv, List.mem_map] at hr
    rcases hr with ⟨I, _, rfl⟩
    exact I.isCycleStub_false
  have htr : ∀ tr ∈ κ.monoEnv.traitArgs,
      LLBC.Poly.TraitRefAllTy (fun r => r.isCycleStub = false) tr := by
    intro tr htr
    simp only [monoEnv, List.mem_map] at htr
    rcases htr with ⟨s, _, rfl⟩
    exact s.noCycleStubs
  exact ⟨LLBC.Poly.EnvNoCycleStubs.of_empty_parents rfl hty htr (fun _ h => by cases h),
    LLBC.Poly.MonoEnvAll.of_empty_parents rfl hty
      (fun tr h => traitRefAllTy_to_resolvedTraitRefAll (htr tr h)) (fun _ h => by cases h)⟩

private theorem mem_of_mapM_ok {ε α β : Type} {f : α → Except ε β} {xs : List α} {ys : List β}
    (h : xs.mapM f = .ok ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok y := by
  induction xs generalizing ys with
  | nil =>
    simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h
    cases hy
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Except.bind, Pure.pure, Except.pure] at h
    cases hfx : f x with
    | error _ => simp [hfx] at h
    | ok y0 =>
      simp only [hfx] at h
      cases hxs : xs.mapM f with
      | error _ => simp [hxs] at h
      | ok ys0 =>
        simp only [hxs, Except.ok.injEq] at h
        subst h
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact ⟨x, List.mem_cons_self, hfx⟩
        · obtain ⟨x', hx', hfx'⟩ := ih hxs hmem
          exact ⟨x', List.mem_cons_of_mem _ hx', hfx'⟩

/-- Empty instantiation context. -/
def empty : InstCtx T GF pc sem where
  tyArgs := []
  constArgs := []
  traitArgs := []

/-- Replace the instantiation arguments of `κ` (used at function calls / ADT instantiation). -/
def instantiate (_κ : InstCtx T GF pc sem) (tyArgs' : List (SemTyInterp T GF pc))
    (constArgs' : List Int) (traitArgs' : List (TraitClauseSpec T GF pc)) :
    InstCtx T GF pc sem where
  tyArgs := tyArgs'
  constArgs := constArgs'
  traitArgs := traitArgs'

/-- Resolve a polymorphic type ID under `κ.monoEnv`. -/
def resolvePoly? (κ : InstCtx T GF pc sem) (pty : PolyTyId)
    (allowPo : Bool := false) (fuel : Nat := 64) : Except String ResolvedTy :=
  MiniRust.Poly.resolvePoly? T pc.bundle κ.monoEnv pty allowPo fuel

/-- Resolve a polymorphic pointee info under `κ.monoEnv`. -/
def resolvePointee? (κ : InstCtx T GF pc sem) (pty : PolyTyId)
    (fuel : Nat := 64) : Except String PointeeInfo :=
  MiniRust.Poly.resolvePointee? T pc.bundle κ.monoEnv pty fuel

/-- Resolve a trait reference ID under `κ.monoEnv`. -/
def resolveTraitRef? (κ : InstCtx T GF pc sem) (id : TraitRefId)
    (fuel : Nat := 64) : Except String ResolvedTraitRef :=
  MiniRust.Poly.resolveTraitRef? T pc.bundle κ.monoEnv id fuel

theorem resolvePoly?_wf (κ : InstCtx T GF pc sem) {pty : PolyTyId} {allowPo : Bool}
    {fuel : Nat} {r : ResolvedTy}
    (h : κ.resolvePoly? pty allowPo fuel = Except.ok r) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog r :=
  LLBC.Poly.resolvePoly?_wf pc.oracleValid pc.polyTysWf κ.monoEnvWf h

theorem resolvePoly?_ty_wf (κ : InstCtx T GF pc sem) {pty : PolyTyId} {allowPo : Bool}
    {fuel : Nat} {r : ResolvedTy}
    (h : κ.resolvePoly? pty allowPo fuel = Except.ok r) :
    r.ty.Wf T pc.env.prog :=
  (κ.resolvePoly?_wf h).ty_wf

theorem resolvePoly?_layout (κ : InstCtx T GF pc sem) {pty : PolyTyId} {allowPo : Bool}
    {fuel : Nat} {r : ResolvedTy}
    (h : κ.resolvePoly? pty allowPo fuel = Except.ok r) :
    r.ty.layout? T = some r.pointee.layout :=
  (κ.resolvePoly?_wf h).layout_eq

theorem resolvePoly?_pointee_wf (κ : InstCtx T GF pc sem) {pty : PolyTyId} {allowPo : Bool}
    {fuel : Nat} {r : ResolvedTy}
    (h : κ.resolvePoly? pty allowPo fuel = Except.ok r) :
    r.pointee.checkWf T pc.env.prog = Except.ok () :=
  (κ.resolvePoly?_wf h).pointee_wf

theorem resolvePointee?_wf (κ : InstCtx T GF pc sem) {pty : PolyTyId}
    {fuel : Nat} {pi : PointeeInfo}
    (h : κ.resolvePointee? pty fuel = Except.ok pi) :
    pi.checkWf T pc.env.prog = Except.ok () ∧
      ∃ ty : Ty, ty.Wf T pc.env.prog ∧ ty.layout? T = some pi.layout :=
  LLBC.Poly.resolvePointee?_wf pc.oracleValid pc.polyTysWf κ.monoEnvWf h

theorem resolveTraitRef?_wf (κ : InstCtx T GF pc sem) {id : TraitRefId}
    {fuel : Nat} {tr : ResolvedTraitRef}
    (h : κ.resolveTraitRef? id fuel = Except.ok tr) :
    LLBC.Poly.ResolvedTraitRefWf T pc.env.prog tr :=
  LLBC.Poly.resolveTraitRef?_wf pc.oracleValid pc.polyTysWf κ.monoEnvWf h

theorem resolvePoly?_isCycleStub_false (κ : InstCtx T GF pc sem) {pty : PolyTyId}
    {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (h : κ.resolvePoly? pty allowPo fuel = Except.ok r) :
    r.isCycleStub = false :=
  LLBC.Poly.resolvePoly?_isCycleStub_false pc.noCycleStubs κ.monoEnv_noCycleStubs.2 h

theorem resolveTraitRef?_noCycleStubs (κ : InstCtx T GF pc sem) {id : TraitRefId}
    {fuel : Nat} {tr : ResolvedTraitRef}
    (h : κ.resolveTraitRef? id fuel = Except.ok tr) :
    LLBC.Poly.TraitRefAllTy (fun r => r.isCycleStub = false) tr :=
  LLBC.Poly.resolveTraitRef?_noCycleStubs T pc.bundle pc.noCycleStubs κ.monoEnv κ.monoEnv_noCycleStubs.1
    id fuel tr h

theorem resolvePoly?_struct_inv (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl} {fields : List PolyTyId}
    {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? pc.bundle id = Except.ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? pc.bundle declId = Except.ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Struct fields)
    (hres : κ.resolvePoly? id false (fuel + 1) = Except.ok r) :
    ∃ (rTys : List ResolvedTy) (mConsts : List Int) (rTraits : List ResolvedTraitRef)
      (rFields : List ResolvedTy) (sizedFields : List (Offset × Ty))
      (head : TupleHeadLayout) (unsizedField : Option Ty),
      let adtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
      LLBC.Poly.MonoEnvWf T pc.env.prog adtEnv ∧
      fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures adtEnv) = Except.ok rFields ∧
      r.ty = .Tuple sizedFields head unsizedField ∧
      r.ty.Wf T pc.env.prog ∧
      r.ty.layout? T = some r.pointee.layout ∧
      r.pointee.checkWf T pc.env.prog = Except.ok () ∧
      (unsizedField = none →
        sizedFields.length = rFields.length ∧
        ∀ i (hi : i < rFields.length) (hs : i < sizedFields.length),
          (sizedFields[i]'hs).2 = (rFields[i]'hi).ty) ∧
      (∀ uf, unsizedField = some uf →
        ∃ hlt : sizedFields.length < rFields.length,
          sizedFields.length + 1 = rFields.length ∧
          (∀ i (hi : i < sizedFields.length),
            sizedFields[i].2 = (rFields[i]'(by omega)).ty) ∧
          uf = (rFields[sizedFields.length]'hlt).ty) ∧
      ((∀ p, adt.repr.alignModif ≠ some (.Pack p)) →
        ∀ off fty fsz fal, (off, fty) ∈ sizedFields →
          fty.layout? T = some (.Sized fsz fal) →
          fal ≤ head.align ∧ fal.bytes ∣ off.bytes) ∧
      r.pointee.inhabited = rFields.all (·.pointee.inhabited) ∧
      ((adt.isUnsafeCell || adt.isUnsafePinned) = true → r.pointee.freeze = false ∧
        normalizeUnsafeCells r.pointee.unsafe_cells = allNormCellsForLayout r.pointee.layout) ∧
      ((adt.isUnsafeCell || adt.isUnsafePinned) = false → r.pointee.freeze = rFields.all (·.pointee.freeze)) ∧
      ((adt.isUnsafeCell || adt.isUnsafePinned) = false → unsizedField = none →
        ∃ cells, r.pointee.unsafe_cells = .Sized cells ∧
          normalizeCells cells = normalizeCells (expectedTupleHeadCells sizedFields rFields)) ∧
      ((adt.isUnsafeCell || adt.isUnsafePinned) = false → ∀ uf, unsizedField = some uf →
        ∃ (hlt : sizedFields.length < rFields.length), ∃ headCells tailCells,
          r.pointee.unsafe_cells = .Tuple headCells tailCells ∧
          normalizeCells headCells = normalizeCells (expectedTupleHeadCells sizedFields (rFields.take sizedFields.length)) ∧
          normalizeUnsafeCells tailCells = normalizeUnsafeCells (rFields[sizedFields.length]'hlt).pointee.unsafe_cells) ∧
      (adt.isPhantomPinned = true → r.pointee.unpin = false) ∧
      cArgs.mapM (fun c => resolveConstInt? T pc.bundle κ.monoEnv c fuel) = .ok mConsts ∧
      (∀ x ∈ rTys, x.isCycleStub = false) ∧
      ∃ (rCallerTys : List ResolvedTy) (rCallerTraits : List ResolvedTraitRef),
        tArgs.zipIdx.mapM (fun (p : PolyTyId × Nat) =>
          MiniRust.Poly.resolvePoly? T pc.bundle κ.monoEnv p.1 (!adtUsesTypeVarByValue pc.bundle adt p.2) fuel
            (pc.bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue pc.bundle adt p.2 (includeZeroArray := true)) true) = .ok rCallerTys ∧
        (∀ rc ∈ rCallerTys, rc.isCycleStub = false) ∧
        rTys.length = rCallerTys.length ∧
        rTys.map (·.ty) = rCallerTys.map (·.ty) ∧
        rTys.map (·.pointee) = rCallerTys.map (·.pointee) ∧
        rTys.map (·.isPointeeOnly) = rCallerTys.map (·.isPointeeOnly) ∧
        rTys.map (·.nicheTree) = rCallerTys.map (·.nicheTree) ∧
        trArgs.mapM (fun trId => Prod.fst <$> MiniRust.Poly.resolveTraitRefWithParents? T pc.bundle κ.monoEnv trId fuel) = .ok rCallerTraits ∧
        rTraits.length = rCallerTraits.length ∧
        ResolvedTraitRef.destructCompatList rTraits rCallerTraits = true ∧
        (∀ fid r₁ r₂, fid ∈ fields →
          MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures adtEnv fid false 64 = .ok r₁ →
          MiniRust.Poly.resolvePoly? T pc.bundle
            { tyArgs := rCallerTys, constArgs := mConsts, traitArgs := rCallerTraits } fid false 64 = .ok r₂ →
          r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) := by
  obtain ⟨rTys, mConsts, rTraits, rFields, sizedFields, head, unsizedField,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    hc, hns, rCT, rCTr, htMap, hlen, hty, hpt, hpo, hnt, htrMap, htrLen, hdc, hcongr⟩ :=
    LLBC.Poly.resolvePoly?_struct_inv pc.oracleValid pc.polyTysWf κ.monoEnvWf
      hget hadt hnotBox hkind (pc.oracleExact declId) hres
  have hrc : ∀ rc ∈ rCT, rc.isCycleStub = false := fun rc hmem => by
    obtain ⟨p, _, hp⟩ := mem_of_mapM_ok htMap hmem
    exact LLBC.Poly.resolvePoly?_isCycleStub_false pc.noCycleStubs κ.monoEnv_noCycleStubs.2 hp
  exact ⟨rTys, mConsts, rTraits, rFields, sizedFields, head, unsizedField,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    hc, hns, rCT, rCTr, htMap, hrc, hlen, hty, hpt, hpo, hnt, htrMap, htrLen, hdc, hcongr hrc⟩

theorem resolvePoly?_union_inv (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl} {fields : List PolyTyId}
    {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? pc.bundle id = Except.ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? pc.bundle declId = Except.ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Union fields)
    (hres : κ.resolvePoly? id false (fuel + 1) = Except.ok r) :
    ∃ (rTys : List ResolvedTy) (mConsts : List Int) (rTraits : List ResolvedTraitRef)
      (rFields : List ResolvedTy) (uFields : List (Size × Ty))
      (chunks : List (Offset × Size)) (size : Size) (align : Align),
      let adtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
      LLBC.Poly.MonoEnvWf T pc.env.prog adtEnv ∧
      fields.mapM (MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures adtEnv) = Except.ok rFields ∧
      r.ty = .Union uFields chunks size align ∧
      r.ty.Wf T pc.env.prog ∧
      r.ty.layout? T = some r.pointee.layout ∧
      r.pointee.layout = .Sized size align ∧
      r.pointee.checkWf T pc.env.prog = Except.ok () ∧
      uFields.length = rFields.length ∧
      (∀ i (hi : i < rFields.length) (hu : i < uFields.length),
        (uFields[i]'hu).1 = Size.ZERO ∧ (uFields[i]'hu).2 = (rFields[i]'hi).ty) ∧
      r.pointee.inhabited = true ∧
      r.pointee.freeze = rFields.all (·.pointee.freeze) ∧
      (∃ cells, r.pointee.unsafe_cells = .Sized cells ∧
        normalizeCells cells = normalizeCells (expectedUnionCells rFields size)) ∧
      (adt.isPhantomPinned = true → r.pointee.unpin = false) ∧
      cArgs.mapM (fun c => resolveConstInt? T pc.bundle κ.monoEnv c fuel) = .ok mConsts ∧
      (∀ x ∈ rTys, x.isCycleStub = false) ∧
      ∃ (rCallerTys : List ResolvedTy) (rCallerTraits : List ResolvedTraitRef),
        tArgs.zipIdx.mapM (fun (p : PolyTyId × Nat) =>
          MiniRust.Poly.resolvePoly? T pc.bundle κ.monoEnv p.1 (!adtUsesTypeVarByValue pc.bundle adt p.2) fuel
            (pc.bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue pc.bundle adt p.2 (includeZeroArray := true)) true) = .ok rCallerTys ∧
        (∀ rc ∈ rCallerTys, rc.isCycleStub = false) ∧
        rTys.length = rCallerTys.length ∧
        rTys.map (·.ty) = rCallerTys.map (·.ty) ∧
        rTys.map (·.pointee) = rCallerTys.map (·.pointee) ∧
        rTys.map (·.isPointeeOnly) = rCallerTys.map (·.isPointeeOnly) ∧
        rTys.map (·.nicheTree) = rCallerTys.map (·.nicheTree) ∧
        trArgs.mapM (fun trId => Prod.fst <$> MiniRust.Poly.resolveTraitRefWithParents? T pc.bundle κ.monoEnv trId fuel) = .ok rCallerTraits ∧
        rTraits.length = rCallerTraits.length ∧
        ResolvedTraitRef.destructCompatList rTraits rCallerTraits = true ∧
        (∀ fid r₁ r₂, fid ∈ fields →
          MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures adtEnv fid false 64 = .ok r₁ →
          MiniRust.Poly.resolvePoly? T pc.bundle
            { tyArgs := rCallerTys, constArgs := mConsts, traitArgs := rCallerTraits } fid false 64 = .ok r₂ →
          r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) := by
  obtain ⟨rTys, mConsts, rTraits, rFields, uFields, chunks, size, align,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    hc, hns, rCT, rCTr, htMap, hlen, hty, hpt, hpo, hnt, htrMap, htrLen, hdc, hcongr⟩ :=
    LLBC.Poly.resolvePoly?_union_inv pc.oracleValid pc.polyTysWf κ.monoEnvWf
      hget hadt hnotBox hkind (pc.oracleExact declId) hres
  have hrc : ∀ rc ∈ rCT, rc.isCycleStub = false := fun rc hmem => by
    obtain ⟨p, _, hp⟩ := mem_of_mapM_ok htMap hmem
    exact LLBC.Poly.resolvePoly?_isCycleStub_false pc.noCycleStubs κ.monoEnv_noCycleStubs.2 hp
  exact ⟨rTys, mConsts, rTraits, rFields, uFields, chunks, size, align,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    hc, hns, rCT, rCTr, htMap, hrc, hlen, hty, hpt, hpo, hnt, htrMap, htrLen, hdc, hcongr hrc⟩

theorem resolvePoly?_enum_inv (κ : InstCtx T GF pc sem)
    {id : PolyTyId} {declId : Nat} {tArgs : List PolyTyId} {cArgs : List PolyConst}
    {trArgs : List TraitRefId} {adt : PolyAdtDecl}
    {variants : List (String × Int × List PolyTyId)} {fuel : Nat} {r : ResolvedTy}
    (hget : getPolyTy? pc.bundle id = Except.ok (.Adt declId tArgs cArgs trArgs))
    (hadt : findAdt? pc.bundle declId = Except.ok adt)
    (hnotBox : adt.isBox = false)
    (hkind : adt.kind = .Enum variants)
    (hres : κ.resolvePoly? id false (fuel + 1) = Except.ok r) :
    ∃ (rTys : List ResolvedTy) (mConsts : List Int) (rTraits : List ResolvedTraitRef)
      (rVariants : List (Int × List ResolvedTy))
      (vmap : SpecMap Int Variant) (discTy : IntType) (disc : Discriminator)
      (size : Size) (align : Align),
      let adtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
      LLBC.Poly.MonoEnvWf T pc.env.prog adtEnv ∧
      variants.mapM (fun (_, disc, fs) => do
        let rFs ← fs.mapM (MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures adtEnv)
        pure (disc, rFs)) = Except.ok rVariants ∧
      r.ty = .Enum vmap discTy disc size align ∧
      r.ty.Wf T pc.env.prog ∧
      r.ty.layout? T = some r.pointee.layout ∧
      r.pointee.layout = .Sized size align ∧
      r.pointee.checkWf T pc.env.prog = Except.ok () ∧
      vmap.entries.length = rVariants.length ∧
      (∀ d rFs, (d, rFs) ∈ rVariants →
        ∃ var vSized vHead,
          vmap.get d = some var ∧
          var.ty = .Tuple vSized vHead none ∧
          vHead.«end» = size ∧ vHead.align = align ∧
          vSized.length = rFs.length ∧
          (∀ i (hi : i < rFs.length) (hs : i < vSized.length), (vSized[i]'hs).2 = (rFs[i]'hi).ty) ∧
          (∀ off fty fsz fal, (off, fty) ∈ vSized →
            fty.layout? T = some (.Sized fsz fal) →
            fal ≤ align ∧ fal.bytes ∣ off.bytes)) ∧
      r.pointee.inhabited = rVariants.any (fun (_, fs) => fs.all (·.pointee.inhabited)) ∧
      r.pointee.freeze = rVariants.all (fun (_, fs) => fs.all (·.pointee.freeze)) ∧
      (∃ cells, r.pointee.unsafe_cells = .Sized cells ∧
        normalizeCells cells = normalizeCells (expectedEnumCells vmap disc rVariants size)) ∧
      (adt.isPhantomPinned = true → r.pointee.unpin = false) ∧
      cArgs.mapM (fun c => resolveConstInt? T pc.bundle κ.monoEnv c fuel) = .ok mConsts ∧
      (∀ x ∈ rTys, x.isCycleStub = false) ∧
      ∃ (rCallerTys : List ResolvedTy) (rCallerTraits : List ResolvedTraitRef),
        tArgs.zipIdx.mapM (fun (p : PolyTyId × Nat) =>
          MiniRust.Poly.resolvePoly? T pc.bundle κ.monoEnv p.1 (!adtUsesTypeVarByValue pc.bundle adt p.2) fuel
            (pc.bundle.hasPointeeOnly &&
              adtUsesTypeVarByValue pc.bundle adt p.2 (includeZeroArray := true)) true) = .ok rCallerTys ∧
        (∀ rc ∈ rCallerTys, rc.isCycleStub = false) ∧
        rTys.length = rCallerTys.length ∧
        rTys.map (·.ty) = rCallerTys.map (·.ty) ∧
        rTys.map (·.pointee) = rCallerTys.map (·.pointee) ∧
        rTys.map (·.isPointeeOnly) = rCallerTys.map (·.isPointeeOnly) ∧
        rTys.map (·.nicheTree) = rCallerTys.map (·.nicheTree) ∧
        trArgs.mapM (fun trId => Prod.fst <$> MiniRust.Poly.resolveTraitRefWithParents? T pc.bundle κ.monoEnv trId fuel) = .ok rCallerTraits ∧
        rTraits.length = rCallerTraits.length ∧
        ResolvedTraitRef.destructCompatList rTraits rCallerTraits = true ∧
        (∀ vn vd fs fid r₁ r₂, (vn, vd, fs) ∈ variants → fid ∈ fs →
          MiniRust.Poly.resolvePoly? T pc.bundle.withFreshClosures adtEnv fid false 64 = .ok r₁ →
          MiniRust.Poly.resolvePoly? T pc.bundle
            { tyArgs := rCallerTys, constArgs := mConsts, traitArgs := rCallerTraits } fid false 64 = .ok r₂ →
          r₁.ty = r₂.ty ∧ r₁.pointee = r₂.pointee) := by
  obtain ⟨rTys, mConsts, rTraits, rVariants, vmap, discTy, disc, size, align,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    hc, hns, rCT, rCTr, htMap, hlen, hty, hpt, hpo, hnt, htrMap, htrLen, hdc, hcongr⟩ :=
    LLBC.Poly.resolvePoly?_enum_inv pc.oracleValid pc.polyTysWf κ.monoEnvWf
      hget hadt hnotBox hkind (pc.oracleExact declId) hres
  have hrc : ∀ rc ∈ rCT, rc.isCycleStub = false := fun rc hmem => by
    obtain ⟨p, _, hp⟩ := mem_of_mapM_ok htMap hmem
    exact LLBC.Poly.resolvePoly?_isCycleStub_false pc.noCycleStubs κ.monoEnv_noCycleStubs.2 hp
  exact ⟨rTys, mConsts, rTraits, rVariants, vmap, discTy, disc, size, align,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    hc, hns, rCT, rCTr, htMap, hrc, hlen, hty, hpt, hpo, hnt, htrMap, htrLen, hdc, hcongr hrc⟩

end InstCtx

end OpenAdtsAndCtx

/-! ## Section 4: Primitive `SemTyInterp` Smoke Builders -/

section PrimSemTyInterp

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]

/-- Generic builder for pure, deep-freeze, copyable primitive types (`Bool`, `Int`, `()`/`FnDef`)
    parametrized by a pure relation `P : LLBCVal → MrValue → Prop`. -/
def mkPrimSemTyInterp (pc : ProgCtx T) (rty : ResolvedTy)
    (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
    (hns : rty.isCycleStub = false)
    (P : LLBCVal → MrValue → Prop)
    (hValid : ∀ {v mv}, P v mv → ⊢@{IProp GF} val_valid T pc.env mv rty.ty)
    (hShare : ∀ {v mv}, P v mv → ShareRel v v) :
    SemTyInterp T GF pc where
  resolvedTy := rty
  tyWf := hwf
  isCycleStub_false := hns
  concretizes v mv := iprop(⌜P v mv⌝)
  ownNoAddr _ v := iprop(⌜∃ mv, P v mv⌝)
  ownPlace _ p v :=
    match v with
    | .bot => live_place_pts_uninit T pc.env p (.own 1) rty.ty
    | .loanMut ℓ => (ℓ ↦addr p)
    | .loanShr ℓ _ => (ℓ ↦addr p)
    | _ =>
      if v.hasOuterLoan then iprop(⌜False⌝)
      else iprop(∃ mv, live_place_pts T pc.env p (.own 1) mv rty.ty ∗ ⌜P v mv⌝ ∗ ⌜∃ mv', P v mv'⌝)
  shrPlace _ q p v :=
    if v.hasOuterLoan then iprop(⌜False⌝)
    else match v with
    | .bot => iprop(⌜False⌝)
    | _ => iprop(∃ mv, live_place_pts T pc.env p (.own q) mv rty.ty ∗ ⌜P v mv⌝ ∗ ⌜∃ mv', P v mv'⌝)
  unshareMask _ := ∅
  unshareMask_sub _ := LawfulSet.empty_subset
  shareSteps _ := 0
  unshareSteps _ := 0
  concretizes_persistent _ _ := inferInstance
  concretizes_valid v mv := by
    iintro %hp
    iapply hValid hp
  ownPlace_bot _ _ _ := BIBase.BiEntails.rfl
  ownPlace_loanMut _ _ _ := BIBase.BiEntails.rfl
  ownPlace_loanShr _ _ _ _ := BIBase.BiEntails.rfl
  ownPlace_iff_ownVal _γt _p v _hsized hno hbot _huc _hadt := by
    cases v with
    | bot => simp at hbot
    | loanMut ℓ => simp at hno
    | loanShr ℓ snap => simp at hno
    | _ => simp [hno]
  shrPlace_fractional γt p v := by
    constructor
    intro q₁ q₂
    by_cases hno : v.hasOuterLoan = true
    · simp only [hno, ↓reduceIte]
      isplit
      · iintro %h; cases h
      · iintro ⟨%h, _⟩; ipureintro; exact h
    · have hno' : v.hasOuterLoan = false := Bool.eq_false_iff.mpr hno
      cases v with
      | bot =>
        simp only [hno', Bool.false_eq_true, ↓reduceIte]
        isplit
        · iintro %h; cases h
        · iintro ⟨%h, _⟩; ipureintro; exact h
      | _ =>
        simp only [hno', Bool.false_eq_true, ↓reduceIte]
        isplit
        · iintro ⟨%mv, Hpts, %hp, %hex⟩
          ihave ⟨Hp1, Hp2⟩ := (live_place_pts_split_iff pc.env p q₁ q₂ mv rty.ty).mp $$ Hpts
          isplitl [Hp1]
          · iexists mv; isplitl [Hp1]; · iexact Hp1
            isplitr <;> ipureintro <;> assumption
          · iexists mv; isplitl [Hp2]; · iexact Hp2
            isplitr <;> ipureintro <;> assumption
        · iintro ⟨⟨%mv₁, Hp1, %hp1, %hex1⟩, ⟨%mv₂, Hp2, %hp2, %hex2⟩⟩
          ihave %heq := live_place_pts_agree pc.env p (.own q₁) (.own q₂) mv₁ mv₂ rty.ty $$ Hp1 Hp2
          subst heq
          iexists mv₁
          isplitl [Hp1 Hp2]
          · iapply (live_place_pts_split_iff pc.env p q₁ q₂ mv₁ rty.ty).mpr
            iframe Hp1 Hp2
          · isplitr <;> ipureintro <;> assumption
  share_keyed γt p v E F hno hbot := by
    have houter : v.hasOuterLoan = false := LLBCVal.hasOuterLoan_eq_false_of_hasNoLoans hno
    cases v with
    | bot => simp at hbot
    | loanMut ℓ => simp at hno
    | loanShr ℓ snap => simp at hno
    | _ =>
      simp only [houter, Bool.false_eq_true, ↓reduceIte, step_fupdN]
      iintro ⟨⟨%mv, Hpts, %hp, %hex⟩, Hpool⟩
      imodintro
      iexists _
      isplitr
      · ipureintro; exact hShare hp
      · isplitr [Hpool]
        · simp only [houter, Bool.false_eq_true, ↓reduceIte]
          iexists mv
          isplitl [Hpts]; · iexact Hpts
          isplitr <;> ipureintro <;> assumption
        · iexact Hpool
  unshare_keyed γt p v_sh E F _ := by
    by_cases hno : v_sh.hasOuterLoan = true
    · simp only [hno, ↓reduceIte, step_fupdN]
      iintro ⟨%hbad, _⟩
      cases hbad
    · have hno' : v_sh.hasOuterLoan = false := Bool.eq_false_iff.mpr hno
      simp only [hno', Bool.false_eq_true, ↓reduceIte, step_fupdN]
      by_cases hbot : v_sh = .bot
      · subst hbot
        iintro ⟨%hbad, _⟩
        cases hbad
      · cases v_sh with
        | bot => exact absurd rfl hbot
        | loanMut ℓ => simp at hno'
        | loanShr ℓ snap => simp at hno'
        | _ =>
          iintro ⟨⟨%mv, Hpts, %hp, %hex⟩, Hpool⟩
          imodintro
          iexists _
          isplitr
          · ipureintro; exact hShare hp
          · isplitr [Hpool]
            · simp only [hno', Bool.false_eq_true, ↓reduceIte]
              iexists mv
              isplitl [Hpts]; · iexact Hpts
              isplitr <;> ipureintro <;> assumption
            · iexact Hpool

theorem mkPrimSemTyInterp_send (pc : ProgCtx T) (rty : ResolvedTy)
    (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
    (hns : rty.isCycleStub = false)
    (P : LLBCVal → MrValue → Prop)
    (hValid : ∀ {v mv}, P v mv → ⊢@{IProp GF} val_valid T pc.env mv rty.ty)
    (hShare : ∀ {v mv}, P v mv → ShareRel v v) :
    IsSemSend (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare) :=
  ⟨fun _ _ _ _ => BIBase.Entails.rfl, fun _ _ _ => BIBase.Entails.rfl⟩

theorem mkPrimSemTyInterp_sync (pc : ProgCtx T) (rty : ResolvedTy)
    (hwf : LLBC.Poly.ResolvedTyWf T pc.env.prog rty)
    (hns : rty.isCycleStub = false)
    (P : LLBCVal → MrValue → Prop)
    (hValid : ∀ {v mv}, P v mv → ⊢@{IProp GF} val_valid T pc.env mv rty.ty)
    (hShare : ∀ {v mv}, P v mv → ShareRel v v) :
    IsSemSync (mkPrimSemTyInterp (GF := GF) pc rty hwf hns P hValid hShare) :=
  fun _ _ _ _ _ => BIBase.Entails.rfl

/-- Canonical `ResolvedTy` for `bool`. -/
def boolResolvedTy : ResolvedTy where
  ty := .Bool
  pointee := {
    layout := .Sized (Size.fromBytesConst 1) Align.ONE
    inhabited := true
    unsafe_cells := .Sized []
    freeze := true
    unpin := true
  }
  nominalKey := .bool

/-- Canonical `ResolvedTy` for `()`. -/
def unitResolvedTy : ResolvedTy where
  ty := MiniRust.Poly.unitTy
  pointee := {
    layout := .Sized Size.ZERO Align.ONE
    inhabited := true
    unsafe_cells := .Sized []
    freeze := true
    unpin := true
  }

/-- Canonical `ResolvedTy` for an integer type `it` given its alignment `al`. -/
def intResolvedTy (it : IntType) (al : Align) : ResolvedTy where
  ty := .Int it
  pointee := {
    layout := .Sized it.size al
    inhabited := true
    unsafe_cells := .Sized []
    freeze := true
    unpin := true
  }
  nominalKey := .int it

private theorem pow2_of_and_sub_one (n : Nat) (hpos : 0 < n) (hand : n &&& (n - 1) = 0) :
    n = 2 ^ n.log2 := by
  rcases Nat.eq_zero_or_pos (n % 2) with heven | hodd
  · have hm2_pos : 0 < n / 2 := by omega
    have hland2 : (n / 2) &&& (n / 2 - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hbit := congrArg (fun x => x.testBit (i + 1)) hand
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hbit
      rw [show (n - 1) / 2 = n / 2 - 1 by omega] at hbit
      simpa [Nat.testBit_and, Nat.zero_testBit] using hbit
    have ih2 := pow2_of_and_sub_one (n / 2) hm2_pos hland2
    have hlog : n.log2 = (n / 2).log2 + 1 := by
      rw [Nat.log2_def]
      have hge2 : n ≥ 2 := by omega
      simp [hge2]
    rw [hlog, Nat.pow_succ, Nat.mul_comm, ← ih2]
    omega
  · have hq0 : n / 2 = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hbit := congrArg (fun x => x.testBit (i + 1)) hand
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hbit
      rw [show (n - 1) / 2 = n / 2 by omega] at hbit
      simpa using hbit
    have hm1 : n = 1 := by omega
    subst hm1
    simp
termination_by n

private theorem intType_align?_spec {it : IntType} {al : Align}
    (hal : it.align? T = some al) :
    SpecInt.isPowerOfTwo it.size.bytes = true ∧ it.size.bytes % al.bytes = 0 := by
  unfold IntType.align? at hal
  cases hab : Align.fromBytes it.size.bytes with
  | none => simp [hab] at hal
  | some natAl =>
    simp only [hab, Option.some.injEq] at hal
    subst hal
    unfold Align.fromBytes at hab
    cases hpow : SpecInt.isPowerOfTwo it.size.bytes with
    | false => simp [hpow] at hab
    | true =>
      simp only [hpow, ↓reduceIte, Option.some.injEq] at hab
      refine ⟨rfl, ?_⟩
      have hpow' := hpow
      unfold SpecInt.isPowerOfTwo at hpow'
      have hnotle : ¬ it.size.bytes ≤ 0 := fun hle => by simp [hle] at hpow'
      simp only [hnotle, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpow'
      have h2 := pow2_of_and_sub_one it.size.bytes.toNat hpow'.1 hpow'.2
      have hlog : natAl.log2 = it.size.bytes.toNat.log2 := (congrArg Align.log2 hab).symm
      have hle_log : (min natAl (Target.intMaxAlign T)).log2 ≤ it.size.bytes.toNat.log2 := by
        rw [← hlog]
        change (if natAl ≤ Target.intMaxAlign T then natAl else Target.intMaxAlign T).log2 ≤ natAl.log2
        split
        · exact Nat.le_refl _
        · rename_i hnot
          exact Nat.le_of_lt (Nat.lt_of_not_ge hnot)
      have hdvd : 2 ^ (min natAl (Target.intMaxAlign T)).log2 ∣ it.size.bytes.toNat := by
        rw [h2]
        exact Nat.pow_dvd_pow 2 hle_log
      have hbytes : it.size.bytes = Int.ofNat it.size.bytes.toNat := by
        cases it.size; rfl
      have halbytes : (min natAl (Target.intMaxAlign T)).bytes =
          Int.ofNat (2 ^ (min natAl (Target.intMaxAlign T)).log2) := rfl
      rw [hbytes, halbytes]
      exact Int.emod_eq_zero_of_dvd (Int.ofNat_dvd.mpr hdvd)

private theorem checkCells_nil_ok (bound : Size) :
    UnsafeCellStrategy.checkCells [] bound = .ok () := by
  have hle : Size.ZERO ≤ bound := by cases bound with | mk r => exact Nat.zero_le r
  simp only [UnsafeCellStrategy.checkCells, List.forIn_nil, bind, Except.bind,
    Pure.pure, Except.pure, ensureWfPure, hle]
  rfl

/-- Derived well-formedness of `boolResolvedTy` from `pc.polyTysWf.target_wf`. -/
theorem boolResolvedTy_wf (pc : ProgCtx T) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog boolResolvedTy := by
  have htwf := pc.polyTysWf.target_wf
  unfold LLBC.Poly.TargetBasicWf at htwf
  simp only [Bool.and_eq_true] at htwf
  have hsz1 : Target.validSize T (Size.fromBytesConst 1) = true := htwf.1.1.1.1.2
  have hwf : Ty.checkWf T pc.env.prog .Bool = .ok () := by
    simp only [Ty.checkWf]
    show (do
      let some layout := Ty.layout? T .Bool | throwWf "Type: invalid layout"
      layout.checkWf T pc.env.prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == Ty.metaKind .Bool)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    simp only [Ty.layout?, Ty.metaKind, LayoutStrategy.checkWf, LayoutStrategy.checkAligned,
      LayoutStrategy.metaKind, ensureWfPure, hsz1, bind, Except.bind]
    rfl
  refine ⟨by rw [boolResolvedTy, Ty.Wf, hwf]; rfl, rfl, ?_, trivial⟩
  simp only [boolResolvedTy, PointeeInfo.checkWf, LayoutStrategy.checkWf,
    UnsafeCellStrategy.checkWf, ensureWfPure, hsz1, checkCells_nil_ok, bind, Except.bind]
  rfl

/-- Derived well-formedness of `unitResolvedTy` from `pc.polyTysWf.target_wf`. -/
theorem unitResolvedTy_wf (pc : ProgCtx T) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog unitResolvedTy := by
  have htwf := pc.polyTysWf.target_wf
  unfold LLBC.Poly.TargetBasicWf at htwf
  simp only [Bool.and_eq_true] at htwf
  have hsz0 : Target.validSize T Size.ZERO = true := htwf.1.1.1.1.1
  have hhead : ({ «end» := Size.ZERO, align := Align.ONE, packed_align := none } :
      TupleHeadLayout).headSizeAndAlign = (Size.ZERO, Align.ONE) := rfl
  have hwf : Ty.checkWf T pc.env.prog MiniRust.Poly.unitTy = .ok () := by
    simp only [MiniRust.Poly.unitTy, Ty.checkWf, Ty.attachTupleFieldsWf, Ty.checkUnsizedFieldWf,
      TupleHeadLayout.checkWf, SpecList.sortByKey, ensureWfPure, hsz0, ge_iff_le,
      bind, Except.bind, Pure.pure, Except.pure]
    show (do
      let some layout := Ty.layout? T MiniRust.Poly.unitTy | throwWf "Type: invalid layout"
      layout.checkWf T pc.env.prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == Ty.metaKind MiniRust.Poly.unitTy)
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    simp only [MiniRust.Poly.unitTy, Ty.layout?, hhead, Ty.metaKind, LayoutStrategy.checkWf,
      LayoutStrategy.checkAligned, LayoutStrategy.metaKind, ensureWfPure, hsz0,
      bind, Except.bind]
    rfl
  refine ⟨by rw [unitResolvedTy, Ty.Wf, hwf]; rfl, rfl, ?_, trivial⟩
  simp only [unitResolvedTy, PointeeInfo.checkWf, LayoutStrategy.checkWf,
    UnsafeCellStrategy.checkWf, ensureWfPure, hsz0, checkCells_nil_ok, bind, Except.bind]
  rfl

/-- Derived well-formedness of `intResolvedTy it al` from target size validity and alignment. -/
theorem intResolvedTy_wf (pc : ProgCtx T) (it : IntType) (al : Align)
    (hsz : Target.validSize T it.size = true) (hal : it.align? T = some al) :
    LLBC.Poly.ResolvedTyWf T pc.env.prog (intResolvedTy it al) := by
  obtain ⟨hpow, hmod⟩ := intType_align?_spec (T := T) hal
  have hwf : Ty.checkWf T pc.env.prog (.Int it) = .ok () := by
    simp only [Ty.checkWf, IntType.checkWf, ensureWfPure, hpow, bind, Except.bind]
    show (do
      let some layout := Ty.layout? T (.Int it) | throwWf "Type: invalid layout"
      layout.checkWf T pc.env.prog
      layout.checkAligned
      ensureWfPure (layout.metaKind == Ty.metaKind (.Int it))
        "Type::meta_kind() must match the Type::layout()'s kind") = .ok ()
    simp only [Ty.layout?, hal, Ty.metaKind, LayoutStrategy.checkWf, LayoutStrategy.checkAligned,
      LayoutStrategy.metaKind, ensureWfPure, hsz, hmod, beq_self_eq_true, bind, Except.bind]
    rfl
  refine ⟨by rw [intResolvedTy, Ty.Wf, hwf]; rfl, ?_, ?_, trivial⟩
  · simp [intResolvedTy, Ty.layout?, hal]
  · simp only [intResolvedTy, PointeeInfo.checkWf, LayoutStrategy.checkWf,
      UnsafeCellStrategy.checkWf, ensureWfPure, hsz, checkCells_nil_ok, bind, Except.bind]
    rfl

/-- Smoke-test semantic interpretation for `bool` (deriving `ResolvedTyWf` from `pc`). -/
def semTyInterp_bool (pc : ProgCtx T) : SemTyInterp T GF pc :=
  mkPrimSemTyInterp pc boolResolvedTy (boolResolvedTy_wf pc) rfl
    (fun v mv => ∃ b : Bool, v = .bool b ∧ mv = .Bool b)
    (by
      rintro v mv ⟨b, rfl, rfl⟩
      simp only [boolResolvedTy, val_valid]
      itrivial)
    (by
      rintro v mv ⟨b, rfl, rfl⟩
      exact ShareRel.bool b)

theorem semTyInterp_bool_send (pc : ProgCtx T) :
    IsSemSend (semTyInterp_bool (GF := GF) pc) :=
  ⟨fun _ _ _ _ => BIBase.Entails.rfl, fun _ _ _ => BIBase.Entails.rfl⟩

theorem semTyInterp_bool_sync (pc : ProgCtx T) :
    IsSemSync (semTyInterp_bool (GF := GF) pc) :=
  fun _ _ _ _ _ => BIBase.Entails.rfl

/-- Smoke-test semantic interpretation for integer type `it` given size validity and alignment. -/
def semTyInterp_int (pc : ProgCtx T) (it : IntType) (al : Align)
    (hsz : Target.validSize T it.size = true) (hal : it.align? T = some al) :
    SemTyInterp T GF pc :=
  mkPrimSemTyInterp pc (intResolvedTy it al) (intResolvedTy_wf pc it al hsz hal) rfl
    (fun v mv => ∃ n : Int, v = .int n ∧ mv = .Int n ∧ it.canRepresent n = true)
    (by
      rintro v mv ⟨n, rfl, rfl, hrep⟩
      simp only [intResolvedTy, val_valid]
      ipureintro
      exact hrep)
    (by
      rintro v mv ⟨n, rfl, rfl, _⟩
      exact ShareRel.int n)

theorem semTyInterp_int_send (pc : ProgCtx T) (it : IntType) (al : Align)
    (hsz : Target.validSize T it.size = true) (hal : it.align? T = some al) :
    IsSemSend (semTyInterp_int (GF := GF) pc it al hsz hal) :=
  ⟨fun _ _ _ _ => BIBase.Entails.rfl, fun _ _ _ => BIBase.Entails.rfl⟩

theorem semTyInterp_int_sync (pc : ProgCtx T) (it : IntType) (al : Align)
    (hsz : Target.validSize T it.size = true) (hal : it.align? T = some al) :
    IsSemSync (semTyInterp_int (GF := GF) pc it al hsz hal) :=
  fun _ _ _ _ _ => BIBase.Entails.rfl

/-- Smoke-test semantic interpretation for unit `()` (deriving `ResolvedTyWf` from `pc`). -/
def semTyInterp_unit (pc : ProgCtx T) : SemTyInterp T GF pc :=
  mkPrimSemTyInterp pc unitResolvedTy (unitResolvedTy_wf pc) rfl
    (fun v mv => v = .unit ∧ mv = .Tuple [])
    (by
      rintro v mv ⟨rfl, rfl⟩
      simp only [unitResolvedTy, MiniRust.Poly.unitTy, val_valid, tuple_fields_valid, SpecList.len]
      isplitr
      · ipureintro; rfl
      · itrivial)
    (by
      rintro v mv ⟨rfl, rfl⟩
      exact ShareRel.tuple .nil)

theorem semTyInterp_unit_send (pc : ProgCtx T) :
    IsSemSend (semTyInterp_unit (GF := GF) pc) :=
  ⟨fun _ _ _ _ => BIBase.Entails.rfl, fun _ _ _ => BIBase.Entails.rfl⟩

theorem semTyInterp_unit_sync (pc : ProgCtx T) :
    IsSemSync (semTyInterp_unit (GF := GF) pc) :=
  fun _ _ _ _ _ => BIBase.Entails.rfl

/-- Smoke-test semantic interpretation for `FnDef` (zero-sized unit layout with `LLBCVal.fnDef`,
    deriving `ResolvedTyWf` from `pc`). -/
def semTyInterp_fnDef (pc : ProgCtx T) : SemTyInterp T GF pc :=
  mkPrimSemTyInterp pc unitResolvedTy (unitResolvedTy_wf pc) rfl
    (fun v mv => v = .fnDef ∧ mv = .Tuple [])
    (by
      rintro v mv ⟨rfl, rfl⟩
      simp only [unitResolvedTy, MiniRust.Poly.unitTy, val_valid, tuple_fields_valid, SpecList.len]
      isplitr
      · ipureintro; rfl
      · itrivial)
    (by
      rintro v mv ⟨rfl, rfl⟩
      exact ShareRel.fnDef)

theorem semTyInterp_fnDef_send (pc : ProgCtx T) :
    IsSemSend (semTyInterp_fnDef (GF := GF) pc) :=
  ⟨fun _ _ _ _ => BIBase.Entails.rfl, fun _ _ _ => BIBase.Entails.rfl⟩

theorem semTyInterp_fnDef_sync (pc : ProgCtx T) :
    IsSemSync (semTyInterp_fnDef (GF := GF) pc) :=
  fun _ _ _ _ _ => BIBase.Entails.rfl

end PrimSemTyInterp

end LLBC
