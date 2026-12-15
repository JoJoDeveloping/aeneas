/-
  Semantic Value Ownership & Non-Recursive Value Concretization (`LLBC/ValOwn.lean`).

  Implements:
  - Section 1: Discrete Syntactic Type Applications (`TyApp`), Coverage/Cycle-Stub/Alias-Depth
      Predicates (`AssocCovered`, `TyAppNoCycleStubs`, `aliasDepthLe`), & Pure Layout Resolution
  - Section 1b: Shared Pure Helpers for `.TraitType` & `TraitArg` Construction
  - Section 2: Non-Recursive High-Level Value Concretization (`concretizesApp`, `concretizesPoly`,
      `concretizesApp_valid`, `concretizesApp_subst`)

  Note: The Banach fixpoint (`evalStep`, `evalTyAppPreds`, `ownValPlace`, `ownValNoAddr`,
  `shrValPlace`) and step-indexed lemmas live downstream in `LLBC/ValOwnFix.lean`,
  `LLBC/ValOwnLaws.lean`, `LLBC/ValOwnPlaceIff.lean`, and `LLBC/ValOwnSubst.lean`.
-/
import Proofs.LLBC.InstCtx

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {a : α} {b : β}
    (hx : x = .ok a) (hf : f a = .ok b) : (x >>= f) = .ok b := by
  simp only [hx, bind, Except.bind, hf]

private theorem except_bind_toOption_congr {ε α β : Type} {x₁ x₂ : Except ε α}
    {f₁ f₂ : α → Except ε β}
    (hx : x₁.toOption = x₂.toOption)
    (hf : ∀ a, (f₁ a).toOption = (f₂ a).toOption) :
    (x₁ >>= f₁).toOption = (x₂ >>= f₂).toOption := by
  cases x₁ <;> cases x₂ <;> simp_all [Except.toOption, bind, Except.bind]

private theorem traitRefAllTy_to_resolvedTraitRefAll_local {P : ResolvedTy → Prop} :
    ∀ {tr : ResolvedTraitRef},
      LLBC.Poly.TraitRefAllTy P tr → LLBC.Poly.ResolvedTraitRefAll P tr
  | .Impl _ _ _ _, h => by
    simp only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] at h ⊢
    exact ⟨h.1, fun tr htr => traitRefAllTy_to_resolvedTraitRefAll_local (h.2 tr htr)⟩
  | .Builtin _ _ _, h => by
    simpa only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] using h
  | .Dyn _ _ _ _ _ _ _ _, h => by
    simpa only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] using h
  | .NoopDestruct, _ => by simp only [LLBC.Poly.ResolvedTraitRefAll]
  | .UnknownDestruct, _ => by simp only [LLBC.Poly.ResolvedTraitRefAll]
  | .UnsupportedDynAssocBound _, _ => by simp only [LLBC.Poly.ResolvedTraitRefAll]
termination_by tr => sizeOf tr
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption)
  decreasing_trivial

theorem resolvedTraitRefAll_to_traitRefAllTy {P : ResolvedTy → Prop} :
    ∀ {tr : ResolvedTraitRef},
      LLBC.Poly.ResolvedTraitRefAll P tr → LLBC.Poly.TraitRefAllTy P tr
  | .Impl _ _ _ _, h => by
    simp only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] at h ⊢
    exact ⟨h.1, fun tr htr => resolvedTraitRefAll_to_traitRefAllTy (h.2 tr htr)⟩
  | .Builtin _ _ _, h => by
    simpa only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] using h
  | .Dyn _ _ _ _ _ _ _ _, h => by
    simpa only [LLBC.Poly.TraitRefAllTy, LLBC.Poly.ResolvedTraitRefAll] using h
  | .NoopDestruct, _ => by simp only [LLBC.Poly.TraitRefAllTy]
  | .UnknownDestruct, _ => by simp only [LLBC.Poly.TraitRefAllTy]
  | .UnsupportedDynAssocBound _, _ => by simp only [LLBC.Poly.TraitRefAllTy]
termination_by tr => sizeOf tr
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption)
  decreasing_trivial

/-! ## Section 1: Discrete Syntactic Type Applications (`TyApp`) & Pure Layout Resolution -/

section TyAppSection

/-- Syntactic trait-clause argument in a `TyApp`, either a clause variable `clauseIdx`
    or a concrete `ResolvedTraitRef` optionally paired with syntactic associated types. -/
inductive TraitArg (α : Type) where
  | clause   (clauseIdx : Nat)
  | concrete (resolved : ResolvedTraitRef) (assocTys : List (Nat × α))
  deriving Repr, BEq

/-- Discrete, `IProp`-free syntactic type application for arbitrary mutually-recursive and
    polymorphic-recursive Rust types under an arbitrary polymorphic caller `κ : InstCtx`. -/
inductive TyApp where
  | base  (varIdx : Nat)
  | assoc (clauseIdx : Nat) (assocId : Nat)
  | poly        (id : PolyTyId) (tyArgs : List TyApp)
                (constArgs : List Int) (traitArgs : List (TraitArg TyApp))
  | polyNoTrees (id : PolyTyId) (tyArgs : List TyApp)
                (constArgs : List Int) (traitArgs : List (TraitArg TyApp))
  deriving Repr, BEq, Inhabited

/-- Resolve a syntactic `TraitArg` under `κ` into a `ResolvedTraitRef`. -/
def TraitArg.resolve? {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) : TraitArg TyApp → Except String ResolvedTraitRef
  | .clause c =>
    match κ.traitArgs[c]?.map (·.resolvedRef) with
    | some r => pure r
    | none => throw s!"missing trait clause {c}"
  | .concrete r _ => pure r

namespace TyApp

/-- Construct `.poly` when `nst = true` and `.polyNoTrees` when `nst = false`. -/
def polyWith (nst : Bool) (id : PolyTyId) (tyArgs : List TyApp)
    (constArgs : List Int) (traitArgs : List (TraitArg TyApp)) : TyApp :=
  if nst then .poly id tyArgs constArgs traitArgs else .polyNoTrees id tyArgs constArgs traitArgs

@[simp] theorem polyWith_true (id : PolyTyId) (tyArgs : List TyApp)
    (constArgs : List Int) (traitArgs : List (TraitArg TyApp)) :
    polyWith true id tyArgs constArgs traitArgs = .poly id tyArgs constArgs traitArgs := rfl

@[simp] theorem polyWith_false (id : PolyTyId) (tyArgs : List TyApp)
    (constArgs : List Int) (traitArgs : List (TraitArg TyApp)) :
    polyWith false id tyArgs constArgs traitArgs = .polyNoTrees id tyArgs constArgs traitArgs := rfl

theorem polyWith_sizeOf (nst : Bool) (id : PolyTyId) (tyArgs : List TyApp)
    (constArgs : List Int) (traitArgs : List (TraitArg TyApp)) :
    sizeOf (polyWith nst id tyArgs constArgs traitArgs) =
      1 + sizeOf id + sizeOf tyArgs + sizeOf constArgs + sizeOf traitArgs := by
  cases nst <;> simp [polyWith, TyApp.poly.sizeOf_spec, TyApp.polyNoTrees.sizeOf_spec]

/-- Override the outermost `needSelfTrees` constructor (`.poly` vs `.polyNoTrees`) of a `TyApp`,
    leaving `.base` and `.assoc` unchanged. -/
def withNst (nst : Bool) : TyApp → TyApp
  | .base i => .base i
  | .assoc c aid => .assoc c aid
  | .poly id ts cs trs => polyWith nst id ts cs trs
  | .polyNoTrees id ts cs trs => polyWith nst id ts cs trs

@[simp] theorem withNst_base (nst : Bool) (i : Nat) :
    withNst nst (.base i) = .base i := rfl

@[simp] theorem withNst_assoc (nst : Bool) (c aid : Nat) :
    withNst nst (.assoc c aid) = .assoc c aid := rfl

@[simp] theorem withNst_poly (nst : Bool) (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    withNst nst (.poly id ts cs trs) = polyWith nst id ts cs trs := rfl

@[simp] theorem withNst_polyNoTrees (nst : Bool) (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    withNst nst (.polyNoTrees id ts cs trs) = polyWith nst id ts cs trs := rfl

@[simp] theorem withNst_polyWith (nst nst' : Bool) (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    withNst nst (polyWith nst' id ts cs trs) = polyWith nst id ts cs trs := by
  cases nst' <;> rfl

/-- Wrap a polymorphic type ID `id` with the base type parameters, const arguments, and
    clause-indexed trait arguments of `κ`. -/
def ofPoly {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (id : PolyTyId) : TyApp :=
  .poly id ((List.range κ.tyArgs.length).map .base) κ.constArgs
    ((List.range κ.traitArgs.length).map .clause)

/-- Scope check verifying all `.base`, `.assoc`, and `.clause` indices in `t` lie within `(nTy, nTr)`. -/
def inBounds (nTy nTr : Nat) : TyApp → Bool
  | .base i => i < nTy
  | .assoc c _ => c < nTr
  | .poly _ ts _ trs => inBoundsList nTy nTr ts && inBoundsTraitArgs nTy nTr trs
  | .polyNoTrees _ ts _ trs => inBoundsList nTy nTr ts && inBoundsTraitArgs nTy nTr trs
where
  inBoundsList (nTy nTr : Nat) : List TyApp → Bool
    | [] => true
    | t :: ts => inBounds nTy nTr t && inBoundsList nTy nTr ts
  inBoundsTraitArg (nTy nTr : Nat) : TraitArg TyApp → Bool
    | .clause c => c < nTr
    | .concrete _ assocs => inBoundsAssocs nTy nTr assocs
  inBoundsTraitArgs (nTy nTr : Nat) : List (TraitArg TyApp) → Bool
    | [] => true
    | tr :: trs => inBoundsTraitArg nTy nTr tr && inBoundsTraitArgs nTy nTr trs
  inBoundsAssocs (nTy nTr : Nat) : List (Nat × TyApp) → Bool
    | [] => true
    | (_, a) :: rest => inBounds nTy nTr a && inBoundsAssocs nTy nTr rest

theorem inBoundsList_eq_all (nTy nTr : Nat) (ts : List TyApp) :
    inBounds.inBoundsList nTy nTr ts = ts.all (inBounds nTy nTr) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [inBounds.inBoundsList, ih]

theorem inBoundsAssocs_eq_all (nTy nTr : Nat) (assocs : List (Nat × TyApp)) :
    inBounds.inBoundsAssocs nTy nTr assocs = assocs.all (fun p => inBounds nTy nTr p.2) := by
  induction assocs with
  | nil => rfl
  | cons p rest ih => simp [inBounds.inBoundsAssocs, ih]

theorem inBoundsTraitArgs_eq_all (nTy nTr : Nat) (trs : List (TraitArg TyApp)) :
    inBounds.inBoundsTraitArgs nTy nTr trs = trs.all (inBounds.inBoundsTraitArg nTy nTr) := by
  induction trs with
  | nil => rfl
  | cons tr trs ih => simp [inBounds.inBoundsTraitArgs, ih]

@[simp] theorem inBoundsTraitArg_clause (nTy nTr c : Nat) :
    inBounds.inBoundsTraitArg nTy nTr (.clause c) = decide (c < nTr) := rfl

@[simp] theorem inBoundsTraitArg_concrete (nTy nTr : Nat) (r : ResolvedTraitRef)
    (assocs : List (Nat × TyApp)) :
    inBounds.inBoundsTraitArg nTy nTr (.concrete r assocs) =
      assocs.all (fun p => inBounds nTy nTr p.2) :=
  inBoundsAssocs_eq_all nTy nTr assocs

theorem inBounds_poly (nTy nTr : Nat) (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    inBounds nTy nTr (.poly id ts cs trs) =
      (ts.all (inBounds nTy nTr) && trs.all (inBounds.inBoundsTraitArg nTy nTr)) := by
  simp [inBounds, inBoundsList_eq_all, inBoundsTraitArgs_eq_all]

theorem inBounds_polyNoTrees (nTy nTr : Nat) (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    inBounds nTy nTr (.polyNoTrees id ts cs trs) =
      (ts.all (inBounds nTy nTr) && trs.all (inBounds.inBoundsTraitArg nTy nTr)) := by
  simp [inBounds, inBoundsList_eq_all, inBoundsTraitArgs_eq_all]

@[simp] theorem inBounds_polyWith (nst : Bool) (nTy nTr : Nat) (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    inBounds nTy nTr (polyWith nst id ts cs trs) =
      (ts.all (inBounds nTy nTr) && trs.all (inBounds.inBoundsTraitArg nTy nTr)) := by
  cases nst <;> simp [inBounds_poly, inBounds_polyNoTrees]

theorem inBounds_ofPoly {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (id : PolyTyId) :
    (ofPoly κ id).inBounds κ.tyArgs.length κ.traitArgs.length = true := by
  rw [ofPoly, inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  refine ⟨?_, ?_⟩
  · intro a ha
    simp only [List.mem_map, List.mem_range] at ha
    rcases ha with ⟨i, hi, rfl⟩
    simpa [inBounds] using hi
  · intro tr htr
    simp only [List.mem_map, List.mem_range] at htr
    rcases htr with ⟨c, hc, rfl⟩
    simpa [inBounds.inBoundsTraitArg] using hc

@[simp] theorem inBounds_withNst (nst : Bool) (nTy nTr : Nat) (t : TyApp) :
    (t.withNst nst).inBounds nTy nTr = t.inBounds nTy nTr := by
  cases t <;> cases nst <;> simp [withNst, inBounds]

/-- Well-formedness of all `ResolvedTraitRef`s appearing in a `TyApp`. -/
def TraitRefsWf (T : Type) [Target T] (prog : Program) : TyApp → Prop
  | .base _ => True
  | .assoc _ _ => True
  | .poly _ ts _ trs => TraitRefsWfList T prog ts ∧ TraitRefsWfTraitArgs T prog trs
  | .polyNoTrees _ ts _ trs => TraitRefsWfList T prog ts ∧ TraitRefsWfTraitArgs T prog trs
where
  TraitRefsWfList (T : Type) [Target T] (prog : Program) : List TyApp → Prop
    | [] => True
    | t :: ts => TraitRefsWf T prog t ∧ TraitRefsWfList T prog ts
  TraitRefsWfTraitArg (T : Type) [Target T] (prog : Program) : TraitArg TyApp → Prop
    | .clause _ => True
    | .concrete r assocs =>
      LLBC.Poly.ResolvedTraitRefWf T prog r ∧ TraitRefsWfAssocs T prog assocs
  TraitRefsWfTraitArgs (T : Type) [Target T] (prog : Program) : List (TraitArg TyApp) → Prop
    | [] => True
    | tr :: trs => TraitRefsWfTraitArg T prog tr ∧ TraitRefsWfTraitArgs T prog trs
  TraitRefsWfAssocs (T : Type) [Target T] (prog : Program) : List (Nat × TyApp) → Prop
    | [] => True
    | (_, a) :: rest => TraitRefsWf T prog a ∧ TraitRefsWfAssocs T prog rest

theorem traitRefsWfList_iff_all {T : Type} [Target T] {prog : Program} (ts : List TyApp) :
    TraitRefsWf.TraitRefsWfList T prog ts ↔ ∀ t ∈ ts, TraitRefsWf T prog t := by
  induction ts with
  | nil => simp [TraitRefsWf.TraitRefsWfList]
  | cons t ts ih =>
    simp only [TraitRefsWf.TraitRefsWfList, List.mem_cons, forall_eq_or_imp, ih]

theorem traitRefsWfAssocs_iff_all {T : Type} [Target T] {prog : Program}
    (assocs : List (Nat × TyApp)) :
    TraitRefsWf.TraitRefsWfAssocs T prog assocs ↔ ∀ p ∈ assocs, TraitRefsWf T prog p.2 := by
  induction assocs with
  | nil => simp [TraitRefsWf.TraitRefsWfAssocs]
  | cons p rest ih =>
    rcases p with ⟨aid, a⟩
    simp only [TraitRefsWf.TraitRefsWfAssocs, List.mem_cons, forall_eq_or_imp, ih]

theorem traitRefsWfTraitArgs_iff_all {T : Type} [Target T] {prog : Program}
    (trs : List (TraitArg TyApp)) :
    TraitRefsWf.TraitRefsWfTraitArgs T prog trs ↔
      ∀ tr ∈ trs, TraitRefsWf.TraitRefsWfTraitArg T prog tr := by
  induction trs with
  | nil => simp [TraitRefsWf.TraitRefsWfTraitArgs]
  | cons tr trs ih =>
    simp only [TraitRefsWf.TraitRefsWfTraitArgs, List.mem_cons, forall_eq_or_imp, ih]

theorem traitRefsWfTraitArg_concrete {T : Type} [Target T] {prog : Program}
    {r : ResolvedTraitRef} {assocs : List (Nat × TyApp)} :
    TraitRefsWf.TraitRefsWfTraitArg T prog (.concrete r assocs) ↔
      LLBC.Poly.ResolvedTraitRefWf T prog r ∧ ∀ p ∈ assocs, TraitRefsWf T prog p.2 := by
  simp [TraitRefsWf.TraitRefsWfTraitArg, traitRefsWfAssocs_iff_all]

theorem traitRefsWf_poly {T : Type} [Target T] {prog : Program} {id : PolyTyId}
    {ts : List TyApp} {cs : List Int} {trs : List (TraitArg TyApp)} :
    TraitRefsWf T prog (.poly id ts cs trs) ↔
      (∀ t ∈ ts, TraitRefsWf T prog t) ∧
      (∀ tr ∈ trs, TraitRefsWf.TraitRefsWfTraitArg T prog tr) := by
  simp [TraitRefsWf, traitRefsWfList_iff_all, traitRefsWfTraitArgs_iff_all]

theorem traitRefsWf_polyNoTrees {T : Type} [Target T] {prog : Program} {id : PolyTyId}
    {ts : List TyApp} {cs : List Int} {trs : List (TraitArg TyApp)} :
    TraitRefsWf T prog (.polyNoTrees id ts cs trs) ↔
      (∀ t ∈ ts, TraitRefsWf T prog t) ∧
      (∀ tr ∈ trs, TraitRefsWf.TraitRefsWfTraitArg T prog tr) := by
  simp [TraitRefsWf, traitRefsWfList_iff_all, traitRefsWfTraitArgs_iff_all]

@[simp] theorem traitRefsWf_polyWith {T : Type} [Target T] {prog : Program} {nst : Bool}
    {id : PolyTyId} {ts : List TyApp} {cs : List Int} {trs : List (TraitArg TyApp)} :
    TraitRefsWf T prog (polyWith nst id ts cs trs) ↔
      (∀ t ∈ ts, TraitRefsWf T prog t) ∧
      (∀ tr ∈ trs, TraitRefsWf.TraitRefsWfTraitArg T prog tr) := by
  cases nst <;> simp [traitRefsWf_poly, traitRefsWf_polyNoTrees]

theorem traitRefsWf_ofPoly {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (id : PolyTyId) :
    TraitRefsWf T pc.env.prog (ofPoly κ id) := by
  rw [ofPoly, traitRefsWf_poly]
  refine ⟨?_, ?_⟩
  · intro t ht
    simp only [List.mem_map] at ht
    rcases ht with ⟨i, _, rfl⟩
    trivial
  · intro tr htr
    simp only [List.mem_map] at htr
    rcases htr with ⟨c, _, rfl⟩
    trivial

@[simp] theorem traitRefsWf_withNst {T : Type} [Target T] {prog : Program} (nst : Bool) (t : TyApp) :
    TraitRefsWf T prog (t.withNst nst) ↔ TraitRefsWf T prog t := by
  cases t <;> cases nst <;> simp [withNst, traitRefsWf_poly, traitRefsWf_polyNoTrees]

/-- Coverage predicate ensuring every `.assoc c aid` node inside `t` either has an explicit
    replacement in `assocSub c aid` or maps through a clause reindexing `trSub[c]? = some (.clause c')`
    so `TyApp.subst` never leaves an unresolved `.assoc` pointing at a `.concrete` `trSub[c]`. -/
def AssocCovered (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) : TyApp → Prop
  | .base _ => True
  | .assoc c aid => assocSub c aid ≠ none ∨ (∃ c', trSub[c]? = some (.clause c'))
  | .poly _ ts _ trs => AssocCoveredList trSub assocSub ts ∧ AssocCoveredTraitArgs trSub assocSub trs
  | .polyNoTrees _ ts _ trs => AssocCoveredList trSub assocSub ts ∧ AssocCoveredTraitArgs trSub assocSub trs
where
  AssocCoveredList (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp) : List TyApp → Prop
    | [] => True
    | t :: ts => AssocCovered trSub assocSub t ∧ AssocCoveredList trSub assocSub ts
  AssocCoveredTraitArg (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp) : TraitArg TyApp → Prop
    | .clause _ => True
    | .concrete _ assocs => AssocCoveredAssocs trSub assocSub assocs
  AssocCoveredTraitArgs (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp) : List (TraitArg TyApp) → Prop
    | [] => True
    | tr :: trs => AssocCoveredTraitArg trSub assocSub tr ∧ AssocCoveredTraitArgs trSub assocSub trs
  AssocCoveredAssocs (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp) : List (Nat × TyApp) → Prop
    | [] => True
    | (_, a) :: rest => AssocCovered trSub assocSub a ∧ AssocCoveredAssocs trSub assocSub rest

@[simp] theorem assocCovered_base (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (i : Nat) :
    AssocCovered trSub assocSub (.base i) := trivial

@[simp] theorem assocCovered_assoc (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (c aid : Nat) :
    AssocCovered trSub assocSub (.assoc c aid) ↔
      assocSub c aid ≠ none ∨ (∃ c', trSub[c]? = some (.clause c')) := Iff.rfl

theorem assocCoveredList_iff_all (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (ts : List TyApp) :
    AssocCovered.AssocCoveredList trSub assocSub ts ↔ ∀ t ∈ ts, AssocCovered trSub assocSub t := by
  induction ts with
  | nil => simp [AssocCovered.AssocCoveredList]
  | cons t ts ih =>
    simp only [AssocCovered.AssocCoveredList, List.mem_cons, forall_eq_or_imp, ih]

theorem assocCoveredAssocs_iff_all (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (assocs : List (Nat × TyApp)) :
    AssocCovered.AssocCoveredAssocs trSub assocSub assocs ↔
      ∀ p ∈ assocs, AssocCovered trSub assocSub p.2 := by
  induction assocs with
  | nil => simp [AssocCovered.AssocCoveredAssocs]
  | cons p rest ih =>
    rcases p with ⟨aid, a⟩
    simp only [AssocCovered.AssocCoveredAssocs, List.mem_cons, forall_eq_or_imp, ih]

theorem assocCoveredTraitArgs_iff_all (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (trs : List (TraitArg TyApp)) :
    AssocCovered.AssocCoveredTraitArgs trSub assocSub trs ↔
      ∀ tr ∈ trs, AssocCovered.AssocCoveredTraitArg trSub assocSub tr := by
  induction trs with
  | nil => simp [AssocCovered.AssocCoveredTraitArgs]
  | cons tr trs ih =>
    simp only [AssocCovered.AssocCoveredTraitArgs, List.mem_cons, forall_eq_or_imp, ih]

@[simp] theorem assocCoveredTraitArg_clause (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (c : Nat) :
    AssocCovered.AssocCoveredTraitArg trSub assocSub (.clause c) := trivial

@[simp] theorem assocCoveredTraitArg_concrete (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (r : ResolvedTraitRef) (assocs : List (Nat × TyApp)) :
    AssocCovered.AssocCoveredTraitArg trSub assocSub (.concrete r assocs) ↔
      ∀ p ∈ assocs, AssocCovered trSub assocSub p.2 :=
  assocCoveredAssocs_iff_all trSub assocSub assocs

@[simp] theorem assocCovered_poly (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    AssocCovered trSub assocSub (.poly id ts cs trs) ↔
      (∀ t ∈ ts, AssocCovered trSub assocSub t) ∧
      (∀ tr ∈ trs, AssocCovered.AssocCoveredTraitArg trSub assocSub tr) := by
  simp [AssocCovered, assocCoveredList_iff_all, assocCoveredTraitArgs_iff_all]

@[simp] theorem assocCovered_polyNoTrees (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    AssocCovered trSub assocSub (.polyNoTrees id ts cs trs) ↔
      (∀ t ∈ ts, AssocCovered trSub assocSub t) ∧
      (∀ tr ∈ trs, AssocCovered.AssocCoveredTraitArg trSub assocSub tr) := by
  simp [AssocCovered, assocCoveredList_iff_all, assocCoveredTraitArgs_iff_all]

@[simp] theorem assocCovered_polyWith (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (nst : Bool) (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    AssocCovered trSub assocSub (polyWith nst id ts cs trs) ↔
      (∀ t ∈ ts, AssocCovered trSub assocSub t) ∧
      (∀ tr ∈ trs, AssocCovered.AssocCoveredTraitArg trSub assocSub tr) := by
  cases nst <;> simp

@[simp] theorem assocCovered_withNst (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (nst : Bool) (t : TyApp) :
    AssocCovered trSub assocSub (t.withNst nst) ↔ AssocCovered trSub assocSub t := by
  cases t <;> cases nst <;> simp

theorem assocCovered_ofPoly {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (id : PolyTyId)
    (trSub : List (TraitArg TyApp)) (assocSub : Nat → Nat → Option TyApp) :
    AssocCovered trSub assocSub (ofPoly κ id) := by
  rw [ofPoly, assocCovered_poly]
  refine ⟨?_, ?_⟩
  · intro t ht
    simp only [List.mem_map] at ht
    rcases ht with ⟨i, _, rfl⟩
    trivial
  · intro tr htr
    simp only [List.mem_map] at htr
    rcases htr with ⟨c, _, rfl⟩
    trivial

/-- Predicate requiring every `.concrete _ assocs` entry inside `t` to have a `.poly` or
    `.polyNoTrees` root (automatically true for `ofPoly`, `mkAdtSubApps`, `buildTraitArg`,
    and `resolveTraitTypeApp?` when `trArgs` satisfies it). -/
def ConcreteAssocsPolyRoot : TyApp → Prop
  | .base _ => True
  | .assoc _ _ => True
  | .poly _ ts _ trs => ConcreteAssocsPolyRootList ts ∧ ConcreteAssocsPolyRootTraitArgs trs
  | .polyNoTrees _ ts _ trs => ConcreteAssocsPolyRootList ts ∧ ConcreteAssocsPolyRootTraitArgs trs
where
  ConcreteAssocsPolyRootList : List TyApp → Prop
    | [] => True
    | t :: ts => ConcreteAssocsPolyRoot t ∧ ConcreteAssocsPolyRootList ts
  ConcreteAssocsPolyRootTraitArg : TraitArg TyApp → Prop
    | .clause _ => True
    | .concrete _ assocs => ConcreteAssocsPolyRootAssocs assocs
  ConcreteAssocsPolyRootTraitArgs : List (TraitArg TyApp) → Prop
    | [] => True
    | tr :: trs => ConcreteAssocsPolyRootTraitArg tr ∧ ConcreteAssocsPolyRootTraitArgs trs
  ConcreteAssocsPolyRootAssocs : List (Nat × TyApp) → Prop
    | [] => True
    | (_, a) :: rest =>
      (∃ id ts cs trs, a = .poly id ts cs trs ∨ a = .polyNoTrees id ts cs trs) ∧
      ConcreteAssocsPolyRoot a ∧
      ConcreteAssocsPolyRootAssocs rest

@[simp] theorem concreteAssocsPolyRoot_base (i : Nat) : ConcreteAssocsPolyRoot (.base i) := trivial
@[simp] theorem concreteAssocsPolyRoot_assoc (c aid : Nat) : ConcreteAssocsPolyRoot (.assoc c aid) := trivial

theorem concreteAssocsPolyRootList_iff_all (ts : List TyApp) :
    ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootList ts ↔ ∀ t ∈ ts, ConcreteAssocsPolyRoot t := by
  induction ts with
  | nil => simp [ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootList]
  | cons t ts ih =>
    simp only [ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootList, List.mem_cons, forall_eq_or_imp, ih]

theorem concreteAssocsPolyRootAssocs_iff_all (assocs : List (Nat × TyApp)) :
    ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootAssocs assocs ↔
      ∀ p ∈ assocs,
        (∃ id ts cs trs, p.2 = .poly id ts cs trs ∨ p.2 = .polyNoTrees id ts cs trs) ∧
        ConcreteAssocsPolyRoot p.2 := by
  induction assocs with
  | nil => simp [ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootAssocs]
  | cons p rest ih =>
    rcases p with ⟨aid, a⟩
    simp only [ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootAssocs, List.mem_cons, forall_eq_or_imp,
      ih, and_assoc]

theorem concreteAssocsPolyRootTraitArgs_iff_all (trs : List (TraitArg TyApp)) :
    ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArgs trs ↔
      ∀ tr ∈ trs, ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr := by
  induction trs with
  | nil => simp [ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArgs]
  | cons tr trs ih =>
    simp only [ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArgs, List.mem_cons, forall_eq_or_imp, ih]

@[simp] theorem concreteAssocsPolyRootTraitArg_clause (c : Nat) :
    ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg (.clause c) := trivial

@[simp] theorem concreteAssocsPolyRootTraitArg_concrete (r : ResolvedTraitRef)
    (assocs : List (Nat × TyApp)) :
    ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg (.concrete r assocs) ↔
      ∀ p ∈ assocs,
        (∃ id ts cs trs, p.2 = .poly id ts cs trs ∨ p.2 = .polyNoTrees id ts cs trs) ∧
        ConcreteAssocsPolyRoot p.2 :=
  concreteAssocsPolyRootAssocs_iff_all assocs

@[simp] theorem concreteAssocsPolyRoot_poly (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    ConcreteAssocsPolyRoot (.poly id ts cs trs) ↔
      (∀ t ∈ ts, ConcreteAssocsPolyRoot t) ∧
      (∀ tr ∈ trs, ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr) := by
  simp [ConcreteAssocsPolyRoot, concreteAssocsPolyRootList_iff_all, concreteAssocsPolyRootTraitArgs_iff_all]

@[simp] theorem concreteAssocsPolyRoot_polyNoTrees (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    ConcreteAssocsPolyRoot (.polyNoTrees id ts cs trs) ↔
      (∀ t ∈ ts, ConcreteAssocsPolyRoot t) ∧
      (∀ tr ∈ trs, ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr) := by
  simp [ConcreteAssocsPolyRoot, concreteAssocsPolyRootList_iff_all, concreteAssocsPolyRootTraitArgs_iff_all]

@[simp] theorem concreteAssocsPolyRoot_polyWith (nst : Bool) (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    ConcreteAssocsPolyRoot (polyWith nst id ts cs trs) ↔
      (∀ t ∈ ts, ConcreteAssocsPolyRoot t) ∧
      (∀ tr ∈ trs, ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr) := by
  cases nst <;> simp

@[simp] theorem concreteAssocsPolyRoot_withNst (nst : Bool) (t : TyApp) :
    ConcreteAssocsPolyRoot (t.withNst nst) ↔ ConcreteAssocsPolyRoot t := by
  cases t <;> cases nst <;> simp

@[simp] theorem concreteAssocsPolyRoot_ofPoly {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (id : PolyTyId) :
    ConcreteAssocsPolyRoot (ofPoly κ id) := by
  rw [ofPoly, concreteAssocsPolyRoot_poly]
  refine ⟨?_, ?_⟩
  · intro t ht; simp only [List.mem_map] at ht; rcases ht with ⟨i, _, rfl⟩; trivial
  · intro tr htr; simp only [List.mem_map] at htr; rcases htr with ⟨c, _, rfl⟩; trivial

/-- Pure syntactic substitution on `TyApp`, replacing `.base i` by `tySub[i]`, `.assoc c aid`
    by `assocSub c aid` (falling back to `.assoc c' aid` when `trSub[c]? = some (.clause c')`),
    and `.clause c` by `trSub[c]`. -/
def subst (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none) : TyApp → TyApp
  | .base i => tySub[i]?.getD (.base i)
  | .assoc c aid =>
    match assocSub c aid with
    | some a => a
    | none =>
      match trSub[c]? with
      | some (.clause c') => .assoc c' aid
      | _ => .assoc c aid
  | .poly id ts cs trs =>
    .poly id (substList tySub cSub trSub assocSub ts) cs
      (substTraitArgs tySub cSub trSub assocSub trs)
  | .polyNoTrees id ts cs trs =>
    .polyNoTrees id (substList tySub cSub trSub assocSub ts) cs
      (substTraitArgs tySub cSub trSub assocSub trs)
where
  substList (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp) : List TyApp → List TyApp
    | [] => []
    | t :: ts => subst tySub cSub trSub assocSub t :: substList tySub cSub trSub assocSub ts
  substTraitArg (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp) : TraitArg TyApp → TraitArg TyApp
    | .clause c => trSub[c]?.getD (.clause c)
    | .concrete r assocs => .concrete r (substAssocs tySub cSub trSub assocSub assocs)
  substTraitArgs (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp) : List (TraitArg TyApp) → List (TraitArg TyApp)
    | [] => []
    | tr :: trs => substTraitArg tySub cSub trSub assocSub tr :: substTraitArgs tySub cSub trSub assocSub trs
  substAssocs (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp) : List (Nat × TyApp) → List (Nat × TyApp)
    | [] => []
    | (aid, a) :: rest => (aid, subst tySub cSub trSub assocSub a) :: substAssocs tySub cSub trSub assocSub rest

theorem substList_eq_map (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (ts : List TyApp) :
    subst.substList tySub cSub trSub assocSub ts = ts.map (subst tySub cSub trSub assocSub) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [subst.substList, ih]

theorem substAssocs_eq_map (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (assocs : List (Nat × TyApp)) :
    subst.substAssocs tySub cSub trSub assocSub assocs =
      assocs.map (fun (aid, a) => (aid, subst tySub cSub trSub assocSub a)) := by
  induction assocs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨aid, a⟩
    simp [subst.substAssocs, ih]

theorem substTraitArgs_eq_map (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (trs : List (TraitArg TyApp)) :
    subst.substTraitArgs tySub cSub trSub assocSub trs =
      trs.map (subst.substTraitArg tySub cSub trSub assocSub) := by
  induction trs with
  | nil => rfl
  | cons tr trs ih => simp [subst.substTraitArgs, ih]

@[simp] theorem substTraitArg_clause (tySub : List TyApp) (cSub : List Int)
    (trSub : List (TraitArg TyApp)) (assocSub : Nat → Nat → Option TyApp) (c : Nat) :
    subst.substTraitArg tySub cSub trSub assocSub (.clause c) = trSub[c]?.getD (.clause c) := rfl

@[simp] theorem substTraitArg_concrete (tySub : List TyApp) (cSub : List Int)
    (trSub : List (TraitArg TyApp)) (assocSub : Nat → Nat → Option TyApp)
    (r : ResolvedTraitRef) (assocs : List (Nat × TyApp)) :
    subst.substTraitArg tySub cSub trSub assocSub (.concrete r assocs) =
      .concrete r (assocs.map (fun (aid, a) => (aid, subst tySub cSub trSub assocSub a))) := by
  simp [subst.substTraitArg, substAssocs_eq_map]

@[simp] theorem subst_poly (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp)
    (id : PolyTyId) (ts : List TyApp) (cs : List Int) (trs : List (TraitArg TyApp)) :
    subst tySub cSub trSub assocSub (.poly id ts cs trs) =
      .poly id (ts.map (subst tySub cSub trSub assocSub)) cs
        (trs.map (subst.substTraitArg tySub cSub trSub assocSub)) := by
  simp [subst, substList_eq_map, substTraitArgs_eq_map]

@[simp] theorem subst_polyNoTrees (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp)
    (id : PolyTyId) (ts : List TyApp) (cs : List Int) (trs : List (TraitArg TyApp)) :
    subst tySub cSub trSub assocSub (.polyNoTrees id ts cs trs) =
      .polyNoTrees id (ts.map (subst tySub cSub trSub assocSub)) cs
        (trs.map (subst.substTraitArg tySub cSub trSub assocSub)) := by
  simp [subst, substList_eq_map, substTraitArgs_eq_map]

@[simp] theorem subst_polyWith (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp)
    (nst : Bool) (id : PolyTyId) (ts : List TyApp) (cs : List Int) (trs : List (TraitArg TyApp)) :
    subst tySub cSub trSub assocSub (polyWith nst id ts cs trs) =
      polyWith nst id (ts.map (subst tySub cSub trSub assocSub)) cs
        (trs.map (subst.substTraitArg tySub cSub trSub assocSub)) := by
  cases nst <;> simp [subst_poly, subst_polyNoTrees]

mutual
  theorem traitRefsWf_subst {T : Type} [Target T] {prog : Program}
      {tySub : List TyApp} {cSub : List Int} {trSub : List (TraitArg TyApp)}
      {assocSub : Nat → Nat → Option TyApp}
      (hty : ∀ a ∈ tySub, TraitRefsWf T prog a)
      (htr : ∀ tr ∈ trSub, TraitRefsWf.TraitRefsWfTraitArg T prog tr)
      (hassoc : ∀ c aid a, assocSub c aid = some a → TraitRefsWf T prog a) :
      ∀ t : TyApp, TraitRefsWf T prog t → TraitRefsWf T prog (t.subst tySub cSub trSub assocSub)
    | .base i, _ => by
      unfold subst
      cases h : tySub[i]? with
      | none => trivial
      | some a => exact hty a (List.mem_of_getElem? h)
    | .assoc c aid, _ => by
      unfold subst
      cases h : assocSub c aid with
      | none =>
        dsimp only
        cases trSub[c]? with
        | none => trivial
        | some ta => cases ta <;> trivial
      | some a => exact hassoc c aid a h
    | .poly id ts cs trs, hwf => by
      rw [traitRefsWf_poly] at hwf
      rw [subst_poly, traitRefsWf_poly]
      refine ⟨?_, ?_⟩
      · intro t' ht'
        simp only [List.mem_map] at ht'
        rcases ht' with ⟨t0, ht0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem ht0
        exact traitRefsWf_subst hty htr hassoc t0 (hwf.1 t0 ht0)
      · intro tr' htr'
        simp only [List.mem_map] at htr'
        rcases htr' with ⟨tr0, htr0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem htr0
        exact traitRefsWfTraitArg_subst hty htr hassoc tr0 (hwf.2 tr0 htr0)
    | .polyNoTrees id ts cs trs, hwf => by
      rw [traitRefsWf_polyNoTrees] at hwf
      rw [subst_polyNoTrees, traitRefsWf_polyNoTrees]
      refine ⟨?_, ?_⟩
      · intro t' ht'
        simp only [List.mem_map] at ht'
        rcases ht' with ⟨t0, ht0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem ht0
        exact traitRefsWf_subst hty htr hassoc t0 (hwf.1 t0 ht0)
      · intro tr' htr'
        simp only [List.mem_map] at htr'
        rcases htr' with ⟨tr0, htr0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem htr0
        exact traitRefsWfTraitArg_subst hty htr hassoc tr0 (hwf.2 tr0 htr0)
  termination_by t _ => sizeOf t
  decreasing_by
    all_goals (simp_wf; try omega)

  theorem traitRefsWfTraitArg_subst {T : Type} [Target T] {prog : Program}
      {tySub : List TyApp} {cSub : List Int} {trSub : List (TraitArg TyApp)}
      {assocSub : Nat → Nat → Option TyApp}
      (hty : ∀ a ∈ tySub, TraitRefsWf T prog a)
      (htr : ∀ tr ∈ trSub, TraitRefsWf.TraitRefsWfTraitArg T prog tr)
      (hassoc : ∀ c aid a, assocSub c aid = some a → TraitRefsWf T prog a) :
      ∀ tr : TraitArg TyApp, TraitRefsWf.TraitRefsWfTraitArg T prog tr →
        TraitRefsWf.TraitRefsWfTraitArg T prog (subst.substTraitArg tySub cSub trSub assocSub tr)
    | .clause c, _ => by
      simp only [substTraitArg_clause]
      cases h : trSub[c]? with
      | none => trivial
      | some tr' => exact htr tr' (List.mem_of_getElem? h)
    | .concrete r assocs, hwf => by
      rw [traitRefsWfTraitArg_concrete] at hwf
      rw [substTraitArg_concrete, traitRefsWfTraitArg_concrete]
      refine ⟨hwf.1, ?_⟩
      intro p hp
      simp only [List.mem_map] at hp
      rcases hp with ⟨⟨aid, a⟩, ha, rfl⟩
      have h1 : sizeOf (aid, a) < sizeOf assocs := List.sizeOf_lt_of_mem ha
      have h2 : sizeOf a < sizeOf (aid, a) := by simp_wf; omega
      have h3 : sizeOf assocs < sizeOf (TraitArg.concrete r assocs) := by
        simp [TraitArg.concrete.sizeOf_spec]; omega
      exact traitRefsWf_subst hty htr hassoc a (hwf.2 (aid, a) ha)
  termination_by tr _ => sizeOf tr
  decreasing_by
    omega
end

mutual
  theorem inBounds_subst {nTy nTr nTy' nTr' : Nat}
      {tySub : List TyApp} {cSub : List Int} {trSub : List (TraitArg TyApp)}
      {assocSub : Nat → Nat → Option TyApp}
      (htyLen : nTy' ≤ tySub.length)
      (hty : ∀ a ∈ tySub, a.inBounds nTy nTr = true)
      (htrLen : nTr' ≤ trSub.length)
      (htr : ∀ tr ∈ trSub, inBounds.inBoundsTraitArg nTy nTr tr = true)
      (hassoc : ∀ c aid a, c < nTr' → assocSub c aid = some a → a.inBounds nTy nTr = true) :
      ∀ t : TyApp, t.inBounds nTy' nTr' = true → t.AssocCovered trSub assocSub →
        (t.subst tySub cSub trSub assocSub).inBounds nTy nTr = true
    | .base i, hbd, _ => by
      have hi : i < nTy' := by simpa [inBounds] using hbd
      have hget : tySub[i]? = some tySub[i] := List.getElem?_eq_getElem (by omega)
      unfold subst; rw [hget, Option.getD_some]
      exact hty tySub[i] (List.getElem_mem _)
    | .assoc c aid, hbd, hcov => by
      have hc : c < nTr' := by simpa [inBounds] using hbd
      have hcov' : assocSub c aid ≠ none ∨ (∃ c', trSub[c]? = some (.clause c')) := by
        simpa [assocCovered_assoc] using hcov
      unfold subst
      cases ha : assocSub c aid with
      | none =>
        rw [ha] at hcov'
        rcases hcov' with hne | ⟨c', hc'⟩
        · exact absurd rfl hne
        · rw [hc']
          dsimp only
          have hmem := htr (.clause c') (List.mem_of_getElem? hc')
          simpa [inBounds] using hmem
      | some a =>
        exact hassoc c aid a hc ha
    | .poly id ts cs trs, hbd, hcov => by
      rw [inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
      rw [assocCovered_poly] at hcov
      rw [subst_poly, inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      refine ⟨?_, ?_⟩
      · intro t' ht'
        simp only [List.mem_map] at ht'
        rcases ht' with ⟨t0, ht0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem ht0
        exact inBounds_subst htyLen hty htrLen htr hassoc t0 (hbd.1 t0 ht0) (hcov.1 t0 ht0)
      · intro tr' htr'
        simp only [List.mem_map] at htr'
        rcases htr' with ⟨tr0, htr0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem htr0
        exact inBoundsTraitArg_subst htyLen hty htrLen htr hassoc tr0 (hbd.2 tr0 htr0) (hcov.2 tr0 htr0)
    | .polyNoTrees id ts cs trs, hbd, hcov => by
      rw [inBounds_polyNoTrees, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
      rw [assocCovered_polyNoTrees] at hcov
      rw [subst_polyNoTrees, inBounds_polyNoTrees, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      refine ⟨?_, ?_⟩
      · intro t' ht'
        simp only [List.mem_map] at ht'
        rcases ht' with ⟨t0, ht0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem ht0
        exact inBounds_subst htyLen hty htrLen htr hassoc t0 (hbd.1 t0 ht0) (hcov.1 t0 ht0)
      · intro tr' htr'
        simp only [List.mem_map] at htr'
        rcases htr' with ⟨tr0, htr0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem htr0
        exact inBoundsTraitArg_subst htyLen hty htrLen htr hassoc tr0 (hbd.2 tr0 htr0) (hcov.2 tr0 htr0)
  termination_by t _ _ => sizeOf t
  decreasing_by
    all_goals (simp_wf; try omega)

  theorem inBoundsTraitArg_subst {nTy nTr nTy' nTr' : Nat}
      {tySub : List TyApp} {cSub : List Int} {trSub : List (TraitArg TyApp)}
      {assocSub : Nat → Nat → Option TyApp}
      (htyLen : nTy' ≤ tySub.length)
      (hty : ∀ a ∈ tySub, a.inBounds nTy nTr = true)
      (htrLen : nTr' ≤ trSub.length)
      (htr : ∀ tr ∈ trSub, inBounds.inBoundsTraitArg nTy nTr tr = true)
      (hassoc : ∀ c aid a, c < nTr' → assocSub c aid = some a → a.inBounds nTy nTr = true) :
      ∀ tr : TraitArg TyApp, inBounds.inBoundsTraitArg nTy' nTr' tr = true →
        AssocCovered.AssocCoveredTraitArg trSub assocSub tr →
        inBounds.inBoundsTraitArg nTy nTr (subst.substTraitArg tySub cSub trSub assocSub tr) = true
    | .clause c, hbd, _ => by
      have hc : c < nTr' := by simpa [inBoundsTraitArg_clause] using hbd
      have hget : trSub[c]? = some trSub[c] := List.getElem?_eq_getElem (by omega)
      rw [substTraitArg_clause, hget, Option.getD_some]
      exact htr trSub[c] (List.getElem_mem _)
    | .concrete r assocs, hbd, hcov => by
      rw [inBoundsTraitArg_concrete, List.all_eq_true] at hbd
      rw [assocCoveredTraitArg_concrete] at hcov
      rw [substTraitArg_concrete, inBoundsTraitArg_concrete, List.all_eq_true]
      intro p hp
      simp only [List.mem_map] at hp
      rcases hp with ⟨⟨aid, a⟩, ha, rfl⟩
      have h1 : sizeOf (aid, a) < sizeOf assocs := List.sizeOf_lt_of_mem ha
      have h2 : sizeOf a < sizeOf (aid, a) := by simp_wf; omega
      have h3 : sizeOf assocs < sizeOf (TraitArg.concrete r assocs) := by
        simp [TraitArg.concrete.sizeOf_spec]; omega
      exact inBounds_subst htyLen hty htrLen htr hassoc a (hbd (aid, a) ha) (hcov (aid, a) ha)
  termination_by tr _ _ => sizeOf tr
  decreasing_by
    omega
end

end TyApp

/-- Cycle-stub-free invariant for syntactic `TyApp`s, mirroring `TyApp.TraitRefsWf` for
    `ResolvedTraitRefAll (fun x => x.isCycleStub = false)`. -/
def TyAppNoCycleStubs : TyApp → Prop
  | .base _ => True
  | .assoc _ _ => True
  | .poly _ ts _ trs => TyAppNoCycleStubsList ts ∧ TyAppNoCycleStubsTraitArgs trs
  | .polyNoTrees _ ts _ trs => TyAppNoCycleStubsList ts ∧ TyAppNoCycleStubsTraitArgs trs
where
  TyAppNoCycleStubsList : List TyApp → Prop
    | [] => True
    | t :: ts => TyAppNoCycleStubs t ∧ TyAppNoCycleStubsList ts
  TyAppNoCycleStubsTraitArg : TraitArg TyApp → Prop
    | .clause _ => True
    | .concrete r assocs =>
      LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r ∧
      TyAppNoCycleStubsAssocs assocs
  TyAppNoCycleStubsTraitArgs : List (TraitArg TyApp) → Prop
    | [] => True
    | tr :: trs => TyAppNoCycleStubsTraitArg tr ∧ TyAppNoCycleStubsTraitArgs trs
  TyAppNoCycleStubsAssocs : List (Nat × TyApp) → Prop
    | [] => True
    | (_, a) :: rest => TyAppNoCycleStubs a ∧ TyAppNoCycleStubsAssocs rest

@[simp] theorem tyAppNoCycleStubs_base (i : Nat) :
    TyAppNoCycleStubs (.base i) := trivial

@[simp] theorem tyAppNoCycleStubs_assoc (c aid : Nat) :
    TyAppNoCycleStubs (.assoc c aid) := trivial

@[simp] theorem tyAppNoCycleStubsTraitArg_clause (c : Nat) :
    TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg (.clause c) := trivial

theorem tyAppNoCycleStubsList_iff_all (ts : List TyApp) :
    TyAppNoCycleStubs.TyAppNoCycleStubsList ts ↔ ∀ t ∈ ts, TyAppNoCycleStubs t := by
  induction ts with
  | nil => simp [TyAppNoCycleStubs.TyAppNoCycleStubsList]
  | cons t ts ih =>
    simp only [TyAppNoCycleStubs.TyAppNoCycleStubsList, List.mem_cons, forall_eq_or_imp, ih]

theorem tyAppNoCycleStubsAssocs_iff_all (assocs : List (Nat × TyApp)) :
    TyAppNoCycleStubs.TyAppNoCycleStubsAssocs assocs ↔ ∀ p ∈ assocs, TyAppNoCycleStubs p.2 := by
  induction assocs with
  | nil => simp [TyAppNoCycleStubs.TyAppNoCycleStubsAssocs]
  | cons p rest ih =>
    rcases p with ⟨aid, a⟩
    simp only [TyAppNoCycleStubs.TyAppNoCycleStubsAssocs, List.mem_cons, forall_eq_or_imp, ih]

theorem tyAppNoCycleStubsTraitArgs_iff_all (trs : List (TraitArg TyApp)) :
    TyAppNoCycleStubs.TyAppNoCycleStubsTraitArgs trs ↔
      ∀ tr ∈ trs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg tr := by
  induction trs with
  | nil => simp [TyAppNoCycleStubs.TyAppNoCycleStubsTraitArgs]
  | cons tr trs ih =>
    simp only [TyAppNoCycleStubs.TyAppNoCycleStubsTraitArgs, List.mem_cons, forall_eq_or_imp, ih]

@[simp] theorem tyAppNoCycleStubsTraitArg_concrete {r : ResolvedTraitRef}
    {assocs : List (Nat × TyApp)} :
    TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg (.concrete r assocs) ↔
      LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r ∧
      ∀ p ∈ assocs, TyAppNoCycleStubs p.2 := by
  simp [TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg, tyAppNoCycleStubsAssocs_iff_all]

theorem tyAppNoCycleStubs_poly {id : PolyTyId} {ts : List TyApp} {cs : List Int}
    {trs : List (TraitArg TyApp)} :
    TyAppNoCycleStubs (.poly id ts cs trs) ↔
      (∀ t ∈ ts, TyAppNoCycleStubs t) ∧
      (∀ tr ∈ trs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg tr) := by
  simp [TyAppNoCycleStubs, tyAppNoCycleStubsList_iff_all, tyAppNoCycleStubsTraitArgs_iff_all]

theorem tyAppNoCycleStubs_polyNoTrees {id : PolyTyId} {ts : List TyApp} {cs : List Int}
    {trs : List (TraitArg TyApp)} :
    TyAppNoCycleStubs (.polyNoTrees id ts cs trs) ↔
      (∀ t ∈ ts, TyAppNoCycleStubs t) ∧
      (∀ tr ∈ trs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg tr) := by
  simp [TyAppNoCycleStubs, tyAppNoCycleStubsList_iff_all, tyAppNoCycleStubsTraitArgs_iff_all]

@[simp] theorem tyAppNoCycleStubs_polyWith {nst : Bool} {id : PolyTyId}
    {ts : List TyApp} {cs : List Int} {trs : List (TraitArg TyApp)} :
    TyAppNoCycleStubs (TyApp.polyWith nst id ts cs trs) ↔
      (∀ t ∈ ts, TyAppNoCycleStubs t) ∧
      (∀ tr ∈ trs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg tr) := by
  cases nst <;> simp [tyAppNoCycleStubs_poly, tyAppNoCycleStubs_polyNoTrees]

@[simp] theorem tyAppNoCycleStubs_withNst (nst : Bool) (t : TyApp) :
    TyAppNoCycleStubs (t.withNst nst) ↔ TyAppNoCycleStubs t := by
  cases t <;> cases nst <;> simp [TyApp.withNst, tyAppNoCycleStubs_poly, tyAppNoCycleStubs_polyNoTrees]

theorem tyAppNoCycleStubs_ofPoly {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (id : PolyTyId) :
    TyAppNoCycleStubs (TyApp.ofPoly κ id) := by
  rw [TyApp.ofPoly, tyAppNoCycleStubs_poly]
  refine ⟨?_, ?_⟩
  · intro t ht
    simp only [List.mem_map] at ht
    rcases ht with ⟨i, _, rfl⟩
    trivial
  · intro tr htr
    simp only [List.mem_map] at htr
    rcases htr with ⟨c, _, rfl⟩
    trivial

mutual
  theorem tyAppNoCycleStubs_subst
      {tySub : List TyApp} {cSub : List Int} {trSub : List (TraitArg TyApp)}
      {assocSub : Nat → Nat → Option TyApp}
      (hty : ∀ a ∈ tySub, TyAppNoCycleStubs a)
      (htr : ∀ tr ∈ trSub, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg tr)
      (hassoc : ∀ c aid a, assocSub c aid = some a → TyAppNoCycleStubs a) :
      ∀ t : TyApp, TyAppNoCycleStubs t → TyAppNoCycleStubs (t.subst tySub cSub trSub assocSub)
    | .base i, _ => by
      unfold TyApp.subst
      cases h : tySub[i]? with
      | none => trivial
      | some a => exact hty a (List.mem_of_getElem? h)
    | .assoc c aid, _ => by
      unfold TyApp.subst
      cases h : assocSub c aid with
      | none =>
        dsimp only
        cases trSub[c]? with
        | none => trivial
        | some ta => cases ta <;> trivial
      | some a => exact hassoc c aid a h
    | .poly id ts cs trs, hnc => by
      rw [tyAppNoCycleStubs_poly] at hnc
      rw [TyApp.subst_poly, tyAppNoCycleStubs_poly]
      refine ⟨?_, ?_⟩
      · intro t' ht'
        simp only [List.mem_map] at ht'
        rcases ht' with ⟨t0, ht0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem ht0
        exact tyAppNoCycleStubs_subst hty htr hassoc t0 (hnc.1 t0 ht0)
      · intro tr' htr'
        simp only [List.mem_map] at htr'
        rcases htr' with ⟨tr0, htr0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem htr0
        exact tyAppNoCycleStubsTraitArg_subst hty htr hassoc tr0 (hnc.2 tr0 htr0)
    | .polyNoTrees id ts cs trs, hnc => by
      rw [tyAppNoCycleStubs_polyNoTrees] at hnc
      rw [TyApp.subst_polyNoTrees, tyAppNoCycleStubs_polyNoTrees]
      refine ⟨?_, ?_⟩
      · intro t' ht'
        simp only [List.mem_map] at ht'
        rcases ht' with ⟨t0, ht0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem ht0
        exact tyAppNoCycleStubs_subst hty htr hassoc t0 (hnc.1 t0 ht0)
      · intro tr' htr'
        simp only [List.mem_map] at htr'
        rcases htr' with ⟨tr0, htr0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem htr0
        exact tyAppNoCycleStubsTraitArg_subst hty htr hassoc tr0 (hnc.2 tr0 htr0)
  termination_by t _ => sizeOf t
  decreasing_by
    all_goals (simp_wf; try omega)

  theorem tyAppNoCycleStubsTraitArg_subst
      {tySub : List TyApp} {cSub : List Int} {trSub : List (TraitArg TyApp)}
      {assocSub : Nat → Nat → Option TyApp}
      (hty : ∀ a ∈ tySub, TyAppNoCycleStubs a)
      (htr : ∀ tr ∈ trSub, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg tr)
      (hassoc : ∀ c aid a, assocSub c aid = some a → TyAppNoCycleStubs a) :
      ∀ tr : TraitArg TyApp, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg tr →
        TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg
          (TyApp.subst.substTraitArg tySub cSub trSub assocSub tr)
    | .clause c, _ => by
      simp only [TyApp.substTraitArg_clause]
      cases h : trSub[c]? with
      | none => trivial
      | some tr' => exact htr tr' (List.mem_of_getElem? h)
    | .concrete r assocs, hnc => by
      rw [tyAppNoCycleStubsTraitArg_concrete] at hnc
      rw [TyApp.substTraitArg_concrete, tyAppNoCycleStubsTraitArg_concrete]
      refine ⟨hnc.1, ?_⟩
      intro p hp
      simp only [List.mem_map] at hp
      rcases hp with ⟨⟨aid, a⟩, ha, rfl⟩
      have h1 : sizeOf (aid, a) < sizeOf assocs := List.sizeOf_lt_of_mem ha
      have h2 : sizeOf a < sizeOf (aid, a) := by simp_wf; omega
      have h3 : sizeOf assocs < sizeOf (TraitArg.concrete r assocs) := by
        simp [TraitArg.concrete.sizeOf_spec]; omega
      exact tyAppNoCycleStubs_subst hty htr hassoc a (hnc.2 (aid, a) ha)
  termination_by tr _ => sizeOf tr
  decreasing_by
    omega
end

namespace TyApp

/-- Resolve a list of `TraitArg TyApp` under `κ` into `ResolvedTraitRef`s. -/
def resolveTraitArgs? (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) :
    List (TraitArg TyApp) → Except String (List ResolvedTraitRef)
  | [] => pure []
  | tr :: rest => do
    let r ← TraitArg.resolve? κ tr
    let rs ← resolveTraitArgs? T pc κ rest
    pure (r :: rs)

mutual
  /-- Resolve a syntactic `TyApp` under `κ` into a `ResolvedTy`. -/
  def resolve? (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
      (t : TyApp) (allowPo : Bool := false) (fuel : Nat := 64) :
      Except String ResolvedTy :=
    match t with
    | .base i =>
      match κ.tyArgs[i]? with
      | some I =>
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else pure I.resolvedTy
      | none => throw s!"missing base type arg {i}"
    | .assoc c a =>
      match κ.traitArgs[c]?.bind (·.assocSem a) with
      | some I =>
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only assoc type {a} on clause {c} cannot be used by value"
        else Pure.pure I.resolvedTy
      | none => throw s!"missing assoc type {a} on trait clause {c}"
    | .poly id tyApps cArgs trArgs => do
      let rTys ← resolveList? T pc κ tyApps true fuel
      let rTrs ← resolveTraitArgs? T pc κ trArgs
      MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
        id allowPo fuel
    | .polyNoTrees id tyApps cArgs trArgs => do
      let rTys ← resolveList? T pc κ tyApps true fuel
      let rTrs ← resolveTraitArgs? T pc κ trArgs
      MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
        id allowPo fuel

  /-- Resolve a list of `TyApp`s under `κ`. -/
  def resolveList? (T : Type) [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
      (ts : List TyApp) (allowPo : Bool := false) (fuel : Nat := 64) :
      Except String (List ResolvedTy) :=
    match ts with
    | [] => pure []
    | t :: rest => do
      let r ← resolve? T pc κ t allowPo fuel
      let rs ← resolveList? T pc κ rest allowPo fuel
      pure (r :: rs)
end

theorem resolve?_polyWith {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (allowPo : Bool := false) (fuel : Nat := 64) :
    resolve? T pc κ (polyWith nst id tyApps cArgs trArgs) allowPo fuel = (do
      let rTys ← resolveList? T pc κ tyApps true fuel
      let rTrs ← resolveTraitArgs? T pc κ trArgs
      MiniRust.Poly.resolvePoly? T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
        id allowPo fuel) := by
  cases nst <;> rfl

private theorem resolveList?_range_base {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (fuel : Nat) :
    ∀ (xs : List (SemTyInterp T GF pc)) (k : Nat),
      (∀ (j : Nat) (hj : j < xs.length), κ.tyArgs[k + j]? = some (xs[j]'hj)) →
      resolveList? T pc κ ((List.range' k xs.length).map .base) true fuel =
        Except.ok (xs.map (·.resolvedTy))
  | [], k, _ => rfl
  | x :: xs, k, hk => by
    have hx0 : κ.tyArgs[k]? = some x := by
      have h := hk 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h
      exact h
    have hrest : ∀ (j : Nat) (hj : j < xs.length), κ.tyArgs[(k + 1) + j]? = some (xs[j]'hj) := by
      intro j hj
      have h := hk (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
    have ih := resolveList?_range_base pc κ fuel xs (k + 1) hrest
    simp only [List.length_cons, List.range'_succ, List.map_cons, resolveList?, resolve?,
      hx0, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind,
      Pure.pure, Except.pure, ih]

private theorem resolveTraitArgs?_range_clause {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) :
    ∀ (xs : List (TraitClauseSpec T GF pc)) (k : Nat),
      (∀ (j : Nat) (hj : j < xs.length), κ.traitArgs[k + j]? = some (xs[j]'hj)) →
      resolveTraitArgs? T pc κ ((List.range' k xs.length).map .clause) =
        Except.ok (xs.map (·.resolvedRef))
  | [], k, _ => rfl
  | x :: xs, k, hk => by
    have hx0 : κ.traitArgs[k]? = some x := by
      have h := hk 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at h
      exact h
    have hrest : ∀ (j : Nat) (hj : j < xs.length), κ.traitArgs[(k + 1) + j]? = some (xs[j]'hj) := by
      intro j hj
      have h := hk (j + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h
    have ih := resolveTraitArgs?_range_clause pc κ xs (k + 1) hrest
    simp only [List.length_cons, List.range'_succ, List.map_cons, resolveTraitArgs?,
      TraitArg.resolve?, hx0, Option.map_some, bind, Except.bind, Pure.pure, Except.pure, ih]

theorem resolve?_ofPoly {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (id : PolyTyId) (allowPo : Bool := false) (fuel : Nat := 64) :
    resolve? T pc κ (ofPoly κ id) allowPo fuel = κ.resolvePoly? id allowPo fuel := by
  unfold ofPoly resolve?
  rw [List.range_eq_range', resolveList?_range_base pc κ fuel κ.tyArgs 0 (fun j hj => by
    simp only [Nat.zero_add, List.getElem?_eq_getElem hj])]
  rw [List.range_eq_range', resolveTraitArgs?_range_clause pc κ κ.traitArgs 0 (fun j hj => by
    simp only [Nat.zero_add, List.getElem?_eq_getElem hj])]
  rfl

theorem resolveTraitArgs?_wf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) :
    ∀ {trs : List (TraitArg TyApp)} {rs : List ResolvedTraitRef},
      (∀ tr ∈ trs, TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog tr) →
      resolveTraitArgs? T pc κ trs = Except.ok rs →
      ∀ r ∈ rs, LLBC.Poly.ResolvedTraitRefWf T pc.env.prog r
  | [], rs, _, h => by
    simp only [resolveTraitArgs?, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; intro r hr; cases hr
  | tr :: trs, rs, hwf, h => by
    unfold resolveTraitArgs? at h
    obtain ⟨r, hr, hrest⟩ := except_bind_ok h
    obtain ⟨rs', hrs', hret⟩ := except_bind_ok hrest
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
    subst hret
    have hr_wf : LLBC.Poly.ResolvedTraitRefWf T pc.env.prog r := by
      cases tr with
      | clause c =>
        unfold TraitArg.resolve? at hr
        cases hc : κ.traitArgs[c]? with
        | none => simp [hc, throw, throwThe, MonadExceptOf.throw] at hr
        | some s =>
          simp only [hc, Option.map_some, Pure.pure, Except.pure, Except.ok.injEq] at hr
          subst hr; exact s.refWf
      | concrete r0 assocs =>
        simp only [TraitArg.resolve?, Pure.pure, Except.pure, Except.ok.injEq] at hr
        subst hr
        exact (traitRefsWfTraitArg_concrete.mp (hwf (.concrete r0 assocs) (by simp))).1
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hr_wf
    · exact resolveTraitArgs?_wf pc κ (fun y hy => hwf y (List.mem_cons_of_mem _ hy)) hrs' x hx

mutual
  theorem resolve?_wf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
      {t : TyApp} {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
      (htr : TraitRefsWf T pc.env.prog t)
      (h : resolve? T pc κ t allowPo fuel = Except.ok r) :
      LLBC.Poly.ResolvedTyWf T pc.env.prog r := by
    cases t with
    | base i =>
      unfold resolve? at h
      cases hget : κ.tyArgs[i]? with
      | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at h
      | some I =>
        rw [hget] at h; dsimp only at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
          subst h; exact I.tyWf
    | assoc c a =>
      unfold resolve? at h
      cases hget : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at h
      | some I =>
        rw [hget] at h; dsimp only at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
          subst h; exact I.tyWf
    | poly id tyApps cArgs trArgs =>
      unfold resolve? at h
      obtain ⟨rTys, hlist, hrest⟩ := except_bind_ok h
      obtain ⟨rTrs, htrArgs, hres⟩ := except_bind_ok hrest
      rw [traitRefsWf_poly] at htr
      have hrTys := resolveList?_wf pc κ htr.1 hlist
      have hrTrs := resolveTraitArgs?_wf pc κ htr.2 htrArgs
      exact LLBC.Poly.resolvePoly?_wf pc.oracleValid pc.polyTysWf
        (LLBC.Poly.MonoEnvWf.of_empty_parents rfl hrTys hrTrs (fun _ h => by cases h)) hres
    | polyNoTrees id tyApps cArgs trArgs =>
      unfold resolve? at h
      obtain ⟨rTys, hlist, hrest⟩ := except_bind_ok h
      obtain ⟨rTrs, htrArgs, hres⟩ := except_bind_ok hrest
      rw [traitRefsWf_polyNoTrees] at htr
      have hrTys := resolveList?_wf pc κ htr.1 hlist
      have hrTrs := resolveTraitArgs?_wf pc κ htr.2 htrArgs
      exact LLBC.Poly.resolvePoly?_wf pc.oracleValid pc.polyTysWf
        (LLBC.Poly.MonoEnvWf.of_empty_parents rfl hrTys hrTrs (fun _ h => by cases h)) hres

  theorem resolveList?_wf {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
      {ts : List TyApp} {allowPo : Bool} {fuel : Nat} {rs : List ResolvedTy}
      (htr : ∀ t ∈ ts, TraitRefsWf T pc.env.prog t)
      (h : resolveList? T pc κ ts allowPo fuel = Except.ok rs) :
      ∀ r ∈ rs, LLBC.Poly.ResolvedTyWf T pc.env.prog r := by
    cases ts with
    | nil =>
      simp only [resolveList?, Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h; intro r hr; cases hr
    | cons t ts =>
      unfold resolveList? at h
      obtain ⟨r, hr, hrest⟩ := except_bind_ok h
      obtain ⟨rs', hrs', hret⟩ := except_bind_ok hrest
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact resolve?_wf pc κ (htr t (by simp)) hr
      · exact resolveList?_wf pc κ (fun y hy => htr y (List.mem_cons_of_mem _ hy)) hrs' x hx
end

theorem resolveTraitArgs?_noCycleStubs {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) :
    ∀ {trs : List (TraitArg TyApp)} {rs : List ResolvedTraitRef},
      (∀ tr ∈ trs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg tr) →
      resolveTraitArgs? T pc κ trs = .ok rs →
      ∀ r ∈ rs, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r
  | [], rs, _, h => by
    simp only [resolveTraitArgs?, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; intro r hr; cases hr
  | tr :: trs, rs, hnc, h => by
    unfold resolveTraitArgs? at h
    obtain ⟨r, hr, hrest⟩ := except_bind_ok h
    obtain ⟨rs', hrs', hret⟩ := except_bind_ok hrest
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
    subst hret
    have hr_nc : LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r := by
      cases tr with
      | clause c =>
        unfold TraitArg.resolve? at hr
        cases hc : κ.traitArgs[c]? with
        | none => simp [hc, throw, throwThe, MonadExceptOf.throw] at hr
        | some s =>
          simp only [hc, Option.map_some, Pure.pure, Except.pure, Except.ok.injEq] at hr
          subst hr
          exact traitRefAllTy_to_resolvedTraitRefAll_local s.noCycleStubs
      | concrete r0 assocs =>
        simp only [TraitArg.resolve?, Pure.pure, Except.pure, Except.ok.injEq] at hr
        subst hr
        exact (tyAppNoCycleStubsTraitArg_concrete.mp (hnc (.concrete r0 assocs) (by simp))).1
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hr_nc
    · exact resolveTraitArgs?_noCycleStubs κ (fun y hy => hnc y (List.mem_cons_of_mem _ hy)) hrs' x hx

mutual
  theorem resolve?_isCycleStub_false {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
      {t : TyApp} {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
      (hnc : TyAppNoCycleStubs t)
      (h : resolve? T pc κ t allowPo fuel = .ok r) :
      r.isCycleStub = false := by
    cases t with
    | base i =>
      unfold resolve? at h
      cases hget : κ.tyArgs[i]? with
      | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at h
      | some I =>
        rw [hget] at h; dsimp only at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
          subst h; exact I.isCycleStub_false
    | assoc c a =>
      unfold resolve? at h
      cases hget : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => simp [hget, throw, throwThe, MonadExceptOf.throw] at h
      | some I =>
        rw [hget] at h; dsimp only at h
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
          subst h; exact I.isCycleStub_false
    | poly id tyApps cArgs trArgs =>
      unfold resolve? at h
      obtain ⟨rTys, hlist, hrest⟩ := except_bind_ok h
      obtain ⟨rTrs, htrArgs, hres⟩ := except_bind_ok hrest
      rw [tyAppNoCycleStubs_poly] at hnc
      have hrTys := resolveList?_isCycleStub_false κ hnc.1 hlist
      have hrTrs := resolveTraitArgs?_noCycleStubs κ hnc.2 htrArgs
      exact LLBC.Poly.resolvePoly?_isCycleStub_false pc.noCycleStubs
        ⟨hrTys, hrTrs, fun _ h => by cases h⟩ hres
    | polyNoTrees id tyApps cArgs trArgs =>
      unfold resolve? at h
      obtain ⟨rTys, hlist, hrest⟩ := except_bind_ok h
      obtain ⟨rTrs, htrArgs, hres⟩ := except_bind_ok hrest
      rw [tyAppNoCycleStubs_polyNoTrees] at hnc
      have hrTys := resolveList?_isCycleStub_false κ hnc.1 hlist
      have hrTrs := resolveTraitArgs?_noCycleStubs κ hnc.2 htrArgs
      exact LLBC.Poly.resolvePoly?_isCycleStub_false pc.noCycleStubs
        ⟨hrTys, hrTrs, fun _ h => by cases h⟩ hres

  theorem resolveList?_isCycleStub_false {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
      {ts : List TyApp} {allowPo : Bool} {fuel : Nat} {rs : List ResolvedTy}
      (hnc : ∀ t ∈ ts, TyAppNoCycleStubs t)
      (h : resolveList? T pc κ ts allowPo fuel = .ok rs) :
      ∀ r ∈ rs, r.isCycleStub = false := by
    cases ts with
    | nil =>
      simp only [resolveList?, Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h; intro r hr; cases hr
    | cons t ts =>
      unfold resolveList? at h
      obtain ⟨r, hr, hrest⟩ := except_bind_ok h
      obtain ⟨rs', hrs', hret⟩ := except_bind_ok hrest
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact resolve?_isCycleStub_false κ (hnc t (by simp)) hr
      · exact resolveList?_isCycleStub_false κ (fun y hy => hnc y (List.mem_cons_of_mem _ hy)) hrs' x hx
end

theorem resolveTraitArgs?_subst {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (trs : List (TraitArg TyApp))
    (hbd : ∀ tr ∈ trs, inBounds.inBoundsTraitArg κ_callee.tyArgs.length κ_callee.traitArgs.length tr = true) :
    (resolveTraitArgs? T pc κ_callee trs).toOption =
      (resolveTraitArgs? T pc κ_caller (trs.map (subst.substTraitArg tySub cSub trSub assocSub))).toOption := by
  induction trs with
  | nil => rfl
  | cons tr trs ih =>
    have hhead : (TraitArg.resolve? κ_callee tr).toOption =
        (TraitArg.resolve? κ_caller (subst.substTraitArg tySub cSub trSub assocSub tr)).toOption := by
      cases tr with
      | clause c =>
        have hc : c < κ_callee.traitArgs.length := by
          simpa [inBounds.inBoundsTraitArg] using hbd (.clause c) (by simp)
        have h1 : κ_callee.traitArgs[c]? = some κ_callee.traitArgs[c] := List.getElem?_eq_getElem hc
        have h2 : trSub[c]? = some trSub[c] := List.getElem?_eq_getElem (by omega)
        rw [substTraitArg_clause, h2, Option.getD_some]
        have hlhs : TraitArg.resolve? κ_callee (.clause c) =
            Pure.pure κ_callee.traitArgs[c].resolvedRef := by
          simp [TraitArg.resolve?, h1]
        rw [hlhs, htr c κ_callee.traitArgs[c] trSub[c] h1 h2]
      | concrete r assocs =>
        simp [TraitArg.resolve?, substTraitArg_concrete]
    have htail := ih (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, resolveTraitArgs?]
    refine except_bind_toOption_congr hhead (fun r => ?_)
    exact except_bind_toOption_congr htail (fun rs => rfl)

mutual
  /-- `TyApp.resolve?` commutes (up to `.toOption` outcome) with `TyApp.subst` when
      `κ_callee`'s `tyArgs`, `traitArgs`, and `assocSem` match `tySub`, `trSub`, and `assocSub`
      under `κ_caller` and every `.assoc` node in `t` is covered by `AssocCovered`. -/
  theorem resolve?_subst {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) {sem : SemCtx T GF pc}
      (κ_caller κ_callee : InstCtx T GF pc sem)
      (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
      (fuel : Nat)
      (htyLen : κ_callee.tyArgs.length = tySub.length)
      (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
        κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
        ∀ allowPo, (resolve? T pc κ_caller a allowPo fuel).toOption =
          if I.resolvedTy.isPointeeOnly && !allowPo then none
          else some I.resolvedTy)
      (htrLen : κ_callee.traitArgs.length = trSub.length)
      (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
        κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
        TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
      (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
        match assocSub c aid with
        | some a =>
          ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
            ∀ allowPo, (resolve? T pc κ_caller a allowPo fuel).toOption =
              if I.resolvedTy.isPointeeOnly && !allowPo then none
              else some I.resolvedTy
        | none =>
          match trSub[c]? with
          | some (.clause c') =>
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid)
          | _ => True)
      (t : TyApp) (allowPo : Bool)
      (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
      (hcov : t.AssocCovered trSub assocSub) :
      (resolve? T pc κ_callee t allowPo fuel).toOption =
        (resolve? T pc κ_caller (t.subst tySub cSub trSub assocSub) allowPo fuel).toOption := by
    cases t with
    | base i =>
      have hi : i < κ_callee.tyArgs.length := by simpa [inBounds] using hbd
      have hi' : i < tySub.length := by omega
      have h1 : κ_callee.tyArgs[i]? = some κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : tySub[i]? = some tySub[i] := List.getElem?_eq_getElem hi'
      unfold subst
      rw [h2, Option.getD_some]
      have hlhs : (resolve? T pc κ_callee (.base i) allowPo fuel).toOption =
          if κ_callee.tyArgs[i].resolvedTy.isPointeeOnly && !allowPo then none
          else some κ_callee.tyArgs[i].resolvedTy := by
        unfold resolve?; rw [h1]; dsimp only; split <;> rfl
      rw [hlhs]
      exact (hty i κ_callee.tyArgs[i] tySub[i] h1 h2 allowPo).symm
    | assoc c aid =>
      have hc : c < κ_callee.traitArgs.length := by simpa [inBounds] using hbd
      have hcov' : assocSub c aid ≠ none ∨ (∃ c', trSub[c]? = some (.clause c')) := by
        simpa [assocCovered_assoc] using hcov
      have hspec := hassoc c aid hc
      unfold subst
      cases ha : assocSub c aid with
      | some a =>
        rw [ha] at hspec
        obtain ⟨I, hI, hres⟩ := hspec
        dsimp only
        have hlhs : (resolve? T pc κ_callee (.assoc c aid) allowPo fuel).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy := by
          unfold resolve?; rw [hI]; dsimp only; split <;> rfl
        rw [hlhs]
        exact (hres allowPo).symm
      | none =>
        rw [ha] at hspec hcov'
        rcases hcov' with hne | ⟨c', hc'⟩
        · exact absurd rfl hne
        · rw [hc'] at hspec ⊢
          dsimp only
          unfold resolve?
          rw [hspec]
          cases κ_caller.traitArgs[c']?.bind (·.assocSem aid) with
          | none => rfl
          | some I => dsimp only; split <;> rfl
    | poly id ts cs trs =>
      rw [inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
      rw [assocCovered_poly] at hcov
      rw [subst_poly]
      have hlist := resolveList?_subst pc κ_caller κ_callee tySub cSub trSub assocSub fuel
        htyLen hty htrLen htr hassoc ts true hbd.1 hcov.1
      have htrs := resolveTraitArgs?_subst pc κ_caller κ_callee tySub cSub trSub assocSub
        htrLen htr trs hbd.2
      unfold resolve?
      refine except_bind_toOption_congr hlist (fun rTys => ?_)
      exact except_bind_toOption_congr htrs (fun _ => rfl)
    | polyNoTrees id ts cs trs =>
      rw [inBounds_polyNoTrees, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
      rw [assocCovered_polyNoTrees] at hcov
      rw [subst_polyNoTrees]
      have hlist := resolveList?_subst pc κ_caller κ_callee tySub cSub trSub assocSub fuel
        htyLen hty htrLen htr hassoc ts true hbd.1 hcov.1
      have htrs := resolveTraitArgs?_subst pc κ_caller κ_callee tySub cSub trSub assocSub
        htrLen htr trs hbd.2
      unfold resolve?
      refine except_bind_toOption_congr hlist (fun rTys => ?_)
      exact except_bind_toOption_congr htrs (fun _ => rfl)

  theorem resolveList?_subst {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) {sem : SemCtx T GF pc}
      (κ_caller κ_callee : InstCtx T GF pc sem)
      (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
      (fuel : Nat)
      (htyLen : κ_callee.tyArgs.length = tySub.length)
      (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
        κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
        ∀ allowPo, (resolve? T pc κ_caller a allowPo fuel).toOption =
          if I.resolvedTy.isPointeeOnly && !allowPo then none
          else some I.resolvedTy)
      (htrLen : κ_callee.traitArgs.length = trSub.length)
      (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
        κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
        TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
      (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
        match assocSub c aid with
        | some a =>
          ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
            ∀ allowPo, (resolve? T pc κ_caller a allowPo fuel).toOption =
              if I.resolvedTy.isPointeeOnly && !allowPo then none
              else some I.resolvedTy
        | none =>
          match trSub[c]? with
          | some (.clause c') =>
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid)
          | _ => True)
      (ts : List TyApp) (allowPo : Bool)
      (hbd : ∀ t ∈ ts, t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
      (hcov : ∀ t ∈ ts, t.AssocCovered trSub assocSub) :
      (resolveList? T pc κ_callee ts allowPo fuel).toOption =
        (resolveList? T pc κ_caller (ts.map (subst tySub cSub trSub assocSub)) allowPo fuel).toOption := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      have ht := resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub fuel
        htyLen hty htrLen htr hassoc t allowPo (hbd t (by simp)) (hcov t (by simp))
      have hts := resolveList?_subst pc κ_caller κ_callee tySub cSub trSub assocSub fuel
        htyLen hty htrLen htr hassoc ts allowPo
        (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
        (fun y hy => hcov y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, resolveList?]
      refine except_bind_toOption_congr ht (fun r => ?_)
      exact except_bind_toOption_congr hts (fun rs => rfl)
end

end TyApp

end TyAppSection

/-! ## Section 1b: Shared Pure Helpers for `.TraitType` & `TraitArg` Construction -/

section TraitTypeHelpers

/-- `true` only for pure scalar types (`Bool`, `Int`, `()`, `VTablePtr`, `DynMetadata`) where
    `concretizesResolvedTy` is exact (covers `Pointee::Metadata` for thin, slice, and
    trait-object types). -/
def isPureScalarTy : Ty → Bool
  | .Bool => true
  | .Int _ => true
  | .Tuple [] _ none => true
  | .Ptr (.VTablePtr _) => true
  | .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull => true
  | _ => false

/-- Resolve polymorphic const and trait-reference arguments under a monomorphization environment. -/
def resolveConstsAndTraits (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (cArgs : List PolyConst) (trArgs : List TraitRefId) (fuel : Nat := 63) :
    Except String (List Int × List ResolvedTraitRef) := do
  let mConsts ← forIn cArgs ([] : List Int) fun c acc =>
    return ForInStep.yield (acc ++ [← resolveConstInt? T bundle env c fuel])
  let rTraits ← forIn trArgs ([] : List ResolvedTraitRef) fun tr acc => do
    let rtr ← resolveTraitRef? T bundle env tr fuel
    return ForInStep.yield (acc ++ [rtr])
  Pure.pure (mConsts, rTraits)

/-- Bounded-fuel helper for `buildTraitArg`, recursively preserving `assocTys` for nested
    `.Impl` trait arguments `(trRefs.zip implTrs)` up to depth `fuel`. -/
def buildTraitArgAux (fuel : Nat) (bundle : PolyBundle) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (trId : TraitRefId) (rTr : ResolvedTraitRef) :
    TraitArg TyApp :=
  match getTraitRefDef? bundle trId with
  | .ok (.Clause 0 c _) =>
    match trArgs[c]? with
    | some ta => ta
    | none => .concrete rTr []
  | .ok (.TraitImpl implId _ tArgs _ trRefs) =>
    match rTr with
    | .Impl implId' _ implConsts implTrs =>
      if implId == implId' then
        match findTraitImpl? bundle implId with
        | .ok timpl =>
          let nestedTrs :=
            match fuel with
            | 0 => implTrs.map fun r => .concrete r []
            | fuel' + 1 =>
              if trRefs.length == implTrs.length then
                (trRefs.zip implTrs).map fun (subId, subR) =>
                  buildTraitArgAux fuel' bundle tyApps cArgs trArgs subId subR
              else
                implTrs.map fun r => .concrete r []
          .concrete rTr (timpl.types.map fun (aid, pty) =>
            (aid, TyApp.poly pty (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs)
              implConsts nestedTrs))
        | .error _ => .concrete rTr []
      else .concrete rTr []
    | _ => .concrete rTr []
  | _ => .concrete rTr []

/-- Construct a syntactic `TraitArg TyApp` for `trId` and its resolved ref `rTr` under
    `(tyApps, cArgs, trArgs)`, preserving clause variables and concrete impl associated types
    (including nested `.Impl` trait args up to depth 16). -/
def buildTraitArg (bundle : PolyBundle) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (trId : TraitRefId) (rTr : ResolvedTraitRef) :
    TraitArg TyApp :=
  buildTraitArgAux 16 bundle tyApps cArgs trArgs trId rTr

/-- Map `buildTraitArg` pairwise over `(trIds.zip rTrs)`. -/
def buildTraitArgs (bundle : PolyBundle) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (trIds : List TraitRefId) (rTrs : List ResolvedTraitRef) :
    List (TraitArg TyApp) :=
  (trIds.zip rTrs).map fun (trId, rTr) =>
    buildTraitArg bundle tyApps cArgs trArgs trId rTr

/-- Canonical syntactic sub-applications for an ADT's type arguments `tArgs`,
    wrapping parameters that do not require `poTree` in `TyApp.polyNoTrees` to match `resolvePoly?`. -/
def mkAdtSubApps (bundle : PolyBundle) (adt : PolyAdtDecl) (tArgs : List PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (needSelfTrees : Bool := true) : List TyApp :=
  tArgs.zipIdx.map fun (tid, idx) =>
    let nst := needSelfTrees && bundle.hasPointeeOnly &&
      adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)
    TyApp.polyWith nst tid tyApps cArgs trArgs

theorem mkAdtSubApps_length (bundle : PolyBundle) (adt : PolyAdtDecl) (tArgs : List PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (needSelfTrees : Bool := true) :
    (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs needSelfTrees).length = tArgs.length := by
  simp [mkAdtSubApps]

theorem mkAdtSubApps_eq_map_of_all_byVal (bundle : PolyBundle) (adt : PolyAdtDecl)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (h : bundle.hasPointeeOnly = true ∧
      ∀ idx < tArgs.length, adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true) = true) :
    mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs =
      tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs) := by
  apply List.ext_getElem
  · simp [mkAdtSubApps]
  · intro i _ hi2
    simp only [mkAdtSubApps, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    have hbv := h.2 i (by simp only [List.length_map] at hi2; exact hi2)
    simp [h.1, hbv]

theorem mkAdtSubApps_traitRefsWf {T : Type} [Target T] {prog : Program}
    (bundle : PolyBundle) (adt : PolyAdtDecl) (tArgs : List PolyTyId)
    {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, TyApp.TraitRefsWf T prog t)
    (htr : ∀ ta ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T prog ta)
    (needSelfTrees : Bool := true) :
    ∀ x ∈ mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs needSelfTrees, TyApp.TraitRefsWf T prog x := by
  intro x hx
  simp only [mkAdtSubApps, List.mem_map] at hx
  rcases hx with ⟨⟨tid, idx⟩, _, rfl⟩
  simp only [TyApp.traitRefsWf_polyWith]
  exact ⟨hty, htr⟩

theorem mkAdtSubApps_inBounds {nTy nTr : Nat}
    (bundle : PolyBundle) (adt : PolyAdtDecl) (tArgs : List PolyTyId)
    {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, t.inBounds nTy nTr = true)
    (htr : ∀ ta ∈ trArgs, TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true)
    (needSelfTrees : Bool := true) :
    ∀ x ∈ mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs needSelfTrees, x.inBounds nTy nTr = true := by
  intro x hx
  simp only [mkAdtSubApps, List.mem_map] at hx
  rcases hx with ⟨⟨tid, idx⟩, _, rfl⟩
  simp only [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true]
  exact ⟨hty, htr⟩

theorem mkAdtSubApps_subst (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (bundle : PolyBundle) (adt : PolyAdtDecl)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (needSelfTrees : Bool := true) :
    (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs needSelfTrees).map (TyApp.subst tySub cSub trSub assocSub) =
      mkAdtSubApps bundle adt tArgs (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) needSelfTrees := by
  simp only [mkAdtSubApps, List.map_map, Function.comp_def]
  refine List.map_congr_left fun ⟨tid, idx⟩ _ => ?_
  dsimp only
  simp [TyApp.subst_polyWith]

theorem mkAdtSubApps_noCycleStubs
    (bundle : PolyBundle) (adt : PolyAdtDecl) (tArgs : List PolyTyId)
    {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, TyAppNoCycleStubs t)
    (htr : ∀ ta ∈ trArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta)
    (needSelfTrees : Bool := true) :
    ∀ x ∈ mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs needSelfTrees, TyAppNoCycleStubs x := by
  intro x hx
  simp only [mkAdtSubApps, List.mem_map] at hx
  rcases hx with ⟨⟨tid, idx⟩, _, rfl⟩
  simp only [tyAppNoCycleStubs_polyWith]
  exact ⟨hty, htr⟩

theorem mkAdtSubApps_assocCovered
    {trSub : List (TraitArg TyApp)} {assocSub : Nat → Nat → Option TyApp}
    (bundle : PolyBundle) (adt : PolyAdtDecl) (tArgs : List PolyTyId)
    {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, t.AssocCovered trSub assocSub)
    (htr : ∀ ta ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg trSub assocSub ta)
    (needSelfTrees : Bool := true) :
    ∀ x ∈ mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs needSelfTrees,
      x.AssocCovered trSub assocSub := by
  intro x hx
  simp only [mkAdtSubApps, List.mem_map] at hx
  rcases hx with ⟨⟨tid, idx⟩, _, rfl⟩
  simp only [TyApp.assocCovered_polyWith]
  exact ⟨hty, htr⟩

theorem mkAdtSubApps_concreteAssocsPolyRoot
    (bundle : PolyBundle) (adt : PolyAdtDecl) (tArgs : List PolyTyId)
    {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot)
    (htr : ∀ ta ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg ta)
    (needSelfTrees : Bool := true) :
    ∀ x ∈ mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs needSelfTrees,
      x.ConcreteAssocsPolyRoot := by
  intro x hx
  simp only [mkAdtSubApps, List.mem_map] at hx
  rcases hx with ⟨⟨tid, idx⟩, _, rfl⟩
  simp only [TyApp.concreteAssocsPolyRoot_polyWith]
  exact ⟨hty, htr⟩

private theorem resolveTraitArgs?_getElem? {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem) :
    ∀ {trs : List (TraitArg TyApp)} {rs : List ResolvedTraitRef},
      TyApp.resolveTraitArgs? T pc κ trs = .ok rs →
      ∀ (i : Nat) (ta : TraitArg TyApp) (r : ResolvedTraitRef),
        trs[i]? = some ta → rs[i]? = some r → TraitArg.resolve? κ ta = .ok r
  | [], _, _, _, _, _, hta, _ => by cases hta
  | tr :: trs, rs, h, i, ta, r, hta, hr => by
    unfold TyApp.resolveTraitArgs? at h
    obtain ⟨r0, hr0, h1⟩ := except_bind_ok h
    obtain ⟨rs', hrs', h2⟩ := except_bind_ok h1
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at h2; subst h2
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hta hr; subst hta hr; exact hr0
    | succ i' => exact resolveTraitArgs?_getElem? pc κ hrs' i' ta r hta hr

theorem resolveTraitArgs?_buildTraitArgs_of_forIn {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {rTys : List ResolvedTy} (tyApps : List TyApp) {cArgs : List Int}
    {rTrs0 : List ResolvedTraitRef} {trArgs : List (TraitArg TyApp)}
    (htrArgs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs0) (fuel : Nat) :
    ∀ (trIds : List TraitRefId) (acc res : List ResolvedTraitRef),
      (forIn trIds acc fun tr acc => do
        let rtr ← resolveTraitRef? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs0 } tr fuel
        return ForInStep.yield (acc ++ [rtr])) = .ok res →
      ∃ ys, res = acc ++ ys ∧
        TyApp.resolveTraitArgs? T pc κ (buildTraitArgs pc.bundle tyApps cArgs trArgs trIds ys) = .ok ys
  | [], acc, res, hfor => by
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hfor
    exact ⟨[], by simp [← hfor], rfl⟩
  | trId :: trIds, acc, res, hfor => by
    simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor
    cases hr : resolveTraitRef? T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs0 } trId fuel with
    | error _ => simp only [hr] at hfor; contradiction
    | ok rTr =>
      simp only [hr] at hfor
      obtain ⟨ys, hres, htail⟩ :=
        resolveTraitArgs?_buildTraitArgs_of_forIn κ tyApps htrArgs fuel trIds (acc ++ [rTr]) res hfor
      have hhead : TraitArg.resolve? κ (buildTraitArg pc.bundle tyApps cArgs trArgs trId rTr) = .ok rTr := by
        unfold buildTraitArg buildTraitArgAux
        cases hdef : getTraitRefDef? pc.bundle trId with
        | error _ => rfl
        | ok trd =>
          cases trd with
          | Clause depth c _ =>
            by_cases hd : depth = 0
            · subst hd; cases hta : trArgs[c]? with
              | none => simp [hta, TraitArg.resolve?]; rfl
              | some ta =>
                simp only [hta]
                cases fuel with
                | zero => simp [resolveTraitRef?, throw, throwThe, MonadExceptOf.throw] at hr
                | succ fuel' =>
                  unfold resolveTraitRef? at hr
                  rw [hdef] at hr
                  simp only [bind, Except.bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hr
                  cases hgetr : rTrs0[c]? with
                  | none => rw [hgetr] at hr; simp [throw, throwThe, MonadExceptOf.throw] at hr
                  | some r0 =>
                    rw [hgetr] at hr; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hr
                    subst hr
                    exact resolveTraitArgs?_getElem? pc κ htrArgs c ta r0 hta hgetr
            · simp [hd, TraitArg.resolve?]; rfl
          | TraitImpl implId _ _ _ _ =>
            cases rTr with
            | Impl _ _ _ _ =>
              dsimp only; split
              · cases findTraitImpl? pc.bundle implId <;> rfl
              · rfl
            | _ => rfl
          | _ => rfl
      refine ⟨rTr :: ys, by simp [hres, List.append_assoc], ?_⟩
      simp only [buildTraitArgs, List.zip_cons_cons, List.map_cons, TyApp.resolveTraitArgs?,
        bind, Except.bind, Pure.pure, Except.pure, hhead]
      change (TyApp.resolveTraitArgs? T pc κ (buildTraitArgs pc.bundle tyApps cArgs trArgs trIds ys) >>=
        fun rs => Except.ok (rTr :: rs)) = Except.ok (rTr :: ys)
      rw [htail]; rfl

theorem resolveTraitArgs?_buildTraitArgs {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {rTys : List ResolvedTy} {tyApps : List TyApp} {cArgs : List Int}
    {rTrs0 : List ResolvedTraitRef} {trArgs : List (TraitArg TyApp)}
    {cArgs' : List PolyConst} {trIds : List TraitRefId}
    {mConsts' : List Int} {rTrs : List ResolvedTraitRef} {fuel : Nat}
    (htrArgs : TyApp.resolveTraitArgs? T pc κ trArgs = .ok rTrs0)
    (hct : resolveConstsAndTraits T pc.bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs0 } cArgs' trIds fuel = .ok (mConsts', rTrs)) :
    TyApp.resolveTraitArgs? T pc κ (buildTraitArgs pc.bundle tyApps cArgs trArgs trIds rTrs) = .ok rTrs := by
  unfold resolveConstsAndTraits at hct
  obtain ⟨_, _, h1⟩ := except_bind_ok hct
  obtain ⟨rTrs', hfor, h2⟩ := except_bind_ok h1
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨_, hrTrs⟩ := h2; subst hrTrs
  obtain ⟨ys, hys, hres⟩ := resolveTraitArgs?_buildTraitArgs_of_forIn κ tyApps htrArgs fuel trIds [] rTrs' hfor
  simp only [List.nil_append] at hys; subst hys; exact hres

theorem buildTraitArgAux_traitRefsWf {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, TyApp.TraitRefsWf T prog t)
    (htr : ∀ ta ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T prog ta) :
    ∀ (fuel : Nat) (trId : TraitRefId) (rTr : ResolvedTraitRef),
      LLBC.Poly.ResolvedTraitRefWf T prog rTr →
      TyApp.TraitRefsWf.TraitRefsWfTraitArg T prog
        (buildTraitArgAux fuel bundle tyApps cArgs trArgs trId rTr)
  | fuel, trId, rTr, hrWf => by
    unfold buildTraitArgAux
    cases hdef : getTraitRefDef? bundle trId with
    | error _ => exact ⟨hrWf, trivial⟩
    | ok trd =>
      cases trd with
      | Clause depth c _ =>
        by_cases hd : depth = 0
        · subst hd; cases hta : trArgs[c]? with
          | none => simp only [hta]; exact ⟨hrWf, trivial⟩
          | some ta => simp only [hta]; exact htr ta (List.mem_of_getElem? hta)
        · simp [hd]; exact ⟨hrWf, trivial⟩
      | TraitImpl implId _ tArgs _ trRefs =>
        cases rTr with
        | Impl implId' implTys implConsts implTrs =>
          dsimp only; split
          · cases findTraitImpl? bundle implId with
            | error _ => exact ⟨hrWf, trivial⟩
            | ok timpl =>
              rw [TyApp.traitRefsWfTraitArg_concrete]; refine ⟨hrWf, ?_⟩
              rintro p hp; simp only [List.mem_map] at hp; rcases hp with ⟨⟨aid, pty⟩, _, rfl⟩
              rw [TyApp.traitRefsWf_poly]; refine ⟨?_, ?_⟩
              · rintro t ht; simp only [List.mem_map] at ht; rcases ht with ⟨tid, _, rfl⟩
                rw [TyApp.traitRefsWf_poly]; exact ⟨hty, htr⟩
              · have hrAll : ∀ r0 ∈ implTrs, LLBC.Poly.ResolvedTraitRefWf T prog r0 := by
                  simp only [LLBC.Poly.ResolvedTraitRefWf, LLBC.Poly.ResolvedTraitRefAll] at hrWf
                  exact hrWf.2
                cases fuel with
                | zero =>
                  rintro tr' htr'; simp only [List.mem_map] at htr'; rcases htr' with ⟨r0, hr0, rfl⟩
                  rw [TyApp.traitRefsWfTraitArg_concrete]
                  exact ⟨hrAll r0 hr0, fun _ hmem => by cases hmem⟩
                | succ fuel' =>
                  dsimp only; split
                  · rintro tr' htr'; simp only [List.mem_map] at htr'
                    rcases htr' with ⟨⟨subId, subR⟩, hmem, rfl⟩
                    exact buildTraitArgAux_traitRefsWf hty htr fuel' subId subR
                      (hrAll subR (List.of_mem_zip hmem).2)
                  · rintro tr' htr'; simp only [List.mem_map] at htr'; rcases htr' with ⟨r0, hr0, rfl⟩
                    rw [TyApp.traitRefsWfTraitArg_concrete]
                    exact ⟨hrAll r0 hr0, fun _ hmem => by cases hmem⟩
          · exact ⟨hrWf, trivial⟩
        | _ => exact ⟨hrWf, trivial⟩
      | _ => exact ⟨hrWf, trivial⟩

theorem buildTraitArg_traitRefsWf {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, TyApp.TraitRefsWf T prog t)
    (htr : ∀ ta ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T prog ta)
    (trId : TraitRefId) (rTr : ResolvedTraitRef) (hrWf : LLBC.Poly.ResolvedTraitRefWf T prog rTr) :
    TyApp.TraitRefsWf.TraitRefsWfTraitArg T prog (buildTraitArg bundle tyApps cArgs trArgs trId rTr) :=
  buildTraitArgAux_traitRefsWf hty htr 16 trId rTr hrWf

theorem buildTraitArgs_traitRefsWf {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {trIds : List TraitRefId} {rTrs : List ResolvedTraitRef}
    (hty : ∀ t ∈ tyApps, TyApp.TraitRefsWf T prog t)
    (htr : ∀ ta ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T prog ta)
    (hrWf : ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefWf T prog r) :
    ∀ ta ∈ buildTraitArgs bundle tyApps cArgs trArgs trIds rTrs,
      TyApp.TraitRefsWf.TraitRefsWfTraitArg T prog ta := by
  rintro ta hta; simp only [buildTraitArgs, List.mem_map] at hta
  rcases hta with ⟨⟨trId, rTr⟩, hmem, rfl⟩
  exact buildTraitArg_traitRefsWf hty htr trId rTr (hrWf rTr (List.of_mem_zip hmem).2)

theorem buildTraitArgAux_noCycleStubs
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, TyAppNoCycleStubs t)
    (htr : ∀ ta ∈ trArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta) :
    ∀ (fuel : Nat) (trId : TraitRefId) (rTr : ResolvedTraitRef),
      LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) rTr →
      TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg
        (buildTraitArgAux fuel bundle tyApps cArgs trArgs trId rTr)
  | fuel, trId, rTr, hr_nc => by
    unfold buildTraitArgAux
    cases hdef : getTraitRefDef? bundle trId with
    | error _ => simp [tyAppNoCycleStubsTraitArg_concrete, hr_nc]
    | ok trd =>
      cases trd with
      | Clause depth c _ =>
        by_cases hd : depth = 0
        · subst hd; cases hta : trArgs[c]? with
          | none => simp [hta, tyAppNoCycleStubsTraitArg_concrete, hr_nc]
          | some ta => simp only [hta]; exact htr ta (List.mem_of_getElem? hta)
        · simp [hd, tyAppNoCycleStubsTraitArg_concrete, hr_nc]
      | TraitImpl implId _ tArgs _ trRefs =>
        cases rTr with
        | Impl implId' implTys implConsts implTrs =>
          dsimp only; split
          · cases findTraitImpl? bundle implId with
            | error _ => simp [tyAppNoCycleStubsTraitArg_concrete, hr_nc]
            | ok timpl =>
              rw [tyAppNoCycleStubsTraitArg_concrete]; refine ⟨hr_nc, ?_⟩
              rintro p hp; simp only [List.mem_map] at hp; rcases hp with ⟨⟨aid, pty⟩, _, rfl⟩
              rw [tyAppNoCycleStubs_poly]; refine ⟨?_, ?_⟩
              · rintro t ht; simp only [List.mem_map] at ht; rcases ht with ⟨tid, _, rfl⟩
                rw [tyAppNoCycleStubs_poly]; exact ⟨hty, htr⟩
              · have hrAll : ∀ r0 ∈ implTrs,
                    LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r0 :=
                  (by simpa [LLBC.Poly.ResolvedTraitRefAll] using hr_nc :
                    (∀ r0 ∈ implTys, r0.isCycleStub = false) ∧
                    ∀ r0 ∈ implTrs, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r0).2
                cases fuel with
                | zero =>
                  rintro tr' htr'; simp only [List.mem_map] at htr'; rcases htr' with ⟨r0, hr0, rfl⟩
                  rw [tyAppNoCycleStubsTraitArg_concrete]
                  exact ⟨hrAll r0 hr0, fun _ hmem => by cases hmem⟩
                | succ fuel' =>
                  dsimp only; split
                  · rintro tr' htr'; simp only [List.mem_map] at htr'
                    rcases htr' with ⟨⟨subId, subR⟩, hmem, rfl⟩
                    exact buildTraitArgAux_noCycleStubs hty htr fuel' subId subR
                      (hrAll subR (List.of_mem_zip hmem).2)
                  · rintro tr' htr'; simp only [List.mem_map] at htr'; rcases htr' with ⟨r0, hr0, rfl⟩
                    rw [tyAppNoCycleStubsTraitArg_concrete]
                    exact ⟨hrAll r0 hr0, fun _ hmem => by cases hmem⟩
          · simp [tyAppNoCycleStubsTraitArg_concrete, hr_nc]
        | _ => simp [tyAppNoCycleStubsTraitArg_concrete, hr_nc]
      | _ => simp [tyAppNoCycleStubsTraitArg_concrete, hr_nc]

theorem buildTraitArg_noCycleStubs
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, TyAppNoCycleStubs t)
    (htr : ∀ ta ∈ trArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta)
    (trId : TraitRefId) (rTr : ResolvedTraitRef)
    (hr_nc : LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) rTr) :
    TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg
      (buildTraitArg bundle tyApps cArgs trArgs trId rTr) :=
  buildTraitArgAux_noCycleStubs hty htr 16 trId rTr hr_nc

theorem buildTraitArgs_noCycleStubs
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {trIds : List TraitRefId} {rTrs : List ResolvedTraitRef}
    (hty : ∀ t ∈ tyApps, TyAppNoCycleStubs t)
    (htr : ∀ ta ∈ trArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta)
    (hr_nc : ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r) :
    ∀ ta ∈ buildTraitArgs bundle tyApps cArgs trArgs trIds rTrs,
      TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta := by
  rintro ta hta; simp only [buildTraitArgs, List.mem_map] at hta
  rcases hta with ⟨⟨trId, rTr⟩, hmem, rfl⟩
  exact buildTraitArg_noCycleStubs hty htr trId rTr (hr_nc rTr (List.of_mem_zip hmem).2)

theorem buildTraitArgAux_inBounds {nTy nTr : Nat}
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, t.inBounds nTy nTr = true)
    (htr : ∀ ta ∈ trArgs, TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true) :
    ∀ (fuel : Nat) (trId : TraitRefId) (rTr : ResolvedTraitRef),
      TyApp.inBounds.inBoundsTraitArg nTy nTr
        (buildTraitArgAux fuel bundle tyApps cArgs trArgs trId rTr) = true
  | fuel, trId, rTr => by
    unfold buildTraitArgAux
    cases hdef : getTraitRefDef? bundle trId with
    | error _ => simp
    | ok trd =>
      cases trd with
      | Clause depth c _ =>
        by_cases hd : depth = 0
        · subst hd; cases hta : trArgs[c]? with
          | none => simp [hta]
          | some ta => simp only [hta]; exact htr ta (List.mem_of_getElem? hta)
        · simp [hd]
      | TraitImpl implId _ tArgs _ trRefs =>
        cases rTr with
        | Impl _ _ _ implTrs =>
          dsimp only; split
          · cases findTraitImpl? bundle implId with
            | error _ => simp
            | ok timpl =>
              rw [TyApp.inBoundsTraitArg_concrete, List.all_eq_true]
              rintro p hp; simp only [List.mem_map] at hp; rcases hp with ⟨⟨aid, pty⟩, _, rfl⟩
              rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
              refine ⟨?_, ?_⟩
              · rintro t ht; simp only [List.mem_map] at ht; rcases ht with ⟨tid, _, rfl⟩
                rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hty, htr⟩
              · cases fuel with
                | zero => rintro tr' htr'; simp only [List.mem_map] at htr'; rcases htr' with ⟨r0, _, rfl⟩; simp
                | succ fuel' =>
                  dsimp only; split
                  · rintro tr' htr'; simp only [List.mem_map] at htr'
                    rcases htr' with ⟨⟨subId, subR⟩, _, rfl⟩
                    exact buildTraitArgAux_inBounds hty htr fuel' subId subR
                  · rintro tr' htr'; simp only [List.mem_map] at htr'; rcases htr' with ⟨r0, _, rfl⟩; simp
          · simp
        | _ => simp
      | _ => simp

theorem buildTraitArg_inBounds {nTy nTr : Nat}
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, t.inBounds nTy nTr = true)
    (htr : ∀ ta ∈ trArgs, TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true)
    (trId : TraitRefId) (rTr : ResolvedTraitRef) :
    TyApp.inBounds.inBoundsTraitArg nTy nTr (buildTraitArg bundle tyApps cArgs trArgs trId rTr) = true :=
  buildTraitArgAux_inBounds hty htr 16 trId rTr

theorem buildTraitArgs_inBounds {nTy nTr : Nat}
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {trIds : List TraitRefId} {rTrs : List ResolvedTraitRef}
    (hty : ∀ t ∈ tyApps, t.inBounds nTy nTr = true)
    (htr : ∀ ta ∈ trArgs, TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true) :
    ∀ ta ∈ buildTraitArgs bundle tyApps cArgs trArgs trIds rTrs,
      TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true := by
  rintro ta hta; simp only [buildTraitArgs, List.mem_map] at hta
  rcases hta with ⟨⟨trId, rTr⟩, _, rfl⟩; exact buildTraitArg_inBounds hty htr trId rTr

theorem buildTraitArgAux_assocCovered
    {trSub : List (TraitArg TyApp)} {assocSub : Nat → Nat → Option TyApp}
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, t.AssocCovered trSub assocSub)
    (htr : ∀ ta ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg trSub assocSub ta) :
    ∀ (fuel : Nat) (trId : TraitRefId) (rTr : ResolvedTraitRef),
      TyApp.AssocCovered.AssocCoveredTraitArg trSub assocSub
        (buildTraitArgAux fuel bundle tyApps cArgs trArgs trId rTr)
  | fuel, trId, rTr => by
    unfold buildTraitArgAux
    cases hdef : getTraitRefDef? bundle trId with
    | error _ => simp
    | ok trd =>
      cases trd with
      | Clause depth c _ =>
        by_cases hd : depth = 0
        · subst hd; cases hta : trArgs[c]? with
          | none => simp [hta]
          | some ta => simp only [hta]; exact htr ta (List.mem_of_getElem? hta)
        · simp [hd]
      | TraitImpl implId _ tArgs _ trRefs =>
        cases rTr with
        | Impl _ _ _ implTrs =>
          dsimp only; split
          · cases findTraitImpl? bundle implId with
            | error _ => simp
            | ok timpl =>
              rw [TyApp.assocCoveredTraitArg_concrete]
              rintro p hp; simp only [List.mem_map] at hp; rcases hp with ⟨⟨aid, pty⟩, _, rfl⟩
              rw [TyApp.assocCovered_poly]
              refine ⟨?_, ?_⟩
              · rintro t ht; simp only [List.mem_map] at ht; rcases ht with ⟨tid, _, rfl⟩
                rw [TyApp.assocCovered_poly]; exact ⟨hty, htr⟩
              · cases fuel with
                | zero => rintro tr' htr'; simp only [List.mem_map] at htr'; rcases htr' with ⟨r0, _, rfl⟩; simp
                | succ fuel' =>
                  dsimp only; split
                  · rintro tr' htr'; simp only [List.mem_map] at htr'
                    rcases htr' with ⟨⟨subId, subR⟩, _, rfl⟩
                    exact buildTraitArgAux_assocCovered hty htr fuel' subId subR
                  · rintro tr' htr'; simp only [List.mem_map] at htr'; rcases htr' with ⟨r0, _, rfl⟩; simp
          · simp
        | _ => simp
      | _ => simp

theorem buildTraitArg_assocCovered
    {trSub : List (TraitArg TyApp)} {assocSub : Nat → Nat → Option TyApp}
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, t.AssocCovered trSub assocSub)
    (htr : ∀ ta ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg trSub assocSub ta)
    (trId : TraitRefId) (rTr : ResolvedTraitRef) :
    TyApp.AssocCovered.AssocCoveredTraitArg trSub assocSub
      (buildTraitArg bundle tyApps cArgs trArgs trId rTr) :=
  buildTraitArgAux_assocCovered hty htr 16 trId rTr

theorem buildTraitArgs_assocCovered
    {trSub : List (TraitArg TyApp)} {assocSub : Nat → Nat → Option TyApp}
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {trIds : List TraitRefId} {rTrs : List ResolvedTraitRef}
    (hty : ∀ t ∈ tyApps, t.AssocCovered trSub assocSub)
    (htr : ∀ ta ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg trSub assocSub ta) :
    ∀ ta ∈ buildTraitArgs bundle tyApps cArgs trArgs trIds rTrs,
      TyApp.AssocCovered.AssocCoveredTraitArg trSub assocSub ta := by
  rintro ta hta; simp only [buildTraitArgs, List.mem_map] at hta
  rcases hta with ⟨⟨trId, rTr⟩, _, rfl⟩; exact buildTraitArg_assocCovered hty htr trId rTr

theorem buildTraitArgAux_concreteAssocsPolyRoot
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot)
    (htr : ∀ ta ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg ta) :
    ∀ (fuel : Nat) (trId : TraitRefId) (rTr : ResolvedTraitRef),
      TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg
        (buildTraitArgAux fuel bundle tyApps cArgs trArgs trId rTr)
  | fuel, trId, rTr => by
    unfold buildTraitArgAux
    cases hdef : getTraitRefDef? bundle trId with
    | error _ => simp
    | ok trd =>
      cases trd with
      | Clause depth c _ =>
        by_cases hd : depth = 0
        · subst hd; cases hta : trArgs[c]? with
          | none => simp [hta]
          | some ta => simp only [hta]; exact htr ta (List.mem_of_getElem? hta)
        · simp [hd]
      | TraitImpl implId _ tArgs _ trRefs =>
        cases rTr with
        | Impl _ _ _ implTrs =>
          dsimp only; split
          · cases findTraitImpl? bundle implId with
            | error _ => simp
            | ok timpl =>
              rw [TyApp.concreteAssocsPolyRootTraitArg_concrete]
              rintro p hp; simp only [List.mem_map] at hp; rcases hp with ⟨⟨aid, pty⟩, _, rfl⟩
              refine ⟨⟨pty, _, _, _, Or.inl rfl⟩, ?_⟩
              rw [TyApp.concreteAssocsPolyRoot_poly]
              refine ⟨?_, ?_⟩
              · rintro t ht; simp only [List.mem_map] at ht; rcases ht with ⟨tid, _, rfl⟩
                rw [TyApp.concreteAssocsPolyRoot_poly]; exact ⟨hty, htr⟩
              · cases fuel with
                | zero => rintro tr' htr'; simp only [List.mem_map] at htr'; rcases htr' with ⟨r0, _, rfl⟩; simp
                | succ fuel' =>
                  dsimp only; split
                  · rintro tr' htr'; simp only [List.mem_map] at htr'
                    rcases htr' with ⟨⟨subId, subR⟩, _, rfl⟩
                    exact buildTraitArgAux_concreteAssocsPolyRoot hty htr fuel' subId subR
                  · rintro tr' htr'; simp only [List.mem_map] at htr'; rcases htr' with ⟨r0, _, rfl⟩; simp
          · simp
        | _ => simp
      | _ => simp

theorem buildTraitArg_concreteAssocsPolyRoot
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot)
    (htr : ∀ ta ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg ta)
    (trId : TraitRefId) (rTr : ResolvedTraitRef) :
    TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg
      (buildTraitArg bundle tyApps cArgs trArgs trId rTr) :=
  buildTraitArgAux_concreteAssocsPolyRoot hty htr 16 trId rTr

theorem buildTraitArgs_concreteAssocsPolyRoot
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {trIds : List TraitRefId} {rTrs : List ResolvedTraitRef}
    (hty : ∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot)
    (htr : ∀ ta ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg ta) :
    ∀ ta ∈ buildTraitArgs bundle tyApps cArgs trArgs trIds rTrs,
      TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg ta := by
  rintro ta hta; simp only [buildTraitArgs, List.mem_map] at hta
  rcases hta with ⟨⟨trId, rTr⟩, _, rfl⟩
  exact buildTraitArg_concreteAssocsPolyRoot hty htr trId rTr

theorem buildTraitArgAux_subst (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (bundle : PolyBundle) (tyApps : List TyApp)
    (cArgs : List Int) (trArgs : List (TraitArg TyApp)) :
    ∀ (fuel : Nat) (trId : TraitRefId) (rTr : ResolvedTraitRef),
      TyApp.subst.substTraitArg tySub cSub trSub assocSub
          (buildTraitArgAux fuel bundle tyApps cArgs trArgs trId rTr) =
        buildTraitArgAux fuel bundle (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) trId rTr
  | fuel, trId, rTr => by
    unfold buildTraitArgAux
    cases hdef : getTraitRefDef? bundle trId with
    | error _ => simp
    | ok trd =>
      cases trd with
      | Clause depth c _ =>
        by_cases hd : depth = 0
        · subst hd; simp only [List.getElem?_map]; cases hta : trArgs[c]? <;> simp
        · simp [hd]
      | TraitImpl implId _ _ _ _ =>
        cases rTr with
        | Impl _ _ _ _ =>
          dsimp only; split
          · cases findTraitImpl? bundle implId with
            | error _ => simp
            | ok timpl =>
              simp only [TyApp.substTraitArg_concrete, List.map_map, Function.comp_def]
              cases fuel with
              | zero => simp [TyApp.subst_poly, List.map_map, Function.comp_def]
              | succ fuel' =>
                dsimp only; split
                · congr 1
                  refine List.map_congr_left fun p _ => ?_
                  rcases p with ⟨aid, pty⟩; dsimp only
                  simp only [List.map_map, Function.comp_def, TyApp.subst_poly]; congr 1; congr 1
                  exact List.map_congr_left fun ⟨subId, subR⟩ _ =>
                    buildTraitArgAux_subst tySub cSub trSub assocSub bundle tyApps cArgs trArgs
                      fuel' subId subR
                · simp [TyApp.subst_poly, List.map_map, Function.comp_def]
          · simp
        | _ => simp
      | _ => simp

theorem buildTraitArg_subst (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (bundle : PolyBundle) (tyApps : List TyApp)
    (cArgs : List Int) (trArgs : List (TraitArg TyApp)) (trId : TraitRefId) (rTr : ResolvedTraitRef) :
    TyApp.subst.substTraitArg tySub cSub trSub assocSub
        (buildTraitArg bundle tyApps cArgs trArgs trId rTr) =
      buildTraitArg bundle (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) trId rTr :=
  buildTraitArgAux_subst tySub cSub trSub assocSub bundle tyApps cArgs trArgs 16 trId rTr

theorem buildTraitArgs_subst (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (bundle : PolyBundle) (tyApps : List TyApp)
    (cArgs : List Int) (trArgs : List (TraitArg TyApp)) (trIds : List TraitRefId) (rTrs : List ResolvedTraitRef) :
    (buildTraitArgs bundle tyApps cArgs trArgs trIds rTrs).map
        (TyApp.subst.substTraitArg tySub cSub trSub assocSub) =
      buildTraitArgs bundle (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) trIds rTrs := by
  simp only [buildTraitArgs, List.map_map, Function.comp_def]
  exact List.map_congr_left fun ⟨trId, rTr⟩ _ => buildTraitArg_subst tySub cSub trSub assocSub bundle tyApps cArgs trArgs trId rTr

/-- Pure syntactic dispatch for `.TraitType` under `(tyApps, cArgs, trArgs)` and resolved
    environment `(rTys, cArgs, rTrs)`. Applies `TyApp.withNst nst` to `.concrete` entries so the
    outermost `needSelfTrees` flag is preserved. -/
def resolveTraitTypeApp? (T : Type) [Target T] (bundle : PolyBundle)
    (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (trId : TraitRefId) (assocId : Nat)
    (extraTys : List PolyTyId) (extraConsts : List PolyConst) (extraTrs : List TraitRefId)
    (nst : Bool := true) :
    Option TyApp :=
  match getTraitRefDef? bundle trId with
  | .ok (.Clause depth c _) =>
    if depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty then
      match trArgs[c]? with
      | some (.clause c') => some (.assoc c' assocId)
      | some (.concrete _ assocTys) =>
        (assocTys.find? (·.1 == assocId)).map (fun p => p.2.withNst nst)
      | none => none
    else none
  | .ok (.TraitImpl implId _ tArgs cArgs' trArgs') =>
    match findTraitImpl? bundle implId,
          resolveConstsAndTraits T bundle
            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
            (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
    | .ok timpl, .ok (mConsts', rTraits') =>
      match timpl.types.find? (·.1 == assocId) with
      | some (_, assocPolyTy) =>
        some (TyApp.polyWith nst assocPolyTy
          ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
          mConsts'
          (buildTraitArgs bundle tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits'))
      | none => none
    | _, _ => none
  | _ => none

theorem resolveConstsAndTraits_wf {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : LLBC.Poly.MonoEnvWf T prog env)
    {cArgs : List PolyConst} {trIds : List TraitRefId}
    {mConsts : List Int} {rTrs : List ResolvedTraitRef} {fuel : Nat}
    (hct : resolveConstsAndTraits T bundle env cArgs trIds fuel = .ok (mConsts, rTrs)) :
    ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefWf T prog r := by
  unfold resolveConstsAndTraits at hct
  obtain ⟨_, _, h1⟩ := except_bind_ok hct
  obtain ⟨rTrs', hfor, h2⟩ := except_bind_ok h1
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨_, hr⟩ := h2; subst hr
  have hgen : ∀ (xs : List TraitRefId) (acc res : List ResolvedTraitRef),
      (∀ r ∈ acc, LLBC.Poly.ResolvedTraitRefWf T prog r) →
      (forIn xs acc fun tr acc => do
        let rtr ← resolveTraitRef? T bundle env tr fuel
        return ForInStep.yield (acc ++ [rtr])) = .ok res →
      ∀ r ∈ res, LLBC.Poly.ResolvedTraitRefWf T prog r := by
    intro xs; induction xs with
    | nil => intro acc res hacc hf; simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hf; subst hf; exact hacc
    | cons tr xs ih =>
      intro acc res hacc hf
      simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hf
      cases hr1 : resolveTraitRef? T bundle env tr fuel with
      | error _ => simp only [hr1] at hf; contradiction
      | ok r1 =>
        simp only [hr1] at hf
        refine ih (acc ++ [r1]) res (fun r hr0 => ?_) hf
        simp only [List.mem_append, List.mem_singleton] at hr0
        rcases hr0 with hr0 | rfl
        · exact hacc r hr0
        · exact LLBC.Poly.resolveTraitRef?_wf hOracle hBundle henv hr1
  exact hgen trIds [] rTrs' (fun _ h0 => by cases h0) hfor

theorem resolveConstsAndTraits_traitRefs_inv {T : Type} [Target T]
    {bundle : PolyBundle} {env : MonoEnv} {cArgs : List PolyConst} {trIds : List TraitRefId}
    {mConsts : List Int} {rTrs : List ResolvedTraitRef} {fuel : Nat}
    (hct : resolveConstsAndTraits T bundle env cArgs trIds fuel = .ok (mConsts, rTrs)) :
    rTrs.length = trIds.length ∧
    ∀ (i : Nat) (trId : TraitRefId) (rTr : ResolvedTraitRef),
      trIds[i]? = some trId → rTrs[i]? = some rTr →
      resolveTraitRef? T bundle env trId fuel = .ok rTr := by
  unfold resolveConstsAndTraits at hct
  obtain ⟨_, _, h1⟩ := except_bind_ok hct
  obtain ⟨rTrs', hfor, h2⟩ := except_bind_ok h1
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨_, hr⟩ := h2; subst hr
  have hgen : ∀ (xs : List TraitRefId) (acc res : List ResolvedTraitRef),
      (forIn xs acc fun tr acc => do
        let rtr ← resolveTraitRef? T bundle env tr fuel
        return ForInStep.yield (acc ++ [rtr])) = .ok res →
      ∃ ys, res = acc ++ ys ∧ ys.length = xs.length ∧
        ∀ (i : Nat) (trId : TraitRefId) (rTr : ResolvedTraitRef),
          xs[i]? = some trId → ys[i]? = some rTr →
          resolveTraitRef? T bundle env trId fuel = .ok rTr := by
    intro xs; induction xs with
    | nil =>
      intro acc res hf; simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hf
      exact ⟨[], by simp [← hf], rfl, fun i _ _ h => by cases h⟩
    | cons tr xs ih =>
      intro acc res hf
      simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hf
      cases hr1 : resolveTraitRef? T bundle env tr fuel with
      | error _ => simp only [hr1] at hf; contradiction
      | ok r1 =>
        simp only [hr1] at hf
        obtain ⟨ys, hres', hlen, hsub⟩ := ih (acc ++ [r1]) res hf
        refine ⟨r1 :: ys, by simp [hres', List.append_assoc], by simp [hlen], ?_⟩
        intro i trId rTr hxs hys
        cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hxs hys; subst hxs hys; exact hr1
        | succ i' => exact hsub i' trId rTr hxs hys
  obtain ⟨ys, hys, hlen, hsub⟩ := hgen trIds [] rTrs' hfor
  simp only [List.nil_append] at hys; subst hys
  exact ⟨hlen, hsub⟩

theorem resolveConstsAndTraits_noCycleStubs {T : Type} [Target T]
    {pc : ProgCtx T} {env : MonoEnv}
    (henv : LLBC.Poly.EnvNoCycleStubs env)
    {cArgs : List PolyConst} {trIds : List TraitRefId}
    {mConsts : List Int} {rTrs : List ResolvedTraitRef} {fuel : Nat}
    (hct : resolveConstsAndTraits T pc.bundle env cArgs trIds fuel = .ok (mConsts, rTrs)) :
    ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r := by
  unfold resolveConstsAndTraits at hct
  obtain ⟨_, _, h1⟩ := except_bind_ok hct
  obtain ⟨rTrs', hfor, h2⟩ := except_bind_ok h1
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨_, hr⟩ := h2; subst hr
  have hgen : ∀ (xs : List TraitRefId) (acc res : List ResolvedTraitRef),
      (∀ r ∈ acc, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r) →
      (forIn xs acc fun tr acc => do
        let rtr ← resolveTraitRef? T pc.bundle env tr fuel
        return ForInStep.yield (acc ++ [rtr])) = .ok res →
      ∀ r ∈ res, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r := by
    intro xs; induction xs with
    | nil => intro acc res hacc hf; simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hf; subst hf; exact hacc
    | cons tr xs ih =>
      intro acc res hacc hf
      simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hf
      cases hr1 : resolveTraitRef? T pc.bundle env tr fuel with
      | error _ => simp only [hr1] at hf; contradiction
      | ok r1 =>
        simp only [hr1] at hf
        refine ih (acc ++ [r1]) res (fun r hr0 => ?_) hf
        simp only [List.mem_append, List.mem_singleton] at hr0
        rcases hr0 with hr0 | hrfl
        · exact hacc r hr0
        · subst hrfl
          exact traitRefAllTy_to_resolvedTraitRefAll_local
            (LLBC.Poly.resolveTraitRef?_noCycleStubs T pc.bundle pc.noCycleStubs env henv tr fuel r hr1)
  exact hgen trIds [] rTrs' (fun _ h0 => by cases h0) hfor

theorem resolveTraitTypeApp?_traitRefsWf {T : Type} [Target T] (pc : ProgCtx T)
    {rTys : List ResolvedTy} {tyApps : List TyApp} {cArgs : List Int}
    {rTrs : List ResolvedTraitRef} {trArgs : List (TraitArg TyApp)}
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId} {a : TyApp}
    (hrTys : ∀ r ∈ rTys, LLBC.Poly.ResolvedTyWf T pc.env.prog r)
    (hrTrs : ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefWf T pc.env.prog r)
    (hty : ∀ t ∈ tyApps, TyApp.TraitRefsWf T pc.env.prog t)
    (htr : ∀ ta ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta)
    {nst : Bool}
    (h : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
      trId assocId extraTys extraConsts extraTrs nst = some a) :
    TyApp.TraitRefsWf T pc.env.prog a := by
  unfold resolveTraitTypeApp? at h
  cases hdef : getTraitRefDef? pc.bundle trId with
  | error _ => simp [hdef] at h
  | ok trd =>
    rw [hdef] at h; cases trd with
    | Clause depth c _ =>
      dsimp only at h; split at h
      · cases hta : trArgs[c]? with
        | none => simp [hta] at h
        | some ta =>
          rw [hta] at h; cases ta with
          | clause c' => simp only [Option.some.injEq] at h; subst h; trivial
          | concrete r assocTys =>
            simp only [Option.map_eq_some_iff] at h; rcases h with ⟨⟨aid, a0⟩, hf, rfl⟩
            rw [TyApp.traitRefsWf_withNst]
            exact (TyApp.traitRefsWfTraitArg_concrete.mp
              (htr (.concrete r assocTys) (List.mem_of_getElem? hta))).2 (aid, a0) (List.mem_of_find?_eq_some hf)
      · cases h
    | TraitImpl implId _ tArgs cArgs' trArgs' =>
      dsimp only at h
      cases hfi : findTraitImpl? pc.bundle implId with
      | error _ => simp [hfi] at h
      | ok timpl =>
        cases hct : resolveConstsAndTraits T pc.bundle
            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
            (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
        | error _ => simp [hfi, hct] at h
        | ok pr =>
          rcases pr with ⟨mConsts', rTraits'⟩; rw [hfi, hct] at h; dsimp only at h
          cases hf : timpl.types.find? (·.1 == assocId) with
          | none => simp [hf] at h
          | some p =>
            rw [hf] at h; simp only [Option.some.injEq] at h; subst h
            rw [TyApp.traitRefsWf_polyWith]
            refine ⟨fun t ht => ?_, buildTraitArgs_traitRefsWf hty htr
              (resolveConstsAndTraits_wf pc.oracleValid pc.polyTysWf
                (LLBC.Poly.MonoEnvWf.of_empty_parents rfl hrTys hrTrs (fun _ h => by cases h)) hct)⟩
            simp only [List.mem_map] at ht; rcases ht with ⟨tid, _, rfl⟩
            rw [TyApp.traitRefsWf_poly]; exact ⟨hty, htr⟩
    | _ => simp at h

theorem resolveTraitTypeApp?_noCycleStubs {T : Type} [Target T] (pc : ProgCtx T)
    {rTys : List ResolvedTy} {tyApps : List TyApp} {cArgs : List Int}
    {rTrs : List ResolvedTraitRef} {trArgs : List (TraitArg TyApp)}
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId} {a : TyApp}
    (hrTys : ∀ r ∈ rTys, r.isCycleStub = false)
    (hrTrs : ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefAll (fun x => x.isCycleStub = false) r)
    (hty : ∀ t ∈ tyApps, TyAppNoCycleStubs t)
    (htr : ∀ ta ∈ trArgs, TyAppNoCycleStubs.TyAppNoCycleStubsTraitArg ta)
    {nst : Bool}
    (h : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
      trId assocId extraTys extraConsts extraTrs nst = some a) :
    TyAppNoCycleStubs a := by
  unfold resolveTraitTypeApp? at h
  cases hdef : getTraitRefDef? pc.bundle trId with
  | error _ => simp [hdef] at h
  | ok trd =>
    rw [hdef] at h; cases trd with
    | Clause depth c _ =>
      dsimp only at h; split at h
      · cases hta : trArgs[c]? with
        | none => simp [hta] at h
        | some ta =>
          rw [hta] at h; cases ta with
          | clause c' => simp only [Option.some.injEq] at h; subst h; trivial
          | concrete r assocTys =>
            simp only [Option.map_eq_some_iff] at h; rcases h with ⟨⟨aid, a0⟩, hf, rfl⟩
            rw [tyAppNoCycleStubs_withNst]
            exact (tyAppNoCycleStubsTraitArg_concrete.mp
              (htr (.concrete r assocTys) (List.mem_of_getElem? hta))).2 (aid, a0) (List.mem_of_find?_eq_some hf)
      · cases h
    | TraitImpl implId _ tArgs cArgs' trArgs' =>
      dsimp only at h
      cases hfi : findTraitImpl? pc.bundle implId with
      | error _ => simp [hfi] at h
      | ok timpl =>
        cases hct : resolveConstsAndTraits T pc.bundle
            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
            (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
        | error _ => simp [hfi, hct] at h
        | ok pr =>
          rcases pr with ⟨mConsts', rTraits'⟩; rw [hfi, hct] at h; dsimp only at h
          cases hf : timpl.types.find? (·.1 == assocId) with
          | none => simp [hf] at h
          | some p =>
            rw [hf] at h; simp only [Option.some.injEq] at h; subst h
            rw [tyAppNoCycleStubs_polyWith]
            have henv_nc : LLBC.Poly.EnvNoCycleStubs { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } :=
              LLBC.Poly.EnvNoCycleStubs.of_empty_parents rfl hrTys
                (fun tr htr => resolvedTraitRefAll_to_traitRefAllTy (hrTrs tr htr))
                (fun _ h => by cases h)
            refine ⟨fun t ht => ?_, buildTraitArgs_noCycleStubs hty htr
              (resolveConstsAndTraits_noCycleStubs (pc := pc) henv_nc hct)⟩
            simp only [List.mem_map] at ht; rcases ht with ⟨tid, _, rfl⟩
            rw [tyAppNoCycleStubs_poly]; exact ⟨hty, htr⟩
    | _ => simp at h

theorem resolveTraitTypeApp?_inBounds {T : Type} [Target T] {nTy nTr : Nat} (bundle : PolyBundle)
    {rTys : List ResolvedTy} {tyApps : List TyApp} {cArgs : List Int}
    {rTrs : List ResolvedTraitRef} {trArgs : List (TraitArg TyApp)}
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId} {a : TyApp}
    (hty : ∀ t ∈ tyApps, t.inBounds nTy nTr = true)
    (htr : ∀ ta ∈ trArgs, TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true)
    {nst : Bool}
    (h : resolveTraitTypeApp? T bundle rTys tyApps cArgs rTrs trArgs
      trId assocId extraTys extraConsts extraTrs nst = some a) :
    a.inBounds nTy nTr = true := by
  unfold resolveTraitTypeApp? at h
  cases hdef : getTraitRefDef? bundle trId with
  | error _ => simp [hdef] at h
  | ok trd =>
    rw [hdef] at h; cases trd with
    | Clause depth c _ =>
      dsimp only at h; split at h
      · cases hta : trArgs[c]? with
        | none => simp [hta] at h
        | some ta =>
          rw [hta] at h; cases ta with
          | clause c' =>
            simp only [Option.some.injEq] at h; subst h
            simpa [TyApp.inBounds] using htr (.clause c') (List.mem_of_getElem? hta)
          | concrete r assocTys =>
            simp only [Option.map_eq_some_iff] at h; rcases h with ⟨⟨aid, a0⟩, hf, rfl⟩
            rw [TyApp.inBounds_withNst]
            have hbd := htr (.concrete r assocTys) (List.mem_of_getElem? hta)
            rw [TyApp.inBoundsTraitArg_concrete, List.all_eq_true] at hbd
            exact hbd (aid, a0) (List.mem_of_find?_eq_some hf)
      · cases h
    | TraitImpl implId _ tArgs cArgs' trArgs' =>
      dsimp only at h
      cases hfi : findTraitImpl? bundle implId with
      | error _ => simp [hfi] at h
      | ok timpl =>
        cases hct : resolveConstsAndTraits T bundle
            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
            (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
        | error _ => simp [hfi, hct] at h
        | ok pr =>
          rcases pr with ⟨mConsts', rTraits'⟩; rw [hfi, hct] at h; dsimp only at h
          cases hf : timpl.types.find? (·.1 == assocId) with
          | none => simp [hf] at h
          | some p =>
            rw [hf] at h; simp only [Option.some.injEq] at h; subst h
            rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
            refine ⟨fun t ht => ?_, buildTraitArgs_inBounds hty htr⟩
            simp only [List.mem_map] at ht; rcases ht with ⟨tid, _, rfl⟩
            rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hty, htr⟩
    | _ => simp at h

theorem resolveTraitTypeApp?_assocCovered {T : Type} [Target T]
    {trSub : List (TraitArg TyApp)} {assocSub : Nat → Nat → Option TyApp} (bundle : PolyBundle)
    {rTys : List ResolvedTy} {tyApps : List TyApp} {cArgs : List Int}
    {rTrs : List ResolvedTraitRef} {trArgs : List (TraitArg TyApp)}
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId} {a : TyApp}
    (hty : ∀ t ∈ tyApps, t.AssocCovered trSub assocSub)
    (htr : ∀ ta ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg trSub assocSub ta)
    (hclause : ∀ c', (∃ ta, ta = .clause c' ∧ ta ∈ trArgs) →
      assocSub c' assocId ≠ none ∨ (∃ c'', trSub[c']? = some (.clause c'')))
    {nst : Bool}
    (h : resolveTraitTypeApp? T bundle rTys tyApps cArgs rTrs trArgs
      trId assocId extraTys extraConsts extraTrs nst = some a) :
    a.AssocCovered trSub assocSub := by
  unfold resolveTraitTypeApp? at h
  cases hdef : getTraitRefDef? bundle trId with
  | error _ => simp [hdef] at h
  | ok trd =>
    rw [hdef] at h; cases trd with
    | Clause depth c _ =>
      dsimp only at h; split at h
      · cases hta : trArgs[c]? with
        | none => simp [hta] at h
        | some ta =>
          rw [hta] at h; cases ta with
          | clause c' =>
            simp only [Option.some.injEq] at h; subst h
            simpa [TyApp.assocCovered_assoc] using hclause c' ⟨.clause c', rfl, List.mem_of_getElem? hta⟩
          | concrete r assocTys =>
            simp only [Option.map_eq_some_iff] at h; rcases h with ⟨⟨aid, a0⟩, hf, rfl⟩
            rw [TyApp.assocCovered_withNst]
            have hcov := htr (.concrete r assocTys) (List.mem_of_getElem? hta)
            rw [TyApp.assocCoveredTraitArg_concrete] at hcov
            exact hcov (aid, a0) (List.mem_of_find?_eq_some hf)
      · cases h
    | TraitImpl implId _ tArgs cArgs' trArgs' =>
      dsimp only at h
      cases hfi : findTraitImpl? bundle implId with
      | error _ => simp [hfi] at h
      | ok timpl =>
        cases hct : resolveConstsAndTraits T bundle
            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
            (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
        | error _ => simp [hfi, hct] at h
        | ok pr =>
          rcases pr with ⟨mConsts', rTraits'⟩; rw [hfi, hct] at h; dsimp only at h
          cases hf : timpl.types.find? (·.1 == assocId) with
          | none => simp [hf] at h
          | some p =>
            rw [hf] at h; simp only [Option.some.injEq] at h; subst h
            rw [TyApp.assocCovered_polyWith]
            refine ⟨fun t ht => ?_, buildTraitArgs_assocCovered hty htr⟩
            simp only [List.mem_map] at ht; rcases ht with ⟨tid, _, rfl⟩
            rw [TyApp.assocCovered_poly]; exact ⟨hty, htr⟩
    | _ => simp at h

theorem resolveTraitTypeApp?_concreteAssocsPolyRoot {T : Type} [Target T] (bundle : PolyBundle)
    {rTys : List ResolvedTy} {tyApps : List TyApp} {cArgs : List Int}
    {rTrs : List ResolvedTraitRef} {trArgs : List (TraitArg TyApp)}
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId} {a : TyApp}
    (hty : ∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot)
    (htr : ∀ ta ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg ta)
    {nst : Bool}
    (h : resolveTraitTypeApp? T bundle rTys tyApps cArgs rTrs trArgs
      trId assocId extraTys extraConsts extraTrs nst = some a) :
    a.ConcreteAssocsPolyRoot := by
  unfold resolveTraitTypeApp? at h
  cases hdef : getTraitRefDef? bundle trId with
  | error _ => simp [hdef] at h
  | ok trd =>
    rw [hdef] at h; cases trd with
    | Clause depth c _ =>
      dsimp only at h; split at h
      · cases hta : trArgs[c]? with
        | none => simp [hta] at h
        | some ta =>
          rw [hta] at h; cases ta with
          | clause c' => simp only [Option.some.injEq] at h; subst h; trivial
          | concrete r assocTys =>
            simp only [Option.map_eq_some_iff] at h; rcases h with ⟨⟨aid, a0⟩, hf, rfl⟩
            rw [TyApp.concreteAssocsPolyRoot_withNst]
            have hc := htr (.concrete r assocTys) (List.mem_of_getElem? hta)
            rw [TyApp.concreteAssocsPolyRootTraitArg_concrete] at hc
            exact (hc (aid, a0) (List.mem_of_find?_eq_some hf)).2
      · cases h
    | TraitImpl implId _ tArgs cArgs' trArgs' =>
      dsimp only at h
      cases hfi : findTraitImpl? bundle implId with
      | error _ => simp [hfi] at h
      | ok timpl =>
        cases hct : resolveConstsAndTraits T bundle
            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
            (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
        | error _ => simp [hfi, hct] at h
        | ok pr =>
          rcases pr with ⟨mConsts', rTraits'⟩; rw [hfi, hct] at h; dsimp only at h
          cases hf : timpl.types.find? (·.1 == assocId) with
          | none => simp [hf] at h
          | some p =>
            rw [hf] at h; simp only [Option.some.injEq] at h; subst h
            rw [TyApp.concreteAssocsPolyRoot_polyWith]
            refine ⟨fun t ht => ?_, buildTraitArgs_concreteAssocsPolyRoot hty htr⟩
            simp only [List.mem_map] at ht; rcases ht with ⟨tid, _, rfl⟩
            rw [TyApp.concreteAssocsPolyRoot_poly]; exact ⟨hty, htr⟩
    | _ => simp at h

theorem resolveTraitTypeApp?_subst {T : Type} [Target T] {nTy nTr : Nat} (bundle : PolyBundle)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp)
    (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (trId : TraitRefId) (assocId : Nat)
    (extraTys : List PolyTyId) (extraConsts : List PolyConst) (extraTrs : List TraitRefId)
    (htrLen : nTr ≤ trSub.length)
    (hbdTr : ∀ ta ∈ trArgs, TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true)
    (hconcTr : ∀ ta ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg ta)
    (nst : Bool := true) :
    let tyApps' := tyApps.map (TyApp.subst tySub cSub trSub assocSub)
    let trArgs' := trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)
    match resolveTraitTypeApp? T bundle rTys tyApps cArgs rTrs trArgs
            trId assocId extraTys extraConsts extraTrs nst with
    | none =>
      resolveTraitTypeApp? T bundle rTys tyApps' cArgs rTrs trArgs'
        trId assocId extraTys extraConsts extraTrs nst = none
    | some a =>
      (resolveTraitTypeApp? T bundle rTys tyApps' cArgs rTrs trArgs'
        trId assocId extraTys extraConsts extraTrs nst =
          some (a.subst tySub cSub trSub assocSub)) ∨
      (∃ c', a = .assoc c' assocId ∧ c' < nTr ∧
        match trSub[c']? with
        | some (.clause c'') =>
          resolveTraitTypeApp? T bundle rTys tyApps' cArgs rTrs trArgs'
            trId assocId extraTys extraConsts extraTrs nst = some (.assoc c'' assocId)
        | some (.concrete _ assocTys') =>
          resolveTraitTypeApp? T bundle rTys tyApps' cArgs rTrs trArgs'
            trId assocId extraTys extraConsts extraTrs nst =
              (assocTys'.find? (·.1 == assocId)).map (fun p => p.2.withNst nst)
        | none => False) := by
  dsimp only; unfold resolveTraitTypeApp?
  cases hdef : getTraitRefDef? bundle trId with
  | error _ => simp
  | ok trd =>
    cases trd with
    | Clause depth c _ =>
      by_cases hcond : (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
      · simp only [hcond, ↓reduceIte, List.getElem?_map]
        cases hta : trArgs[c]? with
        | none => simp
        | some ta =>
          cases ta with
          | clause c' =>
            have hc' : c' < nTr := by simpa [TyApp.inBounds.inBoundsTraitArg] using hbdTr (.clause c') (List.mem_of_getElem? hta)
            have hget : trSub[c']? = some trSub[c'] := List.getElem?_eq_getElem (by omega)
            cases hsub : trSub[c'] with
            | clause c'' => right; exact ⟨c', rfl, hc', by simp [hget, hsub]⟩
            | concrete r' assocTys' => right; exact ⟨c', rfl, hc', by simp [hget, hsub]⟩
          | concrete r assocTys =>
            simp only [Option.map_some, TyApp.substTraitArg_concrete]
            have hfind : ∀ (xs : List (Nat × TyApp)),
                (xs.map (fun (aid, a) => (aid, TyApp.subst tySub cSub trSub assocSub a))).find? (·.1 == assocId) =
                (xs.find? (·.1 == assocId)).map (fun (aid, a) => (aid, TyApp.subst tySub cSub trSub assocSub a)) := by
              intro xs; induction xs with
              | nil => rfl
              | cons p rest ih =>
                rcases p with ⟨aid, a⟩; simp only [List.map_cons, List.find?_cons]
                cases (aid == assocId); exact ih; rfl
            rw [hfind assocTys]
            cases hf : assocTys.find? (·.1 == assocId) with
            | none => rfl
            | some p =>
              left
              rcases p with ⟨aid, a0⟩
              have hc := hconcTr (.concrete r assocTys) (List.mem_of_getElem? hta)
              rw [TyApp.concreteAssocsPolyRootTraitArg_concrete] at hc
              obtain ⟨⟨id0, ts0, cs0, trs0, hpoly | hpoly⟩, _⟩ :=
                hc (aid, a0) (List.mem_of_find?_eq_some hf)
              · subst hpoly; cases nst <;> simp
              · subst hpoly; cases nst <;> simp
      · simp [hcond]
    | TraitImpl implId _ tArgs cArgs' trArgs' =>
      dsimp only
      cases findTraitImpl? bundle implId with
      | error _ => simp
      | ok timpl =>
        cases resolveConstsAndTraits T bundle
            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
            (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
        | error _ => simp
        | ok pr =>
          rcases pr with ⟨mConsts', rTraits'⟩; dsimp only
          cases timpl.types.find? (·.1 == assocId) with
          | none => simp
          | some _ => left; simp only [TyApp.subst_polyWith, TyApp.subst_poly, List.map_map, Function.comp_def, buildTraitArgs_subst]
    | _ => simp

end TraitTypeHelpers

/-! ## Section 1c: Syntactic Alias-Depth Bound (`TyApp.aliasDepthLe`) -/

section AliasDepthSection

/-- Synthesize the trait-argument shape (erasing `ResolvedTraitRef` payloads and consts)
    used by `TyApp.aliasDepthLe` when stepping into `.TraitType` and `.Adt` bodies. -/
def synthTraitArgForDepth (fuel : Nat) (bundle : PolyBundle) (tyApps : List TyApp)
    (cArgs : List Int) (trArgs : List (TraitArg TyApp)) (trId : TraitRefId) : TraitArg TyApp :=
  match getTraitRefDef? bundle trId with
  | .ok (.Clause 0 c _) =>
    match trArgs[c]? with
    | some ta => ta
    | none => .concrete .NoopDestruct []
  | .ok (.TraitImpl implId _ tArgs _ trRefs) =>
    match findTraitImpl? bundle implId with
    | .ok timpl =>
      let nestedTrs :=
        match fuel with
        | 0 => trRefs.map fun _ => .concrete .NoopDestruct []
        | fuel' + 1 => trRefs.map (synthTraitArgForDepth fuel' bundle tyApps cArgs trArgs)
      .concrete .NoopDestruct (timpl.types.map fun (aid, pty) =>
        (aid, TyApp.poly pty (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs)
          [] nestedTrs))
    | .error _ => .concrete .NoopDestruct []
  | _ => .concrete .NoopDestruct []

/-- Syntactic alias-depth bound: `TyApp.aliasDepthLe bundle t k adtIsContractive? structFuel = true`
    guarantees `concretizesApp` / `evalStepFuel` at any `af ≥ k` has zero `aliasFuel` exhaustion
    when `structFuel` suffices for struct/enum/array structural recursion (default `64`).
    Supports `.Pattern`, `.TypeVar`, `.TraitType`, `.Array`, and `.Adt` (`.Alias`, non-contractive
    `sem.adtEnv`, `isBox || isUnsafeCell || isUnsafePinned`, `.Struct`, `.Enum`). -/
def TyApp.aliasDepthLe (bundle : PolyBundle) (t : TyApp) (k : Nat)
    (adtIsContractive? : Nat → Option Bool := fun _ => none)
    (structFuel : Nat := 64) : Bool :=
  match t with
  | .base _ => true
  | .assoc _ _ => true
  | .poly id tyApps cArgs trArgs
  | .polyNoTrees id tyApps cArgs trArgs =>
    match getPolyTy? bundle id with
    | .ok (.Pattern baseId _) =>
      match k with
      | 0 => false
      | k' + 1 => aliasDepthLe bundle (.poly baseId tyApps cArgs trArgs) k' adtIsContractive? structFuel
    | .ok (.TypeVar depth vid) =>
      if depth == 0 then
        match harg : tyApps[vid]? with
        | some a =>
          have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
          aliasDepthLe bundle a k adtIsContractive? structFuel
        | none => true
      else true
    | .ok (.TraitType trId assocId extraTys extraConsts extraTrs) =>
      match k with
      | 0 => false
      | k' + 1 =>
        match getTraitRefDef? bundle trId with
        | .ok (.Clause depth c _) =>
          if depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty then
            match trArgs[c]? with
            | some (.clause _) => true
            | some (.concrete _ assocTys) =>
              match assocTys.find? (·.1 == assocId) with
              | some (_, a0) => aliasDepthLe bundle a0 k' adtIsContractive? structFuel
              | none => true
            | none => true
          else true
        | .ok (.TraitImpl implId _ tArgs _ trArgs') =>
          match findTraitImpl? bundle implId with
          | .ok timpl =>
            match timpl.types.find? (·.1 == assocId) with
            | some (_, assocPolyTy) =>
              let subTrs := (trArgs' ++ extraTrs).map
                (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)
              aliasDepthLe bundle
                (.poly assocPolyTy ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                  [] subTrs)
                k' adtIsContractive? structFuel
            | none => true
          | .error _ => true
        | _ => true
    | .ok (.Array elem _) =>
      match structFuel with
      | 0 => false
      | sf' + 1 =>
        aliasDepthLe bundle (.poly elem tyApps cArgs trArgs) k adtIsContractive? sf'
    | .ok (.Adt declId tArgs _ trArgs') =>
      match findAdt? bundle declId with
      | .ok adt =>
        let subApps := tArgs.map (fun tid => TyApp.poly tid tyApps cArgs trArgs)
        let subTrs := trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)
        match adt.kind with
        | .Alias inner =>
          match k with
          | 0 => false
          | k' + 1 =>
            aliasDepthLe bundle (.poly inner subApps [] subTrs) k' adtIsContractive? structFuel
        | _ =>
          match adtIsContractive? declId with
          | some true => true
          | some false =>
            match k with
            | 0 => false
            | k' + 1 =>
              subApps.all (fun s => aliasDepthLe bundle s k' adtIsContractive? structFuel)
          | none =>
            if or adt.isBox (or adt.isUnsafeCell adt.isUnsafePinned) then true
            else
              match adt.kind with
              | .Struct fields =>
                match structFuel with
                | 0 => false
                | sf' + 1 =>
                  fields.all (fun fid =>
                    aliasDepthLe bundle (.poly fid subApps [] subTrs) k adtIsContractive? sf')
              | .Enum variants =>
                match structFuel with
                | 0 => false
                | sf' + 1 =>
                  variants.all (fun (_, _, vFields) =>
                    vFields.all (fun fid =>
                      aliasDepthLe bundle (.poly fid subApps [] subTrs) k adtIsContractive? sf'))
              | _ => true
      | .error _ => true
    | _ => true
termination_by (k, structFuel, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

@[simp] theorem TyApp.aliasDepthLe_base (bundle : PolyBundle) (i k : Nat)
    (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) :
    TyApp.aliasDepthLe bundle (.base i) k adtIsContractive? structFuel = true := by
  unfold TyApp.aliasDepthLe; rfl

@[simp] theorem TyApp.aliasDepthLe_assoc (bundle : PolyBundle) (c aid k : Nat)
    (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) :
    TyApp.aliasDepthLe bundle (.assoc c aid) k adtIsContractive? structFuel = true := by
  unfold TyApp.aliasDepthLe; rfl

theorem TyApp.aliasDepthLe_typeVar (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtIsContractive? : Nat → Option Bool) (structFuel : Nat)
    (depth vid : Nat) (hpty : getPolyTy? bundle id = .ok (.TypeVar depth vid)) :
    TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? structFuel =
      if depth == 0 then
        match tyApps[vid]? with
        | some a => TyApp.aliasDepthLe bundle a k adtIsContractive? structFuel
        | none => true
      else true := by
  conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]
  dsimp only; split
  · split <;> rename_i harg <;> simp [harg]
  · rfl

theorem TyApp.aliasDepthLe_polyNoTrees (bundle : PolyBundle) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) :
    TyApp.aliasDepthLe bundle (.polyNoTrees id tyApps cArgs trArgs) k adtIsContractive? structFuel =
      TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? structFuel := by
  unfold TyApp.aliasDepthLe; rfl

theorem TyApp.aliasDepthLe_polyWith (bundle : PolyBundle) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (k : Nat) (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) :
    TyApp.aliasDepthLe bundle (TyApp.polyWith nst id tyApps cArgs trArgs) k adtIsContractive? structFuel =
      TyApp.aliasDepthLe bundle (.poly id tyApps cArgs trArgs) k adtIsContractive? structFuel := by
  cases nst
  · exact TyApp.aliasDepthLe_polyNoTrees bundle id tyApps cArgs trArgs k adtIsContractive? structFuel
  · rfl

@[simp] theorem TyApp.aliasDepthLe_withNst (bundle : PolyBundle) (nst : Bool) (t : TyApp)
    (k : Nat) (adtIsContractive? : Nat → Option Bool) (structFuel : Nat) :
    TyApp.aliasDepthLe bundle (t.withNst nst) k adtIsContractive? structFuel =
      TyApp.aliasDepthLe bundle t k adtIsContractive? structFuel := by
  cases t with
  | base _ | assoc _ _ => cases nst <;> rfl
  | poly id ts cs trs | polyNoTrees id ts cs trs =>
    cases nst <;> simp [TyApp.withNst, TyApp.aliasDepthLe_polyNoTrees]

/-- Erase metadata irrelevant to `TyApp.aliasDepthLe`: `polyWith` tree flag (`nst`),
    const arguments (`cArgs`), and `ResolvedTraitRef` payloads inside `.concrete` (keeping `assocTys`). -/
def TyApp.stripMeta : TyApp → TyApp
  | .base i => .base i
  | .assoc c aid => .assoc c aid
  | .poly id ts _ trs => .poly id (stripMetaList ts) [] (stripMetaTraitArgs trs)
  | .polyNoTrees id ts _ trs => .poly id (stripMetaList ts) [] (stripMetaTraitArgs trs)
where
  stripMetaList : List TyApp → List TyApp
    | [] => []
    | t :: ts => stripMeta t :: stripMetaList ts
  stripMetaTraitArg : TraitArg TyApp → TraitArg TyApp
    | .clause c => .clause c
    | .concrete _ assocs => .concrete .NoopDestruct (stripMetaAssocs assocs)
  stripMetaTraitArgs : List (TraitArg TyApp) → List (TraitArg TyApp)
    | [] => []
    | tr :: trs => stripMetaTraitArg tr :: stripMetaTraitArgs trs
  stripMetaAssocs : List (Nat × TyApp) → List (Nat × TyApp)
    | [] => []
    | (aid, a) :: rest => (aid, stripMeta a) :: stripMetaAssocs rest

theorem TyApp.stripMetaList_eq_map (ts : List TyApp) :
    TyApp.stripMeta.stripMetaList ts = ts.map TyApp.stripMeta := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [TyApp.stripMeta.stripMetaList, ih]

theorem TyApp.stripMetaAssocs_eq_map (assocs : List (Nat × TyApp)) :
    TyApp.stripMeta.stripMetaAssocs assocs =
      assocs.map (fun (aid, a) => (aid, TyApp.stripMeta a)) := by
  induction assocs with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨aid, a⟩; simp [TyApp.stripMeta.stripMetaAssocs, ih]

theorem TyApp.stripMetaTraitArgs_eq_map (trs : List (TraitArg TyApp)) :
    TyApp.stripMeta.stripMetaTraitArgs trs = trs.map TyApp.stripMeta.stripMetaTraitArg := by
  induction trs with
  | nil => rfl
  | cons tr trs ih => simp [TyApp.stripMeta.stripMetaTraitArgs, ih]

@[simp] theorem TyApp.stripMetaTraitArg_clause (c : Nat) :
    TyApp.stripMeta.stripMetaTraitArg (.clause c) = .clause c := rfl

@[simp] theorem TyApp.stripMetaTraitArg_concrete (r : ResolvedTraitRef)
    (assocs : List (Nat × TyApp)) :
    TyApp.stripMeta.stripMetaTraitArg (.concrete r assocs) =
      .concrete .NoopDestruct (assocs.map (fun (aid, a) => (aid, TyApp.stripMeta a))) := by
  simp [TyApp.stripMeta.stripMetaTraitArg, TyApp.stripMetaAssocs_eq_map]

@[simp] theorem TyApp.stripMeta_poly (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    TyApp.stripMeta (.poly id ts cs trs) =
      .poly id (ts.map TyApp.stripMeta) [] (trs.map TyApp.stripMeta.stripMetaTraitArg) := by
  simp [TyApp.stripMeta, TyApp.stripMetaList_eq_map, TyApp.stripMetaTraitArgs_eq_map]

@[simp] theorem TyApp.stripMeta_polyNoTrees (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    TyApp.stripMeta (.polyNoTrees id ts cs trs) =
      .poly id (ts.map TyApp.stripMeta) [] (trs.map TyApp.stripMeta.stripMetaTraitArg) := by
  simp [TyApp.stripMeta, TyApp.stripMetaList_eq_map, TyApp.stripMetaTraitArgs_eq_map]

@[simp] theorem TyApp.stripMeta_polyWith (nst : Bool) (id : PolyTyId) (ts : List TyApp)
    (cs : List Int) (trs : List (TraitArg TyApp)) :
    TyApp.stripMeta (TyApp.polyWith nst id ts cs trs) =
      .poly id (ts.map TyApp.stripMeta) [] (trs.map TyApp.stripMeta.stripMetaTraitArg) := by
  cases nst <;> simp

@[simp] theorem TyApp.stripMeta_withNst (nst : Bool) (t : TyApp) :
    TyApp.stripMeta (t.withNst nst) = TyApp.stripMeta t := by
  cases t <;> cases nst <;> simp [TyApp.withNst]

mutual
private theorem stripMeta_idem_aux : ∀ (t : TyApp), t.stripMeta.stripMeta = t.stripMeta
  | .base _ => rfl
  | .assoc _ _ => rfl
  | .poly id ts _ trs => by
    simp only [TyApp.stripMeta, TyApp.stripMetaList_eq_map, TyApp.stripMetaTraitArgs_eq_map,
      List.map_map, Function.comp_def]
    rw [stripMetaList_idem_aux ts, stripMetaTraitArgs_idem_aux trs]
  | .polyNoTrees id ts _ trs => by
    simp only [TyApp.stripMeta, TyApp.stripMetaList_eq_map, TyApp.stripMetaTraitArgs_eq_map,
      List.map_map, Function.comp_def]
    rw [stripMetaList_idem_aux ts, stripMetaTraitArgs_idem_aux trs]
private theorem stripMetaList_idem_aux :
    ∀ (ts : List TyApp), ts.map (fun x => x.stripMeta.stripMeta) = ts.map TyApp.stripMeta
  | [] => rfl
  | t :: ts => by
    simp only [List.map_cons, stripMeta_idem_aux t, stripMetaList_idem_aux ts]
private theorem stripMetaTraitArg_idem_aux :
    ∀ (ta : TraitArg TyApp),
      TyApp.stripMeta.stripMetaTraitArg (TyApp.stripMeta.stripMetaTraitArg ta) =
        TyApp.stripMeta.stripMetaTraitArg ta
  | .clause _ => rfl
  | .concrete _ assocs => by
    simp only [TyApp.stripMetaTraitArg_concrete, List.map_map, Function.comp_def]
    congr 1; exact stripMetaAssocs_idem_aux assocs
private theorem stripMetaTraitArgs_idem_aux :
    ∀ (trs : List (TraitArg TyApp)),
      trs.map (fun x => TyApp.stripMeta.stripMetaTraitArg (TyApp.stripMeta.stripMetaTraitArg x)) =
        trs.map TyApp.stripMeta.stripMetaTraitArg
  | [] => rfl
  | ta :: trs => by
    simp only [List.map_cons, stripMetaTraitArg_idem_aux ta, stripMetaTraitArgs_idem_aux trs]
private theorem stripMetaAssocs_idem_aux :
    ∀ (assocs : List (Nat × TyApp)),
      assocs.map (fun x => (x.fst, x.snd.stripMeta.stripMeta)) =
        assocs.map (fun x => (x.fst, x.snd.stripMeta))
  | [] => rfl
  | (aid, a) :: rest => by
    simp only [List.map_cons, stripMeta_idem_aux a]
    exact congrArg (List.cons (aid, a.stripMeta)) (stripMetaAssocs_idem_aux rest)
end

@[simp] theorem TyApp.stripMeta_idem (t : TyApp) : t.stripMeta.stripMeta = t.stripMeta :=
  stripMeta_idem_aux t

@[simp] theorem TyApp.stripMetaTraitArg_idem (ta : TraitArg TyApp) :
    TyApp.stripMeta.stripMetaTraitArg (TyApp.stripMeta.stripMetaTraitArg ta) =
      TyApp.stripMeta.stripMetaTraitArg ta :=
  stripMetaTraitArg_idem_aux ta

theorem TyApp.stripMeta_mkAdtSubApps (bundle : PolyBundle) (adt : PolyAdtDecl)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (nst : Bool := true) :
    (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs nst).map TyApp.stripMeta =
      (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs).map TyApp.stripMeta := by
  apply List.ext_getElem
  · simp [mkAdtSubApps]
  · intro i _ _
    simp [mkAdtSubApps]

private theorem synthTraitArgForDepth_stripMeta (bundle : PolyBundle)
    (tyApps : List TyApp) (cArgs cArgs' : List Int) (trArgs : List (TraitArg TyApp)) :
    ∀ (fuel : Nat) (trId : TraitRefId),
      TyApp.stripMeta.stripMetaTraitArg
          (synthTraitArgForDepth fuel bundle tyApps cArgs trArgs trId) =
        TyApp.stripMeta.stripMetaTraitArg
          (synthTraitArgForDepth fuel bundle (tyApps.map TyApp.stripMeta) cArgs'
            (trArgs.map TyApp.stripMeta.stripMetaTraitArg) trId)
  | fuel, trId => by
    unfold synthTraitArgForDepth
    cases getTraitRefDef? bundle trId with
    | error _ => rfl
    | ok trd =>
      cases trd with
      | Clause depth c _ =>
        by_cases hd : depth = 0
        · subst hd; simp only [List.getElem?_map]
          cases trArgs[c]? with
          | none => simp
          | some ta => cases ta <;> simp
        · simp [hd]
      | TraitImpl implId _ tArgs _ trRefs =>
        dsimp only
        cases findTraitImpl? bundle implId with
        | error _ => rfl
        | ok timpl =>
          simp only [TyApp.stripMetaTraitArg_concrete, List.map_map, Function.comp_def,
            TyApp.stripMeta_poly, TyApp.stripMeta_idem, TyApp.stripMetaTraitArg_idem]
          congr 1
          refine List.map_congr_left fun ⟨aid, pty⟩ _ => ?_
          dsimp only; congr 1
          cases fuel with
          | zero => simp [List.map_map, Function.comp_def]
          | succ fuel' =>
            simp only [List.map_map, Function.comp_def]
            congr 1
            exact List.map_congr_left fun subId _ =>
              synthTraitArgForDepth_stripMeta bundle tyApps cArgs cArgs' trArgs fuel' subId
      | _ => rfl

theorem TyApp.aliasDepthLe_stripMeta (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) :
    ∀ (k structFuel : Nat) (t : TyApp),
      TyApp.aliasDepthLe bundle t k adtIsContractive? structFuel =
        TyApp.aliasDepthLe bundle t.stripMeta k adtIsContractive? structFuel
  | _, _, .base _ => by unfold TyApp.aliasDepthLe; rfl
  | _, _, .assoc _ _ => by unfold TyApp.aliasDepthLe; rfl
  | k, sf, .poly id tyApps cArgs trArgs
  | k, sf, .polyNoTrees id tyApps cArgs trArgs => by
    first
    | rw [TyApp.stripMeta_poly]
    | (rw [TyApp.aliasDepthLe_polyNoTrees, TyApp.stripMeta_polyNoTrees])
    cases hpty : getPolyTy? bundle id with
    | error _ => unfold TyApp.aliasDepthLe; rw [hpty]
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k with
        | zero =>
          conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]
        | succ k' =>
          conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]
          simpa [TyApp.stripMeta_poly] using
            aliasDepthLe_stripMeta bundle adtIsContractive? k' sf (.poly baseId tyApps cArgs trArgs)
      | TypeVar depth vid =>
        rw [TyApp.aliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty,
          TyApp.aliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty]
        by_cases hd : (depth == 0) = true
        · simp only [hd, ↓reduceIte, List.getElem?_map]
          cases harg : tyApps[vid]? with
          | none => rfl
          | some a =>
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            exact aliasDepthLe_stripMeta bundle adtIsContractive? k sf a
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        cases k with
        | zero =>
          conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]
        | succ k' =>
          conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
          conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
          cases getTraitRefDef? bundle trId with
          | error _ => rfl
          | ok trd =>
            cases trd with
            | Clause depth c _ =>
              by_cases hc : (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
              · simp only [hc, ↓reduceIte, List.getElem?_map]
                cases hta : trArgs[c]? with
                | none => rfl
                | some ta =>
                  cases ta with
                  | clause _ => rfl
                  | concrete _ assocTys =>
                    simp only [Option.map_some, TyApp.stripMetaTraitArg_concrete]
                    have hfind : ∀ (xs : List (Nat × TyApp)),
                        (xs.map (fun (aid, a) => (aid, TyApp.stripMeta a))).find? (·.1 == assocId) =
                        (xs.find? (·.1 == assocId)).map (fun (aid, a) => (aid, TyApp.stripMeta a)) := by
                      intro xs; induction xs with
                      | nil => rfl
                      | cons p rest ih =>
                        rcases p with ⟨aid, a⟩; simp only [List.map_cons, List.find?_cons]
                        cases (aid == assocId); exact ih; rfl
                    rw [hfind assocTys]
                    cases assocTys.find? (·.1 == assocId) with
                    | none => rfl
                    | some p => exact aliasDepthLe_stripMeta bundle adtIsContractive? k' sf p.2
              · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            | TraitImpl implId _ tArgs _ trArgs' =>
              dsimp only
              cases findTraitImpl? bundle implId with
              | error _ => rfl
              | ok timpl =>
                dsimp only
                cases timpl.types.find? (·.1 == assocId) with
                | none => rfl
                | some p =>
                  dsimp only
                  have h1 := aliasDepthLe_stripMeta bundle adtIsContractive? k' sf
                    (.poly p.2 ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                      [] ((trArgs' ++ extraTrs).map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
                  have h2 := aliasDepthLe_stripMeta bundle adtIsContractive? k' sf
                    (.poly p.2 ((tArgs ++ extraTys).map fun tid =>
                        TyApp.poly tid (tyApps.map TyApp.stripMeta) [] (trArgs.map TyApp.stripMeta.stripMetaTraitArg))
                      [] ((trArgs' ++ extraTrs).map
                        (synthTraitArgForDepth 16 bundle (tyApps.map TyApp.stripMeta) []
                          (trArgs.map TyApp.stripMeta.stripMetaTraitArg))))
                  rw [h1, h2]
                  congr 1
                  simp only [TyApp.stripMeta_poly, List.map_map, Function.comp_def,
                    TyApp.stripMeta_idem, TyApp.stripMetaTraitArg_idem]
                  congr 1
                  exact List.map_congr_left fun trId _ =>
                    synthTraitArgForDepth_stripMeta bundle tyApps cArgs [] trArgs 16 trId
            | _ => rfl
      | Array elem _ =>
        cases sf with
        | zero =>
          conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]
        | succ sf' =>
          conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]
          simpa [TyApp.stripMeta_poly] using
            aliasDepthLe_stripMeta bundle adtIsContractive? k sf' (.poly elem tyApps cArgs trArgs)
      | Adt declId tArgs _ trArgs' =>
        conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
        conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
        cases findAdt? bundle declId with
        | error _ => rfl
        | ok adt =>
          dsimp only
          cases adt.kind with
          | Alias inner =>
            cases k with
            | zero => rfl
            | succ k' =>
              dsimp only
              have h1 := aliasDepthLe_stripMeta bundle adtIsContractive? k' sf
                (.poly inner (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                  [] (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
              have h2 := aliasDepthLe_stripMeta bundle adtIsContractive? k' sf
                (.poly inner (tArgs.map fun tid =>
                    TyApp.poly tid (tyApps.map TyApp.stripMeta) [] (trArgs.map TyApp.stripMeta.stripMetaTraitArg))
                  [] (trArgs'.map
                    (synthTraitArgForDepth 16 bundle (tyApps.map TyApp.stripMeta) []
                      (trArgs.map TyApp.stripMeta.stripMetaTraitArg))))
              rw [h1, h2]
              congr 1
              simp only [TyApp.stripMeta_poly, List.map_map, Function.comp_def,
                TyApp.stripMeta_idem, TyApp.stripMetaTraitArg_idem]
              congr 1
              exact List.map_congr_left fun trId _ =>
                synthTraitArgForDepth_stripMeta bundle tyApps cArgs [] trArgs 16 trId
          | Struct fields =>
            dsimp only
            cases adtIsContractive? declId with
            | some b =>
              cases b with
              | true => rfl
              | false =>
                cases k with
                | zero => rfl
                | succ k' =>
                  dsimp only; simp only [List.all_map]
                  congr 1; funext tid; dsimp only [Function.comp_def]
                  simpa [TyApp.stripMeta_poly] using
                    aliasDepthLe_stripMeta bundle adtIsContractive? k' sf (.poly tid tyApps cArgs trArgs)
            | none =>
              dsimp only; split; · rfl
              cases sf with
              | zero => rfl
              | succ sf' =>
                dsimp only
                congr 1; funext fid
                have h1 := aliasDepthLe_stripMeta bundle adtIsContractive? k sf'
                  (.poly fid (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                    [] (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
                have h2 := aliasDepthLe_stripMeta bundle adtIsContractive? k sf'
                  (.poly fid (tArgs.map fun tid =>
                      TyApp.poly tid (tyApps.map TyApp.stripMeta) [] (trArgs.map TyApp.stripMeta.stripMetaTraitArg))
                    [] (trArgs'.map
                      (synthTraitArgForDepth 16 bundle (tyApps.map TyApp.stripMeta) []
                        (trArgs.map TyApp.stripMeta.stripMetaTraitArg))))
                rw [h1, h2]
                congr 1
                simp only [TyApp.stripMeta_poly, List.map_map, Function.comp_def,
                  TyApp.stripMeta_idem, TyApp.stripMetaTraitArg_idem]
                congr 1
                exact List.map_congr_left fun trId _ =>
                  synthTraitArgForDepth_stripMeta bundle tyApps cArgs [] trArgs 16 trId
          | Enum variants =>
            dsimp only
            cases adtIsContractive? declId with
            | some b =>
              cases b with
              | true => rfl
              | false =>
                cases k with
                | zero => rfl
                | succ k' =>
                  dsimp only; simp only [List.all_map]
                  congr 1; funext tid; dsimp only [Function.comp_def]
                  simpa [TyApp.stripMeta_poly] using
                    aliasDepthLe_stripMeta bundle adtIsContractive? k' sf (.poly tid tyApps cArgs trArgs)
            | none =>
              dsimp only; split; · rfl
              cases sf with
              | zero => rfl
              | succ sf' =>
                dsimp only
                congr 1; funext x; rcases x with ⟨_, _, vFields⟩; dsimp only
                congr 1; funext fid
                have h1 := aliasDepthLe_stripMeta bundle adtIsContractive? k sf'
                  (.poly fid (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                    [] (trArgs'.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)))
                have h2 := aliasDepthLe_stripMeta bundle adtIsContractive? k sf'
                  (.poly fid (tArgs.map fun tid =>
                      TyApp.poly tid (tyApps.map TyApp.stripMeta) [] (trArgs.map TyApp.stripMeta.stripMetaTraitArg))
                    [] (trArgs'.map
                      (synthTraitArgForDepth 16 bundle (tyApps.map TyApp.stripMeta) []
                        (trArgs.map TyApp.stripMeta.stripMetaTraitArg))))
                rw [h1, h2]
                congr 1
                simp only [TyApp.stripMeta_poly, List.map_map, Function.comp_def,
                  TyApp.stripMeta_idem, TyApp.stripMetaTraitArg_idem]
                congr 1
                exact List.map_congr_left fun trId _ =>
                  synthTraitArgForDepth_stripMeta bundle tyApps cArgs [] trArgs 16 trId
          | Union _ | Opaque =>
            dsimp only
            cases adtIsContractive? declId with
            | some b =>
              cases b with
              | true => rfl
              | false =>
                cases k with
                | zero => rfl
                | succ k' =>
                  dsimp only; simp only [List.all_map]
                  congr 1; funext tid; dsimp only [Function.comp_def]
                  simpa [TyApp.stripMeta_poly] using
                    aliasDepthLe_stripMeta bundle adtIsContractive? k' sf (.poly tid tyApps cArgs trArgs)
            | none => rfl
      | Int _ _ | Bool | Char | Str | RawByte | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
      | PtrMetadata _ | Ref _ _ | Box _ _
      | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
        unfold TyApp.aliasDepthLe; rw [hpty]
termination_by k sf t => (k, sf, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

theorem TyApp.aliasDepthLe_congr_shape (bundle : PolyBundle)
    (adtIsContractive? : Nat → Option Bool) (k structFuel : Nat)
    {t₁ t₂ : TyApp} (h : t₁.stripMeta = t₂.stripMeta) :
    TyApp.aliasDepthLe bundle t₁ k adtIsContractive? structFuel =
      TyApp.aliasDepthLe bundle t₂ k adtIsContractive? structFuel := by
  rw [TyApp.aliasDepthLe_stripMeta, h, ← TyApp.aliasDepthLe_stripMeta]

private theorem resolveTraitRef?_impl_inv {T : Type} [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (trId : TraitRefId) (fuel : Nat) (rTr : ResolvedTraitRef)
    (implId traitId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (trRefs : List TraitRefId)
    (hdef : getTraitRefDef? bundle trId = .ok (.TraitImpl implId traitId tArgs cArgs trRefs))
    (hres : resolveTraitRef? T bundle env trId fuel = .ok rTr) :
    ∃ implTys implConsts implTrs,
      rTr = .Impl implId implTys implConsts implTrs ∧
      implTrs.length = trRefs.length ∧
      ∀ (i : Nat) (subId : TraitRefId) (subR : ResolvedTraitRef),
        trRefs[i]? = some subId → implTrs[i]? = some subR →
        ∃ fuel', resolveTraitRef? T bundle env subId fuel' = .ok subR := by
  cases fuel with
  | zero => simp [resolveTraitRef?, throw, throwThe, MonadExceptOf.throw] at hres
  | succ fuel' =>
    unfold resolveTraitRef? at hres
    rw [hdef] at hres
    dsimp only [bind, Except.bind] at hres
    obtain ⟨timpl, _, h0⟩ := except_bind_ok hres
    by_cases hneg : timpl.isNegative = true
    · simp [hneg, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h0
    · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at h0
      obtain ⟨rTys, _, h1⟩ := except_bind_ok h0
      obtain ⟨mConsts, _, h2⟩ := except_bind_ok h1
      obtain ⟨mTrs, hmTrs, h3⟩ := except_bind_ok h2
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at h3
      subst h3
      have hfor : ∀ (xs : List TraitRefId) (acc res : List ResolvedTraitRef),
          (forIn xs acc fun tr acc => do
            let rtr ← resolveTraitRef? T bundle env tr fuel'
            return ForInStep.yield (acc ++ [rtr])) = .ok res →
          ∃ ys, res = acc ++ ys ∧ ys.length = xs.length ∧
            ∀ (i : Nat) (subId : TraitRefId) (subR : ResolvedTraitRef),
              xs[i]? = some subId → ys[i]? = some subR →
              resolveTraitRef? T bundle env subId fuel' = .ok subR := by
        intro xs
        induction xs with
        | nil =>
          intro acc res hfor
          simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hfor
          exact ⟨[], by simp [← hfor], rfl, fun i _ _ h => by cases h⟩
        | cons x xs ih =>
          intro acc res hfor
          simp only [List.forIn_cons, bind, Except.bind, Pure.pure, Except.pure] at hfor
          cases hr : resolveTraitRef? T bundle env x fuel' with
          | error _ => simp only [hr] at hfor; contradiction
          | ok r1 =>
            simp only [hr] at hfor
            obtain ⟨ys, hres', hlen, hsub⟩ := ih (acc ++ [r1]) res hfor
            refine ⟨r1 :: ys, by simp [hres', List.append_assoc], by simp [hlen], ?_⟩
            intro i subId subR hxs hys
            cases i with
            | zero =>
              simp only [List.getElem?_cons_zero, Option.some.injEq] at hxs hys
              subst hxs hys; exact hr
            | succ i' => exact hsub i' subId subR hxs hys
      obtain ⟨ys, hys, hlen, hsub⟩ := hfor trRefs [] mTrs hmTrs
      simp only [List.nil_append] at hys
      exact ⟨rTys, mConsts, ys, by simp [hys], hlen, fun i s r hs hr' => ⟨fuel', hsub i s r hs hr'⟩⟩

private theorem buildTraitArgAux_stripMeta_eq_synth {T : Type} [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp)) :
    ∀ (bFuel : Nat) (trId : TraitRefId) (rTr : ResolvedTraitRef) (rFuel : Nat),
      resolveTraitRef? T bundle env trId rFuel = .ok rTr →
      TyApp.stripMeta.stripMetaTraitArg
          (buildTraitArgAux bFuel bundle tyApps cArgs trArgs trId rTr) =
        TyApp.stripMeta.stripMetaTraitArg
          (synthTraitArgForDepth bFuel bundle tyApps cArgs trArgs trId)
  | bFuel, trId, rTr, rFuel, hres => by
    unfold buildTraitArgAux synthTraitArgForDepth
    cases hdef : getTraitRefDef? bundle trId with
    | error _ => rfl
    | ok trd =>
      dsimp only
      cases trd with
      | Clause depth c _ =>
        by_cases hd : depth = 0
        · subst hd
          cases hta : trArgs[c]? with
          | none => simp [hta]
          | some ta => cases ta <;> simp [hta]
        · simp [hd]
      | TraitImpl implId tid tArgs cArgs' trRefs =>
        obtain ⟨implTys, implConsts, implTrs, rfl, hlen, hsub⟩ :=
          resolveTraitRef?_impl_inv bundle env trId rFuel rTr implId tid tArgs cArgs' trRefs hdef hres
        simp only [beq_self_eq_true, ↓reduceIte]
        cases findTraitImpl? bundle implId with
        | error _ => rfl
        | ok timpl =>
          simp only [TyApp.stripMetaTraitArg_concrete, List.map_map, Function.comp_def, TyApp.stripMeta_poly]
          cases bFuel with
          | zero =>
            dsimp only; congr 1
            refine List.map_congr_left fun ⟨aid, pty⟩ _ => ?_
            dsimp only; congr 1; congr 1
            apply List.ext_getElem
            · simp [hlen]
            · intro i _ _; simp
          | succ bFuel' =>
            have hbeq : (trRefs.length == implTrs.length) = true := beq_iff_eq.mpr hlen.symm
            simp only [hbeq, ↓reduceIte]
            congr 1
            refine List.map_congr_left fun ⟨aid, pty⟩ _ => ?_
            dsimp only; congr 1; congr 1
            apply List.ext_getElem
            · simp [hlen]
            · intro i h1 h2
              simp only [List.length_map, List.length_zip, hlen, Nat.min_self] at h1
              simp only [List.getElem_map, List.getElem_zip]
              have hsub1 : trRefs[i]? = some trRefs[i] := List.getElem?_eq_getElem h1
              have hsub2 : implTrs[i]? = some implTrs[i] := List.getElem?_eq_getElem (by omega)
              obtain ⟨f', hf'⟩ := hsub i trRefs[i] implTrs[i] hsub1 hsub2
              exact buildTraitArgAux_stripMeta_eq_synth bundle env tyApps cArgs trArgs
                bFuel' trRefs[i] implTrs[i] f' hf'
      | _ => rfl

theorem buildTraitArgs_stripMeta_eq_synth {T : Type} [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (trIds : List TraitRefId) (rTrs : List ResolvedTraitRef) (rFuel : Nat)
    (hlen : rTrs.length = trIds.length)
    (hres : ∀ (i : Nat) (trId : TraitRefId) (rTr : ResolvedTraitRef),
      trIds[i]? = some trId → rTrs[i]? = some rTr →
      resolveTraitRef? T bundle env trId rFuel = .ok rTr) :
    (buildTraitArgs bundle tyApps cArgs trArgs trIds rTrs).map TyApp.stripMeta.stripMetaTraitArg =
      (trIds.map (synthTraitArgForDepth 16 bundle tyApps cArgs trArgs)).map
        TyApp.stripMeta.stripMetaTraitArg := by
  apply List.ext_getElem
  · simp [buildTraitArgs, hlen]
  · intro i h1 h2
    simp only [buildTraitArgs, List.length_map, List.length_zip, hlen, Nat.min_self] at h1
    simp only [buildTraitArgs, List.getElem_map, List.getElem_zip, buildTraitArg]
    exact buildTraitArgAux_stripMeta_eq_synth bundle env tyApps cArgs trArgs 16 trIds[i] rTrs[i]
      rFuel (hres i trIds[i] rTrs[i] (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem (by omega)))

theorem TyApp.aliasDepthLe_congr_adtEnv (bundle : PolyBundle)
    {f₁ f₂ : Nat → Option Bool} (hf : ∀ id, f₁ id = f₂ id) :
    ∀ (k structFuel : Nat) (t : TyApp),
      TyApp.aliasDepthLe bundle t k f₁ structFuel =
        TyApp.aliasDepthLe bundle t k f₂ structFuel
  | _, _, .base _ => by unfold TyApp.aliasDepthLe; rfl
  | _, _, .assoc _ _ => by unfold TyApp.aliasDepthLe; rfl
  | k, sf, .poly id tyApps cArgs trArgs
  | k, sf, .polyNoTrees id tyApps cArgs trArgs => by
    try rw [TyApp.aliasDepthLe_polyNoTrees, TyApp.aliasDepthLe_polyNoTrees]
    cases hpty : getPolyTy? bundle id with
    | error _ => unfold TyApp.aliasDepthLe; rw [hpty]
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k with
        | zero =>
          conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]
        | succ k' =>
          conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]
          exact aliasDepthLe_congr_adtEnv bundle hf k' sf (.poly baseId tyApps cArgs trArgs)
      | TypeVar depth vid =>
        rw [TyApp.aliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty,
          TyApp.aliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty]
        by_cases hd : (depth == 0) = true
        · simp only [hd, ↓reduceIte]
          cases harg : tyApps[vid]? with
          | none => rfl
          | some a =>
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            exact aliasDepthLe_congr_adtEnv bundle hf k sf a
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        cases k with
        | zero =>
          conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]
        | succ k' =>
          conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
          conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
          cases getTraitRefDef? bundle trId with
          | error _ => rfl
          | ok trd =>
            cases trd with
            | Clause depth c _ =>
              by_cases hc : (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
              · simp only [hc, ↓reduceIte]
                cases trArgs[c]? with
                | none => rfl
                | some ta =>
                  cases ta with
                  | clause _ => rfl
                  | concrete _ assocTys =>
                    dsimp only
                    cases assocTys.find? (·.1 == assocId) with
                    | none => rfl
                    | some p => exact aliasDepthLe_congr_adtEnv bundle hf k' sf p.2
              · simp only [hc, Bool.false_eq_true, ↓reduceIte]
            | TraitImpl implId _ tArgs _ trArgs' =>
              dsimp only
              cases findTraitImpl? bundle implId with
              | error _ => rfl
              | ok timpl =>
                dsimp only
                cases timpl.types.find? (·.1 == assocId) with
                | none => rfl
                | some p =>
                  dsimp only
                  exact aliasDepthLe_congr_adtEnv bundle hf k' sf _
            | _ => rfl
      | Array elem _ =>
        cases sf with
        | zero =>
          conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]
        | succ sf' =>
          conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]
          conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]
          exact aliasDepthLe_congr_adtEnv bundle hf k sf' (.poly elem tyApps cArgs trArgs)
      | Adt declId tArgs _ trArgs' =>
        conv => lhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
        conv => rhs; unfold TyApp.aliasDepthLe; rw [hpty]; dsimp only
        cases findAdt? bundle declId with
        | error _ => rfl
        | ok adt =>
          dsimp only
          cases adt.kind with
          | Alias inner =>
            cases k with
            | zero => rfl
            | succ k' =>
              dsimp only
              exact aliasDepthLe_congr_adtEnv bundle hf k' sf _
          | Struct fields =>
            dsimp only; rw [hf declId]
            cases f₂ declId with
            | some b =>
              cases b with
              | true => rfl
              | false =>
                cases k with
                | zero => rfl
                | succ k' =>
                  dsimp only; congr 1; funext s
                  exact aliasDepthLe_congr_adtEnv bundle hf k' sf s
            | none =>
              dsimp only; split; · rfl
              cases sf with
              | zero => rfl
              | succ sf' =>
                dsimp only; congr 1; funext fid
                exact aliasDepthLe_congr_adtEnv bundle hf k sf' _
          | Enum variants =>
            dsimp only; rw [hf declId]
            cases f₂ declId with
            | some b =>
              cases b with
              | true => rfl
              | false =>
                cases k with
                | zero => rfl
                | succ k' =>
                  dsimp only; congr 1; funext s
                  exact aliasDepthLe_congr_adtEnv bundle hf k' sf s
            | none =>
              dsimp only; split; · rfl
              cases sf with
              | zero => rfl
              | succ sf' =>
                dsimp only; congr 1; funext x; rcases x with ⟨_, _, vFields⟩; dsimp only
                congr 1; funext fid
                exact aliasDepthLe_congr_adtEnv bundle hf k sf' _
          | Union _ | Opaque =>
            dsimp only; rw [hf declId]
            cases f₂ declId with
            | some b =>
              cases b with
              | true => rfl
              | false =>
                cases k with
                | zero => rfl
                | succ k' =>
                  dsimp only; congr 1; funext s
                  exact aliasDepthLe_congr_adtEnv bundle hf k' sf s
            | none => rfl
      | Int _ _ | Bool | Char | Str | RawByte | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
      | PtrMetadata _ | Ref _ _ | Box _ _
      | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
        unfold TyApp.aliasDepthLe; rw [hpty]
termination_by k sf t => (k, sf, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

theorem TyApp.aliasDepthLe_mono_k (bundle : PolyBundle) (adtIsContractive? : Nat → Option Bool) :
    ∀ (k₁ k₂ structFuel : Nat) (t : TyApp),
      k₁ ≤ k₂ →
      TyApp.aliasDepthLe bundle t k₁ adtIsContractive? structFuel = true →
      TyApp.aliasDepthLe bundle t k₂ adtIsContractive? structFuel = true
  | _, _, _, .base _, _, _ => by simp
  | _, _, _, .assoc _ _, _, _ => by simp
  | k₁, k₂, sf, .poly id tyApps cArgs trArgs, hle, h
  | k₁, k₂, sf, .polyNoTrees id tyApps cArgs trArgs, hle, h => by
    try (rw [TyApp.aliasDepthLe_polyNoTrees] at h ⊢)
    cases hpty : getPolyTy? bundle id with
    | error _ => unfold TyApp.aliasDepthLe; rw [hpty]
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k₁ with
        | zero => unfold TyApp.aliasDepthLe at h; rw [hpty] at h; cases h
        | succ k₁' =>
          cases k₂ with
          | zero => omega
          | succ k₂' =>
            unfold TyApp.aliasDepthLe at h ⊢; rw [hpty] at h ⊢
            exact aliasDepthLe_mono_k bundle adtIsContractive? k₁' k₂' sf _ (by omega) h
      | TypeVar depth vid =>
        rw [TyApp.aliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at h ⊢
        by_cases hd : (depth == 0) = true
        · simp only [hd, ↓reduceIte] at h ⊢
          cases harg : tyApps[vid]? with
          | none => rfl
          | some a =>
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            simp only [harg] at h ⊢
            exact aliasDepthLe_mono_k bundle adtIsContractive? k₁ k₂ sf a hle h
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        cases k₁ with
        | zero => unfold TyApp.aliasDepthLe at h; rw [hpty] at h; cases h
        | succ k₁' =>
          cases k₂ with
          | zero => omega
          | succ k₂' =>
            unfold TyApp.aliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
            cases hget : getTraitRefDef? bundle trId with
            | error _ => rfl
            | ok trd =>
              rw [hget] at h
              cases trd with
              | Clause depth c _ =>
                dsimp only at h ⊢
                by_cases hcond : (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
                · simp only [hcond, ↓reduceIte] at h ⊢
                  cases hta : trArgs[c]? with
                  | none => rfl
                  | some ta =>
                    rw [hta] at h
                    cases ta with
                    | clause _ => rfl
                    | concrete _ assocTys =>
                      dsimp only at h ⊢
                      cases hf : assocTys.find? (·.1 == assocId) with
                      | none => rfl
                      | some p =>
                        rw [hf] at h; dsimp only at h ⊢
                        exact aliasDepthLe_mono_k bundle adtIsContractive? k₁' k₂' sf p.2 (by omega) h
                · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
              | TraitImpl implId _ tArgs _ trArgs' =>
                dsimp only at h ⊢
                cases hfi : findTraitImpl? bundle implId with
                | error _ => rfl
                | ok timpl =>
                  rw [hfi] at h; dsimp only at h ⊢
                  cases hft : timpl.types.find? (·.1 == assocId) with
                  | none => rfl
                  | some p =>
                    rw [hft] at h; dsimp only at h ⊢
                    exact aliasDepthLe_mono_k bundle adtIsContractive? k₁' k₂' sf _ (by omega) h
              | _ => rfl
      | Array elem _ =>
        cases sf with
        | zero => unfold TyApp.aliasDepthLe at h; rw [hpty] at h; cases h
        | succ sf' =>
          unfold TyApp.aliasDepthLe at h ⊢; rw [hpty] at h ⊢
          exact aliasDepthLe_mono_k bundle adtIsContractive? k₁ k₂ sf' _ hle h
      | Adt declId tArgs _ trArgs' =>
        unfold TyApp.aliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
        cases hfa : findAdt? bundle declId with
        | error _ => rfl
        | ok adt =>
          rw [hfa] at h; dsimp only at h ⊢
          cases hak : adt.kind with
          | Alias inner =>
            rw [hak] at h; dsimp only at h ⊢
            cases k₁ with
            | zero => cases h
            | succ k₁' =>
              cases k₂ with
              | zero => omega
              | succ k₂' =>
                exact aliasDepthLe_mono_k bundle adtIsContractive? k₁' k₂' sf _ (by omega) h
          | Struct fields =>
            rw [hak] at h; dsimp only at h ⊢
            cases hac : adtIsContractive? declId with
            | some b =>
              rw [hac] at h; try (dsimp only at h ⊢)
              cases b with
              | true => rfl
              | false =>
                cases k₁ with
                | zero => cases h
                | succ k₁' =>
                  cases k₂ with
                  | zero => omega
                  | succ k₂' =>
                    dsimp only at h ⊢
                    rw [List.all_eq_true] at h ⊢
                    intro s hs
                    exact aliasDepthLe_mono_k bundle adtIsContractive? k₁' k₂' sf s (by omega) (h s hs)
            | none =>
              rw [hac] at h; dsimp only at h ⊢; split at h
              · rename_i hfl; simp only [hfl, ↓reduceIte]
              · rename_i hfl; simp only [hfl, Bool.false_eq_true, ↓reduceIte]
                cases sf with
                | zero => cases h
                | succ sf' =>
                  dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
                  intro fid hfid
                  exact aliasDepthLe_mono_k bundle adtIsContractive? k₁ k₂ sf' _ hle (h fid hfid)
          | Enum variants =>
            rw [hak] at h; dsimp only at h ⊢
            cases hac : adtIsContractive? declId with
            | some b =>
              rw [hac] at h; try (dsimp only at h ⊢)
              cases b with
              | true => rfl
              | false =>
                cases k₁ with
                | zero => cases h
                | succ k₁' =>
                  cases k₂ with
                  | zero => omega
                  | succ k₂' =>
                    dsimp only at h ⊢
                    rw [List.all_eq_true] at h ⊢
                    intro s hs
                    exact aliasDepthLe_mono_k bundle adtIsContractive? k₁' k₂' sf s (by omega) (h s hs)
            | none =>
              rw [hac] at h; dsimp only at h ⊢; split at h
              · rename_i hfl; simp only [hfl, ↓reduceIte]
              · rename_i hfl; simp only [hfl, Bool.false_eq_true, ↓reduceIte]
                cases sf with
                | zero => cases h
                | succ sf' =>
                  dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
                  intro x hx; rw [List.all_eq_true]
                  intro fid hfid
                  have h' := (List.all_eq_true.mp (h x hx)) fid hfid
                  exact aliasDepthLe_mono_k bundle adtIsContractive? k₁ k₂ sf' _ hle h'
          | Union _ | Opaque =>
            rw [hak] at h; dsimp only at h ⊢
            cases hac : adtIsContractive? declId with
            | some b =>
              rw [hac] at h; try (dsimp only at h ⊢)
              cases b with
              | true => rfl
              | false =>
                cases k₁ with
                | zero => cases h
                | succ k₁' =>
                  cases k₂ with
                  | zero => omega
                  | succ k₂' =>
                    dsimp only at h ⊢
                    rw [List.all_eq_true] at h ⊢
                    intro s hs
                    exact aliasDepthLe_mono_k bundle adtIsContractive? k₁' k₂' sf s (by omega) (h s hs)
            | none => rw [hac] at h; dsimp only at h ⊢; exact h
      | Int _ _ | Bool | Char | Str | RawByte | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
      | PtrMetadata _ | Ref _ _ | Box _ _
      | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
        unfold TyApp.aliasDepthLe; rw [hpty]
termination_by k₁ _ sf t => (k₁, sf, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

theorem TyApp.aliasDepthLe_mono_sf (bundle : PolyBundle) (adtIsContractive? : Nat → Option Bool) :
    ∀ (k sf₁ sf₂ : Nat) (t : TyApp),
      sf₁ ≤ sf₂ →
      TyApp.aliasDepthLe bundle t k adtIsContractive? sf₁ = true →
      TyApp.aliasDepthLe bundle t k adtIsContractive? sf₂ = true
  | _, _, _, .base _, _, _ => by simp
  | _, _, _, .assoc _ _, _, _ => by simp
  | k, sf₁, sf₂, .poly id tyApps cArgs trArgs, hle, h
  | k, sf₁, sf₂, .polyNoTrees id tyApps cArgs trArgs, hle, h => by
    try (rw [TyApp.aliasDepthLe_polyNoTrees] at h ⊢)
    cases hpty : getPolyTy? bundle id with
    | error _ => unfold TyApp.aliasDepthLe; rw [hpty]
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k with
        | zero => unfold TyApp.aliasDepthLe at h; rw [hpty] at h; cases h
        | succ k' =>
          unfold TyApp.aliasDepthLe at h ⊢; rw [hpty] at h ⊢
          exact aliasDepthLe_mono_sf bundle adtIsContractive? k' sf₁ sf₂ _ hle h
      | TypeVar depth vid =>
        rw [TyApp.aliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at h ⊢
        by_cases hd : (depth == 0) = true
        · simp only [hd, ↓reduceIte] at h ⊢
          cases harg : tyApps[vid]? with
          | none => rfl
          | some a =>
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            simp only [harg] at h ⊢
            exact aliasDepthLe_mono_sf bundle adtIsContractive? k sf₁ sf₂ a hle h
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        cases k with
        | zero => unfold TyApp.aliasDepthLe at h; rw [hpty] at h; cases h
        | succ k' =>
          unfold TyApp.aliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
          cases hget : getTraitRefDef? bundle trId with
          | error _ => rfl
          | ok trd =>
            rw [hget] at h
            cases trd with
            | Clause depth c _ =>
              dsimp only at h ⊢
              by_cases hcond : (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
              · simp only [hcond, ↓reduceIte] at h ⊢
                cases hta : trArgs[c]? with
                | none => rfl
                | some ta =>
                  rw [hta] at h
                  cases ta with
                  | clause _ => rfl
                  | concrete _ assocTys =>
                    dsimp only at h ⊢
                    cases hf : assocTys.find? (·.1 == assocId) with
                    | none => rfl
                    | some p =>
                      rw [hf] at h; dsimp only at h ⊢
                      exact aliasDepthLe_mono_sf bundle adtIsContractive? k' sf₁ sf₂ p.2 hle h
              · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            | TraitImpl implId _ tArgs _ trArgs' =>
              dsimp only at h ⊢
              cases hfi : findTraitImpl? bundle implId with
              | error _ => rfl
              | ok timpl =>
                rw [hfi] at h; dsimp only at h ⊢
                cases hft : timpl.types.find? (·.1 == assocId) with
                | none => rfl
                | some p =>
                  rw [hft] at h; dsimp only at h ⊢
                  exact aliasDepthLe_mono_sf bundle adtIsContractive? k' sf₁ sf₂ _ hle h
            | _ => rfl
      | Array elem _ =>
        cases sf₁ with
        | zero => unfold TyApp.aliasDepthLe at h; rw [hpty] at h; cases h
        | succ sf₁' =>
          cases sf₂ with
          | zero => omega
          | succ sf₂' =>
            unfold TyApp.aliasDepthLe at h ⊢; rw [hpty] at h ⊢
            exact aliasDepthLe_mono_sf bundle adtIsContractive? k sf₁' sf₂' _ (by omega) h
      | Adt declId tArgs _ trArgs' =>
        unfold TyApp.aliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
        cases hfa : findAdt? bundle declId with
        | error _ => rfl
        | ok adt =>
          rw [hfa] at h; dsimp only at h ⊢
          cases hak : adt.kind with
          | Alias inner =>
            rw [hak] at h; dsimp only at h ⊢
            cases k with
            | zero => cases h
            | succ k' =>
              exact aliasDepthLe_mono_sf bundle adtIsContractive? k' sf₁ sf₂ _ hle h
          | Struct fields =>
            rw [hak] at h; dsimp only at h ⊢
            cases hac : adtIsContractive? declId with
            | some b =>
              rw [hac] at h; try (dsimp only at h ⊢)
              cases b with
              | true => rfl
              | false =>
                cases k with
                | zero => cases h
                | succ k' =>
                  dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
                  intro s hs
                  exact aliasDepthLe_mono_sf bundle adtIsContractive? k' sf₁ sf₂ s hle (h s hs)
            | none =>
              rw [hac] at h; dsimp only at h ⊢; split at h
              · rename_i hfl; simp only [hfl, ↓reduceIte]
              · rename_i hfl; simp only [hfl, Bool.false_eq_true, ↓reduceIte]
                cases sf₁ with
                | zero => cases h
                | succ sf₁' =>
                  cases sf₂ with
                  | zero => omega
                  | succ sf₂' =>
                    dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
                    intro fid hfid
                    exact aliasDepthLe_mono_sf bundle adtIsContractive? k sf₁' sf₂' _ (by omega) (h fid hfid)
          | Enum variants =>
            rw [hak] at h; dsimp only at h ⊢
            cases hac : adtIsContractive? declId with
            | some b =>
              rw [hac] at h; try (dsimp only at h ⊢)
              cases b with
              | true => rfl
              | false =>
                cases k with
                | zero => cases h
                | succ k' =>
                  dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
                  intro s hs
                  exact aliasDepthLe_mono_sf bundle adtIsContractive? k' sf₁ sf₂ s hle (h s hs)
            | none =>
              rw [hac] at h; dsimp only at h ⊢; split at h
              · rename_i hfl; simp only [hfl, ↓reduceIte]
              · rename_i hfl; simp only [hfl, Bool.false_eq_true, ↓reduceIte]
                cases sf₁ with
                | zero => cases h
                | succ sf₁' =>
                  cases sf₂ with
                  | zero => omega
                  | succ sf₂' =>
                    dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
                    intro x hx; rw [List.all_eq_true]
                    intro fid hfid
                    have h' := (List.all_eq_true.mp (h x hx)) fid hfid
                    exact aliasDepthLe_mono_sf bundle adtIsContractive? k sf₁' sf₂' _ (by omega) h'
          | Union _ | Opaque =>
            rw [hak] at h; dsimp only at h ⊢
            cases hac : adtIsContractive? declId with
            | some b =>
              rw [hac] at h; try (dsimp only at h ⊢)
              cases b with
              | true => rfl
              | false =>
                cases k with
                | zero => cases h
                | succ k' =>
                  dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
                  intro s hs
                  exact aliasDepthLe_mono_sf bundle adtIsContractive? k' sf₁ sf₂ s hle (h s hs)
            | none => rw [hac] at h; dsimp only at h ⊢; exact h
      | Int _ _ | Bool | Char | Str | RawByte | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
      | PtrMetadata _ | Ref _ _ | Box _ _
      | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
        unfold TyApp.aliasDepthLe; rw [hpty]
termination_by k sf₁ _ t => (k, sf₁, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

theorem TyApp.aliasDepthLe_mono_adtEnv (bundle : PolyBundle)
    {f₁ f₂ : Nat → Option Bool}
    (hf : ∀ id, f₁ id = f₂ id ∨ (f₁ id = none ∧ f₂ id = some true)) :
    ∀ (k structFuel : Nat) (t : TyApp),
      TyApp.aliasDepthLe bundle t k f₁ structFuel = true →
      TyApp.aliasDepthLe bundle t k f₂ structFuel = true
  | _, _, .base _, _ => by simp
  | _, _, .assoc _ _, _ => by simp
  | k, sf, .poly id tyApps cArgs trArgs, h
  | k, sf, .polyNoTrees id tyApps cArgs trArgs, h => by
    try (rw [TyApp.aliasDepthLe_polyNoTrees] at h ⊢)
    cases hpty : getPolyTy? bundle id with
    | error _ => unfold TyApp.aliasDepthLe; rw [hpty]
    | ok pty =>
      cases pty with
      | Pattern baseId _ =>
        cases k with
        | zero => unfold TyApp.aliasDepthLe at h; rw [hpty] at h; cases h
        | succ k' =>
          unfold TyApp.aliasDepthLe at h ⊢; rw [hpty] at h ⊢
          exact aliasDepthLe_mono_adtEnv bundle hf k' sf _ h
      | TypeVar depth vid =>
        rw [TyApp.aliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at h ⊢
        by_cases hd : (depth == 0) = true
        · simp only [hd, ↓reduceIte] at h ⊢
          cases harg : tyApps[vid]? with
          | none => rfl
          | some a =>
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            simp only [harg] at h ⊢
            exact aliasDepthLe_mono_adtEnv bundle hf k sf a h
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        cases k with
        | zero => unfold TyApp.aliasDepthLe at h; rw [hpty] at h; cases h
        | succ k' =>
          unfold TyApp.aliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
          cases hget : getTraitRefDef? bundle trId with
          | error _ => rfl
          | ok trd =>
            rw [hget] at h
            cases trd with
            | Clause depth c _ =>
              dsimp only at h ⊢
              by_cases hcond : (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
              · simp only [hcond, ↓reduceIte] at h ⊢
                cases hta : trArgs[c]? with
                | none => rfl
                | some ta =>
                  rw [hta] at h
                  cases ta with
                  | clause _ => rfl
                  | concrete _ assocTys =>
                    dsimp only at h ⊢
                    cases hfind : assocTys.find? (·.1 == assocId) with
                    | none => rfl
                    | some p =>
                      rw [hfind] at h; dsimp only at h ⊢
                      exact aliasDepthLe_mono_adtEnv bundle hf k' sf p.2 h
              · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            | TraitImpl implId _ tArgs _ trArgs' =>
              dsimp only at h ⊢
              cases hfi : findTraitImpl? bundle implId with
              | error _ => rfl
              | ok timpl =>
                rw [hfi] at h; dsimp only at h ⊢
                cases hft : timpl.types.find? (·.1 == assocId) with
                | none => rfl
                | some p =>
                  rw [hft] at h; dsimp only at h ⊢
                  exact aliasDepthLe_mono_adtEnv bundle hf k' sf _ h
            | _ => rfl
      | Array elem _ =>
        cases sf with
        | zero => unfold TyApp.aliasDepthLe at h; rw [hpty] at h; cases h
        | succ sf' =>
          unfold TyApp.aliasDepthLe at h ⊢; rw [hpty] at h ⊢
          exact aliasDepthLe_mono_adtEnv bundle hf k sf' _ h
      | Adt declId tArgs _ trArgs' =>
        unfold TyApp.aliasDepthLe at h ⊢; rw [hpty] at h ⊢; dsimp only at h ⊢
        cases hfa : findAdt? bundle declId with
        | error _ => rfl
        | ok adt =>
          rw [hfa] at h; dsimp only at h ⊢
          rcases hf declId with heq | ⟨hnone, hsome⟩
          · cases hak : adt.kind with
            | Alias inner =>
              rw [hak] at h; dsimp only at h ⊢
              cases k with
              | zero => cases h
              | succ k' => exact aliasDepthLe_mono_adtEnv bundle hf k' sf _ h
            | Struct fields =>
              rw [hak] at h; dsimp only at h ⊢; rw [← heq]
              cases hac : f₁ declId with
              | some b =>
                rw [hac] at h; try (dsimp only at h ⊢)
                cases b with
                | true => rfl
                | false =>
                  cases k with
                  | zero => cases h
                  | succ k' =>
                    dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
                    intro s hs; exact aliasDepthLe_mono_adtEnv bundle hf k' sf s (h s hs)
              | none =>
                rw [hac] at h; dsimp only at h ⊢; split at h
                · rename_i hfl; simp only [hfl, ↓reduceIte]
                · rename_i hfl; simp only [hfl, Bool.false_eq_true, ↓reduceIte]
                  cases sf with
                  | zero => cases h
                  | succ sf' =>
                    dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
                    intro fid hfid; exact aliasDepthLe_mono_adtEnv bundle hf k sf' _ (h fid hfid)
            | Enum variants =>
              rw [hak] at h; dsimp only at h ⊢; rw [← heq]
              cases hac : f₁ declId with
              | some b =>
                rw [hac] at h; try (dsimp only at h ⊢)
                cases b with
                | true => rfl
                | false =>
                  cases k with
                  | zero => cases h
                  | succ k' =>
                    dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
                    intro s hs; exact aliasDepthLe_mono_adtEnv bundle hf k' sf s (h s hs)
              | none =>
                rw [hac] at h; dsimp only at h ⊢; split at h
                · rename_i hfl; simp only [hfl, ↓reduceIte]
                · rename_i hfl; simp only [hfl, Bool.false_eq_true, ↓reduceIte]
                  cases sf with
                  | zero => cases h
                  | succ sf' =>
                    dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
                    intro x hx; rw [List.all_eq_true]; intro fid hfid
                    exact aliasDepthLe_mono_adtEnv bundle hf k sf' _ ((List.all_eq_true.mp (h x hx)) fid hfid)
            | Union _ | Opaque =>
              rw [hak] at h; dsimp only at h ⊢; rw [← heq]
              cases hac : f₁ declId with
              | some b =>
                rw [hac] at h; try (dsimp only at h ⊢)
                cases b with
                | true => rfl
                | false =>
                  cases k with
                  | zero => cases h
                  | succ k' =>
                    dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
                    intro s hs; exact aliasDepthLe_mono_adtEnv bundle hf k' sf s (h s hs)
              | none => rw [hac] at h; dsimp only at h ⊢; exact h
          · cases hak : adt.kind with
            | Alias inner =>
              rw [hak] at h; dsimp only at h ⊢
              cases k with
              | zero => cases h
              | succ k' => exact aliasDepthLe_mono_adtEnv bundle hf k' sf _ h
            | Struct _ | Enum _ | Union _ | Opaque => dsimp only; rw [hsome]
      | Int _ _ | Bool | Char | Str | RawByte | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
      | PtrMetadata _ | Ref _ _ | Box _ _
      | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
        unfold TyApp.aliasDepthLe; rw [hpty]
termination_by k sf t => (k, sf, sizeOf t)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
    | (apply Prod.Lex.right; apply Prod.Lex.right; change _ < _;
        (try simp only [TyApp.poly.sizeOf_spec]); (try simp only [TyApp.polyNoTrees.sizeOf_spec]); omega)

end AliasDepthSection

/-! ## Section 2: Non-Recursive High-Level Value Concretization (`concretizesApp`) -/

section ConcretizesSection

/-! ### Lossless Embedding `LLBCVal ↔ AbsVal` (for `Box` payloads in `AbsAux`) -/

/-- Embed any `LLBCVal` losslessly into `AbsVal` (used for `Box` pointee payloads in `.adt`). -/
def LLBCVal.toAbsVal : LLBCVal → AbsVal
  | .bool b => .tag 0 (.bool b)
  | .int n => .tag 1 (.int n)
  | .char c => .tag 2 (.nat c.toNat)
  | .rawByte b => .tag 3 (.byte b)
  | .tuple fs => .tag 4 (.list (toAbsValList fs))
  | .variant d fs => .tag 5 (.pair (.int d) (.list (toAbsValList fs)))
  | .array es => .tag 6 (.list (toAbsValList es))
  | .slice es => .tag 7 (.list (toAbsValList es))
  | .union cs => .tag 8 (.list (cs.map .bytes))
  | .fnDef => .tag 9 .unit
  | .fnPtr p => .tag 10 (.thinPtr p)
  | .rawPtr p => .tag 11 (.ptr p)
  | .bot => .tag 12 .unit
  | .loanMut ℓ => .tag 13 (.nat ℓ)
  | .borrowMut ℓ inner => .tag 14 (.pair (.nat ℓ) (toAbsVal inner))
  | .loanShr ℓ snap => .tag 15 (.pair (.nat ℓ) (toAbsVal snap))
  | .borrowShr ℓ => .tag 16 (.nat ℓ)
  | .borrowRes ℓ => .tag 17 (.nat ℓ)
  | .box p' inner => .tag 23 (.pair (.place p') (toAbsVal inner))
  | .unsafeCell cid bs => .tag 18 (.pair (.cellId cid) (.bytes bs))
  | .unsafeCellShr cid γ_sh => .tag 19 (.pair (.cellId cid) (.gname γ_sh))
  | .adt mv aux => .tag 20 (.pair mv aux)
  | .adtShr mv aux => .tag 21 (.pair mv aux)
  | .dynObj vt inner => .tag 22 (.pair (.thinPtr vt) inner)
where
  toAbsValList : List LLBCVal → List AbsVal
    | [] => []
    | v :: vs => toAbsVal v :: toAbsValList vs

def ofAbsValDecBytes : List AbsVal → Option (List (List ByteVal))
  | [] => some []
  | .bytes bs :: rest => (ofAbsValDecBytes rest).map (bs :: ·)
  | _ => none

private theorem ofAbsValDecBytes_map (cs : List (List ByteVal)) :
    ofAbsValDecBytes (cs.map .bytes) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [ofAbsValDecBytes, ih]

/-- Partial inverse of `LLBCVal.toAbsVal`. -/
def LLBCVal.ofAbsVal? : AbsVal → Option LLBCVal
  | .tag 0 (.bool b) => some (.bool b)
  | .tag 1 (.int n) => some (.int n)
  | .tag 2 (.nat n) => if n < UInt32.size then some (.char (UInt32.ofNat n)) else none
  | .tag 3 (.byte b) => some (.rawByte b)
  | .tag 4 (.list xs) => (ofAbsValList? xs).map .tuple
  | .tag 5 (.pair (.int d) (.list xs)) => (ofAbsValList? xs).map (.variant d)
  | .tag 6 (.list xs) => (ofAbsValList? xs).map .array
  | .tag 7 (.list xs) => (ofAbsValList? xs).map .slice
  | .tag 8 (.list xs) => (ofAbsValDecBytes xs).map .union
  | .tag 9 .unit => some .fnDef
  | .tag 10 (.thinPtr p) => some (.fnPtr p)
  | .tag 11 (.ptr p) => some (.rawPtr p)
  | .tag 12 .unit => some .bot
  | .tag 13 (.nat ℓ) => some (.loanMut ℓ)
  | .tag 14 (.pair (.nat ℓ) a) => (ofAbsVal? a).map (.borrowMut ℓ)
  | .tag 15 (.pair (.nat ℓ) a) => (ofAbsVal? a).map (.loanShr ℓ)
  | .tag 16 (.nat ℓ) => some (.borrowShr ℓ)
  | .tag 17 (.nat ℓ) => some (.borrowRes ℓ)
  | .tag 18 (.pair (.cellId cid) (.bytes bs)) => some (.unsafeCell cid bs)
  | .tag 19 (.pair (.cellId cid) (.gname γ_sh)) => some (.unsafeCellShr cid γ_sh)
  | .tag 20 (.pair mv aux) => some (.adt mv aux)
  | .tag 21 (.pair mv aux) => some (.adtShr mv aux)
  | .tag 22 (.pair (.thinPtr vt) inner) => some (.dynObj vt inner)
  | .tag 23 (.pair (.place p') a) => (ofAbsVal? a).map (.box p')
  | _ => none
where
  ofAbsValList? : List AbsVal → Option (List LLBCVal)
    | [] => some []
    | a :: rest =>
      match ofAbsVal? a, ofAbsValList? rest with
      | some v, some vs => some (v :: vs)
      | _, _ => none

mutual
  theorem LLBCVal.ofAbsVal?_toAbsVal : ∀ v : LLBCVal, LLBCVal.ofAbsVal? v.toAbsVal = some v
    | .bool _ | .int _ | .rawByte _ | .fnDef | .fnPtr _ | .rawPtr _ | .bot
    | .loanMut _ | .borrowShr _ | .borrowRes _ | .unsafeCell _ _ | .unsafeCellShr _ _
    | .adt _ _ | .adtShr _ _ | .dynObj _ _ => rfl
    | .char c => by
      simp only [LLBCVal.toAbsVal, LLBCVal.ofAbsVal?, c.toNat_lt, ↓reduceIte, UInt32.ofNat_toNat]
    | .tuple fs => by
      simp only [LLBCVal.toAbsVal, LLBCVal.ofAbsVal?, LLBCVal.ofAbsValList?_toAbsValList fs]; rfl
    | .variant d fs => by
      simp only [LLBCVal.toAbsVal, LLBCVal.ofAbsVal?, LLBCVal.ofAbsValList?_toAbsValList fs]; rfl
    | .array es => by
      simp only [LLBCVal.toAbsVal, LLBCVal.ofAbsVal?, LLBCVal.ofAbsValList?_toAbsValList es]; rfl
    | .slice es => by
      simp only [LLBCVal.toAbsVal, LLBCVal.ofAbsVal?, LLBCVal.ofAbsValList?_toAbsValList es]; rfl
    | .union cs => by
      simp only [LLBCVal.toAbsVal, LLBCVal.ofAbsVal?, ofAbsValDecBytes_map cs]; rfl
    | .borrowMut ℓ inner => by
      simp only [LLBCVal.toAbsVal, LLBCVal.ofAbsVal?, LLBCVal.ofAbsVal?_toAbsVal inner]; rfl
    | .loanShr ℓ snap => by
      simp only [LLBCVal.toAbsVal, LLBCVal.ofAbsVal?, LLBCVal.ofAbsVal?_toAbsVal snap]; rfl
    | .box p' inner => by
      simp only [LLBCVal.toAbsVal, LLBCVal.ofAbsVal?, LLBCVal.ofAbsVal?_toAbsVal inner]; rfl

  theorem LLBCVal.ofAbsValList?_toAbsValList :
      ∀ vs : List LLBCVal, LLBCVal.ofAbsVal?.ofAbsValList? (LLBCVal.toAbsVal.toAbsValList vs) = some vs
    | [] => rfl
    | v :: vs => by
      simp only [LLBCVal.toAbsVal.toAbsValList, LLBCVal.ofAbsVal?.ofAbsValList?,
        LLBCVal.ofAbsVal?_toAbsVal v, LLBCVal.ofAbsValList?_toAbsValList vs]
end

theorem LLBCVal.toAbsVal_inj {v₁ v₂ : LLBCVal} (h : v₁.toAbsVal = v₂.toAbsVal) : v₁ = v₂ := by
  have h1 := congrArg LLBCVal.ofAbsVal? h
  rw [LLBCVal.ofAbsVal?_toAbsVal, LLBCVal.ofAbsVal?_toAbsVal] at h1
  exact Option.some.inj h1

/-! ### `concretizesResolvedTy`: Fallback Concretization on Concrete `Ty` (for `.TraitType`) -/

mutual
  /-- Non-recursive value concretization on a resolved MiniRust `Ty` (used for `.TraitType`
      when `resolveTraitRef?` resolves via `.Builtin` / `.Dyn`). -/
  def concretizesResolvedTy (T : Type) [Target T] {GF : BundledGFunctors}
      [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) (ty : Ty) (v : LLBCVal) (mv : MrValue) : IProp GF :=
    match ty with
    | .Bool => iprop(∃ b : Bool, ⌜v = .bool b ∧ mv = .Bool b⌝)
    | .Int it => iprop(∃ n : Int, ⌜v = .int n ∧ mv = .Int n ∧ it.canRepresent n = true⌝)
    | .PatternedPrim innerTy _ =>
      iprop((if ty == IntType.charType then
          iprop(∃ c : UInt32, ⌜v = .char c ∧ mv = .Int (Int.ofNat c.toNat)⌝)
        else
          concretizesResolvedTy T pc innerTy v mv) ∗
        val_valid T pc.env mv ty)
    | .Ptr ptrTy =>
      match ptrTy with
      | .Ref .Mutable _ =>
        iprop(∃ (ℓ : Loan) (p' : MrPlace),
          ⌜((∃ v_in, v = .borrowMut ℓ v_in) ∨ v = .borrowRes ℓ) ∧ mv = .Ptr p'.ptr⌝ ∗
          (ℓ ↦addr p') ∗ val_valid T pc.env (.Ptr p'.ptr) ty)
      | .Ref .Immutable _ =>
        iprop(∃ (ℓ : Loan) (p' : MrPlace),
          ⌜v = .borrowShr ℓ ∧ mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
          val_valid T pc.env (.Ptr p'.ptr) ty)
      | .Box _ =>
        iprop(∃ (p' : MrPlace) (_inner_v : LLBCVal),
          ⌜v = .box p' _inner_v ∧ mv = .Ptr p'.ptr⌝ ∗
          val_valid T pc.env (.Ptr p'.ptr) ty)
      | .FnPtr =>
        iprop(∃ p : MrThinPtr, ⌜v = .fnPtr p ∧ mv = .Ptr (p.widen none)⌝ ∗
          val_valid T pc.env (.Ptr (p.widen none)) ty)
      | .Raw _ | .VTablePtr _ =>
        iprop(∃ p : MrPtr, ⌜v = .rawPtr p ∧ mv = .Ptr p⌝ ∗ val_valid T pc.env (.Ptr p) ty)
    | .Tuple sizedFields _ none =>
      -- Covers `LLBCVal.unit := .tuple []`, empty zero-sized structs, and `.fnDef` (which also
      -- lowers to unit `Ty.Tuple [] 0 none` in `MiniRust.Poly.unitTy`).
      if sizedFields.isEmpty then
        iprop(⌜(v = .tuple [] ∨ v = .fnDef) ∧ mv = .Tuple []⌝)
      else
        iprop(∃ (vs : List LLBCVal) (mvs : List MrValue),
          ⌜v = .tuple vs ∧ mv = .Tuple mvs ∧
            vs.length = sizedFields.length ∧ mvs.length = sizedFields.length⌝ ∗
          concretizesResolvedTuple T pc sizedFields vs mvs)
    | .Tuple _ _ (some _) => iprop(⌜False⌝)
    | .Array elem count =>
      iprop(∃ (vs : List LLBCVal) (mvs : List MrValue),
        ⌜v = .array vs ∧ mv = .Tuple mvs ∧ vs.length = count.toNat ∧ mvs.length = vs.length⌝ ∗
        concretizesResolvedArray T pc elem vs mvs ∗
        val_valid T pc.env (.Tuple mvs) ty)
    | .Union _ _ _ _ =>
      iprop(∃ cs : List (List ByteVal), ⌜v = .union cs ∧ mv = .Union cs⌝ ∗
        val_valid T pc.env (.Union cs) ty)
    | .Enum vmap _ _ _ _ =>
      iprop(∃ (d : Int) (vs : List LLBCVal) (mvs : List MrValue),
        ⌜v = .variant d vs ∧ mv = .Variant d (.Tuple mvs)⌝ ∗
        match vmap.get d with
        | none => iprop(⌜False⌝)
        | some ⟨vty, _⟩ =>
          match vty with
          | .Tuple vSized _ none =>
            if _hlt : sizeOf vSized < sizeOf vmap then
              iprop(⌜vs.length = vSized.length ∧ mvs.length = vSized.length⌝ ∗
                concretizesResolvedTuple T pc vSized vs mvs ∗
                val_valid T pc.env mv ty)
            else iprop(⌜False⌝)
          | _ => iprop(⌜False⌝))
    | .Slice _ | .TraitObject _ => iprop(⌜False⌝)
  termination_by (sizeOf ty, sizeOf v, 0)
  decreasing_by
    all_goals
      try simp only [Ty.Enum.sizeOf_spec, Ty.Tuple.sizeOf_spec, Ty.PatternedPrim.sizeOf_spec,
        Ty.Array.sizeOf_spec] at *
      apply Prod.Lex.left; change _ < _; omega

  def concretizesResolvedTuple (T : Type) [Target T] {GF : BundledGFunctors}
      [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) : List (Offset × Ty) → List LLBCVal → List MrValue → IProp GF
    | [], [], [] => iprop(emp)
    | (_, fty) :: fs, v :: vs, mv :: mvs =>
      iprop(concretizesResolvedTy T pc fty v mv ∗ concretizesResolvedTuple T pc fs vs mvs)
    | _, _, _ => iprop(⌜False⌝)
  termination_by fs _ _ => (sizeOf fs, 0, 0)
  decreasing_by
    all_goals
      try simp only [Prod.mk.sizeOf_spec] at *
      apply Prod.Lex.left; simp_wf; omega

  def concretizesResolvedArray (T : Type) [Target T] {GF : BundledGFunctors}
      [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) (elem : Ty) : List LLBCVal → List MrValue → IProp GF
    | [], [] => iprop(emp)
    | v :: vs, mv :: mvs =>
      iprop(concretizesResolvedTy T pc elem v mv ∗ concretizesResolvedArray T pc elem vs mvs)
    | _, _ => iprop(⌜False⌝)
  termination_by vs _ => (sizeOf elem, sizeOf vs, 1)
  decreasing_by
    all_goals
      apply Prod.Lex.right; apply Prod.Lex.left; simp_wf; omega
end

mutual
  private theorem concretizesResolvedTy_persistent {T : Type} [Target T] {GF : BundledGFunctors}
      [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) (ty : Ty) (v : LLBCVal) (mv : MrValue) :
      Persistent (PROP := IProp GF) (concretizesResolvedTy T pc ty v mv) := by
    cases ty with
    | Bool | Int _ | Union _ _ _ _ | Slice _ | TraitObject _ =>
      unfold concretizesResolvedTy; infer_instance
    | PatternedPrim innerTy pat =>
      haveI := concretizesResolvedTy_persistent (GF := GF) pc innerTy v mv
      unfold concretizesResolvedTy
      split <;> infer_instance
    | Ptr ptrTy =>
      cases ptrTy with
      | Ref mutbl _ => cases mutbl <;> unfold concretizesResolvedTy <;> infer_instance
      | Box _ | FnPtr | Raw _ | VTablePtr _ => unfold concretizesResolvedTy; infer_instance
    | Tuple sizedFields head unsized =>
      cases unsized with
      | some _ => unfold concretizesResolvedTy; infer_instance
      | none =>
        unfold concretizesResolvedTy
        split
        · infer_instance
        · haveI : ∀ vs mvs, Persistent (PROP := IProp GF) (concretizesResolvedTuple T pc sizedFields vs mvs) :=
            fun vs mvs => concretizesResolvedTuple_persistent (GF := GF) pc sizedFields vs mvs
          infer_instance
    | Array elem count =>
      haveI : ∀ vs mvs, Persistent (PROP := IProp GF) (concretizesResolvedArray T pc elem vs mvs) :=
        fun vs mvs => concretizesResolvedArray_persistent (GF := GF) pc elem vs mvs
      unfold concretizesResolvedTy; infer_instance
    | Enum vmap dt disc sz al =>
      unfold concretizesResolvedTy
      refine @Iris.BI.exists_persistent (IProp GF) _ _ _ (fun d => ?_)
      refine @Iris.BI.exists_persistent (IProp GF) _ _ _ (fun vs => ?_)
      refine @Iris.BI.exists_persistent (IProp GF) _ _ _ (fun mvs => ?_)
      haveI : Persistent (PROP := IProp GF)
          (match vmap.get d with
           | none => iprop(⌜False⌝)
           | some ⟨vty, _⟩ =>
             match vty with
             | .Tuple vSized _ none =>
               if _hlt : sizeOf vSized < sizeOf vmap then
                 iprop(⌜vs.length = vSized.length ∧ mvs.length = vSized.length⌝ ∗
                   concretizesResolvedTuple T pc vSized vs mvs ∗
                   val_valid T pc.env mv (.Enum vmap dt disc sz al))
               else iprop(⌜False⌝)
             | _ => iprop(⌜False⌝)) := by
        cases vmap.get d with
        | none => infer_instance
        | some var =>
          rcases var with ⟨vty, _⟩
          cases vty with
          | Tuple vSized _ unsized =>
            cases unsized with
            | some _ => infer_instance
            | none =>
              dsimp only
              split
              · haveI : Persistent (PROP := IProp GF) (concretizesResolvedTuple T pc vSized vs mvs) :=
                  concretizesResolvedTuple_persistent (GF := GF) pc vSized vs mvs
                infer_instance
              · infer_instance
          | _ => infer_instance
      infer_instance
  termination_by (sizeOf ty, sizeOf v, 0)
  decreasing_by
    all_goals
      try simp only [Ty.Enum.sizeOf_spec, Ty.Tuple.sizeOf_spec, Ty.PatternedPrim.sizeOf_spec,
        Ty.Array.sizeOf_spec] at *
      apply Prod.Lex.left; change _ < _; omega

  private theorem concretizesResolvedTuple_persistent {T : Type} [Target T] {GF : BundledGFunctors}
      [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) (fs : List (Offset × Ty)) (vs : List LLBCVal) (mvs : List MrValue) :
      Persistent (PROP := IProp GF) (concretizesResolvedTuple T pc fs vs mvs) := by
    cases fs with
    | nil => cases vs <;> cases mvs <;> unfold concretizesResolvedTuple <;> infer_instance
    | cons f fs' =>
      rcases f with ⟨_off, fty⟩
      cases vs with
      | nil => unfold concretizesResolvedTuple; infer_instance
      | cons v vs' =>
        cases mvs with
        | nil => unfold concretizesResolvedTuple; infer_instance
        | cons mv mvs' =>
          haveI := concretizesResolvedTy_persistent (GF := GF) pc fty v mv
          haveI := concretizesResolvedTuple_persistent (GF := GF) pc fs' vs' mvs'
          unfold concretizesResolvedTuple; infer_instance
  termination_by (sizeOf fs, 0, 0)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega

  private theorem concretizesResolvedArray_persistent {T : Type} [Target T] {GF : BundledGFunctors}
      [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) (elem : Ty) (vs : List LLBCVal) (mvs : List MrValue) :
      Persistent (PROP := IProp GF) (concretizesResolvedArray T pc elem vs mvs) := by
    cases vs with
    | nil => cases mvs <;> unfold concretizesResolvedArray <;> infer_instance
    | cons v vs' =>
      cases mvs with
      | nil => unfold concretizesResolvedArray; infer_instance
      | cons mv mvs' =>
        haveI := concretizesResolvedTy_persistent (GF := GF) pc elem v mv
        haveI := concretizesResolvedArray_persistent (GF := GF) pc elem vs' mvs'
        unfold concretizesResolvedArray; infer_instance
  termination_by (sizeOf elem, sizeOf vs, 1)
  decreasing_by
    all_goals
      apply Prod.Lex.right; apply Prod.Lex.left; simp_wf; omega
end

instance instPersistentConcretizesResolvedTy {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (ty : Ty) (v : LLBCVal) (mv : MrValue) :
    Persistent (PROP := IProp GF) (concretizesResolvedTy T pc ty v mv) :=
  concretizesResolvedTy_persistent pc ty v mv

instance instPersistentConcretizesResolvedTuple {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (fs : List (Offset × Ty)) (vs : List LLBCVal) (mvs : List MrValue) :
    Persistent (PROP := IProp GF) (concretizesResolvedTuple T pc fs vs mvs) :=
  concretizesResolvedTuple_persistent pc fs vs mvs

instance instPersistentConcretizesResolvedArray {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (elem : Ty) (vs : List LLBCVal) (mvs : List MrValue) :
    Persistent (PROP := IProp GF) (concretizesResolvedArray T pc elem vs mvs) :=
  concretizesResolvedArray_persistent pc elem vs mvs

private theorem concretizesResolvedEnum_branch_valid {T : Type} [Target T] {GF : BundledGFunctors}
    [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (vmap : SpecMap Int Variant) (dt : IntType) (disc : Discriminator)
    (sz : Size) (al : Align) (d : Int) (vs : List LLBCVal) (mvs : List MrValue) :
    (match vmap.get d with
     | none => iprop(⌜False⌝)
     | some ⟨vty, _⟩ =>
       match vty with
       | .Tuple vSized _ none =>
         if _hlt : sizeOf vSized < sizeOf vmap then
           iprop(⌜vs.length = vSized.length ∧ mvs.length = vSized.length⌝ ∗
             concretizesResolvedTuple T pc vSized vs mvs ∗
             val_valid T pc.env (.Variant d (.Tuple mvs)) (.Enum vmap dt disc sz al))
         else iprop(⌜False⌝)
       | _ => iprop(⌜False⌝)) ⊢@{IProp GF}
      val_valid T pc.env (.Variant d (.Tuple mvs)) (.Enum vmap dt disc sz al) := by
  cases vmap.get d with
  | none => iintro %h; cases h
  | some var =>
    rcases var with ⟨vty, _⟩
    cases vty with
    | Tuple vSized _ unsized =>
      cases unsized with
      | some _ => iintro %h; cases h
      | none =>
        dsimp only
        split
        · iintro ⟨_, _, Hv⟩; iexact Hv
        · iintro %h; cases h
    | _ => iintro %h; cases h

mutual
  theorem concretizesResolvedTy_valid {T : Type} [Target T] {GF : BundledGFunctors}
      [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) (ty : Ty) (v : LLBCVal) (mv : MrValue) :
      concretizesResolvedTy T pc ty v mv ⊢@{IProp GF} val_valid T pc.env mv ty := by
    cases ty with
    | Bool =>
      unfold concretizesResolvedTy
      iintro ⟨%b, _, %hmv⟩; subst hmv; unfold val_valid; itrivial
    | Int it =>
      unfold concretizesResolvedTy
      iintro ⟨%n, _, %hmv, %hrep⟩; subst hmv; unfold val_valid; ipureintro; exact hrep
    | PatternedPrim innerTy pat =>
      unfold concretizesResolvedTy
      iintro ⟨_, Hv⟩; iexact Hv
    | Ptr ptrTy =>
      cases ptrTy with
      | Ref mutbl _ =>
        cases mutbl <;> unfold concretizesResolvedTy <;>
          iintro ⟨%ℓ, %p', ⟨_, %hmv⟩, _, Hv⟩ <;> subst hmv <;> iexact Hv
      | Box _ =>
        unfold concretizesResolvedTy
        iintro ⟨%p', %iv, ⟨_, %hmv⟩, Hv⟩; subst hmv; iexact Hv
      | FnPtr =>
        unfold concretizesResolvedTy
        iintro ⟨%p, ⟨_, %hmv⟩, Hv⟩; subst hmv; iexact Hv
      | Raw _ | VTablePtr _ =>
        unfold concretizesResolvedTy
        iintro ⟨%p, ⟨_, %hmv⟩, Hv⟩; subst hmv; iexact Hv
    | Tuple sizedFields head unsized =>
      cases unsized with
      | some _ => unfold concretizesResolvedTy; iintro %h; cases h
      | none =>
        unfold concretizesResolvedTy
        split
        · rename_i hemp
          have hnil : sizedFields = [] := List.isEmpty_iff.mp hemp
          subst hnil
          iintro ⟨_, %hmv⟩; subst hmv
          simp only [val_valid, tuple_fields_valid, SpecList.len]
          isplitr; · ipureintro; rfl
          itrivial
        · iintro ⟨%vs, %mvs, ⟨_, %hmv, _, %hlen⟩, Htup⟩
          subst hmv
          unfold val_valid
          isplitr
          · ipureintro; simp [SpecList.len, hlen]
          · iapply concretizesResolvedTuple_valid pc sizedFields vs mvs; iexact Htup
    | Array elem count =>
      unfold concretizesResolvedTy
      iintro ⟨%vs, %mvs, ⟨_, %hmv, _⟩, _, Hv⟩; subst hmv; iexact Hv
    | Union _ _ _ _ =>
      unfold concretizesResolvedTy
      iintro ⟨%cs, ⟨_, %hmv⟩, Hv⟩; subst hmv; iexact Hv
    | Enum vmap dt disc sz al =>
      unfold concretizesResolvedTy
      iintro ⟨%d, %vs, %mvs, ⟨_, %hmv⟩, Hrest⟩
      subst hmv
      iapply concretizesResolvedEnum_branch_valid; iexact Hrest
    | Slice _ | TraitObject _ =>
      unfold concretizesResolvedTy; iintro %h; cases h
  termination_by (sizeOf ty, sizeOf v, 0)
  decreasing_by
    all_goals
      try simp only [Ty.Tuple.sizeOf_spec] at *
      apply Prod.Lex.left; change _ < _; omega

  theorem concretizesResolvedTuple_valid {T : Type} [Target T] {GF : BundledGFunctors}
      [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) (fs : List (Offset × Ty)) (vs : List LLBCVal) (mvs : List MrValue) :
      concretizesResolvedTuple T pc fs vs mvs ⊢@{IProp GF} tuple_fields_valid T pc.env mvs fs := by
    cases fs with
    | nil =>
      cases vs with
      | nil =>
        cases mvs with
        | nil => unfold concretizesResolvedTuple tuple_fields_valid; exact .rfl
        | cons _ _ => unfold concretizesResolvedTuple; iintro %h; cases h
      | cons _ _ => unfold concretizesResolvedTuple; iintro %h; cases h
    | cons f fs' =>
      rcases f with ⟨_off, fty⟩
      cases vs with
      | nil => unfold concretizesResolvedTuple; iintro %h; cases h
      | cons v vs' =>
        cases mvs with
        | nil => unfold concretizesResolvedTuple; iintro %h; cases h
        | cons mv mvs' =>
          unfold concretizesResolvedTuple tuple_fields_valid
          iintro ⟨H0, Hrest⟩
          isplitl [H0]
          · iapply concretizesResolvedTy_valid pc fty v mv; iexact H0
          · iapply concretizesResolvedTuple_valid pc fs' vs' mvs'; iexact Hrest
  termination_by (sizeOf fs, 0, 0)
  decreasing_by
    all_goals
      apply Prod.Lex.left; simp_wf; omega
end

/-! ### Fuel-Stability & `allowPointeeOnly` Helpers for `resolvePoly?` -/

/-- Fuel-stability condition for `PolyBundle`: `resolvePoly?` at any `fuel ≥ 60` agrees with
    `fuel + 1` (intended for bundles whose type-nesting depth is `< 60`).
    Note: `resolvePoly?` swallows fuel exhaustion inside `.DynTrait` / recursive `.TraitImpl`
    associated-type helpers and `resolveConstInt?`/`resolveTraitRef?` are separate entry points,
    so this abstracts sufficient-fuel stability for top-level `resolvePoly?` calls. -/
def BundleFuelStable (T : Type) [Target T] (bundle : PolyBundle) : Prop :=
  ∀ env id allowPo fuel r, 60 ≤ fuel →
    MiniRust.Poly.resolvePoly? T bundle env id allowPo fuel = .ok r →
    MiniRust.Poly.resolvePoly? T bundle env id allowPo (fuel + 1) = .ok r

/-- Non-vacuity smoke witness: a concrete single-`Bool` bundle is `BundleFuelStable`. -/
example (T : Type) [Target T] :
    BundleFuelStable T
      { crateName := "smoke"
        targetTriple := "x86_64"
        targetPtrBytes := 8
        polyTypes := #[.Bool]
        monoTypes := #[]
        traitRefs := #[]
        oracle := ⟨[]⟩
        adts := #[]
        traits := #[]
        traitImpls := #[]
        globals := #[]
        functions := #[]
        startFn := none } := by
  intro env id allowPo fuel r hf hr
  have hlt : fuel ≠ 0 := by omega
  obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero hlt
  subst hf'
  unfold MiniRust.Poly.resolvePoly? at hr ⊢
  simp only [getPolyTy?] at hr ⊢
  cases id with
  | zero => exact hr
  | succ n =>
    simp only [bind, Except.bind] at hr
    cases hr

theorem BundleFuelStable.step {T : Type} [Target T] {bundle : PolyBundle}
    (h : BundleFuelStable T bundle) {env id allowPo fuel r} (hf : 60 ≤ fuel)
    (hr : MiniRust.Poly.resolvePoly? T bundle env id allowPo fuel = .ok r) :
    MiniRust.Poly.resolvePoly? T bundle env id allowPo (fuel + 1) = .ok r :=
  h env id allowPo fuel r hf hr

theorem BundleFuelStable.up63 {T : Type} [Target T] {bundle : PolyBundle}
    (h : BundleFuelStable T bundle) {env id allowPo r}
    (hr : MiniRust.Poly.resolvePoly? T bundle env id allowPo 63 = .ok r) :
    MiniRust.Poly.resolvePoly? T bundle env id allowPo 64 = .ok r :=
  h env id allowPo 63 r (by omega) hr

private theorem forIn_list_congr_ok {α β ε : Type} :
    ∀ (xs : List α) (acc res : β) (f₁ f₂ : α → β → Except ε (ForInStep β)),
      (∀ x ∈ xs, ∀ b res', f₁ x b = .ok res' → f₂ x b = .ok res') →
      forIn xs acc f₁ = .ok res →
      forIn xs acc f₂ = .ok res
  | [], _, _, _, _, _, h => h
  | x :: xs, acc, res, f₁, f₂, hf, h => by
    simp only [List.forIn_cons, bind, Except.bind] at h ⊢
    cases hx : f₁ x acc with
    | error e => rw [hx] at h; cases h
    | ok step =>
      rw [hx] at h
      have hx2 := hf x (by simp) acc step hx
      rw [hx2]
      cases step with
      | done r => exact h
      | yield b' =>
        exact forIn_list_congr_ok xs b' res f₁ f₂ (fun y hy => hf y (List.mem_cons_of_mem _ hy)) h

private theorem except_box_alloc_step
    (x₁ x₂ : Except String ResolvedTy)
    (k : ResolvedTy → Except String ResolvedTy)
    (r : ResolvedTy)
    (hx : ∀ rAlloc, x₁ = .ok rAlloc → x₂ = .ok rAlloc)
    (h : (do
      let rAlloc ← match x₁ with
        | .ok r => pure r
        | .error err =>
          if err.startsWith "LayoutOracle missing entry" then
            throw s!"out-of-scope: custom-box-allocator: Box allocator unavailable ({err})"
          else
            throw err
      k rAlloc) = .ok r) :
    (do
      let rAlloc ← match x₂ with
        | .ok r => pure r
        | .error err =>
          if err.startsWith "LayoutOracle missing entry" then
            throw s!"out-of-scope: custom-box-allocator: Box allocator unavailable ({err})"
          else
            throw err
      k rAlloc) = .ok r := by
  cases hx1 : x₁ with
  | error err =>
    rw [hx1] at h; dsimp only [bind, Except.bind] at h
    split at h <;> simp [throw, throwThe, MonadExceptOf.throw] at h
  | ok rAlloc =>
    rw [hx1] at h; rw [hx rAlloc hx1]
    exact h

private theorem ite_true_eq {α : Type _} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  split
  · rfl
  · rename_i hn; exact absurd h hn

private theorem ite_false_eq {α : Type _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  split
  · rename_i hp; exact absurd hp h
  · rfl

/-- Monotonicity of `resolvePoly?` from `allowPo = false` to `allowPo = true` at the same fuel. -/
theorem resolvePoly?_allowPo_mono_gen {T : Type} [Target T] {bundle : PolyBundle} :
    ∀ (fuel : Nat) (env : MonoEnv) (id : PolyTyId) (allowPo : Bool) (r : ResolvedTy),
      MiniRust.Poly.resolvePoly? T bundle env id allowPo fuel = .ok r →
      MiniRust.Poly.resolvePoly? T bundle env id true fuel = .ok r
  | 0, _, _, _, _, h => by
    unfold MiniRust.Poly.resolvePoly? at h ⊢
    simp [throw, throwThe, MonadExceptOf.throw] at h
  | fuel' + 1, env, id, allowPo, r, h => by
    cases allowPo
    · unfold MiniRust.Poly.resolvePoly? at h ⊢
      obtain ⟨pty, hget, hrest⟩ := except_bind_ok h
      clear h
      rw [hget]
      dsimp only [bind, Except.bind] at hrest ⊢
      cases pty with
      | Int _ _ | Bool | Char | Str | RawByte | Ref _ _ | RawPtr _ _
      | FnDef _ | FnPtr _ _ _ _ | Never | PtrMetadata _ | DynMetadata _ | VTablePtr _
      | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
        dsimp only at hrest ⊢; exact hrest
      | Box pointee alloc? =>
        dsimp only at hrest ⊢
        cases alloc? with
        | none => exact hrest
        | some allocId =>
          dsimp only at hrest ⊢
          cases hga : getPolyTy? bundle allocId with
          | error _ =>
            rw [hga] at hrest; try dsimp only at hrest ⊢
            exact except_box_alloc_step _ _ _ r (resolvePoly?_allowPo_mono_gen fuel' env allocId false) hrest
          | ok ptyA =>
            rw [hga] at hrest; try dsimp only at hrest ⊢
            cases ptyA with
            | Adt adtId tArgs cArgs _ =>
              try dsimp only at hrest ⊢
              cases hfa : findAdt? bundle adtId with
              | error _ =>
                rw [hfa] at hrest; try dsimp only at hrest ⊢
                exact except_box_alloc_step _ _ _ r (resolvePoly?_allowPo_mono_gen fuel' env allocId false) hrest
              | ok aAdt =>
                rw [hfa] at hrest; try dsimp only at hrest ⊢
                cases hkA : aAdt.kind with
                | Alias _ =>
                  rw [hkA] at hrest
                  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
                  exact except_box_alloc_step _ _ _ r (resolvePoly?_allowPo_mono_gen fuel' env allocId false) hrest
                | Struct _ | Union _ | Enum _ | Opaque =>
                  rw [hkA] at hrest
                  simp only [Bool.not_false, Bool.true_and] at hrest ⊢
                  cases hglob : aAdt.isGlobalAlloc && tArgs.isEmpty && cArgs.isEmpty with
                  | false =>
                    rw [hglob] at hrest
                    simp [throw, throwThe, MonadExceptOf.throw] at hrest
                  | true =>
                    rw [hglob] at hrest
                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
                    exact except_box_alloc_step _ _ _ r (resolvePoly?_allowPo_mono_gen fuel' env allocId false) hrest
            | _ =>
              try dsimp only at hrest ⊢
              exact except_box_alloc_step _ _ _ r (resolvePoly?_allowPo_mono_gen fuel' env allocId false) hrest
      | Array elem count =>
        dsimp only at hrest ⊢
        obtain ⟨mCount, hmCount, hrest0⟩ := except_bind_ok hrest
        rw [hmCount]; dsimp only at hrest0 ⊢
        by_cases hneg : mCount < 0
        · simp [hneg, throw, throwThe, MonadExceptOf.throw] at hrest0
        · simp only [hneg, ↓reduceIte] at hrest0 ⊢
          obtain ⟨rElem, helem, hrest1⟩ := except_bind_ok hrest0
          have helem' := resolvePoly?_allowPo_mono_gen fuel' env elem (false || mCount == 0) rElem helem
          simp only [Bool.true_or] at helem' ⊢
          rw [helem']; exact hrest1
      | Slice elem =>
        dsimp only at hrest ⊢
        obtain ⟨rElem, helem, hrest1⟩ := except_bind_ok hrest
        have helem' := resolvePoly?_allowPo_mono_gen fuel' env elem false rElem helem
        rw [helem']; exact hrest1
      | Pattern base patOpt =>
        dsimp only at hrest ⊢
        obtain ⟨rBase, hbase, hrest1⟩ := except_bind_ok hrest
        have hbase' := resolvePoly?_allowPo_mono_gen fuel' env base false rBase hbase
        rw [hbase']; exact hrest1
      | TypeVar depth vid =>
        dsimp only at hrest ⊢
        by_cases hd : depth = 0
        · subst hd
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
          cases hgetv : env.tyArgs[vid]? with
          | none => rw [hgetv] at hrest; exact hrest
          | some rv =>
            rw [hgetv] at hrest; dsimp only at hrest ⊢
            split at hrest
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest
            · simpa using hrest
        · have hne : (depth != 0) = true := by simp [hd]
          simp only [hne, ↓reduceIte] at hrest ⊢
          exact hrest
      | TraitType trId assocId extraTys extraConsts extraTrs =>
        dsimp only at hrest ⊢
        obtain ⟨rRef, href, hrest1⟩ := except_bind_ok hrest
        rw [href]; dsimp only at hrest1 ⊢
        cases rRef with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest1 ⊢
          obtain ⟨timpl, hti, hrest2⟩ := except_bind_ok hrest1
          rw [hti]; dsimp only at hrest2 ⊢
          split at hrest2
          · obtain ⟨rExtra, hex, hrest3⟩ := except_bind_ok hrest2
            obtain ⟨mExtraConsts, hmc, hrest4⟩ := except_bind_ok hrest3
            obtain ⟨rExtraTrs, hrtr, hrec⟩ := except_bind_ok hrest4
            rw [hex]; dsimp only
            rw [hmc]; dsimp only
            rw [hrtr]; dsimp only
            exact resolvePoly?_allowPo_mono_gen fuel' _ _ false r hrec
          · exact hrest2
        | Builtin tid assocs _ =>
          dsimp only at hrest1 ⊢
          cases hf : assocs.find? (fun p => p.1 == assocId) with
          | none => rw [hf] at hrest1; exact hrest1
          | some p =>
            rw [hf] at hrest1; dsimp only at hrest1 ⊢
            split at hrest1
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
            · simpa using hrest1
        | Dyn tid dynTys _ assocs _ superPath assocTraitArgs nonSelfArgKey? =>
          dsimp only at hrest1 ⊢
          have hclose : ∀ (effA : List (Nat × Nat × List Nat × Option NominalTyKey))
              (effT : List (Option DynTraitArgKey)),
              (match lookupDynAssocKey? effA effT tid assocId superPath nonSelfArgKey? with
               | some valKey =>
                 match resolveNominalTyKey? T bundle valKey fuel' true with
                 | some r0 =>
                   if r0.isPointeeOnly && !false then
                     (throw s!"pointee-only associated type {assocId} on Dyn TraitRef {tid} cannot be used by value" : Except String ResolvedTy)
                   else pure r0
                 | none =>
                   throw s!"cannot resolve TraitType (assoc #{assocId}) on Dyn TraitRef {tid} (key={repr valKey})"
               | none =>
                 throw s!"cannot resolve TraitType (assoc #{assocId}) on non-concrete TraitRef {repr (ResolvedTraitRef.Dyn tid dynTys ‹_› assocs ‹_› superPath assocTraitArgs nonSelfArgKey?)}") = Except.ok r →
              (match lookupDynAssocKey? effA effT tid assocId superPath nonSelfArgKey? with
               | some valKey =>
                 match resolveNominalTyKey? T bundle valKey fuel' true with
                 | some r0 =>
                   if r0.isPointeeOnly && !true then
                     (throw s!"pointee-only associated type {assocId} on Dyn TraitRef {tid} cannot be used by value" : Except String ResolvedTy)
                   else pure r0
                 | none =>
                   throw s!"cannot resolve TraitType (assoc #{assocId}) on Dyn TraitRef {tid} (key={repr valKey})"
               | none =>
                 throw s!"cannot resolve TraitType (assoc #{assocId}) on non-concrete TraitRef {repr (ResolvedTraitRef.Dyn tid dynTys ‹_› assocs ‹_› superPath assocTraitArgs nonSelfArgKey?)}") = Except.ok r := by
            intro effA effT hok
            cases hlk : lookupDynAssocKey? effA effT tid assocId superPath nonSelfArgKey? with
            | none => rw [hlk] at hok; exact hok
            | some valKey =>
              rw [hlk] at hok; dsimp only at hok ⊢
              cases hrn : resolveNominalTyKey? T bundle valKey fuel' true with
              | none => rw [hrn] at hok; exact hok
              | some r0 =>
                rw [hrn] at hok; dsimp only at hok ⊢
                split at hok
                · simp [throw, throwThe, MonadExceptOf.throw] at hok
                · simpa using hok
          exact hclose _ _ hrest1
        | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ => exact hrest1
      | Adt declId tArgs cArgs trArgs =>
        obtain ⟨adt, hadt, hrest1⟩ := except_bind_ok hrest
        dsimp only; rw [hadt]; dsimp only
        cases hkind : adt.kind with
        | Alias inner =>
          rw [hkind] at hrest1; dsimp only [bind, Except.bind] at hrest1 ⊢
          obtain ⟨rTys, hforT, hrest2⟩ := except_bind_ok hrest1
          obtain ⟨mConsts, hmConsts, hrest3⟩ := except_bind_ok hrest2
          obtain ⟨rTraits, hrTraits, hrest4⟩ := except_bind_ok hrest3
          refine except_bind_eq_ok (a := rTys) ?_ ?_
          · refine forIn_list_congr_ok tArgs.zipIdx [] rTys _ _ ?_ hforT
            intro p _ b res' hfx
            try dsimp only at hfx ⊢
            cases hres : MiniRust.Poly.resolvePoly? T bundle env p.1
                (false || !adtUsesTypeVarByValue bundle adt p.2) fuel' with
            | error _ =>
              rw [hres] at hfx
              simp [bind, Except.bind] at hfx
            | ok r1 =>
              have hr1' := resolvePoly?_allowPo_mono_gen fuel' env p.1
                (false || !adtUsesTypeVarByValue bundle adt p.2) r1 hres
              simp only [Bool.true_or] at hr1' ⊢
              rw [hres] at hfx
              rw [hr1']
              exact hfx
          refine except_bind_eq_ok hmConsts ?_
          refine except_bind_eq_ok hrTraits ?_
          exact resolvePoly?_allowPo_mono_gen fuel' _ inner false r hrest4
        | Struct _ | Union _ | Enum _ =>
          rw [hkind] at hrest1; dsimp only [bind, Except.bind] at hrest1 ⊢
          split at hrest1
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
          · rename_i hokHead
            rw [ite_false_eq hokHead]
            obtain ⟨typeArgKeys, htk, h2⟩ := except_bind_ok hrest1
            obtain ⟨mConsts, hmc, h3⟩ := except_bind_ok h2
            obtain ⟨traitArgKeys, htrk, h4⟩ := except_bind_ok h3
            refine except_bind_eq_ok htk (except_bind_eq_ok hmc (except_bind_eq_ok htrk ?_))
            cases hl : bundle.oracle.lookup? declId typeArgKeys mConsts traitArgKeys with
            | none => rw [hl] at h4; exact h4
            | some entry =>
              rw [hl] at h4; dsimp only at h4 ⊢
              by_cases hpo : entry.pointeeOnly = true
              · have hpo1 : (entry.pointeeOnly && !false) = true := by simp [hpo]
                rw [ite_true_eq hpo1] at h4; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h4
              · have hpoF : ¬ ((entry.pointeeOnly && !false) = true) := by simpa using hpo
                have hpoT : ¬ ((entry.pointeeOnly && !true) = true) := by simp
                rw [ite_false_eq hpoF] at h4; rw [ite_false_eq hpoT]; exact h4
        | Opaque =>
          rw [hkind] at hrest1; dsimp only [bind, Except.bind] at hrest1 ⊢
          split at hrest1
          · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
          · rename_i hokHead
            rw [ite_false_eq hokHead]
            obtain ⟨typeArgKeys, htk, h2⟩ := except_bind_ok hrest1
            obtain ⟨mConsts, hmc, h3⟩ := except_bind_ok h2
            obtain ⟨traitArgKeys, htrk, h4⟩ := except_bind_ok h3
            refine except_bind_eq_ok htk (except_bind_eq_ok hmc (except_bind_eq_ok htrk ?_))
            cases hl : bundle.oracle.lookup? declId typeArgKeys mConsts traitArgKeys with
            | none => rw [hl] at h4; exact h4
            | some entry =>
              rw [hl] at h4; dsimp only at h4 ⊢
              by_cases hpo : entry.pointeeOnly = true
              · have hpo1 : (entry.pointeeOnly && !false) = true := by simp [hpo]
                rw [ite_true_eq hpo1] at h4; simp [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h4
              · have hpoF : ¬ ((entry.pointeeOnly && !false) = true) := by simpa using hpo
                have hpoT : ¬ ((entry.pointeeOnly && !true) = true) := by simp
                rw [ite_false_eq hpoF] at h4; rw [ite_false_eq hpoT]; exact h4
    · exact h

/-- Monotonicity of `resolvePoly?` from `allowPo = false` to `allowPo = true` at the same fuel. -/
theorem resolvePoly?_allowPo_mono {T : Type} [Target T] {bundle : PolyBundle} :
    ∀ (fuel : Nat) (env : MonoEnv) (id : PolyTyId) (allowPo : Bool) (r : ResolvedTy),
      MiniRust.Poly.resolvePoly? T bundle env id allowPo fuel = .ok r →
      MiniRust.Poly.resolvePoly? T bundle env id true fuel = .ok r :=
  resolvePoly?_allowPo_mono_gen

/-! ### `concretizesApp` & `concretizesPoly` -/

mutual
  /-- Shared polymorphic application body for `concretizesApp` parameterized by `nst : Bool`
      (`true` for `.poly`, `false` for `.polyNoTrees`). -/
  def concretizesPolyApp {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (κ : InstCtx T GF pc sem) (nst : Bool) (id : PolyTyId)
      (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (v : LLBCVal) (mv : MrValue) (aliasFuel : Nat := 64) : IProp GF :=
    match TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64,
          TyApp.resolveList? T pc κ tyApps true 64,
          TyApp.resolveTraitArgs? T pc κ trArgs,
          getPolyTy? pc.bundle id with
    | .ok rty, .ok rTys, .ok rTrs, .ok pty =>
      let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
      match pty with
      | .Int it _ => iprop(∃ n : Int, ⌜v = .int n ∧ mv = .Int n ∧ it.canRepresent n = true⌝)
      | .Bool => iprop(∃ b : Bool, ⌜v = .bool b ∧ mv = .Bool b⌝)
      | .Char =>
        iprop(∃ c : UInt32,
          ⌜v = .char c ∧ mv = .Int (Int.ofNat c.toNat) ∧
            [(0xD800, 0xE000), (0x110000, 0x100000000)].any
              (fun (s, e) => s ≤ Int.ofNat c.toNat && Int.ofNat c.toNat < e) = false⌝)
      | .RawByte => iprop(∃ b : ByteVal, ⌜v = .rawByte b ∧ mv = .Union [[b]]⌝)
      | .FnDef _ => iprop(⌜v = .fnDef ∧ mv = .Tuple []⌝)
      | .FnPtr .. =>
        iprop(∃ p : MrThinPtr, ⌜v = .fnPtr p ∧ mv = .Ptr (p.widen none)⌝ ∗
          val_valid T pc.env (.Ptr (p.widen none)) rty.ty)
      | .RawPtr _ _ | .DynMetadata _ | .VTablePtr _ =>
        iprop(∃ p : MrPtr, ⌜v = .rawPtr p ∧ mv = .Ptr p⌝ ∗ val_valid T pc.env (.Ptr p) rty.ty)
      | .Never => iprop(⌜False⌝)
      | .PtrMetadata _ =>
        match rty.ty with
        | .Tuple _ _ _ => iprop(⌜v = .tuple [] ∧ mv = .Tuple []⌝)
        | .Int it => iprop(∃ n : Int, ⌜v = .int n ∧ mv = .Int n ∧ it.canRepresent n = true⌝)
        | .Ptr _ | .PatternedPrim (.Ptr _) _ =>
          iprop(∃ p : MrPtr, ⌜v = .rawPtr p ∧ mv = .Ptr p⌝ ∗ val_valid T pc.env (.Ptr p) rty.ty)
        | _ => iprop(⌜False⌝)
      | .Ref .Mutable _ =>
        match v with
        | .borrowMut ℓ _ =>
          iprop(∃ p' : MrPlace, ⌜mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
            val_valid T pc.env (.Ptr p'.ptr) rty.ty)
        | .borrowRes ℓ =>
          iprop(∃ p' : MrPlace, ⌜mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
            val_valid T pc.env (.Ptr p'.ptr) rty.ty)
        | _ => iprop(⌜False⌝)
      | .Ref .Immutable _ =>
        iprop(∃ (ℓ : Loan) (p' : MrPlace),
          ⌜v = .borrowShr ℓ ∧ mv = .Ptr p'.ptr⌝ ∗ (ℓ ↦addr p') ∗
          val_valid T pc.env (.Ptr p'.ptr) rty.ty)
      | .Box _ _ =>
        iprop(∃ (p' : MrPlace) (_inner_v : LLBCVal),
          ⌜v = .box p' _inner_v ∧ mv = .Ptr p'.ptr⌝ ∗
          val_valid T pc.env (.Ptr p'.ptr) rty.ty)
      | .Array elem _ =>
        match rty.ty with
        | .Array _ mCount =>
          match v, mv with
          | .array vs, .Tuple mvs =>
            iprop(⌜vs.length = mCount.toNat ∧ mvs.length = vs.length⌝ ∗
              concretizesList κ aliasFuel
                (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)) vs mvs)
          | _, _ => iprop(⌜False⌝)
        | _ => iprop(⌜False⌝)
      | .Pattern base _ =>
        match aliasFuel with
        | 0 => iprop(⌜False⌝)
        | aliasFuel' + 1 =>
          iprop(concretizesApp κ (TyApp.polyWith nst base tyApps cArgs trArgs) v mv aliasFuel' ∗
            val_valid T pc.env mv rty.ty)
      | .TypeVar depth vid =>
        if depth == 0 then
          match harg : tyApps[vid]? with
          | some a =>
            have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
              have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
              rw [TyApp.polyWith_sizeOf]; omega
            concretizesApp κ a v mv aliasFuel
          | none => iprop(⌜False⌝)
        else iprop(⌜False⌝)
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        match aliasFuel with
        | 0 => iprop(⌜False⌝)
        | aliasFuel' + 1 =>
          match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                  trId assocId extraTys extraConsts extraTrs nst with
          | some a =>
            iprop(⌜∃ r_a, TyApp.resolve? T pc κ a false 64 = .ok r_a ∧
                    r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee⌝ ∗
              concretizesApp κ a v mv aliasFuel')
          | none =>
            if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
            else iprop(⌜False⌝)
      | .Adt declId tArgs cArgs' trArgs' =>
        match findAdt? pc.bundle declId,
              resolveConstsAndTraits T pc.bundle monoEnv cArgs' trArgs' 63 with
        | .ok adt, .ok (mConsts', rTraits') =>
          let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst
          let subTrs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
          match adt.kind with
          | .Alias inner =>
            match aliasFuel with
            | 0 => iprop(⌜False⌝)
            | aliasFuel' + 1 =>
              iprop(⌜TyApp.resolve? T pc κ (TyApp.polyWith nst inner subApps mConsts' subTrs) false 64 = .ok rty⌝ ∗
                concretizesApp κ (TyApp.polyWith nst inner subApps mConsts' subTrs) v mv aliasFuel')
          | _ =>
            match sem.adtEnv declId with
            | some entry =>
              match TyApp.resolveList? T pc κ subApps true 64 with
              | .ok rSub =>
                if entry.isContractive then
                  iprop(□ entry.concretizesOfTys rSub mConsts' rty v mv ∗ val_valid T pc.env mv rty.ty)
                else
                  match aliasFuel with
                  | 0 => iprop(⌜False⌝)
                  | aliasFuel' + 1 =>
                    let argPairs := (rSub.zip subApps).map fun (r, s) =>
                      (r, fun v' mv' => concretizesApp κ s v' mv' aliasFuel')
                    iprop(□ entry.concretizes argPairs mConsts' rty v mv ∗ val_valid T pc.env mv rty.ty)
              | .error _ => iprop(⌜False⌝)
            | none =>
              if adt.isBox then
                iprop(∃ (p' : MrPlace) (_inner_v : LLBCVal),
                  ⌜v = .box p' _inner_v ∧ mv = .Ptr p'.ptr⌝ ∗
                  val_valid T pc.env (.Ptr p'.ptr) rty.ty)
              else if adt.isUnsafeCell || adt.isUnsafePinned then
                iprop(∃ (cid : CellId) (bs : List ByteVal) (sz : Size) (al : Align),
                  ⌜rty.ty.layout? T = some (.Sized sz al) ∧
                    v = .unsafeCell cid bs ∧ bs.length = sz.bytesNat ∧
                    OptionT.run (rty.ty.decode T bs) = ITree.ret (some mv)⌝ ∗
                  val_valid T pc.env mv rty.ty)
              else
                match adt.kind with
                | .Struct fields =>
                  match rty.ty, v, mv with
                  | .Tuple _ _ none, .tuple vs, .Tuple mvs =>
                    iprop(⌜vs.length = fields.length ∧ mvs.length = fields.length⌝ ∗
                      concretizesList κ aliasFuel
                        (fields.map (fun fid => .poly fid subApps mConsts' subTrs)) vs mvs ∗
                      val_valid T pc.env (.Tuple mvs) rty.ty)
                  | _, _, _ => iprop(⌜False⌝)
                | .Enum variants =>
                  match rty.ty, v, mv with
                  | .Enum vmap _ _ _ _, .variant d vs, .Variant d' (.Tuple mvs) =>
                    if d == d' then
                      match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
                      | some (_, _, vFields), some _ =>
                        iprop(⌜vs.length = vFields.length ∧ mvs.length = vFields.length⌝ ∗
                          concretizesList κ aliasFuel
                            (vFields.map (fun fid => .poly fid subApps mConsts' subTrs)) vs mvs ∗
                          val_valid T pc.env (.Variant d' (.Tuple mvs)) rty.ty)
                      | _, _ => iprop(⌜False⌝)
                    else iprop(⌜False⌝)
                  | _, _, _ => iprop(⌜False⌝)
                | .Union _ =>
                  iprop(∃ cs : List (List ByteVal), ⌜v = .union cs ∧ mv = .Union cs⌝ ∗
                    val_valid T pc.env (.Union cs) rty.ty)
                | .Opaque | .Alias _ => iprop(⌜False⌝)
        | _, _ => iprop(⌜False⌝)
      | .Slice _ | .Str | .DynTrait .. | .Unsupported _ => iprop(⌜False⌝)
    | _, _, _, _ => iprop(⌜False⌝)
  termination_by (aliasFuel, sizeOf v, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      try simp only [LLBCVal.array.sizeOf_spec, LLBCVal.tuple.sizeOf_spec, LLBCVal.variant.sizeOf_spec]
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

  /-- Non-recursive high-level value concretization `concretizesApp κ t v mv`, defined by
      structural recursion on `(aliasFuel, sizeOf v, sizeOf t)`. -/
  def concretizesApp {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (κ : InstCtx T GF pc sem) (t : TyApp) (v : LLBCVal) (mv : MrValue)
      (aliasFuel : Nat := 64) : IProp GF :=
    match t with
    | .base i =>
      match κ.tyArgs[i]? with
      | some I => I.concretizes v mv
      | none => iprop(⌜False⌝)
    | .assoc c a =>
      match κ.traitArgs[c]?.bind (·.assocSem a) with
      | some I => I.concretizes v mv
      | none => iprop(⌜False⌝)
    | .poly id tyApps cArgs trArgs =>
      concretizesPolyApp κ true id tyApps cArgs trArgs v mv aliasFuel
    | .polyNoTrees id tyApps cArgs trArgs =>
      concretizesPolyApp κ false id tyApps cArgs trArgs v mv aliasFuel
  termination_by (aliasFuel, sizeOf v, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  /-- Field-wise / element-wise value concretization helper. -/
  def concretizesList {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (κ : InstCtx T GF pc sem) (aliasFuel : Nat) :
      List TyApp → List LLBCVal → List MrValue → IProp GF
    | [], [], [] => iprop(emp)
    | t :: ts, v :: vs, mv :: mvs =>
      iprop(concretizesApp κ t v mv aliasFuel ∗ concretizesList κ aliasFuel ts vs mvs)
    | _, _, _ => iprop(⌜False⌝)
  termination_by _ vs _ => (aliasFuel, sizeOf vs, 0, 0)
  decreasing_by
    all_goals
      apply Prod.Lex.right; apply Prod.Lex.left; simp_wf; omega
end

theorem concretizesApp_poly {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (v : LLBCVal) (mv : MrValue) (aliasFuel : Nat) :
    concretizesApp κ (.poly id tyApps cArgs trArgs) v mv aliasFuel =
      concretizesPolyApp κ true id tyApps cArgs trArgs v mv aliasFuel := by
  rw [concretizesApp]

theorem concretizesApp_polyNoTrees {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (v : LLBCVal) (mv : MrValue) (aliasFuel : Nat) :
    concretizesApp κ (.polyNoTrees id tyApps cArgs trArgs) v mv aliasFuel =
      concretizesPolyApp κ false id tyApps cArgs trArgs v mv aliasFuel := by
  rw [concretizesApp]

theorem concretizesApp_polyWith {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (nst : Bool) (id : PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (v : LLBCVal) (mv : MrValue) (aliasFuel : Nat) :
    concretizesApp κ (TyApp.polyWith nst id tyApps cArgs trArgs) v mv aliasFuel =
      concretizesPolyApp κ nst id tyApps cArgs trArgs v mv aliasFuel := by
  cases nst <;> simp [concretizesApp_poly, concretizesApp_polyNoTrees]

/-- User-facing concretization predicate for a polymorphic type ID `pty` under `κ`. -/
def concretizesPoly {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (pty : PolyTyId) (v : LLBCVal) (mv : MrValue) : IProp GF :=
  concretizesApp κ (TyApp.ofPoly κ pty) v mv

/-! ### `TyApp.resolve?` Monotonicity & List Helpers -/

theorem TyApp.resolve?_allowPo_mono {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {t : TyApp} {allowPo : Bool} {fuel : Nat} {r : ResolvedTy}
    (h : TyApp.resolve? T pc κ t allowPo fuel = .ok r) :
    TyApp.resolve? T pc κ t true fuel = .ok r := by
  cases allowPo
  · cases t with
    | base i =>
      unfold TyApp.resolve? at h ⊢
      cases hget : κ.tyArgs[i]? with
      | none => rw [hget] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
      | some I =>
        rw [hget] at h; dsimp only at h ⊢
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact h
    | assoc c a =>
      unfold TyApp.resolve? at h ⊢
      cases hget : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => rw [hget] at h; simp [throw, throwThe, MonadExceptOf.throw] at h
      | some I =>
        rw [hget] at h; dsimp only at h ⊢
        split at h
        · simp [throw, throwThe, MonadExceptOf.throw] at h
        · simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]; exact h
    | poly id tyApps cArgs trArgs =>
      unfold TyApp.resolve? at h ⊢
      obtain ⟨rTys, hlist, hrest⟩ := except_bind_ok h
      obtain ⟨rTrs, htrs, hres⟩ := except_bind_ok hrest
      rw [hlist]; dsimp only [bind, Except.bind]
      rw [htrs]; dsimp only [bind, Except.bind]
      exact resolvePoly?_allowPo_mono fuel
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false r hres
    | polyNoTrees id tyApps cArgs trArgs =>
      unfold TyApp.resolve? at h ⊢
      obtain ⟨rTys, hlist, hrest⟩ := except_bind_ok h
      obtain ⟨rTrs, htrs, hres⟩ := except_bind_ok hrest
      rw [hlist]; dsimp only [bind, Except.bind]
      rw [htrs]; dsimp only [bind, Except.bind]
      exact resolvePoly?_allowPo_mono_gen fuel
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false r hres
  · exact h

/-! ### Persistent Instances for `concretizesApp` & `concretizesList` -/

mutual
  private theorem concretizesPolyApp_persistent {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (κ : InstCtx T GF pc sem) (nst : Bool) (id : PolyTyId)
      (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
      (v : LLBCVal) (mv : MrValue) (aliasFuel : Nat) :
      Persistent (PROP := IProp GF) (concretizesPolyApp κ nst id tyApps cArgs trArgs v mv aliasFuel) := by
    unfold concretizesPolyApp
    cases TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ => infer_instance
    | ok rty =>
      cases TyApp.resolveList? T pc κ tyApps true 64 with
      | error _ => infer_instance
      | ok rTys =>
        cases TyApp.resolveTraitArgs? T pc κ trArgs with
        | error _ => infer_instance
        | ok rTrs =>
          cases getPolyTy? pc.bundle id with
          | error _ => infer_instance
          | ok pty =>
            dsimp only
            cases pty with
            | Int _ _ | Bool | Char | Str | RawByte | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
            | Box _ _ | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ => dsimp only; infer_instance
            | Ref mutbl _ =>
              cases mutbl with
              | Mutable => cases v <;> dsimp only <;> infer_instance
              | Immutable => dsimp only; infer_instance
            | PtrMetadata _ =>
              cases rty.ty with
              | PatternedPrim inner _ => cases inner <;> dsimp only <;> infer_instance
              | _ => dsimp only; infer_instance
            | TraitType trId assocId extraTys extraConsts extraTrs =>
              dsimp only
              cases aliasFuel with
              | zero => infer_instance
              | succ aliasFuel' =>
                dsimp only
                cases resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                    trId assocId extraTys extraConsts extraTrs nst with
                | none => dsimp only; split <;> infer_instance
                | some a =>
                  haveI := concretizesApp_persistent κ a v mv aliasFuel'
                  infer_instance
            | Array elem _ =>
              dsimp only
              cases rty.ty with
              | Array _ mCount =>
                cases v with
                | array vs =>
                  cases mv with
                  | Tuple mvs =>
                    haveI : Persistent (PROP := IProp GF)
                        (concretizesList κ aliasFuel
                          (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)) vs mvs) :=
                      concretizesList_persistent κ aliasFuel _ vs mvs
                    infer_instance
                  | _ => infer_instance
                | _ => infer_instance
              | _ => infer_instance
            | Pattern base _ =>
              dsimp only
              cases aliasFuel with
              | zero => infer_instance
              | succ aliasFuel' =>
                haveI := concretizesApp_persistent κ (TyApp.polyWith nst base tyApps cArgs trArgs) v mv aliasFuel'
                infer_instance
            | TypeVar depth vid =>
              dsimp only
              split
              · cases harg : tyApps[vid]? with
                | none => infer_instance
                | some a =>
                  have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                    have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    rw [TyApp.polyWith_sizeOf]; omega
                  exact concretizesApp_persistent κ a v mv aliasFuel
              · infer_instance
            | Adt declId tArgs cArgs' trArgs' =>
              dsimp only
              cases hadt : findAdt? pc.bundle declId with
              | error _ => infer_instance
              | ok adt =>
                cases hct : resolveConstsAndTraits T pc.bundle
                    { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
                | error _ => infer_instance
                | ok pr =>
                  rcases pr with ⟨mConsts', rTraits'⟩
                  dsimp only
                  cases hkind : adt.kind with
                  | Alias inner =>
                    dsimp only
                    cases aliasFuel with
                    | zero => infer_instance
                    | succ aliasFuel' =>
                      dsimp only
                      haveI := concretizesApp_persistent κ
                        (TyApp.polyWith nst inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
                          mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                        v mv aliasFuel'
                      infer_instance
                  | Struct fields =>
                    dsimp only
                    cases sem.adtEnv declId with
                    | some entry =>
                      dsimp only
                      cases TyApp.resolveList? T pc κ
                          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
                      | error _ => infer_instance
                      | ok _ =>
                        dsimp only
                        split
                        · infer_instance
                        · cases aliasFuel <;> infer_instance
                    | none =>
                      dsimp only; split; · infer_instance
                      · split; · infer_instance
                        · cases rty.ty <;> try infer_instance
                          rename_i unsized; cases unsized <;> try infer_instance
                          cases v <;> try infer_instance
                          cases mv <;> try infer_instance
                          rename_i vs mvs
                          haveI := concretizesList_persistent κ aliasFuel
                            (fields.map (fun fid => TyApp.poly fid
                              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))) vs mvs
                          infer_instance
                  | Enum variants =>
                    dsimp only
                    cases sem.adtEnv declId with
                    | some entry =>
                      dsimp only
                      cases TyApp.resolveList? T pc κ
                          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
                      | error _ => infer_instance
                      | ok _ =>
                        dsimp only
                        split
                        · infer_instance
                        · cases aliasFuel <;> infer_instance
                    | none =>
                      dsimp only; split; · infer_instance
                      · split; · infer_instance
                        · cases rty.ty with
                          | Enum vmap _ _ _ _ =>
                            cases v with
                            | variant d vs =>
                              cases mv with
                              | Variant _ mvp =>
                                cases mvp with
                                | Tuple mvs =>
                                  dsimp only; split <;> try infer_instance
                                  cases variants.find? (fun (_, vd, _) => vd == d) with
                                  | none => infer_instance
                                  | some vf =>
                                    rcases vf with ⟨_, _, vFields⟩
                                    cases vmap.get d <;> try infer_instance
                                    haveI := concretizesList_persistent κ aliasFuel
                                      (vFields.map (fun fid => TyApp.poly fid
                                        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                                        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))) vs mvs
                                    infer_instance
                                | _ => infer_instance
                              | _ => infer_instance
                            | _ => infer_instance
                          | _ => infer_instance
                  | Union _ | Opaque =>
                    dsimp only
                    cases sem.adtEnv declId with
                    | some entry =>
                      dsimp only
                      cases TyApp.resolveList? T pc κ
                          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
                      | error _ => infer_instance
                      | ok _ =>
                        dsimp only
                        split
                        · infer_instance
                        · cases aliasFuel <;> infer_instance
                    | none => dsimp only; split <;> first | infer_instance | (split <;> infer_instance)
  termination_by (aliasFuel, sizeOf v, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      try simp only [LLBCVal.array.sizeOf_spec, LLBCVal.tuple.sizeOf_spec, LLBCVal.variant.sizeOf_spec]
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

  private theorem concretizesApp_persistent {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (κ : InstCtx T GF pc sem) (t : TyApp) (v : LLBCVal) (mv : MrValue) (aliasFuel : Nat) :
      Persistent (PROP := IProp GF) (concretizesApp κ t v mv aliasFuel) := by
    cases t with
    | base i =>
      unfold concretizesApp
      cases κ.tyArgs[i]? with
      | none => infer_instance
      | some I => exact I.concretizes_persistent v mv
    | assoc c a =>
      unfold concretizesApp
      cases κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => infer_instance
      | some I => exact I.concretizes_persistent v mv
    | poly id tyApps cArgs trArgs =>
      rw [concretizesApp_poly]
      exact concretizesPolyApp_persistent κ true id tyApps cArgs trArgs v mv aliasFuel
    | polyNoTrees id tyApps cArgs trArgs =>
      rw [concretizesApp_polyNoTrees]
      exact concretizesPolyApp_persistent κ false id tyApps cArgs trArgs v mv aliasFuel
  termination_by (aliasFuel, sizeOf v, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem concretizesList_persistent {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (κ : InstCtx T GF pc sem) (aliasFuel : Nat)
      (ts : List TyApp) (vs : List LLBCVal) (mvs : List MrValue) :
      Persistent (PROP := IProp GF) (concretizesList κ aliasFuel ts vs mvs) := by
    cases ts with
    | nil => cases vs <;> cases mvs <;> unfold concretizesList <;> infer_instance
    | cons t ts' =>
      cases vs with
      | nil => unfold concretizesList; infer_instance
      | cons v vs' =>
        cases mvs with
        | nil => unfold concretizesList; infer_instance
        | cons mv mvs' =>
          haveI := concretizesApp_persistent κ t v mv aliasFuel
          haveI := concretizesList_persistent κ aliasFuel ts' vs' mvs'
          unfold concretizesList; infer_instance
  termination_by (aliasFuel, sizeOf vs, 0, 0)
  decreasing_by
    all_goals
      apply Prod.Lex.right; apply Prod.Lex.left; simp_wf; omega
end

instance instPersistentConcretizesApp {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (t : TyApp) (v : LLBCVal) (mv : MrValue) (aliasFuel : Nat) :
    Persistent (PROP := IProp GF) (concretizesApp κ t v mv aliasFuel) :=
  concretizesApp_persistent κ t v mv aliasFuel

instance instPersistentConcretizesList {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (κ : InstCtx T GF pc sem) (aliasFuel : Nat)
    (ts : List TyApp) (vs : List LLBCVal) (mvs : List MrValue) :
    Persistent (PROP := IProp GF) (concretizesList κ aliasFuel ts vs mvs) :=
  concretizesList_persistent κ aliasFuel ts vs mvs

/-! ### Value Validity for `concretizesApp` & `concretizesPoly` -/

private theorem resolveList?_getElem?_some {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {allowPo : Bool} {fuel : Nat} :
    ∀ {ts : List TyApp} {rs : List ResolvedTy},
      TyApp.resolveList? T pc κ ts allowPo fuel = .ok rs →
      ∀ (i : Nat) (a : TyApp) (r : ResolvedTy),
        ts[i]? = some a → rs[i]? = some r →
        TyApp.resolve? T pc κ a allowPo fuel = .ok r
  | [], rs, h, i, a, r, ha, _ => by cases ha
  | t :: ts, rs, h, i, a, r, ha, hr => by
    unfold TyApp.resolveList? at h
    obtain ⟨r0, hr0, hrest⟩ := except_bind_ok h
    obtain ⟨rs', hrs', hret⟩ := except_bind_ok hrest
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
    subst hret
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hr
      subst ha hr; exact hr0
    | succ i' =>
      simp only [List.getElem?_cons_succ] at ha hr
      exact resolveList?_getElem?_some pc κ hrs' i' a r ha hr

private theorem scalarResolved_bind_ty_eq (T : Type) [Target T] (ty : Ty) (inh : Bool := true)
    {f : ResolvedTy → ResolvedTy} {rty : ResolvedTy}
    (hr : (do
      let r : ResolvedTy ← (do
        let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
        return { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } })
      Pure.pure (f r) : Except String ResolvedTy) = .ok rty)
    (hf : ∀ r, (f r).ty = r.ty := by intro _; rfl) :
    rty.ty = ty := by
  obtain ⟨r0, hr0, hret⟩ := except_bind_ok hr
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
  subst hret
  rw [hf]
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr0
  | some lay =>
    simp only [hlay, Pure.pure, Except.pure, Except.ok.injEq] at hr0
    subst hr0; rfl

private theorem scalarResolved_ty_eq (T : Type) [Target T] (ty : Ty) (inh : Bool := true) {r : ResolvedTy}
    (hr : (do
      let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
      return { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } } : Except String ResolvedTy) = .ok r) :
    r.ty = ty := by
  cases hlay : ty.layout? T with
  | none => simp [hlay, throw, throwThe, MonadExceptOf.throw] at hr
  | some lay =>
    simp only [hlay, Pure.pure, Except.pure, Except.ok.injEq] at hr
    subst hr; rfl

private theorem scalarResolved_bind_any_ty_eq (T : Type) [Target T] (ty : Ty) (inh : Bool := true)
    {k : ResolvedTy → Except String ResolvedTy} {rty : ResolvedTy}
    (hr : (do
      let r : ResolvedTy ← (do
        let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
        return { ty := ty, pointee := { layout := layout, inhabited := inh, unsafe_cells := .Sized [], freeze := true, unpin := true } })
      k r : Except String ResolvedTy) = .ok rty)
    (hk : ∀ r r', k r = .ok r' → r'.ty = r.ty) :
    rty.ty = ty := by
  obtain ⟨r0, hr0, hret⟩ := except_bind_ok hr
  rw [hk r0 rty hret]
  exact scalarResolved_ty_eq T ty inh hr0

theorem TyApp.resolveList?_length {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    {allowPo : Bool} {fuel : Nat} :
    ∀ {ts : List TyApp} {rs : List ResolvedTy},
      TyApp.resolveList? T pc κ ts allowPo fuel = .ok rs → rs.length = ts.length
  | [], rs, h => by
    simp only [TyApp.resolveList?, Pure.pure, Except.pure, Except.ok.injEq] at h
    subst h; rfl
  | _ :: ts, rs, h => by
    unfold TyApp.resolveList? at h
    obtain ⟨_, _, h1⟩ := except_bind_ok h
    obtain ⟨_, h2, h3⟩ := except_bind_ok h1
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at h3
    subst h3
    simp [TyApp.resolveList?_length pc κ h2]

private theorem concretizesApp_adt_nonAlias_valid {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) (sem : SemCtx T GF pc) (κ : InstCtx T GF pc sem)
    (aliasFuel : Nat)
    (declId : Nat) (adt : PolyAdtDecl) (subApps : List TyApp)
    (mConsts' : List Int) (subTrs : List (TraitArg TyApp))
    (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue)
    (hnotAlias : ∀ inner, adt.kind ≠ .Alias inner) :
    (match sem.adtEnv declId with
     | some entry =>
       match TyApp.resolveList? T pc κ subApps true 64 with
       | .ok rSub =>
         if entry.isContractive then
           iprop(□ entry.concretizesOfTys rSub mConsts' rty v mv ∗ val_valid T pc.env mv rty.ty)
         else
           match aliasFuel with
           | 0 => iprop(⌜False⌝)
           | aliasFuel' + 1 =>
             let argPairs := (rSub.zip subApps).map fun (r, s) =>
               (r, fun v' mv' => concretizesApp κ s v' mv' aliasFuel')
             iprop(□ entry.concretizes argPairs mConsts' rty v mv ∗ val_valid T pc.env mv rty.ty)
       | .error _ => iprop(⌜False⌝)
     | none =>
       if adt.isBox then
         iprop(∃ (p' : MrPlace) (_inner_v : LLBCVal),
           ⌜v = .box p' _inner_v ∧ mv = .Ptr p'.ptr⌝ ∗
           val_valid T pc.env (.Ptr p'.ptr) rty.ty)
       else if adt.isUnsafeCell || adt.isUnsafePinned then
         iprop(∃ (cid : CellId) (bs : List ByteVal) (sz : Size) (al : Align),
           ⌜rty.ty.layout? T = some (.Sized sz al) ∧
             v = .unsafeCell cid bs ∧ bs.length = sz.bytesNat ∧
             OptionT.run (rty.ty.decode T bs) = ITree.ret (some mv)⌝ ∗
           val_valid T pc.env mv rty.ty)
       else
         match adt.kind with
         | .Struct fields =>
           match rty.ty, v, mv with
           | .Tuple _ _ none, .tuple vs, .Tuple mvs =>
             iprop(⌜vs.length = fields.length ∧ mvs.length = fields.length⌝ ∗
               concretizesList κ aliasFuel
                 (fields.map (fun fid => .poly fid subApps mConsts' subTrs)) vs mvs ∗
               val_valid T pc.env (.Tuple mvs) rty.ty)
           | _, _, _ => iprop(⌜False⌝)
         | .Enum variants =>
           match rty.ty, v, mv with
           | .Enum vmap _ _ _ _, .variant d vs, .Variant d' (.Tuple mvs) =>
             if d == d' then
               match variants.find? (fun (_, vd, _) => vd == d), vmap.get d with
               | some (_, _, vFields), some _ =>
                 iprop(⌜vs.length = vFields.length ∧ mvs.length = vFields.length⌝ ∗
                   concretizesList κ aliasFuel
                     (vFields.map (fun fid => .poly fid subApps mConsts' subTrs)) vs mvs ∗
                   val_valid T pc.env (.Variant d' (.Tuple mvs)) rty.ty)
               | _, _ => iprop(⌜False⌝)
             else iprop(⌜False⌝)
           | _, _, _ => iprop(⌜False⌝)
         | .Union _ =>
           iprop(∃ cs : List (List ByteVal), ⌜v = .union cs ∧ mv = .Union cs⌝ ∗
             val_valid T pc.env (.Union cs) rty.ty)
         | .Opaque | .Alias _ => iprop(⌜False⌝)) ⊢@{IProp GF}
      val_valid T pc.env mv rty.ty := by
  cases sem.adtEnv declId with
  | some entry =>
    dsimp only
    cases TyApp.resolveList? T pc κ subApps true 64 with
    | error _ => iintro %h; cases h
    | ok _ =>
      dsimp only
      split
      · iintro ⟨_, Hv⟩; iexact Hv
      · cases aliasFuel with
        | zero => iintro %h; cases h
        | succ _ => iintro ⟨_, Hv⟩; iexact Hv
  | none =>
    dsimp only
    split
    · iintro ⟨%p', %iv, ⟨_, %hmv⟩, Hv⟩; subst hmv; iexact Hv
    · split
      · iintro ⟨%cid, %bs, %sz, %al, _, Hv⟩; iexact Hv
      · cases hkind : adt.kind with
        | Alias inner => exact False.elim (hnotAlias inner hkind)
        | Opaque => dsimp only; iintro %h; cases h
        | Union _ => dsimp only; iintro ⟨%cs, ⟨_, %hmv⟩, Hv⟩; subst hmv; iexact Hv
        | Struct _ =>
          dsimp only
          cases rty.ty <;> try (iintro %h; cases h)
          rename_i unsized; cases unsized <;> try (iintro %h; cases h)
          cases v <;> try (iintro %h; cases h)
          cases mv <;> try (iintro %h; cases h)
          iintro ⟨_, _, Hv⟩; iexact Hv
        | Enum variants =>
          dsimp only
          cases rty.ty with
          | Enum vmap _ _ _ _ =>
            cases v with
            | variant d _ =>
              cases mv with
              | Variant _ mvp =>
                cases mvp with
                | Tuple _ =>
                  dsimp only; split <;> try (iintro %h; cases h)
                  cases variants.find? (fun (_, vd, _) => vd == d) <;> try (iintro %h; cases h)
                  cases vmap.get d <;> try (iintro %h; cases h)
                  iintro ⟨_, _, Hv⟩; iexact Hv
                | _ => iintro %h; cases h
              | _ => iintro %h; cases h
            | _ => iintro %h; cases h
          | _ => iintro %h; cases h

private theorem concretizesApp_resolve_error_false {T : Type} [Target T] {GF : BundledGFunctors}
    {hlc : HasLC} [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc} (κ : InstCtx T GF pc sem)
    (v : LLBCVal) (mv : MrValue) (af : Nat) :
    ∀ (a : TyApp) {rty : ResolvedTy} {e : String},
      TyApp.resolve? T pc κ a true 64 = .ok rty →
      rty.isPointeeOnly = false →
      TyApp.resolve? T pc κ a false 64 = .error e →
      concretizesApp κ a v mv af ⊢@{IProp GF} val_valid T pc.env mv rty.ty
  | .base j, rty, _, hatrue, hnotpo, ha_false => by
    unfold TyApp.resolve? at hatrue ha_false
    cases hj : κ.tyArgs[j]? with
    | none => rw [hj] at hatrue; simp [throw, throwThe, MonadExceptOf.throw] at hatrue
    | some J =>
      rw [hj] at hatrue ha_false
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Pure.pure, Except.pure, Except.ok.injEq] at hatrue
      subst hatrue
      simp only [hnotpo, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Pure.pure, Except.pure] at ha_false
      cases ha_false
  | .assoc c aid, rty, _, hatrue, hnotpo, ha_false => by
    unfold TyApp.resolve? at hatrue ha_false
    cases hc : κ.traitArgs[c]?.bind (·.assocSem aid) with
    | none => rw [hc] at hatrue; simp [throw, throwThe, MonadExceptOf.throw] at hatrue
    | some J =>
      rw [hc] at hatrue ha_false
      simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        Pure.pure, Except.pure, Except.ok.injEq] at hatrue
      subst hatrue
      simp only [hnotpo, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        Pure.pure, Except.pure] at ha_false
      cases ha_false
  | .poly _ _ _ _, _, _, _, _, ha_false => by
    rw [concretizesApp_poly]; unfold concretizesPolyApp
    simp only [TyApp.polyWith_true]; rw [ha_false]; dsimp only
    iintro %h; cases h
  | .polyNoTrees _ _ _ _, _, _, _, _, ha_false => by
    rw [concretizesApp_polyNoTrees]; unfold concretizesPolyApp
    simp only [TyApp.polyWith_false]; rw [ha_false]; dsimp only
    iintro %h; cases h

mutual
  private theorem concretizesPolyApp_valid {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (hFuel : BundleFuelStable T pc.bundle)
      (κ : InstCtx T GF pc sem)
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp))
      {rty : ResolvedTy} {v : LLBCVal} {mv : MrValue} {aliasFuel : Nat}
      (hres : TyApp.resolve? T pc κ (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty) :
      concretizesPolyApp κ nst id tyApps cArgs trArgs v mv aliasFuel ⊢@{IProp GF}
        val_valid T pc.env mv rty.ty := by
    have hres' := hres
    rw [TyApp.resolve?_polyWith pc κ] at hres'
    obtain ⟨rTys, hlist, hrest0⟩ := except_bind_ok hres'
    obtain ⟨rTrs, htrs, hpoly⟩ := except_bind_ok hrest0
    unfold concretizesPolyApp
    rw [hres, hlist, htrs]
    unfold MiniRust.Poly.resolvePoly? at hpoly
    obtain ⟨pty, hget, hrest⟩ := except_bind_ok hpoly
    rw [hget]; dsimp only at hrest ⊢
    cases pty with
    | Int it _ =>
      dsimp only at hrest
      have hty := scalarResolved_bind_ty_eq T (.Int it) true hrest
      rw [hty]
      iintro ⟨%n, _, %hmv, %hrep⟩; subst hmv
      unfold val_valid; ipureintro; exact hrep
    | Bool =>
      dsimp only at hrest
      have hty := scalarResolved_bind_ty_eq T .Bool true hrest
      rw [hty]
      iintro ⟨%b, %_hv, %hmv⟩; subst hmv
      unfold val_valid; dsimp only; exact @BIBase.Entails.rfl (IProp GF) _ _
    | Char =>
      dsimp only at hrest
      have hty := scalarResolved_bind_ty_eq T IntType.charType true hrest
      rw [hty]
      iintro ⟨%c, %_hv, %hmv, %hniche⟩; subst hmv
      simp only [IntType.charType, val_valid]
      isplitr
      · ipureintro
        have hmod : Int.emod (Int.ofNat c.toNat) (Int.ofNat (2 ^ (4 * 8))) = Int.ofNat c.toNat :=
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr c.toNat_lt)
        simp only [IntType.canRepresent, SpecInt.inBounds, SpecInt.bringInBounds, IntType.U32,
          Size.isZero, Size.fromBytesConst, Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨rfl, ?_⟩
        simpa using hmod.symm
      · ipureintro; exact hniche
    | RawByte =>
      dsimp only at hrest
      have hty := scalarResolved_bind_ty_eq T rawByteTy true hrest
      rw [hty]
      iintro ⟨%b, _, %hmv⟩; subst hmv
      simp only [rawByteTy, val_valid]
      ipureintro; refine ⟨rfl, ?_⟩
      intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
      subst hp; rfl
    | FnDef callee? =>
      dsimp only at hrest
      have hty := scalarResolved_bind_any_ty_eq T MiniRust.Poly.unitTy true hrest (by
        intro r r' hk'
        cases callee? with
        | none =>
          simp only [bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at hk'
          subst hk'; rfl
        | some c =>
          obtain ⟨_, _, h2⟩ := except_bind_ok hk'
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at h2
          subst h2; rfl)
      rw [hty]
      iintro ⟨%_hv, %hmv⟩; subst hmv
      simp only [MiniRust.Poly.unitTy, val_valid, tuple_fields_valid, SpecList.len]
      isplitr
      · ipureintro; rfl
      · exact @BIBase.Entails.rfl (IProp GF) _ _
    | FnPtr _ _ _ _ =>
      dsimp only; iintro ⟨%p, ⟨_, %hmv⟩, Hv⟩; subst hmv; iexact Hv
    | RawPtr _ _ | DynMetadata _ | VTablePtr _ =>
      dsimp only; iintro ⟨%p, ⟨_, %hmv⟩, Hv⟩; subst hmv; iexact Hv
    | Never => dsimp only; iintro %h; cases h
    | PtrMetadata pointee =>
      dsimp only at hrest ⊢
      obtain ⟨mk, _hmk, hrest1⟩ := except_bind_ok hrest
      cases mk with
      | None =>
        dsimp only at hrest1
        have hty := scalarResolved_bind_any_ty_eq T MiniRust.Poly.unitTy true hrest1 (by
          intro r r' hk'
          obtain ⟨_, _, h2⟩ := except_bind_ok hk'
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at h2
          subst h2; rfl)
        rw [hty]
        simp only [MiniRust.Poly.unitTy]
        iintro ⟨%_hv, %hmv⟩; subst hmv
        simp only [val_valid, tuple_fields_valid, SpecList.len]
        isplitr
        · ipureintro; rfl
        · exact @BIBase.Entails.rfl (IProp GF) _ _
      | ElementCount =>
        dsimp only at hrest1
        have hty := scalarResolved_bind_any_ty_eq T (.Int (IntType.usizeTy T)) true hrest1 (by
          intro r r' hk'
          obtain ⟨_, _, h2⟩ := except_bind_ok hk'
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at h2
          subst h2; rfl)
        rw [hty]
        iintro ⟨%n, _, %hmv, %hrep⟩; subst hmv
        unfold val_valid; ipureintro; exact hrep
      | VTablePointer _ =>
        dsimp only at hrest1
        have hty := scalarResolved_bind_any_ty_eq T
          (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) true hrest1 (by
          intro r r' hk'
          obtain ⟨_, _, h2⟩ := except_bind_ok hk'
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at h2
          subst h2; rfl)
        rw [hty]
        iintro ⟨%p, ⟨_, %hmv⟩, Hv⟩; subst hmv; rw [← hty]; iexact Hv
    | Ref mutbl _ =>
      cases mutbl with
      | Mutable =>
        cases v <;> dsimp only
        all_goals first
          | (iintro %h; cases h)
          | (iintro ⟨%p', %hmv, _, Hv⟩; subst hmv; iexact Hv)
      | Immutable => dsimp only; iintro ⟨%ℓ, %p', ⟨_, %hmv⟩, _, Hv⟩; subst hmv; iexact Hv
    | Box _ _ => dsimp only; iintro ⟨%p', %iv, ⟨_, %hmv⟩, Hv⟩; subst hmv; iexact Hv
    | Array elem count =>
      dsimp only at hrest ⊢
      obtain ⟨mCount, _hmCount, hrest1⟩ := except_bind_ok hrest
      by_cases hneg : mCount < 0
      · simp [hneg, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrest1
      · simp only [hneg, ↓reduceIte] at hrest1
        obtain ⟨rElem, helem, hrest2⟩ := except_bind_ok hrest1
        cases hl : Ty.layout? T (rElem.ty.Array mCount) with
        | none => rw [hl] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
        | some lay =>
          rw [hl] at hrest2; dsimp only at hrest2
          cases lay with
          | Sized arrSz _ =>
            dsimp only at hrest2
            by_cases hmax : (!Target.validSize T arrSz) = true
            · simp [hmax, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrest2
            · simp only [hmax, Bool.false_eq_true, ↓reduceIte] at hrest2
              cases hpl : rElem.pointee.layout with
              | Sized _ _ =>
                rw [hpl] at hrest2; dsimp only at hrest2
                cases huc : rElem.pointee.unsafe_cells with
                | Sized _ =>
                  rw [huc] at hrest2
                  simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest2
                  subst hrest2; dsimp only
                  cases v with
                  | array vs =>
                    cases mv with
                    | Tuple mvs =>
                      dsimp only
                      iintro ⟨⟨%hlen1, %hlen2⟩, Hlist⟩
                      have hnn : 0 ≤ mCount := Int.not_lt.mp hneg
                      cases vs with
                      | nil =>
                        cases mvs with
                        | nil =>
                          unfold val_valid
                          isplitr
                          · ipureintro
                            simp only [SpecList.len, Int.ofNat_eq_natCast]; omega
                          · unfold array_elems_valid; itrivial
                        | cons _ _ => simp at hlen2
                      | cons v0 vs' =>
                        have hm0 : (mCount == 0) = false := by
                          simp only [List.length_cons] at hlen1
                          rw [beq_eq_false_iff_ne]
                          omega
                        simp only [hm0, Bool.or_false] at helem
                        have helem_res : TyApp.resolve? T pc κ
                            (TyApp.polyWith nst elem tyApps cArgs trArgs) false 64 = .ok rElem := by
                          rw [TyApp.resolve?_polyWith pc κ, hlist]; dsimp only [bind, Except.bind]
                          rw [htrs]; exact hFuel.up63 helem
                        unfold val_valid
                        isplitr
                        · ipureintro
                          simp only [SpecList.len, Int.ofNat_eq_natCast]; omega
                        · iapply (concretizesList_valid_replicate hFuel κ
                            (TyApp.polyWith nst elem tyApps cArgs trArgs)
                            rElem helem_res aliasFuel (v0 :: vs') mvs hlen2)
                          iexact Hlist
                    | _ => dsimp only; iintro %h; cases h
                  | _ => dsimp only; iintro %h; cases h
                | _ => rw [huc] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
              | _ => rw [hpl] at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
          | _ => dsimp only at hrest2; simp [throw, throwThe, MonadExceptOf.throw] at hrest2
    | Pattern base _ =>
      dsimp only
      cases aliasFuel with
      | zero => dsimp only; iintro %h; cases h
      | succ _ => dsimp only; iintro ⟨_, Hv⟩; iexact Hv
    | TypeVar depth vid =>
      dsimp only at hrest ⊢
      by_cases hd : depth = 0
      · subst hd
        simp only [beq_self_eq_true, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true] at hrest ⊢
        cases harg : tyApps[vid]? with
        | none =>
          have hlen : rTys.length = tyApps.length := TyApp.resolveList?_length pc κ hlist
          have hrn : rTys[vid]? = none :=
            List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp harg; omega)
          rw [hrn] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
        | some a =>
          have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
            have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            rw [TyApp.polyWith_sizeOf]; omega
          cases hgetR : rTys[vid]? with
          | none => rw [hgetR] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
          | some r0 =>
            rw [hgetR] at hrest; dsimp only at hrest
            split at hrest
            · simp [Functor.map, Except.map, throw, throwThe, MonadExceptOf.throw] at hrest
            · rename_i hnotpo
              simp only [Bool.not_false, Bool.and_true, Bool.not_eq_true] at hnotpo
              simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest
              have hr0_ty : r0.ty = rty.ty := by simpa using congrArg ResolvedTy.ty hrest
              rw [← hr0_ty]
              have hatrue := resolveList?_getElem?_some pc κ hlist vid a r0 harg hgetR
              cases ha_false : TyApp.resolve? T pc κ a false 64 with
              | ok rty' =>
                have hatrue' := TyApp.resolve?_allowPo_mono pc κ ha_false
                rw [hatrue] at hatrue'; cases hatrue'
                dsimp only
                exact concretizesApp_valid hFuel κ a ha_false
              | error e =>
                exact concretizesApp_resolve_error_false pc κ v mv aliasFuel a hatrue hnotpo ha_false
      · have hne : (depth == 0) = false := by simp [hd]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        iintro %h; cases h
    | TraitType trId assocId extraTys extraConsts extraTrs =>
      dsimp only
      cases aliasFuel with
      | zero => dsimp only; iintro %h; cases h
      | succ af' =>
        dsimp only
        cases resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
            trId assocId extraTys extraConsts extraTrs nst with
        | none =>
          dsimp only
          split
          · exact concretizesResolvedTy_valid pc rty.ty v mv
          · iintro %h; cases h
        | some a =>
          dsimp only
          iintro ⟨%ha, Ha⟩
          rcases ha with ⟨r_a, ha, hty_eq, _⟩
          rw [← hty_eq]
          iapply (concretizesApp_valid hFuel κ a ha); iexact Ha
    | Adt declId tArgs cArgs' trArgs' =>
      dsimp only
      cases findAdt? pc.bundle declId with
      | error _ => dsimp only; iintro %h; cases h
      | ok adt =>
        cases resolveConstsAndTraits T pc.bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
        | error _ => dsimp only; iintro %h; cases h
        | ok pr =>
          rcases pr with ⟨mConsts63, rTraits63⟩
          dsimp only
          cases hkind : adt.kind with
          | Alias inner =>
            dsimp only
            cases aliasFuel with
            | zero => dsimp only; iintro %h; cases h
            | succ af' =>
              dsimp only
              iintro ⟨%hinner, H⟩
              iapply (concretizesApp_valid hFuel κ _ hinner)
              iexact H
          | Struct _ | Enum _ | Union _ | Opaque =>
            simpa [hkind] using concretizesApp_adt_nonAlias_valid pc sem κ aliasFuel declId adt
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts63
              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits63) rty v mv
              (by intro inner hk; rw [hkind] at hk; cases hk)
    | Slice _ | Str | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
      dsimp only; iintro %h; cases h
  termination_by (aliasFuel, sizeOf v, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      try simp only [LLBCVal.array.sizeOf_spec]
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

  /-- Every `concretizesApp κ t v mv aliasFuel` proof witnesses `val_valid T pc.env mv rty.ty`
      whenever `t` resolves to `rty` (under `BundleFuelStable`). -/
  theorem concretizesApp_valid {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (hFuel : BundleFuelStable T pc.bundle)
      (κ : InstCtx T GF pc sem)
      (t : TyApp) {rty : ResolvedTy} {v : LLBCVal} {mv : MrValue} {aliasFuel : Nat}
      (hres : TyApp.resolve? T pc κ t false 64 = .ok rty) :
      concretizesApp κ t v mv aliasFuel ⊢@{IProp GF} val_valid T pc.env mv rty.ty := by
    match t with
    | .base i =>
      unfold TyApp.resolve? at hres
      cases hget : κ.tyArgs[i]? with
      | none => rw [hget] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
      | some I =>
        rw [hget] at hres; dsimp only at hres
        split at hres
        · simp [throw, throwThe, MonadExceptOf.throw] at hres
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres
          subst hres
          unfold concretizesApp; rw [hget]
          exact I.concretizes_valid v mv
    | .assoc c a =>
      unfold TyApp.resolve? at hres
      cases hget : κ.traitArgs[c]?.bind (·.assocSem a) with
      | none => rw [hget] at hres; simp [throw, throwThe, MonadExceptOf.throw] at hres
      | some I =>
        rw [hget] at hres; dsimp only at hres
        split at hres
        · simp [throw, throwThe, MonadExceptOf.throw] at hres
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hres
          subst hres
          unfold concretizesApp; rw [hget]
          exact I.concretizes_valid v mv
    | .poly id tyApps cArgs trArgs =>
      rw [concretizesApp_poly]
      exact concretizesPolyApp_valid hFuel κ true id tyApps cArgs trArgs hres
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [concretizesApp_polyNoTrees]
      exact concretizesPolyApp_valid hFuel κ false id tyApps cArgs trArgs hres
  termination_by (aliasFuel, sizeOf v, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  private theorem concretizesList_valid_replicate {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      {pc : ProgCtx T} {sem : SemCtx T GF pc}
      (hFuel : BundleFuelStable T pc.bundle)
      (κ : InstCtx T GF pc sem) (elemApp : TyApp) (rElem : ResolvedTy)
      (helem : TyApp.resolve? T pc κ elemApp false 64 = .ok rElem)
      (aliasFuel : Nat) :
      ∀ (vs : List LLBCVal) (mvs : List MrValue), mvs.length = vs.length →
        concretizesList κ aliasFuel (List.replicate vs.length elemApp) vs mvs ⊢@{IProp GF}
          array_elems_valid T pc.env rElem.ty mvs
    | [], mvs, hlen => by
      cases mvs with
      | nil => unfold concretizesList array_elems_valid; exact @BIBase.Entails.rfl (IProp GF) _ _
      | cons _ _ => simp at hlen
    | v :: vs', mvs, hlen => by
      cases mvs with
      | nil => simp at hlen
      | cons mv mvs' =>
        simp only [List.length_cons] at hlen
        simp only [List.length_cons, List.replicate_succ, concretizesList, array_elems_valid]
        iintro ⟨H0, Hrest⟩
        isplitl [H0]
        · iapply concretizesApp_valid hFuel κ elemApp helem; iexact H0
        · iapply concretizesList_valid_replicate hFuel κ elemApp rElem helem aliasFuel vs' mvs' (by omega)
          iexact Hrest
  termination_by vs _ _ => (aliasFuel, sizeOf vs, 0, 0)
  decreasing_by
    all_goals
      apply Prod.Lex.right; apply Prod.Lex.left; simp_wf; omega
end

theorem concretizesPoly_valid {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc}
    (hFuel : BundleFuelStable T pc.bundle)
    (κ : InstCtx T GF pc sem)
    {pty : PolyTyId} {rty : ResolvedTy} {v : LLBCVal} {mv : MrValue}
    (hres : κ.resolvePoly? pty false 64 = .ok rty) :
    concretizesPoly κ pty v mv ⊢@{IProp GF} val_valid T pc.env mv rty.ty := by
  unfold concretizesPoly
  apply concretizesApp_valid hFuel κ (TyApp.ofPoly κ pty)
  rw [TyApp.resolve?_ofPoly pc κ pty false 64]
  exact hres

/-! ### 0-Step Substitution Transport (`concretizesApp_subst`) -/

private theorem inBounds_map_poly {xs : List PolyTyId} {ts : List TyApp} {cs : List Int}
    {trs : List (TraitArg TyApp)} {nt nb : Nat}
    (hbd : ∀ t ∈ ts, t.inBounds nt nb = true)
    (hbdTr : ∀ tr ∈ trs, TyApp.inBounds.inBoundsTraitArg nt nb tr = true) :
    ∀ x ∈ xs.map (fun tid => TyApp.poly tid ts cs trs), x.inBounds nt nb = true := by
  intro x hx
  simp only [List.mem_map] at hx
  rcases hx with ⟨tid, _, rfl⟩
  rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  exact ⟨hbd, hbdTr⟩

private theorem subst_map_poly (tySub : List TyApp) (cSub : List Int)
    (trSub : List (TraitArg TyApp)) (assocSub : Nat → Nat → Option TyApp)
    (xs : List PolyTyId) (ts : List TyApp) (cs : List Int) (trs : List (TraitArg TyApp)) :
    (xs.map (fun tid => TyApp.poly tid ts cs trs)).map (TyApp.subst tySub cSub trSub assocSub) =
      xs.map (fun tid => TyApp.poly tid (ts.map (TyApp.subst tySub cSub trSub assocSub)) cs
        (trs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))) := by
  simp only [List.map_map, Function.comp_def, TyApp.subst_poly]

private theorem bi_equiv_rfl {PROP : Type} [BI PROP] (P : PROP) : P ⊣⊢ P :=
  Iris.BI.equiv_iff.mp rfl

private theorem htyConcr_mono {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} {κ_caller κ_callee : InstCtx T GF pc sem}
    {tySub : List TyApp} {kArg m n : Nat} (hle : m ≤ n)
    (h : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
      (af : Nat), kArg ≤ af → af ≤ n → κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af)) :
    ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
      (af : Nat), kArg ≤ af → af ≤ m → κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af) :=
  fun i I a v mv af hlo hhi => h i I a v mv af hlo (Nat.le_trans hhi hle)

private theorem hassocConcr_mono {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} {κ_caller κ_callee : InstCtx T GF pc sem}
    {trSub : List (TraitArg TyApp)} {assocSub : Nat → Nat → Option TyApp}
    {kArg m n : Nat} (hle : m ≤ n)
    (h : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a => ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), kArg ≤ af → af ≤ n →
            (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True) :
    ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a => ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), kArg ≤ af → af ≤ m →
            (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True := by
  intro c aid hc; cases ha : assocSub c aid with
  | none => have hs := h c aid hc; rw [ha] at hs; exact hs
  | some a =>
    have hs := h c aid hc; rw [ha] at hs; obtain ⟨I, hI, heqv⟩ := hs
    exact ⟨I, hI, fun v mv af hlo hhi => heqv v mv af hlo (Nat.le_trans hhi hle)⟩

private theorem htrAssoc_mono {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} {κ_caller κ_callee : InstCtx T GF pc sem}
    {trSub : List (TraitArg TyApp)} {assocSub : Nat → Nat → Option TyApp}
    {kArg m n : Nat} (hle : m ≤ n)
    (h : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ n →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match Option.map ResolvedTy.nominalKey tys[0]? with
                  | some (NominalTyKey.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee)) :
    ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ m →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match Option.map ResolvedTy.nominalKey tys[0]? with
                  | some (NominalTyKey.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) := by
  intro c ta aid hc hta
  have h1 := h c ta aid hc hta
  cases ta with
  | clause _ => exact h1
  | concrete r assocTys =>
    dsimp only at h1 ⊢
    cases hm : (assocTys.find? (·.1 == aid)).map (·.2) with
    | none => simp only [hm] at h1 ⊢; exact h1
    | some a =>
      simp only [hm] at h1 ⊢
      exact ⟨h1.1, h1.2.1, fun nst v mv af hlo hhi => h1.2.2 nst v mv af hlo (Nat.le_trans hhi hle)⟩

theorem resolvePoly?_traitType_clause_inv {T : Type} [Target T] (bundle : PolyBundle)
    {rTys : List ResolvedTy} {cArgs : List Int} {rTrs : List ResolvedTraitRef}
    {id : PolyTyId} {trId : TraitRefId} {assocId c traitId : Nat}
    {r : ResolvedTraitRef} {rty : ResolvedTy}
    (hpty : getPolyTy? bundle id = .ok (.TraitType trId assocId [] [] []))
    (hdef : getTraitRefDef? bundle trId = .ok (.Clause 0 c traitId))
    (hrTr : rTrs[c]? = some r)
    (hpoly : MiniRust.Poly.resolvePoly? T bundle
      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false 64 = .ok rty) :
    (∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
       (assocs.find? (·.1 == assocId)).map (·.2) = some r0 ∧
       r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
    (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
       60 ≤ fuel ∧
       r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
       (let (effAssocs, effTraitArgs) := match Option.map ResolvedTy.nominalKey tys[0]? with
         | some (NominalTyKey.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
           (if dynAssocs.isEmpty then nAssocs else dynAssocs,
            if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
         | _ => (dynAssocs, assocArgKeys)
        lookupDynAssocKey? effAssocs effTraitArgs tid assocId superPath nonSelfArgKey? = some valKey) ∧
       resolveNominalTyKey? T bundle valKey fuel true = some r0 ∧
       r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
    (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
       60 ≤ fuel ∧
       r = .Impl implId implTys implConsts implTrs ∧
       findTraitImpl? bundle implId = .ok timpl ∧
       timpl.types.find? (·.1 == assocId) = some (assocId, assocPolyTy) ∧
       MiniRust.Poly.resolvePoly? T bundle
         { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
         assocPolyTy false fuel = .ok r0 ∧
       r0.ty = rty.ty ∧ r0.pointee = rty.pointee) := by
  suffices hgen : ∀ (f0 : Nat), 60 ≤ f0 + 1 →
      MiniRust.Poly.resolvePoly? T bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false (f0 + 2) = .ok rty →
      (∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
         (assocs.find? (·.1 == assocId)).map (·.2) = some r0 ∧
         r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
      (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
         60 ≤ fuel ∧
         r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
         (let (effAssocs, effTraitArgs) := match Option.map ResolvedTy.nominalKey tys[0]? with
           | some (NominalTyKey.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
             (if dynAssocs.isEmpty then nAssocs else dynAssocs,
              if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
           | _ => (dynAssocs, assocArgKeys)
          lookupDynAssocKey? effAssocs effTraitArgs tid assocId superPath nonSelfArgKey? = some valKey) ∧
         resolveNominalTyKey? T bundle valKey fuel true = some r0 ∧
         r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
      (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
         60 ≤ fuel ∧
         r = .Impl implId implTys implConsts implTrs ∧
         findTraitImpl? bundle implId = .ok timpl ∧
         timpl.types.find? (·.1 == assocId) = some (assocId, assocPolyTy) ∧
         MiniRust.Poly.resolvePoly? T bundle
           { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
           assocPolyTy false fuel = .ok r0 ∧
         r0.ty = rty.ty ∧ r0.pointee = rty.pointee) from hgen 62 (by omega) hpoly
  clear hpoly
  intro f0 hf0 hpoly
  unfold MiniRust.Poly.resolvePoly? at hpoly
  rw [hpty] at hpoly
  dsimp only [bind, Except.bind] at hpoly
  have href : resolveTraitRef? T bundle { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } trId (f0 + 1) = .ok r := by
    unfold resolveTraitRef?; dsimp only [bind, Except.bind]
    rw [hdef]; dsimp only [bind, Except.bind]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hrTr, Pure.pure, Except.pure]
  rw [href] at hpoly; dsimp only at hpoly
  cases r with
  | Builtin tid assocs isCC =>
    dsimp only at hpoly
    cases hf : assocs.find? (fun p => p.1 == assocId) with
    | none => rw [hf] at hpoly; simp [throw, throwThe, MonadExceptOf.throw] at hpoly
    | some p =>
      rw [hf] at hpoly; dsimp only at hpoly
      split at hpoly
      · simp [throw, throwThe, MonadExceptOf.throw] at hpoly
      · rename_i hpo
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hpoly
        subst hpoly
        left; exact ⟨tid, assocs, isCC, p.2, rfl, by simp [hf], by simpa using hpo, rfl, rfl⟩
  | Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? =>
    dsimp only at hpoly
    have hclose : ∀ (effA : List (Nat × Nat × List Nat × Option NominalTyKey))
        (effT : List (Option DynTraitArgKey)),
        (match lookupDynAssocKey? effA effT tid assocId superPath nonSelfArgKey? with
         | some valKey =>
           match resolveNominalTyKey? T bundle valKey (f0 + 1) true with
           | some r0 =>
             if r0.isPointeeOnly && !false then
               (throw s!"pointee-only associated type {assocId} on Dyn TraitRef {tid} cannot be used by value" : Except String ResolvedTy)
             else pure r0
           | none =>
             throw s!"cannot resolve TraitType (assoc #{assocId}) on Dyn TraitRef {tid} (key={repr valKey})"
         | none =>
           throw s!"cannot resolve TraitType (assoc #{assocId}) on non-concrete TraitRef {repr (ResolvedTraitRef.Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey?)}") = Except.ok rty →
        ∃ valKey r0,
          lookupDynAssocKey? effA effT tid assocId superPath nonSelfArgKey? = some valKey ∧
          resolveNominalTyKey? T bundle valKey (f0 + 1) true = some r0 ∧
          r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee := by
      intro effA effT hok
      cases hlk : lookupDynAssocKey? effA effT tid assocId superPath nonSelfArgKey? with
      | none => rw [hlk] at hok; simp [throw, throwThe, MonadExceptOf.throw] at hok
      | some valKey =>
        rw [hlk] at hok; dsimp only at hok
        cases hrn : resolveNominalTyKey? T bundle valKey (f0 + 1) true with
        | none => rw [hrn] at hok; simp [throw, throwThe, MonadExceptOf.throw] at hok
        | some r0 =>
          rw [hrn] at hok; dsimp only at hok
          split at hok
          · simp [throw, throwThe, MonadExceptOf.throw] at hok
          · rename_i hpo
            simp only [Pure.pure, Except.pure, Except.ok.injEq] at hok
            subst hok
            exact ⟨valKey, r0, rfl, hrn, by simpa using hpo, rfl, rfl⟩
    obtain ⟨valKey, r0, hlk, hrn, hpo, hty, hpt⟩ := hclose _ _ hpoly
    right; left
    refine ⟨tid, tys, cs, dynAssocs, assocDestructs, superPath, assocArgKeys, nonSelfArgKey?,
      valKey, f0 + 1, r0, hf0, rfl, ?_, hrn, hpo, hty, hpt⟩
    cases h0 : tys[0]? with
    | none => simpa [h0] using hlk
    | some d0 =>
      cases hnk : d0.nominalKey <;> simpa [h0, hnk] using hlk
  | Impl implId implTys implConsts implTrs =>
    dsimp only at hpoly
    obtain ⟨timpl, hti, hrest⟩ := except_bind_ok hpoly
    cases hf : timpl.types.find? (fun p => p.1 == assocId) with
    | none => rw [hf] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
    | some p =>
      rw [hf] at hrest
      have hpeq : p.1 = assocId := by
        have haux : ∀ (xs : List (Nat × PolyTyId)),
            xs.find? (fun p => p.1 == assocId) = some p → p.1 = assocId := by
          intro xs
          induction xs with
          | nil => intro h; cases h
          | cons x xs ih =>
            intro h
            simp only [List.find?_cons] at h
            cases hx : (x.1 == assocId)
            · simp only [hx] at h; exact ih h
            · simp only [hx] at h; cases h; exact beq_iff_eq.mp hx
        exact haux timpl.types hf
      have hp : p = (assocId, p.2) := Prod.ext hpeq rfl
      rw [hp] at hf
      rw [List.forIn_nil, List.forIn_nil, List.forIn_nil] at hrest
      dsimp only [Pure.pure, Except.pure] at hrest
      rw [List.append_nil, List.append_nil, List.append_nil] at hrest
      right; right
      exact ⟨implId, implTys, implConsts, implTrs, timpl, p.2, f0 + 1, rty,
        hf0, rfl, hti, hf, hrest, rfl, rfl⟩
  | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ =>
    simp [throw, throwThe, MonadExceptOf.throw] at hpoly

private theorem has_resolve_eq_iff_toOption {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} {κ₁ κ₂ : InstCtx T GF pc sem}
    {t₁ t₂ : TyApp} {ty : Ty} {po : PointeeInfo}
    (h : (TyApp.resolve? T pc κ₁ t₁ false 64).toOption.map (fun r => (r.ty, r.pointee)) =
         (TyApp.resolve? T pc κ₂ t₂ false 64).toOption.map (fun r => (r.ty, r.pointee))) :
    (∃ r_a, TyApp.resolve? T pc κ₁ t₁ false 64 = .ok r_a ∧ r_a.ty = ty ∧ r_a.pointee = po) ↔
    (∃ r_a, TyApp.resolve? T pc κ₂ t₂ false 64 = .ok r_a ∧ r_a.ty = ty ∧ r_a.pointee = po) := by
  cases h1 : TyApp.resolve? T pc κ₁ t₁ false 64 <;>
  cases h2 : TyApp.resolve? T pc κ₂ t₂ false 64 <;>
  simp only [h1, h2, Except.toOption, Option.map_none, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at h
  · constructor <;> rintro ⟨_, hx, _⟩ <;> cases hx
  · cases h
  · cases h
  · constructor <;> rintro ⟨_, hx, hty, hpo⟩ <;> simp only [Except.ok.injEq] at hx <;> subst hx
    · exact ⟨_, rfl, by rw [← h.1, hty], by rw [← h.2, hpo]⟩
    · exact ⟨_, rfl, by rw [h.1, hty], by rw [h.2, hpo]⟩

private theorem concretizesPolyApp_subst_traitType {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp)
    (aliasFuel kCallee kArg structFuel : Nat)
    (hk : kCallee + kArg ≤ aliasFuel)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none else some I.resolvedTy)
    (htyConcr : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
      (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) = κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocConcr : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
            (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) = κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) = κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ max aliasFuel 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match Option.map ResolvedTy.nominalKey tys[0]? with
                  | some (NominalTyKey.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧ r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (v : LLBCVal) (mv : MrValue)
    (hbd : (∀ x ∈ tyApps, x.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg κ_callee.tyArgs.length κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered trSub assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg trSub assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : TyApp.aliasDepthLe pc.bundle (.poly id tyApps cArgs trArgs) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hres2 : TyApp.resolve? T pc κ_caller (TyApp.polyWith nst id
        (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))) false 64 = .ok rty)
    (hlist : TyApp.resolveList? T pc κ_callee tyApps true 64 = .ok rTys)
    (hlist2 : TyApp.resolveList? T pc κ_caller (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ_callee trArgs = .ok rTrs)
    (htrs2 : TyApp.resolveTraitArgs? T pc κ_caller
        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) = .ok rTrs)
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId}
    (hpty : getPolyTy? pc.bundle id = .ok (.TraitType trId assocId extraTys extraConsts extraTrs))
    (ihApp : ∀ (af' kC' : Nat), af' < aliasFuel → kC' + kArg ≤ af' →
      ∀ (_htyC : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
          (af : Nat), kArg ≤ af → af ≤ max af' 64 →
          κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
          (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
        (_hasC : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
          match assocSub c aid with
          | some a =>
            ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
              (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), kArg ≤ af → af ≤ max af' 64 →
                (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
          | none =>
            match trSub[c]? with
            | some (.clause c') =>
              κ_callee.traitArgs[c]?.bind (·.assocSem aid) = κ_caller.traitArgs[c']?.bind (·.assocSem aid)
            | _ => True)
        (_htrA : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
          c < κ_callee.traitArgs.length → trSub[c]? = some ta →
          match ta with
          | .clause c' =>
            (assocSub c aid = some (.assoc c' aid)) ∨
            (assocSub c aid = none ∧
              κ_callee.traitArgs[c]?.bind (·.assocSem aid) = κ_caller.traitArgs[c']?.bind (·.assocSem aid))
          | .concrete r assocTys =>
            match (assocTys.find? (·.1 == aid)).map (·.2) with
            | some a =>
              assocSub c aid = some a ∧
              (∀ (nst : Bool),
                (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
                  (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
              (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
                kArg ≤ af → af ≤ max af' 64 →
                (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
                 concretizesApp κ_caller a v mv af))
            | none =>
              (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
                TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
                ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
                  | some I => I.concretizes v mv
                  | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
                 (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
                  else iprop(⌜False⌝)))) ∧
              (∀ (rty : ResolvedTy),
                isPureScalarTy rty.ty = true →
                ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                    (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                    r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
                 (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                    60 ≤ fuel ∧
                    r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                    (let (effAssocs, effTraitArgs) := match Option.map ResolvedTy.nominalKey tys[0]? with
                      | some (NominalTyKey.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                        (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                         if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                      | _ => (dynAssocs, assocArgKeys)
                     lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                    resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                    r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
                 (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                    60 ≤ fuel ∧ r = .Impl implId implTys implConsts implTrs ∧
                    findTraitImpl? pc.bundle implId = .ok timpl ∧
                    timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                    MiniRust.Poly.resolvePoly? T pc.bundle
                      { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                      assocPolyTy false fuel = .ok r0 ∧
                    r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
                ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
                  r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
        (t : TyApp) (v' : LLBCVal) (mv' : MrValue),
        t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true →
        t.AssocCovered trSub assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.aliasDepthLe pc.bundle t kC' (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true →
        concretizesApp κ_callee t v' mv' af' ⊣⊢@{IProp GF}
          concretizesApp κ_caller (t.subst tySub cSub trSub assocSub) v' mv' af') :
    concretizesPolyApp κ_callee nst id tyApps cArgs trArgs v mv aliasFuel ⊣⊢@{IProp GF}
      concretizesPolyApp κ_caller nst id
        (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) v mv aliasFuel := by
  unfold concretizesPolyApp
  rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty]
  dsimp only
  cases hkC : kCallee with
  | zero =>
    unfold TyApp.aliasDepthLe at hdepth
    rw [hpty, hkC] at hdepth; cases hdepth
  | succ kCallee' =>
    unfold TyApp.aliasDepthLe at hdepth
    rw [hpty, hkC] at hdepth; dsimp only at hdepth
    cases aliasFuel with
    | zero => omega
    | succ af' =>
      dsimp only
      have hle1 : max af' 64 ≤ max (af' + 1) 64 := by omega
      have hsub' := htyConcr_mono hle1 htyConcr
      have hassoc' := hassocConcr_mono hle1 hassocConcr
      have htrA' := htrAssoc_mono hle1 htrAssoc
      unfold resolveTraitTypeApp?
      cases hdef : getTraitRefDef? pc.bundle trId with
      | error _ => dsimp only; exact bi_equiv_rfl _
      | ok trd =>
        cases trd with
        | Clause depth c traitId =>
          dsimp only
          by_cases hcond :
              (depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty) = true
          · simp only [hcond, ↓reduceIte, List.getElem?_map]
            rw [hdef] at hdepth; dsimp only at hdepth; simp only [hcond, ↓reduceIte] at hdepth
            cases hta : trArgs[c]? with
            | none => exact bi_equiv_rfl _
            | some ta =>
              rw [hta] at hdepth
              cases ta with
              | clause c' =>
                have hc' : c' < κ_callee.traitArgs.length := by
                  simpa [TyApp.inBoundsTraitArg_clause] using
                    hbd.2 (.clause c') (List.mem_of_getElem? hta)
                have hgetTr : trSub[c']? = some trSub[c'] := List.getElem?_eq_getElem (by omega)
                have htaSpec := htrAssoc c' trSub[c'] assocId hc' hgetTr
                rw [Option.map_some, TyApp.substTraitArg_clause, hgetTr, Option.getD_some]
                cases hsubc : trSub[c'] with
                | clause c'' =>
                  rw [hsubc] at htaSpec; dsimp only
                  have haCov : TyApp.AssocCovered trSub assocSub (.assoc c' assocId) := by
                    rw [TyApp.assocCovered_assoc]
                    rcases htaSpec with haEq | ⟨_, _⟩
                    · left; simp [haEq]
                    · right; exact ⟨c'', by simp [hgetTr, hsubc]⟩
                  have hresA := TyApp.resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
                    htyLen hty htrLen htr hassoc (.assoc c' assocId) false
                    (by simpa [TyApp.inBounds] using hc') haCov
                  have hsubA : (.assoc c' assocId : TyApp).subst tySub cSub trSub assocSub =
                      .assoc c'' assocId := by
                    rcases htaSpec with haEq | ⟨haNone, _⟩
                    · simp [TyApp.subst, haEq]
                    · simp [TyApp.subst, haNone, hgetTr, hsubc]
                  rw [hsubA] at hresA
                  have ihA := ihApp af' kCallee' (by omega) (by omega)
                    hsub' hassoc' htrA'
                    (.assoc c' assocId) v mv (by simpa [TyApp.inBounds] using hc') haCov trivial
                    (TyApp.aliasDepthLe_assoc _ _ _ _ _ _)
                  rw [hsubA] at ihA
                  have hpureEq :
                      (∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c' assocId) false 64 = .ok r_a ∧
                        r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                      (∃ r_a, TyApp.resolve? T pc κ_caller (.assoc c'' assocId) false 64 = .ok r_a ∧
                        r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                    propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                  rw [hpureEq]
                  exact Iris.BI.sep_congr (bi_equiv_rfl _) ihA
                | concrete r assocTys' =>
                  rw [hsubc] at htaSpec; dsimp only at htaSpec ⊢
                  cases hf2 : assocTys'.find? (·.1 == assocId) with
                  | some p2 =>
                    simp only [hf2, Option.map_some] at htaSpec ⊢
                    have haCov : TyApp.AssocCovered trSub assocSub (.assoc c' assocId) := by
                      rw [TyApp.assocCovered_assoc]; left; simp [htaSpec.1]
                    have hresA := TyApp.resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
                      htyLen hty htrLen htr hassoc (.assoc c' assocId) false
                      (by simpa [TyApp.inBounds] using hc') haCov
                    have hsubA : (.assoc c' assocId : TyApp).subst tySub cSub trSub assocSub = p2.2 := by
                      simp [TyApp.subst, htaSpec.1]
                    rw [hsubA] at hresA
                    have hresNst := has_resolve_eq_iff_toOption (pc := pc) (κ₁ := κ_callee)
                      (κ₂ := κ_caller) (t₁ := .assoc c' assocId) (t₂ := p2.2.withNst nst) (ty := rty.ty)
                      (po := rty.pointee) (by
                        have hw := htaSpec.2.1 nst
                        calc (TyApp.resolve? T pc κ_callee (.assoc c' assocId) false 64).toOption.map
                               (fun r => (r.ty, r.pointee))
                            = (TyApp.resolve? T pc κ_caller p2.2 false 64).toOption.map
                               (fun r => (r.ty, r.pointee)) := congrArg (Option.map _) hresA
                          _ = (TyApp.resolve? T pc κ_caller (p2.2.withNst nst) false 64).toOption.map
                               (fun r => (r.ty, r.pointee)) := hw.symm)
                    have ihA := ihApp af' kCallee' (by omega) (by omega)
                      hsub' hassoc' htrA'
                      (.assoc c' assocId) v mv (by simpa [TyApp.inBounds] using hc') haCov trivial
                      (TyApp.aliasDepthLe_assoc _ _ _ _ _ _)
                    rw [hsubA] at ihA
                    have hnstConcr := htaSpec.2.2 nst v mv af' (by omega) (by omega)
                    rw [propext hresNst]
                    refine Iris.BI.sep_congr (bi_equiv_rfl _) ?_
                    exact ihA.trans hnstConcr.symm
                  | none =>
                    simp only [hf2, Option.map_none] at htaSpec ⊢
                    refine ⟨?_, ?_⟩
                    · cases hsem : κ_callee.traitArgs[c']?.bind (·.assocSem assocId) with
                      | none =>
                        unfold concretizesApp; rw [hsem]; dsimp only
                        iintro ⟨%ha, %hfalse⟩
                        cases hfalse
                      | some I =>
                        unfold concretizesApp; rw [hsem]; dsimp only
                        iintro ⟨%ha, Hc⟩
                        rcases ha with ⟨r_a, ha, hty_eq, _⟩
                        have h1 := (htaSpec.1 r_a v mv ha).1
                        rw [hsem, hty_eq] at h1
                        iapply h1; iexact Hc
                    · by_cases hps : isPureScalarTy rty.ty = true
                      · simp only [hps, ↓reduceIte]
                        have hnd : depth = 0 := by
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1.1
                        have hex1 : extraTys = [] := by
                          cases extraTys with
                          | nil => rfl
                          | cons _ _ => simp at hcond
                        have hex2 : extraConsts = [] := by
                          cases extraConsts with
                          | nil => rfl
                          | cons _ _ => simp at hcond
                        have hex3 : extraTrs = [] := by
                          cases extraTrs with
                          | nil => rfl
                          | cons _ _ => simp at hcond
                        subst hnd hex1 hex2 hex3
                        have hresPoly : MiniRust.Poly.resolvePoly? T pc.bundle
                            { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                            id false 64 = .ok rty := by
                          have hrp := hres
                          rw [TyApp.resolve?_polyWith pc κ_callee] at hrp
                          obtain ⟨rTys', hlist', hrest0⟩ := except_bind_ok hrp
                          obtain ⟨rTrs', htrs', hpoly'⟩ := except_bind_ok hrest0
                          rw [hlist] at hlist'; cases hlist'
                          rw [htrs] at htrs'; cases htrs'
                          exact hpoly'
                        have htrC : rTrs[c]? = some r := by
                          have hta_res : TraitArg.resolve? κ_callee (.clause c') = .ok r := by
                            unfold TraitArg.resolve?
                            have hsk : κ_callee.traitArgs[c']? = some κ_callee.traitArgs[c'] :=
                              List.getElem?_eq_getElem hc'
                            have htrSpec := htr c' κ_callee.traitArgs[c'] (.concrete r assocTys') hsk
                              (by rw [hgetTr, hsubc])
                            unfold TraitArg.resolve? at htrSpec
                            simp only [Pure.pure, Except.pure, Except.ok.injEq] at htrSpec
                            simp [hsk, Pure.pure, Except.pure, htrSpec]
                          have hgetRes : ∀ (xs : List (TraitArg TyApp)) (rs : List ResolvedTraitRef) (idx : Nat) (ta0 : TraitArg TyApp) (r0 : ResolvedTraitRef),
                              TyApp.resolveTraitArgs? T pc κ_callee xs = .ok rs →
                              xs[idx]? = some ta0 → TraitArg.resolve? κ_callee ta0 = .ok r0 →
                              rs[idx]? = some r0 := by
                            intro xs
                            induction xs with
                            | nil => intro rs idx _ _ _ hx _; cases hx
                            | cons x xs ih =>
                              intro rs idx ta0 r0 hx hidx hres0
                              unfold TyApp.resolveTraitArgs? at hx
                              obtain ⟨r1, hr1, hr2⟩ := except_bind_ok hx
                              obtain ⟨rs1, hrs1, hr3⟩ := except_bind_ok hr2
                              simp only [Pure.pure, Except.pure, Except.ok.injEq] at hr3; subst hr3
                              cases idx with
                              | zero =>
                                simp only [List.getElem?_cons_zero, Option.some.injEq] at hidx; subst hidx
                                rw [hr1] at hres0; cases hres0; rfl
                              | succ idx' => exact ih rs1 idx' ta0 r0 hrs1 hidx hres0
                          exact hgetRes trArgs rTrs c (.clause c') r htrs hta hta_res
                        have hinv := resolvePoly?_traitType_clause_inv pc.bundle hpty hdef htrC hresPoly
                        obtain ⟨r_a, ha, hty_eq, hpt_eq⟩ := htaSpec.2 rty hps hinv
                        have h1 := (htaSpec.1 r_a v mv ha).2
                        have hps0 : isPureScalarTy r_a.ty = true := by rw [hty_eq]; exact hps
                        simp only [hps0, ↓reduceIte] at h1
                        rw [hty_eq] at h1
                        iintro Hrhs
                        isplitr
                        · ipureintro; exact ⟨r_a, ha, hty_eq, hpt_eq⟩
                        · unfold concretizesApp
                          iapply h1
                          iexact Hrhs
                      · have hpf : isPureScalarTy rty.ty = false := Bool.eq_false_iff.mpr hps
                        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
                        iintro %h; cases h
              | concrete r assocTys =>
                simp only [Option.map_some, TyApp.substTraitArg_concrete]
                have hfind : ∀ (xs : List (Nat × TyApp)),
                    (xs.map (fun (aid, a) => (aid, TyApp.subst tySub cSub trSub assocSub a))).find? (·.1 == assocId) =
                    (xs.find? (·.1 == assocId)).map (fun (aid, a) => (aid, TyApp.subst tySub cSub trSub assocSub a)) := by
                  intro xs; induction xs with
                  | nil => rfl
                  | cons p rest ih =>
                    rcases p with ⟨aid, a⟩; simp only [List.map_cons, List.find?_cons]
                    cases (aid == assocId); exact ih; rfl
                rw [hfind assocTys]
                cases hf : assocTys.find? (·.1 == assocId) with
                | none => simp only [Option.map_none]; exact bi_equiv_rfl _
                | some p =>
                  rcases p with ⟨aid0, a0⟩
                  simp only [Option.map_some, hf] at hdepth ⊢
                  have hc := hconc.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                  rw [TyApp.concreteAssocsPolyRootTraitArg_concrete] at hc
                  obtain ⟨⟨id0, ts0, cs0, trs0, hp0 | hp0⟩, hcRoot⟩ :=
                    hc (aid0, a0) (List.mem_of_find?_eq_some hf)
                  · have hp0' : a0 = TyApp.poly id0 ts0 cs0 trs0 := hp0
                    have hsubNst : (a0.withNst nst).subst tySub cSub trSub assocSub =
                        (a0.subst tySub cSub trSub assocSub).withNst nst := by
                      rw [hp0']; cases nst <;> simp
                    have hcov0 := hcov.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                    rw [TyApp.assocCoveredTraitArg_concrete] at hcov0
                    have haCov0 : TyApp.AssocCovered trSub assocSub (a0.withNst nst) := by
                      rw [TyApp.assocCovered_withNst]
                      exact hcov0 (aid0, a0) (List.mem_of_find?_eq_some hf)
                    have haBd0 : (a0.withNst nst).inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true := by
                      have hbc := hbd.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                      rw [TyApp.inBoundsTraitArg_concrete, List.all_eq_true] at hbc
                      rw [TyApp.inBounds_withNst]
                      exact hbc (aid0, a0) (List.mem_of_find?_eq_some hf)
                    have hresA := TyApp.resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
                      htyLen hty htrLen htr hassoc (a0.withNst nst) false haBd0 haCov0
                    have ihA := ihApp af' kCallee' (by omega) (by omega)
                      hsub' hassoc' htrA'
                      (a0.withNst nst) v mv haBd0 haCov0
                      (by rw [TyApp.concreteAssocsPolyRoot_withNst]; exact hcRoot)
                      (by rw [TyApp.aliasDepthLe_withNst]; exact hdepth)
                    rw [hsubNst] at hresA ihA
                    have hpureEq :
                        (∃ r_a, TyApp.resolve? T pc κ_callee (a0.withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                        (∃ r_a, TyApp.resolve? T pc κ_caller
                          ((a0.subst tySub cSub trSub assocSub).withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                      propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                    rw [hpureEq]
                    exact Iris.BI.sep_congr (bi_equiv_rfl _) ihA
                  · have hp0' : a0 = TyApp.polyNoTrees id0 ts0 cs0 trs0 := hp0
                    have hsubNst : (a0.withNst nst).subst tySub cSub trSub assocSub =
                        (a0.subst tySub cSub trSub assocSub).withNst nst := by
                      rw [hp0']; cases nst <;> simp
                    have hcov0 := hcov.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                    rw [TyApp.assocCoveredTraitArg_concrete] at hcov0
                    have haCov0 : TyApp.AssocCovered trSub assocSub (a0.withNst nst) := by
                      rw [TyApp.assocCovered_withNst]
                      exact hcov0 (aid0, a0) (List.mem_of_find?_eq_some hf)
                    have haBd0 : (a0.withNst nst).inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true := by
                      have hbc := hbd.2 (.concrete r assocTys) (List.mem_of_getElem? hta)
                      rw [TyApp.inBoundsTraitArg_concrete, List.all_eq_true] at hbc
                      rw [TyApp.inBounds_withNst]
                      exact hbc (aid0, a0) (List.mem_of_find?_eq_some hf)
                    have hresA := TyApp.resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
                      htyLen hty htrLen htr hassoc (a0.withNst nst) false haBd0 haCov0
                    have ihA := ihApp af' kCallee' (by omega) (by omega)
                      hsub' hassoc' htrA'
                      (a0.withNst nst) v mv haBd0 haCov0
                      (by rw [TyApp.concreteAssocsPolyRoot_withNst]; exact hcRoot)
                      (by rw [TyApp.aliasDepthLe_withNst]; exact hdepth)
                    rw [hsubNst] at hresA ihA
                    have hpureEq :
                        (∃ r_a, TyApp.resolve? T pc κ_callee (a0.withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                        (∃ r_a, TyApp.resolve? T pc κ_caller
                          ((a0.subst tySub cSub trSub assocSub).withNst nst) false 64 = .ok r_a ∧
                          r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                      propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                    rw [hpureEq]
                    exact Iris.BI.sep_congr (bi_equiv_rfl _) ihA
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
            exact bi_equiv_rfl _
        | TraitImpl implId _ tArgs cArgs' trArgs' =>
          dsimp only
          rw [hdef] at hdepth; dsimp only at hdepth
          cases hfi : findTraitImpl? pc.bundle implId with
          | error _ => exact bi_equiv_rfl _
          | ok timpl =>
            rw [hfi] at hdepth; dsimp only at hdepth
            cases hct : resolveConstsAndTraits T pc.bundle
                { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                (cArgs' ++ extraConsts) (trArgs' ++ extraTrs) 63 with
            | error _ => exact bi_equiv_rfl _
            | ok pr =>
              rcases pr with ⟨mConsts', rTraits'⟩; dsimp only
              cases hf : timpl.types.find? (·.1 == assocId) with
              | none => exact bi_equiv_rfl _
              | some p =>
                rcases p with ⟨fst, assocPolyTy⟩
                rw [hf] at hdepth; dsimp only at hdepth ⊢
                let body := TyApp.polyWith nst assocPolyTy
                  ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
                  mConsts'
                  (buildTraitArgs pc.bundle tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits')
                have haBd : body.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true := by
                  rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                  refine ⟨fun x hx => ?_, buildTraitArgs_inBounds hbd.1 hbd.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                  exact hbd
                have haCov : body.AssocCovered trSub assocSub := by
                  rw [TyApp.assocCovered_polyWith]
                  refine ⟨fun x hx => ?_, buildTraitArgs_assocCovered hcov.1 hcov.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.assocCovered_poly]; exact hcov
                have haConc : body.ConcreteAssocsPolyRoot := by
                  rw [TyApp.concreteAssocsPolyRoot_polyWith]
                  refine ⟨fun x hx => ?_, buildTraitArgs_concreteAssocsPolyRoot hconc.1 hconc.2⟩
                  simp only [List.mem_map] at hx; rcases hx with ⟨tid, _, rfl⟩
                  rw [TyApp.concreteAssocsPolyRoot_poly]; exact hconc
                have hctInv := resolveConstsAndTraits_traitRefs_inv hct
                have haDepth : TyApp.aliasDepthLe pc.bundle body kCallee'
                    (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true := by
                  have hbt := buildTraitArgs_stripMeta_eq_synth pc.bundle
                    { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
                    tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits' 63 hctInv.1 hctInv.2
                  have hshape : (TyApp.poly assocPolyTy
                      ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
                      ((trArgs' ++ extraTrs).map (synthTraitArgForDepth 16 pc.bundle tyApps cArgs trArgs))).stripMeta =
                      body.stripMeta := by
                    simp only [body, TyApp.stripMeta_poly, TyApp.stripMeta_polyWith,
                      List.map_map, Function.comp_def, hbt]
                  rw [← TyApp.aliasDepthLe_congr_shape pc.bundle
                    (fun id => (sem.adtEnv id).map (·.isContractive)) kCallee' structFuel hshape]
                  exact hdepth
                have hresA := TyApp.resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
                  htyLen hty htrLen htr hassoc body false haBd haCov
                have ihA := ihApp af' kCallee' (by omega) (by omega)
                  hsub' hassoc' htrA'
                  body v mv haBd haCov haConc haDepth
                have hbodySub : body.subst tySub cSub trSub assocSub =
                    TyApp.polyWith nst assocPolyTy
                      ((tArgs ++ extraTys).map fun tid => TyApp.poly tid
                        (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)))
                      mConsts'
                      (buildTraitArgs pc.bundle
                        (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))
                        (trArgs' ++ extraTrs) rTraits') := by
                  simp only [body, TyApp.subst_polyWith, TyApp.subst_poly, List.map_map,
                    Function.comp_def, buildTraitArgs_subst]
                rw [hbodySub] at hresA ihA
                have hpureEq :
                    (∃ r_a, TyApp.resolve? T pc κ_callee body false 64 = .ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) =
                    (∃ r_a, TyApp.resolve? T pc κ_caller (TyApp.polyWith nst assocPolyTy
                        ((tArgs ++ extraTys).map fun tid => TyApp.poly tid
                          (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                          (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)))
                        mConsts'
                        (buildTraitArgs pc.bundle
                          (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                          (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))
                          (trArgs' ++ extraTrs) rTraits')) false 64 = .ok r_a ∧
                      r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee) :=
                  propext (has_resolve_eq_iff_toOption (by rw [hresA]))
                rw [hpureEq]
                exact Iris.BI.sep_congr (bi_equiv_rfl _) ihA
        | _ => dsimp only; exact bi_equiv_rfl _

private theorem concretizesPolyApp_subst_adt {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp)
    (aliasFuel kCallee kArg structFuel : Nat)
    (hk : kCallee + kArg ≤ aliasFuel)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none else some I.resolvedTy)
    (htyConcr : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
      (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) = κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocConcr : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
            (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) = κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) = κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ max aliasFuel 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match Option.map ResolvedTy.nominalKey tys[0]? with
                  | some (NominalTyKey.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧ r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp))
    (v : LLBCVal) (mv : MrValue)
    (hbd : (∀ x ∈ tyApps, x.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) ∧
           (∀ x ∈ trArgs, TyApp.inBounds.inBoundsTraitArg κ_callee.tyArgs.length κ_callee.traitArgs.length x = true))
    (hcov : (∀ t ∈ tyApps, t.AssocCovered trSub assocSub) ∧
            (∀ tr ∈ trArgs, TyApp.AssocCovered.AssocCoveredTraitArg trSub assocSub tr))
    (hconc : (∀ t ∈ tyApps, t.ConcreteAssocsPolyRoot) ∧
             (∀ tr ∈ trArgs, TyApp.ConcreteAssocsPolyRoot.ConcreteAssocsPolyRootTraitArg tr))
    (hdepth : TyApp.aliasDepthLe pc.bundle (.poly id tyApps cArgs trArgs) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    {rty : ResolvedTy} {rTys : List ResolvedTy} {rTrs : List ResolvedTraitRef}
    (hres : TyApp.resolve? T pc κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 = .ok rty)
    (hres2 : TyApp.resolve? T pc κ_caller (TyApp.polyWith nst id
        (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))) false 64 = .ok rty)
    (hlist : TyApp.resolveList? T pc κ_callee tyApps true 64 = .ok rTys)
    (hlist2 : TyApp.resolveList? T pc κ_caller (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) true 64 = .ok rTys)
    (htrs : TyApp.resolveTraitArgs? T pc κ_callee trArgs = .ok rTrs)
    (htrs2 : TyApp.resolveTraitArgs? T pc κ_caller
        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) = .ok rTrs)
    {declId : Nat} {tArgs : List PolyTyId} {cArgs' : List PolyConst} {trArgs' : List TraitRefId}
    (hpty : getPolyTy? pc.bundle id = .ok (.Adt declId tArgs cArgs' trArgs'))
    (ihApp : ∀ (af' kC' : Nat), af' < aliasFuel → kC' + kArg ≤ af' →
      ∀ (_htyC : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
          (af : Nat), kArg ≤ af → af ≤ max af' 64 →
          κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
          (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
        (_hasC : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
          match assocSub c aid with
          | some a =>
            ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
              (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), kArg ≤ af → af ≤ max af' 64 →
                (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
          | none =>
            match trSub[c]? with
            | some (.clause c') =>
              κ_callee.traitArgs[c]?.bind (·.assocSem aid) = κ_caller.traitArgs[c']?.bind (·.assocSem aid)
            | _ => True)
        (_htrA : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
          c < κ_callee.traitArgs.length → trSub[c]? = some ta →
          match ta with
          | .clause c' =>
            (assocSub c aid = some (.assoc c' aid)) ∨
            (assocSub c aid = none ∧
              κ_callee.traitArgs[c]?.bind (·.assocSem aid) = κ_caller.traitArgs[c']?.bind (·.assocSem aid))
          | .concrete r assocTys =>
            match (assocTys.find? (·.1 == aid)).map (·.2) with
            | some a =>
              assocSub c aid = some a ∧
              (∀ (nst : Bool),
                (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
                  (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
              (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
                kArg ≤ af → af ≤ max af' 64 →
                (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
                 concretizesApp κ_caller a v mv af))
            | none =>
              (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
                TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
                ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
                  | some I => I.concretizes v mv
                  | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
                 (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
                  else iprop(⌜False⌝)))) ∧
              (∀ (rty : ResolvedTy),
                isPureScalarTy rty.ty = true →
                ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                    (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                    r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
                 (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                    60 ≤ fuel ∧
                    r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                    (let (effAssocs, effTraitArgs) := match Option.map ResolvedTy.nominalKey tys[0]? with
                      | some (NominalTyKey.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                        (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                         if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                      | _ => (dynAssocs, assocArgKeys)
                     lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                    resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                    r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
                 (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                    60 ≤ fuel ∧ r = .Impl implId implTys implConsts implTrs ∧
                    findTraitImpl? pc.bundle implId = .ok timpl ∧
                    timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                    MiniRust.Poly.resolvePoly? T pc.bundle
                      { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                      assocPolyTy false fuel = .ok r0 ∧
                    r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
                ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
                  r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
        (t : TyApp) (v' : LLBCVal) (mv' : MrValue),
        t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true →
        t.AssocCovered trSub assocSub →
        t.ConcreteAssocsPolyRoot →
        TyApp.aliasDepthLe pc.bundle t kC' (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true →
        concretizesApp κ_callee t v' mv' af' ⊣⊢@{IProp GF}
          concretizesApp κ_caller (t.subst tySub cSub trSub assocSub) v' mv' af')
    (ihList : ∀ (sf' : Nat) (ts : List TyApp) (vs' : List LLBCVal) (mvs' : List MrValue),
      sizeOf vs' < sizeOf v →
      (∀ t ∈ ts, t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) →
      (∀ t ∈ ts, t.AssocCovered trSub assocSub) →
      (∀ t ∈ ts, t.ConcreteAssocsPolyRoot) →
      (∀ t ∈ ts, TyApp.aliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) sf' = true) →
      concretizesList κ_callee aliasFuel ts vs' mvs' ⊣⊢@{IProp GF}
        concretizesList κ_caller aliasFuel (ts.map (TyApp.subst tySub cSub trSub assocSub)) vs' mvs') :
    concretizesPolyApp κ_callee nst id tyApps cArgs trArgs v mv aliasFuel ⊣⊢@{IProp GF}
      concretizesPolyApp κ_caller nst id
        (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) v mv aliasFuel := by
  unfold concretizesPolyApp
  rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty]
  dsimp only
  cases hadt : findAdt? pc.bundle declId with
  | error _ => exact bi_equiv_rfl _
  | ok adt =>
    unfold TyApp.aliasDepthLe at hdepth
    rw [hpty] at hdepth; dsimp only at hdepth
    rw [hadt] at hdepth; dsimp only at hdepth
    cases hct : resolveConstsAndTraits T pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
    | error _ => exact bi_equiv_rfl _
    | ok pr =>
      rcases pr with ⟨mConsts', rTraits'⟩; dsimp only
      have hsubBd := mkAdtSubApps_inBounds (cArgs := cArgs) pc.bundle adt tArgs hbd.1 hbd.2 nst
      have hsubTrBd := buildTraitArgs_inBounds (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hbd.1 hbd.2
      have hsubCov := mkAdtSubApps_assocCovered (cArgs := cArgs) pc.bundle adt tArgs hcov.1 hcov.2 nst
      have hsubTrCov := buildTraitArgs_assocCovered (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hcov.1 hcov.2
      have hsubConc := mkAdtSubApps_concreteAssocsPolyRoot (cArgs := cArgs) pc.bundle adt tArgs hconc.1 hconc.2 nst
      have hsubTrConc := buildTraitArgs_concreteAssocsPolyRoot (bundle := pc.bundle) (cArgs := cArgs)
        (trIds := trArgs') (rTrs := rTraits') hconc.1 hconc.2
      have hctInv := resolveConstsAndTraits_traitRefs_inv hct
      have hbt := buildTraitArgs_stripMeta_eq_synth pc.bundle
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
        tyApps cArgs trArgs trArgs' rTraits' 63 hctInv.1 hctInv.2
      have hsubEq := TyApp.resolveList?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
        htyLen hty htrLen htr hassoc (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true
        hsubBd hsubCov
      rw [mkAdtSubApps_subst (needSelfTrees := nst)] at hsubEq
      have hSomeEntry (entry : SemAdtEntry T GF pc) (af : Nat)
          (hdepthNonC : entry.isContractive = false →
            ∃ kCallee', kCallee = kCallee' + 1 ∧
              ∀ s ∈ mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst,
                TyApp.aliasDepthLe pc.bundle s kCallee'
                  (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
          af = aliasFuel →
          ((match TyApp.resolveList? T pc κ_callee
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
           | .ok rSub =>
             if entry.isContractive then
               iprop(□ entry.concretizesOfTys rSub mConsts' rty v mv ∗ val_valid T pc.env mv rty.ty)
             else
               match af with
               | 0 => iprop(⌜False⌝)
               | af' + 1 =>
                 iprop(□ entry.concretizes
                     ((rSub.zip (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)).map fun p =>
                       (p.1, fun v' mv' => concretizesApp κ_callee p.2 v' mv' af'))
                     mConsts' rty v mv ∗
                   val_valid T pc.env mv rty.ty)
           | .error _ => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
          (match TyApp.resolveList? T pc κ_caller
              (mkAdtSubApps pc.bundle adt tArgs
                (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) nst) true 64 with
           | .ok rSub =>
             if entry.isContractive then
               iprop(□ entry.concretizesOfTys rSub mConsts' rty v mv ∗ val_valid T pc.env mv rty.ty)
             else
               match af with
               | 0 => iprop(⌜False⌝)
               | af' + 1 =>
                 iprop(□ entry.concretizes
                     ((rSub.zip (mkAdtSubApps pc.bundle adt tArgs
                         (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                         (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) nst)).map
                       fun p => (p.1, fun v' mv' => concretizesApp κ_caller p.2 v' mv' af'))
                     mConsts' rty v mv ∗
                   val_valid T pc.env mv rty.ty)
           | .error _ => iprop(⌜False⌝))) := by
        intro hafEq; subst af
        cases hr1 : TyApp.resolveList? T pc κ_callee
            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) true 64 with
        | error _ =>
          cases hr2 : TyApp.resolveList? T pc κ_caller
              (mkAdtSubApps pc.bundle adt tArgs
                (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) nst) true 64 with
          | error _ => exact bi_equiv_rfl _
          | ok _ => rw [hr1, hr2] at hsubEq; simp [Except.toOption] at hsubEq
        | ok rSub =>
          cases hr2 : TyApp.resolveList? T pc κ_caller
              (mkAdtSubApps pc.bundle adt tArgs
                (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) nst) true 64 with
          | error _ => rw [hr1, hr2] at hsubEq; simp [Except.toOption] at hsubEq
          | ok rSub' =>
            rw [hr1, hr2] at hsubEq; simp only [Except.toOption, Option.some.injEq] at hsubEq
            subst hsubEq
            dsimp only
            cases hcFlag : entry.isContractive
            · obtain ⟨kCallee', hkC, hdepthSub⟩ := hdepthNonC hcFlag
              have haf_ne : aliasFuel ≠ 0 := by omega
              obtain ⟨af', haf⟩ := Nat.exists_eq_succ_of_ne_zero haf_ne
              have hle1 : max af' 64 ≤ max aliasFuel 64 := by rw [haf]; omega
              have hsub' := htyConcr_mono hle1 htyConcr
              have hassoc' := hassocConcr_mono hle1 hassocConcr
              have htrA' := htrAssoc_mono hle1 htrAssoc
              rw [haf]; dsimp only
              rw [← mkAdtSubApps_subst (needSelfTrees := nst)]
              have hargsEq :
                  (rSub.zip (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)).map
                    (fun p => (p.1, fun v' mv' => concretizesApp κ_callee p.2 v' mv' af')) =
                  (rSub.zip ((mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst).map
                    (TyApp.subst tySub cSub trSub assocSub))).map
                    (fun p => (p.1, fun v' mv' => concretizesApp κ_caller p.2 v' mv' af')) := by
                have hgen : ∀ (ss : List TyApp) (rs : List ResolvedTy),
                    (∀ s ∈ ss, s.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) →
                    (∀ s ∈ ss, s.AssocCovered trSub assocSub) →
                    (∀ s ∈ ss, s.ConcreteAssocsPolyRoot) →
                    (∀ s ∈ ss, TyApp.aliasDepthLe pc.bundle s kCallee'
                      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) →
                    (rs.zip ss).map (fun p => (p.1, fun v' mv' => concretizesApp κ_callee p.2 v' mv' af')) =
                    (rs.zip (ss.map (TyApp.subst tySub cSub trSub assocSub))).map
                      (fun p => (p.1, fun v' mv' => concretizesApp κ_caller p.2 v' mv' af')) := by
                  intro ss
                  induction ss with
                  | nil => intro rs _ _ _ _; cases rs <;> rfl
                  | cons s ss ih =>
                    intro rs hss hsc hsconc hsd
                    cases rs with
                    | nil => rfl
                    | cons r rs' =>
                      simp only [List.zip_cons_cons, List.map_cons]
                      congr 1
                      · congr 1
                        funext v' mv'
                        exact BIBase.BiEntails.to_eq (ihApp af' kCallee' (by omega) (by omega)
                          hsub' hassoc' htrA' s v' mv'
                          (hss s (by simp)) (hsc s (by simp)) (hsconc s (by simp)) (hsd s (by simp)))
                      · exact ih rs'
                          (fun y hy => hss y (List.mem_cons_of_mem _ hy))
                          (fun y hy => hsc y (List.mem_cons_of_mem _ hy))
                          (fun y hy => hsconc y (List.mem_cons_of_mem _ hy))
                          (fun y hy => hsd y (List.mem_cons_of_mem _ hy))
                exact hgen _ rSub hsubBd hsubCov hsubConc hdepthSub
              rw [hargsEq]
              exact bi_equiv_rfl _
            · exact bi_equiv_rfl _
      cases hkind : adt.kind with
      | Alias inner =>
        rw [hkind] at hdepth; dsimp only at hdepth
        have hkC_ne : kCallee ≠ 0 := by intro h0; simp [h0] at hdepth
        obtain ⟨kCallee', hkC⟩ := Nat.exists_eq_succ_of_ne_zero hkC_ne
        rw [hkC] at hdepth; dsimp only at hdepth
        have haf_ne : aliasFuel ≠ 0 := by omega
        obtain ⟨af', haf⟩ := Nat.exists_eq_succ_of_ne_zero haf_ne
        have hle1 : max af' 64 ≤ max aliasFuel 64 := by rw [haf]; omega
        let subBody := TyApp.polyWith nst inner
          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst)
          mConsts' (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')
        have hbodyBd : subBody.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true := by
          rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
          exact ⟨hsubBd, hsubTrBd⟩
        have hbodyCov : subBody.AssocCovered trSub assocSub := by
          rw [TyApp.assocCovered_polyWith]; exact ⟨hsubCov, hsubTrCov⟩
        have hbodyConc : subBody.ConcreteAssocsPolyRoot := by
          rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact ⟨hsubConc, hsubTrConc⟩
        have hbodyDepth : TyApp.aliasDepthLe pc.bundle subBody kCallee'
            (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true := by
          have hshape : (TyApp.poly inner
              (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
              (trArgs'.map (synthTraitArgForDepth 16 pc.bundle tyApps cArgs trArgs))).stripMeta =
              subBody.stripMeta := by
            simp only [subBody, TyApp.stripMeta_poly, TyApp.stripMeta_polyWith,
              TyApp.stripMeta_mkAdtSubApps, hbt]
          rw [← TyApp.aliasDepthLe_congr_shape pc.bundle
            (fun id => (sem.adtEnv id).map (·.isContractive)) kCallee' structFuel hshape]
          exact hdepth
        have hresInner := TyApp.resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
          htyLen hty htrLen htr hassoc subBody false hbodyBd hbodyCov
        have ih := ihApp af' kCallee' (by omega) (by omega)
          (htyConcr_mono hle1 htyConcr) (hassocConcr_mono hle1 hassocConcr) (htrAssoc_mono hle1 htrAssoc)
          subBody v mv hbodyBd hbodyCov hbodyConc hbodyDepth
        dsimp only; rw [haf]; dsimp only
        simp only [subBody, TyApp.subst_polyWith, mkAdtSubApps_subst, buildTraitArgs_subst]
          at hresInner ih ⊢
        have hpureEq :
            (TyApp.resolve? T pc κ_callee (TyApp.polyWith nst inner
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 = .ok rty) =
            (TyApp.resolve? T pc κ_caller (TyApp.polyWith nst inner
              (mkAdtSubApps pc.bundle adt tArgs
                (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) nst) mConsts'
              (buildTraitArgs pc.bundle
                (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))
                trArgs' rTraits')) false 64 = .ok rty) := by
          apply propext
          cases hL1 : TyApp.resolve? T pc κ_callee (TyApp.polyWith nst inner
              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) false 64 <;>
          cases hR1 : TyApp.resolve? T pc κ_caller (TyApp.polyWith nst inner
              (mkAdtSubApps pc.bundle adt tArgs
                (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) nst) mConsts'
              (buildTraitArgs pc.bundle
                (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))
                trArgs' rTraits')) false 64 <;>
          simp [hL1, hR1, Except.toOption] at hresInner ⊢
          · simp [hresInner]
        rw [hpureEq]
        exact Iris.BI.sep_congr (bi_equiv_rfl _) ih
      | Struct fields =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        cases hadtEnv : sem.adtEnv declId with
        | some entry =>
          rw [hadtEnv] at hdepth; dsimp only [Option.map] at hdepth ⊢
          refine hSomeEntry entry aliasFuel (fun hcFalse => ?_) rfl
          simp only [hcFalse] at hdepth
          cases hkC : kCallee with
          | zero => rw [hkC] at hdepth; cases hdepth
          | succ kCallee' =>
            rw [hkC] at hdepth; dsimp only at hdepth
            rw [List.all_eq_true] at hdepth
            refine ⟨kCallee', rfl, fun s hs => ?_⟩
            have hs' : s.stripMeta ∈ (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs).map TyApp.stripMeta := by
              rw [← TyApp.stripMeta_mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst]
              exact List.mem_map_of_mem hs
            obtain ⟨t0, ht0, heq0⟩ := List.mem_map.mp hs'
            rw [← TyApp.aliasDepthLe_congr_shape pc.bundle _ kCallee' structFuel heq0]
            simpa only [Option.map] using hdepth t0 ht0
        | none =>
          rw [hadtEnv] at hdepth; dsimp only at hdepth ⊢
          by_cases hbox : adt.isBox = true
          · simp only [hbox, ↓reduceIte]; exact bi_equiv_rfl _
          · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
            simp only [hboxF, Bool.false_eq_true, ↓reduceIte]
            by_cases hcell : (adt.isUnsafeCell || adt.isUnsafePinned) = true
            · simp only [hcell, ↓reduceIte]; exact bi_equiv_rfl _
            · have hcellF : (adt.isUnsafeCell || adt.isUnsafePinned) = false :=
                Bool.eq_false_iff.mpr hcell
              have hucF : adt.isUnsafeCell = false := (Bool.or_eq_false_iff.mp hcellF).1
              have hupF : adt.isUnsafePinned = false := (Bool.or_eq_false_iff.mp hcellF).2
              simp only [hcellF, Bool.false_eq_true, ↓reduceIte]
              simp only [hboxF, hucF, hupF, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hdepth
              cases hsf : structFuel with
              | zero => rw [hsf] at hdepth; cases hdepth
              | succ sf' =>
                rw [hsf] at hdepth; dsimp only [Option.map] at hdepth
                rw [List.all_eq_true] at hdepth
                cases rty.ty with
                | Tuple _ _ unsized =>
                  cases unsized with
                  | some _ => exact bi_equiv_rfl _
                  | none =>
                    cases v with
                    | tuple vs =>
                      cases mv with
                      | Tuple mvs =>
                        dsimp only
                        refine Iris.BI.sep_congr (bi_equiv_rfl _) (Iris.BI.sep_congr ?_ (bi_equiv_rfl _))
                        rw [← mkAdtSubApps_subst tySub cSub trSub assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
                          ← buildTraitArgs_subst tySub cSub trSub assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                          ← subst_map_poly tySub cSub trSub assocSub fields
                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                        exact ihList sf'
                          (fields.map (fun fid => TyApp.poly fid
                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))
                          vs mvs (by simp [LLBCVal.tuple.sizeOf_spec]) (inBounds_map_poly hsubBd hsubTrBd)
                          (fun x hx => by
                            simp only [List.mem_map] at hx; rcases hx with ⟨fid, _, rfl⟩
                            rw [TyApp.assocCovered_poly]; exact ⟨hsubCov, hsubTrCov⟩)
                          (fun x hx => by
                            simp only [List.mem_map] at hx; rcases hx with ⟨fid, _, rfl⟩
                            rw [TyApp.concreteAssocsPolyRoot_poly]; exact ⟨hsubConc, hsubTrConc⟩)
                          (fun x hx => by
                            simp only [List.mem_map] at hx; rcases hx with ⟨fid, hfid, rfl⟩
                            have hshape : (TyApp.poly fid
                                (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')).stripMeta =
                                (TyApp.poly fid (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
                                  (trArgs'.map (synthTraitArgForDepth 16 pc.bundle tyApps cArgs trArgs))).stripMeta := by
                              simp only [TyApp.stripMeta_poly, TyApp.stripMeta_mkAdtSubApps, hbt]
                            rw [TyApp.aliasDepthLe_congr_shape pc.bundle _ kCallee sf' hshape]
                            simpa only [Option.map] using hdepth fid hfid)
                      | _ => exact bi_equiv_rfl _
                    | _ => exact bi_equiv_rfl _
                | _ => exact bi_equiv_rfl _
      | Enum variants =>
        rw [hkind] at hdepth; dsimp only at hdepth ⊢
        cases hadtEnv : sem.adtEnv declId with
        | some entry =>
          rw [hadtEnv] at hdepth; dsimp only [Option.map] at hdepth ⊢
          refine hSomeEntry entry aliasFuel (fun hcFalse => ?_) rfl
          simp only [hcFalse] at hdepth
          cases hkC : kCallee with
          | zero => rw [hkC] at hdepth; cases hdepth
          | succ kCallee' =>
            rw [hkC] at hdepth; dsimp only at hdepth
            rw [List.all_eq_true] at hdepth
            refine ⟨kCallee', rfl, fun s hs => ?_⟩
            have hs' : s.stripMeta ∈ (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs).map TyApp.stripMeta := by
              rw [← TyApp.stripMeta_mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst]
              exact List.mem_map_of_mem hs
            obtain ⟨t0, ht0, heq0⟩ := List.mem_map.mp hs'
            rw [← TyApp.aliasDepthLe_congr_shape pc.bundle _ kCallee' structFuel heq0]
            simpa only [Option.map] using hdepth t0 ht0
        | none =>
          rw [hadtEnv] at hdepth; dsimp only at hdepth ⊢
          by_cases hbox : adt.isBox = true
          · simp only [hbox, ↓reduceIte]; exact bi_equiv_rfl _
          · have hboxF : adt.isBox = false := Bool.eq_false_iff.mpr hbox
            simp only [hboxF, Bool.false_eq_true, ↓reduceIte]
            by_cases hcell : (adt.isUnsafeCell || adt.isUnsafePinned) = true
            · simp only [hcell, ↓reduceIte]; exact bi_equiv_rfl _
            · have hcellF : (adt.isUnsafeCell || adt.isUnsafePinned) = false :=
                Bool.eq_false_iff.mpr hcell
              have hucF : adt.isUnsafeCell = false := (Bool.or_eq_false_iff.mp hcellF).1
              have hupF : adt.isUnsafePinned = false := (Bool.or_eq_false_iff.mp hcellF).2
              simp only [hcellF, Bool.false_eq_true, ↓reduceIte]
              simp only [hboxF, hucF, hupF, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hdepth
              cases hsf : structFuel with
              | zero => rw [hsf] at hdepth; cases hdepth
              | succ sf' =>
                rw [hsf] at hdepth; dsimp only [Option.map] at hdepth
                rw [List.all_eq_true] at hdepth
                cases rty.ty with
                | Enum vmap _ _ _ _ =>
                  cases v with
                  | variant d vs =>
                    cases mv with
                    | Variant _ mvp =>
                      cases mvp with
                      | Tuple mvs =>
                        dsimp only; split
                        · cases hvf : variants.find? (fun (_, vd, _) => vd == d) with
                          | none => exact bi_equiv_rfl _
                          | some vf =>
                            rcases vf with ⟨va, vd, vFields⟩
                            cases vmap.get d with
                            | none => exact bi_equiv_rfl _
                            | some _ =>
                              have hvMem : (va, vd, vFields) ∈ variants :=
                                List.mem_of_find?_eq_some hvf
                              have hvDepth := List.all_eq_true.mp (hdepth (va, vd, vFields) hvMem)
                              dsimp only at hvDepth ⊢
                              refine Iris.BI.sep_congr (bi_equiv_rfl _) (Iris.BI.sep_congr ?_ (bi_equiv_rfl _))
                              rw [← mkAdtSubApps_subst tySub cSub trSub assocSub pc.bundle adt tArgs tyApps cArgs trArgs nst,
                                ← buildTraitArgs_subst tySub cSub trSub assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                                ← subst_map_poly tySub cSub trSub assocSub vFields
                                  (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                                  (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                              exact ihList sf'
                                (vFields.map (fun fid => TyApp.poly fid
                                  (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                                  (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))
                                vs mvs (by simp [LLBCVal.variant.sizeOf_spec]; omega) (inBounds_map_poly hsubBd hsubTrBd)
                                (fun x hx => by
                                  simp only [List.mem_map] at hx; rcases hx with ⟨fid, _, rfl⟩
                                  rw [TyApp.assocCovered_poly]; exact ⟨hsubCov, hsubTrCov⟩)
                                (fun x hx => by
                                  simp only [List.mem_map] at hx; rcases hx with ⟨fid, _, rfl⟩
                                  rw [TyApp.concreteAssocsPolyRoot_poly]; exact ⟨hsubConc, hsubTrConc⟩)
                                (fun x hx => by
                                  simp only [List.mem_map] at hx; rcases hx with ⟨fid, hfid, rfl⟩
                                  have hshape : (TyApp.poly fid
                                      (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst) mConsts'
                                      (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')).stripMeta =
                                      (TyApp.poly fid (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs) []
                                        (trArgs'.map (synthTraitArgForDepth 16 pc.bundle tyApps cArgs trArgs))).stripMeta := by
                                    simp only [TyApp.stripMeta_poly, TyApp.stripMeta_mkAdtSubApps, hbt]
                                  rw [TyApp.aliasDepthLe_congr_shape pc.bundle _ kCallee sf' hshape]
                                  simpa only [Option.map] using hvDepth fid hfid)
                        · exact bi_equiv_rfl _
                      | _ => exact bi_equiv_rfl _
                    | _ => exact bi_equiv_rfl _
                  | _ => exact bi_equiv_rfl _
                | _ => exact bi_equiv_rfl _
      | Union _ | Opaque =>
        dsimp only
        cases hadtEnv : sem.adtEnv declId with
        | some entry =>
          rw [hadtEnv] at hdepth; dsimp only at ⊢
          refine hSomeEntry entry aliasFuel (fun hcFalse => ?_) rfl
          rw [hkind] at hdepth; dsimp only [Option.map] at hdepth
          simp only [hcFalse] at hdepth
          cases hkC : kCallee with
          | zero => rw [hkC] at hdepth; cases hdepth
          | succ kCallee' =>
            rw [hkC] at hdepth; dsimp only at hdepth
            rw [List.all_eq_true] at hdepth
            refine ⟨kCallee', rfl, fun s hs => ?_⟩
            have hs' : s.stripMeta ∈ (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs).map TyApp.stripMeta := by
              rw [← TyApp.stripMeta_mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs nst]
              exact List.mem_map_of_mem hs
            obtain ⟨t0, ht0, heq0⟩ := List.mem_map.mp hs'
            rw [← TyApp.aliasDepthLe_congr_shape pc.bundle _ kCallee' structFuel heq0]
            simpa only [Option.map] using hdepth t0 ht0
        | none => dsimp only; exact bi_equiv_rfl _

mutual
  private theorem concretizesPolyApp_subst {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) {sem : SemCtx T GF pc}
      (κ_caller κ_callee : InstCtx T GF pc sem)
      (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
      (aliasFuel kCallee kArg structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel)
      (htyLen : κ_callee.tyArgs.length = tySub.length)
      (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
        κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
        ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
          if I.resolvedTy.isPointeeOnly && !allowPo then none
          else some I.resolvedTy)
      (htyConcr : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
        (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
        κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
        (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
      (htrLen : κ_callee.traitArgs.length = trSub.length)
      (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
        κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
        TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
      (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
        match assocSub c aid with
        | some a =>
          ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
            ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
              if I.resolvedTy.isPointeeOnly && !allowPo then none
              else some I.resolvedTy
        | none =>
          match trSub[c]? with
          | some (.clause c') =>
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid)
          | _ => True)
      (hassocConcr : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
        match assocSub c aid with
        | some a =>
          ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
            (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
              (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
        | none =>
          match trSub[c]? with
          | some (.clause c') =>
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid)
          | _ => True)
      (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
        c < κ_callee.traitArgs.length → trSub[c]? = some ta →
        match ta with
        | .clause c' =>
          (assocSub c aid = some (.assoc c' aid)) ∨
          (assocSub c aid = none ∧
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid))
        | .concrete r assocTys =>
          match (assocTys.find? (·.1 == aid)).map (·.2) with
          | some a =>
            assocSub c aid = some a ∧
            (∀ (nst : Bool),
              (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
                (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
            (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
              kArg ≤ af → af ≤ max aliasFuel 64 →
              (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
               concretizesApp κ_caller a v mv af))
          | none =>
            (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
              TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
              ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
                | some I => I.concretizes v mv
                | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
               (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
                else iprop(⌜False⌝)))) ∧
            (∀ (rty : ResolvedTy),
              isPureScalarTy rty.ty = true →
              ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                  (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                  r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
               (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                  60 ≤ fuel ∧
                  r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                  (let (effAssocs, effTraitArgs) := match Option.map ResolvedTy.nominalKey tys[0]? with
                    | some (NominalTyKey.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                      (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                       if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                    | _ => (dynAssocs, assocArgKeys)
                   lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                  resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                  r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
               (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                  60 ≤ fuel ∧
                  r = .Impl implId implTys implConsts implTrs ∧
                  findTraitImpl? pc.bundle implId = .ok timpl ∧
                  timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                  MiniRust.Poly.resolvePoly? T pc.bundle
                    { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                    assocPolyTy false fuel = .ok r0 ∧
                  r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
              ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
                r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
      (nst : Bool) (id : PolyTyId) (tyApps : List TyApp) (cArgs : List Int)
      (trArgs : List (TraitArg TyApp)) (v : LLBCVal) (mv : MrValue)
      (hbd : (TyApp.polyWith nst id tyApps cArgs trArgs).inBounds
        κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
      (hcov : (TyApp.polyWith nst id tyApps cArgs trArgs).AssocCovered trSub assocSub)
      (hconc : (TyApp.polyWith nst id tyApps cArgs trArgs).ConcreteAssocsPolyRoot)
      (hdepth : TyApp.aliasDepthLe pc.bundle (TyApp.polyWith nst id tyApps cArgs trArgs) kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      concretizesPolyApp κ_callee nst id tyApps cArgs trArgs v mv aliasFuel ⊣⊢@{IProp GF}
        concretizesPolyApp κ_caller nst id
          (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) v mv aliasFuel := by
    rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
    rw [TyApp.assocCovered_polyWith] at hcov
    rw [TyApp.concreteAssocsPolyRoot_polyWith] at hconc
    rw [TyApp.aliasDepthLe_polyWith] at hdepth
    have hresEq := TyApp.resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
      htyLen hty htrLen htr hassoc (TyApp.polyWith nst id tyApps cArgs trArgs) false
      (by simpa [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] using hbd)
      (by rw [TyApp.assocCovered_polyWith]; exact hcov)
    have hlistEq := TyApp.resolveList?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
      htyLen hty htrLen htr hassoc tyApps true hbd.1 hcov.1
    have htrEq := TyApp.resolveTraitArgs?_subst pc κ_caller κ_callee tySub cSub trSub assocSub
      htrLen htr trArgs hbd.2
    rw [TyApp.subst_polyWith] at hresEq
    unfold concretizesPolyApp
    cases hres : TyApp.resolve? T pc κ_callee (TyApp.polyWith nst id tyApps cArgs trArgs) false 64 with
    | error _ =>
      cases hres2 : TyApp.resolve? T pc κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))) false 64 with
      | error _ => exact bi_equiv_rfl _
      | ok _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
    | ok rty =>
      cases hres2 : TyApp.resolve? T pc κ_caller (TyApp.polyWith nst id
          (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
          (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))) false 64 with
      | error _ => rw [hres, hres2] at hresEq; simp [Except.toOption] at hresEq
      | ok rty' =>
        rw [hres, hres2] at hresEq
        simp only [Except.toOption, Option.some.injEq] at hresEq
        subst hresEq
        cases hlist : TyApp.resolveList? T pc κ_callee tyApps true 64 with
        | error _ =>
          cases hlist2 : TyApp.resolveList? T pc κ_caller
              (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) true 64 with
          | error _ => exact bi_equiv_rfl _
          | ok _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
        | ok rTys =>
          cases hlist2 : TyApp.resolveList? T pc κ_caller
              (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) true 64 with
          | error _ => rw [hlist, hlist2] at hlistEq; simp [Except.toOption] at hlistEq
          | ok rTys' =>
            rw [hlist, hlist2] at hlistEq
            simp only [Except.toOption, Option.some.injEq] at hlistEq
            subst hlistEq
            cases htrs : TyApp.resolveTraitArgs? T pc κ_callee trArgs with
            | error _ =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) with
              | error _ => exact bi_equiv_rfl _
              | ok _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
            | ok rTrs =>
              cases htrs2 : TyApp.resolveTraitArgs? T pc κ_caller
                  (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) with
              | error _ => rw [htrs, htrs2] at htrEq; simp [Except.toOption] at htrEq
              | ok rTrs' =>
                rw [htrs, htrs2] at htrEq
                simp only [Except.toOption, Option.some.injEq] at htrEq
                subst htrEq
                cases hpty : getPolyTy? pc.bundle id with
                | error _ => exact bi_equiv_rfl _
                | ok pty =>
                  dsimp only
                  cases pty with
                  | Int _ _ | Bool | Char | Str | RawByte | FnDef _ | FnPtr _ _ _ _ | RawPtr _ _ | DynMetadata _ | VTablePtr _ | Never
                  | Box _ _ | Slice _ | DynTrait _ _ _ _ _ _ _ _ | Unsupported _ =>
                    dsimp only; exact bi_equiv_rfl _
                  | Ref mutbl _ =>
                    cases mutbl with
                    | Mutable => cases v <;> dsimp only <;> exact bi_equiv_rfl _
                    | Immutable => dsimp only; exact bi_equiv_rfl _
                  | PtrMetadata _ =>
                    cases rty.ty with
                    | PatternedPrim inner _ => cases inner <;> dsimp only <;> exact bi_equiv_rfl _
                    | _ => dsimp only; exact bi_equiv_rfl _
                  | Array elem _ =>
                    dsimp only
                    cases rty.ty with
                    | Array _ _ =>
                      cases v with
                      | array vs =>
                        cases mv with
                        | Tuple mvs =>
                          dsimp only
                          cases hsf : structFuel with
                          | zero =>
                            unfold TyApp.aliasDepthLe at hdepth
                            rw [hpty, hsf] at hdepth; cases hdepth
                          | succ sf' =>
                            unfold TyApp.aliasDepthLe at hdepth
                            rw [hpty, hsf] at hdepth; dsimp only at hdepth
                            refine Iris.BI.sep_congr (bi_equiv_rfl _) ?_
                            have hrep : (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)).map
                                (TyApp.subst tySub cSub trSub assocSub) =
                                List.replicate vs.length (TyApp.polyWith nst elem
                                  (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                                  (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))) := by
                              simp [List.map_replicate, TyApp.subst_polyWith]
                            rw [← hrep]
                            exact concretizesList_subst pc κ_caller κ_callee tySub cSub trSub assocSub
                              aliasFuel kCallee kArg sf' hk
                              htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc
                              (List.replicate vs.length (TyApp.polyWith nst elem tyApps cArgs trArgs)) vs mvs
                              (fun x hx => by
                                rw [List.mem_replicate] at hx
                                rw [hx.2, TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                                exact hbd)
                              (fun x hx => by
                                rw [List.mem_replicate] at hx
                                rw [hx.2, TyApp.assocCovered_polyWith]; exact hcov)
                              (fun x hx => by
                                rw [List.mem_replicate] at hx
                                rw [hx.2, TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                              (fun x hx => by
                                rw [List.mem_replicate] at hx
                                rw [hx.2, TyApp.aliasDepthLe_polyWith]; exact hdepth)
                        | _ => exact bi_equiv_rfl _
                      | _ => exact bi_equiv_rfl _
                    | _ => exact bi_equiv_rfl _
                  | Pattern base _ =>
                    dsimp only
                    cases hkC : kCallee with
                    | zero =>
                      unfold TyApp.aliasDepthLe at hdepth
                      rw [hpty, hkC] at hdepth; cases hdepth
                    | succ kCallee' =>
                      unfold TyApp.aliasDepthLe at hdepth
                      rw [hpty, hkC] at hdepth; dsimp only at hdepth
                      cases aliasFuel with
                      | zero => omega
                      | succ af' =>
                        dsimp only
                        have hle1 : max af' 64 ≤ max (af' + 1) 64 := by omega
                        refine Iris.BI.sep_congr ?_ (bi_equiv_rfl _)
                        have ih := concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub
                          af' kCallee' kArg structFuel (by omega)
                          htyLen hty (htyConcr_mono hle1 htyConcr) htrLen htr
                          hassoc (hassocConcr_mono hle1 hassocConcr) (htrAssoc_mono hle1 htrAssoc)
                          (TyApp.polyWith nst base tyApps cArgs trArgs) v mv
                          (by rw [TyApp.inBounds_polyWith, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                          (by rw [TyApp.assocCovered_polyWith]; exact hcov)
                          (by rw [TyApp.concreteAssocsPolyRoot_polyWith]; exact hconc)
                          (by rw [TyApp.aliasDepthLe_polyWith]; exact hdepth)
                        simpa [TyApp.subst_polyWith] using ih
                  | TypeVar depth vid =>
                    dsimp only
                    split
                    · rename_i hd
                      split
                      · rename_i a harg
                        have _hlt : sizeOf a < sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs) := by
                          have h := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                          rw [TyApp.polyWith_sizeOf]; omega
                        rw [TyApp.aliasDepthLe_typeVar _ _ _ _ _ _ _ _ _ _ hpty] at hdepth
                        simp only [hd, ↓reduceIte, harg] at hdepth
                        split
                        · rename_i a' harg'
                          rw [List.getElem?_map, harg, Option.map_some, Option.some.injEq] at harg'; subst harg'
                          exact concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub
                            aliasFuel kCallee kArg structFuel hk
                            htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc a v mv
                            (hbd.1 a (List.mem_of_getElem? harg))
                            (hcov.1 a (List.mem_of_getElem? harg))
                            (hconc.1 a (List.mem_of_getElem? harg))
                            hdepth
                        · rename_i hnone; rw [List.getElem?_map, harg] at hnone; cases hnone
                      · rename_i hnone
                        split
                        · rename_i a' harg'; rw [List.getElem?_map, hnone] at harg'; cases harg'
                        · exact bi_equiv_rfl _
                    · exact bi_equiv_rfl _
                  | TraitType trId assocId extraTys extraConsts extraTrs =>
                    have hgoal := concretizesPolyApp_subst_traitType pc κ_caller κ_callee tySub cSub trSub assocSub
                      aliasFuel kCallee kArg structFuel hk htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc
                      nst id tyApps cArgs trArgs v mv hbd hcov hconc hdepth hres hres2 hlist hlist2 htrs htrs2 hpty
                      (fun af' kC' _ hkc htyC hasC htrA t' v' mv' =>
                        concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub
                          af' kC' kArg structFuel hkc htyLen hty htyC htrLen htr hassoc hasC htrA t' v' mv')
                    unfold concretizesPolyApp at hgoal
                    rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty] at hgoal
                    exact hgoal
                  | Adt declId tArgs cArgs' trArgs' =>
                    have hgoal := concretizesPolyApp_subst_adt pc κ_caller κ_callee tySub cSub trSub assocSub
                      aliasFuel kCallee kArg structFuel hk htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc
                      nst id tyApps cArgs trArgs v mv hbd hcov hconc hdepth hres hres2 hlist hlist2 htrs htrs2 hpty
                      (fun af' kC' _ hkc htyC hasC htrA t' v' mv' =>
                        concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub
                          af' kC' kArg structFuel hkc htyLen hty htyC htrLen htr hassoc hasC htrA t' v' mv')
                      (fun sf' ts vs' mvs' _ =>
                        concretizesList_subst pc κ_caller κ_callee tySub cSub trSub assocSub
                          aliasFuel kCallee kArg sf' hk htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc ts vs' mvs')
                    unfold concretizesPolyApp at hgoal
                    rw [hres, hres2, hlist, hlist2, htrs, htrs2, hpty] at hgoal
                    exact hgoal
  termination_by (aliasFuel, sizeOf v, sizeOf (TyApp.polyWith nst id tyApps cArgs trArgs), 0)
  decreasing_by
    all_goals
      try simp only [LLBCVal.array.sizeOf_spec]
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

  /-- 0-step substitution transport for `concretizesApp`: when `κ_callee` instantiates `κ_caller`
      via `tySub`, `trSub`, and `assocSub` (matching `.toOption`-resolved layouts, trait refs,
      `TyApp.aliasDepthLe` bounds, and semantic concretizations on `kArg ≤ af ≤ max aliasFuel 64`),
      `concretizesApp κ_callee t v mv aliasFuel` is equivalent to
      `concretizesApp κ_caller (t.subst ...) v mv aliasFuel`. -/
  theorem concretizesApp_subst {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) {sem : SemCtx T GF pc}
      (κ_caller κ_callee : InstCtx T GF pc sem)
      (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
      (aliasFuel kCallee kArg structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel)
      (htyLen : κ_callee.tyArgs.length = tySub.length)
      (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
        κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
        ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
          if I.resolvedTy.isPointeeOnly && !allowPo then none
          else some I.resolvedTy)
      (htyConcr : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
        (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
        κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
        (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
      (htrLen : κ_callee.traitArgs.length = trSub.length)
      (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
        κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
        TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
      (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
        match assocSub c aid with
        | some a =>
          ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
            ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
              if I.resolvedTy.isPointeeOnly && !allowPo then none
              else some I.resolvedTy
        | none =>
          match trSub[c]? with
          | some (.clause c') =>
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid)
          | _ => True)
      (hassocConcr : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
        match assocSub c aid with
        | some a =>
          ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
            (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
              (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
        | none =>
          match trSub[c]? with
          | some (.clause c') =>
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid)
          | _ => True)
      (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
        c < κ_callee.traitArgs.length → trSub[c]? = some ta →
        match ta with
        | .clause c' =>
          (assocSub c aid = some (.assoc c' aid)) ∨
          (assocSub c aid = none ∧
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid))
        | .concrete r assocTys =>
          match (assocTys.find? (·.1 == aid)).map (·.2) with
          | some a =>
            assocSub c aid = some a ∧
            (∀ (nst : Bool),
              (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
                (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
            (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
              kArg ≤ af → af ≤ max aliasFuel 64 →
              (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
               concretizesApp κ_caller a v mv af))
          | none =>
            (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
              TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
              ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
                | some I => I.concretizes v mv
                | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
               (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
                else iprop(⌜False⌝)))) ∧
            (∀ (rty : ResolvedTy),
              isPureScalarTy rty.ty = true →
              ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                  (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                  r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
               (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                  60 ≤ fuel ∧
                  r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                  (let (effAssocs, effTraitArgs) := match Option.map ResolvedTy.nominalKey tys[0]? with
                    | some (NominalTyKey.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                      (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                       if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                    | _ => (dynAssocs, assocArgKeys)
                   lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                  resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                  r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
               (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                  60 ≤ fuel ∧
                  r = .Impl implId implTys implConsts implTrs ∧
                  findTraitImpl? pc.bundle implId = .ok timpl ∧
                  timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                  MiniRust.Poly.resolvePoly? T pc.bundle
                    { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                    assocPolyTy false fuel = .ok r0 ∧
                  r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
              ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
                r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
      (t : TyApp) (v : LLBCVal) (mv : MrValue)
      (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
      (hcov : t.AssocCovered trSub assocSub)
      (hconc : t.ConcreteAssocsPolyRoot)
      (hdepth : TyApp.aliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      concretizesApp κ_callee t v mv aliasFuel ⊣⊢@{IProp GF}
        concretizesApp κ_caller (t.subst tySub cSub trSub assocSub) v mv aliasFuel := by
    match t with
    | .base i =>
      have hi : i < κ_callee.tyArgs.length := by simpa [TyApp.inBounds] using hbd
      have hi' : i < tySub.length := by omega
      have h1 : κ_callee.tyArgs[i]? = some κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : tySub[i]? = some tySub[i] := List.getElem?_eq_getElem hi'
      rw [TyApp.subst, h2, Option.getD_some]
      conv => lhs; unfold concretizesApp; rw [h1]; dsimp only
      exact htyConcr i κ_callee.tyArgs[i] tySub[i] v mv aliasFuel (by omega) (Nat.le_max_left _ _) h1 h2
    | .assoc c a =>
      have hc : c < κ_callee.traitArgs.length := by simpa [TyApp.inBounds] using hbd
      have hcov' : assocSub c a ≠ none ∨ (∃ c', trSub[c]? = some (.clause c')) := by
        simpa [TyApp.assocCovered_assoc] using hcov
      have hspec := hassocConcr c a hc
      unfold TyApp.subst
      cases ha : assocSub c a with
      | some a' =>
        rw [ha] at hspec
        obtain ⟨I, hI, heqv⟩ := hspec
        dsimp only
        conv => lhs; unfold concretizesApp; rw [hI]; dsimp only
        exact heqv v mv aliasFuel (by omega) (Nat.le_max_left _ _)
      | none =>
        rw [ha] at hspec hcov'
        rcases hcov' with hne | ⟨c', hc'⟩
        · exact absurd rfl hne
        · rw [hc'] at hspec ⊢
          dsimp only
          unfold concretizesApp
          rw [hspec]
          exact bi_equiv_rfl _
    | .poly id tyApps cArgs trArgs =>
      rw [TyApp.subst_poly, concretizesApp_poly, concretizesApp_poly]
      exact concretizesPolyApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub
        aliasFuel kCallee kArg structFuel hk
        htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc
        true id tyApps cArgs trArgs v mv hbd hcov hconc hdepth
    | .polyNoTrees id tyApps cArgs trArgs =>
      rw [TyApp.subst_polyNoTrees, concretizesApp_polyNoTrees, concretizesApp_polyNoTrees]
      exact concretizesPolyApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub
        aliasFuel kCallee kArg structFuel hk
        htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc
        false id tyApps cArgs trArgs v mv hbd hcov hconc hdepth
  termination_by (aliasFuel, sizeOf v, sizeOf t, 1)
  decreasing_by
    all_goals
      simp only [TyApp.polyWith]
      apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.right; omega

  theorem concretizesList_subst {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) {sem : SemCtx T GF pc}
      (κ_caller κ_callee : InstCtx T GF pc sem)
      (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
      (aliasFuel kCallee kArg structFuel : Nat)
      (hk : kCallee + kArg ≤ aliasFuel)
      (htyLen : κ_callee.tyArgs.length = tySub.length)
      (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
        κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
        ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
          if I.resolvedTy.isPointeeOnly && !allowPo then none
          else some I.resolvedTy)
      (htyConcr : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
        (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
        κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
        (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
      (htrLen : κ_callee.traitArgs.length = trSub.length)
      (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
        κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
        TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
      (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
        match assocSub c aid with
        | some a =>
          ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
            ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
              if I.resolvedTy.isPointeeOnly && !allowPo then none
              else some I.resolvedTy
        | none =>
          match trSub[c]? with
          | some (.clause c') =>
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid)
          | _ => True)
      (hassocConcr : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
        match assocSub c aid with
        | some a =>
          ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
            (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), kArg ≤ af → af ≤ max aliasFuel 64 →
              (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
        | none =>
          match trSub[c]? with
          | some (.clause c') =>
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid)
          | _ => True)
      (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
        c < κ_callee.traitArgs.length → trSub[c]? = some ta →
        match ta with
        | .clause c' =>
          (assocSub c aid = some (.assoc c' aid)) ∨
          (assocSub c aid = none ∧
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid))
        | .concrete r assocTys =>
          match (assocTys.find? (·.1 == aid)).map (·.2) with
          | some a =>
            assocSub c aid = some a ∧
            (∀ (nst : Bool),
              (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
                (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
            (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
              kArg ≤ af → af ≤ max aliasFuel 64 →
              (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
               concretizesApp κ_caller a v mv af))
          | none =>
            (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
              TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
              ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
                | some I => I.concretizes v mv
                | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
               (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
                else iprop(⌜False⌝)))) ∧
            (∀ (rty : ResolvedTy),
              isPureScalarTy rty.ty = true →
              ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                  (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                  r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
               (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                  60 ≤ fuel ∧
                  r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                  (let (effAssocs, effTraitArgs) := match Option.map ResolvedTy.nominalKey tys[0]? with
                    | some (NominalTyKey.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                      (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                       if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                    | _ => (dynAssocs, assocArgKeys)
                   lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                  resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                  r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
               (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                  60 ≤ fuel ∧
                  r = .Impl implId implTys implConsts implTrs ∧
                  findTraitImpl? pc.bundle implId = .ok timpl ∧
                  timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                  MiniRust.Poly.resolvePoly? T pc.bundle
                    { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                    assocPolyTy false fuel = .ok r0 ∧
                  r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
              ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
                r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
      (ts : List TyApp) (vs : List LLBCVal) (mvs : List MrValue)
      (hbd : ∀ t ∈ ts, t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true)
      (hcov : ∀ t ∈ ts, t.AssocCovered trSub assocSub)
      (hconc : ∀ t ∈ ts, t.ConcreteAssocsPolyRoot)
      (hdepth : ∀ t ∈ ts, TyApp.aliasDepthLe pc.bundle t kCallee
        (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true) :
      concretizesList κ_callee aliasFuel ts vs mvs ⊣⊢@{IProp GF}
        concretizesList κ_caller aliasFuel (ts.map (TyApp.subst tySub cSub trSub assocSub)) vs mvs := by
    cases ts with
    | nil => cases vs <;> cases mvs <;> unfold concretizesList <;> exact bi_equiv_rfl _
    | cons t ts' =>
      cases vs with
      | nil => unfold concretizesList; exact bi_equiv_rfl _
      | cons v vs' =>
        cases mvs with
        | nil => unfold concretizesList; exact bi_equiv_rfl _
        | cons mv mvs' =>
          simp only [List.map_cons, concretizesList]
          refine Iris.BI.sep_congr ?_ ?_
          · exact concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub
              aliasFuel kCallee kArg structFuel hk
              htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc t v mv
              (hbd t (by simp)) (hcov t (by simp)) (hconc t (by simp)) (hdepth t (by simp))
          · exact concretizesList_subst pc κ_caller κ_callee tySub cSub trSub assocSub
              aliasFuel kCallee kArg structFuel hk
              htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc ts' vs' mvs'
              (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
              (fun y hy => hcov y (List.mem_cons_of_mem _ hy))
              (fun y hy => hconc y (List.mem_cons_of_mem _ hy))
              (fun y hy => hdepth y (List.mem_cons_of_mem _ hy))
  termination_by (aliasFuel, sizeOf vs, 0, 0)
  decreasing_by
    all_goals
      apply Prod.Lex.right; apply Prod.Lex.left; simp_wf; omega
end

theorem concretizesPoly_subst {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    (pc : ProgCtx T) {sem : SemCtx T GF pc}
    (κ_caller κ_callee : InstCtx T GF pc sem)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
    (kCallee kArg : Nat)
    (structFuel : Nat := 64)
    (hk : kCallee + kArg ≤ 64)
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
        if I.resolvedTy.isPointeeOnly && !allowPo then none
        else some I.resolvedTy)
    (htyConcr : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
      (af : Nat), kArg ≤ af → af ≤ 64 →
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
    (htrLen : κ_callee.traitArgs.length = trSub.length)
    (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
      κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
      TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
    (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          ∀ allowPo, (TyApp.resolve? T pc κ_caller a allowPo 64).toOption =
            if I.resolvedTy.isPointeeOnly && !allowPo then none
            else some I.resolvedTy
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (hassocConcr : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), kArg ≤ af → af ≤ 64 →
            (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
      | none =>
        match trSub[c]? with
        | some (.clause c') =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid)
        | _ => True)
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete r assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a =>
          assocSub c aid = some a ∧
          (∀ (nst : Bool),
            (TyApp.resolve? T pc κ_caller (a.withNst nst) false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee)) =
              (TyApp.resolve? T pc κ_caller a false 64).toOption.map (fun r_a => (r_a.ty, r_a.pointee))) ∧
          (∀ (nst : Bool) (v : LLBCVal) (mv : MrValue) (af : Nat),
            kArg ≤ af → af ≤ 64 →
            (concretizesApp κ_caller (a.withNst nst) v mv af ⊣⊢@{IProp GF}
             concretizesApp κ_caller a v mv af))
        | none =>
          (∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty →
            ((match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
             (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)))) ∧
          (∀ (rty : ResolvedTy),
            isPureScalarTy rty.ty = true →
            ((∃ tid assocs isCC r0, r = .Builtin tid assocs isCC ∧
                (assocs.find? (·.1 == aid)).map (·.2) = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? valKey fuel r0,
                60 ≤ fuel ∧
                r = .Dyn tid tys cs dynAssocs assocDestructs superPath assocArgKeys nonSelfArgKey? ∧
                (let (effAssocs, effTraitArgs) := match Option.map ResolvedTy.nominalKey tys[0]? with
                  | some (NominalTyKey.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
                    (if dynAssocs.isEmpty then nAssocs else dynAssocs,
                     if assocArgKeys.isEmpty then nTArgs else assocArgKeys)
                  | _ => (dynAssocs, assocArgKeys)
                 lookupDynAssocKey? effAssocs effTraitArgs tid aid superPath nonSelfArgKey? = some valKey) ∧
                resolveNominalTyKey? T pc.bundle valKey fuel true = some r0 ∧
                r0.isPointeeOnly = false ∧ r0.ty = rty.ty ∧ r0.pointee = rty.pointee) ∨
             (∃ implId implTys implConsts implTrs timpl assocPolyTy fuel r0,
                60 ≤ fuel ∧
                r = .Impl implId implTys implConsts implTrs ∧
                findTraitImpl? pc.bundle implId = .ok timpl ∧
                timpl.types.find? (·.1 == aid) = some (aid, assocPolyTy) ∧
                MiniRust.Poly.resolvePoly? T pc.bundle
                  { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  assocPolyTy false fuel = .ok r0 ∧
                r0.ty = rty.ty ∧ r0.pointee = rty.pointee)) →
            ∃ r_a, TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok r_a ∧
              r_a.ty = rty.ty ∧ r_a.pointee = rty.pointee))
    (pty : PolyTyId)
    (hdepth : TyApp.aliasDepthLe pc.bundle (TyApp.ofPoly κ_callee pty) kCallee
      (fun id => (sem.adtEnv id).map (·.isContractive)) structFuel = true)
    (v : LLBCVal) (mv : MrValue) :
    concretizesPoly κ_callee pty v mv ⊣⊢@{IProp GF}
      concretizesApp κ_caller (.poly pty tySub κ_callee.constArgs trSub) v mv := by
  unfold concretizesPoly
  have heq := concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub
    64 kCallee kArg structFuel hk
    htyLen hty (by simpa using htyConcr) htrLen htr hassoc (by simpa using hassocConcr)
    (by simpa using htrAssoc)
    (TyApp.ofPoly κ_callee pty) v mv (TyApp.inBounds_ofPoly κ_callee pty)
    (TyApp.assocCovered_ofPoly κ_callee pty trSub assocSub)
    (TyApp.concreteAssocsPolyRoot_ofPoly κ_callee pty) hdepth
  have hsub : (TyApp.ofPoly κ_callee pty).subst tySub cSub trSub assocSub =
      .poly pty tySub κ_callee.constArgs trSub := by
    unfold TyApp.ofPoly
    rw [TyApp.subst_poly]
    congr 1
    · apply List.ext_getElem
      · simp [htyLen]
      · intro i h1 h2
        simp only [List.length_map, List.length_range] at h1
        simp only [List.getElem_map, List.getElem_range, TyApp.subst]
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    · apply List.ext_getElem
      · simp [htrLen]
      · intro c h1 h2
        simp only [List.length_map, List.length_range] at h1
        simp only [List.getElem_map, List.getElem_range, TyApp.substTraitArg_clause]
        rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  rw [hsub] at heq
  exact heq

end ConcretizesSection

end LLBC
