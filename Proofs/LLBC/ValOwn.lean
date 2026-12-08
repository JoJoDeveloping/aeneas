/-
  Semantic Value Ownership & Banach Fixpoint (`LLBC/ValOwn.lean`).

  Implements:
  - Section 1: Discrete Syntactic Type Applications (`TyApp`) & Pure Layout Resolution
  - Section 2: Non-Recursive High-Level Value Concretization (`concretizesApp`, `concretizesPoly`)
  - Section 3: Banach Fixpoint for `evalStep` / `evalTyAppPreds` (`ownValPlace`, `ownValNoAddr`,
      `shrValPlace`)
  - Section 4: Core Unfolding, Bridge (`ownValPlace_iff_ownVal`), Fractional (`shrValPlace_fractional`),
      & 0-Step `InstCtx` Transport (`evalTyAppPreds_subst`)
-/
import Proofs.LLBC.InstCtx

local stepindex Nat

namespace LLBC

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.COFE _root_.Iris.ORA
open _root_.Iris.ProofMode
open _root_.Specr _root_.MiniRust _root_.MiniRust.Poly _root_.MiniRust.Iris _root_.LLBC.Poly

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
  | poly  (id : PolyTyId) (tyArgs : List TyApp)
          (constArgs : List Int) (traitArgs : List (TraitArg TyApp))
  | stripTrees (inner : TyApp)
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
  | .stripTrees inner => inBounds nTy nTr inner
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

@[simp] theorem inBounds_stripTrees (nTy nTr : Nat) (inner : TyApp) :
    inBounds nTy nTr (.stripTrees inner) = inBounds nTy nTr inner := rfl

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

/-- Well-formedness of all `ResolvedTraitRef`s appearing in a `TyApp`. -/
def TraitRefsWf (T : Type) [Target T] (prog : Program) : TyApp → Prop
  | .base _ => True
  | .assoc _ _ => True
  | .poly _ ts _ trs => TraitRefsWfList T prog ts ∧ TraitRefsWfTraitArgs T prog trs
  | .stripTrees inner => TraitRefsWf T prog inner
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

@[simp] theorem traitRefsWf_stripTrees {T : Type} [Target T] {prog : Program} {inner : TyApp} :
    TraitRefsWf T prog (.stripTrees inner) ↔ TraitRefsWf T prog inner := Iff.rfl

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

/-- Pure syntactic substitution on `TyApp`, replacing `.base i` by `tySub[i]`, `.assoc c a`
    by `assocSub c a`, and `.clause c` by `trSub[c]`. -/
def subst (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp := fun _ _ => none) : TyApp → TyApp
  | .base i => tySub[i]?.getD (.base i)
  | .assoc c a => (assocSub c a).getD (.assoc c a)
  | .poly id ts cs trs =>
    .poly id (substList tySub cSub trSub assocSub ts) cs
      (substTraitArgs tySub cSub trSub assocSub trs)
  | .stripTrees inner => .stripTrees (subst tySub cSub trSub assocSub inner)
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

@[simp] theorem subst_stripTrees (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (inner : TyApp) :
    subst tySub cSub trSub assocSub (.stripTrees inner) =
      .stripTrees (subst tySub cSub trSub assocSub inner) := rfl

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
      | none => trivial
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
    | .stripTrees inner, hwf => by
      exact traitRefsWf_subst hty htr hassoc inner hwf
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
      (hassoc : ∀ c aid, c < nTr' →
        match assocSub c aid with
        | some a => a.inBounds nTy nTr = true
        | none => c < nTr) :
      ∀ t : TyApp, t.inBounds nTy' nTr' = true →
        (t.subst tySub cSub trSub assocSub).inBounds nTy nTr = true
    | .base i, hbd => by
      have hi : i < nTy' := by simpa [inBounds] using hbd
      have hget : tySub[i]? = some tySub[i] := List.getElem?_eq_getElem (by omega)
      unfold subst; rw [hget, Option.getD_some]
      exact hty tySub[i] (List.getElem_mem _)
    | .assoc c aid, hbd => by
      have hc : c < nTr' := by simpa [inBounds] using hbd
      have hs := hassoc c aid hc
      unfold subst
      cases ha : assocSub c aid with
      | none =>
        rw [ha] at hs
        simpa [Option.getD_none, inBounds] using hs
      | some a =>
        rw [ha] at hs
        simpa [Option.getD_some] using hs
    | .poly id ts cs trs, hbd => by
      rw [inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
      rw [subst_poly, inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
      refine ⟨?_, ?_⟩
      · intro t' ht'
        simp only [List.mem_map] at ht'
        rcases ht' with ⟨t0, ht0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem ht0
        exact inBounds_subst htyLen hty htrLen htr hassoc t0 (hbd.1 t0 ht0)
      · intro tr' htr'
        simp only [List.mem_map] at htr'
        rcases htr' with ⟨tr0, htr0, rfl⟩
        have _hlt := List.sizeOf_lt_of_mem htr0
        exact inBoundsTraitArg_subst htyLen hty htrLen htr hassoc tr0 (hbd.2 tr0 htr0)
    | .stripTrees inner, hbd => by
      exact inBounds_subst htyLen hty htrLen htr hassoc inner hbd
  termination_by t _ => sizeOf t
  decreasing_by
    all_goals (simp_wf; try omega)

  theorem inBoundsTraitArg_subst {nTy nTr nTy' nTr' : Nat}
      {tySub : List TyApp} {cSub : List Int} {trSub : List (TraitArg TyApp)}
      {assocSub : Nat → Nat → Option TyApp}
      (htyLen : nTy' ≤ tySub.length)
      (hty : ∀ a ∈ tySub, a.inBounds nTy nTr = true)
      (htrLen : nTr' ≤ trSub.length)
      (htr : ∀ tr ∈ trSub, inBounds.inBoundsTraitArg nTy nTr tr = true)
      (hassoc : ∀ c aid, c < nTr' →
        match assocSub c aid with
        | some a => a.inBounds nTy nTr = true
        | none => c < nTr) :
      ∀ tr : TraitArg TyApp, inBounds.inBoundsTraitArg nTy' nTr' tr = true →
        inBounds.inBoundsTraitArg nTy nTr (subst.substTraitArg tySub cSub trSub assocSub tr) = true
    | .clause c, hbd => by
      have hc : c < nTr' := by simpa [inBoundsTraitArg_clause] using hbd
      have hget : trSub[c]? = some trSub[c] := List.getElem?_eq_getElem (by omega)
      rw [substTraitArg_clause, hget, Option.getD_some]
      exact htr trSub[c] (List.getElem_mem _)
    | .concrete r assocs, hbd => by
      rw [inBoundsTraitArg_concrete, List.all_eq_true] at hbd
      rw [substTraitArg_concrete, inBoundsTraitArg_concrete, List.all_eq_true]
      intro p hp
      simp only [List.mem_map] at hp
      rcases hp with ⟨⟨aid, a⟩, ha, rfl⟩
      have h1 : sizeOf (aid, a) < sizeOf assocs := List.sizeOf_lt_of_mem ha
      have h2 : sizeOf a < sizeOf (aid, a) := by simp_wf; omega
      have h3 : sizeOf assocs < sizeOf (TraitArg.concrete r assocs) := by
        simp [TraitArg.concrete.sizeOf_spec]; omega
      exact inBounds_subst htyLen hty htrLen htr hassoc a (hbd (aid, a) ha)
  termination_by tr _ => sizeOf tr
  decreasing_by
    omega
end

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

/-- Zero out `poTree` on a `ResolvedTy` (matching `resolvePoly? ... (needSelfTrees := false) (needNicheTree := true)`). -/
def _root_.MiniRust.Poly.ResolvedTy.stripTrees (r : ResolvedTy) : ResolvedTy :=
  { r with poTree := .plain }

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
    | .stripTrees inner =>
      (resolve? T pc κ inner allowPo fuel).map ResolvedTy.stripTrees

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

private theorem except_bind_ok_local {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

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
    obtain ⟨r, hr, hrest⟩ := except_bind_ok_local h
    obtain ⟨rs', hrs', hret⟩ := except_bind_ok_local hrest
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
      obtain ⟨rTys, hlist, hrest⟩ := except_bind_ok_local h
      obtain ⟨rTrs, htrArgs, hres⟩ := except_bind_ok_local hrest
      rw [traitRefsWf_poly] at htr
      have hrTys := resolveList?_wf pc κ htr.1 hlist
      have hrTrs := resolveTraitArgs?_wf pc κ htr.2 htrArgs
      exact LLBC.Poly.resolvePoly?_wf pc.oracleValid pc.polyTysWf ⟨hrTys, hrTrs⟩ hres
    | stripTrees inner =>
      unfold resolve? at h
      cases hres : resolve? T pc κ inner allowPo fuel with
      | error _ => rw [hres] at h; cases h
      | ok r0 =>
        rw [hres] at h
        simp only [Except.map, Except.ok.injEq] at h
        subst h
        have hwf0 := resolve?_wf pc κ (traitRefsWf_stripTrees.mp htr) hres
        exact ⟨hwf0.ty_wf, hwf0.layout_eq, hwf0.pointee_wf, hwf0.dynAssocs_wf⟩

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
      obtain ⟨r, hr, hrest⟩ := except_bind_ok_local h
      obtain ⟨rs', hrs', hret⟩ := except_bind_ok_local hrest
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hret
      subst hret
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact resolve?_wf pc κ (htr t (by simp)) hr
      · exact resolveList?_wf pc κ (fun y hy => htr y (List.mem_cons_of_mem _ hy)) hrs' x hx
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
    resolveTraitArgs? T pc κ_callee trs =
      resolveTraitArgs? T pc κ_caller (trs.map (subst.substTraitArg tySub cSub trSub assocSub)) := by
  induction trs with
  | nil => rfl
  | cons tr trs ih =>
    have hhead : TraitArg.resolve? κ_callee tr =
        TraitArg.resolve? κ_caller (subst.substTraitArg tySub cSub trSub assocSub tr) := by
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
        rw [hlhs]
        exact (htr c κ_callee.traitArgs[c] trSub[c] h1 h2).symm
      | concrete r assocs =>
        simp [TraitArg.resolve?, substTraitArg_concrete]
    have htail := ih (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, resolveTraitArgs?, hhead, htail]

mutual
  /-- `TyApp.resolve?` commutes with `TyApp.subst` when `κ_callee`'s `tyArgs`, `traitArgs`,
      and `assocSem` match the resolved values of `tySub`, `trSub`, and `assocSub` under `κ_caller`. -/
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
        ∀ allowPo, resolve? T pc κ_caller a allowPo fuel =
          if I.resolvedTy.isPointeeOnly && !allowPo then
            throw s!"pointee-only base type arg {i} cannot be used by value"
          else Pure.pure I.resolvedTy)
      (htrLen : κ_callee.traitArgs.length = trSub.length)
      (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
        κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
        TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
      (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
        match assocSub c aid with
        | some a =>
          ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
            ∀ allowPo, resolve? T pc κ_caller a allowPo fuel =
              if I.resolvedTy.isPointeeOnly && !allowPo then
                throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
              else Pure.pure I.resolvedTy
        | none =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c]?.bind (·.assocSem aid))
      (t : TyApp) (allowPo : Bool)
      (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) :
      resolve? T pc κ_callee t allowPo fuel =
        resolve? T pc κ_caller (t.subst tySub cSub trSub assocSub) allowPo fuel := by
    cases t with
    | base i =>
      have hi : i < κ_callee.tyArgs.length := by simpa [inBounds] using hbd
      have hi' : i < tySub.length := by omega
      have h1 : κ_callee.tyArgs[i]? = some κ_callee.tyArgs[i] := List.getElem?_eq_getElem hi
      have h2 : tySub[i]? = some tySub[i] := List.getElem?_eq_getElem hi'
      unfold subst
      rw [h2, Option.getD_some]
      have hlhs : resolve? T pc κ_callee (.base i) allowPo fuel =
          if κ_callee.tyArgs[i].resolvedTy.isPointeeOnly && !allowPo then
            throw s!"pointee-only base type arg {i} cannot be used by value"
          else Pure.pure κ_callee.tyArgs[i].resolvedTy := by
        unfold resolve?; rw [h1]
      rw [hlhs]
      exact (hty i κ_callee.tyArgs[i] tySub[i] h1 h2 allowPo).symm
    | assoc c aid =>
      have hc : c < κ_callee.traitArgs.length := by simpa [inBounds] using hbd
      have hspec := hassoc c aid hc
      unfold subst
      cases ha : assocSub c aid with
      | some a =>
        rw [ha] at hspec
        obtain ⟨I, hI, hres⟩ := hspec
        rw [Option.getD_some]
        conv => lhs; unfold resolve?; rw [hI]
        dsimp only
        exact (hres allowPo).symm
      | none =>
        rw [ha] at hspec
        simp only [Option.getD_none]
        unfold resolve?
        rw [hspec]
    | poly id ts cs trs =>
      rw [inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
      rw [subst_poly]
      have hlist := resolveList?_subst pc κ_caller κ_callee tySub cSub trSub assocSub fuel
        htyLen hty htrLen htr hassoc ts true hbd.1
      have htrs := resolveTraitArgs?_subst pc κ_caller κ_callee tySub cSub trSub assocSub
        htrLen htr trs hbd.2
      unfold resolve?
      rw [hlist, htrs]
    | stripTrees inner =>
      have ih := resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub fuel
        htyLen hty htrLen htr hassoc inner allowPo hbd
      simp only [subst_stripTrees, resolve?, ih]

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
        ∀ allowPo, resolve? T pc κ_caller a allowPo fuel =
          if I.resolvedTy.isPointeeOnly && !allowPo then
            throw s!"pointee-only base type arg {i} cannot be used by value"
          else Pure.pure I.resolvedTy)
      (htrLen : κ_callee.traitArgs.length = trSub.length)
      (htr : ∀ (c : Nat) (s : TraitClauseSpec T GF pc) (ta : TraitArg TyApp),
        κ_callee.traitArgs[c]? = some s → trSub[c]? = some ta →
        TraitArg.resolve? κ_caller ta = Pure.pure s.resolvedRef)
      (hassoc : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
        match assocSub c aid with
        | some a =>
          ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
            ∀ allowPo, resolve? T pc κ_caller a allowPo fuel =
              if I.resolvedTy.isPointeeOnly && !allowPo then
                throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
              else Pure.pure I.resolvedTy
        | none =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c]?.bind (·.assocSem aid))
      (ts : List TyApp) (allowPo : Bool)
      (hbd : ∀ t ∈ ts, t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) :
      resolveList? T pc κ_callee ts allowPo fuel =
        resolveList? T pc κ_caller (ts.map (subst tySub cSub trSub assocSub)) allowPo fuel := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      have ht := resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub fuel
        htyLen hty htrLen htr hassoc t allowPo (hbd t (by simp))
      have hts := resolveList?_subst pc κ_caller κ_callee tySub cSub trSub assocSub fuel
        htyLen hty htrLen htr hassoc ts allowPo (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, resolveList?, ht, hts]
end

end TyApp

end TyAppSection

/-! ## Section 1b: Shared Pure Helpers for `.TraitType` & `TraitArg` Construction -/

section TraitTypeHelpers

/-- `true` only for pure scalar types (`Bool`, `Int`, `()`, `VTablePtr`) where
    `concretizesResolvedTy` is exact (covers `Pointee::Metadata`). -/
def isPureScalarTy : Ty → Bool
  | .Bool => true
  | .Int _ => true
  | .Tuple [] _ none => true
  | .Ptr (.VTablePtr _) => true
  | _ => false

/-- Resolve polymorphic const and trait-reference arguments under a monomorphization environment. -/
def resolveConstsAndTraits (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (cArgs : List PolyConst) (trArgs : List TraitRefId) (fuel : Nat := 63) :
    Except String (List Int × List ResolvedTraitRef) := do
  let mConsts ← forIn cArgs ([] : List Int) fun c acc =>
    return ForInStep.yield (acc ++ [← resolveConstInt? T bundle env c fuel])
  let rTraits ← forIn trArgs ([] : List ResolvedTraitRef) fun tr acc =>
    return ForInStep.yield (acc ++ [← resolveTraitRef? T bundle env tr fuel])
  Pure.pure (mConsts, rTraits)

/-- Construct a syntactic `TraitArg TyApp` for `trId` and its resolved ref `rTr` under
    `(tyApps, cArgs, trArgs)`, preserving clause variables and concrete impl associated types. -/
def buildTraitArg (bundle : PolyBundle) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (trId : TraitRefId) (rTr : ResolvedTraitRef) :
    TraitArg TyApp :=
  match getTraitRefDef? bundle trId with
  | .ok (.Clause 0 c _) =>
    match trArgs[c]? with
    | some ta => ta
    | none => .concrete rTr []
  | .ok (.TraitImpl implId _ tArgs _ _) =>
    match rTr with
    | .Impl implId' _ implConsts implTrs =>
      if implId == implId' then
        match findTraitImpl? bundle implId with
        | .ok timpl =>
          .concrete rTr (timpl.types.map fun (aid, pty) =>
            (aid, TyApp.poly pty (tArgs.map fun tid => TyApp.poly tid tyApps cArgs trArgs)
              implConsts (implTrs.map fun r => .concrete r [])))
        | .error _ => .concrete rTr []
      else .concrete rTr []
    | _ => .concrete rTr []
  | _ => .concrete rTr []

/-- Map `buildTraitArg` pairwise over `(trIds.zip rTrs)`. -/
def buildTraitArgs (bundle : PolyBundle) (tyApps : List TyApp) (cArgs : List Int)
    (trArgs : List (TraitArg TyApp)) (trIds : List TraitRefId) (rTrs : List ResolvedTraitRef) :
    List (TraitArg TyApp) :=
  (trIds.zip rTrs).map fun (trId, rTr) =>
    buildTraitArg bundle tyApps cArgs trArgs trId rTr

/-- Canonical syntactic sub-applications for an ADT's type arguments `tArgs`,
    wrapping parameters that do not require `poTree` in `TyApp.stripTrees` to match `resolvePoly?`. -/
def mkAdtSubApps (bundle : PolyBundle) (adt : PolyAdtDecl) (tArgs : List PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp)) : List TyApp :=
  tArgs.zipIdx.map fun (tid, idx) =>
    let app := TyApp.poly tid tyApps cArgs trArgs
    if bundle.hasPointeeOnly && adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true) then
      app
    else TyApp.stripTrees app

theorem mkAdtSubApps_length (bundle : PolyBundle) (adt : PolyAdtDecl) (tArgs : List PolyTyId)
    (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp)) :
    (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs).length = tArgs.length := by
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
    (htr : ∀ ta ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T prog ta) :
    ∀ x ∈ mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs, TyApp.TraitRefsWf T prog x := by
  intro x hx
  simp only [mkAdtSubApps, List.mem_map] at hx
  rcases hx with ⟨⟨tid, idx⟩, _, rfl⟩
  split <;> simp only [TyApp.traitRefsWf_stripTrees, TyApp.traitRefsWf_poly] <;> exact ⟨hty, htr⟩

theorem mkAdtSubApps_inBounds {nTy nTr : Nat}
    (bundle : PolyBundle) (adt : PolyAdtDecl) (tArgs : List PolyTyId)
    {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, t.inBounds nTy nTr = true)
    (htr : ∀ ta ∈ trArgs, TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true) :
    ∀ x ∈ mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs, x.inBounds nTy nTr = true := by
  intro x hx
  simp only [mkAdtSubApps, List.mem_map] at hx
  rcases hx with ⟨⟨tid, idx⟩, _, rfl⟩
  split <;> simp only [TyApp.inBounds_stripTrees, TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true] <;>
    exact ⟨hty, htr⟩

theorem mkAdtSubApps_subst (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (bundle : PolyBundle) (adt : PolyAdtDecl)
    (tArgs : List PolyTyId) (tyApps : List TyApp) (cArgs : List Int) (trArgs : List (TraitArg TyApp)) :
    (mkAdtSubApps bundle adt tArgs tyApps cArgs trArgs).map (TyApp.subst tySub cSub trSub assocSub) =
      mkAdtSubApps bundle adt tArgs (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) := by
  simp only [mkAdtSubApps, List.map_map, Function.comp_def]
  refine List.map_congr_left fun ⟨tid, idx⟩ _ => ?_
  dsimp only
  split <;> simp [TyApp.subst_poly, TyApp.subst_stripTrees]

private theorem except_bind_ok_h {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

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
    obtain ⟨r0, hr0, h1⟩ := except_bind_ok_h h
    obtain ⟨rs', hrs', h2⟩ := except_bind_ok_h h1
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
        return ForInStep.yield (acc ++ [← resolveTraitRef? T pc.bundle
          { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs0 } tr fuel])) = .ok res →
      ∃ ys, res = acc ++ ys ∧
        TyApp.resolveTraitArgs? T pc κ (buildTraitArgs pc.bundle tyApps cArgs trArgs trIds ys) = .ok ys
  | [], acc, res, hfor => by
    simp only [List.forIn_nil, Pure.pure, Except.pure, Except.ok.injEq] at hfor
    exact ⟨[], by simp [hfor], rfl⟩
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
        unfold buildTraitArg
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
                    rw [hgetr] at hr; simp only [Pure.pure, Except.pure, Except.ok.injEq] at hr; subst hr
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
  obtain ⟨_, _, h1⟩ := except_bind_ok_h hct
  obtain ⟨rTrs', hfor, h2⟩ := except_bind_ok_h h1
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨_, hrTrs⟩ := h2; subst hrTrs
  obtain ⟨ys, hys, hres⟩ := resolveTraitArgs?_buildTraitArgs_of_forIn κ tyApps htrArgs fuel trIds [] rTrs' hfor
  simp only [List.nil_append] at hys; subst hys; exact hres

theorem buildTraitArg_traitRefsWf {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, TyApp.TraitRefsWf T prog t)
    (htr : ∀ ta ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T prog ta)
    (trId : TraitRefId) (rTr : ResolvedTraitRef) (hrWf : LLBC.Poly.ResolvedTraitRefWf T prog rTr) :
    TyApp.TraitRefsWf.TraitRefsWfTraitArg T prog (buildTraitArg bundle tyApps cArgs trArgs trId rTr) := by
  unfold buildTraitArg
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
    | TraitImpl implId _ tArgs _ _ =>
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
            · rintro tr' htr'; simp only [List.mem_map] at htr'; rcases htr' with ⟨r0, hr0, rfl⟩
              rw [TyApp.traitRefsWfTraitArg_concrete]
              simp only [LLBC.Poly.ResolvedTraitRefWf, LLBC.Poly.ResolvedTraitRefAll] at hrWf
              exact ⟨hrWf.2 r0 hr0, fun _ hmem => by cases hmem⟩
        · exact ⟨hrWf, trivial⟩
      | _ => exact ⟨hrWf, trivial⟩
    | _ => exact ⟨hrWf, trivial⟩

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

theorem buildTraitArg_inBounds {nTy nTr : Nat}
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int} {trArgs : List (TraitArg TyApp)}
    (hty : ∀ t ∈ tyApps, t.inBounds nTy nTr = true)
    (htr : ∀ ta ∈ trArgs, TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true)
    (trId : TraitRefId) (rTr : ResolvedTraitRef) :
    TyApp.inBounds.inBoundsTraitArg nTy nTr (buildTraitArg bundle tyApps cArgs trArgs trId rTr) = true := by
  unfold buildTraitArg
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
    | TraitImpl implId _ tArgs _ _ =>
      cases rTr with
      | Impl _ _ _ _ =>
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
            · rintro tr' htr'; simp only [List.mem_map] at htr'; rcases htr' with ⟨r0, _, rfl⟩; simp
        · simp
      | _ => simp
    | _ => simp

theorem buildTraitArgs_inBounds {nTy nTr : Nat}
    {bundle : PolyBundle} {tyApps : List TyApp} {cArgs : List Int}
    {trArgs : List (TraitArg TyApp)} {trIds : List TraitRefId} {rTrs : List ResolvedTraitRef}
    (hty : ∀ t ∈ tyApps, t.inBounds nTy nTr = true)
    (htr : ∀ ta ∈ trArgs, TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true) :
    ∀ ta ∈ buildTraitArgs bundle tyApps cArgs trArgs trIds rTrs,
      TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true := by
  rintro ta hta; simp only [buildTraitArgs, List.mem_map] at hta
  rcases hta with ⟨⟨trId, rTr⟩, _, rfl⟩; exact buildTraitArg_inBounds hty htr trId rTr

theorem buildTraitArg_subst (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp) (bundle : PolyBundle) (tyApps : List TyApp)
    (cArgs : List Int) (trArgs : List (TraitArg TyApp)) (trId : TraitRefId) (rTr : ResolvedTraitRef) :
    TyApp.subst.substTraitArg tySub cSub trSub assocSub
        (buildTraitArg bundle tyApps cArgs trArgs trId rTr) =
      buildTraitArg bundle (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
        (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)) trId rTr := by
  unfold buildTraitArg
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
          | ok _ => simp only [TyApp.substTraitArg_concrete, List.map_map, Function.comp_def, TyApp.subst_poly, List.map_nil]
        · simp
      | _ => simp
    | _ => simp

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
    environment `(rTys, cArgs, rTrs)`. -/
def resolveTraitTypeApp? (T : Type) [Target T] (bundle : PolyBundle)
    (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (trId : TraitRefId) (assocId : Nat)
    (extraTys : List PolyTyId) (extraConsts : List PolyConst) (extraTrs : List TraitRefId) :
    Option TyApp :=
  match getTraitRefDef? bundle trId with
  | .ok (.Clause depth c _) =>
    if depth == 0 && extraTys.isEmpty && extraConsts.isEmpty && extraTrs.isEmpty then
      match trArgs[c]? with
      | some (.clause c') => some (.assoc c' assocId)
      | some (.concrete _ assocTys) => (assocTys.find? (·.1 == assocId)).map (·.2)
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
        some (.poly assocPolyTy
          ((tArgs ++ extraTys).map fun tid => TyApp.poly tid tyApps cArgs trArgs)
          mConsts'
          (buildTraitArgs bundle tyApps cArgs trArgs (trArgs' ++ extraTrs) rTraits'))
      | none => none
    | _, _ => none
  | _ => none

private theorem resolveConstsAndTraits_wf {T : Type} [Target T] {prog : Program}
    {bundle : PolyBundle} (hOracle : OracleValid T prog bundle) (hBundle : BundlePolyTysWf T prog bundle)
    {env : MonoEnv} (henv : LLBC.Poly.MonoEnvWf T prog env)
    {cArgs : List PolyConst} {trIds : List TraitRefId}
    {mConsts : List Int} {rTrs : List ResolvedTraitRef} {fuel : Nat}
    (hct : resolveConstsAndTraits T bundle env cArgs trIds fuel = .ok (mConsts, rTrs)) :
    ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefWf T prog r := by
  unfold resolveConstsAndTraits at hct
  obtain ⟨_, _, h1⟩ := except_bind_ok_h hct
  obtain ⟨rTrs', hfor, h2⟩ := except_bind_ok_h h1
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2; obtain ⟨_, hr⟩ := h2; subst hr
  have hgen : ∀ (xs : List TraitRefId) (acc res : List ResolvedTraitRef),
      (∀ r ∈ acc, LLBC.Poly.ResolvedTraitRefWf T prog r) →
      (forIn xs acc fun tr acc => do
        return ForInStep.yield (acc ++ [← resolveTraitRef? T bundle env tr fuel])) = .ok res →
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

theorem resolveTraitTypeApp?_traitRefsWf {T : Type} [Target T] (pc : ProgCtx T)
    {rTys : List ResolvedTy} {tyApps : List TyApp} {cArgs : List Int}
    {rTrs : List ResolvedTraitRef} {trArgs : List (TraitArg TyApp)}
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId} {a : TyApp}
    (hrTys : ∀ r ∈ rTys, LLBC.Poly.ResolvedTyWf T pc.env.prog r)
    (hrTrs : ∀ r ∈ rTrs, LLBC.Poly.ResolvedTraitRefWf T pc.env.prog r)
    (hty : ∀ t ∈ tyApps, TyApp.TraitRefsWf T pc.env.prog t)
    (htr : ∀ ta ∈ trArgs, TyApp.TraitRefsWf.TraitRefsWfTraitArg T pc.env.prog ta)
    (h : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
      trId assocId extraTys extraConsts extraTrs = some a) :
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
            rw [TyApp.traitRefsWf_poly]
            refine ⟨fun t ht => ?_, buildTraitArgs_traitRefsWf hty htr
              (resolveConstsAndTraits_wf pc.oracleValid pc.polyTysWf ⟨hrTys, hrTrs⟩ hct)⟩
            simp only [List.mem_map] at ht; rcases ht with ⟨tid, _, rfl⟩
            rw [TyApp.traitRefsWf_poly]; exact ⟨hty, htr⟩
    | _ => simp at h

theorem resolveTraitTypeApp?_inBounds {T : Type} [Target T] {nTy nTr : Nat} (bundle : PolyBundle)
    {rTys : List ResolvedTy} {tyApps : List TyApp} {cArgs : List Int}
    {rTrs : List ResolvedTraitRef} {trArgs : List (TraitArg TyApp)}
    {trId : TraitRefId} {assocId : Nat}
    {extraTys : List PolyTyId} {extraConsts : List PolyConst} {extraTrs : List TraitRefId} {a : TyApp}
    (hty : ∀ t ∈ tyApps, t.inBounds nTy nTr = true)
    (htr : ∀ ta ∈ trArgs, TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true)
    (h : resolveTraitTypeApp? T bundle rTys tyApps cArgs rTrs trArgs
      trId assocId extraTys extraConsts extraTrs = some a) :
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
            rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
            refine ⟨fun t ht => ?_, buildTraitArgs_inBounds hty htr⟩
            simp only [List.mem_map] at ht; rcases ht with ⟨tid, _, rfl⟩
            rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hty, htr⟩
    | _ => simp at h

theorem resolveTraitTypeApp?_subst {T : Type} [Target T] {nTy nTr : Nat} (bundle : PolyBundle)
    (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
    (assocSub : Nat → Nat → Option TyApp)
    (rTys : List ResolvedTy) (tyApps : List TyApp) (cArgs : List Int)
    (rTrs : List ResolvedTraitRef) (trArgs : List (TraitArg TyApp))
    (trId : TraitRefId) (assocId : Nat)
    (extraTys : List PolyTyId) (extraConsts : List PolyConst) (extraTrs : List TraitRefId)
    (htrLen : nTr ≤ trSub.length)
    (hbdTr : ∀ ta ∈ trArgs, TyApp.inBounds.inBoundsTraitArg nTy nTr ta = true) :
    let tyApps' := tyApps.map (TyApp.subst tySub cSub trSub assocSub)
    let trArgs' := trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)
    match resolveTraitTypeApp? T bundle rTys tyApps cArgs rTrs trArgs
            trId assocId extraTys extraConsts extraTrs with
    | none =>
      resolveTraitTypeApp? T bundle rTys tyApps' cArgs rTrs trArgs'
        trId assocId extraTys extraConsts extraTrs = none
    | some a =>
      (resolveTraitTypeApp? T bundle rTys tyApps' cArgs rTrs trArgs'
        trId assocId extraTys extraConsts extraTrs =
          some (a.subst tySub cSub trSub assocSub)) ∨
      (∃ c', a = .assoc c' assocId ∧ c' < nTr ∧
        match trSub[c']? with
        | some (.clause c'') =>
          resolveTraitTypeApp? T bundle rTys tyApps' cArgs rTrs trArgs'
            trId assocId extraTys extraConsts extraTrs = some (.assoc c'' assocId)
        | some (.concrete _ assocTys') =>
          resolveTraitTypeApp? T bundle rTys tyApps' cArgs rTrs trArgs'
            trId assocId extraTys extraConsts extraTrs =
              (assocTys'.find? (·.1 == assocId)).map (·.2)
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
            | some p => left; rfl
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
          | some _ => left; simp only [TyApp.subst_poly, List.map_map, Function.comp_def, buildTraitArgs_subst]
    | _ => simp

end TraitTypeHelpers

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

private def ofAbsValDecBytes : List AbsVal → Option (List (List ByteVal))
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

/-- Fuel-stability condition for `PolyBundle`: `resolvePoly?` at any `fuel ≥ 60` agrees with `fuel + 1`
    (automatic for all bundles whose type-nesting depth is `< 60`). -/
def BundleFuelStable (T : Type) [Target T] (bundle : PolyBundle) : Prop :=
  ∀ env id allowPo fuel r, 60 ≤ fuel →
    MiniRust.Poly.resolvePoly? T bundle env id allowPo fuel = .ok r →
    MiniRust.Poly.resolvePoly? T bundle env id allowPo (fuel + 1) = .ok r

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

private theorem except_bind_ok_local2 {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases hx : x with
  | error e => simp [hx, bind, Except.bind] at h
  | ok a => simp [hx, bind, Except.bind] at h; exact ⟨a, rfl, h⟩

private theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {a : α} {b : β}
    (hx : x = .ok a) (hf : f a = .ok b) : (x >>= f) = .ok b := by
  simp only [hx, bind, Except.bind, hf]

private theorem match_adtKind_not_alias {α : Type} (k : PolyAdtKind)
    (f : PolyTyId → α) (b : α) (h : ∀ inner, k ≠ .Alias inner) :
    (match k with | .Alias inner => f inner | _ => b) = b := by
  cases k with
  | Alias inner => exact absurd rfl (h inner)
  | Struct _ | Union _ | Enum _ | Opaque => rfl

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

/-- Monotonicity of `resolvePoly?` from `allowPo = false` to `allowPo = true` at the same fuel,
    generalized over `needSelfTrees` and `needNicheTree`. -/
private theorem resolvePoly?_allowPo_mono_gen {T : Type} [Target T] {bundle : PolyBundle} :
    ∀ (fuel : Nat) (env : MonoEnv) (id : PolyTyId) (allowPo needSelfTrees needNicheTree : Bool) (r : ResolvedTy),
      MiniRust.Poly.resolvePoly? T bundle env id allowPo fuel needSelfTrees needNicheTree = .ok r →
      MiniRust.Poly.resolvePoly? T bundle env id true fuel needSelfTrees needNicheTree = .ok r
  | 0, _, _, _, _, _, _, h => by
    unfold MiniRust.Poly.resolvePoly? at h ⊢
    simp [throw, throwThe, MonadExceptOf.throw] at h
  | fuel' + 1, env, id, allowPo, needSelfTrees, needNicheTree, r, h => by
    cases allowPo
    · unfold MiniRust.Poly.resolvePoly? at h ⊢
      obtain ⟨pty, hget, hrest⟩ := except_bind_ok_local2 h
      clear h
      rw [hget]
      dsimp only [bind, Except.bind] at hrest ⊢
      cases pty with
      | Int _ | Bool | Char | RawByte | Ref _ _ | RawPtr _
      | FnDef | FnPtr | Never | PtrMetadata _ | DynMetadata _ | VTablePtr _
      | DynTrait _ _ _ _ _ | Unsupported _ =>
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
            exact except_box_alloc_step _ _ _ r (resolvePoly?_allowPo_mono_gen fuel' env allocId false false false) hrest
          | ok ptyA =>
            rw [hga] at hrest; try dsimp only at hrest ⊢
            cases ptyA with
            | Adt adtId tArgs cArgs _ =>
              try dsimp only at hrest ⊢
              cases hfa : findAdt? bundle adtId with
              | error _ =>
                rw [hfa] at hrest; try dsimp only at hrest ⊢
                exact except_box_alloc_step _ _ _ r (resolvePoly?_allowPo_mono_gen fuel' env allocId false false false) hrest
              | ok aAdt =>
                rw [hfa] at hrest; try dsimp only at hrest ⊢
                cases hkA : aAdt.kind with
                | Alias _ =>
                  rw [hkA] at hrest
                  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
                  exact except_box_alloc_step _ _ _ r (resolvePoly?_allowPo_mono_gen fuel' env allocId false false false) hrest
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
                    exact except_box_alloc_step _ _ _ r (resolvePoly?_allowPo_mono_gen fuel' env allocId false false false) hrest
            | _ =>
              try dsimp only at hrest ⊢
              exact except_box_alloc_step _ _ _ r (resolvePoly?_allowPo_mono_gen fuel' env allocId false false false) hrest
      | Array elem count =>
        dsimp only at hrest ⊢
        obtain ⟨mCount, hmCount, hrest0⟩ := except_bind_ok_local2 hrest
        rw [hmCount]; dsimp only at hrest0 ⊢
        by_cases hneg : mCount < 0
        · simp [hneg, throw, throwThe, MonadExceptOf.throw] at hrest0
        · simp only [hneg, ↓reduceIte] at hrest0 ⊢
          obtain ⟨rElem, helem, hrest1⟩ := except_bind_ok_local2 hrest0
          have helem' := resolvePoly?_allowPo_mono_gen fuel' env elem (false || mCount == 0) needSelfTrees needNicheTree rElem helem
          simp only [Bool.true_or] at helem' ⊢
          rw [helem']; exact hrest1
      | Slice elem =>
        dsimp only at hrest ⊢
        obtain ⟨rElem, helem, hrest1⟩ := except_bind_ok_local2 hrest
        have helem' := resolvePoly?_allowPo_mono_gen fuel' env elem false needSelfTrees false rElem helem
        rw [helem']; exact hrest1
      | Pattern base patOpt =>
        dsimp only at hrest ⊢
        obtain ⟨rBase, hbase, hrest1⟩ := except_bind_ok_local2 hrest
        have hbase' := resolvePoly?_allowPo_mono_gen fuel' env base false needSelfTrees needNicheTree rBase hbase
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
        obtain ⟨rRef, href, hrest1⟩ := except_bind_ok_local2 hrest
        rw [href]; dsimp only at hrest1 ⊢
        cases rRef with
        | Impl implId implTys implConsts implTrs =>
          dsimp only at hrest1 ⊢
          obtain ⟨timpl, hti, hrest2⟩ := except_bind_ok_local2 hrest1
          rw [hti]; dsimp only at hrest2 ⊢
          split at hrest2
          · obtain ⟨rExtra, hex, hrest3⟩ := except_bind_ok_local2 hrest2
            obtain ⟨mExtraConsts, hmc, hrest4⟩ := except_bind_ok_local2 hrest3
            obtain ⟨rExtraTrs, hrtr, hrec⟩ := except_bind_ok_local2 hrest4
            rw [hex]; dsimp only
            rw [hmc]; dsimp only
            rw [hrtr]; dsimp only
            exact resolvePoly?_allowPo_mono_gen fuel'
              { tyArgs := implTys ++ rExtra
                constArgs := implConsts ++ mExtraConsts
                traitArgs := implTrs ++ rExtraTrs }
              _ false needSelfTrees needNicheTree r hrec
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
        | Dyn tid _ _ assocs _ superPath assocArgKeys assocValKeys nonSelfArgKey? =>
          dsimp only at hrest1 ⊢
          cases hf : lookupDynAssocWithArgsKey? ResolvedTy.beqExact assocs assocArgKeys assocValKeys tid assocId superPath nonSelfArgKey? with
          | none => rw [hf] at hrest1; exact hrest1
          | some p =>
            rw [hf] at hrest1; dsimp only at hrest1 ⊢
            split at hrest1
            · simp [throw, throwThe, MonadExceptOf.throw] at hrest1
            · simpa using hrest1
        | NoopDestruct | UnknownDestruct | UnsupportedDynAssocBound _ => exact hrest1
      | Adt declId tArgs cArgs trArgs =>
        obtain ⟨adt, hadt, hrest1⟩ := except_bind_ok_local2 hrest
        dsimp only; rw [hadt]
        obtain ⟨rTys, hforT, hrest2⟩ := except_bind_ok_local2 hrest1
        obtain ⟨mConsts, hmConsts, hrest3⟩ := except_bind_ok_local2 hrest2
        obtain ⟨rTraits, hrTraits, hrest4⟩ := except_bind_ok_local2 hrest3
        dsimp only [bind, Except.bind]
        refine except_bind_eq_ok (a := rTys) ?_ ?_
        · refine forIn_list_congr_ok tArgs.zipIdx [] rTys _ _ ?_ hforT
          intro p _ b res' hfx
          try dsimp only at hfx ⊢
          cases hres : MiniRust.Poly.resolvePoly? T bundle env p.1
              (false || !adtUsesTypeVarByValue bundle adt p.2) fuel'
              (needSelfTrees && bundle.hasPointeeOnly &&
                adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true with
          | error err =>
            rw [hres] at hfx
            dsimp only at hfx
            split at hfx <;> try (split at hfx <;> simp [throw, throwThe, MonadExceptOf.throw] at hfx)
            simp [throw, throwThe, MonadExceptOf.throw] at hfx
          | ok r1 =>
            have hr1' := resolvePoly?_allowPo_mono_gen fuel' env p.1
              (false || !adtUsesTypeVarByValue bundle adt p.2)
              (needSelfTrees && bundle.hasPointeeOnly &&
                adtUsesTypeVarByValue bundle adt p.2 (includeZeroArray := true)) true r1 hres
            simp only [Bool.true_or] at hr1' ⊢
            rw [hres] at hfx
            rw [hr1']
            exact hfx
        refine except_bind_eq_ok hmConsts ?_
        refine except_bind_eq_ok hrTraits ?_
        cases hkind : adt.kind with
        | Alias inner =>
          rw [hkind] at hrest4; dsimp only at hrest4 ⊢
          exact resolvePoly?_allowPo_mono_gen fuel'
            { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner false needSelfTrees needNicheTree r hrest4
        | Struct _ | Union _ | Enum _ | Opaque =>
          rw [hkind] at hrest4; dsimp only at hrest4 ⊢
          cases hl : bundle.oracle.lookup? declId (rTys.map (·.ty)) mConsts (rTys.map (·.pointee)) rTraits
              (rTys.map (·.isPointeeOnly)) (normNicheTrees (rTys.map (·.nicheTree)))
              (normDynAssocs (rTys.map (·.dynAssocs)))
              (normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys)))
              (rTys.map (·.dynAssocValKeys)) (rTys.map (·.nominalKey))
              (normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)) with
          | none => rw [hl] at hrest4; dsimp only at hrest4 ⊢; exact hrest4
          | some entry =>
            rw [hl] at hrest4; dsimp only at hrest4 ⊢
            cases hpo : entry.pointeeOnly with
            | true =>
              rw [hpo] at hrest4
              simp [throw, throwThe, MonadExceptOf.throw] at hrest4
            | false =>
              rw [hpo] at hrest4
              simpa only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hrest4
    · exact h

/-- Monotonicity of `resolvePoly?` from `allowPo = false` to `allowPo = true` at the same fuel. -/
theorem resolvePoly?_allowPo_mono {T : Type} [Target T] {bundle : PolyBundle} :
    ∀ (fuel : Nat) (env : MonoEnv) (id : PolyTyId) (allowPo : Bool) (r : ResolvedTy),
      MiniRust.Poly.resolvePoly? T bundle env id allowPo fuel = .ok r →
      MiniRust.Poly.resolvePoly? T bundle env id true fuel = .ok r :=
  fun fuel env id allowPo r h => resolvePoly?_allowPo_mono_gen fuel env id allowPo true true r h

/-! ### `concretizesApp` & `concretizesPoly` -/

private theorem resolvePoly?_adt_consts_traits {T : Type} [Target T] {bundle : PolyBundle}
    {env : MonoEnv} {cArgs : List PolyConst} {trArgs : List TraitRefId}
    {mConsts : List Int} {rTraits : List ResolvedTraitRef} {fuel : Nat}
    (hforC :
      (forIn cArgs ([] : List Int) fun c acc => do
        return ForInStep.yield (acc ++ [← resolveConstInt? T bundle env c fuel])) = .ok mConsts)
    (hforTr :
      (forIn trArgs ([] : List ResolvedTraitRef) fun tr acc => do
        return ForInStep.yield (acc ++ [← resolveTraitRef? T bundle env tr fuel])) = .ok rTraits) :
    resolveConstsAndTraits T bundle env cArgs trArgs fuel = .ok (mConsts, rTraits) := by
  unfold resolveConstsAndTraits
  simp only [bind, Except.bind, Pure.pure, Except.pure] at hforC hforTr ⊢
  rw [hforC]; dsimp only
  rw [hforTr]

mutual
  /-- Non-recursive high-level value concretization `concretizesApp κ t v mv`, defined by
      structural recursion on `(sizeOf v, aliasFuel, sizeOf t)`. -/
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
    | .stripTrees inner =>
      concretizesApp κ inner v mv aliasFuel
    | .poly id tyApps cArgs trArgs =>
      match TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64,
            TyApp.resolveList? T pc κ tyApps true 64,
            TyApp.resolveTraitArgs? T pc κ trArgs,
            getPolyTy? pc.bundle id with
      | .ok rty, .ok rTys, .ok rTrs, .ok pty =>
        let monoEnv : MonoEnv := { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs }
        match pty with
        | .Int it => iprop(∃ n : Int, ⌜v = .int n ∧ mv = .Int n ∧ it.canRepresent n = true⌝)
        | .Bool => iprop(∃ b : Bool, ⌜v = .bool b ∧ mv = .Bool b⌝)
        | .Char =>
          iprop(∃ c : UInt32,
            ⌜v = .char c ∧ mv = .Int (Int.ofNat c.toNat) ∧
              [(0xD800, 0xE000), (0x110000, 0x100000000)].any
                (fun (s, e) => s ≤ Int.ofNat c.toNat && Int.ofNat c.toNat < e) = false⌝)
        | .RawByte => iprop(∃ b : ByteVal, ⌜v = .rawByte b ∧ mv = .Union [[b]]⌝)
        | .FnDef => iprop(⌜v = .fnDef ∧ mv = .Tuple []⌝)
        | .FnPtr =>
          iprop(∃ p : MrThinPtr, ⌜v = .fnPtr p ∧ mv = .Ptr (p.widen none)⌝ ∗
            val_valid T pc.env (.Ptr (p.widen none)) rty.ty)
        | .RawPtr _ | .DynMetadata _ | .VTablePtr _ =>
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
                concretizesList κ aliasFuel (List.replicate vs.length (.poly elem tyApps cArgs trArgs)) vs mvs)
            | _, _ => iprop(⌜False⌝)
          | _ => iprop(⌜False⌝)
        | .Pattern base _ =>
          match aliasFuel with
          | 0 => iprop(⌜False⌝)
          | aliasFuel' + 1 =>
            iprop(concretizesApp κ (.poly base tyApps cArgs trArgs) v mv aliasFuel' ∗
              val_valid T pc.env mv rty.ty)
        | .TypeVar depth vid =>
          if depth == 0 then
            match harg : tyApps[vid]? with
            | some a =>
              have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
              concretizesApp κ a v mv aliasFuel
            | none => iprop(⌜False⌝)
          else iprop(⌜False⌝)
        | .TraitType trId assocId extraTys extraConsts extraTrs =>
          match aliasFuel with
          | 0 => iprop(⌜False⌝)
          | aliasFuel' + 1 =>
            match resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                    trId assocId extraTys extraConsts extraTrs with
            | some a =>
              iprop(⌜TyApp.resolve? T pc κ a false 64 = .ok rty⌝ ∗
                concretizesApp κ a v mv aliasFuel')
            | none =>
              if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
              else iprop(⌜False⌝)
        | .Adt declId tArgs cArgs' trArgs' =>
          match findAdt? pc.bundle declId,
                resolveConstsAndTraits T pc.bundle monoEnv cArgs' trArgs' 63 with
          | .ok adt, .ok (mConsts', rTraits') =>
            let subApps := mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs
            let subTrs := buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'
            match adt.kind with
            | .Alias inner =>
              match aliasFuel with
              | 0 => iprop(⌜False⌝)
              | aliasFuel' + 1 =>
                iprop(⌜TyApp.resolve? T pc κ (.poly inner subApps mConsts' subTrs) false 64 = .ok rty⌝ ∗
                  concretizesApp κ (.poly inner subApps mConsts' subTrs) v mv aliasFuel')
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
                else if adt.isUnsafeCell then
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
        | .Slice _ | .DynTrait _ _ _ _ _ | .Unsupported _ => iprop(⌜False⌝)
      | _, _, _, _ => iprop(⌜False⌝)
  termination_by (aliasFuel, sizeOf v, sizeOf t, 1)
  decreasing_by
    all_goals
      try simp only [LLBCVal.array.sizeOf_spec, LLBCVal.tuple.sizeOf_spec, LLBCVal.variant.sizeOf_spec,
        TyApp.poly.sizeOf_spec, TyApp.stripTrees.sizeOf_spec] at *
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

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
      obtain ⟨rTys, hlist, hrest⟩ := except_bind_ok_local2 h
      obtain ⟨rTrs, htrs, hres⟩ := except_bind_ok_local2 hrest
      rw [hlist]; dsimp only [bind, Except.bind]
      rw [htrs]; dsimp only [bind, Except.bind]
      exact resolvePoly?_allowPo_mono fuel
        { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } id false r hres
    | stripTrees inner =>
      unfold TyApp.resolve? at h ⊢
      cases hres : TyApp.resolve? T pc κ inner false fuel with
      | error _ => rw [hres] at h; cases h
      | ok r0 =>
        rw [hres] at h
        simp only [Except.map, Except.ok.injEq] at h
        subst h
        have htrue := TyApp.resolve?_allowPo_mono pc κ hres
        rw [htrue]; rfl
  · exact h

/-! ### Persistent Instances for `concretizesApp` & `concretizesList` -/

mutual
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
    | stripTrees inner =>
      unfold concretizesApp
      exact concretizesApp_persistent κ inner v mv aliasFuel
    | poly id tyApps cArgs trArgs =>
      unfold concretizesApp
      cases TyApp.resolve? T pc κ (.poly id tyApps cArgs trArgs) false 64 with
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
              | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _ | VTablePtr _ | Never
              | Box _ _ | Slice _ | DynTrait _ _ _ _ _ | Unsupported _ => dsimp only; infer_instance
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
                      trId assocId extraTys extraConsts extraTrs with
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
                          (concretizesList κ aliasFuel (List.replicate vs.length (.poly elem tyApps cArgs trArgs)) vs mvs) :=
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
                  haveI := concretizesApp_persistent κ (.poly base tyApps cArgs trArgs) v mv aliasFuel'
                  infer_instance
              | TypeVar depth vid =>
                dsimp only
                split
                · cases harg : tyApps[vid]? with
                  | none => infer_instance
                  | some a =>
                    have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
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
                          (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
                            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                          v mv aliasFuel'
                        infer_instance
                    | Struct fields =>
                      dsimp only
                      cases sem.adtEnv declId with
                      | some entry =>
                        dsimp only
                        cases TyApp.resolveList? T pc κ (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) true 64 with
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
                              (fields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
                                (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))) vs mvs
                            infer_instance
                    | Enum variants =>
                      dsimp only
                      cases sem.adtEnv declId with
                      | some entry =>
                        dsimp only
                        cases TyApp.resolveList? T pc κ (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) true 64 with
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
                                        (vFields.map (fun fid => TyApp.poly fid (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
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
                        cases TyApp.resolveList? T pc κ (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) true 64 with
                        | error _ => infer_instance
                        | ok _ =>
                          dsimp only
                          split
                          · infer_instance
                          · cases aliasFuel <;> infer_instance
                      | none => dsimp only; split <;> first | infer_instance | (split <;> infer_instance)
  termination_by (aliasFuel, sizeOf v, sizeOf t, 1)
  decreasing_by
    all_goals
      try simp only [LLBCVal.array.sizeOf_spec, LLBCVal.tuple.sizeOf_spec, LLBCVal.variant.sizeOf_spec,
        TyApp.poly.sizeOf_spec, TyApp.stripTrees.sizeOf_spec] at *
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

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
    obtain ⟨r0, hr0, hrest⟩ := except_bind_ok_local2 h
    obtain ⟨rs', hrs', hret⟩ := except_bind_ok_local2 hrest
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
  obtain ⟨r0, hr0, hret⟩ := except_bind_ok_local2 hr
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

private theorem resolveList?_length {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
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
    obtain ⟨_, _, h1⟩ := except_bind_ok_local2 h
    obtain ⟨_, h2, h3⟩ := except_bind_ok_local2 h1
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at h3
    subst h3
    simp [resolveList?_length pc κ h2]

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
       else if adt.isUnsafeCell then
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
    unfold concretizesApp; rw [ha_false]; dsimp only
    iintro %h; cases h
  | .stripTrees inner, rty, _, hatrue, hnotpo, ha_false => by
    unfold TyApp.resolve? at hatrue ha_false
    cases ht : TyApp.resolve? T pc κ inner true 64 with
    | error _ => rw [ht] at hatrue; cases hatrue
    | ok r0 =>
      rw [ht] at hatrue; simp only [Except.map, Except.ok.injEq] at hatrue; subst hatrue
      cases hf : TyApp.resolve? T pc κ inner false 64 with
      | ok _ => rw [hf] at ha_false; cases ha_false
      | error e' =>
        unfold concretizesApp
        exact concretizesApp_resolve_error_false pc κ v mv af inner (rty := r0) ht hnotpo hf

mutual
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
    | .stripTrees inner =>
      unfold TyApp.resolve? at hres
      cases hres0 : TyApp.resolve? T pc κ inner false 64 with
      | error _ => rw [hres0] at hres; cases hres
      | ok r0 =>
        rw [hres0] at hres
        simp only [Except.map, Except.ok.injEq] at hres
        subst hres
        conv => lhs; unfold concretizesApp
        exact concretizesApp_valid hFuel κ inner (rty := r0) hres0
    | .poly id tyApps cArgs trArgs =>
      have hres' := hres
      unfold TyApp.resolve? at hres'
      obtain ⟨rTys, hlist, hrest0⟩ := except_bind_ok_local2 hres'
      obtain ⟨rTrs, htrs, hpoly⟩ := except_bind_ok_local2 hrest0
      unfold concretizesApp
      rw [hres, hlist, htrs]
      unfold MiniRust.Poly.resolvePoly? at hpoly
      obtain ⟨pty, hget, hrest⟩ := except_bind_ok_local2 hpoly
      rw [hget]; dsimp only at hrest ⊢
      cases pty with
      | Int it =>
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
      | FnDef =>
        dsimp only at hrest
        have hty := scalarResolved_ty_eq T MiniRust.Poly.unitTy true hrest
        rcases rty with ⟨rty_ty, _, _⟩; dsimp only at hty ⊢; subst hty
        iintro ⟨%_hv, %hmv⟩; subst hmv
        simp only [MiniRust.Poly.unitTy, val_valid, tuple_fields_valid, SpecList.len]
        isplitr
        · ipureintro; rfl
        · exact @BIBase.Entails.rfl (IProp GF) _ _
      | FnPtr =>
        dsimp only; iintro ⟨%p, ⟨_, %hmv⟩, Hv⟩; subst hmv; iexact Hv
      | RawPtr _ | DynMetadata _ | VTablePtr _ =>
        dsimp only; iintro ⟨%p, ⟨_, %hmv⟩, Hv⟩; subst hmv; iexact Hv
      | Never => dsimp only; iintro %h; cases h
      | PtrMetadata pointee =>
        dsimp only at hrest ⊢
        obtain ⟨mk, _hmk, hrest1⟩ := except_bind_ok_local2 hrest
        cases mk with
        | None =>
          dsimp only at hrest1
          have hty := scalarResolved_bind_ty_eq T MiniRust.Poly.unitTy true hrest1
          rw [hty]
          simp only [MiniRust.Poly.unitTy]
          iintro ⟨%_hv, %hmv⟩; subst hmv
          simp only [val_valid, tuple_fields_valid, SpecList.len]
          isplitr
          · ipureintro; rfl
          · exact @BIBase.Entails.rfl (IProp GF) _ _
        | ElementCount =>
          dsimp only at hrest1
          have hty := scalarResolved_bind_ty_eq T (.Int (IntType.usizeTy T)) true hrest1
          rw [hty]
          iintro ⟨%n, _, %hmv, %hrep⟩; subst hmv
          unfold val_valid; ipureintro; exact hrep
        | VTablePointer _ =>
          dsimp only at hrest1
          have hty := scalarResolved_bind_ty_eq T
            (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull) true hrest1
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
        obtain ⟨mCount, _hmCount, hrest1⟩ := except_bind_ok_local2 hrest
        by_cases hneg : mCount < 0
        · simp [hneg, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hrest1
        · simp only [hneg, ↓reduceIte] at hrest1
          obtain ⟨rElem, helem, hrest2⟩ := except_bind_ok_local2 hrest1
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
                          have helem_res : TyApp.resolve? T pc κ (.poly elem tyApps cArgs trArgs) false 64 = .ok rElem := by
                            unfold TyApp.resolve?; rw [hlist]; dsimp only [bind, Except.bind]
                            rw [htrs]; exact hFuel.up63 helem
                          unfold val_valid
                          isplitr
                          · ipureintro
                            simp only [SpecList.len, Int.ofNat_eq_natCast]; omega
                          · iapply (concretizesList_valid_replicate hFuel κ (.poly elem tyApps cArgs trArgs)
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
            have hlen : rTys.length = tyApps.length := resolveList?_length pc κ hlist
            have hrn : rTys[vid]? = none :=
              List.getElem?_eq_none (by have := List.getElem?_eq_none_iff.mp harg; omega)
            rw [hrn] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
          | some a =>
            have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
            cases hgetR : rTys[vid]? with
            | none => rw [hgetR] at hrest; simp [throw, throwThe, MonadExceptOf.throw] at hrest
            | some r0 =>
              rw [hgetR] at hrest; dsimp only at hrest
              split at hrest
              · simp [Functor.map, Except.map, throw, throwThe, MonadExceptOf.throw] at hrest
              · rename_i hnotpo
                simp only [Bool.not_false, Bool.and_true, Bool.not_eq_true] at hnotpo
                simp only [Pure.pure, Except.pure, Except.ok.injEq] at hrest
                have hr0_eq : r0 = rty := by rcases r0; simpa using hrest
                subst r0
                have hatrue := resolveList?_getElem?_some pc κ hlist vid a rty harg hgetR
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
              trId assocId extraTys extraConsts extraTrs with
          | none =>
            dsimp only
            split
            · exact concretizesResolvedTy_valid pc rty.ty v mv
            · iintro %h; cases h
          | some a =>
            dsimp only
            iintro ⟨%ha, Ha⟩
            iapply (concretizesApp_valid hFuel κ a ha); iexact Ha
      | Adt declId tArgs cArgs' trArgs' =>
        dsimp only at hrest ⊢
        obtain ⟨adt, hadt, hrest1⟩ := except_bind_ok_local2 hrest
        obtain ⟨rTys63, hforT, hrest2⟩ := except_bind_ok_local2 hrest1
        obtain ⟨mConsts63, hmConsts, hrest3⟩ := except_bind_ok_local2 hrest2
        obtain ⟨rTraits63, hrTraits, hrest4⟩ := except_bind_ok_local2 hrest3
        have hct := resolvePoly?_adt_consts_traits hmConsts hrTraits
        rw [hadt, hct]; dsimp only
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
            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts63
            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits63) rty v mv
            (by intro inner hk; rw [hkind] at hk; cases hk)
      | Slice _ | DynTrait _ _ _ _ _ | Unsupported _ =>
        dsimp only; iintro %h; cases h
  termination_by (aliasFuel, sizeOf v, sizeOf t, 1)
  decreasing_by
    all_goals
      try simp only [LLBCVal.array.sizeOf_spec, TyApp.poly.sizeOf_spec, TyApp.stripTrees.sizeOf_spec] at *
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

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
    {tySub : List TyApp} {m n : Nat} (hle : m ≤ n)
    (h : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
      (af : Nat), af ≤ n → κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af)) :
    ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
      (af : Nat), af ≤ m → κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af) :=
  fun i I a v mv af haf => h i I a v mv af (Nat.le_trans haf hle)

private theorem hassocConcr_mono {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {pc : ProgCtx T} {sem : SemCtx T GF pc} {κ_caller κ_callee : InstCtx T GF pc sem}
    {assocSub : Nat → Nat → Option TyApp} {m n : Nat} (hle : m ≤ n)
    (h : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a => ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), af ≤ n →
            (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
      | none => κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid)) :
    ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a => ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), af ≤ m →
            (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
      | none => κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid) := by
  intro c aid hc; cases ha : assocSub c aid with
  | none => have hs := h c aid hc; rw [ha] at hs; exact hs
  | some a =>
    have hs := h c aid hc; rw [ha] at hs; obtain ⟨I, hI, heqv⟩ := hs
    exact ⟨I, hI, fun v mv af haf => heqv v mv af (Nat.le_trans haf hle)⟩

mutual
  /-- 0-step substitution transport for `concretizesApp`: when `κ_callee` instantiates `κ_caller`
      via `tySub`, `trSub`, and `assocSub` (matching resolved layouts, trait refs, and semantic
      concretizations), `concretizesApp κ_callee t v mv` is equivalent to
      `concretizesApp κ_caller (t.subst ...) v mv`. -/
  theorem concretizesApp_subst {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) {sem : SemCtx T GF pc}
      (κ_caller κ_callee : InstCtx T GF pc sem)
      (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
      (aliasFuel : Nat)
      (htyLen : κ_callee.tyArgs.length = tySub.length)
      (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
        κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
        ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
          if I.resolvedTy.isPointeeOnly && !allowPo then
            throw s!"pointee-only base type arg {i} cannot be used by value"
          else Pure.pure I.resolvedTy)
      (htyConcr : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
        (af : Nat), af ≤ max aliasFuel 64 →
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
            ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
              if I.resolvedTy.isPointeeOnly && !allowPo then
                throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
              else Pure.pure I.resolvedTy
        | none =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c]?.bind (·.assocSem aid))
      (hassocConcr : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
        match assocSub c aid with
        | some a =>
          ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
            (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), af ≤ max aliasFuel 64 →
              (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
        | none =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c]?.bind (·.assocSem aid))
      (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
        c < κ_callee.traitArgs.length → trSub[c]? = some ta →
        match ta with
        | .clause c' =>
          (assocSub c aid = some (.assoc c' aid)) ∨
          (assocSub c aid = none ∧
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid))
        | .concrete _ assocTys =>
          match (assocTys.find? (·.1 == aid)).map (·.2) with
          | some a => assocSub c aid = some a
          | none =>
            ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
              ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
                match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
                | some I => I.concretizes v mv
                | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
              (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
               else iprop(⌜False⌝))))
      (t : TyApp) (v : LLBCVal) (mv : MrValue)
      (hbd : t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) :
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
      exact htyConcr i κ_callee.tyArgs[i] tySub[i] v mv aliasFuel (Nat.le_max_left _ _) h1 h2
    | .assoc c a =>
      have hc : c < κ_callee.traitArgs.length := by simpa [TyApp.inBounds] using hbd
      have hspec := hassocConcr c a hc
      cases ha : assocSub c a with
      | some a' =>
        rw [ha] at hspec
        obtain ⟨I, hI, heqv⟩ := hspec
        rw [TyApp.subst, ha, Option.getD_some]
        conv => lhs; unfold concretizesApp; rw [hI]; dsimp only
        exact heqv v mv aliasFuel (Nat.le_max_left _ _)
      | none =>
        rw [ha] at hspec
        unfold TyApp.subst concretizesApp
        rw [ha, Option.getD_none, hspec]
        exact bi_equiv_rfl _
    | .stripTrees inner =>
      rw [TyApp.subst_stripTrees]
      conv => lhs; unfold concretizesApp
      conv => rhs; unfold concretizesApp
      exact concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub aliasFuel
        htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc inner v mv hbd
    | .poly id tyApps cArgs trArgs =>
      rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hbd
      have hresEq := TyApp.resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
        htyLen hty htrLen htr hassoc (.poly id tyApps cArgs trArgs) false
        (by simpa [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true] using hbd)
      have hlistEq := TyApp.resolveList?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
        htyLen hty htrLen htr hassoc tyApps true hbd.1
      have htrEq := TyApp.resolveTraitArgs?_subst pc κ_caller κ_callee tySub cSub trSub assocSub
        htrLen htr trArgs hbd.2
      rw [TyApp.subst_poly] at hresEq ⊢
      unfold concretizesApp
      rw [← hresEq, ← hlistEq, ← htrEq]
      cases hres : TyApp.resolve? T pc κ_callee (.poly id tyApps cArgs trArgs) false 64 with
      | error _ => exact bi_equiv_rfl _
      | ok rty =>
        cases hlist : TyApp.resolveList? T pc κ_callee tyApps true 64 with
        | error _ => exact bi_equiv_rfl _
        | ok rTys =>
          cases htrs : TyApp.resolveTraitArgs? T pc κ_callee trArgs with
          | error _ => exact bi_equiv_rfl _
          | ok rTrs =>
            cases hpty : getPolyTy? pc.bundle id with
            | error _ => exact bi_equiv_rfl _
            | ok pty =>
              dsimp only
              cases pty with
              | Int _ | Bool | Char | RawByte | FnDef | FnPtr | RawPtr _ | DynMetadata _ | VTablePtr _ | Never
              | Box _ _ | Slice _ | DynTrait _ _ _ _ _ | Unsupported _ =>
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
                      refine Iris.BI.sep_congr (bi_equiv_rfl _) ?_
                      have hrep : (List.replicate vs.length (TyApp.poly elem tyApps cArgs trArgs)).map
                          (TyApp.subst tySub cSub trSub assocSub) =
                          List.replicate vs.length (TyApp.poly elem
                            (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                            (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))) := by
                        simp [List.map_replicate, TyApp.subst_poly]
                      rw [← hrep]
                      exact concretizesList_subst pc κ_caller κ_callee tySub cSub trSub assocSub aliasFuel
                        htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc
                        (List.replicate vs.length (.poly elem tyApps cArgs trArgs)) vs mvs
                        (fun x hx => by
                          rw [List.mem_replicate] at hx
                          rw [hx.2, TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
                          exact hbd)
                    | _ => exact bi_equiv_rfl _
                  | _ => exact bi_equiv_rfl _
                | _ => exact bi_equiv_rfl _
              | Pattern base _ =>
                dsimp only
                cases aliasFuel with
                | zero => exact bi_equiv_rfl _
                | succ af' =>
                  dsimp only
                  refine Iris.BI.sep_congr ?_ (bi_equiv_rfl _)
                  have ih := concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub af'
                    htyLen hty (htyConcr_mono (by omega) htyConcr) htrLen htr
                    hassoc (hassocConcr_mono (by omega) hassocConcr) htrAssoc
                    (.poly base tyApps cArgs trArgs) v mv
                    (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact hbd)
                  simpa [TyApp.subst_poly] using ih
              | TypeVar _ _ =>
                dsimp only
                split
                · split
                  · rename_i a harg
                    have _hlt := List.sizeOf_lt_of_mem (List.mem_of_getElem? harg)
                    split
                    · rename_i a' harg'
                      rw [List.getElem?_map, harg, Option.map_some, Option.some.injEq] at harg'; subst harg'
                      exact concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub aliasFuel
                        htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc a v mv
                        (hbd.1 a (List.mem_of_getElem? harg))
                    · rename_i hnone; rw [List.getElem?_map, harg] at hnone; cases hnone
                  · rename_i hnone
                    split
                    · rename_i a' harg'; rw [List.getElem?_map, hnone] at harg'; cases harg'
                    · exact bi_equiv_rfl _
                · exact bi_equiv_rfl _
              | TraitType trId assocId extraTys extraConsts extraTrs =>
                dsimp only
                cases aliasFuel with
                | zero => exact bi_equiv_rfl _
                | succ af' =>
                  dsimp only
                  have hsub' := htyConcr_mono (by omega : max af' 64 ≤ max (af' + 1) 64) htyConcr
                  have hassoc' := hassocConcr_mono (by omega : max af' 64 ≤ max (af' + 1) 64) hassocConcr
                  have hst := resolveTraitTypeApp?_subst (T := T) pc.bundle tySub cSub trSub assocSub
                    rTys tyApps cArgs rTrs trArgs trId assocId extraTys extraConsts extraTrs
                    (by omega) hbd.2
                  dsimp only at hst
                  cases hL : resolveTraitTypeApp? T pc.bundle rTys tyApps cArgs rTrs trArgs
                      trId assocId extraTys extraConsts extraTrs with
                  | none => rw [hL] at hst; rw [hst]; exact bi_equiv_rfl _
                  | some a =>
                    rw [hL] at hst
                    have haBd : a.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true :=
                      resolveTraitTypeApp?_inBounds (T := T) pc.bundle hbd.1 hbd.2 hL
                    rcases hst with hR | ⟨c', rfl, hc', hmatch⟩
                    · rw [hR]; dsimp only
                      have hresA := TyApp.resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
                        htyLen hty htrLen htr hassoc a false haBd
                      have ihA := concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub af'
                        htyLen hty hsub' htrLen htr hassoc hassoc' htrAssoc a v mv haBd
                      exact Iris.BI.sep_congr (by rw [hresA]; exact bi_equiv_rfl _) ihA
                    · have hgetTr : trSub[c']? = some trSub[c'] := List.getElem?_eq_getElem (by omega)
                      have htaSpec := htrAssoc c' trSub[c'] assocId hc' hgetTr
                      rw [hgetTr] at hmatch
                      cases htsub : trSub[c'] with
                      | clause c'' =>
                        rw [htsub] at hmatch htaSpec; dsimp only at hmatch; rw [hmatch]; dsimp only
                        rcases htaSpec with haEq | ⟨_, hbindEq⟩
                        · have hresA := TyApp.resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
                            htyLen hty htrLen htr hassoc (.assoc c' assocId) false haBd
                          have ihA := concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub af'
                            htyLen hty hsub' htrLen htr hassoc hassoc' htrAssoc (.assoc c' assocId) v mv haBd
                          simp only [TyApp.subst, haEq, Option.getD_some] at hresA ihA
                          exact Iris.BI.sep_congr (by rw [hresA]; exact bi_equiv_rfl _) ihA
                        · have hresEq : (TyApp.resolve? T pc κ_callee (.assoc c' assocId) false 64 = .ok rty) ↔
                              (TyApp.resolve? T pc κ_caller (.assoc c'' assocId) false 64 = .ok rty) := by
                            unfold TyApp.resolve?; rw [hbindEq]
                            cases κ_caller.traitArgs[c'']?.bind (·.assocSem assocId) with
                            | none => simp [throw, throwThe, MonadExceptOf.throw]
                            | some _ => dsimp only; split <;> simp [throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure]
                          have hconcrEq : concretizesApp κ_callee (.assoc c' assocId) v mv af' =
                              concretizesApp κ_caller (.assoc c'' assocId) v mv af' := by
                            unfold concretizesApp; rw [hbindEq]
                          rw [propext hresEq, hconcrEq]; exact bi_equiv_rfl _
                      | concrete _ assocTys' =>
                        rw [htsub] at hmatch htaSpec; dsimp only at hmatch htaSpec
                        cases hf : (assocTys'.find? (·.1 == assocId)).map (·.2) with
                        | none =>
                          rw [hf] at hmatch htaSpec; rw [hmatch]; dsimp only
                          simpa [concretizesApp] using htaSpec rty v mv
                        | some _ =>
                          rw [hf] at hmatch htaSpec; rw [hmatch]; dsimp only
                          have hresA := TyApp.resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
                            htyLen hty htrLen htr hassoc (.assoc c' assocId) false haBd
                          have ihA := concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub af'
                            htyLen hty hsub' htrLen htr hassoc hassoc' htrAssoc (.assoc c' assocId) v mv haBd
                          simp only [TyApp.subst, htaSpec, Option.getD_some] at hresA ihA
                          exact Iris.BI.sep_congr (by rw [hresA]; exact bi_equiv_rfl _) ihA
              | Adt declId tArgs cArgs' trArgs' =>
                dsimp only
                cases hadt : findAdt? pc.bundle declId with
                | error _ => exact bi_equiv_rfl _
                | ok adt =>
                  cases hct : resolveConstsAndTraits T pc.bundle
                      { tyArgs := rTys, constArgs := cArgs, traitArgs := rTrs } cArgs' trArgs' 63 with
                  | error _ => exact bi_equiv_rfl _
                  | ok pr =>
                    rcases pr with ⟨mConsts', rTraits'⟩; dsimp only
                    have hsubBd := mkAdtSubApps_inBounds (cArgs := cArgs) pc.bundle adt tArgs hbd.1 hbd.2
                    have hsubTrBd := buildTraitArgs_inBounds (bundle := pc.bundle) (cArgs := cArgs)
                      (trIds := trArgs') (rTrs := rTraits') hbd.1 hbd.2
                    have hsubEq := TyApp.resolveList?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
                      htyLen hty htrLen htr hassoc (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) true hsubBd
                    rw [mkAdtSubApps_subst] at hsubEq
                    have hSomeEntry (entry : SemAdtEntry T GF pc) (af : Nat) :
                        af = aliasFuel →
                        (match TyApp.resolveList? T pc κ_callee
                            (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) true 64 with
                         | .ok rSub =>
                           if entry.isContractive then
                             iprop(□ entry.concretizesOfTys rSub mConsts' rty v mv ∗ val_valid T pc.env mv rty.ty)
                           else
                             match af with
                             | 0 => iprop(⌜False⌝)
                             | af' + 1 =>
                               iprop(□ entry.concretizes
                                   ((rSub.zip (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs)).map fun p =>
                                     (p.1, fun v' mv' => concretizesApp κ_callee p.2 v' mv' af'))
                                   mConsts' rty v mv ∗
                                 val_valid T pc.env mv rty.ty)
                         | .error _ => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
                        (match TyApp.resolveList? T pc κ_caller
                            (mkAdtSubApps pc.bundle adt tArgs
                              (tyApps.map (TyApp.subst tySub cSub trSub assocSub)) cArgs
                              (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub))) true 64 with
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
                                       (trArgs.map (TyApp.subst.substTraitArg tySub cSub trSub assocSub)))).map
                                     fun p => (p.1, fun v' mv' => concretizesApp κ_caller p.2 v' mv' af'))
                                   mConsts' rty v mv ∗
                                 val_valid T pc.env mv rty.ty)
                         | .error _ => iprop(⌜False⌝)) := by
                      intro haf
                      rw [← hsubEq]
                      cases TyApp.resolveList? T pc κ_callee
                          (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) true 64 with
                      | error _ => exact bi_equiv_rfl _
                      | ok rSub =>
                        dsimp only
                        cases entry.isContractive
                        · try dsimp only
                          cases af with
                          | zero => exact bi_equiv_rfl _
                          | succ af' =>
                            dsimp only
                            have hsub' := htyConcr_mono (by omega : max af' 64 ≤ max aliasFuel 64) htyConcr
                            have hassoc' := hassocConcr_mono (by omega : max af' 64 ≤ max aliasFuel 64) hassocConcr
                            rw [← mkAdtSubApps_subst]
                            have hargsEq :
                                (rSub.zip (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs)).map
                                  (fun p => (p.1, fun v' mv' => concretizesApp κ_callee p.2 v' mv' af')) =
                                (rSub.zip ((mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs).map
                                  (TyApp.subst tySub cSub trSub assocSub))).map
                                  (fun p => (p.1, fun v' mv' => concretizesApp κ_caller p.2 v' mv' af')) := by
                              have hgen : ∀ (ss : List TyApp) (rs : List ResolvedTy),
                                  (∀ s ∈ ss, s.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) →
                                  (rs.zip ss).map (fun p => (p.1, fun v' mv' => concretizesApp κ_callee p.2 v' mv' af')) =
                                  (rs.zip (ss.map (TyApp.subst tySub cSub trSub assocSub))).map
                                    (fun p => (p.1, fun v' mv' => concretizesApp κ_caller p.2 v' mv' af')) := by
                                intro ss
                                induction ss with
                                | nil => intro rs _; cases rs <;> rfl
                                | cons s ss ih =>
                                  intro rs hss
                                  cases rs with
                                  | nil => rfl
                                  | cons r rs' =>
                                    simp only [List.zip_cons_cons, List.map_cons]
                                    congr 1
                                    · congr 1
                                      funext v' mv'
                                      exact BIBase.BiEntails.to_eq (concretizesApp_subst pc κ_caller κ_callee
                                        tySub cSub trSub assocSub af' htyLen hty hsub' htrLen htr
                                        hassoc hassoc' htrAssoc s v' mv' (hss s (by simp)))
                                    · exact ih rs' (fun y hy => hss y (List.mem_cons_of_mem _ hy))
                              exact hgen _ rSub hsubBd
                            rw [hargsEq]
                            exact bi_equiv_rfl _
                        · exact bi_equiv_rfl _
                    cases hkind : adt.kind with
                    | Alias inner =>
                      dsimp only
                      cases aliasFuel with
                      | zero => exact bi_equiv_rfl _
                      | succ af' =>
                        dsimp only
                        have hresInner := TyApp.resolve?_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
                          htyLen hty htrLen htr hassoc
                          (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
                            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits'))
                          false
                          (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hsubBd, hsubTrBd⟩)
                        have ih := concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub af'
                          htyLen hty (htyConcr_mono (by omega) htyConcr) htrLen htr
                          hassoc (hassocConcr_mono (by omega) hassocConcr) htrAssoc
                          (.poly inner (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
                            (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')) v mv
                          (by rw [TyApp.inBounds_poly, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]; exact ⟨hsubBd, hsubTrBd⟩)
                        simp only [TyApp.subst_poly, mkAdtSubApps_subst, buildTraitArgs_subst] at hresInner ih ⊢
                        exact Iris.BI.sep_congr (by rw [hresInner]; exact bi_equiv_rfl _) ih
                    | Struct fields =>
                      dsimp only
                      cases sem.adtEnv declId with
                      | some entry => dsimp only; exact hSomeEntry entry aliasFuel rfl
                      | none =>
                        dsimp only; split
                        · exact bi_equiv_rfl _
                        · split
                          · exact bi_equiv_rfl _
                          · cases rty.ty with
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
                                    rw [← mkAdtSubApps_subst tySub cSub trSub assocSub pc.bundle adt tArgs tyApps cArgs trArgs,
                                      ← buildTraitArgs_subst tySub cSub trSub assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                                      ← subst_map_poly tySub cSub trSub assocSub fields
                                        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
                                        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                                    exact concretizesList_subst pc κ_caller κ_callee tySub cSub trSub assocSub aliasFuel
                                      htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc
                                      (fields.map (fun fid => TyApp.poly fid
                                        (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
                                        (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))
                                      vs mvs (inBounds_map_poly hsubBd hsubTrBd)
                                  | _ => exact bi_equiv_rfl _
                                | _ => exact bi_equiv_rfl _
                            | _ => exact bi_equiv_rfl _
                    | Enum variants =>
                      dsimp only
                      cases sem.adtEnv declId with
                      | some entry => dsimp only; exact hSomeEntry entry aliasFuel rfl
                      | none =>
                        dsimp only; split
                        · exact bi_equiv_rfl _
                        · split
                          · exact bi_equiv_rfl _
                          · cases rty.ty with
                            | Enum vmap _ _ _ _ =>
                              cases v with
                              | variant d vs =>
                                cases mv with
                                | Variant _ mvp =>
                                  cases mvp with
                                  | Tuple mvs =>
                                    dsimp only; split
                                    · cases variants.find? (fun (_, vd, _) => vd == d) with
                                      | none => exact bi_equiv_rfl _
                                      | some vf =>
                                        rcases vf with ⟨_, _, vFields⟩
                                        cases vmap.get d with
                                        | none => exact bi_equiv_rfl _
                                        | some _ =>
                                          dsimp only
                                          refine Iris.BI.sep_congr (bi_equiv_rfl _) (Iris.BI.sep_congr ?_ (bi_equiv_rfl _))
                                          rw [← mkAdtSubApps_subst tySub cSub trSub assocSub pc.bundle adt tArgs tyApps cArgs trArgs,
                                            ← buildTraitArgs_subst tySub cSub trSub assocSub pc.bundle tyApps cArgs trArgs trArgs' rTraits',
                                            ← subst_map_poly tySub cSub trSub assocSub vFields
                                              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
                                              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')]
                                          exact concretizesList_subst pc κ_caller κ_callee tySub cSub trSub assocSub aliasFuel
                                            htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc
                                            (vFields.map (fun fid => TyApp.poly fid
                                              (mkAdtSubApps pc.bundle adt tArgs tyApps cArgs trArgs) mConsts'
                                              (buildTraitArgs pc.bundle tyApps cArgs trArgs trArgs' rTraits')))
                                            vs mvs (inBounds_map_poly hsubBd hsubTrBd)
                                    · exact bi_equiv_rfl _
                                  | _ => exact bi_equiv_rfl _
                                | _ => exact bi_equiv_rfl _
                              | _ => exact bi_equiv_rfl _
                            | _ => exact bi_equiv_rfl _
                    | Union _ | Opaque =>
                      dsimp only
                      cases sem.adtEnv declId with
                      | some entry => dsimp only; exact hSomeEntry entry aliasFuel rfl
                      | none => dsimp only; exact bi_equiv_rfl _
  termination_by (aliasFuel, sizeOf v, sizeOf t, 1)
  decreasing_by
    all_goals
      try simp only [LLBCVal.array.sizeOf_spec, LLBCVal.tuple.sizeOf_spec, LLBCVal.variant.sizeOf_spec,
        TyApp.poly.sizeOf_spec, TyApp.stripTrees.sizeOf_spec] at *
      first
      | (apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)
      | (apply Prod.Lex.right; apply Prod.Lex.right; apply Prod.Lex.left; change _ < _; omega)

  theorem concretizesList_subst {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
      [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
      (pc : ProgCtx T) {sem : SemCtx T GF pc}
      (κ_caller κ_callee : InstCtx T GF pc sem)
      (tySub : List TyApp) (cSub : List Int) (trSub : List (TraitArg TyApp))
      (assocSub : Nat → Nat → Option TyApp := fun _ _ => none)
      (aliasFuel : Nat)
      (htyLen : κ_callee.tyArgs.length = tySub.length)
      (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
        κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
        ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
          if I.resolvedTy.isPointeeOnly && !allowPo then
            throw s!"pointee-only base type arg {i} cannot be used by value"
          else Pure.pure I.resolvedTy)
      (htyConcr : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
        (af : Nat), af ≤ max aliasFuel 64 →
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
            ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
              if I.resolvedTy.isPointeeOnly && !allowPo then
                throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
              else Pure.pure I.resolvedTy
        | none =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c]?.bind (·.assocSem aid))
      (hassocConcr : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
        match assocSub c aid with
        | some a =>
          ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
            (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), af ≤ max aliasFuel 64 →
              (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
        | none =>
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c]?.bind (·.assocSem aid))
      (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
        c < κ_callee.traitArgs.length → trSub[c]? = some ta →
        match ta with
        | .clause c' =>
          (assocSub c aid = some (.assoc c' aid)) ∨
          (assocSub c aid = none ∧
            κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
              κ_caller.traitArgs[c']?.bind (·.assocSem aid))
        | .concrete _ assocTys =>
          match (assocTys.find? (·.1 == aid)).map (·.2) with
          | some a => assocSub c aid = some a
          | none =>
            ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
              ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
                match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
                | some I => I.concretizes v mv
                | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
              (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
               else iprop(⌜False⌝))))
      (ts : List TyApp) (vs : List LLBCVal) (mvs : List MrValue)
      (hbd : ∀ t ∈ ts, t.inBounds κ_callee.tyArgs.length κ_callee.traitArgs.length = true) :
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
          · exact concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub aliasFuel
              htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc t v mv (hbd t (by simp))
          · exact concretizesList_subst pc κ_caller κ_callee tySub cSub trSub assocSub aliasFuel
              htyLen hty htyConcr htrLen htr hassoc hassocConcr htrAssoc ts' vs' mvs'
              (fun y hy => hbd y (List.mem_cons_of_mem _ hy))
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
    (htyLen : κ_callee.tyArgs.length = tySub.length)
    (hty : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp),
      κ_callee.tyArgs[i]? = some I → tySub[i]? = some a →
      ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
        if I.resolvedTy.isPointeeOnly && !allowPo then
          throw s!"pointee-only base type arg {i} cannot be used by value"
        else Pure.pure I.resolvedTy)
    (htyConcr : ∀ (i : Nat) (I : SemTyInterp T GF pc) (a : TyApp) (v : LLBCVal) (mv : MrValue)
      (af : Nat), af ≤ 64 →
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
          ∀ allowPo, TyApp.resolve? T pc κ_caller a allowPo 64 =
            if I.resolvedTy.isPointeeOnly && !allowPo then
              throw s!"pointee-only assoc type {aid} on clause {c} cannot be used by value"
            else Pure.pure I.resolvedTy
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (hassocConcr : ∀ (c aid : Nat), c < κ_callee.traitArgs.length →
      match assocSub c aid with
      | some a =>
        ∃ I, κ_callee.traitArgs[c]?.bind (·.assocSem aid) = some I ∧
          (∀ (v : LLBCVal) (mv : MrValue) (af : Nat), af ≤ 64 →
            (I.concretizes v mv ⊣⊢@{IProp GF} concretizesApp κ_caller a v mv af))
      | none =>
        κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
          κ_caller.traitArgs[c]?.bind (·.assocSem aid))
    (htrAssoc : ∀ (c : Nat) (ta : TraitArg TyApp) (aid : Nat),
      c < κ_callee.traitArgs.length → trSub[c]? = some ta →
      match ta with
      | .clause c' =>
        (assocSub c aid = some (.assoc c' aid)) ∨
        (assocSub c aid = none ∧
          κ_callee.traitArgs[c]?.bind (·.assocSem aid) =
            κ_caller.traitArgs[c']?.bind (·.assocSem aid))
      | .concrete _ assocTys =>
        match (assocTys.find? (·.1 == aid)).map (·.2) with
        | some a => assocSub c aid = some a
        | none =>
          ∀ (rty : ResolvedTy) (v : LLBCVal) (mv : MrValue),
            ((⌜TyApp.resolve? T pc κ_callee (.assoc c aid) false 64 = .ok rty⌝ ∗
              match κ_callee.traitArgs[c]?.bind (·.assocSem aid) with
              | some I => I.concretizes v mv
              | none => iprop(⌜False⌝)) ⊣⊢@{IProp GF}
            (if isPureScalarTy rty.ty then concretizesResolvedTy T pc rty.ty v mv
             else iprop(⌜False⌝))))
    (pty : PolyTyId) (v : LLBCVal) (mv : MrValue) :
    concretizesPoly κ_callee pty v mv ⊣⊢@{IProp GF}
      concretizesApp κ_caller (.poly pty tySub κ_callee.constArgs trSub) v mv := by
  unfold concretizesPoly
  have heq := concretizesApp_subst pc κ_caller κ_callee tySub cSub trSub assocSub 64
    htyLen hty (by simpa using htyConcr) htrLen htr hassoc (by simpa using hassocConcr) htrAssoc
    (TyApp.ofPoly κ_callee pty) v mv (TyApp.inBounds_ofPoly κ_callee pty)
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
