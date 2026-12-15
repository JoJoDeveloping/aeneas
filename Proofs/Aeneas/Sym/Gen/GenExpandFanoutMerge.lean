import Proofs.Aeneas.Sym.Gen.SubstInstSigFanout
import Proofs.Aeneas.Sym.Gen.SubstReorgFanout
import Proofs.Aeneas.Sym.Gen.SubstStateRelFanout
import Proofs.Aeneas.Sym.Gen.SubstInitFinalDagFanout

/-!
# Mode-2 Grouped Leaf-Abstraction Merging, Entry/Exit Reconciliation, & Flat Lowerer (`Aeneas.Sym.Gen.GenExpandFanoutMerge`)

Implements `M33` (`AENEAS_LLBC_PORT_PLAN.md` `§5.4` items 1 & 2, `[AU-3]`) over
`SubstInstSigFanout` (`M29`), `SubstReorgFanout` (`M30`), `SubstStateRelFanout` (`M31`), and
`SubstInitFinalDagFanout` (`M32`):

1. **Section 1 — Grouped Per-Region Leaf Merging & Entry Alignment (`StateRel` Certified Traces)**:
   - `synthSplitAbsProjRegions?`, `synthSplitMultiRegionProjTrace?`, and
     `synthSplitMultiRegionProjTrace?_sound`: splits multi-region `.projLoans σ τ [ρ₁, ρ₂, ...]` /
     `.projBorrows σ τ [ρ₁, ρ₂, ...]` fan-out entries into per-region `[ρ]` slices via
     `StateRelStep.splitProjRegions`.
   - `LeafMergeGroup`, `mergeLeafAbsGroupStep?`, `mergeLeafAbsGroup?`,
     `synthGroupLeafMergeTrace?`, and `synthGroupLeafMergeTrace?_sound`: merges grouped leaf
     abstractions into target per-region `[ρ]` (or grouped) abstractions via `.mergeAbs` /
     `.mergeParentChild` / `.pushEmptyAbs`, preserving `canEnd = false` on external signature
     abstractions vs `canEnd = true` on body/call abstractions.
   - `EntryAlignPlan`, `synthAlignEntryToSubstG?`, and `synthAlignEntryToSubstG?_sound`: aligns
     concrete `mkInitSymResult?` entry states (including repeated-lifetime `T = (&'2 mut u32, &'2 mut u64)`,
     shared `T = (&'2 u32, &'2 u64)`, and 3-leaf `T = ((&'2 mut u32, &'3 mut u32), &'2 mut u64)`)
     with Mode-2 `substGSymState` representations via certified `StateRel` traces.
2. **Section 2 — Exit Reconciliation & End-to-End Flat Mode-2 Lowerer (`lowerFlatMode2Cert?`)**:
   - `synthExitReconcileTrace?` and `synthExitReconcileTrace?_sound`: splits residual multi-region
     projectors, merges grouped leaf abstractions into signature abstractions, clears empty
     `canEnd = true` body abstractions (`.clearAbs`), restores `buildDagAbsList` abstraction
     order, and canonicalizes entries (`.absPerm`) for `FinalSymDag`.
   - `FlatMode2PolyPhase`, `FlatMode2ConcretePhase`, `FlatMode2PolyCert`, `FlatMode2LoweredCert`,
     `lowerFlatMode2Cert?`, `lowerFlatMode2Cert?_sound`, and `lowerFlatMode2Cert?_bridge_sound`:
     combines `checkValidTySubstMulti`, `checkSubstGSigIsDag`, `mkInitSymResult?`, entry
     alignment, `substGReorgTraceState?` / `substGStateRelTrace?` / `substGJoinBranches?`
     (including Stage 3b-1 `&'a U` linear `.borrowShr` lift into `A_pipe`), exit reconciliation,
     and `checkSubstGFinalSymDag?`.
3. **Section 3 — Kernel-Checked `private example` Canaries (`by cbv`)**:
   - Canary 1: Repeated mutable lifetime `T = (&'2 mut u32, &'2 mut u64)` on `id<T>(x: T) -> T`.
   - Canary 2: Shared repeated-lifetime pair `T = (&'2 u32, &'2 u64)` (0-`HiTy` `.symProj` link).
   - Canary 3: 3-leaf mixed repeated lifetime `T = ((&'2 mut u32, &'3 mut u32), &'2 mut u64)`.
   - Canary 4: Stage 3b-1 shared-borrow lift `swap<'0, T>(x: &'0 mut T, y: &'0 mut T)` at `T = &'2 u32`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

namespace Gen

open Aeneas.Sym
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

/-! ## Internal Helpers -/

section FanMergeHelpers

private def fanMergeRemoveFirst? {α : Type} [BEq α] (x : α) : List α → Option (List α)
  | [] => none
  | y :: ys =>
    if y == x then some ys
    else (fanMergeRemoveFirst? x ys).map (y :: ·)

private def fanMergeSubtractPrefix? {α : Type} [BEq α] : List α → List α → Option (List α)
  | [], ys => some ys
  | x :: xs, ys =>
    match fanMergeRemoveFirst? x ys with
    | some ys' => fanMergeSubtractPrefix? xs ys'
    | none => none

private def fanMergeTraceStep? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) (step : StateRelStep) : Option (List StateRelStep × SymState) :=
  (applyStateRelStep? krate opaqueAdts Ω step).map fun Ω₁ => ([step], Ω₁)

private theorem fanMergeTraceStep?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω₁ : SymState} {step : StateRelStep} {tr : List StateRelStep}
    (h : fanMergeTraceStep? krate opaqueAdts Ω step = some (tr, Ω₁)) :
    runStateRelTrace? krate opaqueAdts Ω tr = some Ω₁ := by
  simp only [fanMergeTraceStep?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨Ω', happ, rfl, rfl⟩
  simp [runStateRelTrace?, happ]

private theorem fanMerge_runStateRelTrace?_append {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω₀ Ω₁ Ω₂ : SymState} {tr₁ tr₂ : List StateRelStep}
    (h₁ : runStateRelTrace? krate opaqueAdts Ω₀ tr₁ = some Ω₁)
    (h₂ : runStateRelTrace? krate opaqueAdts Ω₁ tr₂ = some Ω₂) :
    runStateRelTrace? krate opaqueAdts Ω₀ (tr₁ ++ tr₂) = some Ω₂ := by
  induction tr₁ generalizing Ω₀ with
  | nil =>
    simp only [runStateRelTrace?, Option.some.injEq] at h₁
    subst h₁; simpa using h₂
  | cons s rest ih =>
    simp only [runStateRelTrace?, Option.bind_eq_some_iff] at h₁
    rcases h₁ with ⟨Ωm, hm, hr⟩
    simp only [List.cons_append, runStateRelTrace?, hm, Option.bind_some]
    exact ih hr

private theorem fanMerge_runReorgTrace?_append {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω₀ Ω₁ Ω₂ : SymState} {tr₁ tr₂ : List ReorgStep}
    (h₁ : runReorgTrace? krate opaqueAdts Ω₀ tr₁ = some Ω₁)
    (h₂ : runReorgTrace? krate opaqueAdts Ω₁ tr₂ = some Ω₂) :
    runReorgTrace? krate opaqueAdts Ω₀ (tr₁ ++ tr₂) = some Ω₂ := by
  induction tr₁ generalizing Ω₀ with
  | nil =>
    simp only [runReorgTrace?, Option.some.injEq] at h₁
    subst h₁; simpa using h₂
  | cons s rest ih =>
    dsimp only [runReorgTrace?] at h₁
    cases happ : applyReorgStep? krate opaqueAdts Ω₀ s with
    | none => simp [happ] at h₁
    | some Ωm =>
      simp only [happ] at h₁
      simp only [List.cons_append, runReorgTrace?, happ]
      exact ih h₁

private def fanMergeChainTrace? {α : Type} (krate : Crate) (opaqueAdts : List TypeDeclId)
    (f : SymState → α → Option (List StateRelStep × SymState))
    (Ω : SymState) : List α → Option (List StateRelStep × SymState)
  | [] => some ([], Ω)
  | x :: xs => do
    let (tr₁, Ω₁) ← f Ω x
    let (tr₂, Ω₂) ← fanMergeChainTrace? krate opaqueAdts f Ω₁ xs
    return (tr₁ ++ tr₂, Ω₂)

private theorem fanMergeChainTrace?_sound {α : Type} (krate : Crate) (opaqueAdts : List TypeDeclId)
    (f : SymState → α → Option (List StateRelStep × SymState))
    (hf : ∀ Ω a tr Ω', f Ω a = some (tr, Ω') → runStateRelTrace? krate opaqueAdts Ω tr = some Ω') :
    ∀ (xs : List α) (Ω Ω' : SymState) (tr : List StateRelStep),
      fanMergeChainTrace? krate opaqueAdts f Ω xs = some (tr, Ω') →
      runStateRelTrace? krate opaqueAdts Ω tr = some Ω'
  | [], Ω, Ω', tr, h => by
    simp only [fanMergeChainTrace?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | x :: xs, Ω, Ω', tr, h => by
    simp only [fanMergeChainTrace?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at h
    rcases h with ⟨⟨tr₁, Ω₁⟩, h₁, ⟨tr₂, Ω₂⟩, h₂, rfl, rfl⟩
    exact fanMerge_runStateRelTrace?_append (hf Ω x tr₁ Ω₁ h₁)
      (fanMergeChainTrace?_sound krate opaqueAdts f hf xs Ω₁ Ω₂ tr₂ h₂)

private def fanMergeFreshMask (ty : SymTy) : List RegionVar :=
  (ty.projRegions.filter (· != .erased)).eraseDups

end FanMergeHelpers

/-! ## Section 1: Grouped Per-Region Leaf Merging, Projector Splitting, & Entry Alignment -/

section LeafMergeAndEntryAlign

/-- Bounded loop splitting all multi-region `.projLoans` / `.projBorrows` entries inside `aid`
    from index `idx` onward into singleton `[ρ]` entries via `StateRelStep.splitProjRegions`. -/
private def fanMergeSplitAbsLoop (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aid : AbsId) : Nat → Nat → SymState → Option (List StateRelStep × SymState)
  | 0, _, _ => none
  | fuel + 1, idx, Ω =>
    match Ω.findAbs? aid with
    | none => none
    | some A =>
      match A.entries[idx]? with
      | none => some ([], Ω)
      | some (.projLoans _ _ (r :: r' :: rest))
      | some (.projBorrows _ _ (r :: r' :: rest)) =>
        let R₂ := (r' :: rest).filter (· != r)
        if R₂.isEmpty then none
        else
          let step := StateRelStep.splitProjRegions aid idx [r] R₂
          match applyStateRelStep? krate opaqueAdts Ω step with
          | none => none
          | some Ω₁ =>
            match fanMergeSplitAbsLoop krate opaqueAdts aid fuel (idx + 1) Ω₁ with
            | none => none
            | some (restSteps, Ω_end) => some (step :: restSteps, Ω_end)
      | some _ => fanMergeSplitAbsLoop krate opaqueAdts aid fuel (idx + 1) Ω

private theorem fanMergeSplitAbsLoop_sound (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aid : AbsId) :
    ∀ (fuel idx : Nat) (Ω Ω' : SymState) (steps : List StateRelStep),
      fanMergeSplitAbsLoop krate opaqueAdts aid fuel idx Ω = some (steps, Ω') →
      runStateRelTrace? krate opaqueAdts Ω steps = some Ω'
  | 0, _, _, _, _, h => by simp [fanMergeSplitAbsLoop] at h
  | fuel + 1, idx, Ω, Ω', steps, h => by
    dsimp only [fanMergeSplitAbsLoop] at h
    cases hfa : Ω.findAbs? aid with
    | none => simp [hfa] at h
    | some A =>
      simp only [hfa] at h
      cases he : A.entries[idx]? with
      | none =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      | some e =>
        simp only [he] at h
        cases e with
        | projLoans σ τ rs =>
          cases rs with
          | nil => exact fanMergeSplitAbsLoop_sound krate opaqueAdts aid fuel (idx + 1) Ω Ω' steps h
          | cons r tl =>
            cases tl with
            | nil => exact fanMergeSplitAbsLoop_sound krate opaqueAdts aid fuel (idx + 1) Ω Ω' steps h
            | cons r' rest =>
              dsimp only at h
              split at h
              · cases h
              · cases happ : applyStateRelStep? krate opaqueAdts Ω
                    (.splitProjRegions aid idx [r] ((r' :: rest).filter (· != r))) with
                | none => simp [happ] at h
                | some Ω₁ =>
                  simp only [happ] at h
                  cases hrec : fanMergeSplitAbsLoop krate opaqueAdts aid fuel (idx + 1) Ω₁ with
                  | none => simp [hrec] at h
                  | some p =>
                    rcases p with ⟨restSteps, Ω_end⟩
                    simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    simp only [runStateRelTrace?, happ, Option.bind_some]
                    exact fanMergeSplitAbsLoop_sound krate opaqueAdts aid fuel (idx + 1) Ω₁ Ω_end restSteps hrec
        | projBorrows σ τ rs =>
          cases rs with
          | nil => exact fanMergeSplitAbsLoop_sound krate opaqueAdts aid fuel (idx + 1) Ω Ω' steps h
          | cons r tl =>
            cases tl with
            | nil => exact fanMergeSplitAbsLoop_sound krate opaqueAdts aid fuel (idx + 1) Ω Ω' steps h
            | cons r' rest =>
              dsimp only at h
              split at h
              · cases h
              · cases happ : applyStateRelStep? krate opaqueAdts Ω
                    (.splitProjRegions aid idx [r] ((r' :: rest).filter (· != r))) with
                | none => simp [happ] at h
                | some Ω₁ =>
                  simp only [happ] at h
                  cases hrec : fanMergeSplitAbsLoop krate opaqueAdts aid fuel (idx + 1) Ω₁ with
                  | none => simp [hrec] at h
                  | some p =>
                    rcases p with ⟨restSteps, Ω_end⟩
                    simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    simp only [runStateRelTrace?, happ, Option.bind_some]
                    exact fanMergeSplitAbsLoop_sound krate opaqueAdts aid fuel (idx + 1) Ω₁ Ω_end restSteps hrec
        | symProj _ _ _ _ | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
          exact fanMergeSplitAbsLoop_sound krate opaqueAdts aid fuel (idx + 1) Ω Ω' steps h

/-- Synthesize a `StateRel` trace splitting all multi-region `.projLoans`/`.projBorrows` entries
    inside abstraction `aid` into per-region `[ρ]` entries. -/
def synthSplitAbsProjRegions? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (aid : AbsId) : Option (List StateRelStep × SymState) :=
  match Ω.findAbs? aid with
  | none => none
  | some A =>
    let fuel := A.entries.foldl (fun acc e => acc + e.regions.length + 1) 1
    fanMergeSplitAbsLoop krate opaqueAdts aid fuel 0 Ω

theorem synthSplitAbsProjRegions?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {aid : AbsId} {steps : List StateRelStep}
    (h : synthSplitAbsProjRegions? krate opaqueAdts Ω aid = some (steps, Ω')) :
    runStateRelTrace? krate opaqueAdts Ω steps = some Ω' ∧ StateRel krate opaqueAdts Ω Ω' := by
  dsimp only [synthSplitAbsProjRegions?] at h
  cases hfa : Ω.findAbs? aid with
  | none => simp [hfa] at h
  | some A =>
    simp only [hfa] at h
    have hrun := fanMergeSplitAbsLoop_sound krate opaqueAdts aid _ 0 Ω Ω' steps h
    exact ⟨hrun, runStateRelTrace?_sound hrun⟩

/-- Synthesize a `StateRel` trace splitting all multi-region `.projLoans`/`.projBorrows` entries
    across `aids` (default: all abstractions in `Ω.abs`) into singleton `[ρ]` entries. -/
def synthSplitMultiRegionProjTrace? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (aids : List AbsId := Ω.abs.map RegionAbs.id) :
    Option (List StateRelStep × SymState) :=
  fanMergeChainTrace? krate opaqueAdts (synthSplitAbsProjRegions? krate opaqueAdts) Ω aids

theorem synthSplitMultiRegionProjTrace?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {aids : List AbsId} {steps : List StateRelStep}
    (h : synthSplitMultiRegionProjTrace? krate opaqueAdts Ω aids = some (steps, Ω')) :
    runStateRelTrace? krate opaqueAdts Ω steps = some Ω' ∧ StateRel krate opaqueAdts Ω Ω' := by
  have hrun := fanMergeChainTrace?_sound krate opaqueAdts
    (synthSplitAbsProjRegions? krate opaqueAdts)
    (fun _ _ _ _ hs => (synthSplitAbsProjRegions?_sound hs).1) aids Ω Ω' steps h
  exact ⟨hrun, runStateRelTrace?_sound hrun⟩

/-- Group descriptor for merging leaf abstractions `groupIds` into `targetId` (defaulting to
    `targetRegs` via `.pushEmptyAbs` when `groupIds = []`). -/
structure LeafMergeGroup where
  targetId   : AbsId
  groupIds   : List AbsId
  targetRegs : List RegionVar := []
  deriving DecidableEq, Repr, Inhabited

/-- Merge two abstractions `aid₁` and `aid₂` into `newAid`, automatically selecting
    `.mergeParentChild` when one waits on the other and `.mergeAbs` otherwise. -/
def mergeLeafAbsGroupStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (aid₁ aid₂ newAid : AbsId) : Option (StateRelStep × SymState) :=
  match Ω.findAbs? aid₁, Ω.findAbs? aid₂ with
  | some A₁, some A₂ =>
    let step :=
      if A₁.parents.contains aid₂ then StateRelStep.mergeParentChild aid₁ aid₂ newAid
      else if A₂.parents.contains aid₁ then StateRelStep.mergeParentChild aid₂ aid₁ newAid
      else StateRelStep.mergeAbs aid₁ aid₂ newAid
    (applyStateRelStep? krate opaqueAdts Ω step).map (step, ·)
  | _, _ => none

theorem mergeLeafAbsGroupStep?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {aid₁ aid₂ newAid : AbsId} {step : StateRelStep}
    (h : mergeLeafAbsGroupStep? krate opaqueAdts Ω aid₁ aid₂ newAid = some (step, Ω')) :
    applyStateRelStep? krate opaqueAdts Ω step = some Ω' ∧ StateRel krate opaqueAdts Ω Ω' := by
  dsimp only [mergeLeafAbsGroupStep?] at h
  cases h₁ : Ω.findAbs? aid₁ <;> cases h₂ : Ω.findAbs? aid₂ <;> simp [h₁, h₂] at h
  rcases h with ⟨happ, rfl⟩
  exact ⟨happ, .of_step (applyStateRelStep?_sound happ)⟩

private def fanMergeChainAbsAux (krate : Crate) (opaqueAdts : List TypeDeclId)
    (targetId : AbsId) : AbsId → List AbsId → AbsId → SymState → Option (List StateRelStep × SymState)
  | _, [], _, Ω => some ([], Ω)
  | curId, [lastId], _, Ω => do
    let (step, Ω₁) ← mergeLeafAbsGroupStep? krate opaqueAdts Ω curId lastId targetId
    return ([step], Ω₁)
  | curId, nextId :: a₃ :: rest, nextFresh, Ω => do
    let keepCur := (Ω.findAbs? curId).map RegionAbs.canEnd == some false
    let keepNext := (Ω.findAbs? nextId).map RegionAbs.canEnd == some false
    let midId :=
      if keepCur then curId
      else if keepNext then nextId
      else max Ω.freshAbsId (max nextFresh (targetId + 1))
    let (step, Ω₁) ← mergeLeafAbsGroupStep? krate opaqueAdts Ω curId nextId midId
    let (restSteps, Ω_end) ← fanMergeChainAbsAux krate opaqueAdts targetId midId (a₃ :: rest) (max nextFresh (midId + 1)) Ω₁
    return (step :: restSteps, Ω_end)

private theorem fanMergeChainAbsAux_sound (krate : Crate) (opaqueAdts : List TypeDeclId)
    (targetId : AbsId) :
    ∀ (curId : AbsId) (rem : List AbsId) (nextFresh : AbsId) (Ω Ω' : SymState)
      (steps : List StateRelStep),
      fanMergeChainAbsAux krate opaqueAdts targetId curId rem nextFresh Ω = some (steps, Ω') →
      runStateRelTrace? krate opaqueAdts Ω steps = some Ω'
  | _, [], _, Ω, Ω', steps, h => by
    simp only [fanMergeChainAbsAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | curId, [lastId], nf, Ω, Ω', steps, h => by
    simp only [fanMergeChainAbsAux, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at h
    rcases h with ⟨⟨step, Ω₁⟩, hstep, rfl, rfl⟩
    simp only [runStateRelTrace?, (mergeLeafAbsGroupStep?_sound hstep).1]; rfl
  | curId, nextId :: a₃ :: rest, nf, Ω, Ω', steps, h => by
    simp only [fanMergeChainAbsAux, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at h
    rcases h with ⟨⟨step, Ω₁⟩, hstep, ⟨restSteps, Ω_end⟩, hrec, rfl, rfl⟩
    simp only [runStateRelTrace?, (mergeLeafAbsGroupStep?_sound hstep).1, Option.bind_some]
    exact fanMergeChainAbsAux_sound krate opaqueAdts targetId _ (a₃ :: rest) _ Ω₁ Ω_end restSteps hrec

/-- Merge a list of abstraction IDs `groupIds` into `targetId`, respecting `canEnd = false` on
    external signature abstractions (`A₁.canEnd && A₂.canEnd`).
    - `[]` pushes an empty abstraction `{ id := targetId, regions := targetRegs, canEnd := true }`.
    - `[a]` renames/moves `a` to `targetId` (via a fresh empty helper if `a ≠ targetId`, or `[]` if `a = targetId`).
    - `a₁ :: a₂ :: rest` folds merges via `.mergeAbs` / `.mergeParentChild`, using fresh intermediate
      IDs and landing the final result at `targetId`. -/
def mergeLeafAbsGroup? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (groupIds : List AbsId) (targetId : AbsId)
    (targetRegs : List RegionVar := []) : Option (List StateRelStep × SymState) :=
  match groupIds with
  | [] => fanMergeTraceStep? krate opaqueAdts Ω (.pushEmptyAbs targetId targetRegs)
  | [a] =>
    if a == targetId then some ([], Ω)
    else do
      let tmp := max Ω.freshAbsId (targetId + 1)
      let s1 := StateRelStep.pushEmptyAbs tmp []
      let Ω₁ ← applyStateRelStep? krate opaqueAdts Ω s1
      let (s2, Ω₂) ← mergeLeafAbsGroupStep? krate opaqueAdts Ω₁ a tmp targetId
      return ([s1, s2], Ω₂)
  | a₁ :: a₂ :: rest =>
    fanMergeChainAbsAux krate opaqueAdts targetId a₁ (a₂ :: rest) (max Ω.freshAbsId (targetId + 1)) Ω

theorem mergeLeafAbsGroup?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {groupIds : List AbsId} {targetId : AbsId}
    {targetRegs : List RegionVar} {steps : List StateRelStep}
    (h : mergeLeafAbsGroup? krate opaqueAdts Ω groupIds targetId targetRegs = some (steps, Ω')) :
    runStateRelTrace? krate opaqueAdts Ω steps = some Ω' ∧ StateRel krate opaqueAdts Ω Ω' := by
  have hrun : runStateRelTrace? krate opaqueAdts Ω steps = some Ω' := by
    cases groupIds with
    | nil => exact fanMergeTraceStep?_sound h
    | cons a tl =>
      cases tl with
      | nil =>
        dsimp only [mergeLeafAbsGroup?] at h
        split at h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
        · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨Ω₁, h₁, ⟨s₂, Ω₂⟩, h₂, rfl, rfl⟩
          have hs₂ := (mergeLeafAbsGroupStep?_sound h₂).1
          rw [runStateRelTrace?, h₁]
          simp only [Option.bind_some, runStateRelTrace?, hs₂]
      | cons a₂ rest =>
        exact fanMergeChainAbsAux_sound krate opaqueAdts targetId a (a₂ :: rest) _ Ω Ω' steps h
  exact ⟨hrun, runStateRelTrace?_sound hrun⟩

/-- Merge a sequence of `LeafMergeGroup`s via `StateRel` steps. -/
def synthGroupLeafMergeTrace? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (groups : List LeafMergeGroup) : Option (List StateRelStep × SymState) :=
  fanMergeChainTrace? krate opaqueAdts
    (fun Ω_cur g => mergeLeafAbsGroup? krate opaqueAdts Ω_cur g.groupIds g.targetId g.targetRegs)
    Ω groups

theorem synthGroupLeafMergeTrace?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {groups : List LeafMergeGroup} {steps : List StateRelStep}
    (h : synthGroupLeafMergeTrace? krate opaqueAdts Ω groups = some (steps, Ω')) :
    runStateRelTrace? krate opaqueAdts Ω steps = some Ω' ∧ StateRel krate opaqueAdts Ω Ω' := by
  dsimp only [synthGroupLeafMergeTrace?] at h
  have hrun := fanMergeChainTrace?_sound krate opaqueAdts
    (fun Ω_cur g => mergeLeafAbsGroup? krate opaqueAdts Ω_cur g.groupIds g.targetId g.targetRegs)
    (fun _ _ _ _ hg => (mergeLeafAbsGroup?_sound hg).1) groups Ω Ω' steps h
  exact ⟨hrun, runStateRelTrace?_sound hrun⟩

/-- Clear all empty, parentless, waiter-free `canEnd = true` abstractions from `Ω`. -/
private def fanMergeClearEmptyAbsLoop (krate : Crate) (opaqueAdts : List TypeDeclId) :
    Nat → SymState → Option (List StateRelStep × SymState)
  | 0, Ω => some ([], Ω)
  | fuel + 1, Ω =>
    let cand? := Ω.abs.find? fun A =>
      A.canEnd && A.entries.isEmpty && A.parents.isEmpty &&
      Ω.abs.all (fun C => !C.parents.contains A.id)
    match cand? with
    | none => some ([], Ω)
    | some A =>
      match applyStateRelStep? krate opaqueAdts Ω (.clearAbs A.id) with
      | none => none
      | some Ω₁ =>
        match fanMergeClearEmptyAbsLoop krate opaqueAdts fuel Ω₁ with
        | none => none
        | some (rest, Ω_end) => some (.clearAbs A.id :: rest, Ω_end)

private theorem fanMergeClearEmptyAbsLoop_sound (krate : Crate) (opaqueAdts : List TypeDeclId) :
    ∀ (fuel : Nat) (Ω Ω' : SymState) (steps : List StateRelStep),
      fanMergeClearEmptyAbsLoop krate opaqueAdts fuel Ω = some (steps, Ω') →
      runStateRelTrace? krate opaqueAdts Ω steps = some Ω'
  | 0, Ω, Ω', steps, h => by
    simp only [fanMergeClearEmptyAbsLoop, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | fuel + 1, Ω, Ω', steps, h => by
    dsimp only [fanMergeClearEmptyAbsLoop] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    · rename_i A _
      cases happ : applyStateRelStep? krate opaqueAdts Ω (.clearAbs A.id) with
      | none => simp [happ] at h
      | some Ω₁ =>
        simp only [happ] at h
        cases hrec : fanMergeClearEmptyAbsLoop krate opaqueAdts fuel Ω₁ with
        | none => simp [hrec] at h
        | some p =>
          rcases p with ⟨rest, Ω_end⟩
          simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [runStateRelTrace?, happ, Option.bind_some]
          exact fanMergeClearEmptyAbsLoop_sound krate opaqueAdts fuel Ω₁ Ω_end rest hrec

/-- Plan controlling how concrete Mode-2 entry states (`mkInitSymResult?`) are aligned to
    polymorphic `substGSymState` expectations. -/
structure EntryAlignPlan where
  liftParamsToGenSyms  : Bool := true
  mergeIntoSingleMain  : Bool := true
  splitMultiProjs      : Bool := true
  clearEmptyCanEnd     : Bool := false
  entryMergeGroups     : List LeafMergeGroup := []
  entryPerms           : List (AbsId × List AbsProjEntry) := []
  targetState?         : Option SymState := none

instance : Inhabited EntryAlignPlan := ⟨{}⟩

private def fanMergeAlignToSymB? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (mainAbsIds : List (RegionVar × AbsId)) (mergeSingle : Bool) (Ω : SymState)
    (slotIdx : LocalId) (σ_g : SymId) (τ : SymTy) : Option (List StateRelStep × SymState) :=
  let σ_use := if !Ω.hasSym σ_g then σ_g else Ω.freshSym
  let aid_new := Ω.freshAbsId
  let regs := fanMergeFreshMask τ
  let s1 := StateRelStep.valToSymB (.localHole slotIdx .hole) σ_use τ aid_new regs
  match applyStateRelStep? krate opaqueAdts Ω s1 with
  | none => none
  | some Ω₁ =>
    let mergeStep? : Option (List StateRelStep × SymState) :=
      if mergeSingle then
        match regs with
        | [ρ] =>
          match lookupDagAbsId? mainAbsIds ρ with
          | some mainId => mergeLeafAbsGroup? krate opaqueAdts Ω₁ [mainId, aid_new] mainId [ρ]
          | none => some ([], Ω₁)
        | _ => some ([], Ω₁)
      else some ([], Ω₁)
    match mergeStep? with
    | none => none
    | some (trM, Ω₂) =>
      if σ_use != σ_g && !Ω₂.hasSym σ_g then
        match fanMergeTraceStep? krate opaqueAdts Ω₂ (.substSymB σ_g σ_use) with
        | none => none
        | some (trS, Ω₃) => some (s1 :: trM ++ trS, Ω₃)
      else some (s1 :: trM, Ω₂)

private theorem fanMergeAlignToSymB?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {mainAbsIds : List (RegionVar × AbsId)} {mergeSingle : Bool} {Ω Ω' : SymState}
    {slotIdx : LocalId} {σ_g : SymId} {τ : SymTy} {steps : List StateRelStep}
    (h : fanMergeAlignToSymB? krate opaqueAdts mainAbsIds mergeSingle Ω slotIdx σ_g τ =
      some (steps, Ω')) :
    runStateRelTrace? krate opaqueAdts Ω steps = some Ω' := by
  dsimp only [fanMergeAlignToSymB?] at h
  generalize hσ : (if !Ω.hasSym σ_g then σ_g else Ω.freshSym) = σ_use at h
  cases happ₁ : applyStateRelStep? krate opaqueAdts Ω
      (StateRelStep.valToSymB (.localHole slotIdx .hole) σ_use τ Ω.freshAbsId (fanMergeFreshMask τ)) with
  | none => rw [happ₁] at h; cases h
  | some Ω₁ =>
    rw [happ₁] at h; dsimp only at h
    cases hm : (if mergeSingle then match fanMergeFreshMask τ with
      | [ρ] => match lookupDagAbsId? mainAbsIds ρ with
        | some mainId => mergeLeafAbsGroup? krate opaqueAdts Ω₁ [mainId, Ω.freshAbsId] mainId [ρ]
        | none => some ([], Ω₁)
      | _ => some ([], Ω₁) else some ([], Ω₁)) with
    | none => rw [hm] at h; cases h
    | some pM =>
      rcases pM with ⟨trM, Ω₂⟩; rw [hm] at h; dsimp only at h
      have hrunM : runStateRelTrace? krate opaqueAdts Ω₁ trM = some Ω₂ := by
        split at hm
        · split at hm
          · split at hm
            · exact (mergeLeafAbsGroup?_sound hm).1
            · simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; rfl
          · simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; rfl
        · simp only [Option.some.injEq, Prod.mk.injEq] at hm; rcases hm with ⟨rfl, rfl⟩; rfl
      by_cases hren : (σ_use != σ_g && !Ω₂.hasSym σ_g) = true
      · simp only [hren, ↓reduceIte] at h
        cases hS : fanMergeTraceStep? krate opaqueAdts Ω₂ (.substSymB σ_g σ_use) with
        | none => rw [hS] at h; cases h
        | some pS =>
          rcases pS with ⟨trS, Ω₃⟩
          rw [hS] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          change (applyStateRelStep? krate opaqueAdts Ω _).bind
            (runStateRelTrace? krate opaqueAdts · (trM ++ trS)) = some Ω₃
          rw [happ₁, Option.bind_some]
          exact fanMerge_runStateRelTrace?_append hrunM (fanMergeTraceStep?_sound hS)
      · have hrenF : (σ_use != σ_g && !Ω₂.hasSym σ_g) = false := Bool.eq_false_iff.mpr hren
        simp only [hrenF, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        change (applyStateRelStep? krate opaqueAdts Ω _).bind
          (runStateRelTrace? krate opaqueAdts · trM) = some Ω₂
        rw [happ₁, Option.bind_some]
        exact hrunM

private def fanMergeAlignParamSlot? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (mainAbsIds : List (RegionVar × AbsId))
    (mergeSingle : Bool) (Ω : SymState) (slotIdx : LocalId) (v_gen : SymVal) :
    Option (List StateRelStep × SymState) :=
  let v_tgt := substGSymVal gs ntc v_gen
  match Ω.getLocal? slotIdx with
  | some (.live v_cur) =>
    if v_cur == v_tgt then some ([], Ω)
    else match v_tgt with
    | .symB σ_g τ =>
      match v_cur with
      | .symB σ_i τ' =>
        if τ' == τ && σ_i != σ_g && !Ω.hasSym σ_g then
          fanMergeTraceStep? krate opaqueAdts Ω (.substSymB σ_g σ_i)
        else some ([], Ω)
      | _ => fanMergeAlignToSymB? krate opaqueAdts mainAbsIds mergeSingle Ω slotIdx σ_g τ
    | .sym σ_g τ =>
      if !τ.hasBorrows && v_cur.hasNoLoansOrBorrows && v_cur.isPlain && !Ω.hasSym σ_g then
        fanMergeTraceStep? krate opaqueAdts Ω (.valToSym (.localHole slotIdx .hole) σ_g τ)
      else some ([], Ω)
    | .borrowMut _ (.symB σ_g τ) =>
      match v_cur with
      | .borrowMut _ (.symB σ_i τ') =>
        if τ' == τ && σ_i != σ_g && !Ω.hasSym σ_g then
          fanMergeTraceStep? krate opaqueAdts Ω (.substSymB σ_g σ_i)
        else some ([], Ω)
      | _ => some ([], Ω)
    | _ => some ([], Ω)
  | _ => some ([], Ω)

private theorem fanMergeAlignParamSlot?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {mainAbsIds : List (RegionVar × AbsId)}
    {mergeSingle : Bool} {Ω Ω' : SymState} {slotIdx : LocalId} {v_gen : SymVal}
    {steps : List StateRelStep}
    (h : fanMergeAlignParamSlot? krate opaqueAdts gs ntc mainAbsIds mergeSingle Ω slotIdx v_gen =
      some (steps, Ω')) :
    runStateRelTrace? krate opaqueAdts Ω steps = some Ω' := by
  dsimp only [fanMergeAlignParamSlot?] at h
  cases hloc : Ω.getLocal? slotIdx with
  | none =>
    simp only [hloc, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | some slot =>
    cases slot with
    | dead _ =>
      simp only [hloc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | live v_cur =>
      simp only [hloc] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      · cases hsub : substGSymVal gs ntc v_gen with
        | bool _ | int _ _ | char _ | fnDef _ | tuple _ | variant _ _ _ _ | array _ _
        | slice _ | box _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _
        | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
          simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
        | sym σ_g τ =>
          simp only [hsub] at h
          split at h
          · exact fanMergeTraceStep?_sound h
          · simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; rfl
        | symB σ_g τ =>
          simp only [hsub] at h
          split at h
          · split at h
            · exact fanMergeTraceStep?_sound h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; rfl
          · exact fanMergeAlignToSymB?_sound h
        | borrowMut ℓ_g inner_g =>
          rw [hsub] at h
          cases inner_g with
          | symB σ_g τ =>
            dsimp only at h
            cases v_cur with
            | borrowMut ℓ_i inner_i =>
              cases inner_i with
              | symB σ_i τ' =>
                dsimp only at h
                split at h
                · exact fanMergeTraceStep?_sound h
                · simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩; rfl
              | bool _ | int _ _ | char _ | fnDef _ | tuple _ | variant _ _ _ _ | array _ _
              | slice _ | box _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowMut _ _
              | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩; rfl
            | bool _ | int _ _ | char _ | fnDef _ | tuple _ | variant _ _ _ _ | array _ _
            | slice _ | box _ | boxDerefPtr _ _ | bot _ | loanMut _ _
            | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩; rfl
          | bool _ | int _ _ | char _ | fnDef _ | tuple _ | variant _ _ _ _ | array _ _
          | slice _ | box _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | borrowMut _ _
          | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩; rfl

/-- Synthesize a `StateRel` alignment trace from a concrete Mode-2 entry state `initResInst.state`
    (lifting unfolded parameter borrows into `.symB`, splitting multi-region projectors, merging
    grouped leaf abstractions, permuting entries, and optionally verifying `SymState.beq` against
    `plan.targetState?`). -/
def synthAlignEntryToSubstG? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (gs : GenSubst) (ntc : Nat := 0) (initResInst : InitSymResult)
    (paramVals_gen : List SymVal) (plan : EntryAlignPlan := {}) :
    Option (List StateRelStep × SymState) :=
  let Ω₀ := initResInst.state
  let stepP :=
    if plan.liftParamsToGenSyms then
      fanMergeChainTrace? krate opaqueAdts
        (fun Ω (p : SymVal × Nat) =>
          fanMergeAlignParamSlot? krate opaqueAdts gs ntc initResInst.mainAbsIds
            plan.mergeIntoSingleMain Ω p.2 p.1)
        Ω₀ (paramVals_gen.zipIdx 1)
    else some ([], Ω₀)
  match stepP with
  | none => none
  | some (trP, Ω₁) =>
    let stepS :=
      if plan.splitMultiProjs then synthSplitMultiRegionProjTrace? krate opaqueAdts Ω₁
      else some ([], Ω₁)
    match stepS with
    | none => none
    | some (trS, Ω₂) =>
      match synthGroupLeafMergeTrace? krate opaqueAdts Ω₂ plan.entryMergeGroups with
      | none => none
      | some (trG, Ω₃) =>
        match fanMergeChainTrace? krate opaqueAdts
            (fun Ω (p : AbsId × List AbsProjEntry) =>
              fanMergeTraceStep? krate opaqueAdts Ω (.absPerm p.1 p.2))
            Ω₃ plan.entryPerms with
        | none => none
        | some (trPerm, Ω₄) =>
          let stepClr :=
            if plan.clearEmptyCanEnd then
              fanMergeClearEmptyAbsLoop krate opaqueAdts (Ω₄.abs.length + 1) Ω₄
            else some ([], Ω₄)
          match stepClr with
          | none => none
          | some (trClr, Ω₅) =>
            let allSteps := trP ++ trS ++ trG ++ trPerm ++ trClr
            match plan.targetState? with
            | none => some (allSteps, Ω₅)
            | some Ω_tgt =>
              if Ω₅.beq Ω_tgt then some (allSteps, Ω_tgt) else none

theorem synthAlignEntryToSubstG?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {initResInst : InitSymResult}
    {paramVals_gen : List SymVal} {plan : EntryAlignPlan}
    {steps : List StateRelStep} {Ω_out : SymState}
    (h : synthAlignEntryToSubstG? krate opaqueAdts gs ntc initResInst paramVals_gen plan =
      some (steps, Ω_out)) :
    runStateRelTrace? krate opaqueAdts initResInst.state steps = some Ω_out ∧
    StateRel krate opaqueAdts initResInst.state Ω_out := by
  dsimp only [synthAlignEntryToSubstG?] at h
  cases hP : (if plan.liftParamsToGenSyms then
      fanMergeChainTrace? krate opaqueAdts
        (fun Ω (p : SymVal × Nat) =>
          fanMergeAlignParamSlot? krate opaqueAdts gs ntc initResInst.mainAbsIds
            plan.mergeIntoSingleMain Ω p.2 p.1)
        initResInst.state (paramVals_gen.zipIdx 1)
    else some ([], initResInst.state)) with
  | none => rw [hP] at h; cases h
  | some pP =>
    rcases pP with ⟨trP, Ω₁⟩; rw [hP] at h; dsimp only at h
    cases hS : (if plan.splitMultiProjs then synthSplitMultiRegionProjTrace? krate opaqueAdts Ω₁
      else some ([], Ω₁)) with
    | none => rw [hS] at h; cases h
    | some pS =>
      rcases pS with ⟨trS, Ω₂⟩; rw [hS] at h; dsimp only at h
      cases hG : synthGroupLeafMergeTrace? krate opaqueAdts Ω₂ plan.entryMergeGroups with
      | none => rw [hG] at h; cases h
      | some pG =>
        rcases pG with ⟨trG, Ω₃⟩; rw [hG] at h; dsimp only at h
        cases hPerm : fanMergeChainTrace? krate opaqueAdts
            (fun Ω (p : AbsId × List AbsProjEntry) =>
              fanMergeTraceStep? krate opaqueAdts Ω (.absPerm p.1 p.2))
            Ω₃ plan.entryPerms with
        | none => rw [hPerm] at h; cases h
        | some pPerm =>
          rcases pPerm with ⟨trPerm, Ω₄⟩; rw [hPerm] at h; dsimp only at h
          cases hClr : (if plan.clearEmptyCanEnd then
              fanMergeClearEmptyAbsLoop krate opaqueAdts (Ω₄.abs.length + 1) Ω₄
            else some ([], Ω₄)) with
          | none => rw [hClr] at h; cases h
          | some pClr =>
            rcases pClr with ⟨trClr, Ω₅⟩; rw [hClr] at h; dsimp only at h
            have hrP : runStateRelTrace? krate opaqueAdts initResInst.state trP = some Ω₁ := by
              split at hP
              · exact fanMergeChainTrace?_sound krate opaqueAdts _
                  (fun _ _ _ _ hs => fanMergeAlignParamSlot?_sound hs) _ _ _ _ hP
              · simp only [Option.some.injEq, Prod.mk.injEq] at hP; rcases hP with ⟨rfl, rfl⟩; rfl
            have hrS : runStateRelTrace? krate opaqueAdts Ω₁ trS = some Ω₂ := by
              split at hS
              · exact (synthSplitMultiRegionProjTrace?_sound hS).1
              · simp only [Option.some.injEq, Prod.mk.injEq] at hS; rcases hS with ⟨rfl, rfl⟩; rfl
            have hrG := (synthGroupLeafMergeTrace?_sound hG).1
            have hrPerm := fanMergeChainTrace?_sound krate opaqueAdts _
              (fun _ _ _ _ hs => fanMergeTraceStep?_sound hs) _ _ _ _ hPerm
            have hrClr : runStateRelTrace? krate opaqueAdts Ω₄ trClr = some Ω₅ := by
              split at hClr
              · exact fanMergeClearEmptyAbsLoop_sound krate opaqueAdts _ _ _ _ hClr
              · simp only [Option.some.injEq, Prod.mk.injEq] at hClr; rcases hClr with ⟨rfl, rfl⟩; rfl
            have hrun₅ : runStateRelTrace? krate opaqueAdts initResInst.state
                (trP ++ trS ++ trG ++ trPerm ++ trClr) = some Ω₅ := by
              simpa only [List.append_assoc] using
                fanMerge_runStateRelTrace?_append hrP
                  (fanMerge_runStateRelTrace?_append hrS
                    (fanMerge_runStateRelTrace?_append hrG
                      (fanMerge_runStateRelTrace?_append hrPerm hrClr)))
            cases h_tgt : plan.targetState? with
            | none =>
              rw [h_tgt] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              exact ⟨hrun₅, runStateRelTrace?_sound hrun₅⟩
            | some Ω_tgt =>
              rw [h_tgt] at h; dsimp only at h
              split at h
              · rename_i hbeq
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                rw [← SymState.beq_sound hbeq]
                exact ⟨hrun₅, runStateRelTrace?_sound hrun₅⟩
              · cases h

end LeafMergeAndEntryAlign

/-! ## Section 2: Exit Reconciliation & End-to-End Flat Mode-2 Lowerer (`lowerFlatMode2Cert?`) -/

section ExitReconcileAndFlatLowerer

/-- Move every abstraction `aid ∈ targetOrder` to the back of `Ω.abs` in order (by merging with
    a fresh empty `canEnd = true` abstraction), restoring exact `buildDagAbsList` ordering. -/
private def fanMergeReorderAbs (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) (targetOrder : List AbsId) : Option (List StateRelStep × SymState) :=
  if Ω.abs.map RegionAbs.id == targetOrder then some ([], Ω)
  else
    fanMergeChainTrace? krate opaqueAdts
      (fun Ω_cur aid => do
        let tmp := Ω_cur.freshAbsId
        let s1 := StateRelStep.pushEmptyAbs tmp []
        let Ω₁ ← applyStateRelStep? krate opaqueAdts Ω_cur s1
        let (s2, Ω₂) ← mergeLeafAbsGroupStep? krate opaqueAdts Ω₁ aid tmp aid
        return ([s1, s2], Ω₂))
      Ω targetOrder

private theorem fanMergeReorderAbs_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {targetOrder : List AbsId} {steps : List StateRelStep}
    (h : fanMergeReorderAbs krate opaqueAdts Ω targetOrder = some (steps, Ω')) :
    runStateRelTrace? krate opaqueAdts Ω steps = some Ω' := by
  dsimp only [fanMergeReorderAbs] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  · refine fanMergeChainTrace?_sound krate opaqueAdts _ (fun Ω_cur aid tr Ω_res hf => ?_)
      targetOrder Ω Ω' steps h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at hf
    rcases hf with ⟨Ω₁, h₁, ⟨s₂, Ω₂⟩, h₂, rfl, rfl⟩
    have hs₂ := (mergeLeafAbsGroupStep?_sound h₂).1
    rw [runStateRelTrace?, h₁]
    simp only [Option.bind_some, runStateRelTrace?, hs₂]

private def fanMergeCanonicalizeFinalEntries? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (initRes : InitSymResult) (Ω : SymState) : Option (List StateRelStep × SymState) :=
  match Ω.getLocal? 0 with
  | some (.live v_ret) =>
    match matchRetProjDag? krate opaqueAdts Ω initRes.mainAbsIds initRes.info.sig.output v_ret with
    | none => some ([], Ω)
    | some (A_out_ret, P_out_ret, _) =>
      let targets := initRes.info.outlivesDagOrder.flatMap fun ρ =>
        let mainTarget :=
          match lookupDagAbsId? initRes.mainAbsIds ρ with
          | some aid => [(aid, A_out_ret ρ ++ initRes.extEntries ρ, false)]
          | none => []
        if initRes.info.sig.nestedInnerRegions.contains ρ then
          let pipeTarget :=
            match lookupDagAbsId? initRes.pipeAbsIds ρ with
            | some aid => [(aid, P_out_ret ρ ++ initRes.extEntriesPipe ρ, true)]
            | none => []
          pipeTarget ++ mainTarget
        else mainTarget
      fanMergeChainTrace? krate opaqueAdts
        (fun Ω_cur (aid, pre, isPipe) =>
          match Ω_cur.findAbs? aid with
          | none => some ([], Ω_cur)
          | some A =>
            match fanMergeSubtractPrefix? pre A.entries with
            | none => some ([], Ω_cur)
            | some rem =>
              let muts := rem.filter fun
                | .borrowMut _ (.ignored _) => isPipe
                | .loanMut _ _ => !isPipe
                | _ => false
              let projs := rem.filter fun
                | .projBorrows _ _ _ => isPipe
                | .projLoans _ _ _ => !isPipe
                | _ => false
              let rest := rem.filter fun
                | .borrowMut _ (.ignored _) => !isPipe
                | .loanMut _ _ => isPipe
                | .projBorrows _ _ _ => !isPipe
                | .projLoans _ _ _ => isPipe
                | _ => true
              let es' := pre ++ muts ++ projs ++ rest
              if A.entries == es' then some ([], Ω_cur)
              else fanMergeTraceStep? krate opaqueAdts Ω_cur (.absPerm aid es'))
        Ω targets
  | _ => some ([], Ω)

private theorem fanMergeCanonicalizeFinalEntries?_sound {krate : Crate}
    {opaqueAdts : List TypeDeclId} {initRes : InitSymResult} {Ω Ω' : SymState}
    {steps : List StateRelStep}
    (h : fanMergeCanonicalizeFinalEntries? krate opaqueAdts initRes Ω = some (steps, Ω')) :
    runStateRelTrace? krate opaqueAdts Ω steps = some Ω' := by
  dsimp only [fanMergeCanonicalizeFinalEntries?] at h
  cases hloc : Ω.getLocal? 0 with
  | none =>
    simp only [hloc, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | some slot =>
    cases slot with
    | dead _ =>
      simp only [hloc, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; rfl
    | live v_ret =>
      simp only [hloc] at h
      cases hm : matchRetProjDag? krate opaqueAdts Ω initRes.mainAbsIds initRes.info.sig.output v_ret with
      | none =>
        simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; rfl
      | some res =>
        rcases res with ⟨A_out_ret, P_out_ret, S_ret⟩
        simp only [hm] at h
        refine fanMergeChainTrace?_sound krate opaqueAdts _ (fun Ω_cur p tr Ω_res hf => ?_)
          _ Ω Ω' steps h
        rcases p with ⟨aid, pre, isPipe⟩
        dsimp only at hf
        cases hfa : Ω_cur.findAbs? aid with
        | none =>
          simp only [hfa, Option.some.injEq, Prod.mk.injEq] at hf
          rcases hf with ⟨rfl, rfl⟩; rfl
        | some A =>
          simp only [hfa] at hf
          cases hsub : fanMergeSubtractPrefix? pre A.entries with
          | none =>
            simp only [hsub, Option.some.injEq, Prod.mk.injEq] at hf
            rcases hf with ⟨rfl, rfl⟩; rfl
          | some rem =>
            simp only [hsub] at hf
            split at hf
            · simp only [Option.some.injEq, Prod.mk.injEq] at hf
              rcases hf with ⟨rfl, rfl⟩; rfl
            · exact fanMergeTraceStep?_sound hf

/-- Exit reconciliation trace synthesizer preparing `Ω_body_end` for `checkSubstGFinalSymDag?`:
    1. Splits any remaining multi-region projectors via `synthSplitMultiRegionProjTrace?`.
    2. Merges grouped leaf/body abstractions into signature abstractions via `synthGroupLeafMergeTrace?`.
    3. Clears any empty parentless `canEnd = true` abstractions via `.clearAbs`.
    4. Restores `buildDagAbsList` abstraction ordering and canonicalizes `A.entries` via `.absPerm`
       (plus optional `customPerms`). -/
def synthExitReconcileTrace? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (initResInst : InitSymResult) (Ω : SymState)
    (exitGroups : List LeafMergeGroup := [])
    (customPerms : List (AbsId × List AbsProjEntry) := []) :
    Option (List StateRelStep × SymState) :=
  match synthSplitMultiRegionProjTrace? krate opaqueAdts Ω with
  | none => none
  | some (trS, Ω₁) =>
    match synthGroupLeafMergeTrace? krate opaqueAdts Ω₁ exitGroups with
    | none => none
    | some (trG, Ω₂) =>
      match fanMergeClearEmptyAbsLoop krate opaqueAdts (Ω₂.abs.length + 1) Ω₂ with
      | none => none
      | some (trClr, Ω₃) =>
        let targetOrder := (buildDagAbsList initResInst.info initResInst.mainAbsIds
          initResInst.pipeAbsIds (fun _ => []) (fun _ => []) false).map RegionAbs.id
        match fanMergeReorderAbs krate opaqueAdts Ω₃ targetOrder with
        | none => none
        | some (trOrd, Ω₄) =>
          match fanMergeCanonicalizeFinalEntries? krate opaqueAdts initResInst Ω₄ with
          | none => none
          | some (trCan, Ω₅) =>
            match fanMergeChainTrace? krate opaqueAdts
                (fun Ωc (p : AbsId × List AbsProjEntry) =>
                  fanMergeTraceStep? krate opaqueAdts Ωc (.absPerm p.1 p.2))
                Ω₅ customPerms with
            | none => none
            | some (trCP, Ω₆) =>
              some (trS ++ trG ++ trClr ++ trOrd ++ trCan ++ trCP, Ω₆)

theorem synthExitReconcileTrace?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {initResInst : InitSymResult} {Ω Ω_exit : SymState}
    {exitGroups : List LeafMergeGroup} {customPerms : List (AbsId × List AbsProjEntry)}
    {steps : List StateRelStep}
    (h : synthExitReconcileTrace? krate opaqueAdts initResInst Ω exitGroups customPerms =
      some (steps, Ω_exit)) :
    runStateRelTrace? krate opaqueAdts Ω steps = some Ω_exit ∧
    StateRel krate opaqueAdts Ω Ω_exit := by
  dsimp only [synthExitReconcileTrace?] at h
  cases hS : synthSplitMultiRegionProjTrace? krate opaqueAdts Ω with
  | none => rw [hS] at h; cases h
  | some pS =>
    rcases pS with ⟨trS, Ω₁⟩; rw [hS] at h; dsimp only at h
    cases hG : synthGroupLeafMergeTrace? krate opaqueAdts Ω₁ exitGroups with
    | none => rw [hG] at h; cases h
    | some pG =>
      rcases pG with ⟨trG, Ω₂⟩; rw [hG] at h; dsimp only at h
      cases hClr : fanMergeClearEmptyAbsLoop krate opaqueAdts (Ω₂.abs.length + 1) Ω₂ with
      | none => rw [hClr] at h; cases h
      | some pClr =>
        rcases pClr with ⟨trClr, Ω₃⟩; rw [hClr] at h; dsimp only at h
        cases hOrd : fanMergeReorderAbs krate opaqueAdts Ω₃ _ with
        | none => rw [hOrd] at h; cases h
        | some pOrd =>
          rcases pOrd with ⟨trOrd, Ω₄⟩; rw [hOrd] at h; dsimp only at h
          cases hCan : fanMergeCanonicalizeFinalEntries? krate opaqueAdts initResInst Ω₄ with
          | none => rw [hCan] at h; cases h
          | some pCan =>
            rcases pCan with ⟨trCan, Ω₅⟩; rw [hCan] at h; dsimp only at h
            cases hCP : fanMergeChainTrace? krate opaqueAdts _ Ω₅ customPerms with
            | none => rw [hCP] at h; cases h
            | some pCP =>
              rcases pCP with ⟨trCP, Ω₆⟩
              rw [hCP] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hrS := (synthSplitMultiRegionProjTrace?_sound hS).1
              have hrG := (synthGroupLeafMergeTrace?_sound hG).1
              have hrClr := fanMergeClearEmptyAbsLoop_sound krate opaqueAdts _ _ _ _ hClr
              have hrOrd := fanMergeReorderAbs_sound hOrd
              have hrCan := fanMergeCanonicalizeFinalEntries?_sound hCan
              have hrCP := fanMergeChainTrace?_sound krate opaqueAdts _
                (fun _ _ _ _ hs => fanMergeTraceStep?_sound hs) _ _ _ _ hCP
              have hrun : runStateRelTrace? krate opaqueAdts Ω
                  (trS ++ trG ++ trClr ++ trOrd ++ trCan ++ trCP) = some Ω₆ := by
                simpa only [List.append_assoc] using
                  fanMerge_runStateRelTrace?_append hrS
                    (fanMerge_runStateRelTrace?_append hrG
                      (fanMerge_runStateRelTrace?_append hrClr
                        (fanMerge_runStateRelTrace?_append hrOrd
                          (fanMerge_runStateRelTrace?_append hrCan hrCP))))
              exact ⟨hrun, runStateRelTrace?_sound hrun⟩

/-! ### End-to-End Flat Mode-2 Lowerer (`FlatMode2LoweredCert` / `lowerFlatMode2Cert?`) -/

/-- Polymorphic body phase in a flat Mode-2 function derivation. -/
inductive FlatMode2PolyPhase where
  | reorg
      (trace : List ReorgStep)
      (ΩPoly? : Option SymState := none)
      (ΩInstStart? : Option SymState := none)
  | stateRel
      (nextAbsId : AbsId)
      (ΩPoly : SymState)
      (steps : List StateRelStep)
      (ΩInstStart? : Option SymState := none)
  | join
      (nextAbsId : AbsId)
      (branches : List (SymState × List StateRelStep))
      (ΩJoinPoly : SymState)

/-- Lowered concrete body phase produced by `lowerFlatMode2Cert?`. -/
inductive FlatMode2ConcretePhase where
  | reorg    (ΩIn ΩOut : SymState) (trace : List ReorgStep)
  | stateRel (ΩIn ΩOut : SymState) (steps : List StateRelStep)
  | join     (branches : List (SymState × List StateRelStep)) (ΩJoin : SymState)

/-- Input polymorphic derivation bundle for `lowerFlatMode2Cert?`. -/
structure FlatMode2PolyCert where
  fdGen          : FunDecl
  infoGen        : InferredSigSlots
  extraLocalsGen : List (LocalId × SymTy) := []
  paramValsGen   : List SymVal
  Ω₀Gen          : SymState
  phases         : List FlatMode2PolyPhase := []
  ΩEndGen        : SymState
  ΩExitStart?    : Option SymState := none

/-- Lowered concrete Mode-2 certificate produced by `lowerFlatMode2Cert?`. -/
structure FlatMode2LoweredCert where
  sigInst       : SymFunSig
  initResInst   : InitSymResult
  entryTrace    : List StateRelStep
  ΩEntryAligned : SymState
  loweredPhases : List FlatMode2ConcretePhase
  ΩBodyEnd      : SymState
  exitTrace     : List StateRelStep
  ΩExit         : SymState
  ΩFinal        : SymState
  contract      : FinalSymContract

/-- Declarative soundness of a single lowered concrete phase against its polymorphic source. -/
def FlatMode2PhaseSound (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId) :
    FlatMode2PolyPhase → FlatMode2ConcretePhase → Prop
  | .reorg _ _ _, .reorg ΩIn ΩOut tr' =>
      Reorg krate opaqueAdts ΩIn ΩOut ∧
      runReorgTrace? krate opaqueAdts ΩIn tr' = some ΩOut
  | .stateRel _ _ _ _, .stateRel ΩIn ΩOut st' =>
      StateRel krate opaqueAdts ΩIn ΩOut ∧
      runStateRelTrace? krate opaqueAdts ΩIn st' = some ΩOut
  | .join _ branches _, .join branches' ΩJoin =>
      JoinBranches krate opaqueAdts
        (branches.map (fun p => substGSymState gs ntc tyVarsOfReg p.1)) ΩJoin ∧
      checkJoinBranches? krate opaqueAdts branches' ΩJoin = true
  | _, _ => False

/-- End-to-end declarative soundness of `FlatMode2LoweredCert`. -/
structure FlatMode2LoweredCert.Sound (krate : Crate) (opaqueAdts : List TypeDeclId)
    (fdInst : FunDecl) (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId)
    (callerOutlives : List (RegionVar × RegionVar))
    (carrierPairs : List (Nat × TypeVarId))
    (cert : FlatMode2PolyCert) (out : FlatMode2LoweredCert) (aliasFuel : Nat) : Prop where
  validSubst       : ValidTySubstMulti krate opaqueAdts cert.fdGen.generics callerOutlives gs carrierPairs
  sigEq            : out.sigInst = substGSymFunSig cert.infoGen.sig gs ntc callerOutlives
  sigIsDag         : (inferSigSlots out.sigInst).isDag = true
  sigWellScoped    : out.sigInst.dagWellScopedFor fdInst
                       ((substGExtraLocals gs ntc cert.extraLocalsGen).map Prod.snd) = true
  initDagInst      : InitSymDag krate fdInst aliasFuel out.initResInst.info
                       out.initResInst.mainAbsIds out.initResInst.pipeAbsIds
                       out.initResInst.extEntries out.initResInst.extEntriesPipe
                       out.initResInst.paramVals out.initResInst.state
  entryStateRel    : StateRel krate opaqueAdts out.initResInst.state out.ΩEntryAligned
  phasesSound      : List.Forall₂
                       (FlatMode2PhaseSound krate opaqueAdts gs ntc tyVarsOfReg)
                       cert.phases out.loweredPhases
  exitReconcileRel : ∀ ΩStart,
                       ΩStart = cert.ΩExitStart?.getD out.ΩBodyEnd →
                       StateRel krate opaqueAdts ΩStart out.ΩExit
  exitCanEndFalse  : ∀ A ∈ out.ΩExit.abs, A.canEnd = false
  finalCanEndFalse : ∀ A ∈ out.ΩFinal.abs, A.canEnd = false
  finalSymDag      : FinalSymDag krate out.initResInst out.ΩExit opaqueAdts out.ΩFinal out.contract

private def fanMergeLowerPhase (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan)
    (Ω_cur : SymState) (ph : FlatMode2PolyPhase) :
    Option (FlatMode2ConcretePhase × SymState) :=
  match ph with
  | .reorg tr Ωp? Ωin? =>
    let Ω_in := Ωin?.getD Ω_cur
    match substGReorgTraceState? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_in tr Ωp? with
    | none => none
    | some (tr', Ω_out) => some (.reorg Ω_in Ω_out tr', Ω_out)
  | .stateRel nid Ωp steps Ωin? =>
    let Ω_in := Ωin?.getD Ω_cur
    match substGStateRelTrace? krate opaqueAdts gs ntc tyVarsOfReg nid Ωp steps with
    | none => none
    | some (steps', _, _) =>
      match runStateRelTrace? krate opaqueAdts Ω_in steps' with
      | none => none
      | some Ω_out => some (.stateRel Ω_in Ω_out steps', Ω_out)
  | .join nid branches Ω_join_poly =>
    let Ω_join_inst := substGSymState gs ntc tyVarsOfReg Ω_join_poly
    match substGJoinBranches? krate opaqueAdts gs ntc tyVarsOfReg nid branches Ω_join_inst with
    | none => none
    | some branches' => some (.join branches' Ω_join_inst, Ω_join_inst)

private theorem fanMergeLowerPhase_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {tyVarsOfReg : RegionVar → List TypeVarId}
    {pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan}
    {Ω_cur Ω_next : SymState} {ph : FlatMode2PolyPhase} {ph' : FlatMode2ConcretePhase}
    (h : fanMergeLowerPhase krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_cur ph = some (ph', Ω_next)) :
    FlatMode2PhaseSound krate opaqueAdts gs ntc tyVarsOfReg ph ph' := by
  cases ph with
  | reorg tr Ωp? Ωin? =>
    dsimp only [fanMergeLowerPhase] at h
    cases htr : substGReorgTraceState? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter?
        (Ωin?.getD Ω_cur) tr Ωp? with
    | none => rw [htr] at h; cases h
    | some p =>
      rcases p with ⟨tr', Ω_out⟩
      rw [htr] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨substGReorgTraceState?_sound htr, substGReorgTraceState?_runReorgTrace? htr⟩
  | stateRel nid Ωp steps Ωin? =>
    dsimp only [fanMergeLowerPhase] at h
    cases hsr : substGStateRelTrace? krate opaqueAdts gs ntc tyVarsOfReg nid Ωp steps with
    | none => rw [hsr] at h; cases h
    | some r =>
      rcases r with ⟨steps', nid', Ωe⟩; rw [hsr] at h; dsimp only at h
      cases hrun : runStateRelTrace? krate opaqueAdts (Ωin?.getD Ω_cur) steps' with
      | none => rw [hrun] at h; cases h
      | some Ω_out =>
        rw [hrun] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨runStateRelTrace?_sound hrun, hrun⟩
  | join nid branches Ω_join_poly =>
    dsimp only [fanMergeLowerPhase] at h
    cases hjb : substGJoinBranches? krate opaqueAdts gs ntc tyVarsOfReg nid branches
        (substGSymState gs ntc tyVarsOfReg Ω_join_poly) with
    | none => rw [hjb] at h; cases h
    | some branches' =>
      rw [hjb] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      refine ⟨substGJoinBranches?_sound hjb, ?_⟩
      simp only [substGJoinBranches?, Option.bind_eq_some_iff] at hjb
      rcases hjb with ⟨bs', _, hchk⟩
      split at hchk <;> cases hchk
      assumption

private def fanMergeLowerPhases (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan) :
    SymState → List FlatMode2PolyPhase → Option (List FlatMode2ConcretePhase × SymState)
  | Ω_cur, [] => some ([], Ω_cur)
  | Ω_cur, ph :: rest =>
    match fanMergeLowerPhase krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_cur ph with
    | none => none
    | some (ph', Ω_next) =>
      match fanMergeLowerPhases krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_next rest with
      | none => none
      | some (rest', Ω_end) => some (ph' :: rest', Ω_end)

private theorem fanMergeLowerPhases_sound (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan) :
    ∀ (Ω_cur Ω_end : SymState) (ps : List FlatMode2PolyPhase) (cs : List FlatMode2ConcretePhase),
      fanMergeLowerPhases krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_cur ps = some (cs, Ω_end) →
      List.Forall₂ (FlatMode2PhaseSound krate opaqueAdts gs ntc tyVarsOfReg) ps cs
  | _, _, [], cs, h => by
    simp only [fanMergeLowerPhases, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact .nil
  | Ω_cur, Ω_end, ph :: rest, cs, h => by
    dsimp only [fanMergeLowerPhases] at h
    cases hph : fanMergeLowerPhase krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_cur ph with
    | none => rw [hph] at h; cases h
    | some p₁ =>
      rcases p₁ with ⟨ph', Ω_next⟩; rw [hph] at h; dsimp only at h
      cases hrest : fanMergeLowerPhases krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_next rest with
      | none => rw [hrest] at h; cases h
      | some p₂ =>
        rcases p₂ with ⟨rest', Ω_e⟩
        rw [hrest] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact .cons (fanMergeLowerPhase_sound hph)
          (fanMergeLowerPhases_sound krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter?
            Ω_next Ω_e rest rest' hrest)

/-- Complete computable Mode-2 flat function-derivation lowerer (`M33`).
    Validates `ValidTySubstMulti` (without `allRegions.Nodup`), verifies instantiated DAG signature
    well-scopedness (`checkSubstGSigIsDag`), builds concrete `mkInitSymResult?`, aligns entry state,
    lowers body `Reorg`/`StateRel`/`JoinBranches` phases, reconciles exit abstractions (`splitProjRegions`,
    leaf merges, `.clearAbs`, `.absPerm`), and certifies `FinalSymDag` via `checkSubstGFinalSymDag?`. -/
def lowerFlatMode2Cert? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (fdInst : FunDecl) (gs : GenSubst) (ntc : Nat := 0)
    (tyVarsOfReg : RegionVar → List TypeVarId)
    (callerOutlives : List (RegionVar × RegionVar) := [])
    (carrierPairs : List (Nat × TypeVarId) := [])
    (pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan := fun _ _ => none)
    (cert : FlatMode2PolyCert)
    (entryPlan : EntryAlignPlan := {})
    (exitGroups : List LeafMergeGroup := [])
    (customExitPerms : List (AbsId × List AbsProjEntry) := [])
    (aliasFuel : Nat := 64) (validFuel : Nat := 32) :
    Option FlatMode2LoweredCert :=
  if !checkValidTySubstMulti krate opaqueAdts cert.fdGen.generics callerOutlives gs carrierPairs validFuel then
    none
  else if !checkSubstGSigIsDag fdInst cert.infoGen.sig gs ntc callerOutlives cert.extraLocalsGen then
    none
  else
    let sigInst := substGSymFunSig cert.infoGen.sig gs ntc callerOutlives
    match mkInitSymResult? krate fdInst aliasFuel with
    | none => none
    | some initResInst =>
      if initResInst.info.sig.inputs != cert.infoGen.sig.inputs.map (gs.substSymTy ntc) ||
         initResInst.info.sig.output != gs.substSymTy ntc cert.infoGen.sig.output ||
         initResInst.info.sig.outlives != callerOutlives then
        none
      else match synthAlignEntryToSubstG? krate opaqueAdts gs ntc initResInst cert.paramValsGen entryPlan with
      | none => none
      | some (entryTrace, ΩEntryAligned) =>
        match fanMergeLowerPhases krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? ΩEntryAligned cert.phases with
        | none => none
        | some (loweredPhases, ΩBodyEnd) =>
          let ΩExitIn := cert.ΩExitStart?.getD ΩBodyEnd
          match synthExitReconcileTrace? krate opaqueAdts initResInst ΩExitIn exitGroups customExitPerms with
          | none => none
          | some (exitTrace, ΩExit) =>
            match checkSubstGFinalSymDag? krate opaqueAdts cert.fdGen.generics callerOutlives gs carrierPairs
                initResInst ΩExit validFuel with
            | none => none
            | some (ΩFinal, contract) =>
              some {
                sigInst, initResInst, entryTrace, ΩEntryAligned, loweredPhases,
                ΩBodyEnd, exitTrace, ΩExit, ΩFinal, contract
              }

theorem lowerFlatMode2Cert?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fdInst : FunDecl} {gs : GenSubst} {ntc : Nat}
    {tyVarsOfReg : RegionVar → List TypeVarId}
    {callerOutlives : List (RegionVar × RegionVar)}
    {carrierPairs : List (Nat × TypeVarId)}
    {pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan}
    {cert : FlatMode2PolyCert} {entryPlan : EntryAlignPlan}
    {exitGroups : List LeafMergeGroup} {customExitPerms : List (AbsId × List AbsProjEntry)}
    {aliasFuel validFuel : Nat} {out : FlatMode2LoweredCert}
    (h : lowerFlatMode2Cert? krate opaqueAdts fdInst gs ntc tyVarsOfReg callerOutlives
      carrierPairs pipeOfOuter? cert entryPlan exitGroups customExitPerms aliasFuel validFuel = some out) :
    FlatMode2LoweredCert.Sound krate opaqueAdts fdInst gs ntc tyVarsOfReg callerOutlives
      carrierPairs cert out aliasFuel := by
  dsimp only [lowerFlatMode2Cert?] at h
  cases hv : checkValidTySubstMulti krate opaqueAdts cert.fdGen.generics callerOutlives gs carrierPairs validFuel
  · simp [hv] at h
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hdag : checkSubstGSigIsDag fdInst cert.infoGen.sig gs ntc callerOutlives cert.extraLocalsGen
    · simp [hdag] at h
    · simp only [hdag, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hinit : mkInitSymResult? krate fdInst aliasFuel with
      | none => rw [hinit] at h; cases h
      | some initResInst =>
        rw [hinit] at h; dsimp only at h
        split at h
        · cases h
        · cases hentry : synthAlignEntryToSubstG? krate opaqueAdts gs ntc initResInst cert.paramValsGen entryPlan with
          | none => rw [hentry] at h; cases h
          | some pEntry =>
            rcases pEntry with ⟨entryTrace, ΩEntryAligned⟩; rw [hentry] at h; dsimp only at h
            cases hphases : fanMergeLowerPhases krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter?
                ΩEntryAligned cert.phases with
            | none => rw [hphases] at h; cases h
            | some pPhases =>
              rcases pPhases with ⟨loweredPhases, ΩBodyEnd⟩; rw [hphases] at h; dsimp only at h
              cases hexit : synthExitReconcileTrace? krate opaqueAdts initResInst
                  (cert.ΩExitStart?.getD ΩBodyEnd) exitGroups customExitPerms with
              | none => rw [hexit] at h; cases h
              | some pExit =>
                rcases pExit with ⟨exitTrace, ΩExit⟩; rw [hexit] at h; dsimp only at h
                cases hfin : checkSubstGFinalSymDag? krate opaqueAdts cert.fdGen.generics callerOutlives gs
                    carrierPairs initResInst ΩExit validFuel with
                | none => rw [hfin] at h; cases h
                | some pFin =>
                  rcases pFin with ⟨ΩFinal, contract⟩
                  rw [hfin] at h; simp only [Option.some.injEq] at h; subst h
                  obtain ⟨_, hcanExit, hcanFin, hfinDag⟩ := checkSubstGFinalSymDag?_sound hfin
                  obtain ⟨hdagSig, hwsSig⟩ := checkSubstGSigIsDag_sound hdag
                  refine ⟨checkValidTySubstMulti_sound hv, rfl, hdagSig, hwsSig,
                    mkInitSymResult?_sound hinit, (synthAlignEntryToSubstG?_sound hentry).2,
                    fanMergeLowerPhases_sound krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter?
                      ΩEntryAligned ΩBodyEnd cert.phases loweredPhases hphases,
                    fun _ hst => hst ▸ (synthExitReconcileTrace?_sound hexit).2,
                    hcanExit, hcanFin, hfinDag⟩

/-- Companion bridge theorem combining `lowerFlatMode2Cert?_sound` with `mkInitSymFanoutBridge` (`M32`)
    whenever the polymorphic certificate's entry is witnessed by `InitSymDag`. -/
theorem lowerFlatMode2Cert?_bridge_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fdInst : FunDecl} {gs : GenSubst} {ntc : Nat}
    {tyVarsOfReg : RegionVar → List TypeVarId}
    {callerOutlives : List (RegionVar × RegionVar)}
    {carrierPairs : List (Nat × TypeVarId)}
    {pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan}
    {cert : FlatMode2PolyCert} {entryPlan : EntryAlignPlan}
    {exitGroups : List LeafMergeGroup} {customExitPerms : List (AbsId × List AbsProjEntry)}
    {aliasFuel validFuel : Nat} {out : FlatMode2LoweredCert}
    {mainPairsGen pipePairsGen : List (RegionVar × AbsId)}
    {AExtGen PExtGen : RegionVar → List AbsProjEntry}
    (hinitGen : InitSymDag krate cert.fdGen aliasFuel cert.infoGen mainPairsGen pipePairsGen
      AExtGen PExtGen cert.paramValsGen cert.Ω₀Gen)
    (h : lowerFlatMode2Cert? krate opaqueAdts fdInst gs ntc tyVarsOfReg callerOutlives
      carrierPairs pipeOfOuter? cert entryPlan exitGroups customExitPerms aliasFuel validFuel = some out) :
    FlatMode2LoweredCert.Sound krate opaqueAdts fdInst gs ntc tyVarsOfReg callerOutlives
      carrierPairs cert out aliasFuel ∧
    InitSymFanoutBridge krate opaqueAdts cert.fdGen.generics callerOutlives gs ntc tyVarsOfReg
      carrierPairs cert.infoGen cert.paramValsGen cert.Ω₀Gen out.initResInst := by
  have hsound := lowerFlatMode2Cert?_sound h
  dsimp only [lowerFlatMode2Cert?] at h
  cases hv : checkValidTySubstMulti krate opaqueAdts cert.fdGen.generics callerOutlives gs carrierPairs validFuel
  · simp [hv] at h
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hdag : checkSubstGSigIsDag fdInst cert.infoGen.sig gs ntc callerOutlives cert.extraLocalsGen
    · simp [hdag] at h
    · simp only [hdag, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hinit : mkInitSymResult? krate fdInst aliasFuel with
      | none => rw [hinit] at h; cases h
      | some initResInst =>
        rw [hinit] at h; dsimp only at h
        cases hchk : (initResInst.info.sig.inputs != cert.infoGen.sig.inputs.map (gs.substSymTy ntc) ||
            initResInst.info.sig.output != gs.substSymTy ntc cert.infoGen.sig.output ||
            initResInst.info.sig.outlives != callerOutlives) with
        | true => simp [hchk] at h
        | false =>
          simp only [hchk, Bool.false_eq_true, ↓reduceIte] at h
          cases hentry : synthAlignEntryToSubstG? krate opaqueAdts gs ntc initResInst cert.paramValsGen entryPlan with
          | none => rw [hentry] at h; cases h
          | some pEntry =>
            rcases pEntry with ⟨entryTrace, ΩEntryAligned⟩; rw [hentry] at h; dsimp only at h
            cases hphases : fanMergeLowerPhases krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter?
                ΩEntryAligned cert.phases with
            | none => rw [hphases] at h; cases h
            | some pPhases =>
              rcases pPhases with ⟨loweredPhases, ΩBodyEnd⟩; rw [hphases] at h; dsimp only at h
              cases hexit : synthExitReconcileTrace? krate opaqueAdts initResInst
                  (cert.ΩExitStart?.getD ΩBodyEnd) exitGroups customExitPerms with
              | none => rw [hexit] at h; cases h
              | some pExit =>
                rcases pExit with ⟨exitTrace, ΩExit⟩; rw [hexit] at h; dsimp only at h
                cases hfin : checkSubstGFinalSymDag? krate opaqueAdts cert.fdGen.generics callerOutlives gs
                    carrierPairs initResInst ΩExit validFuel with
                | none => rw [hfin] at h; cases h
                | some pFin =>
                  rcases pFin with ⟨ΩFinal, contract⟩
                  rw [hfin] at h; simp only [Option.some.injEq] at h; subst h
                  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hchk
                  exact ⟨hsound, mkInitSymFanoutBridge hsound.validSubst hinitGen hinit
                    hchk.1.1 hchk.1.2 hchk.2⟩

end ExitReconcileAndFlatLowerer

/-! ## Section 3: Kernel-Checked `private example` Canaries (`by cbv`) -/

section FanoutMergeCanaries

private def fmTestCrate : Crate :=
  { crateName := "m33_canary"
    targets := []
    typeDecls := #[]
    funDecls := #[]
    globalDecls := #[]
    traitDecls := #[]
    traitImpls := #[] }

private abbrev fmU32 : SymTy := .scalar (.Integer (.Unsigned .U32))
private abbrev fmU64 : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev fmU32LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U32))
private abbrev fmU64LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev fmR0 : RegionVar := .free 0
private abbrev fmR2 : RegionVar := .free 2
private abbrev fmR3 : RegionVar := .free 3
private abbrev fmR0LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 0, isFree := true }
private abbrev fmR2LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 2, isFree := true }
private abbrev fmR3LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 3, isFree := true }

private abbrev fmIdGenFd : FunDecl :=
  { id := 0, itemMeta := { name := "id_gen", shortName := "id_gen" }
    generics := { numTypes := 1 }
    signature := { inputs := [.TypeVar { depth := 0, id := 0 }], output := .TypeVar { depth := 0, id := 0 } } }

private abbrev fmIdInfoGen : InferredSigSlots :=
  inferSigSlots { regions := [], inputs := [.typeVar 0], output := .typeVar 0, outlives := [] }

private def fmIdMutTupleInstFd : FunDecl :=
  let pairLLBC : MiniRust.LLBC.Reg.Ty :=
    .Adt ⟨0, ⟨[.Ref fmU32LLBC .Mut fmR2LLBC, .Ref fmU64LLBC .Mut fmR2LLBC], [], [], []⟩, some (.Tuple 2)⟩
  { id := 1, itemMeta := { name := "id_mut_pair", shortName := "id_mut_pair" }
    generics := { numRegions := 3 }
    signature := { inputs := [pairLLBC], output := pairLLBC } }

/-- Canary 1: Repeated mutable lifetime `T = (&'2 mut u32, &'2 mut u64)` on `id<T>(x: T) -> T`:
    verifies `combineTupleBackTy [fmR2] T = some (u32, u64)`, entry alignment lifting parameter `1`
    into `.symB 10 T` with grouped `[fmR2]` projector inside `main_{r2}` (`canEnd = false`),
    `expandSymBTuple` + `expandSymRefMut` body reorg, exit merge into `main_{r2}`, and
    `lowerFlatMode2Cert?` certifying `FinalSymDag` (`inSlotTys = [u32, u64]`, `outSlotTys = [u32, u64]`). -/
private def fmCanary1Bool : Bool :=
  let T : SymTy := .tuple [.ref fmR2 fmU32 .Mut, .ref fmR2 fmU64 .Mut]
  let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
  if combineTupleBackTy [fmR2] T != some (.tuple [fmU32, fmU64]) then false
  else match mkInitSymResult? fmTestCrate fmIdMutTupleInstFd with
  | none => false
  | some initRes =>
    let Ω₀Gen : SymState :=
      ((SymState.empty.setLocal 0 (.live (.bot (.typeVar 0))))
        |>.setLocal 1 (.live (.sym 10 (.typeVar 0))))
    let polyRetReorg : List ReorgStep :=
      [.expandSymBTuple (.symHole (.localHole 0 .hole)),
       .expandSymRefMut (.localHole 0 (.tuple [] .hole [.symB 12 (.ref fmR2 fmU64 .Mut)])),
       .expandSymRefMut (.localHole 0 (.tuple [.borrowMut 3 (.sym 13 fmU32)] .hole []))]
    let cert : FlatMode2PolyCert :=
      { fdGen := fmIdGenFd
        infoGen := fmIdInfoGen
        paramValsGen := [.sym 10 (.typeVar 0)]
        Ω₀Gen := Ω₀Gen
        phases :=
          [ .reorg polyRetReorg none
              (some { initRes.state with
                locals := ((∅ : Std.ExtTreeMap LocalId LocalSlot compare)
                  |>.insert 0 (.live (.symB 10 T))
                  |>.insert 1 (.live (.bot T)))
                abs :=
                  [ { id := 0, regions := [fmR0], parents := [], entries := [], canEnd := false },
                    { id := 1, regions := [.free 1], parents := [], entries := [], canEnd := false },
                    { id := 2, regions := [fmR2], parents := [],
                      entries := initRes.extEntries fmR2 ++ [.projLoans 10 T [fmR2]],
                      canEnd := false } ] }) ]
        ΩEndGen := Ω₀Gen }
    match lowerFlatMode2Cert? fmTestCrate [] fmIdMutTupleInstFd gs 0 (fun _ => [0]) [] []
        (fun _ _ => none) cert {} [{ targetId := 2, groupIds := [2, 3, 4], targetRegs := [fmR2] }] with
    | none => false
    | some lowered =>
      (lowered.ΩEntryAligned.getLocal? 1 == some (.live (.symB 10 T))) &&
      ((lowered.ΩEntryAligned.findAbs? 2 |>.map RegionAbs.canEnd) == some false) &&
      ((lowered.ΩEntryAligned.findAbs? 2 |>.map RegionAbs.entries) ==
        some (initRes.extEntries fmR2 ++ [.projLoans 10 T [fmR2]])) &&
      match lowered.contract.backClosures.find? (fun bc => bc.region == fmR2) with
      | some bc => bc.inSlotTys == [fmU32, fmU64] && bc.outSlotTys == [fmU32, fmU64]
      | none => false

private example : fmCanary1Bool = true := by cbv

/-- Canary 2: Shared repeated-lifetime pair `T = (&'2 u32, &'2 u64)` (`0`-`HiTy` `.symProj` link!):
    verifies `isZeroHiTyLinkShape T = true`, `combineTupleBackTy [fmR2] T = none`,
    0-`HiTy` `.symProj` mask deduplication (`[.symProj 1 T [fmR2] true]`), entry alignment via
    `valToSymB` + `shrCancel` merge into `main_{r2}` (`canEnd = false`), and end-to-end
    `lowerFlatMode2Cert?` yielding `0`-slot back closure on `'2`. -/
private def fmCanary2Bool : Bool :=
  let T : SymTy := .tuple [.ref fmR2 fmU32 .Shared, .ref fmR2 fmU64 .Shared]
  let gs : GenSubst :=
    { numRegions := 1, numTypes := 1, regSubst := fun _ => fmR0, tySubst := fun _ => T }
  let tv : RegionVar → List TypeVarId := fun _ => [0]
  let pairLLBC : MiniRust.LLBC.Reg.Ty :=
    .Adt ⟨0, ⟨[.Ref fmU32LLBC .Shared fmR2LLBC, .Ref fmU64LLBC .Shared fmR2LLBC], [], [], []⟩, some (.Tuple 2)⟩
  let fdInst : FunDecl :=
    { id := 2, itemMeta := { name := "id_shr_pair", shortName := "id_shr_pair" }
      generics := { numRegions := 3 }
      signature := { inputs := [pairLLBC], output := pairLLBC } }
  if !isZeroHiTyLinkShape T then false
  else if combineTupleBackTy [fmR2] T != none then false
  else if substGAbsProjDedup gs 0 tv (.symProj 1 (.typeVar 0) [fmR0] true) !=
      [.symProj 1 T [fmR2] true] then false
  else match mkInitSymResult? fmTestCrate fdInst with
  | none => false
  | some initRes =>
    let Ω₀Gen : SymState :=
      ((SymState.empty.setLocal 0 (.live (.bot (.typeVar 0))))
        |>.setLocal 1 (.live (.sym 10 (.typeVar 0))))
    let ΩRetConcrete : SymState :=
      { locals := ((∅ : Std.ExtTreeMap LocalId LocalSlot compare)
          |>.insert 0 (.live (.tuple [.borrowShr 3 fmU32, .borrowShr 4 fmU64]))
          |>.insert 1 (.live (.bot T)))
        anons := ∅, staticLoans := ∅
        abs :=
          [ { id := 0, regions := [fmR0], parents := [], entries := [], canEnd := false },
            { id := 1, regions := [.free 1], parents := [], entries := [], canEnd := false },
            { id := 2, regions := [fmR2], parents := [],
              entries := [.loanShr 3 (.sym 1 fmU32), .loanShr 4 (.sym 2 fmU64)] ++ initRes.extEntries fmR2,
              canEnd := false } ] }
    let cert : FlatMode2PolyCert :=
      { fdGen := fmIdGenFd
        infoGen := fmIdInfoGen
        paramValsGen := [.sym 10 (.typeVar 0)]
        Ω₀Gen := Ω₀Gen
        phases := []
        ΩEndGen := Ω₀Gen
        ΩExitStart? := some ΩRetConcrete }
    match lowerFlatMode2Cert? fmTestCrate [] fdInst gs 0 tv [] [] (fun _ _ => none) cert with
    | none => false
    | some lowered =>
      (lowered.ΩEntryAligned.getLocal? 1 == some (.live (.symB 10 T))) &&
      ((lowered.ΩEntryAligned.findAbs? 2 |>.map RegionAbs.entries) ==
        some (initRes.extEntries fmR2 ++
          [.loanShr 3 (.sym 1 fmU32), .loanShr 4 (.sym 2 fmU64), .projLoans 10 T [fmR2]])) &&
      match lowered.contract.backClosures.find? (fun bc => bc.region == fmR2) with
      | some bc => bc.inSlotTys == [] && bc.outSlotTys == []
      | none => false

private example : fmCanary2Bool = true := by cbv

/-- Canary 3: 3-leaf mixed repeated lifetime `T = ((&'2 mut u32, &'3 mut u32), &'2 mut u64)`:
    verifies `synthSplitMultiRegionProjTrace?` splitting 2-region `.projLoans 10 T [fmR2, fmR3]`
    into `[.projLoans 10 T [fmR2]]` and `[.projLoans 10 T [fmR3]]`, `synthGroupLeafMergeTrace?`
    merging grouped `[fmR2]` leaf abstractions while keeping `[fmR3]` separate, and
    `lowerFlatMode2Cert?` certifying `FinalSymDag` (`cr2 ↦ [u32, u64]`, `cr3 ↦ [u32]`). -/
private def fmCanary3Bool : Bool :=
  let T : SymTy := .tuple [.tuple [.ref fmR2 fmU32 .Mut, .ref fmR3 fmU32 .Mut], .ref fmR2 fmU64 .Mut]
  let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
  let innerPairLLBC : MiniRust.LLBC.Reg.Ty :=
    .Adt ⟨0, ⟨[.Ref fmU32LLBC .Mut fmR2LLBC, .Ref fmU32LLBC .Mut fmR3LLBC], [], [], []⟩, some (.Tuple 2)⟩
  let mixLLBC : MiniRust.LLBC.Reg.Ty :=
    .Adt ⟨0, ⟨[innerPairLLBC, .Ref fmU64LLBC .Mut fmR2LLBC], [], [], []⟩, some (.Tuple 2)⟩
  let fdInst : FunDecl :=
    { id := 3, itemMeta := { name := "id_mix3", shortName := "id_mix3" }
      generics := { numRegions := 4 }
      signature := { inputs := [mixLLBC], output := mixLLBC } }
  if combineTupleBackTy [fmR2] T != some (.tuple [fmU32, fmU64]) ||
     combineTupleBackTy [fmR3] T != some fmU32 then false
  else
    let ΩMulti : SymState :=
      { SymState.empty with
        abs := [{ id := 20, regions := [fmR2, fmR3],
                  entries := [.projLoans 10 T [fmR2, fmR3]] }] }
    match synthSplitMultiRegionProjTrace? fmTestCrate [] ΩMulti with
    | none => false
    | some (_, ΩSplit) =>
      if (ΩSplit.findAbs? 20 |>.map RegionAbs.entries) !=
          some [.projLoans 10 T [fmR2], .projLoans 10 T [fmR3]] then false
      else match mkInitSymResult? fmTestCrate fdInst with
      | none => false
      | some initRes =>
        let Ω₀Gen : SymState :=
          ((SymState.empty.setLocal 0 (.live (.bot (.typeVar 0))))
            |>.setLocal 1 (.live (.sym 10 (.typeVar 0))))
        let ΩExitPre : SymState :=
          { locals := ((∅ : Std.ExtTreeMap LocalId LocalSlot compare)
              |>.insert 0 (.live (.tuple [.tuple [.borrowMut 4 (.sym 1 fmU32), .borrowMut 5 (.sym 2 fmU32)],
                                          .borrowMut 6 (.sym 3 fmU64)]))
              |>.insert 1 (.live (.bot T)))
            anons := ∅, staticLoans := ∅
            abs :=
              [ { id := 0, regions := [fmR0], parents := [], entries := [], canEnd := false },
                { id := 1, regions := [.free 1], parents := [], entries := [], canEnd := false },
                { id := 2, regions := [fmR2], parents := [],
                  entries := initRes.extEntries fmR2 ++ [.loanMut 4 fmU32], canEnd := false },
                { id := 3, regions := [fmR3], parents := [],
                  entries := initRes.extEntries fmR3 ++ [.loanMut 5 fmU32], canEnd := false },
                { id := 30, regions := [fmR2], parents := [],
                  entries := [.loanMut 6 fmU64, .projLoans 99 T [fmR2, fmR3]], canEnd := true },
                { id := 31, regions := [fmR3], parents := [],
                  entries := [.projBorrows 99 T [fmR2], .projBorrows 99 T [fmR3]], canEnd := true } ] }
        let cert : FlatMode2PolyCert :=
          { fdGen := fmIdGenFd
            infoGen := fmIdInfoGen
            paramValsGen := [.sym 10 (.typeVar 0)]
            Ω₀Gen := Ω₀Gen
            phases := []
            ΩEndGen := Ω₀Gen
            ΩExitStart? := some ΩExitPre }
        let ΩExitPre2 : SymState :=
          { ΩExitPre with
            abs :=
              [ { id := 0, regions := [fmR0], parents := [], entries := [], canEnd := false },
                { id := 1, regions := [.free 1], parents := [], entries := [], canEnd := false },
                { id := 2, regions := [fmR2], parents := [],
                  entries := initRes.extEntries fmR2 ++ [.loanMut 4 fmU32, .projLoans 98 T [fmR2]], canEnd := false },
                { id := 3, regions := [fmR3], parents := [],
                  entries := initRes.extEntries fmR3 ++ [.projLoans 99 T [fmR3]], canEnd := false },
                { id := 30, regions := [fmR2], parents := [],
                  entries := [.loanMut 6 fmU64, .projBorrows 98 T [fmR2]], canEnd := true },
                { id := 31, regions := [fmR3], parents := [],
                  entries := [.loanMut 5 fmU32, .projBorrows 99 T [fmR3]], canEnd := true } ] }
        let cert2 : FlatMode2PolyCert := { cert with ΩExitStart? := some ΩExitPre2 }
        let exitGroups2 : List LeafMergeGroup :=
          [ { targetId := 2, groupIds := [2, 30], targetRegs := [fmR2] },
            { targetId := 3, groupIds := [3, 31], targetRegs := [fmR3] } ]
        match lowerFlatMode2Cert? fmTestCrate [] fdInst gs 0 (fun _ => [0]) [] []
            (fun _ _ => none) cert2 { liftParamsToGenSyms := false } exitGroups2 with
        | none => false
        | some lowered =>
          ((lowered.ΩExit.findAbs? 2 |>.map RegionAbs.canEnd) == some false) &&
          ((lowered.ΩExit.findAbs? 3 |>.map RegionAbs.canEnd) == some false) &&
          (lowered.contract.backClosures.any fun bc => bc.region == fmR2 && bc.outSlotTys == [fmU32, fmU64]) &&
          (lowered.contract.backClosures.any fun bc => bc.region == fmR3 && bc.outSlotTys == [fmU32])

private example : fmCanary3Bool = true := by cbv

/-- Canary 4: Stage 3b-1 shared-borrow lift `swap<'0, T>(x: &'0 mut T, y: &'0 mut T)` instantiated
    at `T = &'2 u32` (`'2 : '0`):
    - 4a: concrete `.borrowShr 7 fmU32` transfers linearly into `A_pipe` via `substGReorgTrace?`
      (`splitPendingMutBorrow`), followed by `mergeParentChild` cancelling `.borrowShr 7` against
      `.loanShr 7` in `A_main`!
    - 4b: end-to-end `lowerFlatMode2Cert?` on `swapInstShrFd` with `splitPendingMutBorrow` in `main_{r0}`
      depositing `.projBorrows` into `pipe_{r2}`, reconciling and certifying `FinalSymDag`! -/
private def fmCanary4Bool : Bool :=
  let T : SymTy := .ref fmR2 fmU32 .Shared
  let gs : GenSubst :=
    { numRegions := 1, numTypes := 1, regSubst := fun _ => fmR0, tySubst := fun _ => T }
  let tv : RegionVar → List TypeVarId := fun _ => [0]
  let swapGenFd : FunDecl :=
    let r0L : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 0, isFree := true }
    let tv0 : MiniRust.LLBC.Reg.Ty := .TypeVar { depth := 0, id := 0 }
    let refTv0 : MiniRust.LLBC.Reg.Ty := .Ref tv0 .Mut r0L
    { id := 4, itemMeta := { name := "swap_gen", shortName := "swap_gen" }
      generics :=
        { numRegions := 1, numTypes := 1
          typesOutlive := [(tv0, r0L)] }
      signature :=
        { inputs := [refTv0, refTv0]
          output := .Adt ⟨0, ⟨[], [], [], []⟩, some (.Tuple 0)⟩ } }
  let swapInfoGen : InferredSigSlots :=
    inferSigSlots
      { regions := [fmR0]
        inputs := [.ref fmR0 (.typeVar 0) .Mut, .ref fmR0 (.typeVar 0) .Mut]
        output := .unit
        outlives := [] }
  let shrU32LLBC : MiniRust.LLBC.Reg.Ty := .Ref fmU32LLBC .Shared fmR2LLBC
  let refShrLLBC : MiniRust.LLBC.Reg.Ty := .Ref shrU32LLBC .Mut fmR0LLBC
  let swapInstFd : FunDecl :=
    { id := 5, itemMeta := { name := "swap_shr_inst", shortName := "swap_shr_inst" }
      generics := { numRegions := 3, regionsOutlive := [(fmR2LLBC, fmR0LLBC)] }
      signature :=
        { inputs := [refShrLLBC, refShrLLBC]
          output := .Adt ⟨0, ⟨[], [], [], []⟩, some (.Tuple 0)⟩ } }
  -- 4a: concrete `.borrowShr 7 fmU32` linear transfer via `splitPendingMutBorrow` + `mergeParentChild`
  let pipePlan4a : AbsId → SymTy → Option PendingSplitPlan :=
    fun aid _ => if aid == 10 then some (.single 11 [fmR2]) else none
  let Ω4a : SymState :=
    ((((SymState.empty.setLocal 1 (.live (.borrowMut 5 (.borrowShr 7 fmU32))))
      |>.pushAbs { id := 10, regions := [fmR0], parents := [], entries := [.loanMut 5 T], canEnd := true })
      |>.pushAbs { id := 11, regions := [fmR2], parents := [10], entries := [], canEnd := true })
      |>.pushAbs { id := 12, regions := [fmR2], parents := [11], entries := [.loanShr 7 (.sym 1 fmU32)], canEnd := true })
  let ok4a :=
    match substGReorgTraceState? fmTestCrate [] gs 0 tv pipePlan4a Ω4a
        [.endMutLoan (.absHole 10 0 .hole) (.localHole 1 .hole), .endAbsFlat 10] with
    | some (tr4a', Ω4a_mid) =>
      tr4a' == [.splitPendingMutBorrow (.absHole 10 0 .hole) (.localHole 1 .hole) 11 [fmR2], .endAbsDag 10] &&
      match mergeLeafAbsGroup? fmTestCrate [] Ω4a_mid [11, 12] 12 [fmR2] with
      | some (_, Ω4a_end) =>
        ((Ω4a_end.findAbs? 12 |>.map RegionAbs.entries) == some [.loanShr 7 (.sym 1 fmU32)])
      | none => false
    | none => false
  if !ok4a then false
  else
    -- 4b: end-to-end `lowerFlatMode2Cert?` on `swapInstFd`
    match mkInitSymResult? fmTestCrate swapInstFd with
    | none => false
    | some initRes =>
      let main0Id := (lookupDagAbsId? initRes.mainAbsIds fmR0).getD 99
      let pipe2Id := (lookupDagAbsId? initRes.pipeAbsIds fmR2).getD 99
      let pipePlan4b : AbsId → SymTy → Option PendingSplitPlan :=
        fun aid _ => if aid == main0Id then some (.single pipe2Id [fmR2]) else none
      let Ω₀Gen : SymState :=
        (((SymState.empty.setLocal 0 (.live (.bot .unit)))
          |>.setLocal 1 (.live (.borrowMut 3 (.sym 1 (.typeVar 0)))))
          |>.setLocal 2 (.live (.borrowMut 4 (.sym 2 (.typeVar 0)))))
      let ΩReorgStart : SymState :=
        ((initRes.state.setLocal 0 (.live .unit))
          |>.setLocal 1 (.live (.borrowMut 4 (.symB 4 T))))
          |>.setLocal 2 (.live (.borrowMut 3 (.symB 3 T)))
      let cert2 : FlatMode2PolyCert :=
        { fdGen := swapGenFd
          infoGen := swapInfoGen
          paramValsGen := [.borrowMut 3 (.sym 1 (.typeVar 0)), .borrowMut 4 (.sym 2 (.typeVar 0))]
          Ω₀Gen := Ω₀Gen
          phases :=
            [ .reorg
                [ .endMutLoan (.absHole main0Id 2 .hole) (.localHole 2 .hole)
                , .endMutLoan (.absHole main0Id 2 .hole) (.localHole 1 .hole) ]
                none (some ΩReorgStart) ]
          ΩEndGen := Ω₀Gen }
      match lowerFlatMode2Cert? fmTestCrate [] swapInstFd gs 0 tv [(fmR2, fmR0)] [(0, 0)]
          pipePlan4b cert2 { liftParamsToGenSyms := false } with
      | none => false
      | some lowered =>
        ((lowered.ΩExit.findAbs? pipe2Id |>.map (fun A => A.entries.length)) == some 4) &&
        (lowered.contract.backClosures.any fun bc => bc.region == fmR2 && bc.isPipe && bc.outSlotTys == [])

private example : fmCanary4Bool = true := by cbv

end FanoutMergeCanaries

end Gen

end Aeneas.Sym
