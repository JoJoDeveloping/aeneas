import Proofs.Aeneas.Sym.Checker.SolveStateRel

/-!
# Loop Invariant Synthesis, Pre-Reorg Loan Clearing, & Post-Reorg Teardown (`Aeneas.Sym.Checker.LoopAndPostReorg`)

Implements `M38` (`AENEAS_LLBC_PORT_PLAN.md` `§4.3` items 3.1–3.4, `§7.2`, `[AU-2]`) over
`Proofs.Aeneas.Sym.Checker.SolveStateRel`:

1. **Section 1 — Hole-Targeted `endShrBorHole`, Place-Clearing Pre-Reorg, & `Break 0` Post-Reorg**:
   - `pickEndShrBorHoleInPlace?`, `pickEndShrBorHoleStep?`, `endDeadBorrowsInPlace?` (strictly
     targeted by `SymHole`, never clobbering alphabetically earlier live copies).
   - `synthPreReorgForLoan?`, `synthClearLoansAtPlace?` (topological inside-out loan clearing
     across `locals`, `anons`, and `abs`, certified via `runReorgTrace?_sound`).
   - `pickBrkPostReorgStep?`, `synthBreakPostReorg?` (tearing down eligible regionless
     `A.regions == [] && A.canEnd == true` loop abstractions on `Break 0`).
2. **Section 2 — `Return` Post-Reorg & Non-Returned `.symB` Enum Teardown (`[AU-2]`)**:
   - `ReturnTeardownTree` (`leaf` | `enumBranch`) with `expandSymEnumFallback` via
     `expandSymEnum?` (`ExpandSymEnum`) when a non-returned `.symB` enum local `x > 0` blocks
     `hasNonRetOuterEnvLoan Ω' = false`, plus `ReturnTeardownTree.Valid` and
     `synthReturnTeardown?_sound`.
3. **Section 3 — 4-Pass Verified Fixed-Point Loop Invariant Synthesis (`synthesizeLoopInvariant?`)**:
   - `LoopBodySummary`, `CertifiedLoopInvariant`, and `synthesizeLoopInvariant?` (`iterFuel := 4`)
     parameterized over generic `evalBody? : SymState → Option LoopBodySummary`, enforcing the
     `[AU-2]` acceptance check (`initTrace` + `contTraces` on the actual `evalBody? Ω_cand` at
     every exit path) plus `Break 0` post-reorg + `joinBranchList?` certification.
4. **Section 4 — Kernel-Checked `by cbv` Canaries**:
   - Hole-targeted `endShrBorHole` + `endShrLoan`; `Return` `.symB` enum teardown on
     `Option<&'0 mut u64>`; and 4-pass `synthesizeLoopInvariant?` on a concrete-entry
     `Some(.borrowMut 2 (.sym 1 u64))` cursor loop.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym.Checker

open Aeneas.Sym
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

/-! ## Section 1: Hole-Targeted `endShrBorHole`, Pre-Reorg Loan Clearing, & `Break 0` Post-Reorg -/

section HoleAndPrePostReorg

private def lprFindSomeZipIdx? {α β : Type} (xs : List α) (f : List α → α → List α → Option β) : Option β :=
  let rec go (pre : List α) : List α → Option β
    | [] => none
    | x :: post =>
      match f pre x post with
      | some b => some b
      | none => go (pre ++ [x]) post
  go [] xs

private def lprFindDeadBorCtxInVal? (Ω : SymState) (fuel : Nat) (ctx : SymValCtx) (v : SymVal) :
    Option SymValCtx :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match v with
    | .borrowShr ℓ _ | .borrowRes ℓ _ =>
      if Ω.hasLoanShr ℓ then some ctx else none
    | .borrowFake _ => some ctx
    | .box inner => lprFindDeadBorCtxInVal? Ω fuel' (ctx.comp (.box .hole)) inner
    | .tuple fs =>
      lprFindSomeZipIdx? fs fun pre f post =>
        lprFindDeadBorCtxInVal? Ω fuel' (ctx.comp (.tuple pre .hole post)) f
    | .variant tid vid disc fs =>
      lprFindSomeZipIdx? fs fun pre f post =>
        lprFindDeadBorCtxInVal? Ω fuel' (ctx.comp (.variant tid vid disc pre .hole post)) f
    | .array et es =>
      lprFindSomeZipIdx? es fun pre e post =>
        lprFindDeadBorCtxInVal? Ω fuel' (ctx.comp (.array et pre .hole post)) e
    | .slice et es =>
      lprFindSomeZipIdx? es fun pre e post =>
        lprFindDeadBorCtxInVal? Ω fuel' (ctx.comp (.slice et pre .hole post)) e
    | _ => none

/-- Synthesize a single hole-targeted `ReorgStep.endShrBorHole` inside `h_target`, never
    clobbering borrowings outside `h_target` and respecting `!insideBorrowMut && !insideLoanShr`. -/
def pickEndShrBorHoleInPlace? (Ω : SymState) (h_target : SymHole) : Option ReorgStep :=
  if h_target.insideBorrowMut || h_target.insideLoanShr then none
  else
    match h_target.read? Ω with
    | none => none
    | some v =>
      (lprFindDeadBorCtxInVal? Ω 32 .hole v).map fun C =>
        .endShrBorHole (h_target.comp C)

/-- Pick a hole-targeted `.endShrBorHole` step. When `targetHoles? = some hs`, searches ONLY
    the specified target `SymHole`s (never clobbering earlier live copies in other locals). -/
def pickEndShrBorHoleStep? (Ω : SymState) (targetHoles? : Option (List SymHole) := none) :
    Option ReorgStep :=
  match targetHoles? with
  | some hs => hs.findSome? (pickEndShrBorHoleInPlace? Ω)
  | none =>
    (Ω.locals.toList.findSome? fun (x, _) => pickEndShrBorHoleInPlace? Ω (.localHole x .hole)).orElse
      fun _ => Ω.anons.toList.findSome? fun (u, _) => pickEndShrBorHoleInPlace? Ω (.anonHole u .hole)

private def lprEndDeadBorrowsAux? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (h_target : SymHole) : Nat → SymState → List ReorgStep → Option (SymState × List ReorgStep)
  | 0, Ω, tr => some (Ω, tr.reverse)
  | fuel + 1, Ω, tr =>
    match pickEndShrBorHoleInPlace? Ω h_target with
    | none => some (Ω, tr.reverse)
    | some step =>
      match applyReorgStep? krate opaqueAdts Ω step with
      | some Ω' => lprEndDeadBorrowsAux? krate opaqueAdts h_target fuel Ω' (step :: tr)
      | none => some (Ω, tr.reverse)

/-- End all dead `.borrowShr`, `.borrowRes`, and `.borrowFake` leaves strictly inside `h_target`,
    replaying the synthesized trace through `runReorgTrace?` for `O(1)` certification. -/
def endDeadBorrowsInPlace? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (h_target : SymHole) (fuel : Nat := 32) : Option (SymState × List ReorgStep) :=
  match lprEndDeadBorrowsAux? krate opaqueAdts h_target fuel Ω [] with
  | none => none
  | some (_, tr) =>
    (runReorgTrace? krate opaqueAdts Ω tr).map (·, tr)

theorem endDeadBorrowsInPlace?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {h_target : SymHole} {fuel : Nat} {tr : List ReorgStep}
    (h : endDeadBorrowsInPlace? krate opaqueAdts Ω h_target fuel = some (Ω', tr)) :
    runReorgTrace? krate opaqueAdts Ω tr = some Ω' ∧ Reorg krate opaqueAdts Ω Ω' := by
  simp only [endDeadBorrowsInPlace?] at h
  split at h <;> try contradiction
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨Ω₁, hrun, rfl, rfl⟩
  exact ⟨hrun, runReorgTrace?_sound hrun⟩

private def lprFindLoanCtxInVal? (ℓ : LLBC.Loan) (fuel : Nat) (ctx : SymValCtx) (v : SymVal) :
    Option (SymValCtx × Bool) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match v with
    | .loanMut ℓ' _ => if ℓ' == ℓ then some (ctx, true) else none
    | .loanShr ℓ' snap =>
      if ℓ' == ℓ then some (ctx, false)
      else lprFindLoanCtxInVal? ℓ fuel' (ctx.comp (.loanShr ℓ' .hole)) snap
    | .borrowMut ℓ' inner =>
      lprFindLoanCtxInVal? ℓ fuel' (ctx.comp (.borrowMut ℓ' .hole)) inner
    | .box inner => lprFindLoanCtxInVal? ℓ fuel' (ctx.comp (.box .hole)) inner
    | .tuple fs =>
      lprFindSomeZipIdx? fs fun pre f post =>
        lprFindLoanCtxInVal? ℓ fuel' (ctx.comp (.tuple pre .hole post)) f
    | .variant tid vid disc fs =>
      lprFindSomeZipIdx? fs fun pre f post =>
        lprFindLoanCtxInVal? ℓ fuel' (ctx.comp (.variant tid vid disc pre .hole post)) f
    | .array et es =>
      lprFindSomeZipIdx? es fun pre e post =>
        lprFindLoanCtxInVal? ℓ fuel' (ctx.comp (.array et pre .hole post)) e
    | .slice et es =>
      lprFindSomeZipIdx? es fun pre e post =>
        lprFindLoanCtxInVal? ℓ fuel' (ctx.comp (.slice et pre .hole post)) e
    | _ => none

private def lprFindLoanTarget? (Ω : SymState) (ℓ : LLBC.Loan) (allowLocal0 : Bool := true) :
    Option (SymLoanTarget × Bool) :=
  let loc? := Ω.locals.toList.findSome? fun (x, s) =>
    if !allowLocal0 && x == 0 then none
    else match s with
    | .dead _ => none
    | .live v =>
      (lprFindLoanCtxInVal? ℓ 32 .hole v).map fun (C, isMut) =>
        (.symHole (.localHole x C), isMut)
  loc?.orElse fun _ =>
    let anon? := Ω.anons.toList.findSome? fun (u, v) =>
      (lprFindLoanCtxInVal? ℓ 32 .hole v).map fun (C, isMut) =>
        (.symHole (.anonHole u C), isMut)
    anon?.orElse fun _ =>
      Ω.abs.findSome? fun A =>
        lprFindSomeZipIdx? A.entries fun pre e _ =>
          match e with
          | .loanMut ℓ' _ =>
            if ℓ' == ℓ then some (.absHole A.id pre.length .hole, true) else none
          | .loanShr ℓ' _ =>
            if ℓ' == ℓ then some (.absHole A.id pre.length .hole, false) else none
          | .borrowMut ℓ' v =>
            (lprFindLoanCtxInVal? ℓ 32 .hole v).map fun (C, isMut) =>
              (.absHole A.id pre.length (.borrowMut ℓ' C), isMut)
          | _ => none

private def lprFindMutBorCtxInVal? (ℓ : LLBC.Loan) (fuel : Nat) (ctx : SymValCtx) (v : SymVal) :
    Option (SymValCtx × SymVal) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match v with
    | .borrowMut ℓ' inner =>
      if ℓ' == ℓ then some (ctx, inner)
      else lprFindMutBorCtxInVal? ℓ fuel' (ctx.comp (.borrowMut ℓ' .hole)) inner
    | .loanShr ℓ' snap =>
      lprFindMutBorCtxInVal? ℓ fuel' (ctx.comp (.loanShr ℓ' .hole)) snap
    | .box inner => lprFindMutBorCtxInVal? ℓ fuel' (ctx.comp (.box .hole)) inner
    | .tuple fs =>
      lprFindSomeZipIdx? fs fun pre f post =>
        lprFindMutBorCtxInVal? ℓ fuel' (ctx.comp (.tuple pre .hole post)) f
    | .variant tid vid disc fs =>
      lprFindSomeZipIdx? fs fun pre f post =>
        lprFindMutBorCtxInVal? ℓ fuel' (ctx.comp (.variant tid vid disc pre .hole post)) f
    | .array et es =>
      lprFindSomeZipIdx? es fun pre e post =>
        lprFindMutBorCtxInVal? ℓ fuel' (ctx.comp (.array et pre .hole post)) e
    | .slice et es =>
      lprFindSomeZipIdx? es fun pre e post =>
        lprFindMutBorCtxInVal? ℓ fuel' (ctx.comp (.slice et pre .hole post)) e
    | _ => none

private def lprFindBorrowMutHole? (Ω : SymState) (ℓ : LLBC.Loan) (allowLocal0 : Bool := true) :
    Option (SymHole × SymVal) :=
  let loc? := Ω.locals.toList.findSome? fun (x, s) =>
    if !allowLocal0 && x == 0 then none
    else match s with
    | .dead _ => none
    | .live v =>
      (lprFindMutBorCtxInVal? ℓ 32 .hole v).map fun (C, inner) => (.localHole x C, inner)
  loc?.orElse fun _ =>
    Ω.anons.toList.findSome? fun (u, v) =>
      (lprFindMutBorCtxInVal? ℓ 32 .hole v).map fun (C, inner) => (.anonHole u C, inner)

private def lprFindShrResBorCtxInVal? (ℓ : LLBC.Loan) (fuel : Nat) (ctx : SymValCtx) (v : SymVal) :
    Option SymValCtx :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match v with
    | .borrowShr ℓ' _ | .borrowRes ℓ' _ => if ℓ' == ℓ then some ctx else none
    | .borrowMut ℓ' inner => lprFindShrResBorCtxInVal? ℓ fuel' (ctx.comp (.borrowMut ℓ' .hole)) inner
    | .loanShr ℓ' snap => lprFindShrResBorCtxInVal? ℓ fuel' (ctx.comp (.loanShr ℓ' .hole)) snap
    | .box inner => lprFindShrResBorCtxInVal? ℓ fuel' (ctx.comp (.box .hole)) inner
    | .tuple fs =>
      lprFindSomeZipIdx? fs fun pre f post =>
        lprFindShrResBorCtxInVal? ℓ fuel' (ctx.comp (.tuple pre .hole post)) f
    | .variant tid vid disc fs =>
      lprFindSomeZipIdx? fs fun pre f post =>
        lprFindShrResBorCtxInVal? ℓ fuel' (ctx.comp (.variant tid vid disc pre .hole post)) f
    | .array et es =>
      lprFindSomeZipIdx? es fun pre e post =>
        lprFindShrResBorCtxInVal? ℓ fuel' (ctx.comp (.array et pre .hole post)) e
    | .slice et es =>
      lprFindSomeZipIdx? es fun pre e post =>
        lprFindShrResBorCtxInVal? ℓ fuel' (ctx.comp (.slice et pre .hole post)) e
    | _ => none

private def lprFindBorrowShrResHole? (Ω : SymState) (ℓ : LLBC.Loan) (allowLocal0 : Bool := true) :
    Option SymHole :=
  let loc? := Ω.locals.toList.findSome? fun (x, s) =>
    if !allowLocal0 && x == 0 then none
    else match s with
    | .dead _ => none
    | .live v =>
      (lprFindShrResBorCtxInVal? ℓ 32 .hole v).map (.localHole x)
  loc?.orElse fun _ =>
    Ω.anons.toList.findSome? fun (u, v) =>
      (lprFindShrResBorCtxInVal? ℓ 32 .hole v).map (.anonHole u)

private def lprFirstEnclosingBorOrLoanInCtx? : SymValCtx → Option LLBC.Loan
  | .hole => none
  | .borrowMut ℓ _ | .loanShr ℓ _ => some ℓ
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _ | .slice _ _ C _ | .box C =>
    lprFirstEnclosingBorOrLoanInCtx? C

private def lprFirstEnclosingLoanShrInCtx? : SymValCtx → Option LLBC.Loan
  | .hole => none
  | .loanShr ℓ _ => some ℓ
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _ | .slice _ _ C _ | .box C | .borrowMut _ C =>
    lprFirstEnclosingLoanShrInCtx? C

private def lprFirstEnclosingLoanShrOfTarget? : SymLoanTarget → Option LLBC.Loan
  | .symHole h => lprFirstEnclosingLoanShrInCtx? h.ctx
  | .absHole _ _ C => lprFirstEnclosingLoanShrInCtx? C

private def lprFirstLoanInVal? (v : SymVal) : Option LLBC.Loan :=
  (mutLoansInVal v ++ shrLoansInVal v).head?

private def lprTryEndAbsStep? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) (aid : AbsId) : Option (ReorgStep × SymState) :=
  match Ω.findAbs? aid with
  | none => none
  | some A =>
    if !A.canEndNow then none
    else
      let step :=
        if Ω.abs.all (fun C => !C.parents.contains aid) then ReorgStep.endAbsFlat aid
        else ReorgStep.endAbsDag aid
      (applyReorgStep? krate opaqueAdts Ω step).map (step, ·)

private def lprFirstActiveLoanInEntries? : List AbsProjEntry → Option LLBC.Loan
  | [] => none
  | .loanMut ℓ _ :: _ | .loanShr ℓ _ :: _ => some ℓ
  | _ :: rest => lprFirstActiveLoanInEntries? rest

private def lprFirstProjLoanSymInEntries? : List AbsProjEntry → Option SymId
  | [] => none
  | .projLoans σ _ _ :: _ | .symProj σ _ _ true :: _ => some σ
  | _ :: rest => lprFirstProjLoanSymInEntries? rest

private def lprAbsHasProjBorrow (A : RegionAbs) (σ : SymId) : Bool :=
  A.entries.any fun
    | .projBorrows σ' _ _ | .symProj σ' _ _ false => σ' == σ
    | _ => false

private def lprFindSymBHole? (Ω : SymState) (σ : SymId) (allowLocal0 : Bool) : Option (SymHole × SymTy) :=
  let rec findInVal (fuel : Nat) (ctx : SymValCtx) (v : SymVal) : Option (SymValCtx × SymTy) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match v with
      | .symB σ' ty => if σ' == σ then some (ctx, ty) else none
      | .borrowMut ℓ' inner => findInVal fuel' (ctx.comp (.borrowMut ℓ' .hole)) inner
      | .loanShr ℓ' snap => findInVal fuel' (ctx.comp (.loanShr ℓ' .hole)) snap
      | .box inner => findInVal fuel' (ctx.comp (.box .hole)) inner
      | .tuple fs =>
        lprFindSomeZipIdx? fs fun pre f post => findInVal fuel' (ctx.comp (.tuple pre .hole post)) f
      | .variant tid vid disc fs =>
        lprFindSomeZipIdx? fs fun pre f post =>
          findInVal fuel' (ctx.comp (.variant tid vid disc pre .hole post)) f
      | .array et es =>
        lprFindSomeZipIdx? es fun pre e post => findInVal fuel' (ctx.comp (.array et pre .hole post)) e
      | .slice et es =>
        lprFindSomeZipIdx? es fun pre e post => findInVal fuel' (ctx.comp (.slice et pre .hole post)) e
      | _ => none
  let loc? := Ω.locals.toList.findSome? fun (x, s) =>
    if !allowLocal0 && x == 0 then none
    else match s with
    | .dead _ => none
    | .live v => (findInVal 32 .hole v).map fun (C, ty) => (.localHole x C, ty)
  loc?.orElse fun _ =>
    Ω.anons.toList.findSome? fun (u, v) =>
      (findInVal 32 .hole v).map fun (C, ty) => (.anonHole u C, ty)

private def lprPickStepForLoanOrAbs? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) (allowLocal0 : Bool) (regionlessOnly : Bool) :
    Nat → Sum LLBC.Loan AbsId → Option (ReorgStep × SymState)
  | 0, _ => none
  | depth + 1, .inr aid =>
    match Ω.findAbs? aid with
    | none => none
    | some A =>
      if regionlessOnly && !A.regions.isEmpty then none
      else if !A.canEnd then none
      else match A.parents.head? with
      | some p => lprPickStepForLoanOrAbs? krate opaqueAdts Ω allowLocal0 regionlessOnly depth (.inr p)
      | none =>
        match lprFirstActiveLoanInEntries? A.entries with
        | some ℓ_sub =>
          lprPickStepForLoanOrAbs? krate opaqueAdts Ω allowLocal0 regionlessOnly depth (.inl ℓ_sub)
        | none =>
          match lprFirstProjLoanSymInEntries? A.entries with
          | some σ_proj =>
            match Ω.abs.find? (fun B => B.id != aid && lprAbsHasProjBorrow B σ_proj) with
            | some B =>
              lprPickStepForLoanOrAbs? krate opaqueAdts Ω allowLocal0 regionlessOnly depth (.inr B.id)
            | none =>
              match lprFindSymBHole? Ω σ_proj allowLocal0 with
              | some (h_sb, .ref _ _ .Mut) =>
                let step := ReorgStep.expandSymRefMut h_sb
                (applyReorgStep? krate opaqueAdts Ω step).map (step, ·)
              | some (h_sb, .ref _ _ .Shared) =>
                let step := ReorgStep.expandSymRefShr (.symHole h_sb)
                (applyReorgStep? krate opaqueAdts Ω step).map (step, ·)
              | _ => lprTryEndAbsStep? krate opaqueAdts Ω aid
          | none => lprTryEndAbsStep? krate opaqueAdts Ω aid
  | depth + 1, .inl ℓ =>
    match lprFindLoanTarget? Ω ℓ allowLocal0 with
    | none => none
    | some (h_loan, true) =>
      if h_loan.insideLoanShr then
        match lprFirstEnclosingLoanShrOfTarget? h_loan with
        | some ℓ_out =>
          lprPickStepForLoanOrAbs? krate opaqueAdts Ω allowLocal0 regionlessOnly depth (.inl ℓ_out)
        | none => none
      else match lprFindBorrowMutHole? Ω ℓ allowLocal0 with
      | some (h_bor, v_in) =>
        if h_bor.insideBorrowMut || h_bor.insideLoanShr then
          match lprFirstEnclosingBorOrLoanInCtx? h_bor.ctx with
          | some ℓ_out =>
            lprPickStepForLoanOrAbs? krate opaqueAdts Ω allowLocal0 regionlessOnly depth (.inl ℓ_out)
          | none => none
        else if !v_in.canEndMutBor then
          match lprFirstLoanInVal? v_in with
          | some ℓ_in =>
            lprPickStepForLoanOrAbs? krate opaqueAdts Ω allowLocal0 regionlessOnly depth (.inl ℓ_in)
          | none => none
        else
          let step := ReorgStep.endMutLoan h_loan h_bor
          (applyReorgStep? krate opaqueAdts Ω step).map (step, ·)
      | none =>
        match Ω.abs.find? (fun A => A.containsBorrowMut ℓ) with
        | some A =>
          lprPickStepForLoanOrAbs? krate opaqueAdts Ω allowLocal0 regionlessOnly depth (.inr A.id)
        | none => none
    | some (h_loan, false) =>
      if h_loan.insideLoanShr then
        match lprFirstEnclosingLoanShrOfTarget? h_loan with
        | some ℓ_out =>
          lprPickStepForLoanOrAbs? krate opaqueAdts Ω allowLocal0 regionlessOnly depth (.inl ℓ_out)
        | none => none
      else if Ω.hasBorrowShrRes ℓ then
        match lprFindBorrowShrResHole? Ω ℓ allowLocal0 with
        | some h_bor =>
          if h_bor.insideBorrowMut || h_bor.insideLoanShr then
            match lprFirstEnclosingBorOrLoanInCtx? h_bor.ctx with
            | some ℓ_out =>
              lprPickStepForLoanOrAbs? krate opaqueAdts Ω allowLocal0 regionlessOnly depth (.inl ℓ_out)
            | none => none
          else
            let step := ReorgStep.endShrBorHole h_bor
            (applyReorgStep? krate opaqueAdts Ω step).map (step, ·)
        | none =>
          match Ω.abs.find? (fun A => A.containsBorrowShrRes ℓ) with
          | some A =>
            lprPickStepForLoanOrAbs? krate opaqueAdts Ω allowLocal0 regionlessOnly depth (.inr A.id)
          | none => none
      else
        let step := ReorgStep.endShrLoan h_loan
        (applyReorgStep? krate opaqueAdts Ω step).map (step, ·)

private def lprClearLoanLoop? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (ℓ : LLBC.Loan) : Nat → SymState → List ReorgStep → Option (SymState × List ReorgStep)
  | 0, Ω, tr =>
    if !Ω.hasLoanMut ℓ && !Ω.hasLoanShr ℓ then some (Ω, tr.reverse) else none
  | fuel + 1, Ω, tr =>
    if !Ω.hasLoanMut ℓ && !Ω.hasLoanShr ℓ then some (Ω, tr.reverse)
    else
      match lprPickStepForLoanOrAbs? krate opaqueAdts Ω true false 24 (.inl ℓ) with
      | none => none
      | some (step, Ω') => lprClearLoanLoop? krate opaqueAdts ℓ fuel Ω' (step :: tr)

/-- Synthesize a certified `ReorgStep` trace ending a blocking loan `ℓ` (ending inner sub-loans
    and eligible abstractions topological-inside-out) and replay through `runReorgTrace?`. -/
def synthPreReorgForLoan? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (ℓ : LLBC.Loan) (fuel : Nat := 64) : Option (SymState × List ReorgStep) :=
  match lprClearLoanLoop? krate opaqueAdts ℓ fuel Ω [] with
  | none => none
  | some (_, tr) =>
    match runReorgTrace? krate opaqueAdts Ω tr with
    | some Ω' => if !Ω'.hasLoanMut ℓ && !Ω'.hasLoanShr ℓ then some (Ω', tr) else none
    | none => none

theorem synthPreReorgForLoan?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {ℓ : LLBC.Loan} {fuel : Nat} {tr : List ReorgStep}
    (h : synthPreReorgForLoan? krate opaqueAdts Ω ℓ fuel = some (Ω', tr)) :
    runReorgTrace? krate opaqueAdts Ω tr = some Ω' ∧
    Reorg krate opaqueAdts Ω Ω' ∧
    ¬ Ω'.containsLoanMut ℓ ∧ ¬ Ω'.containsLoanShr ℓ := by
  simp only [synthPreReorgForLoan?] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i Ω₁ hrun
  split at h <;> try contradiction
  rename_i hc
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  refine ⟨hrun, runReorgTrace?_sound hrun, ?_, ?_⟩
  · intro hm; rw [← SymState.hasLoanMut_iff_containsLoanMut] at hm; rw [hc.1] at hm; cases hm
  · intro hs; rw [← SymState.hasLoanShr_iff_containsLoanShr] at hs; rw [hc.2] at hs; cases hs

private def lprClearPlaceLoop? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (h_target : SymHole) : Nat → SymState → List ReorgStep → Option (SymState × List ReorgStep)
  | 0, Ω, tr =>
    match h_target.read? Ω with
    | some v => if !v.hasLoans then some (Ω, tr.reverse) else none
    | none => none
  | fuel + 1, Ω, tr =>
    match h_target.read? Ω with
    | none => none
    | some v =>
      match lprFirstLoanInVal? v with
      | none => some (Ω, tr.reverse)
      | some ℓ =>
        match lprPickStepForLoanOrAbs? krate opaqueAdts Ω true false 24 (.inl ℓ) with
        | none => none
        | some (step, Ω') => lprClearPlaceLoop? krate opaqueAdts h_target fuel Ω' (step :: tr)

/-- Clear all active loans inside `h_target` topological-inside-out before a write/borrow/drop,
    replaying the synthesized trace through `runReorgTrace?`. -/
def synthClearLoansAtPlace? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (h_target : SymHole) (fuel : Nat := 64) : Option (SymState × List ReorgStep) :=
  match lprClearPlaceLoop? krate opaqueAdts h_target fuel Ω [] with
  | none => none
  | some (_, tr) =>
    match runReorgTrace? krate opaqueAdts Ω tr with
    | some Ω' =>
      match h_target.read? Ω' with
      | some v' => if !v'.hasLoans then some (Ω', tr) else none
      | none => none
    | none => none

theorem synthClearLoansAtPlace?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {h_target : SymHole} {fuel : Nat} {tr : List ReorgStep}
    (h : synthClearLoansAtPlace? krate opaqueAdts Ω h_target fuel = some (Ω', tr)) :
    runReorgTrace? krate opaqueAdts Ω tr = some Ω' ∧
    Reorg krate opaqueAdts Ω Ω' ∧
    ∃ v', h_target.read? Ω' = some v' ∧ v'.hasLoans = false := by
  simp only [synthClearLoansAtPlace?] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i Ω₁ hrun
  split at h <;> try contradiction
  rename_i v' hv'
  split at h <;> try contradiction
  rename_i hnl
  simp only [Bool.not_eq_true'] at hnl
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  exact ⟨hrun, runReorgTrace?_sound hrun, v', hv', hnl⟩

private def lprFindDeadBorrowMutHoleForBreak? (Ω : SymState) (ℓ : LLBC.Loan)
    (deadLocals : List LocalId) : Option (SymHole × SymVal) :=
  let anon? := Ω.anons.toList.findSome? fun (u, v) =>
    (lprFindMutBorCtxInVal? ℓ 32 .hole v).map fun (C, inner) => (.anonHole u C, inner)
  anon?.orElse fun _ =>
    deadLocals.findSome? fun x =>
      match Ω.getLocal? x with
      | some (.live v) =>
        (lprFindMutBorCtxInVal? ℓ 32 .hole v).map fun (C, inner) => (.localHole x C, inner)
      | _ => none

private def lprFindDeadShrResHoleForBreak? (Ω : SymState) (ℓ : LLBC.Loan)
    (deadLocals : List LocalId) : Option SymHole :=
  let anon? := Ω.anons.toList.findSome? fun (u, v) =>
    (lprFindShrResBorCtxInVal? ℓ 32 .hole v).map (.anonHole u)
  anon?.orElse fun _ =>
    deadLocals.findSome? fun x =>
      match Ω.getLocal? x with
      | some (.live v) => (lprFindShrResBorCtxInVal? ℓ 32 .hole v).map (.localHole x)
      | _ => none

private def lprPickBrkStepAux? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) (deadLocals : List LocalId) : Nat → AbsId → Option ReorgStep
  | 0, _ => none
  | depth + 1, aid =>
    match Ω.findAbs? aid with
    | none => none
    | some A =>
      if !A.regions.isEmpty || !A.canEnd then none
      else if A.canEndNow then (lprTryEndAbsStep? krate opaqueAdts Ω aid).map Prod.fst
      else match A.parents.head? with
      | some p => lprPickBrkStepAux? krate opaqueAdts Ω deadLocals depth p
      | none =>
        lprFindSomeZipIdx? A.entries fun pre e _ =>
          match e with
          | .loanMut ℓ _ =>
            let h_loan := SymLoanTarget.absHole aid pre.length .hole
            match lprFindDeadBorrowMutHoleForBreak? Ω ℓ deadLocals with
            | some (h_bor, v_in) =>
              if h_bor.insideBorrowMut || h_bor.insideLoanShr then
                match lprFirstEnclosingBorOrLoanInCtx? h_bor.ctx with
                | some ℓ_out =>
                  (lprPickStepForLoanOrAbs? krate opaqueAdts Ω false true depth (.inl ℓ_out)).map Prod.fst
                | none => none
              else if !v_in.canEndMutBor then
                match lprFirstLoanInVal? v_in with
                | some ℓ_in =>
                  (lprPickStepForLoanOrAbs? krate opaqueAdts Ω false true depth (.inl ℓ_in)).map Prod.fst
                | none => none
              else
                let step := ReorgStep.endMutLoan h_loan h_bor
                if (applyReorgStep? krate opaqueAdts Ω step).isSome then some step else none
            | none =>
              match Ω.abs.find? (fun B => B.regions.isEmpty && B.canEnd && B.containsBorrowMut ℓ) with
              | some B => lprPickBrkStepAux? krate opaqueAdts Ω deadLocals depth B.id
              | none => none
          | .loanShr ℓ _ =>
            let h_loan := SymLoanTarget.absHole aid pre.length .hole
            if Ω.hasBorrowShrRes ℓ then
              match lprFindDeadShrResHoleForBreak? Ω ℓ deadLocals with
              | some h_bor =>
                if h_bor.insideBorrowMut || h_bor.insideLoanShr then
                  match lprFirstEnclosingBorOrLoanInCtx? h_bor.ctx with
                  | some ℓ_out =>
                    (lprPickStepForLoanOrAbs? krate opaqueAdts Ω false true depth (.inl ℓ_out)).map Prod.fst
                  | none => none
                else
                  let step := ReorgStep.endShrBorHole h_bor
                  if (applyReorgStep? krate opaqueAdts Ω step).isSome then some step else none
              | none =>
                match Ω.abs.find? (fun B => B.regions.isEmpty && B.canEnd && B.containsBorrowShrRes ℓ) with
                | some B => lprPickBrkStepAux? krate opaqueAdts Ω deadLocals depth B.id
                | none => none
            else
              let step := ReorgStep.endShrLoan h_loan
              if (applyReorgStep? krate opaqueAdts Ω step).isSome then some step else none
          | .projLoans σ_proj _ _ | .symProj σ_proj _ _ true =>
            match Ω.abs.find? (fun B => B.id != aid && B.regions.isEmpty && B.canEnd && lprAbsHasProjBorrow B σ_proj) with
            | some B => lprPickBrkStepAux? krate opaqueAdts Ω deadLocals depth B.id
            | none => none
          | _ => none

/-- Pick a `Break 0` post-reorg step tearing down an eligible regionless (`A.regions == [] &&
    A.canEnd == true`) loop abstraction (`endMutLoan` / `endShrBorHole` / `endShrLoan` on dead
    loop loans → `endAbsFlat` / `endAbsDag`). -/
def pickBrkPostReorgStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (deadLocals : List LocalId := []) : Option ReorgStep :=
  Ω.abs.findSome? fun A =>
    if A.regions.isEmpty && A.canEnd then lprPickBrkStepAux? krate opaqueAdts Ω deadLocals 16 A.id
    else none

private def lprBreakPostReorgLoop? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (deadLocals : List LocalId) :
    Nat → SymState → List ReorgStep → SymState × List ReorgStep
  | 0, Ω, tr => (Ω, tr.reverse)
  | fuel + 1, Ω, tr =>
    match pickBrkPostReorgStep? krate opaqueAdts Ω deadLocals with
    | none => (Ω, tr.reverse)
    | some step =>
      match applyReorgStep? krate opaqueAdts Ω step with
      | some Ω' => lprBreakPostReorgLoop? krate opaqueAdts deadLocals fuel Ω' (step :: tr)
      | none => (Ω, tr.reverse)

/-- Tear down all eligible regionless (`A.regions == [] && A.canEnd == true`) loop abstractions
    at `Break 0`, certifying the resulting trace via `runReorgTrace?`. -/
def synthBreakPostReorg? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (deadLocals : List LocalId := []) (fuel : Nat := 64) :
    Option (SymState × List ReorgStep) :=
  let (_, tr) := lprBreakPostReorgLoop? krate opaqueAdts deadLocals fuel Ω []
  (runReorgTrace? krate opaqueAdts Ω tr).map (·, tr)

theorem synthBreakPostReorg?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {deadLocals : List LocalId} {fuel : Nat} {tr : List ReorgStep}
    (h : synthBreakPostReorg? krate opaqueAdts Ω deadLocals fuel = some (Ω', tr)) :
    runReorgTrace? krate opaqueAdts Ω tr = some Ω' ∧ Reorg krate opaqueAdts Ω Ω' := by
  simp only [synthBreakPostReorg?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨Ω₁, hrun, rfl, rfl⟩
  exact ⟨hrun, runReorgTrace?_sound hrun⟩

end HoleAndPrePostReorg

/-! ## Section 2: `Return` Post-Reorg & Non-Returned `.symB` Enum Teardown (`[AU-2]`) -/

section ReturnTeardown

/-- Certified `Return` post-reorg teardown tree: either a direct `ReorgStep` trace reaching a
    clean exit state (`hasNonRetOuterEnvLoan = false`), or an `expandSymEnumFallback` splitting a
    non-returned `.symB` enum target across all `N` variants via `ExpandSymEnum`. -/
inductive ReturnTeardownTree where
  | leaf (trace : List ReorgStep) (finalState : SymState)
  | enumBranch (preTrace : List ReorgStep) (midState : SymState)
      (target : SymLoanTarget) (tyId : TypeDeclId)
      (branches : List (ExpandEnumBranch × ReturnTeardownTree))

/-- All leaf `SymState`s reached by a `ReturnTeardownTree`. -/
def ReturnTeardownTree.leaves : ReturnTeardownTree → List SymState
  | .leaf _ Ω_fin => [Ω_fin]
  | .enumBranch _ _ _ _ branches =>
    branches.attach.flatMap fun ⟨p, hp⟩ =>
      have : sizeOf p.2 < sizeOf branches := by
        have h1 := list_mem_sizeOf_lt hp
        have h2 : sizeOf p.2 < sizeOf p := by rcases p with ⟨_, _⟩; simp_wf; omega
        exact Nat.lt_trans h2 h1
      p.2.leaves
termination_by t => sizeOf t

/-- Declarative soundness judgment for `ReturnTeardownTree`: every leaf is reachable from `Ω` via
    `Reorg` and `ExpandSymEnum` and satisfies `hasNonRetOuterEnvLoan = false`,
    `noLeakedNonRetBorrows = true`, and no lingering `canEnd = true` body abstractions. -/
def ReturnTeardownTree.Valid (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) : ReturnTeardownTree → Prop
  | .leaf _ Ω_fin =>
    Reorg krate opaqueAdts Ω Ω_fin ∧
    hasNonRetOuterEnvLoan Ω_fin = false ∧
    noLeakedNonRetBorrows Ω_fin = true ∧
    Ω_fin.abs.all (fun A => !A.canEnd) = true
  | .enumBranch _ Ω_mid target tyId branches =>
    Reorg krate opaqueAdts Ω Ω_mid ∧
    ExpandSymEnum krate opaqueAdts Ω_mid target tyId (branches.map Prod.fst) ∧
    ∀ p (hp : p ∈ branches),
      have : sizeOf p.2 < sizeOf branches := by
        have h1 := list_mem_sizeOf_lt hp
        have h2 : sizeOf p.2 < sizeOf p := by rcases p with ⟨_, _⟩; simp_wf; omega
        exact Nat.lt_trans h2 h1
      ReturnTeardownTree.Valid krate opaqueAdts p.1.state p.2
termination_by t => sizeOf t

theorem ReturnTeardownTree.Valid.leaves_clean {krate : Crate} {opaqueAdts : List TypeDeclId} :
    ∀ {Ω : SymState} (t : ReturnTeardownTree), t.Valid krate opaqueAdts Ω →
      ∀ Ω_leaf ∈ t.leaves,
        hasNonRetOuterEnvLoan Ω_leaf = false ∧
        noLeakedNonRetBorrows Ω_leaf = true ∧
        Ω_leaf.abs.all (fun A => !A.canEnd) = true
  | Ω, .leaf _ Ω_fin, hv, Ω_leaf, hmem => by
    simp only [ReturnTeardownTree.Valid] at hv
    simp only [ReturnTeardownTree.leaves, List.mem_singleton] at hmem
    subst hmem
    exact hv.2
  | Ω, .enumBranch _ _ _ _ branches, hv, Ω_leaf, hmem => by
    simp only [ReturnTeardownTree.Valid] at hv
    simp only [ReturnTeardownTree.leaves, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists] at hmem
    obtain ⟨p, hp, hleaf⟩ := hmem
    have : sizeOf p.2 < sizeOf branches := by
      have h1 := list_mem_sizeOf_lt hp
      have h2 : sizeOf p.2 < sizeOf p := by rcases p with ⟨_, _⟩; simp_wf; omega
      exact Nat.lt_trans h2 h1
    exact ReturnTeardownTree.Valid.leaves_clean p.2 (hv.2.2 p hp) Ω_leaf hleaf
termination_by _ t _ _ _ => sizeOf t

private def lprFindNonRetSymBHoleInVal? (fuel : Nat) (ctx : SymValCtx) (v : SymVal) :
    Option (SymValCtx × SymTy) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match v with
    | .symB _ ty => some (ctx, ty)
    | .box inner => lprFindNonRetSymBHoleInVal? fuel' (ctx.comp (.box .hole)) inner
    | .borrowMut ℓ inner => lprFindNonRetSymBHoleInVal? fuel' (ctx.comp (.borrowMut ℓ .hole)) inner
    | .loanShr ℓ snap => lprFindNonRetSymBHoleInVal? fuel' (ctx.comp (.loanShr ℓ .hole)) snap
    | .tuple fs =>
      lprFindSomeZipIdx? fs fun pre f post =>
        lprFindNonRetSymBHoleInVal? fuel' (ctx.comp (.tuple pre .hole post)) f
    | .variant tid vid disc fs =>
      lprFindSomeZipIdx? fs fun pre f post =>
        lprFindNonRetSymBHoleInVal? fuel' (ctx.comp (.variant tid vid disc pre .hole post)) f
    | .array et es =>
      lprFindSomeZipIdx? es fun pre e post =>
        lprFindNonRetSymBHoleInVal? fuel' (ctx.comp (.array et pre .hole post)) e
    | .slice et es =>
      lprFindSomeZipIdx? es fun pre e post =>
        lprFindNonRetSymBHoleInVal? fuel' (ctx.comp (.slice et pre .hole post)) e
    | _ => none

private def lprExpandSymRefMutReady (Ω : SymState) (σ : SymId) : Bool :=
  Ω.abs.all fun A =>
    if A.entries.any (fun e => e.isActiveLoan && e.symId? == some σ) then
      !A.canEnd || (A.parents.isEmpty && A.entries.all (fun e => !e.isActiveLoan || e.symId? == some σ))
    else true

private def lprPickNonStructExpandStep? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) (h : SymHole) (ty : SymTy) : Option (ReorgStep × SymState) :=
  let step? : Option ReorgStep :=
    match ty with
    | .ref _ _ .Mut =>
      match h.read? Ω with
      | some (.symB σ _) => if lprExpandSymRefMutReady Ω σ then some (.expandSymRefMut h) else none
      | _ => none
    | .ref _ _ .Shared => some (.expandSymRefShr (.symHole h))
    | .tuple _ => some (.expandSymBTuple (.symHole h))
    | .box _ => some (.expandSymBBox (.symHole h))
    | .adt id _ _ _ _ =>
      match (krate.typeDecls[id]?).join with
      | some td =>
        match td.kind with
        | .Struct _ | .Enum [_] => some (.expandSymBStruct (.symHole h))
        | _ => none
      | none => none
    | _ => none
  match step? with
  | none => none
  | some s => (applyReorgStep? krate opaqueAdts Ω s).map (s, ·)

private def lprFindEndReadyAbs? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) : List RegionAbs → Option (ReorgStep × SymState)
  | [] => none
  | A :: rest =>
    match A.canEndNow with
    | true =>
      match lprTryEndAbsStep? krate opaqueAdts Ω A.id with
      | some r => some r
      | none => lprFindEndReadyAbs? krate opaqueAdts Ω rest
    | false => lprFindEndReadyAbs? krate opaqueAdts Ω rest

private def lprPickReturnStep? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) : Option (ReorgStep × SymState) :=
  -- 1. End any ready `canEnd = true` body abstraction.
  match lprFindEndReadyAbs? krate opaqueAdts Ω Ω.abs with
  | some r => some r
  | none =>
    -- 2. End dead shared/reserved/fake borrows in `anons` or non-return locals `x != 0`.
    let endShr? : Option (ReorgStep × SymState) :=
      match Ω.anons.toList.findSome? (fun (u, _) => pickEndShrBorHoleInPlace? Ω (.anonHole u .hole)) with
      | some s => (applyReorgStep? krate opaqueAdts Ω s).map (s, ·)
      | none =>
        match Ω.locals.toList.findSome? (fun (x, s) =>
            if x == 0 then none
            else match s with
            | .dead _ => none
            | .live v =>
              if !v.hasBorrows then none
              else pickEndShrBorHoleInPlace? Ω (.localHole x .hole)) with
        | some s => (applyReorgStep? krate opaqueAdts Ω s).map (s, ·)
        | none => none
    match endShr? with
    | some r => some r
    | none =>
      -- 3. Expand non-enum `.symB` values (references, tuples, boxes, structs) in `anons` or `x != 0`.
      let expSymB? : Option (ReorgStep × SymState) :=
        match Ω.anons.toList.findSome? (fun (u, v) =>
            match lprFindNonRetSymBHoleInVal? 32 .hole v with
            | some (C, ty) => lprPickNonStructExpandStep? krate opaqueAdts Ω (.anonHole u C) ty
            | none => none) with
        | some r => some r
        | none =>
          Ω.locals.toList.findSome? fun (x, s) =>
            if x == 0 then none
            else match s with
            | .dead _ => none
            | .live v =>
              if !v.dagHasSymB then none
              else match lprFindNonRetSymBHoleInVal? 32 .hole v with
              | some (C, ty) => lprPickNonStructExpandStep? krate opaqueAdts Ω (.localHole x C) ty
              | none => none
      match expSymB? with
      | some r => some r
      | none =>
        -- 4. Clear loans & borrows in `anons`, non-return locals `x != 0`, and `canEnd = true` abs.
        let nonRetLoans : List LLBC.Loan :=
          Ω.anons.toList.flatMap (fun (_, v) => mutLoansInVal v ++ shrLoansInVal v ++ mutBorrowsInVal v) ++
          Ω.locals.toList.flatMap (fun (x, s) =>
            if x == 0 then []
            else match s with
            | .dead _ => []
            | .live v => mutLoansInVal v ++ shrLoansInVal v ++ mutBorrowsInVal v) ++
          Ω.abs.flatMap (fun A => if A.canEnd then mutLoansInAbs A ++ shrLoansInAbs A else [])
        match nonRetLoans.eraseDups.findSome? (fun ℓ =>
            lprPickStepForLoanOrAbs? krate opaqueAdts Ω false false 16 (.inl ℓ)) with
        | some r => some r
        | none =>
          -- 5. Force-end any `canEnd = true` abstraction with active non-`.projLoans` loans.
          Ω.abs.findSome? fun A =>
            if A.canEnd && (lprFirstActiveLoanInEntries? A.entries).isSome then
              lprPickStepForLoanOrAbs? krate opaqueAdts Ω false false 16 (.inr A.id)
            else none

private def lprRunReturnDirect? (krate : Crate) (opaqueAdts : List TypeDeclId) :
    Nat → SymState → List ReorgStep → SymState × List ReorgStep
  | 0, Ω, tr => (Ω, tr.reverse)
  | fuel + 1, Ω, tr =>
    if Ω.abs.all (fun A => !A.canEnd) && !hasNonRetOuterEnvLoan Ω && noLeakedNonRetBorrows Ω then
      (Ω, tr.reverse)
    else
      match lprPickReturnStep? krate opaqueAdts Ω with
      | none => (Ω, tr.reverse)
      | some (step, Ω') => lprRunReturnDirect? krate opaqueAdts fuel Ω' (step :: tr)

private def lprFindEnumFallbackTarget? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω : SymState) : Option (SymLoanTarget × TypeDeclId × List ExpandEnumBranch) :=
  let checkHole (h : SymHole) (v : SymVal) : Option (SymLoanTarget × TypeDeclId × List ExpandEnumBranch) :=
    match lprFindNonRetSymBHoleInVal? 32 .hole v with
    | some (C, .adt tyId _ _ _ _) =>
      let t := SymLoanTarget.symHole (h.comp C)
      (expandSymEnum? krate opaqueAdts Ω t tyId).map fun bs => (t, tyId, bs)
    | _ => none
  let loc? := Ω.locals.toList.findSome? fun (x, s) =>
    if x == 0 then none
    else match s with | .dead _ => none | .live v => checkHole (.localHole x .hole) v
  loc?.orElse fun _ =>
    Ω.anons.toList.findSome? fun (u, v) => checkHole (.anonHole u .hole) v

private theorem lprFindSome?_mem {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases fx : f x with
    | some y => rw [fx] at h; injection h with hy; subst hy; exact ⟨x, .head _, fx⟩
    | none => rw [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

private theorem lprFindEnumFallbackTarget?_spec {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω : SymState} {target : SymLoanTarget} {tyId : TypeDeclId}
    {rawBranches : List ExpandEnumBranch}
    (h : lprFindEnumFallbackTarget? krate opaqueAdts Ω = some (target, tyId, rawBranches)) :
    expandSymEnum? krate opaqueAdts Ω target tyId = some rawBranches := by
  simp only [lprFindEnumFallbackTarget?] at h
  cases hloc : Ω.locals.toList.findSome? (fun p =>
      if p.1 == 0 then none
      else match p.2 with
        | .dead _ => none
        | .live v =>
          match lprFindNonRetSymBHoleInVal? 32 .hole v with
          | some (C, .adt tyId' _ _ _ _) =>
            (expandSymEnum? krate opaqueAdts Ω
              (SymLoanTarget.symHole ((SymHole.localHole p.1 .hole).comp C)) tyId').map
              fun bs => (SymLoanTarget.symHole ((SymHole.localHole p.1 .hole).comp C), tyId', bs)
          | _ => none) with
  | some res =>
    rw [hloc] at h
    simp only [Option.orElse_some, Option.some.injEq] at h
    obtain ⟨⟨x, s⟩, _, hs⟩ := lprFindSome?_mem hloc
    split at hs <;> try contradiction
    cases s with
    | dead _ => contradiction
    | live v =>
      dsimp only at hs
      split at hs <;> try contradiction
      rename_i C tyId' _ _ _ _ _
      simp only [Option.map_eq_some_iff] at hs
      rcases hs with ⟨bs, hbs, rfl⟩
      cases h
      exact hbs
  | none =>
    rw [hloc] at h
    simp only [Option.orElse_none] at h
    obtain ⟨⟨u, v⟩, _, hs⟩ := lprFindSome?_mem h
    dsimp only at hs
    split at hs <;> try contradiction
    rename_i C tyId' _ _ _ _ _
    simp only [Option.map_eq_some_iff] at hs
    rcases hs with ⟨bs, hbs, hEq⟩
    cases hEq
    exact hbs
private def lprMapBranches? {α β : Type} (f : α → Option β) : List α → Option (List (α × β))
  | [] => some []
  | a :: rest =>
    match f a with
    | none => none
    | some b =>
      match lprMapBranches? f rest with
      | none => none
      | some tl => some ((a, b) :: tl)

private theorem lprMapBranches?_fst {α β : Type} {f : α → Option β} {xs : List α}
    {ys : List (α × β)} (h : lprMapBranches? f xs = some ys) :
    ys.map Prod.fst = xs ∧ ∀ p ∈ ys, f p.1 = some p.2 := by
  induction xs generalizing ys with
  | nil => simp only [lprMapBranches?, Option.some.injEq] at h; subst h; simp
  | cons x rest ih =>
    simp only [lprMapBranches?] at h
    cases hfx : f x with
    | none => simp [hfx] at h
    | some b =>
      simp only [hfx] at h
      cases htl : lprMapBranches? f rest with
      | none => simp [htl] at h
      | some tl =>
        simp only [htl, Option.some.injEq] at h; subst h
        obtain ⟨hfst, hmem⟩ := ih htl
        refine ⟨by simp [hfst], fun p hp => ?_⟩
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact hfx
        · exact hmem p hp'

/-- **`Return` Post-Reorg & Non-Returned `.symB` Enum Teardown (`[AU-2]`, `§4.3` item 3.4)**:
    Runs straight `ReorgStep` teardown on non-returned locals `x > 0`, `anons`, and `canEnd = true`
    abstractions, falling back to `expandSymEnum?` (`expandSymEnumFallback`) whenever a
    non-returned `.symB` enum local blocks `hasNonRetOuterEnvLoan = false`. -/
def synthReturnTeardown? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (branchFuel : Nat := 8) (stepFuel : Nat := 64) :
    Option ReturnTeardownTree :=
  let (_, trace) := lprRunReturnDirect? krate opaqueAdts stepFuel Ω []
  match runReorgTrace? krate opaqueAdts Ω trace with
  | none => none
  | some Ω_mid =>
    if Ω_mid.abs.all (fun A => !A.canEnd) && !hasNonRetOuterEnvLoan Ω_mid &&
       noLeakedNonRetBorrows Ω_mid then
      some (.leaf trace Ω_mid)
    else
      match branchFuel with
      | 0 => none
      | branchFuel' + 1 =>
        match lprFindEnumFallbackTarget? krate opaqueAdts Ω_mid with
        | none => none
        | some (target, tyId, rawBranches) =>
          (lprMapBranches? (fun br =>
            synthReturnTeardown? krate opaqueAdts br.state branchFuel' stepFuel) rawBranches).map
            fun paired => .enumBranch trace Ω_mid target tyId paired

/-- Soundness certificate for `synthReturnTeardown?`: every leaf state is reachable via `Reorg` /
    `ExpandSymEnum` and satisfies `hasNonRetOuterEnvLoan = false`, `noLeakedNonRetBorrows = true`,
    and `abs.all (!·.canEnd) = true`. -/
theorem synthReturnTeardown?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω : SymState} {branchFuel stepFuel : Nat} {tree : ReturnTeardownTree}
    (h : synthReturnTeardown? krate opaqueAdts Ω branchFuel stepFuel = some tree) :
    tree.Valid krate opaqueAdts Ω := by
  induction branchFuel generalizing Ω tree with
  | zero =>
    rw [synthReturnTeardown?.eq_def] at h
    dsimp only at h
    cases hrun : runReorgTrace? krate opaqueAdts Ω
        (lprRunReturnDirect? krate opaqueAdts stepFuel Ω []).2 with
    | none => simp [hrun] at h
    | some Ω_mid =>
      simp only [hrun] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        simp only [Option.some.injEq] at h; subst h
        simp only [ReturnTeardownTree.Valid]
        exact ⟨runReorgTrace?_sound hrun, hc.1.2, hc.2, hc.1.1⟩
      · simp at h
  | succ bf ih =>
    rw [synthReturnTeardown?.eq_def] at h
    dsimp only at h
    cases hrun : runReorgTrace? krate opaqueAdts Ω
        (lprRunReturnDirect? krate opaqueAdts stepFuel Ω []).2 with
    | none => simp [hrun] at h
    | some Ω_mid =>
      simp only [hrun] at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        simp only [Option.some.injEq] at h; subst h
        simp only [ReturnTeardownTree.Valid]
        exact ⟨runReorgTrace?_sound hrun, hc.1.2, hc.2, hc.1.1⟩
      · cases hfb : lprFindEnumFallbackTarget? krate opaqueAdts Ω_mid with
        | none => simp [hfb] at h
        | some res =>
          rcases res with ⟨target, tyId, rawBranches⟩
          simp only [hfb, Option.map_eq_some_iff] at h
          rcases h with ⟨paired, hmap, rfl⟩
          obtain ⟨hfst, hmem⟩ := lprMapBranches?_fst hmap
          have hexp : ExpandSymEnum krate opaqueAdts Ω_mid target tyId (paired.map Prod.fst) := by
            rw [hfst]
            exact expandSymEnum?_sound (lprFindEnumFallbackTarget?_spec hfb)
          simp only [ReturnTeardownTree.Valid]
          refine ⟨runReorgTrace?_sound hrun, hexp, fun p hp => ih (hmem p hp)⟩

end ReturnTeardown

/-! ## Section 3: 4-Pass Verified Fixed-Point Loop Invariant Synthesis (`[AU-2]`) -/

section LoopInvariantSynthesis

/-- Summary of loop-body symbolic execution from a candidate invariant state `Ω_cand`:
    `contStates` are all continuation/back-edge exit states (fallthrough + `.cont_loop 0`), and
    `brk0States` are all `Break 0` exit states exiting the loop. -/
structure LoopBodySummary where
  contStates : List SymState
  brk0States : List SymState := []

/-- Certified loop invariant produced by `synthesizeLoopInvariant?`:
    every trace (`initTrace`, `contTraces`, and `postBreak?`) is certified by `solveStateRel?`,
    `synthBreakPostReorg?`, and `checkJoinBranches?`. -/
structure CertifiedLoopInvariant where
  Ω_inv       : SymState
  initTrace   : List StateRelStep
  bodySummary : LoopBodySummary
  contTraces  : List (SymState × List StateRelStep)
  postBreak?  : Option (SymState × List (SymState × List StateRelStep)) := none
  breakReorgs : List (List ReorgStep) := []

private def lprPreNormalizeLoopEntry? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (Ω₀ : SymState) : SymState :=
  if Ω₀.anons.isEmpty then Ω₀
  else
    let sup0 : FreshSupply := FreshSupply.ofPair Ω₀ Ω₀
    match applyStateRelStep? krate opaqueAdts Ω₀ .eraseAllAnons with
    | none => Ω₀
    | some Ω₁ =>
      let rec go (cur : SymState) (s : FreshSupply) : List (LLBC.Unnamed × SymVal) → SymState
        | [] => cur
        | (u, _) :: rest =>
          let (aid, s') := s.allocAbs
          match applyStateRelStep? krate opaqueAdts cur (.anonToAbs u aid []) with
          | some cur' => go cur' s' rest
          | none => cur
      go Ω₁ sup0 Ω₁.anons.toList

private def lprSolveContTraces? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (contStates : List SymState) (Ω_inv : SymState) (relFuel : Nat) :
    Option (List (SymState × List StateRelStep)) :=
  match contStates with
  | [] => some []
  | Ω_b :: rest =>
    match solveStateRel? krate opaqueAdts Ω_b Ω_inv relFuel with
    | none => none
    | some tr =>
      match lprSolveContTraces? krate opaqueAdts rest Ω_inv relFuel with
      | none => none
      | some tl => some ((Ω_b, tr) :: tl)

private theorem lprSolveContTraces?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {contStates : List SymState} {Ω_inv : SymState} {relFuel : Nat}
    {contTraces : List (SymState × List StateRelStep)}
    (h : lprSolveContTraces? krate opaqueAdts contStates Ω_inv relFuel = some contTraces) :
    ∀ Ω_b ∈ contStates, StateRel krate opaqueAdts Ω_b Ω_inv := by
  induction contStates generalizing contTraces with
  | nil => intro _ hmem; cases hmem
  | cons hd tl ih =>
    simp only [lprSolveContTraces?] at h
    cases hs : solveStateRel? krate opaqueAdts hd Ω_inv relFuel with
    | none => simp [hs] at h
    | some tr =>
      simp only [hs] at h
      cases hm : lprSolveContTraces? krate opaqueAdts tl Ω_inv relFuel with
      | none => simp [hm] at h
      | some rest =>
        simp only [hm, Option.some.injEq] at h
        subst h
        intro Ω_b hmem
        rcases List.mem_cons.mp hmem with rfl | hmemTl
        · exact solveStateRel?_sound hs
        · exact ih hm Ω_b hmemTl

private def lprRunBreakReorgs? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (deadLocals : List LocalId) (reorgFuel : Nat) :
    List SymState → Option (List (SymState × List ReorgStep))
  | [] => some []
  | Ω_brk :: rest =>
    match synthBreakPostReorg? krate opaqueAdts Ω_brk deadLocals reorgFuel with
    | none => none
    | some (Ω_post, tr) =>
      match lprRunBreakReorgs? krate opaqueAdts deadLocals reorgFuel rest with
      | none => none
      | some tl => some ((Ω_post, tr) :: tl)

private theorem lprRunBreakReorgs?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {deadLocals : List LocalId} {reorgFuel : Nat}
    {brkStates : List SymState} {postPairs : List (SymState × List ReorgStep)}
    (h : lprRunBreakReorgs? krate opaqueAdts deadLocals reorgFuel brkStates = some postPairs) :
    List.Forall₂ (fun Ω_brk p => Reorg krate opaqueAdts Ω_brk p.1) brkStates postPairs := by
  induction brkStates generalizing postPairs with
  | nil => simp only [lprRunBreakReorgs?, Option.some.injEq] at h; subst h; exact .nil
  | cons hd tl ih =>
    simp only [lprRunBreakReorgs?] at h
    cases hbrk : synthBreakPostReorg? krate opaqueAdts hd deadLocals reorgFuel with
    | none => simp [hbrk] at h
    | some p =>
      rcases p with ⟨Ω_post, tr⟩
      simp only [hbrk] at h
      cases htl : lprRunBreakReorgs? krate opaqueAdts deadLocals reorgFuel tl with
      | none => simp [htl] at h
      | some rest =>
        simp only [htl, Option.some.injEq] at h; subst h
        exact .cons (synthBreakPostReorg?_sound hbrk).2 (ih htl)

private def lprBuildPostBreak? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (deadLocals : List LocalId) (brkStates : List SymState) (collapseFuel : Nat)
    (localTyHint? : LocalId → Option SymTy := fun _ => none) :
    Option (Option (SymState × List (SymState × List StateRelStep)) × List (List ReorgStep)) :=
  match brkStates with
  | [] => some (none, [])
  | _ :: _ =>
    match lprRunBreakReorgs? krate opaqueAdts deadLocals 64 brkStates with
    | none => none
    | some reorgPairs =>
      let postStates := reorgPairs.map Prod.fst
      let reorgTraces := reorgPairs.map Prod.snd
      match joinBranchList? krate opaqueAdts postStates collapseFuel localTyHint? with
      | none => none
      | some jres =>
        let pairs := postStates.zip jres.traces
        if checkJoinBranches? krate opaqueAdts pairs jres.joined then
          some (some (jres.joined, pairs), reorgTraces)
        else none

/-- **`[AU-2]` Mandatory Fixed-Point Acceptance Gate**:
    Every exit path (`okNow`, `tryPlain?`, or `k = 0`) MUST pass through this single gate,
    verifying BOTH `initTrace` (`Ω₀ ⊑ Ω_cand`) AND `contTraces` (`∀ Ω_b ∈ contStates, Ω_b ⊑ Ω_cand`)
    against the ACTUAL `summary ← evalBody? Ω_cand`, plus `Break 0` post-reorg and join. -/
def tryAcceptLoopInvariant? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (evalBody? : SymState → Option LoopBodySummary)
    (Ω₀ Ω_cand : SymState) (deadLocals : List LocalId := [])
    (relFuel : Nat := 64) (collapseFuel : Nat := 64)
    (localTyHint? : LocalId → Option SymTy := fun _ => none) : Option CertifiedLoopInvariant :=
  match solveStateRel? krate opaqueAdts Ω₀ Ω_cand relFuel with
  | none => none
  | some initTrace =>
    match evalBody? Ω_cand with
    | none => none
    | some summary =>
      match lprSolveContTraces? krate opaqueAdts summary.contStates Ω_cand relFuel with
      | none => none
      | some contTraces =>
        match lprBuildPostBreak? krate opaqueAdts deadLocals summary.brk0States collapseFuel localTyHint? with
        | none => none
        | some (postBreak?, breakReorgs) =>
          some { Ω_inv := Ω_cand, initTrace, bodySummary := summary, contTraces, postBreak?, breakReorgs }

private theorem forall₂_zip_map_left {α β γ : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} {zs : List γ}
    (hf : List.Forall₂ R xs ys) (hlen : ys.length = zs.length) :
    List.Forall₂ (fun a p => R a p.1) xs (ys.zip zs) := by
  induction hf generalizing zs with
  | nil => simp
  | cons hxy hrest ih =>
    cases zs with
    | nil => simp at hlen
    | cons z zs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact .cons hxy (ih hlen)

theorem tryAcceptLoopInvariant?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {evalBody? : SymState → Option LoopBodySummary}
    {Ω₀ Ω_cand : SymState} {deadLocals : List LocalId} {relFuel collapseFuel : Nat}
    {localTyHint? : LocalId → Option SymTy}
    {cert : CertifiedLoopInvariant}
    (h : tryAcceptLoopInvariant? krate opaqueAdts evalBody? Ω₀ Ω_cand deadLocals relFuel collapseFuel localTyHint? = some cert) :
    StateRel krate opaqueAdts Ω₀ cert.Ω_inv ∧
    evalBody? cert.Ω_inv = some cert.bodySummary ∧
    (∀ Ω_b ∈ cert.bodySummary.contStates, StateRel krate opaqueAdts Ω_b cert.Ω_inv) ∧
    (match cert.postBreak? with
     | none => cert.bodySummary.brk0States = []
     | some (Ω_after, pairs) =>
       JoinBranches krate opaqueAdts (pairs.map Prod.fst) Ω_after ∧
       List.Forall₂ (fun Ω_brk p => Reorg krate opaqueAdts Ω_brk p.1)
         cert.bodySummary.brk0States pairs) := by
  simp only [tryAcceptLoopInvariant?] at h
  cases hinit : solveStateRel? krate opaqueAdts Ω₀ Ω_cand relFuel with
  | none => simp [hinit] at h
  | some initTr =>
    simp only [hinit] at h
    cases heval : evalBody? Ω_cand with
    | none => simp [heval] at h
    | some summary =>
      simp only [heval] at h
      cases hcont : lprSolveContTraces? krate opaqueAdts summary.contStates Ω_cand relFuel with
      | none => simp [hcont] at h
      | some contTrs =>
        simp only [hcont] at h
        cases hbrk : lprBuildPostBreak? krate opaqueAdts deadLocals summary.brk0States collapseFuel localTyHint? with
        | none => simp [hbrk] at h
        | some pb =>
          rcases pb with ⟨postB?, reorgTrs⟩
          simp only [hbrk, Option.some.injEq] at h; subst h
          refine ⟨solveStateRel?_sound hinit, heval, lprSolveContTraces?_sound hcont, ?_⟩
          cases hbs : summary.brk0States with
          | nil =>
            simp only [lprBuildPostBreak?, hbs, Option.some.injEq, Prod.mk.injEq] at hbrk
            rcases hbrk with ⟨rfl, _⟩
            rfl
          | cons b0 bs =>
            simp only [lprBuildPostBreak?, hbs] at hbrk
            cases hreorgs : lprRunBreakReorgs? krate opaqueAdts deadLocals 64 (b0 :: bs) with
            | none => simp [hreorgs] at hbrk
            | some reorgPairs =>
              simp only [hreorgs] at hbrk
              cases hjoin : joinBranchList? krate opaqueAdts (reorgPairs.map Prod.fst) collapseFuel localTyHint? with
              | none => simp [hjoin] at hbrk
              | some jres =>
                simp only [hjoin] at hbrk
                split at hbrk <;> try contradiction
                rename_i hchk
                simp only [Option.some.injEq, Prod.mk.injEq] at hbrk
                rcases hbrk with ⟨rfl, _⟩
                have hjb := checkJoinBranches?_sound hchk
                have hlen : (reorgPairs.map Prod.fst).length = jres.traces.length :=
                  (joinBranchList?_traces_length hjoin).symm
                have hfa := lprRunBreakReorgs?_sound hreorgs
                have hfaMap : List.Forall₂ (fun Ω_brk s => Reorg krate opaqueAdts Ω_brk s)
                    (b0 :: bs) (reorgPairs.map Prod.fst) := by
                  have hsub : ∀ {xs : List SymState} {ys : List (SymState × List ReorgStep)},
                      List.Forall₂ (fun Ω_brk p => Reorg krate opaqueAdts Ω_brk p.1) xs ys →
                      List.Forall₂ (fun Ω_brk s => Reorg krate opaqueAdts Ω_brk s) xs (ys.map Prod.fst) := by
                    intro xs ys hf
                    induction hf with
                    | nil => exact .nil
                    | cons ha _ ih => exact .cons ha ih
                  exact hsub hfa
                exact ⟨hjb, forall₂_zip_map_left hfaMap hlen⟩

private def lprPlainFallbackCandidate? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (localTyHint? : LocalId → Option SymTy) (Ω : SymState) : Option SymState :=
  let (locs', _, changed) := Ω.locals.toList.foldl (fun (acc, σ, chg) (x, slot) =>
    match slot with
    | .dead _ => (acc, σ, chg)
    | .live v =>
      if v.isPlain && !v.isSym then
        let hinted? := match localTyHint? x with
          | some th => if valMatchesErasedTy krate opaqueAdts v th then some th else none
          | none => none
        match hinted?.orElse (fun _ => v.ty?) with
        | some ty =>
          if !ty.hasBorrows then (acc.insert x (.live (.sym σ ty)), σ + 1, true)
          else (acc, σ, chg)
        | none => (acc, σ, chg)
      else (acc, σ, chg)) (Ω.locals, Ω.freshSym, false)
  if changed then some { Ω with locals := locs' } else none

private def lprLoopSynthAux? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (evalBody? : SymState → Option LoopBodySummary)
    (Ω₀ : SymState) (deadLocals : List LocalId) (relFuel collapseFuel : Nat)
    (localTyHint? : LocalId → Option SymTy) :
    Nat → SymState → Option CertifiedLoopInvariant
  | 0, Ω_cand =>
    match tryAcceptLoopInvariant? krate opaqueAdts evalBody? Ω₀ Ω_cand deadLocals relFuel collapseFuel localTyHint? with
    | some cert => some cert
    | none =>
      match lprPlainFallbackCandidate? krate opaqueAdts localTyHint? Ω_cand with
      | some Ω_plain =>
        tryAcceptLoopInvariant? krate opaqueAdts evalBody? Ω₀ Ω_plain deadLocals relFuel collapseFuel localTyHint?
      | none => none
  | k + 1, Ω_cand =>
    match tryAcceptLoopInvariant? krate opaqueAdts evalBody? Ω₀ Ω_cand deadLocals relFuel collapseFuel localTyHint? with
    | some cert => some cert
    | none =>
      match evalBody? Ω_cand with
      | none =>
        match lprPlainFallbackCandidate? krate opaqueAdts localTyHint? Ω_cand with
        | some Ω_plain =>
          lprLoopSynthAux? krate opaqueAdts evalBody? Ω₀ deadLocals relFuel collapseFuel localTyHint? k Ω_plain
        | none => none
      | some summary =>
        match joinBranchList? krate opaqueAdts (Ω₀ :: Ω_cand :: summary.contStates) collapseFuel localTyHint? with
        | some jres =>
          lprLoopSynthAux? krate opaqueAdts evalBody? Ω₀ deadLocals relFuel collapseFuel localTyHint? k jres.joined
        | none =>
          match lprPlainFallbackCandidate? krate opaqueAdts localTyHint? Ω_cand with
          | some Ω_plain =>
            match tryAcceptLoopInvariant? krate opaqueAdts evalBody? Ω₀ Ω_plain deadLocals relFuel collapseFuel localTyHint? with
            | some cert => some cert
            | none =>
              lprLoopSynthAux? krate opaqueAdts evalBody? Ω₀ deadLocals relFuel collapseFuel localTyHint? k Ω_plain
          | none => none

/-- **4-Pass Verified Fixed-Point Loop Invariant Synthesis (`[AU-2]`, `§4.3` item 3.1)**:
    Starts from pre-normalized `Ω₀`, iterating up to `iterFuel` passes (default `4`):
    1. Evaluates `summary ← evalBody? Ω_cand`;
    2. Accepts when BOTH `Ω₀ ⊑ Ω_cand` AND `∀ Ω_b ∈ summary.contStates, Ω_b ⊑ Ω_cand`
       (plus `Break 0` post-reorg + join);
    3. Otherwise widens `Ω_cand' ← joinBranchList? (Ω₀ :: Ω_cand :: summary.contStates)`
       so concrete-entry enum values generalize to `.symB`, causing the next `evalBody?` pass
       to expand all enum arms before `tryAcceptLoopInvariant?` accepts. -/
def synthesizeLoopInvariant? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (evalBody? : SymState → Option LoopBodySummary)
    (Ω₀ : SymState) (deadLocals : List LocalId := [])
    (iterFuel : Nat := 4) (relFuel : Nat := 64) (collapseFuel : Nat := 64)
    (localTyHint? : LocalId → Option SymTy := fun _ => none) :
    Option CertifiedLoopInvariant :=
  let Ω_cand₀ := lprPreNormalizeLoopEntry? krate opaqueAdts Ω₀
  lprLoopSynthAux? krate opaqueAdts evalBody? Ω₀ deadLocals relFuel collapseFuel localTyHint? iterFuel Ω_cand₀

/-- Soundness certificate for `synthesizeLoopInvariant?` (`[AU-2]`). -/
theorem synthesizeLoopInvariant?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {evalBody? : SymState → Option LoopBodySummary}
    {Ω₀ : SymState} {deadLocals : List LocalId} {iterFuel relFuel collapseFuel : Nat}
    {localTyHint? : LocalId → Option SymTy}
    {cert : CertifiedLoopInvariant}
    (h : synthesizeLoopInvariant? krate opaqueAdts evalBody? Ω₀ deadLocals iterFuel relFuel collapseFuel localTyHint? = some cert) :
    StateRel krate opaqueAdts Ω₀ cert.Ω_inv ∧
    evalBody? cert.Ω_inv = some cert.bodySummary ∧
    (∀ Ω_b ∈ cert.bodySummary.contStates, StateRel krate opaqueAdts Ω_b cert.Ω_inv) ∧
    (match cert.postBreak? with
     | none => cert.bodySummary.brk0States = []
     | some (Ω_after, pairs) =>
       JoinBranches krate opaqueAdts (pairs.map Prod.fst) Ω_after ∧
       List.Forall₂ (fun Ω_brk p => Reorg krate opaqueAdts Ω_brk p.1)
         cert.bodySummary.brk0States pairs) := by
  have haux : ∀ (k : Nat) (Ω_cand : SymState),
      lprLoopSynthAux? krate opaqueAdts evalBody? Ω₀ deadLocals relFuel collapseFuel localTyHint? k Ω_cand = some cert →
      StateRel krate opaqueAdts Ω₀ cert.Ω_inv ∧
      evalBody? cert.Ω_inv = some cert.bodySummary ∧
      (∀ Ω_b ∈ cert.bodySummary.contStates, StateRel krate opaqueAdts Ω_b cert.Ω_inv) ∧
      (match cert.postBreak? with
       | none => cert.bodySummary.brk0States = []
       | some (Ω_after, pairs) =>
         JoinBranches krate opaqueAdts (pairs.map Prod.fst) Ω_after ∧
         List.Forall₂ (fun Ω_brk p => Reorg krate opaqueAdts Ω_brk p.1)
           cert.bodySummary.brk0States pairs) := by
    intro k
    induction k with
    | zero =>
      intro Ω_cand h0
      simp only [lprLoopSynthAux?] at h0
      cases ha : tryAcceptLoopInvariant? krate opaqueAdts evalBody? Ω₀ Ω_cand deadLocals relFuel collapseFuel localTyHint? with
      | some c =>
        simp only [ha, Option.some.injEq] at h0; subst h0
        exact tryAcceptLoopInvariant?_sound ha
      | none =>
        simp only [ha] at h0
        cases hp : lprPlainFallbackCandidate? krate opaqueAdts localTyHint? Ω_cand with
        | none => simp [hp] at h0
        | some Ω_p =>
          simp only [hp] at h0
          exact tryAcceptLoopInvariant?_sound h0
    | succ k ih =>
      intro Ω_cand hs
      simp only [lprLoopSynthAux?] at hs
      cases ha : tryAcceptLoopInvariant? krate opaqueAdts evalBody? Ω₀ Ω_cand deadLocals relFuel collapseFuel localTyHint? with
      | some c =>
        simp only [ha, Option.some.injEq] at hs; subst hs
        exact tryAcceptLoopInvariant?_sound ha
      | none =>
        simp only [ha] at hs
        cases hev : evalBody? Ω_cand with
        | none =>
          simp only [hev] at hs
          cases hp : lprPlainFallbackCandidate? krate opaqueAdts localTyHint? Ω_cand with
          | none => simp [hp] at hs
          | some Ω_p => simp only [hp] at hs; exact ih Ω_p hs
        | some summary =>
          simp only [hev] at hs
          cases hj : joinBranchList? krate opaqueAdts (Ω₀ :: Ω_cand :: summary.contStates) collapseFuel localTyHint? with
          | some jres => simp only [hj] at hs; exact ih jres.joined hs
          | none =>
            simp only [hj] at hs
            cases hp : lprPlainFallbackCandidate? krate opaqueAdts localTyHint? Ω_cand with
            | none => simp [hp] at hs
            | some Ω_p =>
              simp only [hp] at hs
              cases ha2 : tryAcceptLoopInvariant? krate opaqueAdts evalBody? Ω₀ Ω_p deadLocals relFuel collapseFuel localTyHint? with
              | some c =>
                simp only [ha2, Option.some.injEq] at hs; subst hs
                exact tryAcceptLoopInvariant?_sound ha2
              | none => simp only [ha2] at hs; exact ih Ω_p hs
  exact haux iterFuel (lprPreNormalizeLoopEntry? krate opaqueAdts Ω₀) h

end LoopInvariantSynthesis

/-! ## Section 4: Kernel-Checked `by cbv` Canaries -/

section KernelCanaries

private abbrev lprU64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev lprR0 : RegionVar := .free 0

private def lprCanaryCrate : Crate :=
  let optDecl : TypeDecl :=
    { id := 0
      itemMeta := { name := "Option", shortName := "Option" }
      generics := { numRegions := 0, numTypes := 1 }
      kind := .Enum
        [ { name := "None", fields := [], discriminant := { ty := .Signed .Isize, value := 0 } }
        , { name := "Some", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 0 } }],
            discriminant := { ty := .Signed .Isize, value := 1 } } ]
      layouts := [], monoLayouts := [] }
  { crateName := "m38_canary", targets := [], typeDecls := #[some optDecl]
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private def lprCanary1Ok : Bool :=
  let Ω₀ : SymState :=
    (((SymState.empty.setLocal 0 (.live (.loanShr 5 (.int (.Unsigned .U64) 42))))
      |>.setLocal 1 (.live (.borrowShr 5 lprU64Sym)))
      |>.setLocal 2 (.live (.borrowShr 5 lprU64Sym)))
  match endDeadBorrowsInPlace? lprCanaryCrate [] Ω₀ (.localHole 2 .hole) with
  | some (Ω₁, _) =>
    Ω₁.getLocal? 1 == some (.live (.borrowShr 5 lprU64Sym)) &&
    Ω₁.getLocal? 2 == some (.live (.bot (.ref .erased lprU64Sym .Shared))) &&
    match endDeadBorrowsInPlace? lprCanaryCrate [] Ω₁ (.localHole 1 .hole) with
    | some (Ω₂, _) =>
      match synthPreReorgForLoan? lprCanaryCrate [] Ω₂ 5 with
      | some (Ω₃, _) =>
        !Ω₃.hasLoan 5 && Ω₃.getLocal? 0 == some (.live (.int (.Unsigned .U64) 42))
      | none => false
    | none => false
  | none => false

/-- **Canary 1 (`[AU-2]` hole-targeted `endShrBorHole` + `endShrLoan`)**:
    Ends ONLY `.borrowShr 5 u64` in local `2` while preserving the live copy in local `1`,
    and then clears `.loanShr 5` via `synthPreReorgForLoan?` once local `1` is also ended. -/
private example : lprCanary1Ok = true := by cbv

private def lprCanary2Ok : Bool :=
  let optTy : SymTy := .adt 0 [] [.ref lprR0 lprU64Sym .Mut] [] []
  let A_sig : RegionAbs :=
    { id := 1, regions := [lprR0], parents := [], entries := [], canEnd := false }
  let A_loop : RegionAbs :=
    { id := 2, regions := [], parents := []
      entries := [.projLoans 10 optTy [lprR0], .borrowMut 5 (.ignored lprU64Sym)], canEnd := true }
  let Ω₀ : SymState :=
    { (((SymState.empty.setLocal 0 (.live .unit))
        |>.setLocal 1 (.live (.symB 10 optTy)))
        |>.setLocal 2 (.live (.loanMut 5 lprU64Sym))) with
      abs := [A_sig, A_loop] }
  match synthReturnTeardown? lprCanaryCrate [] Ω₀ with
  | some tree =>
    tree.leaves.length == 2 &&
    tree.leaves.all (fun Ω_l =>
      !hasNonRetOuterEnvLoan Ω_l && noLeakedNonRetBorrows Ω_l &&
      Ω_l.abs.all (fun A => !A.canEnd))
  | none => false

/-- **Canary 2 (`Return` `.symB` enum teardown via `expandSymEnumFallback`)**:
    Non-returned local `1` holds `.symB 10 (Option<&'0 mut u64>)` whose `.projLoans` inside
    regionless `A_loop` (`id = 2`) blocks ending local `2`'s `.loanMut 5 u64`.
    `synthReturnTeardown?` expands `Option` into `None` and `Some`, ends the `.borrowMut` in the
    `Some` arm, tears down `A_loop`, ends `.loanMut 5`, and reaches `hasNonRetOuterEnvLoan = false`
    on BOTH leaves! -/
private example : lprCanary2Ok = true := by cbv

/-- Helper `evalBody?` simulating a cursor loop body for Canary 3:
    - Concrete `Some(.borrowMut ℓ v)` → `contStates = [None, Some(reborrowed)]`, `brk0States = []`;
    - Concrete `None` → `contStates = []`, `brk0States = [Ω_brk]`;
    - Widened `.symB σ (Option<&'0 mut u64>)` → expands via `expandSymEnum?` across both arms,
      splitting `None` to `brk0States` and `Some` (`expandSymRefMut` + reborrow) to `contStates`! -/
private def lprCanary3EvalBody? (Ω : SymState) : Option LoopBodySummary :=
  match Ω.getLocal? 0 with
  | some (.live (.variant 0 0 0 [])) =>
    some { contStates := [], brk0States := [Ω] }
  | some (.live (.variant 0 1 1 [.borrowMut ℓ v])) =>
    let ℓ_new := Ω.freshLoan
    let aid_loop := Ω.freshAbsId
    let Ω_none : SymState :=
      match applyReorgStep? lprCanaryCrate [] (Ω.setLocal 0 (.live (.variant 0 0 0 [])))
              (.endMutLoan (.symHole (.localHole 0 .hole)) (.localHole 0 .hole)) with
      | some Ω' => Ω'
      | none =>
        let Ω_tmp := Ω.setLocal 0 (.live (.variant 0 0 0 []))
        { Ω_tmp with abs := Ω_tmp.abs.map fun A =>
          { A with entries := A.entries.filter fun | .loanMut ℓ' _ => ℓ' != ℓ | _ => true } }
    let A_loop : RegionAbs :=
      { id := aid_loop, regions := [], parents := []
        entries := [.borrowMut ℓ (.ignored lprU64Sym), .loanMut ℓ_new lprU64Sym], canEnd := true }
    let Ω_rebor : SymState :=
      (Ω.setLocal 0 (.live (.variant 0 1 1 [.borrowMut ℓ_new v]))).pushAbs A_loop
    some { contStates := [Ω_none, Ω_rebor], brk0States := [] }
  | some (.live (.symB _ _)) =>
    match expandSymEnum? lprCanaryCrate [] Ω (.symHole (.localHole 0 .hole)) 0 with
    | none => none
    | some [brNone, brSome] =>
      let Ω_brk := brNone.state
      match applyReorgStep? lprCanaryCrate [] brSome.state
              (.expandSymRefMut (.localHole 0 (.variant 0 1 1 [] .hole []))) with
      | none => none
      | some Ω_exp =>
        match Ω_exp.getLocal? 0 with
        | some (.live (.variant 0 1 1 [.borrowMut ℓ_cur v])) =>
          let ℓ_new := Ω_exp.freshLoan
          let aid_loop := Ω_exp.freshAbsId
          let A_loop : RegionAbs :=
            { id := aid_loop, regions := [], parents := []
              entries := [.borrowMut ℓ_cur (.ignored lprU64Sym), .loanMut ℓ_new lprU64Sym]
              canEnd := true }
          let Ω_rebor :=
            (Ω_exp.setLocal 0 (.live (.variant 0 1 1 [.borrowMut ℓ_new v]))).pushAbs A_loop
          some { contStates := [Ω_rebor], brk0States := [Ω_brk] }
        | _ => none
    | _ => none
  | _ => none

private def lprCanary3Ok : Bool :=
  let optTy : SymTy := .adt 0 [] [.ref lprR0 lprU64Sym .Mut] [] []
  let Ω₀ : SymState :=
    { (SymState.empty.setLocal 0 (.live (.variant 0 1 1 [.borrowMut 2 (.sym 1 lprU64Sym)]))) with
      abs := [{ id := 1, regions := [lprR0], entries := [.loanMut 2 lprU64Sym] }] }
  match synthesizeLoopInvariant? lprCanaryCrate [] lprCanary3EvalBody? Ω₀ with
  | some cert =>
    (match cert.Ω_inv.getLocal? 0 with
     | some (.live (.symB _ ty)) => ty == optTy
     | _ => false) &&
    (match runStateRelTrace? lprCanaryCrate [] Ω₀ cert.initTrace with
     | some Ω_e => Ω_e.beq cert.Ω_inv
     | none => false) &&
    (cert.contTraces.length == 1) &&
    (match cert.postBreak? with
     | some (Ω_after, pairs) =>
       checkJoinBranches? lprCanaryCrate [] pairs Ω_after &&
       (Ω_after.getLocal? 0 == some (.live (.variant 0 0 0 [])))
     | none => false)
  | none => false

/-- **Canary 3 (4-pass `synthesizeLoopInvariant?` fixed-point convergence)**:
    Starts from concrete-entry `Some(.borrowMut 2 (.sym 1 u64))`, widens with `[None, Some(rebor)]`
    into `.symB σ_inv (Option<&'0 mut u64>)`, re-evaluates `lprCanary3EvalBody?` (expanding BOTH
    `None` → `brk0States` and `Some` → `contStates`), and certifies `initTrace`, `contTraces`,
    and `postBreak?`! -/
private example : lprCanary3Ok = true := by cbv

end KernelCanaries

end Aeneas.Sym.Checker
