import Proofs.Aeneas.Sym.Checker.JoinCollapse
import Proofs.Aeneas.Sym.DagAndSig

/-!
# Certified `StateRel` Solver & Loop Back-Edge Refinement Checker (`Aeneas.Sym.Checker.SolveStateRel`)

Implements `M37` (`AENEAS_LLBC_PORT_PLAN.md` `§4.3` items 3 & 4, `§7.2`, `[AU-2]`) over
`Proofs.Aeneas.Sym.Checker.JoinCollapse` and `Proofs.Aeneas.Sym.DagAndSig`:

1. **Section 1 — Bijection / Alpha-Renaming Discovery & Cycle-Safe Renaming**:
   - `LoanRenaming`, `SymBRenaming`, `discoverRenamings` (ignoring immutable `staticLoans`),
     and cycle-safe `.substLoan` / `.substSymB` sequence synthesis using `FreshSupply` temporaries.
2. **Section 2 — Local & Hole Refinement Step Synthesis (`synthHoleRefinementSteps?`)**:
   - Coarsening to `.sym` (`.valToSym`), weakening to `.bot` (`.weakenToBot` / `.borToAbs`),
     parameter reborrowing (`.freshMutLoanAbs` inside `hasPhysicalPlace`), reborrows
     (`.reborrowMutLoanAbs` / `.reborrowMutBorAbs`), shared loans/borrows
     (`.freshSharedLoan` / `.freshSharedBorrow`), and heterogeneous borrow-bearing coarsening
     (`.valToSymB`).
3. **Section 3 — `RegionAbs` Normalization, `pickDedupShrBorStep?`, Merging, & Permutation**:
   - Anonymous cleanup (`.eraseAnon` / `.anonToAbs` guarding against `.loanShr _ snap` with
     `snap.hasResBorrow`), `pickDedupShrBorStep?`, `.absEndSharedLoanDrop`, projection splitting
     (`.splitProjTuple` / `.splitProjAdt` / `.splitProjRegions`), DAG-safe `.mergeAbs` /
     `.mergeParentChild`, `.clearAbs`, `.pushEmptyAbs`, and `.absPerm` / order alignment.
4. **Section 4 — Top-Level Certified Solver (`solveStateRel?`, `checkLoopBackEdgeRefines?`) & Canaries**:
   - Replays synthesized traces via `runStateRelTrace?` and checks `SymState.beq`, yielding
     `O(1)` soundness proofs (`solveStateRel?_sound`, `refinesState?_sound`,
     `checkLoopBackEdgeRefines?_sound`) plus kernel-checked `by cbv` canaries.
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

/-! ## Section 1: Bijection Discovery & Cycle-Safe `substLoan` / `substSymB` Synthesis -/

section RenamingDiscovery

/-- Mapping of source loan IDs to target loan IDs (`ℓ_src ↦ ℓ_dst`). -/
abbrev LoanRenaming := List (LLBC.Loan × LLBC.Loan)

/-- Mapping of source `.symB` IDs to target `.symB` IDs (`σ_src ↦ σ_dst`). -/
abbrev SymBRenaming := List (SymId × SymId)

private structure BijectionAcc where
  pairs      : List (Nat × Nat) := []
  badSources : List Nat := []
  badTargets : List Nat := []
  deriving DecidableEq, Repr, Inhabited

private def BijectionAcc.record (src dst : Nat) (acc : BijectionAcc) : BijectionAcc :=
  if acc.badSources.contains src || acc.badTargets.contains dst then acc
  else if acc.pairs.any (fun (s, d) => s == src && d == dst) then acc
  else if acc.pairs.any (fun (s, _) => s == src) || acc.pairs.any (fun (_, d) => d == dst) then
    { pairs := acc.pairs.filter (fun (s, d) => s != src && d != dst)
      badSources := src :: acc.badSources
      badTargets := dst :: acc.badTargets }
  else
    { acc with pairs := (src, dst) :: acc.pairs }

private def BijectionAcc.toNonIdPairs (acc : BijectionAcc) : List (Nat × Nat) :=
  acc.pairs.reverse.filter (fun (s, d) => s != d)

/-- Whether `ℓ_old` can be safely alpha-renamed to `ℓ_new` via `.substLoan ℓ_new ℓ_old`
    (immutable `'static` loans in `Ω.staticLoans` never rename!). -/
def canRenameLoan (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan) : Bool :=
  (Ω.getStaticLoan? ℓ_old).isNone && !Ω.hasLoan ℓ_new && Ω.validSubstLoanBool ℓ_old

private def recordLoanPair (Ω_src Ω_dst : SymState) (ℓ_src ℓ_dst : LLBC.Loan)
    (acc : BijectionAcc) : BijectionAcc :=
  if (Ω_src.getStaticLoan? ℓ_src).isSome || (Ω_dst.getStaticLoan? ℓ_dst).isSome then acc
  else acc.record ℓ_src ℓ_dst

private def collectValRenamings (Ω_src Ω_dst : SymState) :
    Nat → SymVal → SymVal → BijectionAcc × BijectionAcc → BijectionAcc × BijectionAcc
  | 0, _, _, acc => acc
  | fuel + 1, v₁, v₂, (loans, symBs) =>
    match v₁, v₂ with
    | .loanMut ℓ₁ ty₁, .loanMut ℓ₂ ty₂ =>
      if ty₁.eqUpToRegions ty₂ then (recordLoanPair Ω_src Ω_dst ℓ₁ ℓ₂ loans, symBs)
      else (loans, symBs)
    | .borrowMut ℓ₁ w₁, .borrowMut ℓ₂ w₂ =>
      let loans' := recordLoanPair Ω_src Ω_dst ℓ₁ ℓ₂ loans
      collectValRenamings Ω_src Ω_dst fuel w₁ w₂ (loans', symBs)
    | .loanShr ℓ₁ s₁, .loanShr ℓ₂ s₂ =>
      let loans' := recordLoanPair Ω_src Ω_dst ℓ₁ ℓ₂ loans
      collectValRenamings Ω_src Ω_dst fuel s₁ s₂ (loans', symBs)
    | .borrowShr ℓ₁ ty₁, .borrowShr ℓ₂ ty₂ =>
      if ty₁.eqUpToRegions ty₂ then (recordLoanPair Ω_src Ω_dst ℓ₁ ℓ₂ loans, symBs)
      else (loans, symBs)
    | .borrowRes ℓ₁ ty₁, .borrowRes ℓ₂ ty₂ =>
      if ty₁.eqUpToRegions ty₂ then (recordLoanPair Ω_src Ω_dst ℓ₁ ℓ₂ loans, symBs)
      else (loans, symBs)
    | .symB σ₁ ty₁, .symB σ₂ ty₂ =>
      if ty₁ == ty₂ then (loans, symBs.record σ₁ σ₂) else (loans, symBs)
    | .box w₁, .box w₂ => collectValRenamings Ω_src Ω_dst fuel w₁ w₂ (loans, symBs)
    | .tuple fs₁, .tuple fs₂ =>
      if fs₁.length == fs₂.length then
        (fs₁.zip fs₂).foldl (fun a (f₁, f₂) => collectValRenamings Ω_src Ω_dst fuel f₁ f₂ a) (loans, symBs)
      else (loans, symBs)
    | .variant tid₁ vid₁ disc₁ fs₁, .variant tid₂ vid₂ disc₂ fs₂ =>
      if tid₁ == tid₂ && vid₁ == vid₂ && disc₁ == disc₂ && fs₁.length == fs₂.length then
        (fs₁.zip fs₂).foldl (fun a (f₁, f₂) => collectValRenamings Ω_src Ω_dst fuel f₁ f₂ a) (loans, symBs)
      else (loans, symBs)
    | .array et₁ es₁, .array et₂ es₂ | .slice et₁ es₁, .slice et₂ es₂ =>
      if et₁ == et₂ && es₁.length == es₂.length then
        (es₁.zip es₂).foldl (fun a (e₁, e₂) => collectValRenamings Ω_src Ω_dst fuel e₁ e₂ a) (loans, symBs)
      else (loans, symBs)
    | _, _ => (loans, symBs)

private def collectAbsEntryRenamings (Ω_src Ω_dst : SymState)
    (e₁ e₂ : AbsProjEntry) (acc : BijectionAcc × BijectionAcc) : BijectionAcc × BijectionAcc :=
  let (loans, symBs) := acc
  match e₁, e₂ with
  | .projLoans σ₁ ty₁ rs₁, .projLoans σ₂ ty₂ rs₂ =>
    if ty₁ == ty₂ && rs₁ == rs₂ then (loans, symBs.record σ₁ σ₂) else acc
  | .projBorrows σ₁ ty₁ rs₁, .projBorrows σ₂ ty₂ rs₂ =>
    if ty₁ == ty₂ && rs₁ == rs₂ then (loans, symBs.record σ₁ σ₂) else acc
  | .symProj σ₁ ty₁ rs₁ il₁, .symProj σ₂ ty₂ rs₂ il₂ =>
    if ty₁ == ty₂ && rs₁ == rs₂ && il₁ == il₂ then (loans, symBs.record σ₁ σ₂) else acc
  | .loanMut ℓ₁ ty₁, .loanMut ℓ₂ ty₂ =>
    if ty₁ == ty₂ then (recordLoanPair Ω_src Ω_dst ℓ₁ ℓ₂ loans, symBs) else acc
  | .borrowMut ℓ₁ v₁, .borrowMut ℓ₂ v₂ =>
    let loans' := recordLoanPair Ω_src Ω_dst ℓ₁ ℓ₂ loans
    collectValRenamings Ω_src Ω_dst 32 v₁ v₂ (loans', symBs)
  | .loanShr ℓ₁ s₁, .loanShr ℓ₂ s₂ =>
    let loans' := recordLoanPair Ω_src Ω_dst ℓ₁ ℓ₂ loans
    collectValRenamings Ω_src Ω_dst 32 s₁ s₂ (loans', symBs)
  | .borrowShr ℓ₁ ty₁, .borrowShr ℓ₂ ty₂ =>
    if ty₁ == ty₂ then (recordLoanPair Ω_src Ω_dst ℓ₁ ℓ₂ loans, symBs) else acc
  | _, _ => acc

/-- Discover consistent 1-to-1 loan and `.symB` renamings between `Ω_src` and `Ω_dst`,
    skipping `'static` loans in `staticLoans`. -/
def discoverRenamings (Ω_src Ω_dst : SymState) : LoanRenaming × SymBRenaming :=
  let acc0 : BijectionAcc × BijectionAcc := ({}, {})
  let acc1 := Ω_src.locals.toList.foldl (fun acc (x, s₁) =>
    match s₁, Ω_dst.getLocal? x with
    | .live v₁, some (.live v₂) => collectValRenamings Ω_src Ω_dst 32 v₁ v₂ acc
    | _, _ => acc) acc0
  let acc2 := Ω_src.anons.toList.foldl (fun acc (u, v₁) =>
    match Ω_dst.getAnon? u with
    | some v₂ => collectValRenamings Ω_src Ω_dst 32 v₁ v₂ acc
    | none => acc) acc1
  let acc3 := Ω_src.abs.foldl (fun acc A₁ =>
    match Ω_dst.findAbs? A₁.id with
    | some A₂ =>
      if A₁.entries.length == A₂.entries.length then
        (A₁.entries.zip A₂.entries).foldl (fun a (e₁, e₂) => collectAbsEntryRenamings Ω_src Ω_dst e₁ e₂ a) acc
      else acc
    | none => acc) acc2
  (acc3.1.toNonIdPairs, acc3.2.toNonIdPairs)

private def allocFreshLoanOutside (Ω : SymState) (sup : FreshSupply) (avoid : List LLBC.Loan) :
    LLBC.Loan × FreshSupply :=
  let base := max (max sup.nextLoan Ω.freshLoan) (listMaxNat avoid + 1)
  (base, { sup with nextLoan := base + 1 })

private def allocFreshSymOutside (Ω : SymState) (sup : FreshSupply) (avoid : List SymId) :
    SymId × FreshSupply :=
  let base := max (max sup.nextSym Ω.freshSym) (listMaxNat avoid + 1)
  (base, { sup with nextSym := base + 1 })

private def synthLoanRenamingAux (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    Nat → SymState → List StateRelStep → FreshSupply → LoanRenaming →
    SymState × List StateRelStep × FreshSupply × LoanRenaming
  | 0, Ω, tr, sup, pending => (Ω, tr, sup, pending)
  | fuel + 1, Ω, tr, sup, pending =>
    let pending' := pending.filter (fun (s, d) => s != d)
    if pending'.isEmpty then (Ω, tr, sup, [])
    else
      let direct? := pending'.find? fun (s, d) => canRenameLoan Ω d s
      match direct? with
      | some (s, d) =>
        match applyStepsAcc? krate opaqueAdts Ω tr [.substLoan d s] with
        | some (Ω', tr') =>
          synthLoanRenamingAux krate opaqueAdts fuel Ω' tr' sup (pending'.filter (fun p => p != (s, d)))
        | none => (Ω, tr, sup, pending')
      | none =>
        let cycleBreak? := pending'.find? fun (s, _) =>
          (Ω.getStaticLoan? s).isNone && Ω.validSubstLoanBool s
        match cycleBreak? with
        | none => (Ω, tr, sup, pending')
        | some (s, d) =>
          let (tmp, sup') := allocFreshLoanOutside Ω sup (pending'.map Prod.snd)
          match applyStepsAcc? krate opaqueAdts Ω tr [.substLoan tmp s] with
          | some (Ω', tr') =>
            let pending'' := pending'.map fun (s₀, d₀) => if s₀ == s && d₀ == d then (tmp, d) else (s₀, d₀)
            synthLoanRenamingAux krate opaqueAdts fuel Ω' tr' sup' pending''
          | none => (Ω, tr, sup, pending')

/-- Synthesize cycle-safe `.substLoan` steps for a `LoanRenaming`, breaking permutation cycles
    via fresh temporary loans from `FreshSupply` and never renaming `staticLoans`. -/
def synthCycleSafeLoanRenaming (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (tr : List StateRelStep) (sup : FreshSupply) (pairs : LoanRenaming) :
    SymState × List StateRelStep × FreshSupply × LoanRenaming :=
  synthLoanRenamingAux krate opaqueAdts (2 * pairs.length + 2) Ω tr sup pairs

private def synthSymBRenamingAux (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    Nat → SymState → List StateRelStep → FreshSupply → SymBRenaming →
    SymState × List StateRelStep × FreshSupply × SymBRenaming
  | 0, Ω, tr, sup, pending => (Ω, tr, sup, pending)
  | fuel + 1, Ω, tr, sup, pending =>
    let pending' := pending.filter (fun (s, d) => s != d)
    if pending'.isEmpty then (Ω, tr, sup, [])
    else
      let direct? := pending'.find? fun (s, d) => Ω.hasSymB s && !Ω.hasSym d
      match direct? with
      | some (s, d) =>
        match applyStepsAcc? krate opaqueAdts Ω tr [.substSymB d s] with
        | some (Ω', tr') =>
          synthSymBRenamingAux krate opaqueAdts fuel Ω' tr' sup (pending'.filter (fun p => p != (s, d)))
        | none => (Ω, tr, sup, pending')
      | none =>
        let cycleBreak? := pending'.find? fun (s, _) =>
          Ω.hasSymB s && pending'.any (fun (s', _) => s' == s)
        match cycleBreak? with
        | none => (Ω, tr, sup, pending')
        | some (s, d) =>
          if pending'.all (fun (_, d₀) => Ω.hasSym d₀) then
            let (tmp, sup') := allocFreshSymOutside Ω sup (pending'.map Prod.snd)
            match applyStepsAcc? krate opaqueAdts Ω tr [.substSymB tmp s] with
            | some (Ω', tr') =>
              let pending'' := pending'.map fun (s₀, d₀) => if s₀ == s && d₀ == d then (tmp, d) else (s₀, d₀)
              synthSymBRenamingAux krate opaqueAdts fuel Ω' tr' sup' pending''
            | none => (Ω, tr, sup, pending')
          else (Ω, tr, sup, pending')

/-- Synthesize cycle-safe `.substSymB` steps for a `SymBRenaming`, breaking permutation cycles
    via fresh temporary `SymId`s from `FreshSupply`. -/
def synthCycleSafeSymBRenaming (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (tr : List StateRelStep) (sup : FreshSupply) (pairs : SymBRenaming) :
    SymState × List StateRelStep × FreshSupply × SymBRenaming :=
  synthSymBRenamingAux krate opaqueAdts (2 * pairs.length + 2) Ω tr sup pairs

/-- Discover and apply cycle-safe loan and `.symB` renamings between `Ω` and `Ω_dst`. -/
def applyDiscoveredRenamings (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω Ω_dst : SymState) (tr : List StateRelStep) (sup : FreshSupply) :
    SymState × List StateRelStep × FreshSupply :=
  let (loans, symBs) := discoverRenamings Ω Ω_dst
  let (Ω₁, tr₁, sup₁, _) := synthCycleSafeLoanRenaming krate opaqueAdts Ω tr sup loans
  let (Ω₂, tr₂, sup₂, _) := synthCycleSafeSymBRenaming krate opaqueAdts Ω₁ tr₁ sup₁ symBs
  (Ω₂, tr₂, sup₂.syncWithStates Ω₂ Ω_dst)

end RenamingDiscovery

/-! ## Section 2: Local & Hole Refinement Step Synthesis (`synthHoleRefinementSteps?`) -/

section HoleRefinement

private def extractFieldVals? (v : SymVal) : Option (List SymVal) :=
  match v with
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs => some fs
  | _ => none

private def mkContainerHole (v : SymVal) (pre post : List SymVal) : Option SymValCtx :=
  match v with
  | .tuple _ => some (.tuple pre .hole post)
  | .variant tid vid disc _ => some (.variant tid vid disc pre .hole post)
  | .array et _ => some (.array et pre .hole post)
  | .slice et _ => some (.slice et pre .hole post)
  | _ => none

private def synthIndexedFieldsLoop? (h : SymHole) (fs_dst : List SymVal)
    (stepFn : SymHole → SymVal → SymVal → SymState → List StateRelStep → FreshSupply →
      Option (SymState × List StateRelStep × FreshSupply))
    (idx : Nat) (Ω : SymState) (tr : List StateRelStep) (sup : FreshSupply) :
    Option (SymState × List StateRelStep × FreshSupply) :=
  if hidx : idx < fs_dst.length then
    let f_dst := fs_dst[idx]
    match h.read? Ω with
    | none => none
    | some v_cur =>
      match extractFieldVals? v_cur with
      | none => none
      | some fs_cur =>
        match splitListAt? fs_cur idx with
        | none => none
        | some (pre, f_cur, post) =>
          match mkContainerHole v_cur pre post with
          | none => none
          | some ctx =>
            match stepFn (h.comp ctx) f_cur f_dst Ω tr sup with
            | none => none
            | some (Ω', tr', sup') =>
              synthIndexedFieldsLoop? h fs_dst stepFn (idx + 1) Ω' tr' sup'
  else some (Ω, tr, sup)
termination_by fs_dst.length - idx

/-- Synthesize `StateRelStep`s refining `v_src` at `h` in `Ω` toward `v_dst` in `Ω_dst`,
    including `.valToSym`, `.weakenToBot`, `.borToAbs`, `.freshMutLoanAbs`,
    `.reborrowMutLoanAbs`, `.reborrowMutBorAbs`, `.freshSharedLoan`, and `.valToSymB`. -/
def synthHoleRefinementSteps? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (fuel : Nat) (sup : FreshSupply) (Ω Ω_dst : SymState)
    (tr : List StateRelStep) (h : SymHole) (v_src v_dst : SymVal) :
    Option (SymState × List StateRelStep × FreshSupply) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if v_src == v_dst then some (Ω, tr, sup)
    else match v_dst with
    | .bot ty_dst =>
      if !h.insideBorrowMut && !h.insideLoanShr && valMatchesErasedTy krate opaqueAdts v_src ty_dst then
        if v_src.hasNoLoansOrBorrows then
          applyStepsAcc? krate opaqueAdts Ω tr [.weakenToBot h ty_dst] |>.map
            fun (Ω', tr') => (Ω', tr', sup.syncWithStates Ω' Ω_dst)
        else if !v_src.hasOuterLoan && !v_src.isBot && !v_src.hasResBorrow then
          let aidBase := sup.nextAbs
          match toAbs? krate opaqueAdts aidBase [] v_src (some ty_dst) with
          | some (As, nextAid) =>
            if As.all (fun A => !Ω.hasAbsId A.id) then
              applyStepsAcc? krate opaqueAdts Ω tr [.borToAbs h aidBase [] ty_dst] |>.map
                fun (Ω', tr') =>
                  let sup1 := { sup with nextAbs := max sup.nextAbs nextAid }
                  (Ω', tr', sup1.syncWithStates Ω' Ω_dst)
            else none
          | none => none
        else none
      else none
    | .sym σ_dst ty_dst =>
      if !ty_dst.hasBorrows && v_src.isPlain && v_src.hasNoLoansOrBorrows &&
         (!h.insideLoanShr || (match v_src, ty_dst with | _, .slice _ => false | .sym _ ty_s, _ => ty_s == ty_dst | _, _ => false)) &&
         valMatchesErasedTy krate opaqueAdts v_src ty_dst then
        let (σ_use, sup1) := if !Ω.hasSym σ_dst then (σ_dst, sup) else sup.allocSym
        applyStepsAcc? krate opaqueAdts Ω tr [.valToSym h σ_use ty_dst] |>.map
          fun (Ω', tr') => (Ω', tr', sup1.syncWithStates Ω' Ω_dst)
      else none
    | .symB σ_dst ty_dst =>
      match v_src with
      | .symB σ_src ty_src =>
        if ty_src == ty_dst then
          if σ_src == σ_dst then some (Ω, tr, sup)
          else
            let (σ_use, sup1) := if !Ω.hasSym σ_dst then (σ_dst, sup) else sup.allocSym
            applyStepsAcc? krate opaqueAdts Ω tr [.substSymB σ_use σ_src] |>.map
              fun (Ω', tr') => (Ω', tr', sup1.syncWithStates Ω' Ω_dst)
        else none
      | _ =>
        if !h.insideBorrowMut && !h.insideLoanShr && v_src.hasNoLoans && v_src.hasNoSymB &&
           v_src.mutBorrowPayloadsPlain && v_src.canMove && ty_dst.hasBorrows && ty_dst.flatMut &&
           ty_dst.allRegions.all (· != .erased) &&
           valMatchesErasedTy krate opaqueAdts v_src ty_dst then
          let (σ_use, sup1) := if !Ω.hasSym σ_dst then (σ_dst, sup) else sup.allocSym
          let (aid, sup2) := sup1.allocAbs
          applyStepsAcc? krate opaqueAdts Ω tr [.valToSymB h σ_use ty_dst aid []] |>.map
            fun (Ω', tr') => (Ω', tr', sup2.syncWithStates Ω' Ω_dst)
        else none
    | .loanMut ℓ_dst ty_dst =>
      if h.hasPhysicalPlace && !h.insideLoanShr then
        match v_src with
        | .loanMut ℓ_src ty_src =>
          if ty_src != ty_dst then none
          else if ℓ_src == ℓ_dst then some (Ω, tr, sup)
          else if !Ω_dst.hasLoan ℓ_src && canRenameLoan Ω ℓ_dst ℓ_src then
            applyStepsAcc? krate opaqueAdts Ω tr [.substLoan ℓ_dst ℓ_src] |>.map
              fun (Ω', tr') => (Ω', tr', sup.syncWithStates Ω' Ω_dst)
          else if !ty_src.hasBorrows || ty_src.nestedMutShapeOk then
            let (ℓ_use, sup1) := if !Ω.hasLoan ℓ_dst then (ℓ_dst, sup) else sup.allocLoan
            let (aid, sup2) := sup1.allocAbs
            applyStepsAcc? krate opaqueAdts Ω tr [.reborrowMutLoanAbs h ℓ_use aid []] |>.map
              fun (Ω', tr') => (Ω', tr', sup2.syncWithStates Ω' Ω_dst)
          else none
        | _ =>
          if v_src.isPlain && v_src.hasNoLoansOrBorrows && !ty_dst.hasBorrows &&
             valMatchesErasedTy krate opaqueAdts v_src ty_dst then
            let (ℓ_use, sup1) := if !Ω.hasLoan ℓ_dst then (ℓ_dst, sup) else sup.allocLoan
            let (aid, sup2) := sup1.allocAbs
            applyStepsAcc? krate opaqueAdts Ω tr [.freshMutLoanAbs h ℓ_use aid [] (some ty_dst)] |>.map
              fun (Ω', tr') => (Ω', tr', sup2.syncWithStates Ω' Ω_dst)
          else none
      else none
    | .borrowMut ℓ_dst w_dst =>
      match v_src with
      | .borrowMut ℓ_src w_src =>
        match synthHoleRefinementSteps? krate opaqueAdts fuel' sup Ω Ω_dst tr
                (h.comp (.borrowMut ℓ_src .hole)) w_src w_dst with
        | none => none
        | some (Ω₁, tr₁, sup1) =>
          match h.read? Ω₁ with
          | some (.borrowMut ℓ_cur w_cur) =>
            if ℓ_cur == ℓ_dst then some (Ω₁, tr₁, sup1)
            else if !Ω_dst.hasLoan ℓ_cur && canRenameLoan Ω₁ ℓ_dst ℓ_cur then
              applyStepsAcc? krate opaqueAdts Ω₁ tr₁ [.substLoan ℓ_dst ℓ_cur] |>.map
                fun (Ω₂, tr₂) => (Ω₂, tr₂, sup1.syncWithStates Ω₂ Ω_dst)
            else
              let ty_w? := w_cur.ty?.orElse (fun _ => inferValSymTy? krate opaqueAdts Ω₁ w_cur)
              match ty_w? with
              | some ty_w =>
                let (ℓ_use, sup2) := if !Ω₁.hasLoan ℓ_dst then (ℓ_dst, sup1) else sup1.allocLoan
                let (aid, sup3) := sup2.allocAbs
                applyStepsAcc? krate opaqueAdts Ω₁ tr₁ [.reborrowMutBorAbs h ℓ_use aid [] (some ty_w)] |>.map
                  fun (Ω₂, tr₂) => (Ω₂, tr₂, sup3.syncWithStates Ω₂ Ω_dst)
              | none => none
          | _ => none
      | _ => none
    | .loanShr ℓ_dst snap_dst =>
      match v_src with
      | .loanShr ℓ_src snap_src =>
        match synthHoleRefinementSteps? krate opaqueAdts fuel' sup Ω Ω_dst tr
                (h.comp (.loanShr ℓ_src .hole)) snap_src snap_dst with
        | none => none
        | some (Ω₁, tr₁, sup1) =>
          match h.read? Ω₁ with
          | some (.loanShr ℓ_cur _) =>
            if ℓ_cur == ℓ_dst then some (Ω₁, tr₁, sup1)
            else if !Ω_dst.hasLoan ℓ_cur && canRenameLoan Ω₁ ℓ_dst ℓ_cur then
              applyStepsAcc? krate opaqueAdts Ω₁ tr₁ [.substLoan ℓ_dst ℓ_cur] |>.map
                fun (Ω₂, tr₂) => (Ω₂, tr₂, sup1.syncWithStates Ω₂ Ω_dst)
            else some (Ω₁, tr₁, sup1)
          | _ => none
      | _ =>
        if h.isLocal && h.ctx.hasNoSlice && !h.insideLoanShr && !v_src.isLoanShr && !v_src.hasLoans &&
           v_src.srHasNoBot && !v_src.hasResBorrow && !v_src.hasIgnored && v_src.hasNoSymB then
          let refOpt :=
            if v_src == snap_dst then some (Ω, tr, sup)
            else synthHoleRefinementSteps? krate opaqueAdts fuel' sup Ω Ω_dst tr h v_src snap_dst
          match refOpt with
          | none => none
          | some (Ω₁, tr₁, sup1) =>
            let (ℓ_use, sup2) := if !Ω₁.hasLoan ℓ_dst then (ℓ_dst, sup1) else sup1.allocLoan
            applyStepsAcc? krate opaqueAdts Ω₁ tr₁ [.freshSharedLoan h ℓ_use] |>.map
              fun (Ω₂, tr₂) => (Ω₂, tr₂, sup2.syncWithStates Ω₂ Ω_dst)
        else none
    | .borrowShr ℓ_dst ty_dst =>
      match v_src with
      | .borrowShr ℓ_src ty_src =>
        if ℓ_src == ℓ_dst && ty_src == ty_dst then some (Ω, tr, sup)
        else if ty_src == ty_dst && !Ω_dst.hasLoan ℓ_src && canRenameLoan Ω ℓ_dst ℓ_src then
          applyStepsAcc? krate opaqueAdts Ω tr [.substLoan ℓ_dst ℓ_src] |>.map
            fun (Ω', tr') => (Ω', tr', sup.syncWithStates Ω' Ω_dst)
        else none
      | _ => none
    | .borrowRes ℓ_dst ty_dst =>
      match v_src with
      | .borrowRes ℓ_src ty_src =>
        if ℓ_src == ℓ_dst && ty_src == ty_dst then some (Ω, tr, sup)
        else if ty_src == ty_dst && !Ω_dst.hasLoan ℓ_src && canRenameLoan Ω ℓ_dst ℓ_src then
          applyStepsAcc? krate opaqueAdts Ω tr [.substLoan ℓ_dst ℓ_src] |>.map
            fun (Ω', tr') => (Ω', tr', sup.syncWithStates Ω' Ω_dst)
        else none
      | _ => none
    | .box w_dst =>
      match v_src with
      | .box w_src =>
        synthHoleRefinementSteps? krate opaqueAdts fuel' sup Ω Ω_dst tr (h.comp (.box .hole)) w_src w_dst
      | _ => none
    | .tuple fs_dst =>
      match v_src with
      | .tuple fs_src =>
        if fs_src.length == fs_dst.length then
          synthIndexedFieldsLoop? h fs_dst
            (fun hSub f_c f_d Ωc trc supc =>
              synthHoleRefinementSteps? krate opaqueAdts fuel' supc Ωc Ω_dst trc hSub f_c f_d)
            0 Ω tr sup
        else none
      | _ => none
    | .variant tid_d vid_d disc_d fs_dst =>
      match v_src with
      | .variant tid_s vid_s disc_s fs_src =>
        if tid_s == tid_d && vid_s == vid_d && disc_s == disc_d && fs_src.length == fs_dst.length then
          synthIndexedFieldsLoop? h fs_dst
            (fun hSub f_c f_d Ωc trc supc =>
              synthHoleRefinementSteps? krate opaqueAdts fuel' supc Ωc Ω_dst trc hSub f_c f_d)
            0 Ω tr sup
        else none
      | _ => none
    | .array et_d es_dst =>
      match v_src with
      | .array et_s es_src =>
        if et_s == et_d && es_src.length == es_dst.length then
          synthIndexedFieldsLoop? h es_dst
            (fun hSub e_c e_d Ωc trc supc =>
              synthHoleRefinementSteps? krate opaqueAdts fuel' supc Ωc Ω_dst trc hSub e_c e_d)
            0 Ω tr sup
        else none
      | _ => none
    | .slice et_d es_dst =>
      match v_src with
      | .slice et_s es_src =>
        if et_s == et_d && es_src.length == es_dst.length then
          synthIndexedFieldsLoop? h es_dst
            (fun hSub e_c e_d Ωc trc supc =>
              synthHoleRefinementSteps? krate opaqueAdts fuel' supc Ωc Ω_dst trc hSub e_c e_d)
            0 Ω tr sup
        else none
      | _ => none
    | _ => none
termination_by fuel

private def alignIndexedFieldsLoop? (h : SymHole) (fs_d : List SymVal)
    (stepFn : SymHole → SymVal → SymVal → SymState → List StateRelStep →
      Option (SymState × List StateRelStep))
    (idx : Nat) (Ωc : SymState) (trc : List StateRelStep) :
    Option (SymState × List StateRelStep) :=
  if hidx : idx < fs_d.length then
    let fd := fs_d[idx]
    match h.read? Ωc with
    | none => none
    | some vc =>
      match extractFieldVals? vc with
      | none => none
      | some fcs =>
        match splitListAt? fcs idx with
        | none => none
        | some (pre, fc, post) =>
          match mkContainerHole vc pre post with
          | none => none
          | some ctx =>
            match stepFn (h.comp ctx) fc fd Ωc trc with
            | none => none
            | some (Ωc', trc') => alignIndexedFieldsLoop? h fs_d stepFn (idx + 1) Ωc' trc'
  else some (Ωc, trc)
termination_by fs_d.length - idx

private def alignSymLeavesAtHole? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (fuel : Nat) (Ω Ω_dst : SymState) (tr : List StateRelStep) (h : SymHole)
    (v_cur v_dst : SymVal) : Option (SymState × List StateRelStep) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if v_cur == v_dst then some (Ω, tr)
    else match v_cur, v_dst with
    | .sym σ_cur ty_c, .sym σ_dst ty_d =>
      if ty_c == ty_d && σ_cur != σ_dst && !Ω.hasSym σ_dst &&
         (match ty_d with | .slice _ => false | _ => true) then
        applyStepsAcc? krate opaqueAdts Ω tr [.valToSym h σ_dst ty_d]
      else some (Ω, tr)
    | .box w_c, .box w_d =>
      alignSymLeavesAtHole? krate opaqueAdts fuel' Ω Ω_dst tr (h.comp (.box .hole)) w_c w_d
    | .borrowMut ℓ_c w_c, .borrowMut ℓ_d w_d =>
      if ℓ_c == ℓ_d then
        alignSymLeavesAtHole? krate opaqueAdts fuel' Ω Ω_dst tr (h.comp (.borrowMut ℓ_c .hole)) w_c w_d
      else some (Ω, tr)
    | .loanShr ℓ_c s_c, .loanShr ℓ_d s_d =>
      if ℓ_c == ℓ_d then
        alignSymLeavesAtHole? krate opaqueAdts fuel' Ω Ω_dst tr (h.comp (.loanShr ℓ_c .hole)) s_c s_d
      else some (Ω, tr)
    | .tuple _, .tuple fs_d | .variant _ _ _ _, .variant _ _ _ fs_d
    | .array _ _, .array _ fs_d | .slice _ _, .slice _ fs_d =>
      alignIndexedFieldsLoop? h fs_d
        (fun hSub fc fd Ωc trc =>
          alignSymLeavesAtHole? krate opaqueAdts fuel' Ωc Ω_dst trc hSub fc fd)
        0 Ω tr
    | _, _ => some (Ω, tr)
termination_by fuel

/-- Refine all live/dead local slots of `Ω` to match `Ω_dst.locals`, plus a final `.sym`
    ID alignment pass to resolve any temporary `.sym` IDs introduced during collision breaking. -/
def synthLocalsRefinement? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω Ω_dst : SymState) (tr : List StateRelStep) (sup : FreshSupply) :
    Option (SymState × List StateRelStep × FreshSupply) := do
  let locsDst := Ω_dst.locals.toList
  if Ω.locals.toList.length != locsDst.length then none
  let (Ω₁, tr₁, sup₁) ← locsDst.foldlM (fun (cur, trace, s) (x, slot_dst) => do
    match cur.getLocal? x, slot_dst with
    | some (.dead ty_src), .dead ty_dst =>
      if ty_src == ty_dst then pure (cur, trace, s) else none
    | some (.live v_src), .live v_dst =>
      synthHoleRefinementSteps? krate opaqueAdts 32 s cur Ω_dst trace (.localHole x .hole) v_src v_dst
    | _, _ => none) (Ω, tr, sup)
  -- Re-try `.sym` alignment across locals only if locals still differ from `Ω_dst.locals`.
  if Ω₁.locals.toList == locsDst then
    pure (Ω₁, tr₁, sup₁.syncWithStates Ω₁ Ω_dst)
  else
    let (Ω₂, tr₂) ← locsDst.foldlM (fun (cur, trace) (x, slot_dst) => do
      match cur.getLocal? x, slot_dst with
      | some (.live v_cur), .live v_dst =>
        alignSymLeavesAtHole? krate opaqueAdts 32 cur Ω_dst trace (.localHole x .hole) v_cur v_dst
      | _, _ => pure (cur, trace)) (Ω₁, tr₁)
    pure (Ω₂, tr₂, sup₁.syncWithStates Ω₂ Ω_dst)

end HoleRefinement

/-! ## Section 3: `RegionAbs` Normalization, `pickDedupShrBorStep?`, Merging, & Alignment -/

section AbsNormalization

/-- Count `.borrowShr ℓ _` entries in `es`. -/
def countShrBorInEntries (ℓ : LLBC.Loan) (es : List AbsProjEntry) : Nat :=
  es.countP fun | .borrowShr ℓ' _ => ℓ' == ℓ | _ => false

/-- Count `.loanShr ℓ _` entries in `es`. -/
def countLoanShrInEntries (ℓ : LLBC.Loan) (es : List AbsProjEntry) : Nat :=
  es.countP fun | .loanShr ℓ' _ => ℓ' == ℓ | _ => false

private def targetShrBorCount (Ω_dst : SymState) (aid : AbsId) (ℓ : LLBC.Loan) : Nat :=
  match Ω_dst.findAbs? aid with
  | some A_dst => countShrBorInEntries ℓ A_dst.entries
  | none => max 1 ((Ω_dst.abs.map (fun Ad => countShrBorInEntries ℓ Ad.entries)).foldl max 0)

/-- **`pickDedupShrBorStep?` (`§7.2` `M37`)**: finds duplicate `.borrowShr ℓ _` entries inside an
    abstraction `A ∈ Ω.abs` exceeding `Ω_dst`'s multiplicity for `ℓ`, permuting them adjacent
    via `.absPerm` if needed and firing `.absEndDupSharedBorrow aid idx`! -/
def pickDedupShrBorStep? (Ω Ω_dst : SymState) : Option (List StateRelStep) :=
  Ω.abs.findSome? fun A =>
    if !decide (Ω.UniqueAbsAt A.id) then none
    else
      (listSplits A.entries).findSome? fun (pre₀, e₀, rest) =>
        match e₀ with
        | .borrowShr ℓ ty₀ =>
          if countShrBorInEntries ℓ A.entries ≤ max 1 (targetShrBorCount Ω_dst A.id ℓ) ||
             !Ω.hasLoanShr ℓ then none
          else
            (listSplits rest).findSome? fun (mid, e₁, suf) =>
              match e₁ with
              | .borrowShr ℓ₁ ty₁ =>
                if ℓ₁ == ℓ then
                  let esPerm := pre₀ ++ [.borrowShr ℓ ty₀, .borrowShr ℓ ty₁] ++ mid ++ suf
                  let idx := pre₀.length
                  if esPerm == A.entries then some [.absEndDupSharedBorrow A.id idx]
                  else some [.absPerm A.id esPerm, .absEndDupSharedBorrow A.id idx]
                else none
              | _ => none
        | _ => none

/-- Clean up `Ω.anons` to match `Ω_dst.anons` via `.eraseAnon` (for borrow/loan-free anons)
    and `.anonToAbs` (never on values with `hasResBorrow == true`, including inside `.loanShr`). -/
def cleanupAnonsToAbs? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω Ω_dst : SymState) (tr : List StateRelStep) (sup : FreshSupply) :
    Option (SymState × List StateRelStep × FreshSupply) :=
  Ω.anons.toList.foldlM (fun (cur, trace, s) (u, v) =>
    if Ω_dst.getAnon? u == some v then some (cur, trace, s)
    else if v.hasNoLoansOrBorrows then
      (applyStepsAcc? krate opaqueAdts cur trace [.eraseAnon u]).map fun (cur', trace') =>
        (cur', trace', s.syncWithStates cur' Ω_dst)
    else if !v.hasResBorrow then
      let aidBase := s.nextAbs
      match toAbs? krate opaqueAdts aidBase [] v none with
      | some (As, nextAid) =>
        if As.all (fun A => !cur.hasAbsId A.id) then
          (applyStepsAcc? krate opaqueAdts cur trace [.anonToAbs u aidBase []]).map fun (cur', trace') =>
            let s' := { s with nextAbs := max s.nextAbs nextAid }
            (cur', trace', s'.syncWithStates cur' Ω_dst)
        else none
      | none => none
    else none) (Ω, tr, sup)

/-- Ensure any `.borrowShr ℓ ty` required by `Ω_dst.abs` (whose `.loanShr ℓ _` exists in `Ω`)
    is materialized via `.freshSharedBorrow` + `.anonToAbs`. -/
def synthMissingSharedBorrows? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω Ω_dst : SymState) (tr : List StateRelStep) (sup : FreshSupply) :
    Option (SymState × List StateRelStep × FreshSupply) :=
  Ω_dst.abs.foldlM (fun acc A_dst =>
    A_dst.entries.foldlM (fun (cur, trace, s) e =>
      match e with
      | .borrowShr ℓ ty =>
        let haveCount := match cur.findAbs? A_dst.id with
          | some A_c => countShrBorInEntries ℓ A_c.entries
          | none => 0
        let totalHave := (cur.abs.map (fun A => countShrBorInEntries ℓ A.entries)).sum
        let wantCount := countShrBorInEntries ℓ A_dst.entries
        if haveCount < wantCount && totalHave < (Ω_dst.abs.map (fun A => countShrBorInEntries ℓ A.entries)).sum then
          match findLoanShrSymHole? cur ℓ with
          | some (h_loan, snap) =>
            if valMatchesErasedTy krate opaqueAdts snap ty then
              let (u, s1) := s.allocAnon
              let (aidTmp, s2) := s1.allocAbs
              match applyStepsAcc? krate opaqueAdts cur trace
                      [.freshSharedBorrow h_loan ℓ u ty, .anonToAbs u aidTmp []] with
              | some (cur', trace') => some (cur', trace', s2.syncWithStates cur' Ω_dst)
              | none => some (cur, trace, s)
            else some (cur, trace, s)
          | none => some (cur, trace, s)
        else some (cur, trace, s)
      | _ => some (cur, trace, s)) acc) (Ω, tr, sup)

/-- Pick a dead shared-loan drop step `.absEndSharedLoanDrop aid idx` inside `Ω.abs`. -/
private def pickEndSharedLoanDropStep? (Ω Ω_dst : SymState) : Option StateRelStep :=
  Ω.abs.findSome? fun A =>
    if !decide (Ω.UniqueAbsAt A.id) then none
    else
      (listSplits A.entries).findSome? fun (pre, e, suf) =>
        match e with
        | .loanShr ℓ snap =>
          let wantLoanShr := Ω_dst.abs.any (fun Ad => countLoanShrInEntries ℓ Ad.entries > 0)
          let Ω' := Ω.updateAbsEntries A.id (pre ++ suf)
          if !wantLoanShr && !Ω.hasSymBOrProjBorrows && !Ω.hasBorrowShrRes ℓ && snap.isShrDropVal && !Ω'.hasLoan ℓ &&
             (shrBorrowsInVal snap).all (Ω'.hasLoanShr ·) then
            some (.absEndSharedLoanDrop A.id pre.length)
          else none
        | _ => none

/-- Pick a projection-splitting step (`.splitProjTuple`, `.splitProjAdt`, or `.splitProjRegions`). -/
private def pickSplitProjStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω Ω_dst : SymState) : Option StateRelStep :=
  Ω.abs.findSome? fun A =>
    if !decide (Ω.UniqueAbsAt A.id) then none
    else
      (listSplits A.entries).findSome? fun (pre, e, _suf) =>
        let keptUnsplit := Ω_dst.abs.any (fun Ad => Ad.entries.contains e)
        if keptUnsplit then none
        else
          let idx := pre.length
          let cohOk (stp : StateRelStep) : Bool :=
            match applyStateRelStep? krate opaqueAdts Ω stp with
            | some Ω' => checkProjSlotTyCoherentWith SymTy.eqUpToRegions Ω'
            | none => false
          if (splitProjTupleEntry? e).isSome && cohOk (.splitProjTuple A.id idx) then
            some (.splitProjTuple A.id idx)
          else if (splitProjAdtEntry? krate opaqueAdts 16 e).isSome && cohOk (.splitProjAdt A.id idx) then
            some (.splitProjAdt A.id idx)
          else match e with
          | .projLoans σ ty rs | .projBorrows σ ty rs =>
            if rs.length ≤ 1 then none
            else
              let targetSub? := Ω_dst.abs.findSome? fun Ad =>
                Ad.entries.findSome? fun
                  | .projLoans σ' ty' R_sub | .projBorrows σ' ty' R_sub =>
                    if σ' == σ && ty'.eqUpToRegions ty && !R_sub.isEmpty && R_sub.length < rs.length &&
                       R_sub.all (rs.contains ·) then
                      let R₂ := rs.filter (!R_sub.contains ·)
                      if !R₂.isEmpty && (splitProjRegionsEntry? R_sub R₂ e).isSome then some (R_sub, R₂) else none
                    else none
                  | _ => none
              targetSub?.map fun (R₁, R₂) => .splitProjRegions A.id idx R₁ R₂
          | _ => none

/-- Construct a valid `.mergeAbs` or `.mergeParentChild` step between `aid₁` and `aid₂` into `newAid`,
    enforcing indirect parent-child acyclicity (`!(Ω.updateAbsParents aid₁ (A₁.parents.filter (· != aid₂))).parentsReachable aid₁ aid₂`). -/
private def tryMergePairStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (aid₁ aid₂ newAid : AbsId) : Option (List StateRelStep × SymState) :=
  if aid₁ == aid₂ then none
  else match Ω.findAbs? aid₁, Ω.findAbs? aid₂ with
  | some A₁, some A₂ =>
    if A₁.parents.contains aid₂ then
      let Ω_noDirect := Ω.updateAbsParents aid₁ (A₁.parents.filter (· != aid₂))
      if Ω_noDirect.parentsReachable aid₁ aid₂ then none
      else
        let step := StateRelStep.mergeParentChild aid₁ aid₂ newAid
        (applyStateRelStep? krate opaqueAdts Ω step).map fun Ω' => ([step], Ω')
    else if A₂.parents.contains aid₁ then
      let Ω_noDirect := Ω.updateAbsParents aid₂ (A₂.parents.filter (· != aid₁))
      if Ω_noDirect.parentsReachable aid₂ aid₁ then none
      else
        let step := StateRelStep.mergeParentChild aid₂ aid₁ newAid
        (applyStateRelStep? krate opaqueAdts Ω step).map fun Ω' => ([step], Ω')
    else
      let step := StateRelStep.mergeAbs aid₁ aid₂ newAid
      (applyStateRelStep? krate opaqueAdts Ω step).map fun Ω' => ([step], Ω')
  | _, _ => none

private def hasCancellingPair (Ω_dst : SymState) (A₁ A₂ : RegionAbs) : Bool :=
  A₁.entries.any fun e₁ =>
    A₂.entries.any fun e₂ =>
      match e₁, e₂ with
      | .loanMut ℓ _, .borrowMut ℓ' _ =>
        ℓ == ℓ' && !Ω_dst.hasLoan ℓ
      | .loanShr ℓ _, .borrowShr ℓ' _ =>
        ℓ == ℓ' && (!Ω_dst.abs.any (fun Ad => countShrBorInEntries ℓ Ad.entries > 0) || A₂.id != A₁.id)
      | .projLoans σ τ₁ R₁, .projBorrows σ' τ₂ R₂ =>
        σ == σ' && projMaskMatch τ₁ R₁ τ₂ R₂ &&
        !(Ω_dst.abs.any (fun Ad => Ad.entries.contains e₁) && Ω_dst.abs.any (fun Ad => Ad.entries.contains e₂))
      | _, _ => false

private def pickMergeTargetId (Ω_dst : SymState) (aid₁ aid₂ : AbsId) : AbsId :=
  if (Ω_dst.findAbs? aid₁).isSome then aid₁
  else if (Ω_dst.findAbs? aid₂).isSome then aid₂
  else aid₁

private def pickCancelMergeStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω Ω_dst : SymState) : Option (List StateRelStep × SymState) :=
  Ω.abs.findSome? fun A₁ =>
    Ω.abs.findSome? fun A₂ =>
      if A₁.id == A₂.id then none
      else if hasCancellingPair Ω_dst A₁ A₂ then
        let newAid := pickMergeTargetId Ω_dst A₁.id A₂.id
        tryMergePairStep? krate opaqueAdts Ω A₁.id A₂.id newAid
      else none

private def entriesShareAny (es₁ es₂ : List AbsProjEntry) : Bool :=
  es₁.any fun e₁ => es₂.any fun e₂ => e₁ == e₂

private def pickTargetMergeStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω Ω_dst : SymState) : Option (List StateRelStep × SymState) :=
  Ω.abs.findSome? fun A_extra =>
    if (Ω_dst.findAbs? A_extra.id).isSome then none
    else
      Ω_dst.abs.findSome? fun A_dst =>
        if entriesShareAny A_extra.entries A_dst.entries then
          match Ω.findAbs? A_dst.id with
          | some _ =>
            match tryMergePairStep? krate opaqueAdts Ω A_dst.id A_extra.id A_dst.id with
            | some res => some res
            | none => tryMergePairStep? krate opaqueAdts Ω A_extra.id A_dst.id A_dst.id
          | none =>
            if !Ω.hasAbsId A_dst.id && A_dst.canEnd && A_dst.regions.all (· != .erased) then
              let steps := [.pushEmptyAbs A_dst.id A_dst.regions, .mergeAbs A_dst.id A_extra.id A_dst.id]
              (runStateRelTrace? krate opaqueAdts Ω steps).map fun Ω' => (steps, Ω')
            else none
        else none

private def pickRegionExpandStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω Ω_dst : SymState) : Option (List StateRelStep × SymState) :=
  Ω_dst.abs.findSome? fun A_dst =>
    match Ω.findAbs? A_dst.id with
    | some A_cur =>
      if A_cur.regions != A_dst.regions &&
         A_cur.regions.all (A_dst.regions.contains ·) &&
         A_dst.regions.all (· != .erased) &&
         A_cur.parents.isEmpty && Ω.abs.all (fun C => !C.parents.contains A_cur.id) then
        let tmp := Ω.freshAbsId
        let steps := [.pushEmptyAbs tmp A_dst.regions, .mergeAbs tmp A_cur.id A_cur.id]
        (runStateRelTrace? krate opaqueAdts Ω steps).map fun Ω' => (steps, Ω')
      else none
    | none => none

private def pickFallbackMergeStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω Ω_dst : SymState) : Option (List StateRelStep × SymState) :=
  Ω.abs.findSome? fun A_extra =>
    if (Ω_dst.findAbs? A_extra.id).isSome then none
    else Ω.abs.findSome? fun A_other =>
      if A_other.id == A_extra.id then none
      else if (Ω_dst.findAbs? A_other.id).isSome then
        match tryMergePairStep? krate opaqueAdts Ω A_other.id A_extra.id A_other.id with
        | some res => some res
        | none => tryMergePairStep? krate opaqueAdts Ω A_extra.id A_other.id A_other.id
      else none

private def pickMergeAbsStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω Ω_dst : SymState) : Option (List StateRelStep × SymState) :=
  match pickCancelMergeStep? krate opaqueAdts Ω Ω_dst with
  | some res => some res
  | none =>
    match pickTargetMergeStep? krate opaqueAdts Ω Ω_dst with
    | some res => some res
    | none =>
      match pickRegionExpandStep? krate opaqueAdts Ω Ω_dst with
      | some res => some res
      | none => pickFallbackMergeStep? krate opaqueAdts Ω Ω_dst

private def pickClearOrPushAbsStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω Ω_dst : SymState) : Option (List StateRelStep × SymState) :=
  let clear? := Ω.abs.findSome? fun A =>
    if A.entries.isEmpty && A.parents.isEmpty && A.canEnd &&
       Ω.abs.all (fun C => !C.parents.contains A.id) &&
       (Ω_dst.findAbs? A.id).isNone then
      let step := StateRelStep.clearAbs A.id
      (applyStateRelStep? krate opaqueAdts Ω step).map fun Ω' => ([step], Ω')
    else none
  clear?.orElse fun _ =>
    Ω_dst.abs.findSome? fun A_dst =>
      if !Ω.hasAbsId A_dst.id && A_dst.entries.isEmpty && A_dst.parents.isEmpty &&
         A_dst.canEnd && A_dst.regions.all (· != .erased) then
        let step := StateRelStep.pushEmptyAbs A_dst.id A_dst.regions
        (applyStateRelStep? krate opaqueAdts Ω step).map fun Ω' => ([step], Ω')
      else none

private def normalizeAbsLoop? (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    Nat → SymState → SymState → List StateRelStep → FreshSupply →
    SymState × List StateRelStep × FreshSupply
  | 0, Ω, _, tr, sup => (Ω, tr, sup)
  | fuel + 1, Ω, Ω_dst, tr, sup =>
    if Ω.beq Ω_dst then (Ω, tr, sup)
    else
      let apply1 (stp? : Option StateRelStep) : Option (List StateRelStep × SymState) :=
        stp?.bind fun stp => (applyStateRelStep? krate opaqueAdts Ω stp).map fun Ω' => ([stp], Ω')
      let applyL (stps? : Option (List StateRelStep)) : Option (List StateRelStep × SymState) :=
        stps?.bind fun stps => (runStateRelTrace? krate opaqueAdts Ω stps).map fun Ω' => (stps, Ω')
      let res? : Option (List StateRelStep × SymState) :=
        apply1 (pickSplitProjStep? krate opaqueAdts Ω Ω_dst)
        <|> apply1 (pickEndSharedLoanDropStep? Ω Ω_dst)
        <|> applyL (pickDedupShrBorStep? Ω Ω_dst)
        <|> pickClearOrPushAbsStep? krate opaqueAdts Ω Ω_dst
        <|> pickMergeAbsStep? krate opaqueAdts Ω Ω_dst
      match res? with
      | none => (Ω, tr, sup)
      | some (steps, Ω') =>
        normalizeAbsLoop? krate opaqueAdts fuel Ω' Ω_dst (tr ++ steps) (sup.syncWithStates Ω' Ω_dst)

private def permAbsEntriesToTarget? (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    SymState → List StateRelStep → List RegionAbs → Option (SymState × List StateRelStep)
  | cur, trace, [] => some (cur, trace)
  | cur, trace, A_dst :: rest =>
    match cur.findAbs? A_dst.id with
    | none => none
    | some A_cur =>
      if A_cur.entries == A_dst.entries then permAbsEntriesToTarget? krate opaqueAdts cur trace rest
      else if decide (A_cur.entries.Perm A_dst.entries) then
        match applyStepsAcc? krate opaqueAdts cur trace [.absPerm A_dst.id A_dst.entries] with
        | some (cur', trace') => permAbsEntriesToTarget? krate opaqueAdts cur' trace' rest
        | none => none
      else none

private def reorderAbsToTarget? (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    FreshSupply → SymState → List StateRelStep → List RegionAbs →
    Option (SymState × List StateRelStep × FreshSupply)
  | s, cur, trace, [] => some (cur, trace, s)
  | s, cur, trace, A_dst :: rest =>
    match cur.findAbs? A_dst.id with
    | none => none
    | some A_cur =>
      if A_cur.parents.isEmpty && cur.abs.all (fun C => !C.parents.contains A_dst.id) then
        let (tmpId, s') := s.allocAbs
        match applyStepsAcc? krate opaqueAdts cur trace
                [.pushEmptyAbs tmpId A_dst.regions, .mergeAbs tmpId A_dst.id tmpId,
                 .pushEmptyAbs A_dst.id A_dst.regions, .mergeAbs A_dst.id tmpId A_dst.id] with
        | some (cur', trace') => reorderAbsToTarget? krate opaqueAdts s' cur' trace' rest
        | none => none
      else none

/-- Align `Ω.abs` entry orderings (`.absPerm`) and abstraction list ordering to match `Ω_dst.abs`. -/
def alignAbsToTarget? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω Ω_dst : SymState) (tr : List StateRelStep) (sup : FreshSupply) :
    Option (SymState × List StateRelStep × FreshSupply) :=
  match permAbsEntriesToTarget? krate opaqueAdts Ω tr Ω_dst.abs with
  | none => none
  | some (cur, trace) =>
    if cur.abs == Ω_dst.abs then some (cur, trace, sup)
    else match reorderAbsToTarget? krate opaqueAdts sup cur trace Ω_dst.abs with
      | none => none
      | some (cur₁, trace₁, sup₁) =>
        match permAbsEntriesToTarget? krate opaqueAdts cur₁ trace₁ Ω_dst.abs with
        | none => none
        | some (cur₂, trace₂) => some (cur₂, trace₂, sup₁)

end AbsNormalization

/-! ## Section 4: Top-Level Certified Solver (`solveStateRel?`), Soundness, & `cbv` Canaries -/

section TopLevelSolver

/-- Synthesize a candidate `List StateRelStep` trace refining `Ω_src` to `Ω_dst`. -/
def synthStateRelTrace? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω_src Ω_dst : SymState) (fuel : Nat := 64) : Option (List StateRelStep) := do
  let sup0 := FreshSupply.ofPair Ω_src Ω_dst
  -- Phase 1: Initial alpha-renaming of loans (non-static) and `.symB` IDs.
  let (Ω₁, tr₁, sup1) := applyDiscoveredRenamings krate opaqueAdts Ω_src Ω_dst [] sup0
  -- Phase 2: Clean up dead / non-target `anons` (`eraseAnon` / `anonToAbs`).
  let (Ω₂, tr₂, sup2) ←
    if Ω₁.anons.isEmpty then pure (Ω₁, tr₁, sup1)
    else cleanupAnonsToAbs? krate opaqueAdts Ω₁ Ω_dst tr₁ sup1
  -- Phase 3: Refine locals & inner holes toward `Ω_dst.locals`.
  let (Ω₃, tr₃, sup3) ← synthLocalsRefinement? krate opaqueAdts Ω₂ Ω_dst tr₂ sup2
  if Ω₃.beq Ω_dst then pure tr₃
  else
    -- Phase 4: Materialize any missing `.borrowShr` required by `Ω_dst.abs`.
    let hasMissingShr := Ω_dst.abs.any fun Ad =>
      Ad.entries.any fun | .borrowShr ℓ _ => (Ω₃.abs.map (fun A => countShrBorInEntries ℓ A.entries)).sum < countShrBorInEntries ℓ Ad.entries | _ => false
    let (Ω₄, tr₄, sup4) ←
      if !hasMissingShr then pure (Ω₃, tr₃, sup3)
      else synthMissingSharedBorrows? krate opaqueAdts Ω₃ Ω_dst tr₃ sup3
    -- Phase 5: Post-refinement alpha-renaming (unblocked after weakening / `valToSymB`).
    let (Ω₅, tr₅, sup5) := applyDiscoveredRenamings krate opaqueAdts Ω₄ Ω_dst tr₄ sup4
    -- Phase 6: Normalize `RegionAbs` (split projs, drop dead shr loans, dedup shr borrows, merge, clear/push).
    let (Ω₆, tr₆, sup6) := normalizeAbsLoop? krate opaqueAdts fuel Ω₅ Ω_dst tr₅ sup5
    -- Phase 7: Final entry permutation and abstraction-list ordering alignment.
    let (_, tr₇, _) ← alignAbsToTarget? krate opaqueAdts Ω₆ Ω_dst tr₆ sup6
    pure tr₇

/-- Top-level certified symbolic state refinement solver (`solveStateRel?`, `M37`):
    synthesizes a `List StateRelStep` trace from `Ω_src` to `Ω_dst`, replays it through
    `runStateRelTrace?`, and certifies exact equality via `SymState.beq`. -/
def solveStateRel? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω_src Ω_dst : SymState) (fuel : Nat := 64) : Option (List StateRelStep) :=
  if Ω_src.beq Ω_dst then some []
  else if Ω_src.staticLoans.toList != Ω_dst.staticLoans.toList then none
  else
    match synthStateRelTrace? krate opaqueAdts Ω_src Ω_dst fuel with
    | none => none
    | some trace =>
      match runStateRelTrace? krate opaqueAdts Ω_src trace with
      | some Ω_end => if Ω_end.beq Ω_dst then some trace else none
      | none => none

/-- Certified loop back-edge refinement checker (`Ω_back ⊑ Ω_inv`). -/
def checkLoopBackEdgeRefines? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω_back Ω_inv : SymState) (fuel : Nat := 64) : Option (List StateRelStep) :=
  solveStateRel? krate opaqueAdts Ω_back Ω_inv fuel

/-- Boolean convenience wrapper checking whether `Ω_src` refines to `Ω_dst` under `StateRel`. -/
def refinesState? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω_src Ω_dst : SymState) (fuel : Nat := 64) : Bool :=
  (solveStateRel? krate opaqueAdts Ω_src Ω_dst fuel).isSome

theorem solveStateRel?_trace_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω_src Ω_dst : SymState} {fuel : Nat} {trace : List StateRelStep}
    (h : solveStateRel? krate opaqueAdts Ω_src Ω_dst fuel = some trace) :
    runStateRelTrace? krate opaqueAdts Ω_src trace = some Ω_dst := by
  dsimp only [solveStateRel?] at h
  cases hbeq0 : Ω_src.beq Ω_dst with
  | true =>
    simp only [hbeq0, ↓reduceIte, Option.some.injEq] at h
    subst h
    simp [runStateRelTrace?, SymState.beq_sound hbeq0]
  | false =>
    simp only [hbeq0, Bool.false_eq_true, ↓reduceIte] at h
    split at h <;> try contradiction
    cases hsyn : synthStateRelTrace? krate opaqueAdts Ω_src Ω_dst fuel with
    | none => simp [hsyn] at h
    | some tr =>
      simp only [hsyn] at h
      cases hrun : runStateRelTrace? krate opaqueAdts Ω_src tr with
      | none => simp [hrun] at h
      | some Ω_end =>
        simp only [hrun] at h
        split at h <;> try contradiction
        rename_i hbeqEnd
        simp only [Option.some.injEq] at h
        subst h
        rwa [SymState.beq_sound hbeqEnd] at hrun

/-- `O(1)` certified soundness theorem for `solveStateRel?`. -/
theorem solveStateRel?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω_src Ω_dst : SymState} {fuel : Nat} {trace : List StateRelStep}
    (h : solveStateRel? krate opaqueAdts Ω_src Ω_dst fuel = some trace) :
    StateRel krate opaqueAdts Ω_src Ω_dst :=
  runStateRelTrace?_sound (solveStateRel?_trace_sound h)

/-- Certified soundness theorem for `checkLoopBackEdgeRefines?`. -/
theorem checkLoopBackEdgeRefines?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω_back Ω_inv : SymState} {fuel : Nat} {trace : List StateRelStep}
    (h : checkLoopBackEdgeRefines? krate opaqueAdts Ω_back Ω_inv fuel = some trace) :
    StateRel krate opaqueAdts Ω_back Ω_inv :=
  solveStateRel?_sound h

/-- Soundness theorem for the boolean refinement wrapper `refinesState?`. -/
theorem refinesState?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω_src Ω_dst : SymState} {fuel : Nat}
    (h : refinesState? krate opaqueAdts Ω_src Ω_dst fuel = true) :
    StateRel krate opaqueAdts Ω_src Ω_dst := by
  obtain ⟨_, htrace⟩ := Option.isSome_iff_exists.mp h
  exact solveStateRel?_sound htrace

end TopLevelSolver

/-! ## Section 5: Kernel-Checked `by cbv` Canaries -/

section KernelCanaries

private abbrev u64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev r0 : RegionVar := .free 0

private def mkSolveCanaryCrate : Crate :=
  let optDecl : TypeDecl :=
    { id := 0
      itemMeta := { name := "Option", shortName := "Option" }
      generics := { numRegions := 0, numTypes := 1 }
      kind := .Enum
        [ { name := "None", fields := [], discriminant := { ty := .Signed .Isize, value := 0 } }
        , { name := "Some", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 0 } }],
            discriminant := { ty := .Signed .Isize, value := 1 } } ]
      layouts := [], monoLayouts := [] }
  { crateName := "m37_canary", targets := [], typeDecls := #[some optDecl]
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

/-- Canary 1: Plain scalar coarsening (`x = 42` → `x = .sym 10 u64`) + dead anon cleanup. -/
private example :
    let Ω_src : SymState :=
      (SymState.empty.setLocal 0 (.live (.int (.Unsigned .U64) 42))).setAnon 0 (.int (.Unsigned .U64) 99)
    let Ω_dst : SymState :=
      SymState.empty.setLocal 0 (.live (.sym 10 u64Sym))
    (solveStateRel? mkSolveCanaryCrate [] Ω_src Ω_dst).isSome = true := by
  cbv

/-- Canary 2: Parameter-reborrow `.freshMutLoanAbs` inside `(.localHole 1 (.borrowMut 5 .hole))`
    plus `.mergeAbs` into parameter abstraction `id = 1`. -/
private example :
    let Ω_src : SymState :=
      { (SymState.empty.setLocal 1 (.live (.borrowMut 5 (.int (.Unsigned .U64) 42)))) with
        abs := [{ id := 1, regions := [r0], entries := [.loanMut 5 u64Sym] }] }
    let Ω_dst : SymState :=
      { (SymState.empty.setLocal 1 (.live (.borrowMut 5 (.loanMut 6 u64Sym)))) with
        abs := [{ id := 1, regions := [r0]
                  entries := [.loanMut 5 u64Sym, .borrowMut 6 (.ignored u64Sym)] }] }
    (solveStateRel? mkSolveCanaryCrate [] Ω_src Ω_dst).isSome = true := by
  cbv

/-- Canary 3: Concrete `Option<&'0 mut u64>::Some(.borrowMut 2 (.sym 1 u64))` refining into
    loop header `.symB 50 (Option<&'0 mut u64>)` + `[r0]` abstraction (`valToSymB` + `mergeAbs`). -/
private example :
    let optTy : SymTy := .adt 0 [] [.ref r0 u64Sym .Mut] [] []
    let Ω_src : SymState :=
      { (SymState.empty.setLocal 0 (.live (.variant 0 1 1 [.borrowMut 2 (.sym 1 u64Sym)]))) with
        abs := [{ id := 1, regions := [r0], entries := [.loanMut 2 u64Sym] }] }
    let Ω_dst : SymState :=
      { (SymState.empty.setLocal 0 (.live (.symB 50 optTy))) with
        abs := [{ id := 1, regions := [r0], entries := [.projLoans 50 optTy [r0]] }] }
    (solveStateRel? mkSolveCanaryCrate [] Ω_src Ω_dst).isSome = true := by
  cbv

/-- Canary 4: `pickDedupShrBorStep?` deduplicating `[.borrowShr 7 u64, .borrowShr 7 u64]`
    inside `A` down to `[.borrowShr 7 u64]`. -/
private example :
    let Ω_src : SymState :=
      { (SymState.empty.setLocal 0 (.live (.loanShr 7 (.int (.Unsigned .U64) 1)))) with
        abs := [{ id := 1, regions := [r0]
                  entries := [.borrowShr 7 u64Sym, .borrowShr 7 u64Sym] }] }
    let Ω_dst : SymState :=
      { (SymState.empty.setLocal 0 (.live (.loanShr 7 (.int (.Unsigned .U64) 1)))) with
        abs := [{ id := 1, regions := [r0], entries := [.borrowShr 7 u64Sym] }] }
    pickDedupShrBorStep? Ω_src Ω_dst = some [.absEndDupSharedBorrow 1 0] ∧
    (solveStateRel? mkSolveCanaryCrate [] Ω_src Ω_dst).isSome = true := by
  cbv

/-- Canary 5: Cycle-safe loan swap (`1 ↔ 2`) and `.symB` swap (`10 ↔ 20`) via fresh temporaries,
    verified with `checkLoopBackEdgeRefines?` and `refinesState?`. -/
private example :
    let optTy : SymTy := .adt 0 [] [.ref r0 u64Sym .Mut] [] []
    let Ω_src : SymState :=
      { ((SymState.empty.setLocal 0 (.live (.borrowMut 1 (.int (.Unsigned .U64) 7))))
          |>.setLocal 1 (.live (.borrowMut 2 (.int (.Unsigned .U64) 8)))
          |>.setLocal 2 (.live (.symB 10 optTy))
          |>.setLocal 3 (.live (.symB 20 optTy))) with
        abs := [{ id := 1, regions := [r0]
                  entries := [ .loanMut 1 u64Sym, .loanMut 2 u64Sym
                             , .projLoans 10 optTy [r0], .projLoans 20 optTy [r0] ] }] }
    let Ω_dst : SymState :=
      { ((SymState.empty.setLocal 0 (.live (.borrowMut 2 (.int (.Unsigned .U64) 7))))
          |>.setLocal 1 (.live (.borrowMut 1 (.int (.Unsigned .U64) 8)))
          |>.setLocal 2 (.live (.symB 20 optTy))
          |>.setLocal 3 (.live (.symB 10 optTy))) with
        abs := [{ id := 1, regions := [r0]
                  entries := [ .loanMut 2 u64Sym, .loanMut 1 u64Sym
                             , .projLoans 20 optTy [r0], .projLoans 10 optTy [r0] ] }] }
    (checkLoopBackEdgeRefines? mkSolveCanaryCrate [] Ω_src Ω_dst).isSome = true ∧
    refinesState? mkSolveCanaryCrate [] Ω_src Ω_dst = true := by
  cbv

end KernelCanaries

end Aeneas.Sym.Checker
