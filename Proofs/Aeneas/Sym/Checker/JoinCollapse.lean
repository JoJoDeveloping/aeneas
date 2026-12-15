import Proofs.Aeneas.Sym.StateRelAndJoin

/-!
# Branch/Loop Join, `[AU-2]` Region-Preserving Type Recovery, & Marked Collapse (`Aeneas.Sym.Checker`)

Implements `M36` over `Proofs.Aeneas.Sym.StateRelAndJoin` with `[AU-2]` multi-region enum-borrow
loop upgrades:

1. **`[AU-2]` Region-Preserving Enum/ADT Type Recovery (`inferJoinSymBTy`, §4.3 item 3.3)**:
   - Uses `State.inferLoanRegion?` BFS across `Ω₁` and `Ω₂` to recover active loan regions on
     `.borrowMut ℓ` / `.borrowShr ℓ` / `.borrowRes ℓ` leaves whose `SymVal.ty?` erases regions,
     and unifies Charon `0.1.340` `TypeDeclKind.Enum` variant fields across heterogeneous branches
     (e.g. `Option<&'0 mut u32>` `Some` vs `None`, `Result<&'0 mut u32, &'1 mut u32>` `Ok` vs `Err`).
2. **Pairwise & $N$-Way Branch Join + Atomic Multi-Kind Collapse (`joinTwoStates?`, `joinBranchList?`)**:
   - Pre-normalizes `anons` and `abs`, joins `locals` structurally (unifying plain leaves,
     weakening `.bot`-paired leaves via `.borToAbs`/`.weakenToBot`, handling `[AU-2]` `insideAbs`
     shared-borrow identity fast-path, and abstracting heterogeneous borrow-bearing values to
     `.symB` + marked `RegionAbs` entries).
   - Runs `collapseStar?` with `[AU-2]` atomic multi-kind cancellation (`cancelMatchingMarkedProjs`,
     `cancelMatchingMarkedMuts`, `cancelMatchingMarkedShrs`, `collapseElimPlainVal?`) while
     maintaining lockstep `StateRelStep` traces for both branches.
3. **Certified `StateRel` / `JoinBranches` Soundness & Kernel `cbv` Canaries**:
   - `joinTwoStates?_sound` (`StateRel krate Ω₁ Ω_join ∧ StateRel krate Ω₂ Ω_join`),
     `joinBranchList?_sound` (`JoinBranches krate branches Ω_join`), and kernel `cbv` checks on
     `Option<&'0 mut u32>` (`Some` vs `None`) and 2-region `Result<&'0 mut u32, &'1 mut u32>` (`Ok` vs `Err`).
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

/-! ## Section 1: Fresh ID Supply, `SymHole`/`MarkedSymState` Utilities, & Trace Helpers -/

section Helpers

/-- Monotonic fresh-identifier allocator shared across a pairwise join & collapse pass. -/
structure FreshSupply where
  nextLoan : LLBC.Loan
  nextSym  : SymId
  nextAnon : LLBC.Unnamed
  nextAbs  : AbsId
  deriving DecidableEq, Repr, Inhabited

namespace FreshSupply

/-- Initialize a `FreshSupply` strictly above all IDs in both `Ω₁` and `Ω₂`. -/
def ofPair (Ω₁ Ω₂ : SymState) : FreshSupply :=
  { nextLoan := max Ω₁.freshLoan Ω₂.freshLoan
    nextSym  := max Ω₁.freshSym Ω₂.freshSym
    nextAnon := max Ω₁.freshAnon Ω₂.freshAnon
    nextAbs  := max Ω₁.freshAbsId Ω₂.freshAbsId }

def allocLoan (s : FreshSupply) : LLBC.Loan × FreshSupply :=
  (s.nextLoan, { s with nextLoan := s.nextLoan + 1 })

def allocSym (s : FreshSupply) : SymId × FreshSupply :=
  (s.nextSym, { s with nextSym := s.nextSym + 1 })

def allocAnon (s : FreshSupply) : LLBC.Unnamed × FreshSupply :=
  (s.nextAnon, { s with nextAnon := s.nextAnon + 1 })

def allocAbs (s : FreshSupply) : AbsId × FreshSupply :=
  (s.nextAbs, { s with nextAbs := s.nextAbs + 1 })

/-- Advance `s` to stay strictly above all IDs in `Ω₁`, `Ω₂`, and `absIds`. -/
def syncWithStates (s : FreshSupply) (Ω₁ Ω₂ : SymState) (absIds : List AbsId := []) : FreshSupply :=
  { nextLoan := max s.nextLoan (max Ω₁.freshLoan Ω₂.freshLoan)
    nextSym  := max s.nextSym (max Ω₁.freshSym Ω₂.freshSym)
    nextAnon := max s.nextAnon (max Ω₁.freshAnon Ω₂.freshAnon)
    nextAbs  := max s.nextAbs (max (max Ω₁.freshAbsId Ω₂.freshAbsId) (listMaxNat absIds + 1)) }

end FreshSupply

def otherSide : JoinSide → JoinSide
  | .left => .right
  | .right => .left

def keepsMark (s : JoinSide) : Option JoinSide → Bool
  | none => true
  | some s' => s' == s

def joinMark (m₀ m₁ : Option JoinSide) : Option JoinSide :=
  if m₀ == m₁ then m₀ else none

def oppositeMarks (me₀ me₁ : MarkedAbsEntry) : Bool :=
  (me₀.mark == some .left && me₁.mark == some .right) ||
  (me₀.mark == some .right && me₁.mark == some .left)

def markAbs (s : JoinSide) (A : RegionAbs) : MarkedRegionAbs :=
  { id := A.id, regions := A.regions, parents := A.parents
    entries := A.entries.map (fun e => { mark := some s, entry := e }), canEnd := A.canEnd }

def unmarkAbs (A : RegionAbs) : MarkedRegionAbs :=
  { id := A.id, regions := A.regions, parents := A.parents
    entries := A.entries.map (fun e => { mark := none, entry := e }), canEnd := A.canEnd }

def hasNoMarksAbs (A : MarkedRegionAbs) : Bool :=
  A.entries.all fun me => me.mark.isNone

def findMarkedAbs? (Ω : MarkedSymState) (aid : AbsId) : Option MarkedRegionAbs :=
  Ω.abs.find? (fun A => A.id == aid)

def removeMarkedAbs (Ω : MarkedSymState) (aid : AbsId) : MarkedSymState :=
  { Ω with abs := Ω.abs.filter (fun A => A.id != aid) }

def pushMarkedAbs (Ω : MarkedSymState) (A : MarkedRegionAbs) : MarkedSymState :=
  { Ω with abs := Ω.abs ++ [A] }

def updateMarkedAbsEntries (Ω : MarkedSymState) (aid : AbsId)
    (entries' : List MarkedAbsEntry) : MarkedSymState :=
  { Ω with abs := Ω.abs.map fun A => if A.id == aid then { A with entries := entries' } else A }

def rewriteMarkedParentAll (Ω : MarkedSymState) (a_new a_old : AbsId) : MarkedSymState :=
  { Ω with abs := Ω.abs.map fun A =>
    { A with parents := A.parents.map fun id => if id == a_old then a_new else id } }

def dedupMarkedParentsAll (Ω : MarkedSymState) : MarkedSymState :=
  { Ω with abs := Ω.abs.map fun A => { A with parents := A.parents.eraseDups } }

def uniqueMarkedAbsAt (Ω : MarkedSymState) (aid : AbsId) : Bool :=
  Ω.abs.countP (fun A => A.id == aid) ≤ 1

def hasMarkedAbsId (Ω : MarkedSymState) (aid : AbsId) : Bool :=
  Ω.abs.any (fun A => A.id == aid)

def markedParentsReachableAux (abs : List MarkedRegionAbs) : Nat → AbsId → AbsId → Bool
  | 0, _, _ => false
  | fuel + 1, src, dst =>
    match abs.find? (fun A => A.id == src) with
    | some A => A.parents.contains dst || A.parents.any (fun p => markedParentsReachableAux abs fuel p dst)
    | none => false

def markedParentsReachable (Ω : MarkedSymState) (src dst : AbsId) : Bool :=
  markedParentsReachableAux Ω.abs Ω.abs.length src dst

private theorem findSome?_mem {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases fx : f x with
    | some y => rw [fx] at h; injection h with hy; subst hy; exact ⟨x, .head _, fx⟩
    | none => rw [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

/-- Locate a `.loanShr ℓ snap` strictly in `locals` or `anons` (`SymHole`) for `freshSharedBorrow`. -/
def findLoanShrSymHole? (Ω : SymState) (ℓ : LLBC.Loan) : Option (SymHole × SymVal) :=
  let loc? := Ω.locals.toList.findSome? fun (x, s) =>
    match s with
    | .dead _ => none
    | .live v =>
      (findLoanShrInVal? ℓ v).bind fun C =>
        let h := SymHole.localHole x C
        match h.read? Ω with
        | some (.loanShr ℓ' snap) => if ℓ' == ℓ && !h.insideLoanShr then some (h, snap) else none
        | _ => none
  loc?.orElse fun _ =>
    Ω.anons.toList.findSome? fun (u, v) =>
      (findLoanShrInVal? ℓ v).bind fun C =>
        let h := SymHole.anonHole u C
        match h.read? Ω with
        | some (.loanShr ℓ' snap) => if ℓ' == ℓ && !h.insideLoanShr then some (h, snap) else none
        | _ => none

theorem findLoanShrSymHole?_spec {Ω : SymState} {ℓ : LLBC.Loan} {h : SymHole} {snap : SymVal}
    (hf : findLoanShrSymHole? Ω ℓ = some (h, snap)) :
    h.read? Ω = some (.loanShr ℓ snap) := by
  simp only [findLoanShrSymHole?] at hf
  cases hloc : Ω.locals.toList.findSome? (fun (x, s) =>
    match s with
    | .dead _ => none
    | .live v =>
      (findLoanShrInVal? ℓ v).bind fun C =>
        let h := SymHole.localHole x C
        match h.read? Ω with
        | some (.loanShr ℓ' snap) => if ℓ' == ℓ && !h.insideLoanShr then some (h, snap) else none
        | _ => none) with
  | some p =>
    rw [hloc] at hf; simp only [Option.orElse_some, Option.some.injEq] at hf; subst hf
    obtain ⟨⟨x, s⟩, _, hs⟩ := findSome?_mem hloc
    cases s with
    | dead _ => simp at hs
    | live v =>
      simp only [Option.bind_eq_some_iff] at hs
      rcases hs with ⟨C, _, hread⟩
      split at hread <;> try contradiction
      rename_i ℓ' snap' hr
      split at hread <;> try contradiction
      rename_i heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, _⟩
      injection hread with hEq; cases hEq; exact hr
  | none =>
    rw [hloc] at hf; simp only [Option.orElse_none] at hf
    obtain ⟨⟨u, v⟩, _, hs⟩ := findSome?_mem hf
    simp only [Option.bind_eq_some_iff] at hs
    rcases hs with ⟨C, _, hread⟩
    split at hread <;> try contradiction
    rename_i ℓ' snap' hr
    split at hread <;> try contradiction
    rename_i heq; simp only [Bool.and_eq_true, beq_iff_eq] at heq; rcases heq with ⟨rfl, _⟩
    injection hread with hEq; cases hEq; exact hr

theorem runStateRelTrace?_append {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω₀ Ω₁ Ω₂ : SymState} {tr₁ tr₂ : List StateRelStep}
    (h₁ : runStateRelTrace? krate opaqueAdts Ω₀ tr₁ = some Ω₁)
    (h₂ : runStateRelTrace? krate opaqueAdts Ω₁ tr₂ = some Ω₂) :
    runStateRelTrace? krate opaqueAdts Ω₀ (tr₁ ++ tr₂) = some Ω₂ := by
  induction tr₁ generalizing Ω₀ with
  | nil =>
    simp only [runStateRelTrace?, Option.some.injEq] at h₁
    subst h₁; exact h₂
  | cons step rest ih =>
    simp only [runStateRelTrace?, Option.bind_eq_some_iff] at h₁
    rcases h₁ with ⟨Ω_mid, hstep, hrest⟩
    simp only [List.cons_append, runStateRelTrace?, Option.bind_eq_some_iff]
    exact ⟨Ω_mid, hstep, ih hrest⟩

/-- Apply a list of `StateRelStep`s to `(Ω, tr)`, failing if any step fails. -/
def applyStepsAcc? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (tr : List StateRelStep)
    (steps : List StateRelStep) : Option (SymState × List StateRelStep) :=
  (runStateRelTrace? krate opaqueAdts Ω steps).map (·, tr ++ steps)

theorem applyStepsAcc?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {tr tr' : List StateRelStep}
    {steps : List StateRelStep}
    (h : applyStepsAcc? krate opaqueAdts Ω tr steps = some (Ω', tr')) :
    runStateRelTrace? krate opaqueAdts Ω steps = some Ω' ∧ tr' = tr ++ steps := by
  simp only [applyStepsAcc?, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨Ω₁, hrun, rfl, rfl⟩
  exact ⟨hrun, rfl⟩

end Helpers

/-! ## Section 2: `[AU-2]` Region-Preserving Enum/ADT Type Recovery (`inferJoinSymBTy`) -/

section TypeRecovery

/-- Merge two `RegionVar`s, allowing `.erased` to refine to a concrete region. -/
def mergeRegionVar (r₁ r₂ : RegionVar) : Option RegionVar :=
  if r₁ == r₂ then some r₁
  else if r₁ == .erased then some r₂
  else if r₂ == .erased then some r₁
  else none

private def jcIntToConstExpr (n : Int) : ConstExpr :=
  { kind := .Integer { ty := .Unsigned .Usize, value := n }, ty := .Scalar (.Integer (.Unsigned .Usize)) }

private def jcSubstLLBCConsts (cs : List Int) (ty : Ty) : Ty :=
  if cs.isEmpty then ty
  else substLLBCTy { types := [], constGenerics := cs.map jcIntToConstExpr, traitRefs := [], regions := [] } ty

private def jcIsPackedTypeDecl (td : TypeDecl) : Bool :=
  td.layouts.any (fun (_, lay) =>
    match lay.repr.alignModif with | some (.Pack _) => true | _ => false) ||
  td.monoLayouts.any (fun (_, ls) =>
    ls.any (fun (_, lay) =>
      match lay.repr.alignModif with | some (.Pack _) => true | _ => false))

private def jcIsOpaqueOrPackedAdt (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "OwnedBox" ||
  td.itemMeta.langItem == some "owned_box" ||
  td.itemMeta.langItem == some "UnsafeCell" ||
  td.itemMeta.langItem == some "unsafe_cell" ||
  td.itemMeta.langItem == some "UnsafePinned" ||
  td.itemMeta.langItem == some "unsafe_pinned" ||
  (!td.itemMeta.isLocal &&
    (td.itemMeta.name == "alloc::boxed::Box" ||
     td.itemMeta.name == "core::cell::UnsafeCell" ||
     td.itemMeta.name == "core::pin::UnsafePinned")) ||
  jcIsPackedTypeDecl td

private def jcStructFieldTemplates? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (tyId : TypeDeclId) (cs : List Int) : Option (TypeDecl × List SymTy) := do
  if opaqueAdts.contains tyId then none
  let td ← (krate.typeDecls[tyId]?).join
  if jcIsOpaqueOrPackedAdt td then none
  match td.kind with
  | .Struct fields =>
    if cs.length != td.generics.numConsts then none
    let tmpls ← SymTy.ofLLBCTyList? krate 16
      (fields.map (jcSubstLLBCConsts cs ∘ FieldDecl.ty)) 0
    return (td, tmpls)
  | _ => none

private def mergeRegionList? : List RegionVar → List RegionVar → Option (List RegionVar)
  | [], [] => some []
  | r₁ :: rs₁, r₂ :: rs₂ => do
    return (← mergeRegionVar r₁ r₂) :: (← mergeRegionList? rs₁ rs₂)
  | _, _ => none

/-- Partial generic bindings extracted from matching variant/struct field templates against inferred types. -/
structure PartialAdtBinding where
  regs : Std.ExtTreeMap Nat RegionVar compare := ∅
  tys  : Std.ExtTreeMap TypeVarId SymTy compare := ∅

private def PartialAdtBinding.bindRegion (b : PartialAdtBinding) (id : Nat) (r : RegionVar) :
    Option PartialAdtBinding :=
  match b.regs[id]? with
  | none => some { b with regs := b.regs.insert id r }
  | some r₀ => (mergeRegionVar r₀ r).map fun r' => { b with regs := b.regs.insert id r' }

private def matchTemplateRegion (tmpl concrete : RegionVar) (b : PartialAdtBinding) :
    Option PartialAdtBinding :=
  match tmpl with
  | .free id | .bound 0 id => b.bindRegion id concrete
  | .erased => some b
  | _ => if tmpl == concrete then some b else none

private def unifyTemplateRegionList :
    List RegionVar → List RegionVar → PartialAdtBinding → Option PartialAdtBinding
  | [], [], b => some b
  | r₁ :: rs₁, r₂ :: rs₂, b => (matchTemplateRegion r₁ r₂ b).bind (unifyTemplateRegionList rs₁ rs₂)
  | _, _, _ => none

/-- Materialize an `.adt` `SymTy` from `td : TypeDecl` and `PartialAdtBinding`, using `tyHint?` for
    any unconstrained type/region arguments. -/
def finalizeAdtTy? (td : TypeDecl) (tyId : TypeDeclId) (b : PartialAdtBinding)
    (tyHint? : Option SymTy := none) : Option SymTy := do
  let hintStripped? := tyHint?.map SymTy.stripPatterns
  let hintRs := match hintStripped? with | some (.adt id' rs _ _ _) => if id' == tyId then rs else [] | _ => []
  let hintTs := match hintStripped? with | some (.adt id' _ ts _ _) => if id' == tyId then ts else [] | _ => []
  let hintCs := match hintStripped? with | some (.adt id' _ _ cs _) => if id' == tyId then cs else [] | _ => []
  let hintTrs := match hintStripped? with | some (.adt id' _ _ _ trs) => if id' == tyId then trs else [] | _ => []
  let regArgs := (List.range td.generics.numRegions).map fun i =>
    ((b.regs[i]?).orElse (fun _ => hintRs[i]?)).getD .erased
  let rec collectTys : List Nat → Option (List SymTy)
    | [] => some []
    | i :: rest => do
      let ty ← (b.tys[i]?).orElse (fun _ => hintTs[i]?)
      let tl ← collectTys rest
      return ty :: tl
  let tyArgs ← collectTys (List.range td.generics.numTypes)
  if hintCs.length == td.generics.numConsts && hintTrs.length == td.generics.numTraitClauses then
    return .adt tyId regArgs tyArgs hintCs hintTrs
  else if td.generics.numConsts == 0 && td.generics.numTraitClauses == 0 then
    return .adt tyId regArgs tyArgs [] []
  else none

mutual
  /-- Unify two `SymTraitRef`s up to `.erased` regions. -/
  def mergeSymTraitRef? (krate : Crate) (opaqueAdts : List TypeDeclId := []) (fuel : Nat := 32) :
      SymTraitRef → SymTraitRef → Option SymTraitRef
    | tr₁, tr₂ =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        match tr₁, tr₂ with
        | .clause c₁, .clause c₂ => if c₁ == c₂ then some (.clause c₁) else none
        | .parentClause b₁ c₁, .parentClause b₂ c₂ =>
          if c₁ == c₂ then (mergeSymTraitRef? krate opaqueAdts fuel' b₁ b₂).map (.parentClause · c₁) else none
        | .itemClause b₁ a₁ c₁, .itemClause b₂ a₂ c₂ =>
          if a₁ == a₂ && c₁ == c₂ then (mergeSymTraitRef? krate opaqueAdts fuel' b₁ b₂).map (.itemClause · a₁ c₁) else none
        | .traitImpl i₁ rs₁ ts₁ cs₁ trs₁, .traitImpl i₂ rs₂ ts₂ cs₂ trs₂ =>
          if i₁ == i₂ && cs₁ == cs₂ && rs₁.length == rs₂.length then do
            let rs ← mergeRegionList? rs₁ rs₂
            let ts ← mergeSymTyList? krate opaqueAdts fuel' ts₁ ts₂
            let trs ← mergeSymTraitRefList? krate opaqueAdts fuel' trs₁ trs₂
            return .traitImpl i₁ rs ts cs₁ trs
          else none
        | .builtinOrAuto t₁ as₁, .builtinOrAuto t₂ as₂ =>
          if t₁ == t₂ then (mergeAssocList? krate opaqueAdts fuel' as₁ as₂).map (.builtinOrAuto t₁ ·) else none
        | .selfId, .selfId => some .selfId
        | _, _ => none
  termination_by fuel

  /-- Merge two `SymTy`s preserving non-erased region annotations and struct/pattern hints
      (`[P2-B112-1]`, `[P3-B116-1]`). -/
  def mergeSymTy? (krate : Crate) (opaqueAdts : List TypeDeclId := []) (fuel : Nat := 32) :
      SymTy → SymTy → Option SymTy
    | t₁, t₂ =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        match t₁, t₂ with
        | .scalar s₁, .scalar s₂ => if s₁ == s₂ then some (.scalar s₁) else none
        | .tuple es₁, .tuple es₂ => (mergeSymTyList? krate opaqueAdts fuel' es₁ es₂).map .tuple
        | .array e₁ l₁, .array e₂ l₂ =>
          if l₁ == l₂ then (mergeSymTy? krate opaqueAdts fuel' e₁ e₂).map (.array · l₁) else none
        | .slice e₁, .slice e₂ => (mergeSymTy? krate opaqueAdts fuel' e₁ e₂).map .slice
        | .adt i₁ rs₁ ts₁ cs₁ trs₁, .adt i₂ rs₂ ts₂ cs₂ trs₂ =>
          if i₁ == i₂ && cs₁ == cs₂ && rs₁.length == rs₂.length then do
            let rs ← mergeRegionList? rs₁ rs₂
            let ts ← mergeSymTyList? krate opaqueAdts fuel' ts₁ ts₂
            let trs ← mergeSymTraitRefList? krate opaqueAdts fuel' trs₁ trs₂
            return .adt i₁ rs ts cs₁ trs
          else none
        | .tuple es₁, adt₂@(.adt tyId rs₂ ts₂ cs₂ trs₂) => do
          let (td, tmpls) ← jcStructFieldTemplates? krate opaqueAdts tyId cs₂
          if rs₂.length != td.generics.numRegions || ts₂.length != td.generics.numTypes ||
             trs₂.length != td.generics.numTraitClauses || tmpls.length != es₁.length then none
          let merged ← mergeSymTyList? krate opaqueAdts fuel' es₁ (tmpls.map (SymTy.substGenerics rs₂ ts₂ trs₂))
          jcLiftTupleToHintAdtAux? krate opaqueAdts fuel' merged (some adt₂)
        | adt₁@(.adt tyId rs₁ ts₁ cs₁ trs₁), .tuple es₂ => do
          let (td, tmpls) ← jcStructFieldTemplates? krate opaqueAdts tyId cs₁
          if rs₁.length != td.generics.numRegions || ts₁.length != td.generics.numTypes ||
             trs₁.length != td.generics.numTraitClauses || tmpls.length != es₂.length then none
          let merged ← mergeSymTyList? krate opaqueAdts fuel' (tmpls.map (SymTy.substGenerics rs₁ ts₁ trs₁)) es₂
          jcLiftTupleToHintAdtAux? krate opaqueAdts fuel' merged (some adt₁)
        | .box e₁, .box e₂ => (mergeSymTy? krate opaqueAdts fuel' e₁ e₂).map .box
        | .ref r₁ e₁ k₁, .ref r₂ e₂ k₂ =>
          if k₁ == k₂ then do
            let r ← mergeRegionVar r₁ r₂
            let e ← mergeSymTy? krate opaqueAdts fuel' e₁ e₂
            return .ref r e k₁
          else none
        | .rawPtr e₁ k₁, .rawPtr e₂ k₂ =>
          if k₁ == k₂ then (mergeSymTy? krate opaqueAdts fuel' e₁ e₂).map (.rawPtr · k₁) else none
        | .pattern b₁ p₁, .pattern b₂ p₂ =>
          if p₁ == p₂ then (mergeSymTy? krate opaqueAdts fuel' b₁ b₂).map (.pattern · p₁) else none
        | .pattern b₁ p₁, o₂ => (mergeSymTy? krate opaqueAdts fuel' b₁ o₂).map (.pattern · p₁)
        | o₁, .pattern b₂ p₂ => (mergeSymTy? krate opaqueAdts fuel' o₁ b₂).map (.pattern · p₂)
        | .fnDef f₁ rs₁, .fnDef f₂ rs₂ =>
          if f₁ == f₂ then (mergeRegionList? rs₁ rs₂).map (.fnDef f₁ ·) else none
        | .fnPtr ins₁ o₁, .fnPtr ins₂ o₂ => do
          let ins ← mergeSymTyList? krate opaqueAdts fuel' ins₁ ins₂
          let o ← mergeSymTy? krate opaqueAdts fuel' o₁ o₂
          return .fnPtr ins o
        | .typeVar v₁, .typeVar v₂ => if v₁ == v₂ then some (.typeVar v₁) else none
        | .traitType tr₁ a₁, .traitType tr₂ a₂ =>
          if a₁ == a₂ then (mergeSymTraitRef? krate opaqueAdts fuel' tr₁ tr₂).map (.traitType · a₁) else none
        | .never, .never => some .never
        | _, _ => none
  termination_by fuel

  private def mergeSymTyList? (krate : Crate) (opaqueAdts : List TypeDeclId) (fuel : Nat) :
      List SymTy → List SymTy → Option (List SymTy)
    | [], [] => some []
    | t₁ :: ts₁, t₂ :: ts₂ =>
      match fuel with
      | 0 => none
      | fuel' + 1 => do
        return (← mergeSymTy? krate opaqueAdts fuel' t₁ t₂) :: (← mergeSymTyList? krate opaqueAdts fuel' ts₁ ts₂)
    | _, _ => none
  termination_by fuel

  private def mergeSymTraitRefList? (krate : Crate) (opaqueAdts : List TypeDeclId) (fuel : Nat) :
      List SymTraitRef → List SymTraitRef → Option (List SymTraitRef)
    | [], [] => some []
    | r₁ :: rs₁, r₂ :: rs₂ =>
      match fuel with
      | 0 => none
      | fuel' + 1 => do
        return (← mergeSymTraitRef? krate opaqueAdts fuel' r₁ r₂) :: (← mergeSymTraitRefList? krate opaqueAdts fuel' rs₁ rs₂)
    | _, _ => none
  termination_by fuel

  private def mergeAssocList? (krate : Crate) (opaqueAdts : List TypeDeclId) (fuel : Nat) :
      List (AssocTypeId × SymTy) → List (AssocTypeId × SymTy) → Option (List (AssocTypeId × SymTy))
    | [], [] => some []
    | (a₁, t₁) :: xs₁, (a₂, t₂) :: xs₂ =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        if a₁ == a₂ then do
          return (a₁, ← mergeSymTy? krate opaqueAdts fuel' t₁ t₂) :: (← mergeAssocList? krate opaqueAdts fuel' xs₁ xs₂)
        else none
    | _, _ => none
  termination_by fuel

  private def jcBindType (krate : Crate) (opaqueAdts : List TypeDeclId) (fuel : Nat)
      (b : PartialAdtBinding) (vid : TypeVarId) (ty : SymTy) : Option PartialAdtBinding :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match b.tys[vid]? with
      | none => some { b with tys := b.tys.insert vid ty }
      | some ty₀ => (mergeSymTy? krate opaqueAdts fuel' ty₀ ty).map fun ty' => { b with tys := b.tys.insert vid ty' }
  termination_by fuel

  private def unifyTemplateTyAux (krate : Crate) (opaqueAdts : List TypeDeclId) (fuel : Nat)
      (tmpl concrete : SymTy) (b : PartialAdtBinding) : Option PartialAdtBinding :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match tmpl, concrete with
      | .typeVar vid, _ => jcBindType krate opaqueAdts fuel' b vid concrete
      | .scalar s₁, .scalar s₂ => if s₁ == s₂ then some b else none
      | .never, .never => some b
      | .box t₁, .box t₂ => unifyTemplateTyAux krate opaqueAdts fuel' t₁ t₂ b
      | .slice t₁, .slice t₂ => unifyTemplateTyAux krate opaqueAdts fuel' t₁ t₂ b
      | .array t₁ l₁, .array t₂ l₂ => if l₁ == l₂ then unifyTemplateTyAux krate opaqueAdts fuel' t₁ t₂ b else none
      | .rawPtr t₁ k₁, .rawPtr t₂ k₂ => if k₁ == k₂ then unifyTemplateTyAux krate opaqueAdts fuel' t₁ t₂ b else none
      | .pattern t₁ p₁, .pattern t₂ p₂ => if p₁ == p₂ then unifyTemplateTyAux krate opaqueAdts fuel' t₁ t₂ b else none
      | .ref r₁ t₁ k₁, .ref r₂ t₂ k₂ =>
        if k₁ == k₂ then (matchTemplateRegion r₁ r₂ b).bind (unifyTemplateTyAux krate opaqueAdts fuel' t₁ t₂) else none
      | .tuple ts₁, .tuple ts₂ => unifyTemplateListAux krate opaqueAdts fuel' ts₁ ts₂ b
      | .adt i₁ rs₁ ts₁ cs₁ _, .adt i₂ rs₂ ts₂ cs₂ _ =>
        if i₁ == i₂ && cs₁ == cs₂ && rs₁.length == rs₂.length && ts₁.length == ts₂.length then
          (unifyTemplateRegionList rs₁ rs₂ b).bind (unifyTemplateListAux krate opaqueAdts fuel' ts₁ ts₂)
        else none
      | _, _ => if tmpl.eqUpToRegions concrete then some b else none
  termination_by fuel

  private def unifyTemplateListAux (krate : Crate) (opaqueAdts : List TypeDeclId) (fuel : Nat) :
      List SymTy → List SymTy → PartialAdtBinding → Option PartialAdtBinding
    | [], [], b => some b
    | t₁ :: ts₁, t₂ :: ts₂, b =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
        (unifyTemplateTyAux krate opaqueAdts fuel' t₁ t₂ b).bind
          (unifyTemplateListAux krate opaqueAdts fuel' ts₁ ts₂)
    | _, _, _ => none
  termination_by fuel

  private def jcLiftTupleToHintAdtAux? (krate : Crate) (opaqueAdts : List TypeDeclId) (fuel : Nat)
      (infTys : List SymTy) (tyHint? : Option SymTy) : Option SymTy :=
    match fuel with
    | 0 => none
    | fuel' + 1 => do
      match tyHint?.map SymTy.stripPatterns with
      | some (adtHint@(.adt tyId _ _ cs _)) =>
        let (td, tmpls) ← jcStructFieldTemplates? krate opaqueAdts tyId cs
        if tmpls.length != infTys.length then none
        let b ← unifyTemplateListAux krate opaqueAdts fuel' tmpls infTys {}
        finalizeAdtTy? td tyId b (some adtHint)
      | _ => none
  termination_by fuel
end

private def PartialAdtBinding.bindType (krate : Crate) (opaqueAdts : List TypeDeclId)
    (b : PartialAdtBinding) (vid : TypeVarId) (ty : SymTy) : Option PartialAdtBinding :=
  jcBindType krate opaqueAdts 32 b vid ty

/-- Unify a generic field template `tmpl` (with `.typeVar` / `.free` parameters) against a
    concrete `SymTy` to extract `PartialAdtBinding`. -/
def unifyTemplateTy (krate : Crate) (opaqueAdts : List TypeDeclId)
    (tmpl concrete : SymTy) (b : PartialAdtBinding) : Option PartialAdtBinding :=
  unifyTemplateTyAux krate opaqueAdts 32 tmpl concrete b

/-- Merge two `PartialAdtBinding`s across two branches. -/
def mergeAdtBindings? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (b₁ b₂ : PartialAdtBinding) : Option PartialAdtBinding := do
  let mut acc := b₁
  for (id, r) in b₂.regs.toList do
    acc ← acc.bindRegion id r
  for (vid, ty) in b₂.tys.toList do
    acc ← acc.bindType krate opaqueAdts vid ty
  return acc

private def unifyFieldPairs? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (ts is' : List SymTy) (acc : PartialAdtBinding) : Option PartialAdtBinding :=
  unifyTemplateListAux krate opaqueAdts 32 ts is' acc

private def jcTupleFieldHints (krate : Crate) (opaqueAdts : List TypeDeclId)
    (tyHint? : Option SymTy) : List SymTy :=
  match tyHint?.map SymTy.stripPatterns with
  | some (.tuple ts) => ts
  | some (.adt tyId rs ts cs trs) =>
    match jcStructFieldTemplates? krate opaqueAdts tyId cs with
    | some (td, tmpls) =>
      if rs.length == td.generics.numRegions && ts.length == td.generics.numTypes &&
         trs.length == td.generics.numTraitClauses then
        tmpls.map (SymTy.substGenerics rs ts trs)
      else []
    | none => []
  | _ => []

private def jcLiftTupleToHintAdt? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (infTys : List SymTy) (tyHint? : Option SymTy) : Option SymTy :=
  jcLiftTupleToHintAdtAux? krate opaqueAdts 32 infTys tyHint?

private def jcRewrapPatternsFromHint : SymTy → SymTy → SymTy
  | .pattern base pat, res =>
    if res.eqUpToErasedRegions (.pattern base pat) then res
    else .pattern (jcRewrapPatternsFromHint base res) pat
  | _, res => res

private def jcCanEvalAtPattern : SymVal → Bool
  | .sym _ _ | .symB _ _ | .loanShr _ _ => false
  | _ => true

private def jcApplyPatternHint (krate : Crate) (opaqueAdts : List TypeDeclId)
    (v : SymVal) (tyHint? : Option SymTy) (res : SymTy) : SymTy :=
  match tyHint? with
  | some (h@(.pattern _ _)) =>
    if jcCanEvalAtPattern v then
      let cand := jcRewrapPatternsFromHint h res
      if cand.eqUpToErasedRegions h && valMatchesErasedTy krate opaqueAdts v cand then cand
      else res
    else res
  | _ => res

private def jcApplyPatternHint2 (krate : Crate) (opaqueAdts : List TypeDeclId)
    (v₁ v₂ : SymVal) (tyHint? : Option SymTy) (res : SymTy) : SymTy :=
  match tyHint? with
  | some (h@(.pattern _ _)) =>
    if jcCanEvalAtPattern v₁ && jcCanEvalAtPattern v₂ then
      let cand := jcRewrapPatternsFromHint h res
      if cand.eqUpToErasedRegions h &&
         valMatchesErasedTy krate opaqueAdts v₁ cand &&
         valMatchesErasedTy krate opaqueAdts v₂ cand then cand
      else res
    else res
  | _ => res

mutual
  /-- Infer a region-preserving `SymTy` for `v` in state `Ω` using `State.inferLoanRegion?` BFS
      on borrow leaves and `krate.typeDecls` / `tyHint?` on struct & enum ADTs (`[P2-B112-1]`). -/
  def inferValSymTy? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
      (Ω : SymState) (v : SymVal) (tyHint? : Option SymTy := none) : Option SymTy :=
    let strippedHint? := tyHint?.map SymTy.stripPatterns
    let raw? : Option SymTy :=
      match v with
      | .bool _ => some (.scalar .Bool)
      | .int it _ => some (.scalar (.Integer it))
      | .char _ => some (.scalar .Char)
      | .fnDef fp => some (.fnDef fp [])
      | .boxDerefPtr _ innerTy => some (.rawPtr innerTy .Mut)
      | .bot ty | .loanMut _ ty | .sym _ ty | .symB _ ty | .ignored ty => some ty
      | .borrowMut ℓ inner => do
        let hintInner? := match strippedHint? with
          | some (.ref _ t .Mut) | some (.rawPtr t .Mut) => some t
          | _ => none
        let innerTy ← inferValSymTy? krate opaqueAdts Ω inner hintInner?
        let hintReg := match strippedHint? with | some (.ref r _ .Mut) => r | _ => .erased
        let r := (inferLoanRegion? Ω ℓ).getD hintReg
        return .ref r innerTy .Mut
      | .loanShr _ snap => inferValSymTy? krate opaqueAdts Ω snap tyHint?
      | .borrowShr ℓ ty =>
        let hintReg := match strippedHint? with | some (.ref r _ .Shared) => r | _ => .erased
        let r := (inferLoanRegion? Ω ℓ).getD hintReg
        some (.ref r ty .Shared)
      | .borrowRes ℓ ty =>
        let hintReg := match strippedHint? with | some (.ref r _ .Mut) => r | _ => .erased
        let r := (inferLoanRegion? Ω ℓ).getD hintReg
        some (.ref r ty .Mut)
      | .borrowFake ty => some (.ref .erased ty .Shared)
      | .box inner =>
        let hintInner? := match strippedHint? with | some (.box t) => some t | _ => none
        (inferValSymTy? krate opaqueAdts Ω inner hintInner?).map .box
      | .array elemTy es => some (.array elemTy es.length)
      | .slice elemTy _ => some (.slice elemTy)
      | .tuple fs =>
        let hintElems := jcTupleFieldHints krate opaqueAdts tyHint?
        (inferValSymTyList? krate opaqueAdts Ω fs hintElems).map fun infTys =>
          (jcLiftTupleToHintAdt? krate opaqueAdts infTys tyHint?).getD (.tuple infTys)
      | .variant tyId vid _ fs =>
        if opaqueAdts.contains tyId then none
        else match (krate.typeDecls[tyId]?).join with
        | none => none
        | some td =>
          if jcIsOpaqueOrPackedAdt td then none
          else match td.kind with
          | .Enum variants =>
            match variants[vid]? with
            | none => none
            | some vd =>
              let constArgs := match strippedHint? with
                | some (.adt id' _ _ cs _) =>
                  if id' == tyId && cs.length == td.generics.numConsts then cs else []
                | _ => []
              if constArgs.length != td.generics.numConsts then none
              else
                match SymTy.ofLLBCTyList? krate 16
                  (vd.fields.map (jcSubstLLBCConsts constArgs ∘ FieldDecl.ty)) 0 with
                | none => none
                | some tmpls =>
                  if tmpls.length != fs.length then none
                  else
                    let hintArgs := match strippedHint? with
                      | some (.adt id' rs ts _ trs) =>
                        if id' == tyId then tmpls.map (SymTy.substGenerics rs ts trs) else []
                      | _ => []
                    match inferValSymTyList? krate opaqueAdts Ω fs hintArgs with
                    | none => none
                    | some infTys =>
                      (unifyFieldPairs? krate opaqueAdts tmpls infTys {}).bind (finalizeAdtTy? td tyId · strippedHint?)
          | _ => none
    raw?.map (jcApplyPatternHint krate opaqueAdts v tyHint?)
  termination_by sizeOf v

  private def inferValSymTyList? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
      (Ω : SymState) (fs : List SymVal) (hints : List SymTy) : Option (List SymTy) :=
    match fs with
    | [] => some []
    | f :: rest => do
      let t ← inferValSymTy? krate opaqueAdts Ω f hints.head?
      let ts ← inferValSymTyList? krate opaqueAdts Ω rest (hints.drop 1)
      return t :: ts
  termination_by sizeOf fs
end

private def inferBranchVariantBinding? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (tyId : TypeDeclId) (vid : VariantId) (fs : List SymVal)
    (tyHint? : Option SymTy := none) : Option PartialAdtBinding := do
  if opaqueAdts.contains tyId then none
  let td ← (krate.typeDecls[tyId]?).join
  if jcIsOpaqueOrPackedAdt td then none
  match td.kind with
  | .Enum variants =>
    let vd ← variants[vid]?
    let constArgs := match tyHint? with
      | some (.adt id' _ _ cs _) =>
        if id' == tyId && cs.length == td.generics.numConsts then cs else []
      | _ => []
    if constArgs.length != td.generics.numConsts then none
    let tmpls ← SymTy.ofLLBCTyList? krate 16
      (vd.fields.map (jcSubstLLBCConsts constArgs ∘ FieldDecl.ty)) 0
    if tmpls.length != fs.length then none
    else
      let hintArgs := match tyHint? with
        | some (.adt id' rs ts _ trs) =>
          if id' == tyId then tmpls.map (SymTy.substGenerics rs ts trs) else []
        | _ => []
      let rec go (ts : List SymTy) (vs : List SymVal) (hs : List SymTy) (acc : PartialAdtBinding) :
          Option PartialAdtBinding :=
        match ts, vs with
        | [], [] => some acc
        | tmpl :: ts', f :: vs' =>
          match inferValSymTy? krate opaqueAdts Ω f hs.head? with
          | some infTy =>
            (unifyTemplateTy krate opaqueAdts tmpl infTy acc).bind (go ts' vs' (hs.drop 1))
          | none =>
            match tmpl with
            | .typeVar _ => go ts' vs' (hs.drop 1) acc
            | _ => none
        | _, _ => none
      go tmpls fs hintArgs {}
  | _ => none

/-- **`[AU-2]` Region-Preserving Enum/ADT Type Recovery (`inferJoinSymBTy`, §4.3 item 3.3)**:
    Infers the exact region-annotated `SymTy` when joining two (possibly heterogeneous) values
    `v₁` in `Ω₁` and `v₂` in `Ω₂`, preserving `.symB` annotations and recovering active loan
    regions via `State.inferLoanRegion?` across both branches. -/
def inferJoinSymBTy (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω₁ Ω₂ : SymState) (v₁ v₂ : SymVal)
    (tyHint? : Option SymTy := none) (fuel : Nat := 16) : Option SymTy :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let effHint? := tyHint?.orElse fun _ =>
      match v₁.ty?, v₂.ty? with
      | some (t@(.adt ..)), _ | _, some (t@(.adt ..))
      | some (t@(.pattern ..)), _ | _, some (t@(.pattern ..)) => some t
      | _, _ => none
    let strippedHint? := effHint?.map SymTy.stripPatterns
    let raw? : Option SymTy :=
      match v₁, v₂ with
      | .symB _ τ₁, .symB _ τ₂ => if τ₁ == τ₂ then some τ₁ else none
      | .symB _ τ₁, _ =>
        if valMatchesErasedTy krate opaqueAdts v₂ τ₁ then some τ₁ else none
      | _, .symB _ τ₂ =>
        if valMatchesErasedTy krate opaqueAdts v₁ τ₂ then some τ₂ else none
      | .loanShr _ w₁, .loanShr _ w₂ => inferJoinSymBTy krate opaqueAdts Ω₁ Ω₂ w₁ w₂ effHint? fuel'
      | .loanShr _ w₁, _ => inferJoinSymBTy krate opaqueAdts Ω₁ Ω₂ w₁ v₂ effHint? fuel'
      | _, .loanShr _ w₂ => inferJoinSymBTy krate opaqueAdts Ω₁ Ω₂ v₁ w₂ effHint? fuel'
      | .variant tyId₁ vid₁ _ fs₁, .variant tyId₂ vid₂ _ fs₂ =>
        if tyId₁ != tyId₂ then none
        else do
          let td ← (krate.typeDecls[tyId₁]?).join
          let b₁ ← inferBranchVariantBinding? krate opaqueAdts Ω₁ tyId₁ vid₁ fs₁ strippedHint?
          let b₂ ← inferBranchVariantBinding? krate opaqueAdts Ω₂ tyId₂ vid₂ fs₂ strippedHint?
          let b ← mergeAdtBindings? krate opaqueAdts b₁ b₂
          finalizeAdtTy? td tyId₁ b strippedHint?
      | .tuple fs₁, .tuple fs₂ =>
        if fs₁.length != fs₂.length then none
        else
          let hints := jcTupleFieldHints krate opaqueAdts effHint?
          let rec go : List SymVal → List SymVal → List SymTy → Option (List SymTy)
            | [], [], _ => some []
            | a :: as', b :: bs', hs => do
              let t ← inferJoinSymBTy krate opaqueAdts Ω₁ Ω₂ a b hs.head? fuel'
              let ts ← go as' bs' (hs.drop 1)
              return t :: ts
            | _, _, _ => none
          (go fs₁ fs₂ hints).map fun infTys =>
            (jcLiftTupleToHintAdt? krate opaqueAdts infTys effHint?).getD (.tuple infTys)
      | .box w₁, .box w₂ =>
        let hint? := match strippedHint? with | some (.box t) => some t | _ => none
        (inferJoinSymBTy krate opaqueAdts Ω₁ Ω₂ w₁ w₂ hint? fuel').map .box
      | .borrowMut ℓ₁ w₁, .borrowMut ℓ₂ w₂ => do
        let hintInner? := match strippedHint? with
          | some (.ref _ t .Mut) | some (.rawPtr t .Mut) => some t
          | _ => none
        let hintReg := match strippedHint? with | some (.ref r _ .Mut) => r | _ => .erased
        let r := ((inferLoanRegion? Ω₁ ℓ₁).orElse (fun _ => inferLoanRegion? Ω₂ ℓ₂)).getD hintReg
        let innerTy ← inferJoinSymBTy krate opaqueAdts Ω₁ Ω₂ w₁ w₂ hintInner? fuel'
        return .ref r innerTy .Mut
      | .borrowShr ℓ₁ tb₁, .borrowShr ℓ₂ tb₂ => do
        let hintReg := match strippedHint? with | some (.ref r _ .Shared) => r | _ => .erased
        let r := ((inferLoanRegion? Ω₁ ℓ₁).orElse (fun _ => inferLoanRegion? Ω₂ ℓ₂)).getD hintReg
        let tb ← mergeSymTy? krate opaqueAdts 32 tb₁ tb₂
        return .ref r tb .Shared
      | .borrowRes ℓ₁ tb₁, .borrowRes ℓ₂ tb₂ => do
        let hintReg := match strippedHint? with | some (.ref r _ .Mut) => r | _ => .erased
        let r := ((inferLoanRegion? Ω₁ ℓ₁).orElse (fun _ => inferLoanRegion? Ω₂ ℓ₂)).getD hintReg
        let tb ← mergeSymTy? krate opaqueAdts 32 tb₁ tb₂
        return .ref r tb .Mut
      | _, _ =>
        match inferValSymTy? krate opaqueAdts Ω₁ v₁ effHint?,
              inferValSymTy? krate opaqueAdts Ω₂ v₂ effHint? with
        | some t₁, some t₂ => mergeSymTy? krate opaqueAdts 32 t₁ t₂
        | some t₁, none => if valMatchesErasedTy krate opaqueAdts v₂ t₁ then some t₁ else none
        | none, some t₂ => if valMatchesErasedTy krate opaqueAdts v₁ t₂ then some t₂ else none
        | none, none => none
    raw?.map (jcApplyPatternHint2 krate opaqueAdts v₁ v₂ effHint?)

end TypeRecovery

/-! ## Section 3: Pre-Join State Normalization (`prepareJoinStates?`) -/

section PreNormalize

private def normalizeAnonsToAbs? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (sup : FreshSupply) (Ω : SymState)
    (tr : List StateRelStep) : Option (SymState × List StateRelStep × FreshSupply) :=
  match applyStepsAcc? krate opaqueAdts Ω tr [.eraseAllAnons] with
  | none => none
  | some (Ω₁, tr₁) =>
    let rec go (cur : SymState) (trace : List StateRelStep) (s : FreshSupply) :
        List (LLBC.Unnamed × SymVal) → Option (SymState × List StateRelStep × FreshSupply)
      | [] => some (cur, trace, s)
      | (u, _) :: rest =>
        let (aid, s') := s.allocAbs
        match applyStepsAcc? krate opaqueAdts cur trace [.anonToAbs u aid []] with
        | some (cur', trace') => go cur' trace' s' rest
        | none => none
    go Ω₁ tr₁ sup Ω₁.anons.toList

private def pushMissingEmptyAbs? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (other : SymState) :
    SymState → List StateRelStep → List RegionAbs → Option (SymState × List StateRelStep)
  | cur, trace, [] => some (cur, trace)
  | cur, trace, A :: rest =>
    if !cur.hasAbsId A.id then
      if A.parents.isEmpty && A.canEnd then
        match applyStepsAcc? krate opaqueAdts cur trace [.pushEmptyAbs A.id A.regions] with
        | some (cur', trace') => pushMissingEmptyAbs? krate opaqueAdts other cur' trace' rest
        | none => none
      else none
    else pushMissingEmptyAbs? krate opaqueAdts other cur trace rest

private def buildInitMarkedAbs? (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    SymState → SymState → List StateRelStep → List StateRelStep → FreshSupply →
    List MarkedRegionAbs → List RegionAbs →
    Option (SymState × SymState × List MarkedRegionAbs × List StateRelStep × List StateRelStep × FreshSupply)
  | cur₁, cur₂, trace₁, trace₂, sup, acc, [] =>
    some (cur₁, cur₂, acc, trace₁, trace₂, sup)
  | cur₁, cur₂, trace₁, trace₂, sup, acc, A :: rest =>
    match cur₂.findAbs? A.id with
    | none => none
    | some B =>
      if A.parents != B.parents || A.canEnd != B.canEnd then none
      else if A.regions == B.regions then
        if A == B then
          buildInitMarkedAbs? krate opaqueAdts cur₁ cur₂ trace₁ trace₂ sup (acc ++ [unmarkAbs A]) rest
        else if B.entries.isEmpty then
          buildInitMarkedAbs? krate opaqueAdts cur₁ cur₂ trace₁ trace₂ sup (acc ++ [markAbs .left A]) rest
        else if A.entries.isEmpty then
          buildInitMarkedAbs? krate opaqueAdts cur₁ cur₂ trace₁ trace₂ sup (acc ++ [markAbs .right B]) rest
        else
          let (newId, sup') := sup.allocAbs
          if B.canEnd && B.parents.isEmpty && cur₂.abs.all (fun C => !C.parents.contains B.id) then
            match applyStepsAcc? krate opaqueAdts cur₂ trace₂
                    [.pushEmptyAbs newId B.regions, .mergeAbs newId B.id newId, .pushEmptyAbs B.id B.regions],
                  applyStepsAcc? krate opaqueAdts cur₁ trace₁ [.pushEmptyAbs newId B.regions] with
            | some (cur₂', trace₂'), some (cur₁', trace₁') =>
              buildInitMarkedAbs? krate opaqueAdts cur₁' cur₂' trace₁' trace₂' sup'
                (acc ++ [markAbs .left A, markAbs .right { B with id := newId }]) rest
            | _, _ => none
          else
            let mA : MarkedRegionAbs :=
              { id := A.id, regions := A.regions, parents := A.parents
                entries := A.entries.map (fun e => { mark := some .left, entry := e }) ++
                           B.entries.map (fun e => { mark := some .right, entry := e })
                canEnd := A.canEnd }
            buildInitMarkedAbs? krate opaqueAdts cur₁ cur₂ trace₁ trace₂ sup (acc ++ [mA]) rest
      else
        -- Same `id` with differing `regions`: separate `B` onto a fresh `newId` when acyclic.
        let (newId, sup') := sup.allocAbs
        if A.canEnd && B.canEnd && A.parents.isEmpty && B.parents.isEmpty && cur₂.abs.all (fun C => !C.parents.contains B.id) then
          match applyStepsAcc? krate opaqueAdts cur₂ trace₂
                  [.pushEmptyAbs newId B.regions, .mergeAbs newId B.id newId, .pushEmptyAbs A.id A.regions],
                applyStepsAcc? krate opaqueAdts cur₁ trace₁ [.pushEmptyAbs newId B.regions] with
          | some (cur₂', trace₂'), some (cur₁', trace₁') =>
            buildInitMarkedAbs? krate opaqueAdts cur₁' cur₂' trace₁' trace₂' sup'
              (acc ++ [markAbs .left A, markAbs .right { B with id := newId }]) rest
          | _, _ => none
        else none

/-- Align `Ω₁.abs` and `Ω₂.abs` so every `abs` ID on one side exists on the other (pushing
    empty abstractions where needed), and build the initial `MarkedSymState.abs`. -/
def prepareJoinStates? (krate : Crate) (opaqueAdts : List TypeDeclId := []) (Ω₁ Ω₂ : SymState) :
    Option (SymState × SymState × List MarkedRegionAbs ×
      List StateRelStep × List StateRelStep × FreshSupply) := do
  if Ω₁.staticLoans.toList != Ω₂.staticLoans.toList then none
  else
    let sup0 := FreshSupply.ofPair Ω₁ Ω₂
    let (Ω₁a, tr₁a, sup1) ← normalizeAnonsToAbs? krate opaqueAdts sup0 Ω₁ []
    let (Ω₂a, tr₂a, sup2) ← normalizeAnonsToAbs? krate opaqueAdts sup1 Ω₂ []
    let (cur₂, trace₂) ← pushMissingEmptyAbs? krate opaqueAdts Ω₁a Ω₂a tr₂a Ω₁a.abs
    let (cur₁, trace₁) ← pushMissingEmptyAbs? krate opaqueAdts Ω₂a Ω₁a tr₁a Ω₂a.abs
    buildInitMarkedAbs? krate opaqueAdts cur₁ cur₂ trace₁ trace₂ sup2 [] cur₁.abs

end PreNormalize

/-! ## Section 4: Structural Value & Local-Environment Join (`joinVal?`, `joinLocals?`) -/

section ValueAndEnvJoin

/-- `[AU-2]` Check whether shared borrow `.borrowShr ℓ tb` can stay untouched across both branches:
    either both loans are outside `abs` (or static), or both are `insideAbs` with compatible payloads. -/
def canKeepSharedBorrowIdentical (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω₁ Ω₂ : SymState) (ℓ₁ ℓ₂ : LLBC.Loan) (tb₁ tb₂ : SymTy) : Bool :=
  if !(ℓ₁ == ℓ₂ && tb₁.eqUpToRegions tb₂) then false
  else
    match findLoanShr? Ω₁ ℓ₁, findLoanShr? Ω₂ ℓ₂ with
    | some (.symHole _), some (.symHole _) => tb₁ == tb₂
    | some (.staticLoan _ _ _), some (.staticLoan _ _ _) => tb₁ == tb₂
    | some (t₁@(.absHole _ _ _)), some (t₂@(.absHole _ _ _)) =>
      match t₁.read? Ω₁, t₂.read? Ω₂ with
      | some (.loanShr ℓ₁' w₁), some (.loanShr ℓ₂' w₂) =>
        ℓ₁' == ℓ₁ && ℓ₂' == ℓ₂ && tb₁ == tb₂ &&
        (w₁ == w₂ || (w₁.isPlain && w₂.isPlain &&
          valMatchesErasedTy krate opaqueAdts w₁ tb₁ &&
          valMatchesErasedTy krate opaqueAdts w₂ tb₂))
      | _, _ => false
    | _, _ => false

private def joinValSymBFallback? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (sup : FreshSupply) (Ω₁ Ω₂ : SymState)
    (h₁ h₂ : SymHole) (v₁ v₂ : SymVal) (tyHint? : Option SymTy) :
    Option (SymVal × List MarkedRegionAbs × List StateRelStep × List StateRelStep × FreshSupply) :=
  if h₁.insideBorrowMut || h₁.insideLoanShr || h₂.insideBorrowMut || h₂.insideLoanShr then none
  else
    match inferJoinSymBTy krate opaqueAdts Ω₁ Ω₂ v₁ v₂ tyHint? with
    | none => none
    | some τ =>
      if !τ.hasBorrows || τ.projRegions.isEmpty || !τ.flatMut then none
      else
        let ok₁ := v₁.isSymB || (v₁.hasNoLoans && v₁.hasNoSymB && v₁.mutBorrowPayloadsPlain && v₁.canMove &&
          valMatchesErasedTy krate opaqueAdts v₁ τ)
        let ok₂ := v₂.isSymB || (v₂.hasNoLoans && v₂.hasNoSymB && v₂.mutBorrowPayloadsPlain && v₂.canMove &&
          valMatchesErasedTy krate opaqueAdts v₂ τ)
        if !ok₁ || !ok₂ then none
        else
          let (σ_j, sup1) := sup.allocSym
          let (aid_j, sup2) := sup1.allocAbs
          let side1? : Option (List AbsProjEntry × List StateRelStep × AbsId) :=
            match v₁ with
            | .symB σ₁ τ₁ =>
              if τ₁ == τ then
                (toAbs? krate opaqueAdts (aid_j + 1) [] v₁ (some τ)).map fun (As₁, nextA) =>
                  (As₁.flatMap RegionAbs.entries, [.substSymB σ_j σ₁], nextA)
              else none
            | _ =>
              (toAbs? krate opaqueAdts (aid_j + 1) [] v₁ (some τ)).map fun (As₁, nextA) =>
                (As₁.flatMap RegionAbs.entries, [.valToSymB h₁ σ_j τ aid_j []], nextA)
          let side2? : Option (List AbsProjEntry × List StateRelStep × AbsId) :=
            match v₂ with
            | .symB σ₂ τ₂ =>
              if τ₂ == τ then
                (toAbs? krate opaqueAdts (aid_j + 1) [] v₂ (some τ)).map fun (As₂, nextA) =>
                  (As₂.flatMap RegionAbs.entries, [.substSymB σ_j σ₂], nextA)
              else none
            | _ =>
              (toAbs? krate opaqueAdts (aid_j + 1) [] v₂ (some τ)).map fun (As₂, nextA) =>
                (As₂.flatMap RegionAbs.entries, [.valToSymB h₂ σ_j τ aid_j []], nextA)
          match side1?, side2? with
          | some (es₁, tr₁, nextA₁), some (es₂, tr₂, nextA₂) =>
            let mA : MarkedRegionAbs :=
              { id := aid_j, regions := []
                entries := es₁.map (fun e => { mark := some .left, entry := e }) ++
                           es₂.map (fun e => { mark := some .right, entry := e }) ++
                           τ.projRegions.map (fun r => { mark := none, entry := .projLoans σ_j τ [r] }) }
            some (.symB σ_j τ, [mA], tr₁, tr₂,
              { sup2 with nextAbs := max sup2.nextAbs (max nextA₁ nextA₂) })
          | _, _ => none

private def joinValLeafStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (sup : FreshSupply) (Ω₁ Ω₂ : SymState)
    (h₁ h₂ : SymHole) (v₁ v₂ : SymVal) (tyHint? : Option SymTy) :
    Option (SymVal × List MarkedRegionAbs × List StateRelStep × List StateRelStep × FreshSupply) :=
  if v₁ == v₂ && (v₁.isPlain || v₁.isSymB) then
    some (v₁, [], [], [], sup)
  else match v₁, v₂ with
  | .bot τ₁, .bot τ₂ =>
    if τ₁ == τ₂ then some (.bot τ₁, [], [], [], sup)
    else if τ₁.eqUpToErasedRegions τ₂ && !h₂.insideBorrowMut && !h₂.insideLoanShr then
      some (.bot τ₁, [], [], [.weakenToBot h₂ τ₁], sup)
    else none
  | .bot τ₀, _ =>
    if !h₂.insideBorrowMut && !h₂.insideLoanShr && !v₂.hasOuterLoan && !v₂.isBot &&
       valMatchesErasedTy krate opaqueAdts v₂ τ₀ then
      let aidBase := sup.nextAbs
      match toAbs? krate opaqueAdts aidBase [] v₂ (some τ₀) with
      | some (As, nextAid) =>
        if As.all (fun A => !Ω₁.hasAbsId A.id && !Ω₂.hasAbsId A.id) then
          some (.bot τ₀, As.map (markAbs .right), [], [.borToAbs h₂ aidBase [] τ₀],
            { sup with nextAbs := max sup.nextAbs nextAid })
        else none
      | none => none
    else none
  | _, .bot τ₁ =>
    if !h₁.insideBorrowMut && !h₁.insideLoanShr && !v₁.hasOuterLoan && !v₁.isBot &&
       valMatchesErasedTy krate opaqueAdts v₁ τ₁ then
      let aidBase := sup.nextAbs
      match toAbs? krate opaqueAdts aidBase [] v₁ (some τ₁) with
      | some (As, nextAid) =>
        if As.all (fun A => !Ω₁.hasAbsId A.id && !Ω₂.hasAbsId A.id) then
          some (.bot τ₁, As.map (markAbs .left), [.borToAbs h₁ aidBase [] τ₁], [],
            { sup with nextAbs := max sup.nextAbs nextAid })
        else none
      | none => none
    else none
  | _, _ =>
    if v₁.isPlain && v₂.isPlain && v₁.hasNoLoansOrBorrows && v₂.hasNoLoansOrBorrows then
      match inferJoinSymBTy krate opaqueAdts Ω₁ Ω₂ v₁ v₂ tyHint? with
      | some τ =>
        if !τ.hasBorrows &&
           (!h₁.insideLoanShr || (match v₁, τ with | .sym _ _, .slice _ => false | .sym _ ty₁, _ => ty₁ == τ | _, _ => false)) &&
           (!h₂.insideLoanShr || (match v₂, τ with | .sym _ _, .slice _ => false | .sym _ ty₂, _ => ty₂ == τ | _, _ => false)) &&
           valMatchesErasedTy krate opaqueAdts v₁ τ &&
           valMatchesErasedTy krate opaqueAdts v₂ τ then
          let (σ_j, sup') := sup.allocSym
          some (.sym σ_j τ, [], [.valToSym h₁ σ_j τ], [.valToSym h₂ σ_j τ], sup')
        else none
      | none => none
    else
      match v₁, v₂ with
      | .borrowShr ℓ₁ tb₁, .borrowShr ℓ₂ tb₂ =>
        if canKeepSharedBorrowIdentical krate opaqueAdts Ω₁ Ω₂ ℓ₁ ℓ₂ tb₁ tb₂ then
          some (.borrowShr ℓ₁ tb₁, [], [], [], sup)
        else none
      | .loanMut ℓ₁ τ₁, .loanMut ℓ₂ τ₂ =>
        if ℓ₁ == ℓ₂ && τ₁ == τ₂ then some (.loanMut ℓ₁ τ₁, [], [], [], sup)
        else if τ₁ == τ₂ && h₁.hasPhysicalPlace && h₂.hasPhysicalPlace &&
                !h₁.insideLoanShr && !h₂.insideLoanShr &&
                (!τ₁.hasBorrows || τ₁.nestedMutShapeOk) then
          let (ℓ_j, sup1) := sup.allocLoan
          let (aid, sup2) := sup1.allocAbs
          let mA : MarkedRegionAbs :=
            { id := aid, regions := []
              entries := [ { mark := none, entry := .borrowMut ℓ_j (.ignored τ₁) }
                         , { mark := some .left, entry := .loanMut ℓ₁ τ₁ }
                         , { mark := some .right, entry := .loanMut ℓ₂ τ₁ } ] }
          some (.loanMut ℓ_j τ₁, [mA],
            [.reborrowMutLoanAbs h₁ ℓ_j aid []], [.reborrowMutLoanAbs h₂ ℓ_j aid []], sup2)
        else none
      | .loanMut ℓ₀ τ₀, _ =>
        if v₂.hasNoLoansOrBorrows && !v₂.isBot && v₂.isPlain &&
           h₁.hasPhysicalPlace && h₂.hasPhysicalPlace &&
           !h₁.insideLoanShr && !h₂.insideLoanShr &&
           !τ₀.hasBorrows && valMatchesErasedTy krate opaqueAdts v₂ τ₀ then
          let (ℓ_j, sup1) := sup.allocLoan
          let (aid, sup2) := sup1.allocAbs
          let mA : MarkedRegionAbs :=
            { id := aid, regions := []
              entries := [ { mark := none, entry := .borrowMut ℓ_j (.ignored τ₀) }
                         , { mark := some .left, entry := .loanMut ℓ₀ τ₀ } ] }
          some (.loanMut ℓ_j τ₀, [mA],
            [.reborrowMutLoanAbs h₁ ℓ_j aid []], [.freshMutLoanAbs h₂ ℓ_j aid [] (some τ₀)], sup2)
        else none
      | _, .loanMut ℓ₀ τ₀ =>
        if v₁.hasNoLoansOrBorrows && !v₁.isBot && v₁.isPlain &&
           h₁.hasPhysicalPlace && h₂.hasPhysicalPlace &&
           !h₁.insideLoanShr && !h₂.insideLoanShr &&
           !τ₀.hasBorrows && valMatchesErasedTy krate opaqueAdts v₁ τ₀ then
          let (ℓ_j, sup1) := sup.allocLoan
          let (aid, sup2) := sup1.allocAbs
          let mA : MarkedRegionAbs :=
            { id := aid, regions := []
              entries := [ { mark := none, entry := .borrowMut ℓ_j (.ignored τ₀) }
                         , { mark := some .right, entry := .loanMut ℓ₀ τ₀ } ] }
          some (.loanMut ℓ_j τ₀, [mA],
            [.freshMutLoanAbs h₁ ℓ_j aid [] (some τ₀)], [.reborrowMutLoanAbs h₂ ℓ_j aid []], sup2)
        else none
      | .loanShr ℓ₁ w₁, .loanShr ℓ₂ w₂ =>
        if ℓ₁ == ℓ₂ then
          if w₁ == w₂ then some (.loanShr ℓ₁ w₁, [], [], [], sup)
          else if w₁.isPlain && w₂.isPlain && w₁.hasNoLoansOrBorrows && w₂.hasNoLoansOrBorrows then
            match inferJoinSymBTy krate opaqueAdts Ω₁ Ω₂ w₁ w₂ tyHint? with
            | some τ =>
              if !τ.hasBorrows &&
                 (match w₁, w₂, τ with
                  | _, _, .slice _ => false
                  | .sym _ ty₁, .sym _ ty₂, _ => ty₁ == τ && ty₂ == τ
                  | _, _, _ => false) &&
                 valMatchesErasedTy krate opaqueAdts w₁ τ &&
                 valMatchesErasedTy krate opaqueAdts w₂ τ then
                let (σ_j, sup') := sup.allocSym
                some (.loanShr ℓ₁ (.sym σ_j τ), [],
                  [.valToSym (h₁.comp (.loanShr ℓ₁ .hole)) σ_j τ],
                  [.valToSym (h₂.comp (.loanShr ℓ₂ .hole)) σ_j τ], sup')
              else none
            | none => none
          else none
        else none
      | .loanShr ℓ₀ w₀, _ =>
        if h₁.hasPhysicalPlace && h₂.isLocal && h₂.ctx.hasNoSlice &&
           !v₂.isLoanShr && !v₂.isBot && !v₂.hasLoans && v₂.isPlain &&
           v₂.srHasNoBot && !v₂.hasResBorrow && !v₂.hasIgnored && v₂.hasNoSymB &&
           !h₁.insideLoanShr && !h₂.insideLoanShr && !Ω₂.hasLoan ℓ₀ &&
           w₀.isPlain && w₀.hasNoLoansOrBorrows then
          if w₀ == v₂ then
            some (.loanShr ℓ₀ w₀, [], [], [.freshSharedLoan h₂ ℓ₀], sup)
          else
            match inferJoinSymBTy krate opaqueAdts Ω₁ Ω₂ w₀ v₂ tyHint? with
            | some τ =>
              if !τ.hasBorrows &&
                 (match w₀, τ with | _, .slice _ => false | .sym _ ty₀, _ => ty₀ == τ | _, _ => false) &&
                 valMatchesErasedTy krate opaqueAdts w₀ τ &&
                 valMatchesErasedTy krate opaqueAdts v₂ τ then
                let (σ_j, sup') := sup.allocSym
                some (.loanShr ℓ₀ (.sym σ_j τ), [],
                  [.valToSym (h₁.comp (.loanShr ℓ₀ .hole)) σ_j τ],
                  [.valToSym h₂ σ_j τ, .freshSharedLoan h₂ ℓ₀], sup')
              else none
            | none => none
        else none
      | _, .loanShr ℓ₀ w₀ =>
        if h₁.isLocal && h₁.ctx.hasNoSlice && h₂.hasPhysicalPlace &&
           !v₁.isLoanShr && !v₁.isBot && !v₁.hasLoans && v₁.isPlain &&
           v₁.srHasNoBot && !v₁.hasResBorrow && !v₁.hasIgnored && v₁.hasNoSymB &&
           !h₁.insideLoanShr && !h₂.insideLoanShr && !Ω₁.hasLoan ℓ₀ &&
           w₀.isPlain && w₀.hasNoLoansOrBorrows then
          if v₁ == w₀ then
            some (.loanShr ℓ₀ w₀, [], [.freshSharedLoan h₁ ℓ₀], [], sup)
          else
            match inferJoinSymBTy krate opaqueAdts Ω₁ Ω₂ v₁ w₀ tyHint? with
            | some τ =>
              if !τ.hasBorrows &&
                 (match w₀, τ with | _, .slice _ => false | .sym _ ty₀, _ => ty₀ == τ | _, _ => false) &&
                 valMatchesErasedTy krate opaqueAdts v₁ τ &&
                 valMatchesErasedTy krate opaqueAdts w₀ τ then
                let (σ_j, sup') := sup.allocSym
                some (.loanShr ℓ₀ (.sym σ_j τ), [],
                  [.valToSym h₁ σ_j τ, .freshSharedLoan h₁ ℓ₀],
                  [.valToSym (h₂.comp (.loanShr ℓ₀ .hole)) σ_j τ], sup')
              else none
            | none => none
        else none
      | _, _ => none

mutual
  /-- Join two values `(v₁, v₂)` at holes `(h₁, h₂)` in `(Ω₁, Ω₂)` producing
      `(v_j, markedAbs, tr₁, tr₂, sup')`. -/
  def joinVal? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
      (fuel : Nat) (sup : FreshSupply) (Ω₁ Ω₂ : SymState)
      (h₁ h₂ : SymHole) (v₁ v₂ : SymVal) (tyHint? : Option SymTy := none) :
      Option (SymVal × List MarkedRegionAbs × List StateRelStep × List StateRelStep × FreshSupply) :=
    (joinValLeafStep? krate opaqueAdts sup Ω₁ Ω₂ h₁ h₂ v₁ v₂ tyHint?).orElse fun _ =>
      let rec? : Option (SymVal × List MarkedRegionAbs × List StateRelStep × List StateRelStep × FreshSupply) :=
        match fuel with
        | 0 => none
        | fuel' + 1 =>
          match v₁, v₂ with
          | .borrowMut ℓ₁ w₁, .borrowMut ℓ₂ w₂ =>
            let innerHint? := match tyHint?.map SymTy.stripPatterns with
              | some (.ref _ t .Mut) | some (.rawPtr t .Mut) => some t
              | _ => none
            match joinVal? krate opaqueAdts fuel' sup Ω₁ Ω₂
                    (h₁.comp (.borrowMut ℓ₁ .hole)) (h₂.comp (.borrowMut ℓ₂ .hole))
                    w₁ w₂ innerHint? with
            | some (w_j, absIn, tr₁In, tr₂In, sup1) =>
              if ℓ₁ == ℓ₂ then
                some (.borrowMut ℓ₁ w_j, absIn, tr₁In, tr₂In, sup1)
              else
                match runStateRelTrace? krate opaqueAdts Ω₁ tr₁In,
                      runStateRelTrace? krate opaqueAdts Ω₂ tr₂In with
                | some Ω₁', some Ω₂' =>
                  match inferValSymTy? krate opaqueAdts Ω₁' w_j innerHint? with
                  | some ty_w =>
                    if !h₁.insideLoanShr && !h₂.insideLoanShr &&
                       (!ty_w.hasBorrows || ty_w.nestedMutShapeOk) &&
                       w_j.srHasNoBot && valMatchesErasedTy krate opaqueAdts w_j ty_w then
                      let sup1' := sup1.syncWithStates Ω₁' Ω₂' (absIn.map MarkedRegionAbs.id)
                      let (ℓ_j, sup2) := sup1'.allocLoan
                      let (aid, sup3) := sup2.allocAbs
                      let mA : MarkedRegionAbs :=
                        { id := aid, regions := []
                          entries := [ { mark := some .left, entry := .borrowMut ℓ₁ (.ignored ty_w) }
                                     , { mark := some .right, entry := .borrowMut ℓ₂ (.ignored ty_w) }
                                     , { mark := none, entry := .loanMut ℓ_j ty_w } ] }
                      some (.borrowMut ℓ_j w_j, absIn ++ [mA],
                        tr₁In ++ [.reborrowMutBorAbs h₁ ℓ_j aid [] (some ty_w)],
                        tr₂In ++ [.reborrowMutBorAbs h₂ ℓ_j aid [] (some ty_w)], sup3)
                    else none
                  | none => none
                | _, _ => none
            | none => none
          | .box w₁, .box w₂ =>
            let innerHint? := match tyHint?.map SymTy.stripPatterns with | some (.box t) => some t | _ => none
            (joinVal? krate opaqueAdts fuel' sup Ω₁ Ω₂ (h₁.comp (.box .hole)) (h₂.comp (.box .hole))
              w₁ w₂ innerHint?).map fun (w_j, absIn, tr₁In, tr₂In, sup1) =>
              (.box w_j, absIn, tr₁In, tr₂In, sup1)

          | .tuple fs₁, .tuple fs₂ =>
            if fs₁.length == fs₂.length then
              let hints := jcTupleFieldHints krate opaqueAdts tyHint?
              let mkCtx (pre post : List SymVal) := SymValCtx.tuple pre .hole post
              (joinValList? krate opaqueAdts fuel' sup Ω₁ Ω₂ h₁ h₂ mkCtx [] fs₁ fs₂ hints).map
                fun (fs_j, absAll, tr₁All, tr₂All, sup') =>
                  (.tuple fs_j, absAll, tr₁All, tr₂All, sup')
            else none
          | .variant tid₁ vid₁ disc₁ fs₁, .variant tid₂ vid₂ disc₂ fs₂ =>
            if tid₁ == tid₂ && vid₁ == vid₂ && disc₁ == disc₂ && fs₁.length == fs₂.length &&
               !opaqueAdts.contains tid₁ then
              match (krate.typeDecls[tid₁]?).join with
              | some td =>
                if jcIsOpaqueOrPackedAdt td then none
                else
                  let hints := match tyHint?.map SymTy.stripPatterns with
                    | some (.adt id' rs ts cs trs) =>
                      if id' == tid₁ && rs.length == td.generics.numRegions &&
                         ts.length == td.generics.numTypes && cs.length == td.generics.numConsts &&
                         trs.length == td.generics.numTraitClauses then
                        match td.kind with
                        | .Enum variants =>
                          match variants[vid₁]? with
                          | some vd =>
                            if vd.discriminant.value == disc₁ then
                              match SymTy.ofLLBCTyList? krate 16
                                (vd.fields.map (jcSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 with
                              | some rawTys => rawTys.map (SymTy.substGenerics rs ts trs)
                              | none => []
                            else []
                          | none => []
                        | _ => []
                      else []
                    | _ => []
                  let mkCtx (pre post : List SymVal) :=
                    SymValCtx.variant tid₁ vid₁ disc₁ pre .hole post
                  (joinValList? krate opaqueAdts fuel' sup Ω₁ Ω₂ h₁ h₂ mkCtx [] fs₁ fs₂ hints).map
                    fun (fs_j, absAll, tr₁All, tr₂All, sup') =>
                      (.variant tid₁ vid₁ disc₁ fs_j, absAll, tr₁All, tr₂All, sup')
              | none => none
            else none
          | _, _ => none
      rec?.orElse fun _ => joinValSymBFallback? krate opaqueAdts sup Ω₁ Ω₂ h₁ h₂ v₁ v₂ tyHint?
  termination_by (fuel, sizeOf v₁)

  private def joinValList? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
      (fuel : Nat) (sup : FreshSupply) (Ω₁ Ω₂ : SymState)
      (h₁ h₂ : SymHole) (mkCtx : List SymVal → List SymVal → SymValCtx) (revPre : List SymVal)
      (as' bs' : List SymVal) (hints : List SymTy) :
      Option (List SymVal × List MarkedRegionAbs × List StateRelStep × List StateRelStep × FreshSupply) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match as', bs' with
      | [], [] => some ([], [], [], [], sup)
      | a :: asRest, b :: bsRest => do
        let pre := revPre.reverse
        let C₁ := mkCtx pre asRest
        let C₂ := mkCtx pre bsRest
        let (v_j, absHd, tr₁Hd, tr₂Hd, sup1) ←
          joinVal? krate opaqueAdts fuel' sup Ω₁ Ω₂ (h₁.comp C₁) (h₂.comp C₂) a b hints.head?
        let Ω₁' ← runStateRelTrace? krate opaqueAdts Ω₁ tr₁Hd
        let Ω₂' ← runStateRelTrace? krate opaqueAdts Ω₂ tr₂Hd
        let (vs_j, absTl, tr₁Tl, tr₂Tl, sup2) ←
          joinValList? krate opaqueAdts fuel' sup1 Ω₁' Ω₂' h₁ h₂ mkCtx (v_j :: revPre) asRest bsRest (hints.drop 1)
        return (v_j :: vs_j, absHd ++ absTl, tr₁Hd ++ tr₁Tl, tr₂Hd ++ tr₂Tl, sup2)
      | _, _ => none
  termination_by (fuel, sizeOf as')
end

/-- Look up the normalized static `SymTy` declared for local `x` in `fd.body` (`[P2-B112-1]`),
    erasing body-local lifetime placeholders (`.body _ ↦ .erased`) while preserving signature regions. -/
def fdLocalSymTyHint? (krate : Crate) (aliasFuel : Nat) (fd : FunDecl) (x : LocalId) : Option SymTy :=
  fd.body.bind fun body =>
    (body.locals.find? (·.index == x)).bind fun l =>
      (SymTy.ofLLBCTy? krate aliasFuel l.ty).map fun ty =>
        ty.substRegion fun
          | .bound 0 id => .free id
          | .body _ => .erased
          | r => r

private def joinLocalsAux? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (localTyHint? : LocalId → Option SymTy := fun _ => none) :
    SymState → SymState → List MarkedRegionAbs → List StateRelStep → List StateRelStep →
    FreshSupply → List (LocalId × LocalSlot) →
    Option (SymState × SymState × MarkedSymState × List StateRelStep × List StateRelStep × FreshSupply)
  | cur₁, cur₂, absAcc, trace₁, trace₂, s, [] =>
    if cur₁.locals.toList != cur₂.locals.toList then none
    else
      let marked : MarkedSymState :=
        { locals := cur₁.locals, anons := cur₁.anons, staticLoans := cur₁.staticLoans, abs := absAcc }
      some (cur₁, cur₂, marked, trace₁, trace₂, s)
  | cur₁, cur₂, absAcc, trace₁, trace₂, s, (x, slot₁) :: rest =>
    match cur₂.getLocal? x with
    | none => none
    | some slot₂ =>
      match slot₁, slot₂ with
      | .dead ty₁, .dead ty₂ =>
        if ty₁ == ty₂ then joinLocalsAux? krate opaqueAdts localTyHint? cur₁ cur₂ absAcc trace₁ trace₂ s rest else none
      | .live v₁, .live v₂ =>
        let h := SymHole.localHole x .hole
        match joinVal? krate opaqueAdts 16 s cur₁ cur₂ h h v₁ v₂ (localTyHint? x) with
        | none => none
        | some (_, newAbs, stepTr₁, stepTr₂, s') =>
          match applyStepsAcc? krate opaqueAdts cur₁ trace₁ stepTr₁,
                applyStepsAcc? krate opaqueAdts cur₂ trace₂ stepTr₂ with
          | some (Ω₁', tr₁'), some (Ω₂', tr₂') =>
            let absAcc' := absAcc ++ newAbs
            let s'' := s'.syncWithStates Ω₁' Ω₂' (absAcc'.map MarkedRegionAbs.id)
            joinLocalsAux? krate opaqueAdts localTyHint? Ω₁' Ω₂' absAcc' tr₁' tr₂' s'' rest
          | _, _ => none
      | _, _ => none

/-- Join all live/dead local slots of `Ω₁` and `Ω₂`, updating `Ω₁`, `Ω₂`, and `MarkedSymState`. -/
def joinLocals? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (sup : FreshSupply) (Ω₁ Ω₂ : SymState)
    (markedAbs : List MarkedRegionAbs) (tr₁ tr₂ : List StateRelStep)
    (localTyHint? : LocalId → Option SymTy := fun _ => none) :
    Option (SymState × SymState × MarkedSymState × List StateRelStep × List StateRelStep × FreshSupply) :=
  let locs₁ := Ω₁.locals.toList
  let locs₂ := Ω₂.locals.toList
  if locs₁.length != locs₂.length then none
  else joinLocalsAux? krate opaqueAdts localTyHint? Ω₁ Ω₂ markedAbs tr₁ tr₂ sup locs₁

end ValueAndEnvJoin

/-! ## Section 5: Marked Collapse (`collapseStep?`, `collapseStar?`) & Certified Trace Replay -/

section MarkedCollapse

/-- Lockstep state threaded through marked collapse so every collapse step simultaneously updates
    `marked : MarkedSymState` and executes certified `StateRelStep`s on `st₁` and `st₂`. -/
structure CollapseState where
  marked : MarkedSymState
  st₁    : SymState
  st₂    : SymState
  tr₁    : List StateRelStep
  tr₂    : List StateRelStep
  sup    : FreshSupply

private def CollapseState.applyStepsK? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (cs : CollapseState) (steps₁ steps₂ : List StateRelStep) (marked' : MarkedSymState)
    (sup' : FreshSupply := cs.sup) : Option CollapseState := do
  let (st₁', tr₁') ← applyStepsAcc? krate opaqueAdts cs.st₁ cs.tr₁ steps₁
  let (st₂', tr₂') ← applyStepsAcc? krate opaqueAdts cs.st₂ cs.tr₂ steps₂
  return { marked := marked', st₁ := st₁', st₂ := st₂', tr₁ := tr₁', tr₂ := tr₂',
           sup := sup'.syncWithStates st₁' st₂' (marked'.abs.map MarkedRegionAbs.id) }

private def hasUncancMarkedShrDir (Ω_rem : MarkedSymState) (mes₀ mes₁ : List MarkedAbsEntry) : Bool :=
  mes₀.any fun me₀ =>
    match me₀.entry with
    | .loanShr ℓ _ =>
      mes₁.any fun me₁ =>
        match me₁.entry with
        | .borrowShr ℓ' _ =>
          ℓ' == ℓ &&
          [JoinSide.left, .right].any fun s =>
            keepsMark s me₀.mark && keepsMark s me₁.mark && !(Ω_rem.projMarked s).hasLoanShr ℓ
        | _ => false
    | _ => false

private def hasUncancMarkedShr (Ω_rem : MarkedSymState) (mes₀ mes₁ : List MarkedAbsEntry) : Bool :=
  hasUncancMarkedShrDir Ω_rem mes₀ mes₁ || hasUncancMarkedShrDir Ω_rem mes₁ mes₀

private def markedMergeSidesOk (A₀ A₁ A_new : MarkedRegionAbs) : Bool :=
  [JoinSide.left, .right].all fun s =>
    let B₀ := A₀.projMarked s
    let B₁ := A₁.projMarked s
    let B_new := A_new.projMarked s
    !(B₀.entries.any fun e => (mutLoansInAbsEntry e).any fun ℓ =>
      B₁.containsBorrowMut ℓ && B_new.containsLoanMut ℓ) &&
    !(B₁.entries.any fun e => (mutLoansInAbsEntry e).any fun ℓ =>
      B₀.containsBorrowMut ℓ && B_new.containsLoanMut ℓ) &&
    !hasUncancProj B₀ B₁ B_new &&
    !hasUncancProj B₁ B₀ B_new

/-- Apply `[AU-2]` atomic multi-kind cancellation (`cancelMatchingMarkedProjs`,
    `cancelMatchingMarkedMuts`, `cancelMatchingMarkedShrs`) across `mes₀` and `mes₁`. -/
def applyMultiCancelMarked (Ω_rem : MarkedSymState) (bothRegionless : Bool)
    (mes₀ mes₁ : List MarkedAbsEntry) : List MarkedAbsEntry × List MarkedAbsEntry :=
  let (p₀, p₁) := cancelMatchingMarkedProjs mes₀ mes₁
  let (m₀, m₁) := cancelMatchingMarkedMuts Ω_rem p₀ p₁
  cancelMatchingMarkedShrs Ω_rem bothRegionless m₀ m₁

/-- Synthesize `StateRelStep`s on one branch `st` for merging `(aid₀, aid₁)` into `newId`. -/
private def mergeAbsStepsForBranch (st : SymState) (aid₀ aid₁ newId : AbsId) :
    List StateRelStep :=
  match st.findAbs? aid₀, st.findAbs? aid₁ with
  | some A₀, some A₁ =>
    if A₀.parents.contains aid₁ then [.mergeParentChild aid₀ aid₁ newId]
    else if A₁.parents.contains aid₀ then [.mergeParentChild aid₁ aid₀ newId]
    else [.mergeAbs aid₀ aid₁ newId]
  | some A₀, none =>
    if aid₀ == newId then [] else [.pushEmptyAbs newId A₀.regions, .mergeAbs newId aid₀ newId]
  | none, some A₁ =>
    if aid₁ == newId then [] else [.pushEmptyAbs newId A₁.regions, .mergeAbs newId aid₁ newId]
  | none, none => []

private def mergeMarkedAbs (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (cs : CollapseState) (A₀ A₁ : MarkedRegionAbs)
    (entries' : List MarkedAbsEntry) : Option CollapseState :=
  let Ω := cs.marked
  if A₁.parents.contains A₀.id || !A₀.regions.all (· != .erased) || !A₁.regions.all (· != .erased) then
    none
  else
    let Ω_rem := removeMarkedAbs (removeMarkedAbs Ω A₀.id) A₁.id
    let isPC := A₀.parents.contains A₁.id
    let acycOk :=
      if isPC then
        !markedParentsReachable Ω A₁.id A₀.id &&
        A₀.parents.all (fun p => p == A₁.id || !markedParentsReachable Ω p A₁.id)
      else !markedParentsReachable Ω A₀.id A₁.id && !markedParentsReachable Ω A₁.id A₀.id
    if !acycOk then none
    else
      let parents₀ := if isPC then A₀.parents.filter (· != A₁.id) else A₀.parents
      let parents' := ((parents₀ ++ A₁.parents).filter (fun id => id != A₀.id && id != A₁.id)).eraseDups
      let A_new : MarkedRegionAbs :=
        { id := A₀.id
          regions := (A₀.regions ++ A₁.regions).eraseDups
          parents := parents'
          entries := entries'
          canEnd := A₀.canEnd && A₁.canEnd }
      if !markedMergeSidesOk A₀ A₁ A_new then none
      else
        let Ω' := pushMarkedAbs (dedupMarkedParentsAll (rewriteMarkedParentAll Ω_rem A₀.id A₁.id)) A_new
        let steps₁ := mergeAbsStepsForBranch cs.st₁ A₀.id A₁.id A₀.id
        let steps₂ := mergeAbsStepsForBranch cs.st₂ A₀.id A₁.id A₀.id
        cs.applyStepsK? krate opaqueAdts steps₁ steps₂ Ω'

private def collapseClearEmpty? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (cs : CollapseState) : Option CollapseState :=
  cs.marked.abs.findSome? fun A =>
    if findMarkedAbs? cs.marked A.id == some A && A.entries.isEmpty && A.parents.isEmpty &&
       A.canEnd && cs.marked.abs.all (fun C => !C.parents.contains A.id) &&
       uniqueMarkedAbsAt cs.marked A.id then
      let steps₁ := match cs.st₁.findAbs? A.id with | some _ => [.clearAbs A.id] | none => []
      let steps₂ := match cs.st₂.findAbs? A.id with | some _ => [.clearAbs A.id] | none => []
      cs.applyStepsK? krate opaqueAdts steps₁ steps₂ (removeMarkedAbs cs.marked A.id)
    else none

private def dupShrStepsForSide (st : SymState) (aid : AbsId) (ℓ : LLBC.Loan)
    (τ₀ τ₁ : SymTy) : Option (List StateRelStep) :=
  match st.findAbs? aid with
  | none => none
  | some A =>
    (listSplits A.entries).findSome? fun (pre₀, e₀, rest) =>
      match e₀ with
      | .borrowShr ℓ₀ ty₀ =>
        if ℓ₀ == ℓ && ty₀ == τ₀ then
          (listSplits rest).findSome? fun (mid, e₁, suf) =>
            match e₁ with
            | .borrowShr ℓ₁ ty₁ =>
              if ℓ₁ == ℓ && ty₁ == τ₁ then
                let esPerm := pre₀ ++ [.borrowShr ℓ ty₀, .borrowShr ℓ ty₁] ++ mid ++ suf
                let idx := pre₀.length
                if esPerm == A.entries then
                  some [.absEndDupSharedBorrow aid idx]
                else
                  some [.absPerm aid esPerm, .absEndDupSharedBorrow aid idx]
              else none
            | _ => none
        else none
      | _ => none

private def collapseDup? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (cs : CollapseState) : Option CollapseState :=
  cs.marked.abs.findSome? fun A =>
    if !(findMarkedAbs? cs.marked A.id == some A && uniqueMarkedAbsAt cs.marked A.id) then none
    else
      (listSplits A.entries).findSome? fun (pre, me₀, rest) =>
        (listSplits rest).findSome? fun (mid, me₁, suf) =>
          match me₀.entry, me₁.entry with
          | .borrowMut ℓ (.ignored τ), .borrowMut ℓ' (.ignored τ') =>
            if oppositeMarks me₀ me₁ && ℓ == ℓ' && τ == τ' then
              let entries' := pre ++ [{ mark := none, entry := .borrowMut ℓ (.ignored τ) }] ++ mid ++ suf
              cs.applyStepsK? krate opaqueAdts [] [] (updateMarkedAbsEntries cs.marked A.id entries')
            else none
          | .loanMut ℓ τ, .loanMut ℓ' τ' =>
            if oppositeMarks me₀ me₁ && ℓ == ℓ' && τ == τ' then
              let entries' := pre ++ [{ mark := none, entry := .loanMut ℓ τ }] ++ mid ++ suf
              cs.applyStepsK? krate opaqueAdts [] [] (updateMarkedAbsEntries cs.marked A.id entries')
            else none
          | .loanShr ℓ u₀, .loanShr ℓ' u₁ =>
            if oppositeMarks me₀ me₁ && ℓ == ℓ' && u₀ == u₁ then
              let entries' := pre ++ [{ mark := none, entry := .loanShr ℓ u₀ }] ++ mid ++ suf
              cs.applyStepsK? krate opaqueAdts [] [] (updateMarkedAbsEntries cs.marked A.id entries')
            else none
          | .projLoans σ τ R, .projLoans σ' τ' R' =>
            if oppositeMarks me₀ me₁ && σ == σ' && τ == τ' && R == R' then
              let entries' := pre ++ [{ mark := none, entry := .projLoans σ τ R }] ++ mid ++ suf
              cs.applyStepsK? krate opaqueAdts [] [] (updateMarkedAbsEntries cs.marked A.id entries')
            else none
          | .projBorrows σ τ R, .projBorrows σ' τ' R' =>
            if oppositeMarks me₀ me₁ && σ == σ' && τ == τ' && R == R' then
              let entries' := pre ++ [{ mark := none, entry := .projBorrows σ τ R }] ++ mid ++ suf
              cs.applyStepsK? krate opaqueAdts [] [] (updateMarkedAbsEntries cs.marked A.id entries')
            else none
          | .borrowShr ℓ τ₀, .borrowShr ℓ' τ₁ =>
            let okSide (s : JoinSide) : Bool :=
              !(keepsMark s me₀.mark && keepsMark s me₁.mark) || (cs.marked.projMarked s).hasLoanShr ℓ
            if ℓ == ℓ' && okSide .left && okSide .right && τ₀.eqUpToRegions τ₁ &&
               (oppositeMarks me₀ me₁ || τ₀ == τ₁) then
              let entries' := pre ++ [{ mark := joinMark me₀.mark me₁.mark, entry := .borrowShr ℓ τ₀ }] ++ mid ++ suf
              if oppositeMarks me₀ me₁ then
                if τ₀ == τ₁ then cs.applyStepsK? krate opaqueAdts [] [] (updateMarkedAbsEntries cs.marked A.id entries') else none
              else
                let steps₁? :=
                  if keepsMark .left me₀.mark && keepsMark .left me₁.mark then
                    dupShrStepsForSide cs.st₁ A.id ℓ τ₀ τ₁
                  else some []
                let steps₂? :=
                  if keepsMark .right me₀.mark && keepsMark .right me₁.mark then
                    dupShrStepsForSide cs.st₂ A.id ℓ τ₀ τ₁
                  else some []
                match steps₁?, steps₂? with
                | some stp₁, some stp₂ =>
                  cs.applyStepsK? krate opaqueAdts stp₁ stp₂ (updateMarkedAbsEntries cs.marked A.id entries')
                | _, _ => none
            else none
          | _, _ => none

private def collapseMergeCancel? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (cs : CollapseState) : Option CollapseState :=
  let Ω := cs.marked
  Ω.abs.findSome? fun A₀ =>
    Ω.abs.findSome? fun A₁ =>
      let Ω_rem := removeMarkedAbs (removeMarkedAbs Ω A₀.id) A₁.id
      let bothRegionless := A₀.regions.isEmpty && A₁.regions.isEmpty
      if !(findMarkedAbs? Ω A₀.id == some A₀ && findMarkedAbs? Ω A₁.id == some A₁ &&
           A₀.id != A₁.id && uniqueMarkedAbsAt Ω A₀.id && uniqueMarkedAbsAt Ω A₁.id &&
           !hasMarkedAbsId Ω_rem A₀.id) then none
      else
        (listSplits A₀.entries).findSome? fun (pre₀, me₀, suf₀) =>
          (listSplits A₁.entries).findSome? fun (pre₁, me₁, suf₁) =>
            match me₀.entry, me₁.entry with
            | .loanMut ℓ τ, .borrowMut ℓ' (.ignored τ') =>
              if ℓ' == ℓ && τ' == τ && me₀.mark.isSome && me₁.mark == me₀.mark then
                let (rem₀, rem₁) := applyMultiCancelMarked Ω_rem bothRegionless (pre₀ ++ suf₀) (pre₁ ++ suf₁)
                let entries' := rem₀ ++ rem₁
                let A_chk : MarkedRegionAbs :=
                  { id := A₀.id, regions := (A₀.regions ++ A₁.regions).eraseDups, entries := entries' }
                let freshOk := [JoinSide.left, .right].all fun s =>
                  !keepsMark s me₀.mark ||
                  (!(Ω_rem.projMarked s).hasLoan ℓ && !(A_chk.projMarked s).containsLoan ℓ)
                if freshOk && !hasUncancMarkedShr Ω_rem rem₀ rem₁ then
                  mergeMarkedAbs krate opaqueAdts cs A₀ A₁ entries'
                else none
              else none
            | .loanShr ℓ _, .borrowShr ℓ' _ =>
              if ℓ' == ℓ && me₁.mark.isSome &&
                 (me₀.mark == me₁.mark || (me₀.mark.isNone && (A₀.regions.isEmpty || A₁.regions.isEmpty))) &&
                 ([JoinSide.left, .right].all fun s =>
                   !keepsMark s me₁.mark || !(Ω_rem.projMarked s).hasLoanShr ℓ) then
                let (rem₀, rem₁) := applyMultiCancelMarked Ω_rem (A₀.regions.isEmpty || A₁.regions.isEmpty) A₀.entries (pre₁ ++ suf₁)
                if !hasUncancMarkedShr Ω_rem rem₀ rem₁ then
                  mergeMarkedAbs krate opaqueAdts cs A₀ A₁ (rem₀ ++ rem₁)
                else none
              else none
            | _, _ => none

private def collapseMergeProjCancel? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (cs : CollapseState) : Option CollapseState :=
  let Ω := cs.marked
  Ω.abs.findSome? fun A₀ =>
    Ω.abs.findSome? fun A₁ =>
      let Ω_rem := removeMarkedAbs (removeMarkedAbs Ω A₀.id) A₁.id
      let bothRegionless := A₀.regions.isEmpty && A₁.regions.isEmpty
      if !(findMarkedAbs? Ω A₀.id == some A₀ && findMarkedAbs? Ω A₁.id == some A₁ &&
           A₀.id != A₁.id && uniqueMarkedAbsAt Ω A₀.id && uniqueMarkedAbsAt Ω A₁.id &&
           !hasMarkedAbsId Ω_rem A₀.id) then none
      else
        (listSplits A₀.entries).findSome? fun (pre₀, me₀, suf₀) =>
          (listSplits A₁.entries).findSome? fun (pre₁, me₁, suf₁) =>
            match me₀.entry, me₁.entry with
            | .projLoans σ τ R, .projBorrows σ' τ' R' =>
              if σ' == σ && me₀.mark.isSome && me₁.mark == me₀.mark && projMaskMatch τ R τ' R' then
                let (rem₀, rem₁) := applyMultiCancelMarked Ω_rem bothRegionless (pre₀ ++ suf₀) (pre₁ ++ suf₁)
                if !hasUncancMarkedShr Ω_rem rem₀ rem₁ then
                  mergeMarkedAbs krate opaqueAdts cs A₀ A₁ (rem₀ ++ rem₁)
                else none
              else none
            | _, _ => none

private def collapseElimShr? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (cs : CollapseState) : Option CollapseState :=
  cs.marked.abs.findSome? fun A =>
    if !(findMarkedAbs? cs.marked A.id == some A && uniqueMarkedAbsAt cs.marked A.id) then none
    else
      (listSplits A.entries).findSome? fun (pre, me, suf) =>
        match me.mark, me.entry with
        | some side, .loanShr ℓ snap =>
          let Ω' := updateMarkedAbsEntries cs.marked A.id (pre ++ suf)
          if snap.isShrDropVal && !(cs.marked.projMarked side).hasSymBOrProjBorrows &&
             !(cs.marked.projMarked side).hasBorrowShrRes ℓ &&
             !(Ω'.projMarked side).hasLoan ℓ &&
             (shrBorrowsInVal snap).all ((Ω'.projMarked side).hasLoanShr ·) then
            let stSide := match side with | .left => cs.st₁ | .right => cs.st₂
            let stepSide? : Option (List StateRelStep) :=
              match stSide.findAbs? A.id with
              | some A_s =>
                (listSplits A_s.entries).findSome? fun (preS, eS, _) =>
                  match eS with
                  | .loanShr ℓ' _ => if ℓ' == ℓ then some [.absEndSharedLoanDrop A.id preS.length] else none
                  | _ => none
              | none => none
            match stepSide? with
            | some stp =>
              match side with
              | .left => cs.applyStepsK? krate opaqueAdts stp [] Ω'
              | .right => cs.applyStepsK? krate opaqueAdts [] stp Ω'
            | none => none
          else none
        | _, _ => none

private def collapseUnmarkShr? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (cs : CollapseState) : Option CollapseState :=
  cs.marked.abs.findSome? fun A =>
    if !(findMarkedAbs? cs.marked A.id == some A && uniqueMarkedAbsAt cs.marked A.id) then none
    else
      (listSplits A.entries).findSome? fun (pre, me, suf) =>
        match me.mark, me.entry with
        | some side, .borrowShr ℓ τ₀ =>
          let stOther := match side with | .left => cs.st₂ | .right => cs.st₁
          match findLoanShrSymHole? stOther ℓ with
          | some (h_loan, snap) =>
            if valMatchesErasedTy krate opaqueAdts snap τ₀ then
              let (u, sup1) := cs.sup.allocAnon
              let (aidTmp, sup2) := sup1.allocAbs
              let otherSteps : List StateRelStep :=
                match stOther.findAbs? A.id with
                | some _ =>
                  [.freshSharedBorrow h_loan ℓ u τ₀, .anonToAbs u aidTmp [], .mergeAbs A.id aidTmp A.id]
                | none =>
                  [.pushEmptyAbs A.id A.regions, .freshSharedBorrow h_loan ℓ u τ₀,
                   .anonToAbs u aidTmp [], .mergeAbs A.id aidTmp A.id]
              let entries' := pre ++ [{ mark := none, entry := .borrowShr ℓ τ₀ }] ++ suf
              let Ω' := updateMarkedAbsEntries cs.marked A.id entries'
              match side with
              | .left => cs.applyStepsK? krate opaqueAdts [] otherSteps Ω' sup2
              | .right => cs.applyStepsK? krate opaqueAdts otherSteps [] Ω' sup2
            else none
          | none => none
        | _, _ => none

private def collapseMergeUnion? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (cs : CollapseState) : Option CollapseState :=
  let Ω := cs.marked
  Ω.abs.findSome? fun A₀ =>
    Ω.abs.findSome? fun A₁ =>
      let Ω_rem := removeMarkedAbs (removeMarkedAbs Ω A₀.id) A₁.id
      if !hasNoMarksAbs A₀ && !hasNoMarksAbs A₁ &&
         findMarkedAbs? Ω A₀.id == some A₀ && findMarkedAbs? Ω A₁.id == some A₁ &&
         A₀.id != A₁.id && uniqueMarkedAbsAt Ω A₀.id && uniqueMarkedAbsAt Ω A₁.id &&
         !hasMarkedAbsId Ω_rem A₀.id && !hasUncancMarkedShr Ω_rem A₀.entries A₁.entries then
        mergeMarkedAbs krate opaqueAdts cs A₀ A₁ (A₀.entries ++ A₁.entries)
      else none

/-- `[AU-2]` Helper bridging `StateRelAndJoin.collapseElimPlainVal?` for marked value lists. -/
def collapseMarkedValsPlain? (mvs : List MarkedVal) : Option (List MarkedVal) :=
  collapseElimPlainVal? mvs

/-- Single-step lockstep marked collapse (`collapseStep?`). -/
def collapseStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (cs : CollapseState) : Option CollapseState :=
  collapseClearEmpty? krate opaqueAdts cs <|>
  collapseDup? krate opaqueAdts cs <|>
  collapseMergeCancel? krate opaqueAdts cs <|>
  collapseMergeProjCancel? krate opaqueAdts cs <|>
  collapseElimShr? krate opaqueAdts cs <|>
  collapseUnmarkShr? krate opaqueAdts cs <|>
  collapseMergeUnion? krate opaqueAdts cs

/-- Fuel-bounded multi-step lockstep marked collapse (`collapseStar?`). -/
def collapseStar? (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    Nat → CollapseState → CollapseState
  | 0, cs => cs
  | fuel + 1, cs =>
    match collapseStep? krate opaqueAdts cs with
    | some cs' => collapseStar? krate opaqueAdts fuel cs'
    | none => cs

private def permEntriesToTarget? (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    SymState → List StateRelStep → List RegionAbs → Option (SymState × List StateRelStep)
  | cur, trace, [] => some (cur, trace)
  | cur, trace, targetA :: rest =>
    match cur.findAbs? targetA.id with
    | none => none
    | some curA =>
      if curA.entries == targetA.entries then permEntriesToTarget? krate opaqueAdts cur trace rest
      else if decide (curA.entries.Perm targetA.entries) then
        match applyStepsAcc? krate opaqueAdts cur trace [.absPerm targetA.id targetA.entries] with
        | some (cur', trace') => permEntriesToTarget? krate opaqueAdts cur' trace' rest
        | none => none
      else none

private def moveAbsOrderToTarget? (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    FreshSupply → SymState → List StateRelStep → List RegionAbs →
    Option (SymState × List StateRelStep × FreshSupply)
  | s, cur, trace, [] => some (cur, trace, s)
  | s, cur, trace, targetA :: rest =>
    match cur.findAbs? targetA.id with
    | none => none
    | some curA =>
      if curA.parents.isEmpty && cur.abs.all (fun C => !C.parents.contains targetA.id) then
        let (tmpId, s') := s.allocAbs
        match applyStepsAcc? krate opaqueAdts cur trace
                [.pushEmptyAbs tmpId targetA.regions, .mergeAbs tmpId targetA.id tmpId,
                 .pushEmptyAbs targetA.id targetA.regions, .mergeAbs targetA.id tmpId targetA.id] with
        | some (cur', trace') => moveAbsOrderToTarget? krate opaqueAdts s' cur' trace' rest
        | none => none
      else none

/-- Align `st.abs` entry orderings and abstraction list ordering to match `targetAbs` via
    `.absPerm` and `.pushEmptyAbs`/`.mergeAbs` moves. -/
private def alignBranchAbsToTarget? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (sup : FreshSupply) (st : SymState)
    (tr : List StateRelStep) (targetAbs : List RegionAbs) :
    Option (SymState × List StateRelStep × FreshSupply) :=
  match permEntriesToTarget? krate opaqueAdts st tr targetAbs with
  | none => none
  | some (cur, trace) =>
    if cur.abs == targetAbs then some (cur, trace, sup)
    else
      match moveAbsOrderToTarget? krate opaqueAdts sup cur trace targetAbs with
      | none => none
      | some (cur₁, trace₁, sup₁) =>
        match permEntriesToTarget? krate opaqueAdts cur₁ trace₁ targetAbs with
        | none => none
        | some (cur₂, trace₂) => some (cur₂, trace₂, sup₁)

end MarkedCollapse

/-! ## Section 6: Top-Level `joinTwoStates?` & `joinBranchList?` + Soundness Proofs -/

section TopLevelJoin

/-- Output of pairwise state join & collapse: joined state `joined` together with
    certified `StateRelStep` refinement traces `trace₁` and `trace₂`. -/
structure JoinTwoResult where
  joined : SymState
  trace₁ : List StateRelStep
  trace₂ : List StateRelStep

/-- Output of $N$-way branch join & collapse: joined state `joined` together with
    one certified `StateRelStep` refinement trace per input branch. -/
structure JoinBranchResult where
  joined : SymState
  traces : List (List StateRelStep)

/-- Pairwise branch/loop state join & `[AU-2]` atomic multi-kind collapse (`joinTwoStates?`),
    returning `joined` plus certified `StateRelStep` traces `(trace₁, trace₂)` verified by
    `checkJoinBranches?`. -/
def joinTwoStates? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω₁ Ω₂ : SymState) (collapseFuel : Nat := 64)
    (localTyHint? : LocalId → Option SymTy := fun _ => none) :
    Option JoinTwoResult :=
  match prepareJoinStates? krate opaqueAdts Ω₁ Ω₂ with
  | none => none
  | some (Ω₁_pre, Ω₂_pre, initMarkedAbs, tr₁_pre, tr₂_pre, sup1) =>
    match joinLocals? krate opaqueAdts sup1 Ω₁_pre Ω₂_pre initMarkedAbs tr₁_pre tr₂_pre localTyHint? with
    | none => none
    | some (st₁_val, st₂_val, marked0, tr₁_val, tr₂_val, sup2) =>
      let cs0 : CollapseState :=
        { marked := marked0, st₁ := st₁_val, st₂ := st₂_val
          tr₁ := tr₁_val, tr₂ := tr₂_val, sup := sup2 }
      let csEnd := collapseStar? krate opaqueAdts collapseFuel cs0
      if !csEnd.marked.hasNoMarks then none
      else
        let Ω_join := csEnd.marked.toSymState
        match alignBranchAbsToTarget? krate opaqueAdts csEnd.sup csEnd.st₁ csEnd.tr₁ Ω_join.abs with
        | none => none
        | some (_, tr₁_end, sup3) =>
          match alignBranchAbsToTarget? krate opaqueAdts sup3 csEnd.st₂ csEnd.tr₂ Ω_join.abs with
          | none => none
          | some (_, tr₂_end, _) =>
            if checkJoinBranches? krate opaqueAdts [(Ω₁, tr₁_end), (Ω₂, tr₂_end)] Ω_join then
              some { joined := Ω_join, trace₁ := tr₁_end, trace₂ := tr₂_end }
            else none

theorem joinTwoStates?_check {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω₁ Ω₂ : SymState} {collapseFuel : Nat} {localTyHint? : LocalId → Option SymTy}
    {res : JoinTwoResult} (h : joinTwoStates? krate opaqueAdts Ω₁ Ω₂ collapseFuel localTyHint? = some res) :
    checkJoinBranches? krate opaqueAdts [(Ω₁, res.trace₁), (Ω₂, res.trace₂)] res.joined = true := by
  dsimp only [joinTwoStates?] at h
  cases hp : prepareJoinStates? krate opaqueAdts Ω₁ Ω₂ with
  | none => simp [hp] at h
  | some p =>
    rcases p with ⟨Ω₁_pre, Ω₂_pre, initMarkedAbs, tr₁_pre, tr₂_pre, sup1⟩
    simp only [hp] at h
    cases hj : joinLocals? krate opaqueAdts sup1 Ω₁_pre Ω₂_pre initMarkedAbs tr₁_pre tr₂_pre localTyHint? with
    | none => simp [hj] at h
    | some q =>
      rcases q with ⟨st₁_val, st₂_val, marked0, tr₁_val, tr₂_val, sup2⟩
      simp only [hj] at h
      split at h <;> try contradiction
      split at h <;> try contradiction
      rename_i tr₁_end _ _
      split at h <;> try contradiction
      rename_i tr₂_end _ _
      split at h <;> try contradiction
      rename_i hc
      simp only [Option.some.injEq] at h; subst h; exact hc

/-- Soundness certificate for `joinTwoStates?`: both input states refine to `res.joined`
    under `StateRel`. -/
theorem joinTwoStates?_sound_fuel {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω₁ Ω₂ : SymState} {collapseFuel : Nat} {localTyHint? : LocalId → Option SymTy}
    {res : JoinTwoResult} (h : joinTwoStates? krate opaqueAdts Ω₁ Ω₂ collapseFuel localTyHint? = some res) :
    StateRel krate opaqueAdts Ω₁ res.joined ∧ StateRel krate opaqueAdts Ω₂ res.joined := by
  have hjb := checkJoinBranches?_sound (joinTwoStates?_check h)
  exact ⟨hjb Ω₁ (by simp), hjb Ω₂ (by simp)⟩

/-- Soundness certificate for `joinTwoStates?` at the default fuel. -/
theorem joinTwoStates?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω₁ Ω₂ : SymState} {localTyHint? : LocalId → Option SymTy} {res : JoinTwoResult}
    (h : joinTwoStates? krate opaqueAdts Ω₁ Ω₂ 64 localTyHint? = some res) :
    StateRel krate opaqueAdts Ω₁ res.joined ∧ StateRel krate opaqueAdts Ω₂ res.joined :=
  joinTwoStates?_sound_fuel h

private def joinBranchListFold? (krate : Crate) (opaqueAdts : List TypeDeclId := []) (collapseFuel : Nat)
    (localTyHint? : LocalId → Option SymTy := fun _ => none) :
    SymState → List (List StateRelStep) → List SymState → Option JoinBranchResult
  | Ω_acc, accTraces, [] => some { joined := Ω_acc, traces := accTraces }
  | Ω_acc, accTraces, Ω_next :: rest =>
    match joinTwoStates? krate opaqueAdts Ω_acc Ω_next collapseFuel localTyHint? with
    | none => none
    | some res =>
      let accTraces' := accTraces.map (· ++ res.trace₁) ++ [res.trace₂]
      joinBranchListFold? krate opaqueAdts collapseFuel localTyHint? res.joined accTraces' rest

/-- $N$-way branch join & collapse (`joinBranchList?`): folds `joinTwoStates?` across a non-empty
    list of branch states, emitting one certified `List StateRelStep` trace per branch. -/
def joinBranchList? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (branches : List SymState) (collapseFuel : Nat := 64)
    (localTyHint? : LocalId → Option SymTy := fun _ => none) :
    Option JoinBranchResult :=
  match branches with
  | [] => none
  | [Ω₀] => some { joined := Ω₀, traces := [[]] }
  | Ω₀ :: Ω₁ :: rest =>
    match joinTwoStates? krate opaqueAdts Ω₀ Ω₁ collapseFuel localTyHint? with
    | none => none
    | some res₀ =>
      joinBranchListFold? krate opaqueAdts collapseFuel localTyHint? res₀.joined [res₀.trace₁, res₀.trace₂] rest

private theorem joinBranchListFold?_sound {krate : Crate} {opaqueAdts : List TypeDeclId} {collapseFuel : Nat}
    {localTyHint? : LocalId → Option SymTy}
    (rest : List SymState) (Ω_acc : SymState) (accTraces : List (List StateRelStep))
    (pref : List SymState) (hpref : ∀ Ω ∈ pref, StateRel krate opaqueAdts Ω Ω_acc)
    {res : JoinBranchResult}
    (h : joinBranchListFold? krate opaqueAdts collapseFuel localTyHint? Ω_acc accTraces rest = some res) :
    ∀ Ω ∈ pref ++ rest, StateRel krate opaqueAdts Ω res.joined := by
  induction rest generalizing Ω_acc accTraces pref with
  | nil =>
    simp only [joinBranchListFold?, Option.some.injEq] at h
    subst h; simpa using hpref
  | cons Ω_next tl ih =>
    simp only [joinBranchListFold?] at h
    cases hr : joinTwoStates? krate opaqueAdts Ω_acc Ω_next collapseFuel localTyHint? with
    | none => simp [hr] at h
    | some r =>
      simp only [hr] at h
      obtain ⟨hr₁, hr₂⟩ := joinTwoStates?_sound_fuel hr
      have hpref' : ∀ Ω ∈ pref ++ [Ω_next], StateRel krate opaqueAdts Ω r.joined := by
        intro Ω hmem
        rcases List.mem_append.mp hmem with hm | hm
        · exact .trans (hpref Ω hm) hr₁
        · simp only [List.mem_singleton] at hm; subst hm; exact hr₂
      have hih := ih r.joined (accTraces.map (· ++ r.trace₁) ++ [r.trace₂]) (pref ++ [Ω_next]) hpref' h
      simpa [List.append_assoc] using hih

/-- Soundness certificate for `joinBranchList?`: every branch state `Ω_i ∈ branches` refines to
    `res.joined` under `StateRel` (`JoinBranches krate opaqueAdts branches res.joined`). -/
theorem joinBranchList?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {branches : List SymState} {collapseFuel : Nat} {localTyHint? : LocalId → Option SymTy}
    {res : JoinBranchResult} (h : joinBranchList? krate opaqueAdts branches collapseFuel localTyHint? = some res) :
    JoinBranches krate opaqueAdts branches res.joined := by
  cases branches with
  | nil => simp [joinBranchList?] at h
  | cons Ω₀ tl =>
    cases tl with
    | nil =>
      simp only [joinBranchList?, Option.some.injEq] at h
      subst h; intro Ω hmem; simp only [List.mem_singleton] at hmem; subst hmem; exact .nil _
    | cons Ω₁ rest =>
      simp only [joinBranchList?] at h
      cases hr₀ : joinTwoStates? krate opaqueAdts Ω₀ Ω₁ collapseFuel localTyHint? with
      | none => simp [hr₀] at h
      | some r₀ =>
        simp only [hr₀] at h
        obtain ⟨h₀, h₁⟩ := joinTwoStates?_sound_fuel hr₀
        have hpref : ∀ Ω ∈ [Ω₀, Ω₁], StateRel krate opaqueAdts Ω r₀.joined := by
          intro Ω hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl <;> assumption
        have hs := joinBranchListFold?_sound rest r₀.joined [r₀.trace₁, r₀.trace₂] [Ω₀, Ω₁] hpref h
        intro Ω hmem
        exact hs Ω (by simpa using hmem)

private theorem joinBranchListFold?_length {krate : Crate} {opaqueAdts : List TypeDeclId} {collapseFuel : Nat}
    {localTyHint? : LocalId → Option SymTy}
    (rest : List SymState) (Ω_acc : SymState) (accTraces : List (List StateRelStep))
    {res : JoinBranchResult}
    (h : joinBranchListFold? krate opaqueAdts collapseFuel localTyHint? Ω_acc accTraces rest = some res) :
    res.traces.length = accTraces.length + rest.length := by
  induction rest generalizing Ω_acc accTraces with
  | nil => simp only [joinBranchListFold?, Option.some.injEq] at h; subst h; simp
  | cons Ω_next tl ih =>
    simp only [joinBranchListFold?] at h
    cases hr : joinTwoStates? krate opaqueAdts Ω_acc Ω_next collapseFuel localTyHint? with
    | none => simp [hr] at h
    | some r =>
      simp only [hr] at h
      have := ih r.joined (accTraces.map (· ++ r.trace₁) ++ [r.trace₂]) h
      simp [this]; omega

theorem joinBranchList?_traces_length {krate : Crate} {opaqueAdts : List TypeDeclId}
    {branches : List SymState} {collapseFuel : Nat} {localTyHint? : LocalId → Option SymTy}
    {res : JoinBranchResult} (h : joinBranchList? krate opaqueAdts branches collapseFuel localTyHint? = some res) :
    res.traces.length = branches.length := by
  cases branches with
  | nil => simp [joinBranchList?] at h
  | cons Ω₀ tl =>
    cases tl with
    | nil => simp only [joinBranchList?, Option.some.injEq] at h; subst h; rfl
    | cons Ω₁ rest =>
      simp only [joinBranchList?] at h
      cases hr₀ : joinTwoStates? krate opaqueAdts Ω₀ Ω₁ collapseFuel localTyHint? with
      | none => simp [hr₀] at h
      | some r₀ =>
        simp only [hr₀] at h
        have hl := joinBranchListFold?_length rest r₀.joined [r₀.trace₁, r₀.trace₂] h
        rw [hl]; simp; omega

private theorem checkJoinBranches?_of_all {krate : Crate} {opaqueAdts : List TypeDeclId}
    {branches : List (SymState × List StateRelStep)} {Ω_join : SymState}
    (h : ∀ p ∈ branches, ∃ Ω_end, runStateRelTrace? krate opaqueAdts p.1 p.2 = some Ω_end ∧ Ω_end.beq Ω_join = true) :
    checkJoinBranches? krate opaqueAdts branches Ω_join = true := by
  simp only [checkJoinBranches?, List.all_eq_true]
  intro ⟨Ω_i, tr_i⟩ hmem
  obtain ⟨Ω_end, hrun, hbeq⟩ := h (Ω_i, tr_i) hmem
  simp only [hrun, hbeq]

private theorem symState_beq_refl (Ω : SymState) : Ω.beq Ω = true := by
  simp [SymState.beq]

private theorem joinBranchListFold?_check {krate : Crate} {opaqueAdts : List TypeDeclId} {collapseFuel : Nat}
    {localTyHint? : LocalId → Option SymTy}
    (rest : List SymState) (Ω_acc : SymState) (accTraces : List (List StateRelStep))
    (pref : List SymState) (hlen : accTraces.length = pref.length)
    (hpref : ∀ p ∈ pref.zip accTraces,
      ∃ Ω_end, runStateRelTrace? krate opaqueAdts p.1 p.2 = some Ω_end ∧ Ω_end.beq Ω_acc = true)
    {res : JoinBranchResult}
    (h : joinBranchListFold? krate opaqueAdts collapseFuel localTyHint? Ω_acc accTraces rest = some res) :
    checkJoinBranches? krate opaqueAdts ((pref ++ rest).zip res.traces) res.joined = true := by
  induction rest generalizing Ω_acc accTraces pref with
  | nil =>
    simp only [joinBranchListFold?, Option.some.injEq] at h; subst h
    simpa using checkJoinBranches?_of_all hpref
  | cons Ω_next tl ih =>
    simp only [joinBranchListFold?] at h
    cases hr : joinTwoStates? krate opaqueAdts Ω_acc Ω_next collapseFuel localTyHint? with
    | none => simp [hr] at h
    | some r =>
      simp only [hr] at h
      have hchk := joinTwoStates?_check hr
      simp only [checkJoinBranches?, List.all_eq_true] at hchk
      have h1 := hchk (Ω_acc, r.trace₁) (by simp)
      have h2 := hchk (Ω_next, r.trace₂) (by simp)
      cases hrun1 : runStateRelTrace? krate opaqueAdts Ω_acc r.trace₁ with
      | none => simp [hrun1] at h1
      | some Ω_end1 =>
        simp only [hrun1] at h1
        have heq1 : Ω_end1 = r.joined := SymState.beq_sound h1
        subst heq1
        cases hrun2 : runStateRelTrace? krate opaqueAdts Ω_next r.trace₂ with
        | none => simp [hrun2] at h2
        | some Ω_end2 =>
          simp only [hrun2] at h2
          have hpref' : ∀ p ∈ (pref ++ [Ω_next]).zip (accTraces.map (· ++ r.trace₁) ++ [r.trace₂]),
              ∃ Ω_end, runStateRelTrace? krate opaqueAdts p.1 p.2 = some Ω_end ∧ Ω_end.beq r.joined = true := by
            intro p hmem
            have hzip : (pref ++ [Ω_next]).zip (accTraces.map (· ++ r.trace₁) ++ [r.trace₂]) =
                (pref.zip accTraces).map (fun (s, tr) => (s, tr ++ r.trace₁)) ++ [(Ω_next, r.trace₂)] := by
              rw [List.zip_append (by simp [hlen]), List.zip_map_right]; rfl
            rw [hzip, List.mem_append, List.mem_map, List.mem_singleton] at hmem
            rcases hmem with ⟨⟨Ω₀, tr₀⟩, hm₀, heq⟩ | heq
            · subst heq
              obtain ⟨Ω_e, hrun0, hbeq0⟩ := hpref (Ω₀, tr₀) hm₀
              have heqe : Ω_e = Ω_acc := SymState.beq_sound hbeq0
              subst heqe
              exact ⟨r.joined, runStateRelTrace?_append hrun0 hrun1, h1⟩
            · subst heq
              exact ⟨Ω_end2, hrun2, h2⟩
          have hlen' : (accTraces.map (· ++ r.trace₁) ++ [r.trace₂]).length = (pref ++ [Ω_next]).length := by
            simp [hlen]
          simpa [List.append_assoc] using ih r.joined (accTraces.map (· ++ r.trace₁) ++ [r.trace₂]) (pref ++ [Ω_next]) hlen' hpref' h

theorem joinBranchList?_check {krate : Crate} {opaqueAdts : List TypeDeclId}
    {branches : List SymState} {collapseFuel : Nat} {localTyHint? : LocalId → Option SymTy}
    {res : JoinBranchResult} (h : joinBranchList? krate opaqueAdts branches collapseFuel localTyHint? = some res) :
    checkJoinBranches? krate opaqueAdts (branches.zip res.traces) res.joined = true := by
  cases branches with
  | nil => simp [joinBranchList?] at h
  | cons Ω₀ tl =>
    cases tl with
    | nil =>
      simp only [joinBranchList?, Option.some.injEq] at h; subst h
      simp [checkJoinBranches?, runStateRelTrace?, symState_beq_refl]
    | cons Ω₁ rest =>
      simp only [joinBranchList?] at h
      cases hr₀ : joinTwoStates? krate opaqueAdts Ω₀ Ω₁ collapseFuel localTyHint? with
      | none => simp [hr₀] at h
      | some r₀ =>
        simp only [hr₀] at h
        have hchk := joinTwoStates?_check hr₀
        simp only [checkJoinBranches?, List.all_eq_true] at hchk
        have h1 := hchk (Ω₀, r₀.trace₁) (by simp)
        have h2 := hchk (Ω₁, r₀.trace₂) (by simp)
        cases hrun1 : runStateRelTrace? krate opaqueAdts Ω₀ r₀.trace₁ with
        | none => simp [hrun1] at h1
        | some Ω_end1 =>
          simp only [hrun1] at h1
          cases hrun2 : runStateRelTrace? krate opaqueAdts Ω₁ r₀.trace₂ with
          | none => simp [hrun2] at h2
          | some Ω_end2 =>
            simp only [hrun2] at h2
            have hpref : ∀ p ∈ ([Ω₀, Ω₁] : List SymState).zip [r₀.trace₁, r₀.trace₂],
                ∃ Ω_end, runStateRelTrace? krate opaqueAdts p.1 p.2 = some Ω_end ∧ Ω_end.beq r₀.joined = true := by
              intro p hp
              simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
              rcases hp with rfl | rfl
              · exact ⟨Ω_end1, hrun1, h1⟩
              · exact ⟨Ω_end2, hrun2, h2⟩
            simpa using joinBranchListFold?_check rest r₀.joined [r₀.trace₁, r₀.trace₂] [Ω₀, Ω₁] rfl hpref h

end TopLevelJoin

/-! ## Section 7: Kernel `cbv` Sanity Checks (`Option<&'0 mut u32>` & 2-Region `Result<&'0 mut u32, &'1 mut u32>`) -/

section KernelCanaries

private abbrev u32Sym : SymTy := .scalar (.Integer (.Unsigned .U32))
private abbrev r0 : RegionVar := .free 0
private abbrev r1 : RegionVar := .free 1

private def mkJoinCanaryCrate : Crate :=
  let optDecl : TypeDecl :=
    { id := 0
      itemMeta := { name := "Option", shortName := "Option" }
      generics := { numRegions := 0, numTypes := 1 }
      kind := .Enum
        [ { name := "None", fields := [], discriminant := { ty := .Signed .Isize, value := 0 } }
        , { name := "Some", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 0 } }],
            discriminant := { ty := .Signed .Isize, value := 1 } } ]
      layouts := [], monoLayouts := [] }
  let resDecl : TypeDecl :=
    { id := 1
      itemMeta := { name := "Result", shortName := "Result" }
      generics := { numRegions := 0, numTypes := 2 }
      kind := .Enum
        [ { name := "Ok", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 0 } }],
            discriminant := { ty := .Signed .Isize, value := 0 } }
        , { name := "Err", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 1 } }],
            discriminant := { ty := .Signed .Isize, value := 1 } } ]
      layouts := [], monoLayouts := [] }
  { crateName := "m36_canary", targets := [], typeDecls := #[some optDecl, some resDecl]
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

/-- Canary 1 (`Option<&'0 mut u32>` — `Some(&mut x)` vs `None`):
    `inferJoinSymBTy` recovers `.adt 0 [] [.ref r0 u32Sym .Mut] [] []` (never `.erased`), and
    `joinTwoStates?` certifies both branches via `StateRelStep` traces! -/
private example :
    let Ω₁ : SymState :=
      { (SymState.empty.setLocal 0 (.live (.variant 0 1 1 [.borrowMut 10 (.int (.Unsigned .U32) 7)]))) with
        abs := [{ id := 1, regions := [r0], entries := [.loanMut 10 u32Sym] }] }
    let Ω₂ : SymState :=
      { (SymState.empty.setLocal 0 (.live (.variant 0 0 0 []))) with
        abs := [{ id := 1, regions := [r0], entries := [] }] }
    let expectedTy : SymTy := .adt 0 [] [.ref r0 u32Sym .Mut] [] []
    inferJoinSymBTy mkJoinCanaryCrate [] Ω₁ Ω₂
      (.variant 0 1 1 [.borrowMut 10 (.int (.Unsigned .U32) 7)]) (.variant 0 0 0 []) = some expectedTy ∧
    (match joinTwoStates? mkJoinCanaryCrate [] Ω₁ Ω₂ with
    | some res =>
      (match res.joined.getLocal? 0 with
       | some (.live (.symB _ ty)) => ty == expectedTy
       | _ => false) &&
      checkJoinBranches? mkJoinCanaryCrate [] [(Ω₁, res.trace₁), (Ω₂, res.trace₂)] res.joined
    | none => false) = true := by
  cbv

/-- Canary 2 (2-region `Result<&'0 mut u32, &'1 mut u32>` — `Ok(&'0 mut x)` vs `Err(&'1 mut y)`):
    `inferJoinSymBTy` recovers both `'0` and `'1` across heterogeneous enum arms, and
    `joinTwoStates?` + `joinBranchList?` collapse and certify both regions atomically! -/
private example :
    let Ω₁ : SymState :=
      { (SymState.empty.setLocal 0 (.live (.variant 1 0 0 [.borrowMut 10 (.int (.Unsigned .U32) 11)]))) with
        abs := [ { id := 1, regions := [r0], entries := [.loanMut 10 u32Sym] }
               , { id := 2, regions := [r1], entries := [] } ] }
    let Ω₂ : SymState :=
      { (SymState.empty.setLocal 0 (.live (.variant 1 1 1 [.borrowMut 20 (.int (.Unsigned .U32) 22)]))) with
        abs := [ { id := 1, regions := [r0], entries := [] }
               , { id := 2, regions := [r1], entries := [.loanMut 20 u32Sym] } ] }
    let expectedTy : SymTy := .adt 1 [] [.ref r0 u32Sym .Mut, .ref r1 u32Sym .Mut] [] []
    inferJoinSymBTy mkJoinCanaryCrate [] Ω₁ Ω₂
      (.variant 1 0 0 [.borrowMut 10 (.int (.Unsigned .U32) 11)])
      (.variant 1 1 1 [.borrowMut 20 (.int (.Unsigned .U32) 22)]) = some expectedTy ∧
    (match joinBranchList? mkJoinCanaryCrate [] [Ω₁, Ω₂] with
    | some res =>
      (match res.joined.getLocal? 0 with
       | some (.live (.symB _ ty)) => ty == expectedTy
       | _ => false) &&
      checkJoinBranches? mkJoinCanaryCrate [] ([Ω₁, Ω₂].zip res.traces) res.joined
    | none => false) = true := by
  cbv

/-- Canary 3 (`Option<&'0 u32>` shared borrow `Some(&'0 x)` vs `None` + `insideAbs` identity fast-path):
    verifies `inferJoinSymBTy` preserves `'0` on shared references and `canKeepSharedBorrowIdentical`
    succeeds for `insideAbs` shared loans. -/
private example :
    let Ω₁ : SymState :=
      { (SymState.empty.setLocal 0 (.live (.variant 0 1 1 [.borrowShr 10 u32Sym]))) with
        abs := [{ id := 1, regions := [r0], entries := [.loanShr 10 (.int (.Unsigned .U32) 5)] }] }
    let Ω₂ : SymState :=
      { (SymState.empty.setLocal 0 (.live (.variant 0 0 0 []))) with
        abs := [{ id := 1, regions := [r0], entries := [.loanShr 10 (.int (.Unsigned .U32) 5)] }] }
    let expectedTy : SymTy := .adt 0 [] [.ref r0 u32Sym .Shared] [] []
    canKeepSharedBorrowIdentical mkJoinCanaryCrate [] Ω₁ Ω₂ 10 10 u32Sym u32Sym = true ∧
    inferJoinSymBTy mkJoinCanaryCrate [] Ω₁ Ω₂
      (.variant 0 1 1 [.borrowShr 10 u32Sym]) (.variant 0 0 0 []) = some expectedTy ∧
    (match joinTwoStates? mkJoinCanaryCrate [] Ω₁ Ω₂ with
    | some res =>
      (match res.joined.getLocal? 0 with
       | some (.live (.symB _ ty)) => ty == expectedTy
       | _ => false) &&
      checkJoinBranches? mkJoinCanaryCrate [] [(Ω₁, res.trace₁), (Ω₂, res.trace₂)] res.joined
    | none => false) = true := by
  cbv

/-- Canary 4 (3-way branch join `Ok(&'0 mut x)` vs `Err(&'1 mut y)` vs `.symB σ (Result<&'0 mut u32, &'1 mut u32>)`):
    exercises `joinBranchList?`, `.symB` widening, and `[AU-2]` atomic 2-region projector cancellation. -/
private example :
    let expectedTy : SymTy := .adt 1 [] [.ref r0 u32Sym .Mut, .ref r1 u32Sym .Mut] [] []
    let Ω₁ : SymState :=
      { (SymState.empty.setLocal 0 (.live (.variant 1 0 0 [.borrowMut 10 (.int (.Unsigned .U32) 11)]))) with
        abs := [ { id := 1, regions := [r0], entries := [.loanMut 10 u32Sym] }
               , { id := 2, regions := [r1], entries := [] } ] }
    let Ω₂ : SymState :=
      { (SymState.empty.setLocal 0 (.live (.variant 1 1 1 [.borrowMut 20 (.int (.Unsigned .U32) 22)]))) with
        abs := [ { id := 1, regions := [r0], entries := [] }
               , { id := 2, regions := [r1], entries := [.loanMut 20 u32Sym] } ] }
    let Ω₃ : SymState :=
      { (SymState.empty.setLocal 0 (.live (.symB 7 expectedTy))) with
        abs := [ { id := 1, regions := [r0], entries := [.projLoans 7 expectedTy [r0]] }
               , { id := 2, regions := [r1], entries := [.projLoans 7 expectedTy [r1]] } ] }
    (match joinBranchList? mkJoinCanaryCrate [] [Ω₁, Ω₂, Ω₃] with
    | some res =>
      (res.traces.length == 3) &&
      (match res.joined.getLocal? 0 with
       | some (.live (.symB _ ty)) => ty == expectedTy
       | _ => false) &&
      checkJoinBranches? mkJoinCanaryCrate [] ([Ω₁, Ω₂, Ω₃].zip res.traces) res.joined
    | none => false) = true := by
  cbv

end KernelCanaries

end Aeneas.Sym.Checker