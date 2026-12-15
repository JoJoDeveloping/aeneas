import Proofs.Aeneas.Elab.GenTypesCore
import Proofs.Aeneas.Elab.TranslateDagAndLoops
import Proofs.Aeneas.Sym.Gen.SubstInstSigFanout

/-!
# Layer-1 Multi-Function Crate Compiler & `#aeneas_certify_crate` Command (`Aeneas.Elab.CompileCrateCore`)

Completes `M77a` atop `Proofs.Aeneas.Elab.GenTypes` and
`Proofs.Aeneas.Elab.TranslateDagAndLoops` with zero Layer-2/3 WP dependency
and total kernel-checked proofs:

1. **Section 1 — Crate-Wide Call-Graph Ordering, `CalleeSpecTable` Assembly, & Multi-Function Soundness**:
   - Computable call-dependency extraction (`collectStmtCallees` / `collectStmtsCallees`) and
     total fuel-bounded topological ordering (`topoSortSafeFuns`).
   - Signature-only `SymOracleSpec` (`mkCrateSymOracleSpec`), `CrateL1Env` (`mkCrateL1Env`),
     and `CalleeSpecTable` assembly (`mkCrateCalleeSpecTable` / `_matches`) wiring intra-crate
     certified `PolyFnITreeModel`s and `GenTypesCodec.mkCrateAdtCodec`.
   - Multi-function certified compiler (`compileCrateSafeFuns?` / `_sound` / `_borrowChecks`)
     and `drop_glue` compiler (`compileCrateDropGlues?` / `_sound` / `_borrowChecks`).
2. **Section 2 — `#aeneas_certify_crate` Command Elaborator (`compile := false`-safe, total)**:
   - `#aeneas_certify_crate <crateIdent_or_path> as <Ns> [opaque [...]] [safe [...]]`:
     emits `#aeneas_gen_types ... as <Ns>`, `<Ns>.crateL1Env`, per-function
     `<fn>_cert` / `<fn>_model` / `<fn>_borrowChecks`, and `<Ns>.crateCalleeSpecs`.
3. **Section 3 — Silent Multi-Function Crate Kernel Canaries (`0` diagnostic queries)**:
   - Exercises a self-contained multi-function crate (`MyOpt`, `bump_u32`, `call_bump_twice`,
     `opt_mut_loop`, `relay_2hop`) through `#aeneas_certify_crate`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open Aeneas.Sym
open Aeneas.Sym.Checker
open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree ITreeF)
open _root_.MiniRust.Iris (termE)

/-! ## Section 1: Call-Graph Ordering, `CalleeSpecTable` Assembly, & Crate Certification -/

section CrateCompilerCore

/-- Total lookup of `FunDecl` by `FunDeclId` inside `krate.funDecls`. -/
def cccLookupFunDecl? (krate : Crate) (fid : FunDeclId) : Option FunDecl :=
  match (krate.funDecls.toList[fid]?).join with
  | some fd =>
    if fd.id == fid then some fd
    else krate.funDecls.toList.findSome? fun fd? =>
      fd?.bind fun d => if d.id == fid then some d else none
  | none =>
    krate.funDecls.toList.findSome? fun fd? =>
      fd?.bind fun d => if d.id == fid then some d else none

private def cccDefaultFunDecl : FunDecl :=
  { id := 0
    itemMeta := { name := "<missing>", shortName := "<missing>" }
    generics := {}
    signature := { inputs := [], output := .Never }
    body := none }

/-- Total `FunDecl` accessor returning `cccDefaultFunDecl` if absent. -/
def cccGetFunDecl (krate : Crate) (fid : FunDeclId) : FunDecl :=
  (cccLookupFunDecl? krate fid).getD cccDefaultFunDecl

/-- Default list of safe function IDs in `krate` (`body.isSome && !opaqueFuns.contains fd.id`). -/
def defaultSafeFunIds (krate : Crate) (opaqueFuns : List FunDeclId := []) : List FunDeclId :=
  krate.funDecls.toList.filterMap fun fd? =>
    fd?.bind fun fd =>
      if fd.body.isSome && !opaqueFuns.contains fd.id then some fd.id else none

private def cccCalleesOfFnOperand : FnOperand → List FunDeclId
  | .Regular fp =>
    match fp.kind with
    | .Fun fid => [fid]
    | _ => []
  | _ => []

mutual
  /-- Collect all direct `FunDeclId` callees referenced in a single `Statement`. -/
  def collectStmtCallees (fuel : Nat := 64) : Statement → List FunDeclId
    | .Call c _ uw =>
      match fuel with
      | 0 => cccCalleesOfFnOperand c.func
      | fuel' + 1 => cccCalleesOfFnOperand c.func ++ collectStmtsCallees fuel' uw.statements
    | .Panic c uw =>
      match fuel with
      | 0 => cccCalleesOfFnOperand c.func
      | fuel' + 1 => cccCalleesOfFnOperand c.func ++ collectStmtsCallees fuel' uw.statements
    | .Drop _ _ _ uw =>
      match fuel with
      | 0 => []
      | fuel' + 1 => collectStmtsCallees fuel' uw.statements
    | .Switch _ branches =>
      match fuel with
      | 0 => []
      | fuel' + 1 => collectBlockListCallees fuel' branches
    | .Loop body =>
      match fuel with
      | 0 => []
      | fuel' + 1 => collectStmtsCallees fuel' body.statements
    | _ => []

  /-- Collect all direct `FunDeclId` callees referenced in a `List Statement`. -/
  def collectStmtsCallees (fuel : Nat := 64) : List Statement → List FunDeclId
    | [] => []
    | s :: ss =>
      match fuel with
      | 0 => []
      | fuel' + 1 => collectStmtCallees fuel' s ++ collectStmtsCallees fuel' ss

  /-- Collect all direct `FunDeclId` callees referenced across `Switch` branches. -/
  def collectBlockListCallees (fuel : Nat := 64) : List Block → List FunDeclId
    | [] => []
    | b :: bs =>
      match fuel with
      | 0 => []
      | fuel' + 1 => collectStmtsCallees fuel' b.statements ++ collectBlockListCallees fuel' bs
end

/-- Direct callees of a `FunDecl`'s body (deduplicated). -/
def collectBodyCallees (fd : FunDecl) : List FunDeclId :=
  match fd.body with
  | none => []
  | some sb => (collectStmtsCallees 64 sb.body.statements).eraseDups

private def cccTopoVisitAux (krate : Crate) (safeSet : List FunDeclId) :
    Nat → List FunDeclId → List FunDeclId → List FunDeclId → List FunDeclId →
    List FunDeclId × List FunDeclId
  | 0, _, _, visited, acc => (visited, acc)
  | _, [], _, visited, acc => (visited, acc)
  | fuel + 1, fid :: rest, active, visited, acc =>
    if visited.contains fid || !safeSet.contains fid then
      cccTopoVisitAux krate safeSet fuel rest active visited acc
    else
      let callees := match cccLookupFunDecl? krate fid with
        | some fd =>
          (collectBodyCallees fd).filter fun c =>
            safeSet.contains c && !visited.contains c && !active.contains c && c != fid
        | none => []
      if callees.isEmpty then
        cccTopoVisitAux krate safeSet fuel rest active (fid :: visited) (fid :: acc)
      else
        let (visited', acc') :=
          cccTopoVisitAux krate safeSet fuel callees (fid :: active) visited acc
        let visited'' := if visited'.contains fid then visited' else fid :: visited'
        let acc'' := if acc'.contains fid then acc' else fid :: acc'
        cccTopoVisitAux krate safeSet fuel rest active visited'' acc''

/-- Total fuel-bounded topological ordering of `safeFunIds` (callees appear before callers). -/
def topoSortSafeFuns (krate : Crate) (safeFunIds : List FunDeclId) : List FunDeclId :=
  let uniqueIds := safeFunIds.eraseDups
  let fuel := uniqueIds.length * (uniqueIds.length + 2) + 16
  (cccTopoVisitAux krate uniqueIds fuel uniqueIds [] [] []).2.reverse

section Mode1IntraCrateBridge

private theorem ccc_map_attach_eq {α β : Type _} (xs : List α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (f x :: ·) ih

private theorem ccc_map_attach_snd_eq {α β γ : Type _} (xs : List (α × β)) (f : β → γ) :
    (xs.attach.map fun ⟨⟨a, b⟩, _⟩ => (a, f b)) = xs.map fun (a, b) => (a, f b) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg ((p.1, f p.2) :: ·) ih

private theorem ccc_findSome?_assoc_map {α : Type} (xs : List (AssocTypeId × α))
    (f : α → α) (g₁ g₂ : α → Type) (aid : AssocTypeId)
    (h : ∀ p ∈ xs, g₁ (f p.2) = g₂ p.2) :
    ((xs.map fun p => (p.1, f p.2)).attach.findSome? fun p => if p.1.1 == aid then some (g₁ p.1.2) else none) =
    (xs.attach.findSome? fun p => if p.1.1 == aid then some (g₂ p.1.2) else none) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a, x⟩
    rw [List.map_cons, List.attach_cons, List.attach_cons, List.findSome?_cons, List.findSome?_cons,
      List.findSome?_map, List.findSome?_map]
    dsimp only [Function.comp_def]
    by_cases ha : (a == aid) = true
    · simp [ha, h (a, x) (.head _)]
    · have hbf : (a == aid) = false := Bool.eq_false_iff.mpr ha
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => h q (.tail _ hq))

private theorem ccc_flatMap_attach_eq {α β : Type _} (xs : List α) (g : α → List β) :
    (xs.attach.flatMap fun x => g x.val) = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (g x ++ ·) ih

private theorem ccc_flatMap_attach_snd_eq {α β γ : Type _} (xs : List (α × β)) (g : β → List γ) :
    (xs.attach.flatMap fun x => g x.val.2) = xs.flatMap (fun x => g x.2) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact congrArg (g p.2 ++ ·) ih

private theorem ccc_flatMap_eq_of_mem {α β : Type _} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons]
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

mutual
  private theorem ccc_allTraitClauses_substRegion (f : RegionVar → RegionVar) (tr : SymTraitRef) :
      (tr.substRegion f).allTraitClauses = tr.allTraitClauses := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion, SymTraitRef.allTraitClauses]
    | parentClause b _ | itemClause b _ _ =>
      subst htr
      simpa [SymTraitRef.substRegion, SymTraitRef.allTraitClauses] using ccc_allTraitClauses_substRegion f b
    | traitImpl id rs ts cs trs =>
      subst htr; simp only [SymTraitRef.substRegion, SymTraitRef.allTraitClauses]
      rw [ccc_flatMap_attach_eq _ SymTy.allTraitClauses,
          ccc_flatMap_attach_eq _ SymTraitRef.allTraitClauses,
          ccc_flatMap_attach_eq ts SymTy.allTraitClauses,
          ccc_flatMap_attach_eq trs SymTraitRef.allTraitClauses,
          ccc_map_attach_eq ts (SymTy.substRegion f),
          ccc_map_attach_eq trs (SymTraitRef.substRegion f),
          List.flatMap_map, List.flatMap_map]
      exact congr (congrArg (· ++ ·) (ccc_flatMap_eq_of_mem fun t ht => by
          have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
          exact cccSymTy_allTraitClauses_substRegion f t))
        (ccc_flatMap_eq_of_mem fun r hr => by
          have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
            SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
          exact ccc_allTraitClauses_substRegion f r)
    | builtinOrAuto tid assocTys =>
      subst htr; simp only [SymTraitRef.substRegion, SymTraitRef.allTraitClauses]
      rw [ccc_flatMap_attach_snd_eq _ SymTy.allTraitClauses,
          ccc_flatMap_attach_snd_eq assocTys SymTy.allTraitClauses,
          ccc_map_attach_snd_eq assocTys (SymTy.substRegion f),
          List.flatMap_map]
      exact ccc_flatMap_eq_of_mem fun ⟨aid, t⟩ ht => by
        have h1 : sizeOf t < sizeOf (aid, t) := by simp_wf; omega
        have h2 := list_mem_sizeOf_lt ht
        have : sizeOf t < 1 + tid + sizeOf assocTys := by omega
        exact cccSymTy_allTraitClauses_substRegion f t
  termination_by sizeOf tr

  private theorem cccSymTy_allTraitClauses_substRegion (f : RegionVar → RegionVar) (t : SymTy) :
      (t.substRegion f).allTraitClauses = t.allTraitClauses := by
    cases ht : t with
    | scalar _ | typeVar _ | never | fnDef _ _ => simp [SymTy.substRegion, SymTy.allTraitClauses]
    | tuple elems =>
      subst ht; simp only [SymTy.substRegion, SymTy.allTraitClauses]
      rw [ccc_flatMap_attach_eq _ SymTy.allTraitClauses,
          ccc_flatMap_attach_eq elems SymTy.allTraitClauses,
          ccc_map_attach_eq elems (SymTy.substRegion f), List.flatMap_map]
      exact ccc_flatMap_eq_of_mem fun e he => by
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        exact cccSymTy_allTraitClauses_substRegion f e
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ | ref _ e _ =>
      subst ht; simpa [SymTy.substRegion, SymTy.allTraitClauses] using cccSymTy_allTraitClauses_substRegion f e
    | fnPtr inputs output =>
      subst ht; simp only [SymTy.substRegion, SymTy.allTraitClauses]
      rw [ccc_flatMap_attach_eq _ SymTy.allTraitClauses,
          ccc_flatMap_attach_eq inputs SymTy.allTraitClauses,
          ccc_map_attach_eq inputs (SymTy.substRegion f), List.flatMap_map]
      congr 1
      · exact ccc_flatMap_eq_of_mem fun e he => by
          have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
          exact cccSymTy_allTraitClauses_substRegion f e
      · exact cccSymTy_allTraitClauses_substRegion f output
    | adt id rs ts cs trs =>
      subst ht; simp only [SymTy.substRegion, SymTy.allTraitClauses]
      rw [ccc_flatMap_attach_eq _ SymTy.allTraitClauses,
          ccc_flatMap_attach_eq _ SymTraitRef.allTraitClauses,
          ccc_flatMap_attach_eq ts SymTy.allTraitClauses,
          ccc_flatMap_attach_eq trs SymTraitRef.allTraitClauses,
          ccc_map_attach_eq ts (SymTy.substRegion f),
          ccc_map_attach_eq trs (SymTraitRef.substRegion f),
          List.flatMap_map, List.flatMap_map]
      congr 1
      · exact ccc_flatMap_eq_of_mem fun e he => by
          have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
          exact cccSymTy_allTraitClauses_substRegion f e
      · exact ccc_flatMap_eq_of_mem fun r hr => by
          have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
          exact ccc_allTraitClauses_substRegion f r
    | traitType tr _ =>
      subst ht; simpa [SymTy.substRegion, SymTy.allTraitClauses] using ccc_allTraitClauses_substRegion f tr
  termination_by sizeOf t
end

private theorem ccc_resolveTraitDict?_eq_none_of_noClauses {Eff : Effect.{0}} {krate : Crate}
    {nt nc : Nat} {tyC : Fin nt → Type} {cV : Fin nc → Int} {lay : Fin nt → RustLayout}
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) :
    ∀ tr : SymTraitRef, tr.allTraitClauses = [] → resolveTraitDict? cd? tr = none
  | .clause _, h => by simp [SymTraitRef.allTraitClauses] at h
  | .selfId, _ => rfl
  | .traitImpl _ _ _ _ _, _ | .builtinOrAuto _ _, _ => by
    simp [resolveTraitDict?]
  | .parentClause b _, h | .itemClause b _ _, h => by
    simp only [SymTraitRef.allTraitClauses] at h
    simp [resolveTraitDict?, ccc_resolveTraitDict?_eq_none_of_noClauses cd? b h]

private theorem ccc_resolveTraitDict?_substGenerics_eq_none {Eff : Effect.{0}} {krate : Crate}
    {nt nc : Nat} {tyC : Fin nt → Type} {cV : Fin nc → Int} {lay : Fin nt → RustLayout}
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay))
    (regArgs : List RegionVar) (tyArgs : List SymTy) :
    ∀ tr : SymTraitRef, tr.allTraitClauses = [] →
      resolveTraitDict? cd? (tr.substGenerics regArgs tyArgs []) = none
  | .clause _, h => by simp [SymTraitRef.allTraitClauses] at h
  | .selfId, _ => by simp [SymTraitRef.substGenerics, resolveTraitDict?]
  | .traitImpl _ _ _ _ _, _ | .builtinOrAuto _ _, _ => by
    simp [SymTraitRef.substGenerics, resolveTraitDict?]
  | .parentClause b _, h | .itemClause b _ _, h => by
    simp only [SymTraitRef.allTraitClauses] at h
    simp only [SymTraitRef.substGenerics, resolveTraitDict?]
    rw [ccc_resolveTraitDict?_substGenerics_eq_none cd? regArgs tyArgs b h]; rfl

private theorem ccc_evalHiCarrierCore_tuple {Eff : Effect.{0}}
    (krate : Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat) (elems : List SymTy) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.tuple elems) =
      rightProdType (elems.map (evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel)) := by
  rw [show evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.tuple elems) =
      rightProdType (elems.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel e)
    from by rw [evalHiCarrierCore.eq_def], ccc_map_attach_eq]

private theorem ccc_evalHiCarrierCore_fnPtr {Eff : Effect.{0}}
    (krate : Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat) (inputs : List SymTy) (output : SymTy) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.fnPtr inputs output) =
      (rightProdType (inputs.map (evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel)) →
        evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel output) := by
  rw [show evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.fnPtr inputs output) =
      (rightProdType (inputs.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel e) →
        evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel output)
    from by rw [evalHiCarrierCore.eq_def], ccc_map_attach_eq]

private theorem ccc_evalHiCarrierCore_adt_congr {Eff : Effect.{0}}
    (krate : Crate) {nt₁ nc₁ nt₂ nc₂ : Nat}
    (tyC₁ : Fin nt₁ → Type) (cV₁ : Fin nc₁ → Int) (lay₁ : Fin nt₁ → RustLayout) (cd₁? : TraitClauseId → Option (TraitClauseDict Eff krate tyC₁ cV₁ lay₁))
    (tyC₂ : Fin nt₂ → Type) (cV₂ : Fin nc₂ → Int) (lay₂ : Fin nt₂ → RustLayout) (cd₂? : TraitClauseId → Option (TraitClauseDict Eff krate tyC₂ cV₂ lay₂))
    (adtMap : AdtCarrierMap) (fuel : Nat) (id : TypeDeclId) (rs₁ rs₂ : List RegionVar) (ts₁ ts₂ : List SymTy) (cs : List Int) (trs₁ trs₂ : List SymTraitRef)
    (h : ts₁.map (evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel) = ts₂.map (evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel)) :
    evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel (.adt id rs₁ ts₁ cs trs₁) =
      evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel (.adt id rs₂ ts₂ cs trs₂) := by
  let evalAdt := fun (argCarriers : List Type) =>
    match adtMap id argCarriers cs with
    | some T => T
    | none => match (krate.typeDecls[id]?).join with
      | some td => if isVecTypeDecl krate td then List (argCarriers.headD Unit) else if isArcTypeDecl krate td then argCarriers.headD Unit
        else if isCellTypeDecl krate td then CellId else if isSpinMutexTypeDecl krate td then MutexId else Unit
      | none => Unit
  have h1 : evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel (.adt id rs₁ ts₁ cs trs₁) =
      evalAdt (ts₁.map (evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel)) := by
    rw [show evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel (.adt id rs₁ ts₁ cs trs₁) =
        evalAdt (ts₁.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel e)
      from by rw [evalHiCarrierCore.eq_def]; rfl, ccc_map_attach_eq]
  have h2 : evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel (.adt id rs₂ ts₂ cs trs₂) =
      evalAdt (ts₂.map (evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel)) := by
    rw [show evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel (.adt id rs₂ ts₂ cs trs₂) =
        evalAdt (ts₂.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel e)
      from by rw [evalHiCarrierCore.eq_def]; rfl, ccc_map_attach_eq]
  rw [h1, h2, h]

private theorem ccc_evalHiCarrierCore_builtinOrAuto {Eff : Effect.{0}}
    (krate : Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat) (tid : TraitDeclId)
    (assocTys : List (AssocTypeId × SymTy)) (aid : AssocTypeId) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.traitType (.builtinOrAuto tid assocTys) aid) =
      (assocTys.attach.findSome? fun p => if p.1.1 == aid then some (evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel p.1.2) else none).getD Unit := by
  rw [evalHiCarrierCore.eq_def]

private theorem ccc_evalHiCarrierCore_substGenerics_noClauses {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Reg.Crate) {nt_p nc_p nt_c nc_c : Nat}
    (tyCarriers_p : Fin nt_p → Type) (constVals_p : Fin nc_p → Int) (layouts_p : Fin nt_p → RustLayout)
    (clauseDict_p? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers_p constVals_p layouts_p))
    (tyCarriers_c : Fin nt_c → Type) (constVals_c : Fin nc_c → Int) (layouts_c : Fin nt_c → RustLayout)
    (clauseDict_c? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers_c constVals_c layouts_c))
    (adtMap : AdtCarrierMap) (fuel : Nat) (regArgs : List RegionVar) (tyArgs : List SymTy)
    (hty : ∀ (vid : Nat) (h : vid < nt_p), ∃ u, tyArgs[vid]? = some u ∧
      evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel u = tyCarriers_p ⟨vid, h⟩)
    (t : SymTy) (hno : Gen.instSigGTyHasNoTraitImpl t = true)
    (hclauses : t.allTraitClauses = []) (htv : ∀ vid ∈ t.allTypeVars, vid < nt_p) :
    evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel
        (t.substGenerics regArgs tyArgs []) =
      evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel t := by
  cases ht : t with
  | scalar s =>
    simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    cases s with | Integer i => cases i <;> rfl | Bool => rfl | Char => rfl | Float _ => rfl
  | rawPtr _ _ | fnDef _ _ | never =>
    simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
  | typeVar vid =>
    rw [ht] at htv
    have hlt := htv vid (by simp [SymTy.allTypeVars]); obtain ⟨u, hget, hu⟩ := hty vid hlt
    rw [SymTy.substGenerics, hget]; dsimp only [Option.getD]; rw [hu]; symm; rw [evalHiCarrierCore.eq_def]; simp [hlt]
  | array e _ =>
    rw [ht] at hno hclauses htv; simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact congrArg List (ccc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e
      (by simpa [Gen.instSigGTyHasNoTraitImpl] using hno)
      (by simpa [SymTy.allTraitClauses] using hclauses) (by simpa [SymTy.allTypeVars] using htv))
  | slice e =>
    rw [ht] at hno hclauses htv; simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact congrArg List (ccc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e
      (by simpa [Gen.instSigGTyHasNoTraitImpl] using hno)
      (by simpa [SymTy.allTraitClauses] using hclauses) (by simpa [SymTy.allTypeVars] using htv))
  | box e | ref _ e _ | pattern e _ =>
    rw [ht] at hno hclauses htv; simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact ccc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e
      (by simpa [Gen.instSigGTyHasNoTraitImpl] using hno)
      (by simpa [SymTy.allTraitClauses] using hclauses) (by simpa [SymTy.allTypeVars] using htv)
  | tuple elems =>
    rw [ht] at hno hclauses htv
    simp only [Gen.instSigGTyHasNoTraitImpl] at hno
    have hno' : ∀ e ∈ elems, Gen.instSigGTyHasNoTraitImpl e = true := by
      simpa [List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] using hno
    have hcl' : ∀ e ∈ elems, e.allTraitClauses = [] := by
      simpa [SymTy.allTraitClauses, ccc_flatMap_attach_eq, List.flatMap_eq_nil_iff] using hclauses
    rw [SymTy.substGenerics, ccc_map_attach_eq elems (SymTy.substGenerics regArgs tyArgs []),
      ccc_evalHiCarrierCore_tuple, ccc_evalHiCarrierCore_tuple, List.map_map]
    congr 1; refine List.map_congr_left fun e he => ?_; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact ccc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e (hno' e he) (hcl' e he)
      (fun v hv => htv v (by simp only [SymTy.allTypeVars, ccc_flatMap_attach_eq, List.mem_flatMap]; exact ⟨e, he, hv⟩))
  | fnPtr inputs output =>
    rw [ht] at hno hclauses htv
    simp only [Gen.instSigGTyHasNoTraitImpl, Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at hno
    simp only [SymTy.allTraitClauses, ccc_flatMap_attach_eq, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hclauses
    rw [SymTy.substGenerics, ccc_map_attach_eq inputs (SymTy.substGenerics regArgs tyArgs []),
      ccc_evalHiCarrierCore_fnPtr, ccc_evalHiCarrierCore_fnPtr, List.map_map]
    have hin : List.map (evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel ∘
        SymTy.substGenerics regArgs tyArgs []) inputs =
        List.map (evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel) inputs :=
      List.map_congr_left fun e he => by
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact ccc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
          tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e (hno.1 e he) (hclauses.1 e he)
          (fun v hv => htv v (by simp only [SymTy.allTypeVars, ccc_flatMap_attach_eq, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hv⟩))
    have hout := ccc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty output hno.2 hclauses.2
      (fun v hv => htv v (by simp only [SymTy.allTypeVars, ccc_flatMap_attach_eq, List.mem_append]; exact Or.inr hv))
    rw [hin, hout]
  | adt id rs ts cs trs =>
    rw [ht] at hno hclauses htv
    simp only [Gen.instSigGTyHasNoTraitImpl, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall] at hno
    simp only [SymTy.allTraitClauses, ccc_flatMap_attach_eq, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hclauses
    rw [SymTy.substGenerics, ccc_map_attach_eq ts (SymTy.substGenerics regArgs tyArgs [])]
    refine ccc_evalHiCarrierCore_adt_congr krate tyCarriers_c constVals_c layouts_c clauseDict_c?
      tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel id _ rs _ ts cs _ trs ?_
    rw [List.map_map]; exact List.map_congr_left fun e he => by
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      exact ccc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
        tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty e (hno e he) (hclauses.1 e he)
        (fun v hv => htv v (by simp only [SymTy.allTypeVars, ccc_flatMap_attach_eq, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hv⟩))
  | traitType tr aid =>
    rw [ht] at hno hclauses htv
    simp only [Gen.instSigGTyHasNoTraitImpl] at hno
    simp only [SymTy.allTraitClauses] at hclauses
    cases htr_c : tr with
    | traitImpl _ _ _ _ _ => rw [htr_c] at hno; simp [Gen.instSigGTraitHasNoTraitImpl] at hno
    | selfId => simp [SymTy.substGenerics, SymTraitRef.substGenerics]; rw [evalHiCarrierCore.eq_def]; symm; rw [evalHiCarrierCore.eq_def]
    | clause _ => rw [htr_c] at hclauses; simp [SymTraitRef.allTraitClauses] at hclauses
    | parentClause b_tr _ | itemClause b_tr _ _ =>
      subst htr_c
      simp only [SymTraitRef.allTraitClauses] at hclauses
      have hL := ccc_resolveTraitDict?_substGenerics_eq_none clauseDict_c? regArgs tyArgs b_tr hclauses
      have hR := ccc_resolveTraitDict?_eq_none_of_noClauses clauseDict_p? b_tr hclauses
      rw [SymTy.substGenerics, SymTraitRef.substGenerics]
      conv => lhs; rw [evalHiCarrierCore.eq_def]
      conv => rhs; rw [evalHiCarrierCore.eq_def]
      simp only [resolveTraitDict?, hL, hR]; rfl
    | builtinOrAuto tid assocTys =>
      rw [htr_c] at hno hclauses htv
      simp only [Gen.instSigGTraitHasNoTraitImpl, List.all_eq_true] at hno
      simp only [SymTraitRef.allTraitClauses, ccc_flatMap_attach_snd_eq, List.flatMap_eq_nil_iff] at hclauses
      rw [SymTy.substGenerics, SymTraitRef.substGenerics, ccc_map_attach_snd_eq assocTys (SymTy.substGenerics regArgs tyArgs []),
        ccc_evalHiCarrierCore_builtinOrAuto, ccc_evalHiCarrierCore_builtinOrAuto]
      exact congrArg (Option.getD · Unit) (ccc_findSome?_assoc_map assocTys (SymTy.substGenerics regArgs tyArgs [])
        (evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel)
        (evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel) aid
        fun ⟨aid₀, t₀⟩ ht₀ => by
          have : sizeOf t₀ < sizeOf (SymTy.traitType (SymTraitRef.builtinOrAuto tid assocTys) aid) :=
            Nat.lt_of_lt_of_le (SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht₀) (by simp only [SymTy.traitType.sizeOf_spec]; omega)
          exact ccc_evalHiCarrierCore_substGenerics_noClauses krate tyCarriers_p constVals_p layouts_p clauseDict_p?
            tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs hty t₀
            (hno ⟨(aid₀, t₀), ht₀⟩ (List.mem_attach _ _)) (hclauses (aid₀, t₀) ht₀)
            (fun v hv => htv v (by simp only [SymTy.allTypeVars, SymTraitRef.allTypeVars, List.mem_flatMap]; exact ⟨⟨(aid₀, t₀), ht₀⟩, List.mem_attach _ _, hv⟩)))
termination_by sizeOf t

private theorem ccc_evalHiCarrier_substSymTy_noClauses {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Reg.Crate) (fd_poly fd_inst : MiniRust.LLBC.Reg.FunDecl) (gs : Gen.GenSubst)
    (hnt_le : fd_poly.generics.numTypes ≤ gs.numTypes)
    (tyCarriers_c : Fin fd_inst.generics.numTypes → Type) (constVals_c : Fin fd_inst.generics.numConsts → Int)
    (layouts_c : Fin fd_inst.generics.numTypes → RustLayout) (dicts_c : TraitDictTuple Eff krate fd_inst tyCarriers_c constVals_c layouts_c)
    (constVals_p : Fin fd_poly.generics.numConsts → Int) (layouts_p : Fin fd_poly.generics.numTypes → RustLayout)
    (adtMap : AdtCarrierMap)
    (dicts_p : TraitDictTuple Eff krate fd_poly
      (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap 64) constVals_p layouts_p)
    (τ : SymTy) (hno : Gen.instSigGTyHasNoTraitImpl τ = true)
    (hclauses : τ.allTraitClauses = []) (htv : ∀ vid ∈ τ.allTypeVars, vid < fd_poly.generics.numTypes) :
    evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.substSymTy 0 τ) adtMap 64 =
      evalHiCarrier krate fd_poly
        (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap 64)
        constVals_p (layouts := layouts_p) dicts_p τ adtMap 64 := by
  dsimp only [evalHiCarrier, Gen.GenSubst.substSymTy, Gen.GenSubst.trArgs, List.range_zero, List.map_nil]
  have h1 := ccc_evalHiCarrierCore_substGenerics_noClauses krate
    (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap 64)
    constVals_p layouts_p (TraitDictTupleAux.get? fd_poly.generics.numTraitClauses dicts_p)
    tyCarriers_c constVals_c layouts_c (TraitDictTupleAux.get? fd_inst.generics.numTraitClauses dicts_c)
    adtMap 64 gs.regArgs gs.tyArgs
    (fun vid h => ⟨gs.tySubst vid, by simp [gs.getElem?_tyArgs, Nat.lt_of_lt_of_le h hnt_le], rfl⟩)
    (τ.substRegion gs.substBodyRegion) (Gen.instSigGTyHasNoTraitImpl_substRegion gs.substBodyRegion τ hno)
    (by rw [cccSymTy_allTraitClauses_substRegion]; exact hclauses)
    (by simpa [Gen.SymTy.allTypeVars_substRegion] using htv)
  have h2 := Gen.evalHiCarrierCore_substRegion krate
    (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap 64)
    constVals_p layouts_p (TraitDictTupleAux.get? fd_poly.generics.numTraitClauses dicts_p) adtMap 64 gs.substBodyRegion τ hno
  exact h1.trans h2

private def cccListNodupB {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && cccListNodupB xs

private theorem cccListNodupB_sound {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {xs : List α}, cccListNodupB xs = true → xs.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    simp only [cccListNodupB, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.mpr ⟨fun hm => ?_, cccListNodupB_sound h.2⟩
    have hc : xs.contains x = true := List.contains_iff_mem.mpr hm
    rw [hc] at h; cases h.1

/-- Layout helper mapping `SymTy` (for Mode-1 polymorphic type arguments) into `RustLayout`. -/
def cccLayoutOfSymTy (krate : Crate) (layouts_c : Nat → RustLayout) : Nat → SymTy → RustLayout
  | 0, _ => { size := 0, align := 1 }
  | fuel' + 1, ty =>
    match ty with
    | .scalar .Bool => { size := 1, align := 1 }
    | .scalar .Char => { size := 4, align := 4 }
    | .scalar (.Integer it) =>
      let b := it.byteSize 8
      { size := b, align := b }
    | .scalar (.Float nm) =>
      if nm == "f64" then { size := 8, align := 8 } else { size := 4, align := 4 }
    | .rawPtr _ _ | .ref _ _ _ | .box _ => { size := 8, align := 8 }
    | .fnDef _ _ | .never | .fnPtr _ _ => { size := 0, align := 1 }
    | .typeVar w => layouts_c w
    | .pattern base _ => cccLayoutOfSymTy krate layouts_c fuel' base
    | .array e len =>
      let l := cccLayoutOfSymTy krate layouts_c fuel' e
      { size := l.size * len, align := l.align }
    | _ => { size := 0, align := 1 }

/-- Lower call-site `fp.generics` (`GenericArgs`) into a Mode-1 `GenSubst` for `fd_callee`,
    mapping Charon-`.Erased` local borrow slots to distinct synthetic `.body (1000000 + i)` regions. -/
def cccMkMode1GenSubst (fd_callee : FunDecl) (fp : FnPtr) (tyArgs : List SymTy) : Gen.GenSubst where
  numRegions := fd_callee.generics.numRegions
  numTypes := fd_callee.generics.numTypes
  numConsts := 0
  numTraitClauses := 0
  regSubst := fun rid =>
    match fp.generics.regions[rid]? with
    | some r =>
      let r' := (RegionVar.ofLLBCRegion r).normalizeSig
      if r' == .erased then .body (1000000 + rid) else r'
    | none => .body (1000000 + rid)
  tySubst := fun vid => tyArgs[vid]?.getD (.typeVar vid)

/-- Check that caller and callee slot lists agree pointwise up to `gs.substSymTy 0` and `.eraseSlotTy`. -/
def cccSlotListMatchesSubst (gs : Gen.GenSubst) (ts_call ts_callee : List SymTy) : Bool :=
  ts_call.length == ts_callee.length &&
  (ts_call.zip ts_callee).all fun (t_c, t_p) =>
    Gen.instSigGTyHasNoTraitImpl t_p &&
    t_p.allTraitClauses.isEmpty &&
    t_p.allTypeVars.all (· < gs.numTypes) &&
    t_c.eraseSlotTy == (gs.substSymTy 0 t_p).eraseSlotTy

/-- Check full `BackClosureTuple` compatibility between `info_callee` and `info_call`. -/
def cccMode1BackSlotsMatch (gs : Gen.GenSubst) (info_callee info_call : InferredSigSlots) : Bool :=
  (info_call.sig.hasNonStaticMutSignature == info_callee.sig.hasNonStaticMutSignature) &&
  (info_call.outlivesDagOrder == info_callee.outlivesDagOrder.map gs.mapRegionSingle) &&
  info_callee.outlivesDagOrder.all fun ρ =>
    let ρ' := gs.mapRegionSingle ρ
    (info_call.sig.nestedInnerRegions.contains ρ' == info_callee.sig.nestedInnerRegions.contains ρ) &&
    (if info_callee.sig.nestedInnerRegions.contains ρ then
       cccSlotListMatchesSubst gs (pipeInSlotTysAt info_call ρ') (pipeInSlotTysAt info_callee ρ) &&
       cccSlotListMatchesSubst gs (pipeOutSlotTysAt info_call ρ') (pipeOutSlotTysAt info_callee ρ)
     else true) &&
    cccSlotListMatchesSubst gs (mainInSlotTysAt info_call ρ') (mainInSlotTysAt info_callee ρ) &&
    cccSlotListMatchesSubst gs (mainOutSlotTysAt info_call ρ') (mainOutSlotTysAt info_callee ρ)

private theorem cccSlotListMatchesSubst_map_carrier_eq
    {Eff : Effect.{0}} {krate : Crate} {fd_caller fd_callee : FunDecl} {adtMap : AdtCarrierMap}
    (ctx : PolyTyCtx Eff krate fd_caller) (gs : Gen.GenSubst)
    (hnt_le : fd_callee.generics.numTypes ≤ gs.numTypes) (hgs_nt : gs.numTypes = fd_callee.generics.numTypes)
    (hadt : ctx.adtMap = adtMap)
    (cv_p : Fin fd_callee.generics.numConsts → Int) (lay_p : Fin fd_callee.generics.numTypes → RustLayout)
    (dicts_p : TraitDictTuple Eff krate fd_callee
      (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
      cv_p lay_p) :
    ∀ (ts_call ts_callee : List SymTy),
      cccSlotListMatchesSubst gs ts_call ts_callee = true →
      ts_call.map ctx.carrier =
        ts_callee.map (evalHiCarrier krate fd_callee
          (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
          cv_p (layouts := lay_p) dicts_p · adtMap 64)
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp [cccSlotListMatchesSubst] at h
  | t_c :: cs, t_p :: ps, h => by
    simp only [cccSlotListMatchesSubst, List.length_cons, Nat.succ.injEq, List.zip_cons_cons,
      List.all_cons, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.isEmpty_iff, decide_eq_true_eq] at h
    rcases h with ⟨hlen, ⟨⟨⟨hno, hcl⟩, htv⟩, hEq⟩, htl⟩
    have ih := cccSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p cs ps (by
      simp only [cccSlotListMatchesSubst, hlen, Bool.and_eq_true, List.all_eq_true,
        List.isEmpty_iff, beq_iff_eq, decide_eq_true_eq]
      exact ⟨trivial, fun ⟨a, b⟩ hab => htl (a, b) hab⟩)
    have hc₁ : ctx.carrier t_c =
        evalHiCarrier krate fd_callee
          (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
          cv_p (layouts := lay_p) dicts_p t_p adtMap 64 := by
      have ha : ctx.carrier t_c = ctx.carrier (gs.substSymTy 0 t_p) :=
        ctx.carrier_eq_of_eraseSlotTy_eq hEq
      have hb : ctx.carrier (gs.substSymTy 0 t_p) =
          evalHiCarrier krate fd_callee
            (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
            cv_p (layouts := lay_p) dicts_p t_p adtMap 64 := by
        dsimp only [PolyTyCtx.carrier]
        rw [hadt]
        exact ccc_evalHiCarrier_substSymTy_noClauses krate fd_callee fd_caller gs hnt_le
          ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts cv_p lay_p adtMap dicts_p
          t_p hno hcl (fun vid hv => hgs_nt ▸ htv vid hv)
      exact ha.trans hb
    simp only [List.map_cons, hc₁, ih]

private theorem cccMode1BackSlotsMatch_eq
    {Eff : Effect.{0}} {krate : Crate} {fd_caller fd_callee : FunDecl} {adtMap : AdtCarrierMap}
    (ctx : PolyTyCtx Eff krate fd_caller) (gs : Gen.GenSubst)
    (hnt_le : fd_callee.generics.numTypes ≤ gs.numTypes) (hgs_nt : gs.numTypes = fd_callee.generics.numTypes)
    (hadt : ctx.adtMap = adtMap)
    (cv_p : Fin fd_callee.generics.numConsts → Int) (lay_p : Fin fd_callee.generics.numTypes → RustLayout)
    (dicts_p : TraitDictTuple Eff krate fd_callee
      (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
      cv_p lay_p)
    {info_callee info_call : InferredSigSlots}
    (hm : cccMode1BackSlotsMatch gs info_callee info_call = true) :
    info_call.sig.hasNonStaticMutSignature = info_callee.sig.hasNonStaticMutSignature ∧
    BackClosureTuple Eff krate fd_callee
        (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
        cv_p dicts_p info_callee adtMap =
      BackClosureTuple Eff krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts info_call ctx.adtMap := by
  simp only [cccMode1BackSlotsMatch, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hm
  rcases hm with ⟨⟨hmut, hord⟩, hregs⟩
  refine ⟨hmut, ?_⟩
  dsimp only [BackClosureTuple]
  rw [hord, List.map_map]
  refine congrArg rightProdType (List.map_congr_left fun ρ hρ => ?_)
  dsimp only [Function.comp_def]
  have hreg := hregs ρ hρ
  rcases hreg with ⟨⟨⟨hni, hpipe⟩, hmin⟩, hmout⟩
  have hMainIn := cccSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p
    (mainInSlotTysAt info_call (gs.mapRegionSingle ρ)) (mainInSlotTysAt info_callee ρ) hmin
  have hMainOut := cccSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p
    (mainOutSlotTysAt info_call (gs.mapRegionSingle ρ)) (mainOutSlotTysAt info_callee ρ) hmout
  have hMain : BackSlotClosure Eff krate fd_callee
        (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
        cv_p dicts_p (mainInSlotTysAt info_callee ρ) (mainOutSlotTysAt info_callee ρ) adtMap =
      BackSlotClosure Eff krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts
        (mainInSlotTysAt info_call (gs.mapRegionSingle ρ)) (mainOutSlotTysAt info_call (gs.mapRegionSingle ρ)) ctx.adtMap := by
    dsimp only [BackSlotClosure]
    unfold PolyTyCtx.carrier at hMainIn hMainOut
    rw [hadt] at hMainIn hMainOut ⊢
    rw [← hMainIn, ← hMainOut]
  dsimp only [BackRegionClosure]
  cases hni_c : info_callee.sig.nestedInnerRegions.contains ρ
  · have hni_call : info_call.sig.nestedInnerRegions.contains (gs.mapRegionSingle ρ) = false := hni.trans hni_c
    simp only [hni_call, Bool.false_eq_true, ↓reduceIte, hMain]
  · have hni_call : info_call.sig.nestedInnerRegions.contains (gs.mapRegionSingle ρ) = true := hni.trans hni_c
    simp only [hni_c, ↓reduceIte, Bool.and_eq_true] at hpipe
    have hPipeIn := cccSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p
      (pipeInSlotTysAt info_call (gs.mapRegionSingle ρ)) (pipeInSlotTysAt info_callee ρ) hpipe.1
    have hPipeOut := cccSlotListMatchesSubst_map_carrier_eq ctx gs hnt_le hgs_nt hadt cv_p lay_p dicts_p
      (pipeOutSlotTysAt info_call (gs.mapRegionSingle ρ)) (pipeOutSlotTysAt info_callee ρ) hpipe.2
    have hPipe : BackSlotClosure Eff krate fd_callee
          (fun vid => evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (gs.tySubst vid.val) adtMap 64)
          cv_p dicts_p (pipeInSlotTysAt info_callee ρ) (pipeOutSlotTysAt info_callee ρ) adtMap =
        BackSlotClosure Eff krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts
          (pipeInSlotTysAt info_call (gs.mapRegionSingle ρ)) (pipeOutSlotTysAt info_call (gs.mapRegionSingle ρ)) ctx.adtMap := by
      dsimp only [BackSlotClosure]
      unfold PolyTyCtx.carrier at hPipeIn hPipeOut
      rw [hadt] at hPipeIn hPipeOut ⊢
      rw [← hPipeIn, ← hPipeOut]
    simp only [hni_call, ↓reduceIte, hPipe, hMain]

/-- Validated Mode-1 intra-crate call instantiation bundle shared identically between
    `mkCrateSymOracleSpec` and `mkCrateCalleeSpecTable`. -/
structure InstIntraCalleeResult where
  fid         : FunDeclId
  fd_callee   : FunDecl
  gs          : Gen.GenSubst
  sig_callee  : SymFunSig
  info_callee : InferredSigSlots
  sig_call    : SymFunSig
  info_call   : InferredSigSlots

/-- Shared total Mode-1 intra-crate call instantiator (`[P1-1]` & `[P1-2]`). -/
def cccInstIntraCallee? (krate : Crate) (aliasFuel : Nat) (fd_caller : FunDecl)
    (opaqueFuns availFids : List FunDeclId) (fnOp : FnOperand) :
    Option InstIntraCalleeResult :=
  match fnOp with
  | .Regular fp =>
    match fp.kind with
    | .Fun fid =>
      if Bool.or (opaqueFuns.contains fid) (!availFids.contains fid) then none
      else match cccLookupFunDecl? krate fid with
      | none => none
      | some fd_callee =>
        if (fd_callee.generics.numConsts == 0) && (fd_callee.generics.numTraitClauses == 0) &&
           fp.generics.constGenerics.isEmpty && fp.generics.traitRefs.isEmpty &&
           (fp.generics.regions.length == fd_callee.generics.numRegions) &&
           (fp.generics.types.length == fd_callee.generics.numTypes) then
          match SymFunSig.ofFunDecl? krate aliasFuel fd_callee,
                SymTy.ofLLBCTyList? krate aliasFuel fp.generics.types with
          | some sig_callee, some rawTyArgs =>
            let info_callee := inferSigSlots sig_callee
            let tyArgs := rawTyArgs.map (SymTy.substRegion RegionVar.normalizeSig)
            let gs := cccMkMode1GenSubst fd_callee fp tyArgs
            let callerOutlives :=
              ((SymFunSig.ofFunDecl? krate aliasFuel fd_caller).map (·.outlives)).getD []
            let sig_call := Gen.substGSymFunSig sig_callee gs 0 callerOutlives
            let info_call := inferSigSlots sig_call
            let regsOk := cccListNodupB sig_callee.regions &&
              sig_callee.regions.all (fun r => r != .erased && gs.mapRegionSingle r != .erased) &&
              sig_callee.regions.all (fun r₁ => sig_callee.regions.all fun r₂ =>
                Bool.or (!(gs.mapRegionSingle r₁ == gs.mapRegionSingle r₂)) (r₁ == r₂))
            let scopeOk :=
              sig_callee.inputs.all (fun t => t.allRegions.all fun r => Bool.or (r == .erased) (sig_callee.regions.contains r)) &&
              sig_callee.output.allRegions.all (fun r => Bool.or (r == .erased) (sig_callee.regions.contains r)) &&
              cccListNodupB sig_callee.outlives &&
              sig_callee.outlives.all (fun p => p.1 != p.2 && sig_callee.regions.contains p.1 && sig_callee.regions.contains p.2)
            let mode1Ok :=
              tyArgs.all (fun t => t.hasNoRegions && !t.hasBorrows) &&
              sig_callee.inputs.all (fun t => Gen.instSigGTyHasNoTraitImpl t && t.allTraitClauses.isEmpty && t.allTypeVars.all (· < fd_callee.generics.numTypes)) &&
              Gen.instSigGTyHasNoTraitImpl sig_callee.output && sig_callee.output.allTraitClauses.isEmpty &&
              sig_callee.output.allTypeVars.all (· < fd_callee.generics.numTypes)
            if info_callee.isDag && info_call.isDag && regsOk && scopeOk && mode1Ok &&
               cccMode1BackSlotsMatch gs info_callee info_call then
              some { fid, fd_callee, gs, sig_callee, info_callee, sig_call, info_call }
            else none
          | _, _ => none
        else none
    | _ => none
  | _ => none

private theorem cccInstIntraCallee?_props {krate : Crate} {aliasFuel : Nat} {fd_caller : FunDecl}
    {opaqueFuns availFids : List FunDeclId} {fnOp : FnOperand} {res : InstIntraCalleeResult}
    (h : cccInstIntraCallee? krate aliasFuel fd_caller opaqueFuns availFids fnOp = some res) :
    (∃ fp, fnOp = .Regular fp ∧ fp.kind = .Fun res.fid) ∧
    opaqueFuns.contains res.fid = false ∧
    res.fid ∈ availFids ∧
    cccLookupFunDecl? krate res.fid = some res.fd_callee ∧
    res.fd_callee.generics.numConsts = 0 ∧
    res.fd_callee.generics.numTraitClauses = 0 ∧
    res.gs.numTypes = res.fd_callee.generics.numTypes ∧
    SymFunSig.ofFunDecl? krate aliasFuel res.fd_callee = some res.sig_callee ∧
    res.info_callee = inferSigSlots res.sig_callee ∧
    res.info_call = inferSigSlots res.sig_call ∧
    res.info_call.isDag = true ∧
    res.sig_call.inputs = res.sig_callee.inputs.map (res.gs.substSymTy 0) ∧
    res.sig_call.output = res.gs.substSymTy 0 res.sig_callee.output ∧
    (∀ t ∈ res.sig_callee.inputs,
      Gen.instSigGTyHasNoTraitImpl t = true ∧ t.allTraitClauses = [] ∧
      ∀ vid ∈ t.allTypeVars, vid < res.fd_callee.generics.numTypes) ∧
    (Gen.instSigGTyHasNoTraitImpl res.sig_callee.output = true ∧ res.sig_callee.output.allTraitClauses = [] ∧
      ∀ vid ∈ res.sig_callee.output.allTypeVars, vid < res.fd_callee.generics.numTypes) ∧
    cccMode1BackSlotsMatch res.gs res.info_callee res.info_call = true := by
  dsimp only [cccInstIntraCallee?] at h
  cases fnOp with
  | Move _ | Const _ => cases h
  | Regular fp =>
    dsimp only at h
    cases hkind : fp.kind with
    | Trait _ _ | Builtin _ => rw [hkind] at h; cases h
    | Fun fid =>
      rw [hkind] at h; dsimp only at h
      split at h
      · cases h
      · rename_i hguard'
        have hguard : opaqueFuns.contains fid = false ∧ availFids.contains fid = true := by
          cases h1 : opaqueFuns.contains fid <;> cases h2 : availFids.contains fid <;> simp_all [Bool.or]
        cases hfd : cccLookupFunDecl? krate fid with
        | none => rw [hfd] at h; cases h
        | some fd_callee =>
          rw [hfd] at h; dsimp only at h
          split at h
          · rename_i harity
            simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at harity
            cases hsig : SymFunSig.ofFunDecl? krate aliasFuel fd_callee with
            | none => rw [hsig] at h; cases h
            | some sig_callee =>
              cases hty : SymTy.ofLLBCTyList? krate aliasFuel fp.generics.types with
              | none => rw [hsig, hty] at h; cases h
              | some rawTyArgs =>
                rw [hsig, hty] at h; dsimp only at h
                split at h
                · rename_i hcond
                  simp only [Option.some.injEq] at h; subst h
                  simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', bne_iff_ne,
                    Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨_, hdag⟩, hregs⟩, hscope⟩, hm1⟩, hback⟩
                  let gs := cccMkMode1GenSubst fd_callee fp (rawTyArgs.map (SymTy.substRegion RegionVar.normalizeSig))
                  have hreg_nd : sig_callee.regions.Nodup := cccListNodupB_sound hregs.1.1
                  have hreg_ne : ∀ r ∈ sig_callee.regions,
                      r ≠ .erased ∧ gs.mapRegionSingle r ≠ .erased := fun r hr => hregs.1.2 r hr
                  have hreg_inj : ∀ r₁ ∈ sig_callee.regions, ∀ r₂ ∈ sig_callee.regions,
                      gs.mapRegionSingle r₁ = gs.mapRegionSingle r₂ → r₁ = r₂ := fun r₁ h1 r₂ h2 heq => by
                    rcases hregs.2 r₁ h1 r₂ h2 with hne | hEq
                    · rw [heq, beq_self_eq_true] at hne; cases hne
                    · exact hEq
                  have hin_sc : ∀ t ∈ sig_callee.inputs, ∀ r ∈ t.allRegions, r ≠ .erased → r ∈ sig_callee.regions :=
                    fun t ht r hr hne => by
                      rcases hscope.1.1.1 t ht r hr with rfl | hmem
                      · exact absurd rfl hne
                      · exact List.contains_iff_mem.mp hmem
                  have hout_sc : ∀ r ∈ sig_callee.output.allRegions, r ≠ .erased → r ∈ sig_callee.regions :=
                    fun r hr hne => by
                      rcases hscope.1.1.2 r hr with rfl | hmem
                      · exact absurd rfl hne
                      · exact List.contains_iff_mem.mp hmem
                  have hty_noReg : ∀ vid < fd_callee.generics.numTypes,
                      (gs.tySubst vid).hasNoRegions = true := by
                    intro vid hvid
                    dsimp only [gs, cccMkMode1GenSubst]
                    have hlen : (rawTyArgs.map (SymTy.substRegion RegionVar.normalizeSig)).length = fd_callee.generics.numTypes := by
                      rw [List.length_map]
                      have hsz : ∀ (ts : List Ty) (ys : List SymTy),
                          SymTy.ofLLBCTyList? krate aliasFuel ts 0 = some ys → ys.length = ts.length := by
                        intro ts
                        induction ts with
                        | nil => intro ys hy; rw [SymTy.ofLLBCTyList?.eq_def] at hy; cases hy; rfl
                        | cons t ts ih =>
                          intro ys hy; rw [SymTy.ofLLBCTyList?.eq_def] at hy
                          cases h1 : SymTy.ofLLBCTy? krate aliasFuel t 0 with
                          | none => simp [h1] at hy
                          | some y =>
                            cases h2 : SymTy.ofLLBCTyList? krate aliasFuel ts 0 with
                            | none => simp [h1, h2] at hy
                            | some ys' =>
                              simp [h1, h2] at hy
                              subst hy; simp [ih ys' h2]
                      exact (hsz fp.generics.types rawTyArgs hty).trans harity.2
                    have hlt : vid < (rawTyArgs.map (SymTy.substRegion RegionVar.normalizeSig)).length := hlen ▸ hvid
                    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
                    exact (hm1.1.1.1.1 _ (List.getElem_mem hlt)).1
                  have hm1_sig := Gen.substGSymFunSig_mode1 (callerOutlives :=
                      ((SymFunSig.ofFunDecl? krate aliasFuel fd_caller).map (·.outlives)).getD [])
                    hreg_nd hreg_ne hreg_inj hin_sc hout_sc hty_noReg (fun cid h => absurd h (Nat.not_lt_zero cid))
                    (cccListNodupB_sound hscope.1.2)
                    (fun p hp => let h := hscope.2 p hp
                      ⟨h.1.1, List.contains_iff_mem.mp h.1.2, List.contains_iff_mem.mp h.2⟩)
                  refine ⟨⟨fp, rfl, hkind⟩, hguard.1, List.contains_iff_mem.mp hguard.2, hfd,
                    harity.1.1.1.1.1, harity.1.1.1.1.2, rfl, hsig, rfl, rfl, hdag,
                    hm1_sig.2.2.1, hm1_sig.2.2.2, ?_, ?_, hback⟩
                  · intro t ht
                    have h1 := hm1.1.1.1.2 t ht
                    exact ⟨h1.1.1, h1.1.2, fun vid hvid => h1.2 vid hvid⟩
                  · exact ⟨hm1.1.1.2, hm1.1.2, fun vid hvid => hm1.2 vid hvid⟩
                · cases h
          · cases h

end Mode1IntraCrateBridge

/-- Packaged certified Layer-1 model of a single safe function for intra-crate call resolution. -/
structure CrateCalleeModel (Eff : Effect.{0}) (krate : Crate)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) where
  fid   : FunDeclId
  fd    : FunDecl
  hfd   : cccLookupFunDecl? krate fid = some fd
  model : PolyFnITreeModel Eff krate fd adtMap aliasFuel

/-- Build the crate-level `CrateL1Env` using `GenTypesCodec.mkCrateAdtCarrierMap` and `mkCrateAdtCodec`. -/
def mkCrateL1Env {Eff : Effect.{0}} (krate : Crate) (fd : FunDecl)
    (aliasFuel : Nat := 64) :
    CrateL1Env Eff krate fd (mkCrateAdtCarrierMap krate 16) aliasFuel where
  adtCodecOf := fun tc cv _ dicts => mkCrateAdtCodec krate 16 fd tc cv dicts
  copyOracleOf := fun _ _ _ _ _ => false
  sglobOf := fun _ _ _ _ => StaticGlobalSig.empty _

/-- Build the crate-level `CrateL1Env` with an external container carrier map `extAdtMap`
    (e.g. `stdAocExtAdtMap krate` for `VecDeque`, `BinaryHeap`, `HashMap`, `BTreeMap`). -/
def mkCrateL1EnvWithExt {Eff : Effect.{0}} (krate : Crate) (fd : FunDecl)
    (extAdtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64) :
    CrateL1Env Eff krate fd (mkCrateAdtCarrierMapWithExt krate 16 extAdtMap) aliasFuel where
  adtCodecOf := fun tc cv _ dicts => mkCrateAdtCodecWithExt krate 16 extAdtMap fd tc cv dicts
  copyOracleOf := fun _ _ _ _ _ => false
  sglobOf := fun _ _ _ _ => StaticGlobalSig.empty _

/-- Signature-only `SymOracleSpec` for caller `fd_caller`, routing non-opaque intra-crate safe calls
    to Mode-1 `fp.generics`-instantiated signatures (`cccInstIntraCallee?`) whenever `fid ∈ availFids`. -/
def mkCrateSymOracleSpec (krate : Crate) (fd_caller : FunDecl) (aliasFuel : Nat := 64)
    (opaqueFuns : List FunDeclId := []) (availFids : List FunDeclId := [])
    (isNoopDrop : FnPtr → SymTy → Bool := fun _ _ => true)
    (externCallSig? : FnOperand → Option InferredSigSlots := fun _ => none) :
    SymOracleSpec where
  isNoopDrop := isNoopDrop
  callSig? := fun fnOp =>
    match fnOp with
    | .Regular fp =>
      match fp.kind with
      | .Fun fid =>
        if opaqueFuns.contains fid then externCallSig? fnOp
        else (cccInstIntraCallee? krate aliasFuel fd_caller opaqueFuns availFids fnOp).map (·.info_call)
      | _ => externCallSig? fnOp
    | _ => externCallSig? fnOp

private def cccFindModel? {Eff : Effect.{0}} {krate : Crate} {adtMap : AdtCarrierMap} {aliasFuel : Nat} :
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel)) → (fid : FunDeclId) →
    fid ∈ models.map (·.fid) →
    { m : CrateCalleeModel Eff krate adtMap aliasFuel // m ∈ models ∧ m.fid = fid }
  | [], _, h => False.elim (by cases h)
  | m :: ms, fid, h =>
    if heq : m.fid == fid then ⟨m, .head _, beq_iff_eq.mp heq⟩
    else
      let htl : fid ∈ ms.map (·.fid) := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with heq' | htl
        · exact False.elim (heq (beq_iff_eq.mpr heq'.symm))
        · exact htl
      let ⟨m', hm', hfid⟩ := cccFindModel? ms fid htl
      ⟨m', .tail _ hm', hfid⟩

private theorem cccFindModel?_val_eq_of_find? {Eff : Effect.{0}} {krate : Crate}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} :
    ∀ (models : List (CrateCalleeModel Eff krate adtMap aliasFuel)) (fid : FunDeclId)
      (hmem : fid ∈ models.map (·.fid)) (m : CrateCalleeModel Eff krate adtMap aliasFuel),
      models.find? (fun m' => m'.fid == fid) = some m →
      (cccFindModel? models fid hmem).1 = m
  | [], _, h, _, _ => by cases h
  | x :: xs, fid, hmem, m, hfind => by
    dsimp only [cccFindModel?, List.find?] at hfind ⊢
    by_cases heq : (x.fid == fid) = true
    · simp only [heq, ↓reduceDIte, Option.some.injEq] at hfind ⊢
      exact hfind
    · have hne : (x.fid == fid) = false := Bool.eq_false_iff.mpr heq
      simp only [hne, Bool.false_eq_true, ↓reduceDIte] at hfind ⊢
      exact cccFindModel?_val_eq_of_find? xs fid _ m hfind

private noncomputable def cccBuildIntraCalleeEntry {Eff : Effect.{0}} {krate : Crate} {fd_caller : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat}
    (ctx : PolyTyCtx Eff krate fd_caller)
    (hctxAdt : ctx.adtMap = adtMap)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel))
    {opaqueFuns : List FunDeclId} {fnOp : FnOperand}
    (res : InstIntraCalleeResult)
    (hres : cccInstIntraCallee? krate aliasFuel fd_caller opaqueFuns (models.map (·.fid)) fnOp = some res) :
    CallSpecEntry Eff krate ctx :=
  have hp := cccInstIntraCallee?_props hres
  let m := (cccFindModel? models res.fid hp.2.2.1).1
  have hm_eq : m.fd = res.fd_callee := by
    have h1 := m.hfd
    rw [(cccFindModel? models res.fid hp.2.2.1).2.2] at h1
    exact Option.some.inj (h1.symm.trans hp.2.2.2.1)
  have hnc : m.fd.generics.numConsts = 0 := hm_eq ▸ hp.2.2.2.2.1
  have hntr : m.fd.generics.numTraitClauses = 0 := hm_eq ▸ hp.2.2.2.2.2.1
  have hnt_le : m.fd.generics.numTypes ≤ res.gs.numTypes := hm_eq ▸ Nat.le_of_eq hp.2.2.2.2.2.2.1.symm
  have hgs_nt : res.gs.numTypes = m.fd.generics.numTypes := hm_eq ▸ hp.2.2.2.2.2.2.1
  have hsig_fd : SymFunSig.ofFunDecl? krate aliasFuel m.fd = some res.sig_callee :=
    hm_eq ▸ hp.2.2.2.2.2.2.2.1
  have hinf_m : inferSigSlots? krate aliasFuel m.fd = some res.info_callee := by
    simp only [inferSigSlots?, hsig_fd, Option.map_some, hp.2.2.2.2.2.2.2.2.1]
  let tcM : Fin m.fd.generics.numTypes → Type := fun vid =>
    evalHiCarrier krate fd_caller ctx.tyCarriers ctx.constVals ctx.dicts (res.gs.tySubst vid.val) adtMap 64
  let cvM : Fin m.fd.generics.numConsts → Int := fun i => Fin.elim0 (hnc ▸ i)
  let lM : Fin m.fd.generics.numTypes → RustLayout := fun vid =>
    cccLayoutOfSymTy krate
      (fun w => if h : w < fd_caller.generics.numTypes then ctx.layouts ⟨w, h⟩ else default)
      16 (res.gs.tySubst vid.val)
  let dictsM : TraitDictTuple Eff krate m.fd tcM cvM lM := by
    dsimp only [TraitDictTuple]; rw [hntr]; exact PUnit.unit
  have hInEq : rightProdType (res.info_call.sig.inputs.map ctx.carrier) =
      ParamTuple krate m.fd tcM cvM dictsM adtMap aliasFuel := by
    simp only [ParamTuple, hinf_m]
    have hinf_c : res.info_call.sig.inputs = res.sig_callee.inputs.map (res.gs.substSymTy 0) := by
      rw [hp.2.2.2.2.2.2.2.2.2.1]; exact hp.2.2.2.2.2.2.2.2.2.2.2.1
    have hmap : (res.sig_callee.inputs.map (res.gs.substSymTy 0)).map ctx.carrier =
        res.sig_callee.inputs.map (evalHiCarrier krate m.fd tcM cvM dictsM · adtMap 64) := by
      rw [List.map_map]
      refine List.map_congr_left fun t ht => ?_
      have ht' := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.1 t ht
      dsimp only [Function.comp_def, PolyTyCtx.carrier]
      rw [hctxAdt]
      exact ccc_evalHiCarrier_substSymTy_noClauses krate m.fd fd_caller res.gs hnt_le
        ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts cvM lM adtMap dictsM
        t ht'.1 ht'.2.1 (fun vid hvid => hm_eq ▸ ht'.2.2 vid hvid)
    have hsig_eq : res.info_callee.sig.inputs = res.sig_callee.inputs := by
      rw [hp.2.2.2.2.2.2.2.2.1]; rfl
    rw [hinf_c, hsig_eq]
    exact congrArg rightProdType hmap
  have hRetEq : ReturnAndBackTuple Eff krate m.fd tcM cvM dictsM adtMap aliasFuel =
      CallSpecResult Eff krate ctx res.info_call res.info_call.sig.output := by
    simp only [ReturnAndBackTuple, hinf_m, CallSpecResult]
    have hsig_out : res.info_callee.sig.output = res.sig_callee.output := by
      rw [hp.2.2.2.2.2.2.2.2.1]; rfl
    have hsig_call_out : res.info_call.sig.output = res.gs.substSymTy 0 res.sig_callee.output := by
      rw [hp.2.2.2.2.2.2.2.2.2.1]; exact hp.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hOutEq : evalHiCarrier krate m.fd tcM cvM dictsM res.info_callee.sig.output adtMap 64 =
        ctx.carrier res.info_call.sig.output := by
      rw [hsig_out, hsig_call_out]
      have ho := hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      dsimp only [PolyTyCtx.carrier]
      symm
      rw [hctxAdt]
      exact ccc_evalHiCarrier_substSymTy_noClauses krate m.fd fd_caller res.gs hnt_le
        ctx.tyCarriers ctx.constVals ctx.layouts ctx.dicts cvM lM adtMap dictsM
        res.sig_callee.output ho.1 ho.2.1 (fun vid hvid => hm_eq ▸ ho.2.2 vid hvid)
    have hBack := cccMode1BackSlotsMatch_eq ctx res.gs hnt_le hgs_nt hctxAdt cvM lM dictsM
      hp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hBack.1]
    by_cases hmut : res.info_callee.sig.hasNonStaticMutSignature = true
    · simp only [hmut, ↓reduceIte]; dsimp only [tcM]; rw [hOutEq, hBack.2]
    · have hf : res.info_callee.sig.hasNonStaticMutSignature = false := Bool.eq_false_iff.mpr hmut
      simp only [hf, Bool.false_eq_true, ↓reduceIte, hOutEq]
  { info := res.info_call
    isDag := hp.2.2.2.2.2.2.2.2.2.2.1
    inputTys := res.info_call.sig.inputs
    outputTy := res.info_call.sig.output
    hsigIn := rfl
    hsigOut := rfl
    callModel := fun args =>
      _root_.Functor.map (cast hRetEq) (m.model tcM cvM lM dictsM (cast hInEq args)) }

/-- Assemble a `CalleeSpecTable` matching `mkCrateSymOracleSpec` for `fd_caller`, routing
    intra-crate calls through Mode-1 `fp.generics` instantiation to certified `models` (`0` `ub` fallback). -/
noncomputable def mkCrateCalleeSpecTable {Eff : Effect.{0}} (krate : Crate) (fd_caller : FunDecl)
    (adtMap : AdtCarrierMap := mkCrateAdtCarrierMap krate 16) (aliasFuel : Nat := 64)
    (opaqueFuns : List FunDeclId := [])
    (isNoopDrop : FnPtr → SymTy → Bool := fun _ _ => true)
    (dropItree : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller).carrier τ → ITree (termE ⊕ₑ Eff) Unit :=
      fun {_ _ _ _ _ _} _ _ _ => pure ())
    (externCallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx :=
      fun {_} _ _ => none)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel) := []) :
    CalleeSpecTable Eff krate fd_caller adtMap aliasFuel where
  dropOracle := fun {_ _ _ _ _ _} => { isNoopDrop := isNoopDrop, dropItree := dropItree }
  callOracle := fun {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp =>
    let ctx : PolyTyCtx Eff krate fd_caller :=
      { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
    match fnOp with
    | .Regular fp =>
      match fp.kind with
      | .Fun fid =>
        if opaqueFuns.contains fid then externCallOracle ctx fnOp
        else
          match hres : cccInstIntraCallee? krate aliasFuel fd_caller opaqueFuns (models.map (·.fid)) fnOp with
          | none => none
          | some res => some (cccBuildIntraCalleeEntry ctx rfl models res hres)
      | _ => externCallOracle ctx fnOp
    | _ => externCallOracle ctx fnOp

theorem mkCrateCalleeSpecTable_matches {Eff : Effect.{0}} {krate : Crate} {fd_caller : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {opaqueFuns : List FunDeclId}
    {isNoopDrop : FnPtr → SymTy → Bool}
    {dropItree : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller).carrier τ → ITree (termE ⊕ₑ Eff) Unit}
    {externCallSig? : FnOperand → Option InferredSigSlots}
    {externCallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx}
    (hextern : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp,
      ((externCallOracle ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller) fnOp).map (·.info)) = externCallSig? fnOp := by
      intros; rfl)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel)) :
    CalleeSpecTableMatches
      (mkCrateSymOracleSpec krate fd_caller aliasFuel opaqueFuns (models.map (·.fid)) isNoopDrop externCallSig?)
      (mkCrateCalleeSpecTable krate fd_caller adtMap aliasFuel opaqueFuns isNoopDrop dropItree
        externCallOracle models) := by
  intro tc cv layouts dicts adtCodec copyOracle
  dsimp only [mkCrateCalleeSpecTable, mkCrateSymOracleSpec]
  refine ⟨fun _ _ => rfl, fun fnOp => ?_⟩
  cases fnOp with
  | Move _ | Const _ => exact hextern _
  | Regular fp =>
    dsimp only
    cases hkind : fp.kind with
    | Trait _ _ | Builtin _ => dsimp only; exact hextern (.Regular fp)
    | Fun fid =>
      dsimp only
      by_cases hopq : opaqueFuns.contains fid = true
      · simp only [hopq, ↓reduceIte]; exact hextern (.Regular fp)
      · have hopqF : opaqueFuns.contains fid = false := Bool.eq_false_iff.mpr hopq
        simp only [hopqF, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hres; simp [hres]
        · rename_i res hres; simp [hres, cccBuildIntraCalleeEntry]

/-- Explicit intra-crate model refinement theorem (`[P1-2]`): for any non-opaque intra-crate call
    `fnOp = .Regular fp` (`fp.kind = .Fun fid`) returning `some entry` from `mkCrateCalleeSpecTable`,
    `models.find? (·.fid == fid) = some m` and `entry.callModel` is literally the cast-wrapped `m.model`
    (never `Aeneas.ITree.ub`). -/
theorem mkCrateCalleeSpecTable_intra_callModel_eq {Eff : Effect.{0}} {krate : Crate} {fd_caller : FunDecl}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {opaqueFuns : List FunDeclId}
    {isNoopDrop : FnPtr → SymTy → Bool}
    {dropItree : ∀ {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller).carrier τ → ITree (termE ⊕ₑ Eff) Unit}
    {externCallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx}
    {models : List (CrateCalleeModel Eff krate adtMap aliasFuel)}
    {tyCarriers constVals layouts dicts adtCodec copyOracle}
    {fp : FnPtr} {fid : FunDeclId}
    (hkind : fp.kind = .Fun fid) (hnotOpq : opaqueFuns.contains fid = false)
    {m : CrateCalleeModel Eff krate adtMap aliasFuel}
    (hfind : models.find? (fun m' => m'.fid == fid) = some m)
    {entry : CallSpecEntry Eff krate
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd_caller)}
    (hcall : (mkCrateCalleeSpecTable krate fd_caller adtMap aliasFuel opaqueFuns isNoopDrop dropItree
      externCallOracle models).callOracle
      (tyCarriers := tyCarriers) (constVals := constVals) (layouts := layouts)
      (dicts := dicts) (adtCodec := adtCodec) (copyOracle := copyOracle) (.Regular fp) = some entry) :
    ∃ (res : InstIntraCalleeResult)
      (hres : cccInstIntraCallee? krate aliasFuel fd_caller opaqueFuns (models.map (·.fid)) (.Regular fp) = some res),
      let ctx : PolyTyCtx Eff krate fd_caller :=
        { tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle }
      let e' := cccBuildIntraCalleeEntry ctx rfl models res hres
      res.fid = fid ∧ m.fd = res.fd_callee ∧
      ∃ (tcM : Fin m.fd.generics.numTypes → Type)
        (cvM : Fin m.fd.generics.numConsts → Int)
        (lM : Fin m.fd.generics.numTypes → RustLayout)
        (dictsM : TraitDictTuple Eff krate m.fd tcM cvM lM)
        (hInEq : rightProdType (entry.inputTys.map ctx.carrier) =
          ParamTuple krate m.fd tcM cvM dictsM adtMap aliasFuel)
        (hRetEq : ReturnAndBackTuple Eff krate m.fd tcM cvM dictsM adtMap aliasFuel =
          CallSpecResult Eff krate ctx entry.info entry.outputTy),
        entry = e' ∧
        ∀ args, entry.callModel args =
          _root_.Functor.map (cast hRetEq) (m.model tcM cvM lM dictsM (cast hInEq args)) := by
  dsimp only [mkCrateCalleeSpecTable] at hcall
  rw [hkind] at hcall
  simp only [hnotOpq, Bool.false_eq_true, ↓reduceIte] at hcall
  split at hcall
  · cases hcall
  · rename_i res hres
    simp only [Option.some.injEq] at hcall
    subst hcall
    have hp := cccInstIntraCallee?_props hres
    rcases hp.1 with ⟨fp', hfpEq, hkind'⟩
    cases hfpEq
    rw [hkind] at hkind'
    injection hkind' with hfidEq
    have hfidEq' : res.fid = fid := hfidEq.symm
    have hfind' : models.find? (fun m' => m'.fid == res.fid) = some m := hfidEq' ▸ hfind
    have hmEq : (cccFindModel? models res.fid hp.2.2.1).1 = m :=
      cccFindModel?_val_eq_of_find? models res.fid hp.2.2.1 m hfind'
    have hmfd : m.fd = res.fd_callee := by
      have h1 := m.hfd
      have hmf := (cccFindModel? models res.fid hp.2.2.1).2.2
      rw [hmEq] at hmf; rw [hfidEq'] at hmf
      rw [hmf] at h1
      exact Option.some.inj (h1.symm.trans (hfidEq' ▸ hp.2.2.2.1))
    refine ⟨res, hres, hfidEq', hmfd, ?_⟩
    dsimp only [cccBuildIntraCalleeEntry]
    cases hmEq
    exact ⟨_, _, _, _, _, _, rfl, fun _ => rfl⟩

/-- Certified body entry produced by `compileCrateSafeFuns?`. -/
structure CrateSafeCertEntry where
  fid       : FunDeclId
  fd        : FunDecl
  availFids : List FunDeclId
  cert      : SymBodyCert

/-- Sequential topological alignment invariant tying `e.availFids` to `accFids`. -/
def cccEntriesAligned (accFids : List FunDeclId) : List CrateSafeCertEntry → Prop
  | [] => True
  | e :: rest => e.availFids = accFids ∧ cccEntriesAligned (accFids ++ [e.fid]) rest

/-- Certified multi-function crate bundle produced by `compileCrateSafeFuns?`. -/
structure CrateSafeCertBundle where
  krate          : Crate
  opaqueAdts     : List TypeDeclId
  opaqueFuns     : List FunDeclId
  aliasFuel      : Nat
  isNoopDrop     : FnPtr → SymTy → Bool
  externCallSig? : FnOperand → Option InferredSigSlots
  entries        : List CrateSafeCertEntry

def CrateSafeCertBundle.specOf (b : CrateSafeCertBundle) (e : CrateSafeCertEntry) : SymOracleSpec :=
  mkCrateSymOracleSpec b.krate e.fd b.aliasFuel b.opaqueFuns e.availFids b.isNoopDrop b.externCallSig?

private def cccCompileEntriesAux? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (opaqueFuns : List FunDeclId) (aliasFuel : Nat)
    (isNoopDrop : FnPtr → SymTy → Bool) (externCallSig? : FnOperand → Option InferredSigSlots)
    (loopDepth : Nat) :
    List FunDeclId → List FunDeclId → Option (List CrateSafeCertEntry)
  | [], _ => some []
  | fid :: rest, availFids =>
    match cccLookupFunDecl? krate fid with
    | none => none
    | some fd =>
      let spec := mkCrateSymOracleSpec krate fd aliasFuel opaqueFuns availFids isNoopDrop externCallSig?
      match synthBodyCert? krate fd opaqueAdts aliasFuel spec loopDepth with
      | none => none
      | some cert =>
        (cccCompileEntriesAux? krate opaqueAdts opaqueFuns aliasFuel isNoopDrop externCallSig?
          loopDepth rest (availFids ++ [fid])).map
          ({ fid, fd, availFids, cert } :: ·)

/-- Compile and certify all `safeFunIds` in topological call order (`topoSortSafeFuns`),
    wiring Mode-1 `fp.generics` intra-crate instantiation (`M77a`). -/
def compileCrateSafeFuns? (krate : Crate)
    (safeFunIds : List FunDeclId := defaultSafeFunIds krate)
    (opaqueAdts : List TypeDeclId := []) (opaqueFuns : List FunDeclId := [])
    (aliasFuel : Nat := 64)
    (isNoopDrop : FnPtr → SymTy → Bool := fun _ _ => true)
    (externCallSig? : FnOperand → Option InferredSigSlots := fun _ => none)
    (loopDepth : Nat := 8) : Option CrateSafeCertBundle :=
  let order := topoSortSafeFuns krate safeFunIds
  (cccCompileEntriesAux? krate opaqueAdts opaqueFuns aliasFuel isNoopDrop externCallSig? loopDepth order []).map
    fun entries => { krate, opaqueAdts, opaqueFuns, aliasFuel, isNoopDrop, externCallSig?, entries }

theorem cccCompileEntriesAux?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {opaqueFuns : List FunDeclId} {aliasFuel : Nat}
    {isNoopDrop : FnPtr → SymTy → Bool} {externCallSig? : FnOperand → Option InferredSigSlots}
    {loopDepth : Nat} {ids availFids : List FunDeclId} {entries : List CrateSafeCertEntry}
    (h : cccCompileEntriesAux? krate opaqueAdts opaqueFuns aliasFuel isNoopDrop externCallSig?
        loopDepth ids availFids = some entries) :
    cccEntriesAligned availFids entries ∧
    ∀ e ∈ entries,
      cccLookupFunDecl? krate e.fid = some e.fd ∧
      checkBorrowChecksCharon? krate e.fd opaqueAdts aliasFuel
        (mkCrateSymOracleSpec krate e.fd aliasFuel opaqueFuns e.availFids isNoopDrop externCallSig?) e.cert = true ∧
      tebCheckCharonExtractCompat? krate e.fd opaqueAdts aliasFuel
        (mkCrateSymOracleSpec krate e.fd aliasFuel opaqueFuns e.availFids isNoopDrop externCallSig?) e.cert = true := by
  induction ids generalizing availFids entries with
  | nil =>
    simp only [cccCompileEntriesAux?, Option.some.injEq] at h
    subst h; exact ⟨trivial, fun _ hm => by cases hm⟩
  | cons fid rest ih =>
    dsimp only [cccCompileEntriesAux?] at h
    cases hfd : cccLookupFunDecl? krate fid with
    | none => simp only [hfd] at h; cases h
    | some fd =>
      cases hsyn : synthBodyCert? krate fd opaqueAdts aliasFuel
          (mkCrateSymOracleSpec krate fd aliasFuel opaqueFuns availFids isNoopDrop externCallSig?) loopDepth with
      | none => simp only [hfd, hsyn] at h; cases h
      | some cert =>
        simp only [hfd, hsyn, Option.map_eq_some_iff] at h
        rcases h with ⟨tl, htl, rfl⟩
        obtain ⟨hal, hmem⟩ := ih htl
        refine ⟨⟨rfl, hal⟩, fun e hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hmTl
        · exact ⟨hfd, synthBodyCert?_sound hsyn⟩
        · exact hmem e hmTl

theorem compileCrateSafeFuns?_sound {krate : Crate} {safeFunIds : List FunDeclId}
    {opaqueAdts : List TypeDeclId} {opaqueFuns : List FunDeclId} {aliasFuel : Nat}
    {isNoopDrop : FnPtr → SymTy → Bool} {externCallSig? : FnOperand → Option InferredSigSlots}
    {loopDepth : Nat} {bundle : CrateSafeCertBundle}
    (h : compileCrateSafeFuns? krate safeFunIds opaqueAdts opaqueFuns aliasFuel
        isNoopDrop externCallSig? loopDepth = some bundle) :
    cccEntriesAligned [] bundle.entries ∧
    ∀ e ∈ bundle.entries,
      cccLookupFunDecl? krate e.fid = some e.fd ∧
      checkBorrowChecksCharon? krate e.fd opaqueAdts aliasFuel (bundle.specOf e) e.cert = true ∧
      tebCheckCharonExtractCompat? krate e.fd opaqueAdts aliasFuel (bundle.specOf e) e.cert = true := by
  dsimp only [compileCrateSafeFuns?] at h
  simp only [Option.map_eq_some_iff] at h
  rcases h with ⟨entries, hen, rfl⟩
  exact cccCompileEntriesAux?_sound hen

/-- Packaged certified `BorrowChecksCharonGen` witness for one entry of `CrateSafeCertBundle`. -/
structure CrateCertifiedFnWitness (Eff : Effect.{0}) (krate : Crate)
    (adtMap : AdtCarrierMap) (aliasFuel : Nat) (opaqueAdts : List TypeDeclId)
    (l1Env : ∀ fd, CrateL1Env Eff krate fd adtMap aliasFuel)
    (specOf : CrateSafeCertEntry → SymOracleSpec) (e : CrateSafeCertEntry) where
  calleeSpecs : CalleeSpecTable Eff krate e.fd adtMap aliasFuel
  bc          : BorrowChecksCharonGen krate e.fd adtMap aliasFuel
                  (canonicalPolyFnITreeModel krate e.fd adtMap aliasFuel
                    opaqueAdts calleeSpecs (l1Env e.fd) (specOf e) e.cert)
                  opaqueAdts calleeSpecs (l1Env e.fd)

private noncomputable def cccBuildWitnessList {Eff : Effect.{0}} {krate : Crate}
    {adtMap : AdtCarrierMap} {aliasFuel : Nat} {opaqueAdts : List TypeDeclId}
    {opaqueFuns : List FunDeclId}
    {isNoopDrop : FnPtr → SymTy → Bool}
    {dropItree : ∀ {fd : FunDecl} {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd).carrier τ → ITree (termE ⊕ₑ Eff) Unit}
    {externCallSig? : FnOperand → Option InferredSigSlots}
    {externCallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx}
    (hextern : ∀ {fd : FunDecl} {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp,
      ((externCallOracle ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd) fnOp).map (·.info)) = externCallSig? fnOp)
    (l1Env : ∀ fd, CrateL1Env Eff krate fd adtMap aliasFuel)
    (hsglob : ∀ fd tyCarriers constVals layouts dicts initRes,
      mkInitSymResult? krate fd aliasFuel = some initRes →
      StaticGlobalSigValid initRes.state ((l1Env fd).sglobOf tyCarriers constVals layouts dicts)) :
    ∀ (entries : List CrateSafeCertEntry)
      (modelsAcc : List (CrateCalleeModel Eff krate adtMap aliasFuel)),
      cccEntriesAligned (modelsAcc.map (·.fid)) entries →
      (∀ e ∈ entries,
        cccLookupFunDecl? krate e.fid = some e.fd ∧
        checkBorrowChecksCharon? krate e.fd opaqueAdts aliasFuel
          (mkCrateSymOracleSpec krate e.fd aliasFuel opaqueFuns e.availFids isNoopDrop externCallSig?) e.cert = true ∧
        tebCheckCharonExtractCompat? krate e.fd opaqueAdts aliasFuel
          (mkCrateSymOracleSpec krate e.fd aliasFuel opaqueFuns e.availFids isNoopDrop externCallSig?) e.cert = true) →
      List (CrateCalleeModel Eff krate adtMap aliasFuel) ×
      List (Σ e : CrateSafeCertEntry,
        CrateCertifiedFnWitness Eff krate adtMap aliasFuel opaqueAdts l1Env
          (fun e' => mkCrateSymOracleSpec krate e'.fd aliasFuel opaqueFuns e'.availFids isNoopDrop externCallSig?) e)
  | [], _, _, _ => ([], [])
  | e :: rest, modelsAcc, halign, hsound =>
    let spec := mkCrateSymOracleSpec krate e.fd aliasFuel opaqueFuns e.availFids isNoopDrop externCallSig?
    let calleeSpecs := mkCrateCalleeSpecTable krate e.fd adtMap aliasFuel opaqueFuns
      isNoopDrop dropItree externCallOracle modelsAcc
    have hmatches' : CalleeSpecTableMatches
        (mkCrateSymOracleSpec krate e.fd aliasFuel opaqueFuns (modelsAcc.map (·.fid)) isNoopDrop externCallSig?)
        calleeSpecs :=
      mkCrateCalleeSpecTable_matches (fd_caller := e.fd) (dropItree := dropItree)
        (externCallOracle := externCallOracle) (hextern (fd := e.fd)) modelsAcc
    have hmatches : CalleeSpecTableMatches spec calleeSpecs := by
      simpa [spec, halign.1] using hmatches'
    let htriple := hsound e (.head _)
    let bc := mkCanonicalBorrowChecksCharonGen hmatches htriple.2.1 htriple.2.2 (hsglob e.fd)
    let model := canonicalPolyFnITreeModel krate e.fd adtMap aliasFuel
      opaqueAdts calleeSpecs (l1Env e.fd) spec e.cert
    let modelsAcc' : List (CrateCalleeModel Eff krate adtMap aliasFuel) :=
      modelsAcc ++ [⟨e.fid, e.fd, htriple.1, model⟩]
    have halign' : cccEntriesAligned (modelsAcc'.map (·.fid)) rest := by
      simpa [modelsAcc', List.map_append] using halign.2
    let (modelsFinal, restW) := cccBuildWitnessList (dropItree := dropItree)
      (externCallOracle := externCallOracle) hextern l1Env hsglob rest modelsAcc' halign'
      (fun e' hm => hsound e' (.tail _ hm))
    (modelsFinal, ⟨e, { calleeSpecs, bc }⟩ :: restW)

/-- Lift a compiled `CrateSafeCertBundle` into concrete `BorrowChecksCharonGen` witnesses
    and assembled intra-crate `CalleeSpecTable`s for every entry (`M77a`). -/
noncomputable def compileCrateSafeFuns?_borrowChecks {Eff : Effect.{0}} {krate : Crate}
    {safeFunIds : List FunDeclId} {opaqueAdts : List TypeDeclId} {opaqueFuns : List FunDeclId}
    {aliasFuel : Nat} {isNoopDrop : FnPtr → SymTy → Bool}
    {externCallSig? : FnOperand → Option InferredSigSlots} {loopDepth : Nat}
    {bundle : CrateSafeCertBundle}
    (h : compileCrateSafeFuns? krate safeFunIds opaqueAdts opaqueFuns aliasFuel
        isNoopDrop externCallSig? loopDepth = some bundle)
    (adtMap : AdtCarrierMap := mkCrateAdtCarrierMap krate 16)
    (l1Env : ∀ fd, CrateL1Env Eff krate fd adtMap aliasFuel :=
      fun fd => { adtCodecOf := fun _ _ _ _ => {}, copyOracleOf := fun _ _ _ _ _ => false,
                  sglobOf := fun _ _ _ _ => StaticGlobalSig.empty _ })
    (dropItree : ∀ {fd : FunDecl} {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd).carrier τ → ITree (termE ⊕ₑ Eff) Unit :=
      fun {_ _ _ _ _ _ _} _ _ _ => pure ())
    (externCallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx :=
      fun {_} _ _ => none)
    (hextern : ∀ {fd : FunDecl} {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp,
      ((externCallOracle ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd) fnOp).map (·.info)) = externCallSig? fnOp := by
      intros; rfl)
    (hsglob : ∀ fd tyCarriers constVals layouts dicts initRes,
      mkInitSymResult? krate fd aliasFuel = some initRes →
      StaticGlobalSigValid initRes.state ((l1Env fd).sglobOf tyCarriers constVals layouts dicts) := by
      intros; exact StaticGlobalSig.empty_valid _ _) :
    List (CrateCalleeModel Eff krate adtMap aliasFuel) ×
    List (Σ e : CrateSafeCertEntry,
      CrateCertifiedFnWitness Eff krate adtMap aliasFuel opaqueAdts l1Env bundle.specOf e) :=
  have hsound := compileCrateSafeFuns?_sound h
  have hspecEq : bundle.specOf = fun e' =>
      mkCrateSymOracleSpec krate e'.fd aliasFuel opaqueFuns e'.availFids isNoopDrop externCallSig? := by
    dsimp only [compileCrateSafeFuns?] at h
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, rfl⟩; rfl
  let hsound' : ∀ e ∈ bundle.entries,
      cccLookupFunDecl? krate e.fid = some e.fd ∧
      checkBorrowChecksCharon? krate e.fd opaqueAdts aliasFuel
        (mkCrateSymOracleSpec krate e.fd aliasFuel opaqueFuns e.availFids isNoopDrop externCallSig?) e.cert = true ∧
      tebCheckCharonExtractCompat? krate e.fd opaqueAdts aliasFuel
        (mkCrateSymOracleSpec krate e.fd aliasFuel opaqueFuns e.availFids isNoopDrop externCallSig?) e.cert = true := by
    intro e he; have := hsound.2 e he; rw [hspecEq] at this; exact this
  hspecEq.symm ▸
    cccBuildWitnessList (opaqueFuns := opaqueFuns) (isNoopDrop := isNoopDrop)
      (dropItree := dropItree) (externCallSig? := externCallSig?)
      (externCallOracle := externCallOracle) hextern l1Env hsglob bundle.entries [] hsound.1 hsound'

/-- Construct a `SymState` from association lists (used by `#aeneas_certify_crate` when
    emitting concrete `SymBodyCert` terms that reduce cleanly in `cbv`). -/
def cccMkSymState (locs : List (LocalId × LocalSlot)) (anons : List (LLBC.Unnamed × SymVal))
    (stat : List (LLBC.Loan × SymTy)) (abs : List RegionAbs) : SymState where
  locals := locs.foldl (fun m (k, v) => m.insert k v) ∅
  anons := anons.foldl (fun m (k, v) => m.insert k v) ∅
  staticLoans := stat.foldl (fun m (k, v) => m.insert k v) ∅
  abs := abs

/-- Specification for a `drop_glue` body to be certified by `compileCrateDropGlues?`. -/
structure DropGlueInput where
  fid     : FunDeclId
  ty      : SymTy
  ptrLoan : LLBC.Loan
  v_init  : SymVal
  Ω₀      : SymState

/-- Certified `drop_glue` entry produced by `compileCrateDropGlues?`. -/
structure CrateDropGlueCertEntry where
  input : DropGlueInput
  fd    : FunDecl
  cert  : SymDropGlueCert

private def cccCompileDropAux? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (opaqueFuns availFids : List FunDeclId) (aliasFuel : Nat)
    (isNoopDrop : FnPtr → SymTy → Bool) (externCallSig? : FnOperand → Option InferredSigSlots)
    (loopDepth : Nat) :
    List DropGlueInput → Option (List CrateDropGlueCertEntry)
  | [] => some []
  | inp :: rest =>
    match cccLookupFunDecl? krate inp.fid with
    | none => none
    | some fd =>
      let spec := mkCrateSymOracleSpec krate fd aliasFuel opaqueFuns availFids isNoopDrop externCallSig?
      match synthDropGlueCert? krate fd inp.ty inp.ptrLoan inp.v_init inp.Ω₀
          opaqueAdts aliasFuel spec loopDepth with
      | none => none
      | some cert =>
        (cccCompileDropAux? krate opaqueAdts opaqueFuns availFids aliasFuel isNoopDrop externCallSig? loopDepth rest).map
          ({ input := inp, fd, cert } :: ·)

/-- Compile and certify a list of `<Ty as Destruct>::drop_glue` functions (`M77a`). -/
def compileCrateDropGlues? (krate : Crate) (inputs : List DropGlueInput)
    (opaqueAdts : List TypeDeclId := []) (opaqueFuns : List FunDeclId := [])
    (availFids : List FunDeclId := []) (aliasFuel : Nat := 64)
    (isNoopDrop : FnPtr → SymTy → Bool := fun _ _ => true)
    (externCallSig? : FnOperand → Option InferredSigSlots := fun _ => none)
    (loopDepth : Nat := 8) : Option (List CrateDropGlueCertEntry) :=
  cccCompileDropAux? krate opaqueAdts opaqueFuns availFids aliasFuel isNoopDrop externCallSig? loopDepth inputs

theorem compileCrateDropGlues?_sound {krate : Crate} {inputs : List DropGlueInput}
    {opaqueAdts : List TypeDeclId} {opaqueFuns availFids : List FunDeclId} {aliasFuel : Nat}
    {isNoopDrop : FnPtr → SymTy → Bool} {externCallSig? : FnOperand → Option InferredSigSlots}
    {loopDepth : Nat} {entries : List CrateDropGlueCertEntry}
    (h : compileCrateDropGlues? krate inputs opaqueAdts opaqueFuns availFids aliasFuel
        isNoopDrop externCallSig? loopDepth = some entries) :
    ∀ e ∈ entries,
      let spec := mkCrateSymOracleSpec krate e.fd aliasFuel opaqueFuns availFids isNoopDrop externCallSig?
      checkBorrowChecksDropGlue? krate e.fd e.input.ty e.input.ptrLoan e.input.v_init e.input.Ω₀
        opaqueAdts aliasFuel spec e.cert = true ∧
      tebCheckDropGlueExtractCompat? krate e.fd e.input.ty e.input.v_init e.input.Ω₀
        opaqueAdts aliasFuel spec e.cert = true := by
  unfold compileCrateDropGlues? at h
  induction inputs generalizing entries with
  | nil =>
    simp only [cccCompileDropAux?, Option.some.injEq] at h
    subst h; intro _ hm; cases hm
  | cons inp rest ih =>
    rw [cccCompileDropAux?] at h
    cases hfd : cccLookupFunDecl? krate inp.fid with
    | none => simp only [hfd] at h; cases h
    | some fd =>
      cases hsyn : synthDropGlueCert? krate fd inp.ty inp.ptrLoan inp.v_init inp.Ω₀
          opaqueAdts aliasFuel
          (mkCrateSymOracleSpec krate fd aliasFuel opaqueFuns availFids isNoopDrop externCallSig?) loopDepth with
      | none => simp only [hfd, hsyn] at h; cases h
      | some cert =>
        simp only [hfd, hsyn, Option.map_eq_some_iff] at h
        rcases h with ⟨tl, htl, rfl⟩
        intro e hm
        rcases List.mem_cons.mp hm with rfl | hmTl
        · exact synthDropGlueCert?_sound hsyn
        · exact ih htl e hmTl

/-- Lift a compiled `CrateDropGlueCertEntry` into a `BorrowChecksDropGlue` witness. -/
noncomputable def compileCrateDropGlue_borrowChecks {Eff : Effect.{0}} {krate : Crate}
    {opaqueAdts : List TypeDeclId} {opaqueFuns : List FunDeclId} {aliasFuel : Nat}
    {isNoopDrop : FnPtr → SymTy → Bool}
    {externCallSig? : FnOperand → Option InferredSigSlots}
    (adtMap : AdtCarrierMap := mkCrateAdtCarrierMap krate 16)
    (l1Env : ∀ fd, CrateL1Env Eff krate fd adtMap aliasFuel :=
      fun fd => { adtCodecOf := fun _ _ _ _ => {}, copyOracleOf := fun _ _ _ _ _ => false,
                  sglobOf := fun _ _ _ _ => StaticGlobalSig.empty _ })
    (dropItree : ∀ {fd : FunDecl} {tyCarriers constVals layouts dicts adtCodec copyOracle},
      FnPtr → (τ : SymTy) →
      ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd).carrier τ → ITree (termE ⊕ₑ Eff) Unit :=
      fun {_ _ _ _ _ _ _} _ _ _ => pure ())
    (externCallOracle : ∀ {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd), CallSpecOracle Eff krate ctx :=
      fun {_} _ _ => none)
    (hextern : ∀ {fd : FunDecl} {tyCarriers constVals layouts dicts adtCodec copyOracle} fnOp,
      ((externCallOracle ({ tyCarriers, constVals, layouts, dicts, adtMap, aliasFuel, adtCodec, copyOracle } :
        PolyTyCtx Eff krate fd) fnOp).map (·.info)) = externCallSig? fnOp := by
      intros; rfl)
    (models : List (CrateCalleeModel Eff krate adtMap aliasFuel) := [])
    (e : CrateDropGlueCertEntry)
    (hchk : checkBorrowChecksDropGlue? krate e.fd e.input.ty e.input.ptrLoan e.input.v_init e.input.Ω₀
        opaqueAdts aliasFuel
        (mkCrateSymOracleSpec krate e.fd aliasFuel opaqueFuns (models.map (·.fid)) isNoopDrop externCallSig?) e.cert = true)
    (hcomp : tebCheckDropGlueExtractCompat? krate e.fd e.input.ty e.input.v_init e.input.Ω₀
        opaqueAdts aliasFuel
        (mkCrateSymOracleSpec krate e.fd aliasFuel opaqueFuns (models.map (·.fid)) isNoopDrop externCallSig?) e.cert = true)
    (hsglob : ∀ tyCarriers constVals layouts dicts,
      StaticGlobalSigValid e.input.Ω₀ ((l1Env e.fd).sglobOf tyCarriers constVals layouts dicts) := by
      intros; exact StaticGlobalSig.empty_valid _ _) :
    BorrowChecksDropGlue krate e.fd e.input.ty e.input.ptrLoan e.input.v_init adtMap aliasFuel
      (canonicalDropGlueModel krate e.fd e.input.ty e.input.v_init e.input.Ω₀ adtMap aliasFuel
        opaqueAdts (mkCrateCalleeSpecTable krate e.fd adtMap aliasFuel opaqueFuns
          isNoopDrop dropItree externCallOracle models) (l1Env e.fd)
        (mkCrateSymOracleSpec krate e.fd aliasFuel opaqueFuns (models.map (·.fid)) isNoopDrop externCallSig?) e.cert)
      opaqueAdts
      (mkCrateCalleeSpecTable krate e.fd adtMap aliasFuel opaqueFuns
        isNoopDrop dropItree externCallOracle models)
      (l1Env e.fd) :=
  mkCanonicalBorrowChecksDropGlue
    (mkCrateCalleeSpecTable_matches (fd_caller := e.fd) (dropItree := dropItree)
      (externCallOracle := externCallOracle) (hextern (fd := e.fd)) models)
    hchk hcomp hsglob

end CrateCompilerCore

/-! ## Section 2: `#aeneas_certify_crate` Command Elaborator (`compile := false`-Safe, Total) -/

section CertifyCrateElab

open Lean Meta Elab Command

private def cccSanitizeFnIdentStr (fallback : String) (s : String) : String :=
  let cleaned := String.ofList (s.toList.map fun c =>
    if Bool.or c.isAlphanum (c == '_') then c else '_')
  let base := if cleaned.isEmpty then fallback else cleaned
  let base := if base.front.isDigit then "_" ++ base else base
  let reserved := ["where", "with", "let", "in", "match", "if", "then", "else", "fun",
    "def", "theorem", "structure", "inductive", "class", "instance", "type", "Type",
    "Prop", "Sort", "end", "namespace", "section", "open", "import", "private", "do",
    "return", "for", "while", "break", "continue", "by", "have", "show", "from", "at"]
  if reserved.contains base then base ++ "_" else base

private def cccBuildFnNames (krate : Crate) (order : List FunDeclId) : List (FunDeclId × String) := Id.run do
  let mut used : List String := []
  let mut out : List (FunDeclId × String) := []
  for fid in order do
    let raw := match cccLookupFunDecl? krate fid with
      | some fd => fd.itemMeta.shortName
      | none => s!"fn_{fid}"
    let base := cccSanitizeFnIdentStr s!"fn_{fid}" raw
    let nm := if used.contains base then s!"{base}_{fid}" else base
    used := nm :: used
    out := out ++ [(fid, nm)]
  return out

private def cccNatListTerm (xs : List Nat) : MacroM Term := do
  let lits := xs.toArray.map fun n => (Syntax.mkNumLit (toString n) : Term)
  ``([$[$lits],*])

private def cccNatTerm (n : Nat) : Term := Syntax.mkNumLit (toString n)
private def cccIntTerm (n : Int) : TermElabM Term := if n >= 0 then pure (cccNatTerm n.toNat) else do let a := cccNatTerm (-n).toNat; `(-$a)
private def cccBoolTerm (b : Bool) : TermElabM Term := if b then `(true) else `(false)
private def cccOptTerm (o : Option Term) : TermElabM Term := match o with | none => `(none) | some t => `(some $t)
private def cccListTerm (xs : List Term) : TermElabM Term := do let arr := xs.toArray; `([$[$arr],*])
private def cccOptNatTerm (o : Option Nat) : TermElabM Term := cccOptTerm (o.map cccNatTerm)

private def cccIntTyTerm : IntTy → TermElabM Term
  | .Isize => `(MiniRust.LLBC.IntTy.Isize) | .I8 => `(MiniRust.LLBC.IntTy.I8) | .I16 => `(MiniRust.LLBC.IntTy.I16)
  | .I32 => `(MiniRust.LLBC.IntTy.I32) | .I64 => `(MiniRust.LLBC.IntTy.I64) | .I128 => `(MiniRust.LLBC.IntTy.I128)

private def cccUIntTyTerm : UIntTy → TermElabM Term
  | .Usize => `(MiniRust.LLBC.UIntTy.Usize) | .U8 => `(MiniRust.LLBC.UIntTy.U8) | .U16 => `(MiniRust.LLBC.UIntTy.U16)
  | .U32 => `(MiniRust.LLBC.UIntTy.U32) | .U64 => `(MiniRust.LLBC.UIntTy.U64) | .U128 => `(MiniRust.LLBC.UIntTy.U128)

private def cccIntegerTyTerm : IntegerTy → TermElabM Term
  | .Signed i => do let it ← cccIntTyTerm i; `(MiniRust.LLBC.IntegerTy.Signed $it)
  | .Unsigned u => do let ut ← cccUIntTyTerm u; `(MiniRust.LLBC.IntegerTy.Unsigned $ut)

private def cccScalarTyTerm : ScalarTy → TermElabM Term
  | .Integer it => do let itt ← cccIntegerTyTerm it; `(MiniRust.LLBC.ScalarTy.Integer $itt)
  | .Float nm => do let s : Term := Syntax.mkStrLit nm; `(MiniRust.LLBC.ScalarTy.Float $s)
  | .Bool => `(MiniRust.LLBC.ScalarTy.Bool) | .Char => `(MiniRust.LLBC.ScalarTy.Char)

private def cccRefKindTerm : RefKind → TermElabM Term
  | .Mut => `(MiniRust.LLBC.RefKind.Mut) | .Shared => `(MiniRust.LLBC.RefKind.Shared)

private def cccRegionVarTerm : RegionVar → TermElabM Term
  | .free i => do let il := cccNatTerm i; `(Aeneas.Sym.RegionVar.free $il)
  | .bound d i => do let dl := cccNatTerm d; let il := cccNatTerm i; `(Aeneas.Sym.RegionVar.bound $dl $il)
  | .body i => do let il := cccNatTerm i; `(Aeneas.Sym.RegionVar.body $il)
  | .erased => `(Aeneas.Sym.RegionVar.erased)

private def cccRegionListTerm (rs : List RegionVar) : TermElabM Term := do cccListTerm (← rs.mapM cccRegionVarTerm)

mutual
  private def cccSymTraitRefTerm (fuel : Nat) (tr : SymTraitRef) : TermElabM Term := do
    match fuel with
    | 0 => throwError "aeneas_certify_crate: SymTraitRef serialization fuel exhausted"
    | fuel' + 1 =>
      match tr with
      | .clause c => do let cl := cccNatTerm c; `(Aeneas.Sym.SymTraitRef.clause $cl)
      | .parentClause b c => do
        let bt ← cccSymTraitRefTerm fuel' b; let cl := cccNatTerm c
        `(Aeneas.Sym.SymTraitRef.parentClause $bt $cl)
      | .itemClause b a c => do
        let bt ← cccSymTraitRefTerm fuel' b; let al := cccNatTerm a; let cl := cccNatTerm c
        `(Aeneas.Sym.SymTraitRef.itemClause $bt $al $cl)
      | .traitImpl id rs ts cs trs => do
        let idl := cccNatTerm id
        let rst ← cccRegionListTerm rs
        let tst ← cccListTerm (← ts.mapM (cccSymTyTerm fuel'))
        let cst ← cccListTerm (← cs.mapM cccIntTerm)
        let trst ← cccListTerm (← trs.mapM (cccSymTraitRefTerm fuel'))
        `(Aeneas.Sym.SymTraitRef.traitImpl $idl $rst $tst $cst $trst)
      | .builtinOrAuto tid assocs => do
        let tidl := cccNatTerm tid
        let ast ← cccListTerm (← assocs.mapM fun (aid, ty) => do
          let aidl := cccNatTerm aid; let tyt ← cccSymTyTerm fuel' ty; `(($aidl, $tyt)))
        `(Aeneas.Sym.SymTraitRef.builtinOrAuto $tidl $ast)
      | .selfId => `(Aeneas.Sym.SymTraitRef.selfId)

  private def cccSymTyTerm (fuel : Nat) (ty : SymTy) : TermElabM Term := do
    match fuel with
    | 0 => throwError "aeneas_certify_crate: SymTy serialization fuel exhausted"
    | fuel' + 1 =>
      match ty with
      | .scalar s => do let st ← cccScalarTyTerm s; `(Aeneas.Sym.SymTy.scalar $st)
      | .tuple es => do
        let est ← cccListTerm (← es.mapM (cccSymTyTerm fuel'))
        `(Aeneas.Sym.SymTy.tuple $est)
      | .array e len => do
        let et ← cccSymTyTerm fuel' e; let ll := cccNatTerm len
        `(Aeneas.Sym.SymTy.array $et $ll)
      | .slice e => do let et ← cccSymTyTerm fuel' e; `(Aeneas.Sym.SymTy.slice $et)
      | .adt id rs ts cs trs => do
        let idl := cccNatTerm id
        let rst ← cccRegionListTerm rs
        let tst ← cccListTerm (← ts.mapM (cccSymTyTerm fuel'))
        let cst ← cccListTerm (← cs.mapM cccIntTerm)
        let trst ← cccListTerm (← trs.mapM (cccSymTraitRefTerm fuel'))
        `(Aeneas.Sym.SymTy.adt $idl $rst $tst $cst $trst)
      | .box i => do let it ← cccSymTyTerm fuel' i; `(Aeneas.Sym.SymTy.box $it)
      | .ref r i k => do
        let rt ← cccRegionVarTerm r; let it ← cccSymTyTerm fuel' i; let kt ← cccRefKindTerm k
        `(Aeneas.Sym.SymTy.ref $rt $it $kt)
      | .rawPtr i k => do
        let it ← cccSymTyTerm fuel' i; let kt ← cccRefKindTerm k
        `(Aeneas.Sym.SymTy.rawPtr $it $kt)
      | .pattern b p => do
        let bt ← cccSymTyTerm fuel' b
        let pt ← withOptions (fun o => o.setBool `pp.fullNames true) (Lean.PrettyPrinter.delab (toExpr p))
        `(Aeneas.Sym.SymTy.pattern $bt ($pt : _root_.MiniRust.LLBC.TypePattern))
      | .fnDef fp rs => do
        let fpt ← withOptions (fun o => o.setBool `pp.fullNames true) (Lean.PrettyPrinter.delab (toExpr fp))
        let rst ← cccRegionListTerm rs
        `(Aeneas.Sym.SymTy.fnDef ($fpt : _root_.MiniRust.LLBC.FnPtr) $rst)
      | .fnPtr ins out => do
        let inst ← cccListTerm (← ins.mapM (cccSymTyTerm fuel'))
        let outt ← cccSymTyTerm fuel' out
        `(Aeneas.Sym.SymTy.fnPtr $inst $outt)
      | .typeVar v => do let vl := cccNatTerm v; `(Aeneas.Sym.SymTy.typeVar $vl)
      | .traitType tr a => do
        let trt ← cccSymTraitRefTerm fuel' tr; let al := cccNatTerm a
        `(Aeneas.Sym.SymTy.traitType $trt $al)
      | .never => `(Aeneas.Sym.SymTy.never)
end

private def cccSymProjElemTerm : SymProjElem → TermElabM Term
  | .deref => `(Aeneas.Sym.SymProjElem.deref)
  | .field v? f => do
    let vt ← cccOptNatTerm v?; let fl := cccNatTerm f
    `(Aeneas.Sym.SymProjElem.field $vt $fl)
  | .index idx? fe => do
    let it ← cccOptNatTerm idx?; let fet ← cccBoolTerm fe
    `(Aeneas.Sym.SymProjElem.index $it $fet)
  | .subslice f? t? fe => do
    let ft ← cccOptNatTerm f?; let tt ← cccOptNatTerm t?; let fet ← cccBoolTerm fe
    `(Aeneas.Sym.SymProjElem.subslice $ft $tt $fet)
  | .ptrMetadata => `(Aeneas.Sym.SymProjElem.ptrMetadata)

private def cccSymPlaceTerm (p : SymPlace) : TermElabM Term := do
  let rt ← match p.root with
    | .loc i => do let il := cccNatTerm i; `(Aeneas.Sym.SymPlaceRoot.loc $il)
    | .global i => do let il := cccNatTerm i; `(Aeneas.Sym.SymPlaceRoot.global $il)
  let pt ← cccListTerm (← p.proj.mapM cccSymProjElemTerm)
  `({ root := $rt, proj := $pt : Aeneas.Sym.SymPlace })

private def cccSymValTerm (fuel : Nat) (v : SymVal) : TermElabM Term := do
  match fuel with
  | 0 => throwError "aeneas_certify_crate: SymVal serialization fuel exhausted"
  | fuel' + 1 =>
    match v with
    | .bool b => do let bt ← cccBoolTerm b; `(Aeneas.Sym.SymVal.bool $bt)
    | .int it n => do
      let itt ← cccIntegerTyTerm it; let nt ← cccIntTerm n
      `(Aeneas.Sym.SymVal.int $itt $nt)
    | .char c => do let cl := cccNatTerm c.toNat; `(Aeneas.Sym.SymVal.char (Char.ofNat $cl))
    | .fnDef fp => do
      let fpt ← withOptions (fun o => o.setBool `pp.fullNames true) (Lean.PrettyPrinter.delab (toExpr fp))
      `(Aeneas.Sym.SymVal.fnDef ($fpt : _root_.MiniRust.LLBC.FnPtr))
    | .tuple fs => do
      let fst ← cccListTerm (← fs.mapM (cccSymValTerm fuel'))
      `(Aeneas.Sym.SymVal.tuple $fst)
    | .variant tid vid disc fs => do
      let tidl := cccNatTerm tid; let vidl := cccNatTerm vid; let dt ← cccIntTerm disc
      let fst ← cccListTerm (← fs.mapM (cccSymValTerm fuel'))
      `(Aeneas.Sym.SymVal.variant $tidl $vidl $dt $fst)
    | .array et es => do
      let ett ← cccSymTyTerm fuel' et; let est ← cccListTerm (← es.mapM (cccSymValTerm fuel'))
      `(Aeneas.Sym.SymVal.array $ett $est)
    | .slice et es => do
      let ett ← cccSymTyTerm fuel' et; let est ← cccListTerm (← es.mapM (cccSymValTerm fuel'))
      `(Aeneas.Sym.SymVal.slice $ett $est)
    | .box i => do let it ← cccSymValTerm fuel' i; `(Aeneas.Sym.SymVal.box $it)
    | .boxDerefPtr bp it => do
      let bpt ← cccSymPlaceTerm bp; let itt ← cccSymTyTerm fuel' it
      `(Aeneas.Sym.SymVal.boxDerefPtr $bpt $itt)
    | .bot ty => do let tyt ← cccSymTyTerm fuel' ty; `(Aeneas.Sym.SymVal.bot $tyt)
    | .loanMut ℓ ty => do
      let ℓl := cccNatTerm ℓ; let tyt ← cccSymTyTerm fuel' ty
      `(Aeneas.Sym.SymVal.loanMut $ℓl $tyt)
    | .borrowMut ℓ i => do
      let ℓl := cccNatTerm ℓ; let it ← cccSymValTerm fuel' i
      `(Aeneas.Sym.SymVal.borrowMut $ℓl $it)
    | .loanShr ℓ s => do
      let ℓl := cccNatTerm ℓ; let st ← cccSymValTerm fuel' s
      `(Aeneas.Sym.SymVal.loanShr $ℓl $st)
    | .borrowShr ℓ ty => do
      let ℓl := cccNatTerm ℓ; let tyt ← cccSymTyTerm fuel' ty
      `(Aeneas.Sym.SymVal.borrowShr $ℓl $tyt)
    | .borrowRes ℓ ty => do
      let ℓl := cccNatTerm ℓ; let tyt ← cccSymTyTerm fuel' ty
      `(Aeneas.Sym.SymVal.borrowRes $ℓl $tyt)
    | .borrowFake ty => do
      let tyt ← cccSymTyTerm fuel' ty; `(Aeneas.Sym.SymVal.borrowFake $tyt)
    | .sym σ ty => do
      let σl := cccNatTerm σ; let tyt ← cccSymTyTerm fuel' ty
      `(Aeneas.Sym.SymVal.sym $σl $tyt)
    | .symB σ ty => do
      let σl := cccNatTerm σ; let tyt ← cccSymTyTerm fuel' ty
      `(Aeneas.Sym.SymVal.symB $σl $tyt)
    | .ignored ty => do
      let tyt ← cccSymTyTerm fuel' ty; `(Aeneas.Sym.SymVal.ignored $tyt)

private def cccSymValCtxTerm (fuel : Nat) (c : SymValCtx) : TermElabM Term := do
  match fuel with
  | 0 => throwError "aeneas_certify_crate: SymValCtx serialization fuel exhausted"
  | fuel' + 1 =>
    match c with
    | .hole => `(Aeneas.Sym.SymValCtx.hole)
    | .tuple pre inner post => do
      let pret ← cccListTerm (← pre.mapM (cccSymValTerm fuel'))
      let it ← cccSymValCtxTerm fuel' inner
      let postt ← cccListTerm (← post.mapM (cccSymValTerm fuel'))
      `(Aeneas.Sym.SymValCtx.tuple $pret $it $postt)
    | .variant tid vid disc pre inner post => do
      let tidl := cccNatTerm tid; let vidl := cccNatTerm vid; let dt ← cccIntTerm disc
      let pret ← cccListTerm (← pre.mapM (cccSymValTerm fuel'))
      let it ← cccSymValCtxTerm fuel' inner
      let postt ← cccListTerm (← post.mapM (cccSymValTerm fuel'))
      `(Aeneas.Sym.SymValCtx.variant $tidl $vidl $dt $pret $it $postt)
    | .array et pre inner post => do
      let ett ← cccSymTyTerm fuel' et
      let pret ← cccListTerm (← pre.mapM (cccSymValTerm fuel'))
      let it ← cccSymValCtxTerm fuel' inner
      let postt ← cccListTerm (← post.mapM (cccSymValTerm fuel'))
      `(Aeneas.Sym.SymValCtx.array $ett $pret $it $postt)
    | .slice et pre inner post => do
      let ett ← cccSymTyTerm fuel' et
      let pret ← cccListTerm (← pre.mapM (cccSymValTerm fuel'))
      let it ← cccSymValCtxTerm fuel' inner
      let postt ← cccListTerm (← post.mapM (cccSymValTerm fuel'))
      `(Aeneas.Sym.SymValCtx.slice $ett $pret $it $postt)
    | .box inner => do
      let it ← cccSymValCtxTerm fuel' inner; `(Aeneas.Sym.SymValCtx.box $it)
    | .borrowMut ℓ inner => do
      let ℓl := cccNatTerm ℓ; let it ← cccSymValCtxTerm fuel' inner
      `(Aeneas.Sym.SymValCtx.borrowMut $ℓl $it)
    | .loanShr ℓ inner => do
      let ℓl := cccNatTerm ℓ; let it ← cccSymValCtxTerm fuel' inner
      `(Aeneas.Sym.SymValCtx.loanShr $ℓl $it)

private def cccSymHoleTerm (fuel : Nat) (h : SymHole) : TermElabM Term := do
  match h with
  | .localHole x c => do
    let xl := cccNatTerm x; let ct ← cccSymValCtxTerm fuel c
    `(Aeneas.Sym.SymHole.localHole $xl $ct)
  | .anonHole u c => do
    let ul := cccNatTerm u; let ct ← cccSymValCtxTerm fuel c
    `(Aeneas.Sym.SymHole.anonHole $ul $ct)

private def cccSymLoanTargetTerm (fuel : Nat) (t : SymLoanTarget) : TermElabM Term := do
  match t with
  | .symHole h => do let ht ← cccSymHoleTerm fuel h; `(Aeneas.Sym.SymLoanTarget.symHole $ht)
  | .absHole aid idx c => do
    let aidl := cccNatTerm aid; let idxl := cccNatTerm idx; let ct ← cccSymValCtxTerm fuel c
    `(Aeneas.Sym.SymLoanTarget.absHole $aidl $idxl $ct)

private def cccReorgStepTerm (fuel : Nat) (s : ReorgStep) : TermElabM Term := do
  match s with
  | .endMutLoan hl hb => do
    let hlt ← cccSymLoanTargetTerm fuel hl; let hbt ← cccSymHoleTerm fuel hb
    `(Aeneas.Sym.ReorgStep.endMutLoan $hlt $hbt)
  | .endShrLoan hl => do
    let hlt ← cccSymLoanTargetTerm fuel hl; `(Aeneas.Sym.ReorgStep.endShrLoan $hlt)
  | .endShrBorHole hb => do
    let hbt ← cccSymHoleTerm fuel hb; `(Aeneas.Sym.ReorgStep.endShrBorHole $hbt)
  | .activateResBor hl hb => do
    let hlt ← cccSymHoleTerm fuel hl; let hbt ← cccSymHoleTerm fuel hb
    `(Aeneas.Sym.ReorgStep.activateResBor $hlt $hbt)
  | .expandSymTuple t => do let tt ← cccSymLoanTargetTerm fuel t; `(Aeneas.Sym.ReorgStep.expandSymTuple $tt)
  | .expandSymBTuple t => do let tt ← cccSymLoanTargetTerm fuel t; `(Aeneas.Sym.ReorgStep.expandSymBTuple $tt)
  | .expandSymStruct t => do let tt ← cccSymLoanTargetTerm fuel t; `(Aeneas.Sym.ReorgStep.expandSymStruct $tt)
  | .expandSymBStruct t => do let tt ← cccSymLoanTargetTerm fuel t; `(Aeneas.Sym.ReorgStep.expandSymBStruct $tt)
  | .expandSymBox t => do let tt ← cccSymLoanTargetTerm fuel t; `(Aeneas.Sym.ReorgStep.expandSymBox $tt)
  | .expandSymBBox t => do let tt ← cccSymLoanTargetTerm fuel t; `(Aeneas.Sym.ReorgStep.expandSymBBox $tt)
  | .expandSymRefMut h => do let ht ← cccSymHoleTerm fuel h; `(Aeneas.Sym.ReorgStep.expandSymRefMut $ht)
  | .expandSymRefShr t => do let tt ← cccSymLoanTargetTerm fuel t; `(Aeneas.Sym.ReorgStep.expandSymRefShr $tt)
  | .splitPendingMutBorrow hl hb pid rs => do
    let hlt ← cccSymLoanTargetTerm fuel hl; let hbt ← cccSymHoleTerm fuel hb
    let pidl := cccNatTerm pid; let rst ← cccRegionListTerm rs
    `(Aeneas.Sym.ReorgStep.splitPendingMutBorrow $hlt $hbt $pidl $rst)
  | .splitPendingMutBorrowMulti hl hb targets => do
    let hlt ← cccSymLoanTargetTerm fuel hl; let hbt ← cccSymHoleTerm fuel hb
    let tt ← cccListTerm (← targets.mapM fun tgt => do
      let pidl := cccNatTerm tgt.pipeId; let rst ← cccRegionListTerm tgt.R_reg
      `({ pipeId := $pidl, R_reg := $rst : Aeneas.Sym.SplitPendingTarget }))
    `(Aeneas.Sym.ReorgStep.splitPendingMutBorrowMulti $hlt $hbt $tt)
  | .endAbsFlat aid => do let aidl := cccNatTerm aid; `(Aeneas.Sym.ReorgStep.endAbsFlat $aidl)
  | .endAbsDag aid => do let aidl := cccNatTerm aid; `(Aeneas.Sym.ReorgStep.endAbsDag $aidl)

private def cccAbsProjEntryTerm (fuel : Nat) (e : AbsProjEntry) : TermElabM Term := do
  match e with
  | .projLoans σ ty rs => do
    let σl := cccNatTerm σ; let tyt ← cccSymTyTerm fuel ty; let rst ← cccRegionListTerm rs
    `(Aeneas.Sym.AbsProjEntry.projLoans $σl $tyt $rst)
  | .projBorrows σ ty rs => do
    let σl := cccNatTerm σ; let tyt ← cccSymTyTerm fuel ty; let rst ← cccRegionListTerm rs
    `(Aeneas.Sym.AbsProjEntry.projBorrows $σl $tyt $rst)
  | .loanMut ℓ ty => do
    let ℓl := cccNatTerm ℓ; let tyt ← cccSymTyTerm fuel ty
    `(Aeneas.Sym.AbsProjEntry.loanMut $ℓl $tyt)
  | .borrowMut ℓ v => do
    let ℓl := cccNatTerm ℓ; let vt ← cccSymValTerm fuel v
    `(Aeneas.Sym.AbsProjEntry.borrowMut $ℓl $vt)
  | .loanShr ℓ s => do
    let ℓl := cccNatTerm ℓ; let st ← cccSymValTerm fuel s
    `(Aeneas.Sym.AbsProjEntry.loanShr $ℓl $st)
  | .borrowShr ℓ ty => do
    let ℓl := cccNatTerm ℓ; let tyt ← cccSymTyTerm fuel ty
    `(Aeneas.Sym.AbsProjEntry.borrowShr $ℓl $tyt)
  | .symProj σ ty rs il => do
    let σl := cccNatTerm σ; let tyt ← cccSymTyTerm fuel ty
    let rst ← cccRegionListTerm rs; let ilt ← cccBoolTerm il
    `(Aeneas.Sym.AbsProjEntry.symProj $σl $tyt $rst $ilt)

private def cccRegionAbsTerm (fuel : Nat) (A : RegionAbs) : TermElabM Term := do
  let idl := cccNatTerm A.id
  let rst ← cccRegionListTerm A.regions
  let pt ← cccListTerm (A.parents.map cccNatTerm)
  let et ← cccListTerm (← A.entries.mapM (cccAbsProjEntryTerm fuel))
  let cet ← cccBoolTerm A.canEnd
  `({ id := $idl, regions := $rst, parents := $pt, entries := $et, canEnd := $cet : Aeneas.Sym.RegionAbs })

private def cccLocalSlotTerm (fuel : Nat) : LocalSlot → TermElabM Term
  | .dead ty => do let tyt ← cccSymTyTerm fuel ty; `(Aeneas.Sym.LocalSlot.dead $tyt)
  | .live v => do let vt ← cccSymValTerm fuel v; `(Aeneas.Sym.LocalSlot.live $vt)

private def cccSymStateTerm (fuel : Nat) (Ω : SymState) : TermElabM Term := do
  let locs ← cccListTerm (← Ω.locals.toList.mapM fun (k, v) => do
    let kl := cccNatTerm k; let vt ← cccLocalSlotTerm fuel v; `(($kl, $vt)))
  let anons ← cccListTerm (← Ω.anons.toList.mapM fun (u, v) => do
    let ul := cccNatTerm u; let vt ← cccSymValTerm fuel v; `(($ul, $vt)))
  let stats ← cccListTerm (← Ω.staticLoans.toList.mapM fun (ℓ, ty) => do
    let ℓl := cccNatTerm ℓ; let tyt ← cccSymTyTerm fuel ty; `(($ℓl, $tyt)))
  let abst ← cccListTerm (← Ω.abs.mapM (cccRegionAbsTerm fuel))
  `(Aeneas.Elab.cccMkSymState $locs $anons $stats $abst)

private def cccStateRelStepTerm (fuel : Nat) (s : StateRelStep) : TermElabM Term := do
  match s with
  | .valToSym h σ ty => do
    let ht ← cccSymHoleTerm fuel h; let σl := cccNatTerm σ; let tyt ← cccSymTyTerm fuel ty
    `(Aeneas.Sym.StateRelStep.valToSym $ht $σl $tyt)
  | .valToSymB h σ ty aid rs => do
    let ht ← cccSymHoleTerm fuel h; let σl := cccNatTerm σ; let tyt ← cccSymTyTerm fuel ty
    let aidl := cccNatTerm aid; let rst ← cccRegionListTerm rs
    `(Aeneas.Sym.StateRelStep.valToSymB $ht $σl $tyt $aidl $rst)
  | .weakenToBot h ty => do
    let ht ← cccSymHoleTerm fuel h; let tyt ← cccSymTyTerm fuel ty
    `(Aeneas.Sym.StateRelStep.weakenToBot $ht $tyt)
  | .substSymB σn σo => do
    let nl := cccNatTerm σn; let ol := cccNatTerm σo
    `(Aeneas.Sym.StateRelStep.substSymB $nl $ol)
  | .moveToAnon h u ty => do
    let ht ← cccSymHoleTerm fuel h; let ul := cccNatTerm u; let tyt ← cccSymTyTerm fuel ty
    `(Aeneas.Sym.StateRelStep.moveToAnon $ht $ul $tyt)
  | .eraseAnon u => do let ul := cccNatTerm u; `(Aeneas.Sym.StateRelStep.eraseAnon $ul)
  | .eraseAllAnons => `(Aeneas.Sym.StateRelStep.eraseAllAnons)
  | .anonToAbs u aid rs => do
    let ul := cccNatTerm u; let aidl := cccNatTerm aid; let rst ← cccRegionListTerm rs
    `(Aeneas.Sym.StateRelStep.anonToAbs $ul $aidl $rst)
  | .borToAbs h aid rs ty => do
    let ht ← cccSymHoleTerm fuel h; let aidl := cccNatTerm aid
    let rst ← cccRegionListTerm rs; let tyt ← cccSymTyTerm fuel ty
    `(Aeneas.Sym.StateRelStep.borToAbs $ht $aidl $rst $tyt)
  | .freshMutLoanAbs h ℓ aid rs ty? => do
    let ht ← cccSymHoleTerm fuel h; let ℓl := cccNatTerm ℓ; let aidl := cccNatTerm aid
    let rst ← cccRegionListTerm rs; let ty?t ← cccOptTerm (← ty?.mapM (cccSymTyTerm fuel))
    `(Aeneas.Sym.StateRelStep.freshMutLoanAbs $ht $ℓl $aidl $rst $ty?t)
  | .reborrowMutBorAbs h ℓ aid rs ty? => do
    let ht ← cccSymHoleTerm fuel h; let ℓl := cccNatTerm ℓ; let aidl := cccNatTerm aid
    let rst ← cccRegionListTerm rs; let ty?t ← cccOptTerm (← ty?.mapM (cccSymTyTerm fuel))
    `(Aeneas.Sym.StateRelStep.reborrowMutBorAbs $ht $ℓl $aidl $rst $ty?t)
  | .reborrowMutLoanAbs h ℓ aid rs => do
    let ht ← cccSymHoleTerm fuel h; let ℓl := cccNatTerm ℓ; let aidl := cccNatTerm aid
    let rst ← cccRegionListTerm rs
    `(Aeneas.Sym.StateRelStep.reborrowMutLoanAbs $ht $ℓl $aidl $rst)
  | .freshSharedLoan h ℓ => do
    let ht ← cccSymHoleTerm fuel h; let ℓl := cccNatTerm ℓ
    `(Aeneas.Sym.StateRelStep.freshSharedLoan $ht $ℓl)
  | .freshSharedBorrow h ℓ u ty => do
    let ht ← cccSymHoleTerm fuel h; let ℓl := cccNatTerm ℓ
    let ul := cccNatTerm u; let tyt ← cccSymTyTerm fuel ty
    `(Aeneas.Sym.StateRelStep.freshSharedBorrow $ht $ℓl $ul $tyt)
  | .splitProjTuple aid idx => do
    let aidl := cccNatTerm aid; let idxl := cccNatTerm idx
    `(Aeneas.Sym.StateRelStep.splitProjTuple $aidl $idxl)
  | .splitProjAdt aid idx => do
    let aidl := cccNatTerm aid; let idxl := cccNatTerm idx
    `(Aeneas.Sym.StateRelStep.splitProjAdt $aidl $idxl)
  | .splitProjRegions aid idx r1 r2 => do
    let aidl := cccNatTerm aid; let idxl := cccNatTerm idx
    let r1t ← cccRegionListTerm r1; let r2t ← cccRegionListTerm r2
    `(Aeneas.Sym.StateRelStep.splitProjRegions $aidl $idxl $r1t $r2t)
  | .mergeAbs a1 a2 na => do
    let a1l := cccNatTerm a1; let a2l := cccNatTerm a2; let nal := cccNatTerm na
    `(Aeneas.Sym.StateRelStep.mergeAbs $a1l $a2l $nal)
  | .mergeParentChild a1 a2 na => do
    let a1l := cccNatTerm a1; let a2l := cccNatTerm a2; let nal := cccNatTerm na
    `(Aeneas.Sym.StateRelStep.mergeParentChild $a1l $a2l $nal)
  | .absEndSharedLoanDrop aid idx => do
    let aidl := cccNatTerm aid; let idxl := cccNatTerm idx
    `(Aeneas.Sym.StateRelStep.absEndSharedLoanDrop $aidl $idxl)
  | .absEndDupSharedBorrow aid idx => do
    let aidl := cccNatTerm aid; let idxl := cccNatTerm idx
    `(Aeneas.Sym.StateRelStep.absEndDupSharedBorrow $aidl $idxl)
  | .absPerm aid es => do
    let aidl := cccNatTerm aid; let est ← cccListTerm (← es.mapM (cccAbsProjEntryTerm fuel))
    `(Aeneas.Sym.StateRelStep.absPerm $aidl $est)
  | .clearAbs aid => do let aidl := cccNatTerm aid; `(Aeneas.Sym.StateRelStep.clearAbs $aidl)
  | .pushEmptyAbs aid rs => do
    let aidl := cccNatTerm aid; let rst ← cccRegionListTerm rs
    `(Aeneas.Sym.StateRelStep.pushEmptyAbs $aidl $rst)
  | .substLoan ℓn ℓo => do
    let nl := cccNatTerm ℓn; let ol := cccNatTerm ℓo
    `(Aeneas.Sym.StateRelStep.substLoan $nl $ol)

private def cccReorgListTerm (fuel : Nat) (rs : List ReorgStep) : TermElabM Term := do
  cccListTerm (← rs.mapM (cccReorgStepTerm fuel))

private def cccStateRelListTerm (fuel : Nat) (rs : List StateRelStep) : TermElabM Term := do
  cccListTerm (← rs.mapM (cccStateRelStepTerm fuel))

private def cccOptStateTerm (fuel : Nat) (o : Option SymState) : TermElabM Term := do
  cccOptTerm (← o.mapM (cccSymStateTerm fuel))

private def cccSymStmtCertTerm (fuel : Nat) (c : SymStmtCert) : TermElabM Term := do
  match fuel with
  | 0 => throwError "aeneas_certify_crate: SymStmtCert serialization fuel exhausted"
  | fuel' + 1 =>
    match c with
    | .plain preReorg preRel postRel => do
      let pr ← cccReorgListTerm fuel' preReorg
      let pl ← cccStateRelListTerm fuel' preRel
      let po ← cccStateRelListTerm fuel' postRel
      `(Aeneas.Sym.Checker.SymStmtCert.plain $pr $pl $po)
    | .retPrep preReorg preRel pf => do
      let pr ← cccReorgListTerm fuel' preReorg
      let pl ← cccStateRelListTerm fuel' preRel
      let pfl := cccNatTerm pf
      `(Aeneas.Sym.Checker.SymStmtCert.retPrep $pr $pl $pfl)
    | .shallowBoxDrop preReorg preRel => do
      let pr ← cccReorgListTerm fuel' preReorg
      let pl ← cccStateRelListTerm fuel' preRel
      `(Aeneas.Sym.Checker.SymStmtCert.shallowBoxDrop $pr $pl)
    | .switchConcrete preReorg preRel armCerts armEnd? joinState? joinRel => do
      let pr ← cccReorgListTerm fuel' preReorg
      let pl ← cccStateRelListTerm fuel' preRel
      let act ← cccListTerm (← armCerts.mapM (cccSymStmtCertTerm fuel'))
      let aet ← cccOptStateTerm fuel' armEnd?
      let jst ← cccOptStateTerm fuel' joinState?
      let jrt ← cccStateRelListTerm fuel' joinRel
      `(Aeneas.Sym.Checker.SymStmtCert.switchConcrete $pr $pl $act $aet $jst $jrt)
    | .switchSym preReorg preRel trueCerts falseCerts trueEnd? falseEnd? joinState? trueJoinRel falseJoinRel => do
      let pr ← cccReorgListTerm fuel' preReorg
      let pl ← cccStateRelListTerm fuel' preRel
      let tct ← cccListTerm (← trueCerts.mapM (cccSymStmtCertTerm fuel'))
      let fct ← cccListTerm (← falseCerts.mapM (cccSymStmtCertTerm fuel'))
      let tet ← cccOptStateTerm fuel' trueEnd?
      let fet ← cccOptStateTerm fuel' falseEnd?
      let jst ← cccOptStateTerm fuel' joinState?
      let tjt ← cccStateRelListTerm fuel' trueJoinRel
      let fjt ← cccStateRelListTerm fuel' falseJoinRel
      `(Aeneas.Sym.Checker.SymStmtCert.switchSym $pr $pl $tct $fct $tet $fet $jst $tjt $fjt)
    | .switchInt preReorg preRel armCerts defaultCerts armEnds? defaultEnd? joinState? armJoinRels defaultJoinRel => do
      let pr ← cccReorgListTerm fuel' preReorg
      let pl ← cccStateRelListTerm fuel' preRel
      let act ← cccListTerm (← armCerts.mapM fun arm => do cccListTerm (← arm.mapM (cccSymStmtCertTerm fuel')))
      let dct ← cccListTerm (← defaultCerts.mapM (cccSymStmtCertTerm fuel'))
      let aest ← cccListTerm (← armEnds?.mapM (cccOptStateTerm fuel'))
      let det ← cccOptStateTerm fuel' defaultEnd?
      let jst ← cccOptStateTerm fuel' joinState?
      let ajrt ← cccListTerm (← armJoinRels.mapM (cccStateRelListTerm fuel'))
      let djrt ← cccStateRelListTerm fuel' defaultJoinRel
      `(Aeneas.Sym.Checker.SymStmtCert.switchInt $pr $pl $act $dct $aest $det $jst $ajrt $djrt)
    | .switchEnumSym preReorg preRel armCerts armEnds? joinState? armJoinRels => do
      let pr ← cccReorgListTerm fuel' preReorg
      let pl ← cccStateRelListTerm fuel' preRel
      let act ← cccListTerm (← armCerts.mapM fun arm => do cccListTerm (← arm.mapM (cccSymStmtCertTerm fuel')))
      let aest ← cccListTerm (← armEnds?.mapM (cccOptStateTerm fuel'))
      let jst ← cccOptStateTerm fuel' joinState?
      let ajrt ← cccListTerm (← armJoinRels.mapM (cccStateRelListTerm fuel'))
      `(Aeneas.Sym.Checker.SymStmtCert.switchEnumSym $pr $pl $act $aest $jst $ajrt)
    | .loop preReorg preRel invState initRel bodyCerts brk0Join? => do
      let pr ← cccReorgListTerm fuel' preReorg
      let pl ← cccStateRelListTerm fuel' preRel
      let invt ← cccSymStateTerm fuel' invState
      let irt ← cccStateRelListTerm fuel' initRel
      let bct ← cccListTerm (← bodyCerts.mapM (cccSymStmtCertTerm fuel'))
      let bjt ← cccOptStateTerm fuel' brk0Join?
      `(Aeneas.Sym.Checker.SymStmtCert.loop $pr $pl $invt $irt $bct $bjt)

private def cccSymBodyCertToTerm (cert : SymBodyCert) : TermElabM Term := do
  let stmtsT ← cccListTerm (← cert.stmts.mapM (cccSymStmtCertTerm 4096))
  let preRetT ← cccSymStateTerm 4096 cert.preRetState
  let pfL := cccNatTerm cert.prepFuel
  `({ stmts := $stmtsT, preRetState := $preRetT, prepFuel := $pfL : Aeneas.Sym.Checker.SymBodyCert })

private def emitCertifyCrateCommands (krate : Crate)
    (crateSource : Sum Ident (TSyntax `str))
    (ns : Ident) (opaqueAdts : List TypeDeclId) (safeFunIds? : Option (List FunDeclId)) :
    CommandElabM Unit := do
  -- 1. Emit `#aeneas_gen_types ... as <ns>` (`structure`s/`inductive`s, `crateAdtMap`, `crateAdtCodec`, `TraitDict`s).
  match crateSource with
  | .inl cid =>
    elabCommand (← `(command| #aeneas_gen_types $cid:ident as $ns:ident))
  | .inr pathStx =>
    elabCommand (← `(command| #aeneas_gen_types $pathStx:str as $ns:ident))

  let crateTerm : Term ← match crateSource with
    | .inl cid => pure cid
    | .inr _ =>
      let stx ← liftTermElabM (withOptions (fun o => o.setBool `pp.fullNames true)
        (Lean.PrettyPrinter.delab (toExpr krate)))
      liftMacroM ``(($stx : _root_.MiniRust.LLBC.Reg.Crate))

  let safeFunIds := match safeFunIds? with
    | some ids => ids
    | none => defaultSafeFunIds krate []
  let opaqueFuns := krate.funDecls.toList.filterMap fun fd? =>
    fd?.bind fun fd => if safeFunIds.contains fd.id then none else some fd.id
  let order := topoSortSafeFuns krate safeFunIds

  -- Pre-validate every safe function in topological `order` using only `priorFids` in its
  -- `SymOracleSpec`, and capture an already-prepared `SymBodyCert` so `_chk`/`_comp` stay fast in `cbv`.
  let mut validated : List (FunDeclId × SymBodyCert) := []
  let mut accFids : List FunDeclId := []
  for fid in order do
    let some fd := cccLookupFunDecl? krate fid
      | throwError "aeneas_certify_crate: unknown FunDeclId {fid}"
    let spec_fn := mkCrateSymOracleSpec krate fd 64 opaqueFuns accFids
    let some cert₀ := synthBodyCert? krate fd opaqueAdts 64 spec_fn 8
      | throwError "aeneas_certify_crate: failed to synthesize SymBodyCert for '{fd.itemMeta.shortName}' (id={fid})"
    let cert : SymBodyCert :=
      match mkInitSymResult? krate fd 64 with
      | some initRes =>
        match prepFinalSymDag? krate opaqueAdts initRes cert₀.preRetState cert₀.prepFuel (fdLocalSymTyHint? krate 64 fd) with
        | some prepRes =>
          match cert₀.stmts.reverse with
          | .retPrep preReorg [] _ :: restRev =>
            let certPlain : SymBodyCert :=
              { stmts := (SymStmtCert.plain (preReorg ++ prepRes.reorgTrace) [] prepRes.stateRelTrace :: restRev).reverse
                preRetState := prepRes.endState
                prepFuel := 1 }
            if checkBorrowChecksCharon? krate fd opaqueAdts 64 spec_fn certPlain &&
               tebCheckCharonExtractCompat? krate fd opaqueAdts 64 spec_fn certPlain then
              certPlain
            else cert₀
          | _ => cert₀
        | none => cert₀
      | none => cert₀
    validated := validated ++ [(fid, cert)]
    accFids := accFids ++ [fid]

  let fnNames := cccBuildFnNames krate order
  let opaqueAdtsTerm ← liftMacroM (cccNatListTerm opaqueAdts)
  let opaqueFunsTerm ← liftMacroM (cccNatListTerm opaqueFuns)
  let orderTerm ← liftMacroM (cccNatListTerm order)
  let specId := mkIdent `crateSymOracleSpec
  let l1EnvId := mkIdent `crateL1Env
  let adtMapId := mkIdent `crateAdtMap
  let effId := mkIdent `Eff

  let mut cmds : Array (TSyntax `command) := #[]
  cmds := cmds.push (← liftMacroM `(command|
    def $specId:ident (fd_caller : MiniRust.LLBC.Reg.FunDecl) : Aeneas.Sym.Checker.SymOracleSpec :=
      Aeneas.Elab.mkCrateSymOracleSpec $crateTerm fd_caller 64 $opaqueFunsTerm $orderTerm))
  cmds := cmds.push (← liftMacroM `(command|
    def $l1EnvId:ident {$effId:ident : _root_.ITree.Effect.{0}} (fd : MiniRust.LLBC.Reg.FunDecl) :
        Aeneas.Sym.CrateL1Env $effId $crateTerm fd $adtMapId 64 :=
      Aeneas.Elab.mkCrateL1Env $crateTerm fd 64))

  let mut priorFidTerms : Array Term := #[]
  let mut priorModelTerms : Array Term := #[]
  for (fid, fnName) in fnNames do
    let some cert := (validated.find? (fun p => p.1 == fid)).map (·.2)
      | throwError "aeneas_certify_crate: internal error missing cert for {fid}"
    let certTerm ← liftTermElabM (cccSymBodyCertToTerm cert)
    let fidLit : Term := Syntax.mkNumLit (toString fid)
    let declId := mkIdent (Name.mkSimple (fnName ++ "_decl"))
    let declEqId := mkIdent (Name.mkSimple (fnName ++ "_decl_eq"))
    let fnSpecId := mkIdent (Name.mkSimple (fnName ++ "_spec"))
    let certId := mkIdent (Name.mkSimple (fnName ++ "_cert"))
    let chkId := mkIdent (Name.mkSimple (fnName ++ "_chk"))
    let compId := mkIdent (Name.mkSimple (fnName ++ "_comp"))
    let specsId := mkIdent (Name.mkSimple (fnName ++ "_calleeSpecs"))
    let modelId := mkIdent (Name.mkSimple (fnName ++ "_model"))
    let bcId := mkIdent (Name.mkSimple (fnName ++ "_borrowChecks"))
    let priorFidsTerm ← liftMacroM ``([$[$priorFidTerms],*])
    let priorListTerm ← liftMacroM ``([$[$priorModelTerms],*])

    cmds := cmds.push (← liftMacroM `(command|
      def $declId:ident : MiniRust.LLBC.Reg.FunDecl :=
        Aeneas.Elab.cccGetFunDecl $crateTerm $fidLit))
    cmds := cmds.push (← liftMacroM `(command|
      private theorem $declEqId:ident :
          Aeneas.Elab.cccLookupFunDecl? $crateTerm $fidLit = some $declId := by
        cbv))
    cmds := cmds.push (← liftMacroM `(command|
      private def $fnSpecId:ident : Aeneas.Sym.Checker.SymOracleSpec :=
        Aeneas.Elab.mkCrateSymOracleSpec $crateTerm $declId 64 $opaqueFunsTerm $priorFidsTerm))
    cmds := cmds.push (← liftMacroM `(command|
      def $certId:ident : Aeneas.Sym.Checker.SymBodyCert := $certTerm))
    cmds := cmds.push (← liftMacroM `(command|
      private theorem $chkId:ident :
          Aeneas.Sym.Checker.checkBorrowChecksCharon? $crateTerm $declId $opaqueAdtsTerm 64 $fnSpecId $certId = true := by
        cbv))
    cmds := cmds.push (← liftMacroM `(command|
      private theorem $compId:ident :
          Aeneas.Elab.tebCheckCharonExtractCompat? $crateTerm $declId $opaqueAdtsTerm 64 $fnSpecId $certId = true := by
        cbv))
    cmds := cmds.push (← liftMacroM `(command|
      noncomputable def $specsId:ident ($effId:ident : _root_.ITree.Effect.{0}) :
          Aeneas.Sym.CalleeSpecTable $effId $crateTerm $declId $adtMapId 64 :=
        Aeneas.Elab.mkCrateCalleeSpecTable $crateTerm $declId $adtMapId 64 $opaqueFunsTerm
          (fun _ _ => true) (fun {_ _ _ _ _ _} _ _ _ => pure ())
          (fun {_} _ _ => none) $priorListTerm))
    cmds := cmds.push (← liftMacroM `(command|
      noncomputable def $modelId:ident {$effId:ident : _root_.ITree.Effect.{0}} :
          Aeneas.Sym.PolyFnITreeModel $effId $crateTerm $declId $adtMapId 64 :=
        Aeneas.Elab.canonicalPolyFnITreeModel $crateTerm $declId $adtMapId 64 $opaqueAdtsTerm
          ($specsId $effId) ($l1EnvId $declId) $fnSpecId $certId))
    cmds := cmds.push (← liftMacroM `(command|
      noncomputable def $bcId:ident ($effId:ident : _root_.ITree.Effect.{0}) :
          Aeneas.Sym.BorrowChecksCharonGen $crateTerm $declId $adtMapId 64
            (@$modelId $effId) $opaqueAdtsTerm ($specsId $effId) ($l1EnvId $declId) :=
        Aeneas.Elab.mkCanonicalBorrowChecksCharonGen
          (Aeneas.Elab.mkCrateCalleeSpecTable_matches (fun {_ _ _ _ _ _} _ => rfl) $priorListTerm)
          $chkId $compId
          (fun _ _ _ _ _ _ => Aeneas.Sym.StaticGlobalSig.empty_valid _ _)))

    let entryTerm ← liftMacroM ``(Aeneas.Elab.CrateCalleeModel.mk $fidLit $declId $declEqId (@$modelId $effId))
    priorFidTerms := priorFidTerms.push fidLit
    priorModelTerms := priorModelTerms.push entryTerm

  let allListTerm ← liftMacroM ``([$[$priorModelTerms],*])
  let crateCalleeSpecsId := mkIdent `crateCalleeSpecs
  cmds := cmds.push (← liftMacroM `(command|
    noncomputable def $crateCalleeSpecsId:ident ($effId:ident : _root_.ITree.Effect.{0})
        (fd_caller : MiniRust.LLBC.Reg.FunDecl) :
        Aeneas.Sym.CalleeSpecTable $effId $crateTerm fd_caller $adtMapId 64 :=
      Aeneas.Elab.mkCrateCalleeSpecTable $crateTerm fd_caller $adtMapId 64 $opaqueFunsTerm
        (fun _ _ => true) (fun {_ _ _ _ _ _} _ _ _ => pure ())
        (fun {_} _ _ => none) $allListTerm))

  elabCommand (← `(command| namespace $ns:ident))
  for c in cmds do
    elabCommand c
  elabCommand (← `(command| end $ns:ident))

/-- `#aeneas_certify_crate <crateConst> as <Ns> [opaque [tid₁, ...]] [safe [fid₁, ...]]`:
    emits `#aeneas_gen_types <crateConst> as <Ns>`, `<Ns>.crateL1Env`, topological per-function
    `<fn>_cert` / `<fn>_model` / `<fn>_borrowChecks`, and `<Ns>.crateCalleeSpecs`. -/
syntax (name := aeneasCertifyCrateIdentCmd)
  "#aeneas_certify_crate " ident " as " ident (" opaque " "[" num,* "]")? (" safe " "[" num,* "]")? : command

/-- `#aeneas_certify_crate "<path>.llbc" as <Ns> [opaque [tid₁, ...]] [safe [fid₁, ...]]`:
    loads a `.llbc` JSON file directly and emits certified types + Layer-1 `BorrowChecksCharonGen` witnesses. -/
syntax (name := aeneasCertifyCratePathCmd)
  "#aeneas_certify_crate " str " as " ident (" opaque " "[" num,* "]")? (" safe " "[" num,* "]")? : command

@[command_elab aeneasCertifyCrateIdentCmd]
def elabAeneasCertifyCrateIdent : CommandElab := fun stx => do
  match stx with
  | `(command| #aeneas_certify_crate $id:ident as $ns:ident $[opaque [$[$opqs:num],*]]? $[safe [$[$safes:num],*]]?) =>
    let constName ← liftTermElabM (Lean.resolveGlobalConstNoOverload id)
    let krate ← loadCrateFromJsonOrConst (.inl constName)
    let opqList := match opqs with | some arr => arr.toList.map (·.getNat) | none => []
    let safeOpt := safes.map fun arr => arr.toList.map (·.getNat)
    emitCertifyCrateCommands krate (.inl id) ns opqList safeOpt
  | _ => throwUnsupportedSyntax

@[command_elab aeneasCertifyCratePathCmd]
def elabAeneasCertifyCratePath : CommandElab := fun stx => do
  match stx with
  | `(command| #aeneas_certify_crate $pathStx:str as $ns:ident $[opaque [$[$opqs:num],*]]? $[safe [$[$safes:num],*]]?) =>
    let krate ← loadCrateFromJsonOrConst (.inr pathStx.getString)
    let opqList := match opqs with | some arr => arr.toList.map (·.getNat) | none => []
    let safeOpt := safes.map fun arr => arr.toList.map (·.getNat)
    emitCertifyCrateCommands krate (.inr pathStx) ns opqList safeOpt
  | _ => throwUnsupportedSyntax

end CertifyCrateElab

/-! ## Section 3: Silent Multi-Function Crate Kernel Canaries (`0` Diagnostic Queries) -/

section MultiFnCrateCanaries

private abbrev cccU64LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev cccU32LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U32))
private abbrev cccIsizeLLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Signed .Isize))
private abbrev cccUnitLLBC : MiniRust.LLBC.Reg.Ty :=
  .Adt { id := 9, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) }
private abbrev cccR (i : Nat) : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := i, isFree := true }
private abbrev cccMut (r : MiniRust.LLBC.Reg.Region) (t : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Ty := .Ref t .Mut r
private abbrev cccLoc (i : LocalId) (t : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Place := { kind := .Local i, ty := t }
private abbrev cccDeref (p : MiniRust.LLBC.Reg.Place) (t : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Place :=
  { kind := .Projection p .Deref, ty := t }

private def cccUnitRval : Rvalue :=
  .Aggregate (.Adt { id := 9, generics := { regions := [], types := [], constGenerics := [], traitRefs := [] }, builtin := some (.Tuple 0) } none none) []

private def cccOptTref : TypeDeclRef :=
  { id := 0
    generics := { regions := [], types := [cccMut (cccR 0) cccU32LLBC], constGenerics := [], traitRefs := [] }
    builtin := none }

private def cccOptMutU32LLBC : MiniRust.LLBC.Reg.Ty := .Adt cccOptTref

private def cccOptSomeFieldPl : MiniRust.LLBC.Reg.Place :=
  { kind := .Projection (cccLoc 1 cccOptMutU32LLBC) (.Field (some 1) 0)
    ty := cccMut (cccR 0) cccU32LLBC }

/-- Self-contained multi-function test crate containing:
    - ADT `MyOpt<T>` (`None | Some(T)`),
    - `id = 0`: `bump_u32<'0>(r: &'0 mut u32)` (`*r += 1`),
    - `id = 1`: `call_bump_twice<'0>(r: &'0 mut u32)` calling `bump_u32` twice,
    - `id = 2`: `opt_mut_loop<'0>(opt: MyOpt<&'0 mut u32>) -> u32`,
    - `id = 3`: `relay_2hop<'0, '1, '2>(x: &'0 mut u64) -> &'2 mut u64` (`'0 : '1`, `'1 : '2`, `'0 : '2`),
    - `id = 4`: `bump_second<'0, '1>(a: &'0 mut u32, b: &'1 mut u32)` calling `bump_u32::<'1>(b)` (non-identity region call),
    - `id = 5`: `bump_local() -> u32` calling `bump_u32::<.Erased>(&mut local_x)` (`.Erased` local-borrow region),
    - `id = 6`: `id_poly<T>(x: T) -> T` (polymorphic type-generic callee),
    - `id = 7`: `call_id_u32(v: u32) -> u32` calling `id_poly::<u32>(v)` (Mode-1 generic type instantiation). -/
private def cccMultiFnCrate : Crate :=
  let myOptDecl : TypeDecl :=
    { id := 0
      itemMeta := { name := "crate::MyOpt", shortName := "MyOpt", isLocal := true }
      generics := { numRegions := 0, numTypes := 1 }
      kind := .Enum
        [ { name := "None", fields := [], discriminant := { ty := .Signed .Isize, value := 0 } }
        , { name := "Some", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 0 } }],
            discriminant := { ty := .Signed .Isize, value := 1 } } ]
      layouts := [], monoLayouts := [] }
  let r0 := cccR 0; let r1 := cccR 1; let r2 := cccR 2
  let tMutU32 := cccMut r0 cccU32LLBC
  let tMutU32R1 := cccMut r1 cccU32LLBC
  let tIn64 := cccMut r0 cccU64LLBC; let tOut64 := cccMut r2 cccU64LLBC
  let tVar0 : MiniRust.LLBC.Reg.Ty := .TypeVar { depth := 0, id := 0 }
  let bumpFd : FunDecl :=
    { id := 0
      itemMeta := { name := "crate::bump_u32", shortName := "bump_u32", isLocal := true }
      generics := { numRegions := 1 }
      signature := { inputs := [tMutU32], output := cccUnitLLBC }
      body := some
        { argCount := 1
          locals := [{ index := 0, ty := cccUnitLLBC }, { index := 1, ty := tMutU32 }]
          body := { statements :=
            [ .StorageLive 0
            , .Assign (cccDeref (cccLoc 1 tMutU32) cccU32LLBC)
                (.BinaryOp (.Add .Wrap)
                  (.Copy (cccDeref (cccLoc 1 tMutU32) cccU32LLBC))
                  (.Const { kind := .Integer { ty := .Unsigned .U32, value := 1 }, ty := cccU32LLBC }))
            , .Assign (cccLoc 0 cccUnitLLBC) cccUnitRval
            , .Return ] } } }
  let bumpOp : FnOperand :=
    .Regular { kind := .Fun 0, generics := { regions := [r0], types := [], constGenerics := [], traitRefs := [] } }
  let callBumpTwiceFd : FunDecl :=
    { id := 1
      itemMeta := { name := "crate::call_bump_twice", shortName := "call_bump_twice", isLocal := true }
      generics := { numRegions := 1 }
      signature := { inputs := [tMutU32], output := cccUnitLLBC }
      body := some
        { argCount := 1
          locals := [ { index := 0, ty := cccUnitLLBC }, { index := 1, ty := tMutU32 }
                    , { index := 2, ty := tMutU32 }, { index := 3, ty := tMutU32 } ]
          body := { statements :=
            [ .StorageLive 0
            , .StorageLive 2
            , .Assign (cccLoc 2 tMutU32) (.Ref (cccDeref (cccLoc 1 tMutU32) cccU32LLBC) .Mut)
            , .Call { func := bumpOp, args := [.Move (cccLoc 2 tMutU32)] } (cccLoc 0 cccUnitLLBC) { statements := [] }
            , .StorageDead 2
            , .StorageLive 3
            , .Assign (cccLoc 3 tMutU32) (.Ref (cccDeref (cccLoc 1 tMutU32) cccU32LLBC) .Mut)
            , .Call { func := bumpOp, args := [.Move (cccLoc 3 tMutU32)] } (cccLoc 0 cccUnitLLBC) { statements := [] }
            , .StorageDead 3
            , .Return ] } } }
  let optMutLoopFd : FunDecl :=
    { id := 2
      itemMeta := { name := "crate::opt_mut_loop", shortName := "opt_mut_loop", isLocal := true }
      generics := { numRegions := 1 }
      signature := { inputs := [cccOptMutU32LLBC], output := cccU32LLBC }
      body := some
        { argCount := 1
          locals := [{ index := 0, ty := cccU32LLBC }, { index := 1, ty := cccOptMutU32LLBC }]
          body := { statements :=
            [ .StorageLive 0
            , .Assign (cccLoc 0 cccU32LLBC)
                (.Use (.Const { kind := .Integer { ty := .Unsigned .U32, value := 0 }, ty := cccU32LLBC }))
            , .Loop
                { statements :=
                    [ .Switch
                        { scrutinee := .Copy (cccLoc 1 cccOptMutU32LLBC)
                          branches :=
                            [ ({ kind := .Integer { ty := .Signed .Isize, value := 0 }, ty := cccIsizeLLBC }, 0)
                            , ({ kind := .Integer { ty := .Signed .Isize, value := 1 }, ty := cccIsizeLLBC }, 1) ]
                          fallback := 0 }
                        [ { statements := [ .Break 0 ] }
                        , { statements :=
                              [ .Assign (cccDeref cccOptSomeFieldPl cccU32LLBC)
                                  (.Use (.Const { kind := .Integer { ty := .Unsigned .U32, value := 1 }, ty := cccU32LLBC }))
                              , .Assign (cccLoc 0 cccU32LLBC)
                                  (.BinaryOp (.Add .Wrap)
                                    (.Copy (cccLoc 0 cccU32LLBC))
                                    (.Const { kind := .Integer { ty := .Unsigned .U32, value := 1 }, ty := cccU32LLBC }))
                              , .Assign (cccLoc 1 cccOptMutU32LLBC)
                                  (.Aggregate (.Adt cccOptTref (some 0) none) []) ] } ] ] }
            , .Return ] } } }
  let relay2HopFd : FunDecl :=
    { id := 3
      itemMeta := { name := "crate::relay_2hop", shortName := "relay_2hop", isLocal := true }
      generics := { numRegions := 3, regionsOutlive := [(r0, r1), (r1, r2), (r0, r2)] }
      signature := { inputs := [tIn64], output := tOut64 }
      body := some
        { argCount := 1
          locals := [{ index := 0, ty := tOut64 }, { index := 1, ty := tIn64 }]
          body := { statements :=
            [ .Assign (cccLoc 0 tOut64) (.Ref (cccDeref (cccLoc 1 tIn64) cccU64LLBC) .Mut)
            , .Return ] } } }
  let bumpR1Op : FnOperand :=
    .Regular { kind := .Fun 0, generics := { regions := [r1], types := [], constGenerics := [], traitRefs := [] } }
  let bumpSecondFd : FunDecl :=
    { id := 4
      itemMeta := { name := "crate::bump_second", shortName := "bump_second", isLocal := true }
      generics := { numRegions := 2 }
      signature := { inputs := [tMutU32, tMutU32R1], output := cccUnitLLBC }
      body := some
        { argCount := 2
          locals := [ { index := 0, ty := cccUnitLLBC }, { index := 1, ty := tMutU32 }
                    , { index := 2, ty := tMutU32R1 }, { index := 3, ty := tMutU32R1 } ]
          body := { statements :=
            [ .StorageLive 0
            , .StorageLive 3
            , .Assign (cccLoc 3 tMutU32R1) (.Ref (cccDeref (cccLoc 2 tMutU32R1) cccU32LLBC) .Mut)
            , .Call { func := bumpR1Op, args := [.Move (cccLoc 3 tMutU32R1)] } (cccLoc 0 cccUnitLLBC) { statements := [] }
            , .StorageDead 3
            , .Return ] } } }
  let tMutU32Body := cccMut (.Body 1000000) cccU32LLBC
  let bumpErasedOp : FnOperand :=
    .Regular { kind := .Fun 0, generics := { regions := [.Erased], types := [], constGenerics := [], traitRefs := [] } }
  let bumpLocalFd : FunDecl :=
    { id := 5
      itemMeta := { name := "crate::bump_local", shortName := "bump_local", isLocal := true }
      generics := {}
      signature := { inputs := [], output := cccU32LLBC }
      body := some
        { argCount := 0
          locals := [ { index := 0, ty := cccU32LLBC }, { index := 1, ty := cccU32LLBC }
                    , { index := 2, ty := tMutU32Body }, { index := 3, ty := cccUnitLLBC } ]
          body := { statements :=
            [ .StorageLive 0
            , .StorageLive 1
            , .Assign (cccLoc 1 cccU32LLBC)
                (.Use (.Const { kind := .Integer { ty := .Unsigned .U32, value := 41 }, ty := cccU32LLBC }))
            , .StorageLive 2
            , .Assign (cccLoc 2 tMutU32Body) (.Ref (cccLoc 1 cccU32LLBC) .Mut)
            , .StorageLive 3
            , .Call { func := bumpErasedOp, args := [.Move (cccLoc 2 tMutU32Body)] }
                (cccLoc 3 cccUnitLLBC) { statements := [] }
            , .StorageDead 3
            , .StorageDead 2
            , .Assign (cccLoc 0 cccU32LLBC) (.Use (.Copy (cccLoc 1 cccU32LLBC)))
            , .StorageDead 1
            , .Return ] } } }
  let idPolyFd : FunDecl :=
    { id := 6
      itemMeta := { name := "crate::id_poly", shortName := "id_poly", isLocal := true }
      generics := { numTypes := 1 }
      signature := { inputs := [tVar0], output := tVar0 }
      body := some
        { argCount := 1
          locals := [{ index := 0, ty := tVar0 }, { index := 1, ty := tVar0 }]
          body := { statements :=
            [ .Assign (cccLoc 0 tVar0) (.Use (.Move (cccLoc 1 tVar0)))
            , .Return ] } } }
  let idPolyU32Op : FnOperand :=
    .Regular { kind := .Fun 6, generics := { regions := [], types := [cccU32LLBC], constGenerics := [], traitRefs := [] } }
  let callIdU32Fd : FunDecl :=
    { id := 7
      itemMeta := { name := "crate::call_id_u32", shortName := "call_id_u32", isLocal := true }
      generics := {}
      signature := { inputs := [cccU32LLBC], output := cccU32LLBC }
      body := some
        { argCount := 1
          locals := [{ index := 0, ty := cccU32LLBC }, { index := 1, ty := cccU32LLBC }]
          body := { statements :=
            [ .StorageLive 0
            , .Call { func := idPolyU32Op, args := [.Move (cccLoc 1 cccU32LLBC)] }
                (cccLoc 0 cccU32LLBC) { statements := [] }
            , .Return ] } } }
  { crateName := "ccc_multi_fn"
    targets := []
    typeDecls := #[some myOptDecl]
    funDecls :=
      #[some bumpFd, some callBumpTwiceFd, some optMutLoopFd, some relay2HopFd,
        some bumpSecondFd, some bumpLocalFd, some idPolyFd, some callIdU32Fd]
    globalDecls := #[]
    traitDecls := #[]
    traitImpls := #[] }

#aeneas_certify_crate cccMultiFnCrate as CccTest

private example :
    topoSortSafeFuns cccMultiFnCrate [1, 4, 5, 0, 2, 3, 7, 6] = [0, 1, 4, 5, 2, 3, 6, 7] := by
  decide

private example (o : CccTest.MyOpt U32) :
    CccTest.MyOpt.ofCarrier (CccTest.MyOpt.toCarrier o) = o :=
  CccTest.MyOpt.ofCarrier_toCarrier o

private noncomputable def cccCanBumpModel : PolyFnITreeModel EmptyE cccMultiFnCrate CccTest.bump_u32_decl CccTest.crateAdtMap 64 := @CccTest.bump_u32_model EmptyE
private noncomputable def cccCanBumpBC : BorrowChecksCharonGen cccMultiFnCrate CccTest.bump_u32_decl CccTest.crateAdtMap 64 (@CccTest.bump_u32_model EmptyE) [] (CccTest.bump_u32_calleeSpecs EmptyE) (CccTest.crateL1Env CccTest.bump_u32_decl) := CccTest.bump_u32_borrowChecks EmptyE
private noncomputable def cccCanCallTwiceBC : BorrowChecksCharonGen cccMultiFnCrate CccTest.call_bump_twice_decl CccTest.crateAdtMap 64 (@CccTest.call_bump_twice_model EmptyE) [] (CccTest.call_bump_twice_calleeSpecs EmptyE) (CccTest.crateL1Env CccTest.call_bump_twice_decl) := CccTest.call_bump_twice_borrowChecks EmptyE
private noncomputable def cccCanOptLoopBC : BorrowChecksCharonGen cccMultiFnCrate CccTest.opt_mut_loop_decl CccTest.crateAdtMap 64 (@CccTest.opt_mut_loop_model EmptyE) [] (CccTest.opt_mut_loop_calleeSpecs EmptyE) (CccTest.crateL1Env CccTest.opt_mut_loop_decl) := CccTest.opt_mut_loop_borrowChecks EmptyE
private noncomputable def cccCanRelayBC : BorrowChecksCharonGen cccMultiFnCrate CccTest.relay_2hop_decl CccTest.crateAdtMap 64 (@CccTest.relay_2hop_model EmptyE) [] (CccTest.relay_2hop_calleeSpecs EmptyE) (CccTest.crateL1Env CccTest.relay_2hop_decl) := CccTest.relay_2hop_borrowChecks EmptyE
private noncomputable def cccCanBumpSecondBC : BorrowChecksCharonGen cccMultiFnCrate CccTest.bump_second_decl CccTest.crateAdtMap 64 (@CccTest.bump_second_model EmptyE) [] (CccTest.bump_second_calleeSpecs EmptyE) (CccTest.crateL1Env CccTest.bump_second_decl) := CccTest.bump_second_borrowChecks EmptyE
private noncomputable def cccCanBumpLocalBC : BorrowChecksCharonGen cccMultiFnCrate CccTest.bump_local_decl CccTest.crateAdtMap 64 (@CccTest.bump_local_model EmptyE) [] (CccTest.bump_local_calleeSpecs EmptyE) (CccTest.crateL1Env CccTest.bump_local_decl) := CccTest.bump_local_borrowChecks EmptyE
private noncomputable def cccCanIdPolyBC : BorrowChecksCharonGen cccMultiFnCrate CccTest.id_poly_decl CccTest.crateAdtMap 64 (@CccTest.id_poly_model EmptyE) [] (CccTest.id_poly_calleeSpecs EmptyE) (CccTest.crateL1Env CccTest.id_poly_decl) := CccTest.id_poly_borrowChecks EmptyE
private noncomputable def cccCanCallIdU32BC : BorrowChecksCharonGen cccMultiFnCrate CccTest.call_id_u32_decl CccTest.crateAdtMap 64 (@CccTest.call_id_u32_model EmptyE) [] (CccTest.call_id_u32_calleeSpecs EmptyE) (CccTest.crateL1Env CccTest.call_id_u32_decl) := CccTest.call_id_u32_borrowChecks EmptyE

private noncomputable example {tc cv lay dicts ac co}
    {e : CallSpecEntry EmptyE cccMultiFnCrate
      ({ tyCarriers := tc, constVals := cv, layouts := lay, dicts := dicts,
         adtMap := CccTest.crateAdtMap, aliasFuel := 64, adtCodec := ac, copyOracle := co } :
        PolyTyCtx EmptyE cccMultiFnCrate CccTest.bump_second_decl)}
    (hc : (CccTest.bump_second_calleeSpecs EmptyE).callOracle (tyCarriers := tc) (constVals := cv)
      (layouts := lay) (dicts := dicts) (adtCodec := ac) (copyOracle := co)
      (.Regular { kind := .Fun 0, generics := { regions := [cccR 1], types := [], constGenerics := [], traitRefs := [] } }) = some e) :
    ∃ (res : InstIntraCalleeResult)
      (_ : cccInstIntraCallee? cccMultiFnCrate 64 CccTest.bump_second_decl [] [0, 1]
        (.Regular { kind := .Fun 0, generics := { regions := [cccR 1], types := [], constGenerics := [], traitRefs := [] } }) = some res),
      res.fid = 0 ∧ CccTest.bump_u32_decl = res.fd_callee ∧
      ∃ tcM cvM lM dictsM hIn hRet, ∀ args, e.callModel args =
        _root_.Functor.map (cast hRet) (@CccTest.bump_u32_model EmptyE tcM cvM lM dictsM (cast hIn args)) := by
  rcases mkCrateCalleeSpecTable_intra_callModel_eq rfl rfl
    (m := ⟨0, CccTest.bump_u32_decl, CccTest.bump_u32_decl_eq, @CccTest.bump_u32_model EmptyE⟩) rfl hc
    with ⟨res, hres, hf, hfd, tcM, cvM, lM, dictsM, hIn, hRet, _, hmod⟩
  exact ⟨res, hres, hf, hfd, tcM, cvM, lM, dictsM, hIn, hRet, hmod⟩

end MultiFnCrateCanaries

end Aeneas.Elab