import Proofs.Aeneas.Sym.Gen.SubstInstSigFanout
import Proofs.Aeneas.Sym.Gen.SubstReorgFanout
import Proofs.Aeneas.Sym.Gen.SubstStateRelFanout
import Proofs.Aeneas.Sym.Gen.SubstInitFinalDagFanout
import Proofs.Aeneas.Sym.Gen.GenExpandFanoutMerge

/-!
# Mode-2 Expand-Mode Generic-Calling-Generic Composition (`Aeneas.Sym.Gen.GenExpandCall`)

Implements `M34` (`AENEAS_LLBC_PORT_PLAN.md` `§5.4` item 3) over `M29..M33`:

1. **Section 1 — Expand-Mode (`expandRefMut = true`) Value, Binding, & Call-Abstraction Lowering**:
   - `ExpandLeafBinding`, `ExpandSymTree`, `ExpandSymMap`, `expandFlatSymVal`,
     `expandProjBorrowsEntries`, `expandProjLoansEntries`, `expandShrLoansEntries`.
   - `allocExpandSymTree?`, `extractExpandSymTreeInState?`, and structural well-formedness /
     `valMatchesErasedTy` / `isOwnedReturned` / `hasNoSymB` / `hasNoLoans` lemmas.
   - Entry-expansion lemmas showing how a fresh polymorphic parameter `.symB σ_in (.typeVar vid)`
     from `InitSymDag` expands via certified `Reorg` steps (`expandSymBTuple`, `expandSymBBox`,
     `expandSymRefMut`, `expandSymRefShr`) into `expandFlatSymVal` while recording concrete
     `.loanMut` / `.loanShr` / `.borrowMut` / `.borrowShr` entries in the caller's `canEnd = false`
     abstractions (`synthExpandSymBParam?` / `synthExpandSymBParam?_sound`).
2. **Section 2 — Expand-Mode `.callSymbolic` Lowering & `MergeAbs.projCancel` → `MergeAbs.mutCancel` / `shrCancel` Soundness**:
   - `GenCallArg`, `GenCallPolyStep`, `applyGenCallPolyStep?`, `ExpandCallConcreteStep`,
     `lowerExpandCallStep?`, `lowerExpandCallStep?_sound`, plus `ToAbs` / `borToAbs` bridges.
   - `mergeAbs_expandProjTree_cancel`, `mergeAbs_projCancel_to_mutShrCancel`, and
     `mergeAbs_expandRegionAbs_sound`: proves polymorphic `MergeAbs.projCancel` lowers per region
     to `MergeAbs.mutCancel` / `MergeAbs.shrCancel` (or `MergeAbs.union` on 0-leaf regions).
   - `synthExpandCallMerge?` / `synthExpandCallMerge?_sound` combining `mergeLeafAbsGroup?` with
     dead intermediate `.loanShr` cleanup via `StateRelStep.absEndSharedLoanDrop`.
3. **Section 3 — End-to-End Expand-Call Mode-2 Lowerer (`lowerExpandCallMode2Cert?`) & 4 Kernel `by cbv` Canaries**:
   - `ExpandCallMode2PolyPhase`, `ExpandCallMode2ConcretePhase`, `ExpandCallMode2PolyCert`,
     `ExpandCallMode2LoweredCert`, `lowerExpandCallMode2Cert?`, and `lowerExpandCallMode2Cert?_sound`.
   - 4 kernel-checked `private example ... := by cbv` canaries:
     1. `apply_id_twice<&'2 mut u32>`
     2. `apply_id_twice<(&'2 mut u32, &'3 mut u64)>`
     3. `apply_id_twice<(&'2 mut u32, &'2 mut u64)>`
     4. `apply_id_twice<&'2 u32>`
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

/-! ## Internal Helpers (`expCall_*`) -/

section ExpCallHelpers

private def expCall_mapAttach {α β : Type} : (xs : List α) → (∀ x ∈ xs, β) → List β
  | [], _ => []
  | x :: xs, f => f x (.head _) :: expCall_mapAttach xs (fun z hz => f z (.tail _ hz))

private def expCall_flatMapAttach {α β : Type} : (xs : List α) → (∀ x ∈ xs, List β) → List β
  | [], _ => []
  | x :: xs, f => f x (.head _) ++ expCall_flatMapAttach xs (fun z hz => f z (.tail _ hz))

private def expCall_allAttach {α : Type} : (xs : List α) → (∀ x ∈ xs, Bool) → Bool
  | [], _ => true
  | x :: xs, f => f x (.head _) && expCall_allAttach xs (fun z hz => f z (.tail _ hz))

private def expCall_foldlAttach? {α σ β : Type} (s : σ) :
    (xs : List α) → (σ → ∀ x ∈ xs, Option (β × σ)) → Option (List β × σ)
  | [], _ => some ([], s)
  | x :: xs, f =>
    match f s x (.head _) with
    | none => none
    | some (y, s') =>
      match expCall_foldlAttach? s' xs (fun st z hz => f st z (.tail _ hz)) with
      | none => none
      | some (ys, s'') => some (y :: ys, s'')

private def expCall_foldlPairAttach? {α β γ : Type} :
    (xs : List α) → (ys : List β) → (∀ x ∈ xs, β → Option γ) → Option (List γ)
  | [], [], _ => some []
  | x :: xs, y :: ys, f =>
    match f x (.head _) y with
    | none => none
    | some z =>
      match expCall_foldlPairAttach? xs ys (fun a ha b => f a (.tail _ ha) b) with
      | none => none
      | some zs => some (z :: zs)
  | _, _, _ => none

private theorem expCall_mapAttach_eq {α β : Type} (xs : List α) (g : α → β) :
    expCall_mapAttach xs (fun x _ => g x) = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [expCall_mapAttach, List.map_cons, ih]

private theorem expCall_flatMapAttach_eq {α β : Type} (xs : List α) (g : α → List β) :
    expCall_flatMapAttach xs (fun x _ => g x) = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [expCall_flatMapAttach, List.flatMap_cons, ih]

private theorem expCall_allAttach_eq {α : Type} (xs : List α) (p : α → Bool) :
    expCall_allAttach xs (fun x _ => p x) = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [expCall_allAttach, List.all_cons, ih]

private theorem expCall_attach_any_eq {α : Type} (xs : List α) (p : α → Bool) :
    (xs.attach.any fun x => p x.1) = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.attach_cons, List.any_cons, List.any_cons, List.any_map]; exact congrArg (p x || ·) ih

private theorem expCall_attach_all_eq {α : Type} (xs : List α) (p : α → Bool) :
    (xs.attach.all fun x => p x.1) = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.attach_cons, List.all_cons, List.all_cons, List.all_map]; exact congrArg (p x && ·) ih

private theorem expCall_runStateRelTrace?_append {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω₀ Ω₁ Ω₂ : SymState} {tr₁ tr₂ : List StateRelStep}
    (h₁ : runStateRelTrace? krate opaqueAdts Ω₀ tr₁ = some Ω₁)
    (h₂ : runStateRelTrace? krate opaqueAdts Ω₁ tr₂ = some Ω₂) :
    runStateRelTrace? krate opaqueAdts Ω₀ (tr₁ ++ tr₂) = some Ω₂ := by
  induction tr₁ generalizing Ω₀ with
  | nil => simp only [runStateRelTrace?, Option.some.injEq] at h₁; subst h₁; simpa using h₂
  | cons s rest ih =>
    simp only [runStateRelTrace?, Option.bind_eq_some_iff] at h₁
    rcases h₁ with ⟨Ωm, hm, hr⟩
    simp only [List.cons_append, runStateRelTrace?, hm, Option.bind_some]; exact ih hr

private theorem expCall_runReorgTrace?_append {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω₀ Ω₁ Ω₂ : SymState} {tr₁ tr₂ : List ReorgStep}
    (h₁ : runReorgTrace? krate opaqueAdts Ω₀ tr₁ = some Ω₁)
    (h₂ : runReorgTrace? krate opaqueAdts Ω₁ tr₂ = some Ω₂) :
    runReorgTrace? krate opaqueAdts Ω₀ (tr₁ ++ tr₂) = some Ω₂ := by
  induction tr₁ generalizing Ω₀ with
  | nil => simp only [runReorgTrace?, Option.some.injEq] at h₁; subst h₁; simpa using h₂
  | cons s rest ih =>
    dsimp only [runReorgTrace?] at h₁
    cases happ : applyReorgStep? krate opaqueAdts Ω₀ s with
    | none => simp [happ] at h₁
    | some Ωm =>
      simp only [happ] at h₁; simp only [List.cons_append, runReorgTrace?, happ]; exact ih h₁

private def expCall_chainStateRel? {α : Type} (krate : Crate) (opaqueAdts : List TypeDeclId)
    (f : SymState → α → Option (List StateRelStep × SymState))
    (Ω : SymState) : List α → Option (List StateRelStep × SymState)
  | [] => some ([], Ω)
  | x :: xs => do
    let (tr₁, Ω₁) ← f Ω x
    let (tr₂, Ω₂) ← expCall_chainStateRel? krate opaqueAdts f Ω₁ xs
    return (tr₁ ++ tr₂, Ω₂)

private theorem expCall_chainStateRel?_sound {α : Type} (krate : Crate) (opaqueAdts : List TypeDeclId)
    (f : SymState → α → Option (List StateRelStep × SymState))
    (hf : ∀ Ω a tr Ω', f Ω a = some (tr, Ω') → runStateRelTrace? krate opaqueAdts Ω tr = some Ω') :
    ∀ (xs : List α) (Ω Ω' : SymState) (tr : List StateRelStep),
      expCall_chainStateRel? krate opaqueAdts f Ω xs = some (tr, Ω') →
      runStateRelTrace? krate opaqueAdts Ω tr = some Ω'
  | [], _, _, _, h => by
    simp only [expCall_chainStateRel?, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | x :: xs, Ω, Ω', tr, h => by
    simp only [expCall_chainStateRel?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨tr₁, Ω₁⟩, h₁, ⟨tr₂, Ω₂⟩, h₂, rfl, rfl⟩
    exact expCall_runStateRelTrace?_append (hf Ω x tr₁ Ω₁ h₁)
      (expCall_chainStateRel?_sound krate opaqueAdts f hf xs Ω₁ Ω₂ tr₂ h₂)

private theorem expCall_nodup_range_add (base n : Nat) :
    ((List.range n).map fun k => base + k).Nodup := by
  induction n generalizing base with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, Nat.add_zero, List.nodup_cons]
    refine ⟨fun hm => by obtain ⟨k, _, hk⟩ := List.mem_map.mp hm; omega,
      by simpa [Nat.add_assoc, Nat.add_comm 1] using ih (base + 1)⟩

private theorem expCall_foldl_pushAbs_getLocal {xs : List RegionAbs} {Ω : SymState} {x : LocalId} :
    (xs.foldl (fun st A => st.pushAbs A) Ω).getLocal? x = Ω.getLocal? x := by
  induction xs generalizing Ω with
  | nil => rfl
  | cons A rest ih => simp only [List.foldl_cons]; rw [ih]; rfl

private theorem expCall_mem_foldl_pushAbs {xs : List RegionAbs} {Ω : SymState} {A : RegionAbs}
    (h : A ∈ xs) : A ∈ (xs.foldl (fun st B => st.pushAbs B) Ω).abs := by
  have hpres : ∀ (ys : List RegionAbs) (st : SymState), A ∈ st.abs →
      A ∈ (ys.foldl (fun s B => s.pushAbs B) st).abs := by
    intro ys; induction ys with
    | nil => intro _ hst; exact hst
    | cons B ys' ih_ys => intro st hst; simp only [List.foldl_cons]; exact ih_ys (st.pushAbs B) (by simp [SymState.pushAbs, hst])
  induction xs generalizing Ω with
  | nil => cases h
  | cons B rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact hpres rest (Ω.pushAbs A) (by simp [SymState.pushAbs])
    · exact ih hrest

private theorem expCall_eraseDups_pair_self {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ([x] ++ [x]).eraseDups = [x] := by
  change List.eraseDupsBy (· == ·) [x, x] = [x]
  simp [List.eraseDupsBy, List.eraseDupsBy.loop]

end ExpCallHelpers

/-! ## Section 1: Expand-Mode (`expandRefMut = true`) Value, Binding, & Call-Abstraction Lowering -/

section ExpandModeBindings

/-- Single leaf binding under `expandRefMut = true` (`ValidTyArgFlat` leaf kinds):
    - `plain ty symId`: borrow-free leaf `.sym symId ty` with no abstraction entries;
    - `mutRef ρ innerTy loanId innerSym`: mutable leaf `&'ρ mut innerTy` represented as
      `.borrowMut loanId (.sym innerSym innerTy)`, emitting `.borrowMut loanId (.ignored innerTy)`
      on consumption (`expandProjBorrowsEntries`) and `.loanMut loanId innerTy` on production
      (`expandProjLoansEntries`);
    - `shrRef ρ innerTy loanId snapVal`: shared leaf `&'ρ innerTy` represented as
      `.borrowShr loanId innerTy`, emitting `.borrowShr loanId innerTy` on consumption and
      `.loanShr loanId snapVal` on production. -/
inductive ExpandLeafBinding where
  | plain  (ty : SymTy) (symId : SymId)
  | mutRef (ρ : RegionVar) (innerTy : SymTy) (loanId : LLBC.Loan) (innerSym : SymId)
  | shrRef (ρ : RegionVar) (innerTy : SymTy) (loanId : LLBC.Loan) (snapVal : SymVal)
  deriving DecidableEq, Repr, Inhabited

namespace ExpandLeafBinding

/-- Instantiated `SymTy` of an `ExpandLeafBinding`. -/
def toSymTy : ExpandLeafBinding → SymTy
  | .plain ty _ => ty
  | .mutRef ρ innerTy _ _ => .ref ρ innerTy .Mut
  | .shrRef ρ innerTy _ _ => .ref ρ innerTy .Shared

/-- Expanded concrete `SymVal` of an `ExpandLeafBinding`. -/
def toSymVal : ExpandLeafBinding → SymVal
  | .plain ty σ => .sym σ ty
  | .mutRef _ innerTy ℓ σ => .borrowMut ℓ (.sym σ innerTy)
  | .shrRef _ innerTy ℓ _ => .borrowShr ℓ innerTy

/-- Concrete `.projBorrows`-lowering entries at region `ρ` for this leaf. -/
def projBorrowsEntries (ρ : RegionVar) : ExpandLeafBinding → List AbsProjEntry
  | .plain _ _ => []
  | .mutRef ρ' innerTy ℓ _ => if ρ' == ρ then [.borrowMut ℓ (.ignored innerTy)] else []
  | .shrRef ρ' innerTy ℓ _ => if ρ' == ρ then [.borrowShr ℓ innerTy] else []

/-- Concrete `.projLoans`-lowering entries at region `ρ` for this leaf. -/
def projLoansEntries (ρ : RegionVar) : ExpandLeafBinding → List AbsProjEntry
  | .plain _ _ => []
  | .mutRef ρ' innerTy ℓ _ => if ρ' == ρ then [.loanMut ℓ innerTy] else []
  | .shrRef ρ' _ ℓ snap => if ρ' == ρ then [.loanShr ℓ snap] else []

/-- Residual `.loanShr`-only entries at region `ρ` retained after `MergeAbs.shrCancel`. -/
def shrLoansEntries (ρ : RegionVar) : ExpandLeafBinding → List AbsProjEntry
  | .shrRef ρ' _ ℓ snap => if ρ' == ρ then [.loanShr ℓ snap] else []
  | _ => []

/-- Declarative well-formedness of a single `ExpandLeafBinding`. -/
def WF : ExpandLeafBinding → Prop
  | .plain ty _ => ty.hasNoRegions = true ∧ ty.hasBorrows = false
  | .mutRef ρ innerTy _ _ => ρ ≠ .erased ∧ innerTy.hasNoRegions = true ∧ innerTy.hasBorrows = false
  | .shrRef ρ innerTy _ snap =>
      ρ ≠ .erased ∧ innerTy.hasNoRegions = true ∧ innerTy.hasBorrows = false ∧
      snap.hasNoLoansOrBorrows = true ∧ snap.isShrDropVal = true ∧
      snap.hasNoSymB = true ∧ snap.srHasNoBot = true

/-- Computable well-formedness check for `ExpandLeafBinding`. -/
def wf : ExpandLeafBinding → Bool
  | .plain ty _ => ty.hasNoRegions && !ty.hasBorrows
  | .mutRef ρ innerTy _ _ => ρ != .erased && innerTy.hasNoRegions && !innerTy.hasBorrows
  | .shrRef ρ innerTy _ snap =>
      ρ != .erased && innerTy.hasNoRegions && !innerTy.hasBorrows &&
      snap.hasNoLoansOrBorrows && snap.isShrDropVal && snap.hasNoSymB && snap.srHasNoBot

theorem wf_iff (b : ExpandLeafBinding) : b.wf = true ↔ b.WF := by
  cases b <;> simp [wf, WF, and_assoc]

end ExpandLeafBinding

/-- Structured expand-mode (`expandRefMut = true`) binding tree associating a polymorphic
    symbolic variable with its concrete borrow-expanded `SymVal` tree across flat Mode-2 shapes
    (`plain`, `mutRef`, `shrRef`, `box`, `tuple`). -/
inductive ExpandSymTree where
  | leaf  (binding : ExpandLeafBinding)
  | box   (inner : ExpandSymTree)
  | tuple (elems : List ExpandSymTree)
  deriving Repr, Inhabited

private def expCall_treeBeq : ExpandSymTree → ExpandSymTree → Bool
  | .leaf b₁, .leaf b₂ => b₁ == b₂
  | .box i₁, .box i₂ => expCall_treeBeq i₁ i₂
  | .tuple ts₁, .tuple ts₂ =>
    ts₁.length == ts₂.length &&
    expCall_allAttach (ts₁.zip ts₂) fun p hp =>
      have : sizeOf p.1 < sizeOf ts₁ := by have := list_mem_sizeOf_lt (List.of_mem_zip hp).1; omega
      expCall_treeBeq p.1 p.2
  | _, _ => false
termination_by t _ => sizeOf t

instance : BEq ExpandSymTree := ⟨expCall_treeBeq⟩

/-- Instantiated `SymTy` reconstructed from an `ExpandSymTree`. -/
def ExpandSymTree.toSymTy : ExpandSymTree → SymTy
  | .leaf b => b.toSymTy
  | .box inner => .box inner.toSymTy
  | .tuple elems => .tuple (expCall_mapAttach elems (fun e _ => e.toSymTy))
termination_by t => sizeOf t

@[simp] theorem ExpandSymTree.toSymTy_leaf (b : ExpandLeafBinding) : (ExpandSymTree.leaf b).toSymTy = b.toSymTy := by
  rw [ExpandSymTree.toSymTy.eq_def]
@[simp] theorem ExpandSymTree.toSymTy_box (inner : ExpandSymTree) : (ExpandSymTree.box inner).toSymTy = .box inner.toSymTy := by
  rw [ExpandSymTree.toSymTy.eq_def]
@[simp] theorem ExpandSymTree.toSymTy_tuple (elems : List ExpandSymTree) :
    (ExpandSymTree.tuple elems).toSymTy = .tuple (elems.map ExpandSymTree.toSymTy) := by
  rw [ExpandSymTree.toSymTy.eq_def]; dsimp only; congr 1; exact expCall_mapAttach_eq elems ExpandSymTree.toSymTy

/-- Concrete borrow-expanded `SymVal` tree (`expandRefMut = true`):
    - `.borrowMut ℓ_i (.sym σ_i U_i)` on `&'ρ mut U` leaves;
    - `.borrowShr ℓ_i U_i` on `&'ρ U` leaves;
    - `.tuple [...]` / `.box ...` on container shapes;
    - `.sym σ_i τ_inst` on borrow-free leaves. -/
def expandFlatSymVal : ExpandSymTree → SymVal
  | .leaf b => b.toSymVal
  | .box inner => .box (expandFlatSymVal inner)
  | .tuple elems => .tuple (expCall_mapAttach elems (fun e _ => expandFlatSymVal e))
termination_by t => sizeOf t

@[simp] theorem expandFlatSymVal_leaf (b : ExpandLeafBinding) : expandFlatSymVal (.leaf b) = b.toSymVal := by
  rw [expandFlatSymVal.eq_def]
@[simp] theorem expandFlatSymVal_box (inner : ExpandSymTree) : expandFlatSymVal (.box inner) = .box (expandFlatSymVal inner) := by
  rw [expandFlatSymVal.eq_def]
@[simp] theorem expandFlatSymVal_tuple (elems : List ExpandSymTree) :
    expandFlatSymVal (.tuple elems) = .tuple (elems.map expandFlatSymVal) := by
  rw [expandFlatSymVal.eq_def]; dsimp only; congr 1; exact expCall_mapAttach_eq elems expandFlatSymVal

theorem expandFlatSymVal_ne_bot (tree : ExpandSymTree) (ty : SymTy) : expandFlatSymVal tree ≠ .bot ty := by
  cases tree with | leaf b => cases b <;> simp [ExpandLeafBinding.toSymVal] | box _ => simp | tuple _ => simp

/-- Concrete per-region `.projBorrows` lowering entries for `tree` at region `ρ`. -/
def expandProjBorrowsEntries (ρ : RegionVar) : ExpandSymTree → List AbsProjEntry
  | .leaf b => b.projBorrowsEntries ρ
  | .box inner => expandProjBorrowsEntries ρ inner
  | .tuple elems => expCall_flatMapAttach elems (fun e _ => expandProjBorrowsEntries ρ e)
termination_by t => sizeOf t

@[simp] theorem expandProjBorrowsEntries_leaf (ρ : RegionVar) (b : ExpandLeafBinding) :
    expandProjBorrowsEntries ρ (.leaf b) = b.projBorrowsEntries ρ := by rw [expandProjBorrowsEntries.eq_def]
@[simp] theorem expandProjBorrowsEntries_box (ρ : RegionVar) (inner : ExpandSymTree) :
    expandProjBorrowsEntries ρ (.box inner) = expandProjBorrowsEntries ρ inner := by rw [expandProjBorrowsEntries.eq_def]
@[simp] theorem expandProjBorrowsEntries_tuple (ρ : RegionVar) (elems : List ExpandSymTree) :
    expandProjBorrowsEntries ρ (.tuple elems) = elems.flatMap (expandProjBorrowsEntries ρ) := by
  rw [expandProjBorrowsEntries.eq_def]; dsimp only; exact expCall_flatMapAttach_eq elems (expandProjBorrowsEntries ρ)

/-- Concrete per-region `.projLoans` lowering entries for `tree` at region `ρ`. -/
def expandProjLoansEntries (ρ : RegionVar) : ExpandSymTree → List AbsProjEntry
  | .leaf b => b.projLoansEntries ρ
  | .box inner => expandProjLoansEntries ρ inner
  | .tuple elems => expCall_flatMapAttach elems (fun e _ => expandProjLoansEntries ρ e)
termination_by t => sizeOf t

@[simp] theorem expandProjLoansEntries_leaf (ρ : RegionVar) (b : ExpandLeafBinding) :
    expandProjLoansEntries ρ (.leaf b) = b.projLoansEntries ρ := by rw [expandProjLoansEntries.eq_def]
@[simp] theorem expandProjLoansEntries_box (ρ : RegionVar) (inner : ExpandSymTree) :
    expandProjLoansEntries ρ (.box inner) = expandProjLoansEntries ρ inner := by rw [expandProjLoansEntries.eq_def]
@[simp] theorem expandProjLoansEntries_tuple (ρ : RegionVar) (elems : List ExpandSymTree) :
    expandProjLoansEntries ρ (.tuple elems) = elems.flatMap (expandProjLoansEntries ρ) := by
  rw [expandProjLoansEntries.eq_def]; dsimp only; exact expCall_flatMapAttach_eq elems (expandProjLoansEntries ρ)

/-- Residual `.loanShr` entries at region `ρ` retained after `MergeAbs.shrCancel`. -/
def expandShrLoansEntries (ρ : RegionVar) : ExpandSymTree → List AbsProjEntry
  | .leaf b => b.shrLoansEntries ρ
  | .box inner => expandShrLoansEntries ρ inner
  | .tuple elems => expCall_flatMapAttach elems (fun e _ => expandShrLoansEntries ρ e)
termination_by t => sizeOf t

@[simp] theorem expandShrLoansEntries_leaf (ρ : RegionVar) (b : ExpandLeafBinding) :
    expandShrLoansEntries ρ (.leaf b) = b.shrLoansEntries ρ := by rw [expandShrLoansEntries.eq_def]
@[simp] theorem expandShrLoansEntries_box (ρ : RegionVar) (inner : ExpandSymTree) :
    expandShrLoansEntries ρ (.box inner) = expandShrLoansEntries ρ inner := by rw [expandShrLoansEntries.eq_def]
@[simp] theorem expandShrLoansEntries_tuple (ρ : RegionVar) (elems : List ExpandSymTree) :
    expandShrLoansEntries ρ (.tuple elems) = elems.flatMap (expandShrLoansEntries ρ) := by
  rw [expandShrLoansEntries.eq_def]; dsimp only; exact expCall_flatMapAttach_eq elems (expandShrLoansEntries ρ)

/-- Computable well-formedness check on `ExpandSymTree`. -/
def ExpandSymTree.wf : ExpandSymTree → Bool
  | .leaf b => b.wf
  | .box inner => inner.wf
  | .tuple elems => expCall_allAttach elems (fun e _ => e.wf)
termination_by t => sizeOf t

@[simp] theorem ExpandSymTree.wf_leaf (b : ExpandLeafBinding) : (ExpandSymTree.leaf b).wf = b.wf := by
  rw [ExpandSymTree.wf.eq_def]
@[simp] theorem ExpandSymTree.wf_box (inner : ExpandSymTree) : (ExpandSymTree.box inner).wf = inner.wf := by
  rw [ExpandSymTree.wf.eq_def]
@[simp] theorem ExpandSymTree.wf_tuple (elems : List ExpandSymTree) :
    (ExpandSymTree.tuple elems).wf = elems.all ExpandSymTree.wf := by
  rw [ExpandSymTree.wf.eq_def]; dsimp only; exact expCall_allAttach_eq elems ExpandSymTree.wf

/-- Declarative well-formedness of an `ExpandSymTree` (`tree.wf = true`). -/
def ExpandSymTree.WF (tree : ExpandSymTree) : Prop := tree.wf = true

/-- Expand-mode binding environment mapping polymorphic `SymId`s to `ExpandSymTree`s. -/
abbrev ExpandSymMap := List (SymId × ExpandSymTree)

namespace ExpandSymMap

def lookup? (m : ExpandSymMap) (σ : SymId) : Option ExpandSymTree :=
  (m.find? (fun p => p.1 == σ)).map Prod.snd

def insert (m : ExpandSymMap) (σ : SymId) (tree : ExpandSymTree) : ExpandSymMap :=
  (σ, tree) :: m

@[simp] theorem lookup?_insert_self (m : ExpandSymMap) (σ : SymId) (tree : ExpandSymTree) :
    (m.insert σ tree).lookup? σ = some tree := by simp [insert, lookup?]

theorem lookup?_insert_ne (m : ExpandSymMap) {σ σ' : SymId} (tree : ExpandSymTree) (hne : σ' ≠ σ) :
    (m.insert σ tree).lookup? σ' = m.lookup? σ' := by
  simp only [insert, lookup?, List.find?_cons]; rw [beq_false_of_ne hne.symm]

end ExpandSymMap

/-! ### Structural Well-Formedness & Value Predicates on `expandFlatSymVal` -/

theorem expandFlatSymVal_hasNoSymB (tree : ExpandSymTree) (hwf : tree.WF) :
    (expandFlatSymVal tree).hasNoSymB = true := by
  cases ht : tree with
  | leaf b => subst ht; cases b <;> simp [ExpandLeafBinding.toSymVal, SymVal.hasNoSymB]
  | box inner =>
    subst ht; rw [expandFlatSymVal_box, SymVal.hasNoSymB.eq_def]
    exact expandFlatSymVal_hasNoSymB inner (by simpa [ExpandSymTree.WF] using hwf)
  | tuple elems =>
    subst ht
    simp only [ExpandSymTree.WF, ExpandSymTree.wf_tuple, List.all_eq_true] at hwf
    rw [expandFlatSymVal_tuple, SymVal.hasNoSymB.eq_def]; dsimp only
    rw [expCall_attach_any_eq (elems.map expandFlatSymVal) (fun v => !v.hasNoSymB)]
    simp only [Bool.not_eq_true', List.any_eq_false]
    intro f hf; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    have : sizeOf e < sizeOf (ExpandSymTree.tuple elems) := by have := list_mem_sizeOf_lt he; simp_wf; omega
    rw [expandFlatSymVal_hasNoSymB e (hwf e he)]; simp
termination_by sizeOf tree

theorem expandFlatSymVal_hasNoLoans (tree : ExpandSymTree) :
    (expandFlatSymVal tree).hasNoLoans = true := by
  cases ht : tree with
  | leaf b => subst ht; cases b <;> simp [ExpandLeafBinding.toSymVal, SymVal.hasNoLoans, SymVal.hasLoans]
  | box inner =>
    subst ht; rw [expandFlatSymVal_box, SymVal.hasNoLoans, SymVal.hasLoans.eq_def]
    exact expandFlatSymVal_hasNoLoans inner
  | tuple elems =>
    subst ht; rw [expandFlatSymVal_tuple, SymVal.hasNoLoans, SymVal.hasLoans.eq_def]; dsimp only
    rw [expCall_attach_any_eq (elems.map expandFlatSymVal) SymVal.hasLoans]
    simp only [Bool.not_eq_true', List.any_eq_false]
    intro f hf; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    have : sizeOf e < sizeOf (ExpandSymTree.tuple elems) := by have := list_mem_sizeOf_lt he; simp_wf; omega
    simpa [SymVal.hasNoLoans] using expandFlatSymVal_hasNoLoans e
termination_by sizeOf tree

theorem expandFlatSymVal_srHasNoBot (tree : ExpandSymTree) :
    (expandFlatSymVal tree).srHasNoBot = true := by
  cases ht : tree with
  | leaf b => subst ht; cases b <;> simp [ExpandLeafBinding.toSymVal, SymVal.srHasNoBot]
  | box inner =>
    subst ht; rw [expandFlatSymVal_box, SymVal.srHasNoBot.eq_def]; exact expandFlatSymVal_srHasNoBot inner
  | tuple elems =>
    subst ht; rw [expandFlatSymVal_tuple, SymVal.srHasNoBot.eq_def]; dsimp only
    rw [expCall_attach_any_eq (elems.map expandFlatSymVal) (fun v => !v.srHasNoBot)]
    simp only [Bool.not_eq_true', List.any_eq_false]
    intro f hf; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    have : sizeOf e < sizeOf (ExpandSymTree.tuple elems) := by have := list_mem_sizeOf_lt he; simp_wf; omega
    rw [expandFlatSymVal_srHasNoBot e]; simp
termination_by sizeOf tree

theorem expandFlatSymVal_hasIgnored_false (tree : ExpandSymTree) :
    (expandFlatSymVal tree).hasIgnored = false := by
  cases ht : tree with
  | leaf b => subst ht; cases b <;> simp [ExpandLeafBinding.toSymVal, SymVal.hasIgnored]
  | box inner =>
    subst ht; rw [expandFlatSymVal_box, SymVal.hasIgnored.eq_def]; exact expandFlatSymVal_hasIgnored_false inner
  | tuple elems =>
    subst ht; rw [expandFlatSymVal_tuple, SymVal.hasIgnored.eq_def]; dsimp only
    rw [expCall_attach_any_eq (elems.map expandFlatSymVal) SymVal.hasIgnored]
    simp only [List.any_eq_false]
    intro f hf; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    have : sizeOf e < sizeOf (ExpandSymTree.tuple elems) := by have := list_mem_sizeOf_lt he; simp_wf; omega
    rw [expandFlatSymVal_hasIgnored_false e]; simp
termination_by sizeOf tree

theorem expandFlatSymVal_isOwnedReturned (tree : ExpandSymTree) :
    (expandFlatSymVal tree).isOwnedReturned = true := by
  cases ht : tree with
  | leaf b => subst ht; cases b <;> simp [ExpandLeafBinding.toSymVal, SymVal.isOwnedReturned]
  | box inner =>
    subst ht; rw [expandFlatSymVal_box, SymVal.isOwnedReturned.eq_def]; exact expandFlatSymVal_isOwnedReturned inner
  | tuple elems =>
    subst ht; rw [expandFlatSymVal_tuple, SymVal.isOwnedReturned.eq_def]; dsimp only
    rw [expCall_attach_all_eq (elems.map expandFlatSymVal) SymVal.isOwnedReturned, List.all_eq_true]
    intro f hf; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    have : sizeOf e < sizeOf (ExpandSymTree.tuple elems) := by have := list_mem_sizeOf_lt he; simp_wf; omega
    exact expandFlatSymVal_isOwnedReturned e
termination_by sizeOf tree

theorem expandFlatSymVal_valMatchesErasedTy_at (krate : Crate) (opaqueAdts : List TypeDeclId) :
    ∀ (fuel : Nat) (tree : ExpandSymTree),
      tree.WF → sizeOf tree ≤ fuel →
      valMatchesErasedTy krate opaqueAdts (expandFlatSymVal tree) tree.toSymTy (fuel + 1) = true
  | 0, tree, _, hle => by
    exfalso
    have hpos : 1 ≤ sizeOf tree := by
      cases tree with
      | leaf b => simp only [ExpandSymTree.leaf.sizeOf_spec]; omega
      | box i => simp only [ExpandSymTree.box.sizeOf_spec]; omega
      | tuple es => simp only [ExpandSymTree.tuple.sizeOf_spec]; omega
    omega
  | f' + 1, .leaf b, _, _ => by
    cases b with
    | plain ty σ =>
      simp only [expandFlatSymVal_leaf, ExpandSymTree.toSymTy_leaf,
        ExpandLeafBinding.toSymVal, ExpandLeafBinding.toSymTy]
      exact valMatchesErasedTy_of_ty?_eq (v := .sym σ ty) (ty₀ := ty) rfl (by simp [SymVal.ty?]) rfl
    | mutRef ρ innerTy ℓ σ =>
      have hm := valMatchesErasedTy_of_ty?_eq (krate := krate) (opaqueAdts := opaqueAdts)
        (fuel := f') (v := .sym σ innerTy) (ty₀ := innerTy) (ty := innerTy) rfl (by simp [SymVal.ty?]) rfl
      simp only [expandFlatSymVal_leaf, ExpandSymTree.toSymTy_leaf, ExpandLeafBinding.toSymVal,
        ExpandLeafBinding.toSymTy]
      rw [valMatchesErasedTy.eq_def]; exact hm
    | shrRef ρ innerTy ℓ _ =>
      simp only [expandFlatSymVal_leaf, ExpandSymTree.toSymTy_leaf,
        ExpandLeafBinding.toSymVal, ExpandLeafBinding.toSymTy]
      exact valMatchesErasedTy_of_ty?_eq (v := .borrowShr ℓ innerTy)
        (ty₀ := .ref .erased innerTy .Shared) rfl (by simp [SymVal.ty?]) (by simp [SymTy.substRegion])
  | f' + 1, .box inner, ht, hle => by
    have hi : inner.WF := by simpa [ExpandSymTree.WF] using ht
    have hsz : sizeOf inner ≤ f' := by simp only [ExpandSymTree.box.sizeOf_spec] at hle; omega
    simp only [expandFlatSymVal_box, ExpandSymTree.toSymTy_box]; rw [valMatchesErasedTy.eq_def]
    exact expandFlatSymVal_valMatchesErasedTy_at krate opaqueAdts f' inner hi hsz
  | f' + 1, .tuple elems, ht, hle => by
    simp only [ExpandSymTree.WF, ExpandSymTree.wf_tuple, List.all_eq_true] at ht
    simp only [expandFlatSymVal_tuple, ExpandSymTree.toSymTy_tuple]
    rw [valMatchesErasedTy.eq_def]; dsimp only
    simp only [Bool.and_eq_true, List.length_map, beq_self_eq_true, true_and, List.all_eq_true]
    intro p hp
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
    rw [List.getElem_zip, List.getElem_map, List.getElem_map] at hget
    have hk' : k < elems.length := by simp at hk; exact hk
    have he := List.getElem_mem hk'
    have hsz_e : sizeOf (elems[k]'hk') ≤ f' := by
      have hlt : sizeOf (elems[k]'hk') < sizeOf (ExpandSymTree.tuple elems) := by
        have := list_mem_sizeOf_lt he; simp_wf; omega
      omega
    rw [← hget]
    exact expandFlatSymVal_valMatchesErasedTy_at krate opaqueAdts f' (elems[k]'hk') (ht _ he) hsz_e

theorem expandFlatSymVal_valMatchesErasedTy (krate : Crate) (opaqueAdts : List TypeDeclId)
    (tree : ExpandSymTree) (hwf : tree.WF) (hsz : sizeOf tree ≤ 31) :
    valMatchesErasedTy krate opaqueAdts (expandFlatSymVal tree) tree.toSymTy 32 = true :=
  expandFlatSymVal_valMatchesErasedTy_at krate opaqueAdts 31 tree hwf hsz

theorem expandProjBorrowsEntries_noBorrows_of_plain {ρ : RegionVar} {ty : SymTy} {σ : SymId} :
    expandProjBorrowsEntries ρ (.leaf (.plain ty σ)) = [] := by simp [ExpandLeafBinding.projBorrowsEntries]

theorem expandProjLoansEntries_noBorrows_of_plain {ρ : RegionVar} {ty : SymTy} {σ : SymId} :
    expandProjLoansEntries ρ (.leaf (.plain ty σ)) = [] := by simp [ExpandLeafBinding.projLoansEntries]

theorem expandProjBorrowsEntries_hasNoLoans (ρ : RegionVar) (tree : ExpandSymTree) :
    ∀ e ∈ expandProjBorrowsEntries ρ tree, e.isActiveLoan = false := by
  cases ht : tree with
  | leaf b =>
    subst ht; cases b with
    | plain _ _ => simp [ExpandLeafBinding.projBorrowsEntries]
    | mutRef _ _ _ _ => simp only [expandProjBorrowsEntries_leaf, ExpandLeafBinding.projBorrowsEntries]; split <;> simp [AbsProjEntry.isActiveLoan]
    | shrRef _ _ _ _ => simp only [expandProjBorrowsEntries_leaf, ExpandLeafBinding.projBorrowsEntries]; split <;> simp [AbsProjEntry.isActiveLoan]
  | box inner => subst ht; simpa using expandProjBorrowsEntries_hasNoLoans ρ inner
  | tuple elems =>
    subst ht; intro e he; rw [expandProjBorrowsEntries_tuple, List.mem_flatMap] at he
    rcases he with ⟨el, hel, hm⟩
    have : sizeOf el < sizeOf (ExpandSymTree.tuple elems) := by have := list_mem_sizeOf_lt hel; simp_wf; omega
    exact expandProjBorrowsEntries_hasNoLoans ρ el e hm
termination_by sizeOf tree

theorem expandProjLoansEntries_hasNoBorrows (ρ : RegionVar) (tree : ExpandSymTree) :
    ∀ e ∈ expandProjLoansEntries ρ tree,
      (∀ ℓ v, e ≠ .borrowMut ℓ v) ∧ (∀ ℓ ty, e ≠ .borrowShr ℓ ty) := by
  cases ht : tree with
  | leaf b =>
    subst ht; cases b with
    | plain _ _ => simp [ExpandLeafBinding.projLoansEntries]
    | mutRef _ _ _ _ => simp only [expandProjLoansEntries_leaf, ExpandLeafBinding.projLoansEntries]; split <;> simp
    | shrRef _ _ _ _ => simp only [expandProjLoansEntries_leaf, ExpandLeafBinding.projLoansEntries]; split <;> simp
  | box inner => subst ht; simpa using expandProjLoansEntries_hasNoBorrows ρ inner
  | tuple elems =>
    subst ht; intro e he; rw [expandProjLoansEntries_tuple, List.mem_flatMap] at he
    rcases he with ⟨el, hel, hm⟩
    have : sizeOf el < sizeOf (ExpandSymTree.tuple elems) := by have := list_mem_sizeOf_lt hel; simp_wf; omega
    exact expandProjLoansEntries_hasNoBorrows ρ el e hm
termination_by sizeOf tree

/-! ### Fresh Allocation & Extraction of `ExpandSymTree` -/

/-- Allocate a fresh `ExpandSymTree` for a flat Mode-2 type `τ` (`plain`, `mutRef`, `shrRef`,
    `box`, `tuple`), threading fresh `SymId` and `LLBC.Loan` counters. -/
def allocExpandSymTree? (τ : SymTy) (nextSym : SymId) (nextLoan : LLBC.Loan) :
    Option (ExpandSymTree × SymId × LLBC.Loan) :=
  if τ.hasNoRegions && !τ.hasBorrows then
    some (.leaf (.plain τ nextSym), nextSym + 1, nextLoan)
  else match τ with
  | .ref ρ inner .Mut =>
    if ρ != .erased && inner.hasNoRegions && !inner.hasBorrows then
      some (.leaf (.mutRef ρ inner nextLoan nextSym), nextSym + 1, nextLoan + 1)
    else none
  | .ref ρ inner .Shared =>
    if ρ != .erased && inner.hasNoRegions && !inner.hasBorrows then
      some (.leaf (.shrRef ρ inner nextLoan (.sym nextSym inner)), nextSym + 1, nextLoan + 1)
    else none
  | .box inner =>
    (allocExpandSymTree? inner nextSym nextLoan).map fun (t, ns, nl) => (.box t, ns, nl)
  | .tuple elems =>
    (expCall_foldlAttach? (nextSym, nextLoan) elems fun (ns, nl) e he =>
      have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he
      (allocExpandSymTree? e ns nl).map fun (t, ns', nl') => (t, (ns', nl'))).map
      fun (ts, ns', nl') => (.tuple ts, ns', nl')
  | _ => none
termination_by sizeOf τ
decreasing_by all_goals simp_wf; all_goals try omega

private theorem expCall_foldlAttach?_tuple_spec
    {elems : List SymTy} {ns₀ ns₁ : SymId} {nl₀ nl₁ : LLBC.Loan} {ts : List ExpandSymTree}
    (hstep : ∀ e ∈ elems, ∀ ns nl t ns' nl',
      allocExpandSymTree? e ns nl = some (t, ns', nl') →
      t.WF ∧ t.toSymTy = e ∧ ns ≤ ns' ∧ nl ≤ nl')
    (h : expCall_foldlAttach? (ns₀, nl₀) elems (fun (ns, nl) e _ =>
      (allocExpandSymTree? e ns nl).map fun (t, ns', nl') => (t, (ns', nl'))) =
      some (ts, ns₁, nl₁)) :
    (∀ t ∈ ts, t.WF) ∧ ts.map ExpandSymTree.toSymTy = elems ∧ ns₀ ≤ ns₁ ∧ nl₀ ≤ nl₁ := by
  induction elems generalizing ns₀ nl₀ ts with
  | nil =>
    simp only [expCall_foldlAttach?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact ⟨(fun _ hm => nomatch hm), rfl, Nat.le_refl _, Nat.le_refl _⟩
  | cons e rest ih =>
    dsimp only [expCall_foldlAttach?] at h
    cases ha : allocExpandSymTree? e ns₀ nl₀ with
    | none => rw [ha] at h; cases h
    | some r₁ =>
      rcases r₁ with ⟨t, ns', nl'⟩; rw [ha] at h
      simp only [Option.map_some] at h
      split at h <;> try contradiction
      rename_i ys s'' htl
      rcases s'' with ⟨ns'', nl''⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      obtain ⟨ht_wf, ht_ty, hns1, hnl1⟩ := hstep e (.head _) ns₀ nl₀ t ns' nl' ha
      obtain ⟨hts_wf, hts_ty, hns2, hnl2⟩ := ih (fun z hz => hstep z (.tail _ hz)) htl
      refine ⟨fun u hu => ?_, by simp [ht_ty, hts_ty], Nat.le_trans hns1 hns2, Nat.le_trans hnl1 hnl2⟩
      rcases List.mem_cons.mp hu with rfl | hu'; exact ht_wf; exact hts_wf u hu'

theorem allocExpandSymTree?_spec (τ : SymTy) (ns₀ nl₀ : Nat) (tree : ExpandSymTree)
    (ns₁ : SymId) (nl₁ : LLBC.Loan)
    (h : allocExpandSymTree? τ ns₀ nl₀ = some (tree, ns₁, nl₁)) :
    tree.WF ∧ tree.toSymTy = τ ∧ ns₀ ≤ ns₁ ∧ nl₀ ≤ nl₁ := by
  rw [allocExpandSymTree?.eq_def] at h
  by_cases hp : (τ.hasNoRegions && !τ.hasBorrows) = true
  · simp only [hp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact ⟨by simp [ExpandSymTree.WF, ExpandLeafBinding.wf, hp], by simp [ExpandLeafBinding.toSymTy],
      Nat.le_succ _, Nat.le_refl _⟩
  · have hpf : (τ.hasNoRegions && !τ.hasBorrows) = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
    cases hτ : τ with
    | ref ρ inner kind =>
      rw [hτ] at h; cases kind with
      | Mut =>
        dsimp only at h; split at h <;> try contradiction
        rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hc
        exact ⟨by simp [ExpandSymTree.WF, ExpandLeafBinding.wf, hc], by simp [ExpandLeafBinding.toSymTy],
          Nat.le_succ _, Nat.le_succ _⟩
      | Shared =>
        dsimp only at h; split at h <;> try contradiction
        rename_i hc; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hc
        exact ⟨by simp [ExpandSymTree.WF, ExpandLeafBinding.wf, hc, SymVal.hasNoLoansOrBorrows,
            SymVal.hasLoans, SymVal.hasBorrows, SymVal.isShrDropVal, SymVal.hasNoSymB, SymVal.srHasNoBot],
          by simp [ExpandLeafBinding.toSymTy], Nat.le_succ _, Nat.le_succ _⟩
    | box inner =>
      rw [hτ] at h; dsimp only at h
      simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨⟨t, ns', nl'⟩, hrec, hEq⟩; cases hEq
      have : sizeOf inner < sizeOf τ := by subst hτ; simp_wf
      obtain ⟨hwf, hty, hns, hnl⟩ := allocExpandSymTree?_spec inner ns₀ nl₀ t ns' nl' hrec
      exact ⟨by simpa [ExpandSymTree.WF] using hwf, by simp [hty], hns, hnl⟩
    | tuple elems =>
      rw [hτ] at h; dsimp only at h
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      rcases h with ⟨ts, ns', nl', hfold, rfl, rfl, rfl⟩
      have hstep : ∀ e ∈ elems, ∀ ns nl t ns'' nl'',
          allocExpandSymTree? e ns nl = some (t, ns'', nl'') →
          t.WF ∧ t.toSymTy = e ∧ ns ≤ ns'' ∧ nl ≤ nl'' := by
        intro e he ns nl t ns'' nl'' ha
        have : sizeOf e < sizeOf τ := by subst hτ; have := list_mem_sizeOf_lt he; simp_wf; omega
        exact allocExpandSymTree?_spec e ns nl t ns'' nl'' ha
      obtain ⟨hwfs, htys, hns, hnl⟩ := expCall_foldlAttach?_tuple_spec hstep hfold
      exact ⟨by simp only [ExpandSymTree.WF, ExpandSymTree.wf_tuple, List.all_eq_true]; exact hwfs,
        by simp [htys], hns, hnl⟩
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never
    | traitType _ _ | array _ _ | slice _ | pattern _ _ | adt _ _ _ _ _ => rw [hτ] at h; cases h
termination_by sizeOf τ

/-- Find the `.loanShr ℓ snap` snapshot inside `Ω.abs` for an expanded shared borrow `.borrowShr ℓ _`. -/
def findShrLoanSnapInAbs? (Ω : SymState) (ℓ : LLBC.Loan) : Option SymVal :=
  Ω.abs.findSome? fun A =>
    A.entries.findSome? fun | .loanShr ℓ' snap => if ℓ' == ℓ then some snap else none | _ => none

/-- Extract an `ExpandSymTree` from an already-expanded concrete `(τ, v)` pair in `Ω`. -/
def extractExpandSymTreeInState? (Ω : SymState) (τ : SymTy) (v : SymVal) : Option ExpandSymTree :=
  if τ.hasNoRegions && !τ.hasBorrows then
    match v with | .sym σ ty' => if ty' == τ then some (.leaf (.plain τ σ)) else none | _ => none
  else match τ, v with
  | .ref ρ inner .Mut, .borrowMut ℓ (.sym σ inner') =>
    if ρ != .erased && inner.hasNoRegions && !inner.hasBorrows && inner' == inner then
      some (.leaf (.mutRef ρ inner ℓ σ))
    else none
  | .ref ρ inner .Shared, .borrowShr ℓ inner' =>
    if ρ != .erased && inner.hasNoRegions && !inner.hasBorrows && inner' == inner then
      match findShrLoanSnapInAbs? Ω ℓ with
      | some snap =>
        if snap.hasNoLoansOrBorrows && snap.isShrDropVal && snap.hasNoSymB && snap.srHasNoBot then
          some (.leaf (.shrRef ρ inner ℓ snap))
        else none
      | none => none
    else none
  | .box inner, .box w => (extractExpandSymTreeInState? Ω inner w).map .box
  | .tuple ts, .tuple vs =>
    (expCall_foldlPairAttach? ts vs fun t ht w =>
      have : sizeOf t < sizeOf ts := list_mem_sizeOf_lt ht
      extractExpandSymTreeInState? Ω t w).map .tuple
  | _, _ => none
termination_by sizeOf τ
decreasing_by all_goals simp_wf; all_goals try omega

private theorem expCall_foldlPairAttach?_spec {Ω : SymState}
    {ts : List SymTy} {vs : List SymVal} {trees : List ExpandSymTree}
    (hstep : ∀ t ∈ ts, ∀ w tr, extractExpandSymTreeInState? Ω t w = some tr →
      tr.WF ∧ tr.toSymTy = t ∧ expandFlatSymVal tr = w)
    (h : expCall_foldlPairAttach? ts vs (fun t _ w => extractExpandSymTreeInState? Ω t w) = some trees) :
    (∀ tr ∈ trees, tr.WF) ∧ trees.map ExpandSymTree.toSymTy = ts ∧ trees.map expandFlatSymVal = vs := by
  induction ts generalizing vs trees with
  | nil =>
    cases vs with
    | nil => simp only [expCall_foldlPairAttach?, Option.some.injEq] at h; subst h; exact ⟨(fun _ hm => nomatch hm), rfl, rfl⟩
    | cons _ _ => simp [expCall_foldlPairAttach?] at h
  | cons t rest ih =>
    cases vs with
    | nil => simp [expCall_foldlPairAttach?] at h
    | cons w ws =>
      dsimp only [expCall_foldlPairAttach?] at h
      cases hx : extractExpandSymTreeInState? Ω t w with
      | none => rw [hx] at h; cases h
      | some tr =>
        rw [hx] at h; dsimp only at h
        cases htl : expCall_foldlPairAttach? rest ws _ with
        | none => rw [htl] at h; cases h
        | some trs =>
          rw [htl] at h; simp only [Option.some.injEq] at h; subst h
          obtain ⟨hwf1, hty1, hv1⟩ := hstep t (.head _) w tr hx
          obtain ⟨hwfs, htys, hvs⟩ := ih (fun a ha => hstep a (.tail _ ha)) htl
          refine ⟨fun u hu => ?_, by simp [hty1, htys], by simp [hv1, hvs]⟩
          rcases List.mem_cons.mp hu with rfl | hu'; exact hwf1; exact hwfs u hu'

theorem extractExpandSymTreeInState?_spec (Ω : SymState) (τ : SymTy) (v : SymVal)
    (tree : ExpandSymTree) (h : extractExpandSymTreeInState? Ω τ v = some tree) :
    tree.WF ∧ tree.toSymTy = τ ∧ expandFlatSymVal tree = v := by
  rw [extractExpandSymTreeInState?.eq_def] at h
  by_cases hp : (τ.hasNoRegions && !τ.hasBorrows) = true
  · simp only [hp, ↓reduceIte] at h
    cases v with
    | sym σ ty' =>
      dsimp only at h; split at h <;> try contradiction
      rename_i hbeq; simp only [Option.some.injEq] at h; subst h
      have heq : ty' = τ := beq_iff_eq.mp hbeq
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
      exact ⟨by simp [ExpandSymTree.WF, ExpandLeafBinding.wf, hp],
        by simp [ExpandLeafBinding.toSymTy], by simp [ExpandLeafBinding.toSymVal, heq]⟩
    | _ => simp at h
  · have hpf : (τ.hasNoRegions && !τ.hasBorrows) = false := Bool.eq_false_iff.mpr hp
    simp only [hpf, Bool.false_eq_true, ↓reduceIte] at h
    cases hτ : τ with
    | ref ρ inner kind =>
      rw [hτ] at h; cases kind with
      | Mut =>
        cases v with
        | borrowMut ℓ innerV => cases innerV with
          | sym σ inner' =>
            dsimp only at h; split at h <;> try contradiction
            rename_i hc; simp only [Option.some.injEq] at h; subst h
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] at hc
            rcases hc with ⟨⟨⟨hne, hnr⟩, hnb⟩, rfl⟩
            exact ⟨by simp [ExpandSymTree.WF, ExpandLeafBinding.wf, hne, hnr, hnb],
              by simp [ExpandLeafBinding.toSymTy], by simp [ExpandLeafBinding.toSymVal]⟩
          | _ => simp at h
        | _ => simp at h
      | Shared =>
        cases v with
        | borrowShr ℓ inner' =>
          dsimp only at h; split at h <;> try contradiction
          rename_i hc
          cases hfind : findShrLoanSnapInAbs? Ω ℓ with
          | none => simp [hfind] at h
          | some snap =>
            simp only [hfind] at h; split at h <;> try contradiction
            rename_i hsnap; simp only [Option.some.injEq] at h; subst h
            simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] at hc hsnap
            rcases hc with ⟨⟨⟨hne, hnr⟩, hnb⟩, rfl⟩
            exact ⟨by simp [ExpandSymTree.WF, ExpandLeafBinding.wf, hne, hnr, hnb, hsnap],
              by simp [ExpandLeafBinding.toSymTy], by simp [ExpandLeafBinding.toSymVal]⟩
        | _ => simp at h
    | box inner =>
      rw [hτ] at h; cases v with
      | box w =>
        dsimp only at h; simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨tr, hrec, rfl⟩
        have : sizeOf inner < sizeOf τ := by subst hτ; simp_wf
        obtain ⟨hwf, hty, hv⟩ := extractExpandSymTreeInState?_spec Ω inner w tr hrec
        exact ⟨by simpa [ExpandSymTree.WF] using hwf, by simp [hty], by simp [hv]⟩
      | _ => simp at h
    | tuple ts =>
      rw [hτ] at h; cases v with
      | tuple vs =>
        dsimp only at h; simp only [Option.map_eq_some_iff] at h
        rcases h with ⟨trs, hfold, rfl⟩
        have hstep : ∀ t ∈ ts, ∀ w tr, extractExpandSymTreeInState? Ω t w = some tr →
            tr.WF ∧ tr.toSymTy = t ∧ expandFlatSymVal tr = w := by
          intro t ht w tr hex
          have : sizeOf t < sizeOf τ := by subst hτ; have := list_mem_sizeOf_lt ht; simp_wf; omega
          exact extractExpandSymTreeInState?_spec Ω t w tr hex
        obtain ⟨hwfs, htys, hvs⟩ := expCall_foldlPairAttach?_spec hstep hfold
        exact ⟨by simp only [ExpandSymTree.WF, ExpandSymTree.wf_tuple, List.all_eq_true]; exact hwfs,
          by simp [htys], by simp [hvs]⟩
      | _ => simp at h
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never
    | traitType _ _ | array _ _ | slice _ | pattern _ _ | adt _ _ _ _ _ => rw [hτ] at h; cases h
termination_by sizeOf τ

/-! ### Entry-Expansion `Reorg` & `StateRel` Lemmas (`.symB σ_in τ` → `expandFlatSymVal`) -/

/-- Atomic `ReorgOne.expandSymRefMut` entry lemma: expanding `.symB σ (.ref ρ innerTy .Mut)` yields
    `.borrowMut ℓ (.sym σ_in innerTy)` and pushes a `canEnd = true` leaf abstraction that merges
    into caller's `canEnd = false` abstraction via `MergeAbs.projCancel`. -/
theorem expandSymB_reorg_mutRef {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω₁ : SymState} {h : SymHole} {σ σ_in : SymId}
    {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hnotInShr : h.insideLoanShr = false) (hnoBor : innerTy.hasBorrows = false)
    (heqInner : innerTy.eqUpToRegions innerTy = true) (hreg : ρ ≠ .erased)
    (hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ)
    (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in) (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁) :
    let A_leaf : RegionAbs :=
      { id := aid, regions := [ρ], parents := []
        entries := [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy], canEnd := true }
    ReorgOne krate opaqueAdts Ω (Ω₁.pushAbs A_leaf) ∧
    ∀ (A_caller : RegionAbs) (pre suf : List AbsProjEntry),
      A_caller.id ≠ aid → aid ∉ A_caller.parents → A_caller.regions.all (· != .erased) = true →
      A_caller.entries = pre ++ [.projLoans σ (.ref ρ innerTy .Mut) [ρ]] ++ suf →
      MergeAbs A_caller A_leaf
        { id := A_caller.id, regions := (A_caller.regions ++ [ρ]).eraseDups
          parents := ((A_caller.parents ++ []).filter
            (fun id => id != A_caller.id && id != aid && id != A_caller.id)).eraseDups
          entries := (pre ++ suf) ++ [.loanMut ℓ innerTy], canEnd := A_caller.canEnd && true } := by
  refine ⟨.expandSymRefMut hlook hnotInShr hnoBor hreg hinnerRegs hfreshLoan hfreshSym hfreshAbs hupd, ?_⟩
  intro A_caller pre suf hne hnw2 hnoEr hes
  have hmask : projMaskMatch (.ref ρ innerTy .Mut) [ρ] (.ref ρ innerTy .Mut) [ρ] = true := by
    simp only [projMaskMatch, Bool.and_eq_true, beq_self_eq_true, and_true]
    rw [SymTy.eqUpToRegions.eq_def]
    have hk : (RefKind.Mut == RefKind.Mut) = true := rfl
    simp [heqInner, hk]
  refine .projCancel hes (pre₂ := []) (suf₂ := [.loanMut ℓ innerTy]) rfl hmask ?_
  exact .union { A_caller with entries := pre ++ suf }
    { id := aid, regions := [ρ], parents := [], entries := [.loanMut ℓ innerTy], canEnd := true }
    A_caller.id hne ⟨by simp, hnw2⟩ ⟨hnoEr, by simp [hreg]⟩

/-- Atomic `ReorgOne.expandSymRefShr` entry lemma: expanding `.symB σ (.ref ρ innerTy .Shared)`
    yields `.borrowShr ℓ innerTy` and pushes a `canEnd = true` leaf abstraction that merges into
    caller's `canEnd = false` abstraction via `MergeAbs.projCancel`. -/
theorem expandSymB_reorg_shrRef {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ_in : SymId}
    {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
    (huniq : ∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀)
    (hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
    (hflat : innerTy.flatMut = true ∧ innerTy.hasMutBorrow = false)
    (heqInner : innerTy.eqUpToRegions innerTy = true) (hreg : ρ ≠ .erased)
    (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) ∧
      (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)))
    (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in) (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁) :
    let A_leaf : RegionAbs :=
      { id := aid, regions := [ρ], parents := []
        entries := [.projBorrows σ (.ref ρ innerTy .Shared) [ρ], .loanShr ℓ (SymVal.mkSym σ_in innerTy)]
        canEnd := true }
    ReorgOne krate opaqueAdts Ω
      (SymState.pushAbs
        { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
        A_leaf) ∧
    ∀ (A_caller : RegionAbs) (pre suf : List AbsProjEntry),
      A_caller.id ≠ aid → aid ∉ A_caller.parents → A_caller.regions.all (· != .erased) = true →
      A_caller.entries = pre ++ [.projLoans σ (.ref ρ innerTy .Shared) [ρ]] ++ suf →
      MergeAbs A_caller A_leaf
        { id := A_caller.id, regions := (A_caller.regions ++ [ρ]).eraseDups
          parents := ((A_caller.parents ++ []).filter
            (fun id => id != A_caller.id && id != aid && id != A_caller.id)).eraseDups
          entries := (pre ++ suf) ++ [.loanShr ℓ (SymVal.mkSym σ_in innerTy)], canEnd := A_caller.canEnd && true } := by
  refine ⟨.expandSymRefShr hlook huniq hnonHole hflat hreg halign hfreshLoan hfreshSym hfreshAbs hupd, ?_⟩
  intro A_caller pre suf hne hnw2 hnoEr hes
  have hmask : projMaskMatch (.ref ρ innerTy .Shared) [ρ] (.ref ρ innerTy .Shared) [ρ] = true := by
    simp only [projMaskMatch, Bool.and_eq_true, beq_self_eq_true, and_true]
    rw [SymTy.eqUpToRegions.eq_def]
    have hk : (RefKind.Shared == RefKind.Shared) = true := rfl
    simp [heqInner, hk]
  refine .projCancel hes (pre₂ := []) (suf₂ := [.loanShr ℓ (SymVal.mkSym σ_in innerTy)]) rfl hmask ?_
  exact .union { A_caller with entries := pre ++ suf }
    { id := aid, regions := [ρ], parents := [], entries := [.loanShr ℓ (SymVal.mkSym σ_in innerTy)], canEnd := true }
    A_caller.id hne ⟨by simp, hnw2⟩ ⟨hnoEr, by simp [hreg]⟩

/-- Atomic `ReorgOne.expandSymBTuple` entry lemma. -/
theorem expandSymB_reorg_tuple {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (hlook : t.read? Ω = some (.symB σ (.tuple elemTys)))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlen : σs.length = elemTys.length) (hnodup : σs.Nodup) (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans) ∧
      (∀ ρ ∈ e.regions, (SymTy.tuple elemTys).containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁) :
    ReorgOne krate opaqueAdts Ω
      { Ω₁ with abs := Ω₁.abs.map fun A => { A with entries := expandSymTupleInEntries σ σs elemTys A.entries } } :=
  .expandSymBTuple hlook huniq hnonHole hlen hnodup hfresh halign hupd

private def expCall_synthExpandElemsReorg (krate : Crate) (opaqueAdts : List TypeDeclId)
    (expandRec : SymState → LocalId → (SymValCtx → SymValCtx) → SymTy → Option (List ReorgStep × SymState))
    (loc : LocalId) (mkCtx : SymValCtx → SymValCtx) :
    Nat → SymState → List SymVal → List SymTy → Option (List ReorgStep × SymState)
  | _, Ωc, _, [] => some ([], Ωc)
  | idx, Ωc, pre, eTy :: restTys =>
    match (SymHole.localHole loc (mkCtx .hole)).read? Ωc with
    | some (.tuple curVals) =>
      match expandRec Ωc loc (fun c => mkCtx (.tuple pre c (curVals.drop (idx + 1)))) eTy with
      | none => none
      | some (trE, Ωc₁) =>
        match (SymHole.localHole loc (mkCtx .hole)).read? Ωc₁ with
        | some (.tuple newVals) =>
          match newVals[idx]? with
          | none => none
          | some v_done =>
            match expCall_synthExpandElemsReorg krate opaqueAdts expandRec loc mkCtx
                (idx + 1) Ωc₁ (pre ++ [v_done]) restTys with
            | none => none
            | some (trRest, Ωc₂) => some (trE ++ trRest, Ωc₂)
        | _ => none
    | _ => none

private theorem expCall_synthExpandElemsReorg_sound (krate : Crate) (opaqueAdts : List TypeDeclId)
    (expandRec : SymState → LocalId → (SymValCtx → SymValCtx) → SymTy → Option (List ReorgStep × SymState))
    (hrec_sound : ∀ Ω Ω' loc mkCtx τ tr,
      expandRec Ω loc mkCtx τ = some (tr, Ω') → runReorgTrace? krate opaqueAdts Ω tr = some Ω')
    (loc : LocalId) (mkCtx : SymValCtx → SymValCtx) :
    ∀ (restTys : List SymTy) (idx : Nat) (Ωc Ωe : SymState) (pre : List SymVal) (tr : List ReorgStep),
      expCall_synthExpandElemsReorg krate opaqueAdts expandRec loc mkCtx idx Ωc pre restTys = some (tr, Ωe) →
      runReorgTrace? krate opaqueAdts Ωc tr = some Ωe
  | [], _, Ωc, Ωe, _, tr, h => by
    simp only [expCall_synthExpandElemsReorg, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | eTy :: restTys, idx, Ωc, Ωe, pre, tr, h => by
    dsimp only [expCall_synthExpandElemsReorg] at h
    cases hr1 : (SymHole.localHole loc (mkCtx .hole)).read? Ωc with
    | none => rw [hr1] at h; cases h
    | some v1 => cases v1 with
      | tuple curVals =>
        rw [hr1] at h; dsimp only at h
        cases hex : expandRec Ωc loc (fun c => mkCtx (.tuple pre c (curVals.drop (idx + 1)))) eTy with
        | none => rw [hex] at h; cases h
        | some p1 =>
          rcases p1 with ⟨trE, Ωc₁⟩; rw [hex] at h; dsimp only at h
          cases hr2 : (SymHole.localHole loc (mkCtx .hole)).read? Ωc₁ with
          | none => rw [hr2] at h; cases h
          | some v2 => cases v2 with
            | tuple newVals =>
              rw [hr2] at h; dsimp only at h
              cases hget : newVals[idx]? with
              | none => rw [hget] at h; cases h
              | some v_done =>
                rw [hget] at h; dsimp only at h
                cases htl : expCall_synthExpandElemsReorg krate opaqueAdts expandRec loc mkCtx
                    (idx + 1) Ωc₁ (pre ++ [v_done]) restTys with
                | none => rw [htl] at h; cases h
                | some p2 =>
                  rcases p2 with ⟨trRest, Ωc₂⟩; rw [htl] at h
                  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
                  exact expCall_runReorgTrace?_append (hrec_sound Ωc Ωc₁ loc _ eTy trE hex)
                    (expCall_synthExpandElemsReorg_sound krate opaqueAdts expandRec hrec_sound
                      loc mkCtx restTys (idx + 1) Ωc₁ Ωc₂ (pre ++ [v_done]) trRest htl)
            | _ => rw [hr2] at h; cases h
      | _ => rw [hr1] at h; cases h

private def expCall_synthExpandHoleReorg (krate : Crate) (opaqueAdts : List TypeDeclId) :
    Nat → SymState → LocalId → (SymValCtx → SymValCtx) → SymTy → Option (List ReorgStep × SymState)
  | 0, _, _, _, _ => none
  | fuel + 1, Ω, loc, mkCtx, τ =>
    let h := SymHole.localHole loc (mkCtx .hole)
    match h.read? Ω with
    | none => none
    | some v =>
      match v with
      | .sym _ _ => some ([], Ω)
      | .borrowMut _ (.sym _ _) => some ([], Ω)
      | .borrowShr _ _ => some ([], Ω)
      | .symB _ (.ref _ inner .Mut) =>
        if !inner.hasBorrows then
          let step := ReorgStep.expandSymRefMut h
          (applyReorgStep? krate opaqueAdts Ω step).map fun Ω₁ => ([step], Ω₁)
        else none
      | .symB _ (.ref _ _ .Shared) =>
        let step := ReorgStep.expandSymRefShr (.symHole h)
        (applyReorgStep? krate opaqueAdts Ω step).map fun Ω₁ => ([step], Ω₁)
      | .symB _ (.box inner) =>
        let step := ReorgStep.expandSymBBox (.symHole h)
        match applyReorgStep? krate opaqueAdts Ω step with
        | none => none
        | some Ω₁ => (expCall_synthExpandHoleReorg krate opaqueAdts fuel Ω₁ loc (fun c => mkCtx (.box c)) inner).map
            fun (rest, Ω₂) => (step :: rest, Ω₂)
      | .symB _ (.tuple elemTys) =>
        let step := ReorgStep.expandSymBTuple (.symHole h)
        match applyReorgStep? krate opaqueAdts Ω step with
        | none => none
        | some Ω₁ =>
          (expCall_synthExpandElemsReorg krate opaqueAdts
            (expCall_synthExpandHoleReorg krate opaqueAdts fuel) loc mkCtx 0 Ω₁ [] elemTys).map
            fun (trElems, Ω₂) => (step :: trElems, Ω₂)
      | .box _ => match τ with
        | .box inner => expCall_synthExpandHoleReorg krate opaqueAdts fuel Ω loc (fun c => mkCtx (.box c)) inner
        | _ => none
      | .tuple _ => match τ with
        | .tuple elemTys =>
          expCall_synthExpandElemsReorg krate opaqueAdts
            (expCall_synthExpandHoleReorg krate opaqueAdts fuel) loc mkCtx 0 Ω [] elemTys
        | _ => none
      | _ => none

private theorem expCall_synthExpandHoleReorg_sound (krate : Crate) (opaqueAdts : List TypeDeclId) :
    ∀ (fuel : Nat) (Ω Ω' : SymState) (loc : LocalId) (mkCtx : SymValCtx → SymValCtx)
      (τ : SymTy) (steps : List ReorgStep),
      expCall_synthExpandHoleReorg krate opaqueAdts fuel Ω loc mkCtx τ = some (steps, Ω') →
      runReorgTrace? krate opaqueAdts Ω steps = some Ω'
  | 0, _, _, _, _, _, _, h => by simp [expCall_synthExpandHoleReorg] at h
  | fuel + 1, Ω, Ω', loc, mkCtx, τ, steps, h => by
    dsimp only [expCall_synthExpandHoleReorg] at h
    cases hr : (SymHole.localHole loc (mkCtx .hole)).read? Ω with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; dsimp only at h
      cases v with
      | sym _ _ | borrowShr _ _ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
      | borrowMut _ innerV =>
        cases innerV with
        | sym _ _ => simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
        | _ => cases h
      | symB σ ty => cases ty with
        | ref ρ inner kind => cases kind with
          | Mut =>
            dsimp only at h; split at h
            · simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, happ, hEq⟩; cases hEq
              simp [runReorgTrace?, happ]
            · cases h
          | Shared =>
            simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, happ, hEq⟩; cases hEq
            simp [runReorgTrace?, happ]
        | box inner =>
          dsimp only at h
          cases happ : applyReorgStep? krate opaqueAdts Ω (.expandSymBBox (.symHole (.localHole loc (mkCtx .hole)))) with
          | none => rw [happ] at h; cases h
          | some Ω₁ =>
            rw [happ] at h; simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨⟨rest, Ω₂⟩, hrec, hEq⟩; cases hEq
            simp only [runReorgTrace?, happ]
            exact expCall_synthExpandHoleReorg_sound krate opaqueAdts fuel Ω₁ Ω₂ loc _ inner rest hrec
        | tuple elemTys =>
          dsimp only at h
          cases happ : applyReorgStep? krate opaqueAdts Ω (.expandSymBTuple (.symHole (.localHole loc (mkCtx .hole)))) with
          | none => rw [happ] at h; cases h
          | some Ω₁ =>
            rw [happ] at h; simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨⟨trElems, Ω₂⟩, hloop, hEq⟩; cases hEq
            simp only [runReorgTrace?, happ]
            exact expCall_synthExpandElemsReorg_sound krate opaqueAdts
              (expCall_synthExpandHoleReorg krate opaqueAdts fuel)
              (fun Ωa Ωb la ma ta tra ha => expCall_synthExpandHoleReorg_sound krate opaqueAdts fuel Ωa Ωb la ma ta tra ha)
              loc mkCtx elemTys 0 Ω₁ Ω₂ [] trElems hloop
        | _ => cases h
      | box _ => cases τ with
        | box inner => exact expCall_synthExpandHoleReorg_sound krate opaqueAdts fuel Ω Ω' loc _ inner steps h
        | _ => cases h
      | tuple _ => cases τ with
        | tuple elemTys =>
          exact expCall_synthExpandElemsReorg_sound krate opaqueAdts
            (expCall_synthExpandHoleReorg krate opaqueAdts fuel)
            (fun Ωa Ωb la ma ta tra ha => expCall_synthExpandHoleReorg_sound krate opaqueAdts fuel Ωa Ωb la ma ta tra ha)
            loc mkCtx elemTys 0 Ω Ω' [] steps h
        | _ => cases h
      | _ => cases h

private def expCall_mergeNewLeafAbs (krate : Crate) (opaqueAdts : List TypeDeclId)
    (mainAbsIds : List (RegionVar × AbsId)) (Ω : SymState) (newIds : List AbsId) :
    Option (List StateRelStep × SymState) :=
  expCall_chainStateRel? krate opaqueAdts
    (fun Ωc aid =>
      match Ωc.findAbs? aid with
      | some A => match A.regions with
        | [ρ] => match lookupDagAbsId? mainAbsIds ρ with
          | some mainId => mergeLeafAbsGroup? krate opaqueAdts Ωc [mainId, aid] mainId [ρ]
          | none => some ([], Ωc)
        | _ => some ([], Ωc)
      | none => some ([], Ωc))
    Ω newIds

private theorem expCall_mergeNewLeafAbs_sound (krate : Crate) (opaqueAdts : List TypeDeclId)
    (mainAbsIds : List (RegionVar × AbsId)) (Ω Ω' : SymState) (newIds : List AbsId)
    (steps : List StateRelStep)
    (h : expCall_mergeNewLeafAbs krate opaqueAdts mainAbsIds Ω newIds = some (steps, Ω')) :
    runStateRelTrace? krate opaqueAdts Ω steps = some Ω' := by
  refine expCall_chainStateRel?_sound krate opaqueAdts _ ?_ newIds Ω Ω' steps h
  intro Ωc aid tr Ωres hf
  cases hfa : Ωc.findAbs? aid with
  | none => rw [hfa] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, rfl⟩; rfl
  | some A =>
    rw [hfa] at hf; dsimp only at hf; cases hreg : A.regions with
    | nil => rw [hreg] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, rfl⟩; rfl
    | cons ρ tl => cases tl with
      | cons _ _ => rw [hreg] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, rfl⟩; rfl
      | nil =>
        rw [hreg] at hf; dsimp only at hf; cases hl : lookupDagAbsId? mainAbsIds ρ with
        | none => rw [hl] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf; rcases hf with ⟨rfl, rfl⟩; rfl
        | some mainId => rw [hl] at hf; exact (mergeLeafAbsGroup?_sound hf).1

/-- Expand a parameter local `loc` of flat Mode-2 type `τ` from `.symB σ_in τ` (or an already
    expanded `v`) into `expandFlatSymVal tree`, merging any fresh `canEnd = true` leaf
    abstractions into caller `mainAbsIds` (`canEnd = false`) via `MergeAbs.projCancel`. -/
def synthExpandSymBParam? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (mainAbsIds : List (RegionVar × AbsId)) (Ω : SymState) (loc : LocalId) (τ : SymTy) :
    Option (List ReorgStep × List StateRelStep × SymState × SymState × ExpandSymTree) :=
  match Ω.getLocal? loc with
  | some (.live v_cur) =>
    match extractExpandSymTreeInState? Ω τ v_cur with
    | some tree => some ([], [], Ω, Ω, tree)
    | none =>
      let existingIds := Ω.abs.map RegionAbs.id
      match expCall_synthExpandHoleReorg krate opaqueAdts 32 Ω loc id τ with
      | none => none
      | some (reorgSteps, Ω_mid) =>
        let newIds := (Ω_mid.abs.map RegionAbs.id).filter (!existingIds.contains ·)
        match expCall_mergeNewLeafAbs krate opaqueAdts mainAbsIds Ω_mid newIds with
        | none => none
        | some (relSteps, Ω_end) =>
          match Ω_end.getLocal? loc with
          | some (.live v_end) =>
            match extractExpandSymTreeInState? Ω_end τ v_end with
            | some tree => some (reorgSteps, relSteps, Ω_mid, Ω_end, tree)
            | none => none
          | _ => none
  | _ => none

theorem synthExpandSymBParam?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {mainAbsIds : List (RegionVar × AbsId)} {Ω Ω_mid Ω_end : SymState}
    {loc : LocalId} {τ : SymTy} {reorgSteps : List ReorgStep} {relSteps : List StateRelStep}
    {tree : ExpandSymTree}
    (h : synthExpandSymBParam? krate opaqueAdts mainAbsIds Ω loc τ =
      some (reorgSteps, relSteps, Ω_mid, Ω_end, tree)) :
    Reorg krate opaqueAdts Ω Ω_mid ∧ StateRel krate opaqueAdts Ω_mid Ω_end ∧
    Ω_end.getLocal? loc = some (.live (expandFlatSymVal tree)) ∧ tree.WF ∧ tree.toSymTy = τ := by
  dsimp only [synthExpandSymBParam?] at h
  cases hl : Ω.getLocal? loc with
  | none => rw [hl] at h; cases h
  | some slot => cases slot with
    | dead _ => rw [hl] at h; cases h
    | live v_cur =>
      rw [hl] at h; dsimp only at h
      cases hex : extractExpandSymTreeInState? Ω τ v_cur with
      | some tr₀ =>
        rw [hex] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hwf, hty, hv⟩ := extractExpandSymTreeInState?_spec Ω τ v_cur tr₀ hex
        exact ⟨.nil _, .nil _, by rw [hv]; exact hl, hwf, hty⟩
      | none =>
        rw [hex] at h; dsimp only at h
        cases hre : expCall_synthExpandHoleReorg krate opaqueAdts 32 Ω loc id τ with
        | none => rw [hre] at h; cases h
        | some pR =>
          rcases pR with ⟨rs, Ωm⟩; rw [hre] at h; dsimp only at h
          let newIds := (Ωm.abs.map RegionAbs.id).filter (!(Ω.abs.map RegionAbs.id).contains ·)
          cases hmr : expCall_mergeNewLeafAbs krate opaqueAdts mainAbsIds Ωm newIds with
          | none => rw [hmr] at h; cases h
          | some pM =>
            rcases pM with ⟨ss, Ωe⟩; rw [hmr] at h; dsimp only at h
            cases hle : Ωe.getLocal? loc with
            | none => rw [hle] at h; cases h
            | some slotE => cases slotE with
              | dead _ => rw [hle] at h; cases h
              | live v_end =>
                rw [hle] at h; dsimp only at h
                cases hex2 : extractExpandSymTreeInState? Ωe τ v_end with
                | none => rw [hex2] at h; cases h
                | some tr₁ =>
                  rw [hex2] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                  have hrunR := expCall_synthExpandHoleReorg_sound krate opaqueAdts 32 Ω Ωm loc id τ rs hre
                  have hrunM := expCall_mergeNewLeafAbs_sound krate opaqueAdts mainAbsIds Ωm Ωe newIds ss hmr
                  obtain ⟨hwf, hty, hv⟩ := extractExpandSymTreeInState?_spec Ωe τ v_end tr₁ hex2
                  exact ⟨runReorgTrace?_sound hrunR, runStateRelTrace?_sound hrunM, by rw [hv]; exact hle, hwf, hty⟩

end ExpandModeBindings

/-! ## Section 2: Expand-Mode `.callSymbolic` Lowering & `MergeAbs.projCancel` → `MergeAbs.mutCancel` / `shrCancel` Soundness -/

section ExpandCallAndMerge

/-- Single polymorphic argument descriptor for `GenCallPolyStep`. -/
structure GenCallArg where
  localId : LocalId
  symId   : SymId
  ty      : SymTy
  regs    : List RegionVar := []
  consume : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Polymorphic generic call step (e.g. `let y = id<U>(x)` or multi-arg helper). -/
structure GenCallPolyStep where
  callAbsId : AbsId
  callRegs  : List RegionVar := []
  parents   : List AbsId := []
  canEnd    : Bool := true
  args      : List GenCallArg
  destLocal : LocalId
  retSym    : SymId
  retTy     : SymTy
  retRegs   : List RegionVar := []
  deriving DecidableEq, Repr, Inhabited

private def expCall_consumePolyArgs? : SymState → List GenCallArg → Option SymState
  | Ω, [] => some Ω
  | Ω, a :: rest =>
    match Ω.getLocal? a.localId with
    | some (.live v) =>
      if v == SymVal.mkSym a.symId a.ty then
        expCall_consumePolyArgs? (if a.consume then Ω.setLocal a.localId (.live (.bot a.ty)) else Ω) rest
      else none
    | _ => none

/-- Execute a polymorphic `GenCallPolyStep` on a polymorphic `SymState`. -/
def applyGenCallPolyStep? (Ω : SymState) (c : GenCallPolyStep) : Option SymState :=
  if Ω.hasAbsId c.callAbsId || Ω.hasSym c.retSym || !c.callRegs.all (· != .erased) then none
  else match expCall_consumePolyArgs? Ω c.args with
  | none => none
  | some Ω₁ =>
    let destOk := match Ω₁.getLocal? c.destLocal with
      | none => true | some (.dead _) => true | some (.live v_old) => v_old.hasNoLoansOrBorrows
    if !destOk then none
    else
      let Ω₂ := Ω₁.setLocal c.destLocal (.live (SymVal.mkSym c.retSym c.retTy))
      let entries := (c.args.map fun a => AbsProjEntry.projBorrows a.symId a.ty a.regs) ++
        [.projLoans c.retSym c.retTy c.retRegs]
      some (Ω₂.pushAbs { id := c.callAbsId, regions := c.callRegs, parents := c.parents, entries, canEnd := c.canEnd })

/-- Lower a polymorphic `AbsProjEntry` at region `ρ` under `ExpandSymMap` (`expandRefMut = true`). -/
def expandAbsEntryForRegion (symMap : ExpandSymMap) (ρ : RegionVar) : AbsProjEntry → List AbsProjEntry
  | .projLoans σ _ _ => match symMap.lookup? σ with | some tree => expandProjLoansEntries ρ tree | none => []
  | .projBorrows σ _ _ => match symMap.lookup? σ with | some tree => expandProjBorrowsEntries ρ tree | none => []
  | .loanMut ℓ ty => [.loanMut ℓ ty]
  | .borrowMut ℓ v => [.borrowMut ℓ v]
  | .loanShr ℓ snap => [.loanShr ℓ snap]
  | .borrowShr ℓ ty => [.borrowShr ℓ ty]
  | .symProj _ _ _ _ => []

/-- Per-region concrete expansion of a polymorphic `RegionAbs` at region `ρ` under `symMap`. -/
def expandRegionAbs (symMap : ExpandSymMap) (ρ : RegionVar) (A : RegionAbs) : RegionAbs :=
  { id := A.id, regions := [ρ], parents := A.parents
    entries := A.entries.flatMap (expandAbsEntryForRegion symMap ρ), canEnd := A.canEnd }

/-- Concrete expand-mode realization of a `GenCallPolyStep`. -/
structure ExpandCallConcreteStep where
  polyStep  : GenCallPolyStep
  argTrees  : List (GenCallArg × ExpandSymTree)
  retTree   : ExpandSymTree
  retTyInst : SymTy
  pushedAbs : List RegionAbs
  deriving Repr, Inhabited

private def expCall_consumeConcreteArgs? (gs : GenSubst) (ntc : Nat) (symMap : ExpandSymMap) :
    SymState → List GenCallArg → Option (List (GenCallArg × ExpandSymTree) × SymState)
  | Ω, [] => some ([], Ω)
  | Ω, a :: rest =>
    match symMap.lookup? a.symId with
    | none => none
    | some tree_a =>
      let τ_a := gs.substSymTy ntc a.ty
      if !tree_a.wf || tree_a.toSymTy != τ_a then none
      else match Ω.getLocal? a.localId with
      | some (.live v_cur) =>
        if v_cur == expandFlatSymVal tree_a then
          let Ω₁ := if a.consume then Ω.setLocal a.localId (.live (.bot τ_a)) else Ω
          (expCall_consumeConcreteArgs? gs ntc symMap Ω₁ rest).map fun (tl, Ω_end) => ((a, tree_a) :: tl, Ω_end)
        else none
      | _ => none

private def expCall_mkCallAbsList (argTrees : List (GenCallArg × ExpandSymTree))
    (retTree : ExpandSymTree) (parents : List AbsId) (canEnd : Bool)
    (baseId : AbsId) (regs : List RegionVar) : List RegionAbs :=
  (regs.zipIdx 0).map fun (ρ, idx) =>
    { id := baseId + idx, regions := [ρ], parents := parents
      entries := (argTrees.flatMap fun (_, t) => expandProjBorrowsEntries ρ t) ++ expandProjLoansEntries ρ retTree
      canEnd := canEnd }

private def expCall_chooseBaseAbsId (Ω : SymState) (pref : AbsId) (n : Nat) : AbsId :=
  if (List.range n).all (fun k => !Ω.hasAbsId (pref + k)) then pref else Ω.freshAbsId

/-- Lower and execute a polymorphic `GenCallPolyStep` in expand-mode (`expandRefMut = true`). -/
def lowerExpandCallStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (gs : GenSubst) (ntc : Nat := 0) (Ω : SymState) (symMap : ExpandSymMap)
    (c : GenCallPolyStep) (validFuel : Nat := 32) :
    Option (ExpandCallConcreteStep × SymState × ExpandSymMap) :=
  let retTyInst := gs.substSymTy ntc c.retTy
  if !checkValidTyArgFlat krate opaqueAdts validFuel retTyInst then none
  else match expCall_consumeConcreteArgs? gs ntc symMap Ω c.args with
  | none => none
  | some (argTrees, Ω₁) =>
    let destOk := match Ω₁.getLocal? c.destLocal with
      | none => true | some (.dead _) => true | some (.live v_old) => v_old.hasNoLoansOrBorrows
    if !destOk then none
    else match allocExpandSymTree? retTyInst Ω₁.freshSym Ω₁.freshLoan with
    | none => none
    | some (retTree, _, _) =>
      let regs := dedupRegions
        (activeRegionsOf retTyInst ++ c.args.flatMap (fun a => activeRegionsOf (gs.substSymTy ntc a.ty)))
      let baseId := expCall_chooseBaseAbsId Ω₁ c.callAbsId regs.length
      let pushedAbs := expCall_mkCallAbsList argTrees retTree c.parents c.canEnd baseId regs
      let Ω₂ := Ω₁.setLocal c.destLocal (.live (expandFlatSymVal retTree))
      let Ω₃ := pushedAbs.foldl (fun st A => st.pushAbs A) Ω₂
      some ({ polyStep := c, argTrees, retTree, retTyInst, pushedAbs }, Ω₃, symMap.insert c.retSym retTree)

/-- Declarative soundness specification for `ExpandCallConcreteStep`. -/
structure ExpandCallConcreteStep.Sound (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (cPoly : GenCallPolyStep) (cConc : ExpandCallConcreteStep)
    (Ω_in Ω_out : SymState) : Prop where
  polyEq      : cConc.polyStep = cPoly
  retTyValid  : ValidTyArgFlat krate opaqueAdts cConc.retTyInst
  retTyEq     : cConc.retTyInst = gs.substSymTy ntc cPoly.retTy
  retWF       : cConc.retTree.WF
  retTreeTy   : cConc.retTree.toSymTy = cConc.retTyInst
  argsMatch   : List.Forall₂ (fun a p => p.1 = a ∧ p.2.WF ∧ p.2.toSymTy = gs.substSymTy ntc a.ty ∧
                  Ω_in.getLocal? a.localId = some (.live (expandFlatSymVal p.2))) cPoly.args cConc.argTrees
  destWrite   : Ω_out.getLocal? cPoly.destLocal = some (.live (expandFlatSymVal cConc.retTree))
  pushedFresh : ∀ A ∈ cConc.pushedAbs, Ω_in.AbsIdFresh A.id
  pushedNodup : (cConc.pushedAbs.map RegionAbs.id).Nodup
  pushedMem   : ∀ A ∈ cConc.pushedAbs, A ∈ Ω_out.abs
  pushedSpec  : ∀ A ∈ cConc.pushedAbs, ∃ ρ, ρ ≠ .erased ∧ A.regions = [ρ] ∧ A.canEnd = cPoly.canEnd ∧
                  A.entries = (cConc.argTrees.flatMap fun (_, t) => expandProjBorrowsEntries ρ t) ++
                    expandProjLoansEntries ρ cConc.retTree

private theorem expCall_consumeConcreteArgs?_spec (gs : GenSubst) (ntc : Nat) (symMap : ExpandSymMap) :
    ∀ (args : List GenCallArg) (Ω Ω₁ : SymState) (argTrees : List (GenCallArg × ExpandSymTree)),
      expCall_consumeConcreteArgs? gs ntc symMap Ω args = some (argTrees, Ω₁) →
      List.Forall₂ (fun a p => p.1 = a ∧ p.2.WF ∧ p.2.toSymTy = gs.substSymTy ntc a.ty ∧
        Ω.getLocal? a.localId = some (.live (expandFlatSymVal p.2))) args argTrees ∧
      (∀ aid, Ω₁.AbsIdFresh aid ↔ Ω.AbsIdFresh aid)
  | [], Ω, Ω₁, argTrees, h => by
    simp only [expCall_consumeConcreteArgs?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨.nil, fun _ => Iff.rfl⟩
  | a :: rest, Ω, Ω₁, argTrees, h => by
    dsimp only [expCall_consumeConcreteArgs?] at h
    cases hl : symMap.lookup? a.symId with
    | none => rw [hl] at h; cases h
    | some tree_a =>
      rw [hl] at h; dsimp only at h
      by_cases hbad : (!tree_a.wf || tree_a.toSymTy != gs.substSymTy ntc a.ty) = true
      · simp [hbad] at h
      · have hbadF : (!tree_a.wf || tree_a.toSymTy != gs.substSymTy ntc a.ty) = false := Bool.eq_false_iff.mpr hbad
        simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', bne_eq_false_iff_eq] at hbadF
        cases hloc : Ω.getLocal? a.localId with
        | none => rw [hloc] at h; cases h
        | some slot => cases slot with
          | dead _ => rw [hloc] at h; cases h
          | live v_cur =>
            rw [hloc] at h; dsimp only at h
            by_cases hveq : (v_cur == expandFlatSymVal tree_a) = true
            · simp only [hveq, ↓reduceIte, Option.map_eq_some_iff] at h
              rcases h with ⟨⟨tl, Ω_end⟩, hrec, hEq⟩
              rw [Prod.mk.injEq] at hEq; rcases hEq with ⟨rfl, rfl⟩
              have hrec_s := expCall_consumeConcreteArgs?_spec gs ntc symMap rest
                (if a.consume then Ω.setLocal a.localId (.live (.bot (gs.substSymTy ntc a.ty))) else Ω) Ω_end tl hrec
              have habs : ∀ aid,
                  (if a.consume then Ω.setLocal a.localId (.live (.bot (gs.substSymTy ntc a.ty))) else Ω).AbsIdFresh aid ↔
                    Ω.AbsIdFresh aid := fun aid => by
                split <;> simp [SymState.AbsIdFresh, SymState.containsAbsId]
              have hv_eq : v_cur = expandFlatSymVal tree_a := beq_iff_eq.mp hveq
              have hfa : List.Forall₂ (fun a' p => p.1 = a' ∧ p.2.WF ∧ p.2.toSymTy = gs.substSymTy ntc a'.ty ∧
                  Ω.getLocal? a'.localId = some (.live (expandFlatSymVal p.2))) rest tl := by
                refine List.Forall₂.imp (fun {a' p} hp => ?_) hrec_s.1
                rcases hp with ⟨hp1, hp2, hp3, hpm⟩; refine ⟨hp1, hp2, hp3, ?_⟩
                cases hc : a.consume
                · simpa [hc] using hpm
                · simp only [hc, ↓reduceIte] at hpm
                  by_cases heq : a.localId = a'.localId
                  · rw [← heq, SymState.getLocal?_setLocal_self] at hpm
                    simp only [Option.some.injEq, LocalSlot.live.injEq] at hpm
                    exact False.elim (expandFlatSymVal_ne_bot p.2 _ hpm.symm)
                  · rw [SymState.getLocal?_setLocal_ne _ _ heq] at hpm; exact hpm
              exact ⟨.cons ⟨rfl, hbadF.1, hbadF.2, by simpa [hv_eq] using hloc⟩ hfa,
                fun aid => (hrec_s.2 aid).trans (habs aid)⟩
            · simp [hveq] at h

private theorem expCall_chooseBaseAbsId_fresh (Ω : SymState) (pref : AbsId) (n : Nat) :
    ∀ k < n, Ω.AbsIdFresh (expCall_chooseBaseAbsId Ω pref n + k) := by
  intro k hk; dsimp only [expCall_chooseBaseAbsId]; split
  · rename_i hall; have hnot := List.all_eq_true.mp hall k (List.mem_range.mpr hk)
    simp only [Bool.not_eq_true'] at hnot; exact (Ω.hasAbsId_false_iff_absIdFresh _).mp hnot
  · have hlt : listMaxNat Ω.allAbsIds < Ω.freshAbsId + k := by
      have : listMaxNat Ω.allAbsIds < Ω.freshAbsId := Nat.lt_succ_self _; omega
    exact (Ω.AbsIdFresh_iff_not_mem_allAbsIds _).mpr (not_mem_of_listMaxNat_lt hlt)

private theorem expCall_mem_zipIdx_spec {α : Type} :
    ∀ (xs : List α) (start : Nat) (a : α) (idx : Nat),
      (a, idx) ∈ xs.zipIdx start → start ≤ idx ∧ a ∈ xs
  | [], _, _, _, h => by simp at h
  | x :: xs, start, a, idx, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | htl
    · exact ⟨Nat.le_refl _, .head _⟩
    · obtain ⟨hle, hm⟩ := expCall_mem_zipIdx_spec xs (start + 1) a idx htl
      exact ⟨Nat.le_trans (Nat.le_succ _) hle, .tail _ hm⟩

private theorem expCall_nodup_zipIdx_add (base : Nat) :
    ∀ (xs : List RegionVar) (start : Nat), ((xs.zipIdx start).map fun x => base + x.2).Nodup
  | [], _ => by simp
  | _ :: xs, start => by
    simp only [List.zipIdx_cons, List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, expCall_nodup_zipIdx_add base xs (start + 1)⟩
    rintro ⟨⟨r, idx⟩, hp, hEq⟩
    have hge := (expCall_mem_zipIdx_spec xs (start + 1) r idx hp).1
    omega

theorem lowerExpandCallStep?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {Ω Ω_out : SymState}
    {symMap symMap' : ExpandSymMap} {cPoly : GenCallPolyStep}
    {cConc : ExpandCallConcreteStep} {validFuel : Nat}
    (h : lowerExpandCallStep? krate opaqueAdts gs ntc Ω symMap cPoly validFuel =
      some (cConc, Ω_out, symMap')) :
    ExpandCallConcreteStep.Sound krate opaqueAdts gs ntc cPoly cConc Ω Ω_out := by
  dsimp only [lowerExpandCallStep?] at h
  cases hval : checkValidTyArgFlat krate opaqueAdts validFuel (gs.substSymTy ntc cPoly.retTy) with
  | false => simp [hval] at h
  | true =>
    simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hargs : expCall_consumeConcreteArgs? gs ntc symMap Ω cPoly.args with
    | none => rw [hargs] at h; cases h
    | some pArgs =>
      rcases pArgs with ⟨argTrees, Ω₁⟩; rw [hargs] at h; dsimp only at h
      by_cases hdest : (match Ω₁.getLocal? cPoly.destLocal with
        | none => true | some (.dead _) => true | some (.live v_old) => v_old.hasNoLoansOrBorrows) = false
      · simp [hdest] at h
      · have hdestT : (match Ω₁.getLocal? cPoly.destLocal with
          | none => true | some (.dead _) => true | some (.live v_old) => v_old.hasNoLoansOrBorrows) = true := by
          cases hc : (match Ω₁.getLocal? cPoly.destLocal with
            | none => true | some (.dead _) => true | some (.live v_old) => v_old.hasNoLoansOrBorrows) <;> simp_all
        simp only [hdestT, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases halloc : allocExpandSymTree? (gs.substSymTy ntc cPoly.retTy) Ω₁.freshSym Ω₁.freshLoan with
        | none => rw [halloc] at h; cases h
        | some pAlloc =>
          rcases pAlloc with ⟨retTree, _, _⟩; rw [halloc] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          obtain ⟨hargsM, hfreshIff⟩ := expCall_consumeConcreteArgs?_spec gs ntc symMap cPoly.args Ω Ω₁ argTrees hargs
          obtain ⟨hretWF, hretTy, _, _⟩ := allocExpandSymTree?_spec _ _ _ _ _ _ halloc
          let regs := dedupRegions (activeRegionsOf (gs.substSymTy ntc cPoly.retTy) ++
            cPoly.args.flatMap (fun a => activeRegionsOf (gs.substSymTy ntc a.ty)))
          let baseId := expCall_chooseBaseAbsId Ω₁ cPoly.callAbsId regs.length
          refine ⟨rfl, checkValidTyArgFlat_sound hval, rfl, hretWF, hretTy, hargsM, ?_, ?_, ?_, ?_, ?_⟩
          · rw [expCall_foldl_pushAbs_getLocal]; exact SymState.getLocal?_setLocal_self _ cPoly.destLocal _
          · intro A hA; simp only [expCall_mkCallAbsList, List.mem_map] at hA
            rcases hA with ⟨⟨ρ, idx⟩, hmem, rfl⟩
            have hlt : idx < regs.length := by have := List.mem_zipIdx hmem; simp only [Nat.zero_add] at this; exact this.2.1
            exact (hfreshIff _).mp (expCall_chooseBaseAbsId_fresh Ω₁ cPoly.callAbsId regs.length idx hlt)
          · simp only [expCall_mkCallAbsList, List.map_map, Function.comp_def]
            exact expCall_nodup_zipIdx_add baseId regs 0
          · intro A hA; exact expCall_mem_foldl_pushAbs hA
          · intro A hA; simp only [expCall_mkCallAbsList, List.mem_map] at hA
            rcases hA with ⟨⟨ρ, idx⟩, hmem, rfl⟩
            have hmem_regs : ρ ∈ regs := (expCall_mem_zipIdx_spec regs 0 ρ idx hmem).2
            have hne_er : ρ ≠ .erased := by
              intro heq; subst heq
              simp only [regs, mem_dedupRegions_iff, List.mem_append, List.mem_flatMap] at hmem_regs
              rcases hmem_regs with h1 | ⟨_, _, h2⟩
              · exact erased_not_mem_activeRegionsOf _ h1
              · exact erased_not_mem_activeRegionsOf _ h2
            exact ⟨ρ, hne_er, rfl, rfl, rfl⟩

/-! ### `ToAbs` & `borToAbs` Argument-Consumption Bridges -/

/-- Collect all concrete borrow entries (`.borrowMut` and `.borrowShr`) from an `ExpandSymTree`. -/
def expandAllBorrowsEntries : ExpandSymTree → List AbsProjEntry
  | .leaf (.plain _ _) => []
  | .leaf (.mutRef _ innerTy ℓ _) => [.borrowMut ℓ (.ignored innerTy)]
  | .leaf (.shrRef _ innerTy ℓ _) => [.borrowShr ℓ innerTy]
  | .box inner => expandAllBorrowsEntries inner
  | .tuple elems => expCall_flatMapAttach elems (fun e _ => expandAllBorrowsEntries e)
termination_by t => sizeOf t

@[simp] theorem expandAllBorrowsEntries_leaf_plain (ty : SymTy) (σ : SymId) :
    expandAllBorrowsEntries (.leaf (.plain ty σ)) = [] := by rw [expandAllBorrowsEntries.eq_def]
@[simp] theorem expandAllBorrowsEntries_leaf_mutRef (ρ : RegionVar) (innerTy : SymTy) (ℓ : LLBC.Loan) (σ : SymId) :
    expandAllBorrowsEntries (.leaf (.mutRef ρ innerTy ℓ σ)) = [.borrowMut ℓ (.ignored innerTy)] := by rw [expandAllBorrowsEntries.eq_def]
@[simp] theorem expandAllBorrowsEntries_leaf_shrRef (ρ : RegionVar) (innerTy : SymTy) (ℓ : LLBC.Loan) (snap : SymVal) :
    expandAllBorrowsEntries (.leaf (.shrRef ρ innerTy ℓ snap)) = [.borrowShr ℓ innerTy] := by rw [expandAllBorrowsEntries.eq_def]
@[simp] theorem expandAllBorrowsEntries_box (inner : ExpandSymTree) :
    expandAllBorrowsEntries (.box inner) = expandAllBorrowsEntries inner := by rw [expandAllBorrowsEntries.eq_def]
@[simp] theorem expandAllBorrowsEntries_tuple (elems : List ExpandSymTree) :
    expandAllBorrowsEntries (.tuple elems) = elems.flatMap expandAllBorrowsEntries := by
  rw [expandAllBorrowsEntries.eq_def]; dsimp only; exact expCall_flatMapAttach_eq elems expandAllBorrowsEntries

/-- `ToAbs` bridge: every well-formed `ExpandSymTree` converts via `ToAbs` into `As` whose
    flattened entries equal `expandAllBorrowsEntries tree`. -/
theorem expandFlatSymVal_toAbs (krate : Crate) (opaqueAdts : List TypeDeclId)
    (regions : List RegionVar) (hnoEr : regions.all (· != .erased) = true) :
    ∀ (tree : ExpandSymTree) (aidBase : AbsId), tree.WF →
      ∃ As aid', ToAbs krate opaqueAdts (expandFlatSymVal tree) As ∧
        As.flatMap RegionAbs.entries = expandAllBorrowsEntries tree ∧
        (∀ A ∈ As, aidBase ≤ A.id ∧ A.id < aid') ∧ aidBase ≤ aid'
  | .leaf b, aidBase, _ => by
    cases b with
    | plain ty σ =>
      refine ⟨[], aidBase, .empty (by simp [expandFlatSymVal_leaf, ExpandLeafBinding.toSymVal,
        SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]),
        by simp, (fun _ h => nomatch h), Nat.le_refl _⟩
    | mutRef ρ innerTy ℓ σ =>
      have hmatch : valMatchesErasedTy krate opaqueAdts (.sym σ innerTy) innerTy = true :=
        valMatchesErasedTy_of_ty?_eq (v := .sym σ innerTy) (ty₀ := innerTy) rfl (by simp [SymVal.ty?]) rfl
      refine ⟨[{ id := aidBase, regions, entries := [.borrowMut ℓ (.ignored innerTy)] }], aidBase + 1, ?_,
        by simp, fun A hA => by simp at hA; subst hA; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩, Nat.le_succ _⟩
      simp only [expandFlatSymVal_leaf, ExpandLeafBinding.toSymVal]
      exact .mutBorrow aidBase regions innerTy
        (.empty (by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]))
        (by simp) hmatch hnoEr
    | shrRef ρ innerTy ℓ _ =>
      refine ⟨[{ id := aidBase, regions, entries := [.borrowShr ℓ innerTy] }], aidBase + 1, ?_,
        by simp, fun A hA => by simp at hA; subst hA; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩, Nat.le_succ _⟩
      simp only [expandFlatSymVal_leaf, ExpandLeafBinding.toSymVal]
      exact .sharedBorrow aidBase regions ℓ innerTy hnoEr
  | .box inner, aidBase, hwf => by
    obtain ⟨As, aid', hto, hes, hrng, hle⟩ :=
      expandFlatSymVal_toAbs krate opaqueAdts regions hnoEr inner aidBase (by simpa [ExpandSymTree.WF] using hwf)
    exact ⟨As, aid', by simp only [expandFlatSymVal_box]; exact .box hto, by simpa using hes, hrng, hle⟩
  | .tuple elems, aidBase, hwf => by
    have hwf_elems : ∀ e ∈ elems, e.WF := by simp only [ExpandSymTree.WF, ExpandSymTree.wf_tuple, List.all_eq_true] at hwf; exact hwf
    have hrec : ∀ e ∈ elems, ∀ aid₀, e.WF →
        ∃ As aid', ToAbs krate opaqueAdts (expandFlatSymVal e) As ∧
          As.flatMap RegionAbs.entries = expandAllBorrowsEntries e ∧
          (∀ A ∈ As, aid₀ ≤ A.id ∧ A.id < aid') ∧ aid₀ ≤ aid' :=
      fun e _ aid₀ hwe => expandFlatSymVal_toAbs krate opaqueAdts regions hnoEr e aid₀ hwe
    clear hwf
    have hlist : ∀ (es : List ExpandSymTree), (∀ e ∈ es, e.WF) →
        (∀ e ∈ es, ∀ aid₀, e.WF → ∃ As aid', ToAbs krate opaqueAdts (expandFlatSymVal e) As ∧
          As.flatMap RegionAbs.entries = expandAllBorrowsEntries e ∧
          (∀ A ∈ As, aid₀ ≤ A.id ∧ A.id < aid') ∧ aid₀ ≤ aid') →
        ∀ aid₀, ∃ As aid', ToAbsList krate opaqueAdts (es.map expandFlatSymVal) As ∧
          As.flatMap RegionAbs.entries = es.flatMap expandAllBorrowsEntries ∧
          (∀ A ∈ As, aid₀ ≤ A.id ∧ A.id < aid') ∧ aid₀ ≤ aid' := by
      intro es hes hrec_es aid₀
      induction es generalizing aid₀ with
      | nil => exact ⟨[], aid₀, .nil, rfl, (fun _ h => nomatch h), Nat.le_refl _⟩
      | cons hd tl ih =>
        obtain ⟨As₁, aid₁, hto₁, hes₁, hrng₁, hle₁⟩ := hrec_es hd (.head _) aid₀ (hes hd (.head _))
        obtain ⟨As₂, aid₂, hto₂, hes₂, hrng₂, hle₂⟩ :=
          ih (fun x hx => hes x (.tail _ hx)) (fun x hx => hrec_es x (.tail _ hx)) aid₁
        refine ⟨As₁ ++ As₂, aid₂, .cons hto₁ hto₂ ?_, ?_, ?_, Nat.le_trans hle₁ hle₂⟩
        · intro id hm₁ hm₂
          obtain ⟨A₁, hA₁, rfl⟩ := List.mem_map.mp hm₁
          obtain ⟨A₂, hA₂, hEq⟩ := List.mem_map.mp hm₂
          have h1 := (hrng₁ A₁ hA₁).2; have h2 := (hrng₂ A₂ hA₂).1; rw [hEq] at h2
          exact absurd h1 (Nat.not_lt_of_ge h2)
        · simp [List.flatMap_append, hes₁, hes₂]
        · intro A hA; rcases List.mem_append.mp hA with h1 | h2
          · exact ⟨(hrng₁ A h1).1, Nat.lt_of_lt_of_le (hrng₁ A h1).2 hle₂⟩
          · exact ⟨Nat.le_trans hle₁ (hrng₂ A h2).1, (hrng₂ A h2).2⟩
    obtain ⟨As, aid', htoL, hes, hrng, hle⟩ := hlist elems hwf_elems hrec aidBase
    exact ⟨As, aid', .container (Or.inl (expandFlatSymVal_tuple elems)) htoL, by simpa using hes, hrng, hle⟩
termination_by t _ => sizeOf t

private theorem expCall_expandFlatSymVal_hasOuterLoan_false (tree : ExpandSymTree) :
    (expandFlatSymVal tree).hasOuterLoan = false := by
  cases ht : tree with
  | leaf b => subst ht; cases b <;> simp [ExpandLeafBinding.toSymVal, SymVal.hasOuterLoan]
  | box inner => subst ht; simp [SymVal.hasOuterLoan]
  | tuple elems =>
    subst ht; rw [expandFlatSymVal_tuple, SymVal.hasOuterLoan.eq_def]; dsimp only
    rw [expCall_attach_any_eq (elems.map expandFlatSymVal) SymVal.hasOuterLoan]
    simp only [List.any_eq_false]
    intro f hf; obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
    have : sizeOf e < sizeOf (ExpandSymTree.tuple elems) := by have := list_mem_sizeOf_lt he; simp_wf; omega
    rw [expCall_expandFlatSymVal_hasOuterLoan_false e]; simp
termination_by sizeOf tree

/-- `StateRel` argument-consumption bridge via `StateRelStep.borToAbs`. -/
theorem expandCall_consumeArg_borToAbs {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω₁ : SymState} {loc : LocalId} {tree : ExpandSymTree} {aidBase : AbsId} {regions : List RegionVar}
    (hread : Ω.getLocal? loc = some (.live (expandFlatSymVal tree)))
    (hwf : tree.WF) (hsz : sizeOf tree ≤ 31) (hnoEr : regions.all (· != .erased) = true)
    (hwrite : Ω.setLocal loc (.live (.bot tree.toSymTy)) = Ω₁)
    (hf : ∀ aid, aidBase ≤ aid → Ω.AbsIdFresh aid) :
    ∃ As, StateRelStepRel krate opaqueAdts Ω (.borToAbs (.localHole loc .hole) aidBase regions tree.toSymTy)
        (Ω₁.pushAbsList As) ∧
      As.flatMap RegionAbs.entries = expandAllBorrowsEntries tree := by
  obtain ⟨As, _, hto, hes, hrng, _⟩ :=
    expandFlatSymVal_toAbs krate opaqueAdts regions hnoEr tree aidBase hwf
  have hnoOut := expCall_expandFlatSymVal_hasOuterLoan_false tree
  have hnotBot : (expandFlatSymVal tree).isBot = false := by
    cases tree with | leaf b => cases b <;> simp [ExpandLeafBinding.toSymVal, SymVal.isBot] | box _ => simp [SymVal.isBot] | tuple _ => simp [SymVal.isBot]
  have hmatch := expandFlatSymVal_valMatchesErasedTy krate opaqueAdts tree hwf hsz
  have hread' : (SymHole.localHole loc .hole).read? Ω = some (expandFlatSymVal tree) := by
    dsimp only [SymHole.read?]; rw [hread]; rfl
  have hwrite' : (SymHole.localHole loc .hole).write? Ω (.bot tree.toSymTy) = some Ω₁ := by
    dsimp only [SymHole.write?]; rw [hread]; simp [SymValCtx.extract?, SymValCtx.plug, hwrite]
  exact ⟨As, .borToAbs hread' hnoOut hnotBot rfl rfl hnoEr hmatch hto (fun A hA => hf A.id (hrng A hA).1) hwrite', hes⟩

/-! ### Core Theorem: `MergeAbs.projCancel` → `MergeAbs.mutCancel` / `shrCancel` Soundness -/

/-- Core cancellation theorem for a single expanded `ExpandSymTree` at region `ρ`. -/
theorem mergeAbs_expandProjTree_cancel (ρ : RegionVar) :
    ∀ (tree : ExpandSymTree) {A₁ A₂ A_out : RegionAbs} {pre₁ suf₁ pre₂ suf₂ : List AbsProjEntry},
      A₁.entries = pre₁ ++ expandProjLoansEntries ρ tree ++ suf₁ →
      A₂.entries = pre₂ ++ expandProjBorrowsEntries ρ tree ++ suf₂ →
      MergeAbs { A₁ with entries := pre₁ ++ expandShrLoansEntries ρ tree ++ suf₁ }
               { A₂ with entries := pre₂ ++ suf₂ } A_out →
      MergeAbs A₁ A₂ A_out
  | .leaf (.plain _ _), A₁, A₂, A_out, pre₁, suf₁, pre₂, suf₂, hes₁, hes₂, hm => by
    simp only [expandProjLoansEntries_leaf, ExpandLeafBinding.projLoansEntries, List.append_nil] at hes₁
    simp only [expandProjBorrowsEntries_leaf, ExpandLeafBinding.projBorrowsEntries, List.append_nil] at hes₂
    simp only [expandShrLoansEntries_leaf, ExpandLeafBinding.shrLoansEntries, List.append_nil] at hm
    have hA₁ : A₁ = { A₁ with entries := pre₁ ++ suf₁ } := by cases A₁; simp only at hes₁; subst hes₁; rfl
    have hA₂ : A₂ = { A₂ with entries := pre₂ ++ suf₂ } := by cases A₂; simp only at hes₂; subst hes₂; rfl
    rw [hA₁, hA₂]; exact hm
  | .leaf (.mutRef ρ' innerTy ℓ _), A₁, A₂, A_out, pre₁, suf₁, pre₂, suf₂, hes₁, hes₂, hm => by
    by_cases heq : ρ' = ρ
    · subst heq
      simp only [expandProjLoansEntries_leaf, ExpandLeafBinding.projLoansEntries, beq_self_eq_true, ↓reduceIte] at hes₁
      simp only [expandProjBorrowsEntries_leaf, ExpandLeafBinding.projBorrowsEntries, beq_self_eq_true, ↓reduceIte] at hes₂
      simp only [expandShrLoansEntries_leaf, ExpandLeafBinding.shrLoansEntries, List.append_nil] at hm
      exact .mutCancel hes₁ hes₂ (by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]) hm
    · have hne : (ρ' == ρ) = false := beq_false_of_ne heq
      simp only [expandProjLoansEntries_leaf, ExpandLeafBinding.projLoansEntries, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hes₁
      simp only [expandProjBorrowsEntries_leaf, ExpandLeafBinding.projBorrowsEntries, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hes₂
      simp only [expandShrLoansEntries_leaf, ExpandLeafBinding.shrLoansEntries, List.append_nil] at hm
      have hA₁ : A₁ = { A₁ with entries := pre₁ ++ suf₁ } := by cases A₁; simp only at hes₁; subst hes₁; rfl
      have hA₂ : A₂ = { A₂ with entries := pre₂ ++ suf₂ } := by cases A₂; simp only at hes₂; subst hes₂; rfl
      rw [hA₁, hA₂]; exact hm
  | .leaf (.shrRef ρ' innerTy ℓ snap), A₁, A₂, A_out, pre₁, suf₁, pre₂, suf₂, hes₁, hes₂, hm => by
    by_cases heq : ρ' = ρ
    · subst heq
      simp only [expandProjLoansEntries_leaf, ExpandLeafBinding.projLoansEntries, beq_self_eq_true, ↓reduceIte] at hes₁
      simp only [expandProjBorrowsEntries_leaf, ExpandLeafBinding.projBorrowsEntries, beq_self_eq_true, ↓reduceIte] at hes₂
      simp only [expandShrLoansEntries_leaf, ExpandLeafBinding.shrLoansEntries, beq_self_eq_true, ↓reduceIte] at hm
      have hA₁_eq : A₁ = { A₁ with entries := pre₁ ++ [.loanShr ℓ snap] ++ suf₁ } := by
        cases A₁; simp only at hes₁; subst hes₁; rfl
      rw [hA₁_eq]; exact .shrCancel (snap := snap) (by simp) hes₂ hm
    · have hne : (ρ' == ρ) = false := beq_false_of_ne heq
      simp only [expandProjLoansEntries_leaf, ExpandLeafBinding.projLoansEntries, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hes₁
      simp only [expandProjBorrowsEntries_leaf, ExpandLeafBinding.projBorrowsEntries, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hes₂
      simp only [expandShrLoansEntries_leaf, ExpandLeafBinding.shrLoansEntries, hne, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hm
      have hA₁ : A₁ = { A₁ with entries := pre₁ ++ suf₁ } := by cases A₁; simp only at hes₁; subst hes₁; rfl
      have hA₂ : A₂ = { A₂ with entries := pre₂ ++ suf₂ } := by cases A₂; simp only at hes₂; subst hes₂; rfl
      rw [hA₁, hA₂]; exact hm
  | .box inner, A₁, A₂, A_out, pre₁, suf₁, pre₂, suf₂, hes₁, hes₂, hm =>
    mergeAbs_expandProjTree_cancel ρ inner (by simpa using hes₁) (by simpa using hes₂) (by simpa using hm)
  | .tuple elems, A₁, A₂, A_out, pre₁, suf₁, pre₂, suf₂, hes₁, hes₂, hm => by
    simp only [expandProjLoansEntries_tuple] at hes₁
    simp only [expandProjBorrowsEntries_tuple] at hes₂
    simp only [expandShrLoansEntries_tuple] at hm
    have hrec : ∀ e ∈ elems, ∀ {B₁ B₂ B_out : RegionAbs} {p₁ s₁ p₂ s₂ : List AbsProjEntry},
        B₁.entries = p₁ ++ expandProjLoansEntries ρ e ++ s₁ →
        B₂.entries = p₂ ++ expandProjBorrowsEntries ρ e ++ s₂ →
        MergeAbs { B₁ with entries := p₁ ++ expandShrLoansEntries ρ e ++ s₁ } { B₂ with entries := p₂ ++ s₂ } B_out →
        MergeAbs B₁ B₂ B_out := fun e he B₁ B₂ B_out p₁ s₁ p₂ s₂ h1 h2 hm' =>
      have : sizeOf e < sizeOf (ExpandSymTree.tuple elems) := by have := list_mem_sizeOf_lt he; simp_wf; omega
      mergeAbs_expandProjTree_cancel ρ e h1 h2 hm'
    have hlist : ∀ (es : List ExpandSymTree),
        (∀ e ∈ es, ∀ {B₁ B₂ B_out : RegionAbs} {p₁ s₁ p₂ s₂ : List AbsProjEntry},
          B₁.entries = p₁ ++ expandProjLoansEntries ρ e ++ s₁ →
          B₂.entries = p₂ ++ expandProjBorrowsEntries ρ e ++ s₂ →
          MergeAbs { B₁ with entries := p₁ ++ expandShrLoansEntries ρ e ++ s₁ } { B₂ with entries := p₂ ++ s₂ } B_out →
          MergeAbs B₁ B₂ B_out) →
        ∀ {B₁ B₂ B_out : RegionAbs} {p₁ s₁ p₂ s₂ : List AbsProjEntry},
          B₁.entries = p₁ ++ es.flatMap (expandProjLoansEntries ρ) ++ s₁ →
          B₂.entries = p₂ ++ es.flatMap (expandProjBorrowsEntries ρ) ++ s₂ →
          MergeAbs { B₁ with entries := p₁ ++ es.flatMap (expandShrLoansEntries ρ) ++ s₁ } { B₂ with entries := p₂ ++ s₂ } B_out →
          MergeAbs B₁ B₂ B_out := by
      intro es hes_rec; induction es with
      | nil =>
        intro B₁ B₂ B_out p₁ s₁ p₂ s₂ h1 h2 hm'
        simp only [List.flatMap_nil, List.append_nil] at h1 h2 hm'
        have hB₁ : B₁ = { B₁ with entries := p₁ ++ s₁ } := by cases B₁; simp only at h1; subst h1; rfl
        have hB₂ : B₂ = { B₂ with entries := p₂ ++ s₂ } := by cases B₂; simp only at h2; subst h2; rfl
        rw [hB₁, hB₂]; exact hm'
      | cons e rest ih =>
        intro B₁ B₂ B_out p₁ s₁ p₂ s₂ h1 h2 hm'
        simp only [List.flatMap_cons] at h1 h2 hm'
        refine hes_rec e (.head _) (by simpa [List.append_assoc] using h1) (by simpa [List.append_assoc] using h2) ?_
        refine ih (fun z hz => hes_rec z (.tail _ hz))
          (p₁ := p₁ ++ expandShrLoansEntries ρ e) (s₁ := s₁) (p₂ := p₂) (s₂ := s₂)
          (by simp [List.append_assoc]) (by simp [List.append_assoc]) ?_
        simpa [List.append_assoc] using hm'
    exact hlist elems hrec hes₁ hes₂ hm
termination_by tree => sizeOf tree

/-- Flagship Section-2 theorem **`mergeAbs_projCancel_to_mutShrCancel`**:
    polymorphic `MergeAbs.projCancel` on `σ_mid` lowers per region `ρ` to `MergeAbs.mutCancel`
    (canceling `.loanMut` against `.borrowMut _ (.ignored _)`) and `MergeAbs.shrCancel`
    (canceling `.borrowShr` against `.loanShr`), or `MergeAbs.union` when `ρ` has zero leaves. -/
theorem mergeAbs_projCancel_to_mutShrCancel (ρ : RegionVar) (hρ : ρ ≠ .erased)
    (symMap : ExpandSymMap) (σ_mid : SymId) (tree : ExpandSymTree) (hlook : symMap.lookup? σ_mid = some tree)
    {τ₁ τ₂ : SymTy} {R₁ R₂ : List RegionVar} {A₁ A₂ : RegionAbs} {newId : AbsId}
    (hne : A₁.id ≠ A₂.id) (hwaits : A₁.id ∉ A₂.parents ∧ A₂.id ∉ A₁.parents)
    (hpre₁ : A₁.entries = [.projLoans σ_mid τ₁ R₁]) (hpre₂ : A₂.entries = [.projBorrows σ_mid τ₂ R₂]) :
    let A₁' := expandRegionAbs symMap ρ A₁
    let A₂' := expandRegionAbs symMap ρ A₂
    MergeAbs A₁' A₂'
      { id := newId, regions := ([ρ] ++ [ρ]).eraseDups
        parents := ((A₁.parents ++ A₂.parents).filter (fun id => id != A₁.id && id != A₂.id && id != newId)).eraseDups
        entries := expandShrLoansEntries ρ tree, canEnd := A₁.canEnd && A₂.canEnd } := by
  intro A₁' A₂'
  have he₁ : A₁'.entries = [] ++ expandProjLoansEntries ρ tree ++ [] := by
    simp [A₁', expandRegionAbs, hpre₁, expandAbsEntryForRegion, hlook]
  have he₂ : A₂'.entries = [] ++ expandProjBorrowsEntries ρ tree ++ [] := by
    simp [A₂', expandRegionAbs, hpre₂, expandAbsEntryForRegion, hlook]
  refine mergeAbs_expandProjTree_cancel ρ tree he₁ he₂ ?_
  have hu := MergeAbs.union
    { A₁' with entries := [] ++ expandShrLoansEntries ρ tree ++ [] }
    { A₂' with entries := [] ++ [] }
    newId hne hwaits ⟨by simp [A₁', expandRegionAbs, hρ], by simp [A₂', expandRegionAbs, hρ]⟩
  simpa [A₁', A₂', expandRegionAbs] using hu

/-- Full `MergeAbs` preservation under `expandRegionAbs symMap ρ` when `expandShrLoansEntries ρ tree = []`. -/
theorem mergeAbs_expandRegionAbs_sound (ρ : RegionVar) (hρ : ρ ≠ .erased)
    (symMap : ExpandSymMap)
    (hnoShr : ∀ σ tree, symMap.lookup? σ = some tree → expandShrLoansEntries ρ tree = []) :
    ∀ {A₁ A₂ A_merged : RegionAbs},
      MergeAbs A₁ A₂ A_merged →
      (∀ σ τ R, .projLoans σ τ R ∈ A₁.entries → symMap.lookup? σ ≠ none) →
      (∀ σ τ R, .projBorrows σ τ R ∈ A₂.entries → symMap.lookup? σ ≠ none) →
      MergeAbs (expandRegionAbs symMap ρ A₁) (expandRegionAbs symMap ρ A₂) (expandRegionAbs symMap ρ A_merged)
  | A₁, A₂, _, .union _ _ newId hne hwaits _, _, _ => by
    dsimp only [expandRegionAbs]
    have hu := MergeAbs.union (expandRegionAbs symMap ρ A₁) (expandRegionAbs symMap ρ A₂) newId
      hne hwaits ⟨by simp [expandRegionAbs, hρ], by simp [expandRegionAbs, hρ]⟩
    dsimp only [expandRegionAbs] at hu
    rw [expCall_eraseDups_pair_self ρ] at hu
    simpa [expandRegionAbs, List.flatMap_append] using hu
  | A₁, A₂, A_merged, .mutCancel (ℓ := ℓ) (ty := ty) (v := v) (pre₁ := pre₁) (suf₁ := suf₁) (pre₂ := pre₂) (suf₂ := suf₂)
      hes₁ hes₂ hplain hsub, hp1, hp2 => by
    have ih := mergeAbs_expandRegionAbs_sound ρ hρ symMap hnoShr hsub
      (fun σ τ R hm => hp1 σ τ R (by rw [hes₁]; simp only [List.mem_append] at hm ⊢; exact hm.elim (Or.inl ∘ Or.inl) Or.inr))
      (fun σ τ R hm => hp2 σ τ R (by rw [hes₂]; simp only [List.mem_append] at hm ⊢; exact hm.elim (Or.inl ∘ Or.inl) Or.inr))
    have he₁ : (expandRegionAbs symMap ρ A₁).entries =
        pre₁.flatMap (expandAbsEntryForRegion symMap ρ) ++ [.loanMut ℓ ty] ++
        suf₁.flatMap (expandAbsEntryForRegion symMap ρ) := by
      simp [expandRegionAbs, hes₁, expandAbsEntryForRegion, List.flatMap_append]
    have he₂ : (expandRegionAbs symMap ρ A₂).entries =
        pre₂.flatMap (expandAbsEntryForRegion symMap ρ) ++ [.borrowMut ℓ v] ++
        suf₂.flatMap (expandAbsEntryForRegion symMap ρ) := by
      simp [expandRegionAbs, hes₂, expandAbsEntryForRegion, List.flatMap_append]
    exact .mutCancel he₁ he₂ hplain (by simpa [expandRegionAbs, List.flatMap_append] using ih)
  | A₁, A₂, A_merged, .shrCancel (ℓ := ℓ) (snap := snap) (ty := ty) (pre₂ := pre₂) (suf₂ := suf₂) hloan hes₂ hsub, hp1, hp2 => by
    have ih := mergeAbs_expandRegionAbs_sound ρ hρ symMap hnoShr hsub hp1
      (fun σ τ R hm => hp2 σ τ R (by rw [hes₂]; simp only [List.mem_append] at hm ⊢; exact hm.elim (Or.inl ∘ Or.inl) Or.inr))
    have hloan' : .loanShr ℓ snap ∈ (expandRegionAbs symMap ρ A₁).entries := by
      simp only [expandRegionAbs, List.mem_flatMap]; exact ⟨_, hloan, by simp [expandAbsEntryForRegion]⟩
    have he₂ : (expandRegionAbs symMap ρ A₂).entries =
        pre₂.flatMap (expandAbsEntryForRegion symMap ρ) ++ [.borrowShr ℓ ty] ++
        suf₂.flatMap (expandAbsEntryForRegion symMap ρ) := by
      simp [expandRegionAbs, hes₂, expandAbsEntryForRegion, List.flatMap_append]
    exact .shrCancel hloan' he₂ (by simpa [expandRegionAbs, List.flatMap_append] using ih)
  | A₁, A₂, A_merged, .projCancel (σ := σ) (τ₁ := τ₁) (τ₂ := τ₂) (R₁ := R₁) (R₂ := R₂)
      (pre₁ := pre₁) (suf₁ := suf₁) (pre₂ := pre₂) (suf₂ := suf₂) hes₁ hes₂ _ hsub, hp1, hp2 => by
    have ih := mergeAbs_expandRegionAbs_sound ρ hρ symMap hnoShr hsub
      (fun σ' τ' R' hm => hp1 σ' τ' R' (by rw [hes₁]; simp only [List.mem_append] at hm ⊢; exact hm.elim (Or.inl ∘ Or.inl) Or.inr))
      (fun σ' τ' R' hm => hp2 σ' τ' R' (by rw [hes₂]; simp only [List.mem_append] at hm ⊢; exact hm.elim (Or.inl ∘ Or.inl) Or.inr))
    cases hlk : symMap.lookup? σ with
    | none => exact False.elim (hp1 σ τ₁ R₁ (by rw [hes₁]; simp) hlk)
    | some tree =>
      have he₁ : (expandRegionAbs symMap ρ A₁).entries =
          pre₁.flatMap (expandAbsEntryForRegion symMap ρ) ++ expandProjLoansEntries ρ tree ++
          suf₁.flatMap (expandAbsEntryForRegion symMap ρ) := by
        simp [expandRegionAbs, hes₁, expandAbsEntryForRegion, hlk, List.flatMap_append]
      have he₂ : (expandRegionAbs symMap ρ A₂).entries =
          pre₂.flatMap (expandAbsEntryForRegion symMap ρ) ++ expandProjBorrowsEntries ρ tree ++
          suf₂.flatMap (expandAbsEntryForRegion symMap ρ) := by
        simp [expandRegionAbs, hes₂, expandAbsEntryForRegion, hlk, List.flatMap_append]
      refine mergeAbs_expandProjTree_cancel ρ tree he₁ he₂ ?_
      have hns := hnoShr σ tree hlk
      simpa [expandRegionAbs, List.flatMap_append, hns] using ih

/-! ### Certified `StateRel` Expand-Call Merge Synthesizer (`synthExpandCallMerge?`) -/

private def expCall_dropDeadShrLoansLoop (krate : Crate) (opaqueAdts : List TypeDeclId)
    (aid : AbsId) : Nat → Nat → SymState → Option (List StateRelStep × SymState)
  | 0, _, Ω => some ([], Ω)
  | fuel + 1, idx, Ω =>
    match Ω.findAbs? aid with
    | none => some ([], Ω)
    | some A =>
      match A.entries[idx]? with
      | none => some ([], Ω)
      | some (.loanShr _ _) =>
        let step := StateRelStep.absEndSharedLoanDrop aid idx
        match applyStateRelStep? krate opaqueAdts Ω step with
        | some Ω₁ =>
          (expCall_dropDeadShrLoansLoop krate opaqueAdts aid fuel idx Ω₁).map fun (rest, Ω₂) => (step :: rest, Ω₂)
        | none => expCall_dropDeadShrLoansLoop krate opaqueAdts aid fuel (idx + 1) Ω
      | some _ => expCall_dropDeadShrLoansLoop krate opaqueAdts aid fuel (idx + 1) Ω

private theorem expCall_dropDeadShrLoansLoop_sound (krate : Crate) (opaqueAdts : List TypeDeclId) (aid : AbsId) :
    ∀ (fuel idx : Nat) (Ω Ω' : SymState) (steps : List StateRelStep),
      expCall_dropDeadShrLoansLoop krate opaqueAdts aid fuel idx Ω = some (steps, Ω') →
      runStateRelTrace? krate opaqueAdts Ω steps = some Ω'
  | 0, _, _, _, _, h => by simp only [expCall_dropDeadShrLoansLoop, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | fuel + 1, idx, Ω, Ω', steps, h => by
    dsimp only [expCall_dropDeadShrLoansLoop] at h
    cases hfa : Ω.findAbs? aid with
    | none => rw [hfa] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
    | some A =>
      rw [hfa] at h; dsimp only at h; cases he : A.entries[idx]? with
      | none => rw [he] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
      | some e =>
        rw [he] at h; cases e with
        | loanShr _ _ =>
          dsimp only at h
          cases happ : applyStateRelStep? krate opaqueAdts Ω (.absEndSharedLoanDrop aid idx) with
          | none => rw [happ] at h; exact expCall_dropDeadShrLoansLoop_sound krate opaqueAdts aid fuel (idx + 1) Ω Ω' steps h
          | some Ω₁ =>
            rw [happ] at h; simp only [Option.map_eq_some_iff] at h
            rcases h with ⟨⟨rest, Ω₂⟩, hrec, hEq⟩; cases hEq
            simp only [runStateRelTrace?, happ, Option.bind_some]
            exact expCall_dropDeadShrLoansLoop_sound krate opaqueAdts aid fuel idx Ω₁ Ω₂ rest hrec
        | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ | loanMut _ _ | borrowMut _ _ | borrowShr _ _ =>
          exact expCall_dropDeadShrLoansLoop_sound krate opaqueAdts aid fuel (idx + 1) Ω Ω' steps h

/-- Synthesize and certify a `StateRel` trace merging concrete expand-mode call abstractions
    `group : LeafMergeGroup` and optionally dropping dead intermediate `.loanShr` entries via
    `StateRelStep.absEndSharedLoanDrop`. -/
def synthExpandCallMerge? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (group : LeafMergeGroup) (dropDeadShrLoans : Bool := true) :
    Option (List StateRelStep × SymState) :=
  match mergeLeafAbsGroup? krate opaqueAdts Ω group.groupIds group.targetId group.targetRegs with
  | none => none
  | some (trM, Ω₁) =>
    if !dropDeadShrLoans then some (trM, Ω₁)
    else
      let fuel := (Ω₁.findAbs? group.targetId).map (fun A => A.entries.length + 1) |>.getD 1
      match expCall_dropDeadShrLoansLoop krate opaqueAdts group.targetId fuel 0 Ω₁ with
      | none => none
      | some (trD, Ω₂) => some (trM ++ trD, Ω₂)

theorem synthExpandCallMerge?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {group : LeafMergeGroup} {dropDeadShrLoans : Bool} {steps : List StateRelStep}
    (h : synthExpandCallMerge? krate opaqueAdts Ω group dropDeadShrLoans = some (steps, Ω')) :
    runStateRelTrace? krate opaqueAdts Ω steps = some Ω' ∧ StateRel krate opaqueAdts Ω Ω' := by
  dsimp only [synthExpandCallMerge?] at h
  cases hm : mergeLeafAbsGroup? krate opaqueAdts Ω group.groupIds group.targetId group.targetRegs with
  | none => rw [hm] at h; cases h
  | some pM =>
    rcases pM with ⟨trM, Ω₁⟩; rw [hm] at h; dsimp only at h
    have hrunM := (mergeLeafAbsGroup?_sound hm).1
    cases hd : dropDeadShrLoans with
    | false =>
      simp only [hd, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨hrunM, runStateRelTrace?_sound hrunM⟩
    | true =>
      simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hloop : expCall_dropDeadShrLoansLoop krate opaqueAdts group.targetId _ 0 Ω₁ with
      | none => rw [hloop] at h; cases h
      | some pD =>
        rcases pD with ⟨trD, Ω₂⟩; rw [hloop] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        have hrunD := expCall_dropDeadShrLoansLoop_sound krate opaqueAdts group.targetId _ 0 Ω₁ Ω₂ trD hloop
        have hrun := expCall_runStateRelTrace?_append hrunM hrunD
        exact ⟨hrun, runStateRelTrace?_sound hrun⟩

end ExpandCallAndMerge

/-! ## Section 3: End-to-End Expand-Call Mode-2 Lowerer (`lowerExpandCallMode2Cert?`) & 4 Kernel `by cbv` Canaries -/

section ExpandCallLowererAndCanaries

/-- Entry parameter descriptor linking a polymorphic parameter `(localId, polySymId, polyTy)`
    to its concrete expand-mode `ExpandSymTree` binding. -/
structure ExpandCallInitParam where
  localId   : LocalId
  polySymId : SymId
  polyTy    : SymTy
  deriving DecidableEq, Repr, Inhabited

/-- Polymorphic body phase in an expand-mode (`expandRefMut = true`) Mode-2 derivation. -/
inductive ExpandCallMode2PolyPhase where
  | reorg        (trace : List ReorgStep) (ΩPoly? : Option SymState := none) (ΩInstStart? : Option SymState := none)
  | stateRel     (nextAbsId : AbsId) (ΩPoly : SymState) (steps : List StateRelStep) (ΩInstStart? : Option SymState := none)
  | join         (nextAbsId : AbsId) (branches : List (SymState × List StateRelStep)) (ΩJoinPoly : SymState)
  | callSymbolic (callStep : GenCallPolyStep)
  | expandMerge  (group : LeafMergeGroup) (dropDeadShrLoans : Bool := true)

/-- Concrete lowered phase produced by `lowerExpandCallMode2Cert?`. -/
inductive ExpandCallMode2ConcretePhase where
  | reorg        (ΩIn ΩOut : SymState) (trace : List ReorgStep)
  | stateRel     (ΩIn ΩOut : SymState) (steps : List StateRelStep)
  | join         (branches : List (SymState × List StateRelStep)) (ΩJoin : SymState)
  | callSymbolic (ΩIn ΩOut : SymState) (callStep : ExpandCallConcreteStep)
  | expandMerge  (ΩIn ΩOut : SymState) (steps : List StateRelStep)

/-- Input polymorphic derivation bundle for `lowerExpandCallMode2Cert?`. -/
structure ExpandCallMode2PolyCert where
  fdGen            : FunDecl
  infoGen          : InferredSigSlots
  extraLocalsGen   : List (LocalId × SymTy) := []
  paramValsGen     : List SymVal
  expandInitParams : List ExpandCallInitParam := []
  Ω₀Gen            : SymState
  phases           : List ExpandCallMode2PolyPhase := []
  ΩEndGen          : SymState
  ΩExitStart?      : Option SymState := none

/-- Lowered concrete expand-call Mode-2 certificate produced by `lowerExpandCallMode2Cert?`. -/
structure ExpandCallMode2LoweredCert where
  sigInst          : SymFunSig
  initResInst      : InitSymResult
  entryTrace       : List StateRelStep
  ΩEntryAligned    : SymState
  entryExpandReorg : List ReorgStep
  ΩEntryMid        : SymState
  entryExpandRel   : List StateRelStep
  ΩEntryExpanded   : SymState
  initSymMap       : ExpandSymMap
  loweredPhases    : List ExpandCallMode2ConcretePhase
  finalSymMap      : ExpandSymMap
  ΩBodyEnd         : SymState
  exitTrace        : List StateRelStep
  ΩExit            : SymState
  ΩFinal           : SymState
  contract         : FinalSymContract

/-- Declarative soundness of a single lowered `ExpandCallMode2ConcretePhase`. -/
def ExpandCallMode2PhaseSound (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId) :
    ExpandCallMode2PolyPhase → ExpandCallMode2ConcretePhase → Prop
  | .reorg _ _ _, .reorg ΩIn ΩOut tr' =>
      Reorg krate opaqueAdts ΩIn ΩOut ∧ runReorgTrace? krate opaqueAdts ΩIn tr' = some ΩOut
  | .stateRel _ _ _ _, .stateRel ΩIn ΩOut st' =>
      StateRel krate opaqueAdts ΩIn ΩOut ∧ runStateRelTrace? krate opaqueAdts ΩIn st' = some ΩOut
  | .join _ branches _, .join branches' ΩJoin =>
      JoinBranches krate opaqueAdts (branches.map (fun p => substGSymState gs ntc tyVarsOfReg p.1)) ΩJoin ∧
      checkJoinBranches? krate opaqueAdts branches' ΩJoin = true
  | .callSymbolic cPoly, .callSymbolic ΩIn ΩOut cConc =>
      ExpandCallConcreteStep.Sound krate opaqueAdts gs ntc cPoly cConc ΩIn ΩOut
  | .expandMerge _ _, .expandMerge ΩIn ΩOut steps =>
      StateRel krate opaqueAdts ΩIn ΩOut ∧ runStateRelTrace? krate opaqueAdts ΩIn steps = some ΩOut
  | _, _ => False

/-- End-to-end declarative soundness of `ExpandCallMode2LoweredCert`. -/
structure ExpandCallMode2LoweredCert.Sound (krate : Crate) (opaqueAdts : List TypeDeclId)
    (fdInst : FunDecl) (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId)
    (callerOutlives : List (RegionVar × RegionVar))
    (carrierPairs : List (Nat × TypeVarId))
    (cert : ExpandCallMode2PolyCert) (out : ExpandCallMode2LoweredCert) (aliasFuel : Nat) : Prop where
  validSubst       : ValidTySubstMulti krate opaqueAdts cert.fdGen.generics callerOutlives gs carrierPairs
  sigEq            : out.sigInst = substGSymFunSig cert.infoGen.sig gs ntc callerOutlives
  sigIsDag         : (inferSigSlots out.sigInst).isDag = true
  sigWellScoped    : out.sigInst.dagWellScopedFor fdInst ((substGExtraLocals gs ntc cert.extraLocalsGen).map Prod.snd) = true
  initDagInst      : InitSymDag krate fdInst aliasFuel out.initResInst.info
                       out.initResInst.mainAbsIds out.initResInst.pipeAbsIds
                       out.initResInst.extEntries out.initResInst.extEntriesPipe
                       out.initResInst.paramVals out.initResInst.state
  entryAlignRel    : StateRel krate opaqueAdts out.initResInst.state out.ΩEntryAligned
  entryExpandReorg : Reorg krate opaqueAdts out.ΩEntryAligned out.ΩEntryMid
  entryExpandRel   : StateRel krate opaqueAdts out.ΩEntryMid out.ΩEntryExpanded
  phasesSound      : List.Forall₂ (ExpandCallMode2PhaseSound krate opaqueAdts gs ntc tyVarsOfReg) cert.phases out.loweredPhases
  exitReconcileRel : ∀ ΩStart, ΩStart = cert.ΩExitStart?.getD out.ΩBodyEnd → StateRel krate opaqueAdts ΩStart out.ΩExit
  exitCanEndFalse  : ∀ A ∈ out.ΩExit.abs, A.canEnd = false
  finalCanEndFalse : ∀ A ∈ out.ΩFinal.abs, A.canEnd = false
  finalSymDag      : FinalSymDag krate out.initResInst out.ΩExit opaqueAdts out.ΩFinal out.contract

private def expCall_expandParamsReorg (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) :
    SymState → List ExpandCallInitParam → Option (List ReorgStep × SymState)
  | Ω, [] => some ([], Ω)
  | Ω, p :: rest =>
    match expCall_synthExpandHoleReorg krate opaqueAdts 32 Ω p.localId id (gs.substSymTy ntc p.polyTy) with
    | none => none
    | some (rs1, Ω₁) =>
      match expCall_expandParamsReorg krate opaqueAdts gs ntc Ω₁ rest with
      | none => none
      | some (rs2, Ω₂) => some (rs1 ++ rs2, Ω₂)

private theorem expCall_expandParamsReorg_sound (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) :
    ∀ (ps : List ExpandCallInitParam) (Ω Ω' : SymState) (rs : List ReorgStep),
      expCall_expandParamsReorg krate opaqueAdts gs ntc Ω ps = some (rs, Ω') →
      runReorgTrace? krate opaqueAdts Ω rs = some Ω'
  | [], Ω, Ω', rs, h => by simp only [expCall_expandParamsReorg, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
  | p :: rest, Ω, Ω', rs, h => by
    dsimp only [expCall_expandParamsReorg] at h
    cases hr1 : expCall_synthExpandHoleReorg krate opaqueAdts 32 Ω p.localId id (gs.substSymTy ntc p.polyTy) with
    | none => rw [hr1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨rs1, Ω₁⟩; rw [hr1] at h; dsimp only at h
      cases hr2 : expCall_expandParamsReorg krate opaqueAdts gs ntc Ω₁ rest with
      | none => rw [hr2] at h; cases h
      | some p2 =>
        rcases p2 with ⟨rs2, Ω₂⟩; rw [hr2] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        exact expCall_runReorgTrace?_append
          (expCall_synthExpandHoleReorg_sound krate opaqueAdts 32 Ω Ω₁ p.localId id _ rs1 hr1)
          (expCall_expandParamsReorg_sound krate opaqueAdts gs ntc rest Ω₁ Ω₂ rs2 hr2)

private def expCall_extractInitSymMap (gs : GenSubst) (ntc : Nat) (Ω : SymState)
    (m : ExpandSymMap) : List ExpandCallInitParam → Option ExpandSymMap
  | [] => some m
  | p :: rest =>
    match Ω.getLocal? p.localId with
    | some (.live v) =>
      match extractExpandSymTreeInState? Ω (gs.substSymTy ntc p.polyTy) v with
      | some tree => expCall_extractInitSymMap gs ntc Ω (m.insert p.polySymId tree) rest
      | none => none
    | _ => none

private def expCall_expandInitParams (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (mainAbsIds : List (RegionVar × AbsId))
    (Ω : SymState) (ps : List ExpandCallInitParam) :
    Option (List ReorgStep × List StateRelStep × SymState × SymState × ExpandSymMap) :=
  let existingIds := Ω.abs.map RegionAbs.id
  match expCall_expandParamsReorg krate opaqueAdts gs ntc Ω ps with
  | none => none
  | some (rs, Ω_mid) =>
    let newIds := (Ω_mid.abs.map RegionAbs.id).filter (!existingIds.contains ·)
    match expCall_mergeNewLeafAbs krate opaqueAdts mainAbsIds Ω_mid newIds with
    | none => none
    | some (ss, Ω_end) =>
      match expCall_extractInitSymMap gs ntc Ω_end [] ps with
      | none => none
      | some initSymMap => some (rs, ss, Ω_mid, Ω_end, initSymMap)

private theorem expCall_expandInitParams_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {mainAbsIds : List (RegionVar × AbsId)}
    {Ω Ω_mid Ω_end : SymState} {ps : List ExpandCallInitParam}
    {rs : List ReorgStep} {ss : List StateRelStep} {m : ExpandSymMap}
    (h : expCall_expandInitParams krate opaqueAdts gs ntc mainAbsIds Ω ps = some (rs, ss, Ω_mid, Ω_end, m)) :
    Reorg krate opaqueAdts Ω Ω_mid ∧ StateRel krate opaqueAdts Ω_mid Ω_end := by
  dsimp only [expCall_expandInitParams] at h
  cases hr : expCall_expandParamsReorg krate opaqueAdts gs ntc Ω ps with
  | none => rw [hr] at h; cases h
  | some pR =>
    rcases pR with ⟨rs', Ωm⟩; rw [hr] at h; dsimp only at h
    let newIds := (Ωm.abs.map RegionAbs.id).filter (!(Ω.abs.map RegionAbs.id).contains ·)
    cases hm : expCall_mergeNewLeafAbs krate opaqueAdts mainAbsIds Ωm newIds with
    | none => rw [hm] at h; cases h
    | some pM =>
      rcases pM with ⟨ss', Ωe⟩; rw [hm] at h; dsimp only at h
      cases hex : expCall_extractInitSymMap gs ntc Ωe [] ps with
      | none => rw [hex] at h; cases h
      | some m' =>
        rw [hex] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨runReorgTrace?_sound (expCall_expandParamsReorg_sound krate opaqueAdts gs ntc ps Ω Ωm rs' hr),
          runStateRelTrace?_sound (expCall_mergeNewLeafAbs_sound krate opaqueAdts mainAbsIds Ωm Ωe newIds ss' hm)⟩

private def expCall_lowerPhase (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan) (validFuel : Nat)
    (Ω_cur : SymState) (symMap : ExpandSymMap) (ph : ExpandCallMode2PolyPhase) :
    Option (ExpandCallMode2ConcretePhase × SymState × ExpandSymMap) :=
  match ph with
  | .reorg tr Ωp? Ωin? =>
    let Ω_in := Ωin?.getD Ω_cur
    (substGReorgTraceState? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_in tr Ωp?).map fun (tr', Ω_out) =>
      (.reorg Ω_in Ω_out tr', Ω_out, symMap)
  | .stateRel nid Ωp steps Ωin? =>
    let Ω_in := Ωin?.getD Ω_cur
    match substGStateRelTrace? krate opaqueAdts gs ntc tyVarsOfReg nid Ωp steps with
    | none => none
    | some (steps', _, _) =>
      (runStateRelTrace? krate opaqueAdts Ω_in steps').map fun Ω_out =>
        (.stateRel Ω_in Ω_out steps', Ω_out, symMap)
  | .join nid branches Ω_join_poly =>
    let Ω_join_inst := substGSymState gs ntc tyVarsOfReg Ω_join_poly
    (substGJoinBranches? krate opaqueAdts gs ntc tyVarsOfReg nid branches Ω_join_inst).map fun branches' =>
      (.join branches' Ω_join_inst, Ω_join_inst, symMap)
  | .callSymbolic cPoly =>
    (lowerExpandCallStep? krate opaqueAdts gs ntc Ω_cur symMap cPoly validFuel).map fun (cConc, Ω_out, symMap') =>
      (.callSymbolic Ω_cur Ω_out cConc, Ω_out, symMap')
  | .expandMerge group dropDeadShrLoans =>
    (synthExpandCallMerge? krate opaqueAdts Ω_cur group dropDeadShrLoans).map fun (steps, Ω_out) =>
      (.expandMerge Ω_cur Ω_out steps, Ω_out, symMap)

private theorem expCall_lowerPhase_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {tyVarsOfReg : RegionVar → List TypeVarId}
    {pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan} {validFuel : Nat}
    {Ω_cur Ω_next : SymState} {symMap symMap' : ExpandSymMap}
    {ph : ExpandCallMode2PolyPhase} {ph' : ExpandCallMode2ConcretePhase}
    (h : expCall_lowerPhase krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? validFuel
      Ω_cur symMap ph = some (ph', Ω_next, symMap')) :
    ExpandCallMode2PhaseSound krate opaqueAdts gs ntc tyVarsOfReg ph ph' := by
  cases ph with
  | reorg tr Ωp? Ωin? =>
    dsimp only [expCall_lowerPhase] at h
    cases htr : substGReorgTraceState? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? (Ωin?.getD Ω_cur) tr Ωp? with
    | none => rw [htr] at h; cases h
    | some p =>
      rcases p with ⟨tr', Ω_out⟩; rw [htr] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨substGReorgTraceState?_sound htr, substGReorgTraceState?_runReorgTrace? htr⟩
  | stateRel nid Ωp steps Ωin? =>
    dsimp only [expCall_lowerPhase] at h
    cases hsr : substGStateRelTrace? krate opaqueAdts gs ntc tyVarsOfReg nid Ωp steps with
    | none => rw [hsr] at h; cases h
    | some r =>
      rcases r with ⟨steps', nid', Ωe⟩; rw [hsr] at h; dsimp only at h
      cases hrun : runStateRelTrace? krate opaqueAdts (Ωin?.getD Ω_cur) steps' with
      | none => rw [hrun] at h; cases h
      | some Ω_out =>
        rw [hrun] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨runStateRelTrace?_sound hrun, hrun⟩
  | join nid branches Ω_join_poly =>
    dsimp only [expCall_lowerPhase] at h
    cases hjb : substGJoinBranches? krate opaqueAdts gs ntc tyVarsOfReg nid branches (substGSymState gs ntc tyVarsOfReg Ω_join_poly) with
    | none => rw [hjb] at h; cases h
    | some branches' =>
      rw [hjb] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      refine ⟨substGJoinBranches?_sound hjb, ?_⟩
      simp only [substGJoinBranches?, Option.bind_eq_some_iff] at hjb
      rcases hjb with ⟨_, _, hchk⟩; split at hchk <;> cases hchk; assumption
  | callSymbolic cPoly =>
    dsimp only [expCall_lowerPhase] at h
    cases hc : lowerExpandCallStep? krate opaqueAdts gs ntc Ω_cur symMap cPoly validFuel with
    | none => rw [hc] at h; cases h
    | some r =>
      rcases r with ⟨cConc, Ω_out, sm'⟩; rw [hc] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact lowerExpandCallStep?_sound hc
  | expandMerge group dropDeadShrLoans =>
    dsimp only [expCall_lowerPhase] at h
    cases hm : synthExpandCallMerge? krate opaqueAdts Ω_cur group dropDeadShrLoans with
    | none => rw [hm] at h; cases h
    | some r =>
      rcases r with ⟨steps, Ω_out⟩; rw [hm] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; have hs := synthExpandCallMerge?_sound hm; exact ⟨hs.2, hs.1⟩

private def expCall_lowerPhases (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan) (validFuel : Nat) :
    SymState → ExpandSymMap → List ExpandCallMode2PolyPhase →
    Option (List ExpandCallMode2ConcretePhase × SymState × ExpandSymMap)
  | Ω_cur, symMap, [] => some ([], Ω_cur, symMap)
  | Ω_cur, symMap, ph :: rest => do
    let (ph', Ω_next, symMap') ← expCall_lowerPhase krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? validFuel Ω_cur symMap ph
    let (rest', Ω_end, symMapEnd) ← expCall_lowerPhases krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? validFuel Ω_next symMap' rest
    return (ph' :: rest', Ω_end, symMapEnd)

private theorem expCall_lowerPhases_sound (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan) (validFuel : Nat) :
    ∀ (Ω_cur Ω_end : SymState) (symMap symMapEnd : ExpandSymMap)
      (ps : List ExpandCallMode2PolyPhase) (cs : List ExpandCallMode2ConcretePhase),
      expCall_lowerPhases krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? validFuel Ω_cur symMap ps =
        some (cs, Ω_end, symMapEnd) →
      List.Forall₂ (ExpandCallMode2PhaseSound krate opaqueAdts gs ntc tyVarsOfReg) ps cs
  | _, _, _, _, [], cs, h => by
    simp only [expCall_lowerPhases, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact .nil
  | Ω_cur, Ω_end, symMap, symMapEnd, ph :: rest, cs, h => by
    simp only [expCall_lowerPhases, bind, Option.bind_eq_some_iff, pure, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨ph', Ω_next, symMap'⟩, hph, ⟨rest', Ω_e, sm_e⟩, hrest, rfl, rfl, rfl⟩
    exact .cons (expCall_lowerPhase_sound hph)
      (expCall_lowerPhases_sound krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? validFuel Ω_next Ω_e symMap' sm_e rest rest' hrest)

/-- Complete computable Mode-2 expand-mode generic-calling-generic lowerer (`M34`). -/
def lowerExpandCallMode2Cert? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (fdInst : FunDecl) (gs : GenSubst) (ntc : Nat := 0)
    (tyVarsOfReg : RegionVar → List TypeVarId)
    (callerOutlives : List (RegionVar × RegionVar) := [])
    (carrierPairs : List (Nat × TypeVarId) := [])
    (pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan := fun _ _ => none)
    (cert : ExpandCallMode2PolyCert)
    (entryPlan : EntryAlignPlan := { liftParamsToGenSyms := false })
    (exitGroups : List LeafMergeGroup := [])
    (customExitPerms : List (AbsId × List AbsProjEntry) := [])
    (aliasFuel : Nat := 64) (validFuel : Nat := 32) :
    Option ExpandCallMode2LoweredCert :=
  if !checkValidTySubstMulti krate opaqueAdts cert.fdGen.generics callerOutlives gs carrierPairs validFuel then none
  else if !checkSubstGSigIsDag fdInst cert.infoGen.sig gs ntc callerOutlives cert.extraLocalsGen then none
  else
    let sigInst := substGSymFunSig cert.infoGen.sig gs ntc callerOutlives
    match mkInitSymResult? krate fdInst aliasFuel with
    | none => none
    | some initResInst =>
      if initResInst.info.sig.inputs != cert.infoGen.sig.inputs.map (gs.substSymTy ntc) ||
         initResInst.info.sig.output != gs.substSymTy ntc cert.infoGen.sig.output ||
         initResInst.info.sig.outlives != callerOutlives then none
      else match synthAlignEntryToSubstG? krate opaqueAdts gs ntc initResInst cert.paramValsGen entryPlan with
      | none => none
      | some (entryTrace, ΩEntryAligned) =>
        match expCall_expandInitParams krate opaqueAdts gs ntc initResInst.mainAbsIds ΩEntryAligned cert.expandInitParams with
        | none => none
        | some (entryExpandReorg, entryExpandRel, ΩEntryMid, ΩEntryExpanded, initSymMap) =>
          match expCall_lowerPhases krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? validFuel ΩEntryExpanded initSymMap cert.phases with
          | none => none
          | some (loweredPhases, ΩBodyEnd, finalSymMap) =>
            let ΩExitIn := cert.ΩExitStart?.getD ΩBodyEnd
            match synthExitReconcileTrace? krate opaqueAdts initResInst ΩExitIn exitGroups customExitPerms with
            | none => none
            | some (exitTrace, ΩExit) =>
              match checkSubstGFinalSymDag? krate opaqueAdts cert.fdGen.generics callerOutlives gs carrierPairs initResInst ΩExit validFuel with
              | none => none
              | some (ΩFinal, contract) =>
                some {
                  sigInst, initResInst, entryTrace, ΩEntryAligned,
                  entryExpandReorg, ΩEntryMid, entryExpandRel, ΩEntryExpanded,
                  initSymMap, loweredPhases, finalSymMap, ΩBodyEnd,
                  exitTrace, ΩExit, ΩFinal, contract
                }

theorem lowerExpandCallMode2Cert?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fdInst : FunDecl} {gs : GenSubst} {ntc : Nat}
    {tyVarsOfReg : RegionVar → List TypeVarId}
    {callerOutlives : List (RegionVar × RegionVar)}
    {carrierPairs : List (Nat × TypeVarId)}
    {pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan}
    {cert : ExpandCallMode2PolyCert} {entryPlan : EntryAlignPlan}
    {exitGroups : List LeafMergeGroup} {customExitPerms : List (AbsId × List AbsProjEntry)}
    {aliasFuel validFuel : Nat} {out : ExpandCallMode2LoweredCert}
    (h : lowerExpandCallMode2Cert? krate opaqueAdts fdInst gs ntc tyVarsOfReg callerOutlives
      carrierPairs pipeOfOuter? cert entryPlan exitGroups customExitPerms aliasFuel validFuel = some out) :
    ExpandCallMode2LoweredCert.Sound krate opaqueAdts fdInst gs ntc tyVarsOfReg callerOutlives
      carrierPairs cert out aliasFuel := by
  dsimp only [lowerExpandCallMode2Cert?] at h
  cases hv : checkValidTySubstMulti krate opaqueAdts cert.fdGen.generics callerOutlives gs carrierPairs validFuel
  · simp [hv] at h
  · simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hdag : checkSubstGSigIsDag fdInst cert.infoGen.sig gs ntc callerOutlives cert.extraLocalsGen
    · simp [hdag] at h
    · simp only [hdag, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hinit : mkInitSymResult? krate fdInst aliasFuel with
      | none => rw [hinit] at h; cases h
      | some initResInst =>
        rw [hinit] at h; dsimp only at h; split at h
        · cases h
        · cases hentry : synthAlignEntryToSubstG? krate opaqueAdts gs ntc initResInst cert.paramValsGen entryPlan with
          | none => rw [hentry] at h; cases h
          | some pEntry =>
            rcases pEntry with ⟨entryTrace, ΩEntryAligned⟩; rw [hentry] at h; dsimp only at h
            cases hexp : expCall_expandInitParams krate opaqueAdts gs ntc initResInst.mainAbsIds ΩEntryAligned cert.expandInitParams with
            | none => rw [hexp] at h; cases h
            | some pExp =>
              rcases pExp with ⟨entryExpandReorg, entryExpandRel, ΩEntryMid, ΩEntryExpanded, initSymMap⟩
              rw [hexp] at h; dsimp only at h
              cases hphases : expCall_lowerPhases krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? validFuel ΩEntryExpanded initSymMap cert.phases with
              | none => rw [hphases] at h; cases h
              | some pPhases =>
                rcases pPhases with ⟨loweredPhases, ΩBodyEnd, finalSymMap⟩; rw [hphases] at h; dsimp only at h
                cases hexit : synthExitReconcileTrace? krate opaqueAdts initResInst (cert.ΩExitStart?.getD ΩBodyEnd) exitGroups customExitPerms with
                | none => rw [hexit] at h; cases h
                | some pExit =>
                  rcases pExit with ⟨exitTrace, ΩExit⟩; rw [hexit] at h; dsimp only at h
                  cases hfin : checkSubstGFinalSymDag? krate opaqueAdts cert.fdGen.generics callerOutlives gs carrierPairs initResInst ΩExit validFuel with
                  | none => rw [hfin] at h; cases h
                  | some pFin =>
                    rcases pFin with ⟨ΩFinal, contract⟩
                    rw [hfin] at h; simp only [Option.some.injEq] at h; subst h
                    obtain ⟨_, hcanExit, hcanFin, hfinDag⟩ := checkSubstGFinalSymDag?_sound hfin
                    obtain ⟨hdagSig, hwsSig⟩ := checkSubstGSigIsDag_sound hdag
                    obtain ⟨hExpReorg, hExpRel⟩ := expCall_expandInitParams_sound hexp
                    refine ⟨checkValidTySubstMulti_sound hv, rfl, hdagSig, hwsSig,
                      mkInitSymResult?_sound hinit, (synthAlignEntryToSubstG?_sound hentry).2,
                      hExpReorg, hExpRel,
                      expCall_lowerPhases_sound krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? validFuel
                        ΩEntryExpanded ΩBodyEnd initSymMap finalSymMap cert.phases loweredPhases hphases,
                      fun _ hst => hst ▸ (synthExitReconcileTrace?_sound hexit).2, hcanExit, hcanFin, hfinDag⟩

/-! ### 4 Kernel-Checked `private example` Canaries (`by cbv`) -/

section ExpandCallCanaries

private def ecTestCrate : Crate :=
  { crateName := "m34_expand_call_canary", targets := [], typeDecls := #[],
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private abbrev ecU32 : SymTy := .scalar (.Integer (.Unsigned .U32))
private abbrev ecU64 : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev ecU32LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U32))
private abbrev ecU64LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev ecR2 : RegionVar := .free 2
private abbrev ecR3 : RegionVar := .free 3
private abbrev ecR2LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 2, isFree := true }
private abbrev ecR3LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 3, isFree := true }

private abbrev ecApplyTwiceGenFd : FunDecl :=
  { id := 0, itemMeta := { name := "apply_id_twice", shortName := "apply_id_twice" }
    generics := { numTypes := 1 }
    signature := { inputs := [.TypeVar { depth := 0, id := 0 }], output := .TypeVar { depth := 0, id := 0 } } }

private abbrev ecApplyTwiceInfoGen : InferredSigSlots :=
  inferSigSlots { regions := [], inputs := [.typeVar 0], output := .typeVar 0, outlives := [] }

private def ecPolyChainedIdCert : ExpandCallMode2PolyCert :=
  let T : SymTy := .typeVar 0
  let Ω₀Gen : SymState := (SymState.empty.setLocal 0 (.live (.bot T))).setLocal 1 (.live (.sym 10 T))
  let call1 : GenCallPolyStep := { callAbsId := 10, canEnd := true, args := [{ localId := 1, symId := 10, ty := T }], destLocal := 2, retSym := 20, retTy := T }
  let call2 : GenCallPolyStep := { callAbsId := 11, canEnd := true, args := [{ localId := 2, symId := 20, ty := T }], destLocal := 0, retSym := 30, retTy := T }
  { fdGen := ecApplyTwiceGenFd, infoGen := ecApplyTwiceInfoGen, extraLocalsGen := [(2, T)],
    paramValsGen := [.sym 10 T], expandInitParams := [{ localId := 1, polySymId := 10, polyTy := T }],
    Ω₀Gen := Ω₀Gen,
    phases :=
      [ .callSymbolic call1
      , .callSymbolic call2
      , .expandMerge { targetId := 12, groupIds := [10, 11], targetRegs := [] } true
      , .expandMerge { targetId := 2, groupIds := [2, 12], targetRegs := [ecR2] } true ]
    ΩEndGen := Ω₀Gen }

/-- Canary 1: `apply_id_twice<&'2 mut u32>`: chained 2 generic calls, `projCancel` lowers to
    `MergeAbs.mutCancel`, merges back into caller `main_{'2}` (`canEnd = false`), and
    `FinalSymDag` succeeds with 1 backward closure slot `[u32]`. -/
private def ecCanary1Bool : Bool :=
  let T : SymTy := .ref ecR2 ecU32 .Mut
  let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
  let fdInst : FunDecl :=
    let rLLBC : MiniRust.LLBC.Reg.Ty := .Ref ecU32LLBC .Mut ecR2LLBC
    { id := 1, itemMeta := { name := "apply_id_twice_mut_u32", shortName := "apply_id_twice_mut_u32" }
      generics := { numRegions := 3 }, signature := { inputs := [rLLBC], output := rLLBC } }
  match lowerExpandCallMode2Cert? ecTestCrate [] fdInst gs 0 (fun _ => [0]) [] []
      (fun _ _ => none) ecPolyChainedIdCert with
  | none => false
  | some lowered =>
    ((lowered.ΩExit.findAbs? 2 |>.map RegionAbs.canEnd) == some false) &&
    match lowered.contract.backClosures.find? (fun bc => bc.region == ecR2) with
    | some bc => bc.inSlotTys == [ecU32] && bc.outSlotTys == [ecU32]
    | none => false

private example : ecCanary1Bool = true := by cbv

/-- Canary 2: Multi-lifetime tuple `apply_id_twice<(&'2 mut u32, &'3 mut u64)>` (also exercising
    `synthExpandSymBParam?` entry expansion from `.symB`). -/
private def ecCanary2Bool : Bool :=
  let T : SymTy := .tuple [.ref ecR2 ecU32 .Mut, .ref ecR3 ecU64 .Mut]
  let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
  let pairLLBC : MiniRust.LLBC.Reg.Ty :=
    .Adt ⟨0, ⟨[.Ref ecU32LLBC .Mut ecR2LLBC, .Ref ecU64LLBC .Mut ecR3LLBC], [], [], []⟩, some (.Tuple 2)⟩
  let fdInst : FunDecl :=
    { id := 2, itemMeta := { name := "apply_id_twice_mut_pair_2_3", shortName := "apply_id_twice_mut_pair_2_3" }
      generics := { numRegions := 4 }, signature := { inputs := [pairLLBC], output := pairLLBC } }
  let ΩEntrySymB : SymState :=
    (SymState.empty.setLocal 1 (.live (.symB 10 T)))
    |>.pushAbs { id := 2, regions := [ecR2], parents := [], entries := [.projLoans 10 T [ecR2]], canEnd := false }
    |>.pushAbs { id := 3, regions := [ecR3], parents := [], entries := [.projLoans 10 T [ecR3]], canEnd := false }
  let entryOk :=
    match synthExpandSymBParam? ecTestCrate [] [(ecR2, 2), (ecR3, 3)] ΩEntrySymB 1 T with
    | some (_, _, _, Ωe, tr) =>
      (Ωe.getLocal? 1 == some (.live (expandFlatSymVal tr))) &&
      ((Ωe.findAbs? 2 |>.map RegionAbs.canEnd) == some false) &&
      ((Ωe.findAbs? 3 |>.map RegionAbs.canEnd) == some false)
    | none => false
  if !entryOk then false
  else
    let Tpoly : SymTy := .typeVar 0
    let Ω₀Gen : SymState := (SymState.empty.setLocal 0 (.live (.bot Tpoly))).setLocal 1 (.live (.sym 10 Tpoly))
    let call1 : GenCallPolyStep := { callAbsId := 10, canEnd := true, args := [{ localId := 1, symId := 10, ty := Tpoly }], destLocal := 2, retSym := 20, retTy := Tpoly }
    let call2 : GenCallPolyStep := { callAbsId := 12, canEnd := true, args := [{ localId := 2, symId := 20, ty := Tpoly }], destLocal := 0, retSym := 30, retTy := Tpoly }
    let cert2 : ExpandCallMode2PolyCert :=
      { fdGen := ecApplyTwiceGenFd, infoGen := ecApplyTwiceInfoGen, extraLocalsGen := [(2, Tpoly)],
        paramValsGen := [.sym 10 Tpoly], expandInitParams := [{ localId := 1, polySymId := 10, polyTy := Tpoly }],
        Ω₀Gen := Ω₀Gen,
        phases :=
          [ .callSymbolic call1, .callSymbolic call2
          , .expandMerge { targetId := 14, groupIds := [10, 12], targetRegs := [ecR2] } true
          , .expandMerge { targetId := 15, groupIds := [11, 13], targetRegs := [ecR3] } true
          , .expandMerge { targetId := 2, groupIds := [2, 14], targetRegs := [ecR2] } true
          , .expandMerge { targetId := 3, groupIds := [3, 15], targetRegs := [ecR3] } true ]
        ΩEndGen := Ω₀Gen }
    match lowerExpandCallMode2Cert? ecTestCrate [] fdInst gs 0 (fun _ => [0]) [] [] (fun _ _ => none) cert2 with
    | none => false
    | some lowered =>
      ((lowered.ΩExit.findAbs? 2 |>.map RegionAbs.canEnd) == some false) &&
      ((lowered.ΩExit.findAbs? 3 |>.map RegionAbs.canEnd) == some false) &&
      (lowered.contract.backClosures.any fun bc => bc.region == ecR2 && bc.outSlotTys == [ecU32]) &&
      (lowered.contract.backClosures.any fun bc => bc.region == ecR3 && bc.outSlotTys == [ecU64])

private example : ecCanary2Bool = true := by cbv

/-- Canary 3: Repeated-lifetime tuple `apply_id_twice<(&'2 mut u32, &'2 mut u64)>`. -/
private def ecCanary3Bool : Bool :=
  let T : SymTy := .tuple [.ref ecR2 ecU32 .Mut, .ref ecR2 ecU64 .Mut]
  let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
  let pairLLBC : MiniRust.LLBC.Reg.Ty :=
    .Adt ⟨0, ⟨[.Ref ecU32LLBC .Mut ecR2LLBC, .Ref ecU64LLBC .Mut ecR2LLBC], [], [], []⟩, some (.Tuple 2)⟩
  let fdInst : FunDecl :=
    { id := 3, itemMeta := { name := "apply_id_twice_mut_pair_rep", shortName := "apply_id_twice_mut_pair_rep" }
      generics := { numRegions := 3 }, signature := { inputs := [pairLLBC], output := pairLLBC } }
  if combineTupleBackTy [ecR2] T != some (.tuple [ecU32, ecU64]) then false
  else match lowerExpandCallMode2Cert? ecTestCrate [] fdInst gs 0 (fun _ => [0]) [] [] (fun _ _ => none) ecPolyChainedIdCert with
  | none => false
  | some lowered =>
    ((lowered.ΩExit.findAbs? 2 |>.map RegionAbs.canEnd) == some false) &&
    match lowered.contract.backClosures.find? (fun bc => bc.region == ecR2) with
    | some bc => bc.inSlotTys == [ecU32, ecU64] && bc.outSlotTys == [ecU32, ecU64]
    | none => false

private example : ecCanary3Bool = true := by cbv

/-- Canary 4: Shared-reference `apply_id_twice<&'2 u32>` (`isZeroHiTyLinkShape = true`,
    `projCancel` lowers to `MergeAbs.shrCancel` + `absEndSharedLoanDrop`, 0-slot `FinalSymDag`). -/
private def ecCanary4Bool : Bool :=
  let T : SymTy := .ref ecR2 ecU32 .Shared
  let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
  let shrLLBC : MiniRust.LLBC.Reg.Ty := .Ref ecU32LLBC .Shared ecR2LLBC
  let fdInst : FunDecl :=
    { id := 4, itemMeta := { name := "apply_id_twice_shr_u32", shortName := "apply_id_twice_shr_u32" }
      generics := { numRegions := 3 }, signature := { inputs := [shrLLBC], output := shrLLBC } }
  if !isZeroHiTyLinkShape T || combineTupleBackTy [ecR2] T != none then false
  else match lowerExpandCallMode2Cert? ecTestCrate [] fdInst gs 0 (fun _ => [0]) [] [] (fun _ _ => none) ecPolyChainedIdCert with
  | none => false
  | some lowered =>
    ((lowered.ΩExit.findAbs? 2 |>.map RegionAbs.canEnd) == some false) &&
    match lowered.contract.backClosures.find? (fun bc => bc.region == ecR2) with
    | some bc => bc.inSlotTys == [] && bc.outSlotTys == []
    | none => false

private example : ecCanary4Bool = true := by cbv

end ExpandCallCanaries

end ExpandCallLowererAndCanaries

end Gen

end Aeneas.Sym
