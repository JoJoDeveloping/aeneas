import Proofs.Aeneas.Sym.Holes
import Proofs.Aeneas.Sym.InferRemSlots

/-!
# Symbolic State Algebra, Freshness, Storage Operations, & `inferLoanRegion?` BFS (`Aeneas.Sym.State`)

Builds the complete `SymState` algebra over `Holes.lean` and `InferRemSlots.lean` for `Reorg`,
`StateRelAndJoin`, `DagAndSig`, `SemanticsITree`, and `StateWF/BasicWF`:

1. **Whole-State Occurrence Lists & Containment Predicates**:
   - Reuses `loansInVal`, `mutLoansInVal`, `shrLoansInVal`, `mutBorrowsInVal`, `shrBorrowsInVal`,
     `resBorrowsInVal`, `symsInVal`, `symBsInVal`, `loansInAbs`, and `symsInAbs` from `Holes.lean`.
   - Defines `SymState.allLoans`, `allMutLoans`, `allShrLoans`, `allMutBorrows`, `allShrBorrows`,
     `allBorrows`, `allSyms`, `allSymBs`, `allAnonIds`, and `allAbsIds` aggregating across
     `locals`, `anons`, `staticLoans`, and `abs`, together with `contains*` predicates and
     `mem_all*` iff-lemmas.
2. **Freshness Predicates & Computable Fresh ID Generators**:
   - `LoanFresh`, `SymFresh`, `AnonFresh`, `AbsIdFresh` with `Decidable` instances.
   - `freshLoan`, `freshSym`, `freshAnon`, `freshAbsId` (`max + 1`) and `*_isFresh` theorems.
3. **`SymState` Frame Algebra, `RegionAbs` Manipulation, & `StorageLive`/`StorageDead`**:
   - `RegionAbs` updates (`updateAbs`, `updateAbsParents`, `updateAbsCanEnd`, `parentsReachable`),
     `@[simp]` frame lemmas, and freshness-preservation lemmas.
   - `storageLive`, 3-part `storageDead` (`allocAnonAt`/`allocAnon` evacuating `!v.isPlainOrBot`
     to `Ω.anons[u]`, and `killLocal`).
4. **`[AU-2]` Linear `O(|Ω|)` Frontier-Deduplicated `inferLoanRegion?` BFS**:
   - Pre-indexed single-pass `buildLoanRegionIndex` + fuel-bounded `Std.ExtTreeMap`-visited BFS
     over `locals`, `anons`, `staticLoans` (`↦ .erased`), and `abs` (tracing through enclosing
     `.borrowMut`/`.loanShr` contexts, `RegionAbs` regions, and projection links).
5. **Barrier `B0` 3-Function Litmus Canary**:
   - Kernel-checked `private example` tests covering `SymTy.ofLLBCTy?`, `inferSigSlots`, and
     `resolvePlace?` through `SymVal.boxDerefPtr`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
)
open MiniRust.LLBC.Reg

/-! ## Section 1: List Max Helpers & `ExtTreeMap` Bridges -/

section ExtTreeMapHelpers

/-- Maximum natural number in a list (`0` if empty). -/
def listMaxNat : List Nat → Nat
  | [] => 0
  | x :: xs => max x (listMaxNat xs)

theorem le_listMaxNat {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ≤ listMaxNat xs
  | [], h => by cases h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_listMaxNat htl) (Nat.le_max_right _ _)

theorem not_mem_of_listMaxNat_lt {x : Nat} {xs : List Nat} (h : listMaxNat xs < x) : x ∉ xs :=
  fun hm => Nat.not_lt_of_ge (le_listMaxNat hm) h

namespace SymState

theorem getLocal?_eq_some_iff_mem_toList (Ω : SymState) (x : LocalId) (s : LocalSlot) :
    Ω.getLocal? x = some s ↔ (x, s) ∈ Ω.locals.toList := by
  simp [getLocal?, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]

theorem getAnon?_eq_some_iff_mem_toList (Ω : SymState) (u : LLBC.Unnamed) (v : SymVal) :
    Ω.getAnon? u = some v ↔ (u, v) ∈ Ω.anons.toList := by
  simp [getAnon?, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]

theorem getStaticLoan?_eq_some_iff_mem_toList (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) :
    Ω.getStaticLoan? ℓ = some ty ↔ (ℓ, ty) ∈ Ω.staticLoans.toList := by
  simp [getStaticLoan?, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]

end SymState

end ExtTreeMapHelpers

/-! ## Section 2: `SymVal`, `AbsProjEntry`, `RegionAbs`, `LocalSlot`, & `SymState` Occurrences -/

section OccurrenceDefs

/-- All borrow identifiers (`borrowMut`, `borrowShr`, `borrowRes`) occurring in `v`. -/
def borrowsInVal (v : SymVal) : List LLBC.Loan :=
  mutBorrowsInVal v ++ shrBorrowsInVal v ++ resBorrowsInVal v

def mutLoansInAbsEntry : AbsProjEntry → List LLBC.Loan
  | .loanMut ℓ _ => [ℓ]
  | .borrowMut _ v | .loanShr _ v => mutLoansInVal v
  | _ => []

def shrLoansInAbsEntry : AbsProjEntry → List LLBC.Loan
  | .loanShr ℓ s => ℓ :: shrLoansInVal s
  | .borrowMut _ v => shrLoansInVal v
  | _ => []

def mutBorrowsInAbsEntry : AbsProjEntry → List LLBC.Loan
  | .borrowMut ℓ v => ℓ :: mutBorrowsInVal v
  | .loanShr _ s => mutBorrowsInVal s
  | _ => []

def shrBorrowsInAbsEntry : AbsProjEntry → List LLBC.Loan
  | .borrowShr ℓ _ => [ℓ]
  | .borrowMut _ v | .loanShr _ v => shrBorrowsInVal v
  | _ => []

def resBorrowsInAbsEntry : AbsProjEntry → List LLBC.Loan
  | .borrowMut _ v | .loanShr _ v => resBorrowsInVal v
  | _ => []

def borrowsInAbsEntry (e : AbsProjEntry) : List LLBC.Loan :=
  mutBorrowsInAbsEntry e ++ shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e

def symBsInAbsEntry : AbsProjEntry → List SymId
  | .projLoans σ _ _ | .projBorrows σ _ _ | .symProj σ _ _ _ => [σ]
  | .borrowMut _ v | .loanShr _ v => symBsInVal v
  | _ => []

def mutLoansInAbs (A : RegionAbs) : List LLBC.Loan := A.entries.flatMap mutLoansInAbsEntry
def shrLoansInAbs (A : RegionAbs) : List LLBC.Loan := A.entries.flatMap shrLoansInAbsEntry
def mutBorrowsInAbs (A : RegionAbs) : List LLBC.Loan := A.entries.flatMap mutBorrowsInAbsEntry
def shrBorrowsInAbs (A : RegionAbs) : List LLBC.Loan := A.entries.flatMap shrBorrowsInAbsEntry
def resBorrowsInAbs (A : RegionAbs) : List LLBC.Loan := A.entries.flatMap resBorrowsInAbsEntry
def borrowsInAbs (A : RegionAbs) : List LLBC.Loan := A.entries.flatMap borrowsInAbsEntry
def symBsInAbs (A : RegionAbs) : List SymId := A.entries.flatMap symBsInAbsEntry

namespace LocalSlot

def containsLoanMut (ℓ : LLBC.Loan) : LocalSlot → Bool
  | .dead _ => false | .live v => v.containsLoanMut ℓ
def containsLoanShr (ℓ : LLBC.Loan) : LocalSlot → Bool
  | .dead _ => false | .live v => v.containsLoanShr ℓ
def containsBorrowMut (ℓ : LLBC.Loan) : LocalSlot → Bool
  | .dead _ => false | .live v => v.containsBorrowMut ℓ
def containsBorrowShrRes (ℓ : LLBC.Loan) : LocalSlot → Bool
  | .dead _ => false | .live v => v.containsBorrowShrRes ℓ
def containsBorrowRes (ℓ : LLBC.Loan) : LocalSlot → Bool
  | .dead _ => false | .live v => v.containsBorrowRes ℓ

def loans : LocalSlot → List LLBC.Loan | .dead _ => [] | .live v => loansInVal v
def mutLoans : LocalSlot → List LLBC.Loan | .dead _ => [] | .live v => mutLoansInVal v
def shrLoans : LocalSlot → List LLBC.Loan | .dead _ => [] | .live v => shrLoansInVal v
def mutBorrows : LocalSlot → List LLBC.Loan | .dead _ => [] | .live v => mutBorrowsInVal v
def shrBorrows : LocalSlot → List LLBC.Loan | .dead _ => [] | .live v => shrBorrowsInVal v
def borrows : LocalSlot → List LLBC.Loan | .dead _ => [] | .live v => borrowsInVal v
def syms : LocalSlot → List SymId | .dead _ => [] | .live v => symsInVal v
def symBs : LocalSlot → List SymId | .dead _ => [] | .live v => symBsInVal v

end LocalSlot

namespace SymVal

def containsSymB (σ : SymId) : SymVal → Bool
  | .symB σ' _ => σ == σ'
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.containsSymB σ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.containsSymB σ
  | _ => false
termination_by v => sizeOf v

def countBorrowMut (ℓ : LLBC.Loan) : SymVal → Nat
  | .borrowMut ℓ' inner => (if ℓ == ℓ' then 1 else 0) + inner.countBorrowMut ℓ
  | .loanShr _ inner | .box inner => inner.countBorrowMut ℓ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    (fs.attach.map fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.countBorrowMut ℓ).sum
  | _ => 0
termination_by v => sizeOf v

end SymVal

namespace AbsProjEntry

def containsSymB (σ : SymId) : AbsProjEntry → Bool
  | .projLoans σ' _ _ | .projBorrows σ' _ _ | .symProj σ' _ _ _ => σ == σ'
  | .borrowMut _ v | .loanShr _ v => v.containsSymB σ
  | _ => false

def countBorrowMut (ℓ : LLBC.Loan) : AbsProjEntry → Nat
  | .borrowMut ℓ' v => (if ℓ == ℓ' then 1 else 0) + v.countBorrowMut ℓ
  | .loanShr _ s => s.countBorrowMut ℓ
  | _ => 0

end AbsProjEntry

namespace RegionAbs

def containsSymB (σ : SymId) (A : RegionAbs) : Bool := A.entries.any (·.containsSymB σ)
def countBorrowMut (ℓ : LLBC.Loan) (A : RegionAbs) : Nat := (A.entries.map (·.countBorrowMut ℓ)).sum

end RegionAbs

namespace SymState

/-- All loan/borrow identifiers appearing anywhere in `Ω` (across `locals`, `anons`, `staticLoans`, `abs`). -/
def allLoans (Ω : SymState) : List LLBC.Loan :=
  Ω.locals.toList.flatMap (fun (_, s) => s.loans) ++
  Ω.anons.toList.flatMap (fun (_, v) => loansInVal v) ++
  Ω.staticLoans.toList.map Prod.fst ++
  Ω.abs.flatMap loansInAbs

/-- All mutable loan identifiers appearing in `Ω` (across `locals`, `anons`, `abs`). -/
def allMutLoans (Ω : SymState) : List LLBC.Loan :=
  Ω.locals.toList.flatMap (fun (_, s) => s.mutLoans) ++
  Ω.anons.toList.flatMap (fun (_, v) => mutLoansInVal v) ++
  Ω.abs.flatMap mutLoansInAbs

/-- All shared loan identifiers appearing in `Ω` (across `locals`, `anons`, `staticLoans`, `abs`). -/
def allShrLoans (Ω : SymState) : List LLBC.Loan :=
  Ω.locals.toList.flatMap (fun (_, s) => s.shrLoans) ++
  Ω.anons.toList.flatMap (fun (_, v) => shrLoansInVal v) ++
  Ω.staticLoans.toList.map Prod.fst ++
  Ω.abs.flatMap shrLoansInAbs

/-- All mutable borrow identifiers appearing in `Ω` (across `locals`, `anons`, `abs`). -/
def allMutBorrows (Ω : SymState) : List LLBC.Loan :=
  Ω.locals.toList.flatMap (fun (_, s) => s.mutBorrows) ++
  Ω.anons.toList.flatMap (fun (_, v) => mutBorrowsInVal v) ++
  Ω.abs.flatMap mutBorrowsInAbs

/-- All shared borrow identifiers appearing in `Ω` (across `locals`, `anons`, `abs`). -/
def allShrBorrows (Ω : SymState) : List LLBC.Loan :=
  Ω.locals.toList.flatMap (fun (_, s) => s.shrBorrows) ++
  Ω.anons.toList.flatMap (fun (_, v) => shrBorrowsInVal v) ++
  Ω.abs.flatMap shrBorrowsInAbs

/-- All borrow identifiers (`borrowMut`, `borrowShr`, `borrowRes`) appearing in `Ω`. -/
def allBorrows (Ω : SymState) : List LLBC.Loan :=
  Ω.locals.toList.flatMap (fun (_, s) => s.borrows) ++
  Ω.anons.toList.flatMap (fun (_, v) => borrowsInVal v) ++
  Ω.abs.flatMap borrowsInAbs

/-- All symbolic value identifiers (`sym`, `symB`, and abstraction projectors) appearing in `Ω`. -/
def allSyms (Ω : SymState) : List SymId :=
  Ω.locals.toList.flatMap (fun (_, s) => s.syms) ++
  Ω.anons.toList.flatMap (fun (_, v) => symsInVal v) ++
  Ω.abs.flatMap symsInAbs

/-- All borrow-bearing symbolic identifiers (`symB` and abstraction projectors) appearing in `Ω`. -/
def allSymBs (Ω : SymState) : List SymId :=
  Ω.locals.toList.flatMap (fun (_, s) => s.symBs) ++
  Ω.anons.toList.flatMap (fun (_, v) => symBsInVal v) ++
  Ω.abs.flatMap symBsInAbs

/-- All anonymous variable identifiers currently present in `Ω.anons`. -/
def allAnonIds (Ω : SymState) : List LLBC.Unnamed := Ω.anons.toList.map Prod.fst

/-- All region abstraction identifiers currently present in `Ω.abs`. -/
def allAbsIds (Ω : SymState) : List AbsId := Ω.abs.map RegionAbs.id

def containsLoan (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsLoan ℓ = true) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ v.containsLoan ℓ = true) ∨
  (Ω.getStaticLoan? ℓ).isSome ∨
  (∃ A ∈ Ω.abs, A.containsLoan ℓ = true)

def containsLoanMut (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsLoanMut ℓ = true) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ v.containsLoanMut ℓ = true) ∨
  (∃ A ∈ Ω.abs, A.containsLoanMut ℓ = true)

def containsLoanShr (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsLoanShr ℓ = true) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ v.containsLoanShr ℓ = true) ∨
  (Ω.getStaticLoan? ℓ).isSome ∨
  (∃ A ∈ Ω.abs, A.containsLoanShr ℓ = true)

def containsBorrowMut (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsBorrowMut ℓ = true) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ v.containsBorrowMut ℓ = true) ∨
  (∃ A ∈ Ω.abs, A.containsBorrowMut ℓ = true)

def containsBorrowShrRes (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsBorrowShrRes ℓ = true) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ v.containsBorrowShrRes ℓ = true) ∨
  (∃ A ∈ Ω.abs, A.containsBorrowShrRes ℓ = true)

def containsBorrowRes (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsBorrowRes ℓ = true) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ v.containsBorrowRes ℓ = true)

def containsSym (Ω : SymState) (σ : SymId) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsSym σ = true) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ v.containsSym σ = true) ∨
  (∃ A ∈ Ω.abs, A.containsSym σ = true)

def containsSymB (Ω : SymState) (σ : SymId) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsSymB σ = true) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ v.containsSymB σ = true) ∨
  (∃ A ∈ Ω.abs, A.containsSymB σ = true)

def containsAbsId (Ω : SymState) (aid : AbsId) : Prop :=
  ∃ A ∈ Ω.abs, A.id = aid

def UniqueAbsAt (Ω : SymState) (aid : AbsId) : Prop :=
  Ω.abs.countP (fun A => A.id == aid) ≤ 1

instance instDecidableUniqueAbsAt (Ω : SymState) (aid : AbsId) : Decidable (Ω.UniqueAbsAt aid) :=
  inferInstanceAs (Decidable (Ω.abs.countP (fun A => A.id == aid) ≤ 1))

def absCountBorrowMut (Ω : SymState) (ℓ : LLBC.Loan) : Nat :=
  (Ω.abs.map (RegionAbs.countBorrowMut ℓ)).sum

def AtMostOneBorrowMut (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  (∀ x v, Ω.getLocal? x = some (.live v) → v.countBorrowMut ℓ ≤ 1) ∧
  (∀ u v, Ω.getAnon? u = some v → v.countBorrowMut ℓ ≤ 1) ∧
  (∀ x₁ x₂ v₁ v₂, x₁ ≠ x₂ → Ω.getLocal? x₁ = some (.live v₁) →
    Ω.getLocal? x₂ = some (.live v₂) → v₁.containsBorrowMut ℓ = true →
    v₂.containsBorrowMut ℓ = false) ∧
  (∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ → Ω.getAnon? u₁ = some v₁ →
    Ω.getAnon? u₂ = some v₂ → v₁.containsBorrowMut ℓ = true →
    v₂.containsBorrowMut ℓ = false) ∧
  (∀ x u v₁ v₂, Ω.getLocal? x = some (.live v₁) → Ω.getAnon? u = some v₂ →
    v₁.containsBorrowMut ℓ = true → v₂.containsBorrowMut ℓ = false) ∧
  Ω.absCountBorrowMut ℓ ≤ 1 ∧
  ¬ ((∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsBorrowMut ℓ = true) ∧
      1 ≤ Ω.absCountBorrowMut ℓ) ∧
  ¬ ((∃ u v, Ω.getAnon? u = some v ∧ v.containsBorrowMut ℓ = true) ∧
      1 ≤ Ω.absCountBorrowMut ℓ)

def ValidSubstLoan (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  (Ω.containsLoanMut ℓ ∧ Ω.AtMostOneBorrowMut ℓ ∧
    ¬ Ω.containsLoanShr ℓ ∧ ¬ Ω.containsBorrowShrRes ℓ) ∨
  (Ω.containsLoanShr ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ)

end SymState

end OccurrenceDefs

/-! ## Section 3: Occurrence Membership & Soundness Theorems -/

section OccurrenceLemmas

theorem mem_mutLoansInAbsEntry_iff (ℓ : LLBC.Loan) (e : AbsProjEntry) :
    ℓ ∈ mutLoansInAbsEntry e ↔ e.containsLoanMut ℓ = true := by
  cases e with
  | loanMut _ _ => simp only [mutLoansInAbsEntry, AbsProjEntry.containsLoanMut, List.mem_singleton, beq_iff_eq]
  | borrowMut _ _ | loanShr _ _ => simp [mutLoansInAbsEntry, AbsProjEntry.containsLoanMut, mem_mutLoansInVal_iff]
  | _ => simp [mutLoansInAbsEntry, AbsProjEntry.containsLoanMut]

theorem mem_shrLoansInAbsEntry_iff (ℓ : LLBC.Loan) (e : AbsProjEntry) :
    ℓ ∈ shrLoansInAbsEntry e ↔ e.containsLoanShr ℓ = true := by
  cases e with
  | loanShr _ _ =>
    simp only [shrLoansInAbsEntry, AbsProjEntry.containsLoanShr, List.mem_cons, Bool.or_eq_true,
      beq_iff_eq, mem_shrLoansInVal_iff]
  | borrowMut _ _ => simp [shrLoansInAbsEntry, AbsProjEntry.containsLoanShr, mem_shrLoansInVal_iff]
  | _ => simp [shrLoansInAbsEntry, AbsProjEntry.containsLoanShr]

theorem mem_mutBorrowsInAbsEntry_iff (ℓ : LLBC.Loan) (e : AbsProjEntry) :
    ℓ ∈ mutBorrowsInAbsEntry e ↔ e.containsBorrowMut ℓ = true := by
  cases e with
  | borrowMut _ _ =>
    simp only [mutBorrowsInAbsEntry, AbsProjEntry.containsBorrowMut, List.mem_cons, Bool.or_eq_true,
      beq_iff_eq, mem_mutBorrowsInVal_iff]
  | loanShr _ _ => simp [mutBorrowsInAbsEntry, AbsProjEntry.containsBorrowMut, mem_mutBorrowsInVal_iff]
  | _ => simp [mutBorrowsInAbsEntry, AbsProjEntry.containsBorrowMut]

theorem mem_shrOrResBorrowsInAbsEntry_iff (ℓ : LLBC.Loan) (e : AbsProjEntry) :
    (ℓ ∈ shrBorrowsInAbsEntry e ∨ ℓ ∈ resBorrowsInAbsEntry e) ↔ e.containsBorrowShrRes ℓ = true := by
  cases e with
  | borrowShr _ _ =>
    simp only [shrBorrowsInAbsEntry, resBorrowsInAbsEntry, AbsProjEntry.containsBorrowShrRes,
      List.mem_singleton, List.not_mem_nil, or_false, beq_iff_eq]
  | borrowMut _ _ | loanShr _ _ =>
    simp [shrBorrowsInAbsEntry, resBorrowsInAbsEntry, AbsProjEntry.containsBorrowShrRes,
      mem_shrOrResBorrowsInVal_iff]
  | _ => simp [shrBorrowsInAbsEntry, resBorrowsInAbsEntry, AbsProjEntry.containsBorrowShrRes]

theorem mem_symBsInVal_iff (σ : SymId) (v : SymVal) :
    σ ∈ symBsInVal v ↔ v.containsSymB σ = true := by
  induction v using SymVal.ind with
  | symB σ' ty =>
    have hs : symBsInVal (.symB σ' ty) = [σ'] := by
      rw [symBsInVal, collectInVal]
      all_goals try (rintro _ _ ⟨⟩)
      all_goals try (rintro _ ⟨⟩)
    simp [hs, SymVal.containsSymB]
  | borrowMut ℓ inner ih =>
    have hb : symBsInVal (.borrowMut ℓ inner) = symBsInVal inner := by rw [symBsInVal, collectInVal_borrowMut]; rfl
    simp [hb, SymVal.containsSymB, ih]
  | loanShr ℓ snap ih =>
    have hl : symBsInVal (.loanShr ℓ snap) = symBsInVal snap := by rw [symBsInVal, collectInVal_loanShr]; rfl
    simp [hl, SymVal.containsSymB, ih]
  | box inner ih =>
    have hx : symBsInVal (.box inner) = symBsInVal inner := by rw [symBsInVal, collectInVal_box]
    simp [hx, SymVal.containsSymB, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [symBsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array,
      collectInVal_slice, SymVal.containsSymB, List.mem_flatMap, List.any_eq_true,
      List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨f, hf, hm⟩ => ⟨f, hf, (ih f hf).mp hm⟩,
      fun ⟨f, hf, hc⟩ => ⟨f, hf, (ih f hf).mpr hc⟩⟩
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    simp [symBsInVal, collectInVal, SymVal.containsSymB]

theorem mem_symBsInAbsEntry_iff (σ : SymId) (e : AbsProjEntry) :
    σ ∈ symBsInAbsEntry e ↔ e.containsSymB σ = true := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
    simp only [symBsInAbsEntry, AbsProjEntry.containsSymB, List.mem_singleton, beq_iff_eq]
  | borrowMut _ _ | loanShr _ _ => simp [symBsInAbsEntry, AbsProjEntry.containsSymB, mem_symBsInVal_iff]
  | _ => simp [symBsInAbsEntry, AbsProjEntry.containsSymB]

theorem mem_mutLoansInAbs_iff (ℓ : LLBC.Loan) (A : RegionAbs) :
    ℓ ∈ mutLoansInAbs A ↔ A.containsLoanMut ℓ = true := by
  simp only [mutLoansInAbs, RegionAbs.containsLoanMut, List.mem_flatMap, List.any_eq_true,
    mem_mutLoansInAbsEntry_iff]

theorem mem_shrLoansInAbs_iff (ℓ : LLBC.Loan) (A : RegionAbs) :
    ℓ ∈ shrLoansInAbs A ↔ A.containsLoanShr ℓ = true := by
  simp only [shrLoansInAbs, RegionAbs.containsLoanShr, List.mem_flatMap, List.any_eq_true,
    mem_shrLoansInAbsEntry_iff]

theorem mem_mutBorrowsInAbs_iff (ℓ : LLBC.Loan) (A : RegionAbs) :
    ℓ ∈ mutBorrowsInAbs A ↔ A.containsBorrowMut ℓ = true := by
  simp only [mutBorrowsInAbs, RegionAbs.containsBorrowMut, List.mem_flatMap, List.any_eq_true,
    mem_mutBorrowsInAbsEntry_iff]

theorem mem_symBsInAbs_iff (σ : SymId) (A : RegionAbs) :
    σ ∈ symBsInAbs A ↔ A.containsSymB σ = true := by
  simp only [symBsInAbs, RegionAbs.containsSymB, List.mem_flatMap, List.any_eq_true,
    mem_symBsInAbsEntry_iff]

theorem mem_allLoans_iff_containsLoan (Ω : SymState) (ℓ : LLBC.Loan) :
    ℓ ∈ Ω.allLoans ↔ Ω.containsLoan ℓ := by
  simp only [SymState.allLoans, SymState.containsLoan, List.mem_append, List.mem_flatMap,
    List.mem_map, SymState.getLocal?_eq_some_iff_mem_toList,
    SymState.getAnon?_eq_some_iff_mem_toList]
  constructor
  · rintro (((⟨⟨x, s⟩, hmem, hl⟩ | ⟨⟨u, v⟩, hmem, hl⟩) | ⟨⟨ℓ', ty⟩, hmem, rfl⟩) | ⟨A, hA, hl⟩)
    · cases s with
      | dead _ => simp [LocalSlot.loans] at hl
      | live v => exact Or.inl ⟨x, v, hmem, (mem_loansInVal_iff ℓ v).mp hl⟩
    · exact Or.inr (Or.inl ⟨u, v, hmem, (mem_loansInVal_iff ℓ v).mp hl⟩)
    · exact Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr
        ⟨ty, (Ω.getStaticLoan?_eq_some_iff_mem_toList ℓ' ty).mpr hmem⟩)))
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, (mem_loansInAbs_iff ℓ A).mp hl⟩))
  · rintro (⟨x, v, hmem, hc⟩ | ⟨u, v, hmem, hc⟩ | hstat | ⟨A, hA, hc⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨(x, .live v), hmem, (mem_loansInVal_iff ℓ v).mpr hc⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(u, v), hmem, (mem_loansInVal_iff ℓ v).mpr hc⟩))
    · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hstat
      exact Or.inl (Or.inr ⟨(ℓ, ty), (Ω.getStaticLoan?_eq_some_iff_mem_toList ℓ ty).mp hty, rfl⟩)
    · exact Or.inr ⟨A, hA, (mem_loansInAbs_iff ℓ A).mpr hc⟩

theorem mem_allMutLoans_iff_containsLoanMut (Ω : SymState) (ℓ : LLBC.Loan) :
    ℓ ∈ Ω.allMutLoans ↔ Ω.containsLoanMut ℓ := by
  simp only [SymState.allMutLoans, SymState.containsLoanMut, List.mem_append, List.mem_flatMap,
    SymState.getLocal?_eq_some_iff_mem_toList, SymState.getAnon?_eq_some_iff_mem_toList]
  constructor
  · rintro ((⟨⟨x, s⟩, hmem, hl⟩ | ⟨⟨u, v⟩, hmem, hl⟩) | ⟨A, hA, hl⟩)
    · cases s with
      | dead _ => simp [LocalSlot.mutLoans] at hl
      | live v => exact Or.inl ⟨x, v, hmem, (mem_mutLoansInVal_iff ℓ v).mp hl⟩
    · exact Or.inr (Or.inl ⟨u, v, hmem, (mem_mutLoansInVal_iff ℓ v).mp hl⟩)
    · exact Or.inr (Or.inr ⟨A, hA, (mem_mutLoansInAbs_iff ℓ A).mp hl⟩)
  · rintro (⟨x, v, hmem, hc⟩ | ⟨u, v, hmem, hc⟩ | ⟨A, hA, hc⟩)
    · exact Or.inl (Or.inl ⟨(x, .live v), hmem, (mem_mutLoansInVal_iff ℓ v).mpr hc⟩)
    · exact Or.inl (Or.inr ⟨(u, v), hmem, (mem_mutLoansInVal_iff ℓ v).mpr hc⟩)
    · exact Or.inr ⟨A, hA, (mem_mutLoansInAbs_iff ℓ A).mpr hc⟩

theorem mem_allShrLoans_iff_containsLoanShr (Ω : SymState) (ℓ : LLBC.Loan) :
    ℓ ∈ Ω.allShrLoans ↔ Ω.containsLoanShr ℓ := by
  simp only [SymState.allShrLoans, SymState.containsLoanShr, List.mem_append, List.mem_flatMap,
    List.mem_map, SymState.getLocal?_eq_some_iff_mem_toList,
    SymState.getAnon?_eq_some_iff_mem_toList]
  constructor
  · rintro (((⟨⟨x, s⟩, hmem, hl⟩ | ⟨⟨u, v⟩, hmem, hl⟩) | ⟨⟨ℓ', ty⟩, hmem, rfl⟩) | ⟨A, hA, hl⟩)
    · cases s with
      | dead _ => simp [LocalSlot.shrLoans] at hl
      | live v => exact Or.inl ⟨x, v, hmem, (mem_shrLoansInVal_iff ℓ v).mp hl⟩
    · exact Or.inr (Or.inl ⟨u, v, hmem, (mem_shrLoansInVal_iff ℓ v).mp hl⟩)
    · exact Or.inr (Or.inr (Or.inl (Option.isSome_iff_exists.mpr
        ⟨ty, (Ω.getStaticLoan?_eq_some_iff_mem_toList ℓ' ty).mpr hmem⟩)))
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, (mem_shrLoansInAbs_iff ℓ A).mp hl⟩))
  · rintro (⟨x, v, hmem, hc⟩ | ⟨u, v, hmem, hc⟩ | hstat | ⟨A, hA, hc⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨(x, .live v), hmem, (mem_shrLoansInVal_iff ℓ v).mpr hc⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(u, v), hmem, (mem_shrLoansInVal_iff ℓ v).mpr hc⟩))
    · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hstat
      exact Or.inl (Or.inr ⟨(ℓ, ty), (Ω.getStaticLoan?_eq_some_iff_mem_toList ℓ ty).mp hty, rfl⟩)
    · exact Or.inr ⟨A, hA, (mem_shrLoansInAbs_iff ℓ A).mpr hc⟩

theorem mem_allMutBorrows_iff_containsBorrowMut (Ω : SymState) (ℓ : LLBC.Loan) :
    ℓ ∈ Ω.allMutBorrows ↔ Ω.containsBorrowMut ℓ := by
  simp only [SymState.allMutBorrows, SymState.containsBorrowMut, List.mem_append, List.mem_flatMap,
    SymState.getLocal?_eq_some_iff_mem_toList, SymState.getAnon?_eq_some_iff_mem_toList]
  constructor
  · rintro ((⟨⟨x, s⟩, hmem, hl⟩ | ⟨⟨u, v⟩, hmem, hl⟩) | ⟨A, hA, hl⟩)
    · cases s with
      | dead _ => simp [LocalSlot.mutBorrows] at hl
      | live v => exact Or.inl ⟨x, v, hmem, (mem_mutBorrowsInVal_iff ℓ v).mp hl⟩
    · exact Or.inr (Or.inl ⟨u, v, hmem, (mem_mutBorrowsInVal_iff ℓ v).mp hl⟩)
    · exact Or.inr (Or.inr ⟨A, hA, (mem_mutBorrowsInAbs_iff ℓ A).mp hl⟩)
  · rintro (⟨x, v, hmem, hc⟩ | ⟨u, v, hmem, hc⟩ | ⟨A, hA, hc⟩)
    · exact Or.inl (Or.inl ⟨(x, .live v), hmem, (mem_mutBorrowsInVal_iff ℓ v).mpr hc⟩)
    · exact Or.inl (Or.inr ⟨(u, v), hmem, (mem_mutBorrowsInVal_iff ℓ v).mpr hc⟩)
    · exact Or.inr ⟨A, hA, (mem_mutBorrowsInAbs_iff ℓ A).mpr hc⟩

theorem mem_allSyms_iff_containsSym (Ω : SymState) (σ : SymId) :
    σ ∈ Ω.allSyms ↔ Ω.containsSym σ := by
  simp only [SymState.allSyms, SymState.containsSym, List.mem_append, List.mem_flatMap,
    SymState.getLocal?_eq_some_iff_mem_toList, SymState.getAnon?_eq_some_iff_mem_toList]
  constructor
  · rintro ((⟨⟨x, s⟩, hmem, hl⟩ | ⟨⟨u, v⟩, hmem, hl⟩) | ⟨A, hA, hl⟩)
    · cases s with
      | dead _ => simp [LocalSlot.syms] at hl
      | live v => exact Or.inl ⟨x, v, hmem, (mem_symsInVal_iff σ v).mp hl⟩
    · exact Or.inr (Or.inl ⟨u, v, hmem, (mem_symsInVal_iff σ v).mp hl⟩)
    · exact Or.inr (Or.inr ⟨A, hA, (mem_symsInAbs_iff σ A).mp hl⟩)
  · rintro (⟨x, v, hmem, hc⟩ | ⟨u, v, hmem, hc⟩ | ⟨A, hA, hc⟩)
    · exact Or.inl (Or.inl ⟨(x, .live v), hmem, (mem_symsInVal_iff σ v).mpr hc⟩)
    · exact Or.inl (Or.inr ⟨(u, v), hmem, (mem_symsInVal_iff σ v).mpr hc⟩)
    · exact Or.inr ⟨A, hA, (mem_symsInAbs_iff σ A).mpr hc⟩

theorem mem_allSymBs_iff_containsSymB (Ω : SymState) (σ : SymId) :
    σ ∈ Ω.allSymBs ↔ Ω.containsSymB σ := by
  simp only [SymState.allSymBs, SymState.containsSymB, List.mem_append, List.mem_flatMap,
    SymState.getLocal?_eq_some_iff_mem_toList, SymState.getAnon?_eq_some_iff_mem_toList]
  constructor
  · rintro ((⟨⟨x, s⟩, hmem, hl⟩ | ⟨⟨u, v⟩, hmem, hl⟩) | ⟨A, hA, hl⟩)
    · cases s with
      | dead _ => simp [LocalSlot.symBs] at hl
      | live v => exact Or.inl ⟨x, v, hmem, (mem_symBsInVal_iff σ v).mp hl⟩
    · exact Or.inr (Or.inl ⟨u, v, hmem, (mem_symBsInVal_iff σ v).mp hl⟩)
    · exact Or.inr (Or.inr ⟨A, hA, (mem_symBsInAbs_iff σ A).mp hl⟩)
  · rintro (⟨x, v, hmem, hc⟩ | ⟨u, v, hmem, hc⟩ | ⟨A, hA, hc⟩)
    · exact Or.inl (Or.inl ⟨(x, .live v), hmem, (mem_symBsInVal_iff σ v).mpr hc⟩)
    · exact Or.inl (Or.inr ⟨(u, v), hmem, (mem_symBsInVal_iff σ v).mpr hc⟩)
    · exact Or.inr ⟨A, hA, (mem_symBsInAbs_iff σ A).mpr hc⟩

theorem mem_allAnonIds_iff_isSome (Ω : SymState) (u : LLBC.Unnamed) :
    u ∈ Ω.allAnonIds ↔ (Ω.getAnon? u).isSome = true := by
  simp only [SymState.allAnonIds, List.mem_map,
    ← Ω.getAnon?_eq_some_iff_mem_toList, Option.isSome_iff_exists]
  exact ⟨fun ⟨⟨u', v⟩, hv, heq⟩ => ⟨v, heq ▸ hv⟩, fun ⟨v, hv⟩ => ⟨(u, v), hv, rfl⟩⟩

theorem mem_allAbsIds_iff_containsAbsId (Ω : SymState) (aid : AbsId) :
    aid ∈ Ω.allAbsIds ↔ Ω.containsAbsId aid := by
  simp [SymState.allAbsIds, SymState.containsAbsId]

theorem SymVal.containsLoan_of_containsLoanMut {v : SymVal} {ℓ : LLBC.Loan}
    (h : v.containsLoanMut ℓ = true) : v.containsLoan ℓ = true := by
  induction v using SymVal.ind with
  | loanMut _ _ => simpa [SymVal.containsLoan, SymVal.containsLoanMut] using h
  | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [SymVal.containsLoanMut] at h
    simp [SymVal.containsLoan, ih h]
  | box _ ih => simp only [SymVal.containsLoanMut] at h; simp [SymVal.containsLoan, ih h]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    obtain ⟨f, hf, hfc⟩ := h
    exact ⟨f, hf, ih f hf hfc⟩
  | _ => simp [SymVal.containsLoanMut] at h

theorem SymVal.containsLoan_of_containsLoanShr {v : SymVal} {ℓ : LLBC.Loan}
    (h : v.containsLoanShr ℓ = true) : v.containsLoan ℓ = true := by
  induction v using SymVal.ind with
  | loanShr _ _ ih =>
    simp only [SymVal.containsLoanShr, Bool.or_eq_true] at h
    simp only [SymVal.containsLoan, Bool.or_eq_true]
    exact h.imp id ih
  | borrowMut _ _ ih =>
    simp only [SymVal.containsLoanShr] at h
    simp [SymVal.containsLoan, ih h]
  | box _ ih => simp only [SymVal.containsLoanShr] at h; simp [SymVal.containsLoan, ih h]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    obtain ⟨f, hf, hfc⟩ := h
    exact ⟨f, hf, ih f hf hfc⟩
  | _ => simp [SymVal.containsLoanShr] at h

theorem SymVal.containsLoan_of_containsBorrowMut {v : SymVal} {ℓ : LLBC.Loan}
    (h : v.containsBorrowMut ℓ = true) : v.containsLoan ℓ = true := by
  induction v using SymVal.ind with
  | borrowMut _ _ ih =>
    simp only [SymVal.containsBorrowMut, Bool.or_eq_true] at h
    simp only [SymVal.containsLoan, Bool.or_eq_true]
    exact h.imp id ih
  | loanShr _ _ ih =>
    simp only [SymVal.containsBorrowMut] at h
    simp [SymVal.containsLoan, ih h]
  | box _ ih => simp only [SymVal.containsBorrowMut] at h; simp [SymVal.containsLoan, ih h]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    obtain ⟨f, hf, hfc⟩ := h
    exact ⟨f, hf, ih f hf hfc⟩
  | _ => simp [SymVal.containsBorrowMut] at h

theorem SymVal.containsLoan_of_containsBorrowShrRes {v : SymVal} {ℓ : LLBC.Loan}
    (h : v.containsBorrowShrRes ℓ = true) : v.containsLoan ℓ = true := by
  induction v using SymVal.ind with
  | borrowShr _ _ | borrowRes _ _ => simpa [SymVal.containsLoan, SymVal.containsBorrowShrRes] using h
  | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [SymVal.containsBorrowShrRes] at h
    simp [SymVal.containsLoan, ih h]
  | box _ ih => simp only [SymVal.containsBorrowShrRes] at h; simp [SymVal.containsLoan, ih h]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    obtain ⟨f, hf, hfc⟩ := h
    exact ⟨f, hf, ih f hf hfc⟩
  | _ => simp [SymVal.containsBorrowShrRes] at h

theorem SymVal.containsBorrowShrRes_of_containsBorrowRes {v : SymVal} {ℓ : LLBC.Loan}
    (h : v.containsBorrowRes ℓ = true) : v.containsBorrowShrRes ℓ = true := by
  rw [← mem_shrOrResBorrowsInVal_iff]; rw [← mem_resBorrowsInVal_iff] at h; exact Or.inr h

theorem SymState.containsLoan_of_containsLoanMut {Ω : SymState} {ℓ : LLBC.Loan}
    (h : Ω.containsLoanMut ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAm⟩
  · exact Or.inl ⟨x, v, hx, SymVal.containsLoan_of_containsLoanMut hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, SymVal.containsLoan_of_containsLoanMut hv⟩)
  · simp only [RegionAbs.containsLoanMut, List.any_eq_true] at hAm
    obtain ⟨e, he, hce⟩ := hAm
    refine Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
    cases e with
    | loanMut _ _ => exact hce
    | borrowMut _ v | loanShr _ v =>
      simp only [AbsProjEntry.containsLoan, AbsProjEntry.containsLoanMut, Bool.or_eq_true] at hce ⊢
      exact Or.inr (SymVal.containsLoan_of_containsLoanMut hce)
    | _ => simp [AbsProjEntry.containsLoanMut] at hce

theorem SymState.containsLoan_of_containsLoanShr {Ω : SymState} {ℓ : LLBC.Loan}
    (h : Ω.containsLoanShr ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hstat | ⟨A, hA, hAs⟩
  · exact Or.inl ⟨x, v, hx, SymVal.containsLoan_of_containsLoanShr hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, SymVal.containsLoan_of_containsLoanShr hv⟩)
  · exact Or.inr (Or.inr (Or.inl hstat))
  · simp only [RegionAbs.containsLoanShr, List.any_eq_true] at hAs
    obtain ⟨e, he, hce⟩ := hAs
    refine Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
    cases e with
    | loanShr _ v =>
      simp only [AbsProjEntry.containsLoan, AbsProjEntry.containsLoanShr, Bool.or_eq_true] at hce ⊢
      exact hce.imp id SymVal.containsLoan_of_containsLoanShr
    | borrowMut _ v =>
      simp only [AbsProjEntry.containsLoan, AbsProjEntry.containsLoanShr, Bool.or_eq_true] at hce ⊢
      exact Or.inr (SymVal.containsLoan_of_containsLoanShr hce)
    | _ => simp [AbsProjEntry.containsLoanShr] at hce

theorem SymState.containsLoan_of_containsBorrowMut {Ω : SymState} {ℓ : LLBC.Loan}
    (h : Ω.containsBorrowMut ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAb⟩
  · exact Or.inl ⟨x, v, hx, SymVal.containsLoan_of_containsBorrowMut hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, SymVal.containsLoan_of_containsBorrowMut hv⟩)
  · simp only [RegionAbs.containsBorrowMut, List.any_eq_true] at hAb
    obtain ⟨e, he, hce⟩ := hAb
    refine Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
    cases e with
    | borrowMut _ v =>
      simp only [AbsProjEntry.containsLoan, AbsProjEntry.containsBorrowMut, Bool.or_eq_true] at hce ⊢
      exact hce.imp id SymVal.containsLoan_of_containsBorrowMut
    | loanShr _ v =>
      simp only [AbsProjEntry.containsLoan, AbsProjEntry.containsBorrowMut, Bool.or_eq_true] at hce ⊢
      exact Or.inr (SymVal.containsLoan_of_containsBorrowMut hce)
    | _ => simp [AbsProjEntry.containsBorrowMut] at hce

theorem SymState.containsLoan_of_containsBorrowShrRes {Ω : SymState} {ℓ : LLBC.Loan}
    (h : Ω.containsBorrowShrRes ℓ) : Ω.containsLoan ℓ := by
  rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAb⟩
  · exact Or.inl ⟨x, v, hx, SymVal.containsLoan_of_containsBorrowShrRes hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, SymVal.containsLoan_of_containsBorrowShrRes hv⟩)
  · simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at hAb
    obtain ⟨e, he, hce⟩ := hAb
    refine Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩))
    cases e with
    | borrowShr _ _ => exact hce
    | borrowMut _ v | loanShr _ v =>
      simp only [AbsProjEntry.containsLoan, AbsProjEntry.containsBorrowShrRes, Bool.or_eq_true] at hce ⊢
      exact Or.inr (SymVal.containsLoan_of_containsBorrowShrRes hce)
    | _ => simp [AbsProjEntry.containsBorrowShrRes] at hce

theorem SymVal.containsLoan_iff_four (v : SymVal) (ℓ : LLBC.Loan) :
    v.containsLoan ℓ = true ↔
      v.containsLoanMut ℓ = true ∨ v.containsLoanShr ℓ = true ∨
      v.containsBorrowMut ℓ = true ∨ v.containsBorrowShrRes ℓ = true := by
  constructor
  · intro h
    induction v using SymVal.ind with
    | loanMut _ _ => exact Or.inl (by simpa [SymVal.containsLoanMut, SymVal.containsLoan] using h)
    | borrowShr _ _ | borrowRes _ _ =>
      exact Or.inr (Or.inr (Or.inr (by simpa [SymVal.containsBorrowShrRes, SymVal.containsLoan] using h)))
    | borrowMut ℓ' inner ih =>
      simp only [SymVal.containsLoan, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inr (Or.inr (Or.inl (by simp [SymVal.containsBorrowMut, h])))
      · rcases ih h with h1 | h2 | h3 | h4
        · exact Or.inl (by simp [SymVal.containsLoanMut, h1])
        · exact Or.inr (Or.inl (by simp [SymVal.containsLoanShr, h2]))
        · exact Or.inr (Or.inr (Or.inl (by simp [SymVal.containsBorrowMut, h3])))
        · exact Or.inr (Or.inr (Or.inr (by simp [SymVal.containsBorrowShrRes, h4])))
    | loanShr ℓ' snap ih =>
      simp only [SymVal.containsLoan, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inr (Or.inl (by simp [SymVal.containsLoanShr, h]))
      · rcases ih h with h1 | h2 | h3 | h4
        · exact Or.inl (by simp [SymVal.containsLoanMut, h1])
        · exact Or.inr (Or.inl (by simp [SymVal.containsLoanShr, h2]))
        · exact Or.inr (Or.inr (Or.inl (by simp [SymVal.containsBorrowMut, h3])))
        · exact Or.inr (Or.inr (Or.inr (by simp [SymVal.containsBorrowShrRes, h4])))
    | box _ ih =>
      simp only [SymVal.containsLoan] at h
      rcases ih h with h1 | h2 | h3 | h4
      · exact Or.inl (by simp [SymVal.containsLoanMut, h1])
      · exact Or.inr (Or.inl (by simp [SymVal.containsLoanShr, h2]))
      · exact Or.inr (Or.inr (Or.inl (by simp [SymVal.containsBorrowMut, h3])))
      · exact Or.inr (Or.inr (Or.inr (by simp [SymVal.containsBorrowShrRes, h4])))
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
      obtain ⟨f, hf, hfc⟩ := h
      rcases ih f hf hfc with h1 | h2 | h3 | h4
      · exact Or.inl (by simp only [SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, h1⟩)
      · exact Or.inr (Or.inl (by simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, h2⟩))
      · exact Or.inr (Or.inr (Or.inl (by simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, h3⟩)))
      · exact Or.inr (Or.inr (Or.inr (by simp only [SymVal.containsBorrowShrRes, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]; exact ⟨f, hf, h4⟩)))
    | _ => simp [SymVal.containsLoan] at h
  · rintro (h | h | h | h)
    · exact SymVal.containsLoan_of_containsLoanMut h
    · exact SymVal.containsLoan_of_containsLoanShr h
    · exact SymVal.containsLoan_of_containsBorrowMut h
    · exact SymVal.containsLoan_of_containsBorrowShrRes h

theorem SymState.containsLoan_iff_five (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.containsLoan ℓ ↔
      Ω.containsLoanMut ℓ ∨ Ω.containsLoanShr ℓ ∨
      Ω.containsBorrowMut ℓ ∨ Ω.containsBorrowShrRes ℓ := by
  constructor
  · rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hstat | ⟨A, hA, hc⟩)
    · rcases (SymVal.containsLoan_iff_four v ℓ).mp hv with h | h | h | h
      · exact Or.inl (Or.inl ⟨x, v, hx, h⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨x, v, hx, h⟩))
      · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨x, v, hx, h⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, v, hx, h⟩)))
    · rcases (SymVal.containsLoan_iff_four v ℓ).mp hv with h | h | h | h
      · exact Or.inl (Or.inr (Or.inl ⟨u, v, hu, h⟩))
      · exact Or.inr (Or.inl (Or.inr (Or.inl ⟨u, v, hu, h⟩)))
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨u, v, hu, h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, v, hu, h⟩))))
    · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl hstat))))
    · simp only [RegionAbs.containsLoan, List.any_eq_true] at hc
      obtain ⟨e, he, hce⟩ := hc
      cases e with
      | loanMut _ _ => exact Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, hce⟩⟩))
      | borrowShr _ _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, hce⟩⟩))))
      | borrowMut ℓ' v =>
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_true] at hce
        rcases hce with h | h
        · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsBorrowMut, h]⟩⟩))))
        · rcases (SymVal.containsLoan_iff_four v ℓ).mp h with h1 | h2 | h3 | h4
          · exact Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, h1⟩⟩))
          · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, h2⟩⟩))))
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsBorrowMut, h3]⟩⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, h4⟩⟩))))
      | loanShr ℓ' s =>
        simp only [AbsProjEntry.containsLoan, Bool.or_eq_true] at hce
        rcases hce with h | h
        · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoanShr, h]⟩⟩))))
        · rcases (SymVal.containsLoan_iff_four s ℓ).mp h with h1 | h2 | h3 | h4
          · exact Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, h1⟩⟩))
          · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, by simp [AbsProjEntry.containsLoanShr, h2]⟩⟩))))
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, h3⟩⟩))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨_, he, h4⟩⟩))))
      | _ => simp [AbsProjEntry.containsLoan] at hce
  · rintro (h | h | h | h)
    · exact SymState.containsLoan_of_containsLoanMut h
    · exact SymState.containsLoan_of_containsLoanShr h
    · exact SymState.containsLoan_of_containsBorrowMut h
    · exact SymState.containsLoan_of_containsBorrowShrRes h

end OccurrenceLemmas

/-! ## Section 4: Freshness Predicates & Computable Fresh ID Generators -/

section Freshness

namespace SymState

/-- Loan identifier `ℓ` is completely fresh in `Ω` (absent from `locals`, `anons`, `staticLoans`, and `abs`). -/
def LoanFresh (Ω : SymState) (ℓ : LLBC.Loan) : Prop := ¬ Ω.containsLoan ℓ

/-- Symbolic value identifier `σ` is fresh in `Ω` (absent from `locals`, `anons`, and `abs`). -/
def SymFresh (Ω : SymState) (σ : SymId) : Prop := ¬ Ω.containsSym σ

/-- Anonymous variable identifier `u` is fresh in `Ω` (`Ω.getAnon? u = none`). -/
def AnonFresh (Ω : SymState) (u : LLBC.Unnamed) : Prop := Ω.getAnon? u = none

/-- Region abstraction identifier `aid` is fresh in `Ω` (absent from `Ω.abs`). -/
def AbsIdFresh (Ω : SymState) (aid : AbsId) : Prop := ¬ Ω.containsAbsId aid

theorem LoanFresh_iff_not_mem_allLoans (Ω : SymState) (ℓ : LLBC.Loan) : Ω.LoanFresh ℓ ↔ ℓ ∉ Ω.allLoans := by simp [LoanFresh, mem_allLoans_iff_containsLoan]
theorem SymFresh_iff_not_mem_allSyms (Ω : SymState) (σ : SymId) : Ω.SymFresh σ ↔ σ ∉ Ω.allSyms := by simp [SymFresh, mem_allSyms_iff_containsSym]
theorem AnonFresh_iff_not_mem_allAnonIds (Ω : SymState) (u : LLBC.Unnamed) : Ω.AnonFresh u ↔ u ∉ Ω.allAnonIds := by
  simp only [AnonFresh, mem_allAnonIds_iff_isSome]; cases Ω.getAnon? u <;> simp
theorem AbsIdFresh_iff_not_mem_allAbsIds (Ω : SymState) (aid : AbsId) : Ω.AbsIdFresh aid ↔ aid ∉ Ω.allAbsIds := by simp [AbsIdFresh, mem_allAbsIds_iff_containsAbsId]

instance instDecidableLoanFresh (Ω : SymState) (ℓ : LLBC.Loan) : Decidable (Ω.LoanFresh ℓ) := decidable_of_iff (ℓ ∉ Ω.allLoans) (LoanFresh_iff_not_mem_allLoans Ω ℓ).symm
instance instDecidableSymFresh (Ω : SymState) (σ : SymId) : Decidable (Ω.SymFresh σ) := decidable_of_iff (σ ∉ Ω.allSyms) (SymFresh_iff_not_mem_allSyms Ω σ).symm
instance instDecidableAnonFresh (Ω : SymState) (u : LLBC.Unnamed) : Decidable (Ω.AnonFresh u) := inferInstanceAs (Decidable (Ω.getAnon? u = none))
instance instDecidableAbsIdFresh (Ω : SymState) (aid : AbsId) : Decidable (Ω.AbsIdFresh aid) := decidable_of_iff (aid ∉ Ω.allAbsIds) (AbsIdFresh_iff_not_mem_allAbsIds Ω aid).symm

/-- Computable fresh loan ID generator (`max(Ω.allLoans) + 1`). -/
def freshLoan (Ω : SymState) : LLBC.Loan := listMaxNat Ω.allLoans + 1
/-- Computable fresh symbolic value ID generator (`max(Ω.allSyms) + 1`). -/
def freshSym (Ω : SymState) : SymId := listMaxNat Ω.allSyms + 1
/-- Computable fresh anonymous variable ID generator (`max(Ω.allAnonIds) + 1`). -/
def freshAnon (Ω : SymState) : LLBC.Unnamed := listMaxNat Ω.allAnonIds + 1
/-- Computable fresh region abstraction ID generator (`max(Ω.allAbsIds) + 1`). -/
def freshAbsId (Ω : SymState) : AbsId := listMaxNat Ω.allAbsIds + 1

theorem freshLoan_isFresh (Ω : SymState) : Ω.LoanFresh Ω.freshLoan := (LoanFresh_iff_not_mem_allLoans Ω Ω.freshLoan).mpr (not_mem_of_listMaxNat_lt (Nat.lt_succ_self _))
theorem freshSym_isFresh (Ω : SymState) : Ω.SymFresh Ω.freshSym := (SymFresh_iff_not_mem_allSyms Ω Ω.freshSym).mpr (not_mem_of_listMaxNat_lt (Nat.lt_succ_self _))
theorem freshSym_gt_allSyms (Ω : SymState) : ∀ s ∈ Ω.allSyms, s < Ω.freshSym :=
  fun _ hs => Nat.lt_succ_of_le (le_listMaxNat hs)
theorem allSyms_lt_of_all {Ω : SymState} {σ : SymId}
    (h : Ω.allSyms.all (fun s => Nat.blt s σ) = true) : ∀ s ∈ Ω.allSyms, s < σ :=
  fun s hs => Nat.blt_eq.mp (List.all_eq_true.mp h s hs)
theorem freshAnon_isFresh (Ω : SymState) : Ω.AnonFresh Ω.freshAnon := (AnonFresh_iff_not_mem_allAnonIds Ω Ω.freshAnon).mpr (not_mem_of_listMaxNat_lt (Nat.lt_succ_self _))
theorem freshAbsId_isFresh (Ω : SymState) : Ω.AbsIdFresh Ω.freshAbsId := (AbsIdFresh_iff_not_mem_allAbsIds Ω Ω.freshAbsId).mpr (not_mem_of_listMaxNat_lt (Nat.lt_succ_self _))

theorem LoanFresh.not_containsLoanMut {Ω : SymState} {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) : ¬ Ω.containsLoanMut ℓ := fun h => hf (containsLoan_of_containsLoanMut h)
theorem LoanFresh.not_containsLoanShr {Ω : SymState} {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) : ¬ Ω.containsLoanShr ℓ := fun h => hf (containsLoan_of_containsLoanShr h)
theorem LoanFresh.not_containsBorrowMut {Ω : SymState} {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) : ¬ Ω.containsBorrowMut ℓ := fun h => hf (containsLoan_of_containsBorrowMut h)
theorem LoanFresh.not_containsBorrowShrRes {Ω : SymState} {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) : ¬ Ω.containsBorrowShrRes ℓ := fun h => hf (containsLoan_of_containsBorrowShrRes h)

theorem LoanFresh.getStaticLoan?_eq_none {Ω : SymState} {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) :
    Ω.getStaticLoan? ℓ = none := by
  cases hg : Ω.getStaticLoan? ℓ with | none => rfl | some ty => exact False.elim (hf (Or.inr (Or.inr (Or.inl (by simp [hg])))))

end SymState

end Freshness

/-! ## Section 5: `SymState` Frame Algebra, `RegionAbs` Helpers, & `StorageLive`/`StorageDead` -/

section StateAlgebra

namespace RegionAbs

def withEntries (entries' : List AbsProjEntry) (A : RegionAbs) : RegionAbs := { A with entries := entries' }
def withParents (parents' : List AbsId) (A : RegionAbs) : RegionAbs := { A with parents := parents' }
def withRegions (regions' : List RegionVar) (A : RegionAbs) : RegionAbs := { A with regions := regions' }
def withCanEnd (b : Bool) (A : RegionAbs) : RegionAbs := { A with canEnd := b }

@[simp] theorem withEntries_id (es : List AbsProjEntry) (A : RegionAbs) : (A.withEntries es).id = A.id := rfl
@[simp] theorem withEntries_regions (es : List AbsProjEntry) (A : RegionAbs) : (A.withEntries es).regions = A.regions := rfl
@[simp] theorem withEntries_parents (es : List AbsProjEntry) (A : RegionAbs) : (A.withEntries es).parents = A.parents := rfl
@[simp] theorem withEntries_entries (es : List AbsProjEntry) (A : RegionAbs) : (A.withEntries es).entries = es := rfl
@[simp] theorem withEntries_canEnd (es : List AbsProjEntry) (A : RegionAbs) : (A.withEntries es).canEnd = A.canEnd := rfl

@[simp] theorem withParents_id (ps : List AbsId) (A : RegionAbs) : (A.withParents ps).id = A.id := rfl
@[simp] theorem withParents_regions (ps : List AbsId) (A : RegionAbs) : (A.withParents ps).regions = A.regions := rfl
@[simp] theorem withParents_parents (ps : List AbsId) (A : RegionAbs) : (A.withParents ps).parents = ps := rfl
@[simp] theorem withParents_entries (ps : List AbsId) (A : RegionAbs) : (A.withParents ps).entries = A.entries := rfl
@[simp] theorem withParents_canEnd (ps : List AbsId) (A : RegionAbs) : (A.withParents ps).canEnd = A.canEnd := rfl

@[simp] theorem withCanEnd_id (b : Bool) (A : RegionAbs) : (A.withCanEnd b).id = A.id := rfl
@[simp] theorem withCanEnd_regions (b : Bool) (A : RegionAbs) : (A.withCanEnd b).regions = A.regions := rfl
@[simp] theorem withCanEnd_parents (b : Bool) (A : RegionAbs) : (A.withCanEnd b).parents = A.parents := rfl
@[simp] theorem withCanEnd_entries (b : Bool) (A : RegionAbs) : (A.withCanEnd b).entries = A.entries := rfl
@[simp] theorem withCanEnd_canEnd (b : Bool) (A : RegionAbs) : (A.withCanEnd b).canEnd = b := rfl

@[simp] theorem substLoan_id (ℓ_new ℓ_old : LLBC.Loan) (A : RegionAbs) : (A.substLoan ℓ_new ℓ_old).id = A.id := rfl
@[simp] theorem substSym_id (σ : SymId) (w : SymVal) (A : RegionAbs) : (A.substSym σ w).id = A.id := rfl
@[simp] theorem substSymB_id (σ_new σ_old : SymId) (A : RegionAbs) : (A.substSymB σ_new σ_old).id = A.id := rfl

theorem hasNoLoans_iff (A : RegionAbs) :
    A.hasNoLoans = true ↔ ∀ e ∈ A.entries, e.isActiveLoan = false := by
  simp [RegionAbs.hasNoLoans]

theorem canEndNow_iff (A : RegionAbs) :
    A.canEndNow = true ↔ A.canEnd = true ∧ A.hasNoLoans = true ∧ A.parents = [] := by
  simp [RegionAbs.canEndNow, and_assoc]

end RegionAbs

namespace SymState

/-- Transform abstraction `aid` in `Ω.abs` using `f`. -/
def updateAbs (Ω : SymState) (aid : AbsId) (f : RegionAbs → RegionAbs) : SymState :=
  { Ω with abs := Ω.abs.map fun A => if A.id == aid then f A else A }

/-- Update `parents` of abstraction `aid` in `Ω.abs`. -/
def updateAbsParents (Ω : SymState) (aid : AbsId) (parents' : List AbsId) : SymState :=
  Ω.updateAbs aid (RegionAbs.withParents parents')

/-- Update `canEnd` of abstraction `aid` in `Ω.abs`. -/
def updateAbsCanEnd (Ω : SymState) (aid : AbsId) (b : Bool) : SymState :=
  Ω.updateAbs aid (RegionAbs.withCanEnd b)

/-- Fuel-bounded reachability along `RegionAbs.parents` edges in `abs`. -/
def parentsReachableAux (abs : List RegionAbs) : Nat → AbsId → AbsId → Bool
  | 0, _, _ => false
  | fuel + 1, src, dst =>
    match abs.find? (fun A => A.id == src) with
    | some A => A.parents.contains dst || A.parents.any (fun p => parentsReachableAux abs fuel p dst)
    | none => false

/-- Whether `dst` is reachable from `src` along one or more `RegionAbs.parents` edges in `Ω.abs`. -/
def parentsReachable (Ω : SymState) (src dst : AbsId) : Bool :=
  parentsReachableAux Ω.abs Ω.abs.length src dst

/-! ### `@[simp]` Frame Lemmas for `getLocal?`, `getAnon?`, `getStaticLoan?`, `findAbs?` -/

@[simp] theorem getLocal?_eraseLocal_self (Ω : SymState) (x : LocalId) : (Ω.eraseLocal x).getLocal? x = none := by simp [getLocal?, eraseLocal]
@[simp] theorem getLocal?_eraseLocal_ne (Ω : SymState) {x y : LocalId} (hne : x ≠ y) : (Ω.eraseLocal x).getLocal? y = Ω.getLocal? y := by simp [getLocal?, eraseLocal, Std.ExtTreeMap.getElem?_erase, hne]
@[simp] theorem getAnon?_eraseAnon_self (Ω : SymState) (u : LLBC.Unnamed) : (Ω.eraseAnon u).getAnon? u = none := by simp [getAnon?, eraseAnon]
@[simp] theorem getAnon?_eraseAnon_ne (Ω : SymState) {u u' : LLBC.Unnamed} (hne : u ≠ u') : (Ω.eraseAnon u).getAnon? u' = Ω.getAnon? u' := by simp [getAnon?, eraseAnon, Std.ExtTreeMap.getElem?_erase, hne]
@[simp] theorem getStaticLoan?_setStaticLoan_self (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) : (Ω.setStaticLoan ℓ ty).getStaticLoan? ℓ = some ty := by simp [getStaticLoan?, setStaticLoan]
@[simp] theorem getStaticLoan?_setStaticLoan_ne (Ω : SymState) {ℓ ℓ' : LLBC.Loan} (ty : SymTy) (hne : ℓ ≠ ℓ') : (Ω.setStaticLoan ℓ ty).getStaticLoan? ℓ' = Ω.getStaticLoan? ℓ' := by simp [getStaticLoan?, setStaticLoan, Std.ExtTreeMap.getElem?_insert, hne]

@[simp] theorem getLocal?_setAnon (Ω : SymState) (u : LLBC.Unnamed) (v : SymVal) (x : LocalId) : (Ω.setAnon u v).getLocal? x = Ω.getLocal? x := rfl
@[simp] theorem getLocal?_eraseAnon (Ω : SymState) (u : LLBC.Unnamed) (x : LocalId) : (Ω.eraseAnon u).getLocal? x = Ω.getLocal? x := rfl
@[simp] theorem getLocal?_setStaticLoan (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) (x : LocalId) : (Ω.setStaticLoan ℓ ty).getLocal? x = Ω.getLocal? x := rfl
@[simp] theorem getLocal?_pushAbs (Ω : SymState) (A : RegionAbs) (x : LocalId) : (Ω.pushAbs A).getLocal? x = Ω.getLocal? x := rfl
@[simp] theorem getLocal?_pushAbsList (Ω : SymState) (As : List RegionAbs) (x : LocalId) : (Ω.pushAbsList As).getLocal? x = Ω.getLocal? x := rfl
@[simp] theorem getLocal?_removeAbs (Ω : SymState) (aid : AbsId) (x : LocalId) : (Ω.removeAbs aid).getLocal? x = Ω.getLocal? x := rfl
@[simp] theorem getLocal?_updateAbs (Ω : SymState) (aid : AbsId) (f : RegionAbs → RegionAbs) (x : LocalId) : (Ω.updateAbs aid f).getLocal? x = Ω.getLocal? x := rfl
@[simp] theorem getLocal?_updateAbsEntries (Ω : SymState) (aid : AbsId) (es : List AbsProjEntry) (x : LocalId) : (Ω.updateAbsEntries aid es).getLocal? x = Ω.getLocal? x := rfl
@[simp] theorem getLocal?_removeParentAll (Ω : SymState) (aid : AbsId) (x : LocalId) : (Ω.removeParentAll aid).getLocal? x = Ω.getLocal? x := rfl
@[simp] theorem getLocal?_rewriteParentAll (Ω : SymState) (a_new a_old : AbsId) (x : LocalId) : (Ω.rewriteParentAll a_new a_old).getLocal? x = Ω.getLocal? x := rfl

@[simp] theorem getAnon?_setLocal (Ω : SymState) (x : LocalId) (s : LocalSlot) (u : LLBC.Unnamed) : (Ω.setLocal x s).getAnon? u = Ω.getAnon? u := rfl
@[simp] theorem getAnon?_eraseLocal (Ω : SymState) (x : LocalId) (u : LLBC.Unnamed) : (Ω.eraseLocal x).getAnon? u = Ω.getAnon? u := rfl
@[simp] theorem getAnon?_setStaticLoan (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) (u : LLBC.Unnamed) : (Ω.setStaticLoan ℓ ty).getAnon? u = Ω.getAnon? u := rfl
@[simp] theorem getAnon?_pushAbs (Ω : SymState) (A : RegionAbs) (u : LLBC.Unnamed) : (Ω.pushAbs A).getAnon? u = Ω.getAnon? u := rfl
@[simp] theorem getAnon?_pushAbsList (Ω : SymState) (As : List RegionAbs) (u : LLBC.Unnamed) : (Ω.pushAbsList As).getAnon? u = Ω.getAnon? u := rfl
@[simp] theorem getAnon?_removeAbs (Ω : SymState) (aid : AbsId) (u : LLBC.Unnamed) : (Ω.removeAbs aid).getAnon? u = Ω.getAnon? u := rfl
@[simp] theorem getAnon?_updateAbs (Ω : SymState) (aid : AbsId) (f : RegionAbs → RegionAbs) (u : LLBC.Unnamed) : (Ω.updateAbs aid f).getAnon? u = Ω.getAnon? u := rfl
@[simp] theorem getAnon?_updateAbsEntries (Ω : SymState) (aid : AbsId) (es : List AbsProjEntry) (u : LLBC.Unnamed) : (Ω.updateAbsEntries aid es).getAnon? u = Ω.getAnon? u := rfl
@[simp] theorem getAnon?_removeParentAll (Ω : SymState) (aid : AbsId) (u : LLBC.Unnamed) : (Ω.removeParentAll aid).getAnon? u = Ω.getAnon? u := rfl
@[simp] theorem getAnon?_rewriteParentAll (Ω : SymState) (a_new a_old : AbsId) (u : LLBC.Unnamed) : (Ω.rewriteParentAll a_new a_old).getAnon? u = Ω.getAnon? u := rfl

@[simp] theorem getStaticLoan?_setLocal (Ω : SymState) (x : LocalId) (s : LocalSlot) (ℓ : LLBC.Loan) : (Ω.setLocal x s).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
@[simp] theorem getStaticLoan?_eraseLocal (Ω : SymState) (x : LocalId) (ℓ : LLBC.Loan) : (Ω.eraseLocal x).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
@[simp] theorem getStaticLoan?_setAnon (Ω : SymState) (u : LLBC.Unnamed) (v : SymVal) (ℓ : LLBC.Loan) : (Ω.setAnon u v).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
@[simp] theorem getStaticLoan?_eraseAnon (Ω : SymState) (u : LLBC.Unnamed) (ℓ : LLBC.Loan) : (Ω.eraseAnon u).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
@[simp] theorem getStaticLoan?_pushAbs (Ω : SymState) (A : RegionAbs) (ℓ : LLBC.Loan) : (Ω.pushAbs A).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
@[simp] theorem getStaticLoan?_pushAbsList (Ω : SymState) (As : List RegionAbs) (ℓ : LLBC.Loan) : (Ω.pushAbsList As).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
@[simp] theorem getStaticLoan?_removeAbs (Ω : SymState) (aid : AbsId) (ℓ : LLBC.Loan) : (Ω.removeAbs aid).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
@[simp] theorem getStaticLoan?_updateAbs (Ω : SymState) (aid : AbsId) (f : RegionAbs → RegionAbs) (ℓ : LLBC.Loan) : (Ω.updateAbs aid f).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
@[simp] theorem getStaticLoan?_updateAbsEntries (Ω : SymState) (aid : AbsId) (es : List AbsProjEntry) (ℓ : LLBC.Loan) : (Ω.updateAbsEntries aid es).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
@[simp] theorem getStaticLoan?_removeParentAll (Ω : SymState) (aid : AbsId) (ℓ : LLBC.Loan) : (Ω.removeParentAll aid).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
@[simp] theorem getStaticLoan?_rewriteParentAll (Ω : SymState) (a_new a_old : AbsId) (ℓ : LLBC.Loan) : (Ω.rewriteParentAll a_new a_old).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl

@[simp] theorem findAbs?_empty (aid : AbsId) : empty.findAbs? aid = none := rfl
@[simp] theorem findAbs?_setLocal (Ω : SymState) (x : LocalId) (s : LocalSlot) (aid : AbsId) : (Ω.setLocal x s).findAbs? aid = Ω.findAbs? aid := rfl
@[simp] theorem findAbs?_eraseLocal (Ω : SymState) (x : LocalId) (aid : AbsId) : (Ω.eraseLocal x).findAbs? aid = Ω.findAbs? aid := rfl
@[simp] theorem findAbs?_setAnon (Ω : SymState) (u : LLBC.Unnamed) (v : SymVal) (aid : AbsId) : (Ω.setAnon u v).findAbs? aid = Ω.findAbs? aid := rfl
@[simp] theorem findAbs?_eraseAnon (Ω : SymState) (u : LLBC.Unnamed) (aid : AbsId) : (Ω.eraseAnon u).findAbs? aid = Ω.findAbs? aid := rfl
@[simp] theorem findAbs?_setStaticLoan (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) (aid : AbsId) : (Ω.setStaticLoan ℓ ty).findAbs? aid = Ω.findAbs? aid := rfl

@[simp] theorem substLoan_getLocal? (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan) (x : LocalId) : (Ω.substLoan ℓ_new ℓ_old).getLocal? x = (Ω.getLocal? x).map (LocalSlot.substLoan ℓ_new ℓ_old) := by simp [getLocal?, substLoan, Std.ExtTreeMap.getElem?_map]
@[simp] theorem substLoan_getAnon? (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan) (u : LLBC.Unnamed) : (Ω.substLoan ℓ_new ℓ_old).getAnon? u = (Ω.getAnon? u).map (SymVal.substLoan ℓ_new ℓ_old) := by simp [getAnon?, substLoan, Std.ExtTreeMap.getElem?_map]
@[simp] theorem substLoan_getStaticLoan? (Ω : SymState) (ℓ_new ℓ_old ℓ : LLBC.Loan) : (Ω.substLoan ℓ_new ℓ_old).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
@[simp] theorem substSym_getLocal? (Ω : SymState) (σ : SymId) (w : SymVal) (x : LocalId) : (Ω.substSym σ w).getLocal? x = (Ω.getLocal? x).map (LocalSlot.substSym σ w) := by simp [getLocal?, substSym, Std.ExtTreeMap.getElem?_map]
@[simp] theorem substSym_getStaticLoan? (Ω : SymState) (σ : SymId) (w : SymVal) (ℓ : LLBC.Loan) : (Ω.substSym σ w).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
@[simp] theorem substSymB_getLocal? (Ω : SymState) (σ_new σ_old : SymId) (x : LocalId) : (Ω.substSymB σ_new σ_old).getLocal? x = (Ω.getLocal? x).map (LocalSlot.substSymB σ_new σ_old) := by simp [getLocal?, substSymB, Std.ExtTreeMap.getElem?_map]
@[simp] theorem substSymB_getAnon? (Ω : SymState) (σ_new σ_old : SymId) (u : LLBC.Unnamed) : (Ω.substSymB σ_new σ_old).getAnon? u = (Ω.getAnon? u).map (SymVal.substSymB σ_new σ_old) := by simp [getAnon?, substSymB, Std.ExtTreeMap.getElem?_map]
@[simp] theorem substSymB_getStaticLoan? (Ω : SymState) (σ_new σ_old : SymId) (ℓ : LLBC.Loan) : (Ω.substSymB σ_new σ_old).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl

theorem findAbs?_pushAbs_self {Ω : SymState} {A : RegionAbs} (hf : Ω.AbsIdFresh A.id) :
    (Ω.pushAbs A).findAbs? A.id = some A := by
  rcases Ω with ⟨locals, anons, staticLoans, abs⟩
  simp only [pushAbs, findAbs?, List.find?_append]
  have hnone : abs.find? (fun B => B.id == A.id) = none := by
    apply List.find?_eq_none.mpr
    intro B hB
    simp only [beq_iff_eq]
    intro heq
    exact hf ⟨B, hB, heq⟩
  simp [hnone]

theorem findAbs?_pushAbs_ne (Ω : SymState) (A : RegionAbs) {aid : AbsId} (hne : aid ≠ A.id) :
    (Ω.pushAbs A).findAbs? aid = Ω.findAbs? aid := by
  rcases Ω with ⟨locals, anons, staticLoans, abs⟩
  simp only [pushAbs, findAbs?, List.find?_append]
  cases h : abs.find? (fun B => B.id == aid)
  · simp [Ne.symm hne]
  · simp

theorem findAbs?_removeAbs_ne (Ω : SymState) {aid₁ aid₂ : AbsId} (hne : aid₁ ≠ aid₂) :
    (Ω.removeAbs aid₂).findAbs? aid₁ = Ω.findAbs? aid₁ := by
  rcases Ω with ⟨locals, anons, staticLoans, abs⟩
  simp only [removeAbs, findAbs?]
  induction abs with
  | nil => rfl
  | cons B Bs ih =>
    simp only [List.filter_cons, List.find?_cons]
    by_cases h₁ : B.id == aid₁
    · have hEq : B.id = aid₁ := eq_of_beq h₁
      have h₂ : (B.id != aid₂) = true := by simp [bne_iff_ne, hEq, hne]
      simp [h₁, h₂]
    · by_cases h₂ : B.id != aid₂ <;> simp [h₁, h₂, ih]

theorem findAbs?_removeAbs_self (Ω : SymState) (aid : AbsId) :
    (Ω.removeAbs aid).findAbs? aid = none := by
  rcases Ω with ⟨locals, anons, staticLoans, abs⟩
  simp only [removeAbs, findAbs?]
  apply List.find?_eq_none.mpr
  intro B hB
  have hb := (List.mem_filter.mp hB).2
  simpa using hb

theorem findAbs?_updateAbs_ne (Ω : SymState) {aid aid' : AbsId} (hne : aid' ≠ aid)
    {f : RegionAbs → RegionAbs} (hf : ∀ A ∈ Ω.abs, (f A).id = A.id) :
    (Ω.updateAbs aid f).findAbs? aid' = Ω.findAbs? aid' := by
  rcases Ω with ⟨locals, anons, staticLoans, abs⟩
  simp only [updateAbs, findAbs?]
  induction abs with
  | nil => rfl
  | cons B Bs ih =>
    have hf' : ∀ A ∈ Bs, (f A).id = A.id := fun A hA => hf A (.tail _ hA)
    simp only [List.map_cons, List.find?_cons]
    cases h : B.id == aid
    · simp only [Bool.false_eq_true, ↓reduceIte, ih hf']
    · have hEq : B.id = aid := eq_of_beq h
      have hid : (f B).id = aid := (hf B (.head _)).trans hEq
      have h' : (B.id == aid') = false := beq_false_of_ne (hEq ▸ Ne.symm hne)
      have hfB : ((f B).id == aid') = false := beq_false_of_ne (hid ▸ Ne.symm hne)
      simp only [↓reduceIte, hfB, h', ih hf']

theorem findAbs?_updateAbs_self {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) {f : RegionAbs → RegionAbs} (hf : (f A).id = A.id) :
    (Ω.updateAbs aid f).findAbs? aid = some (f A) := by
  rcases Ω with ⟨locals, anons, staticLoans, abs⟩
  simp only [findAbs?, updateAbs] at hA ⊢
  induction abs with
  | nil => simp at hA
  | cons B Bs ih =>
    simp only [List.find?_cons, List.map_cons] at hA ⊢
    cases h : B.id == aid
    · simp only [h, Bool.false_eq_true, ↓reduceIte] at hA ⊢
      exact ih hA
    · simp only [h, ↓reduceIte, Option.some.injEq] at hA ⊢
      subst hA
      simp [hf, h]

theorem updateAbsEntries_eq_updateAbs (Ω : SymState) (aid : AbsId) (es : List AbsProjEntry) :
    Ω.updateAbsEntries aid es = Ω.updateAbs aid (RegionAbs.withEntries es) := rfl

theorem findAbs?_updateAbsEntries_self {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A) (es : List AbsProjEntry) :
    (Ω.updateAbsEntries aid es).findAbs? aid = some { A with entries := es } :=
  findAbs?_updateAbs_self hA rfl

theorem findAbs?_updateAbsEntries_ne (Ω : SymState) {aid aid' : AbsId} (hne : aid' ≠ aid)
    (es : List AbsProjEntry) :
    (Ω.updateAbsEntries aid es).findAbs? aid' = Ω.findAbs? aid' :=
  findAbs?_updateAbs_ne Ω hne (fun _ _ => rfl)

theorem findAbs?_removeParentAll (Ω : SymState) (aid a : AbsId) :
    (Ω.removeParentAll aid).findAbs? a = (Ω.findAbs? a).map (RegionAbs.removeParent aid) := by
  simp [removeParentAll, findAbs?, List.find?_map, Function.comp_def]

theorem findAbs?_rewriteParentAll (Ω : SymState) (a_new a_old a : AbsId) :
    (Ω.rewriteParentAll a_new a_old).findAbs? a =
      (Ω.findAbs? a).map (RegionAbs.rewriteParent a_new a_old) := by
  simp [rewriteParentAll, findAbs?, List.find?_map, Function.comp_def]

theorem findAbs?_substLoan (Ω : SymState) (ℓ_new ℓ_old : LLBC.Loan) (a : AbsId) : (Ω.substLoan ℓ_new ℓ_old).findAbs? a = (Ω.findAbs? a).map (RegionAbs.substLoan ℓ_new ℓ_old) := by simp [substLoan, findAbs?, List.find?_map, Function.comp_def]
theorem findAbs?_substSym (Ω : SymState) (σ : SymId) (w : SymVal) (a : AbsId) : (Ω.substSym σ w).findAbs? a = (Ω.findAbs? a).map (RegionAbs.substSym σ w) := by simp [substSym, findAbs?, List.find?_map, Function.comp_def]
theorem findAbs?_substSymB (Ω : SymState) (σ_new σ_old : SymId) (a : AbsId) : (Ω.substSymB σ_new σ_old).findAbs? a = (Ω.findAbs? a).map (RegionAbs.substSymB σ_new σ_old) := by simp [substSymB, findAbs?, List.find?_map, Function.comp_def]

theorem updateAbs_pushAbs_self {Ω : SymState} {A : RegionAbs} (hf : Ω.AbsIdFresh A.id) (f : RegionAbs → RegionAbs) :
    (Ω.pushAbs A).updateAbs A.id f = Ω.pushAbs (f A) := by
  rcases Ω with ⟨locals, anons, staticLoans, abs⟩
  simp only [pushAbs, updateAbs, List.map_append, List.map_cons, List.map_nil, beq_self_eq_true, ↓reduceIte, mk.injEq, true_and, List.append_cancel_right_eq]
  induction abs with
  | nil => rfl
  | cons B Bs ih =>
    have hne : (B.id == A.id) = false := beq_false_of_ne (fun heq => hf ⟨B, .head _, heq⟩)
    have hf' : (SymState.mk locals anons staticLoans Bs).AbsIdFresh A.id := fun ⟨C, hC, heq⟩ => hf ⟨C, .tail _ hC, heq⟩
    simp only [List.map_cons, hne, Bool.false_eq_true, ↓reduceIte, ih hf']

/-! ### Freshness Preservation Lemmas -/

theorem AbsIdFresh.of_abs_map_eq {Ω₁ Ω₂ : SymState} {aid : AbsId}
    (heq : Ω₂.abs.map RegionAbs.id = Ω₁.abs.map RegionAbs.id) (hf : Ω₁.AbsIdFresh aid) : Ω₂.AbsIdFresh aid := by
  rintro ⟨B, hB, rfl⟩; have hm : B.id ∈ Ω₂.abs.map RegionAbs.id := List.mem_map.mpr ⟨B, hB, rfl⟩
  rw [heq] at hm; obtain ⟨C, hC, hEq⟩ := List.mem_map.mp hm; exact hf ⟨C, hC, hEq⟩

theorem abs_map_id_updateAbs {Ω : SymState} {aid : AbsId} {f : RegionAbs → RegionAbs}
    (hf : ∀ A ∈ Ω.abs, (f A).id = A.id) : (Ω.updateAbs aid f).abs.map RegionAbs.id = Ω.abs.map RegionAbs.id := by
  rcases Ω with ⟨locals, anons, staticLoans, abs⟩; simp only [updateAbs]
  induction abs with
  | nil => rfl
  | cons B Bs ih =>
    have hB : ∀ A ∈ Bs, (f A).id = A.id := fun A hA => hf A (.tail _ hA)
    by_cases h : B.id == aid
    · simp only [List.map_cons, h, ↓reduceIte, hf B (.head _), ih hB]
    · simp only [List.map_cons, h, Bool.false_eq_true, ↓reduceIte, ih hB]

@[simp] theorem anonFresh_setLocal (Ω : SymState) (x : LocalId) (s : LocalSlot) (u : LLBC.Unnamed) : (Ω.setLocal x s).AnonFresh u ↔ Ω.AnonFresh u := Iff.rfl
@[simp] theorem anonFresh_eraseLocal (Ω : SymState) (x : LocalId) (u : LLBC.Unnamed) : (Ω.eraseLocal x).AnonFresh u ↔ Ω.AnonFresh u := Iff.rfl
@[simp] theorem anonFresh_setStaticLoan (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) (u : LLBC.Unnamed) : (Ω.setStaticLoan ℓ ty).AnonFresh u ↔ Ω.AnonFresh u := Iff.rfl
@[simp] theorem anonFresh_pushAbs (Ω : SymState) (A : RegionAbs) (u : LLBC.Unnamed) : (Ω.pushAbs A).AnonFresh u ↔ Ω.AnonFresh u := Iff.rfl
@[simp] theorem anonFresh_removeAbs (Ω : SymState) (aid : AbsId) (u : LLBC.Unnamed) : (Ω.removeAbs aid).AnonFresh u ↔ Ω.AnonFresh u := Iff.rfl
@[simp] theorem anonFresh_updateAbsEntries (Ω : SymState) (aid : AbsId) (es : List AbsProjEntry) (u : LLBC.Unnamed) : (Ω.updateAbsEntries aid es).AnonFresh u ↔ Ω.AnonFresh u := Iff.rfl

@[simp] theorem absIdFresh_setLocal (Ω : SymState) (x : LocalId) (s : LocalSlot) (aid : AbsId) : (Ω.setLocal x s).AbsIdFresh aid ↔ Ω.AbsIdFresh aid := Iff.rfl
@[simp] theorem absIdFresh_eraseLocal (Ω : SymState) (x : LocalId) (aid : AbsId) : (Ω.eraseLocal x).AbsIdFresh aid ↔ Ω.AbsIdFresh aid := Iff.rfl
@[simp] theorem absIdFresh_setAnon (Ω : SymState) (u : LLBC.Unnamed) (v : SymVal) (aid : AbsId) : (Ω.setAnon u v).AbsIdFresh aid ↔ Ω.AbsIdFresh aid := Iff.rfl
@[simp] theorem absIdFresh_eraseAnon (Ω : SymState) (u : LLBC.Unnamed) (aid : AbsId) : (Ω.eraseAnon u).AbsIdFresh aid ↔ Ω.AbsIdFresh aid := Iff.rfl
@[simp] theorem absIdFresh_setStaticLoan (Ω : SymState) (ℓ : LLBC.Loan) (ty : SymTy) (aid : AbsId) : (Ω.setStaticLoan ℓ ty).AbsIdFresh aid ↔ Ω.AbsIdFresh aid := Iff.rfl

theorem absIdFresh_pushAbs {Ω : SymState} {A : RegionAbs} {aid : AbsId} (hf : Ω.AbsIdFresh aid) (hne : aid ≠ A.id) : (Ω.pushAbs A).AbsIdFresh aid := by
  rintro ⟨B, hB, rfl⟩; simp only [pushAbs, List.mem_append, List.mem_singleton] at hB
  rcases hB with hB | rfl
  · exact hf ⟨B, hB, rfl⟩
  · exact hne rfl
theorem absIdFresh_removeAbs {Ω : SymState} {aid₁ aid₂ : AbsId} (hf : Ω.AbsIdFresh aid₁) : (Ω.removeAbs aid₂).AbsIdFresh aid₁ := by
  rintro ⟨B, hB, rfl⟩; exact hf ⟨B, (List.mem_filter.mp hB).1, rfl⟩
theorem absIdFresh_updateAbsEntries {Ω : SymState} {aid₁ aid₂ : AbsId} {es : List AbsProjEntry} (hf : Ω.AbsIdFresh aid₁) : (Ω.updateAbsEntries aid₂ es).AbsIdFresh aid₁ :=
  AbsIdFresh.of_abs_map_eq (abs_map_id_updateAbs (fun _ _ => rfl)) hf
theorem absIdFresh_removeParentAll {Ω : SymState} {aid₁ aid₂ : AbsId} (hf : Ω.AbsIdFresh aid₁) : (Ω.removeParentAll aid₂).AbsIdFresh aid₁ :=
  AbsIdFresh.of_abs_map_eq (by simp [removeParentAll, List.map_map, Function.comp_def]) hf
theorem absIdFresh_rewriteParentAll {Ω : SymState} {a_new a_old aid : AbsId} (hf : Ω.AbsIdFresh aid) : (Ω.rewriteParentAll a_new a_old).AbsIdFresh aid :=
  AbsIdFresh.of_abs_map_eq (by simp [rewriteParentAll, List.map_map, Function.comp_def]) hf

theorem loanFresh_setLocal {Ω : SymState} {x : LocalId} {v : SymVal} {ℓ : LLBC.Loan}
    (hf : Ω.LoanFresh ℓ) (hv : v.containsLoan ℓ = false) : (Ω.setLocal x (.live v)).LoanFresh ℓ := by
  rintro (⟨y, w, hy, hw⟩ | ⟨u, w, hu, hw⟩ | hstat | ⟨A, hA, hAc⟩)
  · by_cases hyx : y = x
    · subst hyx; simp only [getLocal?, setLocal, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy; rw [hv] at hw; cases hw
    · rw [getLocal?_setLocal_ne Ω (.live v) (Ne.symm hyx)] at hy; exact hf (Or.inl ⟨y, w, hy, hw⟩)
  · exact hf (Or.inr (Or.inl ⟨u, w, hu, hw⟩))
  · exact hf (Or.inr (Or.inr (Or.inl hstat)))
  · exact hf (Or.inr (Or.inr (Or.inr ⟨A, hA, hAc⟩)))

theorem loanFresh_setLocal_dead {Ω : SymState} {x : LocalId} {ty : SymTy} {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) : (Ω.setLocal x (.dead ty)).LoanFresh ℓ := by
  rintro (⟨y, w, hy, hw⟩ | hrest)
  · by_cases hyx : y = x; · subst hyx; simp [getLocal?, setLocal] at hy
    · rw [getLocal?_setLocal_ne Ω (.dead ty) (Ne.symm hyx)] at hy; exact hf (Or.inl ⟨y, w, hy, hw⟩)
  · exact hf (Or.inr hrest)

theorem loanFresh_setAnon {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal} {ℓ : LLBC.Loan}
    (hf : Ω.LoanFresh ℓ) (hv : v.containsLoan ℓ = false) : (Ω.setAnon u v).LoanFresh ℓ := by
  rintro (⟨x, w, hx, hw⟩ | ⟨u', w, hu', hw⟩ | hstat | ⟨A, hA, hAc⟩)
  · exact hf (Or.inl ⟨x, w, hx, hw⟩)
  · by_cases hu : u' = u
    · subst hu; simp only [getAnon?, setAnon, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq] at hu'; subst hu'; rw [hv] at hw; cases hw
    · rw [getAnon?_setAnon_ne Ω v (Ne.symm hu)] at hu'; exact hf (Or.inr (Or.inl ⟨u', w, hu', hw⟩))
  · exact hf (Or.inr (Or.inr (Or.inl hstat)))
  · exact hf (Or.inr (Or.inr (Or.inr ⟨A, hA, hAc⟩)))

theorem loanFresh_eraseAnon {Ω : SymState} {u : LLBC.Unnamed} {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) : (Ω.eraseAnon u).LoanFresh ℓ := by
  rintro (h1 | ⟨u', w, hu', hw⟩ | h3 | h4)
  · exact hf (Or.inl h1)
  · by_cases hu : u' = u; · subst hu; simp at hu'
    · rw [getAnon?_eraseAnon_ne Ω (Ne.symm hu)] at hu'; exact hf (Or.inr (Or.inl ⟨u', w, hu', hw⟩))
  · exact hf (Or.inr (Or.inr (Or.inl h3)))
  · exact hf (Or.inr (Or.inr (Or.inr h4)))

theorem loanFresh_pushAbs {Ω : SymState} {A : RegionAbs} {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) (hA : A.containsLoan ℓ = false) : (Ω.pushAbs A).LoanFresh ℓ := by
  rintro (h1 | h2 | h3 | ⟨B, hB, hBc⟩)
  · exact hf (Or.inl h1)
  · exact hf (Or.inr (Or.inl h2))
  · exact hf (Or.inr (Or.inr (Or.inl h3)))
  · simp only [pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hf (Or.inr (Or.inr (Or.inr ⟨B, hB, hBc⟩)))
    · rw [hA] at hBc; cases hBc

theorem loanFresh_removeAbs {Ω : SymState} {aid : AbsId} {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) : (Ω.removeAbs aid).LoanFresh ℓ := by
  rintro (h1 | h2 | h3 | ⟨B, hB, hBc⟩)
  · exact hf (Or.inl h1)
  · exact hf (Or.inr (Or.inl h2))
  · exact hf (Or.inr (Or.inr (Or.inl h3)))
  · exact hf (Or.inr (Or.inr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hBc⟩)))

theorem loanFresh_removeParentAll {Ω : SymState} {aid : AbsId} {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) : (Ω.removeParentAll aid).LoanFresh ℓ := by
  rintro (h1 | h2 | h3 | ⟨B, hB, hBc⟩)
  · exact hf (Or.inl h1)
  · exact hf (Or.inr (Or.inl h2))
  · exact hf (Or.inr (Or.inr (Or.inl h3)))
  · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB; exact hf (Or.inr (Or.inr (Or.inr ⟨A, hA, by simpa using hBc⟩)))

theorem symFresh_setLocal {Ω : SymState} {x : LocalId} {v : SymVal} {σ : SymId}
    (hf : Ω.SymFresh σ) (hv : v.containsSym σ = false) : (Ω.setLocal x (.live v)).SymFresh σ := by
  rintro (⟨y, w, hy, hw⟩ | ⟨u, w, hu, hw⟩ | ⟨A, hA, hAc⟩)
  · by_cases hyx : y = x
    · subst hyx; simp only [getLocal?, setLocal, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy; rw [hv] at hw; cases hw
    · rw [getLocal?_setLocal_ne Ω (.live v) (Ne.symm hyx)] at hy; exact hf (Or.inl ⟨y, w, hy, hw⟩)
  · exact hf (Or.inr (Or.inl ⟨u, w, hu, hw⟩))
  · exact hf (Or.inr (Or.inr ⟨A, hA, hAc⟩))

theorem symFresh_setLocal_dead {Ω : SymState} {x : LocalId} {ty : SymTy} {σ : SymId} (hf : Ω.SymFresh σ) : (Ω.setLocal x (.dead ty)).SymFresh σ := by
  rintro (⟨y, w, hy, hw⟩ | hrest)
  · by_cases hyx : y = x; · subst hyx; simp [getLocal?, setLocal] at hy
    · rw [getLocal?_setLocal_ne Ω (.dead ty) (Ne.symm hyx)] at hy; exact hf (Or.inl ⟨y, w, hy, hw⟩)
  · exact hf (Or.inr hrest)

theorem symFresh_setAnon {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal} {σ : SymId}
    (hf : Ω.SymFresh σ) (hv : v.containsSym σ = false) : (Ω.setAnon u v).SymFresh σ := by
  rintro (⟨x, w, hx, hw⟩ | ⟨u', w, hu', hw⟩ | ⟨A, hA, hAc⟩)
  · exact hf (Or.inl ⟨x, w, hx, hw⟩)
  · by_cases hu : u' = u
    · subst hu; simp only [getAnon?, setAnon, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq] at hu'; subst hu'; rw [hv] at hw; cases hw
    · rw [getAnon?_setAnon_ne Ω v (Ne.symm hu)] at hu'; exact hf (Or.inr (Or.inl ⟨u', w, hu', hw⟩))
  · exact hf (Or.inr (Or.inr ⟨A, hA, hAc⟩))

theorem symFresh_pushAbs {Ω : SymState} {A : RegionAbs} {σ : SymId} (hf : Ω.SymFresh σ) (hA : A.containsSym σ = false) : (Ω.pushAbs A).SymFresh σ := by
  rintro (h1 | h2 | ⟨B, hB, hBc⟩)
  · exact hf (Or.inl h1)
  · exact hf (Or.inr (Or.inl h2))
  · simp only [pushAbs, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact hf (Or.inr (Or.inr ⟨B, hB, hBc⟩))
    · rw [hA] at hBc; cases hBc

theorem symFresh_removeAbs {Ω : SymState} {aid : AbsId} {σ : SymId} (hf : Ω.SymFresh σ) : (Ω.removeAbs aid).SymFresh σ := by
  rintro (h1 | h2 | ⟨B, hB, hBc⟩)
  · exact hf (Or.inl h1)
  · exact hf (Or.inr (Or.inl h2))
  · exact hf (Or.inr (Or.inr ⟨B, (List.mem_filter.mp hB).1, hBc⟩))

/-! ### `StorageLive` and 3-Part `StorageDead` (`allocAnon`, `killLocal`, `storageDead`) -/

/-- `StorageLive x`: bring local `x` into live state initialized to `.bot ty`. -/
def storageLive (Ω : SymState) (x : LocalId) (ty : SymTy) : SymState :=
  Ω.setLocal x (.live (.bot ty))

/-- `StorageLive x` when `x` is currently `.dead ty`. -/
def storageLiveLocal? (Ω : SymState) (x : LocalId) : Option SymState :=
  match Ω.getLocal? x with
  | some (.dead ty) => some (Ω.storageLive x ty)
  | _ => none

/-- Part 2a of `StorageDead`: evacuate non-plain live value `v` of local `x` to fresh `Ω.anons[u]`,
    replacing `x` with `.live (.bot ty)`. -/
def allocAnonAt (Ω : SymState) (x : LocalId) (u : LLBC.Unnamed) (ty : SymTy) : Option SymState :=
  match Ω.getLocal? x with
  | some (.live v) =>
    if !v.isPlainOrBot && !v.hasLoans && (Ω.getAnon? u).isNone then
      some ((Ω.setAnon u v).setLocal x (.live (.bot ty)))
    else none
  | _ => none

/-- Part 2b of `StorageDead`: allocate `u := Ω.freshAnon` and evacuate `x`'s live value to `u`. -/
def allocAnon (Ω : SymState) (x : LocalId) (ty : SymTy) : Option (LLBC.Unnamed × SymState) :=
  let u := Ω.freshAnon
  (Ω.allocAnonAt x u ty).map (u, ·)

/-- Part 3 of `StorageDead`: mark local `x` `.dead ty` once its live value satisfies `v.isPlainOrBot`. -/
def killLocal (Ω : SymState) (x : LocalId) (ty : SymTy) : Option SymState :=
  match Ω.getLocal? x with
  | some (.live v) => if v.isPlainOrBot then some (Ω.setLocal x (.dead ty)) else none
  | _ => none

/-- Full 3-part `StorageDead x` over `SymState`:
    1. If already `.dead _`: no-op (`some Ω`).
    2. If `.live v` and `v.isPlainOrBot`: `killLocal` directly to `.dead ty`.
    3. If `.live v` with `!v.isPlainOrBot` and `!v.hasLoans`: `allocAnon` to `Ω.anons[u]` then `killLocal`. -/
def storageDead (Ω : SymState) (x : LocalId) (ty : SymTy) : Option SymState :=
  match Ω.getLocal? x with
  | some (.dead _) => some Ω
  | some (.live v) =>
    if v.isPlainOrBot then Ω.killLocal x ty
    else (Ω.allocAnon x ty).bind fun (_, Ω₁) => Ω₁.killLocal x ty
  | none => none

@[simp] theorem storageLive_getLocal?_self (Ω : SymState) (x : LocalId) (ty : SymTy) : (Ω.storageLive x ty).getLocal? x = some (.live (.bot ty)) := by simp [storageLive, getLocal?_setLocal_self]
@[simp] theorem storageLive_getLocal?_ne (Ω : SymState) {x y : LocalId} (ty : SymTy) (hne : x ≠ y) : (Ω.storageLive x ty).getLocal? y = Ω.getLocal? y := getLocal?_setLocal_ne Ω (.live (.bot ty)) hne
@[simp] theorem storageLive_anons (Ω : SymState) (x : LocalId) (ty : SymTy) : (Ω.storageLive x ty).anons = Ω.anons := rfl
@[simp] theorem storageLive_staticLoans (Ω : SymState) (x : LocalId) (ty : SymTy) : (Ω.storageLive x ty).staticLoans = Ω.staticLoans := rfl
@[simp] theorem storageLive_abs (Ω : SymState) (x : LocalId) (ty : SymTy) : (Ω.storageLive x ty).abs = Ω.abs := rfl
theorem storageLive_loanFresh {Ω : SymState} {x : LocalId} {ty : SymTy} {ℓ : LLBC.Loan} (hf : Ω.LoanFresh ℓ) : (Ω.storageLive x ty).LoanFresh ℓ := loanFresh_setLocal hf (by simp [SymVal.containsLoan])
theorem storageLive_symFresh {Ω : SymState} {x : LocalId} {ty : SymTy} {σ : SymId} (hf : Ω.SymFresh σ) : (Ω.storageLive x ty).SymFresh σ := symFresh_setLocal hf (by simp [SymVal.containsSym])

theorem allocAnonAt_spec {Ω Ω' : SymState} {x : LocalId} {u : LLBC.Unnamed} {ty : SymTy}
    (h : Ω.allocAnonAt x u ty = some Ω') :
    ∃ v, Ω.getLocal? x = some (.live v) ∧
      v.isPlainOrBot = false ∧ v.hasLoans = false ∧ Ω.AnonFresh u ∧
      Ω' = (Ω.setAnon u v).setLocal x (.live (.bot ty)) := by
  unfold allocAnonAt at h
  cases hx : Ω.getLocal? x with
  | none => simp [hx] at h
  | some slot =>
    cases slot with
    | dead _ => simp [hx] at h
    | live v =>
      simp only [hx] at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hc
        exact ⟨v, rfl, hc.1.1, hc.1.2, hc.2, h.symm⟩
      · cases h

theorem allocAnon_spec {Ω Ω' : SymState} {x : LocalId} {u : LLBC.Unnamed} {ty : SymTy}
    (h : Ω.allocAnon x ty = some (u, Ω')) :
    u = Ω.freshAnon ∧ Ω.AnonFresh u ∧
    ∃ v, Ω.getLocal? x = some (.live v) ∧
      v.isPlainOrBot = false ∧ v.hasLoans = false ∧
      Ω' = (Ω.setAnon u v).setLocal x (.live (.bot ty)) := by
  simp only [allocAnon, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨Ω₁, ha, rfl, rfl⟩
  obtain ⟨v, hx, hnp, hno, hfr, rfl⟩ := allocAnonAt_spec ha
  exact ⟨rfl, hfr, v, hx, hnp, hno, rfl⟩

theorem killLocal_spec {Ω Ω' : SymState} {x : LocalId} {ty : SymTy}
    (h : Ω.killLocal x ty = some Ω') :
    ∃ v, Ω.getLocal? x = some (.live v) ∧ v.isPlainOrBot = true ∧
      Ω' = Ω.setLocal x (.dead ty) := by
  unfold killLocal at h
  cases hx : Ω.getLocal? x with
  | none => simp [hx] at h
  | some slot =>
    cases slot with
    | dead _ => simp [hx] at h
    | live v =>
      simp only [hx] at h
      split at h
      · rename_i hp; injection h with h'; exact ⟨v, rfl, hp, h'.symm⟩
      · cases h

theorem storageDead_eq_some_cases {Ω Ω' : SymState} {x : LocalId} {ty : SymTy}
    (h : Ω.storageDead x ty = some Ω') :
    (∃ ty₀, Ω.getLocal? x = some (.dead ty₀) ∧ Ω' = Ω) ∨
    (∃ v, Ω.getLocal? x = some (.live v) ∧ v.isPlainOrBot = true ∧ Ω' = Ω.setLocal x (.dead ty)) ∨
    (∃ v u Ω₁, Ω.getLocal? x = some (.live v) ∧ v.isPlainOrBot = false ∧
      v.hasLoans = false ∧ Ω.allocAnon x ty = some (u, Ω₁) ∧
      Ω' = ((Ω.setAnon u v).setLocal x (.dead ty))) := by
  unfold storageDead at h
  cases hx : Ω.getLocal? x with
  | none => simp [hx] at h
  | some slot =>
    cases slot with
    | dead ty₀ => simp only [hx, Option.some.injEq] at h; exact Or.inl ⟨ty₀, rfl, h.symm⟩
    | live v =>
      simp only [hx] at h
      by_cases hp : v.isPlainOrBot = true
      · simp only [hp, ↓reduceIte] at h
        obtain ⟨v', hx', _, hEq⟩ := killLocal_spec h
        rw [hx] at hx'; cases hx'
        exact Or.inr (Or.inl ⟨v, rfl, hp, hEq⟩)
      · have hpf : v.isPlainOrBot = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
        rcases h with ⟨⟨u, Ω₁⟩, ha, hk⟩
        obtain ⟨_, _, v', hx', _, hno, rfl⟩ := allocAnon_spec ha
        rw [hx] at hx'; cases hx'
        obtain ⟨_, _, _, hEq⟩ := killLocal_spec hk
        refine Or.inr (Or.inr ⟨v, u, (Ω.setAnon u v).setLocal x (.live (.bot ty)), rfl, hpf, hno, ha, ?_⟩)
        rw [hEq, setLocal_setLocal_self]

theorem allocAnonAt_loanFresh {Ω Ω' : SymState} {x : LocalId} {u : LLBC.Unnamed} {ty : SymTy}
    {ℓ : LLBC.Loan} (ha : Ω.allocAnonAt x u ty = some Ω') (hf : Ω.LoanFresh ℓ) :
    Ω'.LoanFresh ℓ := by
  obtain ⟨v, hx, _, _, _, rfl⟩ := allocAnonAt_spec ha
  have hv : v.containsLoan ℓ = false := by
    cases hc : v.containsLoan ℓ with
    | false => rfl
    | true => exact False.elim (hf (Or.inl ⟨x, v, hx, hc⟩))
  exact loanFresh_setLocal (loanFresh_setAnon hf hv) (by simp [SymVal.containsLoan])

theorem allocAnonAt_symFresh {Ω Ω' : SymState} {x : LocalId} {u : LLBC.Unnamed} {ty : SymTy}
    {σ : SymId} (ha : Ω.allocAnonAt x u ty = some Ω') (hf : Ω.SymFresh σ) :
    Ω'.SymFresh σ := by
  obtain ⟨v, hx, _, _, _, rfl⟩ := allocAnonAt_spec ha
  have hv : v.containsSym σ = false := by
    cases hc : v.containsSym σ with
    | false => rfl
    | true => exact False.elim (hf (Or.inl ⟨x, v, hx, hc⟩))
  exact symFresh_setLocal (symFresh_setAnon hf hv) (by simp [SymVal.containsSym])

theorem storageDead_loanFresh {Ω Ω' : SymState} {x : LocalId} {ty : SymTy} {ℓ : LLBC.Loan}
    (hs : Ω.storageDead x ty = some Ω') (hf : Ω.LoanFresh ℓ) :
    Ω'.LoanFresh ℓ := by
  rcases storageDead_eq_some_cases hs with ⟨_, _, rfl⟩ | ⟨v, _, _, rfl⟩ | ⟨v, u, _, hx, _, _, _, rfl⟩
  · exact hf
  · exact loanFresh_setLocal_dead hf
  · have hv : v.containsLoan ℓ = false := by
      cases hc : v.containsLoan ℓ with
      | false => rfl
      | true => exact False.elim (hf (Or.inl ⟨x, v, hx, hc⟩))
    exact loanFresh_setLocal_dead (loanFresh_setAnon hf hv)

theorem storageDead_symFresh {Ω Ω' : SymState} {x : LocalId} {ty : SymTy} {σ : SymId}
    (hs : Ω.storageDead x ty = some Ω') (hf : Ω.SymFresh σ) :
    Ω'.SymFresh σ := by
  rcases storageDead_eq_some_cases hs with ⟨_, _, rfl⟩ | ⟨v, _, _, rfl⟩ | ⟨v, u, _, hx, _, _, _, rfl⟩
  · exact hf
  · exact symFresh_setLocal_dead hf
  · have hv : v.containsSym σ = false := by
      cases hc : v.containsSym σ with
      | false => rfl
      | true => exact False.elim (hf (Or.inl ⟨x, v, hx, hc⟩))
    exact symFresh_setLocal_dead (symFresh_setAnon hf hv)

theorem storageDead_staticLoans {Ω Ω' : SymState} {x : LocalId} {ty : SymTy} (hs : Ω.storageDead x ty = some Ω') : Ω'.staticLoans = Ω.staticLoans := by
  rcases storageDead_eq_some_cases hs with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;> rfl
theorem storageDead_abs {Ω Ω' : SymState} {x : LocalId} {ty : SymTy} (hs : Ω.storageDead x ty = some Ω') : Ω'.abs = Ω.abs := by
  rcases storageDead_eq_some_cases hs with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;> rfl

end SymState

end StateAlgebra

/-! ## Section 6: `[AU-2]` Linear `O(|Ω|)` Frontier-Deduplicated `inferLoanRegion?` BFS -/

section InferLoanRegion

/-- Pre-indexed adjacency & region table built in one linear pass over `Ω : SymState` so
    `inferLoanRegion?` runs in `O(|Ω| log |Ω|)` without scanning `Ω` per BFS frontier node. -/
structure LoanRegionIndex where
  loanRegs    : Std.ExtTreeMap LLBC.Loan (List RegionVar) compare := ∅
  parentEdges : Std.ExtTreeMap LLBC.Loan (List LLBC.Loan) compare := ∅
  projLenders : Std.ExtTreeMap SymId (List AbsId) compare := ∅
  absById     : Std.ExtTreeMap AbsId RegionAbs compare := ∅
  loanCount   : Nat := 0

private def addMapList {β : Type}
    (m : Std.ExtTreeMap Nat (List β) compare) (k : Nat) (vs : List β) :
    Std.ExtTreeMap Nat (List β) compare :=
  if vs.isEmpty then m
  else match m[k]? with
    | some prev => m.insert k (vs ++ prev)
    | none => m.insert k vs

private def addParentEdge (m : Std.ExtTreeMap LLBC.Loan (List LLBC.Loan) compare)
    (child : LLBC.Loan) (parents : List LLBC.Loan) :
    Std.ExtTreeMap LLBC.Loan (List LLBC.Loan) compare :=
  addMapList m child parents

/-- Walk `v` in one structural pass, recording enclosing `.borrowMut`/`.loanShr` parent links for
    every `.loanMut`/`.loanShr` inside `v`. -/
private def indexValLoanEdges (outerBorrows : List LLBC.Loan) :
    SymVal → Std.ExtTreeMap LLBC.Loan (List LLBC.Loan) compare →
    Std.ExtTreeMap LLBC.Loan (List LLBC.Loan) compare
  | .loanMut ℓ _, acc => addParentEdge acc ℓ outerBorrows
  | .loanShr ℓ snap, acc =>
    let acc' := addParentEdge acc ℓ outerBorrows
    indexValLoanEdges (ℓ :: outerBorrows) snap acc'
  | .borrowMut ℓ inner, acc => indexValLoanEdges (ℓ :: outerBorrows) inner acc
  | .box inner, acc => indexValLoanEdges outerBorrows inner acc
  | .tuple fs, acc => fs.attach.foldl (fun a ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      indexValLoanEdges outerBorrows f a) acc
  | .variant _ _ _ fs, acc => fs.attach.foldl (fun a ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      indexValLoanEdges outerBorrows f a) acc
  | .array _ es, acc => es.attach.foldl (fun a ⟨e, he⟩ =>
      have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he
      indexValLoanEdges outerBorrows e a) acc
  | .slice _ es, acc => es.attach.foldl (fun a ⟨e, he⟩ =>
      have : sizeOf e < sizeOf es := list_mem_sizeOf_lt he
      indexValLoanEdges outerBorrows e a) acc
  | _, acc => acc
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals try omega

private def absEntryLoans (e : AbsProjEntry) : List LLBC.Loan :=
  mutLoansInAbsEntry e ++ shrLoansInAbsEntry e

private def absEntryBorrows (e : AbsProjEntry) : List LLBC.Loan :=
  mutBorrowsInAbsEntry e ++ shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e

private def absEntryBorrowLinkSyms : AbsProjEntry → List SymId
  | .projBorrows σ _ _ => [σ]
  | .symProj σ _ _ false => [σ]
  | _ => []

private def absEntryLoanLinkSyms : AbsProjEntry → List SymId
  | .projLoans σ _ _ => [σ]
  | .symProj σ _ _ true => [σ]
  | _ => []

/-- Build the `O(|Ω| log |Ω|)` index for `inferLoanRegion?`. -/
def buildLoanRegionIndex (Ω : SymState) : LoanRegionIndex :=
  let edges0 : Std.ExtTreeMap LLBC.Loan (List LLBC.Loan) compare := ∅
  let (edges1, cnt1) := Ω.locals.toList.foldl (fun (ed, cnt) (_, slot) =>
    match slot with
    | .dead _ => (ed, cnt)
    | .live v => (indexValLoanEdges [] v ed, cnt + (loansInVal v).length)) (edges0, 0)
  let (edges2, cnt2) := Ω.anons.toList.foldl (fun (ed, cnt) (_, v) =>
    (indexValLoanEdges [] v ed, cnt + (loansInVal v).length)) (edges1, cnt1)
  let cnt3 := cnt2 + Ω.staticLoans.size
  let (absById, projLenders, loanRegs0, edges3, cnt4) := Ω.abs.foldl
    (fun (abm, plm, lrm, ed, cnt) A =>
      let abm' := abm.insert A.id A
      let ownedLoans := A.entries.flatMap absEntryLoans
      let lenderSyms := A.entries.flatMap absEntryLoanLinkSyms
      let plm' := lenderSyms.foldl (fun m σ => addMapList m σ [A.id]) plm
      let ed' := A.entries.foldl (fun eAcc entry =>
        match entry with
        | .borrowMut ℓ v => indexValLoanEdges [ℓ] v eAcc
        | .loanShr ℓ s => indexValLoanEdges [ℓ] s eAcc
        | _ => eAcc) ed
      let lrm' :=
        if A.regions.isEmpty then lrm
        else ownedLoans.foldl (fun m ℓ => addMapList m ℓ A.regions) lrm
      (abm', plm', lrm', ed', cnt + (loansInAbs A).length))
    (∅, ∅, ∅, edges2, cnt3)
  let (loanRegs, parentEdges) := Ω.abs.foldl
    (fun (lrm, ed) A =>
      if !A.regions.isEmpty then (lrm, ed)
      else
        let ownedLoans := A.entries.flatMap absEntryLoans
        if ownedLoans.isEmpty then (lrm, ed)
        else
          let directParents := A.entries.flatMap absEntryBorrows
          let linkSyms := A.entries.flatMap absEntryBorrowLinkSyms
          let (linkRegs, linkParents) := linkSyms.foldl (fun (rs, ps) σ =>
            match projLenders[σ]? with
            | none => (rs, ps)
            | some aids => aids.foldl (fun (rs', ps') aid =>
              match absById[aid]? with
              | none => (rs', ps')
              | some P =>
                if !P.regions.isEmpty then (P.regions ++ rs', ps')
                else (rs', P.entries.flatMap absEntryBorrows ++ ps')) (rs, ps)) ([], [])
          let lrm' :=
            if linkRegs.isEmpty then lrm
            else ownedLoans.foldl (fun m ℓ => addMapList m ℓ linkRegs) lrm
          let allParents := directParents ++ linkParents
          let ed' :=
            if allParents.isEmpty then ed
            else ownedLoans.foldl (fun m ℓ => addParentEdge m ℓ allParents) ed
          (lrm', ed'))
    (loanRegs0, edges3)
  { loanRegs, parentEdges, projLenders, absById, loanCount := cnt4 }

private def finishInferLoanRegion (foundRegs : List RegionVar) : Option RegionVar :=
  match foundRegs.eraseDups with
  | [ρ] => some ρ
  | _ => none

/-- Frontier- and visited-set-deduplicated BFS over `LoanRegionIndex`. -/
def inferLoanRegionBfs (staticLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (idx : LoanRegionIndex) :
    Nat → List LLBC.Loan → Std.ExtTreeMap LLBC.Loan Unit compare → List RegionVar → Option RegionVar
  | _, [], _, foundRegs => finishInferLoanRegion foundRegs
  | 0, _, _, foundRegs => finishInferLoanRegion foundRegs
  | fuel + 1, frontier, visited, foundRegs =>
    let visited' := frontier.foldl (fun m ℓ => m.insert ℓ ()) visited
    let (regs', nexts, _) := frontier.foldl
      (fun (regs, nexts, nextMap) ℓ_cur =>
        if (staticLoans[ℓ_cur]?).isSome then
          (.erased :: regs, nexts, nextMap)
        else
          match idx.loanRegs[ℓ_cur]? with
          | some rs =>
            if !rs.isEmpty then (rs ++ regs, nexts, nextMap)
            else
              let ps := (idx.parentEdges[ℓ_cur]?).getD []
              let (nexts', nextMap') := ps.foldl (fun (ns, nm) ℓ' =>
                if visited'.contains ℓ' || nm.contains ℓ' then (ns, nm)
                else (ℓ' :: ns, nm.insert ℓ' ())) (nexts, nextMap)
              (regs, nexts', nextMap')
          | none =>
            let ps := (idx.parentEdges[ℓ_cur]?).getD []
            let (nexts', nextMap') := ps.foldl (fun (ns, nm) ℓ' =>
              if visited'.contains ℓ' || nm.contains ℓ' then (ns, nm)
              else (ℓ' :: ns, nm.insert ℓ' ())) (nexts, nextMap)
            (regs, nexts', nextMap'))
      (foundRegs, ([] : List LLBC.Loan), (∅ : Std.ExtTreeMap LLBC.Loan Unit compare))
    inferLoanRegionBfs staticLoans idx fuel nexts visited' regs'

/-- `[AU-2]` Linear `O(|Ω| log |Ω|)` frontier-deduplicated BFS recovering the unique `RegionVar`
    owning loan `ℓ` in `Ω` (returning `some .erased` for `Ω.staticLoans`, `some ρ` for loans owned
    by or reborrowed from singleton-region `A ∈ Ω.abs`, and `none` for local/mixed loans). -/
def inferLoanRegion? (Ω : SymState) (ℓ : LLBC.Loan) : Option RegionVar :=
  if (Ω.getStaticLoan? ℓ).isSome then some .erased
  else
    let idx := buildLoanRegionIndex Ω
    inferLoanRegionBfs Ω.staticLoans idx (idx.loanCount + 1) [ℓ] ∅ []

theorem inferLoanRegion?_static {Ω : SymState} {ℓ : LLBC.Loan} {ty : SymTy}
    (h : Ω.getStaticLoan? ℓ = some ty) : inferLoanRegion? Ω ℓ = some .erased := by
  simp [inferLoanRegion?, h]

end InferLoanRegion

/-! ## Section 7: Barrier `B0` 3-Function Litmus Canary -/

section LitmusCanary

private abbrev u64Ty : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev u64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev emptyCanaryCrate : MiniRust.LLBC.Reg.Crate :=
  { crateName := "canary", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }

/-- Canary (a): `SymTy.ofLLBCTy?` on `u64 -> u64` and higher-ranked `for<'r> fn(&'r u64) -> &'a u64`. -/
private example :
    let fnU64 : MiniRust.LLBC.Reg.Ty := .FnPtr "Rust" none false [u64Ty] (some u64Ty) 0 []
    let rBound0 : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 0, isFree := false }
    let rFreeA : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 0, isFree := true }
    let fnHRTB : MiniRust.LLBC.Reg.Ty :=
      .FnPtr "Rust" none false [.Ref u64Ty .Shared rBound0] (some (.Ref u64Ty .Shared rFreeA)) 1 []
    SymTy.ofLLBCTy? emptyCanaryCrate 4 fnU64 = some (.fnPtr [u64Sym] u64Sym) ∧
    SymTy.ofLLBCTy? emptyCanaryCrate 4 fnHRTB =
      some (.fnPtr [.ref .erased u64Sym .Shared] (.ref (.free 0) u64Sym .Shared)) := by
  cbv

/-- Canary (b): `inferSigSlots` on transitively closed 3-region `choose_outlives`. -/
private example :
    let r0 : RegionVar := .free 0
    let r1 : RegionVar := .free 1
    let r2 : RegionVar := .free 2
    let sig : SymFunSig :=
      { regions := [r0, r1, r2]
        inputs := [.scalar .Bool, .ref r0 u64Sym .Mut, .ref r1 u64Sym .Mut]
        output := .ref r2 u64Sym .Mut
        outlives := [(r0, r1), (r1, r2), (r0, r2)] }
    let info := inferSigSlots sig
    info.remSlotTys = [] ∧
    info.remEdgeSlotTys = [((r1, r0), [u64Sym]), ((r2, r1), [u64Sym, u64Sym])] ∧
    info.remEdgeSlotTysFor r2 r0 = [] ∧
    info.outlivesDagOrder = [r0, r1, r2] ∧
    info.isDag = true := by
  cbv

/-- Canary (c): `resolvePlace?` routing `.deref` on `SymVal.boxDerefPtr boxPlace innerTy`
    straight to `boxPlace`'s `.box` inner hole (with read & write round-trip). -/
private example :
    let boxPlace := SymPlace.ofLocal 0
    let derefPlace := (SymPlace.ofLocal 1).push .deref
    let Ω : SymState :=
      ((SymState.empty.setLocal 0 (.live (.box (.int (.Unsigned .U64) 42))))
        |>.setLocal 1 (.live (.boxDerefPtr boxPlace u64Sym)))
    let expectedHole : SymHole := .localHole 0 (.box .hole)
    resolvePlace? Ω derefPlace = some expectedHole ∧
    expectedHole.read? Ω = some (.int (.Unsigned .U64) 42) ∧
    ((expectedHole.write? Ω (.int (.Unsigned .U64) 99)).bind (expectedHole.read? ·)) =
      some (.int (.Unsigned .U64) 99) := by
  cbv

end LitmusCanary

end Aeneas.Sym
