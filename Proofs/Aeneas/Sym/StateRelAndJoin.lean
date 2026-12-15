import Proofs.Aeneas.Sym.State
import Proofs.Aeneas.Sym.Reorg

/-!
# Symbolic State Refinement, Projection Splitting, `ExpandSymEnum`, & Branch Joins (`Aeneas.Sym.StateRelAndJoin`)

Ports the symbolic state-coarsening / refinement and branch/loop join judgments (`M19`)
onto `SymState` (`Proofs.Aeneas.Sym.State`) over Charon `0.1.340` LLBC:

1. **Type Equivalence & Symbolic State Predicates**:
   - `SymTy.eraseAllRegions`, `EqUpToRegions`, `SymTy.projRegions`, `SymVal` shape predicates
     (`isBot`, `isSym`, `isSymB`, `hasNoSymB`, `mutBorrowPayloadsPlain`, `isShrDropVal`,
     `stripLoans`, `stripLoansShr`), and boolean `SymState` containment / `ValidSubstLoan` checks.
2. **`ToAbs` & Computable `toAbs?`**:
   - Converts borrow-bearing `SymVal`s (`.tuple`, `.variant`, `.array`, `.slice`, `.box`,
     `.borrowMut`, `.borrowShr`, `.loanMut`, `.loanShr`, `.symB`) into `RegionAbs`es with
     pairwise distinct `AbsId`s (`ToAbs.nodup_id`, `toAbs?_spec`).
3. **Abstraction Merging (`MergeAbs`) with `[AU-2]` Atomic Multi-Kind Cancellation**:
   - Acyclic DAG `mergeAbs` & `mergeParentChild` updating `rewriteParentAll A_merged.id`,
     running `cancelMatchingProjs`, `cancelMatchingMutBorrows`, and `cancelMatchingShrBorrows`
     atomically across multi-region enums (`Result<&'a mut A, &'b mut B>`), plus marked
     collapse helpers (`MarkedRegionAbs`, `cancelMatchingMarkedProjs`, `cancelMatchingMarkedMuts`,
     `cancelMatchingMarkedShrs`, `collapseElimPlainVal?`) for Wave-2 `Checker/*`.
4. **Projection Splitting & $N$-Variant `ExpandSymEnum` (`[AU-2]` & `P1-6`)**:
   - `splitProjTuple`, `splitProjAdt`, `splitProjRegions`, and $N$-variant `ExpandSymEnum` /
     `expandSymEnum?` generalizing 2-way `expandSymSum` to arbitrary Charon `Enum`s.
5. **Reflexive-Transitive `StateRel`, Computable Appliers, & `JoinBranches`**:
   - `StateRelStep`, `StateRelStepRel`, `StateRel` (`nil`, `cons`, `trans`),
     `applyStateRelStep?` + `applyStateRelStep?_sound`, `runStateRelTrace?` +
     `runStateRelTrace?_sound`, and `JoinBranches` + `checkJoinBranches?_sound`.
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

/-! ## Section 1: `SymTy` Equivalence, `SymVal` Predicates, & `SymState` Boolean Helpers -/

section TypeAndValHelpers

/-- Erase all region annotations in `t` to `.erased`. -/
def SymTy.eraseAllRegions (t : SymTy) : SymTy := t.substRegion (fun _ => .erased)

/-- Region-erased equality between symbolic types (`t₁` and `t₂` agree up to lifetimes). -/
def EqUpToRegions (t₁ t₂ : SymTy) : Prop := t₁.eraseAllRegions = t₂.eraseAllRegions

/-- Computable boolean check for `EqUpToRegions`. -/
def SymTy.eqUpToErasedRegions (t₁ t₂ : SymTy) : Bool := t₁.eraseAllRegions == t₂.eraseAllRegions

theorem eqUpToErasedRegions_iff (t₁ t₂ : SymTy) :
    t₁.eqUpToErasedRegions t₂ = true ↔ EqUpToRegions t₁ t₂ :=
  beq_iff_eq
theorem EqUpToRegions.refl (t : SymTy) : EqUpToRegions t t := rfl
theorem EqUpToRegions.symm {t₁ t₂ : SymTy} (h : EqUpToRegions t₁ t₂) : EqUpToRegions t₂ t₁ :=
  Eq.symm h
theorem EqUpToRegions.trans {t₁ t₂ t₃ : SymTy} (h₁₂ : EqUpToRegions t₁ t₂)
    (h₂₃ : EqUpToRegions t₂ t₃) : EqUpToRegions t₁ t₃ := Eq.trans h₁₂ h₂₃

instance (t₁ t₂ : SymTy) : Decidable (EqUpToRegions t₁ t₂) :=
  inferInstanceAs (Decidable (t₁.eraseAllRegions = t₂.eraseAllRegions))

/-- Distinct region variables occurring in `t`. -/
def SymTy.distinctRegions (t : SymTy) : List RegionVar := t.allRegions.eraseDups

/-- Distinct non-erased region variables occurring in `t`. -/
def SymTy.distinctNonErasedRegions (t : SymTy) : List RegionVar :=
  (t.allRegions.filter (· != .erased)).eraseDups

/-- Region masks emitted on `.projLoans` / `.projBorrows` for `t` (never emits `.erased`). -/
def SymTy.projRegions (t : SymTy) : List RegionVar :=
  (t.allRegions.filter (· != .erased)).eraseDups

theorem SymTy.distinctRegions_nodup (t : SymTy) : t.distinctRegions.Nodup :=
  nodup_eraseDups_local t.allRegions

theorem SymTy.projRegions_nodup (t : SymTy) : t.projRegions.Nodup :=
  nodup_eraseDups_local _

theorem SymTy.not_erased_mem_projRegions (t : SymTy) : .erased ∉ t.projRegions := by
  intro hm
  have hf := List.mem_eraseDups.mp hm
  simp only [List.mem_filter, bne_self_eq_false, Bool.false_eq_true, and_false] at hf

def SymVal.isBot : SymVal → Bool | .bot _ => true | _ => false
def SymVal.isSym : SymVal → Bool | .sym _ _ => true | _ => false
def SymVal.isSymB : SymVal → Bool | .symB _ _ => true | _ => false
def SymVal.isLoanShr : SymVal → Bool | .loanShr _ _ => true | _ => false

def SymVal.srHasNoBot : SymVal → Bool
  | .bot _ => false
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.srHasNoBot
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    !(fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; !f.srHasNoBot)
  | _ => true
termination_by v => sizeOf v

def SymVal.hasNoSymB : SymVal → Bool
  | .symB _ _ => false
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.hasNoSymB
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    !(fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; !f.hasNoSymB)
  | _ => true
termination_by v => sizeOf v

def SymVal.mutBorrowPayloadsPlain : SymVal → Bool
  | .borrowMut _ inner => inner.isPlain
  | .loanShr _ inner | .box inner => inner.mutBorrowPayloadsPlain
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.mutBorrowPayloadsPlain
  | _ => true
termination_by v => sizeOf v

def SymVal.canMove : SymVal → Bool
  | .bot _ | .ignored _ | .loanMut _ _ | .loanShr _ _ => false
  | .borrowMut _ inner | .box inner => inner.canMove
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.canMove
  | _ => true
termination_by v => sizeOf v

def SymVal.hasTopBorrowShrRes : SymVal → Bool
  | .borrowShr _ _ | .borrowRes _ _ => true
  | .borrowMut _ inner | .box inner => inner.hasTopBorrowShrRes
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.hasTopBorrowShrRes
  | _ => false
termination_by v => sizeOf v

def SymVal.isShrDropVal : SymVal → Bool
  | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _
  | .bot _ | .ignored _ | .sym _ _ | .borrowShr _ _ | .borrowFake _ => true
  | .box inner => inner.isShrDropVal
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.isShrDropVal
  | .loanMut _ _ | .borrowMut _ _ | .loanShr _ _ | .borrowRes _ _ | .symB _ _ => false
termination_by v => sizeOf v

def SymVal.stripLoans : SymVal → SymVal
  | .loanShr _ inner => inner.stripLoans
  | v => v

def SymVal.stripLoansShr : SymVal → SymVal
  | .loanShr _ inner => inner.stripLoansShr
  | .box inner => .box inner.stripLoansShr
  | .tuple fs => .tuple (fs.attach.map fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.stripLoansShr)
  | .variant tid vid disc fs =>
    .variant tid vid disc (fs.attach.map fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.stripLoansShr)
  | .array elemTy es =>
    .array elemTy (es.attach.map fun ⟨e, he⟩ => have := list_mem_sizeOf_lt he; e.stripLoansShr)
  | .slice elemTy es =>
    .slice elemTy (es.attach.map fun ⟨e, he⟩ => have := list_mem_sizeOf_lt he; e.stripLoansShr)
  | v => v
termination_by v => sizeOf v

theorem SymVal.hasNoLoansOrBorrows_iff (v : SymVal) :
    v.hasNoLoansOrBorrows = true ↔ v.hasLoans = false ∧ v.hasBorrows = false := by
  simp [SymVal.hasNoLoansOrBorrows, Bool.and_eq_true]

theorem SymVal.isPlain_imp_hasNoLoansOrBorrows (v : SymVal) (h : v.isPlain = true) :
    v.hasNoLoansOrBorrows = true := by
  have hp := SymVal.isPlain_imp_isPlainOrBot v h
  simp [SymVal.hasNoLoansOrBorrows, SymVal.isPlainOrBot_imp_hasLoans_false v hp,
    SymVal.isPlainOrBot_imp_hasBorrows_false v hp]

theorem SymVal.isShrDropVal_imp_hasNoLoans (v : SymVal) (h : v.isShrDropVal = true) :
    v.hasLoans = false := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _
  | bot _ | ignored _ | sym _ _ | borrowShr _ _ | borrowFake _ => simp [SymVal.hasLoans]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _ | symB _ _ => simp [SymVal.isShrDropVal] at h
  | box _ ih => simpa [SymVal.hasLoans] using ih (by simpa [SymVal.isShrDropVal] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.isShrDropVal, List.all_eq_true, List.mem_attach, true_implies] at h
    simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩; exact ih f hf (h ⟨f, hf⟩)

def SymVal.containsBorrowShr (ℓ : LLBC.Loan) : SymVal → Bool
  | .borrowShr ℓ' _ => ℓ == ℓ'
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.containsBorrowShr ℓ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.containsBorrowShr ℓ
  | _ => false
termination_by v => sizeOf v

def SymVal.hasAnySymB : SymVal → Bool
  | .symB _ _ => true
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.hasAnySymB
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.hasAnySymB
  | _ => false
termination_by v => sizeOf v

end TypeAndValHelpers

section StateBoolHelpers

namespace AbsProjEntry
def isProjLoans : AbsProjEntry → Bool | .projLoans _ _ _ => true | _ => false
def isProjBorrows : AbsProjEntry → Bool | .projBorrows _ _ _ => true | _ => false
def isLoanMut : AbsProjEntry → Bool | .loanMut _ _ => true | _ => false
def isBorrowMut : AbsProjEntry → Bool | .borrowMut _ _ => true | _ => false
def isLoanShr : AbsProjEntry → Bool | .loanShr _ _ => true | _ => false
def isBorrowShr : AbsProjEntry → Bool | .borrowShr _ _ => true | _ => false
def isSymProj : AbsProjEntry → Bool | .symProj _ _ _ _ => true | _ => false

def containsBorrowShr (ℓ : LLBC.Loan) : AbsProjEntry → Bool
  | .borrowShr ℓ' _ => ℓ == ℓ'
  | .borrowMut _ v | .loanShr _ v => v.containsBorrowShr ℓ
  | _ => false

def hasAnySymB : AbsProjEntry → Bool
  | .projLoans _ _ _ | .projBorrows _ _ _ | .symProj _ _ _ _ => true
  | .borrowMut _ v | .loanShr _ v => v.hasAnySymB
  | _ => false
end AbsProjEntry

namespace RegionAbs
def containsBorrowShr (ℓ : LLBC.Loan) (A : RegionAbs) : Bool := A.entries.any (·.containsBorrowShr ℓ)
end RegionAbs

namespace LocalSlot
def containsSymB (σ : SymId) : LocalSlot → Bool | .dead _ => false | .live v => v.containsSymB σ
def containsBorrowShr (ℓ : LLBC.Loan) : LocalSlot → Bool | .dead _ => false | .live v => v.containsBorrowShr ℓ
end LocalSlot

namespace SymHole
/-- Whether `h` addresses a physical stack/heap location (`localHole` or dereferenced `.borrowMut`/`.box`). -/
def hasPhysicalPlace (h : SymHole) : Bool := h.isLocal || h.insideBorrowMut || h.insideBox
end SymHole

namespace SymState

def hasLoanMut (Ω : SymState) (ℓ : LLBC.Loan) : Bool :=
  Ω.locals.toList.any (fun (_, s) => s.containsLoanMut ℓ) ||
  Ω.anons.toList.any (fun (_, v) => v.containsLoanMut ℓ) ||
  Ω.abs.any (fun A => A.containsLoanMut ℓ)

def hasSym (Ω : SymState) (σ : SymId) : Bool :=
  Ω.locals.toList.any (fun (_, s) => s.containsSym σ) ||
  Ω.anons.toList.any (fun (_, v) => v.containsSym σ) ||
  Ω.abs.any (fun A => A.containsSym σ)

def hasSymB (Ω : SymState) (σ : SymId) : Bool :=
  Ω.locals.toList.any (fun (_, s) => s.containsSymB σ) ||
  Ω.anons.toList.any (fun (_, v) => v.containsSymB σ) ||
  Ω.abs.any (fun A => A.containsSymB σ)

def hasAbsId (Ω : SymState) (aid : AbsId) : Bool := Ω.abs.any (fun A => A.id == aid)

def containsBorrowShr (Ω : SymState) (ℓ : LLBC.Loan) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsBorrowShr ℓ = true) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ v.containsBorrowShr ℓ = true) ∨
  (∃ A ∈ Ω.abs, A.containsBorrowShr ℓ = true)

def hasBorrowShr (Ω : SymState) (ℓ : LLBC.Loan) : Bool :=
  Ω.locals.toList.any (fun (_, s) => s.containsBorrowShr ℓ) ||
  Ω.anons.toList.any (fun (_, v) => v.containsBorrowShr ℓ) ||
  Ω.abs.any (fun A => A.containsBorrowShr ℓ)

def hasSymBOrProjBorrows (Ω : SymState) : Bool :=
  Ω.locals.toList.any (fun (_, s) => match s with | .dead _ => false | .live v => v.hasAnySymB) ||
  Ω.anons.toList.any (fun (_, v) => v.hasAnySymB) ||
  Ω.abs.any (fun A => A.entries.any fun
    | .projBorrows _ _ _ => true
    | .borrowMut _ v | .loanShr _ v => v.hasAnySymB
    | _ => false)

def beq (Ω₁ Ω₂ : SymState) : Bool :=
  (Ω₁.locals.toList == Ω₂.locals.toList) && (Ω₁.anons.toList == Ω₂.anons.toList) &&
  (Ω₁.staticLoans.toList == Ω₂.staticLoans.toList) && (Ω₁.abs == Ω₂.abs)

private theorem extTreeMap_eq_of_toList_eq {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    {m₁ m₂ : Std.ExtTreeMap α β cmp} (h : m₁.toList = m₂.toList) : m₁ = m₂ := by
  apply Std.ExtTreeMap.ext_getElem?; intro k
  have hiff : ∀ v : β, m₁[k]? = some v ↔ m₂[k]? = some v := fun v => by
    rw [← Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some,
        ← Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, h]
  cases h₁ : m₁[k]? with
  | some v => exact ((hiff v).mp h₁).symm
  | none => cases h₂ : m₂[k]? with | none => rfl | some v => have := (hiff v).mpr h₂; rw [h₁] at this; cases this

theorem beq_sound {Ω₁ Ω₂ : SymState} (h : Ω₁.beq Ω₂ = true) : Ω₁ = Ω₂ := by
  simp only [beq, Bool.and_eq_true, beq_iff_eq] at h
  exact SymState.ext (extTreeMap_eq_of_toList_eq h.1.1.1) (extTreeMap_eq_of_toList_eq h.1.1.2)
    (extTreeMap_eq_of_toList_eq h.1.2) h.2

private theorem loc_any_iff (Ω : SymState) (p : SymVal → Bool) (q : LocalSlot → Bool)
    (hq_dead : ∀ ty, q (.dead ty) = false) (hq_live : ∀ v, q (.live v) = p v) :
    Ω.locals.toList.any (fun (_, s) => q s) = true ↔ ∃ x v, Ω.getLocal? x = some (.live v) ∧ p v = true := by
  simp only [List.any_eq_true, getLocal?_eq_some_iff_mem_toList]
  constructor
  · rintro ⟨⟨x, s⟩, hm, hq⟩; cases s with
    | dead ty => exact absurd hq (by rw [hq_dead ty]; decide)
    | live v => exact ⟨x, v, hm, hq_live v ▸ hq⟩
  · rintro ⟨x, v, hm, hp⟩; exact ⟨(x, .live v), hm, (hq_live v).symm ▸ hp⟩

private theorem anon_any_iff (Ω : SymState) (p : SymVal → Bool) :
    Ω.anons.toList.any (fun (_, v) => p v) = true ↔ ∃ u v, Ω.getAnon? u = some v ∧ p v = true := by
  simp only [List.any_eq_true, getAnon?_eq_some_iff_mem_toList]
  exact ⟨fun ⟨⟨u, v⟩, hm, hp⟩ => ⟨u, v, hm, hp⟩, fun ⟨u, v, hm, hp⟩ => ⟨(u, v), hm, hp⟩⟩

theorem hasLoan_iff_containsLoan (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.hasLoan ℓ = true ↔ Ω.containsLoan ℓ := hasLoan_eq_true_iff Ω ℓ

theorem hasLoan_false_iff_loanFresh (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.hasLoan ℓ = false ↔ Ω.LoanFresh ℓ := by
  rw [LoanFresh, ← hasLoan_iff_containsLoan, Bool.not_eq_true]

theorem hasLoanShr_iff_containsLoanShr (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.hasLoanShr ℓ = true ↔ Ω.containsLoanShr ℓ := hasLoanShr_eq_true_iff Ω ℓ

theorem hasBorrowShrRes_iff_containsBorrowShrRes (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.hasBorrowShrRes ℓ = true ↔ Ω.containsBorrowShrRes ℓ := hasBorrowShrRes_eq_true_iff Ω ℓ

theorem hasBorrowShr_iff_containsBorrowShr (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.hasBorrowShr ℓ = true ↔ Ω.containsBorrowShr ℓ := by
  have hloc := loc_any_iff Ω (SymVal.containsBorrowShr ℓ) (LocalSlot.containsBorrowShr ℓ) (fun _ => rfl) (fun _ => rfl)
  have han := anon_any_iff Ω (SymVal.containsBorrowShr ℓ)
  simp only [hasBorrowShr, containsBorrowShr, Bool.or_eq_true, hloc, han, List.any_eq_true, or_assoc]

theorem hasSym_iff_containsSym (Ω : SymState) (σ : SymId) :
    Ω.hasSym σ = true ↔ Ω.containsSym σ := by
  have hloc := loc_any_iff Ω (SymVal.containsSym σ) (LocalSlot.containsSym σ) (fun _ => rfl) (fun _ => rfl)
  have han := anon_any_iff Ω (SymVal.containsSym σ)
  simp only [hasSym, containsSym, Bool.or_eq_true, hloc, han, List.any_eq_true, or_assoc]

theorem hasSym_false_iff_symFresh (Ω : SymState) (σ : SymId) :
    Ω.hasSym σ = false ↔ Ω.SymFresh σ := by
  rw [SymFresh, ← hasSym_iff_containsSym, Bool.not_eq_true]

theorem hasSymB_iff_containsSymB (Ω : SymState) (σ : SymId) :
    Ω.hasSymB σ = true ↔ Ω.containsSymB σ := by
  have hloc := loc_any_iff Ω (SymVal.containsSymB σ) (LocalSlot.containsSymB σ) (fun _ => rfl) (fun _ => rfl)
  have han := anon_any_iff Ω (SymVal.containsSymB σ)
  simp only [hasSymB, containsSymB, Bool.or_eq_true, hloc, han, List.any_eq_true, or_assoc]

theorem hasAbsId_iff_containsAbsId (Ω : SymState) (aid : AbsId) :
    Ω.hasAbsId aid = true ↔ Ω.containsAbsId aid := by simp [hasAbsId, containsAbsId]

theorem hasAbsId_false_iff_absIdFresh (Ω : SymState) (aid : AbsId) :
    Ω.hasAbsId aid = false ↔ Ω.AbsIdFresh aid := by
  rw [AbsIdFresh, ← hasAbsId_iff_containsAbsId, Bool.not_eq_true]

theorem hasLoanMut_iff_containsLoanMut (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.hasLoanMut ℓ = true ↔ Ω.containsLoanMut ℓ := by
  have hloc := loc_any_iff Ω (SymVal.containsLoanMut ℓ) (LocalSlot.containsLoanMut ℓ) (fun _ => rfl) (fun _ => rfl)
  have han := anon_any_iff Ω (SymVal.containsLoanMut ℓ)
  simp only [hasLoanMut, containsLoanMut, Bool.or_eq_true, hloc, han, List.any_eq_true, or_assoc]

theorem hasBorrowMut_iff_containsBorrowMut (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.hasBorrowMut ℓ = true ↔ Ω.containsBorrowMut ℓ := hasBorrowMut_eq_true_iff Ω ℓ

def validSubstLoanBool (Ω : SymState) (ℓ : LLBC.Loan) : Bool :=
  let locs := Ω.locals.toList
  let anons := Ω.anons.toList
  let mutOk :=
    Ω.hasLoanMut ℓ &&
    locs.all (fun (_, s) => match s with | .dead _ => true | .live v => decide (v.countBorrowMut ℓ ≤ 1)) &&
    anons.all (fun (_, v) => decide (v.countBorrowMut ℓ ≤ 1)) &&
    decide (locs.countP (fun (_, s) => s.containsBorrowMut ℓ) ≤ 1) &&
    decide (anons.countP (fun (_, v) => v.containsBorrowMut ℓ) ≤ 1) &&
    (!(locs.any (fun (_, s) => s.containsBorrowMut ℓ) && anons.any (fun (_, v) => v.containsBorrowMut ℓ))) &&
    decide (Ω.absCountBorrowMut ℓ ≤ 1) &&
    (!(locs.any (fun (_, s) => s.containsBorrowMut ℓ)) || decide (Ω.absCountBorrowMut ℓ = 0)) &&
    (!(anons.any (fun (_, v) => v.containsBorrowMut ℓ)) || decide (Ω.absCountBorrowMut ℓ = 0)) &&
    !Ω.hasLoanShr ℓ && !Ω.hasBorrowShrRes ℓ
  (Ω.getStaticLoan? ℓ).isNone &&
  (mutOk || (Ω.hasLoanShr ℓ && !Ω.hasLoanMut ℓ && !Ω.hasBorrowMut ℓ))

private theorem mem_countP_le_one_unique {α : Type} {l : List α} {p : α → Bool}
    (hcp : l.countP p ≤ 1) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b)
    (hpa : p a = true) : p b = false := by
  cases hpb : p b with
  | false => rfl
  | true =>
    exfalso; induction l with
    | nil => cases ha
    | cons x xs ih =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with heq | hb'
        · exact hne heq.symm
        · have := List.countP_pos_iff.mpr ⟨b, hb', hpb⟩
          simp only [List.countP_cons, hpa, ↓reduceIte] at hcp; omega
      · rcases List.mem_cons.mp hb with rfl | hb'
        · have := List.countP_pos_iff.mpr ⟨a, ha', hpa⟩
          simp only [List.countP_cons, hpb, ↓reduceIte] at hcp; omega
        · refine ih ?_ ha' hb'; simp only [List.countP_cons] at hcp; split at hcp <;> omega

theorem validSubstLoan_of_bool {Ω : SymState} {ℓ : LLBC.Loan}
    (h : Ω.validSubstLoanBool ℓ = true) : Ω.ValidSubstLoan ℓ ∧ Ω.getStaticLoan? ℓ = none := by
  simp only [validSubstLoanBool, Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true] at h
  refine ⟨?_, h.1⟩
  rcases h.2 with hm | hs
  · simp only [Bool.not_eq_true', decide_eq_true_eq] at hm
    rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hlm, hlc1⟩, han1⟩, hlcP⟩, hanP⟩, hlocAn⟩, habs1⟩, hlAbs⟩, haAbs⟩, hnls⟩, hnbs⟩
    refine Or.inl ⟨(hasLoanMut_iff_containsLoanMut Ω ℓ).mp hlm,
      ⟨?_, ?_, ?_, ?_, ?_, habs1, ?_, ?_⟩,
      (fun hls => by rw [(hasLoanShr_iff_containsLoanShr Ω ℓ).mpr hls] at hnls; cases hnls),
      (fun hbs => by rw [(hasBorrowShrRes_iff_containsBorrowShrRes Ω ℓ).mpr hbs] at hnbs; cases hnbs)⟩
    · intro x v hx; simpa using List.all_eq_true.mp hlc1 (x, .live v) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
    · intro u v hu; exact of_decide_eq_true (List.all_eq_true.mp han1 (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu))
    · intro x₁ x₂ v₁ v₂ hne hx₁ hx₂ hb₁
      exact mem_countP_le_one_unique hlcP ((Ω.getLocal?_eq_some_iff_mem_toList x₁ (.live v₁)).mp hx₁)
        ((Ω.getLocal?_eq_some_iff_mem_toList x₂ (.live v₂)).mp hx₂) (fun he => hne (Prod.mk.inj he).1) hb₁
    · intro u₁ u₂ v₁ v₂ hne hu₁ hu₂ hb₁
      exact mem_countP_le_one_unique hanP ((Ω.getAnon?_eq_some_iff_mem_toList u₁ v₁).mp hu₁)
        ((Ω.getAnon?_eq_some_iff_mem_toList u₂ v₂).mp hu₂) (fun he => hne (Prod.mk.inj he).1) hb₁
    · intro x u v₁ v₂ hx hu hb₁
      cases h2 : v₂.containsBorrowMut ℓ with
      | false => rfl
      | true =>
        exfalso
        have h1 : Ω.locals.toList.any (fun (_, s) => s.containsBorrowMut ℓ) = true :=
          List.any_eq_true.mpr ⟨(x, .live v₁), (Ω.getLocal?_eq_some_iff_mem_toList x (.live v₁)).mp hx, hb₁⟩
        have h2' : Ω.anons.toList.any (fun (_, v) => v.containsBorrowMut ℓ) = true :=
          List.any_eq_true.mpr ⟨(u, v₂), (Ω.getAnon?_eq_some_iff_mem_toList u v₂).mp hu, h2⟩
        simp [h1, h2'] at hlocAn
    · rintro ⟨⟨x, v, hx, hb⟩, h1⟩
      rcases hlAbs with hlNo | hz
      · have hf := List.any_eq_false.mp hlNo (x, .live v) ((Ω.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
        simp [LocalSlot.containsBorrowMut, hb] at hf
      · omega
    · rintro ⟨⟨u, v, hu, hb⟩, h1⟩
      rcases haAbs with haNo | hz
      · have hf := List.any_eq_false.mp haNo (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
        simp [hb] at hf
      · omega
  · simp only [Bool.not_eq_true'] at hs
    refine Or.inr ⟨(hasLoanShr_iff_containsLoanShr Ω ℓ).mp hs.1.1,
      (fun hlm => by rw [(hasLoanMut_iff_containsLoanMut Ω ℓ).mpr hlm] at hs; cases hs.1.2),
      (fun hbm => by rw [(hasBorrowMut_iff_containsBorrowMut Ω ℓ).mpr hbm] at hs; cases hs.2)⟩

def ValidSubstSymB (Ω : SymState) (σ : SymId) : Prop :=
  ∀ A ∈ Ω.abs, A.canEnd = false → ∀ e ∈ A.entries,
    match e with
    | .projBorrows s _ _ | .symProj s _ _ _ => s ≠ σ
    | _ => True

def validSubstSymBBool (Ω : SymState) (σ : SymId) : Bool :=
  Ω.abs.all fun A => A.canEnd || A.entries.all fun e =>
    match e with
    | .projBorrows s _ _ | .symProj s _ _ _ => s != σ
    | _ => true

theorem validSubstSymB_of_bool {Ω : SymState} {σ : SymId}
    (h : Ω.validSubstSymBBool σ = true) : Ω.ValidSubstSymB σ := by
  intro A hA hcan e he
  have hA' := List.all_eq_true.mp h A hA
  simp only [hcan, Bool.false_or, List.all_eq_true] at hA'
  have he' := hA' e he
  cases e with
  | projBorrows s _ _ | symProj s _ _ _ => simpa [bne_iff_ne] using he'
  | _ => trivial

def dedupParentsAll (Ω : SymState) : SymState :=
  { Ω with abs := Ω.abs.map fun A => { A with parents := A.parents.eraseDups } }

theorem dedupParentsAll_nodup (Ω : SymState) :
    ∀ A ∈ Ω.dedupParentsAll.abs, A.parents.Nodup := by
  intro A hA
  obtain ⟨A₀, _, rfl⟩ := List.mem_map.mp hA
  exact nodup_eraseDups_local _

end SymState

end StateBoolHelpers

/-! ## Section 2: `ToAbs` (`SymVal → List RegionAbs`) & Computable `toAbs?` -/

section ToAbsSection

/-- Enumerate all `(prefix, elem, suffix)` decompositions of a list. -/
def listSplits {α : Type} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (listSplits xs).map fun (pre, y, suf) => (x :: pre, y, suf)

theorem listSplits_mem_spec {α : Type} {xs pre suf : List α} {x : α}
    (h : (pre, x, suf) ∈ listSplits xs) : xs = pre ++ [x] ++ suf := by
  induction xs generalizing pre with
  | nil => simp [listSplits] at h
  | cons y ys ih =>
    simp only [listSplits, List.mem_cons, List.mem_map, Prod.exists] at h
    rcases h with hhead | ⟨pre', z, suf', hm, heq⟩
    · injection hhead with h1 h2; cases h1; injection h2 with h21 h22; cases h21; cases h22; rfl
    · cases heq; rw [ih hm]; simp

mutual
  /-- Value-to-abstraction judgment (`ToAbs krate opaqueAdts v As`): decomposes a borrow/loan-bearing
      `SymVal` into a list of `RegionAbs`es with pairwise distinct `id`s (`'static`/`.erased` region
      abstractions excluded; regionless `regions = []` abstractions allowed). -/
  inductive ToAbs (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
      SymVal → List RegionAbs → Prop where
    | empty {v : SymVal} (hplain : v.hasNoLoansOrBorrows = true) : ToAbs krate opaqueAdts v []
    | borrowFake (ty : SymTy) : ToAbs krate opaqueAdts (.borrowFake ty) []
    | container {v : SymVal} {fs : List SymVal} {As : List RegionAbs}
        (hfs : v = .tuple fs ∨ (∃ tid vid disc, v = .variant tid vid disc fs) ∨
          (∃ ty, v = .array ty fs) ∨ (∃ ty, v = .slice ty fs))
        (hinner : ToAbsList krate opaqueAdts fs As) : ToAbs krate opaqueAdts v As
    | box {v : SymVal} {As : List RegionAbs} (hinner : ToAbs krate opaqueAdts v As) :
        ToAbs krate opaqueAdts (.box v) As
    | sharedBorrow (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (ty : SymTy)
        (hnoErased : regions.all (· != .erased) = true) :
        ToAbs krate opaqueAdts (.borrowShr ℓ ty) [{ id := aid, regions, entries := [.borrowShr ℓ ty] }]
    | sharedLoan (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (snap : SymVal)
        (hnoErased : regions.all (· != .erased) = true)
        (hnoRes : snap.hasResBorrow = false) :
        ToAbs krate opaqueAdts (.loanShr ℓ snap) [{ id := aid, regions, entries := [.loanShr ℓ snap] }]
    | mutLoan (aid : AbsId) (regions : List RegionVar) (ℓ : LLBC.Loan) (ty : SymTy)
        (hnoErased : regions.all (· != .erased) = true) :
        ToAbs krate opaqueAdts (.loanMut ℓ ty) [{ id := aid, regions, entries := [.loanMut ℓ ty] }]
    | mutBorrow {ℓ : LLBC.Loan} {v : SymVal} {As : List RegionAbs} (aid : AbsId)
        (regions : List RegionVar) (ty : SymTy)
        (hinner : ToAbs krate opaqueAdts v As) (hnotMem : aid ∉ As.map RegionAbs.id)
        (hty : valMatchesErasedTy krate opaqueAdts v ty = true)
        (hnoErased : regions.all (· != .erased) = true) :
        ToAbs krate opaqueAdts (.borrowMut ℓ v)
          [{ id := aid, regions, entries := .borrowMut ℓ (.ignored ty) :: As.flatMap RegionAbs.entries }]
    | symB (aid : AbsId) (regions : List RegionVar) (σ : SymId) (ty : SymTy)
        (hbor : ty.hasBorrows = true)
        (hproj : ty.projRegions ≠ [])
        (hnoErased : regions.all (· != .erased) = true) :
        ToAbs krate opaqueAdts (.symB σ ty)
          [{ id := aid, regions, entries := ty.projRegions.map (fun r => .projBorrows σ ty [r]) }]

  inductive ToAbsList (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
      List SymVal → List RegionAbs → Prop where
    | nil : ToAbsList krate opaqueAdts [] []
    | cons {f : SymVal} {fs : List SymVal} {As₁ As₂ : List RegionAbs}
        (hd : ToAbs krate opaqueAdts f As₁) (tl : ToAbsList krate opaqueAdts fs As₂)
        (hdisj : ∀ id ∈ As₁.map RegionAbs.id, id ∉ As₂.map RegionAbs.id) :
        ToAbsList krate opaqueAdts (f :: fs) (As₁ ++ As₂)
end

private theorem nodup_append_of_disj {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hd : ∀ a ∈ xs, a ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    rw [List.nodup_cons] at hx; rw [List.cons_append, List.nodup_cons]
    exact ⟨fun hm => (List.mem_append.mp hm).elim hx.1 (hd x List.mem_cons_self),
      ih hx.2 (fun a ha => hd a (List.mem_cons_of_mem _ ha))⟩

mutual
  theorem ToAbs.nodup_id {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {v : SymVal} {As : List RegionAbs},
        ToAbs krate opaqueAdts v As → (As.map RegionAbs.id).Nodup
    | _, _, .empty _ | _, _, .borrowFake _ => by simp
    | _, _, .container _ h => ToAbsList.nodup_id h
    | _, _, .box h => ToAbs.nodup_id h
    | _, _, .sharedBorrow _ _ _ _ _ | _, _, .sharedLoan _ _ _ _ _ _
    | _, _, .mutLoan _ _ _ _ _ | _, _, .mutBorrow _ _ _ _ _ _ _
    | _, _, .symB _ _ _ _ _ _ _ => by simp

  theorem ToAbsList.nodup_id {krate : Crate} {opaqueAdts : List TypeDeclId} :
      ∀ {fs : List SymVal} {As : List RegionAbs},
        ToAbsList krate opaqueAdts fs As → (As.map RegionAbs.id).Nodup
    | _, _, .nil => by simp
    | _, _, .cons hd tl hdisj => by
      rw [List.map_append]
      exact nodup_append_of_disj (ToAbs.nodup_id hd) (ToAbsList.nodup_id tl) hdisj
end

private def srIntToConstExpr (n : Int) : ConstExpr :=
  { kind := .Integer { ty := .Unsigned .Usize, value := n }, ty := .Scalar (.Integer (.Unsigned .Usize)) }

private def srSubstLLBCConsts (cs : List Int) (ty : Ty) : Ty :=
  if cs.isEmpty then ty
  else substLLBCTy { types := [], constGenerics := cs.map srIntToConstExpr, traitRefs := [], regions := [] } ty

private def srIsPackedTypeDecl (td : TypeDecl) : Bool :=
  td.layouts.any (fun (_, lay) =>
    match lay.repr.alignModif with | some (.Pack _) => true | _ => false) ||
  td.monoLayouts.any (fun (_, ls) =>
    ls.any (fun (_, lay) =>
      match lay.repr.alignModif with | some (.Pack _) => true | _ => false))

private def srIsOpaqueOrPackedAdt (td : TypeDecl) : Bool :=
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
  srIsPackedTypeDecl td

private def srUnwrapPattern : SymTy → SymTy
  | .pattern base _ => srUnwrapPattern base
  | ty => ty

private def srVariantFieldSymTys? (krate : Crate) (opaqueAdts : List TypeDeclId)
    (tyId : TypeDeclId) (vid : VariantId) (disc : Int) : SymTy → Option (List SymTy)
  | .adt tyId' rs ts cs trs =>
    if tyId != tyId' || opaqueAdts.contains tyId then none
    else match (krate.typeDecls[tyId]?).join with
      | none => none
      | some td =>
        if srIsOpaqueOrPackedAdt td then none
        else if rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
                cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses then none
        else match td.kind with
          | .Enum variants =>
            match variants[vid]? with
            | some vd =>
              if vd.discriminant.value == disc then
                (SymTy.ofLLBCTyList? krate 16
                  (vd.fields.map (srSubstLLBCConsts cs ∘ FieldDecl.ty)) 0).map
                  (·.map (SymTy.substGenerics rs ts trs))
              else none
            | none => none
          | _ => none
  | _ => none

private def srCollectTyVarBindings (krate : Crate) :
    Nat → SymTy → SymVal → List (TypeVarId × SymTy) → List (TypeVarId × SymTy)
  | 0, _, _, acc => acc
  | fuel' + 1, .typeVar vid, v, acc =>
    let vty? := v.ty?.orElse fun _ =>
      match v with
      | .variant tyId vid' disc fs =>
        match (krate.typeDecls[tyId]?).join with
        | none => none
        | some td =>
          if td.generics.numConsts != 0 || td.generics.numTraitClauses != 0 then none
          else if td.generics.numTypes == 0 then
            some (.adt tyId (List.replicate td.generics.numRegions .erased) [] [] [])
          else match td.kind with
            | .Enum variants =>
              match variants[vid']? with
              | some vd =>
                if vd.discriminant.value == disc then
                  match SymTy.ofLLBCTyList? krate 16 (vd.fields.map FieldDecl.ty) 0 with
                  | some rawTys =>
                    if rawTys.length != fs.length then none
                    else
                      let bs := (rawTys.zip fs).foldl (fun b (t, f) => srCollectTyVarBindings krate fuel' t f b) []
                      let ts? := (List.range td.generics.numTypes).mapM fun i =>
                        (bs.find? (fun p => p.1 == i)).map Prod.snd
                      ts?.map fun ts => .adt tyId (List.replicate td.generics.numRegions .erased) ts [] []
                  | none => none
                else none
              | none => none
            | _ => none
      | _ => none
    match vty? with
    | some t => (vid, t.eraseAllRegions) :: acc
    | none => acc
  | fuel' + 1, .ref _ innerTy .Mut, .borrowMut _ inner, acc =>
    srCollectTyVarBindings krate fuel' innerTy inner acc
  | _ + 1, .ref _ innerTy .Shared, .borrowShr _ t, acc
  | _ + 1, .ref _ innerTy .Shared, .borrowFake t, acc =>
    match innerTy with
    | .typeVar vid => (vid, t.eraseAllRegions) :: acc
    | _ => acc
  | fuel' + 1, .box innerTy, .box inner, acc =>
    srCollectTyVarBindings krate fuel' innerTy inner acc
  | fuel' + 1, .tuple ts, .tuple vs, acc =>
    if ts.length == vs.length then
      (ts.zip vs).foldl (fun b (t, v') => srCollectTyVarBindings krate fuel' t v' b) acc
    else acc
  | fuel' + 1, .array t _, .array _ vs, acc | fuel' + 1, .slice t, .slice _ vs, acc =>
    vs.foldl (fun b v' => srCollectTyVarBindings krate fuel' t v' b) acc
  | _ + 1, _, _, acc => acc

private def srInferVariantErasedTy? (krate : Crate) : SymVal → Option SymTy
  | .variant tyId vid disc fs =>
    match (krate.typeDecls[tyId]?).join with
    | none => none
    | some td =>
      if td.generics.numConsts != 0 || td.generics.numTraitClauses != 0 then none
      else if td.generics.numTypes == 0 then
        some (.adt tyId (List.replicate td.generics.numRegions .erased) [] [] [])
      else match td.kind with
        | .Enum variants =>
          match variants[vid]? with
          | some vd =>
            if vd.discriminant.value == disc then
              match SymTy.ofLLBCTyList? krate 16 (vd.fields.map FieldDecl.ty) 0 with
              | some rawTys =>
                if rawTys.length != fs.length then none
                else
                  let bs := (rawTys.zip fs).foldl (fun b (t, f) => srCollectTyVarBindings krate 16 t f b) []
                  let ts? := (List.range td.generics.numTypes).mapM fun i =>
                    (bs.find? (fun p => p.1 == i)).map Prod.snd
                  ts?.map fun ts => .adt tyId (List.replicate td.generics.numRegions .erased) ts [] []
              | none => none
            else none
          | none => none
        | _ => none
  | _ => none

private def toAbsListAux (nextId : AbsId) (regions : List RegionVar)
    (fs : List SymVal) (hints : List (Option SymTy))
    (recFn : AbsId → ∀ f ∈ fs, Option SymTy → Option (List RegionAbs × AbsId)) :
    Option (List RegionAbs × AbsId) :=
  match fs with
  | [] => some ([], nextId)
  | f :: rest =>
    match recFn nextId f (.head _) (hints.headD none) with
    | some (As₁, next₁) =>
      match toAbsListAux next₁ regions rest hints.tail (fun id z hz hzHint => recFn id z (.tail _ hz) hzHint) with
      | some (As₂, next₂) => some (As₁ ++ As₂, next₂)
      | none => none
    | none => none

private def toAbsMutEntryTy (inner : SymVal) (ty : SymTy) : SymTy :=
  match inner with | .borrowMut _ _ => ty.eraseAllRegions | _ => ty

/-- Computable `ToAbs` converter threading a monotonically increasing fresh `AbsId` counter
    and an optional `SymTy` hint for `.variant` / `.tuple` / `.borrowMut` decomposition. -/
def toAbs? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (nextId : AbsId) (regions : List RegionVar) (v : SymVal) (tyHint? : Option SymTy := none) :
    Option (List RegionAbs × AbsId) :=
  if !regions.all (· != .erased) then none
  else
    let tyHint? := tyHint?.map srUnwrapPattern
    match v with
    | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _
    | .bot _ | .sym _ _ | .ignored _ | .borrowFake _ => some ([], nextId)
    | .borrowRes _ _ => none
    | .borrowShr ℓ ty => some ([{ id := nextId, regions, entries := [.borrowShr ℓ ty] }], nextId + 1)
    | .loanShr ℓ snap =>
      if !snap.hasResBorrow then
        some ([{ id := nextId, regions, entries := [.loanShr ℓ snap] }], nextId + 1)
      else none
    | .loanMut ℓ ty => some ([{ id := nextId, regions, entries := [.loanMut ℓ ty] }], nextId + 1)
    | .borrowMut ℓ inner =>
      let innerTy? :=
        (match tyHint? with | some (.ref _ t .Mut) => some t | _ => none)
          |>.orElse (fun _ => inner.ty?)
          |>.orElse (fun _ => srInferVariantErasedTy? krate inner)
      match innerTy? with
      | some ty =>
        if valMatchesErasedTy krate opaqueAdts inner ty then
          (toAbs? krate opaqueAdts (nextId + 1) regions inner (some ty)).map fun (As, nextId') =>
            ([{ id := nextId, regions, entries := .borrowMut ℓ (.ignored (toAbsMutEntryTy inner ty)) :: As.flatMap RegionAbs.entries }], nextId')
        else none
      | none => none
    | .symB σ ty =>
      if ty.hasBorrows && !ty.projRegions.isEmpty then
        some ([{ id := nextId, regions, entries := ty.projRegions.map (fun r => .projBorrows σ ty [r]) }], nextId + 1)
      else none
    | .box inner =>
      let innerHint? := match tyHint? with | some (.box t) => some t | _ => none
      toAbs? krate opaqueAdts nextId regions inner innerHint?
    | .tuple fs =>
      let hints := match tyHint? with
        | some (.tuple ts) => if ts.length == fs.length then ts.map some else []
        | some (.adt tyId rs ts cs trs) =>
          match structAdtFields? krate opaqueAdts tyId rs ts cs trs with
          | some (none, fts) => if fts.length == fs.length then fts.map some else []
          | _ => []
        | _ => []
      toAbsListAux nextId regions fs hints (fun id f hf h? =>
        have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
        toAbs? krate opaqueAdts id regions f h?)
    | .variant tyId vid disc fs =>
      let hints := match tyHint? with
        | some t =>
          match srVariantFieldSymTys? krate opaqueAdts tyId vid disc t with
          | some fts => if fts.length == fs.length then fts.map some else []
          | none => []
        | none => []
      toAbsListAux nextId regions fs hints (fun id f hf h? =>
        have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
        toAbs? krate opaqueAdts id regions f h?)
    | .array _ fs =>
      let hints := match tyHint? with
        | some (.array t _) => List.replicate fs.length (some t)
        | _ => []
      toAbsListAux nextId regions fs hints (fun id f hf h? =>
        have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
        toAbs? krate opaqueAdts id regions f h?)
    | .slice _ fs =>
      let hints := match tyHint? with
        | some (.slice t) => List.replicate fs.length (some t)
        | _ => []
      toAbsListAux nextId regions fs hints (fun id f hf h? =>
        have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
        toAbs? krate opaqueAdts id regions f h?)
termination_by sizeOf v

private theorem toAbsListAux_spec {krate : Crate} {opaqueAdts : List TypeDeclId}
    {nextId₀ nextId₁ : AbsId} {regions : List RegionVar}
    {fs : List SymVal} {hints : List (Option SymTy)}
    {recFn : AbsId → ∀ f ∈ fs, Option SymTy → Option (List RegionAbs × AbsId)}
    {As : List RegionAbs}
    (hrec : ∀ id f hf h? As' id', recFn id f hf h? = some (As', id') →
      ToAbs krate opaqueAdts f As' ∧ id ≤ id' ∧ (∀ a ∈ As'.map RegionAbs.id, id ≤ a ∧ a < id'))
    (h : toAbsListAux nextId₀ regions fs hints recFn = some (As, nextId₁)) :
    ToAbsList krate opaqueAdts fs As ∧ nextId₀ ≤ nextId₁ ∧
    (∀ a ∈ As.map RegionAbs.id, nextId₀ ≤ a ∧ a < nextId₁) := by
  induction fs generalizing nextId₀ nextId₁ hints As with
  | nil => simp only [toAbsListAux, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨.nil, Nat.le_refl _, by simp⟩
  | cons f rest ih =>
    dsimp only [toAbsListAux] at h
    cases hf₁ : recFn nextId₀ f (.head _) (hints.headD none) with
    | none => rw [hf₁] at h; cases h
    | some p₁ =>
      rcases p₁ with ⟨As₁, next₁⟩; rw [hf₁] at h; dsimp only at h
      cases htl : toAbsListAux next₁ regions rest hints.tail (fun id z hz hzHint => recFn id z (.tail _ hz) hzHint) with
      | none => rw [htl] at h; cases h
      | some p₂ =>
        rcases p₂ with ⟨As₂, next₂⟩
        rw [htl] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
        obtain ⟨hto₁, hle₁, hrng₁⟩ := hrec nextId₀ f (.head _) (hints.headD none) As₁ next₁ hf₁
        obtain ⟨htoR, hleR, hrngR⟩ := ih (fun id z hz => hrec id z (.tail _ hz)) htl
        refine ⟨.cons hto₁ htoR (fun id hid hm₂ => Nat.not_lt_of_ge (hrngR id hm₂).1 (hrng₁ id hid).2),
          Nat.le_trans hle₁ hleR, fun a ha => ?_⟩
        rw [List.map_append, List.mem_append] at ha
        rcases ha with ha₁ | ha₂
        · exact ⟨(hrng₁ a ha₁).1, Nat.lt_of_lt_of_le (hrng₁ a ha₁).2 hleR⟩
        · exact ⟨Nat.le_trans hle₁ (hrngR a ha₂).1, (hrngR a ha₂).2⟩

private theorem sr_map_attach_eq {α β : Type _} (xs : List α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg (f x :: ·) ih

private theorem sr_map_attach_snd_eq {α β γ : Type _} (xs : List (α × β)) (f : β → γ) :
    (xs.attach.map fun ⟨⟨a, b⟩, _⟩ => (a, f b)) = xs.map fun (a, b) => (a, f b) := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg ((p.1, f p.2) :: ·) ih

private def SymTraitRef.eraseAllRegions (tr : SymTraitRef) : SymTraitRef :=
  tr.substRegion (fun _ => .erased)

mutual
  private theorem eraseAllRegions_tr_idem (tr : SymTraitRef) :
      tr.eraseAllRegions.eraseAllRegions = tr.eraseAllRegions := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.eraseAllRegions, SymTraitRef.substRegion]
    | parentClause b _ =>
      dsimp only [SymTraitRef.eraseAllRegions]; rw [SymTraitRef.substRegion, SymTraitRef.substRegion]
      exact congrArg (SymTraitRef.parentClause · _) (eraseAllRegions_tr_idem b)
    | itemClause b _ _ =>
      dsimp only [SymTraitRef.eraseAllRegions]; rw [SymTraitRef.substRegion, SymTraitRef.substRegion]
      exact congrArg (fun x => SymTraitRef.itemClause x _ _) (eraseAllRegions_tr_idem b)
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.eraseAllRegions, SymTraitRef.substRegion, sr_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTraitRef.traitImpl id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs ts cs trs t ht; eraseAllRegions_ty_idem t))
        (List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs ts cs trs r hr; eraseAllRegions_tr_idem r)
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.eraseAllRegions, SymTraitRef.substRegion, sr_map_attach_snd_eq, List.map_map, Function.comp_def]
      congr 1; refine List.map_congr_left fun ⟨a, t⟩ ht => ?_
      have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
      exact Prod.ext rfl (eraseAllRegions_ty_idem t)
  termination_by sizeOf tr

  private theorem eraseAllRegions_ty_idem (t : SymTy) :
      t.eraseAllRegions.eraseAllRegions = t.eraseAllRegions := by
    cases t with
    | scalar _ | typeVar _ | never => simp [SymTy.eraseAllRegions, SymTy.substRegion]
    | fnDef _ _ => simp [SymTy.eraseAllRegions, SymTy.substRegion, List.map_map, Function.comp_def]
    | tuple elems =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, sr_map_attach_eq, List.map_map, Function.comp_def]
      congr 1; exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; eraseAllRegions_ty_idem e
    | array e _ =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion, SymTy.substRegion]
      exact congrArg (SymTy.array · _) (eraseAllRegions_ty_idem e)
    | slice e =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion, SymTy.substRegion]
      exact congrArg SymTy.slice (eraseAllRegions_ty_idem e)
    | box e =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion, SymTy.substRegion]
      exact congrArg SymTy.box (eraseAllRegions_ty_idem e)
    | ref _ e _ =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion, SymTy.substRegion]
      exact congrArg (fun x => SymTy.ref .erased x _) (eraseAllRegions_ty_idem e)
    | rawPtr e _ =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion, SymTy.substRegion]
      exact congrArg (SymTy.rawPtr · _) (eraseAllRegions_ty_idem e)
    | pattern e _ =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion, SymTy.substRegion]
      exact congrArg (SymTy.pattern · _) (eraseAllRegions_ty_idem e)
    | fnPtr inputs output =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, sr_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; eraseAllRegions_ty_idem e)) (eraseAllRegions_ty_idem output)
    | adt id rs ts cs trs =>
      simp only [SymTy.eraseAllRegions, SymTy.substRegion, sr_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTy.adt id (rs.map fun _ => .erased) x cs)
        (List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs ts cs trs e he; eraseAllRegions_ty_idem e))
        (List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs ts cs trs r hr; eraseAllRegions_tr_idem r)
    | traitType tr _ =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion, SymTy.substRegion]
      exact congrArg (SymTy.traitType · _) (eraseAllRegions_tr_idem tr)
  termination_by sizeOf t
end

mutual
  private theorem eraseAllRegions_tr_substGenerics (rs : List RegionVar) (ts : List SymTy) (trs : List SymTraitRef)
      (tr : SymTraitRef) :
      (tr.substGenerics (rs.map fun _ => .erased) (ts.map SymTy.eraseAllRegions) (trs.map SymTraitRef.eraseAllRegions)).eraseAllRegions =
        (tr.substGenerics rs ts trs).eraseAllRegions := by
    cases tr with
    | clause cid =>
      simp only [SymTraitRef.substGenerics, List.getElem?_map]
      cases trs[cid]? with
      | none => simp [SymTraitRef.eraseAllRegions, SymTraitRef.substRegion]
      | some v => exact eraseAllRegions_tr_idem v
    | selfId => simp [SymTraitRef.substGenerics, SymTraitRef.eraseAllRegions, SymTraitRef.substRegion]
    | parentClause b _ =>
      dsimp only [SymTraitRef.eraseAllRegions]; rw [SymTraitRef.substGenerics, SymTraitRef.substGenerics, SymTraitRef.substRegion, SymTraitRef.substRegion]
      exact congrArg (SymTraitRef.parentClause · _) (eraseAllRegions_tr_substGenerics rs ts trs b)
    | itemClause b _ _ =>
      dsimp only [SymTraitRef.eraseAllRegions]; rw [SymTraitRef.substGenerics, SymTraitRef.substGenerics, SymTraitRef.substRegion, SymTraitRef.substRegion]
      exact congrArg (fun x => SymTraitRef.itemClause x _ _) (eraseAllRegions_tr_substGenerics rs ts trs b)
    | traitImpl id rs' ts' cs' trs' =>
      simp only [SymTraitRef.substGenerics, SymTraitRef.eraseAllRegions, SymTraitRef.substRegion, sr_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTraitRef.traitImpl id (rs'.map fun _ => .erased) x cs')
        (List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs' ts' cs' trs' t ht; eraseAllRegions_ty_substGenerics rs ts trs t))
        (List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs' ts' cs' trs' r hr; eraseAllRegions_tr_substGenerics rs ts trs r)
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.substGenerics, SymTraitRef.eraseAllRegions, SymTraitRef.substRegion, sr_map_attach_snd_eq, List.map_map, Function.comp_def]
      congr 1; refine List.map_congr_left fun ⟨a, t⟩ ht => ?_
      have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
      exact Prod.ext rfl (eraseAllRegions_ty_substGenerics rs ts trs t)
  termination_by sizeOf tr

  private theorem eraseAllRegions_ty_substGenerics (rs : List RegionVar) (ts : List SymTy) (trs : List SymTraitRef)
      (t : SymTy) :
      (t.substGenerics (rs.map fun _ => .erased) (ts.map SymTy.eraseAllRegions) (trs.map SymTraitRef.eraseAllRegions)).eraseAllRegions =
        (t.substGenerics rs ts trs).eraseAllRegions := by
    cases t with
    | scalar _ | never => simp [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion]
    | fnDef _ _ => simp [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion, List.map_map, Function.comp_def]
    | typeVar vid =>
      simp only [SymTy.substGenerics, List.getElem?_map]
      cases ts[vid]? with
      | none => simp [SymTy.eraseAllRegions, SymTy.substRegion]
      | some v => exact eraseAllRegions_ty_idem v
    | tuple elems =>
      simp only [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion, sr_map_attach_eq, List.map_map, Function.comp_def]
      congr 1; exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; eraseAllRegions_ty_substGenerics rs ts trs e
    | array e _ =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substGenerics, SymTy.substGenerics, SymTy.substRegion, SymTy.substRegion]
      exact congrArg (SymTy.array · _) (eraseAllRegions_ty_substGenerics rs ts trs e)
    | slice e =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substGenerics, SymTy.substGenerics, SymTy.substRegion, SymTy.substRegion]
      exact congrArg SymTy.slice (eraseAllRegions_ty_substGenerics rs ts trs e)
    | box e =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substGenerics, SymTy.substGenerics, SymTy.substRegion, SymTy.substRegion]
      exact congrArg SymTy.box (eraseAllRegions_ty_substGenerics rs ts trs e)
    | ref ρ e _ =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substGenerics, SymTy.substGenerics, SymTy.substRegion, SymTy.substRegion]
      exact congrArg (fun x => SymTy.ref .erased x _) (eraseAllRegions_ty_substGenerics rs ts trs e)
    | rawPtr e _ =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substGenerics, SymTy.substGenerics, SymTy.substRegion, SymTy.substRegion]
      exact congrArg (SymTy.rawPtr · _) (eraseAllRegions_ty_substGenerics rs ts trs e)
    | pattern e _ =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substGenerics, SymTy.substGenerics, SymTy.substRegion, SymTy.substRegion]
      exact congrArg (SymTy.pattern · _) (eraseAllRegions_ty_substGenerics rs ts trs e)
    | fnPtr inputs output =>
      simp only [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion, sr_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he =>
        have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; eraseAllRegions_ty_substGenerics rs ts trs e))
        (eraseAllRegions_ty_substGenerics rs ts trs output)
    | adt id rs' ts' cs' trs' =>
      simp only [SymTy.substGenerics, SymTy.eraseAllRegions, SymTy.substRegion, sr_map_attach_eq, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTy.adt id (rs'.map fun _ => .erased) x cs')
        (List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs' ts' cs' trs' e he; eraseAllRegions_ty_substGenerics rs ts trs e))
        (List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs' ts' cs' trs' r hr; eraseAllRegions_tr_substGenerics rs ts trs r)
    | traitType tr _ =>
      dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substGenerics, SymTy.substGenerics, SymTy.substRegion, SymTy.substRegion]
      exact congrArg (SymTy.traitType · _) (eraseAllRegions_tr_substGenerics rs ts trs tr)
  termination_by sizeOf t
end

private theorem valMatchesErasedTy_eraseAllRegions {krate : Crate} {opaqueAdts : List TypeDeclId} :
    ∀ (fuel : Nat) (v : SymVal) (ty : SymTy),
      valMatchesErasedTy krate opaqueAdts v ty.eraseAllRegions fuel =
        valMatchesErasedTy krate opaqueAdts v ty fuel
  | 0, _, _ => rfl
  | fuel' + 1, v, ty => by
    have heq_right : ∀ a b : SymTy,
        eqErasedRegionsB a b.eraseAllRegions = eqErasedRegionsB a b := fun a b => by
      dsimp only [eqErasedRegionsB]
      change (a.eraseAllRegions == b.eraseAllRegions.eraseAllRegions) = (a.eraseAllRegions == b.eraseAllRegions)
      rw [eraseAllRegions_ty_idem]
    cases ty with
    | pattern base pat =>
      have h1 : (SymTy.pattern base pat).eraseAllRegions = .pattern base.eraseAllRegions pat := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion]
      rw [h1, valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
      rw [valMatchesErasedTy_eraseAllRegions fuel' v base]
      congr 1; cases v <;> try rfl
      all_goals dsimp only; rw [← h1, heq_right]
    | scalar s =>
      have h1 : (SymTy.scalar s).eraseAllRegions = .scalar s := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion]
      rw [h1]
    | fnDef fp rs =>
      have h1 : (SymTy.fnDef fp rs).eraseAllRegions = .fnDef fp (rs.map fun _ => .erased) := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion]
      rw [h1]
      cases v with
      | loanShr _ snap =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [← h1]; exact valMatchesErasedTy_eraseAllRegions fuel' snap (.fnDef fp rs)
      | _ =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try rfl
        all_goals rw [← h1, heq_right]
    | rawPtr innerTy' rk =>
      have h1 : (SymTy.rawPtr innerTy' rk).eraseAllRegions = .rawPtr innerTy'.eraseAllRegions rk := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion]
      rw [h1]
      cases v with
      | boxDerefPtr _ t =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        exact heq_right t innerTy'
      | loanShr _ snap =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [← h1]; exact valMatchesErasedTy_eraseAllRegions fuel' snap (.rawPtr innerTy' rk)
      | _ =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try rfl
        all_goals rw [← h1, heq_right]
    | tuple ts =>
      have h1 : (SymTy.tuple ts).eraseAllRegions = .tuple (ts.map SymTy.eraseAllRegions) := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion, sr_map_attach_eq]; rfl
      rw [h1]
      cases v with
      | tuple fs =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        simp only [List.length_map, List.zip_map_right, List.all_map, Function.comp_def]
        exact congrArg (fs.length == ts.length && ·)
          (congrArg (fs.zip ts).all (funext fun ⟨f, t⟩ => valMatchesErasedTy_eraseAllRegions fuel' f t))
      | loanShr _ snap =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [← h1]; exact valMatchesErasedTy_eraseAllRegions fuel' snap (.tuple ts)
      | _ =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try rfl
        all_goals rw [← h1, heq_right]
    | array et' len =>
      have h1 : (SymTy.array et' len).eraseAllRegions = .array et'.eraseAllRegions len := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion]
      rw [h1]
      cases v with
      | array et es =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [heq_right et et']
        exact congrArg (_ && ·)
          (congrArg es.all (funext fun e => valMatchesErasedTy_eraseAllRegions fuel' e et'))
      | loanShr _ snap =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [← h1]; exact valMatchesErasedTy_eraseAllRegions fuel' snap (.array et' len)
      | _ =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try rfl
        all_goals rw [← h1, heq_right]
    | slice et' =>
      have h1 : (SymTy.slice et').eraseAllRegions = .slice et'.eraseAllRegions := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion]
      rw [h1]
      cases v with
      | slice et es =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [heq_right et et']
        exact congrArg (_ && ·)
          (congrArg es.all (funext fun e => valMatchesErasedTy_eraseAllRegions fuel' e et'))
      | loanShr _ snap =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [← h1]; exact valMatchesErasedTy_eraseAllRegions fuel' snap (.slice et')
      | _ =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try rfl
        all_goals rw [← h1, heq_right]
    | box innerTy =>
      have h1 : (SymTy.box innerTy).eraseAllRegions = .box innerTy.eraseAllRegions := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion]
      rw [h1]
      cases v with
      | box inner =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        exact valMatchesErasedTy_eraseAllRegions fuel' inner innerTy
      | loanShr _ snap =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [← h1]; exact valMatchesErasedTy_eraseAllRegions fuel' snap (.box innerTy)
      | _ =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try rfl
        all_goals rw [← h1, heq_right]
    | ref ρ t' kd =>
      have h1 : (SymTy.ref ρ t' kd).eraseAllRegions = .ref .erased t'.eraseAllRegions kd := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion]
      rw [h1]
      cases kd <;> cases v with
      | borrowShr _ t | borrowFake t =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try exact heq_right t t'
      | borrowRes _ t =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try exact heq_right t t'
      | borrowMut _ inner =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try exact valMatchesErasedTy_eraseAllRegions fuel' inner t'
      | loanShr _ snap =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [← h1]; exact valMatchesErasedTy_eraseAllRegions fuel' snap (.ref ρ t' _)
      | _ =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try rfl
        all_goals rw [← h1, heq_right]
    | adt tyId rs ts cs trs =>
      have h1 : (SymTy.adt tyId rs ts cs trs).eraseAllRegions =
          .adt tyId (rs.map fun _ => .erased) (ts.map SymTy.eraseAllRegions) cs (trs.map SymTraitRef.eraseAllRegions) := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion, sr_map_attach_eq, sr_map_attach_eq]; rfl
      rw [h1]
      cases v with
      | tuple fs =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [List.length_map, List.length_map, List.length_map]
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        rename_i rawTys hraw
        rw [List.length_map, List.length_map]
        have heq_f : ∀ (fs : List SymVal),
            (fs.zip (rawTys.map (SymTy.substGenerics (List.map (fun _ => .erased) rs)
              (List.map SymTy.eraseAllRegions ts) (List.map SymTraitRef.eraseAllRegions trs)))).all
              (fun (f, t) => valMatchesErasedTy krate opaqueAdts f t fuel') =
            (fs.zip (rawTys.map (SymTy.substGenerics rs ts trs))).all
              (fun (f, t) => valMatchesErasedTy krate opaqueAdts f t fuel') := fun fs => by
          rw [List.zip_map_right, List.zip_map_right, List.all_map, List.all_map]
          refine congrArg (fs.zip rawTys).all (funext fun ⟨f, r⟩ => ?_)
          simp only [Function.comp_def, Prod.map_apply, id_eq]
          rw [← valMatchesErasedTy_eraseAllRegions fuel' f,
              ← valMatchesErasedTy_eraseAllRegions fuel' f (r.substGenerics rs ts trs)]
          exact congrArg (fun x => valMatchesErasedTy krate opaqueAdts f x fuel')
            (eraseAllRegions_ty_substGenerics rs ts trs r)
        exact congrArg (_ && ·) (heq_f _)
      | variant tyId' vid disc fs =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [List.length_map, List.length_map, List.length_map]
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        split <;> try rfl
        rename_i rawTys hraw
        rw [List.length_map, List.length_map]
        have heq_f : ∀ (fs : List SymVal),
            (fs.zip (rawTys.map (SymTy.substGenerics (List.map (fun _ => .erased) rs)
              (List.map SymTy.eraseAllRegions ts) (List.map SymTraitRef.eraseAllRegions trs)))).all
              (fun (f, t) => valMatchesErasedTy krate opaqueAdts f t fuel') =
            (fs.zip (rawTys.map (SymTy.substGenerics rs ts trs))).all
              (fun (f, t) => valMatchesErasedTy krate opaqueAdts f t fuel') := fun fs => by
          rw [List.zip_map_right, List.zip_map_right, List.all_map, List.all_map]
          refine congrArg (fs.zip rawTys).all (funext fun ⟨f, r⟩ => ?_)
          simp only [Function.comp_def, Prod.map_apply, id_eq]
          rw [← valMatchesErasedTy_eraseAllRegions fuel' f,
              ← valMatchesErasedTy_eraseAllRegions fuel' f (r.substGenerics rs ts trs)]
          exact congrArg (fun x => valMatchesErasedTy krate opaqueAdts f x fuel')
            (eraseAllRegions_ty_substGenerics rs ts trs r)
        exact congrArg (_ && ·) (heq_f _)
      | loanShr _ snap =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [← h1]; exact valMatchesErasedTy_eraseAllRegions fuel' snap (.adt tyId rs ts cs trs)
      | _ =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try rfl
        all_goals rw [← h1, heq_right]
    | fnPtr inputs output =>
      have h1 : (SymTy.fnPtr inputs output).eraseAllRegions =
          .fnPtr (inputs.map SymTy.eraseAllRegions) output.eraseAllRegions := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion, sr_map_attach_eq]; rfl
      rw [h1]
      cases v with
      | loanShr _ snap =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [← h1]; exact valMatchesErasedTy_eraseAllRegions fuel' snap (.fnPtr inputs output)
      | _ =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try rfl
        all_goals rw [← h1, heq_right]
    | typeVar vid =>
      have h1 : (SymTy.typeVar vid).eraseAllRegions = .typeVar vid := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion]
      rw [h1]
    | traitType tr aid =>
      have h1 : (SymTy.traitType tr aid).eraseAllRegions = .traitType tr.eraseAllRegions aid := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion]; rfl
      rw [h1]
      cases v with
      | loanShr _ snap =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; dsimp only
        rw [← h1]; exact valMatchesErasedTy_eraseAllRegions fuel' snap (.traitType tr aid)
      | _ =>
        rw [valMatchesErasedTy.eq_def, valMatchesErasedTy.eq_def]; try dsimp only
        try rfl
        all_goals rw [← h1, heq_right]
    | never =>
      have h1 : SymTy.never.eraseAllRegions = .never := by
        dsimp only [SymTy.eraseAllRegions]; rw [SymTy.substRegion]
      rw [h1]

theorem toAbs?_spec {krate : Crate} {opaqueAdts : List TypeDeclId}
    {nextId₀ nextId₁ : AbsId} {regions : List RegionVar}
    {v : SymVal} {tyHint? : Option SymTy} {As : List RegionAbs}
    (h : toAbs? krate opaqueAdts nextId₀ regions v tyHint? = some (As, nextId₁)) :
    ToAbs krate opaqueAdts v As ∧ nextId₀ ≤ nextId₁ ∧
    (∀ id ∈ As.map RegionAbs.id, nextId₀ ≤ id ∧ id < nextId₁) := by
  cases hreg : regions.all (· != .erased)
  · rw [toAbs?.eq_def] at h; simp [hreg] at h
  · induction v using SymVal.ind generalizing nextId₀ nextId₁ tyHint? As with
    | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ | ignored _ =>
      rw [toAbs?.eq_def] at h; simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨.empty (by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]), Nat.le_refl _, by simp⟩
    | borrowFake ty =>
      rw [toAbs?.eq_def] at h; simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨.borrowFake ty, Nat.le_refl _, by simp⟩
    | borrowRes _ _ =>
      rw [toAbs?.eq_def] at h; simp [hreg] at h
    | borrowShr ℓ ty =>
      rw [toAbs?.eq_def] at h; simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨.sharedBorrow nextId₀ regions ℓ ty hreg, Nat.le_succ _,
        fun id hid => by simp at hid; subst hid; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
    | loanShr ℓ snap _ =>
      rw [toAbs?.eq_def] at h; simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> try contradiction
      rename_i hnoRes; simp only [Bool.not_eq_true'] at hnoRes
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨.sharedLoan nextId₀ regions ℓ snap hreg hnoRes, Nat.le_succ _,
        fun id hid => by simp at hid; subst hid; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
    | loanMut ℓ ty =>
      rw [toAbs?.eq_def] at h; simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨.mutLoan nextId₀ regions ℓ ty hreg, Nat.le_succ _,
        fun id hid => by simp at hid; subst hid; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
    | borrowMut ℓ inner ih =>
      rw [toAbs?.eq_def] at h; simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> try contradiction
      rename_i ty hty
      split at h <;> try contradiction
      rename_i hmatch
      simp only [Option.map_eq_some_iff, Prod.exists] at h
      rcases h with ⟨As_i, next_i, hrec, rfl, rfl⟩
      obtain ⟨hi_to, hi_le, hi_rng⟩ := ih hrec
      have hnotMem : nextId₀ ∉ As_i.map RegionAbs.id := fun hm => Nat.not_succ_le_self _ (hi_rng nextId₀ hm).1
      have hmatch' : valMatchesErasedTy krate opaqueAdts inner (toAbsMutEntryTy inner ty) = true := by
        cases inner with
        | borrowMut _ _ => simpa [toAbsMutEntryTy, valMatchesErasedTy_eraseAllRegions] using hmatch
        | _ => exact hmatch
      refine ⟨.mutBorrow nextId₀ regions (toAbsMutEntryTy inner ty) hi_to hnotMem hmatch' hreg,
        Nat.le_trans (Nat.le_succ _) hi_le,
        fun id hid => by simp at hid; subst hid; exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hi_le⟩⟩
    | symB σ ty =>
      rw [toAbs?.eq_def] at h; simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> try contradiction
      rename_i hcond; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      exact ⟨.symB nextId₀ regions σ ty hcond.1 (by intro hnil; simp [hnil] at hcond) hreg, Nat.le_succ _,
        fun id hid => by simp at hid; subst hid; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
    | box inner ih =>
      rw [toAbs?.eq_def] at h; simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨h1, h2, h3⟩ := ih h; exact ⟨.box h1, h2, h3⟩
    | tuple fs ih =>
      rw [toAbs?.eq_def] at h; simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hs := toAbsListAux_spec (fun id f hf h? As' id' hf' => ih f hf hf') h
      exact ⟨.container (Or.inl rfl) hs.1, hs.2.1, hs.2.2⟩
    | variant _ _ _ fs ih =>
      rw [toAbs?.eq_def] at h; simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hs := toAbsListAux_spec (fun id f hf h? As' id' hf' => ih f hf hf') h
      exact ⟨.container (Or.inr (Or.inl ⟨_, _, _, rfl⟩)) hs.1, hs.2.1, hs.2.2⟩
    | array _ fs ih =>
      rw [toAbs?.eq_def] at h; simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hs := toAbsListAux_spec (fun id f hf h? As' id' hf' => ih f hf hf') h
      exact ⟨.container (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))) hs.1, hs.2.1, hs.2.2⟩
    | slice _ fs ih =>
      rw [toAbs?.eq_def] at h; simp only [hreg, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hs := toAbsListAux_spec (fun id f hf h? As' id' hf' => ih f hf hf') h
      exact ⟨.container (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))) hs.1, hs.2.1, hs.2.2⟩

end ToAbsSection

/-! ## Section 3: Abstraction Merging (`MergeAbs`), Atomic Multi-Kind Cancellation, & Marked Collapse -/

section MergeAbsSection

/-- Acyclic region abstraction merge judgment `MergeAbs A₁ A₂ A_merged` with atomic
    multi-kind cancellation (`mutCancel`, `shrCancel`, `projCancel`). -/
inductive MergeAbs : RegionAbs → RegionAbs → RegionAbs → Prop where
  | union (A₁ A₂ : RegionAbs) (newId : AbsId) (hne : A₁.id ≠ A₂.id)
      (hwaits : A₁.id ∉ A₂.parents ∧ A₂.id ∉ A₁.parents)
      (hnoErased : A₁.regions.all (· != .erased) = true ∧ A₂.regions.all (· != .erased) = true) :
      MergeAbs A₁ A₂
        { id := newId, regions := (A₁.regions ++ A₂.regions).eraseDups
          parents := ((A₁.parents ++ A₂.parents).filter (fun id => id != A₁.id && id != A₂.id && id != newId)).eraseDups
          entries := A₁.entries ++ A₂.entries, canEnd := A₁.canEnd && A₂.canEnd }
  | mutCancel {A₁ A₂ A : RegionAbs} {ℓ : LLBC.Loan} {ty : SymTy} {v : SymVal} {pre₁ suf₁ pre₂ suf₂ : List AbsProjEntry}
      (hes₁ : A₁.entries = pre₁ ++ [.loanMut ℓ ty] ++ suf₁)
      (hes₂ : A₂.entries = pre₂ ++ [.borrowMut ℓ v] ++ suf₂)
      (hplain : v.hasNoLoansOrBorrows = true)
      (hmerge : MergeAbs { A₁ with entries := pre₁ ++ suf₁ } { A₂ with entries := pre₂ ++ suf₂ } A) :
      MergeAbs A₁ A₂ A
  | shrCancel {A₁ A₂ A : RegionAbs} {ℓ : LLBC.Loan} {snap : SymVal} {ty : SymTy} {pre₂ suf₂ : List AbsProjEntry}
      (hloan : .loanShr ℓ snap ∈ A₁.entries)
      (hes₂ : A₂.entries = pre₂ ++ [.borrowShr ℓ ty] ++ suf₂)
      (hmerge : MergeAbs A₁ { A₂ with entries := pre₂ ++ suf₂ } A) :
      MergeAbs A₁ A₂ A
  | projCancel {A₁ A₂ A : RegionAbs} {σ : SymId} {τ₁ τ₂ : SymTy} {R₁ R₂ : List RegionVar}
      {pre₁ suf₁ pre₂ suf₂ : List AbsProjEntry}
      (hes₁ : A₁.entries = pre₁ ++ [.projLoans σ τ₁ R₁] ++ suf₁)
      (hes₂ : A₂.entries = pre₂ ++ [.projBorrows σ τ₂ R₂] ++ suf₂)
      (hmatch : projMaskMatch τ₁ R₁ τ₂ R₂ = true)
      (hmerge : MergeAbs { A₁ with entries := pre₁ ++ suf₁ } { A₂ with entries := pre₂ ++ suf₂ } A) :
      MergeAbs A₁ A₂ A

def cancelMatchingProjsStep? (es₁ es₂ : List AbsProjEntry) : Option (List AbsProjEntry × List AbsProjEntry) :=
  (listSplits es₁).findSome? fun (pre₁, e₁, suf₁) =>
    match e₁ with
    | .projLoans σ τ₁ R₁ =>
      (listSplits es₂).findSome? fun (pre₂, e₂, suf₂) =>
        match e₂ with
        | .projBorrows σ' τ₂ R₂ =>
          if σ' == σ && projMaskMatch τ₁ R₁ τ₂ R₂ then some (pre₁ ++ suf₁, pre₂ ++ suf₂) else none
        | _ => none
    | _ => none

def cancelMatchingProjsAux : Nat → List AbsProjEntry → List AbsProjEntry → List AbsProjEntry × List AbsProjEntry
  | 0, es₁, es₂ => (es₁, es₂)
  | fuel + 1, es₁, es₂ =>
    match cancelMatchingProjsStep? es₁ es₂ with
    | some (es₁', es₂') => cancelMatchingProjsAux fuel es₁' es₂'
    | none => (es₁, es₂)

def cancelMatchingProjs (es₁ es₂ : List AbsProjEntry) : List AbsProjEntry × List AbsProjEntry :=
  cancelMatchingProjsAux es₁.length es₁ es₂

def cancelMatchingMutBorrowsStep? (Ω_rem : SymState) (es₁ es₂ : List AbsProjEntry) :
    Option (List AbsProjEntry × List AbsProjEntry) :=
  (listSplits es₁).findSome? fun (pre₁, e₁, suf₁) =>
    match e₁ with
    | .loanMut ℓ _ =>
      (listSplits es₂).findSome? fun (pre₂, e₂, suf₂) =>
        match e₂ with
        | .borrowMut ℓ' v =>
          let es₁' := pre₁ ++ suf₁
          let es₂' := pre₂ ++ suf₂
          if ℓ' == ℓ && v.hasNoLoansOrBorrows && !Ω_rem.hasLoan ℓ &&
             !(es₁'.any (·.containsLoan ℓ)) && !(es₂'.any (·.containsLoan ℓ)) then
            some (es₁', es₂')
          else none
        | _ => none
    | _ => none

def cancelMatchingMutBorrowsAux (Ω_rem : SymState) :
    Nat → List AbsProjEntry → List AbsProjEntry → List AbsProjEntry × List AbsProjEntry
  | 0, es₁, es₂ => (es₁, es₂)
  | fuel + 1, es₁, es₂ =>
    match cancelMatchingMutBorrowsStep? Ω_rem es₁ es₂ with
    | some (es₁', es₂') => cancelMatchingMutBorrowsAux Ω_rem fuel es₁' es₂'
    | none => (es₁, es₂)

def cancelMatchingMutBorrows (Ω_rem : SymState) (es₁ es₂ : List AbsProjEntry) :
    List AbsProjEntry × List AbsProjEntry :=
  cancelMatchingMutBorrowsAux Ω_rem es₁.length es₁ es₂

def cancelMatchingShrBorrowsStep? (Ω_rem : SymState) (es₁ es₂ : List AbsProjEntry) :
    Option (List AbsProjEntry) :=
  (listSplits es₂).findSome? fun (pre₂, e₂, suf₂) =>
    match e₂ with
    | .borrowShr ℓ _ =>
      if es₁.any (fun | .loanShr ℓ' _ => ℓ' == ℓ | _ => false) && !Ω_rem.hasLoanShr ℓ then
        some (pre₂ ++ suf₂)
      else none
    | _ => none

def cancelMatchingShrBorrowsAux (Ω_rem : SymState) (es₁ : List AbsProjEntry) :
    Nat → List AbsProjEntry → List AbsProjEntry
  | 0, es₂ => es₂
  | fuel + 1, es₂ =>
    match cancelMatchingShrBorrowsStep? Ω_rem es₁ es₂ with
    | some es₂' => cancelMatchingShrBorrowsAux Ω_rem es₁ fuel es₂'
    | none => es₂

def cancelMatchingShrBorrows (Ω_rem : SymState) (es₁ es₂ : List AbsProjEntry) : List AbsProjEntry :=
  cancelMatchingShrBorrowsAux Ω_rem es₁ es₂.length es₂

/-- Atomic multi-kind internal cancellation across `A₁.entries` and `A₂.entries`. -/
def applyMultiCancel (Ω_rem : SymState) (es₁ es₂ : List AbsProjEntry) :
    List AbsProjEntry × List AbsProjEntry :=
  let (p₁, p₂) := cancelMatchingProjs es₁ es₂
  let (m₁, m₂) := cancelMatchingMutBorrows Ω_rem p₁ p₂
  (m₁, cancelMatchingShrBorrows Ω_rem m₁ m₂)

def hasUncancProj (A₁ A₂ A_new : RegionAbs) : Bool :=
  A₁.entries.any fun
    | .projLoans σ _ _ =>
      A₂.entries.any fun
        | .projBorrows σ' _ _ => σ' == σ && (A_new.entries.any (fun e => e.symId? == some σ))
        | _ => false
    | _ => false

private theorem findSome?_mem_spec {α β : Type} {f : α → Option β} {xs : List α} {b : β}
    (h : xs.findSome? f = some b) : ∃ a ∈ xs, f a = some b := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.findSome?_cons] at h
    cases fx : f x with
    | some y => rw [fx] at h; injection h with hy; subst hy; exact ⟨x, .head _, fx⟩
    | none => rw [fx] at h; obtain ⟨a, ha, hfa⟩ := ih h; exact ⟨a, .tail _ ha, hfa⟩

theorem mergeAbs_of_cancelMatchingProjsAux {n : Nat} {A₁ A₂ A : RegionAbs}
    {es₁' es₂' : List AbsProjEntry}
    (hcancel : cancelMatchingProjsAux n A₁.entries A₂.entries = (es₁', es₂'))
    (hmerge : MergeAbs { A₁ with entries := es₁' } { A₂ with entries := es₂' } A) :
    MergeAbs A₁ A₂ A := by
  induction n generalizing A₁ A₂ with
  | zero => simp only [cancelMatchingProjsAux, Prod.mk.injEq] at hcancel; rcases hcancel with ⟨rfl, rfl⟩; exact hmerge
  | succ n ih =>
    simp only [cancelMatchingProjsAux] at hcancel
    cases hs : cancelMatchingProjsStep? A₁.entries A₂.entries with
    | none => rw [hs] at hcancel; simp only [Prod.mk.injEq] at hcancel; rcases hcancel with ⟨rfl, rfl⟩; exact hmerge
    | some p =>
      rw [hs] at hcancel
      have hih := ih (A₁ := { A₁ with entries := p.1 }) (A₂ := { A₂ with entries := p.2 }) hcancel hmerge
      simp only [cancelMatchingProjsStep?] at hs
      obtain ⟨⟨pre₁, e₁, suf₁⟩, hm₁, hres₁⟩ := findSome?_mem_spec hs
      cases e₁ with
      | projLoans σ τ₁ R₁ =>
        obtain ⟨⟨pre₂, e₂, suf₂⟩, hm₂, hres₂⟩ := findSome?_mem_spec hres₁
        cases e₂ with
        | projBorrows σ' τ₂ R₂ =>
          dsimp only at hres₂; split at hres₂ <;> try contradiction
          rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; rcases hc with ⟨rfl, hmask⟩
          injection hres₂ with hpeq; subst hpeq
          exact .projCancel (listSplits_mem_spec hm₁) (listSplits_mem_spec hm₂) hmask hih
        | _ => simp at hres₂
      | _ => simp at hres₁

theorem mergeAbs_of_cancelMatchingMutBorrowsAux {Ω_rem : SymState} {n : Nat}
    {A₁ A₂ A : RegionAbs} {es₁' es₂' : List AbsProjEntry}
    (hcancel : cancelMatchingMutBorrowsAux Ω_rem n A₁.entries A₂.entries = (es₁', es₂'))
    (hmerge : MergeAbs { A₁ with entries := es₁' } { A₂ with entries := es₂' } A) :
    MergeAbs A₁ A₂ A := by
  induction n generalizing A₁ A₂ with
  | zero => simp only [cancelMatchingMutBorrowsAux, Prod.mk.injEq] at hcancel; rcases hcancel with ⟨rfl, rfl⟩; exact hmerge
  | succ n ih =>
    simp only [cancelMatchingMutBorrowsAux] at hcancel
    cases hs : cancelMatchingMutBorrowsStep? Ω_rem A₁.entries A₂.entries with
    | none => rw [hs] at hcancel; simp only [Prod.mk.injEq] at hcancel; rcases hcancel with ⟨rfl, rfl⟩; exact hmerge
    | some p =>
      rw [hs] at hcancel
      have hih := ih (A₁ := { A₁ with entries := p.1 }) (A₂ := { A₂ with entries := p.2 }) hcancel hmerge
      simp only [cancelMatchingMutBorrowsStep?] at hs
      obtain ⟨⟨pre₁, e₁, suf₁⟩, hm₁, hres₁⟩ := findSome?_mem_spec hs
      cases e₁ with
      | loanMut ℓ ty =>
        obtain ⟨⟨pre₂, e₂, suf₂⟩, hm₂, hres₂⟩ := findSome?_mem_spec hres₁
        cases e₂ with
        | borrowMut ℓ' v =>
          dsimp only at hres₂; split at hres₂ <;> try contradiction
          rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨⟨⟨⟨rfl, hplain⟩, _⟩, _⟩, _⟩
          injection hres₂ with hpeq; subst hpeq
          exact .mutCancel (listSplits_mem_spec hm₁) (listSplits_mem_spec hm₂) hplain hih
        | _ => simp at hres₂
      | _ => simp at hres₁

theorem mergeAbs_of_cancelMatchingShrBorrowsAux {Ω_rem : SymState} {n : Nat}
    {A₁ A₂ A : RegionAbs} {es₂' : List AbsProjEntry}
    (hcancel : cancelMatchingShrBorrowsAux Ω_rem A₁.entries n A₂.entries = es₂')
    (hmerge : MergeAbs A₁ { A₂ with entries := es₂' } A) :
    MergeAbs A₁ A₂ A := by
  induction n generalizing A₂ with
  | zero => simp only [cancelMatchingShrBorrowsAux] at hcancel; subst hcancel; exact hmerge
  | succ n ih =>
    simp only [cancelMatchingShrBorrowsAux] at hcancel
    cases hs : cancelMatchingShrBorrowsStep? Ω_rem A₁.entries A₂.entries with
    | none => rw [hs] at hcancel; subst hcancel; exact hmerge
    | some es₂'' =>
      rw [hs] at hcancel
      have hih := ih (A₂ := { A₂ with entries := es₂'' }) hcancel hmerge
      simp only [cancelMatchingShrBorrowsStep?] at hs
      obtain ⟨⟨pre₂, e₂, suf₂⟩, hm₂, hres₂⟩ := findSome?_mem_spec hs
      cases e₂ with
      | borrowShr ℓ ty =>
        dsimp only at hres₂; split at hres₂ <;> try contradiction
        rename_i hc; simp only [Bool.and_eq_true, List.any_eq_true] at hc
        obtain ⟨e₁, he₁, hce₁⟩ := hc.1
        cases e₁ with
        | loanShr ℓ' snap =>
          simp only [beq_iff_eq] at hce₁; subst hce₁; injection hres₂ with heq; subst heq
          exact .shrCancel he₁ (listSplits_mem_spec hm₂) hih
        | _ => simp at hce₁
      | _ => simp at hres₂

theorem mergeAbs_of_applyMultiCancel {Ω_rem : SymState} {A₁ A₂ : RegionAbs} {newId : AbsId}
    (hne : A₁.id ≠ A₂.id)
    (hwaits : A₁.id ∉ A₂.parents ∧ A₂.id ∉ A₁.parents)
    (hnoErased : A₁.regions.all (· != .erased) = true ∧ A₂.regions.all (· != .erased) = true) :
    let res := applyMultiCancel Ω_rem A₁.entries A₂.entries
    MergeAbs A₁ A₂
      { id := newId, regions := (A₁.regions ++ A₂.regions).eraseDups
        parents := ((A₁.parents ++ A₂.parents).filter (fun id => id != A₁.id && id != A₂.id && id != newId)).eraseDups
        entries := res.1 ++ res.2, canEnd := A₁.canEnd && A₂.canEnd } := by
  dsimp only [applyMultiCancel]
  exact mergeAbs_of_cancelMatchingProjsAux rfl
    (mergeAbs_of_cancelMatchingMutBorrowsAux rfl
      (mergeAbs_of_cancelMatchingShrBorrowsAux rfl (.union _ _ newId hne hwaits hnoErased)))

/-! ### `[AU-2]` Marked Collapse Structures & Helpers (for Wave-2 `JoinCollapse`) -/

inductive JoinSide where | left | right deriving DecidableEq, Repr, Inhabited

structure MarkedVal where
  mark : Option JoinSide := none
  val  : SymVal
  deriving DecidableEq, Repr, Inhabited

structure MarkedAbsEntry where
  mark  : Option JoinSide := none
  entry : AbsProjEntry
  deriving DecidableEq, Repr, Inhabited

structure MarkedRegionAbs where
  id      : AbsId
  regions : List RegionVar := []
  parents : List AbsId := []
  entries : List MarkedAbsEntry := []
  canEnd  : Bool := true
  deriving DecidableEq, Repr, Inhabited

structure MarkedSymState where
  locals      : Std.ExtTreeMap LocalId LocalSlot compare := ∅
  anons       : Std.ExtTreeMap LLBC.Unnamed SymVal compare := ∅
  staticLoans : Std.ExtTreeMap LLBC.Loan SymTy compare := ∅
  abs         : List MarkedRegionAbs := []

def MarkedAbsEntry.projMarked (s : JoinSide) (me : MarkedAbsEntry) : Option AbsProjEntry :=
  match me.mark with | none => some me.entry | some s' => if s' == s then some me.entry else none

def MarkedRegionAbs.projMarked (s : JoinSide) (A : MarkedRegionAbs) : RegionAbs :=
  { id := A.id, regions := A.regions, parents := A.parents
    entries := A.entries.filterMap (MarkedAbsEntry.projMarked s), canEnd := A.canEnd }

def MarkedSymState.projMarked (s : JoinSide) (Ω : MarkedSymState) : SymState :=
  { locals := Ω.locals, anons := Ω.anons, staticLoans := Ω.staticLoans
    abs := Ω.abs.map (MarkedRegionAbs.projMarked s) }

def MarkedSymState.hasNoMarks (Ω : MarkedSymState) : Bool :=
  Ω.abs.all fun A => A.entries.all fun me => me.mark.isNone

def MarkedSymState.toSymState (Ω : MarkedSymState) : SymState :=
  { locals := Ω.locals, anons := Ω.anons, staticLoans := Ω.staticLoans
    abs := Ω.abs.map fun A =>
      { id := A.id, regions := A.regions, parents := A.parents
        entries := A.entries.map MarkedAbsEntry.entry, canEnd := A.canEnd } }

private def cancelMarkedProjsStep? (mes₁ mes₂ : List MarkedAbsEntry) :
    Option (List MarkedAbsEntry × List MarkedAbsEntry) :=
  (listSplits mes₁).findSome? fun (pre₁, me₁, suf₁) =>
    (listSplits mes₂).findSome? fun (pre₂, me₂, suf₂) =>
      if me₁.mark.isSome && me₂.mark == me₁.mark then
        match me₁.entry, me₂.entry with
        | .projLoans σ τ₁ R₁, .projBorrows σ' τ₂ R₂
        | .projBorrows σ' τ₂ R₂, .projLoans σ τ₁ R₁ =>
          if σ' == σ && projMaskMatch τ₁ R₁ τ₂ R₂ then some (pre₁ ++ suf₁, pre₂ ++ suf₂) else none
        | _, _ => none
      else none

def cancelMatchingMarkedProjsAux : Nat → List MarkedAbsEntry → List MarkedAbsEntry →
    List MarkedAbsEntry × List MarkedAbsEntry
  | 0, mes₁, mes₂ => (mes₁, mes₂)
  | fuel + 1, mes₁, mes₂ =>
    match cancelMarkedProjsStep? mes₁ mes₂ with
    | some (mes₁', mes₂') => cancelMatchingMarkedProjsAux fuel mes₁' mes₂'
    | none => (mes₁, mes₂)

def cancelMatchingMarkedProjs (mes₁ mes₂ : List MarkedAbsEntry) :
    List MarkedAbsEntry × List MarkedAbsEntry :=
  cancelMatchingMarkedProjsAux mes₁.length mes₁ mes₂

private def cancelMarkedMutsStep? (Ω_rem : MarkedSymState) (mes₁ mes₂ : List MarkedAbsEntry) :
    Option (List MarkedAbsEntry × List MarkedAbsEntry) :=
  (listSplits mes₁).findSome? fun (pre₁, me₁, suf₁) =>
    (listSplits mes₂).findSome? fun (pre₂, me₂, suf₂) =>
      match me₁.mark, me₁.entry, me₂.entry with
      | some side, .loanMut ℓ _, .borrowMut ℓ' v
      | some side, .borrowMut ℓ' v, .loanMut ℓ _ =>
        let mes₁' := pre₁ ++ suf₁
        let mes₂' := pre₂ ++ suf₂
        let remSide := (mes₁' ++ mes₂').filterMap (MarkedAbsEntry.projMarked side)
        if me₂.mark == some side && ℓ' == ℓ && v.hasNoLoansOrBorrows &&
           !(Ω_rem.projMarked side).hasLoan ℓ && !(remSide.any (·.containsLoan ℓ)) then
          some (mes₁', mes₂')
        else none
      | _, _, _ => none

def cancelMatchingMarkedMutsAux (Ω_rem : MarkedSymState) :
    Nat → List MarkedAbsEntry → List MarkedAbsEntry → List MarkedAbsEntry × List MarkedAbsEntry
  | 0, mes₁, mes₂ => (mes₁, mes₂)
  | fuel + 1, mes₁, mes₂ =>
    match cancelMarkedMutsStep? Ω_rem mes₁ mes₂ with
    | some (mes₁', mes₂') => cancelMatchingMarkedMutsAux Ω_rem fuel mes₁' mes₂'
    | none => (mes₁, mes₂)

def cancelMatchingMarkedMuts (Ω_rem : MarkedSymState)
    (mes₁ mes₂ : List MarkedAbsEntry) : List MarkedAbsEntry × List MarkedAbsEntry :=
  cancelMatchingMarkedMutsAux Ω_rem mes₁.length mes₁ mes₂

private def cancelMarkedShrsDir? (Ω_rem : MarkedSymState) (bothRegionless : Bool)
    (mes₁ mes₂ : List MarkedAbsEntry) : Option (List MarkedAbsEntry) :=
  (listSplits mes₂).findSome? fun (pre₂, me₂, suf₂) =>
    match me₂.mark, me₂.entry with
    | some side, .borrowShr ℓ _ =>
      let hasLoan := mes₁.any fun me₁ => match me₁.entry with
        | .loanShr ℓ' _ => ℓ' == ℓ && (me₁.mark == some side || (me₁.mark.isNone && bothRegionless))
        | _ => false
      if hasLoan && !(Ω_rem.projMarked side).hasLoanShr ℓ then some (pre₂ ++ suf₂) else none
    | _, _ => none

def cancelMatchingMarkedShrsAux (Ω_rem : MarkedSymState) (bothRegionless : Bool) :
    Nat → List MarkedAbsEntry → List MarkedAbsEntry → List MarkedAbsEntry × List MarkedAbsEntry
  | 0, mes₁, mes₂ => (mes₁, mes₂)
  | fuel + 1, mes₁, mes₂ =>
    match cancelMarkedShrsDir? Ω_rem bothRegionless mes₁ mes₂ with
    | some mes₂' => cancelMatchingMarkedShrsAux Ω_rem bothRegionless fuel mes₁ mes₂'
    | none =>
      match cancelMarkedShrsDir? Ω_rem bothRegionless mes₂ mes₁ with
      | some mes₁' => cancelMatchingMarkedShrsAux Ω_rem bothRegionless fuel mes₁' mes₂
      | none => (mes₁, mes₂)

def cancelMatchingMarkedShrs (Ω_rem : MarkedSymState) (bothRegionless : Bool)
    (mes₁ mes₂ : List MarkedAbsEntry) : List MarkedAbsEntry × List MarkedAbsEntry :=
  cancelMatchingMarkedShrsAux Ω_rem bothRegionless (mes₁.length + mes₂.length) mes₁ mes₂

/-- `[AU-2]` Drop any marked residual value `mv` with `mv.mark.isSome` whose `SymVal` is
    borrow/loan-free (`hasNoLoansOrBorrows`) or `.symB` during marked collapse. -/
def collapseElimPlainVal? (mvs : List MarkedVal) : Option (List MarkedVal) :=
  (listSplits mvs).findSome? fun (pre, mv, suf) =>
    if mv.mark.isSome && (mv.val.hasNoLoansOrBorrows || mv.val.isSymB) then some (pre ++ suf) else none

end MergeAbsSection

/-! ## Section 4: `splitProjTuple`, `splitProjAdt`, & $N$-Variant `ExpandSymEnum` -/

section SplitProjAndExpandEnum

def splitProjEntriesForTys (isLoan : Bool) (σ : SymId) (rs : List RegionVar)
    (fieldTys : List SymTy) : List AbsProjEntry :=
  fieldTys.filterMap fun ty =>
    let rs_f := rs.filter (ty.containsRegion ·)
    if ty.hasBorrows && !rs_f.isEmpty then
      some (if isLoan then .projLoans σ ty rs_f else .projBorrows σ ty rs_f)
    else none

def structFieldSymTys? (krate : Crate) (opaqueAdts : List TypeDeclId := []) (aliasFuel : Nat)
    (id : TypeDeclId) (regArgs : List RegionVar) (tyArgs : List SymTy)
    (constArgs : List Int) (trArgs : List SymTraitRef) : Option (List SymTy) :=
  match structAdtFields? krate opaqueAdts id regArgs tyArgs constArgs trArgs aliasFuel with
  | some (none, fieldTys) => some fieldTys
  | _ => none

def splitProjTupleEntry? : AbsProjEntry → Option (List AbsProjEntry)
  | .projLoans σ (.tuple elems) rs =>
    if rs.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) then
      some (splitProjEntriesForTys true σ rs elems)
    else none
  | .projBorrows σ (.tuple elems) rs =>
    if rs.all (fun r => elems.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) then
      some (splitProjEntriesForTys false σ rs elems)
    else none
  | _ => none

def splitProjAdtEntry? (krate : Crate) (opaqueAdts : List TypeDeclId := []) (aliasFuel : Nat) :
    AbsProjEntry → Option (List AbsProjEntry)
  | .projLoans σ (.adt id rsArgs tsArgs csArgs trsArgs) rs =>
    (structFieldSymTys? krate opaqueAdts aliasFuel id rsArgs tsArgs csArgs trsArgs).bind fun fieldTys =>
      if rs.all (fun r => fieldTys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) then
        some (splitProjEntriesForTys true σ rs fieldTys)
      else none
  | .projBorrows σ (.adt id rsArgs tsArgs csArgs trsArgs) rs =>
    (structFieldSymTys? krate opaqueAdts aliasFuel id rsArgs tsArgs csArgs trsArgs).bind fun fieldTys =>
      if rs.all (fun r => fieldTys.countP (fun ty => ty.hasBorrows && ty.containsRegion r) == 1) then
        some (splitProjEntriesForTys false σ rs fieldTys)
      else none
  | _ => none

def splitProjRegionsEntry? (R₁ R₂ : List RegionVar) : AbsProjEntry → Option (List AbsProjEntry)
  | .projLoans σ ty rs =>
    if !R₁.isEmpty && !R₂.isEmpty && R₁.all (rs.contains ·) && R₂.all (rs.contains ·) &&
       R₁.all (fun r => !R₂.contains r) && rs.all (fun r => R₁.contains r || R₂.contains r) &&
       (R₁.eraseDups == R₁) && (R₂.eraseDups == R₂) then
      some [.projLoans σ ty R₁, .projLoans σ ty R₂]
    else none
  | .projBorrows σ ty rs =>
    if !R₁.isEmpty && !R₂.isEmpty && R₁.all (rs.contains ·) && R₂.all (rs.contains ·) &&
       R₁.all (fun r => !R₂.contains r) && rs.all (fun r => R₁.contains r || R₂.contains r) &&
       (R₁.eraseDups == R₁) && (R₂.eraseDups == R₂) then
      some [.projBorrows σ ty R₁, .projBorrows σ ty R₂]
    else none
  | _ => none

/-- Single per-variant outcome produced by $N$-variant `ExpandSymEnum`. -/
structure ExpandEnumBranch where
  variantId : VariantId
  disc      : Int
  fields    : List (SymId × SymTy)
  state     : SymState

/-- Expand `.projLoans σ adtTy R` / `.projBorrows σ adtTy R` / `.symProj σ adtTy R` entries
    inside `A.entries` into per-field projections for `(σ_f, ty_f) ∈ fields`. -/
def expandEnumAbsEntries (σ : SymId) (adtTy : SymTy) (fields : List (SymId × SymTy)) :
    List AbsProjEntry → List AbsProjEntry
  | [] => []
  | .projLoans σ' ty R :: rest =>
    if σ' == σ && ty.eqUpToErasedRegions adtTy then
      (fields.filterMap fun (σ_f, ty_f) =>
        let R_f := R.filter (ty_f.containsRegion ·)
        if ty_f.hasBorrows && !R_f.isEmpty then some (.projLoans σ_f ty_f R_f) else none) ++
      expandEnumAbsEntries σ adtTy fields rest
    else .projLoans σ' ty R :: expandEnumAbsEntries σ adtTy fields rest
  | .projBorrows σ' ty R :: rest =>
    if σ' == σ && ty.eqUpToErasedRegions adtTy then
      (fields.filterMap fun (σ_f, ty_f) =>
        let R_f := R.filter (ty_f.containsRegion ·)
        if ty_f.hasBorrows && !R_f.isEmpty then some (.projBorrows σ_f ty_f R_f) else none) ++
      expandEnumAbsEntries σ adtTy fields rest
    else .projBorrows σ' ty R :: expandEnumAbsEntries σ adtTy fields rest
  | .symProj σ' ty R isLoan :: rest =>
    if σ' == σ && ty.eqUpToErasedRegions adtTy then
      (fields.filterMap fun (σ_f, ty_f) =>
        let R_f := R.filter (ty_f.containsRegion ·)
        if ty_f.hasBorrows && !R_f.isEmpty then some (.symProj σ_f ty_f R_f isLoan) else none) ++
      expandEnumAbsEntries σ adtTy fields rest
    else .symProj σ' ty R isLoan :: expandEnumAbsEntries σ adtTy fields rest
  | e :: rest => e :: expandEnumAbsEntries σ adtTy fields rest

def expandEnumAbs (Ω : SymState) (σ : SymId) (adtTy : SymTy)
    (fields : List (SymId × SymTy)) : SymState :=
  { Ω with abs := Ω.abs.map fun A => { A with entries := expandEnumAbsEntries σ adtTy fields A.entries } }

/-- Declarative $N$-variant Charon `Enum` expansion judgment (`[AU-2]` & `P1-6`):
    expands `.sym σ (.adt tyId ...)` or `.symB σ (.adt tyId ...)` at `t : SymLoanTarget` into
    `branches` (one per variant of `Enum` `tyId` in `krate`). -/
inductive ExpandSymEnum (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (t : SymLoanTarget) (tyId : TypeDeclId) :
    List ExpandEnumBranch → Prop where
  | expandSym {σ : SymId} {regArgs : List RegionVar} {tyArgs : List SymTy}
      {constArgs : List Int} {trArgs : List SymTraitRef}
      {td : TypeDecl} {variants : List VariantDecl} {branches : List ExpandEnumBranch}
      (hread : t.read? Ω = some (.sym σ (.adt tyId regArgs tyArgs constArgs trArgs)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : t.isNonTopAbsHole = true)
      (hnotOpaqueId : opaqueAdts.contains tyId = false)
      (htd : (krate.typeDecls[tyId]?).join = some td)
      (hnotOpaqueTd : srIsOpaqueOrPackedAdt td = false)
      (harity : regArgs.length = td.generics.numRegions ∧ tyArgs.length = td.generics.numTypes ∧
        constArgs.length = td.generics.numConsts ∧ trArgs.length = td.generics.numTraitClauses)
      (henum : td.kind = .Enum variants)
      (hlen : branches.length = variants.length)
      (hbranches : ∀ (i : Nat) (hi : i < variants.length) (br : ExpandEnumBranch),
        branches[i]? = some br →
        let vd := variants[i]'hi
        br.variantId = i ∧ br.disc = vd.discriminant.value ∧
        br.fields.length = vd.fields.length ∧ (br.fields.map Prod.fst).Nodup ∧
        (∀ p ∈ br.fields, Ω.SymFresh p.1) ∧
        (∃ rawTys, SymTy.ofLLBCTyList? krate 16
          (vd.fields.map (srSubstLLBCConsts constArgs ∘ FieldDecl.ty)) 0 = some rawTys ∧
          br.fields.map Prod.snd = rawTys.map (SymTy.substGenerics regArgs tyArgs trArgs)) ∧
        (∀ p ∈ br.fields, p.2.hasBorrows = false) ∧
        t.replaceWithVal? Ω (.variant tyId i vd.discriminant.value
          (br.fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)) = some br.state) :
      ExpandSymEnum krate opaqueAdts Ω t tyId branches
  | expandSymB {σ : SymId} {regArgs : List RegionVar} {tyArgs : List SymTy}
      {constArgs : List Int} {trArgs : List SymTraitRef}
      {td : TypeDecl} {variants : List VariantDecl} {branches : List ExpandEnumBranch}
      (hread : t.read? Ω = some (.symB σ (.adt tyId regArgs tyArgs constArgs trArgs)))
      (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
      (hnonHole : t.isNonTopAbsHole = true)
      (hnotOpaqueId : opaqueAdts.contains tyId = false)
      (htd : (krate.typeDecls[tyId]?).join = some td)
      (hnotOpaqueTd : srIsOpaqueOrPackedAdt td = false)
      (harity : regArgs.length = td.generics.numRegions ∧ tyArgs.length = td.generics.numTypes ∧
        constArgs.length = td.generics.numConsts ∧ trArgs.length = td.generics.numTraitClauses)
      (henum : td.kind = .Enum variants)
      (halignA : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ →
        e.kind = .projLoans ∧
        e.ty?.any (·.eqUpToErasedRegions (.adt tyId regArgs tyArgs constArgs trArgs)) = true ∧
        ∀ r ∈ e.regions, (SymTy.adt tyId regArgs tyArgs constArgs trArgs).containsRegion r = true)
      (hlen : branches.length = variants.length)
      (hbranches : ∀ (i : Nat) (hi : i < variants.length) (br : ExpandEnumBranch),
        branches[i]? = some br →
        let vd := variants[i]'hi
        let adtTy := SymTy.adt tyId regArgs tyArgs constArgs trArgs
        br.variantId = i ∧ br.disc = vd.discriminant.value ∧
        br.fields.length = vd.fields.length ∧ (br.fields.map Prod.fst).Nodup ∧
        (∀ p ∈ br.fields, Ω.SymFresh p.1) ∧
        (∃ rawTys, SymTy.ofLLBCTyList? krate 16
          (vd.fields.map (srSubstLLBCConsts constArgs ∘ FieldDecl.ty)) 0 = some rawTys ∧
          br.fields.map Prod.snd = rawTys.map (SymTy.substGenerics regArgs tyArgs trArgs)) ∧
        ∃ Ω_mid,
          t.replaceWithVal? Ω (.variant tyId i vd.discriminant.value
            (br.fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)) = some Ω_mid ∧
          br.state = expandEnumAbs Ω_mid σ adtTy br.fields) :
      ExpandSymEnum krate opaqueAdts Ω t tyId branches

private def allocFreshSymFields (baseSym : SymId) : List SymTy → List (SymId × SymTy)
  | [] => []
  | ty :: rest => (baseSym, ty) :: allocFreshSymFields (baseSym + 1) rest

private theorem allocFreshSymFields_spec (baseSym : SymId) (tys : List SymTy) :
    (allocFreshSymFields baseSym tys).length = tys.length ∧
    (allocFreshSymFields baseSym tys).map Prod.snd = tys ∧
    ((allocFreshSymFields baseSym tys).map Prod.fst).Nodup ∧
    (∀ p ∈ allocFreshSymFields baseSym tys, baseSym ≤ p.1) := by
  induction tys generalizing baseSym with
  | nil => simp [allocFreshSymFields]
  | cons ty rest ih =>
    obtain ⟨hl, hm, hnd, hle⟩ := ih (baseSym + 1)
    simp only [allocFreshSymFields, List.length_cons, List.map_cons, List.nodup_cons, List.mem_cons]
    refine ⟨by simp [hl], congrArg (ty :: ·) hm, ⟨fun hmem => ?_, hnd⟩, ?_⟩
    · obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
      exact Nat.not_succ_le_self baseSym (hpeq ▸ hle p hp)
    · rintro p (rfl | hp)
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (hle p hp)

private def expandSymEnumVariantsAux (krate : Crate) (Ω : SymState) (t : SymLoanTarget)
    (tyId : TypeDeclId) (adtTy : SymTy) (σ : SymId) (isSymB : Bool)
    (regArgs : List RegionVar) (tyArgs : List SymTy) (constArgs : List Int) (trArgs : List SymTraitRef)
    (baseSym : SymId) (vid : VariantId) :
    List VariantDecl → Option (List ExpandEnumBranch)
  | [] => some []
  | vd :: rest =>
    match SymTy.ofLLBCTyList? krate 16 (vd.fields.map (srSubstLLBCConsts constArgs ∘ FieldDecl.ty)) 0 with
    | none => none
    | some rawTys =>
      let fieldTys := rawTys.map (SymTy.substGenerics regArgs tyArgs trArgs)
      if !isSymB && !fieldTys.all (fun ty_f => !ty_f.hasBorrows) then none
      else
        let fields := allocFreshSymFields baseSym fieldTys
        let fieldVals := fields.map (fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)
        match t.replaceWithVal? Ω (.variant tyId vid vd.discriminant.value fieldVals) with
        | none => none
        | some Ω_mid =>
          let st := if isSymB then expandEnumAbs Ω_mid σ adtTy fields else Ω_mid
          match expandSymEnumVariantsAux krate Ω t tyId adtTy σ isSymB regArgs tyArgs constArgs trArgs baseSym (vid + 1) rest with
          | none => none
          | some tl => some ({ variantId := vid, disc := vd.discriminant.value, fields, state := st } :: tl)

/-- Computable $N$-variant Charon `Enum` expansion (`expandSymEnum?`). -/
def expandSymEnum? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (t : SymLoanTarget) (tyId : TypeDeclId) :
    Option (List ExpandEnumBranch) :=
  let uniqOk := match t.absId? with | some aid => decide (Ω.UniqueAbsAt aid) | none => true
  if !uniqOk || !t.isNonTopAbsHole || opaqueAdts.contains tyId then none
  else match t.read? Ω with
  | none => none
  | some v =>
    let info? := match v with
      | .sym σ (.adt id rs ts cs trs) => if id == tyId then some (σ, false, rs, ts, cs, trs) else none
      | .symB σ (.adt id rs ts cs trs) => if id == tyId then some (σ, true, rs, ts, cs, trs) else none
      | _ => none
    match info? with
    | none => none
    | some (σ, isSymB, regArgs, tyArgs, constArgs, trArgs) =>
      match (krate.typeDecls[tyId]?).join with
      | none => none
      | some td =>
        let adtTy := SymTy.adt tyId regArgs tyArgs constArgs trArgs
        let alignOk := !isSymB || Ω.abs.all fun A => A.entries.all fun e =>
          e.symId? != some σ || (e.kind == .projLoans &&
            e.ty?.any (·.eqUpToErasedRegions adtTy) && e.regions.all adtTy.containsRegion)
        if srIsOpaqueOrPackedAdt td ||
           regArgs.length != td.generics.numRegions || tyArgs.length != td.generics.numTypes ||
           constArgs.length != td.generics.numConsts || trArgs.length != td.generics.numTraitClauses then none
        else if !alignOk then none
        else match td.kind with
          | .Enum variants =>
            expandSymEnumVariantsAux krate Ω t tyId adtTy
              σ isSymB regArgs tyArgs constArgs trArgs Ω.freshSym 0 variants
          | _ => none

private theorem ofLLBCTyList?_length {krate : Crate} {fuel : Nat} {tys : List MiniRust.LLBC.Reg.Ty}
    {regDepth : Nat} {out : List SymTy}
    (h : SymTy.ofLLBCTyList? krate fuel tys regDepth = some out) : out.length = tys.length := by
  induction tys generalizing out with
  | nil => simp [SymTy.ofLLBCTyList?] at h; subst h; rfl
  | cons t ts ih =>
    simp only [SymTy.ofLLBCTyList?] at h
    cases ht : SymTy.ofLLBCTy? krate fuel t regDepth <;> simp [ht] at h
    cases hts : SymTy.ofLLBCTyList? krate fuel ts regDepth <;> simp [hts] at h
    subst h; simp [ih hts]

private theorem expandSymEnumVariantsAux_spec {krate : Crate} {Ω : SymState} {t : SymLoanTarget}
    {tyId : TypeDeclId} {adtTy : SymTy} {σ : SymId} {isSymB : Bool}
    {regArgs : List RegionVar} {tyArgs : List SymTy} {constArgs : List Int} {trArgs : List SymTraitRef}
    {baseSym : SymId} (hbase : ∀ σ', baseSym ≤ σ' → Ω.SymFresh σ') :
    ∀ (vid0 : VariantId) (variants : List VariantDecl) (branches : List ExpandEnumBranch),
      expandSymEnumVariantsAux krate Ω t tyId adtTy σ isSymB regArgs tyArgs constArgs trArgs baseSym vid0 variants =
        some branches →
      branches.length = variants.length ∧
      ∀ (i : Nat) (hi : i < variants.length) (br : ExpandEnumBranch),
        branches[i]? = some br →
        let vd := variants[i]'hi
        br.variantId = vid0 + i ∧ br.disc = vd.discriminant.value ∧
        br.fields.length = vd.fields.length ∧ (br.fields.map Prod.fst).Nodup ∧
        (∀ p ∈ br.fields, Ω.SymFresh p.1) ∧
        (∃ rawTys, SymTy.ofLLBCTyList? krate 16
          (vd.fields.map (srSubstLLBCConsts constArgs ∘ FieldDecl.ty)) 0 = some rawTys ∧
          br.fields.map Prod.snd = rawTys.map (SymTy.substGenerics regArgs tyArgs trArgs)) ∧
        (isSymB = false → ∀ p ∈ br.fields, p.2.hasBorrows = false) ∧
        ∃ Ω_mid,
          t.replaceWithVal? Ω (.variant tyId (vid0 + i) vd.discriminant.value
            (br.fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)) = some Ω_mid ∧
          br.state = (if isSymB then expandEnumAbs Ω_mid σ adtTy br.fields else Ω_mid) := by
  intro vid0 variants
  induction variants generalizing vid0 with
  | nil =>
    intro branches hx
    simp only [expandSymEnumVariantsAux, Option.some.injEq] at hx
    subst hx; exact ⟨rfl, fun _ hi => by cases hi⟩
  | cons vd rest ih =>
    intro branches hx
    simp only [expandSymEnumVariantsAux] at hx
    cases hraw : SymTy.ofLLBCTyList? krate 16
      (vd.fields.map (srSubstLLBCConsts constArgs ∘ FieldDecl.ty)) 0 <;>
      simp only [hraw] at hx <;> try contradiction
    rename_i rawTys
    split at hx <;> try contradiction
    rename_i hnoBorCheck
    cases hw : t.replaceWithVal? Ω (.variant tyId vid0 vd.discriminant.value
      ((allocFreshSymFields baseSym (rawTys.map (SymTy.substGenerics regArgs tyArgs trArgs))).map
        (fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f))) <;> simp only [hw] at hx <;> try contradiction
    rename_i Ω_mid
    cases htl : expandSymEnumVariantsAux krate Ω t tyId adtTy σ isSymB regArgs tyArgs constArgs trArgs baseSym (vid0 + 1) rest <;>
      simp only [htl, Option.some.injEq] at hx <;> try contradiction
    rename_i tl; subst hx
    obtain ⟨htl_len, htl_spec⟩ := ih (vid0 + 1) tl htl
    refine ⟨by simp [htl_len], fun i hi br hget => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hfs := allocFreshSymFields_spec baseSym (rawTys.map (SymTy.substGenerics regArgs tyArgs trArgs))
      have hnoB : isSymB = false →
          ∀ p ∈ allocFreshSymFields baseSym (rawTys.map (SymTy.substGenerics regArgs tyArgs trArgs)),
            p.2.hasBorrows = false := by
        intro hsb p hp
        cases hall : (rawTys.map (SymTy.substGenerics regArgs tyArgs trArgs)).all (fun ty_f => !ty_f.hasBorrows) with
        | false => simp [hsb, hall] at hnoBorCheck
        | true =>
          have hmem : p.2 ∈ (allocFreshSymFields baseSym (rawTys.map (SymTy.substGenerics regArgs tyArgs trArgs))).map Prod.snd :=
            List.mem_map.mpr ⟨p, hp, rfl⟩
          rw [hfs.2.1] at hmem
          simpa using List.all_eq_true.mp hall p.2 hmem
      refine ⟨rfl, rfl, ?_, hfs.2.2.1, fun p hp => hbase p.1 (hfs.2.2.2 p hp), ⟨rawTys, hraw, hfs.2.1⟩, hnoB, Ω_mid, hw, rfl⟩
      change (allocFreshSymFields baseSym (rawTys.map (SymTy.substGenerics regArgs tyArgs trArgs))).length = vd.fields.length
      rw [hfs.1, List.length_map, ofLLBCTyList?_length hraw, List.length_map]
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hget
      have hi' : i' < rest.length := by simp at hi; omega
      simpa [Nat.add_assoc, Nat.add_comm 1 i'] using htl_spec i' hi' br hget

theorem expandSymEnum?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω : SymState} {t : SymLoanTarget} {tyId : TypeDeclId}
    {branches : List ExpandEnumBranch} (hex : expandSymEnum? krate opaqueAdts Ω t tyId = some branches) :
    ExpandSymEnum krate opaqueAdts Ω t tyId branches := by
  dsimp only [expandSymEnum?] at hex
  cases htg : ((!(match t.absId? with | some aid => decide (Ω.UniqueAbsAt aid) | none => true) ||
      !t.isNonTopAbsHole) || opaqueAdts.contains tyId) with
  | true => rw [htg] at hex; cases hex
  | false =>
    simp only [htg, Bool.false_eq_true, ↓reduceIte] at hex
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at htg
    have huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid := by
      intro aid ha
      have hu : (match t.absId? with | some aid => decide (Ω.UniqueAbsAt aid) | none => true) = true := htg.1.1
      simpa [ha] using hu
    have hnonHole : t.isNonTopAbsHole = true := htg.1.2
    have hnotOpId : opaqueAdts.contains tyId = false := htg.2
    cases hread : t.read? Ω <;> simp only [hread] at hex <;> try contradiction
    rename_i v
    have hbase : ∀ σ', Ω.freshSym ≤ σ' → Ω.SymFresh σ' := fun σ' hle =>
      (Ω.SymFresh_iff_not_mem_allSyms σ').mpr (not_mem_of_listMaxNat_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle))
    cases v with
    | sym σ ty =>
      cases ty <;> simp only at hex <;> try contradiction
      rename_i id rs ts cs trs
      cases hid : id == tyId <;> simp only [hid, Bool.false_eq_true, ↓reduceIte] at hex <;> try contradiction
      have hid_eq : id = tyId := beq_iff_eq.mp hid; subst hid_eq
      cases htd : (krate.typeDecls[id]?).join <;> simp only [htd] at hex <;> try contradiction
      rename_i td
      cases hchk : (srIsOpaqueOrPackedAdt td ||
          rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
          cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses) with
      | true => rw [hchk] at hex; cases hex
      | false =>
        simp only [hchk, Bool.not_false, Bool.true_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hex
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨hnotOpTd, hr⟩, hty⟩, hcs⟩, htr⟩
        cases hkind : td.kind <;> simp only [hkind] at hex <;> try contradiction
        rename_i variants
        obtain ⟨hlen, hsp⟩ := expandSymEnumVariantsAux_spec hbase 0 variants branches hex
        refine .expandSym hread huniq hnonHole hnotOpId htd hnotOpTd ⟨hr, hty, hcs, htr⟩ hkind hlen (fun i hi br hget => ?_)
        obtain ⟨h1, h2, h3, h4, h5, h6, hnb, Ω_mid, hw, hst⟩ := hsp i hi br hget
        simp only [Nat.zero_add] at h1 h2 hw hst; subst hst
        exact ⟨h1, h2, h3, h4, h5, h6, hnb rfl, hw⟩
    | symB σ ty =>
      cases ty <;> simp only at hex <;> try contradiction
      rename_i id rs ts cs trs
      cases hid : id == tyId <;> simp only [hid, Bool.false_eq_true, ↓reduceIte] at hex <;> try contradiction
      have hid_eq : id = tyId := beq_iff_eq.mp hid; subst hid_eq
      cases htd : (krate.typeDecls[id]?).join <;> simp only [htd] at hex <;> try contradiction
      rename_i td
      cases hchk : (srIsOpaqueOrPackedAdt td ||
          rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
          cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses) with
      | true => rw [hchk] at hex; cases hex
      | false =>
        simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hex
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨hnotOpTd, hr⟩, hty⟩, hcs⟩, htr⟩
        cases halignB : (Ω.abs.all fun A => A.entries.all fun e =>
            e.symId? != some σ || (e.kind == .projLoans &&
              e.ty?.any (·.eqUpToErasedRegions (.adt id rs ts cs trs)) &&
              e.regions.all (SymTy.adt id rs ts cs trs).containsRegion)) with
        | false => simp [halignB] at hex
        | true =>
          simp only [Bool.not_true, Bool.false_or, halignB, Bool.false_eq_true, ↓reduceIte] at hex
          have halignA : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ →
              e.kind = .projLoans ∧
              e.ty?.any (·.eqUpToErasedRegions (.adt id rs ts cs trs)) = true ∧
              ∀ r ∈ e.regions, (SymTy.adt id rs ts cs trs).containsRegion r = true := by
            intro A hA e he hsym
            have h1 := (List.all_eq_true.mp halignB) A hA
            have h2 := (List.all_eq_true.mp h1) e he
            simp only [hsym, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
              List.all_eq_true] at h2
            exact ⟨h2.1.1, h2.1.2, h2.2⟩
          cases hkind : td.kind <;> simp only [hkind] at hex <;> try contradiction
          rename_i variants
          obtain ⟨hlen, hsp⟩ := expandSymEnumVariantsAux_spec hbase 0 variants branches hex
          refine .expandSymB hread huniq hnonHole hnotOpId htd hnotOpTd ⟨hr, hty, hcs, htr⟩ hkind halignA hlen (fun i hi br hget => ?_)
          obtain ⟨h1, h2, h3, h4, h5, h6, _, Ω_mid, hw, hst⟩ := hsp i hi br hget
          simp only [Nat.zero_add] at h1 h2 hw hst; exact ⟨h1, h2, h3, h4, h5, h6, Ω_mid, hw, hst⟩
    | _ => simp at hex

end SplitProjAndExpandEnum

/-! ## Section 5: `StateRelStep`, `StateRel`, `applyStateRelStep?`, `runStateRelTrace?`, & `JoinBranches` -/

section StateRelSection

def hasInnerInBackingParent (Ω : SymState) (C : RegionAbs) (r : RegionVar) : Bool :=
  Ω.abs.any fun P =>
    C.parents.contains P.id &&
    (!P.canEnd || P.entries.any fun
      | .borrowMut _ v =>
        match v.absBorrowMutPointeeTy? with
        | some ty => ty.hasBorrows && (ty.giveBackSlotTy? [r]).isSome
        | none => false
      | _ => false)

def hasInnerOutBackingParent (Ω : SymState) (P : RegionAbs) (r : RegionVar) : Bool :=
  Ω.abs.any fun Al =>
    P.parents.contains Al.id &&
    (!Al.canEnd || Al.entries.any fun
      | .loanMut _ ty => ty.hasBorrows && (ty.giveBackSlotTy? [r]).isSome
      | _ => false)

def absHoldsNestedFor (A : RegionAbs) (r : RegionVar) : Bool :=
  A.entries.any fun
    | .loanMut _ ty => ty.hasBorrows && (ty.giveBackSlotTy? [r]).isSome
    | .borrowMut _ v =>
      match v.absBorrowMutPointeeTy? with
      | some ty => ty.hasBorrows && (ty.giveBackSlotTy? [r]).isSome
      | none => false
    | _ => false

def noCrossWireMerge (Ω : SymState) (A₁ A₂ : RegionAbs) : Bool :=
  let noCancel := A₁.regions.all fun r =>
    if r != .erased && A₂.regions.contains r then
      !(hasInnerOutBackingParent Ω A₂ r && hasInnerInBackingParent Ω A₁ r) &&
      !(hasInnerOutBackingParent Ω A₁ r && hasInnerInBackingParent Ω A₂ r)
    else true
  let noChildAdopt := Ω.abs.all fun C =>
    if C.id != A₁.id && C.id != A₂.id then
      (!(C.parents.contains A₂.id && !C.parents.contains A₁.id) ||
        !C.regions.any fun r => r != .erased && absHoldsNestedFor A₁ r) &&
      (!(C.parents.contains A₁.id && !C.parents.contains A₂.id) ||
        !C.regions.any fun r => r != .erased && absHoldsNestedFor A₂ r)
    else true
  let noParentAdopt := Ω.abs.all fun P =>
    if P.id != A₁.id && P.id != A₂.id then
      (!(A₁.parents.contains P.id && !A₂.parents.contains P.id) ||
        !A₂.regions.any fun r => r != .erased && !A₁.regions.contains r && absHoldsNestedFor P r) &&
      (!(A₂.parents.contains P.id && !A₁.parents.contains P.id) ||
        !A₁.regions.any fun r => r != .erased && !A₂.regions.contains r && absHoldsNestedFor P r)
    else true
  noCancel && noChildAdopt && noParentAdopt

def entryIsNestedMutBor : AbsProjEntry → Bool
  | .borrowMut _ v =>
    match v.absBorrowMutPointeeTy? with
    | some ty => ty.hasBorrows
    | none => false
  | _ => false

def noDualNestedMutBorPostCancel (Ω : SymState) (A₁ A₂ : RegionAbs) : Bool :=
  if !(A₁.canEnd && A₂.canEnd) then true
  else
    let Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id
    let rem := applyMultiCancel Ω_rem A₁.entries A₂.entries
    !(rem.1.any entryIsNestedMutBor && rem.2.any entryIsNestedMutBor)

/-- High-level symbolic state refinement step descriptor (`StateRelStep`). -/
inductive StateRelStep where
  | valToSym              (h : SymHole) (σ : SymId) (ty : SymTy)
  | valToSymB             (h : SymHole) (σ : SymId) (ty : SymTy) (aid : AbsId) (regions : List RegionVar := [])
  | weakenToBot           (h : SymHole) (ty : SymTy)
  | substSymB             (σ_new σ_old : SymId)
  | moveToAnon            (h : SymHole) (u : LLBC.Unnamed) (ty : SymTy)
  | eraseAnon             (u : LLBC.Unnamed)
  | eraseAllAnons
  | anonToAbs             (u : LLBC.Unnamed) (aidBase : AbsId) (regions : List RegionVar := [])
  | borToAbs              (h : SymHole) (aidBase : AbsId) (regions : List RegionVar := []) (ty : SymTy)
  | freshMutLoanAbs       (h : SymHole) (ℓ_new : LLBC.Loan) (aid : AbsId) (regions : List RegionVar := []) (ty? : Option SymTy := none)
  | reborrowMutBorAbs     (h : SymHole) (ℓ_new : LLBC.Loan) (aid : AbsId) (regions : List RegionVar := []) (ty? : Option SymTy := none)
  | reborrowMutLoanAbs    (h : SymHole) (ℓ_new : LLBC.Loan) (aid : AbsId) (regions : List RegionVar := [])
  | freshSharedLoan       (h : SymHole) (ℓ_new : LLBC.Loan)
  | freshSharedBorrow     (h : SymHole) (ℓ : LLBC.Loan) (u : LLBC.Unnamed) (ty : SymTy)
  | splitProjTuple        (aid : AbsId) (entryIdx : Nat)
  | splitProjAdt          (aid : AbsId) (entryIdx : Nat)
  | splitProjRegions      (aid : AbsId) (entryIdx : Nat) (R₁ R₂ : List RegionVar)
  | mergeAbs              (aid₁ aid₂ newAid : AbsId)
  | mergeParentChild      (aid₁ aid₂ newAid : AbsId)
  | absEndSharedLoanDrop  (aid : AbsId) (entryIdx : Nat)
  | absEndDupSharedBorrow (aid : AbsId) (entryIdx : Nat)
  | absPerm               (aid : AbsId) (entries' : List AbsProjEntry)
  | clearAbs              (aid : AbsId)
  | pushEmptyAbs          (aid : AbsId) (regions : List RegionVar := [])
  | substLoan             (ℓ_new ℓ_old : LLBC.Loan)
  deriving DecidableEq, Repr

/-- Single-step symbolic state refinement judgment `StateRelStepRel krate opaqueAdts Ω step Ω'`. -/
inductive StateRelStepRel (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    SymState → StateRelStep → SymState → Prop where
  | valToSym {Ω Ω' : SymState} {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
      (hread : h.read? Ω = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
      (hplain : v.isPlain = true) (hnoBorTy : ty.hasBorrows = false)
      (hty : valMatchesErasedTy krate opaqueAdts v ty = true)
      (hfresh : Ω.SymFresh σ) (hwrite : h.write? Ω (.sym σ ty) = some Ω') :
      StateRelStepRel krate opaqueAdts Ω (.valToSym h σ ty) Ω'
  | valToSymB {Ω Ω_mid : SymState} {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
      {aid : AbsId} {regions : List RegionVar} {As : List RegionAbs}
      (hread : h.read? Ω = some v) (hnotInBor : h.insideBorrowMut = false)
      (hnotInShr : h.insideLoanShr = false) (hnoLoans : v.hasNoLoans = true)
      (hnoSymB : v.hasNoSymB = true) (hmutPlain : v.mutBorrowPayloadsPlain = true)
      (hcanMove : v.canMove = true) (hbor : ty.hasBorrows = true)
      (hproj : ty.projRegions ≠ [])
      (hflat : ty.flatMut = true) (hnoErased : regions.all (· != .erased) = true)
      (hty : valMatchesErasedTy krate opaqueAdts v ty = true)
      (hfreshSym : Ω.SymFresh σ) (hfreshAbs : Ω.AbsIdFresh aid)
      (htoAbs : ToAbs krate opaqueAdts v As) (hwrite : h.write? Ω (.symB σ ty) = some Ω_mid) :
      StateRelStepRel krate opaqueAdts Ω (.valToSymB h σ ty aid regions)
        (Ω_mid.pushAbs
          { id := aid, regions
            entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) })
  | weakenToBot {Ω Ω' : SymState} {h : SymHole} {v : SymVal} {ty : SymTy}
      (hread : h.read? Ω = some v) (hnotInBor : h.insideBorrowMut = false)
      (hnotInShr : h.insideLoanShr = false) (hnoLB : v.hasNoLoansOrBorrows = true)
      (hty : valMatchesErasedTy krate opaqueAdts v ty = true) (hwrite : h.write? Ω (.bot ty) = some Ω') :
      StateRelStepRel krate opaqueAdts Ω (.weakenToBot h ty) Ω'
  | substSymB {Ω : SymState} {σ_new σ_old : SymId}
      (hbound : Ω.containsSymB σ_old) (hfresh : Ω.SymFresh σ_new)
      (hvalid : Ω.ValidSubstSymB σ_old) :
      StateRelStepRel krate opaqueAdts Ω (.substSymB σ_new σ_old) (Ω.substSymB σ_new σ_old)
  | moveToAnon {Ω Ω₁ : SymState} {h : SymHole} {v : SymVal} {u : LLBC.Unnamed} {ty : SymTy}
      (hread : h.read? Ω = some v) (hnoOut : v.hasOuterLoan = false) (hnotBot : v.isBot = false)
      (hnotInBor : h.insideBorrowMut = false) (hnotInShr : h.insideLoanShr = false)
      (hfresh : Ω.AnonFresh u) (hty : valMatchesErasedTy krate opaqueAdts v ty = true)
      (hwrite : h.write? Ω (.bot ty) = some Ω₁) :
      StateRelStepRel krate opaqueAdts Ω (.moveToAnon h u ty) (Ω₁.setAnon u v)
  | eraseAnon {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal}
      (hlook : Ω.getAnon? u = some v) (hnoLB : v.hasNoLoansOrBorrows = true) :
      StateRelStepRel krate opaqueAdts Ω (.eraseAnon u) (Ω.eraseAnon u)
  | eraseAllAnons {Ω Ω' : SymState}
      (hclean : Ω' = { Ω with anons := Ω.anons.toList.foldl (fun acc (u, v) =>
        if v.hasNoLoansOrBorrows then acc.erase u else acc) Ω.anons }) :
      StateRelStepRel krate opaqueAdts Ω .eraseAllAnons Ω'
  | anonToAbs {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal} {aidBase : AbsId}
      {regions : List RegionVar} {As : List RegionAbs}
      (hlook : Ω.getAnon? u = some v) (hnoErased : regions.all (· != .erased) = true)
      (htoAbs : ToAbs krate opaqueAdts v As) (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id) :
      StateRelStepRel krate opaqueAdts Ω (.anonToAbs u aidBase regions) ((Ω.eraseAnon u).pushAbsList As)
  | borToAbs {Ω Ω₁ : SymState} {h : SymHole} {v : SymVal} {aidBase : AbsId}
      {regions : List RegionVar} {ty : SymTy} {As : List RegionAbs}
      (hread : h.read? Ω = some v) (hnoOut : v.hasOuterLoan = false) (hnotBot : v.isBot = false)
      (hnotInBor : h.insideBorrowMut = false) (hnotInShr : h.insideLoanShr = false)
      (hnoErased : regions.all (· != .erased) = true) (hty : valMatchesErasedTy krate opaqueAdts v ty = true)
      (htoAbs : ToAbs krate opaqueAdts v As) (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id)
      (hwrite : h.write? Ω (.bot ty) = some Ω₁) :
      StateRelStepRel krate opaqueAdts Ω (.borToAbs h aidBase regions ty) (Ω₁.pushAbsList As)
  | freshMutLoanAbs {Ω Ω₁ : SymState} {h : SymHole} {v : SymVal} {ℓ_new : LLBC.Loan}
      {aid : AbsId} {regions : List RegionVar} {ty? : Option SymTy} {ty : SymTy}
      (hread : h.read? Ω = some v) (hphys : h.hasPhysicalPlace = true)
      (hnotInShr : h.insideLoanShr = false) (hplain : v.isPlain = true)
      (hty : ty?.orElse (fun _ => v.ty?) = some ty) (hnoBorTy : ty.hasBorrows = false)
      (hmatch : valMatchesErasedTy krate opaqueAdts v ty = true)
      (hnoErased : regions.all (· != .erased) = true)
      (hfreshLoan : Ω.LoanFresh ℓ_new) (hfreshAbs : Ω.AbsIdFresh aid)
      (hwrite : h.write? Ω (.loanMut ℓ_new ty) = some Ω₁) :
      StateRelStepRel krate opaqueAdts Ω (.freshMutLoanAbs h ℓ_new aid regions ty?)
        (Ω₁.pushAbs { id := aid, regions, entries := [.borrowMut ℓ_new (.ignored ty)] })
  | reborrowMutBorAbs {Ω Ω₁ : SymState} {h : SymHole} {ℓ₀ ℓ_new : LLBC.Loan} {v : SymVal}
      {aid : AbsId} {regions : List RegionVar} {ty? : Option SymTy} {ty : SymTy}
      (hread : h.read? Ω = some (.borrowMut ℓ₀ v)) (hnotInShr : h.insideLoanShr = false)
      (hnoBot : v.srHasNoBot = true) (hty : ty?.orElse (fun _ => v.ty?) = some ty)
      (hnested : (!ty.hasBorrows || ty.nestedMutShapeOk) = true)
      (hmatch : valMatchesErasedTy krate opaqueAdts v ty = true)
      (hnoErased : regions.all (· != .erased) = true)
      (hfreshLoan : Ω.LoanFresh ℓ_new) (hfreshAbs : Ω.AbsIdFresh aid)
      (hwrite : h.write? Ω (.borrowMut ℓ_new v) = some Ω₁) :
      StateRelStepRel krate opaqueAdts Ω (.reborrowMutBorAbs h ℓ_new aid regions ty?)
        (Ω₁.pushAbs { id := aid, regions, entries := [.borrowMut ℓ₀ (.ignored ty), .loanMut ℓ_new ty] })
  | reborrowMutLoanAbs {Ω Ω₁ : SymState} {h : SymHole} {ℓ₀ ℓ_new : LLBC.Loan} {ty : SymTy}
      {aid : AbsId} {regions : List RegionVar}
      (hread : h.read? Ω = some (.loanMut ℓ₀ ty)) (hphys : h.hasPhysicalPlace = true)
      (hnotInShr : h.insideLoanShr = false)
      (hnested : (!ty.hasBorrows || ty.nestedMutShapeOk) = true)
      (hnoErased : regions.all (· != .erased) = true)
      (hfreshLoan : Ω.LoanFresh ℓ_new) (hfreshAbs : Ω.AbsIdFresh aid)
      (hwrite : h.write? Ω (.loanMut ℓ_new ty) = some Ω₁) :
      StateRelStepRel krate opaqueAdts Ω (.reborrowMutLoanAbs h ℓ_new aid regions)
        (Ω₁.pushAbs { id := aid, regions, entries := [.borrowMut ℓ_new (.ignored ty), .loanMut ℓ₀ ty] })
  | freshSharedLoan {Ω Ω' : SymState} {h : SymHole} {v : SymVal} {ℓ_new : LLBC.Loan}
      (hread : h.read? Ω = some v) (hphys : h.hasPhysicalPlace = true)
      (hnotInShr : h.insideLoanShr = false) (hnotLoanShr : v.isLoanShr = false)
      (hnoLoans : v.hasLoans = false) (hnoBot : v.srHasNoBot = true)
      (hnoRes : v.hasResBorrow = false) (hnoIgn : v.hasIgnored = false)
      (hnoSymB : v.hasNoSymB = true)
      (hfreshLoan : Ω.LoanFresh ℓ_new) (hwrite : h.write? Ω (.loanShr ℓ_new v) = some Ω') :
      StateRelStepRel krate opaqueAdts Ω (.freshSharedLoan h ℓ_new) Ω'
  | freshSharedBorrow {Ω : SymState} {h : SymHole} {ℓ : LLBC.Loan} {snap : SymVal}
      {u : LLBC.Unnamed} {ty : SymTy}
      (hread : h.read? Ω = some (.loanShr ℓ snap)) (hfreshAnon : Ω.AnonFresh u)
      (hty : valMatchesErasedTy krate opaqueAdts snap ty = true) :
      StateRelStepRel krate opaqueAdts Ω (.freshSharedBorrow h ℓ u ty) (Ω.setAnon u (.borrowShr ℓ ty))
  | splitProjTuple {Ω : SymState} {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
      {pre suf repl : List AbsProjEntry}
      (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
      (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
      (hsplit : splitProjTupleEntry? e = some repl) :
      StateRelStepRel krate opaqueAdts Ω (.splitProjTuple A.id idx) (Ω.updateAbsEntries A.id (pre ++ repl ++ suf))
  | splitProjAdt {Ω : SymState} {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
      {pre suf repl : List AbsProjEntry}
      (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
      (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
      (hsplit : splitProjAdtEntry? krate opaqueAdts 16 e = some repl) :
      StateRelStepRel krate opaqueAdts Ω (.splitProjAdt A.id idx) (Ω.updateAbsEntries A.id (pre ++ repl ++ suf))
  | splitProjRegions {Ω : SymState} {A : RegionAbs} {idx : Nat} {e : AbsProjEntry}
      {pre suf repl : List AbsProjEntry} {R₁ R₂ : List RegionVar}
      (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
      (hes : A.entries = pre ++ [e] ++ suf) (hlen : pre.length = idx)
      (hsplit : splitProjRegionsEntry? R₁ R₂ e = some repl) :
      StateRelStepRel krate opaqueAdts Ω (.splitProjRegions A.id idx R₁ R₂) (Ω.updateAbsEntries A.id (pre ++ repl ++ suf))
  | mergeAbs {Ω : SymState} {A₁ A₂ A_merged : RegionAbs}
      (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
      (hne : A₁.id ≠ A₂.id) (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
      (hacyc : Ω.parentsReachable A₁.id A₂.id = false ∧ Ω.parentsReachable A₂.id A₁.id = false)
      (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
      (hmerge : MergeAbs A₁ A₂ A_merged)
      (hnoUncancMut :
        (∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false) ∧
        (∀ ℓ, A₂.containsLoanMut ℓ = true → A₁.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false))
      (hnoUncancProj : hasUncancProj A₁ A₂ A_merged = false ∧ hasUncancProj A₂ A₁ A_merged = false)
      (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false →
        ((Ω.removeAbs A₁.id).removeAbs A₂.id).LoanFresh ℓ ∧ A_merged.containsLoan ℓ = false)
      (hnoDupShr : ∀ ℓ, A₂.containsBorrowShrRes ℓ = true → A_merged.containsBorrowShrRes ℓ = false →
        ¬ ((Ω.removeAbs A₁.id).removeAbs A₂.id).containsLoanShr ℓ) :
      StateRelStepRel krate opaqueAdts Ω (.mergeAbs A₁.id A₂.id A_merged.id)
        (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
  | mergeParentChild {Ω : SymState} {A₁ A₂ A_merged : RegionAbs}
      (hA₁ : Ω.findAbs? A₁.id = some A₁) (hA₂ : Ω.findAbs? A₂.id = some A₂)
      (hne : A₁.id ≠ A₂.id) (hchild : A₂.id ∈ A₁.parents) (hnoRev : A₁.id ∉ A₂.parents)
      (huniq₁ : Ω.UniqueAbsAt A₁.id) (huniq₂ : Ω.UniqueAbsAt A₂.id)
      (hnoBack : Ω.parentsReachable A₂.id A₁.id = false)
      (hnoIndirect : ∀ p ∈ A₁.parents, p ≠ A₂.id → Ω.parentsReachable p A₂.id = false)
      (hfresh : ((Ω.removeAbs A₁.id).removeAbs A₂.id).AbsIdFresh A_merged.id)
      (hmerge : MergeAbs { A₁ with parents := A₁.parents.filter (· != A₂.id) } A₂ A_merged)
      (hnoUncancMut :
        (∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false) ∧
        (∀ ℓ, A₂.containsLoanMut ℓ = true → A₁.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false))
      (hnoUncancProj : hasUncancProj A₁ A₂ A_merged = false)
      (hnoDupMut : ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false →
        ((Ω.removeAbs A₁.id).removeAbs A₂.id).LoanFresh ℓ ∧ A_merged.containsLoan ℓ = false)
      (hnoDupShr : ∀ ℓ, A₂.containsBorrowShrRes ℓ = true → A_merged.containsBorrowShrRes ℓ = false →
        ¬ ((Ω.removeAbs A₁.id).removeAbs A₂.id).containsLoanShr ℓ) :
      StateRelStepRel krate opaqueAdts Ω (.mergeParentChild A₁.id A₂.id A_merged.id)
        (((((Ω.removeAbs A₁.id).removeAbs A₂.id).rewriteParentAll A_merged.id A₁.id).rewriteParentAll
          A_merged.id A₂.id).dedupParentsAll.pushAbs A_merged)
  | absEndSharedLoanDrop {Ω : SymState} {A : RegionAbs} {idx : Nat} {ℓ : LLBC.Loan} {snap : SymVal}
      {pre suf : List AbsProjEntry}
      (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
      (hes : A.entries = pre ++ [.loanShr ℓ snap] ++ suf) (hlen : pre.length = idx)
      (hnoBor : ¬ Ω.containsBorrowShrRes ℓ) (hdrop : snap.isShrDropVal = true)
      (hfresh : (Ω.updateAbsEntries A.id (pre ++ suf)).LoanFresh ℓ)
      (hbacked : ∀ ℓ₂ ∈ shrBorrowsInVal snap,
        (Ω.updateAbsEntries A.id (pre ++ suf)).containsLoanShr ℓ₂ ∧
        ((Ω.updateAbsEntries A.id (pre ++ suf)).hasSymBOrProjBorrows = true →
          (Ω.updateAbsEntries A.id (pre ++ suf)).containsBorrowShr ℓ₂))
      (hnoSymB : Ω.hasSymBOrProjBorrows = false) :
      StateRelStepRel krate opaqueAdts Ω (.absEndSharedLoanDrop A.id idx) (Ω.updateAbsEntries A.id (pre ++ suf))
  | absEndDupSharedBorrow {Ω : SymState} {A : RegionAbs} {idx : Nat} {ℓ : LLBC.Loan}
      {ty₁ ty₂ : SymTy} {pre suf : List AbsProjEntry}
      (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
      (hes : A.entries = pre ++ [.borrowShr ℓ ty₁, .borrowShr ℓ ty₂] ++ suf)
      (hlen : pre.length = idx) (hloan : Ω.containsLoanShr ℓ) :
      StateRelStepRel krate opaqueAdts Ω (.absEndDupSharedBorrow A.id idx)
        (Ω.updateAbsEntries A.id (pre ++ [.borrowShr ℓ ty₁] ++ suf))
  | absPerm {Ω : SymState} {A : RegionAbs} {es' : List AbsProjEntry}
      (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id) (hperm : A.entries.Perm es') :
      StateRelStepRel krate opaqueAdts Ω (.absPerm A.id es') (Ω.updateAbsEntries A.id es')
  | clearAbs {Ω : SymState} {A : RegionAbs}
      (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
      (hempty : A.entries = []) (hparents : A.parents = []) (hcanEnd : A.canEnd = true)
      (hnoWaiter : ∀ C ∈ Ω.abs, A.id ∉ C.parents) :
      StateRelStepRel krate opaqueAdts Ω (.clearAbs A.id) (Ω.removeAbs A.id)
  | pushEmptyAbs {Ω : SymState} {aid : AbsId} {regions : List RegionVar}
      (hfresh : Ω.AbsIdFresh aid) (hnoErased : regions.all (· != .erased) = true) :
      StateRelStepRel krate opaqueAdts Ω (.pushEmptyAbs aid regions) (Ω.pushAbs { id := aid, regions })
  | substLoan {Ω : SymState} {ℓ_new ℓ_old : LLBC.Loan}
      (hfresh : Ω.LoanFresh ℓ_new) (hvalid : Ω.ValidSubstLoan ℓ_old)
      (hnotStatic : Ω.getStaticLoan? ℓ_old = none) :
      StateRelStepRel krate opaqueAdts Ω (.substLoan ℓ_new ℓ_old) (Ω.substLoan ℓ_new ℓ_old)

/-- Reflexive-transitive symbolic state coarsening / refinement relation (`StateRel`). -/
inductive StateRel (krate : Crate) (opaqueAdts : List TypeDeclId := []) :
    SymState → SymState → Prop where
  | nil (Ω : SymState) : StateRel krate opaqueAdts Ω Ω
  | cons {Ω₀ Ω₁ Ω₂ : SymState} (step : StateRelStep)
      (hstep : StateRelStepRel krate opaqueAdts Ω₀ step Ω₁)
      (hrest : StateRel krate opaqueAdts Ω₁ Ω₂) :
      StateRel krate opaqueAdts Ω₀ Ω₂
  | trans {Ω₀ Ω₁ Ω₂ : SymState}
      (h₀₁ : StateRel krate opaqueAdts Ω₀ Ω₁) (h₁₂ : StateRel krate opaqueAdts Ω₁ Ω₂) :
      StateRel krate opaqueAdts Ω₀ Ω₂

theorem StateRel.refl (krate : Crate) (opaqueAdts : List TypeDeclId := []) (Ω : SymState) :
    StateRel krate opaqueAdts Ω Ω := .nil Ω
theorem StateRel.of_step {krate : Crate} {opaqueAdts : List TypeDeclId} {Ω₀ Ω₁ : SymState} {step : StateRelStep}
    (h : StateRelStepRel krate opaqueAdts Ω₀ step Ω₁) : StateRel krate opaqueAdts Ω₀ Ω₁ := .cons step h (.nil Ω₁)

private def mergeAbsMerged (Ω : SymState) (A₁ A₂ : RegionAbs) (aid₁ aid₂ newAid : AbsId)
    (isParentChild : Bool) : RegionAbs :=
  let Ω_rem := (Ω.removeAbs aid₁).removeAbs aid₂
  let parents₁ := if isParentChild then A₁.parents.filter (· != aid₂) else A₁.parents
  let rem := applyMultiCancel Ω_rem A₁.entries A₂.entries
  { id := newAid, regions := (A₁.regions ++ A₂.regions).eraseDups
    parents := ((parents₁ ++ A₂.parents).filter (fun id => id != aid₁ && id != aid₂ && id != newAid)).eraseDups
    entries := rem.1 ++ rem.2, canEnd := A₁.canEnd && A₂.canEnd }

private def mergeAbsCond (Ω : SymState) (A₁ A₂ : RegionAbs) (aid₁ aid₂ newAid : AbsId)
    (isParentChild : Bool) : Bool :=
  let Ω_rem := (Ω.removeAbs aid₁).removeAbs aid₂
  let A_merged := mergeAbsMerged Ω A₁ A₂ aid₁ aid₂ newAid isParentChild
  let acycOk :=
    if isParentChild then
      A₁.parents.contains aid₂ && !A₂.parents.contains aid₁ && !Ω.parentsReachable aid₂ aid₁ &&
      A₁.parents.all (fun p => p == aid₂ || !Ω.parentsReachable p aid₂)
    else !A₂.parents.contains aid₁ && !A₁.parents.contains aid₂ &&
         !Ω.parentsReachable aid₁ aid₂ && !Ω.parentsReachable aid₂ aid₁
  let dupMutOk := A₁.entries.all fun e => (mutLoansInAbsEntry e).all fun ℓ =>
    if A_merged.containsLoanMut ℓ then true else !Ω_rem.hasLoan ℓ && !A_merged.containsLoan ℓ
  let dupShrOk := A₂.entries.all fun e => (shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e).all fun ℓ =>
    if A_merged.containsBorrowShrRes ℓ then true else !Ω_rem.hasLoanShr ℓ
  let noUncancMut :=
    !(A₁.entries.any fun e => (mutLoansInAbsEntry e).any fun ℓ => A₂.containsBorrowMut ℓ && A_merged.containsLoanMut ℓ) &&
    !(A₂.entries.any fun e => (mutLoansInAbsEntry e).any fun ℓ => A₁.containsBorrowMut ℓ && A_merged.containsLoanMut ℓ)
  let nonEndGuards :=
    (A₁.canEnd || A₂.canEnd) &&
    (A₁.canEnd || (newAid == aid₁ && A₂.parents.isEmpty && Ω.abs.all (fun B => !B.parents.contains aid₂))) &&
    (A₂.canEnd || (newAid == aid₂ && A₁.parents.isEmpty && Ω.abs.all (fun B => !B.parents.contains aid₁)))
  A₁.id == aid₁ && A₂.id == aid₂ && decide (aid₁ ≠ aid₂) &&
    decide (Ω.UniqueAbsAt aid₁) && decide (Ω.UniqueAbsAt aid₂) && !Ω_rem.hasAbsId newAid &&
    A₁.regions.all (· != .erased) && A₂.regions.all (· != .erased) && acycOk &&
    noUncancMut &&
    !hasUncancProj A₁ A₂ A_merged && (isParentChild || !hasUncancProj A₂ A₁ A_merged) &&
    dupMutOk && dupShrOk && nonEndGuards && noCrossWireMerge Ω A₁ A₂ && noDualNestedMutBorPostCancel Ω A₁ A₂

private def evalMergeAbs? (Ω : SymState) (aid₁ aid₂ newAid : AbsId) (isParentChild : Bool) : Option SymState :=
  match Ω.findAbs? aid₁, Ω.findAbs? aid₂ with
  | some A₁, some A₂ =>
    if mergeAbsCond Ω A₁ A₂ aid₁ aid₂ newAid isParentChild then
      let Ω_rem := (Ω.removeAbs aid₁).removeAbs aid₂
      let A_merged := mergeAbsMerged Ω A₁ A₂ aid₁ aid₂ newAid isParentChild
      some ((((Ω_rem.rewriteParentAll newAid aid₁).rewriteParentAll newAid aid₂).dedupParentsAll).pushAbs A_merged)
    else none
  | _, _ => none

/-- Computable single-step applier for `StateRelStep` (`applyStateRelStep?`). -/
def applyStateRelStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) (step : StateRelStep) : Option SymState :=
  match step with
  | .valToSym h σ ty =>
    match h.read? Ω with
    | some v =>
      if v.hasNoLoansOrBorrows && v.isPlain && !ty.hasBorrows &&
         valMatchesErasedTy krate opaqueAdts v ty && !Ω.hasSym σ then
        h.write? Ω (.sym σ ty)
      else none
    | none => none
  | .valToSymB h σ ty aid regions =>
    match h.read? Ω with
    | some v =>
      if !h.insideBorrowMut && !h.insideLoanShr && v.hasNoLoans && v.hasNoSymB &&
         v.mutBorrowPayloadsPlain && v.canMove && ty.hasBorrows && !ty.projRegions.isEmpty && ty.flatMut &&
         regions.all (· != .erased) && valMatchesErasedTy krate opaqueAdts v ty &&
         !Ω.hasSym σ && !Ω.hasAbsId aid then
        match toAbs? krate opaqueAdts (aid + 1) [] v (some ty), h.write? Ω (.symB σ ty) with
        | some (As, _), some Ω_mid =>
          some (Ω_mid.pushAbs
            { id := aid, regions
              entries := As.flatMap RegionAbs.entries ++ ty.projRegions.map (fun r => .projLoans σ ty [r]) })
        | _, _ => none
      else none
    | none => none
  | .weakenToBot h ty =>
    match h.read? Ω with
    | some v =>
      if !h.insideBorrowMut && !h.insideLoanShr && v.hasNoLoansOrBorrows &&
         valMatchesErasedTy krate opaqueAdts v ty then h.write? Ω (.bot ty) else none
    | none => none
  | .substSymB σ_new σ_old =>
    if Ω.hasSymB σ_old && !Ω.hasSym σ_new && Ω.validSubstSymBBool σ_old then some (Ω.substSymB σ_new σ_old) else none
  | .moveToAnon h u ty =>
    match h.read? Ω with
    | some v =>
      if !v.hasOuterLoan && !v.isBot && !h.insideBorrowMut && !h.insideLoanShr &&
         (Ω.getAnon? u).isNone && valMatchesErasedTy krate opaqueAdts v ty then
        (h.write? Ω (.bot ty)).map (·.setAnon u v)
      else none
    | none => none
  | .eraseAnon u =>
    match Ω.getAnon? u with
    | some v => if v.hasNoLoansOrBorrows then some (Ω.eraseAnon u) else none
    | none => none
  | .eraseAllAnons =>
    some { Ω with anons := Ω.anons.toList.foldl (fun acc (u, v) =>
      if v.hasNoLoansOrBorrows then acc.erase u else acc) Ω.anons }
  | .anonToAbs u aidBase regions =>
    match Ω.getAnon? u with
    | some v =>
      if regions.all (· != .erased) then
        match toAbs? krate opaqueAdts aidBase regions v none with
        | some (As, _) => if As.all (fun A => !Ω.hasAbsId A.id) then some ((Ω.eraseAnon u).pushAbsList As) else none
        | none => none
      else none
    | none => none
  | .borToAbs h aidBase regions ty =>
    match h.read? Ω with
    | some v =>
      if !v.hasOuterLoan && !v.isBot && !h.insideBorrowMut && !h.insideLoanShr &&
         regions.all (· != .erased) && valMatchesErasedTy krate opaqueAdts v ty then
        match toAbs? krate opaqueAdts aidBase regions v (some ty), h.write? Ω (.bot ty) with
        | some (As, _), some Ω₁ => if As.all (fun A => !Ω.hasAbsId A.id) then some (Ω₁.pushAbsList As) else none
        | _, _ => none
      else none
    | none => none
  | .freshMutLoanAbs h ℓ_new aid regions ty? =>
    match h.read? Ω with
    | some v =>
      match ty?.orElse (fun _ => v.ty?) with
      | some ty =>
        if h.hasPhysicalPlace && !h.insideLoanShr && v.isPlain && !ty.hasBorrows &&
           valMatchesErasedTy krate opaqueAdts v ty &&
           regions.all (· != .erased) && !Ω.hasLoan ℓ_new && !Ω.hasAbsId aid then
          (h.write? Ω (.loanMut ℓ_new ty)).map fun Ω₁ =>
            Ω₁.pushAbs { id := aid, regions, entries := [.borrowMut ℓ_new (.ignored ty)] }
        else none
      | none => none
    | none => none
  | .reborrowMutBorAbs h ℓ_new aid regions ty? =>
    match h.read? Ω with
    | some (.borrowMut ℓ₀ v) =>
      match ty?.orElse (fun _ => v.ty?) with
      | some ty =>
        if !h.insideLoanShr && v.srHasNoBot && (!ty.hasBorrows || ty.nestedMutShapeOk) &&
           valMatchesErasedTy krate opaqueAdts v ty &&
           regions.all (· != .erased) && !Ω.hasLoan ℓ_new && !Ω.hasAbsId aid then
          (h.write? Ω (.borrowMut ℓ_new v)).map fun Ω₁ =>
            Ω₁.pushAbs { id := aid, regions, entries := [.borrowMut ℓ₀ (.ignored ty), .loanMut ℓ_new ty] }
        else none
      | none => none
    | _ => none
  | .reborrowMutLoanAbs h ℓ_new aid regions =>
    match h.read? Ω with
    | some (.loanMut ℓ₀ ty) =>
      if h.hasPhysicalPlace && !h.insideLoanShr && (!ty.hasBorrows || ty.nestedMutShapeOk) &&
         regions.all (· != .erased) && !Ω.hasLoan ℓ_new && !Ω.hasAbsId aid then
        (h.write? Ω (.loanMut ℓ_new ty)).map fun Ω₁ =>
          Ω₁.pushAbs { id := aid, regions, entries := [.borrowMut ℓ_new (.ignored ty), .loanMut ℓ₀ ty] }
      else none
    | _ => none
  | .freshSharedLoan h ℓ_new =>
    match h.read? Ω with
    | some v =>
      if h.hasPhysicalPlace && !h.insideLoanShr && !v.isLoanShr && !v.hasLoans &&
         v.srHasNoBot && !v.hasResBorrow && !v.hasIgnored && v.hasNoSymB && !Ω.hasLoan ℓ_new then
        h.write? Ω (.loanShr ℓ_new v)
      else none
    | none => none
  | .freshSharedBorrow h ℓ u ty =>
    match h.read? Ω with
    | some (.loanShr ℓ' snap) =>
      if ℓ' == ℓ && (Ω.getAnon? u).isNone && valMatchesErasedTy krate opaqueAdts snap ty then
        some (Ω.setAnon u (.borrowShr ℓ ty))
      else none
    | _ => none
  | .splitProjTuple aid idx =>
    match Ω.findAbs? aid with
    | some A =>
      if A.id == aid && decide (Ω.UniqueAbsAt aid) then
        match splitListAt? A.entries idx with
        | some (pre, e, suf) => (splitProjTupleEntry? e).map fun repl => Ω.updateAbsEntries aid (pre ++ repl ++ suf)
        | none => none
      else none
    | none => none
  | .splitProjAdt aid idx =>
    match Ω.findAbs? aid with
    | some A =>
      if A.id == aid && decide (Ω.UniqueAbsAt aid) then
        match splitListAt? A.entries idx with
        | some (pre, e, suf) =>
          (splitProjAdtEntry? krate opaqueAdts 16 e).map fun repl => Ω.updateAbsEntries aid (pre ++ repl ++ suf)
        | none => none
      else none
    | none => none
  | .splitProjRegions aid idx R₁ R₂ =>
    match Ω.findAbs? aid with
    | some A =>
      if A.id == aid && decide (Ω.UniqueAbsAt aid) then
        match splitListAt? A.entries idx with
        | some (pre, e, suf) => (splitProjRegionsEntry? R₁ R₂ e).map fun repl => Ω.updateAbsEntries aid (pre ++ repl ++ suf)
        | none => none
      else none
    | none => none
  | .mergeAbs aid₁ aid₂ newAid => evalMergeAbs? Ω aid₁ aid₂ newAid false
  | .mergeParentChild aid₁ aid₂ newAid => evalMergeAbs? Ω aid₁ aid₂ newAid true
  | .absEndSharedLoanDrop aid idx =>
    match Ω.findAbs? aid with
    | some A =>
      if A.id == aid && decide (Ω.UniqueAbsAt aid) then
        match splitListAt? A.entries idx with
        | some (pre, .loanShr ℓ snap, suf) =>
          let Ω' := Ω.updateAbsEntries aid (pre ++ suf)
          if !Ω.hasSymBOrProjBorrows && !Ω.hasBorrowShrRes ℓ && snap.isShrDropVal && !Ω'.hasLoan ℓ &&
             (shrBorrowsInVal snap).all (fun ℓ₂ =>
               Ω'.hasLoanShr ℓ₂ && (!Ω'.hasSymBOrProjBorrows || Ω'.hasBorrowShr ℓ₂)) then some Ω' else none
        | _ => none
      else none
    | none => none
  | .absEndDupSharedBorrow aid idx =>
    match Ω.findAbs? aid with
    | some A =>
      if A.id == aid && decide (Ω.UniqueAbsAt aid) then
        match splitListAt? A.entries idx with
        | some (pre, .borrowShr ℓ ty₁, .borrowShr ℓ' _ :: suf) =>
          if ℓ' == ℓ && Ω.hasLoanShr ℓ then some (Ω.updateAbsEntries aid (pre ++ [.borrowShr ℓ ty₁] ++ suf)) else none
        | _ => none
      else none
    | none => none
  | .absPerm aid es' =>
    match Ω.findAbs? aid with
    | some A =>
      if A.id == aid && decide (Ω.UniqueAbsAt aid) && decide (A.entries.Perm es') then
        some (Ω.updateAbsEntries aid es')
      else none
    | none => none
  | .clearAbs aid =>
    match Ω.findAbs? aid with
    | some A =>
      if A.id == aid && decide (Ω.UniqueAbsAt aid) && A.entries.isEmpty && A.parents.isEmpty &&
         A.canEnd && Ω.abs.all (fun C => !C.parents.contains aid) then
        some (Ω.removeAbs aid)
      else none
    | none => none
  | .pushEmptyAbs aid regions =>
    if !Ω.hasAbsId aid && regions.all (· != .erased) then some (Ω.pushAbs { id := aid, regions }) else none
  | .substLoan ℓ_new ℓ_old =>
    if !Ω.hasLoan ℓ_new && Ω.validSubstLoanBool ℓ_old then some (Ω.substLoan ℓ_new ℓ_old) else none

private theorem dupMutOk_sound {Ω_rem : SymState} {A₁ A_merged : RegionAbs}
    (h : (A₁.entries.all fun e => (mutLoansInAbsEntry e).all fun ℓ =>
      if A_merged.containsLoanMut ℓ then true else !Ω_rem.hasLoan ℓ && !A_merged.containsLoan ℓ) = true) :
    ∀ ℓ, A₁.containsLoanMut ℓ = true → A_merged.containsLoanMut ℓ = false →
      Ω_rem.LoanFresh ℓ ∧ A_merged.containsLoan ℓ = false := by
  intro ℓ h1 h2
  simp only [RegionAbs.containsLoanMut, List.any_eq_true] at h1
  obtain ⟨e, he, hce⟩ := h1
  have hall := List.all_eq_true.mp (List.all_eq_true.mp h e he) ℓ ((mem_mutLoansInAbsEntry_iff ℓ e).mpr hce)
  rw [h2] at hall; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hall
  exact ⟨(Ω_rem.hasLoan_false_iff_loanFresh ℓ).mp hall.1, hall.2⟩

private theorem dupShrOk_sound {Ω_rem : SymState} {A₂ A_merged : RegionAbs}
    (h : (A₂.entries.all fun e => (shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e).all fun ℓ =>
      if A_merged.containsBorrowShrRes ℓ then true else !Ω_rem.hasLoanShr ℓ) = true) :
    ∀ ℓ, A₂.containsBorrowShrRes ℓ = true → A_merged.containsBorrowShrRes ℓ = false →
      ¬ Ω_rem.containsLoanShr ℓ := by
  intro ℓ h1 h2 hls
  simp only [RegionAbs.containsBorrowShrRes, List.any_eq_true] at h1
  obtain ⟨e, he, hce⟩ := h1
  have hmem : ℓ ∈ shrBorrowsInAbsEntry e ++ resBorrowsInAbsEntry e :=
    List.mem_append.mpr ((mem_shrOrResBorrowsInAbsEntry_iff ℓ e).mpr hce)
  have hall := List.all_eq_true.mp (List.all_eq_true.mp h e he) ℓ hmem
  rw [h2] at hall; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true'] at hall
  rw [(Ω_rem.hasLoanShr_iff_containsLoanShr ℓ).mpr hls] at hall; cases hall

private theorem noUncancMut_sound {A₁ A₂ A_merged : RegionAbs}
    (h : (A₁.entries.any fun e => (mutLoansInAbsEntry e).any fun ℓ =>
      A₂.containsBorrowMut ℓ && A_merged.containsLoanMut ℓ) = false) :
    ∀ ℓ, A₁.containsLoanMut ℓ = true → A₂.containsBorrowMut ℓ = true → A_merged.containsLoanMut ℓ = false := by
  intro ℓ h1 h2
  cases hcm : A_merged.containsLoanMut ℓ with
  | false => rfl
  | true =>
    exfalso; simp only [List.any_eq_false] at h
    simp only [RegionAbs.containsLoanMut, List.any_eq_true] at h1
    obtain ⟨e, he, hce⟩ := h1
    have hf := List.any_eq_false.mp (Bool.eq_false_iff.mpr (h e he)) ℓ ((mem_mutLoansInAbsEntry_iff ℓ e).mpr hce)
    simp [h2, hcm] at hf

private theorem evalMergeAbs?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {aid₁ aid₂ newAid : AbsId}
    {isParentChild : Bool} (h : evalMergeAbs? Ω aid₁ aid₂ newAid isParentChild = some Ω') :
    StateRelStepRel krate opaqueAdts Ω
      (if isParentChild then .mergeParentChild aid₁ aid₂ newAid else .mergeAbs aid₁ aid₂ newAid) Ω' := by
  dsimp only [evalMergeAbs?] at h
  cases hfa₁ : Ω.findAbs? aid₁ with
  | none => rw [hfa₁] at h; cases h
  | some A₁ =>
    cases hfa₂ : Ω.findAbs? aid₂ with
    | none => rw [hfa₁, hfa₂] at h; cases h
    | some A₂ =>
      rw [hfa₁, hfa₂] at h; dsimp only at h
      cases hc : mergeAbsCond Ω A₁ A₂ aid₁ aid₂ newAid isParentChild with
      | false => rw [hc] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h; injection h with hEq; subst hEq
        cases isParentChild with
        | false =>
          simp only [mergeAbsCond, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.and_eq_true,
            Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem, decide_eq_false_iff_not] at hc
          rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hu₁⟩, hu₂⟩, hfNew⟩, hreg₁⟩, hreg₂⟩, ⟨⟨⟨hn21, hn12⟩, hr12⟩, hr21⟩⟩, ⟨hnoMut₁, hnoMut₂⟩⟩, hnoP₁⟩, hnoP₂⟩, hdMut⟩, hdShr⟩, _⟩, _⟩, _⟩
          exact .mergeAbs hfa₁ hfa₂ hne hu₁ hu₂ ⟨hr12, hr21⟩
            ((_root_.Aeneas.Sym.SymState.hasAbsId_false_iff_absIdFresh _ _).mp hfNew)
            (mergeAbs_of_applyMultiCancel hne ⟨hn21, hn12⟩ ⟨hreg₁, hreg₂⟩)
            ⟨noUncancMut_sound hnoMut₁, noUncancMut_sound hnoMut₂⟩ ⟨hnoP₁, hnoP₂⟩
            (dupMutOk_sound hdMut) (dupShrOk_sound hdShr)
        | true =>
          simp only [mergeAbsCond, ↓reduceIte, Bool.true_or, and_true, Bool.and_eq_true,
            Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq, List.contains_eq_mem, decide_eq_false_iff_not] at hc
          rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, hne⟩, hu₁⟩, hu₂⟩, hfNew⟩, hreg₁⟩, hreg₂⟩, ⟨⟨⟨h12, hn21⟩, hr21⟩, hnoInd⟩⟩, ⟨hnoMut₁, hnoMut₂⟩⟩, hnoP₁⟩, hdMut⟩, hdShr⟩, _⟩, _⟩, _⟩
          have hnoIndirect : ∀ p ∈ A₁.parents, p ≠ A₂.id → Ω.parentsReachable p A₂.id = false := by
            intro p hp hne_p
            have hp' := List.all_eq_true.mp hnoInd p hp
            simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', hne_p, false_or] at hp'
            exact hp'
          have hwaits : ({ A₁ with parents := A₁.parents.filter (· != A₂.id) } : RegionAbs).id ∉ A₂.parents ∧
              A₂.id ∉ ({ A₁ with parents := A₁.parents.filter (· != A₂.id) } : RegionAbs).parents :=
            ⟨hn21, by simp⟩
          have hm := mergeAbs_of_applyMultiCancel (Ω_rem := (Ω.removeAbs A₁.id).removeAbs A₂.id)
            (A₁ := { A₁ with parents := A₁.parents.filter (· != A₂.id) }) (A₂ := A₂) (newId := newAid)
            hne hwaits ⟨hreg₁, hreg₂⟩
          exact .mergeParentChild hfa₁ hfa₂ hne h12 hn21 hu₁ hu₂ hr21 hnoIndirect
            ((_root_.Aeneas.Sym.SymState.hasAbsId_false_iff_absIdFresh _ _).mp hfNew)
            hm ⟨noUncancMut_sound hnoMut₁, noUncancMut_sound hnoMut₂⟩ hnoP₁
            (dupMutOk_sound hdMut) (dupShrOk_sound hdShr)

theorem applyStateRelStep?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {step : StateRelStep}
    (h : applyStateRelStep? krate opaqueAdts Ω step = some Ω') :
    StateRelStepRel krate opaqueAdts Ω step Ω' := by
  cases step with
  | valToSym h_hole σ ty =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i v hread; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact .valToSym hread hc.1.1.1.1 hc.1.1.1.2 hc.1.1.2 hc.1.2 ((Ω.hasSym_false_iff_symFresh σ).mp hc.2) h
  | valToSymB h_hole σ ty aid regions =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i v hread; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnb, hns⟩, hnl⟩, hnsb⟩, hmp⟩, hcm⟩, hbor⟩, hproj⟩, hfl⟩, hne⟩, hty⟩, hfs⟩, hfa⟩
    split at h <;> try contradiction
    rename_i As _ Ω_mid hto hw; injection h with hEq; subst hEq
    exact .valToSymB hread hnb hns hnl hnsb hmp hcm hbor (by intro hnil; simp [hnil] at hproj) hfl hne hty
      ((Ω.hasSym_false_iff_symFresh σ).mp hfs) ((Ω.hasAbsId_false_iff_absIdFresh aid).mp hfa)
      (toAbs?_spec hto).1 hw
  | weakenToBot h_hole ty =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i v hread; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact .weakenToBot hread hc.1.1.1 hc.1.1.2 hc.1.2 hc.2 h
  | substSymB σ_new σ_old =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    injection h with hEq; subst hEq
    exact .substSymB ((Ω.hasSymB_iff_containsSymB σ_old).mp hc.1.1) ((Ω.hasSym_false_iff_symFresh σ_new).mp hc.1.2)
      (SymState.validSubstSymB_of_bool hc.2)
  | moveToAnon h_hole u ty =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i v hread; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at hc
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hw, rfl⟩
    exact .moveToAnon hread hc.1.1.1.1.1 hc.1.1.1.1.2 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2 hw
  | eraseAnon u =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i v hlook; split at h <;> try contradiction
    injection h with hEq; subst hEq; exact .eraseAnon hlook ‹_›
  | eraseAllAnons =>
    simp only [applyStateRelStep?, Option.some.injEq] at h; exact .eraseAllAnons h.symm
  | anonToAbs u aidBase regions =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i v hlook; split at h <;> try contradiction
    rename_i hnoEr; split at h <;> try contradiction
    rename_i As _ hto; split at h <;> try contradiction
    rename_i hall; injection h with hEq; subst hEq
    refine .anonToAbs hlook hnoEr (toAbs?_spec hto).1 fun A hA => ?_
    have hf := List.all_eq_true.mp hall A hA
    simp only [Bool.not_eq_true'] at hf; exact (Ω.hasAbsId_false_iff_absIdFresh A.id).mp hf
  | borToAbs h_hole aidBase regions ty =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i v hread; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    split at h <;> try contradiction
    rename_i As _ Ω₁ hto hw; split at h <;> try contradiction
    rename_i hall; injection h with hEq; subst hEq
    refine .borToAbs hread hc.1.1.1.1.1 hc.1.1.1.1.2 hc.1.1.1.2 hc.1.1.2 hc.1.2 hc.2 (toAbs?_spec hto).1 (fun A hA => ?_) hw
    have hf := List.all_eq_true.mp hall A hA
    simp only [Bool.not_eq_true'] at hf; exact (Ω.hasAbsId_false_iff_absIdFresh A.id).mp hf
  | freshMutLoanAbs h_hole ℓ_new aid regions ty? =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i v hread; split at h <;> try contradiction
    rename_i ty hty; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hw, rfl⟩
    exact .freshMutLoanAbs hread hc.1.1.1.1.1.1.1 hc.1.1.1.1.1.1.2 hc.1.1.1.1.1.2 hty hc.1.1.1.1.2 hc.1.1.1.2
      hc.1.1.2 ((Ω.hasLoan_false_iff_loanFresh ℓ_new).mp hc.1.2) ((Ω.hasAbsId_false_iff_absIdFresh aid).mp hc.2) hw
  | reborrowMutBorAbs h_hole ℓ_new aid regions ty? =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i ℓ₀ v hread; split at h <;> try contradiction
    rename_i ty hty; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hw, rfl⟩
    exact .reborrowMutBorAbs hread hc.1.1.1.1.1.1 hc.1.1.1.1.1.2 hty hc.1.1.1.1.2 hc.1.1.1.2 hc.1.1.2
      ((Ω.hasLoan_false_iff_loanFresh ℓ_new).mp hc.1.2) ((Ω.hasAbsId_false_iff_absIdFresh aid).mp hc.2) hw
  | reborrowMutLoanAbs h_hole ℓ_new aid regions =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i ℓ₀ ty hread; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [Option.map_eq_some_iff] at h; rcases h with ⟨Ω₁, hw, rfl⟩
    exact .reborrowMutLoanAbs hread hc.1.1.1.1.1 hc.1.1.1.1.2 hc.1.1.1.2 hc.1.1.2
      ((Ω.hasLoan_false_iff_loanFresh ℓ_new).mp hc.1.2) ((Ω.hasAbsId_false_iff_absIdFresh aid).mp hc.2) hw
  | freshSharedLoan h_hole ℓ_new =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i v hread; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact .freshSharedLoan hread hc.1.1.1.1.1.1.1.1 hc.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.2
      hc.1.1.1.1.1.2 hc.1.1.1.1.2 hc.1.1.1.2 hc.1.1.2 hc.1.2
      ((Ω.hasLoan_false_iff_loanFresh ℓ_new).mp hc.2) h
  | freshSharedBorrow h_hole ℓ u ty =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i ℓ' snap hread; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hc
    rcases hc with ⟨⟨rfl, hfr⟩, hty⟩; injection h with hEq; subst hEq
    exact .freshSharedBorrow hread hfr hty
  | splitProjTuple aid idx =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i A hA; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; rcases hc with ⟨rfl, hu⟩
    split at h <;> try contradiction
    rename_i pre e suf hsp; simp only [Option.map_eq_some_iff] at h; rcases h with ⟨repl, hrepl, rfl⟩
    obtain ⟨hes, hlen⟩ := splitListAt?_eq_some_iff.mp hsp
    exact .splitProjTuple hA hu (by simpa using hes) hlen hrepl
  | splitProjAdt aid idx =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i A hA; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; rcases hc with ⟨rfl, hu⟩
    split at h <;> try contradiction
    rename_i pre e suf hsp; simp only [Option.map_eq_some_iff] at h; rcases h with ⟨repl, hrepl, rfl⟩
    obtain ⟨hes, hlen⟩ := splitListAt?_eq_some_iff.mp hsp
    exact .splitProjAdt hA hu (by simpa using hes) hlen hrepl
  | splitProjRegions aid idx R₁ R₂ =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i A hA; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; rcases hc with ⟨rfl, hu⟩
    split at h <;> try contradiction
    rename_i pre e suf hsp; simp only [Option.map_eq_some_iff] at h; rcases h with ⟨repl, hrepl, rfl⟩
    obtain ⟨hes, hlen⟩ := splitListAt?_eq_some_iff.mp hsp
    exact .splitProjRegions hA hu (by simpa using hes) hlen hrepl
  | mergeAbs aid₁ aid₂ newAid => exact evalMergeAbs?_sound (isParentChild := false) h
  | mergeParentChild aid₁ aid₂ newAid => exact evalMergeAbs?_sound (isParentChild := true) h
  | absEndSharedLoanDrop aid idx =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i A hA; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; rcases hc with ⟨rfl, hu⟩
    split at h <;> try contradiction
    rename_i pre ℓ snap suf hsp; split at h <;> try contradiction
    rename_i hc₂; simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at hc₂
    injection h with hEq; subst hEq
    obtain ⟨hes, hlen⟩ := splitListAt?_eq_some_iff.mp hsp
    exact .absEndSharedLoanDrop hA hu (by simpa using hes) hlen
      (fun hb => by rw [(Ω.hasBorrowShrRes_iff_containsBorrowShrRes ℓ).mpr hb] at hc₂; cases hc₂.1.1.1.2)
      hc₂.1.1.2 (((Ω.updateAbsEntries A.id (pre ++ suf)).hasLoan_false_iff_loanFresh ℓ).mp hc₂.1.2)
      (fun ℓ₂ hmem => by
        have h₂ := hc₂.2 ℓ₂ hmem
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at h₂
        exact ⟨((Ω.updateAbsEntries A.id (pre ++ suf)).hasLoanShr_iff_containsLoanShr ℓ₂).mp h₂.1,
          fun hsb => ((Ω.updateAbsEntries A.id (pre ++ suf)).hasBorrowShr_iff_containsBorrowShr ℓ₂).mp
            (h₂.2.elim (fun hf => by rw [hsb] at hf; cases hf) id)⟩)
      hc₂.1.1.1.1
  | absEndDupSharedBorrow aid idx =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i A hA; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc; rcases hc with ⟨rfl, hu⟩
    cases hsp : splitListAt? A.entries idx with
    | none => simp [hsp] at h
    | some p =>
      rcases p with ⟨pre, hd, tl⟩
      rw [hsp] at h
      cases hd <;> try contradiction
      cases tl <;> try contradiction
      rename_i ℓ ty₁ hd₂ suf
      cases hd₂ <;> try contradiction
      rename_i ℓ' _ty₂
      cases hc₂ : (ℓ' == ℓ && Ω.hasLoanShr ℓ)
      · simp [hc₂] at h
      · simp only [hc₂, ↓reduceIte, Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hc₂
        have hℓeq : ℓ' = ℓ := hc₂.1; subst hℓeq
        obtain ⟨hes, hlen⟩ := splitListAt?_eq_some_iff.mp hsp
        exact .absEndDupSharedBorrow hA hu (by simpa using hes) hlen ((Ω.hasLoanShr_iff_containsLoanShr ℓ').mp hc₂.2)
  | absPerm aid es' =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i A hA; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨rfl, hu⟩, hp⟩; injection h with hEq; subst hEq; exact .absPerm hA hu hp
  | clearAbs aid =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i A hA; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hc
    rcases hc with ⟨⟨⟨⟨⟨rfl, hu⟩, he⟩, hp⟩, hce⟩, hnw⟩
    injection h with hEq; subst hEq
    exact .clearAbs hA hu he hp hce fun C hC hm => by
      have hf := List.all_eq_true.mp hnw C hC; simp [hm] at hf
  | pushEmptyAbs aid regions =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    injection h with hEq; subst hEq
    exact .pushEmptyAbs ((Ω.hasAbsId_false_iff_absIdFresh aid).mp hc.1) hc.2
  | substLoan ℓ_new ℓ_old =>
    simp only [applyStateRelStep?] at h; split at h <;> try contradiction
    rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    injection h with hEq; subst hEq
    have hv := SymState.validSubstLoan_of_bool hc.2
    exact .substLoan ((Ω.hasLoan_false_iff_loanFresh ℓ_new).mp hc.1) hv.1 hv.2

/-- Execute a finite trace of `StateRelStep`s over `SymState`. -/
def runStateRelTrace? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (Ω : SymState) : List StateRelStep → Option SymState
  | [] => some Ω
  | step :: rest =>
    (applyStateRelStep? krate opaqueAdts Ω step).bind (runStateRelTrace? krate opaqueAdts · rest)

theorem runStateRelTrace?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω' : SymState} {steps : List StateRelStep}
    (h : runStateRelTrace? krate opaqueAdts Ω steps = some Ω') :
    StateRel krate opaqueAdts Ω Ω' := by
  induction steps generalizing Ω with
  | nil => simp only [runStateRelTrace?, Option.some.injEq] at h; subst h; exact .nil Ω
  | cons step rest ih =>
    simp only [runStateRelTrace?, Option.bind_eq_some_iff] at h
    rcases h with ⟨Ω₁, h1, h2⟩
    exact .cons step (applyStateRelStep?_sound h1) (ih h2)

/-- Multi-branch / loop-invariant join judgment: every branch state `Ω_i ∈ branches` refines to `Ω_join`. -/
def JoinBranches (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (branches : List SymState) (Ω_join : SymState) : Prop :=
  ∀ Ω_i ∈ branches, StateRel krate opaqueAdts Ω_i Ω_join

/-- Computable certificate checker for `JoinBranches`: verifies each `(Ω_i, trace_i)` refines to `Ω_join`. -/
def checkJoinBranches? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (branches : List (SymState × List StateRelStep)) (Ω_join : SymState) : Bool :=
  branches.all fun (Ω_i, trace_i) =>
    match runStateRelTrace? krate opaqueAdts Ω_i trace_i with
    | some Ω_end => Ω_end.beq Ω_join
    | none => false

theorem checkJoinBranches?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {branches : List (SymState × List StateRelStep)} {Ω_join : SymState}
    (h : checkJoinBranches? krate opaqueAdts branches Ω_join = true) :
    JoinBranches krate opaqueAdts (branches.map Prod.fst) Ω_join := by
  intro Ω_i hmem
  obtain ⟨⟨Ω₀, tr⟩, hpair, rfl⟩ := List.mem_map.mp hmem
  have hall := List.all_eq_true.mp h (Ω₀, tr) hpair
  dsimp only at hall
  cases htr : runStateRelTrace? krate opaqueAdts Ω₀ tr with
  | none => simp [htr] at hall
  | some Ω_end =>
    simp only [htr] at hall
    rw [← SymState.beq_sound hall]
    exact runStateRelTrace?_sound htr

end StateRelSection

/-! ## Section 6: Kernel-Checked Canary Examples -/

section CanaryExamples

private abbrev m19U64Ty : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev u64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev r0 : RegionVar := .free 0
private abbrev r1 : RegionVar := .free 1

private def mkCanaryCrate : Crate :=
  let optDecl : TypeDecl :=
    { id := 0
      itemMeta := { name := "Option", shortName := "Option" }
      generics := { numRegions := 0, numTypes := 1 }
      kind := .Enum
        [ { name := "None", fields := [], discriminant := { ty := .Signed .Isize, value := 0 } }
        , { name := "Some", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 0 } }],
            discriminant := { ty := .Signed .Isize, value := 1 } } ]
      layouts := [], monoLayouts := [] }
  let res3Decl : TypeDecl :=
    { id := 1
      itemMeta := { name := "TriResult", shortName := "TriResult" }
      generics := { numRegions := 0, numTypes := 2 }
      kind := .Enum
        [ { name := "Ok", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 0 } }],
            discriminant := { ty := .Signed .Isize, value := 0 } }
        , { name := "Err", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 1 } }],
            discriminant := { ty := .Signed .Isize, value := 1 } }
        , { name := "Pending", fields := [], discriminant := { ty := .Signed .Isize, value := 2 } } ]
      layouts := [], monoLayouts := [] }
  let pairStruct : TypeDecl :=
    { id := 2
      itemMeta := { name := "MutPair", shortName := "MutPair" }
      generics := { numRegions := 2 }
      kind := .Struct
        [ { name := "fst", ty := .Ref m19U64Ty .Mut (.Var { depth := 0, id := 0, isFree := true }) }
        , { name := "snd", ty := .Ref m19U64Ty .Mut (.Var { depth := 0, id := 1, isFree := true }) } ]
      layouts := [], monoLayouts := [] }
  { crateName := "m19_canary", targets := [], typeDecls := #[some optDecl, some res3Decl, some pairStruct]
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

/-- Canary 1: Parameter-reborrow `freshMutLoanAbs` inside `.localHole 0 (.borrowMut 10 .hole)` (`[AU-2]`),
    `splitProjTuple`, and `splitProjAdt` on a 2-region struct. -/
private example :
    let Ω₀ : SymState :=
      { (SymState.empty.setLocal 0 (.live (.borrowMut 10 (.int (.Unsigned .U64) 7)))) with
        abs := [{ id := 1, regions := [r0, r1]
                  entries := [ .projLoans 5 (.tuple [.ref r0 u64Sym .Mut, .ref r1 u64Sym .Mut]) [r0, r1]
                             , .projBorrows 6 (.adt 2 [r0, r1] [] [] []) [r0, r1] ] }] }
    let Ω₁? := runStateRelTrace? mkCanaryCrate [] Ω₀
      [ .freshMutLoanAbs (.localHole 0 (.borrowMut 10 .hole)) 20 2 [r0]
      , .splitProjTuple 1 0
      , .splitProjAdt 1 2 ]
    (Ω₁?.map (fun Ω₁ =>
      (Ω₁.getLocal? 0 == some (.live (.borrowMut 10 (.loanMut 20 u64Sym)))) &&
      ((Ω₁.findAbs? 1).map RegionAbs.entries == some
        [ .projLoans 5 (.ref r0 u64Sym .Mut) [r0]
        , .projLoans 5 (.ref r1 u64Sym .Mut) [r1]
        , .projBorrows 6 (.ref r0 u64Sym .Mut) [r0]
        , .projBorrows 6 (.ref r1 u64Sym .Mut) [r1] ]))) = some true := by
  cbv

/-- Canary 2: Atomic multi-kind cancellation inside `mergeAbs` on 2-region `Result<&'0 mut u64, &'1 mut u64>`
    (cancelling BOTH `projLoans/projBorrows` pairs AND `loanMut/borrowMut` AND `loanShr/borrowShr` atomically!). -/
private example :
    let resTy : SymTy := .adt 1 [] [.ref r0 u64Sym .Mut, .ref r1 u64Sym .Mut] [] []
    let A₁ : RegionAbs :=
      { id := 1, regions := []
        entries := [ .projLoans 50 resTy [r0], .projLoans 50 resTy [r1]
                   , .loanMut 10 u64Sym, .loanShr 11 (.int (.Unsigned .U64) 1) ] }
    let A₂ : RegionAbs :=
      { id := 2, regions := []
        entries := [ .projBorrows 50 resTy [r0], .projBorrows 50 resTy [r1]
                   , .borrowMut 10 (.ignored u64Sym), .borrowShr 11 u64Sym ] }
    let Ω₀ : SymState := { SymState.empty with abs := [A₁, A₂] }
    (applyStateRelStep? mkCanaryCrate [] Ω₀ (.mergeAbs 1 2 3)).bind (·.findAbs? 3) |>.map RegionAbs.entries =
      some [.loanShr 11 (.int (.Unsigned .U64) 1)] := by
  cbv

/-- Canary 3: $N$-variant `expandSymEnum?` on 3-variant `TriResult<&'0 mut u64, &'1 mut u64>` + `JoinBranches`. -/
private example :
    let resTy : SymTy := .adt 1 [] [.ref r0 u64Sym .Mut, .ref r1 u64Sym .Mut] [] []
    let Ω_enum : SymState :=
      { (SymState.empty.setLocal 0 (.live (.symB 7 resTy))) with
        abs := [{ id := 1, regions := [], entries := [.projLoans 7 resTy [r0], .projLoans 7 resTy [r1]] }] }
    (expandSymEnum? mkCanaryCrate [] Ω_enum (.symHole (.localHole 0 .hole)) 1).map (fun bs =>
      (bs.length == 3) &&
      (((bs[0]?).bind (·.state.findAbs? 1)).map RegionAbs.entries == some [.projLoans 8 (.ref r0 u64Sym .Mut) [r0]]) &&
      (((bs[1]?).bind (·.state.findAbs? 1)).map RegionAbs.entries == some [.projLoans 8 (.ref r1 u64Sym .Mut) [r1]]) &&
      (((bs[2]?).bind (·.state.findAbs? 1)).map RegionAbs.entries == some [])) = some true := by
  cbv

private example :
    let u64 := SymTy.scalar (.Integer (.Unsigned .U64))
    let Ω_a := SymState.empty.setLocal 0 (.live (.int (.Unsigned .U64) 1))
    let Ω_b := SymState.empty.setLocal 0 (.live (.int (.Unsigned .U64) 2))
    let Ω_j := SymState.empty.setLocal 0 (.live (.sym 99 u64))
    checkJoinBranches? mkCanaryCrate []
      [ (Ω_a, [.valToSym (.localHole 0 .hole) 99 u64])
      , (Ω_b, [.valToSym (.localHole 0 .hole) 99 u64]) ] Ω_j = true := by
  cbv

end CanaryExamples

end Aeneas.Sym
