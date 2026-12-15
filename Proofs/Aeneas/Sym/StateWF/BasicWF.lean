import Proofs.Aeneas.Sym.StateRelAndJoin

/-!
# Foundational Symbolic State Well-Formedness (`Aeneas.Sym.StateWF.BasicWF`)

Ports the foundational symbolic state well-formedness invariants (`M22`) onto `SymState`
(`Proofs.Aeneas.Sym.StateRelAndJoin`), keeping `'static` region abstractions out-of-scope
(`'static` globals live on `SymState.staticLoans`):

1. **Structural Well-Formedness (`ValWF`, `SlotWF`, `AbsEntryWF`, `AbsWF`)**:
   - `ValWF krate allowIgnored v (allowRes := !allowIgnored)` enforcing `.boxDerefPtr` local
     roots, `.variant` shape consistency against `krate`, no stacked `.loanShr`, `.symB`
     borrow-bearing types, `.ignored` restriction, and `.borrowRes` restriction.
   - `AbsEntryWF` and `AbsWF` enforcing `A.regions.all (· != .erased) = true`,
     `A.parents.Nodup`, and `resBorrowsInAbs A = []`.
2. **Hole Focus & Plug Decomposition**:
   - `ValWF_of_extract?`, `ValWF_plug`, `PartialStateWF_read?_hole`, and
     `PartialStateWF_write?_hole`.
3. **Abstraction ID Uniqueness & Parent DAG Acyclicity (`AllUniqueAbs`, `ParentsWF`)**:
   - `(Ω.abs.map RegionAbs.id).Nodup` and rank-witnessed parent DAG acyclicity (`ParentsWF`),
     plus `parentsReachable_self_false`.
4. **Uniqueness & Static Disjointness**:
   - `UniqueSym` (`Ω.allValSyms.Nodup` ↔ `∀ σ, Ω.AtMostOneValSym σ`),
   - `UniqueLoanDefs` (`Ω.allLoanDefs.Nodup` ↔ `∀ ℓ, Ω.AtMostOneLoanDef ℓ`),
   - `UniqueBorrowMut` (`∀ ℓ, Ω.AtMostOneBorrowMut ℓ` ↔ `Ω.allMutBorrows.Nodup`),
   - `NoMixedLoans`, and `StaticLoansWF`.
5. **Core `PartialStateWF` Bundle & Operation Preservation**:
   - Clean projections and preservation across `storageLive`, `allocAnonAt`/`allocAnon`,
     `killLocal`, `storageDead`, `setLocal`, and `pushAbs`.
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

/-! ## Section 1: Structural Well-Formedness (`ValWF`, `SlotWF`, `AbsEntryWF`, `AbsWF`) -/

section StructuralWF

mutual
  private theorem symTy_hasBorrows_substRegion (f : RegionVar → RegionVar) :
      ∀ t : SymTy, (t.substRegion f).hasBorrows = t.hasBorrows
  | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never => by simp [SymTy.substRegion, SymTy.hasBorrows]
  | .array e _ | .slice e | .box e | .pattern e _ => by simpa [SymTy.substRegion, SymTy.hasBorrows] using symTy_hasBorrows_substRegion f e
  | .ref _ _ _ => by simp [SymTy.substRegion, SymTy.hasBorrows]
    | .tuple elems => by
      apply Bool.eq_iff_iff.mpr
      simp only [SymTy.substRegion, SymTy.hasBorrows, List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_map]
      exact ⟨fun ⟨_, ⟨e, he, rfl⟩, hb⟩ => have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he; ⟨e, he, (symTy_hasBorrows_substRegion f e) ▸ hb⟩,
        fun ⟨e, he, hb⟩ => have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he; ⟨_, ⟨e, he, rfl⟩, (symTy_hasBorrows_substRegion f e).trans hb⟩⟩
    | .adt id rs ts cs trs => by
      apply Bool.eq_iff_iff.mpr
      simp only [SymTy.substRegion, SymTy.hasBorrows, Bool.or_eq_true, List.isEmpty_map, List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ((h | ⟨_, ⟨e, he, rfl⟩, hb⟩) | ⟨_, ⟨r, hr, rfl⟩, hb⟩)
        · exact Or.inl (Or.inl h)
        · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he; exact Or.inl (Or.inr ⟨e, he, (symTy_hasBorrows_substRegion f e) ▸ hb⟩)
        · have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr; exact Or.inr ⟨r, hr, (symTraitRef_hasBorrows_substRegion f r) ▸ hb⟩
      · rintro ((h | ⟨e, he, hb⟩) | ⟨r, hr, hb⟩)
        · exact Or.inl (Or.inl h)
        · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he; exact Or.inl (Or.inr ⟨_, ⟨e, he, rfl⟩, (symTy_hasBorrows_substRegion f e).trans hb⟩)
        · have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr; exact Or.inr ⟨_, ⟨r, hr, rfl⟩, (symTraitRef_hasBorrows_substRegion f r).trans hb⟩
    | .traitType tr _ => by simpa [SymTy.substRegion, SymTy.hasBorrows] using symTraitRef_hasBorrows_substRegion f tr

  private theorem symTraitRef_hasBorrows_substRegion (f : RegionVar → RegionVar) :
      ∀ tr : SymTraitRef, (tr.substRegion f).hasBorrows = tr.hasBorrows
    | .clause _ | .selfId => by simp [SymTraitRef.substRegion, SymTraitRef.hasBorrows]
    | .parentClause b _ | .itemClause b _ _ => by simpa [SymTraitRef.substRegion, SymTraitRef.hasBorrows] using symTraitRef_hasBorrows_substRegion f b
    | .traitImpl id rs ts cs trs => by
      apply Bool.eq_iff_iff.mpr
      simp only [SymTraitRef.substRegion, SymTraitRef.hasBorrows, Bool.or_eq_true, List.isEmpty_map, List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ((h | ⟨_, ⟨t, ht, rfl⟩, hb⟩) | ⟨_, ⟨r, hr, rfl⟩, hb⟩)
        · exact Or.inl (Or.inl h)
        · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht; exact Or.inl (Or.inr ⟨t, ht, (symTy_hasBorrows_substRegion f t) ▸ hb⟩)
        · have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr; exact Or.inr ⟨r, hr, (symTraitRef_hasBorrows_substRegion f r) ▸ hb⟩
      · rintro ((h | ⟨t, ht, hb⟩) | ⟨r, hr, hb⟩)
        · exact Or.inl (Or.inl h)
        · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht; exact Or.inl (Or.inr ⟨_, ⟨t, ht, rfl⟩, (symTy_hasBorrows_substRegion f t).trans hb⟩)
        · have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr; exact Or.inr ⟨_, ⟨r, hr, rfl⟩, (symTraitRef_hasBorrows_substRegion f r).trans hb⟩
    | .builtinOrAuto tid assocTys => by
      apply Bool.eq_iff_iff.mpr
      simp only [SymTraitRef.substRegion, SymTraitRef.hasBorrows, List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_map, Prod.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, _, ⟨a₀, t₀, hm, heq⟩, hb⟩; cases heq
        have : sizeOf t₀ < 1 + tid + sizeOf assocTys := by have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) hm; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        exact ⟨a, t₀, hm, (symTy_hasBorrows_substRegion f t₀) ▸ hb⟩
      · rintro ⟨a, t₀, hm, hb⟩
        have : sizeOf t₀ < 1 + tid + sizeOf assocTys := by have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) hm; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        exact ⟨a, t₀.substRegion f, ⟨a, t₀, hm, rfl⟩, (symTy_hasBorrows_substRegion f t₀).trans hb⟩
end

/-- Variant shape check against `krate` for `SymVal.variant`. -/
def variantShapeOk (krate : Crate) (tyId : TypeDeclId) (vid : VariantId) (disc : Int)
    (numFields : Nat) : Bool :=
  match (krate.typeDecls[tyId]?).join with
  | some td =>
    match td.kind with
    | .Enum vs =>
      match vs[vid]? with
      | some vd => (vd.discriminant.value == disc) && (numFields == vd.fields.length)
      | none => false
    | _ => false
  | none => false

/-- Structural well-formedness check on `SymVal`.
    - `allowIgnored = false` forbids `.ignored _` (environment values in `locals`/`anons`).
    - `allowRes = false` forbids `.borrowRes _ _` (abstraction entries).
    - No directly stacked `.loanShr` (`!snap.isLoanShr`).
    - `.boxDerefPtr` targets a local root (`boxPlace.isLocal = true`).
    - `.symB _ ty` requires `ty.hasBorrows = true`.
    - `.variant` matches `krate`'s enum variant discriminant and field arity. -/
def SymVal.wf (krate : Crate) (allowIgnored allowRes : Bool) : SymVal → Bool
  | .bool _ | .int _ _ | .char _ | .fnDef _ | .bot _
  | .loanMut _ _ | .borrowShr _ _ | .borrowFake _ | .sym _ _ => true
  | .boxDerefPtr boxPlace _ => boxPlace.isLocal
  | .borrowRes _ _ => allowRes
  | .symB _ ty => ty.hasBorrows
  | .ignored _ => allowIgnored
  | .box inner | .borrowMut _ inner => inner.wf krate allowIgnored allowRes
  | .loanShr _ snap => !snap.isLoanShr && snap.wf krate allowIgnored allowRes
  | .tuple fs | .array _ fs | .slice _ fs => fs.attach.all fun ⟨f, hf⟩ =>
      have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf
      f.wf krate allowIgnored allowRes
  | .variant tyId vid disc fs =>
      variantShapeOk krate tyId vid disc fs.length &&
      fs.attach.all fun ⟨f, hf⟩ => have : sizeOf f < sizeOf fs := list_mem_sizeOf_lt hf; f.wf krate allowIgnored allowRes
termination_by v => sizeOf v

/-- Well-formedness predicate for `SymVal`. Defaults `allowRes := !allowIgnored`:
    in environments (`allowIgnored = false`), `.borrowRes` is allowed and `.ignored` is forbidden;
    in abstractions (`allowIgnored = true`), `.ignored` is allowed and `.borrowRes` is forbidden. -/
def ValWF (krate : Crate) (allowIgnored : Bool) (v : SymVal) (allowRes : Bool := !allowIgnored) : Prop :=
  v.wf krate allowIgnored allowRes = true

instance instDecidableValWF (krate : Crate) (allowIgnored : Bool) (v : SymVal) (allowRes : Bool) :
    Decidable (ValWF krate allowIgnored v allowRes) :=
  inferInstanceAs (Decidable (v.wf krate allowIgnored allowRes = true))

section ValWFLemmas

variable {krate : Crate} {allowIgnored allowRes : Bool}

@[simp] theorem ValWF.bool (b : Bool) : ValWF krate allowIgnored (.bool b) allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.int (it : IntegerTy) (n : Int) : ValWF krate allowIgnored (.int it n) allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.char (c : Char) : ValWF krate allowIgnored (.char c) allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.fnDef (fp : TcbFnPtr) : ValWF krate allowIgnored (.fnDef fp) allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.bot (ty : SymTy) : ValWF krate allowIgnored (.bot ty) allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.loanMut (ℓ : LLBC.Loan) (ty : SymTy) : ValWF krate allowIgnored (.loanMut ℓ ty) allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.borrowShr (ℓ : LLBC.Loan) (ty : SymTy) : ValWF krate allowIgnored (.borrowShr ℓ ty) allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.borrowFake (ty : SymTy) : ValWF krate allowIgnored (.borrowFake ty) allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.sym (σ : SymId) (ty : SymTy) : ValWF krate allowIgnored (.sym σ ty) allowRes := by simp [ValWF, SymVal.wf]

@[simp] theorem ValWF.boxDerefPtr_iff (p : SymPlace) (ty : SymTy) : ValWF krate allowIgnored (.boxDerefPtr p ty) allowRes ↔ p.isLocal = true := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.borrowRes_iff (ℓ : LLBC.Loan) (ty : SymTy) : ValWF krate allowIgnored (.borrowRes ℓ ty) allowRes ↔ allowRes = true := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.symB_iff (σ : SymId) (ty : SymTy) : ValWF krate allowIgnored (.symB σ ty) allowRes ↔ ty.hasBorrows = true := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.ignored_iff (ty : SymTy) : ValWF krate allowIgnored (.ignored ty) allowRes ↔ allowIgnored = true := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.box_iff (inner : SymVal) : ValWF krate allowIgnored (.box inner) allowRes ↔ ValWF krate allowIgnored inner allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.borrowMut_iff (ℓ : LLBC.Loan) (inner : SymVal) : ValWF krate allowIgnored (.borrowMut ℓ inner) allowRes ↔ ValWF krate allowIgnored inner allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.loanShr_iff (ℓ : LLBC.Loan) (snap : SymVal) : ValWF krate allowIgnored (.loanShr ℓ snap) allowRes ↔ snap.isLoanShr = false ∧ ValWF krate allowIgnored snap allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.tuple_iff (fs : List SymVal) : ValWF krate allowIgnored (.tuple fs) allowRes ↔ ∀ f ∈ fs, ValWF krate allowIgnored f allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.variant_iff (tyId : TypeDeclId) (vid : VariantId) (disc : Int) (fs : List SymVal) :
    ValWF krate allowIgnored (.variant tyId vid disc fs) allowRes ↔ variantShapeOk krate tyId vid disc fs.length = true ∧ ∀ f ∈ fs, ValWF krate allowIgnored f allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.array_iff (elemTy : SymTy) (es : List SymVal) : ValWF krate allowIgnored (.array elemTy es) allowRes ↔ ∀ e ∈ es, ValWF krate allowIgnored e allowRes := by simp [ValWF, SymVal.wf]
@[simp] theorem ValWF.slice_iff (elemTy : SymTy) (es : List SymVal) : ValWF krate allowIgnored (.slice elemTy es) allowRes ↔ ∀ e ∈ es, ValWF krate allowIgnored e allowRes := by simp [ValWF, SymVal.wf]

theorem ValWF.mkSym (σ : SymId) (ty : SymTy) : ValWF krate allowIgnored (SymVal.mkSym σ ty) allowRes := by
  dsimp only [SymVal.mkSym]; split <;> simp [*]

theorem ValWF.mono {a₁ a₂ r₁ r₂ : Bool} (ha : a₁ = true → a₂ = true) (hr : r₁ = true → r₂ = true)
    {v : SymVal} (hv : ValWF krate a₁ v r₁) : ValWF krate a₂ v r₂ := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ => simp
  | boxDerefPtr _ _ | symB _ _ => simpa using hv
  | borrowRes _ _ => simpa using hr (by simpa using hv)
  | ignored _ => simpa using ha (by simpa using hv)
  | box _ ih => exact (ValWF.box_iff _).mpr (ih ((ValWF.box_iff _).mp hv))
  | borrowMut _ _ ih => exact (ValWF.borrowMut_iff _ _).mpr (ih ((ValWF.borrowMut_iff _ _).mp hv))
  | loanShr _ _ ih => have h := (ValWF.loanShr_iff _ _).mp hv; exact (ValWF.loanShr_iff _ _).mpr ⟨h.1, ih h.2⟩
  | tuple _ ih | array _ _ ih | slice _ _ ih =>
    simp only [ValWF.tuple_iff, ValWF.array_iff, ValWF.slice_iff] at hv ⊢
    exact fun f hf => ih f hf (hv f hf)
  | variant _ _ _ _ ih =>
    simp only [ValWF.variant_iff] at hv ⊢
    exact ⟨hv.1, fun f hf => ih f hf (hv.2 f hf)⟩

theorem ValWF.isEnvVal {v : SymVal} (hv : ValWF krate false v allowRes) : v.isEnvVal = true := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ => simp [SymVal.isEnvVal]
  | ignored _ => simp at hv
  | box _ ih | borrowMut _ _ ih => simp only [SymVal.isEnvVal]; exact ih (by simpa using hv)
  | loanShr _ _ ih => simp [SymVal.isEnvVal, ih ((ValWF.loanShr_iff _ _).mp hv).2]
  | tuple _ ih | array _ _ ih | slice _ _ ih =>
    simp only [SymVal.isEnvVal, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; exact ih f hf (by simp_all)
  | variant _ _ _ _ ih =>
    simp only [SymVal.isEnvVal, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨f, hf⟩; exact ih f hf (((ValWF.variant_iff _ _ _ _).mp hv).2 f hf)

theorem ValWF.hasResBorrow_false {v : SymVal} (hv : ValWF krate allowIgnored v false) :
    v.hasResBorrow = false := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ => simp [SymVal.hasResBorrow]
  | borrowRes _ _ => simp at hv
  | box _ ih | borrowMut _ _ ih => simp only [SymVal.hasResBorrow]; exact ih (by simpa using hv)
  | loanShr _ _ ih => simp [SymVal.hasResBorrow, ih ((ValWF.loanShr_iff _ _).mp hv).2]
  | tuple _ ih | array _ _ ih | slice _ _ ih =>
    simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩; exact ih f hf (by simp_all)
  | variant _ _ _ _ ih =>
    simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨f, hf⟩; exact ih f hf (((ValWF.variant_iff _ _ _ _).mp hv).2 f hf)

theorem ValWF.resBorrowsInVal_eq_nil {v : SymVal} (hv : ValWF krate allowIgnored v false) :
    resBorrowsInVal v = [] := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [resBorrowsInVal, collectInVal]
  | borrowRes _ _ => simp at hv
  | box _ ih => simpa [resBorrowsInVal] using ih ((ValWF.box_iff _).mp hv)
  | borrowMut _ _ ih => simpa [resBorrowsInVal] using ih ((ValWF.borrowMut_iff _ _).mp hv)
  | loanShr _ _ ih => simpa [resBorrowsInVal] using ih ((ValWF.loanShr_iff _ _).mp hv).2
  | tuple _ ih =>
    simp only [resBorrowsInVal, collectInVal_tuple, List.flatMap_eq_nil_iff]
    exact fun f hf => ih f hf ((ValWF.tuple_iff _).mp hv f hf)
  | variant _ _ _ _ ih =>
    simp only [resBorrowsInVal, collectInVal_variant, List.flatMap_eq_nil_iff]
    exact fun f hf => ih f hf (((ValWF.variant_iff _ _ _ _).mp hv).2 f hf)
  | array _ _ ih =>
    simp only [resBorrowsInVal, collectInVal_array, List.flatMap_eq_nil_iff]
    exact fun e he => ih e he ((ValWF.array_iff _ _).mp hv e he)
  | slice _ _ ih =>
    simp only [resBorrowsInVal, collectInVal_slice, List.flatMap_eq_nil_iff]
    exact fun e he => ih e he ((ValWF.slice_iff _ _).mp hv e he)

theorem ValWF.containsBorrowRes_false {v : SymVal} (hv : ValWF krate allowIgnored v false)
    (ℓ : LLBC.Loan) : v.containsBorrowRes ℓ = false := by
  have hr := hv.resBorrowsInVal_eq_nil
  cases hc : v.containsBorrowRes ℓ with
  | false => rfl
  | true => have hm := (mem_resBorrowsInVal_iff ℓ v).mpr hc; rw [hr] at hm; cases hm

@[simp] theorem SymVal.isLoanShr_substLoan (ℓ_new ℓ_old : LLBC.Loan) (v : SymVal) :
    (v.substLoan ℓ_new ℓ_old).isLoanShr = v.isLoanShr := by cases v <;> simp [SymVal.substLoan, SymVal.isLoanShr]
@[simp] theorem SymVal.isLoanShr_substSymB (σ_new σ_old : SymId) (v : SymVal) :
    (v.substSymB σ_new σ_old).isLoanShr = v.isLoanShr := by cases v <;> simp [SymVal.substSymB, SymVal.isLoanShr]
@[simp] theorem SymVal.isLoanShr_substRegion (f : RegionVar → RegionVar) (v : SymVal) :
    (v.substRegion f).isLoanShr = v.isLoanShr := by cases v <;> simp [SymVal.substRegion, SymVal.isLoanShr]

theorem ValWF.substLoan (ℓ_new ℓ_old : LLBC.Loan) {v : SymVal}
    (hv : ValWF krate allowIgnored v allowRes) :
    ValWF krate allowIgnored (v.substLoan ℓ_new ℓ_old) allowRes := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ =>
    simp [SymVal.substLoan]
  | boxDerefPtr _ _ | borrowRes _ _ | symB _ _ | ignored _ => simpa [SymVal.substLoan] using hv
  | box _ ih => rw [ValWF.box_iff] at hv; simp only [SymVal.substLoan, ValWF.box_iff]; exact ih hv
  | borrowMut _ _ ih => rw [ValWF.borrowMut_iff] at hv; simp only [SymVal.substLoan, ValWF.borrowMut_iff]; exact ih hv
  | loanShr _ _ ih =>
    rw [ValWF.loanShr_iff] at hv; simp only [SymVal.substLoan, ValWF.loanShr_iff]
    exact ⟨by simpa using hv.1, ih hv.2⟩
  | tuple _ ih | array _ _ ih | slice _ _ ih =>
    simp only [SymVal.substLoan, ValWF.tuple_iff, ValWF.array_iff, ValWF.slice_iff,
      List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv ⊢
    rintro _ ⟨f, hf, hEq⟩; subst hEq; exact ih f hf (hv f hf)
  | variant _ _ _ _ ih =>
    simp only [SymVal.substLoan, ValWF.variant_iff, List.length_map, List.length_attach,
      List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv ⊢
    exact ⟨hv.1, fun _ ⟨f, hf, hEq⟩ => by subst hEq; exact ih f hf (hv.2 f hf)⟩

theorem ValWF.substSymB (σ_new σ_old : SymId) {v : SymVal}
    (hv : ValWF krate allowIgnored v allowRes) :
    ValWF krate allowIgnored (v.substSymB σ_new σ_old) allowRes := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ =>
    simp [SymVal.substSymB]
  | boxDerefPtr _ _ | borrowRes _ _ | symB _ _ | ignored _ => simpa [SymVal.substSymB] using hv
  | box _ ih => rw [ValWF.box_iff] at hv; simp only [SymVal.substSymB, ValWF.box_iff]; exact ih hv
  | borrowMut _ _ ih => rw [ValWF.borrowMut_iff] at hv; simp only [SymVal.substSymB, ValWF.borrowMut_iff]; exact ih hv
  | loanShr _ _ ih =>
    rw [ValWF.loanShr_iff] at hv; simp only [SymVal.substSymB, ValWF.loanShr_iff]
    exact ⟨by simpa using hv.1, ih hv.2⟩
  | tuple _ ih | array _ _ ih | slice _ _ ih =>
    simp only [SymVal.substSymB, ValWF.tuple_iff, ValWF.array_iff, ValWF.slice_iff,
      List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv ⊢
    rintro _ ⟨f, hf, hEq⟩; subst hEq; exact ih f hf (hv f hf)
  | variant _ _ _ _ ih =>
    simp only [SymVal.substSymB, ValWF.variant_iff, List.length_map, List.length_attach,
      List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv ⊢
    exact ⟨hv.1, fun _ ⟨f, hf, hEq⟩ => by subst hEq; exact ih f hf (hv.2 f hf)⟩

theorem ValWF.substSym (σ : SymId) {w v : SymVal}
    (hw : ValWF krate allowIgnored w allowRes)
    (hw_notLoanShr : w.isLoanShr = false)
    (hv : ValWF krate allowIgnored v allowRes) :
    ValWF krate allowIgnored (SymVal.substSym σ w v) allowRes := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowFake _ =>
    simp [SymVal.substSym]
  | boxDerefPtr _ _ | borrowRes _ _ | ignored _ => simpa [SymVal.substSym] using hv
  | sym _ _ => rw [SymVal.substSym.eq_def]; dsimp only; split <;> simp [*]
  | symB _ _ => rw [SymVal.substSym.eq_def]; dsimp only; split; exact hw; exact hv
  | box _ ih => rw [SymVal.substSym.eq_def]; dsimp only; rw [ValWF.box_iff] at hv ⊢; exact ih hv
  | borrowMut _ _ ih => rw [SymVal.substSym.eq_def]; dsimp only; rw [ValWF.borrowMut_iff] at hv ⊢; exact ih hv
  | loanShr ℓ snap ih =>
    rw [ValWF.loanShr_iff] at hv; rw [SymVal.substSym.eq_def]; dsimp only; rw [ValWF.loanShr_iff]
    have hnot : (SymVal.substSym σ w snap).isLoanShr = false := by
      cases snap with
      | sym _ _ | symB _ _ => rw [SymVal.substSym.eq_def]; dsimp only; split; exact hw_notLoanShr; rfl
      | loanShr _ _ => simp [SymVal.isLoanShr] at hv
      | _ => rw [SymVal.substSym.eq_def]; rfl
    exact ⟨hnot, ih hv.2⟩
  | tuple _ ih | array _ _ ih | slice _ _ ih =>
    rw [SymVal.substSym.eq_def]; dsimp only
    simp only [ValWF.tuple_iff, ValWF.array_iff, ValWF.slice_iff,
      List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv ⊢
    rintro _ ⟨f, hf, hEq⟩; subst hEq; exact ih f hf (hv f hf)
  | variant _ _ _ _ ih =>
    rw [SymVal.substSym.eq_def]; dsimp only
    simp only [ValWF.variant_iff, List.length_map, List.length_attach,
      List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv ⊢
    exact ⟨hv.1, fun _ ⟨f, hf, hEq⟩ => by subst hEq; exact ih f hf (hv.2 f hf)⟩

theorem ValWF.substRegion (f : RegionVar → RegionVar) {v : SymVal}
    (hv : ValWF krate allowIgnored v allowRes) :
    ValWF krate allowIgnored (v.substRegion f) allowRes := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ =>
    simp [SymVal.substRegion]
  | boxDerefPtr _ _ | borrowRes _ _ | ignored _ => simpa [SymVal.substRegion] using hv
  | symB _ _ => simpa [SymVal.substRegion, symTy_hasBorrows_substRegion] using hv
  | box _ ih => rw [ValWF.box_iff] at hv; simp only [SymVal.substRegion, ValWF.box_iff]; exact ih hv
  | borrowMut _ _ ih => rw [ValWF.borrowMut_iff] at hv; simp only [SymVal.substRegion, ValWF.borrowMut_iff]; exact ih hv
  | loanShr _ _ ih =>
    rw [ValWF.loanShr_iff] at hv; simp only [SymVal.substRegion, ValWF.loanShr_iff]
    exact ⟨by simpa using hv.1, ih hv.2⟩
  | tuple _ ih | array _ _ ih | slice _ _ ih =>
    simp only [SymVal.substRegion, ValWF.tuple_iff, ValWF.array_iff, ValWF.slice_iff,
      List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv ⊢
    rintro _ ⟨g, hg, hEq⟩; subst hEq; exact ih g hg (hv g hg)
  | variant _ _ _ _ ih =>
    simp only [SymVal.substRegion, ValWF.variant_iff, List.length_map, List.length_attach,
      List.mem_map, List.mem_attach, true_and, Subtype.exists] at hv ⊢
    exact ⟨hv.1, fun _ ⟨g, hg, hEq⟩ => by subst hEq; exact ih g hg (hv.2 g hg)⟩

end ValWFLemmas

/-- Well-formedness of a `LocalSlot`: `.dead _` is trivially well-formed; `.live v` requires `ValWF krate false v`. -/
def SlotWF (krate : Crate) : LocalSlot → Prop
  | .dead _ => True
  | .live v => ValWF krate false v

@[simp] theorem SlotWF.dead (krate : Crate) (ty : SymTy) : SlotWF krate (.dead ty) := trivial
@[simp] theorem SlotWF.live_iff (krate : Crate) (v : SymVal) :
    SlotWF krate (.live v) ↔ ValWF krate false v := Iff.rfl

theorem SlotWF.substLoan {krate : Crate} (ℓ_new ℓ_old : LLBC.Loan) {s : LocalSlot}
    (hs : SlotWF krate s) : SlotWF krate (s.substLoan ℓ_new ℓ_old) := by
  cases s with | dead _ => trivial | live v => exact ValWF.substLoan ℓ_new ℓ_old hs

theorem SlotWF.substSymB {krate : Crate} (σ_new σ_old : SymId) {s : LocalSlot}
    (hs : SlotWF krate s) : SlotWF krate (s.substSymB σ_new σ_old) := by
  cases s with | dead _ => trivial | live v => exact ValWF.substSymB σ_new σ_old hs

/-- Structural well-formedness of an `AbsProjEntry`:
    - projectors require `ty.hasBorrows = true`;
    - `.borrowMut _ v` allows `.ignored`, forbids `.borrowRes`;
    - `.loanShr _ snap` forbids both `.ignored` and `.borrowRes` (and stacked `.loanShr`). -/
def AbsEntryWF (krate : Crate) : AbsProjEntry → Prop
  | .projLoans _ ty _ | .projBorrows _ ty _ | .symProj _ ty _ _ => ty.hasBorrows = true
  | .loanMut _ _ | .borrowShr _ _ => True
  | .borrowMut _ v => ValWF krate true v false
  | .loanShr ℓ snap => ValWF krate false (.loanShr ℓ snap) false

@[simp] theorem AbsEntryWF.projLoans_iff (krate : Crate) (σ : SymId) (ty : SymTy) (rs : List RegionVar) : AbsEntryWF krate (.projLoans σ ty rs) ↔ ty.hasBorrows = true := Iff.rfl
@[simp] theorem AbsEntryWF.projBorrows_iff (krate : Crate) (σ : SymId) (ty : SymTy) (rs : List RegionVar) : AbsEntryWF krate (.projBorrows σ ty rs) ↔ ty.hasBorrows = true := Iff.rfl
@[simp] theorem AbsEntryWF.symProj_iff (krate : Crate) (σ : SymId) (ty : SymTy) (rs : List RegionVar) (il : Bool) : AbsEntryWF krate (.symProj σ ty rs il) ↔ ty.hasBorrows = true := Iff.rfl
@[simp] theorem AbsEntryWF.loanMut (krate : Crate) (ℓ : LLBC.Loan) (ty : SymTy) : AbsEntryWF krate (.loanMut ℓ ty) := trivial
@[simp] theorem AbsEntryWF.borrowShr (krate : Crate) (ℓ : LLBC.Loan) (ty : SymTy) : AbsEntryWF krate (.borrowShr ℓ ty) := trivial
@[simp] theorem AbsEntryWF.borrowMut_iff (krate : Crate) (ℓ : LLBC.Loan) (v : SymVal) : AbsEntryWF krate (.borrowMut ℓ v) ↔ ValWF krate true v false := Iff.rfl
@[simp] theorem AbsEntryWF.loanShr_iff (krate : Crate) (ℓ : LLBC.Loan) (snap : SymVal) :
    AbsEntryWF krate (.loanShr ℓ snap) ↔ snap.isLoanShr = false ∧ ValWF krate false snap false := by simp [AbsEntryWF, ValWF.loanShr_iff]

theorem AbsEntryWF.resBorrowsInAbsEntry_eq_nil {krate : Crate} {e : AbsProjEntry} (he : AbsEntryWF krate e) : resBorrowsInAbsEntry e = [] := by
  cases e with
  | borrowMut _ _ => exact ValWF.resBorrowsInVal_eq_nil he
  | loanShr _ _ => exact ValWF.resBorrowsInVal_eq_nil ((AbsEntryWF.loanShr_iff _ _ _).mp he).2
  | _ => rfl

theorem AbsEntryWF.containsBorrowRes_false {krate : Crate} {e : AbsProjEntry} (he : AbsEntryWF krate e) (ℓ : LLBC.Loan) :
    match e with | .borrowMut _ v | .loanShr _ v => v.containsBorrowRes ℓ = false | _ => True := by
  cases e with
  | borrowMut _ _ => exact ValWF.containsBorrowRes_false he ℓ
  | loanShr _ _ => exact ValWF.containsBorrowRes_false ((AbsEntryWF.loanShr_iff _ _ _).mp he).2 ℓ
  | _ => trivial

theorem AbsEntryWF.substLoan {krate : Crate} (ℓ_new ℓ_old : LLBC.Loan) {e : AbsProjEntry} (he : AbsEntryWF krate e) : AbsEntryWF krate (e.substLoan ℓ_new ℓ_old) := by
  cases e with
  | borrowMut _ _ => exact ValWF.substLoan ℓ_new ℓ_old he
  | loanShr _ _ => simpa [AbsProjEntry.substLoan, AbsEntryWF, SymVal.substLoan] using ValWF.substLoan ℓ_new ℓ_old he
  | _ => exact he

theorem AbsEntryWF.substSymB {krate : Crate} (σ_new σ_old : SymId) {e : AbsProjEntry} (he : AbsEntryWF krate e) : AbsEntryWF krate (e.substSymB σ_new σ_old) := by
  cases e with
  | borrowMut _ _ => exact ValWF.substSymB σ_new σ_old he
  | loanShr _ _ => simpa [AbsProjEntry.substSymB, AbsEntryWF, SymVal.substSymB] using ValWF.substSymB σ_new σ_old he
  | _ => exact he

theorem AbsEntryWF.substSym {krate : Crate} (σ : SymId) {w : SymVal}
    (hw : ValWF krate false w false) (hw_notLoanShr : w.isLoanShr = false)
    {e : AbsProjEntry} (he : AbsEntryWF krate e) : AbsEntryWF krate (e.substSym σ w) := by
  cases e with
  | borrowMut _ _ => exact ValWF.substSym σ (hw.mono (fun h => by cases h) id) hw_notLoanShr he
  | loanShr _ _ => have hsub := ValWF.substSym σ hw hw_notLoanShr he; rw [SymVal.substSym.eq_def] at hsub; exact hsub
  | _ => exact he

/-- Well-formedness of a `RegionAbs`:
    1. no `.erased` region in `A.regions` (`'static` region abstractions are out-of-scope);
    2. `A.parents.Nodup`;
    3. every `e ∈ A.entries` satisfies `AbsEntryWF krate e` (which forces `resBorrowsInAbs A = []`). -/
structure AbsWF (krate : Crate) (A : RegionAbs) : Prop where
  noErasedRegions : A.regions.all (· != .erased) = true
  parentsNodup    : A.parents.Nodup
  entriesWF       : ∀ e ∈ A.entries, AbsEntryWF krate e

theorem AbsWF.resBorrowsInAbs_eq_nil {krate : Crate} {A : RegionAbs} (hA : AbsWF krate A) : resBorrowsInAbs A = [] := by
  simp only [resBorrowsInAbs, List.flatMap_eq_nil_iff]; exact fun e he => (hA.entriesWF e he).resBorrowsInAbsEntry_eq_nil

theorem AbsWF.removeParent {krate : Crate} {A : RegionAbs} (hA : AbsWF krate A) (aid : AbsId) : AbsWF krate (A.removeParent aid) :=
  ⟨hA.noErasedRegions, hA.parentsNodup.filter _, hA.entriesWF⟩

theorem AbsWF.withEntries {krate : Crate} {A : RegionAbs} (hA : AbsWF krate A) {es' : List AbsProjEntry} (hes : ∀ e ∈ es', AbsEntryWF krate e) :
    AbsWF krate { A with entries := es' } := ⟨hA.noErasedRegions, hA.parentsNodup, hes⟩

theorem AbsWF.substLoan {krate : Crate} {A : RegionAbs} (hA : AbsWF krate A) (ℓ_new ℓ_old : LLBC.Loan) : AbsWF krate (A.substLoan ℓ_new ℓ_old) :=
  ⟨hA.noErasedRegions, hA.parentsNodup, fun _ he => let ⟨e₀, he₀, h⟩ := List.mem_map.mp he; h ▸ (hA.entriesWF e₀ he₀).substLoan ℓ_new ℓ_old⟩

theorem AbsWF.substSymB {krate : Crate} {A : RegionAbs} (hA : AbsWF krate A) (σ_new σ_old : SymId) : AbsWF krate (A.substSymB σ_new σ_old) :=
  ⟨hA.noErasedRegions, hA.parentsNodup, fun _ he => let ⟨e₀, he₀, h⟩ := List.mem_map.mp he; h ▸ (hA.entriesWF e₀ he₀).substSymB σ_new σ_old⟩

end StructuralWF

/-! ## Section 2: Hole Focus & Plug Decomposition (`ValWF_of_extract?`, `ValWF_plug`) -/

section HolePlugDecomposition

namespace SymValCtx

/-- Whether `C` wraps its hole immediately inside `.loanShr ℓ .hole`. -/
def endsInLoanShr : SymValCtx → Bool
  | .hole => false
  | .loanShr _ .hole => true
  | .tuple _ C _ | .variant _ _ _ _ C _ | .array _ _ C _ | .slice _ _ C _
  | .box C | .borrowMut _ C | .loanShr _ C => C.endsInLoanShr

theorem endsInLoanShr_eq_false_of_not_insideLoanShr {C : SymValCtx}
    (h : C.insideLoanShr = false) : C.endsInLoanShr = false := by
  induction C with
  | hole => rfl
  | tuple _ C _ ih | variant _ _ _ _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih
  | box C ih | borrowMut _ C ih => exact ih h
  | loanShr _ _ _ => simp [SymValCtx.insideLoanShr] at h

theorem endsInLoanShr_comp (C₁ C₂ : SymValCtx) :
    (C₁.comp C₂).endsInLoanShr =
      match C₂ with | .hole => C₁.endsInLoanShr | _ => C₂.endsInLoanShr := by
  induction C₁ with
  | hole => cases C₂ <;> rfl
  | tuple _ C _ ih | variant _ _ _ _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih
  | box C ih | borrowMut _ C ih => simpa [comp, endsInLoanShr] using ih
  | loanShr _ C ih =>
    cases C with
    | hole => cases C₂ <;> rfl
    | _ => cases C₂ with | hole => simp [comp, endsInLoanShr] | _ => simpa [comp, endsInLoanShr] using ih

end SymValCtx

theorem ValWF_of_extract? {krate : Crate} {allowIgnored allowRes : Bool}
    {C : SymValCtx} {root v : SymVal}
    (hroot : ValWF krate allowIgnored root allowRes)
    (hex : C.extract? root = some v) :
    ValWF krate allowIgnored v allowRes := by
  rw [SymValCtx.extract?_eq_some_iff] at hex; subst hex
  induction C with
  | hole => exact hroot
  | tuple _ C _ ih => exact ih ((ValWF.tuple_iff _).mp hroot (C.plug v) (by simp))
  | variant _ _ _ _ C _ ih => exact ih (((ValWF.variant_iff _ _ _ _).mp hroot).2 (C.plug v) (by simp))
  | array _ _ C _ ih => exact ih ((ValWF.array_iff _ _).mp hroot (C.plug v) (by simp))
  | slice _ _ C _ ih => exact ih ((ValWF.slice_iff _ _).mp hroot (C.plug v) (by simp))
  | box _ ih => exact ih ((ValWF.box_iff _).mp hroot)
  | borrowMut _ _ ih => exact ih ((ValWF.borrowMut_iff _ _).mp hroot)
  | loanShr _ _ ih => exact ih ((ValWF.loanShr_iff _ _).mp hroot).2

private theorem list_plug_mem {α : Type} {P : α → Prop} {pre post : List α} {x₀ x₁ : α}
    (hold : ∀ a ∈ pre ++ x₀ :: post, P a) (hx : P x₁) :
    ∀ a ∈ pre ++ x₁ :: post, P a := by
  intro a ha
  rcases List.mem_append.mp ha with h | h
  · exact hold a (List.mem_append_left _ h)
  · rcases List.mem_cons.mp h with rfl | h'
    · exact hx
    · exact hold a (List.mem_append_right _ (List.mem_cons_of_mem _ h'))

theorem ValWF_plug {krate : Crate} {allowIgnored allowRes : Bool}
    {C : SymValCtx} {v_old v_new : SymVal}
    (hroot : ValWF krate allowIgnored (C.plug v_old) allowRes)
    (hv : ValWF krate allowIgnored v_new allowRes)
    (hnoStack : C.endsInLoanShr = false ∨ v_new.isLoanShr = false) :
    ValWF krate allowIgnored (C.plug v_new) allowRes := by
  induction C with
  | hole => exact hv
  | tuple _ C _ ih | array _ _ C _ ih | slice _ _ C _ ih =>
    simp only [SymValCtx.plug, ValWF.tuple_iff, ValWF.array_iff, ValWF.slice_iff] at hroot ⊢
    exact list_plug_mem hroot (ih (hroot _ (by simp)) hnoStack)
  | variant _ _ _ _ C _ ih =>
    obtain ⟨hvar, hfs⟩ := (ValWF.variant_iff _ _ _ _).mp hroot
    rw [SymValCtx.plug, ValWF.variant_iff]
    exact ⟨by simpa using hvar, list_plug_mem hfs (ih (hfs _ (by simp)) hnoStack)⟩
  | box C ih => rw [SymValCtx.plug, ValWF.box_iff] at hroot ⊢; exact ih hroot hnoStack
  | borrowMut ℓ C ih => rw [SymValCtx.plug, ValWF.borrowMut_iff] at hroot ⊢; exact ih hroot hnoStack
  | loanShr ℓ C ih =>
    obtain ⟨hnot, hin⟩ := (ValWF.loanShr_iff ℓ _).mp hroot
    rw [SymValCtx.plug, ValWF.loanShr_iff]
    cases C with
    | hole => exact ⟨hnoStack.elim (by simp [SymValCtx.endsInLoanShr]) id, hv⟩
    | loanShr _ _ => simp [SymValCtx.plug, SymVal.isLoanShr] at hnot
    | _ => exact ⟨by simp [SymValCtx.plug, SymVal.isLoanShr], ih hin hnoStack⟩

theorem AbsEntryWF.valWF_of_loanVal? {krate : Crate} {e : AbsProjEntry} {v : SymVal}
    (he : AbsEntryWF krate e) (hval : e.loanVal? = some v) :
    ValWF krate true v false := by
  cases e <;> simp only [AbsProjEntry.loanVal?] at hval <;> try contradiction
  all_goals injection hval with hEq; subst hEq
  · exact ValWF.loanMut _ _
  · exact (ValWF.borrowMut_iff _ _).mpr he
  · exact he.mono (fun h => by cases h) id
  · exact ValWF.borrowShr _ _

end HolePlugDecomposition

/-! ## Section 3: Abstraction ID Uniqueness & Parent DAG Acyclicity (`AllUniqueAbs`, `ParentsWF`) -/

section AbsGraphWF

namespace SymState

/-- All region abstractions in `Ω.abs` have pairwise distinct `id`s (`(Ω.abs.map RegionAbs.id).Nodup`). -/
def AllUniqueAbs (Ω : SymState) : Prop :=
  (Ω.abs.map RegionAbs.id).Nodup

theorem AllUniqueAbs.empty : SymState.empty.AllUniqueAbs := by simp [AllUniqueAbs, SymState.empty]

theorem AllUniqueAbs.uniqueAbsAt {Ω : SymState} (h : Ω.AllUniqueAbs) (aid : AbsId) :
    Ω.UniqueAbsAt aid := by
  unfold UniqueAbsAt; unfold AllUniqueAbs at h; generalize Ω.abs = As at h ⊢
  induction As with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    simp only [List.countP_cons]
    by_cases hEq : (B.id == aid) = true
    · have ha : B.id = aid := eq_of_beq hEq
      have hzero : Bs.countP (fun C => C.id == aid) = 0 := List.countP_eq_zero.mpr fun C hC hCa =>
        h.1 ⟨C, hC, (beq_iff_eq.mp hCa).trans ha.symm⟩
      simp [hEq, hzero]
    · simp only [Bool.not_eq_true] at hEq; simpa [hEq] using ih h.2

theorem AllUniqueAbs.eq_of_findAbs? {Ω : SymState} (h : Ω.AllUniqueAbs)
    {aid : AbsId} {A B : RegionAbs}
    (hfind : Ω.findAbs? aid = some A) (hB : B ∈ Ω.abs) (hid : B.id = aid) : B = A := by
  have huniq := h.uniqueAbsAt aid
  unfold findAbs? at hfind; unfold UniqueAbsAt at huniq; generalize Ω.abs = As at hfind huniq hB
  induction As with
  | nil => cases hB
  | cons C Cs ih =>
    rw [List.find?_cons] at hfind; rw [List.countP_cons] at huniq
    by_cases hC : (C.id == aid) = true
    · simp only [hC, ↓reduceIte] at hfind huniq; injection hfind with hCA; subst hCA
      rcases List.mem_cons.mp hB with rfl | hB_cs
      · rfl
      · exact False.elim (List.countP_eq_zero.mp (by omega : Cs.countP (fun D => D.id == aid) = 0)
          B hB_cs (beq_iff_eq.mpr hid))
    · simp only [Bool.not_eq_true] at hC; simp only [hC] at hfind
      simp only [hC, Bool.false_eq_true, ↓reduceIte] at huniq
      rcases List.mem_cons.mp hB with rfl | hB_cs
      · simp [hid] at hC
      · exact ih hfind huniq hB_cs

theorem AllUniqueAbs.findAbs?_eq_some_iff_mem {Ω : SymState} (h : Ω.AllUniqueAbs) (A : RegionAbs) :
    Ω.findAbs? A.id = some A ↔ A ∈ Ω.abs :=
  ⟨List.mem_of_find?_eq_some, fun hm => by
    cases hf : Ω.findAbs? A.id with
    | none => have := List.find?_eq_none.mp hf A hm; simp at this
    | some _ => rw [h.eq_of_findAbs? hf hm rfl]⟩

theorem AllUniqueAbs.of_abs_map_id_eq {Ω₁ Ω₂ : SymState}
    (h : Ω₁.AllUniqueAbs) (heq : Ω₂.abs.map RegionAbs.id = Ω₁.abs.map RegionAbs.id) : Ω₂.AllUniqueAbs := by
  unfold AllUniqueAbs at h ⊢; rw [heq]; exact h

theorem AllUniqueAbs.pushAbsList {Ω : SymState} (h : Ω.AllUniqueAbs) {As : List RegionAbs}
    (hnodup : (As.map RegionAbs.id).Nodup) (hfresh : ∀ A ∈ As, Ω.AbsIdFresh A.id) :
    (Ω.pushAbsList As).AllUniqueAbs := by
  unfold AllUniqueAbs at h ⊢; simp only [SymState.pushAbsList, List.map_append, List.nodup_append]
  refine ⟨h, hnodup, fun a ha b hb hEq => ?_⟩
  subst hEq; obtain ⟨B, hB, rfl⟩ := List.mem_map.mp ha; obtain ⟨A, hA, hAe⟩ := List.mem_map.mp hb
  exact hfresh A hA ⟨B, hB, hAe.symm⟩

theorem AllUniqueAbs.pushAbs {Ω : SymState} (h : Ω.AllUniqueAbs) {A : RegionAbs}
    (hfresh : Ω.AbsIdFresh A.id) : (Ω.pushAbs A).AllUniqueAbs :=
  h.pushAbsList (As := [A]) (by simp) (fun B hB => by simp at hB; subst hB; exact hfresh)

theorem AllUniqueAbs.removeAbs {Ω : SymState} (h : Ω.AllUniqueAbs) (aid : AbsId) :
    (Ω.removeAbs aid).AllUniqueAbs := by
  unfold AllUniqueAbs at h ⊢; simp only [SymState.removeAbs]; generalize Ω.abs = As at h ⊢
  induction As with
  | nil => simp
  | cons B Bs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, List.filter_cons] at h ⊢
    cases hne : B.id != aid
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h.2
    · simp only [↓reduceIte, List.map_cons, List.nodup_cons, List.mem_map]
      exact ⟨fun ⟨C, hC, hEq⟩ => h.1 ⟨C, (List.mem_filter.mp hC).1, hEq⟩, ih h.2⟩

theorem AllUniqueAbs.updateAbsEntries {Ω : SymState} (h : Ω.AllUniqueAbs) (aid : AbsId) (es : List AbsProjEntry) :
    (Ω.updateAbsEntries aid es).AllUniqueAbs := h.of_abs_map_id_eq (abs_map_id_updateAbs (fun _ _ => rfl))
theorem AllUniqueAbs.removeParentAll {Ω : SymState} (h : Ω.AllUniqueAbs) (aid : AbsId) :
    (Ω.removeParentAll aid).AllUniqueAbs := h.of_abs_map_id_eq (by simp [SymState.removeParentAll, List.map_map, Function.comp_def])
theorem AllUniqueAbs.rewriteParentAll {Ω : SymState} (h : Ω.AllUniqueAbs) (a_new a_old : AbsId) :
    (Ω.rewriteParentAll a_new a_old).AllUniqueAbs := h.of_abs_map_id_eq (by simp [SymState.rewriteParentAll, List.map_map, Function.comp_def])
theorem AllUniqueAbs.substLoan {Ω : SymState} (h : Ω.AllUniqueAbs) (ℓ_new ℓ_old : LLBC.Loan) :
    (Ω.substLoan ℓ_new ℓ_old).AllUniqueAbs := h.of_abs_map_id_eq (by simp [SymState.substLoan, List.map_map, Function.comp_def])
theorem AllUniqueAbs.substSym {Ω : SymState} (h : Ω.AllUniqueAbs) (σ : SymId) (w : SymVal) :
    (Ω.substSym σ w).AllUniqueAbs := h.of_abs_map_id_eq (by simp [SymState.substSym, List.map_map, Function.comp_def])
theorem AllUniqueAbs.substSymB {Ω : SymState} (h : Ω.AllUniqueAbs) (σ_new σ_old : SymId) :
    (Ω.substSymB σ_new σ_old).AllUniqueAbs := h.of_abs_map_id_eq (by simp [SymState.substSymB, List.map_map, Function.comp_def])

/-- Well-formedness of the `RegionAbs.parents` DAG across `Ω.abs`:
    1. every parent target exists in `Ω.abs`;
    2. no self-edges (`A.id ∉ A.parents`);
    3. no duplicate parent entries (`A.parents.Nodup`);
    4. global topological ranking strictly decreases along `parents` edges (`acyclic`). -/
structure ParentsWF (Ω : SymState) : Prop where
  targets_exist : ∀ A ∈ Ω.abs, ∀ p ∈ A.parents, ∃ B ∈ Ω.abs, B.id = p
  irrefl        : ∀ A ∈ Ω.abs, A.id ∉ A.parents
  nodup         : ∀ A ∈ Ω.abs, A.parents.Nodup
  acyclic       : ∃ rank : AbsId → Nat, ∀ A ∈ Ω.abs, ∀ p ∈ A.parents, rank p < rank A.id

theorem ParentsWF.empty : SymState.empty.ParentsWF where
  targets_exist _ h := nomatch h; irrefl _ h := nomatch h; nodup _ h := nomatch h
  acyclic := ⟨fun _ => 0, fun _ h => nomatch h⟩

theorem ParentsWF.of_all_nil {Ω : SymState} (hnil : ∀ A ∈ Ω.abs, A.parents = []) : Ω.ParentsWF where
  targets_exist A hA p hp := by rw [hnil A hA] at hp; cases hp
  irrefl A hA hc := by rw [hnil A hA] at hc; cases hc
  nodup A hA := by rw [hnil A hA]; exact .nil
  acyclic := ⟨fun _ => 0, fun A hA p hp => by rw [hnil A hA] at hp; cases hp⟩

theorem ParentsWF.of_abs_parents_preserved {Ω Ω' : SymState} (hwf : Ω.ParentsWF)
    (hfwd : ∀ C' ∈ Ω'.abs, ∃ C ∈ Ω.abs, C.id = C'.id ∧ C.parents = C'.parents)
    (hbwd : ∀ C ∈ Ω.abs, ∃ C' ∈ Ω'.abs, C'.id = C.id) : Ω'.ParentsWF where
  targets_exist C' hC' p hp := by
    obtain ⟨C, hC, _, hpar⟩ := hfwd C' hC'; obtain ⟨B, hB, hBid⟩ := hwf.targets_exist C hC p (hpar ▸ hp)
    obtain ⟨B', hB', hB'id⟩ := hbwd B hB; exact ⟨B', hB', hB'id.trans hBid⟩
  irrefl C' hC' hc := by obtain ⟨C, hC, hid, hpar⟩ := hfwd C' hC'; exact hwf.irrefl C hC (hid ▸ hpar ▸ hc)
  nodup C' hC' := by obtain ⟨C, hC, _, hpar⟩ := hfwd C' hC'; exact hpar ▸ hwf.nodup C hC
  acyclic := let ⟨rank, hrank⟩ := hwf.acyclic; ⟨rank, fun C' hC' p hp =>
    let ⟨C, hC, hid, hpar⟩ := hfwd C' hC'; hid ▸ hrank C hC p (hpar ▸ hp)⟩

theorem ParentsWF.of_abs_eq {Ω₁ Ω₂ : SymState} (hwf : Ω₁.ParentsWF) (habs : Ω₂.abs = Ω₁.abs) : Ω₂.ParentsWF :=
  hwf.of_abs_parents_preserved (fun C hC => ⟨C, habs ▸ hC, rfl, rfl⟩) (fun C hC => ⟨C, habs.symm ▸ hC, rfl⟩)

theorem ParentsWF.of_map_abs {Ω : SymState} {f : RegionAbs → RegionAbs}
    (hwf : Ω.ParentsWF) (hid : ∀ A, (f A).id = A.id) (hpar : ∀ A, (f A).parents = A.parents) :
    { Ω with abs := Ω.abs.map f }.ParentsWF :=
  hwf.of_abs_parents_preserved
    (fun _ hC' => let ⟨C, hC, he⟩ := List.mem_map.mp hC'; he ▸ ⟨C, hC, (hid C).symm, (hpar C).symm⟩)
    (fun C hC => ⟨f C, List.mem_map.mpr ⟨C, hC, rfl⟩, hid C⟩)

theorem ParentsWF.updateAbsEntries {Ω : SymState} (hwf : Ω.ParentsWF) (aid : AbsId) (es : List AbsProjEntry) :
    (Ω.updateAbsEntries aid es).ParentsWF := hwf.of_map_abs (fun _ => by split <;> rfl) (fun _ => by split <;> rfl)

theorem ParentsWF.pushAbs {Ω : SymState} (hwf : Ω.ParentsWF) {A : RegionAbs}
    (hfresh : Ω.AbsIdFresh A.id) (htarg : ∀ p ∈ A.parents, ∃ B ∈ Ω.abs, B.id = p)
    (hirr : A.id ∉ A.parents) (hnd : A.parents.Nodup) : (Ω.pushAbs A).ParentsWF where
  targets_exist C hC p hp := (List.mem_append.mp hC).elim
    (fun hC₀ => let ⟨B, hB, hBid⟩ := hwf.targets_exist C hC₀ p hp; ⟨B, List.mem_append_left _ hB, hBid⟩)
    (fun hC₁ => let ⟨B, hB, hBid⟩ := htarg p (List.mem_singleton.mp hC₁ ▸ hp); ⟨B, List.mem_append_left _ hB, hBid⟩)
  irrefl C hC hc := (List.mem_append.mp hC).elim (fun h => hwf.irrefl C h hc) (fun h => by rw [List.mem_singleton.mp h] at hc; exact hirr hc)
  nodup C hC := (List.mem_append.mp hC).elim (hwf.nodup C) (fun h => by rw [List.mem_singleton.mp h]; exact hnd)
  acyclic := by
    obtain ⟨rank, hrank⟩ := hwf.acyclic
    let maxR := listMaxNat (Ω.abs.map (fun B => rank B.id))
    let rank' : AbsId → Nat := fun aid => if aid == A.id then maxR + 1 else rank aid
    refine ⟨rank', fun C hC p hp => ?_⟩
    rcases List.mem_append.mp hC with hC₀ | hC₁
    · obtain ⟨B, hB, hBid⟩ := hwf.targets_exist C hC₀ p hp
      simp only [rank', beq_false_of_ne (fun he => hfresh ⟨C, hC₀, he⟩),
        beq_false_of_ne (fun he => hfresh ⟨B, hB, hBid.trans he⟩), Bool.false_eq_true, ↓reduceIte]
      exact hrank C hC₀ p hp
    · rw [List.mem_singleton.mp hC₁] at hp ⊢; obtain ⟨B, hB, rfl⟩ := htarg p hp
      have hle : rank B.id ≤ maxR := le_listMaxNat (List.mem_map.mpr ⟨B, hB, rfl⟩)
      simp only [rank', beq_self_eq_true, ↓reduceIte, beq_false_of_ne (fun he => hfresh ⟨B, hB, he⟩), Bool.false_eq_true]; omega

theorem ParentsWF.pushAbs_nil {Ω : SymState} (hwf : Ω.ParentsWF) {A : RegionAbs}
    (hfresh : Ω.AbsIdFresh A.id) (hnil : A.parents = []) : (Ω.pushAbs A).ParentsWF :=
  hwf.pushAbs hfresh (fun _ hp => by rw [hnil] at hp; cases hp) (by rw [hnil]; simp) (by rw [hnil]; exact .nil)

theorem ParentsWF.removeAbs_noWaiter {Ω : SymState} (hwf : Ω.ParentsWF) {aid : AbsId}
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents) : (Ω.removeAbs aid).ParentsWF where
  targets_exist C hC p hp := by
    have hC₀ := (List.mem_filter.mp hC).1; obtain ⟨B, hB, rfl⟩ := hwf.targets_exist C hC₀ p hp
    exact ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne]; intro he; exact hnoWaiter C hC₀ (he ▸ hp)⟩, rfl⟩
  irrefl C hC := hwf.irrefl C (List.mem_filter.mp hC).1
  nodup C hC := hwf.nodup C (List.mem_filter.mp hC).1
  acyclic := let ⟨rank, hrank⟩ := hwf.acyclic; ⟨rank, fun C hC p hp => hrank C (List.mem_filter.mp hC).1 p hp⟩

theorem ParentsWF.removeAbs_removeParentAll {Ω : SymState} (hwf : Ω.ParentsWF) (aid : AbsId) :
    ((Ω.removeAbs aid).removeParentAll aid).ParentsWF where
  targets_exist C hC p hp := by
    simp only [removeParentAll, removeAbs, List.mem_map, List.mem_filter] at hC
    obtain ⟨C₀, ⟨hC₀, _⟩, rfl⟩ := hC; simp only [RegionAbs.removeParent, List.mem_filter, bne_iff_ne, ne_eq] at hp
    obtain ⟨B, hB, hBid⟩ := hwf.targets_exist C₀ hC₀ p hp.1
    exact ⟨B.removeParent aid, List.mem_map.mpr ⟨B, List.mem_filter.mpr ⟨hB, by simp [bne, hBid.symm ▸ hp.2]⟩, rfl⟩, hBid⟩
  irrefl C hC hc := by
    simp only [removeParentAll, removeAbs, List.mem_map, List.mem_filter] at hC
    obtain ⟨C₀, ⟨hC₀, _⟩, rfl⟩ := hC; simp only [RegionAbs.removeParent, List.mem_filter] at hc; exact hwf.irrefl C₀ hC₀ hc.1
  nodup C hC := by
    simp only [removeParentAll, removeAbs, List.mem_map, List.mem_filter] at hC
    obtain ⟨C₀, ⟨hC₀, _⟩, rfl⟩ := hC; exact (hwf.nodup C₀ hC₀).filter _
  acyclic := let ⟨rank, hrank⟩ := hwf.acyclic; ⟨rank, fun C hC p hp => by
    simp only [removeParentAll, removeAbs, List.mem_map, List.mem_filter] at hC
    obtain ⟨C₀, ⟨hC₀, _⟩, rfl⟩ := hC; simp only [RegionAbs.removeParent, List.mem_filter] at hp; exact hrank C₀ hC₀ p hp.1⟩

theorem ParentsWF.substLoan {Ω : SymState} (hwf : Ω.ParentsWF) (ℓ_new ℓ_old : LLBC.Loan) : (Ω.substLoan ℓ_new ℓ_old).ParentsWF :=
  hwf.of_abs_parents_preserved (fun _ h => let ⟨C, hC, he⟩ := List.mem_map.mp h; he ▸ ⟨C, hC, rfl, rfl⟩)
    (fun C hC => ⟨C.substLoan ℓ_new ℓ_old, List.mem_map.mpr ⟨C, hC, rfl⟩, rfl⟩)
theorem ParentsWF.substSym {Ω : SymState} (hwf : Ω.ParentsWF) (σ : SymId) (w : SymVal) : (Ω.substSym σ w).ParentsWF :=
  hwf.of_abs_parents_preserved (fun _ h => let ⟨C, hC, he⟩ := List.mem_map.mp h; he ▸ ⟨C, hC, rfl, rfl⟩)
    (fun C hC => ⟨C.substSym σ w, List.mem_map.mpr ⟨C, hC, rfl⟩, rfl⟩)
theorem ParentsWF.substSymB {Ω : SymState} (hwf : Ω.ParentsWF) (σ_new σ_old : SymId) : (Ω.substSymB σ_new σ_old).ParentsWF :=
  hwf.of_abs_parents_preserved (fun _ h => let ⟨C, hC, he⟩ := List.mem_map.mp h; he ▸ ⟨C, hC, rfl, rfl⟩)
    (fun C hC => ⟨C.substSymB σ_new σ_old, List.mem_map.mpr ⟨C, hC, rfl⟩, rfl⟩)

private theorem parentsReachableAux_rank_lt {abs : List RegionAbs}
    {rank : AbsId → Nat} (hrank : ∀ A ∈ abs, ∀ p ∈ A.parents, rank p < rank A.id) :
    ∀ (fuel : Nat) (src dst : AbsId),
      parentsReachableAux abs fuel src dst = true → rank dst < rank src
  | 0, _, _, h => by simp [parentsReachableAux] at h
  | fuel + 1, src, dst, h => by
    simp only [parentsReachableAux] at h
    cases hf : abs.find? (fun A => A.id == src) with
    | none => simp [hf] at h
    | some A =>
      rw [hf] at h
      have hA : A ∈ abs := List.mem_of_find?_eq_some hf
      have hf' : abs.find? (fun B : RegionAbs => B.id == src) = some A := hf
      have hid : A.id = src := beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.id == src) hf')
      simp only [Bool.or_eq_true, List.contains_eq_mem, List.any_eq_true] at h
      rcases h with hd | ⟨p, hp, hr⟩
      · exact hid ▸ hrank A hA dst (of_decide_eq_true hd)
      · exact Nat.lt_trans (parentsReachableAux_rank_lt hrank fuel p dst hr) (hid ▸ hrank A hA p hp)

theorem ParentsWF.parentsReachable_self_false {Ω : SymState} (hwf : Ω.ParentsWF) (aid : AbsId) :
    Ω.parentsReachable aid aid = false := by
  cases hr : Ω.parentsReachable aid aid with
  | false => rfl
  | true =>
    obtain ⟨rank, hrank⟩ := hwf.acyclic
    exact absurd (parentsReachableAux_rank_lt hrank Ω.abs.length aid aid hr) (Nat.lt_irrefl _)

end SymState

end AbsGraphWF

/-! ## Section 4: Uniqueness Invariants (`UniqueSym`, `UniqueLoanDefs`, `UniqueBorrowMut`) & Static Disjointness -/

section UniquenessAndStaticWF

/-! ### 4.1 Generic `List.count` / `ExtTreeMap.toList` Helpers -/

theorem nodup_iff_count_le_one {α : Type} [DecidableEq α] (xs : List α) :
    xs.Nodup ↔ ∀ a : α, xs.count a ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons, ih]
    refine ⟨fun ⟨hnot, hrest⟩ a => ?_, fun h => ⟨?_, fun a => ?_⟩⟩
    · rw [List.count_cons]; by_cases ha : a = x
      · subst ha; simp [List.count_eq_zero.mpr hnot]
      · simp [beq_false_of_ne (Ne.symm ha), hrest a]
    · have hx := h x; rw [List.count_cons_self] at hx; exact List.count_eq_zero.mp (by omega)
    · have ha := h a; rw [List.count_cons] at ha; split at ha <;> omega

theorem count_flatMap_eq_sum {α β : Type} [DecidableEq β] (xs : List α) (f : α → List β) (b : β) :
    (xs.flatMap f).count b = (xs.map fun a => (f a).count b).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.count_append, ih]

private theorem perm_flatMap {α β : Type} {xs ys : List α} (h : xs.Perm ys) (f : α → List β) :
    (xs.flatMap f).Perm (ys.flatMap f) := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact .append_left (f x) ih
  | swap _ _ l => simp only [List.flatMap_cons, ← List.append_assoc]; exact .append_right (l.flatMap f) List.perm_append_comm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem extTreeMap_empty_toList {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    (∅ : Std.ExtTreeMap α β cmp).toList = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun p hp => by
    rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_empty] at hp; cases hp

private theorem extTreeMap_toList_pairwise_ne {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (m : Std.ExtTreeMap α β cmp) :
    m.toList.Pairwise (fun p₁ p₂ => p₁.1 ≠ p₂.1) :=
  m.distinct_keys_toList.imp fun hne heq => hne (Std.LawfulEqCmp.compare_eq_iff_eq.mpr heq)

private theorem extTreeMap_toList_nodup {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (m : Std.ExtTreeMap α β cmp) :
    m.toList.Nodup :=
  (extTreeMap_toList_pairwise_ne m).imp fun hne heq => hne (congrArg Prod.fst heq)

private theorem perm_of_nodup_iff {α : Type} [DecidableEq α] {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ a, a ∈ xs ↔ a ∈ ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys with | nil => exact .nil | cons y _ => exact absurd ((hiff y).mpr (.head _)) (by simp)
  | cons x xs ih =>
    rw [List.nodup_cons] at hx
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem ((hiff x).mp (.head _))
    have hmid : (pre ++ x :: post).Perm (x :: (pre ++ post)) := List.perm_middle
    have hy_cons := List.nodup_cons.mp (hmid.nodup_iff.mp hy)
    refine (List.Perm.cons x (ih hx.2 hy_cons.2 fun a => ?_)).trans hmid.symm
    have h1 := hiff a; simp only [List.mem_cons, List.mem_append] at h1 ⊢
    constructor
    · intro ha; have hne : a ≠ x := fun he => hx.1 (he ▸ ha)
      rcases h1.mp (Or.inr ha) with hp | (rfl | hpost)
      · exact Or.inl hp
      · exact absurd rfl hne
      · exact Or.inr hpost
    · intro ha; have hne : a ≠ x := fun he => hy_cons.1 (he ▸ List.mem_append.mpr ha)
      have hm : a ∈ pre ++ x :: post := by simp [List.mem_append, List.mem_cons]; exact ha.elim Or.inl (fun h => Or.inr (Or.inr h))
      rcases h1.mpr (by simpa only [List.mem_append, List.mem_cons] using hm) with rfl | hrest
      · exact absurd rfl hne
      · exact hrest

theorem count_flatMap_extTreeMap_insert {α β γ : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) (f : β → List γ) (k : α) (v_new : β) (c : γ) :
    ((m.insert k v_new).toList.flatMap (fun p => f p.2)).count c +
      (match m[k]? with | some v_old => (f v_old).count c | none => 0) =
    (m.toList.flatMap (fun p => f p.2)).count c + (f v_new).count c := by
  have hnd_m := extTreeMap_toList_nodup m; have hnd_ins := extTreeMap_toList_nodup (m.insert k v_new)
  cases hk : m[k]? with
  | none =>
    have hnot : (k, v_new) ∉ m.toList := by rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hk]; simp
    have hperm : (m.insert k v_new).toList.Perm ((k, v_new) :: m.toList) := by
      apply perm_of_nodup_iff hnd_ins (List.nodup_cons.mpr ⟨hnot, hnd_m⟩); intro ⟨k', v'⟩
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert, List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
      by_cases hkk : k = k'
      · subst hkk; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and, hk]
        exact ⟨fun h => Or.inl h.symm, fun h => h.elim Eq.symm (fun hc => by cases hc)⟩
      · simp only [mt Std.LawfulEqCmp.eq_of_compare hkk, ↓reduceIte, Prod.mk.injEq, Ne.symm hkk, false_and, false_or]
    have hc := (perm_flatMap hperm (fun p => f p.2)).count_eq c; rw [hc, List.flatMap_cons, List.count_append]; dsimp only; omega
  | some v_old =>
    obtain ⟨pre, post, hm_eq⟩ := List.append_of_mem ((Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).mpr hk)
    have hm_perm : m.toList.Perm ((k, v_old) :: (pre ++ post)) := hm_eq ▸ List.perm_middle
    have hnd_rest := (List.nodup_cons.mp (hm_perm.nodup_iff.mp hnd_m)).2
    have hpw_rest := List.pairwise_cons.mp ((hm_perm.pairwise_iff (fun h => h.symm)).mp (extTreeMap_toList_pairwise_ne m))
    have hins_perm : (m.insert k v_new).toList.Perm ((k, v_new) :: (pre ++ post)) := by
      apply perm_of_nodup_iff hnd_ins (List.nodup_cons.mpr ⟨fun hm => hpw_rest.1 (k, v_new) hm rfl, hnd_rest⟩); intro ⟨k', v'⟩
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert, List.mem_cons]
      by_cases hkk : k = k'
      · subst hkk; simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
        exact ⟨fun h => Or.inl h.symm, fun h => h.elim Eq.symm (fun hm => absurd rfl (hpw_rest.1 (k, v') hm))⟩
      · simp only [mt Std.LawfulEqCmp.eq_of_compare hkk, ↓reduceIte, Prod.mk.injEq, Ne.symm hkk, false_and, false_or,
          ← Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
        exact ⟨fun hm' => (List.mem_cons.mp (hm_perm.subset hm')).elim (fun he => absurd (congrArg Prod.fst he) (Ne.symm hkk)) id,
          fun hr => hm_perm.symm.subset (.tail _ hr)⟩
    have hc₁ := (perm_flatMap hins_perm (fun p => f p.2)).count_eq c
    have hc₂ := (perm_flatMap hm_perm (fun p => f p.2)).count_eq c
    rw [hc₁, hc₂, List.flatMap_cons, List.flatMap_cons, List.count_append, List.count_append]; dsimp only; omega

theorem count_flatMap_extTreeMap_erase {α β γ : Type} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (m : Std.ExtTreeMap α β cmp) (f : β → List γ) (k : α) (c : γ) :
    ((m.erase k).toList.flatMap (fun p => f p.2)).count c +
      (match m[k]? with | some v_old => (f v_old).count c | none => 0) =
    (m.toList.flatMap (fun p => f p.2)).count c := by
  have hnd_m := extTreeMap_toList_nodup m; have hnd_er := extTreeMap_toList_nodup (m.erase k)
  cases hk : m[k]? with
  | none =>
    have hperm : (m.erase k).toList.Perm m.toList := by
      apply perm_of_nodup_iff hnd_er hnd_m; intro ⟨k', v'⟩
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
      by_cases hkk : k = k'
      · subst hkk; simp [Std.ReflCmp.compare_self, hk]
      · simp [mt Std.LawfulEqCmp.eq_of_compare hkk]
    have hc := (perm_flatMap hperm (fun p => f p.2)).count_eq c; omega
  | some v_old =>
    have hnot : (k, v_old) ∉ (m.erase k).toList := by
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]; simp [Std.ReflCmp.compare_self]
    have hperm : m.toList.Perm ((k, v_old) :: (m.erase k).toList) := by
      apply perm_of_nodup_iff hnd_m (List.nodup_cons.mpr ⟨hnot, hnd_er⟩); intro ⟨k', v'⟩
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_erase]
      by_cases hkk : k = k'
      · subst hkk; simp only [hk, Std.ReflCmp.compare_self, ↓reduceIte, Prod.mk.injEq, true_and, Option.some.injEq]
        exact ⟨fun h => Or.inl h.symm, fun h => h.elim Eq.symm (fun hc => by cases hc)⟩
      · simp [mt Std.LawfulEqCmp.eq_of_compare hkk, Ne.symm hkk]
    have hc := (perm_flatMap hperm (fun p => f p.2)).count_eq c
    rw [hc, List.flatMap_cons, List.count_append]; dsimp only; omega

private theorem le_list_sum {a : Nat} : ∀ {xs : List Nat}, a ∈ xs → a ≤ xs.sum
  | [], h => by cases h
  | _ :: _, .head _ => by simp only [List.sum_cons]; omega
  | _ :: _, .tail _ htl => by have := le_list_sum htl; simp only [List.sum_cons]; omega

private theorem list_sum_eq_zero_iff {xs : List Nat} : xs.sum = 0 ↔ ∀ a ∈ xs, a = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.mem_cons]
    exact ⟨fun h a ha => ha.elim (fun he => by subst he; omega) (ih.mp (by omega) a),
      fun h => by have := h x (.inl rfl); have := ih.mpr (fun a ha => h a (.inr ha)); omega⟩

private theorem map_sum_le_one_iff {α : Type} {xs : List α} {f : α → Nat} :
    (xs.map f).sum ≤ 1 ↔ (∀ a ∈ xs, f a ≤ 1) ∧ (xs.Pairwise fun a b => f a = 0 ∨ f b = 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons, List.pairwise_cons]
    constructor
    · intro h; have ih_r := ih.mp (by omega)
      refine ⟨fun a ha => ha.elim (fun he => by subst he; omega) (ih_r.1 a), fun y hy => ?_, ih_r.2⟩
      by_cases hfx : f x = 0; · exact Or.inl hfx
      · right; have := le_list_sum (xs := xs.map f) (List.mem_map.mpr ⟨y, hy, rfl⟩); omega
    · rintro ⟨hle, hp, hrest⟩
      have hx := hle x (.inl rfl); have hxs := ih.mpr ⟨fun a ha => hle a (.inr ha), hrest⟩
      by_cases hfx : f x = 0; · omega
      · have hxs0 : (xs.map f).sum = 0 := list_sum_eq_zero_iff.mpr fun _ hn => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hn; exact (hp y hy).elim (fun h0 => absurd h0 hfx) id
        omega

private theorem pairwise_zero_disjoint {α : Type} {xs : List α} {cnt : α → Nat}
    (h2 : xs.Pairwise fun a b => cnt a = 0 ∨ cnt b = 0) {p q : α} (hp : p ∈ xs) (hq : q ∈ xs) (hne : p ≠ q) :
    cnt p = 0 ∨ cnt q = 0 := by
  induction xs with
  | nil => cases hp
  | cons x xs ih =>
    rw [List.pairwise_cons] at h2
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · exact absurd rfl hne
    · exact h2.1 q hq'
    · exact (h2.1 p hp').symm
    · exact ih h2.2 hp' hq'

private theorem extTreeMap_pairwise_of_disjoint {α β : Type} {l : List (α × β)}
    (hpw : l.Pairwise (fun p₁ p₂ => p₁.1 ≠ p₂.1))
    {r : β → β → Prop} (hdisj : ∀ p ∈ l, ∀ q ∈ l, p.1 ≠ q.1 → r p.2 q.2) :
    l.Pairwise (fun a b => r a.2 b.2) := by
  induction l with
  | nil => exact .nil
  | cons a rest ih =>
    rw [List.pairwise_cons] at hpw ⊢
    exact ⟨fun b hb => hdisj a (.head _) b (.tail _ hb) (hpw.1 b hb),
      ih hpw.2 (fun p hp q hq => hdisj p (.tail _ hp) q (.tail _ hq))⟩

private theorem extTreeMap_sum_le_one_iff {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (m : Std.ExtTreeMap α β cmp)
    (cnt : β → Nat) (has : β → Bool) (hiff : ∀ b, has b = true ↔ 1 ≤ cnt b) :
    (m.toList.map fun p => cnt p.2).sum ≤ 1 ↔
      (∀ (k : α) (b : β), m[k]? = some b → cnt b ≤ 1) ∧
      (∀ (k₁ k₂ : α) (b₁ b₂ : β), k₁ ≠ k₂ → m[k₁]? = some b₁ → m[k₂]? = some b₂ →
        has b₁ = true → has b₂ = false) := by
  have hpw := extTreeMap_toList_pairwise_ne m; rw [map_sum_le_one_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k b hk => h1 (k, b) (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hk),
      fun k₁ k₂ b₁ b₂ hne hk₁ hk₂ hc₁ => ?_⟩
    cases hc₂ : has b₂ with
    | false => rfl
    | true =>
      exfalso
      have hp₁ := (hiff b₁).mp hc₁; have hp₂ := (hiff b₂).mp hc₂
      have hpair := pairwise_zero_disjoint h2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hk₁)
        (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hk₂) (fun he => hne (congrArg Prod.fst he))
      dsimp only at hpair; omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => h1 p.1 p.2 (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp),
      extTreeMap_pairwise_of_disjoint (r := fun a b => cnt a = 0 ∨ cnt b = 0) hpw fun p hp q hq hne => ?_⟩
    by_cases hc₁ : has p.2 = true
    · right
      have hf₂ := h2 p.1 q.1 p.2 q.2 hne (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
        (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hq) hc₁
      cases hc : cnt q.2 with | zero => rfl | succ _ => exact absurd ((hiff q.2).mpr (by omega)) (by simp [hf₂])
    · left; cases hc : cnt p.2 with | zero => rfl | succ _ => exact absurd ((hiff p.2).mpr (by omega)) hc₁

private theorem extTreeMap_sum_pos_iff {α β : Type} {cmp : α → α → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] (m : Std.ExtTreeMap α β cmp) (cnt : β → Nat) (has : β → Bool)
    (hiff : ∀ b, has b = true ↔ 1 ≤ cnt b) :
    (∃ (k : α) (b : β), m[k]? = some b ∧ has b = true) ↔ 1 ≤ (m.toList.map fun p => cnt p.2).sum := by
  constructor
  · rintro ⟨k, b, hk, hc⟩
    exact Nat.le_trans ((hiff b).mp hc)
      (le_list_sum (List.mem_map.mpr ⟨(k, b), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hk, rfl⟩))
  · intro hpos
    have hne0 : (m.toList.map fun p => cnt p.2).sum ≠ 0 := by omega
    have hex : ∃ n ∈ (m.toList.map fun p => cnt p.2), n ≠ 0 := Classical.byContradiction fun hall =>
      hne0 (list_sum_eq_zero_iff.mpr fun n hn => Classical.byContradiction fun hn0 => hall ⟨n, hn, hn0⟩)
    obtain ⟨n, hn, hn0⟩ := hex
    obtain ⟨⟨k, b⟩, hm, rfl⟩ := List.mem_map.mp hn
    exact ⟨k, b, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm, (hiff b).mpr (Nat.pos_of_ne_zero hn0)⟩

private theorem symState_sum_triple_le_one_iff (Ω : SymState)
    (slotCnt : LocalSlot → Nat) (slotHas : LocalSlot → Bool)
    (valCnt : SymVal → Nat) (valHas : SymVal → Bool) (absCnt : Nat)
    (hdead0 : ∀ ty, slotCnt (.dead ty) = 0 ∧ slotHas (.dead ty) = false)
    (hlive : ∀ v, slotCnt (.live v) = valCnt v ∧ slotHas (.live v) = valHas v)
    (hval_iff : ∀ v, valHas v = true ↔ 1 ≤ valCnt v) :
    (Ω.locals.toList.map fun p => slotCnt p.2).sum +
      (Ω.anons.toList.map fun p => valCnt p.2).sum + absCnt ≤ 1 ↔
      (∀ x v, Ω.getLocal? x = some (.live v) → valCnt v ≤ 1) ∧
      (∀ u v, Ω.getAnon? u = some v → valCnt v ≤ 1) ∧
      (∀ x₁ x₂ v₁ v₂, x₁ ≠ x₂ → Ω.getLocal? x₁ = some (.live v₁) →
        Ω.getLocal? x₂ = some (.live v₂) → valHas v₁ = true → valHas v₂ = false) ∧
      (∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ → Ω.getAnon? u₁ = some v₁ →
        Ω.getAnon? u₂ = some v₂ → valHas v₁ = true → valHas v₂ = false) ∧
      (∀ x u v₁ v₂, Ω.getLocal? x = some (.live v₁) → Ω.getAnon? u = some v₂ →
        valHas v₁ = true → valHas v₂ = false) ∧
      absCnt ≤ 1 ∧
      ¬ ((∃ x v, Ω.getLocal? x = some (.live v) ∧ valHas v = true) ∧ 1 ≤ absCnt) ∧
      ¬ ((∃ u v, Ω.getAnon? u = some v ∧ valHas v = true) ∧ 1 ≤ absCnt) := by
  have hslot_iff : ∀ s, slotHas s = true ↔ 1 ≤ slotCnt s := fun s => by
    cases s with
    | dead ty => simp [(hdead0 ty).1, (hdead0 ty).2]
    | live v => rw [(hlive v).1, (hlive v).2]; exact hval_iff v
  have hloc_le := extTreeMap_sum_le_one_iff Ω.locals slotCnt slotHas hslot_iff
  have han_le := extTreeMap_sum_le_one_iff Ω.anons valCnt valHas hval_iff
  have hloc_pos := extTreeMap_sum_pos_iff Ω.locals slotCnt slotHas hslot_iff
  have han_pos := extTreeMap_sum_pos_iff Ω.anons valCnt valHas hval_iff
  have hloc_simp : ((∀ (k : LocalId) (b : LocalSlot), Ω.locals[k]? = some b → slotCnt b ≤ 1) ∧
      ∀ (k₁ k₂ : LocalId) (b₁ b₂ : LocalSlot), k₁ ≠ k₂ → Ω.locals[k₁]? = some b₁ → Ω.locals[k₂]? = some b₂ →
        slotHas b₁ = true → slotHas b₂ = false) ↔
      ((∀ x v, Ω.getLocal? x = some (.live v) → valCnt v ≤ 1) ∧
      ∀ x₁ x₂ v₁ v₂, x₁ ≠ x₂ → Ω.getLocal? x₁ = some (.live v₁) →
        Ω.getLocal? x₂ = some (.live v₂) → valHas v₁ = true → valHas v₂ = false) := by
    refine ⟨fun ⟨h1, h2⟩ => ⟨fun x v hx => (hlive v).1 ▸ h1 x (.live v) hx,
        fun x₁ x₂ v₁ v₂ hne hx₁ hx₂ hc => (hlive v₂).2 ▸ h2 x₁ x₂ (.live v₁) (.live v₂) hne hx₁ hx₂ ((hlive v₁).2.symm ▸ hc)⟩,
      fun ⟨h1, h2⟩ => ⟨fun k b hk => by cases b with | dead ty => simp [(hdead0 ty).1] | live v => rw [(hlive v).1]; exact h1 k v hk,
        fun k₁ k₂ b₁ b₂ hne hk₁ hk₂ hc => by
          cases b₁ with
          | dead ty => rw [(hdead0 ty).2] at hc; cases hc
          | live v₁ => cases b₂ with | dead ty => exact (hdead0 ty).2 | live v₂ => rw [(hlive v₂).2]; exact h2 k₁ k₂ v₁ v₂ hne hk₁ hk₂ ((hlive v₁).2 ▸ hc)⟩⟩
  have hloc_ex : (∃ k b, Ω.locals[k]? = some b ∧ slotHas b = true) ↔
      (∃ x v, Ω.getLocal? x = some (.live v) ∧ valHas v = true) :=
    ⟨fun ⟨k, b, hk, hc⟩ => match b with
      | .dead ty => by rw [(hdead0 ty).2] at hc; cases hc
      | .live v => ⟨k, v, hk, (hlive v).2 ▸ hc⟩,
     fun ⟨x, v, hx, hc⟩ => ⟨x, .live v, hx, (hlive v).2.symm ▸ hc⟩⟩
  have hloc_le' := hloc_le.trans hloc_simp; have hloc_pos' := hloc_ex.symm.trans hloc_pos
  have hreord : ((∀ x v, Ω.getLocal? x = some (.live v) → valCnt v ≤ 1) ∧
      (∀ u v, Ω.getAnon? u = some v → valCnt v ≤ 1) ∧
      (∀ x₁ x₂ v₁ v₂, x₁ ≠ x₂ → Ω.getLocal? x₁ = some (.live v₁) →
        Ω.getLocal? x₂ = some (.live v₂) → valHas v₁ = true → valHas v₂ = false) ∧
      (∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ → Ω.getAnon? u₁ = some v₁ →
        Ω.getAnon? u₂ = some v₂ → valHas v₁ = true → valHas v₂ = false) ∧
      (∀ x u v₁ v₂, Ω.getLocal? x = some (.live v₁) → Ω.getAnon? u = some v₂ →
        valHas v₁ = true → valHas v₂ = false) ∧
      absCnt ≤ 1 ∧ ¬ ((∃ x v, Ω.getLocal? x = some (.live v) ∧ valHas v = true) ∧ 1 ≤ absCnt) ∧
      ¬ ((∃ u v, Ω.getAnon? u = some v ∧ valHas v = true) ∧ 1 ≤ absCnt)) ↔
      (((∀ x v, Ω.getLocal? x = some (.live v) → valCnt v ≤ 1) ∧
        ∀ x₁ x₂ v₁ v₂, x₁ ≠ x₂ → Ω.getLocal? x₁ = some (.live v₁) →
          Ω.getLocal? x₂ = some (.live v₂) → valHas v₁ = true → valHas v₂ = false) ∧
       ((∀ u v, Ω.getAnon? u = some v → valCnt v ≤ 1) ∧
        ∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ → Ω.getAnon? u₁ = some v₁ →
          Ω.getAnon? u₂ = some v₂ → valHas v₁ = true → valHas v₂ = false) ∧
       (∀ x u v₁ v₂, Ω.getLocal? x = some (.live v₁) → Ω.getAnon? u = some v₂ →
         valHas v₁ = true → valHas v₂ = false) ∧
       absCnt ≤ 1 ∧ ¬ ((∃ x v, Ω.getLocal? x = some (.live v) ∧ valHas v = true) ∧ 1 ≤ absCnt) ∧
       ¬ ((∃ u v, Ω.getAnon? u = some v ∧ valHas v = true) ∧ 1 ≤ absCnt)) :=
    ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨⟨a, c⟩, ⟨b, d⟩, e, f, g, h⟩,
     fun ⟨⟨a, c⟩, ⟨b, d⟩, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩
  rw [hreord]
  simp only [SymState.getLocal?, SymState.getAnon?] at hloc_le' hloc_pos' ⊢
  rw [← hloc_le', ← han_le, hloc_pos', han_pos]
  constructor
  · intro hsum
    refine ⟨by omega, by omega, ?_, by omega, by rintro ⟨h1, h2⟩; omega, by rintro ⟨h1, h2⟩; omega⟩
    intro x u v₁ v₂ hx hu hc₁; cases hc₂ : valHas v₂ with
    | false => rfl
    | true => exfalso; have := hloc_pos'.mp ⟨x, v₁, hx, hc₁⟩; have := han_pos.mp ⟨u, v₂, hu, hc₂⟩; omega
  · rintro ⟨h1, h2, h3, h4, h5⟩
    by_cases hp1 : 1 ≤ (Ω.locals.toList.map fun p => slotCnt p.2).sum
    · obtain ⟨x, v₁, hx, hc₁⟩ := hloc_pos'.mpr hp1
      have hp2 : (Ω.anons.toList.map fun p => valCnt p.2).sum = 0 := Classical.byContradiction fun hnz => by
        obtain ⟨u, v₂, hu, hc₂⟩ := han_pos.mpr (Nat.pos_of_ne_zero hnz)
        have hf := h3 x u v₁ v₂ hx hu hc₁; rw [hf] at hc₂; cases hc₂
      have hp3 : absCnt = 0 := Classical.byContradiction fun hnz => h5.1 ⟨hp1, Nat.pos_of_ne_zero hnz⟩
      omega
    · by_cases hp2 : 1 ≤ (Ω.anons.toList.map fun p => valCnt p.2).sum
      · have hp3 : absCnt = 0 := Classical.byContradiction fun hnz => h5.2 ⟨hp2, Nat.pos_of_ne_zero hnz⟩
        omega
      · have := h4; omega

/-! ### 4.2 Value-Position Symbolic Identifier Uniqueness (`UniqueSym`) -/

/-- Value-position symbolic identifiers inside an `AbsProjEntry` (`.sym`/`.symB` inside
    `.borrowMut` and `.loanShr` payloads; projector entries `.projLoans`/`.projBorrows`/`.symProj`
    legitimately share `σ` with `.symB σ` or split across region masks and are excluded). -/
def valSymsInAbsEntry : AbsProjEntry → List SymId
  | .borrowMut _ v | .loanShr _ v => symsInVal v
  | _ => []

def valSymsInAbs (A : RegionAbs) : List SymId := A.entries.flatMap valSymsInAbsEntry

def AbsProjEntry.containsValSym (σ : SymId) : AbsProjEntry → Bool
  | .borrowMut _ v | .loanShr _ v => v.containsSym σ
  | _ => false

def RegionAbs.containsValSym (σ : SymId) (A : RegionAbs) : Bool := A.entries.any (·.containsValSym σ)

theorem mem_valSymsInAbsEntry_iff (σ : SymId) (e : AbsProjEntry) : σ ∈ valSymsInAbsEntry e ↔ e.containsValSym σ = true := by
  cases e with
  | borrowMut _ _ | loanShr _ _ => simp [valSymsInAbsEntry, AbsProjEntry.containsValSym, mem_symsInVal_iff]
  | _ => simp [valSymsInAbsEntry, AbsProjEntry.containsValSym]

theorem mem_valSymsInAbs_iff (σ : SymId) (A : RegionAbs) : σ ∈ valSymsInAbs A ↔ A.containsValSym σ = true := by
  simp only [valSymsInAbs, RegionAbs.containsValSym, List.mem_flatMap, List.any_eq_true, mem_valSymsInAbsEntry_iff]

theorem AbsProjEntry.containsSym_of_containsValSym {σ : SymId} {e : AbsProjEntry} (h : e.containsValSym σ = true) :
    e.containsSym σ = true := by cases e with | borrowMut _ _ | loanShr _ _ => exact h | _ => simp [AbsProjEntry.containsValSym] at h

theorem RegionAbs.containsSym_of_containsValSym {σ : SymId} {A : RegionAbs} (h : A.containsValSym σ = true) :
    A.containsSym σ = true := by
  obtain ⟨e, he, hce⟩ := List.any_eq_true.mp h; exact List.any_eq_true.mpr ⟨e, he, AbsProjEntry.containsSym_of_containsValSym hce⟩

namespace SymVal

def countSym (σ : SymId) : SymVal → Nat
  | .sym σ' _ | .symB σ' _ => if σ == σ' then 1 else 0
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.countSym σ
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    (fs.attach.map fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.countSym σ).sum
  | _ => 0
termination_by v => sizeOf v

theorem countSym_eq_count_symsInVal (σ : SymId) (v : SymVal) :
    v.countSym σ = (symsInVal v).count σ := by
  induction v using SymVal.ind with
  | sym σ' _ | symB σ' _ =>
    rw [countSym.eq_def, symsInVal, collectInVal.eq_def]
    simp only [List.count_cons, List.count_nil, Nat.zero_add]
    by_cases h : σ = σ' <;> simp [h, Ne.symm]
  | borrowMut _ _ ih => rw [countSym.eq_def]; dsimp only; simp [symsInVal, collectInVal_borrowMut, ih]
  | loanShr _ _ ih => rw [countSym.eq_def]; dsimp only; simp [symsInVal, collectInVal_loanShr, ih]
  | box _ ih => rw [countSym.eq_def]; dsimp only; simp [symsInVal, collectInVal_box, ih]
  | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
    rw [countSym.eq_def]; dsimp only
    simp only [symsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      count_flatMap_eq_sum, List.map_attach_eq_pmap, List.pmap_eq_map]
    exact congrArg List.sum (List.map_congr_left ih)
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
    rw [countSym.eq_def]; simp [symsInVal, collectInVal.eq_def]

theorem containsSym_iff_countSym_pos (σ : SymId) (v : SymVal) :
    v.containsSym σ = true ↔ 1 ≤ v.countSym σ := by
  rw [← mem_symsInVal_iff, countSym_eq_count_symsInVal, ← List.count_pos_iff]; omega

end SymVal

namespace LocalSlot

def countSym (σ : SymId) : LocalSlot → Nat | .dead _ => 0 | .live v => v.countSym σ

theorem countSym_eq_count_syms (σ : SymId) (s : LocalSlot) : s.countSym σ = s.syms.count σ := by
  cases s with | dead _ => rfl | live v => exact SymVal.countSym_eq_count_symsInVal σ v

end LocalSlot

namespace SymState

/-- All value-position symbolic identifiers (`.sym` and `.symB`) across `locals`, `anons`,
    and value payloads inside `abs` (excluding projector entries). -/
def allValSyms (Ω : SymState) : List SymId :=
  Ω.locals.toList.flatMap (fun (_, s) => s.syms) ++
  Ω.anons.toList.flatMap (fun (_, v) => symsInVal v) ++
  Ω.abs.flatMap valSymsInAbs

def containsValSym (Ω : SymState) (σ : SymId) : Prop :=
  (∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsSym σ = true) ∨
  (∃ u v, Ω.getAnon? u = some v ∧ v.containsSym σ = true) ∨
  (∃ A ∈ Ω.abs, A.containsValSym σ = true)

theorem containsValSym_imp_containsSym {Ω : SymState} {σ : SymId}
    (h : Ω.containsValSym σ) : Ω.containsSym σ :=
  h.elim Or.inl (fun h' => h'.elim (fun hu => Or.inr (Or.inl hu))
    (fun ⟨A, hA, hc⟩ => Or.inr (Or.inr ⟨A, hA, RegionAbs.containsSym_of_containsValSym hc⟩)))

theorem mem_allValSyms_iff_containsValSym (Ω : SymState) (σ : SymId) :
    σ ∈ Ω.allValSyms ↔ Ω.containsValSym σ := by
  simp only [allValSyms, containsValSym, List.mem_append, List.mem_flatMap,
    getLocal?_eq_some_iff_mem_toList, getAnon?_eq_some_iff_mem_toList]
  constructor
  · rintro ((⟨⟨x, s⟩, hmem, hl⟩ | ⟨⟨u, v⟩, hmem, hl⟩) | ⟨A, hA, hl⟩)
    · cases s with | dead _ => simp [LocalSlot.syms] at hl | live v => exact Or.inl ⟨x, v, hmem, (mem_symsInVal_iff σ v).mp hl⟩
    · exact Or.inr (Or.inl ⟨u, v, hmem, (mem_symsInVal_iff σ v).mp hl⟩)
    · exact Or.inr (Or.inr ⟨A, hA, (mem_valSymsInAbs_iff σ A).mp hl⟩)
  · rintro (⟨x, v, hmem, hc⟩ | ⟨u, v, hmem, hc⟩ | ⟨A, hA, hc⟩)
    · exact Or.inl (Or.inl ⟨(x, .live v), hmem, (mem_symsInVal_iff σ v).mpr hc⟩)
    · exact Or.inl (Or.inr ⟨(u, v), hmem, (mem_symsInVal_iff σ v).mpr hc⟩)
    · exact Or.inr ⟨A, hA, (mem_valSymsInAbs_iff σ A).mpr hc⟩

def absCountValSym (Ω : SymState) (σ : SymId) : Nat := (Ω.abs.map (fun A => (valSymsInAbs A).count σ)).sum

/-- At most one value-position occurrence of `σ` across `locals`, `anons`, and `abs`. -/
def AtMostOneValSym (Ω : SymState) (σ : SymId) : Prop :=
  (∀ x v, Ω.getLocal? x = some (.live v) → v.countSym σ ≤ 1) ∧
  (∀ u v, Ω.getAnon? u = some v → v.countSym σ ≤ 1) ∧
  (∀ x₁ x₂ v₁ v₂, x₁ ≠ x₂ → Ω.getLocal? x₁ = some (.live v₁) →
    Ω.getLocal? x₂ = some (.live v₂) → v₁.containsSym σ = true → v₂.containsSym σ = false) ∧
  (∀ u₁ u₂ v₁ v₂, u₁ ≠ u₂ → Ω.getAnon? u₁ = some v₁ →
    Ω.getAnon? u₂ = some v₂ → v₁.containsSym σ = true → v₂.containsSym σ = false) ∧
  (∀ x u v₁ v₂, Ω.getLocal? x = some (.live v₁) → Ω.getAnon? u = some v₂ →
    v₁.containsSym σ = true → v₂.containsSym σ = false) ∧
  Ω.absCountValSym σ ≤ 1 ∧
  ¬ ((∃ x v, Ω.getLocal? x = some (.live v) ∧ v.containsSym σ = true) ∧ 1 ≤ Ω.absCountValSym σ) ∧
  ¬ ((∃ u v, Ω.getAnon? u = some v ∧ v.containsSym σ = true) ∧ 1 ≤ Ω.absCountValSym σ)

/-- Every value-position symbolic identifier `σ` occurs at most once across `Ω` (`allValSyms.Nodup`). -/
def UniqueSym (Ω : SymState) : Prop := Ω.allValSyms.Nodup

theorem count_allValSyms_eq (Ω : SymState) (σ : SymId) :
    Ω.allValSyms.count σ =
      (Ω.locals.toList.flatMap (fun p => p.2.syms)).count σ +
      (Ω.anons.toList.flatMap (fun p => symsInVal p.2)).count σ +
      Ω.absCountValSym σ := by
  simp only [allValSyms, absCountValSym, List.count_append, count_flatMap_eq_sum]

theorem uniqueSym_iff_atMostOneValSym (Ω : SymState) :
    Ω.UniqueSym ↔ ∀ σ : SymId, Ω.AtMostOneValSym σ := by
  rw [UniqueSym, nodup_iff_count_le_one]
  refine forall_congr' fun σ => ?_
  rw [count_allValSyms_eq, count_flatMap_eq_sum, count_flatMap_eq_sum]
  have hA : (Ω.anons.toList.map fun p => (symsInVal p.2).count σ) =
      (Ω.anons.toList.map fun p => p.2.countSym σ) :=
    List.map_congr_left fun p _ => (SymVal.countSym_eq_count_symsInVal σ p.2).symm
  rw [hA]
  exact symState_sum_triple_le_one_iff Ω (fun s => s.syms.count σ) (LocalSlot.containsSym σ)
    (fun v => v.countSym σ) (SymVal.containsSym σ) (Ω.absCountValSym σ)
    (fun _ => ⟨rfl, rfl⟩)
    (fun v => ⟨by simp [LocalSlot.syms, SymVal.countSym_eq_count_symsInVal], rfl⟩)
    (fun v => SymVal.containsSym_iff_countSym_pos σ v)

/-! ### 4.3 Loan-Definition Uniqueness (`UniqueLoanDefs`), `UniqueBorrowMut`, `NoMixedLoans`, & `StaticLoansWF` -/

/-- All loan/shared-loan definitions across `locals`, `anons`, `staticLoans`, and `abs`. -/
def allLoanDefs (Ω : SymState) : List LLBC.Loan := Ω.allMutLoans ++ Ω.allShrLoans

/-- At most one `.loanMut ℓ` or `.loanShr ℓ` (including `staticLoans`) defines `ℓ` in `Ω`. -/
def AtMostOneLoanDef (Ω : SymState) (ℓ : LLBC.Loan) : Prop := Ω.allLoanDefs.count ℓ ≤ 1

/-- Every loan ID `ℓ` has at most one defining `.loanMut ℓ`, `.loanShr ℓ`, or `staticLoans[ℓ]?`
    across `Ω` (`Ω.allLoanDefs.Nodup`). -/
def UniqueLoanDefs (Ω : SymState) : Prop := Ω.allLoanDefs.Nodup

theorem uniqueLoanDefs_iff_atMostOneLoanDef (Ω : SymState) :
    Ω.UniqueLoanDefs ↔ ∀ ℓ : LLBC.Loan, Ω.AtMostOneLoanDef ℓ := nodup_iff_count_le_one Ω.allLoanDefs

theorem count_allLoanDefs_eq (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.allLoanDefs.count ℓ =
      (Ω.locals.toList.flatMap (fun p => p.2.mutLoans)).count ℓ +
      (Ω.anons.toList.flatMap (fun p => mutLoansInVal p.2)).count ℓ +
      (Ω.abs.flatMap mutLoansInAbs).count ℓ +
      ((Ω.locals.toList.flatMap (fun p => p.2.shrLoans)).count ℓ +
       (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ +
       (if (Ω.getStaticLoan? ℓ).isSome then 1 else 0) +
       (Ω.abs.flatMap shrLoansInAbs).count ℓ) := by
  have hstat : (Ω.staticLoans.toList.map Prod.fst).count ℓ =
      if (Ω.getStaticLoan? ℓ).isSome then 1 else 0 := by
    have hnd : (Ω.staticLoans.toList.map Prod.fst).Nodup := by
      have hm := extTreeMap_toList_pairwise_ne Ω.staticLoans; generalize Ω.staticLoans.toList = ps at hm
      induction ps with
      | nil => exact .nil
      | cons p ps ih =>
        rw [List.pairwise_cons] at hm; rw [List.map_cons, List.nodup_cons]
        exact ⟨fun h => by obtain ⟨q, hq, heq⟩ := List.mem_map.mp h; exact hm.1 q hq heq.symm, ih hm.2⟩
    cases hg : Ω.getStaticLoan? ℓ with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      apply List.count_eq_zero.mpr; intro hm; obtain ⟨⟨_, _⟩, hmem, rfl⟩ := List.mem_map.mp hm
      rw [← Ω.getStaticLoan?_eq_some_iff_mem_toList] at hmem; rw [hmem] at hg; cases hg
    | some ty =>
      simp only [Option.isSome_some, ↓reduceIte]
      have hmem : ℓ ∈ Ω.staticLoans.toList.map Prod.fst :=
        List.mem_map.mpr ⟨(ℓ, ty), (Ω.getStaticLoan?_eq_some_iff_mem_toList ℓ ty).mp hg, rfl⟩
      have hle := (nodup_iff_count_le_one _).mp hnd ℓ; have hpos := List.count_pos_iff.mpr hmem; omega
  simp only [allLoanDefs, allMutLoans, allShrLoans, List.count_append, hstat]

theorem UniqueLoanDefs.not_both_mut_shr {Ω : SymState} (h : Ω.UniqueLoanDefs) (ℓ : LLBC.Loan) :
    ¬ (Ω.containsLoanMut ℓ ∧ Ω.containsLoanShr ℓ) := by
  rintro ⟨hm, hs⟩
  rw [← mem_allMutLoans_iff_containsLoanMut] at hm
  rw [← mem_allShrLoans_iff_containsLoanShr] at hs
  rw [UniqueLoanDefs, allLoanDefs, List.nodup_append] at h
  exact h.2.2 ℓ hm ℓ hs rfl

/-- Every mutable borrow ID `ℓ` occurs at most once as `.borrowMut ℓ _` across `Ω`. -/
def UniqueBorrowMut (Ω : SymState) : Prop := ∀ ℓ : LLBC.Loan, Ω.AtMostOneBorrowMut ℓ

theorem count_allMutBorrows_eq (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.allMutBorrows.count ℓ =
      (Ω.locals.toList.flatMap (fun p => p.2.mutBorrows)).count ℓ +
      (Ω.anons.toList.flatMap (fun p => mutBorrowsInVal p.2)).count ℓ +
      (Ω.abs.flatMap mutBorrowsInAbs).count ℓ := by
  simp only [allMutBorrows, List.count_append]

private theorem count_mutBorrowsInVal_eq_countBorrowMut (ℓ : LLBC.Loan) (v : SymVal) :
    (mutBorrowsInVal v).count ℓ = v.countBorrowMut ℓ := by
  induction v using SymVal.ind with
  | borrowMut ℓ' _ ih =>
    rw [SymVal.countBorrowMut.eq_def]; dsimp only; rw [mutBorrowsInVal, collectInVal_borrowMut]
    simp only [List.count_append, List.count_cons, List.count_nil, ih]
    by_cases h : ℓ = ℓ' <;> simp [h, Ne.symm]
  | loanShr _ _ ih => rw [SymVal.countBorrowMut.eq_def]; dsimp only; simp [mutBorrowsInVal, collectInVal_loanShr, ih]
  | box _ ih => rw [SymVal.countBorrowMut.eq_def]; dsimp only; simp [mutBorrowsInVal, collectInVal_box, ih]
  | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
    rw [SymVal.countBorrowMut.eq_def]; dsimp only
    simp only [mutBorrowsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      count_flatMap_eq_sum, List.map_attach_eq_pmap, List.pmap_eq_map]
    exact congrArg List.sum (List.map_congr_left ih)
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
  | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    rw [SymVal.countBorrowMut.eq_def]; simp [mutBorrowsInVal, collectInVal.eq_def]

private theorem count_mutBorrowsInAbs_eq_countBorrowMut (ℓ : LLBC.Loan) (A : RegionAbs) :
    (mutBorrowsInAbs A).count ℓ = A.countBorrowMut ℓ := by
  simp only [mutBorrowsInAbs, RegionAbs.countBorrowMut, count_flatMap_eq_sum]
  congr 1; apply List.map_congr_left; intro e _
  cases e with
  | borrowMut ℓ' _ =>
    simp only [mutBorrowsInAbsEntry, AbsProjEntry.countBorrowMut,
      count_mutBorrowsInVal_eq_countBorrowMut, List.count_cons]
    by_cases h : ℓ = ℓ'
    · subst h; simp; omega
    · simp [h, Ne.symm h]
  | loanShr _ _ => simp [mutBorrowsInAbsEntry, AbsProjEntry.countBorrowMut, count_mutBorrowsInVal_eq_countBorrowMut]
  | _ => simp [mutBorrowsInAbsEntry, AbsProjEntry.countBorrowMut]

theorem absCountBorrowMut_eq_count_abs (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.absCountBorrowMut ℓ = (Ω.abs.flatMap mutBorrowsInAbs).count ℓ := by
  simp [absCountBorrowMut, count_flatMap_eq_sum, count_mutBorrowsInAbs_eq_countBorrowMut]

theorem uniqueBorrowMut_iff_nodup_allMutBorrows (Ω : SymState) :
    Ω.UniqueBorrowMut ↔ Ω.allMutBorrows.Nodup := by
  rw [UniqueBorrowMut, nodup_iff_count_le_one]
  refine forall_congr' fun ℓ => ?_
  rw [count_allMutBorrows_eq, count_flatMap_eq_sum, count_flatMap_eq_sum, ← absCountBorrowMut_eq_count_abs]
  have hA : (Ω.anons.toList.map fun p => (mutBorrowsInVal p.2).count ℓ) =
      (Ω.anons.toList.map fun p => p.2.countBorrowMut ℓ) :=
    List.map_congr_left fun p _ => count_mutBorrowsInVal_eq_countBorrowMut ℓ p.2
  rw [hA]
  have h := symState_sum_triple_le_one_iff Ω (fun s => s.mutBorrows.count ℓ) (LocalSlot.containsBorrowMut ℓ)
    (fun v => v.countBorrowMut ℓ) (SymVal.containsBorrowMut ℓ) (Ω.absCountBorrowMut ℓ)
    (fun _ => ⟨rfl, rfl⟩)
    (fun v => ⟨by simp [LocalSlot.mutBorrows, count_mutBorrowsInVal_eq_countBorrowMut], rfl⟩)
    (fun v => by rw [← mem_mutBorrowsInVal_iff, ← count_mutBorrowsInVal_eq_countBorrowMut, ← List.count_pos_iff]; exact Nat.succ_le_iff)
  simpa only [AtMostOneBorrowMut] using h.symm

/-- No shared loan `ℓ` is simultaneously a mutable loan or mutable borrow. -/
def NoMixedLoans (Ω : SymState) : Prop :=
  ∀ ℓ : LLBC.Loan, Ω.containsLoanShr ℓ → ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ

/-- Every static `'static` loan in `Ω.staticLoans` is disjoint from mutable loans,
    mutable borrows, and two-phase reserved borrows. -/
def StaticLoansWF (Ω : SymState) : Prop :=
  ∀ ℓ : LLBC.Loan, ∀ ty : SymTy, Ω.getStaticLoan? ℓ = some ty →
    ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ ∧ ¬ Ω.containsBorrowRes ℓ

end SymState

end UniquenessAndStaticWF

/-! ## Section 5: `PartialStateWF` Bundle, Hole Read/Write Decomposition, & Preservation -/

section PartialStateWFSection

/-- Foundational partial well-formedness bundle for `SymState`:
    - `localsWF`, `anonsWF`, `absWF`: structural well-formedness of slots, values, and abstractions
      (including `resBorrowsInAbs A = []`, no `.erased` in `A.regions`, no `.ignored` in env);
    - `allUniqueAbs`, `parentsWF`: distinct `AbsId`s and acyclic parent DAG;
    - `noMixedLoans`, `staticLoansWF`: shared/mutable & `'static` loan disjointness;
    - `uniqueSym`, `uniqueLoanDefs`, `uniqueBorrowMut`: linearity and uniqueness. -/
structure PartialStateWF (krate : Crate) (Ω : SymState) : Prop where
  localsWF        : ∀ x s, Ω.getLocal? x = some s → SlotWF krate s
  anonsWF         : ∀ u v, Ω.getAnon? u = some v → ValWF krate false v
  absWF           : ∀ A ∈ Ω.abs, AbsWF krate A
  allUniqueAbs    : Ω.AllUniqueAbs
  parentsWF       : Ω.ParentsWF
  noMixedLoans    : Ω.NoMixedLoans
  staticLoansWF   : Ω.StaticLoansWF
  uniqueSym       : Ω.UniqueSym
  uniqueLoanDefs  : Ω.UniqueLoanDefs
  uniqueBorrowMut : Ω.UniqueBorrowMut

namespace PartialStateWF

theorem empty (krate : Crate) : PartialStateWF krate SymState.empty where
  localsWF _ _ h := by simp at h
  anonsWF _ _ h := by simp at h
  absWF _ hA := nomatch hA
  allUniqueAbs := SymState.AllUniqueAbs.empty
  parentsWF := SymState.ParentsWF.empty
  noMixedLoans _ h := by rcases h with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | hst | ⟨_, hA, _⟩ <;> simp_all
  staticLoansWF _ _ h := by simp at h
  uniqueSym := by simp [SymState.UniqueSym, SymState.allValSyms, SymState.empty, extTreeMap_empty_toList]
  uniqueLoanDefs := by
    simp [SymState.UniqueLoanDefs, SymState.allLoanDefs, SymState.allMutLoans,
      SymState.allShrLoans, SymState.empty, extTreeMap_empty_toList]
  uniqueBorrowMut := by
    rw [SymState.uniqueBorrowMut_iff_nodup_allMutBorrows]
    simp [SymState.allMutBorrows, SymState.empty, extTreeMap_empty_toList]

theorem resBorrowsInAbs_eq_nil {krate : Crate} {Ω : SymState} (hwf : PartialStateWF krate Ω) {A : RegionAbs} (hA : A ∈ Ω.abs) : resBorrowsInAbs A = [] := (hwf.absWF A hA).resBorrowsInAbs_eq_nil
theorem noErasedRegionsInAbs {krate : Crate} {Ω : SymState} (hwf : PartialStateWF krate Ω) {A : RegionAbs} (hA : A ∈ Ω.abs) : A.regions.all (· != .erased) = true := (hwf.absWF A hA).noErasedRegions
theorem uniqueAbsAt {krate : Crate} {Ω : SymState} (hwf : PartialStateWF krate Ω) (aid : AbsId) : Ω.UniqueAbsAt aid := hwf.allUniqueAbs.uniqueAbsAt aid
theorem abs_eq_of_findAbs? {krate : Crate} {Ω : SymState} (hwf : PartialStateWF krate Ω) {aid : AbsId} {A B : RegionAbs} (hfind : Ω.findAbs? aid = some A) (hB : B ∈ Ω.abs) (hid : B.id = aid) : B = A := hwf.allUniqueAbs.eq_of_findAbs? hfind hB hid
theorem findAbs?_wf {krate : Crate} {Ω : SymState} (hwf : PartialStateWF krate Ω) {aid : AbsId} {A : RegionAbs} (hfind : Ω.findAbs? aid = some A) : AbsWF krate A := hwf.absWF A (List.mem_of_find?_eq_some hfind)
theorem staticLoan_disjoint {krate : Crate} {Ω : SymState} (hwf : PartialStateWF krate Ω) {ℓ : LLBC.Loan} {ty : SymTy} (hstat : Ω.getStaticLoan? ℓ = some ty) : ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ ∧ ¬ Ω.containsBorrowRes ℓ := hwf.staticLoansWF ℓ ty hstat
theorem atMostOneValSym {krate : Crate} {Ω : SymState} (hwf : PartialStateWF krate Ω) (σ : SymId) : Ω.AtMostOneValSym σ := (SymState.uniqueSym_iff_atMostOneValSym Ω).mp hwf.uniqueSym σ
theorem atMostOneLoanDef {krate : Crate} {Ω : SymState} (hwf : PartialStateWF krate Ω) (ℓ : LLBC.Loan) : Ω.AtMostOneLoanDef ℓ := (SymState.uniqueLoanDefs_iff_atMostOneLoanDef Ω).mp hwf.uniqueLoanDefs ℓ
theorem atMostOneBorrowMut {krate : Crate} {Ω : SymState} (hwf : PartialStateWF krate Ω) (ℓ : LLBC.Loan) : Ω.AtMostOneBorrowMut ℓ := hwf.uniqueBorrowMut ℓ
theorem not_both_mut_shr {krate : Crate} {Ω : SymState} (hwf : PartialStateWF krate Ω) (ℓ : LLBC.Loan) : ¬ (Ω.containsLoanMut ℓ ∧ Ω.containsLoanShr ℓ) := hwf.uniqueLoanDefs.not_both_mut_shr ℓ

end PartialStateWF

/-! ### 5.1 Shared Preservation Helpers & Hole Read/Write Decomposition -/

private theorem noMixedLoans_of_sub {Ω Ω' : SymState} {Ps Pm Pb : LLBC.Loan → Prop}
    (hnm : Ω.NoMixedLoans)
    (hsub : ∀ ℓ, (Ω'.containsLoanShr ℓ → Ω.containsLoanShr ℓ ∨ Ps ℓ) ∧
                 (Ω'.containsLoanMut ℓ → Ω.containsLoanMut ℓ ∨ Pm ℓ) ∧
                 (Ω'.containsBorrowMut ℓ → Ω.containsBorrowMut ℓ ∨ Pb ℓ))
    (hnewS : ∀ ℓ, Ps ℓ → ¬ Pm ℓ ∧ ¬ Pb ℓ ∧ ¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ)
    (hnewM : ∀ ℓ, Pm ℓ → ¬ Ω.containsLoanShr ℓ)
    (hnewB : ∀ ℓ, Pb ℓ → ¬ Ω.containsLoanShr ℓ) : Ω'.NoMixedLoans := by
  intro ℓ hls
  rcases (hsub ℓ).1 hls with hΩs | hps
  · have h := hnm ℓ hΩs
    exact ⟨fun hm => (hsub ℓ).2.1 hm |>.elim h.1 (fun hp => hnewM ℓ hp hΩs),
           fun hb => (hsub ℓ).2.2 hb |>.elim h.2 (fun hp => hnewB ℓ hp hΩs)⟩
  · have h := hnewS ℓ hps
    exact ⟨fun hm => (hsub ℓ).2.1 hm |>.elim h.2.2.1 h.1,
           fun hb => (hsub ℓ).2.2 hb |>.elim h.2.2.2 h.2.1⟩

private theorem staticLoansWF_of_sub {Ω Ω' : SymState} {Pr : LLBC.Loan → Prop}
    (hst : Ω.StaticLoansWF) (hnm' : Ω'.NoMixedLoans)
    (heq : ∀ ℓ, Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ)
    (hsubR : ∀ ℓ, Ω'.containsBorrowRes ℓ → Ω.containsBorrowRes ℓ ∨ Pr ℓ)
    (hnoR : ∀ ℓ ty, Ω.getStaticLoan? ℓ = some ty → ¬ Pr ℓ) : Ω'.StaticLoansWF := by
  intro ℓ ty hget; rw [heq] at hget; have hs0 := hst ℓ ty hget
  have hls : Ω'.containsLoanShr ℓ :=
    Or.inr (Or.inr (Or.inl (by change (Ω'.getStaticLoan? ℓ).isSome = true; rw [heq, hget]; rfl)))
  exact ⟨(hnm' ℓ hls).1, (hnm' ℓ hls).2, fun hr => (hsubR ℓ hr).elim hs0.2.2 (hnoR ℓ ty hget)⟩

private theorem uniqueSym_of_delta {Ω Ω' : SymState} (h : Ω.UniqueSym)
    (hδ : ∀ σ, Ω'.allValSyms.count σ ≤ Ω.allValSyms.count σ ∨
      (¬ Ω.containsValSym σ ∧ Ω'.allValSyms.count σ ≤ 1)) : Ω'.UniqueSym := by
  rw [SymState.UniqueSym, nodup_iff_count_le_one] at h ⊢
  exact fun σ => (hδ σ).elim (fun hle => Nat.le_trans hle (h σ)) And.right

private theorem uniqueLoanDefs_of_delta {Ω Ω' : SymState} (h : Ω.UniqueLoanDefs)
    (hδ : ∀ ℓ, Ω'.allLoanDefs.count ℓ ≤ Ω.allLoanDefs.count ℓ ∨
      (Ω.LoanFresh ℓ ∧ Ω'.allLoanDefs.count ℓ ≤ 1)) : Ω'.UniqueLoanDefs := by
  rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one] at h ⊢
  exact fun ℓ => (hδ ℓ).elim (fun hle => Nat.le_trans hle (h ℓ)) And.right

private theorem uniqueBorrowMut_of_delta {Ω Ω' : SymState} (h : Ω.UniqueBorrowMut)
    (hδ : ∀ ℓ, Ω'.allMutBorrows.count ℓ ≤ Ω.allMutBorrows.count ℓ ∨
      (¬ Ω.containsBorrowMut ℓ ∧ Ω'.allMutBorrows.count ℓ ≤ 1)) : Ω'.UniqueBorrowMut := by
  rw [SymState.uniqueBorrowMut_iff_nodup_allMutBorrows, nodup_iff_count_le_one] at h ⊢
  exact fun ℓ => (hδ ℓ).elim (fun hle => Nat.le_trans hle (h ℓ)) And.right

private theorem allLoanDefs_count_eq_zero_of_fresh {Ω : SymState} {ℓ : LLBC.Loan}
    (hf : Ω.LoanFresh ℓ) : Ω.allLoanDefs.count ℓ = 0 :=
  List.count_eq_zero.mpr fun hm => (List.mem_append.mp hm).elim
    (fun hm' => hf (SymState.containsLoan_of_containsLoanMut ((mem_allMutLoans_iff_containsLoanMut Ω ℓ).mp hm')))
    (fun hs' => hf (SymState.containsLoan_of_containsLoanShr ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp hs')))

theorem PartialStateWF_read?_hole {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) {h : SymHole} {v : SymVal}
    (hread : h.read? Ω = some v) : ValWF krate false v := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread
    cases hx : Ω.getLocal? x <;> simp only [hx] at hread <;> try contradiction
    rename_i slot; cases slot <;> simp only at hread <;> try contradiction
    exact ValWF_of_extract? (hwf.localsWF x _ hx) hread
  | anonHole u C =>
    simp only [SymHole.read?] at hread
    cases hu : Ω.getAnon? u <;> simp only [hu] at hread <;> try contradiction
    exact ValWF_of_extract? (hwf.anonsWF u _ hu) hread

theorem PartialStateWF_read?_loanTarget {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) {t : SymLoanTarget} {v : SymVal}
    (hread : t.read? Ω = some v) : ValWF krate (t.insideAbs) v (!t.insideAbs) := by
  cases t with
  | symHole h => exact PartialStateWF_read?_hole hwf hread
  | absHole aid idx C =>
    simp only [SymLoanTarget.read?] at hread
    cases hfa : Ω.findAbs? aid <;> simp only [hfa] at hread <;> try contradiction
    rename_i A; cases he : A.entries[idx]? <;> simp only [he] at hread <;> try contradiction
    rename_i e; simp only [Option.bind_eq_some_iff] at hread
    rcases hread with ⟨v_root, hv, hex⟩
    exact ValWF_of_extract? (((hwf.absWF A (List.mem_of_find?_eq_some hfa)).entriesWF e
      (List.mem_of_getElem? he)).valWF_of_loanVal? hv) hex

private theorem write?_root_replace {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω') :
    (∃ x v_root, h = .localHole x h.ctx ∧ Ω.getLocal? x = some (.live v_root) ∧
      v_root = h.ctx.plug v_old ∧ Ω' = Ω.setLocal x (.live (h.ctx.plug w))) ∨
    (∃ u v_root, h = .anonHole u h.ctx ∧ Ω.getAnon? u = some v_root ∧
      v_root = h.ctx.plug v_old ∧ Ω' = Ω.setAnon u (h.ctx.plug w)) := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread
    cases hx : Ω.getLocal? x <;> simp only [hx] at hread <;> try contradiction
    rename_i slot; cases slot <;> simp only at hread <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hread; simp only [SymHole.write?, hx] at hwrite
    split at hwrite <;> try contradiction
    injection hwrite with hEq; exact Or.inl ⟨x, _, rfl, hx, hread, hEq.symm⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hread
    cases hu : Ω.getAnon? u <;> simp only [hu] at hread <;> try contradiction
    rw [SymValCtx.extract?_eq_some_iff] at hread; simp only [SymHole.write?, hu] at hwrite
    split at hwrite <;> try contradiction
    injection hwrite with hEq; exact Or.inr ⟨u, _, rfl, hu, hread, hEq.symm⟩

private theorem write?_hole_env_sub {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hrc : (∃ x v_root, h = .localHole x h.ctx ∧ Ω.getLocal? x = some (.live v_root) ∧
              v_root = h.ctx.plug v_old ∧ Ω' = Ω.setLocal x (.live (h.ctx.plug w))) ∨
           (∃ u v_root, h = .anonHole u h.ctx ∧ Ω.getAnon? u = some v_root ∧
              v_root = h.ctx.plug v_old ∧ Ω' = Ω.setAnon u (h.ctx.plug w)))
    (P : SymVal → Bool) (f : SymVal → List Nat) (a : Nat)
    (hf : ∀ v, a ∈ f v ↔ P v = true)
    (hp_in : ∀ (C : SymValCtx) v, a ∈ f (C.plug v) → a ∈ f (C.plug v_old) ∨ a ∈ f v)
    (hp_mono : ∀ (C : SymValCtx), a ∈ f v_old → a ∈ f (C.plug v_old)) :
    ((∃ y v, Ω'.getLocal? y = some (.live v) ∧ P v = true) ∨
     (∃ u' v, Ω'.getAnon? u' = some v ∧ P v = true)) →
    ((∃ y v, Ω.getLocal? y = some (.live v) ∧ P v = true) ∨
     (∃ u' v, Ω.getAnon? u' = some v ∧ P v = true) ∨
     (P w = true ∧ P v_old = false)) := by
  have step : ((∃ y v, Ω'.getLocal? y = some (.live v) ∧ P v = true) ∨ (∃ u' v, Ω'.getAnon? u' = some v ∧ P v = true)) →
      ((∃ y v, Ω.getLocal? y = some (.live v) ∧ P v = true) ∨ (∃ u' v, Ω.getAnon? u' = some v ∧ P v = true) ∨ P w = true) := by
    rintro (⟨y, v, hy, hc⟩ | ⟨u', v, hu, hc⟩)
    · rcases hrc with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, _, rfl, rfl⟩
      · by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
          exact (hp_in h.ctx w ((hf _).mpr hc)).elim (fun ho => Or.inl ⟨y, _, hx, (hf _).mp ho⟩) (fun hw => Or.inr (Or.inr ((hf _).mp hw)))
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, v, hy, hc⟩
      · exact Or.inl ⟨y, v, hy, hc⟩
    · rcases hrc with ⟨x, _, _, _, rfl, rfl⟩ | ⟨u, _, _, hu', rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨u', v, hu, hc⟩)
      · by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu
          exact (hp_in h.ctx w ((hf _).mpr hc)).elim (fun ho => Or.inr (Or.inl ⟨u', _, hu', (hf _).mp ho⟩)) (fun hw => Or.inr (Or.inr ((hf _).mp hw)))
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu; exact Or.inr (Or.inl ⟨u', v, hu, hc⟩)
  intro hr; rcases step hr with h1 | h2 | hw
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · by_cases ho : P v_old = true
    · rcases hrc with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
      · exact Or.inl ⟨x, _, hx, (hf _).mp (hp_mono h.ctx ((hf _).mpr ho))⟩
      · exact Or.inr (Or.inl ⟨u, _, hu, (hf _).mp (hp_mono h.ctx ((hf _).mpr ho))⟩)
    · exact Or.inr (Or.inr ⟨hw, Bool.eq_false_iff.mpr ho⟩)

private theorem write?_hole_count_bal {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hrc : (∃ x v_root, h = .localHole x h.ctx ∧ Ω.getLocal? x = some (.live v_root) ∧
              v_root = h.ctx.plug v_old ∧ Ω' = Ω.setLocal x (.live (h.ctx.plug w))) ∨
           (∃ u v_root, h = .anonHole u h.ctx ∧ Ω.getAnon? u = some v_root ∧
              v_root = h.ctx.plug v_old ∧ Ω' = Ω.setAnon u (h.ctx.plug w)))
    (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat) (hlive : ∀ v, fs (.live v) = fv v)
    (hplug : ∀ (C : SymValCtx) v, (fv (C.plug v)).count a + (fv v_old).count a = (fv (C.plug v_old)).count a + (fv v).count a) :
    (Ω'.locals.toList.flatMap (fun p => fs p.2)).count a + (Ω'.anons.toList.flatMap (fun p => fv p.2)).count a + (fv v_old).count a =
    (Ω.locals.toList.flatMap (fun p => fs p.2)).count a + (Ω.anons.toList.flatMap (fun p => fv p.2)).count a + (fv w).count a := by
  rcases hrc with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
  · have hins := count_flatMap_extTreeMap_insert Ω.locals fs x (.live (h.ctx.plug w)) a
    simp only [SymState.setLocal, SymState.getLocal?] at hx hins ⊢
    rw [hx] at hins; dsimp only at hins; rw [hlive, hlive] at hins; have := hplug h.ctx w; omega
  · have hins := count_flatMap_extTreeMap_insert Ω.anons fv u (h.ctx.plug w) a
    simp only [SymState.setAnon, SymState.getAnon?] at hu hins ⊢
    rw [hu] at hins; dsimp only at hins; have := hplug h.ctx w; omega

/-- Preservation of `PartialStateWF` across an arbitrary `SymHole.write?`. -/
theorem PartialStateWF_write?_hole {krate : Crate} {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hwf : PartialStateWF krate Ω) (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω')
    (hw : ValWF krate false w) (hnoStack : h.ctx.endsInLoanShr = false ∨ w.isLoanShr = false)
    (hsyms : ∀ σ, (symsInVal w).count σ ≤ (symsInVal v_old).count σ ∨
      (¬ Ω.containsValSym σ ∧ (symsInVal w).count σ ≤ 1))
    (hmutLoans : ∀ ℓ, (mutLoansInVal w).count ℓ ≤ (mutLoansInVal v_old).count ℓ ∨
      (Ω.LoanFresh ℓ ∧ (mutLoansInVal w).count ℓ ≤ 1))
    (hshrLoans : ∀ ℓ, (shrLoansInVal w).count ℓ ≤ (shrLoansInVal v_old).count ℓ ∨
      (Ω.LoanFresh ℓ ∧ (shrLoansInVal w).count ℓ ≤ 1))
    (hmutBor : ∀ ℓ, (mutBorrowsInVal w).count ℓ ≤ (mutBorrowsInVal v_old).count ℓ ∨
      (¬ Ω.containsBorrowMut ℓ ∧ ¬ Ω.containsLoanShr ℓ ∧ (mutBorrowsInVal w).count ℓ ≤ 1))
    (hnoMix : ∀ ℓ, w.containsLoanShr ℓ = true →
      w.containsLoanMut ℓ = false ∧ w.containsBorrowMut ℓ = false ∧
      (v_old.containsLoanShr ℓ = true ∨ (¬ Ω.containsLoanMut ℓ ∧ ¬ Ω.containsBorrowMut ℓ)))
    (hnoMixMut : ∀ ℓ, (w.containsLoanMut ℓ = true ∨ w.containsBorrowMut ℓ = true) →
      v_old.containsLoanMut ℓ = true ∨ v_old.containsBorrowMut ℓ = true ∨ ¬ Ω.containsLoanShr ℓ)
    (hresStat : ∀ ℓ, w.containsBorrowRes ℓ = true → (Ω.getStaticLoan? ℓ).isNone = true) :
    PartialStateWF krate Ω' := by
  have hrc := write?_root_replace hread hwrite
  have hold_env : ∀ (P : SymVal → Bool) (f : SymVal → List Nat) (a : Nat),
      (∀ v, a ∈ f v ↔ P v = true) → (∀ (C : SymValCtx), a ∈ f v_old → a ∈ f (C.plug v_old)) → P v_old = true →
      (∃ y v, Ω.getLocal? y = some (.live v) ∧ P v = true) ∨
      (∃ u' v, Ω.getAnon? u' = some v ∧ P v = true) := by
    intro P f a hf hmono ho
    rcases hrc with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, (hf _).mp (hmono h.ctx ((hf _).mpr ho))⟩
    · exact Or.inr ⟨u, _, hu, (hf _).mp (hmono h.ctx ((hf _).mpr ho))⟩
  have hcontains_sub : ∀ ℓ,
      (Ω'.containsLoanShr ℓ → Ω.containsLoanShr ℓ ∨ (w.containsLoanShr ℓ = true ∧ v_old.containsLoanShr ℓ = false)) ∧
      (Ω'.containsLoanMut ℓ → Ω.containsLoanMut ℓ ∨ (w.containsLoanMut ℓ = true ∧ v_old.containsLoanMut ℓ = false)) ∧
      (Ω'.containsBorrowMut ℓ → Ω.containsBorrowMut ℓ ∨ (w.containsBorrowMut ℓ = true ∧ v_old.containsBorrowMut ℓ = false)) ∧
      (Ω'.containsBorrowRes ℓ → Ω.containsBorrowRes ℓ ∨ w.containsBorrowRes ℓ = true) := by
    intro ℓ; refine ⟨?_, ?_, ?_, ?_⟩
    · have hs := write?_hole_env_sub hrc _ shrLoansInVal ℓ (mem_shrLoansInVal_iff ℓ)
        (fun C v hm => by rw [mem_shrLoansInVal_plug] at hm ⊢; exact hm.imp Or.inl id) (fun C h => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr h))
      rintro (h1 | h2 | h3 | ⟨A, hA, hAc⟩)
      · exact (hs (Or.inl h1)).elim (fun a => Or.inl (Or.inl a)) (fun b => b.elim (fun a => Or.inl (Or.inr (Or.inl a))) Or.inr)
      · exact (hs (Or.inr h2)).elim (fun a => Or.inl (Or.inl a)) (fun b => b.elim (fun a => Or.inl (Or.inr (Or.inl a))) Or.inr)
      · rw [SymState.getStaticLoan?, SymHole.write?_staticLoans_eq hwrite] at h3; exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
      · rw [SymHole.write?_abs_eq hwrite] at hA; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨A, hA, hAc⟩)))
    · have hm := write?_hole_env_sub hrc _ mutLoansInVal ℓ (mem_mutLoansInVal_iff ℓ)
        (fun C v hx => by rw [mem_mutLoansInVal_plug] at hx ⊢; exact hx.imp Or.inl id) (fun C h => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr h))
      rintro (h1 | h2 | ⟨A, hA, hAc⟩)
      · exact (hm (Or.inl h1)).elim (fun a => Or.inl (Or.inl a)) (fun b => b.elim (fun a => Or.inl (Or.inr (Or.inl a))) Or.inr)
      · exact (hm (Or.inr h2)).elim (fun a => Or.inl (Or.inl a)) (fun b => b.elim (fun a => Or.inl (Or.inr (Or.inl a))) Or.inr)
      · rw [SymHole.write?_abs_eq hwrite] at hA; exact Or.inl (Or.inr (Or.inr ⟨A, hA, hAc⟩))
    · have hb := write?_hole_env_sub hrc _ mutBorrowsInVal ℓ (mem_mutBorrowsInVal_iff ℓ)
        (fun C v hx => by rw [mem_mutBorrowsInVal_plug] at hx ⊢; exact hx.imp Or.inl id) (fun C h => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr h))
      rintro (h1 | h2 | ⟨A, hA, hAc⟩)
      · exact (hb (Or.inl h1)).elim (fun a => Or.inl (Or.inl a)) (fun b => b.elim (fun a => Or.inl (Or.inr (Or.inl a))) Or.inr)
      · exact (hb (Or.inr h2)).elim (fun a => Or.inl (Or.inl a)) (fun b => b.elim (fun a => Or.inl (Or.inr (Or.inl a))) Or.inr)
      · rw [SymHole.write?_abs_eq hwrite] at hA; exact Or.inl (Or.inr (Or.inr ⟨A, hA, hAc⟩))
    · have hr := write?_hole_env_sub hrc _ resBorrowsInVal ℓ (mem_resBorrowsInVal_iff ℓ)
        (fun C v hx => by rw [mem_resBorrowsInVal_plug] at hx ⊢; exact hx.imp Or.inl id) (fun C h => (mem_resBorrowsInVal_plug _ _ _).mpr (Or.inr h))
      intro h'; exact (hr h').elim (fun a => Or.inl (Or.inl a)) (fun b => b.elim (fun a => Or.inl (Or.inr a)) (fun ⟨hw', _⟩ => Or.inr hw'))
  have hnoMix' : Ω'.NoMixedLoans := by
    refine noMixedLoans_of_sub hwf.noMixedLoans (fun ℓ => ⟨(hcontains_sub ℓ).1, (hcontains_sub ℓ).2.1, (hcontains_sub ℓ).2.2.1⟩) ?_ ?_ ?_
    · rintro ℓ ⟨hws, hns⟩; obtain ⟨hwm, hwb, hor⟩ := hnoMix ℓ hws
      rcases hor with ho | ⟨hnm, hnb⟩
      · exact absurd ho (by simp [hns])
      · exact ⟨fun ⟨hm, _⟩ => absurd hm (by simp [hwm]), fun ⟨hb, _⟩ => absurd hb (by simp [hwb]), hnm, hnb⟩
    · rintro ℓ ⟨hwm, hno⟩ hΩs
      rcases hnoMixMut ℓ (Or.inl hwm) with ho | ho | hn
      · rw [ho] at hno; cases hno
      · exact (hwf.noMixedLoans ℓ hΩs).2 ((hold_env _ mutBorrowsInVal ℓ (mem_mutBorrowsInVal_iff ℓ)
          (fun C h => (mem_mutBorrowsInVal_plug _ _ _).mpr (Or.inr h)) ho).elim Or.inl (fun h => Or.inr (Or.inl h)))
      · exact hn hΩs
    · rintro ℓ ⟨hwb, hno⟩ hΩs
      rcases hnoMixMut ℓ (Or.inr hwb) with ho | ho | hn
      · exact (hwf.noMixedLoans ℓ hΩs).1 ((hold_env _ mutLoansInVal ℓ (mem_mutLoansInVal_iff ℓ)
          (fun C h => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr h)) ho).elim Or.inl (fun h => Or.inr (Or.inl h)))
      · rw [ho] at hno; cases hno
      · exact hn hΩs
  refine
    { localsWF := fun y s hy => ?_
      anonsWF := fun u' v hu => ?_
      absWF := fun A hA => by rw [SymHole.write?_abs_eq hwrite] at hA; exact hwf.absWF A hA
      allUniqueAbs := hwf.allUniqueAbs.of_abs_map_id_eq (by rw [SymHole.write?_abs_eq hwrite])
      parentsWF := hwf.parentsWF.of_abs_eq (SymHole.write?_abs_eq hwrite)
      noMixedLoans := hnoMix'
      staticLoansWF := staticLoansWF_of_sub hwf.staticLoansWF hnoMix'
        (fun ℓ => by simp [SymState.getStaticLoan?, SymHole.write?_staticLoans_eq hwrite])
        (fun ℓ => (hcontains_sub ℓ).2.2.2)
        (fun ℓ ty hst hr => by have := hresStat ℓ hr; rw [hst] at this; cases this)
      uniqueSym := uniqueSym_of_delta hwf.uniqueSym fun σ => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have habs : Ω'.absCountValSym σ = Ω.absCountValSym σ := by
          simp [SymState.absCountValSym, SymHole.write?_abs_eq hwrite]
        rw [habs]
        have hbal := write?_hole_count_bal hrc LocalSlot.syms symsInVal σ (fun _ => rfl)
          (fun C v => by have h1 := count_symsInVal_plug C v σ; have h2 := count_symsInVal_plug C v_old σ; omega)
        rcases hsyms σ with hle | ⟨hnf, hle1⟩
        · left; omega
        · right; refine ⟨hnf, ?_⟩
          have hz : Ω.allValSyms.count σ = 0 := List.count_eq_zero.mpr (mt (Ω.mem_allValSyms_iff_containsValSym σ).mp hnf)
          rw [SymState.count_allValSyms_eq] at hz; omega
      uniqueLoanDefs := uniqueLoanDefs_of_delta hwf.uniqueLoanDefs fun ℓ => by
        rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq,
          show Ω'.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ from by simp [SymState.getStaticLoan?, SymHole.write?_staticLoans_eq hwrite],
          SymHole.write?_abs_eq hwrite]
        have hbalM := write?_hole_count_bal hrc LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
          (fun C v => by have h1 := (mutLoansInVal_plug_perm C v).count_eq ℓ; have h2 := (mutLoansInVal_plug_perm C v_old).count_eq ℓ
                         rw [List.count_append] at h1 h2; omega)
        have hbalS := write?_hole_count_bal hrc LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
          (fun C v => by have h1 := (shrLoansInVal_plug_perm C v).count_eq ℓ; have h2 := (shrLoansInVal_plug_perm C v_old).count_eq ℓ
                         rw [List.count_append] at h1 h2; omega)
        have hfresh_zero_mv : Ω.LoanFresh ℓ → Ω.allLoanDefs.count ℓ = 0 ∧ (mutLoansInVal v_old).count ℓ = 0 ∧ (shrLoansInVal v_old).count ℓ = 0 :=
          fun hf => ⟨allLoanDefs_count_eq_zero_of_fresh hf,
            List.count_eq_zero.mpr fun hm => hf (SymState.containsLoan_of_containsLoanMut
              ((hold_env _ mutLoansInVal ℓ (mem_mutLoansInVal_iff ℓ) (fun C h => (mem_mutLoansInVal_plug _ _ _).mpr (Or.inr h)) ((mem_mutLoansInVal_iff ℓ _).mp hm)).elim Or.inl (fun h => Or.inr (Or.inl h)))),
            List.count_eq_zero.mpr fun hs => hf (SymState.containsLoan_of_containsLoanShr
              ((hold_env _ shrLoansInVal ℓ (mem_shrLoansInVal_iff ℓ) (fun C h => (mem_shrLoansInVal_plug _ _ _).mpr (Or.inr h)) ((mem_shrLoansInVal_iff ℓ _).mp hs)).elim Or.inl (fun h => Or.inr (Or.inl h))))⟩
        rcases hmutLoans ℓ with hm1 | ⟨hf1, hm2⟩ <;> rcases hshrLoans ℓ with hs1 | ⟨hf2, hs2⟩
        · left; omega
        · right; obtain ⟨hz, hmv, _⟩ := hfresh_zero_mv hf2; rw [SymState.count_allLoanDefs_eq] at hz; exact ⟨hf2, by omega⟩
        · right; obtain ⟨hz, _, hsv⟩ := hfresh_zero_mv hf1; rw [SymState.count_allLoanDefs_eq] at hz; exact ⟨hf1, by omega⟩
        · right; obtain ⟨hz, hmv, hsv⟩ := hfresh_zero_mv hf1; rw [SymState.count_allLoanDefs_eq] at hz
          by_cases hws : w.containsLoanShr ℓ = true
          · have hwm : (mutLoansInVal w).count ℓ = 0 := List.count_eq_zero.mpr (by rw [mem_mutLoansInVal_iff, (hnoMix ℓ hws).1]; simp)
            exact ⟨hf1, by omega⟩
          · have hws0 : (shrLoansInVal w).count ℓ = 0 := List.count_eq_zero.mpr (by rw [mem_shrLoansInVal_iff]; exact hws)
            exact ⟨hf1, by omega⟩
      uniqueBorrowMut := uniqueBorrowMut_of_delta hwf.uniqueBorrowMut fun ℓ => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, SymHole.write?_abs_eq hwrite]
        have hbal := write?_hole_count_bal hrc LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
          (fun C v => by have h1 := count_mutBorrowsInVal_plug C v ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; omega)
        rcases hmutBor ℓ with hle | ⟨hnb, _, hle1⟩
        · left; omega
        · right; refine ⟨hnb, ?_⟩
          have hz : Ω.allMutBorrows.count ℓ = 0 := List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω ℓ).mp hnb)
          rw [SymState.count_allMutBorrows_eq] at hz; omega }
  · rcases hrc with ⟨x, _, _, hx, rfl, rfl⟩ | ⟨u, _, _, _, rfl, rfl⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy; exact ValWF_plug (hwf.localsWF y _ hx) hw hnoStack
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact hwf.localsWF y s hy
    · exact hwf.localsWF y s hy
  · rcases hrc with ⟨x, _, _, _, rfl, rfl⟩ | ⟨u, _, _, hu, rfl, rfl⟩
    · exact hwf.anonsWF u' v hu
    · by_cases huu : u' = u
      · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu; subst hu; exact ValWF_plug (hwf.anonsWF u' _ hu) hw hnoStack
      · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu; exact hwf.anonsWF u' v hu

/-! ### 5.2 Preservation Across `setLocal`, `storageLive`, `allocAnon`, `killLocal`, `storageDead`, & `pushAbs` -/

private theorem uniqueLoanDefs_add_fresh_delta {Ω : SymState}
    (dm ds : List LLBC.Loan) (ℓ : LLBC.Loan)
    (hf : ∀ ℓ', ℓ' ∈ dm ++ ds → Ω.LoanFresh ℓ')
    (hdm : dm.Nodup) (hds : ds.Nodup) (hdisj : ∀ ℓ', ℓ' ∈ dm → ℓ' ∉ ds) :
    ((Ω.locals.toList.flatMap (fun p => p.2.mutLoans)).count ℓ +
      (Ω.anons.toList.flatMap (fun p => mutLoansInVal p.2)).count ℓ +
      (Ω.abs.flatMap mutLoansInAbs).count ℓ + dm.count ℓ) +
    ((Ω.locals.toList.flatMap (fun p => p.2.shrLoans)).count ℓ +
      (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ +
      (if (Ω.getStaticLoan? ℓ).isSome then 1 else 0) +
      (Ω.abs.flatMap shrLoansInAbs).count ℓ + ds.count ℓ) ≤ Ω.allLoanDefs.count ℓ ∨
    (Ω.LoanFresh ℓ ∧
      ((Ω.locals.toList.flatMap (fun p => p.2.mutLoans)).count ℓ +
        (Ω.anons.toList.flatMap (fun p => mutLoansInVal p.2)).count ℓ +
        (Ω.abs.flatMap mutLoansInAbs).count ℓ + dm.count ℓ) +
      ((Ω.locals.toList.flatMap (fun p => p.2.shrLoans)).count ℓ +
        (Ω.anons.toList.flatMap (fun p => shrLoansInVal p.2)).count ℓ +
        (if (Ω.getStaticLoan? ℓ).isSome then 1 else 0) +
        (Ω.abs.flatMap shrLoansInAbs).count ℓ + ds.count ℓ) ≤ 1) := by
  rw [SymState.count_allLoanDefs_eq] at *
  by_cases hm : ℓ ∈ dm
  · right; have hfr := hf ℓ (List.mem_append_left _ hm); refine ⟨hfr, ?_⟩
    have hz := allLoanDefs_count_eq_zero_of_fresh hfr; rw [SymState.count_allLoanDefs_eq] at hz
    have hcs0 := List.count_eq_zero.mpr (hdisj ℓ hm); have hcm1 := (nodup_iff_count_le_one _).mp hdm ℓ; omega
  · have hcm0 := List.count_eq_zero.mpr hm
    by_cases hs' : ℓ ∈ ds
    · right; have hfr := hf ℓ (List.mem_append_right _ hs'); refine ⟨hfr, ?_⟩
      have hz := allLoanDefs_count_eq_zero_of_fresh hfr; rw [SymState.count_allLoanDefs_eq] at hz
      have hcs1 := (nodup_iff_count_le_one _).mp hds ℓ; omega
    · left; have hcs0 := List.count_eq_zero.mpr hs'; omega

private theorem setLocal_count_empty_old {Ω : SymState} {x : LocalId} {s : LocalSlot}
    (f : LocalSlot → List Nat) (a : Nat) (h0 : ∀ s₀, Ω.getLocal? x = some s₀ → f s₀ = []) :
    ((Ω.setLocal x s).locals.toList.flatMap (fun p => f p.2)).count a =
    (Ω.locals.toList.flatMap (fun p => f p.2)).count a + (f s).count a := by
  have hins := count_flatMap_extTreeMap_insert Ω.locals f x s a
  change ((Ω.locals.insert x s).toList.flatMap (fun p => f p.2)).count a = _
  cases hx : Ω.locals[x]? with
  | none => simp [hx] at hins; omega
  | some s₀ => simp [hx, h0 s₀ hx] at hins; omega

theorem PartialStateWF.setLocal_of_empty_old {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) {x : LocalId} {s : LocalSlot}
    (hsWF : SlotWF krate s)
    (hold : ∀ s_old, Ω.getLocal? x = some s_old →
      s_old.syms = [] ∧ s_old.mutLoans = [] ∧ s_old.shrLoans = [] ∧ s_old.mutBorrows = [])
    (hsyms : ∀ σ ∈ s.syms, ¬ Ω.containsValSym σ) (hsymNodup : s.syms.Nodup)
    (hloans : ∀ ℓ ∈ s.loans, Ω.LoanFresh ℓ)
    (hloanMutNodup : s.mutLoans.Nodup) (hloanShrNodup : s.shrLoans.Nodup)
    (hloanDisj : ∀ ℓ ∈ s.mutLoans, ℓ ∉ s.shrLoans)
    (hborMutNodup : s.mutBorrows.Nodup)
    (hborMut : ∀ ℓ ∈ s.mutBorrows, ¬ Ω.containsBorrowMut ℓ ∧ ¬ Ω.containsLoanShr ℓ)
    (hmix : ∀ ℓ ∈ s.shrLoans, ℓ ∉ s.mutBorrows)
    (hresStat : ∀ ℓ ty, Ω.getStaticLoan? ℓ = some ty → s.containsBorrowRes ℓ = false) :
    PartialStateWF krate (Ω.setLocal x s) := by
  have hloc_sub : ∀ {P : SymVal → Bool},
      (∃ y v, (Ω.setLocal x s).getLocal? y = some (.live v) ∧ P v = true) →
      (∃ y v, Ω.getLocal? y = some (.live v) ∧ P v = true) ∨ (∃ v, s = .live v ∧ P v = true) := by
    intro P ⟨y, v, hy, hc⟩; by_cases hyx : y = x
    · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy; exact Or.inr ⟨v, rfl, hc⟩
    · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, v, hy, hc⟩
  have hnoMix' : (Ω.setLocal x s).NoMixedLoans := by
    refine noMixedLoans_of_sub (Ps := fun ℓ => ℓ ∈ s.shrLoans) (Pm := fun ℓ => ℓ ∈ s.mutLoans)
      (Pb := fun ℓ => ℓ ∈ s.mutBorrows) hwf.noMixedLoans (fun ℓ => ⟨?_, ?_, ?_⟩) ?_ ?_ (fun ℓ hb => (hborMut ℓ hb).2)
    · rintro (h1 | h2 | h3 | h4)
      · exact (hloc_sub h1).imp Or.inl (fun ⟨v, heq, hc⟩ => by subst heq; exact (mem_shrLoansInVal_iff ℓ v).mpr hc)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h4)))
    · rintro (h1 | h2 | h3)
      · exact (hloc_sub h1).imp Or.inl (fun ⟨v, heq, hc⟩ => by subst heq; exact (mem_mutLoansInVal_iff ℓ v).mpr hc)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inl (Or.inr (Or.inr h3))
    · rintro (h1 | h2 | h3)
      · exact (hloc_sub h1).imp Or.inl (fun ⟨v, heq, hc⟩ => by subst heq; exact (mem_mutBorrowsInVal_iff ℓ v).mpr hc)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inl (Or.inr (Or.inr h3))
    · intro ℓ hs_m
      have hfl : ℓ ∈ s.loans := by cases s with | dead _ => cases hs_m | live v => exact (mem_loansInVal_iff ℓ v).mpr (SymVal.containsLoan_of_containsLoanShr ((mem_shrLoansInVal_iff ℓ v).mp hs_m))
      exact ⟨fun hm => hloanDisj ℓ hm hs_m, hmix ℓ hs_m, (hloans ℓ hfl).not_containsLoanMut, (hloans ℓ hfl).not_containsBorrowMut⟩
    · intro ℓ hm hΩs
      have hfl : ℓ ∈ s.loans := by cases s with | dead _ => cases hm | live v => exact (mem_loansInVal_iff ℓ v).mpr (SymVal.containsLoan_of_containsLoanMut ((mem_mutLoansInVal_iff ℓ v).mp hm))
      exact hloans ℓ hfl (SymState.containsLoan_of_containsLoanShr hΩs)
  refine
    { localsWF := fun y s' hy => by
        by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy; exact hsWF
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact hwf.localsWF y s' hy
      anonsWF := hwf.anonsWF
      absWF := hwf.absWF
      allUniqueAbs := hwf.allUniqueAbs
      parentsWF := hwf.parentsWF.of_abs_eq rfl
      noMixedLoans := hnoMix'
      staticLoansWF := staticLoansWF_of_sub (Pr := fun ℓ => s.containsBorrowRes ℓ = true)
        hwf.staticLoansWF hnoMix' (fun _ => rfl)
        (fun ℓ h => by rcases h with h1 | h2; exact (hloc_sub h1).imp Or.inl (fun ⟨v, heq, hc⟩ => by subst heq; exact hc); exact Or.inl (Or.inr h2))
        (fun ℓ ty hst hc => by rw [hresStat ℓ ty hst] at hc; cases hc)
      uniqueSym := uniqueSym_of_delta hwf.uniqueSym fun σ => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have hloc := setLocal_count_empty_old (Ω := Ω) (x := x) (s := s) LocalSlot.syms σ (fun s₀ hx => (hold s₀ hx).1)
        have han : (Ω.setLocal x s).anons = Ω.anons := rfl
        have hc : (Ω.setLocal x s).absCountValSym σ = Ω.absCountValSym σ := rfl
        rw [hloc, han, hc]
        by_cases hm : σ ∈ s.syms
        · right; refine ⟨hsyms σ hm, ?_⟩
          have hz : Ω.allValSyms.count σ = 0 := List.count_eq_zero.mpr (mt (Ω.mem_allValSyms_iff_containsValSym σ).mp (hsyms σ hm))
          rw [SymState.count_allValSyms_eq] at hz; have hc1 := (nodup_iff_count_le_one _).mp hsymNodup σ; omega
        · left; have hc0 : s.syms.count σ = 0 := List.count_eq_zero.mpr hm; omega
      uniqueLoanDefs := uniqueLoanDefs_of_delta hwf.uniqueLoanDefs fun ℓ => by
        rw [SymState.count_allLoanDefs_eq]
        have hlocM := setLocal_count_empty_old (Ω := Ω) (x := x) (s := s) LocalSlot.mutLoans ℓ (fun s₀ hx => (hold s₀ hx).2.1)
        have hlocS := setLocal_count_empty_old (Ω := Ω) (x := x) (s := s) LocalSlot.shrLoans ℓ (fun s₀ hx => (hold s₀ hx).2.2.1)
        have han : (Ω.setLocal x s).anons = Ω.anons := rfl
        have habs : (Ω.setLocal x s).abs = Ω.abs := rfl
        have hst : (Ω.setLocal x s).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
        rw [hlocM, hlocS, han, habs, hst]
        have hd := uniqueLoanDefs_add_fresh_delta (Ω := Ω) s.mutLoans s.shrLoans ℓ
          (fun ℓ' h' => hloans ℓ' (by
            cases s with
            | dead _ => cases h'
            | live v =>
              exact (mem_loansInVal_iff ℓ' v).mpr ((List.mem_append.mp h').elim
                (fun hm => SymVal.containsLoan_of_containsLoanMut ((mem_mutLoansInVal_iff ℓ' v).mp hm))
                (fun hs => SymVal.containsLoan_of_containsLoanShr ((mem_shrLoansInVal_iff ℓ' v).mp hs)))))
          hloanMutNodup hloanShrNodup hloanDisj
        rcases hd with hle | ⟨hfr, hle1⟩
        · left; omega
        · right; exact ⟨hfr, by omega⟩
      uniqueBorrowMut := uniqueBorrowMut_of_delta hwf.uniqueBorrowMut fun ℓ => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have hloc := setLocal_count_empty_old (Ω := Ω) (x := x) (s := s) LocalSlot.mutBorrows ℓ (fun s₀ hx => (hold s₀ hx).2.2.2)
        have han : (Ω.setLocal x s).anons = Ω.anons := rfl
        have habs : (Ω.setLocal x s).abs = Ω.abs := rfl
        rw [hloc, han, habs]
        by_cases hm : ℓ ∈ s.mutBorrows
        · right; refine ⟨(hborMut ℓ hm).1, ?_⟩
          have hz : Ω.allMutBorrows.count ℓ = 0 := List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω ℓ).mp (hborMut ℓ hm).1)
          rw [SymState.count_allMutBorrows_eq] at hz; have hc1 := (nodup_iff_count_le_one _).mp hborMutNodup ℓ; omega
        · left; have hc0 := List.count_eq_zero.mpr hm; omega }

theorem PartialStateWF.storageLive {krate : Crate} {Ω : SymState} (hwf : PartialStateWF krate Ω) (x : LocalId) (ty : SymTy)
    (hold : ∀ s₀, Ω.getLocal? x = some s₀ → s₀.syms = [] ∧ s₀.mutLoans = [] ∧ s₀.shrLoans = [] ∧ s₀.mutBorrows = []) :
    PartialStateWF krate (Ω.storageLive x ty) :=
  hwf.setLocal_of_empty_old (ValWF.bot ty) hold
    (fun _ h => by simp [LocalSlot.syms, symsInVal, collectInVal.eq_def] at h) (by simp [LocalSlot.syms, symsInVal, collectInVal.eq_def])
    (fun _ h => by simp [LocalSlot.loans, loansInVal, collectInVal.eq_def] at h) (by simp [LocalSlot.mutLoans, mutLoansInVal, collectInVal.eq_def])
    (by simp [LocalSlot.shrLoans, shrLoansInVal, collectInVal.eq_def]) (fun _ h => by simp [LocalSlot.mutLoans, mutLoansInVal, collectInVal.eq_def] at h)
    (by simp [LocalSlot.mutBorrows, mutBorrowsInVal, collectInVal.eq_def]) (fun _ h => by simp [LocalSlot.mutBorrows, mutBorrowsInVal, collectInVal.eq_def] at h)
    (fun _ h => by simp [LocalSlot.shrLoans, shrLoansInVal, collectInVal.eq_def] at h) (fun _ _ _ => by simp [LocalSlot.containsBorrowRes, SymVal.containsBorrowRes])

theorem PartialStateWF.storageLiveLocal? {krate : Crate} {Ω Ω' : SymState} {x : LocalId}
    (hwf : PartialStateWF krate Ω) (h : Ω.storageLiveLocal? x = some Ω') : PartialStateWF krate Ω' := by
  simp only [SymState.storageLiveLocal?] at h
  cases hx : Ω.getLocal? x <;> simp only [hx] at h <;> try contradiction
  rename_i slot; cases slot <;> simp only at h <;> try contradiction
  injection h with hEq; subst hEq
  exact hwf.storageLive x _ fun s₀ hs => by rw [hx] at hs; cases hs; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem allocAnonAt_count_eq {Ω : SymState} {x : LocalId} {u : LLBC.Unnamed}
    {v_old v_bot : SymVal} (hx : Ω.getLocal? x = some (.live v_old)) (hu : Ω.anons[u]? = none)
    (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat)
    (hlive : ∀ v, fs (.live v) = fv v) (hbot : fv v_bot = []) :
    (((Ω.setAnon u v_old).setLocal x (.live v_bot)).locals.toList.flatMap (fun p => fs p.2)).count a +
    (((Ω.setAnon u v_old).setLocal x (.live v_bot)).anons.toList.flatMap (fun p => fv p.2)).count a =
    (Ω.locals.toList.flatMap (fun p => fs p.2)).count a +
    (Ω.anons.toList.flatMap (fun p => fv p.2)).count a := by
  have hinsL := count_flatMap_extTreeMap_insert Ω.locals fs x (.live v_bot) a
  have hinsA := count_flatMap_extTreeMap_insert Ω.anons fv u v_old a
  simp only [SymState.getLocal?] at hx
  rw [hx] at hinsL; dsimp only at hinsL; rw [hlive, hlive, hbot, List.count_nil] at hinsL
  rw [hu] at hinsA; dsimp only at hinsA
  change ((Ω.locals.insert x (.live v_bot)).toList.flatMap (fun p => fs p.2)).count a +
    ((Ω.anons.insert u v_old).toList.flatMap (fun p => fv p.2)).count a = _
  omega

theorem PartialStateWF.allocAnonAt {krate : Crate} {Ω Ω' : SymState}
    {x : LocalId} {u : LLBC.Unnamed} {ty : SymTy}
    (hwf : PartialStateWF krate Ω) (h : Ω.allocAnonAt x u ty = some Ω') :
    PartialStateWF krate Ω' := by
  obtain ⟨v, hx, _, _, hfr, rfl⟩ := SymState.allocAnonAt_spec h
  have hvWF : ValWF krate false v := hwf.localsWF x (.live v) hx
  have hsub : ∀ (P : SymVal → Bool) (hz : P (.bot ty) = false),
      ((∃ y w', ((Ω.setAnon u v).setLocal x (.live (.bot ty))).getLocal? y = some (.live w') ∧ P w' = true) ∨
       (∃ u' w', ((Ω.setAnon u v).setLocal x (.live (.bot ty))).getAnon? u' = some w' ∧ P w' = true)) →
      ((∃ y w', Ω.getLocal? y = some (.live w') ∧ P w' = true) ∨
       (∃ u' w', Ω.getAnon? u' = some w' ∧ P w' = true)) := by
    intro P hz hr
    rcases hr with ⟨y, w', hy, hc⟩ | ⟨u', w', hu', hc⟩
    · by_cases hyx : y = x
      · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
        subst hy; rw [hz] at hc; cases hc
      · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact Or.inl ⟨y, w', hy, hc⟩
    · simp only [SymState.getAnon?_setLocal] at hu'; by_cases huu : u' = u
      · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact Or.inl ⟨x, v, hx, hc⟩
      · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inr ⟨u', w', hu', hc⟩
  have hbotS : ∀ ℓ, SymVal.containsLoanShr ℓ (.bot ty) = false := fun _ => by simp [SymVal.containsLoanShr]
  have hbotM : ∀ ℓ, SymVal.containsLoanMut ℓ (.bot ty) = false := fun _ => by simp [SymVal.containsLoanMut]
  have hbotB : ∀ ℓ, SymVal.containsBorrowMut ℓ (.bot ty) = false := fun _ => by simp [SymVal.containsBorrowMut]
  have hbotR : ∀ ℓ, SymVal.containsBorrowRes ℓ (.bot ty) = false := fun _ => by simp [SymVal.containsBorrowRes]
  have hnoMix' : ((Ω.setAnon u v).setLocal x (.live (.bot ty))).NoMixedLoans := by
    refine noMixedLoans_of_sub (Ps := fun _ => False) (Pm := fun _ => False) (Pb := fun _ => False) hwf.noMixedLoans
      (fun ℓ => ⟨?_, ?_, ?_⟩) (fun _ hm => False.elim hm) (fun _ hm => False.elim hm) (fun _ hm => False.elim hm)
    · rintro (h1 | h2 | h3 | h4)
      · exact Or.inl ((hsub _ (hbotS ℓ) (Or.inl h1)).imp id Or.inl)
      · exact Or.inl ((hsub _ (hbotS ℓ) (Or.inr h2)).imp id Or.inl)
      · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr h4)))
    · rintro (h1 | h2 | h3)
      · exact Or.inl ((hsub _ (hbotM ℓ) (Or.inl h1)).imp id Or.inl)
      · exact Or.inl ((hsub _ (hbotM ℓ) (Or.inr h2)).imp id Or.inl)
      · exact Or.inl (Or.inr (Or.inr h3))
    · rintro (h1 | h2 | h3)
      · exact Or.inl ((hsub _ (hbotB ℓ) (Or.inl h1)).imp id Or.inl)
      · exact Or.inl ((hsub _ (hbotB ℓ) (Or.inr h2)).imp id Or.inl)
      · exact Or.inl (Or.inr (Or.inr h3))
  refine
    { localsWF := fun y s hy => by
        by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy; exact ValWF.bot ty
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact hwf.localsWF y s hy
      anonsWF := fun u' w' hu' => by
        simp only [SymState.getAnon?_setLocal] at hu'; by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact hvWF
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact hwf.anonsWF u' w' hu'
      absWF := hwf.absWF
      allUniqueAbs := hwf.allUniqueAbs
      parentsWF := hwf.parentsWF.of_abs_eq rfl
      noMixedLoans := hnoMix'
      staticLoansWF := staticLoansWF_of_sub hwf.staticLoansWF hnoMix' (fun _ => rfl)
        (fun ℓ hr => Or.inl (hsub _ (hbotR ℓ) hr)) (fun _ _ _ h => h)
      uniqueSym := uniqueSym_of_delta hwf.uniqueSym fun σ => by
        left; rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have hbal := allocAnonAt_count_eq (v_bot := .bot ty) hx hfr LocalSlot.syms symsInVal σ (fun _ => rfl)
          (by rw [symsInVal, collectInVal.eq_def])
        change _ + _ + SymState.absCountValSym _ σ ≤ _; rw [hbal]; rfl
      uniqueLoanDefs := uniqueLoanDefs_of_delta hwf.uniqueLoanDefs fun ℓ => by
        left; rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
        have hbalM := allocAnonAt_count_eq (v_bot := .bot ty) hx hfr LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
          (by rw [mutLoansInVal, collectInVal.eq_def])
        have hbalS := allocAnonAt_count_eq (v_bot := .bot ty) hx hfr LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
          (by rw [shrLoansInVal, collectInVal.eq_def])
        change _ + _ + _ + (_ + _ + _ + _) ≤ _; rw [hbalM, hbalS]; rfl
      uniqueBorrowMut := uniqueBorrowMut_of_delta hwf.uniqueBorrowMut fun ℓ => by
        left; rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have hbal := allocAnonAt_count_eq (v_bot := .bot ty) hx hfr LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl)
          (by rw [mutBorrowsInVal, collectInVal.eq_def])
        change _ + _ + _ ≤ _; rw [hbal]; rfl }

theorem PartialStateWF.allocAnon {krate : Crate} {Ω Ω' : SymState}
    {x : LocalId} {u : LLBC.Unnamed} {ty : SymTy}
    (hwf : PartialStateWF krate Ω) (h : Ω.allocAnon x ty = some (u, Ω')) : PartialStateWF krate Ω' := by
  simp only [SymState.allocAnon, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨Ω₁, ha, rfl, rfl⟩; exact hwf.allocAnonAt ha

private theorem killLocal_count_le {Ω : SymState} {x : LocalId} {v_old : SymVal} {ty : SymTy}
    (hx : Ω.getLocal? x = some (.live v_old)) (fs : LocalSlot → List Nat) (a : Nat)
    (hdead : fs (.dead ty) = []) :
    ((Ω.setLocal x (.dead ty)).locals.toList.flatMap (fun p => fs p.2)).count a ≤
    (Ω.locals.toList.flatMap (fun p => fs p.2)).count a := by
  have hins := count_flatMap_extTreeMap_insert Ω.locals fs x (.dead ty) a
  simp only [SymState.getLocal?] at hx; rw [hx] at hins; dsimp only at hins; rw [hdead, List.count_nil] at hins
  change ((Ω.locals.insert x (.dead ty)).toList.flatMap (fun p => fs p.2)).count a ≤ _; omega

theorem PartialStateWF.killLocal {krate : Crate} {Ω Ω' : SymState} {x : LocalId} {ty : SymTy}
    (hwf : PartialStateWF krate Ω) (h : Ω.killLocal x ty = some Ω') : PartialStateWF krate Ω' := by
  obtain ⟨v, hx, _, rfl⟩ := SymState.killLocal_spec h
  have hsub : ∀ (P : SymVal → Bool),
      (∃ y w, (Ω.setLocal x (.dead ty)).getLocal? y = some (.live w) ∧ P w = true) →
      (∃ y w, Ω.getLocal? y = some (.live w) ∧ P w = true) := by
    intro P ⟨y, w, hy, hc⟩; by_cases hyx : y = x
    · subst hyx; simp only [SymState.getLocal?_setLocal_self] at hy; cases hy
    · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact ⟨y, w, hy, hc⟩
  have hnoMix' : (Ω.setLocal x (.dead ty)).NoMixedLoans :=
    noMixedLoans_of_sub (Ps := fun _ => False) (Pm := fun _ => False) (Pb := fun _ => False) hwf.noMixedLoans
      (fun _ => ⟨fun hr => hr.elim (fun h1 => Or.inl (Or.inl (hsub _ h1))) (fun h2 => Or.inl (Or.inr h2)),
                 fun hr => hr.elim (fun h1 => Or.inl (Or.inl (hsub _ h1))) (fun h2 => Or.inl (Or.inr h2)),
                 fun hr => hr.elim (fun h1 => Or.inl (Or.inl (hsub _ h1))) (fun h2 => Or.inl (Or.inr h2))⟩)
      (fun _ hm => False.elim hm) (fun _ hm => False.elim hm) (fun _ hm => False.elim hm)
  refine
    { localsWF := fun y s hy => by
        by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy; trivial
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact hwf.localsWF y s hy
      anonsWF := hwf.anonsWF
      absWF := hwf.absWF
      allUniqueAbs := hwf.allUniqueAbs
      parentsWF := hwf.parentsWF.of_abs_eq rfl
      noMixedLoans := hnoMix'
      staticLoansWF := staticLoansWF_of_sub hwf.staticLoansWF hnoMix' (fun _ => rfl)
        (fun _ hr => Or.inl (hr.elim (fun h1 => Or.inl (hsub _ h1)) (fun h2 => Or.inr h2))) (fun _ _ _ h => h)
      uniqueSym := uniqueSym_of_delta hwf.uniqueSym fun σ => by
        left; rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have hle := killLocal_count_le hx LocalSlot.syms σ (ty := ty) rfl
        have ha : (Ω.setLocal x (.dead ty)).anons = Ω.anons := rfl; have hc : (Ω.setLocal x (.dead ty)).absCountValSym σ = Ω.absCountValSym σ := rfl
        rw [ha, hc]; omega
      uniqueLoanDefs := uniqueLoanDefs_of_delta hwf.uniqueLoanDefs fun ℓ => by
        left; rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
        have hleM := killLocal_count_le hx LocalSlot.mutLoans ℓ (ty := ty) rfl
        have hleS := killLocal_count_le hx LocalSlot.shrLoans ℓ (ty := ty) rfl
        have ha : (Ω.setLocal x (.dead ty)).anons = Ω.anons := rfl; have habs : (Ω.setLocal x (.dead ty)).abs = Ω.abs := rfl
        have hst : (Ω.setLocal x (.dead ty)).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl; rw [ha, habs, hst]; omega
      uniqueBorrowMut := uniqueBorrowMut_of_delta hwf.uniqueBorrowMut fun ℓ => by
        left; rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have hle := killLocal_count_le hx LocalSlot.mutBorrows ℓ (ty := ty) rfl
        have ha : (Ω.setLocal x (.dead ty)).anons = Ω.anons := rfl; have habs : (Ω.setLocal x (.dead ty)).abs = Ω.abs := rfl; rw [ha, habs]; omega }

theorem PartialStateWF.storageDead {krate : Crate} {Ω Ω' : SymState} {x : LocalId} {ty : SymTy}
    (hwf : PartialStateWF krate Ω) (h : Ω.storageDead x ty = some Ω') : PartialStateWF krate Ω' := by
  unfold SymState.storageDead at h
  cases hx : Ω.getLocal? x with
  | none => simp [hx] at h
  | some slot =>
    cases slot with
    | dead _ => simp only [hx, Option.some.injEq] at h; subst h; exact hwf
    | live v =>
      simp only [hx] at h
      by_cases hp : v.isPlainOrBot = true
      · simp only [hp, ↓reduceIte] at h; exact hwf.killLocal h
      · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff] at h
        rcases h with ⟨⟨u, Ω₁⟩, ha, hk⟩; exact (hwf.allocAnon ha).killLocal hk

theorem PartialStateWF.pushAbs {krate : Crate} {Ω : SymState}
    (hwf : PartialStateWF krate Ω) {A : RegionAbs}
    (hAWF : AbsWF krate A) (hfreshAbs : Ω.AbsIdFresh A.id)
    (htarg : ∀ p ∈ A.parents, ∃ B ∈ Ω.abs, B.id = p) (hirr : A.id ∉ A.parents)
    (hsyms : ∀ σ ∈ valSymsInAbs A, ¬ Ω.containsValSym σ) (hsymNodup : (valSymsInAbs A).Nodup)
    (hloans : ∀ ℓ ∈ mutLoansInAbs A ++ shrLoansInAbs A, Ω.LoanFresh ℓ)
    (hloanMutNodup : (mutLoansInAbs A).Nodup) (hloanShrNodup : (shrLoansInAbs A).Nodup)
    (hloanDisj : ∀ ℓ ∈ mutLoansInAbs A, ℓ ∉ shrLoansInAbs A)
    (hborMutNodup : (mutBorrowsInAbs A).Nodup)
    (hborMut : ∀ ℓ ∈ mutBorrowsInAbs A, ¬ Ω.containsBorrowMut ℓ ∧ ¬ Ω.containsLoanShr ℓ)
    (hmix : ∀ ℓ ∈ shrLoansInAbs A, ℓ ∉ mutBorrowsInAbs A) :
    PartialStateWF krate (Ω.pushAbs A) := by
  have hnoMix' : (Ω.pushAbs A).NoMixedLoans := by
    refine noMixedLoans_of_sub (Ps := fun ℓ => ℓ ∈ shrLoansInAbs A)
      (Pm := fun ℓ => ℓ ∈ mutLoansInAbs A) (Pb := fun ℓ => ℓ ∈ mutBorrowsInAbs A) hwf.noMixedLoans
      (fun ℓ => ⟨?_, ?_, ?_⟩) ?_ ?_ (fun ℓ hb => (hborMut ℓ hb).2)
    · rintro (h1 | h2 | h3 | ⟨B, hB, hBc⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
      · exact (List.mem_append.mp hB).elim (fun hB₀ => Or.inl (Or.inr (Or.inr (Or.inr ⟨B, hB₀, hBc⟩))))
          (fun hB₁ => Or.inr ((mem_shrLoansInAbs_iff ℓ A).mpr (List.mem_singleton.mp hB₁ ▸ hBc)))
    · rintro (h1 | h2 | ⟨B, hB, hBc⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact (List.mem_append.mp hB).elim (fun hB₀ => Or.inl (Or.inr (Or.inr ⟨B, hB₀, hBc⟩)))
          (fun hB₁ => Or.inr ((mem_mutLoansInAbs_iff ℓ A).mpr (List.mem_singleton.mp hB₁ ▸ hBc)))
    · rintro (h1 | h2 | ⟨B, hB, hBc⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inl h2))
      · exact (List.mem_append.mp hB).elim (fun hB₀ => Or.inl (Or.inr (Or.inr ⟨B, hB₀, hBc⟩)))
          (fun hB₁ => Or.inr ((mem_mutBorrowsInAbs_iff ℓ A).mpr (List.mem_singleton.mp hB₁ ▸ hBc)))
    · intro ℓ hs; have hfr := hloans ℓ (List.mem_append_right _ hs)
      exact ⟨fun hm => hloanDisj ℓ hm hs, hmix ℓ hs, hfr.not_containsLoanMut, hfr.not_containsBorrowMut⟩
    · exact fun ℓ hm => (hloans ℓ (List.mem_append_left _ hm)).not_containsLoanShr
  refine
    { localsWF := hwf.localsWF
      anonsWF := hwf.anonsWF
      absWF := fun B hB => (List.mem_append.mp hB).elim (hwf.absWF B) (fun hm => by rw [List.mem_singleton.mp hm]; exact hAWF)
      allUniqueAbs := hwf.allUniqueAbs.pushAbs hfreshAbs
      parentsWF := hwf.parentsWF.pushAbs hfreshAbs htarg hirr hAWF.parentsNodup
      noMixedLoans := hnoMix'
      staticLoansWF := staticLoansWF_of_sub hwf.staticLoansWF hnoMix' (fun _ => rfl) (fun _ hr => Or.inl hr) (fun _ _ _ h => h)
      uniqueSym := uniqueSym_of_delta hwf.uniqueSym fun σ => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have habs : (Ω.pushAbs A).absCountValSym σ = Ω.absCountValSym σ + (valSymsInAbs A).count σ := by simp [SymState.absCountValSym, SymState.pushAbs]
        rw [habs]
        by_cases hm : σ ∈ valSymsInAbs A
        · right; refine ⟨hsyms σ hm, ?_⟩
          have hz : Ω.allValSyms.count σ = 0 := List.count_eq_zero.mpr (mt (Ω.mem_allValSyms_iff_containsValSym σ).mp (hsyms σ hm))
          rw [SymState.count_allValSyms_eq] at hz; have hc1 := (nodup_iff_count_le_one _).mp hsymNodup σ; simp only [SymState.pushAbs] at *; omega
        · left; have hc0 := List.count_eq_zero.mpr hm; simp only [SymState.pushAbs] at *; omega
      uniqueLoanDefs := uniqueLoanDefs_of_delta hwf.uniqueLoanDefs fun ℓ => by
        rw [SymState.count_allLoanDefs_eq]
        have habsM : ((Ω.pushAbs A).abs.flatMap mutLoansInAbs).count ℓ = (Ω.abs.flatMap mutLoansInAbs).count ℓ + (mutLoansInAbs A).count ℓ := by simp [SymState.pushAbs, List.flatMap_append, List.count_append]
        have habsS : ((Ω.pushAbs A).abs.flatMap shrLoansInAbs).count ℓ = (Ω.abs.flatMap shrLoansInAbs).count ℓ + (shrLoansInAbs A).count ℓ := by simp [SymState.pushAbs, List.flatMap_append, List.count_append]
        have hloc : (Ω.pushAbs A).locals = Ω.locals := rfl; have han : (Ω.pushAbs A).anons = Ω.anons := rfl; have hst : (Ω.pushAbs A).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl
        rw [habsM, habsS, hloc, han, hst]
        rcases uniqueLoanDefs_add_fresh_delta (Ω := Ω) (mutLoansInAbs A) (shrLoansInAbs A) ℓ hloans hloanMutNodup hloanShrNodup hloanDisj with hle | ⟨hfr, hle1⟩
        · left; omega
        · right; exact ⟨hfr, by omega⟩
      uniqueBorrowMut := uniqueBorrowMut_of_delta hwf.uniqueBorrowMut fun ℓ => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have habs : ((Ω.pushAbs A).abs.flatMap mutBorrowsInAbs).count ℓ = (Ω.abs.flatMap mutBorrowsInAbs).count ℓ + (mutBorrowsInAbs A).count ℓ := by simp [SymState.pushAbs, List.flatMap_append, List.count_append]
        rw [habs]
        by_cases hm : ℓ ∈ mutBorrowsInAbs A
        · right; refine ⟨(hborMut ℓ hm).1, ?_⟩
          have hz : Ω.allMutBorrows.count ℓ = 0 := List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω ℓ).mp (hborMut ℓ hm).1)
          rw [SymState.count_allMutBorrows_eq] at hz; have hc1 := (nodup_iff_count_le_one _).mp hborMutNodup ℓ; simp only [SymState.pushAbs] at *; omega
        · left; have hc0 := List.count_eq_zero.mpr hm; simp only [SymState.pushAbs] at *; omega }

end PartialStateWFSection

/-! ## Section 6: Kernel-Checked Sanity Canary -/

section CanaryExamples

private abbrev wfCanaryCrate : Crate :=
  { crateName := "m22_canary", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private example :
    let u64 := SymTy.scalar (.Integer (.Unsigned .U64))
    let Ω₀ := (SymState.empty.setStaticLoan 99 u64).storageLive 0 u64
    PartialStateWF wfCanaryCrate Ω₀ := by
  intro u64 Ω₀
  have hstat : PartialStateWF wfCanaryCrate (SymState.empty.setStaticLoan 99 u64) :=
    { localsWF := fun _ _ h => by simp at h
      anonsWF := fun _ _ h => by simp at h
      absWF := fun _ h => nomatch h
      allUniqueAbs := SymState.AllUniqueAbs.empty
      parentsWF := SymState.ParentsWF.empty.of_abs_eq rfl
      noMixedLoans := fun _ h => by
        rcases h with ⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | _ | ⟨_, hA, _⟩ <;> try simp_all
        exact ⟨by rintro (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩) <;> simp_all,
               by rintro (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩) <;> simp_all⟩
      staticLoansWF := fun _ _ _ =>
        ⟨by rintro (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩) <;> simp_all,
         by rintro (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩) <;> simp_all,
         by rintro (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩) <;> simp_all⟩
      uniqueSym := by simp [SymState.UniqueSym, SymState.allValSyms, SymState.setStaticLoan, SymState.empty, extTreeMap_empty_toList]
      uniqueLoanDefs := by
        rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one]; intro ℓ; rw [SymState.count_allLoanDefs_eq]
        simp only [SymState.setStaticLoan, SymState.getStaticLoan?, SymState.empty, extTreeMap_empty_toList,
          List.flatMap_nil, List.count_nil, Nat.zero_add, Nat.add_zero, Std.ExtTreeMap.getElem?_insert, Std.ExtTreeMap.getElem?_empty]
        split <;> simp
      uniqueBorrowMut := by rw [SymState.uniqueBorrowMut_iff_nodup_allMutBorrows]; simp [SymState.allMutBorrows, SymState.setStaticLoan, SymState.empty, extTreeMap_empty_toList] }
  exact hstat.storageLive 0 u64 (fun _ h => by simp at h)

end CanaryExamples

end Aeneas.Sym
