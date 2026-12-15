/-
  Wave-3B Soundness of `ReorgOneWithEnv.expandSymRefMut` & `ReorgOneWithEnv.expandSymRefShr`
  (`Aeneas.IrisWP.ReorgSoundExpandRef`, Module `M49b`).

  Pre-staged for Barrier `B3a` (`OwnState.olean`) promotion into
  `Proofs/Aeneas/IrisWP/ReorgSoundExpandRef.lean`:
  - **Section 1 (`PureExpandRefHelpers` & `ExpandRefB3aHooks`)**:
      Canonical abstraction constructors (`expandRefMutAbs`, `expandRefShrAbs`), `absInKeys`/
      `absOutKeys` equations, `SymTy.giveBackSlotTy?_none_of_noMut_noAdt`,
      `expandSymRefShrInEntries` key/entry preservation, `SymHole.write?` freshness & physical
      root-loan preservation (`RootLoanMapInj` and `ExtRootLoanMapInj` for `expandSymRefMut`
      and `expandSymRefShr`), `ProjSlotTyCoherent` / `MutLoanSlotTyCoherent` preservation,
      plus modular `ExpandRefB3aHooks` isolating in-flight `B3a` companion symbols.
  - **Section 2 (`ReorgOneWithEnv_expandSymRefMut_sound`)**:
      Uniform `LUpd1` ghost-step soundness of `ReorgOneWithEnv.expandSymRefMut`:
      evacuates fresh `σ_in` from `wit.complSyms`, focuses `.symHole h` (`localHole`/`dropRoot`/
      `anonHole`), mints virtual alias `L' ℓ := wit.L ℓ_old` (`RootLoanMapInj.alias_update`),
      transports `InterpAbsDag` across `insertVal` + `mintFreshLoan`, and constructs the fresh
      `canEnd = true` relay abstraction `A_mut` via `OwnAbsDagEntry_of_loan_relay` + `CharonSlotResInv`.
  - **Section 3 (`ReorgOneWithEnv_expandSymRefShr_sound`)**:
      Uniform `LUpd1` ghost-step soundness of `ReorgOneWithEnv.expandSymRefShr` (+ combined
      `ReorgOneWithEnv_expandSymRef_sound` dispatcher):
      evacuates fresh `σ_in`, allocates fresh physical loan `ℓ_phys ∉ usedPhys` via
      `OwnValLoanFrac_expandSymRefShr_subpin{,_nested}`, keeps `wit.Γ_symB` unchanged for ledgers
      while halving decoupled `wit.Γ_symB_free`, registers `subpinShrTok_recombine` in
      `CallShrWandsBag`, updates `expandSymRefShrInEntries`, and pushes `A_shr` via
      `OwnAbsDagEntry_empty` and `InterpAbsShrDagEager` (`shrReqs' = wit.shrReqs`).
  - **Section 4**: Silent surface-signature sanity canaries (`private example`).
-/
import Proofs.Aeneas.IrisWP.OwnState
import Proofs.Aeneas.Sym.SemanticsITreeStmts
import Proofs.Aeneas.Sym.StateWF.ReorgWF

set_option autoImplicit false
set_option relaxedAutoImplicit false

local stepindex Nat
attribute [local simp] Rat.zero_add Rat.add_zero

namespace Aeneas.Sym.SymTy

open _root_.MiniRust _root_.Aeneas.Sym

theorem giveBackSlotTy?_ref_mut_self (ρ : RegionVar) (innerTy : SymTy) :
    (SymTy.ref ρ innerTy .Mut).giveBackSlotTy? [ρ] = some innerTy.eraseSlotTy := by
  rw [SymTy.giveBackSlotTy?]; simp

theorem giveBackSlotTy?_ref_shr_self (ρ : RegionVar) (innerTy : SymTy) :
    (SymTy.ref ρ innerTy .Shared).giveBackSlotTy? [ρ] = none := by
  rw [SymTy.giveBackSlotTy?]

theorem giveBackSlotTy?_ref_shr_any (ρ r : RegionVar) (innerTy : SymTy) :
    (SymTy.ref ρ innerTy .Shared).giveBackSlotTy? [r] = none := by
  rw [SymTy.giveBackSlotTy?]

/-- Structural predicate asserting `t` has no ADT constructors under `giveBackSlotTy?`. -/
def hasNoAdtGiveBackReg : SymTy → Bool
  | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never | .traitType _ _ => true
  | .ref _ _ .Shared => true
  | .ref _ inner .Mut => inner.hasNoAdtGiveBackReg
  | .box inner | .array inner _ | .slice inner | .pattern inner _ => inner.hasNoAdtGiveBackReg
  | .tuple elems =>
    elems.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      e.hasNoAdtGiveBackReg
  | .adt _ _ _ _ _ => false
termination_by t => sizeOf t

theorem giveBackSlotTy?_none_of_noMut_noAdt (R : List RegionVar) :
    ∀ (ty : SymTy), ty.hasMutBorrow = false → ty.hasNoAdtGiveBackReg = true →
      ty.giveBackSlotTy? R = none
  | .scalar _, _, _ | .rawPtr _ _, _, _ | .fnDef _ _, _, _ | .fnPtr _ _, _, _
  | .typeVar _, _, _ | .never, _, _ | .traitType _ _, _, _ | .ref _ _ .Shared, _, _ => by
    rw [SymTy.giveBackSlotTy?]
  | .ref _ _ .Mut, hmut, _ => by
    simp [SymTy.hasMutBorrow] at hmut
  | .adt _ _ _ _ _, _, hadt => by
    simp [SymTy.hasNoAdtGiveBackReg] at hadt
  | .box inner, hmut, hadt => by
    rw [SymTy.giveBackSlotTy?]
    exact SymTy.giveBackSlotTy?_none_of_noMut_noAdt R inner
      (by simpa [SymTy.hasMutBorrow] using hmut)
      (by simpa [SymTy.hasNoAdtGiveBackReg] using hadt)
  | .pattern inner _, hmut, hadt => by
    rw [SymTy.giveBackSlotTy?]
    exact SymTy.giveBackSlotTy?_none_of_noMut_noAdt R inner
      (by simpa [SymTy.hasMutBorrow] using hmut)
      (by simpa [SymTy.hasNoAdtGiveBackReg] using hadt)
  | .array elem _, hmut, hadt => by
    rw [SymTy.giveBackSlotTy?]
    rw [SymTy.giveBackSlotTy?_none_of_noMut_noAdt R elem
      (by simpa [SymTy.hasMutBorrow] using hmut)
      (by simpa [SymTy.hasNoAdtGiveBackReg] using hadt)]
    rfl
  | .slice elem, hmut, hadt => by
    rw [SymTy.giveBackSlotTy?]
    rw [SymTy.giveBackSlotTy?_none_of_noMut_noAdt R elem
      (by simpa [SymTy.hasMutBorrow] using hmut)
      (by simpa [SymTy.hasNoAdtGiveBackReg] using hadt)]
    rfl
  | .tuple elems, hmut, hadt => by
    rw [SymTy.giveBackSlotTy?]
    simp only [SymTy.hasMutBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hmut
    simp only [SymTy.hasNoAdtGiveBackReg, List.all_eq_true, List.mem_attach, true_implies] at hadt
    have hnil : (elems.attach.filterMap fun ⟨e, _⟩ => e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.giveBackSlotTy?_none_of_noMut_noAdt R e (hmut ⟨e, he⟩) (hadt ⟨e, he⟩)
    rw [hnil]; rfl
termination_by ty => sizeOf ty

end Aeneas.Sym.SymTy

namespace Aeneas.IrisWP

open _root_.Iris _root_.Iris.Std _root_.Iris.Algebra _root_.Iris.BI _root_.Iris.ProofMode
open _root_.IrisITree
open _root_.Specr _root_.MiniRust _root_.MiniRust.Iris _root_.MiniRust.LLBC.Reg (Crate FunDecl TypeDecl TraitRef VariantDecl FieldDecl)
open _root_.MiniRust.Poly hiding CalleeInst ConstInst PlaceInstCore ValueListInst ValueInst PlaceInst ArgInst StmtInst StmtListInst TermInst BlockInst StandardFunInst FunInst GlobalInst
open _root_.MiniRust.LLBC (TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks TypePattern FnPtr)
open _root_.LLBC _root_.LLBC.Poly _root_.LLBC.IrisExt _root_.LLBC.Showcases
open _root_.Aeneas.HiRel _root_.Aeneas.Stdlib _root_.Aeneas.Sym _root_.Aeneas.ITree

/-! ## Section 1: Pure Preservation Helpers & `B3a` Integration Hooks -/

section PureExpandRefHelpers

/-- Canonical `canEnd = true` relay abstraction pushed by `ReorgOneWithEnv.expandSymRefMut`. -/
def expandRefMutAbs (aid : AbsId) (ρ : RegionVar) (σ : SymId)
    (innerTy : SymTy) (ℓ : LLBC.Loan) : RegionAbs :=
  RegionAbs.mk aid [ρ] [] [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy] true

/-- Canonical `canEnd = true` shared relay abstraction pushed by `ReorgOneWithEnv.expandSymRefShr`. -/
def expandRefShrAbs (aid : AbsId) (ρ : RegionVar) (σ σ_in : SymId)
    (innerTy : SymTy) (ℓ : LLBC.Loan) : RegionAbs :=
  RegionAbs.mk aid [ρ] []
    [.projBorrows σ (.ref ρ innerTy .Shared) [ρ], .loanShr ℓ (SymVal.mkSym σ_in innerTy)] true

@[simp] theorem expandRefMutAbs_id (aid : AbsId) (ρ : RegionVar) (σ : SymId)
    (innerTy : SymTy) (ℓ : LLBC.Loan) :
    (expandRefMutAbs aid ρ σ innerTy ℓ).id = aid := rfl

@[simp] theorem expandRefMutAbs_parents (aid : AbsId) (ρ : RegionVar) (σ : SymId)
    (innerTy : SymTy) (ℓ : LLBC.Loan) :
    (expandRefMutAbs aid ρ σ innerTy ℓ).parents = [] := rfl

@[simp] theorem expandRefMutAbs_canEnd (aid : AbsId) (ρ : RegionVar) (σ : SymId)
    (innerTy : SymTy) (ℓ : LLBC.Loan) :
    (expandRefMutAbs aid ρ σ innerTy ℓ).canEnd = true := rfl

@[simp] theorem expandRefShrAbs_id (aid : AbsId) (ρ : RegionVar) (σ σ_in : SymId)
    (innerTy : SymTy) (ℓ : LLBC.Loan) :
    (expandRefShrAbs aid ρ σ σ_in innerTy ℓ).id = aid := rfl

@[simp] theorem expandRefShrAbs_parents (aid : AbsId) (ρ : RegionVar) (σ σ_in : SymId)
    (innerTy : SymTy) (ℓ : LLBC.Loan) :
    (expandRefShrAbs aid ρ σ σ_in innerTy ℓ).parents = [] := rfl

@[simp] theorem expandRefShrAbs_canEnd (aid : AbsId) (ρ : RegionVar) (σ σ_in : SymId)
    (innerTy : SymTy) (ℓ : LLBC.Loan) :
    (expandRefShrAbs aid ρ σ σ_in innerTy ℓ).canEnd = true := rfl

theorem expandRefMut_absInKeys (aid : AbsId) (ρ : RegionVar) (σ : SymId)
    (innerTy : SymTy) (ℓ : LLBC.Loan) :
    absInKeys (expandRefMutAbs aid ρ σ innerTy ℓ) = [(.loan ℓ, innerTy)] := by
  simp [absInKeys, expandRefMutAbs, absInKeysOfEntry]

theorem expandRefMut_absOutKeys (aid : AbsId) (ρ : RegionVar) (σ : SymId)
    (innerTy : SymTy) (ℓ : LLBC.Loan) :
    absOutKeys (expandRefMutAbs aid ρ σ innerTy ℓ) = [(.proj σ ρ, innerTy.eraseSlotTy)] := by
  simp [absOutKeys, expandRefMutAbs, absOutKeysOfEntry, SymTy.giveBackSlotTy?]

theorem expandRefShr_absInKeys (aid : AbsId) (ρ : RegionVar) (σ σ_in : SymId)
    (innerTy : SymTy) (ℓ : LLBC.Loan) :
    absInKeys (expandRefShrAbs aid ρ σ σ_in innerTy ℓ) = [] := by
  simp [absInKeys, expandRefShrAbs, absInKeysOfEntry]

theorem expandRefShr_absOutKeys (aid : AbsId) (ρ : RegionVar) (σ σ_in : SymId)
    (innerTy : SymTy) (ℓ : LLBC.Loan) :
    absOutKeys (expandRefShrAbs aid ρ σ σ_in innerTy ℓ) = [] := by
  simp [absOutKeys, expandRefShrAbs, absOutKeysOfEntry, SymTy.giveBackSlotTy?]

/-- Step function defining `expandSymRefShrInEntries` pointwise via `List.flatMap`. -/
def expandSymRefShrStep (σ σ_in : SymId) (ρ : RegionVar) (innerTy : SymTy) :
    AbsProjEntry → List AbsProjEntry
  | .projLoans σ' ty_e R =>
    if σ' == σ then
      (if R.contains ρ then [.projLoans σ ty_e [ρ]] else []) ++
      (if innerTy.hasBorrows then
        let R_in := R.filter (fun r => innerTy.containsRegion r)
        if R_in.isEmpty then [] else [.projLoans σ_in innerTy R_in] else [])
    else [.projLoans σ' ty_e R]
  | .symProj σ' ty_e R true =>
    if σ' == σ then
      (if R.contains ρ then [.symProj σ ty_e [ρ] true] else []) ++
      (if innerTy.hasBorrows then
        let R_in := R.filter (fun r => innerTy.containsRegion r)
        if R_in.isEmpty then [] else [.symProj σ_in innerTy R_in true] else [])
    else [.symProj σ' ty_e R true]
  | e => [e]

theorem expandSymRefShrInEntries_eq_flatMap (σ σ_in : SymId) (ρ : RegionVar)
    (innerTy : SymTy) (es : List AbsProjEntry) :
    expandSymRefShrInEntries σ σ_in ρ innerTy es =
      es.flatMap (expandSymRefShrStep σ σ_in ρ innerTy) := by
  rfl

theorem expandSymRefShrStep_absOutKeys (σ σ_in : SymId) (ρ : RegionVar) (innerTy : SymTy)
    (e : AbsProjEntry) :
    (expandSymRefShrStep σ σ_in ρ innerTy e).flatMap absOutKeysOfEntry = absOutKeysOfEntry e := by
  cases e with
  | projLoans σ' ty_e R =>
    dsimp only [expandSymRefShrStep, absOutKeysOfEntry]
    by_cases hσ : σ' = σ
    · subst hσ; simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_append]
      have h1 : (if R.contains ρ then [AbsProjEntry.projLoans σ' ty_e [ρ]] else []).flatMap absOutKeysOfEntry = [] := by
        split <;> simp [absOutKeysOfEntry]
      have h2 : (if innerTy.hasBorrows = true then
          let R_in := R.filter (fun r => innerTy.containsRegion r)
          if R_in.isEmpty = true then [] else [AbsProjEntry.projLoans σ_in innerTy R_in] else []).flatMap absOutKeysOfEntry = [] := by
        split; · dsimp only; split <;> simp [absOutKeysOfEntry]
        · rfl
      rw [h1, h2, List.append_nil]
    · simp [beq_false_of_ne hσ, absOutKeysOfEntry]
  | symProj σ' ty_e R isLoan =>
    cases isLoan with
    | false => simp [expandSymRefShrStep]
    | true =>
      dsimp only [expandSymRefShrStep, absOutKeysOfEntry]
      by_cases hσ : σ' = σ
      · subst hσ; simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_append]
        have h1 : (if R.contains ρ then [AbsProjEntry.symProj σ' ty_e [ρ] true] else []).flatMap absOutKeysOfEntry = [] := by
          split <;> simp [absOutKeysOfEntry]
        have h2 : (if innerTy.hasBorrows = true then
            let R_in := R.filter (fun r => innerTy.containsRegion r)
            if R_in.isEmpty = true then [] else [AbsProjEntry.symProj σ_in innerTy R_in true] else []).flatMap absOutKeysOfEntry = [] := by
          split; · dsimp only; split <;> simp [absOutKeysOfEntry]
          · rfl
        rw [h1, h2, List.append_nil]
      · simp [beq_false_of_ne hσ, absOutKeysOfEntry]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ =>
    simp [expandSymRefShrStep]

theorem expandSymRefShrInEntries_absOutKeys (σ σ_in : SymId) (ρ : RegionVar) (innerTy : SymTy)
    (es : List AbsProjEntry) :
    (expandSymRefShrInEntries σ σ_in ρ innerTy es).flatMap absOutKeysOfEntry =
      es.flatMap absOutKeysOfEntry := by
  rw [expandSymRefShrInEntries_eq_flatMap]
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.flatMap_append, expandSymRefShrStep_absOutKeys, ih]

theorem expandSymRefShrStep_absInKeys_of_giveBack_none
    {Ω : SymState} {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy}
    (_hcoh : ProjSlotTyCoherent Ω)
    (_hsymB : SymStateHasSymBTy Ω σ (.ref ρ innerTy .Shared))
    (_hreg_in : (SymTy.ref ρ innerTy .Shared).containsRegion ρ = true)
    (hnone_in : ∀ r, innerTy.giveBackSlotTy? [r] = none)
    {A : RegionAbs} (_hA : A ∈ Ω.abs) {e : AbsProjEntry} (_he : e ∈ A.entries)
    (hguard : e.symId? = some σ → e.isActiveLoan = true →
      (∀ r ∈ e.regions, r = ρ ∨ innerTy.containsRegion r = true) ∧
      (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared))) :
    (expandSymRefShrStep σ σ_in ρ innerTy e).flatMap absInKeysOfEntry = absInKeysOfEntry e := by
  have hnil_all : ∀ (σ₀ : SymId) (ty₀ : SymTy) (Rs : List RegionVar),
      (∀ r ∈ Rs, ty₀.giveBackSlotTy? [r] = none) →
      Rs.filterMap (fun r => (ty₀.giveBackSlotTy? [r]).map fun τ_s => (BackSlotKey.proj σ₀ r, τ_s)) = [] := by
    intro σ₀ ty₀ Rs hr
    rw [List.filterMap_eq_nil_iff]
    intro r hr_mem; rw [hr r hr_mem]; rfl
  have hzero_rhs : ∀ (R : List RegionVar),
      (if innerTy.hasBorrows = true then
        let R_in := R.filter (fun r => innerTy.containsRegion r)
        if R_in.isEmpty = true then ([] : List AbsProjEntry) else [.projLoans σ_in innerTy R_in] else []).flatMap absInKeysOfEntry = [] := by
    intro R; split
    · dsimp only; split
      · rfl
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, absInKeysOfEntry]
        exact hnil_all σ_in innerTy _ (fun r _ => hnone_in r)
    · rfl
  have hzero_rhs_sym : ∀ (R : List RegionVar),
      (if innerTy.hasBorrows = true then
        let R_in := R.filter (fun r => innerTy.containsRegion r)
        if R_in.isEmpty = true then ([] : List AbsProjEntry) else [.symProj σ_in innerTy R_in true] else []).flatMap absInKeysOfEntry = [] := by
    intro R; split
    · dsimp only; split
      · rfl
      · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, absInKeysOfEntry]
        exact hnil_all σ_in innerTy _ (fun r _ => hnone_in r)
    · rfl
  cases e with
  | projLoans σ' ty_e R =>
    dsimp only [expandSymRefShrStep]
    by_cases hσ : σ' = σ
    · subst hσ; simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_append]
      obtain ⟨_, ρ₀, inner₀, hty_e⟩ := hguard rfl rfl
      simp only [AbsProjEntry.ty?, Option.some.injEq] at hty_e
      subst hty_e
      have h_old_r : ∀ r ∈ R, (SymTy.ref ρ₀ inner₀ .Shared).giveBackSlotTy? [r] = none :=
        fun r _ => SymTy.giveBackSlotTy?_ref_shr_any ρ₀ r inner₀
      have h1 : (if R.contains ρ then [AbsProjEntry.projLoans σ' (.ref ρ₀ inner₀ .Shared) [ρ]] else []).flatMap absInKeysOfEntry = [] := by
        split
        · rename_i hcr
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, absInKeysOfEntry]
          exact hnil_all σ' (.ref ρ₀ inner₀ .Shared) [ρ] (fun r hr => by
            rw [List.mem_singleton] at hr; subst hr
            exact h_old_r r (List.contains_iff_mem.mp hcr))
        · rfl
      rw [h1, hzero_rhs R, List.append_nil]
      simp only [absInKeysOfEntry]
      exact (hnil_all σ' (.ref ρ₀ inner₀ .Shared) R h_old_r).symm
    · simp [beq_false_of_ne hσ]
  | symProj σ' ty_e R isLoan =>
    cases isLoan with
    | false => simp [expandSymRefShrStep]
    | true =>
      dsimp only [expandSymRefShrStep]
      by_cases hσ : σ' = σ
      · subst hσ; simp only [beq_self_eq_true, ↓reduceIte, List.flatMap_append]
        obtain ⟨_, ρ₀, inner₀, hty_e⟩ := hguard rfl rfl
        simp only [AbsProjEntry.ty?, Option.some.injEq] at hty_e
        subst hty_e
        have h_old_r : ∀ r ∈ R, (SymTy.ref ρ₀ inner₀ .Shared).giveBackSlotTy? [r] = none :=
          fun r _ => SymTy.giveBackSlotTy?_ref_shr_any ρ₀ r inner₀
        have h1 : (if R.contains ρ then [AbsProjEntry.symProj σ' (.ref ρ₀ inner₀ .Shared) [ρ] true] else []).flatMap absInKeysOfEntry = [] := by
          split
          · rename_i hcr
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, absInKeysOfEntry]
            exact hnil_all σ' (.ref ρ₀ inner₀ .Shared) [ρ] (fun r hr => by
              rw [List.mem_singleton] at hr; subst hr
              exact h_old_r r (List.contains_iff_mem.mp hcr))
          · rfl
        rw [h1, hzero_rhs_sym R, List.append_nil]
        simp only [absInKeysOfEntry]
        exact (hnil_all σ' (.ref ρ₀ inner₀ .Shared) R h_old_r).symm
      · simp [beq_false_of_ne hσ]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | projBorrows _ _ _ =>
    simp [expandSymRefShrStep]

private theorem list_flatMap_absInKeys_eq (xs : List AbsProjEntry)
    (step : AbsProjEntry → List AbsProjEntry)
    (h : ∀ x ∈ xs, (step x).flatMap absInKeysOfEntry = absInKeysOfEntry x) :
    (xs.flatMap step).flatMap absInKeysOfEntry = xs.flatMap absInKeysOfEntry := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.flatMap_append, h x (.head _), ih (fun z hz => h z (.tail _ hz))]

theorem expandSymRefShrInEntries_absInKeys_of_giveBack_none
    {Ω : SymState} {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy}
    (hcoh : ProjSlotTyCoherent Ω)
    (hsymB : SymStateHasSymBTy Ω σ (.ref ρ innerTy .Shared))
    (hreg_in : (SymTy.ref ρ innerTy .Shared).containsRegion ρ = true)
    (hnone_in : ∀ r, innerTy.giveBackSlotTy? [r] = none)
    {A : RegionAbs} (hA : A ∈ Ω.abs)
    (halign : ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∀ r ∈ e.regions, r = ρ ∨ innerTy.containsRegion r = true) ∧
      (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared))) :
    absInKeys { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } =
      absInKeys A := by
  dsimp only [absInKeys]; rw [expandSymRefShrInEntries_eq_flatMap]
  exact list_flatMap_absInKeys_eq A.entries (expandSymRefShrStep σ σ_in ρ innerTy)
    (fun e he => expandSymRefShrStep_absInKeys_of_giveBack_none hcoh hsymB hreg_in hnone_in hA he (halign e he))

/-! ### Pure `SymHole` / `SymValCtx` Plug & Root-Loan Preservation -/

theorem SymHole.write?_preserves_getStaticLoan? {Ω Ω₁ : SymState} {h : SymHole} {w : SymVal}
    (hw : h.write? Ω w = some Ω₁) (ℓ : LLBC.Loan) :
    Ω₁.getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := by
  have hst := SymHole.write?_staticLoans_eq hw
  simp [SymState.getStaticLoan?, hst]

theorem symValContainsSymBTy_plug_hole (σ : SymId) (τ : SymTy) :
    ∀ C : SymValCtx, symValContainsSymBTy σ τ (C.plug (.symB σ τ))
  | .hole => .symB
  | .box C' => .box (symValContainsSymBTy_plug_hole σ τ C')
  | .borrowMut _ C' => .borrowMut (symValContainsSymBTy_plug_hole σ τ C')
  | .loanShr _ C' => .loanShr (symValContainsSymBTy_plug_hole σ τ C')
  | .tuple pre C' post => .tuple (by simp) (symValContainsSymBTy_plug_hole σ τ C')
  | .variant _ _ _ pre C' post => .variant (by simp) (symValContainsSymBTy_plug_hole σ τ C')
  | .array _ pre C' post => .array (by simp) (symValContainsSymBTy_plug_hole σ τ C')
  | .slice _ pre C' post => .slice (by simp) (symValContainsSymBTy_plug_hole σ τ C')

theorem symValContainsSymBTy_plug_replace (σ : SymId) (τ : SymTy) (v₁ v₂ : SymVal)
    (hnot : ¬ symValContainsSymBTy σ τ v₁) :
    ∀ C : SymValCtx, symValContainsSymBTy σ τ (C.plug v₁) → symValContainsSymBTy σ τ (C.plug v₂)
  | .hole, hc => absurd hc hnot
  | .box C', hc => by cases hc with | box h => exact .box (symValContainsSymBTy_plug_replace σ τ v₁ v₂ hnot C' h)
  | .borrowMut _ C', hc => by cases hc with | borrowMut h => exact .borrowMut (symValContainsSymBTy_plug_replace σ τ v₁ v₂ hnot C' h)
  | .loanShr _ C', hc => by cases hc with | loanShr h => exact .loanShr (symValContainsSymBTy_plug_replace σ τ v₁ v₂ hnot C' h)
  | .tuple pre C' post, hc => by
    cases hc with | tuple hm h =>
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hp | rfl | hpo
      · exact .tuple (List.mem_append_left _ hp) h
      · exact .tuple (by simp) (symValContainsSymBTy_plug_replace σ τ v₁ v₂ hnot C' h)
      · exact .tuple (List.mem_append_right _ (.tail _ hpo)) h
  | .variant _ _ _ pre C' post, hc => by
    cases hc with | variant hm h =>
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hp | rfl | hpo
      · exact .variant (List.mem_append_left _ hp) h
      · exact .variant (by simp) (symValContainsSymBTy_plug_replace σ τ v₁ v₂ hnot C' h)
      · exact .variant (List.mem_append_right _ (.tail _ hpo)) h
  | .array _ pre C' post, hc => by
    cases hc with | array hm h =>
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hp | rfl | hpo
      · exact .array (List.mem_append_left _ hp) h
      · exact .array (by simp) (symValContainsSymBTy_plug_replace σ τ v₁ v₂ hnot C' h)
      · exact .array (List.mem_append_right _ (.tail _ hpo)) h
  | .slice _ pre C' post, hc => by
    cases hc with | slice hm h =>
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hp | rfl | hpo
      · exact .slice (List.mem_append_left _ hp) h
      · exact .slice (by simp) (symValContainsSymBTy_plug_replace σ τ v₁ v₂ hnot C' h)
      · exact .slice (List.mem_append_right _ (.tail _ hpo)) h

theorem symValHasLoanMutAt_plug_replace (ℓ : LLBC.Loan) (ty : SymTy) (v₁ v₂ : SymVal)
    (hnot : ¬ SymValHasLoanMutAt ℓ ty v₁) :
    ∀ C : SymValCtx, SymValHasLoanMutAt ℓ ty (C.plug v₁) → SymValHasLoanMutAt ℓ ty (C.plug v₂)
  | .hole, hc => absurd hc hnot
  | .box C', hc => by cases hc with | box h => exact .box (symValHasLoanMutAt_plug_replace ℓ ty v₁ v₂ hnot C' h)
  | .borrowMut _ C', hc => by cases hc with | borrowMut h => exact .borrowMut (symValHasLoanMutAt_plug_replace ℓ ty v₁ v₂ hnot C' h)
  | .loanShr _ C', hc => by cases hc with | loanShr h => exact .loanShr (symValHasLoanMutAt_plug_replace ℓ ty v₁ v₂ hnot C' h)
  | .tuple pre C' post, hc => by
    cases hc with | tuple hm h =>
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hp | rfl | hpo
      · exact .tuple (List.mem_append_left _ hp) h
      · exact .tuple (by simp) (symValHasLoanMutAt_plug_replace ℓ ty v₁ v₂ hnot C' h)
      · exact .tuple (List.mem_append_right _ (.tail _ hpo)) h
  | .variant _ _ _ pre C' post, hc => by
    cases hc with | variant hm h =>
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hp | rfl | hpo
      · exact .variant (List.mem_append_left _ hp) h
      · exact .variant (by simp) (symValHasLoanMutAt_plug_replace ℓ ty v₁ v₂ hnot C' h)
      · exact .variant (List.mem_append_right _ (.tail _ hpo)) h
  | .array _ pre C' post, hc => by
    cases hc with | array hm h =>
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hp | rfl | hpo
      · exact .array (List.mem_append_left _ hp) h
      · exact .array (by simp) (symValHasLoanMutAt_plug_replace ℓ ty v₁ v₂ hnot C' h)
      · exact .array (List.mem_append_right _ (.tail _ hpo)) h
  | .slice _ pre C' post, hc => by
    cases hc with | slice hm h =>
      simp only [List.mem_append, List.mem_cons] at hm
      rcases hm with hp | rfl | hpo
      · exact .slice (List.mem_append_left _ hp) h
      · exact .slice (by simp) (symValHasLoanMutAt_plug_replace ℓ ty v₁ v₂ hnot C' h)
      · exact .slice (List.mem_append_right _ (.tail _ hpo)) h

private theorem symHole_write?_dest {Ω Ω₁ : SymState} {h : SymHole} {v_old w : SymVal}
    (hr : h.read? Ω = some v_old) (hw : h.write? Ω w = some Ω₁) :
    (∃ x v_root, h = .localHole x h.ctx ∧ Ω.getLocal? x = some (.live v_root) ∧
      v_root = h.ctx.plug v_old ∧ Ω₁ = Ω.setLocal x (.live (h.ctx.plug w))) ∨
    (∃ u v_root, h = .anonHole u h.ctx ∧ Ω.getAnon? u = some v_root ∧
      v_root = h.ctx.plug v_old ∧ Ω₁ = Ω.setAnon u (h.ctx.plug w)) := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hr; simp only [SymHole.write?] at hw
    cases hg : Ω.getLocal? x <;> simp only [hg] at hr hw <;> try contradiction
    rename_i slot; cases slot <;> simp only at hr hw <;> try contradiction
    rename_i v_root; rw [SymValCtx.extract?_eq_some_iff] at hr
    split at hw <;> try contradiction
    injection hw with hEq; exact Or.inl ⟨x, v_root, rfl, hg, hr, hEq.symm⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hr; simp only [SymHole.write?] at hw
    cases hg : Ω.getAnon? u <;> simp only [hg] at hr hw <;> try contradiction
    rename_i v_root; rw [SymValCtx.extract?_eq_some_iff] at hr
    split at hw <;> try contradiction
    injection hw with hEq; exact Or.inr ⟨u, v_root, rfl, hg, hr, hEq.symm⟩

private theorem exists_ctx_extract?_loanShr_of_containsLoanShr {ℓ : LLBC.Loan} :
    ∀ v : SymVal, v.containsLoanShr ℓ = true →
      ∃ (C : SymValCtx) (snap : SymVal), C.extract? v = some (.loanShr ℓ snap)
  | .loanShr ℓ' snap, hc => by
    simp only [SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
    rcases hc with rfl | hc'
    · exact ⟨.hole, snap, rfl⟩
    · obtain ⟨C, sn, hext⟩ := exists_ctx_extract?_loanShr_of_containsLoanShr snap hc'
      exact ⟨.loanShr ℓ' C, sn, by simpa [SymValCtx.extract?] using hext⟩
  | .borrowMut ℓ' inner, hc => by
    obtain ⟨C, sn, hext⟩ := exists_ctx_extract?_loanShr_of_containsLoanShr inner (by simpa [SymVal.containsLoanShr] using hc)
    exact ⟨.borrowMut ℓ' C, sn, by simpa [SymValCtx.extract?] using hext⟩
  | .box inner, hc => by
    obtain ⟨C, sn, hext⟩ := exists_ctx_extract?_loanShr_of_containsLoanShr inner (by simpa [SymVal.containsLoanShr] using hc)
    exact ⟨.box C, sn, by simpa [SymValCtx.extract?] using hext⟩
  | .tuple fs, hc => by
    rw [SymVal.containsLoanShr, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    dsimp only at hcf
    have : sizeOf f < sizeOf (SymVal.tuple fs) := by have := list_mem_sizeOf_lt hf; simp_wf; omega
    obtain ⟨C, sn, hext⟩ := exists_ctx_extract?_loanShr_of_containsLoanShr f hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.tuple pre C post, sn, by simp [SymValCtx.extract?, hext]⟩
  | .variant tid vid d fs, hc => by
    rw [SymVal.containsLoanShr, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    dsimp only at hcf
    have : sizeOf f < sizeOf (SymVal.variant tid vid d fs) := by have := list_mem_sizeOf_lt hf; simp_wf; omega
    obtain ⟨C, sn, hext⟩ := exists_ctx_extract?_loanShr_of_containsLoanShr f hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.variant tid vid d pre C post, sn, by simp [SymValCtx.extract?, hext]⟩
  | .array et fs, hc => by
    rw [SymVal.containsLoanShr, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    dsimp only at hcf
    have : sizeOf f < sizeOf (SymVal.array et fs) := by have := list_mem_sizeOf_lt hf; simp_wf; omega
    obtain ⟨C, sn, hext⟩ := exists_ctx_extract?_loanShr_of_containsLoanShr f hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.array et pre C post, sn, by simp [SymValCtx.extract?, hext]⟩
  | .slice et fs, hc => by
    rw [SymVal.containsLoanShr, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    dsimp only at hcf
    have : sizeOf f < sizeOf (SymVal.slice et fs) := by have := list_mem_sizeOf_lt hf; simp_wf; omega
    obtain ⟨C, sn, hext⟩ := exists_ctx_extract?_loanShr_of_containsLoanShr f hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.slice et pre C post, sn, by simp [SymValCtx.extract?, hext]⟩
  | .bool _, hc | .int _ _, hc | .char _, hc | .fnDef _, hc | .boxDerefPtr _ _, hc
  | .bot _, hc | .loanMut _ _, hc | .borrowShr _ _, hc | .borrowRes _ _, hc
  | .borrowFake _, hc | .sym _ _, hc | .symB _ _, hc | .ignored _, hc => by
    simp [SymVal.containsLoanShr] at hc
termination_by v => sizeOf v

private theorem exists_ctx_extract?_loanMut_of_containsLoanMut {ℓ : LLBC.Loan} :
    ∀ v : SymVal, v.containsLoanMut ℓ = true →
      ∃ (C : SymValCtx) (ty : SymTy), C.extract? v = some (.loanMut ℓ ty)
  | .loanMut ℓ' ty, hc => by
    simp only [SymVal.containsLoanMut, beq_iff_eq] at hc; subst hc; exact ⟨.hole, ty, rfl⟩
  | .loanShr ℓ' snap, hc => by
    obtain ⟨C, ty, hext⟩ := exists_ctx_extract?_loanMut_of_containsLoanMut snap (by simpa [SymVal.containsLoanMut] using hc)
    exact ⟨.loanShr ℓ' C, ty, by simpa [SymValCtx.extract?] using hext⟩
  | .borrowMut ℓ' inner, hc => by
    obtain ⟨C, ty, hext⟩ := exists_ctx_extract?_loanMut_of_containsLoanMut inner (by simpa [SymVal.containsLoanMut] using hc)
    exact ⟨.borrowMut ℓ' C, ty, by simpa [SymValCtx.extract?] using hext⟩
  | .box inner, hc => by
    obtain ⟨C, ty, hext⟩ := exists_ctx_extract?_loanMut_of_containsLoanMut inner (by simpa [SymVal.containsLoanMut] using hc)
    exact ⟨.box C, ty, by simpa [SymValCtx.extract?] using hext⟩
  | .tuple fs, hc => by
    rw [SymVal.containsLoanMut, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    dsimp only at hcf
    have : sizeOf f < sizeOf (SymVal.tuple fs) := by have := list_mem_sizeOf_lt hf; simp_wf; omega
    obtain ⟨C, ty, hext⟩ := exists_ctx_extract?_loanMut_of_containsLoanMut f hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.tuple pre C post, ty, by simp [SymValCtx.extract?, hext]⟩
  | .variant tid vid d fs, hc => by
    rw [SymVal.containsLoanMut, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    dsimp only at hcf
    have : sizeOf f < sizeOf (SymVal.variant tid vid d fs) := by have := list_mem_sizeOf_lt hf; simp_wf; omega
    obtain ⟨C, ty, hext⟩ := exists_ctx_extract?_loanMut_of_containsLoanMut f hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.variant tid vid d pre C post, ty, by simp [SymValCtx.extract?, hext]⟩
  | .array et fs, hc => by
    rw [SymVal.containsLoanMut, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    dsimp only at hcf
    have : sizeOf f < sizeOf (SymVal.array et fs) := by have := list_mem_sizeOf_lt hf; simp_wf; omega
    obtain ⟨C, ty, hext⟩ := exists_ctx_extract?_loanMut_of_containsLoanMut f hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.array et pre C post, ty, by simp [SymValCtx.extract?, hext]⟩
  | .slice et fs, hc => by
    rw [SymVal.containsLoanMut, List.any_eq_true] at hc; rcases hc with ⟨⟨f, hf⟩, _, hcf⟩
    dsimp only at hcf
    have : sizeOf f < sizeOf (SymVal.slice et fs) := by have := list_mem_sizeOf_lt hf; simp_wf; omega
    obtain ⟨C, ty, hext⟩ := exists_ctx_extract?_loanMut_of_containsLoanMut f hcf
    obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
    exact ⟨.slice et pre C post, ty, by simp [SymValCtx.extract?, hext]⟩
  | .bool _, hc | .int _ _, hc | .char _, hc | .fnDef _, hc | .boxDerefPtr _ _, hc
  | .bot _, hc | .borrowShr _ _, hc | .borrowRes _ _, hc
  | .borrowFake _, hc | .sym _ _, hc | .symB _ _, hc | .ignored _, hc => by
    simp [SymVal.containsLoanMut] at hc
termination_by v => sizeOf v

private theorem symHole_write?_hosted_loanShr_sub {Ω Ω₁ : SymState} {h₀ : SymHole}
    {v_old w : SymVal} (hr : h₀.read? Ω = some v_old) (hw : h₀.write? Ω w = some Ω₁)
    (hw_nol : ∀ ℓ, w.containsLoanShr ℓ = false) :
    ∀ ℓ, SymHoleHostedLoanShr Ω₁ ℓ → SymHoleHostedLoanShr Ω ℓ := by
  intro ℓ ⟨h₁, snap, hr₁⟩
  rcases symHole_write?_dest hr hw with
    ⟨x, v_root, _, hx, rfl, rfl⟩ | ⟨u, v_root, _, hu, rfl, rfl⟩
  · cases h₁ with
    | localHole y C₁ =>
      by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr₁
        rw [SymValCtx.extract?_eq_some_iff] at hr₁
        have hm := (mem_shrLoansInVal_plug h₀.ctx w ℓ).mp (by
          rw [hr₁]; exact (mem_shrLoansInVal_plug C₁ (.loanShr ℓ snap) ℓ).mpr
            (Or.inr (by simp [shrLoansInVal])))
        have hctx : ℓ ∈ shrLoansInCtx h₀.ctx := hm.elim id fun hm' => by
          rw [mem_shrLoansInVal_iff, hw_nol ℓ] at hm'; cases hm'
        have hc_old : (h₀.ctx.plug v_old).containsLoanShr ℓ = true :=
          (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug h₀.ctx v_old ℓ).mpr (Or.inl hctx))
        obtain ⟨C_old, sn_old, hext⟩ := exists_ctx_extract?_loanShr_of_containsLoanShr (h₀.ctx.plug v_old) hc_old
        exact ⟨.localHole y C_old, sn_old, by simp [SymHole.read?, hx, hext]⟩
      · exact ⟨.localHole y C₁, snap, by
          rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr₁⟩
    | anonHole u₁ C₁ => exact ⟨.anonHole u₁ C₁, snap, hr₁⟩
  · cases h₁ with
    | localHole y C₁ => exact ⟨.localHole y C₁, snap, hr₁⟩
    | anonHole u₁ C₁ =>
      by_cases huu : u₁ = u
      · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr₁
        rw [SymValCtx.extract?_eq_some_iff] at hr₁
        have hm := (mem_shrLoansInVal_plug h₀.ctx w ℓ).mp (by
          rw [hr₁]; exact (mem_shrLoansInVal_plug C₁ (.loanShr ℓ snap) ℓ).mpr
            (Or.inr (by simp [shrLoansInVal])))
        have hctx : ℓ ∈ shrLoansInCtx h₀.ctx := hm.elim id fun hm' => by
          rw [mem_shrLoansInVal_iff, hw_nol ℓ] at hm'; cases hm'
        have hc_old : (h₀.ctx.plug v_old).containsLoanShr ℓ = true :=
          (mem_shrLoansInVal_iff ℓ _).mp ((mem_shrLoansInVal_plug h₀.ctx v_old ℓ).mpr (Or.inl hctx))
        obtain ⟨C_old, sn_old, hext⟩ := exists_ctx_extract?_loanShr_of_containsLoanShr (h₀.ctx.plug v_old) hc_old
        exact ⟨.anonHole u₁ C_old, sn_old, by simp [SymHole.read?, hu, hext]⟩
      · exact ⟨.anonHole u₁ C₁, snap, by
          rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hr₁⟩

private theorem symHole_write?_hosted_loanMut_sub {Ω Ω₁ : SymState} {h₀ : SymHole}
    {v_old w : SymVal} (hr : h₀.read? Ω = some v_old) (hw : h₀.write? Ω w = some Ω₁)
    (hw_nom : ∀ ℓ, w.containsLoanMut ℓ = false) :
    ∀ ℓ, SymHoleHostedLoanMut Ω₁ ℓ → SymHoleHostedLoanMut Ω ℓ := by
  intro ℓ ⟨h₁, ty, hr₁⟩
  rcases symHole_write?_dest hr hw with
    ⟨x, v_root, _, hx, rfl, rfl⟩ | ⟨u, v_root, _, hu, rfl, rfl⟩
  · cases h₁ with
    | localHole y C₁ =>
      by_cases hyx : y = x
      · subst hyx; simp only [SymHole.read?, SymState.getLocal?_setLocal_self] at hr₁
        rw [SymValCtx.extract?_eq_some_iff] at hr₁
        have hm := (mem_mutLoansInVal_plug h₀.ctx w ℓ).mp (by
          rw [hr₁]; exact (mem_mutLoansInVal_plug C₁ (.loanMut ℓ ty) ℓ).mpr
            (Or.inr ((mem_mutLoansInVal_iff ℓ (.loanMut ℓ ty)).mpr (by simp [SymVal.containsLoanMut]))))
        have hctx : ℓ ∈ mutLoansInCtx h₀.ctx := hm.elim id fun hm' => by
          rw [mem_mutLoansInVal_iff, hw_nom ℓ] at hm'; cases hm'
        have hc_old : (h₀.ctx.plug v_old).containsLoanMut ℓ = true :=
          (mem_mutLoansInVal_iff ℓ _).mp ((mem_mutLoansInVal_plug h₀.ctx v_old ℓ).mpr (Or.inl hctx))
        obtain ⟨C_old, ty_old, hext⟩ := exists_ctx_extract?_loanMut_of_containsLoanMut (h₀.ctx.plug v_old) hc_old
        exact ⟨.localHole y C_old, ty_old, by simp [SymHole.read?, hx, hext]⟩
      · exact ⟨.localHole y C₁, ty, by
          rwa [SymHole.read?, SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hr₁⟩
    | anonHole u₁ C₁ => exact ⟨.anonHole u₁ C₁, ty, hr₁⟩
  · cases h₁ with
    | localHole y C₁ => exact ⟨.localHole y C₁, ty, hr₁⟩
    | anonHole u₁ C₁ =>
      by_cases huu : u₁ = u
      · subst huu; simp only [SymHole.read?, SymState.getAnon?_setAnon_self] at hr₁
        rw [SymValCtx.extract?_eq_some_iff] at hr₁
        have hm := (mem_mutLoansInVal_plug h₀.ctx w ℓ).mp (by
          rw [hr₁]; exact (mem_mutLoansInVal_plug C₁ (.loanMut ℓ ty) ℓ).mpr
            (Or.inr ((mem_mutLoansInVal_iff ℓ (.loanMut ℓ ty)).mpr (by simp [SymVal.containsLoanMut]))))
        have hctx : ℓ ∈ mutLoansInCtx h₀.ctx := hm.elim id fun hm' => by
          rw [mem_mutLoansInVal_iff, hw_nom ℓ] at hm'; cases hm'
        have hc_old : (h₀.ctx.plug v_old).containsLoanMut ℓ = true :=
          (mem_mutLoansInVal_iff ℓ _).mp ((mem_mutLoansInVal_plug h₀.ctx v_old ℓ).mpr (Or.inl hctx))
        obtain ⟨C_old, ty_old, hext⟩ := exists_ctx_extract?_loanMut_of_containsLoanMut (h₀.ctx.plug v_old) hc_old
        exact ⟨.anonHole u₁ C_old, ty_old, by simp [SymHole.read?, hu, hext]⟩
      · exact ⟨.anonHole u₁ C₁, ty, by
          rwa [SymHole.read?, SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hr₁⟩

/-- `RootLoanMapInj` preservation across `expandSymRefMut` (`RootLoanMapInj.alias_update`)
    mapping fresh virtual loan `ℓ ↦ wit.L ℓ_old`. -/
theorem rootLoanMapInj_expandSymRefMut
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy} {ℓ ℓ_old : LLBC.Loan} {aid : AbsId}
    (hinj : RootLoanMapInj ext Ω sglob L)
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hfreshLoan : Ω.LoanFresh ℓ)
    (hnotExtMut : ℓ ∉ ext.mutLoans)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁) :
    let A_mut := expandRefMutAbs aid ρ σ innerTy ℓ
    let Ω' := Ω₁.pushAbs A_mut
    let L' := fun ℓ' => if ℓ' == ℓ then L ℓ_old else L ℓ'
    RootLoanMapInj ext Ω' sglob L' := by
  intro A_mut Ω' L'
  have hsh_sub : ∀ ℓ₀, SymHoleHostedLoanShr Ω' ℓ₀ → SymHoleHostedLoanShr Ω ℓ₀ := fun ℓ₀ ⟨h₁, snap, hr₁⟩ =>
    symHole_write?_hosted_loanShr_sub hlook hupd (fun _ => by simp [SymVal.containsLoanShr]) ℓ₀ ⟨h₁, snap, hr₁⟩
  have hmu_sub : ∀ ℓ₀, SymHoleHostedLoanMut Ω' ℓ₀ → SymHoleHostedLoanMut Ω ℓ₀ := fun ℓ₀ ⟨h₁, ty, hr₁⟩ =>
    symHole_write?_hosted_loanMut_sub hlook hupd (fun _ => by simp [SymVal.containsLoanMut]) ℓ₀ ⟨h₁, ty, hr₁⟩
  have hstat_sub : ∀ ℓ₀ ty, Ω'.getStaticLoan? ℓ₀ = some ty → Ω.getStaticLoan? ℓ₀ = some ty := by
    intro ℓ₀ ty hs; dsimp only [Ω', SymState.getStaticLoan?] at hs
    rw [SymState.pushAbs_staticLoans] at hs
    simpa only [SymState.getStaticLoan?, ← SymHole.write?_staticLoans_eq hupd] using hs
  have hext_sub : ∀ ℓ₀, ExtMutInNonEndAbs ext Ω' ℓ₀ → ExtMutInNonEndAbs ext Ω ℓ₀ := by
    rintro ℓ₀ ⟨hm, A, hA, hc, hb⟩
    simp only [Ω', SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton] at hA
    rcases hA with hA | rfl
    · exact ⟨hm, A, hA, hc, hb⟩
    · simp only [A_mut, expandRefMutAbs] at hc; cases hc
  have hnotRoot : ¬ IsPhysicalRootLoan ext Ω' ℓ := by
    rintro (hsh | hst | hmu | ⟨hm, _⟩)
    · obtain ⟨h₀, _, hr₀⟩ := hsh_sub ℓ hsh
      exact hfreshLoan (SymState.containsLoan_of_containsLoanShr
        (reorgWF_loanTarget_containsLoanShr (t := .symHole h₀) hr₀ (by simp [SymVal.containsLoanShr])))
    · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hst
      exact hfreshLoan (Or.inr (Or.inr (Or.inl (by rw [hstat_sub ℓ ty hty]; rfl))))
    · obtain ⟨h₀, _, hr₀⟩ := hmu_sub ℓ hmu
      exact hfreshLoan (SymState.containsLoan_of_containsLoanMut
        (reorgWF_loanTarget_containsLoanMut (t := .symHole h₀) hr₀ (by simp [SymVal.containsLoanMut])))
    · exact hnotExtMut hm
  exact hinj.alias_update ℓ ℓ_old hnotRoot
    (fun ℓ₀ h => h.elim (fun h1 => Or.inl (hsh_sub ℓ₀ h1))
      (fun h2 => h2.elim (fun h2' => Or.inr (Or.inl (by
        obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp h2'
        simp [hstat_sub ℓ₀ ty hty])))
        (fun h3 => h3.elim (fun h3' => Or.inr (Or.inr (Or.inl (hmu_sub ℓ₀ h3'))))
          (fun h4 => Or.inr (Or.inr (Or.inr (hext_sub ℓ₀ h4)))))))
    (fun ℓ₀ hns => hns.elim (fun h1 => Or.inl (hsh_sub ℓ₀ h1))
      (fun h2 => h2.elim (fun h2' => Or.inr (Or.inl (hmu_sub ℓ₀ h2')))
        (fun h3 => Or.inr (Or.inr (hext_sub ℓ₀ h3)))))
    hstat_sub

private theorem rer_containsBorrowMut_plug_sub (C : SymValCtx) (v_old w : SymVal) (ℓ₀ : LLBC.Loan)
    (hsub : w.containsBorrowMut ℓ₀ = true → v_old.containsBorrowMut ℓ₀ = true)
    (hc : (C.plug w).containsBorrowMut ℓ₀ = true) :
    (C.plug v_old).containsBorrowMut ℓ₀ = true := by
  induction C with
  | hole => exact hsub hc
  | box C' ih =>
    rw [SymValCtx.plug, SymVal.containsBorrowMut] at hc ⊢
    exact ih hc
  | loanShr _ C' ih =>
    rw [SymValCtx.plug, SymVal.containsBorrowMut] at hc ⊢
    exact ih hc
  | borrowMut _ _ ih =>
    simp only [SymValCtx.plug, SymVal.containsBorrowMut, Bool.or_eq_true] at hc ⊢
    exact hc.imp_right ih
  | tuple pre _ post ih | variant _ _ _ pre _ post ih | array _ pre _ post ih | slice _ pre _ post ih =>
    simp only [SymValCtx.plug, SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, _root_.true_and,
      Subtype.exists, List.mem_append, List.mem_cons] at hc ⊢
    rcases hc with ⟨x, hx | rfl | hx, hcx⟩
    · exact ⟨x, Or.inl hx, hcx⟩
    · exact ⟨_, Or.inr (Or.inl rfl), ih hcx⟩
    · exact ⟨x, Or.inr (Or.inr hx), hcx⟩

/-- Phase-2 `ExtRootLoanMapInj` preservation across `expandSymRefMut` (`[P1-RER-2]`). -/
theorem extRootLoanMapInj_expandSymRefMut
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy} {ℓ ℓ_old : LLBC.Loan} {aid : AbsId}
    (hinj : ExtRootLoanMapInj ext Ω sglob L)
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hfreshLoan : Ω.LoanFresh ℓ)
    (hnotExtMut : ℓ ∉ ext.mutLoans)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁) :
    let A_mut := expandRefMutAbs aid ρ σ innerTy ℓ
    let Ω' := Ω₁.pushAbs A_mut
    let L' := fun ℓ' => if ℓ' == ℓ then L ℓ_old else L ℓ'
    ExtRootLoanMapInj ext Ω' sglob L' := by
  intro A_mut Ω' L'
  have hsh_sub : ∀ ℓ₀, SymHoleHostedLoanShr Ω' ℓ₀ → SymHoleHostedLoanShr Ω ℓ₀ := fun ℓ₀ ⟨h₁, snap, hr₁⟩ =>
    symHole_write?_hosted_loanShr_sub hlook hupd (fun _ => by simp [SymVal.containsLoanShr]) ℓ₀ ⟨h₁, snap, hr₁⟩
  have hmu_sub : ∀ ℓ₀, SymHoleHostedLoanMut Ω' ℓ₀ → SymHoleHostedLoanMut Ω ℓ₀ := fun ℓ₀ ⟨h₁, ty, hr₁⟩ =>
    symHole_write?_hosted_loanMut_sub hlook hupd (fun _ => by simp [SymVal.containsLoanMut]) ℓ₀ ⟨h₁, ty, hr₁⟩
  have hstat_sub : ∀ e ∈ sglob.entries, ∀ ty, Ω'.getStaticLoan? e.staticLoan = some ty →
      Ω.getStaticLoan? e.staticLoan = some ty := fun e _ ty hs => by
    dsimp only [Ω', SymState.getStaticLoan?] at hs
    rw [SymState.pushAbs_staticLoans] at hs
    simpa only [SymState.getStaticLoan?, ← SymHole.write?_staticLoans_eq hupd] using hs
  have hext_sub : ∀ ℓ₀, ExtMutInState ext Ω' ℓ₀ → ExtMutInState ext Ω ℓ₀ := fun ℓ₀ ⟨hm, hb⟩ => by
    refine ⟨hm, ?_⟩
    have hne : ℓ ≠ ℓ₀ := fun hEq => hnotExtMut (hEq ▸ hm)
    rcases symHole_write?_dest hlook hupd with
      ⟨x, _, _, hx, rfl, hΩ₁⟩ | ⟨u, _, _, hu, rfl, hΩ₁⟩
    · rcases hb with ⟨y, vy, hy, hvy⟩ | ⟨u', vu', hu', hvu⟩ | ⟨B, hB, hba⟩
      · dsimp only [Ω', SymState.getLocal?] at hy
        rw [SymState.pushAbs_locals, hΩ₁] at hy
        change (Ω.setLocal x (.live (h.ctx.plug (.borrowMut ℓ (.sym σ_in innerTy))))).getLocal? y = some (.live vy) at hy
        by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
          subst hy
          exact Or.inl ⟨y, _, hx, rer_containsBorrowMut_plug_sub h.ctx _ _ ℓ₀
            (fun hc => by
              simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hc
              rcases hc with hEq | hf
              · exact absurd hEq.symm hne
              · cases hf) hvy⟩
        · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
          exact Or.inl ⟨y, vy, hy, hvy⟩
      · dsimp only [Ω', SymState.getAnon?] at hu'
        rw [SymState.pushAbs_anons, hΩ₁] at hu'
        exact Or.inr (Or.inl ⟨u', vu', hu', hvu⟩)
      · simp only [Ω', SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact Or.inr (Or.inr ⟨B, hB, hba⟩)
        · simp [A_mut, expandRefMutAbs, RegionAbs.containsBorrowMut, AbsProjEntry.containsBorrowMut] at hba
    · rcases hb with ⟨y, vy, hy, hvy⟩ | ⟨u', vu', hu', hvu⟩ | ⟨B, hB, hba⟩
      · dsimp only [Ω', SymState.getLocal?] at hy
        rw [SymState.pushAbs_locals, hΩ₁] at hy
        exact Or.inl ⟨y, vy, hy, hvy⟩
      · dsimp only [Ω', SymState.getAnon?] at hu'
        rw [SymState.pushAbs_anons, hΩ₁] at hu'
        change (Ω.setAnon u (h.ctx.plug (.borrowMut ℓ (.sym σ_in innerTy)))).getAnon? u' = some vu' at hu'
        by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          exact Or.inr (Or.inl ⟨u', _, hu, rer_containsBorrowMut_plug_sub h.ctx _ _ ℓ₀
            (fun hc => by
              simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hc
              rcases hc with hEq | hf
              · exact absurd hEq.symm hne
              · cases hf) hvu⟩)
        · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'
          exact Or.inr (Or.inl ⟨u', vu', hu', hvu⟩)
      · simp only [Ω', SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton] at hB
        rcases hB with hB | rfl
        · exact Or.inr (Or.inr ⟨B, hB, hba⟩)
        · simp [A_mut, expandRefMutAbs, RegionAbs.containsBorrowMut, AbsProjEntry.containsBorrowMut] at hba
  have habs_shr_sub : ∀ ℓ₀, AbsHostedLoanShr Ω' ℓ₀ → AbsHostedLoanShr Ω ℓ₀ := fun ℓ₀ ⟨B, hB, sn, hsn⟩ => by
    simp only [Ω', SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton] at hB
    rcases hB with hB | rfl
    · exact ⟨B, hB, sn, hsn⟩
    · simp only [A_mut, expandRefMutAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hsn
      rcases hsn with h0 | h0 <;> cases h0
  have hnotRoot : ¬ IsExtPhysicalRootLoan ext Ω' sglob ℓ := by
    rintro (hsh | ⟨e, _, rfl, hs⟩ | hmu | ⟨hm, _⟩)
    · obtain ⟨h₀, _, hr₀⟩ := hsh_sub ℓ hsh
      exact hfreshLoan (SymState.containsLoan_of_containsLoanShr
        (reorgWF_loanTarget_containsLoanShr (t := .symHole h₀) hr₀ (by simp [SymVal.containsLoanShr])))
    · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hs
      have hs0 := hstat_sub e ‹_› ty hty
      exact hfreshLoan (Or.inr (Or.inr (Or.inl (by simp [hs0]))))
    · obtain ⟨h₀, _, hr₀⟩ := hmu_sub ℓ hmu
      exact hfreshLoan (SymState.containsLoan_of_containsLoanMut
        (reorgWF_loanTarget_containsLoanMut (t := .symHole h₀) hr₀ (by simp [SymVal.containsLoanMut])))
    · exact hnotExtMut hm
  have hnotAbs : ¬ AbsHostedLoanShr Ω' ℓ := fun ha => by
    obtain ⟨B, hB, sn, hsn⟩ := habs_shr_sub ℓ ha
    exact hfreshLoan (SymState.containsLoan_of_containsLoanShr
      (Or.inr (Or.inr (Or.inr ⟨B, hB, List.any_eq_true.mpr ⟨.loanShr ℓ sn, hsn, by simp [AbsProjEntry.containsLoanShr]⟩⟩))))
  exact hinj.alias_update ℓ ℓ_old hnotRoot hnotAbs
    (fun ℓ₀ hr => by
      rcases hr with h1 | ⟨e, he, hid, hs⟩ | h3 | h4
      · exact Or.inl (hsh_sub ℓ₀ h1)
      · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hs
        rw [← hid] at hty
        exact Or.inr (Or.inl ⟨e, he, hid, by rw [← hid, hstat_sub e he ty hty]; rfl⟩)
      · exact Or.inr (Or.inr (Or.inl (hmu_sub ℓ₀ h3)))
      · exact Or.inr (Or.inr (Or.inr (hext_sub ℓ₀ h4))))
    (fun ℓ₀ hns => by
      rcases hns with h1 | h2 | h3
      · exact Or.inl (hsh_sub ℓ₀ h1)
      · exact Or.inr (Or.inl (hmu_sub ℓ₀ h2))
      · exact Or.inr (Or.inr (hext_sub ℓ₀ h3)))
    hsh_sub habs_shr_sub hstat_sub

private theorem rer_replaceWithVal?_locals_eq_of_absHole {Ω Ω' : SymState}
    {aid : AbsId} {idx : Nat} {C : SymValCtx} {w : SymVal}
    (h : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω w = some Ω') : Ω'.locals = Ω.locals := by
  simp only [SymLoanTarget.replaceWithVal?] at h
  cases hfa : Ω.findAbs? aid <;> simp only [hfa] at h <;> try contradiction
  rename_i A; cases he : A.entries[idx]? <;> simp only [he] at h <;> try contradiction
  rename_i e; cases hv : e.loanVal? <;> simp only [hv] at h <;> try contradiction
  split at h <;> try contradiction
  cases C <;> simp only [Option.map_eq_some_iff] at h
  · rcases h with ⟨es, _, rfl⟩; rfl
  all_goals (rcases h with ⟨e', _, rfl⟩; rfl)

private theorem rer_replaceWithVal?_anons_eq_of_absHole {Ω Ω' : SymState}
    {aid : AbsId} {idx : Nat} {C : SymValCtx} {w : SymVal}
    (h : (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω w = some Ω') : Ω'.anons = Ω.anons := by
  simp only [SymLoanTarget.replaceWithVal?] at h
  cases hfa : Ω.findAbs? aid <;> simp only [hfa] at h <;> try contradiction
  rename_i A; cases he : A.entries[idx]? <;> simp only [he] at h <;> try contradiction
  rename_i e; cases hv : e.loanVal? <;> simp only [hv] at h <;> try contradiction
  split at h <;> try contradiction
  cases C <;> simp only [Option.map_eq_some_iff] at h
  · rcases h with ⟨es, _, rfl⟩; rfl
  all_goals (rcases h with ⟨e', _, rfl⟩; rfl)

private theorem rer_replaceWithVal?_absHole_nonHole {Ω Ω₁ : SymState}
    {aid₀ : AbsId} {idx : Nat} {C : SymValCtx} {v_old w : SymVal}
    (hlook : (SymLoanTarget.absHole aid₀ idx C).read? Ω = some v_old)
    (hC_ne : C ≠ .hole)
    (hupd : (SymLoanTarget.absHole aid₀ idx C).replaceWithVal? Ω w = some Ω₁) :
    ∃ (A₀ : RegionAbs) (e₀ e_new : AbsProjEntry),
      Ω.findAbs? aid₀ = some A₀ ∧ A₀.entries[idx]? = some e₀ ∧
      Ω₁ = Ω.updateAbsEntries aid₀ (A₀.entries.set idx e_new) ∧
      ((∃ ℓ_b C', C = .borrowMut ℓ_b C' ∧ e₀ = .borrowMut ℓ_b (C'.plug v_old) ∧
          e_new = .borrowMut ℓ_b (C'.plug w)) ∨
       (∃ ℓ_s C', C = .loanShr ℓ_s C' ∧ e₀ = .loanShr ℓ_s (C'.plug v_old) ∧
          e_new = .loanShr ℓ_s (C'.plug w))) := by
  dsimp only [SymLoanTarget.read?] at hlook
  dsimp only [SymLoanTarget.replaceWithVal?] at hupd
  cases hfa : Ω.findAbs? aid₀ <;> simp only [hfa] at hlook hupd <;> try contradiction
  rename_i A₀
  cases hge : A₀.entries[idx]? <;> simp only [hge] at hlook hupd <;> try contradiction
  rename_i e₀
  cases hlv : e₀.loanVal? <;> simp only [hlv] at hlook hupd <;> try contradiction
  rename_i v_root; dsimp only [Option.bind_some] at hlook hupd
  rw [SymValCtx.extract?_eq_some_iff] at hlook
  split at hupd <;> try contradiction
  cases C with
  | hole => exact absurd rfl hC_ne
  | borrowMut ℓ_c C' =>
    simp only [Option.map_eq_some_iff] at hupd
    rcases hupd with ⟨e_new, he_new, hΩ₁⟩
    cases e₀ <;> simp [AbsProjEntry.loanVal?] at hlv
    · subst hlv; simp [SymValCtx.plug] at hlook
    · subst hlv; simp only [SymValCtx.plug, SymVal.borrowMut.injEq] at hlook he_new
      rcases hlook with ⟨rfl, rfl⟩
      simp only [Option.some.injEq] at he_new; subst he_new
      exact ⟨A₀, _, _, rfl, hge, hΩ₁.symm, Or.inl ⟨_, C', rfl, rfl, rfl⟩⟩
    · subst hlv; simp [SymValCtx.plug] at hlook
    · subst hlv; simp [SymValCtx.plug] at hlook
  | loanShr ℓ_c C' =>
    simp only [Option.map_eq_some_iff] at hupd
    rcases hupd with ⟨e_new, he_new, hΩ₁⟩
    cases e₀ <;> simp [AbsProjEntry.loanVal?] at hlv
    · subst hlv; simp [SymValCtx.plug] at hlook
    · subst hlv; simp [SymValCtx.plug] at hlook
    · subst hlv; simp only [SymValCtx.plug, SymVal.loanShr.injEq] at hlook he_new
      rcases hlook with ⟨rfl, rfl⟩
      simp only [Option.some.injEq] at he_new; subst he_new
      exact ⟨A₀, _, _, rfl, hge, hΩ₁.symm, Or.inr ⟨_, C', rfl, rfl, rfl⟩⟩
    · subst hlv; simp [SymValCtx.plug] at hlook
  | box C' | tuple _ C' _ | variant _ _ _ _ C' _ | array _ _ C' _ | slice _ _ C' _ =>
    cases e₀ <;> simp [AbsProjEntry.loanVal?] at hlv <;> (subst hlv; simp [SymValCtx.plug] at hlook)

/-- Phase-2 `ExtRootLoanMapInj` preservation across `expandSymRefShr` (`[P1-RER-2]`). -/
theorem extRootLoanMapInj_expandSymRefShr
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {ext : ExtSigEnv} {Ω Ω₁ : SymState}
    {sglob : StaticGlobalEnv T GF Eff pc} {L : LLBC.Loan → LLBC.Loan}
    {t : SymLoanTarget} {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy}
    {ℓ ℓ_phys : LLBC.Loan} {aid : AbsId}
    (hinj : ExtRootLoanMapInj ext Ω sglob L)
    (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
    (hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
    (hfreshLoan : Ω.LoanFresh ℓ)
    (hphysSymFresh : ∀ ℓ₀, SymHoleHostedLoanShr Ω ℓ₀ → L ℓ₀ ≠ ℓ_phys)
    (hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁) :
    let Ω_mid := { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
      { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
    let Ω' := Ω_mid.pushAbs (expandRefShrAbs aid ρ σ σ_in innerTy ℓ)
    let L' := fun ℓ' => if ℓ' == ℓ then ℓ_phys else L ℓ'
    ExtRootLoanMapInj ext Ω' sglob L' := by
  intro Ω_mid Ω' L'
  have hstat_eq : Ω'.staticLoans = Ω.staticLoans := by
    simpa [Ω', Ω_mid, SymState.pushAbs_staticLoans] using SymLoanTarget.replaceWithVal?_staticLoans_eq hupd
  have hstat_sub : ∀ e ∈ sglob.entries, ∀ ty, Ω'.getStaticLoan? e.staticLoan = some ty →
      Ω.getStaticLoan? e.staticLoan = some ty := fun e _ ty hs => by
    simpa [SymState.getStaticLoan?, hstat_eq] using hs
  have hsh_sub : ∀ ℓ₀, SymHoleHostedLoanShr Ω' ℓ₀ → SymHoleHostedLoanShr Ω ℓ₀ := fun ℓ₀ ⟨h₁, snap, hr₁⟩ => by
    cases h_t : t with
    | symHole h =>
      rw [h_t] at hlook hupd
      have hr₁' : h₁.read? Ω₁ = some (.loanShr ℓ₀ snap) := by
        cases h₁ <;> simpa [Ω', Ω_mid, SymHole.read?, SymState.getLocal?, SymState.getAnon?] using hr₁
      exact symHole_write?_hosted_loanShr_sub hlook hupd (fun _ => by simp [SymVal.containsLoanShr]) ℓ₀ ⟨h₁, snap, hr₁'⟩
    | absHole aid₀ idx C =>
      rw [h_t] at hupd
      have hloc := rer_replaceWithVal?_locals_eq_of_absHole hupd
      have han := rer_replaceWithVal?_anons_eq_of_absHole hupd
      exact ⟨h₁, snap, by
        cases h₁ <;> simpa [Ω', Ω_mid, SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] using hr₁⟩
  have hmu_sub : ∀ ℓ₀, SymHoleHostedLoanMut Ω' ℓ₀ → SymHoleHostedLoanMut Ω ℓ₀ := fun ℓ₀ ⟨h₁, ty, hr₁⟩ => by
    cases h_t : t with
    | symHole h =>
      rw [h_t] at hlook hupd
      have hr₁' : h₁.read? Ω₁ = some (.loanMut ℓ₀ ty) := by
        cases h₁ <;> simpa [Ω', Ω_mid, SymHole.read?, SymState.getLocal?, SymState.getAnon?] using hr₁
      exact symHole_write?_hosted_loanMut_sub hlook hupd (fun _ => by simp [SymVal.containsLoanMut]) ℓ₀ ⟨h₁, ty, hr₁'⟩
    | absHole aid₀ idx C =>
      rw [h_t] at hupd
      have hloc := rer_replaceWithVal?_locals_eq_of_absHole hupd
      have han := rer_replaceWithVal?_anons_eq_of_absHole hupd
      exact ⟨h₁, ty, by
        cases h₁ <;> simpa [Ω', Ω_mid, SymHole.read?, SymState.getLocal?, SymState.getAnon?, hloc, han] using hr₁⟩
  have hexp_entries_bm : ∀ {es : List AbsProjEntry} {e' : AbsProjEntry} {ℓ₀ : LLBC.Loan},
      e' ∈ expandSymRefShrInEntries σ σ_in ρ innerTy es → e'.containsBorrowMut ℓ₀ = true →
      ∃ e ∈ es, e.containsBorrowMut ℓ₀ = true := by
    intro es e' ℓ₀ hm hc
    rw [expandSymRefShrInEntries_eq_flatMap, List.mem_flatMap] at hm
    rcases hm with ⟨e, he, hm_step⟩
    refine ⟨e, he, ?_⟩
    cases e with
    | projLoans σ' ty' R' =>
      dsimp only [expandSymRefShrStep] at hm_step
      by_cases hσ : σ' = σ
      · subst hσ; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append] at hm_step
        rcases hm_step with h1 | h2
        · split at h1
          · simp only [List.mem_singleton] at h1; subst h1; simp [AbsProjEntry.containsBorrowMut] at hc
          · cases h1
        · split at h2
          · split at h2
            · cases h2
            · simp only [List.mem_singleton] at h2; subst h2; simp [AbsProjEntry.containsBorrowMut] at hc
          · cases h2
      · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hm_step
        subst hm_step; simp [AbsProjEntry.containsBorrowMut] at hc
    | symProj σ' ty' R' isL =>
      cases isL with
      | false => simp only [expandSymRefShrStep, List.mem_singleton] at hm_step; subst hm_step; exact hc
      | true =>
        dsimp only [expandSymRefShrStep] at hm_step
        by_cases hσ : σ' = σ
        · subst hσ; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append] at hm_step
          rcases hm_step with h1 | h2
          · split at h1
            · simp only [List.mem_singleton] at h1; subst h1; simp [AbsProjEntry.containsBorrowMut] at hc
            · cases h1
          · split at h2
            · split at h2
              · cases h2
              · simp only [List.mem_singleton] at h2; subst h2; simp [AbsProjEntry.containsBorrowMut] at hc
            · cases h2
        · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hm_step
          subst hm_step; simp [AbsProjEntry.containsBorrowMut] at hc
    | _ => simp only [expandSymRefShrStep, List.mem_singleton] at hm_step; subst hm_step; exact hc
  have hexp_entries_shr : ∀ {es : List AbsProjEntry} {sn' : SymVal} {ℓ₀ : LLBC.Loan},
      AbsProjEntry.loanShr ℓ₀ sn' ∈ expandSymRefShrInEntries σ σ_in ρ innerTy es →
      ∃ sn, AbsProjEntry.loanShr ℓ₀ sn ∈ es := by
    intro es sn' ℓ₀ hm
    rw [expandSymRefShrInEntries_eq_flatMap, List.mem_flatMap] at hm
    rcases hm with ⟨e, he, hm_step⟩
    cases e with
    | projLoans σ' ty' R' =>
      dsimp only [expandSymRefShrStep] at hm_step
      by_cases hσ : σ' = σ
      · subst hσ; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append] at hm_step
        rcases hm_step with h1 | h2
        · split at h1
          · simp only [List.mem_singleton] at h1; cases h1
          · cases h1
        · split at h2
          · split at h2
            · cases h2
            · simp only [List.mem_singleton] at h2; cases h2
          · cases h2
      · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hm_step; cases hm_step
    | symProj σ' ty' R' isL =>
      cases isL with
      | false => simp only [expandSymRefShrStep, List.mem_singleton] at hm_step; cases hm_step
      | true =>
        dsimp only [expandSymRefShrStep] at hm_step
        by_cases hσ : σ' = σ
        · subst hσ; simp only [beq_self_eq_true, ↓reduceIte, List.mem_append] at hm_step
          rcases hm_step with h1 | h2
          · split at h1
            · simp only [List.mem_singleton] at h1; cases h1
            · cases h1
          · split at h2
            · split at h2
              · cases h2
              · simp only [List.mem_singleton] at h2; cases h2
            · cases h2
        · simp only [beq_false_of_ne hσ, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hm_step; cases hm_step
    | loanShr _ sn =>
      dsimp only [expandSymRefShrStep] at hm_step
      have hEq := List.mem_singleton.mp hm_step
      injection hEq with h1 h2
      subst h1; subst h2
      exact ⟨_, he⟩
    | _ => simp only [expandSymRefShrStep, List.mem_singleton] at hm_step; cases hm_step
  have hext_sub : ∀ ℓ₀, ExtMutInState ext Ω' ℓ₀ → ExtMutInState ext Ω ℓ₀ := fun ℓ₀ ⟨hm, hb⟩ => by
    refine ⟨hm, ?_⟩
    cases h_t : t with
    | symHole h =>
      rw [h_t] at hlook hupd
      rcases symHole_write?_dest hlook hupd with
        ⟨x, _, _, hx, rfl, hΩ₁⟩ | ⟨u, _, _, hu, rfl, hΩ₁⟩
      · rcases hb with ⟨y, vy, hy, hvy⟩ | ⟨u', vu', hu', hvu⟩ | ⟨B, hB, hba⟩
        · dsimp only [Ω', Ω_mid, SymState.getLocal?] at hy
          rw [SymState.pushAbs_locals, hΩ₁] at hy
          change (Ω.setLocal x (.live (h.ctx.plug (.borrowShr ℓ innerTy)))).getLocal? y = some (.live vy) at hy
          by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
            subst hy
            exact Or.inl ⟨y, _, hx, rer_containsBorrowMut_plug_sub h.ctx _ _ ℓ₀
              (fun h1 => by simp [SymVal.containsBorrowMut] at h1) hvy⟩
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
            exact Or.inl ⟨y, vy, hy, hvy⟩
        · dsimp only [Ω', Ω_mid, SymState.getAnon?] at hu'
          rw [SymState.pushAbs_anons, hΩ₁] at hu'
          exact Or.inr (Or.inl ⟨u', vu', hu', hvu⟩)
        · simp only [Ω', Ω_mid, SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton,
            List.mem_map] at hB
          rcases hB with ⟨B₀, hB₀, rfl⟩ | rfl
          · rw [RegionAbs.containsBorrowMut, List.any_eq_true] at hba
            rcases hba with ⟨e', he', hc'⟩
            obtain ⟨e, he, hc⟩ := hexp_entries_bm he' hc'
            exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)
          · dsimp only [expandRefShrAbs, RegionAbs.containsBorrowMut] at hba
            simp only [List.any_cons, List.any_nil, Bool.or_false, AbsProjEntry.containsBorrowMut, SymVal.mkSym] at hba
            split at hba <;> simp [SymVal.containsBorrowMut] at hba
      · rcases hb with ⟨y, vy, hy, hvy⟩ | ⟨u', vu', hu', hvu⟩ | ⟨B, hB, hba⟩
        · dsimp only [Ω', Ω_mid, SymState.getLocal?] at hy
          rw [SymState.pushAbs_locals, hΩ₁] at hy
          exact Or.inl ⟨y, vy, hy, hvy⟩
        · dsimp only [Ω', Ω_mid, SymState.getAnon?] at hu'
          rw [SymState.pushAbs_anons, hΩ₁] at hu'
          change (Ω.setAnon u (h.ctx.plug (.borrowShr ℓ innerTy))).getAnon? u' = some vu' at hu'
          by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
            exact Or.inr (Or.inl ⟨u', _, hu, rer_containsBorrowMut_plug_sub h.ctx _ _ ℓ₀
              (fun h1 => by simp [SymVal.containsBorrowMut] at h1) hvu⟩)
          · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'
            exact Or.inr (Or.inl ⟨u', vu', hu', hvu⟩)
        · simp only [Ω', Ω_mid, SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton,
            List.mem_map] at hB
          rcases hB with ⟨B₀, hB₀, rfl⟩ | rfl
          · rw [RegionAbs.containsBorrowMut, List.any_eq_true] at hba
            rcases hba with ⟨e', he', hc'⟩
            obtain ⟨e, he, hc⟩ := hexp_entries_bm he' hc'
            exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e, he, hc⟩⟩)
          · dsimp only [expandRefShrAbs, RegionAbs.containsBorrowMut] at hba
            simp only [List.any_cons, List.any_nil, Bool.or_false, AbsProjEntry.containsBorrowMut, SymVal.mkSym] at hba
            split at hba <;> simp [SymVal.containsBorrowMut] at hba
    | absHole aid₀ idx C =>
      have hC_ne : C ≠ .hole := hnonHole aid₀ idx C h_t
      rw [h_t] at hlook hupd
      have hloc := rer_replaceWithVal?_locals_eq_of_absHole hupd
      have han := rer_replaceWithVal?_anons_eq_of_absHole hupd
      rcases hb with ⟨y, vy, hy, hvy⟩ | ⟨u', vu', hu', hvu⟩ | ⟨B, hB, hba⟩
      · dsimp only [Ω', Ω_mid, SymState.getLocal?] at hy
        rw [SymState.pushAbs_locals, hloc] at hy
        exact Or.inl ⟨y, vy, hy, hvy⟩
      · dsimp only [Ω', Ω_mid, SymState.getAnon?] at hu'
        rw [SymState.pushAbs_anons, han] at hu'
        exact Or.inr (Or.inl ⟨u', vu', hu', hvu⟩)
      · simp only [Ω', Ω_mid, SymState.pushAbs, List.mem_append, List.mem_singleton, List.mem_map] at hB
        rcases hB with ⟨B₁, hB₁, rfl⟩ | rfl
        · rw [RegionAbs.containsBorrowMut, List.any_eq_true] at hba
          rcases hba with ⟨e', he', hc'⟩
          obtain ⟨e₁, he₁, hc₁⟩ := hexp_entries_bm he' hc'
          obtain ⟨A₀, e₀, e_new, hfa, hge, hΩ₁_eq, hcases⟩ :=
            rer_replaceWithVal?_absHole_nonHole hlook hC_ne hupd
          rw [hΩ₁_eq] at hB₁
          simp only [SymState.updateAbsEntries, List.mem_map] at hB₁
          rcases hB₁ with ⟨B₀, hB₀, rfl⟩
          by_cases hbid : B₀.id = aid₀
          · have hA₀_mem : A₀ ∈ Ω.abs := List.mem_of_find?_eq_some hfa
            simp only [beq_iff_eq.mpr hbid, ↓reduceIte] at he₁
            rcases List.mem_or_eq_of_mem_set he₁ with h_old | rfl
            · exact Or.inr (Or.inr ⟨A₀, hA₀_mem, List.any_eq_true.mpr ⟨e₁, h_old, hc₁⟩⟩)
            · have he₀_mem : e₀ ∈ A₀.entries := List.mem_of_getElem? hge
              refine Or.inr (Or.inr ⟨A₀, hA₀_mem, List.any_eq_true.mpr ⟨e₀, he₀_mem, ?_⟩⟩)
              rcases hcases with ⟨ℓ_b, C', rfl, rfl, rfl⟩ | ⟨ℓ_s, C', rfl, rfl, rfl⟩
              · have hc_sym : (SymVal.borrowMut ℓ_b (C'.plug (.borrowShr ℓ innerTy))).containsBorrowMut ℓ₀ = true := by
                  simpa [AbsProjEntry.containsBorrowMut, SymVal.containsBorrowMut] using hc₁
                have hc_old := rer_containsBorrowMut_plug_sub (.borrowMut ℓ_b C')
                  (.symB σ (.ref ρ innerTy .Shared)) (.borrowShr ℓ innerTy) ℓ₀
                  (fun h => by simp [SymVal.containsBorrowMut] at h) hc_sym
                simpa [AbsProjEntry.containsBorrowMut, SymVal.containsBorrowMut, SymValCtx.plug] using hc_old
              · have hc_old := rer_containsBorrowMut_plug_sub C'
                  (.symB σ (.ref ρ innerTy .Shared)) (.borrowShr ℓ innerTy) ℓ₀
                  (fun h => by simp [SymVal.containsBorrowMut] at h)
                  (by simpa [AbsProjEntry.containsBorrowMut] using hc₁)
                simpa [AbsProjEntry.containsBorrowMut] using hc_old
          · simp only [beq_false_of_ne hbid, Bool.false_eq_true, ↓reduceIte] at he₁
            exact Or.inr (Or.inr ⟨B₀, hB₀, List.any_eq_true.mpr ⟨e₁, he₁, hc₁⟩⟩)
        · dsimp only [expandRefShrAbs, RegionAbs.containsBorrowMut] at hba
          simp only [List.any_cons, List.any_nil, Bool.or_false, AbsProjEntry.containsBorrowMut, SymVal.mkSym] at hba
          split at hba <;> simp [SymVal.containsBorrowMut] at hba
  have habs_shr_sub : ∀ ℓ₀, AbsHostedLoanShr Ω' ℓ₀ → ℓ₀ = ℓ ∨ AbsHostedLoanShr Ω ℓ₀ := fun ℓ₀ ⟨B, hB, sn, hsn⟩ => by
    simp only [Ω', Ω_mid, SymState.pushAbs, List.mem_append, List.mem_singleton, List.mem_map] at hB
    rcases hB with ⟨B₁, hB₁, rfl⟩ | rfl
    · obtain ⟨sn₁, hsn₁⟩ := hexp_entries_shr hsn
      cases h_t : t with
      | symHole h =>
        rw [h_t] at hupd; rw [SymHole.write?_abs_eq hupd] at hB₁
        exact Or.inr ⟨B₁, hB₁, sn₁, hsn₁⟩
      | absHole aid₀ idx C =>
        have hC_ne : C ≠ .hole := hnonHole aid₀ idx C h_t
        rw [h_t] at hlook hupd
        obtain ⟨A₀, e₀, e_new, hfa, hge, hΩ₁_eq, hcases⟩ :=
          rer_replaceWithVal?_absHole_nonHole hlook hC_ne hupd
        rw [hΩ₁_eq] at hB₁
        simp only [SymState.updateAbsEntries, List.mem_map] at hB₁
        rcases hB₁ with ⟨B₀, hB₀, rfl⟩
        by_cases hbid : B₀.id = aid₀
        · have hA₀_mem : A₀ ∈ Ω.abs := List.mem_of_find?_eq_some hfa
          simp only [beq_iff_eq.mpr hbid, ↓reduceIte] at hsn₁
          rcases List.mem_or_eq_of_mem_set hsn₁ with h_old | h_eq
          · exact Or.inr ⟨A₀, hA₀_mem, sn₁, h_old⟩
          · have he₀_mem : e₀ ∈ A₀.entries := List.mem_of_getElem? hge
            rcases hcases with ⟨_, _, rfl, rfl, rfl⟩ | ⟨_, _, rfl, rfl, rfl⟩
            · cases h_eq
            · cases h_eq; exact Or.inr ⟨A₀, hA₀_mem, _, he₀_mem⟩
        · simp only [beq_false_of_ne hbid, Bool.false_eq_true, ↓reduceIte] at hsn₁
          exact Or.inr ⟨B₀, hB₀, sn₁, hsn₁⟩
    · simp only [expandRefShrAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at hsn
      rcases hsn with h0 | h0
      · cases h0
      · injection h0 with rfl _; exact Or.inl rfl
  have hfreshRoot : ¬ IsExtPhysicalRootLoan ext Ω sglob ℓ := by
    rintro (⟨h₀, sn, hr₀⟩ | ⟨e, _, rfl, hs⟩ | ⟨h₀, ty, hr₀⟩ | ⟨_, hb⟩)
    · exact hfreshLoan (SymState.containsLoan_of_containsLoanShr
        (reorgWF_loanTarget_containsLoanShr (t := .symHole h₀) hr₀ (by simp [SymVal.containsLoanShr])))
    · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hs
      exact hfreshLoan (Or.inr (Or.inr (Or.inl (by simp [hty]))))
    · exact hfreshLoan (SymState.containsLoan_of_containsLoanMut
        (reorgWF_loanTarget_containsLoanMut (t := .symHole h₀) hr₀ (by simp [SymVal.containsLoanMut])))
    · exact hfreshLoan (SymState.containsLoan_of_containsBorrowMut hb)
  have hnewNotStat : ∀ ty, Ω'.getStaticLoan? ℓ ≠ some ty := fun ty hs => by
    have hs0 : Ω.getStaticLoan? ℓ = some ty := by simpa [SymState.getStaticLoan?, hstat_eq] using hs
    exact hfreshLoan (Or.inr (Or.inr (Or.inl (by rw [hs0]; rfl))))
  exact hinj.push_abs_shr ℓ ℓ_phys hfreshRoot hnewNotStat hphysSymFresh
    (fun ℓ₀ hr => by
      rcases hr with h1 | ⟨e, he, hid, hs⟩ | h3 | h4
      · exact Or.inl (hsh_sub ℓ₀ h1)
      · obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp hs
        rw [← hid] at hty
        exact Or.inr (Or.inl ⟨e, he, hid, by rw [← hid, hstat_sub e he ty hty]; rfl⟩)
      · exact Or.inr (Or.inr (Or.inl (hmu_sub ℓ₀ h3)))
      · exact Or.inr (Or.inr (Or.inr (hext_sub ℓ₀ h4))))
    (fun ℓ₀ hns => by
      rcases hns with h1 | h2 | h3
      · exact Or.inl (hsh_sub ℓ₀ h1)
      · exact Or.inr (Or.inl (hmu_sub ℓ₀ h2))
      · exact Or.inr (Or.inr (hext_sub ℓ₀ h3)))
    hsh_sub habs_shr_sub hstat_sub

private theorem symValHasLoanMutAt_containsLoanMut {ℓ : LLBC.Loan} {ty : SymTy} :
    ∀ {v : SymVal}, SymValHasLoanMutAt ℓ ty v → v.containsLoanMut ℓ = true
  | _, .loanMut => by simp [SymVal.containsLoanMut]
  | _, .borrowMut h | _, .loanShr h | _, .box h => by
    simpa [SymVal.containsLoanMut] using symValHasLoanMutAt_containsLoanMut h
  | .tuple _, .tuple hm h | .variant _ _ _ _, .variant hm h
  | .array _ _, .array hm h | .slice _ _, .slice hm h => by
    simp only [SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, _root_.true_and, Subtype.exists]
    exact ⟨_, hm, symValHasLoanMutAt_containsLoanMut h⟩

private theorem hasLoanMutAt_imp_containsLoanMut {Ω : SymState} {ℓ : LLBC.Loan} {ty : SymTy}
    (h : hasLoanMutAt Ω ℓ ty) : Ω.containsLoanMut ℓ := by
  rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, e, he, hsub⟩
  · exact Or.inl ⟨x, v, hx, symValHasLoanMutAt_containsLoanMut hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hu, symValHasLoanMutAt_containsLoanMut hv⟩)
  · refine Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e, he, ?_⟩⟩)
    rcases hsub with rfl | ⟨ℓ', v, rfl, hv⟩ | ⟨ℓ', v, rfl, hv⟩
    · simp [AbsProjEntry.containsLoanMut]
    · simpa [AbsProjEntry.containsLoanMut] using symValHasLoanMutAt_containsLoanMut hv
    · simpa [AbsProjEntry.containsLoanMut] using symValHasLoanMutAt_containsLoanMut hv

/-- `ProjSlotTyCoherent` preservation across `expandSymRefMut`. -/
theorem projSlotTyCoherent_expandSymRefMut {Ω Ω₁ : SymState} {h : SymHole}
    {σ σ_in : SymId} {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hcoh : ProjSlotTyCoherent Ω)
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁) :
    ProjSlotTyCoherent (Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)) := by
  let A_mut := expandRefMutAbs aid ρ σ innerTy ℓ
  let Ω' := Ω₁.pushAbs A_mut
  have hsymB_orig : SymStateHasSymBTy Ω σ (.ref ρ innerTy .Mut) := by
    rcases symHole_write?_dest hlook hupd with
      ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, symValContainsSymBTy_plug_hole σ (.ref ρ innerTy .Mut) h.ctx⟩
    · exact Or.inr (Or.inl ⟨u, _, hu, symValContainsSymBTy_plug_hole σ (.ref ρ innerTy .Mut) h.ctx⟩)
  have hnotB : ∀ s t, ¬ symValContainsSymBTy s t (.borrowMut ℓ (.sym σ_in innerTy)) := by
    intro s t hc; cases hc with | borrowMut h => cases h
  have hmem : ∀ s r τ, SymStateProjTyAt Ω' s r τ → SymStateProjTyAt Ω s r τ := by
    intro s r τ hp
    rcases hp with ⟨B, hB, e, he, hm⟩ | ⟨hb, hreg⟩
    · simp only [Ω', SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact Or.inl ⟨B, hB, e, he, hm⟩
      · simp only [A_mut, expandRefMutAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
        rcases he with rfl | rfl
        · rcases hm with ⟨rfl, hr, rfl⟩
          rw [List.mem_singleton] at hr; subst hr
          exact Or.inr ⟨hsymB_orig, by simp [SymTy.containsRegion, SymTy.allRegions]⟩
        · cases hm
    · refine Or.inr ⟨?_, hreg⟩
      rcases symHole_write?_dest hlook hupd with
        ⟨x, _, _, hx, rfl, hΩ₁⟩ | ⟨u, _, _, hu, rfl, hΩ₁⟩
      · rcases hb with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | ⟨B, hB, e, he, hsub⟩
        · dsimp only [Ω', SymState.getLocal?] at hy
          rw [SymState.pushAbs_locals, hΩ₁] at hy
          change (Ω.setLocal x (.live (h.ctx.plug (.borrowMut ℓ (.sym σ_in innerTy))))).getLocal? y = some (.live vy) at hy
          by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy
            subst hy
            exact Or.inl ⟨y, _, hx, symValContainsSymBTy_plug_replace s τ _ _ (hnotB s τ) h.ctx hvy⟩
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
            exact Or.inl ⟨y, vy, hy, hvy⟩
        · dsimp only [Ω', SymState.getAnon?] at hu'
          rw [SymState.pushAbs_anons, hΩ₁] at hu'
          exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
        · simp only [Ω', SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl
          · exact Or.inr (Or.inr ⟨B, hB, e, he, hsub⟩)
          · simp only [A_mut, expandRefMutAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
            rcases he with rfl | rfl <;> (rcases hsub with ⟨_, _, hh, _⟩ | ⟨_, _, hh, _⟩ <;> cases hh)
      · rcases hb with ⟨y, vy, hy, hvy⟩ | ⟨u', vu, hu', hvu⟩ | ⟨B, hB, e, he, hsub⟩
        · dsimp only [Ω', SymState.getLocal?] at hy
          rw [SymState.pushAbs_locals, hΩ₁] at hy
          exact Or.inl ⟨y, vy, hy, hvy⟩
        · dsimp only [Ω', SymState.getAnon?] at hu'
          rw [SymState.pushAbs_anons, hΩ₁] at hu'
          change (Ω.setAnon u (h.ctx.plug (.borrowMut ℓ (.sym σ_in innerTy)))).getAnon? u' = some vu at hu'
          by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'
            subst hu'
            exact Or.inr (Or.inl ⟨u', _, hu, symValContainsSymBTy_plug_replace s τ _ _ (hnotB s τ) h.ctx hvu⟩)
          · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'
            exact Or.inr (Or.inl ⟨u', vu, hu', hvu⟩)
        · simp only [Ω', SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl
          · exact Or.inr (Or.inr ⟨B, hB, e, he, hsub⟩)
          · simp only [A_mut, expandRefMutAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
            rcases he with rfl | rfl <;> (rcases hsub with ⟨_, _, hh, _⟩ | ⟨_, _, hh, _⟩ <;> cases hh)
  intro s r τ₁ τ₂ h1 h2
  exact hcoh s r τ₁ τ₂ (hmem s r τ₁ h1) (hmem s r τ₂ h2)

/-- `MutLoanSlotTyCoherent` preservation across `expandSymRefMut`. -/
theorem mutLoanSlotTyCoherent_expandSymRefMut
    {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T}
    {env : HiTypeEnv T GF Eff pc}
    {L : LLBC.Loan → LLBC.Loan} {U : LLBC.Loan → Option Nat}
    {Ω Ω₁ : SymState} {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar}
    {innerTy : SymTy} {ℓ ℓ_old : LLBC.Loan} {aid : AbsId}
    (hmut : MutLoanSlotTyCoherent env L U Ω)
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hfreshLoan : Ω.LoanFresh ℓ)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁) :
    let L' := fun ℓ' => if ℓ' == ℓ then L ℓ_old else L ℓ'
    MutLoanSlotTyCoherent env L' U (Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)) := by
  intro L' A₁ hA₁ e₁ he₁ ℓ₀ v₀ heq hv
  let A_mut := expandRefMutAbs aid ρ σ innerTy ℓ
  let Ω' := Ω₁.pushAbs A_mut
  simp only [SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton] at hA₁
  rcases hA₁ with hA₁ | rfl
  · obtain ⟨τ₂, hpt, hcomp, hwf_sl, hmatch⟩ := hmut A₁ hA₁ e₁ he₁ ℓ₀ v₀ heq hv
    have hne : ℓ₀ ≠ ℓ := fun hEq => by
      subst hEq
      exact hfreshLoan (SymState.containsLoan_of_containsBorrowMut
        (Or.inr (Or.inr ⟨A₁, hA₁, List.any_eq_true.mpr ⟨e₁, he₁, by simp [heq, AbsProjEntry.containsBorrowMut]⟩⟩)))
    have hL'0 : L' ℓ₀ = L ℓ₀ := by simp [L', hne]
    have hcomp_val : valLoanMutCompat ℓ₀ τ₂ (.borrowMut ℓ (.sym σ_in innerTy)) = true := by
      simp [valLoanMutCompat]
    have hcomp_ctx : ∀ (C : SymValCtx) (v_sub : SymVal),
        valLoanMutCompat ℓ₀ τ₂ (C.plug v_sub) = true →
        valLoanMutCompat ℓ₀ τ₂ (.borrowMut ℓ (.sym σ_in innerTy)) = true →
        valLoanMutCompat ℓ₀ τ₂ (C.plug (.borrowMut ℓ (.sym σ_in innerTy))) = true := by
      intro C v_sub h1 h2
      induction C with
      | hole => exact h2
      | box C' ih => simpa [SymValCtx.plug, valLoanMutCompat] using ih h1
      | borrowMut ℓ_c C' ih =>
        dsimp only [SymValCtx.plug, valLoanMutCompat] at h1 ⊢
        exact ih h1
      | loanShr _ C' ih => simpa [SymValCtx.plug, valLoanMutCompat] using ih h1
      | tuple pre C' post ih | variant _ _ _ pre C' post ih
      | array _ pre C' post ih | slice _ pre C' post ih =>
        have hall : ∀ (xs : List SymVal),
            valListLoanMutCompat ℓ₀ τ₂ xs = true ↔ ∀ f ∈ xs, valLoanMutCompat ℓ₀ τ₂ f = true := by
          intro xs; induction xs with
          | nil => simp [valListLoanMutCompat]
          | cons y ys ihy => simp [valListLoanMutCompat, ihy]
        simp only [SymValCtx.plug, valLoanMutCompat] at h1 ⊢
        rw [hall] at h1 ⊢
        intro f hf; simp only [List.mem_append, List.mem_cons] at hf
        rcases hf with hp | rfl | hpo
        · exact h1 f (List.mem_append_left _ hp)
        · exact ih (h1 _ (by simp))
        · exact h1 f (List.mem_append_right _ (.tail _ hpo))
    have hcomp' : loanMutEraseTyCompat Ω' ℓ₀ τ₂ = true := by
      unfold loanMutEraseTyCompat at hcomp ⊢
      simp only [Bool.and_eq_true, List.all_eq_true] at hcomp ⊢
      rcases symHole_write?_dest hlook hupd with
        ⟨x, _, _, hx, rfl, hΩ₁⟩ | ⟨u, _, _, hu, rfl, hΩ₁⟩
      · refine ⟨⟨fun ⟨y, sy⟩ hy => ?_, fun ⟨u', vu'⟩ hu' => ?_⟩, fun B hB => ?_⟩
        · rw [← SymState.getLocal?_eq_some_iff_mem_toList] at hy
          dsimp only [Ω', SymState.getLocal?] at hy
          rw [SymState.pushAbs_locals, hΩ₁] at hy
          change (Ω.setLocal x (.live (h.ctx.plug (.borrowMut ℓ (.sym σ_in innerTy))))).getLocal? y = some sy at hy
          by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy
            have h0 := hcomp.1.1 (y, .live (h.ctx.plug (.symB σ (.ref ρ innerTy .Mut))))
              ((Ω.getLocal?_eq_some_iff_mem_toList y _).mp hx)
            exact hcomp_ctx h.ctx _ h0 hcomp_val
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
            exact hcomp.1.1 (y, sy) ((Ω.getLocal?_eq_some_iff_mem_toList y sy).mp hy)
        · rw [← SymState.getAnon?_eq_some_iff_mem_toList] at hu'
          dsimp only [Ω', SymState.getAnon?] at hu'
          rw [SymState.pushAbs_anons, hΩ₁] at hu'
          exact hcomp.1.2 (u', vu') ((Ω.getAnon?_eq_some_iff_mem_toList u' vu').mp hu')
        · simp only [Ω', SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl
          · exact hcomp.2 B hB
          · simp [A_mut, expandRefMutAbs, hne.symm]
      · refine ⟨⟨fun ⟨y, sy⟩ hy => ?_, fun ⟨u', vu'⟩ hu' => ?_⟩, fun B hB => ?_⟩
        · rw [← SymState.getLocal?_eq_some_iff_mem_toList] at hy
          dsimp only [Ω', SymState.getLocal?] at hy
          rw [SymState.pushAbs_locals, hΩ₁] at hy
          exact hcomp.1.1 (y, sy) ((Ω.getLocal?_eq_some_iff_mem_toList y sy).mp hy)
        · rw [← SymState.getAnon?_eq_some_iff_mem_toList] at hu'
          dsimp only [Ω', SymState.getAnon?] at hu'
          rw [SymState.pushAbs_anons, hΩ₁] at hu'
          change (Ω.setAnon u (h.ctx.plug (.borrowMut ℓ (.sym σ_in innerTy)))).getAnon? u' = some vu' at hu'
          by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
            have h0 := hcomp.1.2 (u', h.ctx.plug (.symB σ (.ref ρ innerTy .Mut)))
              ((Ω.getAnon?_eq_some_iff_mem_toList u' _).mp hu)
            exact hcomp_ctx h.ctx _ h0 hcomp_val
          · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'
            exact hcomp.1.2 (u', vu') ((Ω.getAnon?_eq_some_iff_mem_toList u' vu').mp hu')
        · simp only [Ω', SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl
          · exact hcomp.2 B hB
          · simp [A_mut, expandRefMutAbs, hne.symm]
    have hnot_new : ∀ ty, ¬ SymValHasLoanMutAt ℓ₀ ty (.borrowMut ℓ (.sym σ_in innerTy)) := by
      intro ty hm; cases hm with | borrowMut h0 => cases h0
    have hhas_old : ∀ ty, hasLoanMutAt Ω' ℓ₀ ty → hasLoanMutAt Ω ℓ₀ ty := fun ty hm => by
      rcases symHole_write?_dest hlook hupd with
        ⟨x, _, _, hx, rfl, hΩ₁⟩ | ⟨u, _, _, hu, rfl, hΩ₁⟩
      · rcases hm with ⟨y, vy, hy, hvy⟩ | ⟨u', vu', hu', hvu⟩ | ⟨B, hB, e, he, hsub⟩
        · dsimp only [Ω', SymState.getLocal?] at hy
          rw [SymState.pushAbs_locals, hΩ₁] at hy
          change (Ω.setLocal x (.live (h.ctx.plug (.borrowMut ℓ (.sym σ_in innerTy))))).getLocal? y = some (.live vy) at hy
          by_cases hyx : y = x
          · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq, LocalSlot.live.injEq] at hy; subst hy
            exact Or.inl ⟨y, _, hx, symValHasLoanMutAt_plug_replace ℓ₀ ty _ _ (hnot_new ty) h.ctx hvy⟩
          · rw [SymState.getLocal?_setLocal_ne Ω _ (Ne.symm hyx)] at hy
            exact Or.inl ⟨y, vy, hy, hvy⟩
        · dsimp only [Ω', SymState.getAnon?] at hu'
          rw [SymState.pushAbs_anons, hΩ₁] at hu'; exact Or.inr (Or.inl ⟨u', vu', hu', hvu⟩)
        · simp only [Ω', SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl
          · exact Or.inr (Or.inr ⟨B, hB, e, he, hsub⟩)
          · simp only [A_mut, expandRefMutAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
            rcases he with rfl | rfl <;> rcases hsub with hEq | ⟨_, _, hh, _⟩ | ⟨_, _, hh, _⟩
            · cases hEq
            · cases hh
            · cases hh
            · cases hEq; exact absurd rfl hne
            · cases hh
            · cases hh
      · rcases hm with ⟨y, vy, hy, hvy⟩ | ⟨u', vu', hu', hvu⟩ | ⟨B, hB, e, he, hsub⟩
        · dsimp only [Ω', SymState.getLocal?] at hy
          rw [SymState.pushAbs_locals, hΩ₁] at hy; exact Or.inl ⟨y, vy, hy, hvy⟩
        · dsimp only [Ω', SymState.getAnon?] at hu'
          rw [SymState.pushAbs_anons, hΩ₁] at hu'
          change (Ω.setAnon u (h.ctx.plug (.borrowMut ℓ (.sym σ_in innerTy)))).getAnon? u' = some vu' at hu'
          by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
            exact Or.inr (Or.inl ⟨u', _, hu, symValHasLoanMutAt_plug_replace ℓ₀ ty _ _ (hnot_new ty) h.ctx hvu⟩)
          · rw [SymState.getAnon?_setAnon_ne Ω _ (Ne.symm huu)] at hu'
            exact Or.inr (Or.inl ⟨u', vu', hu', hvu⟩)
        · simp only [Ω', SymState.pushAbs, SymHole.write?_abs_eq hupd, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl
          · exact Or.inr (Or.inr ⟨B, hB, e, he, hsub⟩)
          · simp only [A_mut, expandRefMutAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at he
            rcases he with rfl | rfl <;> rcases hsub with hEq | ⟨_, _, hh, _⟩ | ⟨_, _, hh, _⟩
            · cases hEq
            · cases hh
            · cases hh
            · cases hEq; exact absurd rfl hne
            · cases hh
            · cases hh
    refine ⟨τ₂, hpt, hcomp', ?_, fun ty hty => ?_⟩
    · intro e_sl hsl; simpa [hL'0] using hwf_sl e_sl hsl
    · rcases hmatch ty (hhas_old ty hty) with h1 | ⟨e₁', e₂', len', rfl, rfl, h1, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨e₁', e₂', len', rfl, rfl, h1, h2, by simpa [hL'0] using h3⟩
  · simp only [expandRefMutAbs, List.mem_cons, List.not_mem_nil, _root_.or_false] at he₁
    rcases he₁ with rfl | rfl <;> cases heq

/-- Modular `B3a` integration interface isolating Phase-2 reference-expansion transports:
    - `[P2-RER-1]`: removes unused `focusSymHoleLUpd`.
    - `[P1-RER-1]`: puts `CharonStateInterpBody -∗` outside `∃ a_ref` and removes duplicate `NaPool`.
    - `[P1-RER-4]`: preserves `shrReqs' = wit.shrReqs` (via `OwnAbsShrEntryEager`) on `expandSymRefShr`.
    - `[P1.6]`: threads `(extPin₁ extPin₂ : CharonExtPinHook T GF sc)`. -/
structure ExpandRefB3aHooks {T : Type} [Target T] (GF : BundledGFunctors) {hlc : HasLC}
    [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
    {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}
    (sc : CharonStateCtx T GF Eff pc krate fd) where
  /-- Full `CharonSlotResInv` + `OwnValLoanFrac_expandSymRefMut_{sized,unsized}` + `SymEnvCoherence`
      + `FullRootLoanMapInj` + `OwnAbsDagEntry_of_loan_relay` transport for `ReorgOneWithEnv.expandSymRefMut`. -/
  expandSymRefMutTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (h : SymHole) (σ σ_in : SymId) (ρ : RegionVar) (innerTy : SymTy) (ℓ : LLBC.Loan) (aid : AbsId)
      (_hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
      (_hnotInShr : h.insideLoanShr = false) (_hnoBor : innerTy.hasBorrows = false)
      (_hreg : ρ ≠ .erased) (_hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ)
      (_hfreshLoan : Ω.LoanFresh ℓ) (_hfreshSym : Ω.SymFresh σ_in) (_hfreshAbs : Ω.AbsIdFresh aid)
      (_hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁)
      (_hready : expandSymRefMutReady Ω σ = true)
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        (∀ ℓ₀, ℓ₀ ≠ ℓ → L' ℓ₀ = wit.L ℓ₀) →
        S' = wit.S →
        (∀ ℓ₀, slotRes' (.loan ℓ₀) = wit.slotRes (.loan ℓ₀)) →
        (∀ σ₀ r₀, (σ₀ ≠ σ ∨ r₀ ≠ ρ) → slotRes' (.proj σ₀ r₀) = wit.slotRes (.proj σ₀ r₀)) →
        (∀ B ∈ Ω.abs, B.canEnd = false →
          (.proj σ ρ) ∈ (absInKeys B ++ absOutKeys B).map Prod.fst →
          slotRes' (.proj σ ρ) = wit.slotRes (.proj σ ρ)) →
        (∀ ℓ_p, wit.U ℓ_p = none → U' ℓ_p = none) →
        edges' = wit.edges → ectx'.edgeRes = wit.ectx.edgeRes → ectx'.consumers = wit.ectx.consumers →
        (∀ bid, bid ≠ aid → F_abs' bid = wit.F_abs bid) →
        shrReqs' = wit.shrReqs → extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂ (Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)) L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ (a_ref : sc.ctx.carrier (.ref ρ innerTy .Mut)),
          ⌜env_exec.vals σ (.ref ρ innerTy .Mut) = some a_ref⌝ ∗
          (let a_in := cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ref
           let env₁ := (env_exec.insertVal σ_in innerTy a_in).mintFreshLoan Ω.allLoans ℓ
           let env' := env₁.insertBack aid fun m_in =>
             match m_in.getTyped? (.loan ℓ) innerTy with
             | some a => pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
             | none => Aeneas.ITree.ub "missing expandSymRefMut input"
           let Ω' := Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)
           CharonStateInterp sc γt γf fr Ω' env' extPin₂))
  /-- Full decoupled `SymBLeafCoherent` + `OwnAbsShrEntryEager` (`shrReqs' = wit.shrReqs`)
      + `OwnValLoanFrac_expandSymRefShr_subpin{,_nested}` + `FullRootLoanMapInj`
      + `expandSymRefShrInEntries` transport for `ReorgOneWithEnv.expandSymRefShr`. -/
  expandSymRefShrTransport :
    ∀ (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
      (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
      (Ω Ω₁ : SymState) (env_exec : SymExecEnv sc.ctx) (wit : CharonStateWit sc γt Ω env_exec)
      (t : SymLoanTarget) (σ σ_in : SymId) (ρ : RegionVar) (innerTy : SymTy) (ℓ : LLBC.Loan) (aid : AbsId)
      (_hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
      (_huniq : ∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀)
      (_hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
      (_hflat : innerTy.flatMut = true ∧ innerTy.hasMutBorrow = false)
      (_hreg : ρ ≠ .erased)
      (_halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
        (∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) ∧
        (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)))
      (_hfreshLoan : Ω.LoanFresh ℓ) (_hfreshSym : Ω.SymFresh σ_in) (_hfreshAbs : Ω.AbsIdFresh aid)
      (_hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁)
      (_hExtPin : ∀ L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
        (∀ ℓ₀, ℓ₀ ≠ ℓ → L' ℓ₀ = wit.L ℓ₀) →
        (∀ ℓ_s, ℓ_s ≠ L' ℓ →
          (t.insideLoanShr = false ∨ wit.S.ownsSnapFn ℓ_s = true ∨
            (∀ ℓ_e, Ω.containsLoanShr ℓ_e = true → wit.L ℓ_e ≠ ℓ_s) ∨
            (∃ B ∈ Ω.abs, B.canEnd = false ∧ ∃ ℓ_b ty, .borrowShr ℓ_b ty ∈ B.entries ∧ wit.L ℓ_b = ℓ_s) ∨
            (∃ A ∈ Ω.abs, A.canEnd = false ∧ ∃ ℓ_now sn, .loanShr ℓ_now sn ∈ A.entries ∧ wit.L ℓ_now = ℓ_s) ∨
            (∃ r ∈ wit.extShrRetired, r.2.1 = ℓ_s)) →
          S'.get? ℓ_s = wit.S.get? ℓ_s) →
        wit.S.get? (L' ℓ) = none →
        (∀ ℓ₀, slotRes' (.loan ℓ₀) = wit.slotRes (.loan ℓ₀)) →
        (∀ σ₀ r₀, slotRes' (.proj σ₀ r₀) = wit.slotRes (.proj σ₀ r₀)) →
        U' = wit.U → edges' = wit.edges → ectx'.edgeRes = wit.ectx.edgeRes → ectx'.consumers = wit.ectx.consumers →
        (∀ B ∈ (SymState.pushAbs
            { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
                { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
            (expandRefShrAbs aid ρ σ σ_in innerTy ℓ)).abs,
          ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
            ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (wit.F_abs B₀.id) →
              (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
        shrReqs' = wit.shrReqs →
        extRet' = wit.extShrRetired →
        extPin₁ Ω wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired →
        extPin₂
          (SymState.pushAbs
            { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
                { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
            (expandRefShrAbs aid ρ σ σ_in innerTy ℓ))
          L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet'),
      CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ -∗
      LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
        iprop(∃ (a_ref : sc.ctx.carrier (.ref ρ innerTy .Shared)),
          ⌜env_exec.vals σ (.ref ρ innerTy .Shared) = some a_ref⌝ ∗
          (let env₁ := (env_exec.insertVal σ_in innerTy
             (cast (sc.ctx.carrier_ref ρ innerTy .Shared) a_ref)).mintFreshLoan Ω.allLoans ℓ
           let env₂ := if innerTy.hasBorrows then
             Ω.abs.foldl (fun envAcc A =>
               let rem := A.entries.foldl (fun (acc : List RegionVar) e =>
                 match e with
                 | .projLoans σ' _ R | .symProj σ' _ R true =>
                   if σ' == σ then acc ++ R.filter (fun r => innerTy.containsRegion r && (innerTy.giveBackSlotTy? [r]).isSome)
                   else acc
                 | _ => acc) []
               if rem.isEmpty then envAcc
               else envAcc.preMapBack A.id (fun m_in => rem.foldl (fun acc r => acc.erase (.proj σ_in r)) m_in)) env₁
             else env₁
           CharonStateInterp sc γt γf fr
             (SymState.pushAbs
               { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
                   { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
               (expandRefShrAbs aid ρ σ σ_in innerTy ℓ))
             env₂
             extPin₂))

end PureExpandRefHelpers

/-! ## Section 2: `ReorgOneWithEnv.expandSymRefMut` Ghost-Step Soundness -/

section ExpandSymRefMutSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- Helper extracting `SymStateContainsEnvSymBTy` from `h.read? Ω = some (.symB σ τ)`. -/
theorem SymHole.read?_symB_containsSymBTy {Ω : SymState} {h : SymHole} {σ : SymId} {τ : SymTy}
    (hlook : h.read? Ω = some (.symB σ τ)) :
    SymStateContainsEnvSymBTy Ω σ τ := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hlook
    cases hx : Ω.getLocal? x <;> simp [hx] at hlook
    rename_i s; cases s <;> simp at hlook; rename_i v_root
    rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
    exact Or.inl ⟨x, _, hx, symValContainsSymBTy_plug_hole σ τ C⟩
  | anonHole u C =>
    simp only [SymHole.read?] at hlook
    cases hu : Ω.getAnon? u <;> simp [hu] at hlook
    rename_i v_root
    rw [SymValCtx.extract?_eq_some_iff] at hlook; subst hlook
    exact Or.inr (Or.inl ⟨u, _, hu, symValContainsSymBTy_plug_hole σ τ C⟩)

/-- Helper building the backward-relay `OwnAbsDagEntry` for `expandSymRefMut` via
    `OwnAbsDagEntry_of_loan_relay` once `slotRes' (.proj σ ρ)` is tied to
    `LoanMutSlotPayload ... (.loan ℓ)` at `L' ℓ := L ℓ_old`. -/
theorem ownAbsDagEntry_expandSymRefMut {env : HiTypeEnv T GF Eff pc}
    {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes' : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx' : EdgeResCtx ctx GF}
    {env' : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {aid : AbsId} {ρ : RegionVar} {σ : SymId} {innerTy : SymTy} {ℓ : LLBC.Loan}
    (hwo : ectx'.outWiresOf aid = []) (hcons : ectx'.consumers aid = [])
    (hexOut : edgesExtraOut edges aid = [])
    (hback : ∀ m_in a, m_in.getTyped? (.loan ℓ) innerTy = some a →
      env'.backs aid m_in = pure ((SlotValMap.empty ctx).insert (.proj σ ρ) innerTy a))
    (hpay : ∀ a : ctx.carrier innerTy, SlotCarrierBridgeRel env ctx bridge innerTy a →
      LoanMutSlotPayload env ctx bridge L γt slotRes' U (.loan ℓ) innerTy a ⊢@{IProp GF}
        SlotResEntry env ctx bridge L γt slotRes' U (.proj σ ρ) innerTy.eraseSlotTy
          ((SlotValMap.empty ctx).insert (.proj σ ρ) innerTy a)) :
    ⊢@{IProp GF} OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U
      ectx' env' edges (expandRefMutAbs aid ρ σ innerTy ℓ) [.none, .none] :=
  OwnAbsDagEntry_of_loan_relay env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' ectx' env' edges
    (expandRefMutAbs aid ρ σ innerTy ℓ) [.none, .none]
    (.loan ℓ) (.proj σ ρ) innerTy innerTy.eraseSlotTy rfl
    (expandRefMut_absInKeys aid ρ σ innerTy ℓ)
    (expandRefMut_absOutKeys aid ρ σ innerTy ℓ)
    hwo hcons hexOut (fun _ _ _ h => by cases h) hback hpay (oss_eraseSlotTy_idem innerTy).symm

/-- Uniform `LUpd1` ghost-step soundness for `ReorgOneWithEnv.expandSymRefMut`
    with explicit `extPin₁ → extPin₂ : CharonExtPinHook T GF sc`. -/
theorem ReorgOneWithEnv_expandSymRefMut_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : ExpandRefB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ : SymState} {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar}
    {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hnotInShr : h.insideLoanShr = false)
    (hnoBor : innerTy.hasBorrows = false)
    (hreg : ρ ≠ .erased)
    (hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ)
    (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in) (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁)
    (hready : expandSymRefMutReady Ω σ = true)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      (∀ ℓ₀, ℓ₀ ≠ ℓ → L' ℓ₀ = L ℓ₀) →
      S' = S →
      (∀ ℓ₀, slotRes' (.loan ℓ₀) = slotRes (.loan ℓ₀)) →
      (∀ σ₀ r₀, (σ₀ ≠ σ ∨ r₀ ≠ ρ) → slotRes' (.proj σ₀ r₀) = slotRes (.proj σ₀ r₀)) →
      (∀ B ∈ Ω.abs, B.canEnd = false →
        (.proj σ ρ) ∈ (absInKeys B ++ absOutKeys B).map Prod.fst →
        slotRes' (.proj σ ρ) = slotRes (.proj σ ρ)) →
      (∀ ℓ_p, U ℓ_p = none → U' ℓ_p = none) →
      edges' = edges → ectx'.edgeRes = ectx.edgeRes → ectx'.consumers = ectx.consumers →
      (∀ bid, bid ≠ aid → F_abs' bid = F_abs bid) →
      shrReqs' = shrReqs → extRet' = extRet →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ (Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)) L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    let xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) := fun env =>
      match env.vals σ (.ref ρ innerTy .Mut) with
      | some a_ref =>
        let env₁ := (env.insertVal σ_in innerTy (cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ref)).mintFreshLoan Ω.allLoans ℓ
        pure (env₁.insertBack aid fun m_in =>
          match m_in.getTyped? (.loan ℓ) innerTy with
          | some a => pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
          | none => Aeneas.ITree.ub "missing expandSymRefMut input")
      | none => Aeneas.ITree.ub "missing symB mut ref"
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        Ψ env' ∗
        CharonStateInterp sc γt γf fr (Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)) env' extPin₂) := by
  intro xf
  unfold LUpd1 LUpd
  iintro Hstate Hwp Hframe Hpool
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hstate with ⟨%wit, Hbody⟩
  have htr : CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ ⊢@{IProp GF}
      (LLBCFrame sc.env.hκ.toInstCtx γt γf -∗ NaPool γt (↑unsyncN) -∗
        |={⊤}=> (LLBCFrame sc.env.hκ.toInstCtx γt γf ∗ NaPool γt (↑unsyncN) ∗
          ∃ (a_ref : sc.ctx.carrier (.ref ρ innerTy .Mut)),
            ⌜env_exec.vals σ (.ref ρ innerTy .Mut) = some a_ref⌝ ∗
            (let a_in := cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ref
             let env₁ := (env_exec.insertVal σ_in innerTy a_in).mintFreshLoan Ω.allLoans ℓ
             let env' := env₁.insertBack aid fun m_in =>
               match m_in.getTyped? (.loan ℓ) innerTy with
               | some a => pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
               | none => Aeneas.ITree.ub "missing expandSymRefMut input"
             let Ω' := Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)
             CharonStateInterp sc γt γf fr Ω' env' extPin₂))) :=
    wand_entails (hooks.expandSymRefMutTransport extPin₁ extPin₂ γt γf fr Ω Ω₁ env_exec wit h σ σ_in ρ innerTy ℓ aid
      hlook hnotInShr hnoBor hreg hinnerRegs hfreshLoan hfreshSym hfreshAbs hupd hready
      (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr_l hsr_p hsr_b hU hed hec_er hec_c hFa hsh her =>
        hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
          L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr_l hsr_p hsr_b hU hed hec_er hec_c hFa hsh her))
  ihave Htr := htr $$ Hbody
  imod Htr $$ Hframe Hpool with ⟨Hframe', Hpool', %a_ref, %hval_exec, Hstate'⟩
  have hxf_eq : xf env_exec =
      pure (((env_exec.insertVal σ_in innerTy (cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ref)).mintFreshLoan Ω.allLoans ℓ).insertBack aid fun m_in =>
        match m_in.getTyped? (.loan ℓ) innerTy with
        | some a => pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
        | none => Aeneas.ITree.ub "missing expandSymRefMut input") := by
    dsimp only [xf]; rw [hval_exec]
  let env' := ((env_exec.insertVal σ_in innerTy (cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ref)).mintFreshLoan Ω.allLoans ℓ).insertBack aid fun m_in =>
    match m_in.getTyped? (.loan ℓ) innerTy with
    | some a => pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
    | none => Aeneas.ITree.ub "missing expandSymRefMut input"
  irevert Hwp; rw [hxf_eq, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
  imod Hwp with Hψ
  imodintro; iframe Hframe' Hpool'
  iexists env'
  iframe Hψ Hstate'

/-- Default-hook specialization of `ReorgOneWithEnv_expandSymRefMut_sound_ext`. -/
theorem ReorgOneWithEnv_expandSymRefMut_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : ExpandRefB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ : SymState} {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar}
    {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hnotInShr : h.insideLoanShr = false)
    (hnoBor : innerTy.hasBorrows = false)
    (hreg : ρ ≠ .erased)
    (hinnerRegs : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ)
    (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in) (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁)
    (hready : expandSymRefMutReady Ω σ = true) :
    let xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) := fun env =>
      match env.vals σ (.ref ρ innerTy .Mut) with
      | some a_ref =>
        let env₁ := (env.insertVal σ_in innerTy (cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ref)).mintFreshLoan Ω.allLoans ℓ
        pure (env₁.insertBack aid fun m_in =>
          match m_in.getTyped? (.loan ℓ) innerTy with
          | some a => pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
          | none => Aeneas.ITree.ub "missing expandSymRefMut input")
      | none => Aeneas.ITree.ub "missing symB mut ref"
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        Ψ env' ∗
        CharonStateInterp sc γt γf fr (Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)) env') :=
  ReorgOneWithEnv_expandSymRefMut_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ
    hlook hnotInShr hnoBor hreg hinnerRegs hfreshLoan hfreshSym hfreshAbs hupd hready
    (by intros; trivial)

end ExpandSymRefMutSound

/-! ## Section 3: `ReorgOneWithEnv.expandSymRefShr` Soundness & Dispatcher -/

section ExpandSymRefShrSound

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

/-- `OwnAbsDagEntry` for the empty-key shared relay abstraction pushed by `expandSymRefShr`. -/
theorem ownAbsDagEntry_expandSymRefShr {env : HiTypeEnv T GF Eff pc}
    {ctx : PolyTyCtx Eff krate fd} {bridge : HiCarrierBridge env ctx}
    {MSpecs : LLBCThreadId → MagicSpecs GF Eff}
    {L : LLBC.Loan → LLBC.Loan} {Γ : SymValTypedEnv T GF Eff pc} {Γ_symB : SymBValEnv}
    {S : ShrLoanPin T GF Eff pc} {γt : LLBCThreadId} {slotRes' : SlotResMap ctx GF}
    {U : LLBC.Loan → Option Nat} {ectx' : EdgeResCtx ctx GF}
    {env' : SymExecEnv ctx} {edges : List (HandoffEdge ctx GF)}
    {aid : AbsId} {ρ : RegionVar} {σ σ_in : SymId} {innerTy : SymTy} {ℓ : LLBC.Loan}
    (fs : List AbsEntryFrac) (hlen : fs.length = 2)
    (hwo : ectx'.outWiresOf aid = [])
    (hcons : ∀ cid ∈ ectx'.consumers aid, ∀ m, ⊢@{IProp GF} ectx'.edgeRes aid cid m)
    (hexOut : edgesExtraOut edges aid = [])
    (hback : env'.backs aid = fun _ => pure (SlotValMap.empty ctx)) :
    ⊢@{IProp GF} OwnAbsDagEntry env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' U
      ectx' env' edges (expandRefShrAbs aid ρ σ σ_in innerTy ℓ) fs :=
  OwnAbsDagEntry_empty env ctx bridge MSpecs L Γ Γ_symB S γt slotRes' ectx' env' edges
    (expandRefShrAbs aid ρ σ σ_in innerTy ℓ) fs (by simp [expandRefShrAbs, hlen])
    (expandRefShr_absOutKeys aid ρ σ σ_in innerTy ℓ) hwo hcons hexOut hback

/-- Uniform `LUpd1` ghost-step soundness for `ReorgOneWithEnv.expandSymRefShr`
    with explicit `extPin₁ → extPin₂ : CharonExtPinHook T GF sc` (`shrReqs' = wit.shrReqs`). -/
theorem ReorgOneWithEnv_expandSymRefShr_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : ExpandRefB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ_in : SymId} {ρ : RegionVar}
    {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
    (huniq : ∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀)
    (hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
    (hflat : innerTy.flatMut = true ∧ innerTy.hasMutBorrow = false)
    (hreg : ρ ≠ .erased)
    (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) ∧
      (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)))
    (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in) (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁)
    (hExtPin : ∀ L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      (∀ ℓ₀, ℓ₀ ≠ ℓ → L' ℓ₀ = L ℓ₀) →
      (∀ ℓ_s, ℓ_s ≠ L' ℓ →
        (t.insideLoanShr = false ∨ S.ownsSnapFn ℓ_s = true ∨
          (∀ ℓ_e, Ω.containsLoanShr ℓ_e = true → L ℓ_e ≠ ℓ_s) ∨
          (∃ B ∈ Ω.abs, B.canEnd = false ∧ ∃ ℓ_b ty, .borrowShr ℓ_b ty ∈ B.entries ∧ L ℓ_b = ℓ_s) ∨
          (∃ A ∈ Ω.abs, A.canEnd = false ∧ ∃ ℓ_now sn, .loanShr ℓ_now sn ∈ A.entries ∧ L ℓ_now = ℓ_s) ∨
          (∃ r ∈ extRet, r.2.1 = ℓ_s)) →
        S'.get? ℓ_s = S.get? ℓ_s) →
      S.get? (L' ℓ) = none →
      (∀ ℓ₀, slotRes' (.loan ℓ₀) = slotRes (.loan ℓ₀)) →
      (∀ σ₀ r₀, slotRes' (.proj σ₀ r₀) = slotRes (.proj σ₀ r₀)) →
      U' = U → edges' = edges → ectx'.edgeRes = ectx.edgeRes → ectx'.consumers = ectx.consumers →
      (∀ B ∈ (SymState.pushAbs
          { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
              { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
          (expandRefShrAbs aid ρ σ σ_in innerTy ℓ)).abs,
        ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
          ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
            (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      shrReqs' = shrReqs →
      extRet' = extRet →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂
        (SymState.pushAbs
          { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
              { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
          (expandRefShrAbs aid ρ σ σ_in innerTy ℓ))
        L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    let xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) := fun env =>
      match env.vals σ (.ref ρ innerTy .Shared) with
      | some a_ref =>
        let env₁ := (env.insertVal σ_in innerTy (cast (sc.ctx.carrier_ref ρ innerTy .Shared) a_ref)).mintFreshLoan Ω.allLoans ℓ
        let env₂ := if innerTy.hasBorrows then
          Ω.abs.foldl (fun envAcc A =>
            let rem := A.entries.foldl (fun (acc : List RegionVar) e =>
              match e with
              | .projLoans σ' _ R | .symProj σ' _ R true =>
                if σ' == σ then acc ++ R.filter (fun r => innerTy.containsRegion r && (innerTy.giveBackSlotTy? [r]).isSome)
                else acc
              | _ => acc) []
            if rem.isEmpty then envAcc
            else envAcc.preMapBack A.id (fun m_in => rem.foldl (fun acc r => acc.erase (.proj σ_in r)) m_in)) env₁
          else env₁
        pure env₂
      | none => Aeneas.ITree.ub "missing symB shr ref"
    let Ω' := SymState.pushAbs
      { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
          { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
      (expandRefShrAbs aid ρ σ σ_in innerTy ℓ)
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        Ψ env' ∗
        CharonStateInterp sc γt γf fr Ω' env' extPin₂) := by
  intro xf Ω'
  unfold LUpd1 LUpd
  iintro Hstate Hwp Hframe Hpool
  icases (CharonStateInterp_unfold sc γt γf fr Ω env_exec extPin₁).1 $$ Hstate with ⟨%wit, Hbody⟩
  have htr : CharonStateInterpBody sc γt γf fr Ω env_exec wit extPin₁ ⊢@{IProp GF}
      (LLBCFrame sc.env.hκ.toInstCtx γt γf -∗ NaPool γt (↑unsyncN) -∗
        |={⊤}=> (LLBCFrame sc.env.hκ.toInstCtx γt γf ∗ NaPool γt (↑unsyncN) ∗
          ∃ (a_ref : sc.ctx.carrier (.ref ρ innerTy .Shared)),
            ⌜env_exec.vals σ (.ref ρ innerTy .Shared) = some a_ref⌝ ∗
            (let env₁ := (env_exec.insertVal σ_in innerTy
               (cast (sc.ctx.carrier_ref ρ innerTy .Shared) a_ref)).mintFreshLoan Ω.allLoans ℓ
             let env₂ := if innerTy.hasBorrows then
               Ω.abs.foldl (fun envAcc A =>
                 let rem := A.entries.foldl (fun (acc : List RegionVar) e =>
                   match e with
                   | .projLoans σ' _ R | .symProj σ' _ R true =>
                     if σ' == σ then acc ++ R.filter (fun r => innerTy.containsRegion r && (innerTy.giveBackSlotTy? [r]).isSome)
                     else acc
                   | _ => acc) []
                 if rem.isEmpty then envAcc
                 else envAcc.preMapBack A.id (fun m_in => rem.foldl (fun acc r => acc.erase (.proj σ_in r)) m_in)) env₁
               else env₁
             CharonStateInterp sc γt γf fr Ω' env₂ extPin₂))) :=
    wand_entails (hooks.expandSymRefShrTransport extPin₁ extPin₂ γt γf fr Ω Ω₁ env_exec wit t σ σ_in ρ innerTy ℓ aid
      hlook huniq hnonHole hflat hreg halign hfreshLoan hfreshSym hfreshAbs hupd
      (fun L' S' sr' U' ed' ec' Fa' sh' er' hL hS_ne hS_n hsr_l hsr_p hU hed hec_er hec_c hFa hsh her =>
        hExtPin wit.L wit.S wit.slotRes wit.U wit.edges wit.ectx wit.F_abs wit.shrReqs wit.extShrRetired
          L' S' sr' U' ed' ec' Fa' sh' er' hL hS_ne hS_n hsr_l hsr_p hU hed hec_er hec_c hFa hsh her))
  ihave Htr := htr $$ Hbody
  imod Htr $$ Hframe Hpool with ⟨Hframe', Hpool', %a_ref, %hval_exec, Hstate'⟩
  let env₁ := (env_exec.insertVal σ_in innerTy (cast (sc.ctx.carrier_ref ρ innerTy .Shared) a_ref)).mintFreshLoan Ω.allLoans ℓ
  let env' := if innerTy.hasBorrows then
    Ω.abs.foldl (fun envAcc A =>
      let rem := A.entries.foldl (fun (acc : List RegionVar) e =>
        match e with
        | .projLoans σ' _ R | .symProj σ' _ R true =>
          if σ' == σ then acc ++ R.filter (fun r => innerTy.containsRegion r && (innerTy.giveBackSlotTy? [r]).isSome)
          else acc
        | _ => acc) []
      if rem.isEmpty then envAcc
      else envAcc.preMapBack A.id (fun m_in => rem.foldl (fun acc r => acc.erase (.proj σ_in r)) m_in)) env₁
    else env₁
  have hxf_eq : xf env_exec = pure env' := by
    dsimp only [xf]; rw [hval_exec]
  irevert Hwp; rw [hxf_eq, _root_.Aeneas.ITree.wpWith_pure]; iintro Hwp
  imod Hwp with Hψ
  imodintro; iframe Hframe' Hpool'
  iexists env'
  iframe Hψ Hstate'

/-- Default-hook specialization of `ReorgOneWithEnv_expandSymRefShr_sound_ext`. -/
theorem ReorgOneWithEnv_expandSymRefShr_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : ExpandRefB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ_in : SymId} {ρ : RegionVar}
    {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
    (huniq : ∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀)
    (hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
    (hflat : innerTy.flatMut = true ∧ innerTy.hasMutBorrow = false)
    (hreg : ρ ≠ .erased)
    (halign : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) ∧
      (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)))
    (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ_in) (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁) :
    let xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx) := fun env =>
      match env.vals σ (.ref ρ innerTy .Shared) with
      | some a_ref =>
        let env₁ := (env.insertVal σ_in innerTy (cast (sc.ctx.carrier_ref ρ innerTy .Shared) a_ref)).mintFreshLoan Ω.allLoans ℓ
        let env₂ := if innerTy.hasBorrows then
          Ω.abs.foldl (fun envAcc A =>
            let rem := A.entries.foldl (fun (acc : List RegionVar) e =>
              match e with
              | .projLoans σ' _ R | .symProj σ' _ R true =>
                if σ' == σ then acc ++ R.filter (fun r => innerTy.containsRegion r && (innerTy.giveBackSlotTy? [r]).isSome)
                else acc
              | _ => acc) []
            if rem.isEmpty then envAcc
            else envAcc.preMapBack A.id (fun m_in => rem.foldl (fun acc r => acc.erase (.proj σ_in r)) m_in)) env₁
          else env₁
        pure env₂
      | none => Aeneas.ITree.ub "missing symB shr ref"
    let Ω' := SymState.pushAbs
      { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
          { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
      (expandRefShrAbs aid ρ σ σ_in innerTy ℓ)
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        Ψ env' ∗
        CharonStateInterp sc γt γf fr Ω' env') :=
  ReorgOneWithEnv_expandSymRefShr_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ
    hlook huniq hnonHole hflat hreg halign hfreshLoan hfreshSym hfreshAbs hupd
    (by intros; trivial)

/-- Combined `M49b` dispatcher with explicit `extPin₁ → extPin₂ : CharonExtPinHook T GF sc`
    covering both `ReorgOneWithEnv.expandSymRefMut` and `ReorgOneWithEnv.expandSymRefShr` (`[P1-RER-1]`). -/
theorem ReorgOneWithEnv_expandSymRef_sound_ext
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : ExpandRefB3aHooks GF sc)
    (extPin₁ extPin₂ : CharonExtPinHook T GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisRef :
      (∃ h σ σ_in ρ innerTy ℓ aid Ω₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.expandSymRefMut (h := h) (σ := σ) (σ_in := σ_in)
            (ρ := ρ) (innerTy := innerTy) (ℓ := ℓ) (aid := aid) (Ω₁ := Ω₁)
            h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩) ∨
      (∃ t σ σ_in ρ innerTy ℓ aid Ω₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.expandSymRefShr (t := t) (σ := σ) (σ_in := σ_in)
            (ρ := ρ) (innerTy := innerTy) (ℓ := ℓ) (aid := aid) (Ω₁ := Ω₁)
            h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩))
    (hExtPin : StateWF krate sc.opaqueAdts sc.ext Ω →
      ∀ L S slotRes U edges ectx F_abs shrReqs extRet L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet',
      (∀ ℓ₀, Ω.containsLoan ℓ₀ → L' ℓ₀ = L ℓ₀) →
      (((match Ω'.abs.reverse with | A :: _ => !A.entries.any AbsProjEntry.isLoanShr | [] => false) = true → S' = S) ∧
        ∀ ℓ_s, (S.get? ℓ_s).isSome = true →
          (S.ownsSnapFn ℓ_s = true ∨
            (∀ ℓ_e, Ω.containsLoanShr ℓ_e = true → L ℓ_e ≠ ℓ_s) ∨
            (∃ B ∈ Ω.abs, B.canEnd = false ∧ ∃ ℓ_b ty, .borrowShr ℓ_b ty ∈ B.entries ∧ L ℓ_b = ℓ_s) ∨
            (∃ A ∈ Ω.abs, A.canEnd = false ∧ ∃ ℓ_now sn, .loanShr ℓ_now sn ∈ A.entries ∧ L ℓ_now = ℓ_s) ∨
            (∃ r ∈ extRet, r.2.1 = ℓ_s)) →
          S'.get? ℓ_s = S.get? ℓ_s) →
      (∀ ℓ₀, slotRes' (.loan ℓ₀) = slotRes (.loan ℓ₀)) →
      (∀ (p : SymId × RegionVar), (∃ B ∈ Ω.abs, B.canEnd = false ∧ (.proj p.1 p.2) ∈ (absInKeys B ++ absOutKeys B).map Prod.fst) →
        slotRes' (.proj p.1 p.2) = slotRes (.proj p.1 p.2)) →
      (∀ ℓ_p, U ℓ_p = none → U' ℓ_p = none) →
      edges' = edges → ectx'.edgeRes = ectx.edgeRes → ectx'.consumers = ectx.consumers →
      (∀ B ∈ Ω'.abs, ∀ B₀ ∈ Ω.abs, B.id = B₀.id → B.canEnd = false →
        ∀ ℓ₀ τ₀ q₀, (.borrowShr ℓ₀ τ₀, q₀) ∈ B₀.entries.zip (F_abs B₀.id) →
          (.borrowShr ℓ₀ τ₀, q₀) ∈ B.entries.zip (F_abs' B.id)) →
      (∀ bid, bid ∈ Ω.abs.map RegionAbs.id → shrReqs' bid = shrReqs bid) →
      extRet' = extRet →
      extPin₁ Ω L S slotRes U edges ectx F_abs shrReqs extRet →
      extPin₂ Ω' L' S' slotRes' U' edges' ectx' F_abs' shrReqs' extRet') :
    CharonStateInterp sc γt γf fr Ω env_exec extPin₁ -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env' extPin₂) := by
  iintro Hstate Hwp
  icases CharonStateInterp_stateWF sc γt γf fr Ω env_exec extPin₁ $$ Hstate with ⟨%hwf, Hstate⟩
  have hExtPin' := hExtPin hwf
  rcases hisRef with
    ⟨h, σ, σ_in, ρ, innerTy, ℓ, aid, Ω₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, heq⟩ |
    ⟨t, σ, σ_in, ρ, innerTy, ℓ, aid, Ω₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, heq⟩
  · cases heq
    have hsub := wand_entails (ReorgOneWithEnv_expandSymRefMut_sound_ext sc hooks extPin₁ extPin₂
      γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 fun L S sr U ed ec Fa sh er
        L' S' sr' U' ed' ec' Fa' sh' er' hL hS hsr_l hsr_p hsr_b hU hed hec_er hec_c hFa hsh her =>
      hExtPin' L S sr U ed ec Fa sh er L' S' sr' U' ed' ec' Fa' sh' er'
        (fun ℓ₀ hc => hL ℓ₀ (fun heq => h6 (heq ▸ hc)))
        ⟨fun _ => hS, fun ℓ_s _ _ => congrFun (congrArg ShrLoanPin.get? hS) ℓ_s⟩
        hsr_l
        (fun p ⟨B, hB, hc, hp⟩ =>
          if h1p : p.1 = σ then
            if h2p : p.2 = ρ then by
              subst h1p; subst h2p; exact hsr_b B hB hc hp
            else
              hsr_p p.1 p.2 (Or.inr h2p)
          else
            hsr_p p.1 p.2 (Or.inl h1p))
        hU hed hec_er hec_c
        (fun B hB B₀ hB₀ hBid _ ℓ₀ τ₀ q₀ hz => by
          have hnd : (Ω.abs.map RegionAbs.id).Nodup := hwf.partialWF.allUniqueAbs
          have habs₁ : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq h9
          simp only [SymState.pushAbs, habs₁, List.mem_append, List.mem_singleton] at hB
          rcases hB with hB | rfl
          · have hne_id : B.id ≠ aid := fun he => h8 ⟨B, hB, he⟩
            have hBeq : B = B₀ := by
              obtain ⟨as₁, as₂, hsp⟩ := List.append_of_mem hB
              by_cases hEq : B = B₀; exact hEq
              exfalso; rw [hsp, List.map_append, List.map_cons] at hnd
              have hperm : (as₁.map RegionAbs.id ++ B.id :: as₂.map RegionAbs.id).Perm
                  (B.id :: (as₁.map RegionAbs.id ++ as₂.map RegionAbs.id)) := List.perm_middle
              have hnd' := List.nodup_cons.mp (hperm.nodup_iff.mp hnd)
              rw [hsp] at hB₀; rcases List.mem_append.mp hB₀ with h1' | h2'
              · exact hnd'.1 (List.mem_append_left _ (hBid.symm ▸ List.mem_map_of_mem h1'))
              · rcases List.mem_cons.mp h2' with rfl | h3'
                · exact absurd rfl hEq
                · exact hnd'.1 (List.mem_append_right _ (hBid.symm ▸ List.mem_map_of_mem h3'))
            subst hBeq; rwa [hFa B.id hne_id]
          · exact absurd hBid.symm (fun he => h8 ⟨B₀, hB₀, he⟩))
        (fun bid _ => congrFun hsh bid) her)
    unfold expandRefMutAbs at hsub
    dsimp only at hsub ⊢
    ihave Hw := hsub $$ Hstate
    iapply Hw
    cases env_exec.vals σ (.ref ρ innerTy .Mut) with
    | none => iexact Hwp
    | some a_ref =>
      istop
      dsimp only
      exact @Eq.subst (IProp GF) (fun Q => _ ⊢ Q) _ _
        (by congr; funext m_in; cases m_in.getTyped? (.loan ℓ) innerTy <;> rfl)
        (BI.entails_refl (PROP := IProp GF))
  · cases heq
    have hsub := wand_entails (ReorgOneWithEnv_expandSymRefShr_sound_ext sc hooks extPin₁ extPin₂
      γt γf fr env_exec TermPost Ψ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 fun L S sr U ed ec Fa sh er
        L' S' sr' U' ed' ec' Fa' sh' er' hL hS_ne hS_n hsr_l hsr_p hU hed hec_er hec_c hFa hsh her =>
      hExtPin' L S sr U ed ec Fa sh er L' S' sr' U' ed' ec' Fa' sh' er'
        (fun ℓ₀ hc => hL ℓ₀ (fun heq => h7 (heq ▸ hc)))
        ⟨fun h => by simp [SymState.pushAbs, expandRefShrAbs, AbsProjEntry.isLoanShr] at h,
         fun ℓ_s hs hor =>
          if hls : ℓ_s = L' ℓ then by rw [hls, hS_n] at hs; cases hs
          else hS_ne ℓ_s hls (Or.inr hor)⟩
        hsr_l
        (fun p _ => hsr_p p.1 p.2)
        (fun _ hu => hU ▸ hu) hed hec_er hec_c
        hFa
        (fun bid _ => congrFun hsh bid)
        her)
    unfold expandRefShrAbs at hsub
    dsimp only at hsub ⊢
    ihave Hw := hsub $$ Hstate
    iapply Hw
    cases env_exec.vals σ (.ref ρ innerTy .Shared) <;> iexact Hwp

/-- Combined `M49b` dispatcher for both `ReorgOneWithEnv.expandSymRefMut` and
    `ReorgOneWithEnv.expandSymRefShr`, returning uniform `LUpd1` ghost-step obligations. -/
theorem ReorgOneWithEnv_expandSymRef_sound
    (sc : CharonStateCtx T GF Eff pc krate fd)
    (hooks : ExpandRefB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω' : SymState} {xf : SymExecEnv sc.ctx → _root_.ITree.ITree (termE ⊕ₑ Eff) (SymExecEnv sc.ctx)}
    (hstep : ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω' xf)
    (hisRef :
      (∃ h σ σ_in ρ innerTy ℓ aid Ω₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.expandSymRefMut (h := h) (σ := σ) (σ_in := σ_in)
            (ρ := ρ) (innerTy := innerTy) (ℓ := ℓ) (aid := aid) (Ω₁ := Ω₁)
            h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩) ∨
      (∃ t σ σ_in ρ innerTy ℓ aid Ω₁ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10,
        (⟨Ω', xf, hstep⟩ : Σ' Ω'' xf'', ReorgOneWithEnv krate sc.opaqueAdts sc.ctx sc.sglobSig Ω Ω'' xf'') =
          ⟨_, _, ReorgOneWithEnv.expandSymRefShr (t := t) (σ := σ) (σ_in := σ_in)
            (ρ := ρ) (innerTy := innerTy) (ℓ := ℓ) (aid := aid) (Ω₁ := Ω₁)
            h1 h2 h3 h4 h5 h6 h7 h8 h9 h10⟩)) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost (xf env_exec) Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        Ψ env' ∗ CharonStateInterp sc γt γf fr Ω' env') :=
  ReorgOneWithEnv_expandSymRef_sound_ext sc hooks _ _ γt γf fr env_exec TermPost Ψ hstep hisRef
    (by intros; trivial)

end ExpandSymRefShrSound

/-! ## Section 4: Silent Kernel Sanity Canaries (`private example`) -/

section ExpandRefCanaries

variable {T : Type} [Target T] {GF : BundledGFunctors} {hlc : HasLC}
  [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF] [ThreadStatusGS GF]
  [ParLockGS GF] [LLBCBaseGS GF]
  {Eff : _root_.ITree.Effect.{0}} {pc : ProgCtx T} {krate : Crate} {fd : FunDecl}

private example (aid : AbsId) (ρ : RegionVar) (σ σ_in : SymId) (ℓ : LLBC.Loan)
    (u64 : SymTy := .scalar (.Integer (.Unsigned .U64))) :
    absInKeys (expandRefMutAbs aid ρ σ u64 ℓ) = [(.loan ℓ, u64)] ∧
    absOutKeys (expandRefMutAbs aid ρ σ u64 ℓ) = [(.proj σ ρ, u64.eraseSlotTy)] ∧
    absInKeys (expandRefShrAbs aid ρ σ σ_in u64 ℓ) = [] ∧
    absOutKeys (expandRefShrAbs aid ρ σ σ_in u64 ℓ) = [] :=
  ⟨expandRefMut_absInKeys aid ρ σ u64 ℓ,
   expandRefMut_absOutKeys aid ρ σ u64 ℓ,
   expandRefShr_absInKeys aid ρ σ σ_in u64 ℓ,
   expandRefShr_absOutKeys aid ρ σ σ_in u64 ℓ⟩

private example (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : ExpandRefB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ : SymState} {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar}
    {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (h1 : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (h2 : h.insideLoanShr = false) (h3 : innerTy.hasBorrows = false) (h4 : ρ ≠ .erased)
    (h5 : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ)
    (h6 : Ω.LoanFresh ℓ) (h7 : Ω.SymFresh σ_in) (h8 : Ω.AbsIdFresh aid)
    (h9 : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁)
    (h10 : expandSymRefMutReady Ω σ = true) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.ref ρ innerTy .Mut) with
       | some a_ref =>
         let env₁ := (env_exec.insertVal σ_in innerTy (cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ref)).mintFreshLoan Ω.allLoans ℓ
         pure (env₁.insertBack aid fun m_in =>
           match m_in.getTyped? (.loan ℓ) innerTy with
           | some a => pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
           | none => Aeneas.ITree.ub "missing expandSymRefMut input")
       | none => Aeneas.ITree.ub "missing symB mut ref") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        Ψ env' ∗ CharonStateInterp sc γt γf fr (Ω₁.pushAbs (expandRefMutAbs aid ρ σ innerTy ℓ)) env') :=
  ReorgOneWithEnv_expandSymRefMut_sound sc hooks γt γf fr env_exec TermPost Ψ
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

private example (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : ExpandRefB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ_in : SymId} {ρ : RegionVar}
    {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (h1 : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
    (h2 : ∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀)
    (h3 : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
    (h4 : innerTy.flatMut = true ∧ innerTy.hasMutBorrow = false) (h5 : ρ ≠ .erased)
    (h6 : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, e.symId? = some σ → e.isActiveLoan = true →
      (∀ ρ' ∈ e.regions, ρ' = ρ ∨ innerTy.containsRegion ρ' = true) ∧
      (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)))
    (h7 : Ω.LoanFresh ℓ) (h8 : Ω.SymFresh σ_in) (h9 : Ω.AbsIdFresh aid)
    (h10 : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.ref ρ innerTy .Shared) with
       | some a_ref =>
         let env₁ := (env_exec.insertVal σ_in innerTy (cast (sc.ctx.carrier_ref ρ innerTy .Shared) a_ref)).mintFreshLoan Ω.allLoans ℓ
         let env₂ := if innerTy.hasBorrows then
           Ω.abs.foldl (fun envAcc A =>
             let rem := A.entries.foldl (fun (acc : List RegionVar) e =>
               match e with
               | .projLoans σ' _ R | .symProj σ' _ R true =>
                 if σ' == σ then acc ++ R.filter (fun r => innerTy.containsRegion r && (innerTy.giveBackSlotTy? [r]).isSome)
                 else acc
               | _ => acc) []
             if rem.isEmpty then envAcc
             else envAcc.preMapBack A.id (fun m_in => rem.foldl (fun acc r => acc.erase (.proj σ_in r)) m_in)) env₁
           else env₁
         pure env₂
       | none => Aeneas.ITree.ub "missing symB shr ref") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        Ψ env' ∗
        CharonStateInterp sc γt γf fr
          (SymState.pushAbs
            { Ω₁ with abs := Ω₁.abs.map fun (A : RegionAbs) =>
                { A with entries := expandSymRefShrInEntries σ σ_in ρ innerTy A.entries } }
            (expandRefShrAbs aid ρ σ σ_in innerTy ℓ)) env') :=
  ReorgOneWithEnv_expandSymRefShr_sound sc hooks γt γf fr env_exec TermPost Ψ
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10

private example (sc : CharonStateCtx T GF Eff pc krate fd) (hooks : ExpandRefB3aHooks GF sc)
    (γt : LLBCThreadId) (γf : GName) (fr : StackFrame (BasicMem T))
    (env_exec : SymExecEnv sc.ctx) (TermPost : TerminationInfo → IProp GF)
    (Ψ : SymExecEnv sc.ctx → IProp GF)
    {Ω Ω₁ : SymState} {h : SymHole} {σ σ_in : SymId} {ρ : RegionVar}
    {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (h1 : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (h2 : h.insideLoanShr = false) (h3 : innerTy.hasBorrows = false) (h4 : ρ ≠ .erased)
    (h5 : ∀ r ∈ innerTy.allRegions, r = .erased ∨ r = ρ)
    (h6 : Ω.LoanFresh ℓ) (h7 : Ω.SymFresh σ_in) (h8 : Ω.AbsIdFresh aid)
    (h9 : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁)
    (h10 : expandSymRefMutReady Ω σ = true) :
    CharonStateInterp sc γt γf fr Ω env_exec -∗
    Aeneas.ITree.wpWith (sc.MSpecs γt) ⊤ TermPost
      (match env_exec.vals σ (.ref ρ innerTy .Mut) with
       | some a_ref =>
         let env₁ := (env_exec.insertVal σ_in innerTy (cast (sc.ctx.carrier_ref ρ innerTy .Mut) a_ref)).mintFreshLoan Ω.allLoans ℓ
         pure (env₁.insertBack aid fun m_in =>
           match m_in.getTyped? (.loan ℓ) innerTy with
           | some a => pure ((SlotValMap.empty sc.ctx).insert (.proj σ ρ) innerTy a)
           | none => Aeneas.ITree.ub "missing expandSymRefMut input")
       | none => Aeneas.ITree.ub "missing symB mut ref") Ψ -∗
    LUpd1 sc.env.hκ.toInstCtx γt γf ⊤ (↑unsyncN)
      iprop(∃ env' : SymExecEnv sc.ctx,
        Ψ env' ∗
        CharonStateInterp sc γt γf fr
          (Ω₁.pushAbs (RegionAbs.mk aid [ρ] []
            [.projBorrows σ (.ref ρ innerTy .Mut) [ρ], .loanMut ℓ innerTy] true)) env') := by
  have h0 := ReorgOneWithEnv_expandSymRef_sound sc hooks γt γf fr env_exec TermPost Ψ
    (.expandSymRefMut h1 h2 h3 h4 h5 h6 h7 h8 h9 h10)
    (.inl ⟨_, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩)
  exact @Eq.subst (IProp GF) (fun Q => ⊢ Q) _ _
    (by
      cases env_exec.vals σ (.ref ρ innerTy .Mut)
      · rfl
      · dsimp only
        congr; funext m_in
        cases m_in.getTyped? (.loan ℓ) innerTy <;> rfl) h0

end ExpandRefCanaries

end Aeneas.IrisWP
