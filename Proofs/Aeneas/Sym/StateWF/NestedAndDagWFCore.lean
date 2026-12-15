import Proofs.Aeneas.Sym.StateWF.ReorgWF
import Proofs.Aeneas.Sym.StateWF.StateRelWF
import Proofs.Aeneas.Sym.DagAndSig

/-!
# Function Entry (`InitSymDag`) & `drop_glue` `StateWF` Initialization (`Aeneas.Sym.StateWF.NestedAndDagWFCore`)

Proves `PartialStateWF`, `CountingWF`, and `StateWF` initialization for DAG function entry
(`InitSymDag`, `mkInitSymState?`, `mkInitSymResult?`) and `drop_glue` (`InitSymDropGlue`):

1. **Section 1 — List, Map, & Scope Bridges**:
   - `ExtTreeMap` `foldl` insertion permutations, injective `filterMap` `Nodup`,
     `dagWellScoped` region-in-`activeRegions`, and `extractExtraBodyLocals?` specs.
2. **Section 2 — `ProjOutputDag` & `InitExternDag` WF + Counting Conservation**:
   - Structural `ValWF` / `AbsEntryWF` / `AbsEntryMaskWF`, scope containment,
     no-res-borrow, loan-free parameter values, and per-kind `Nodup` & balance laws.
3. **Section 3 — `ExtSigEnv.ofInitEntries`, `InitSymDag.stateWF`, & `StateWF.initDropGlue`**:
   - `ExtSigEnv.ofInitEntries` collecting external mut borrows, shared borrows, and
     unpaired `.projBorrows` across `info.outlivesDagOrder`.
   - `InitSymDag.stateWF`, `StateWF.of_mkInitSymResult?`, `StateWF.of_mkInitSymState?`,
     `StateWF.of_initSymDropGlue`, and `StateWF.initDropGlue`.
4. **Section 4 — Kernel-Checked Sanity Canaries**.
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

/-! ## Section 1: List, `ExtTreeMap`, Scope, & Containment Bridges -/

section InitWFHelpers

theorem foldl_insert_perm {α β : Type} [DecidableEq α] [DecidableEq β]
    {cmp : α → α → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    ∀ (xs : List (α × β)) (m : Std.ExtTreeMap α β cmp),
      (xs.map Prod.fst).Nodup →
      (∀ p ∈ xs, m[p.1]? = none) →
      (xs.foldl (fun acc p => acc.insert p.1 p.2) m).toList.Perm (xs ++ m.toList)
  | [], m, _, _ => by simp
  | (k, v) :: rest, m, hnd, hdisj => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    have hdisj_rest : ∀ p ∈ rest, (m.insert k v)[p.1]? = none := fun p hp => by
      have hne : p.1 ≠ k := fun he => hnd.1 (he ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
      rw [Std.ExtTreeMap.getElem?_insert]
      split
      · exact absurd (Std.LawfulEqCmp.eq_of_compare ‹_›).symm hne
      · exact hdisj p (.tail _ hp)
    have ih := foldl_insert_perm rest (m.insert k v) hnd.2 hdisj_rest
    have hnot : (k, v) ∉ m.toList := by
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, hdisj (k, v) (.head _)]; simp
    have h1 : (m.insert k v).toList.Perm ((k, v) :: m.toList) := by
      apply cntPerm_of_nodup_iff (cntExtTreeMap_toList_nodup _) (List.nodup_cons.mpr ⟨hnot, cntExtTreeMap_toList_nodup _⟩)
      intro ⟨k', v'⟩
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some, Std.ExtTreeMap.getElem?_insert,
        List.mem_cons, Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some]
      by_cases hkk : k = k'
      · subst hkk
        simp only [Std.ReflCmp.compare_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
        rw [hdisj (k, v) (.head _)]
        exact ⟨fun h => Or.inl h.symm, fun h => h.elim Eq.symm (fun hc => by cases hc)⟩
      · simp only [mt Std.LawfulEqCmp.eq_of_compare hkk, ↓reduceIte, Prod.mk.injEq, Ne.symm hkk, false_and, false_or]
    exact ih.trans ((List.Perm.append_left rest h1).trans List.perm_middle)

private theorem list_flatMap_eq_of_mem_local {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, h x (.head _), ih (fun y hy => h y (.tail _ hy))]

theorem nodup_filterMap_of_inj {α β : Type} {f : α → Option β} {xs : List α}
    (hnd : xs.Nodup) (hinj : ∀ a₁ ∈ xs, ∀ a₂ ∈ xs, ∀ b, f a₁ = some b → f a₂ = some b → a₁ = a₂) :
    (xs.filterMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have iht := ih hnd.2 (fun a₁ ha₁ a₂ ha₂ => hinj a₁ (.tail _ ha₁) a₂ (.tail _ ha₂))
    simp only [List.filterMap_cons]
    cases hfx : f x with
    | none => exact iht
    | some b =>
      rw [List.nodup_cons]
      refine ⟨fun hm => ?_, iht⟩
      obtain ⟨y, hy, hfy⟩ := List.mem_filterMap.mp hm
      exact hnd.1 ((hinj x (.head _) y (.tail _ hy) b hfx hfy) ▸ hy)

theorem flatMap_if_beq_append_perm {α β : Type} [DecidableEq α]
    (regs : List α) (hnd : regs.Nodup) (ρ : α) (hρ : ρ ∈ regs)
    (e₀ : β) (f : α → List β) :
    (regs.flatMap fun r => (if r == ρ then [e₀] else []) ++ f r).Perm (e₀ :: regs.flatMap f) := by
  induction regs with
  | nil => cases hρ
  | cons r rs ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hρ with h_eq | htl
    · subst h_eq
      have hrest : (rs.flatMap fun r' => (if r' == ρ then [e₀] else []) ++ f r') = rs.flatMap f := by
        apply list_flatMap_eq_of_mem_local; intro r' hr'
        have hne : r' ≠ ρ := fun he => hnd.1 (he ▸ hr')
        simp [beq_false_of_ne hne]
      simp only [List.flatMap_cons, beq_self_eq_true, ↓reduceIte, List.cons_append]
      rw [hrest]
      exact .refl _
    · have hne : r ≠ ρ := fun he => hnd.1 (he ▸ htl)
      simp only [List.flatMap_cons, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact (List.Perm.append_left (f r) (ih hnd.2 htl)).trans List.perm_middle

private theorem flatMap_flatMap_assoc {α β γ : Type} (xs : List α) (f : α → List β) (g : β → List γ) :
    (xs.flatMap fun a => (f a).flatMap g) = (xs.flatMap f).flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.flatMap_append, ih]

theorem flatMap_if_beq_append_map_perm {α β γ : Type} [DecidableEq α]
    (regs : List α) (hnd : regs.Nodup) (ρ : α) (hρ : ρ ∈ regs)
    (e₀ : β) (f : α → List β) (g : β → List γ) :
    (regs.flatMap fun r => ((if r == ρ then [e₀] else []) ++ f r).flatMap g).Perm
      (g e₀ ++ regs.flatMap fun r => (f r).flatMap g) := by
  have hp := flatMap_if_beq_append_perm regs hnd ρ hρ e₀ f
  have hp' := cntPerm_flatMap hp g
  rw [List.flatMap_cons] at hp'
  rw [flatMap_flatMap_assoc, flatMap_flatMap_assoc]
  exact hp'

theorem symVal_containsLoan_of_mutLoans {v : SymVal} {ℓ : LLBC.Loan}
    (h : ℓ ∈ mutLoansInVal v) : v.containsLoan ℓ = true := by
  rw [mem_mutLoansInVal_iff] at h
  induction v using SymVal.ind with
  | loanMut _ _ => simpa [SymVal.containsLoan, SymVal.containsLoanMut] using h
  | borrowMut _ _ ih | loanShr _ _ ih =>
    simp only [SymVal.containsLoanMut] at h; simp [SymVal.containsLoan, ih h]
  | box _ ih => simp only [SymVal.containsLoanMut] at h; simp [SymVal.containsLoan, ih h]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsLoanMut, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    obtain ⟨f, hf, hcf⟩ := h; exact ⟨f, hf, ih f hf hcf⟩
  | _ => simp [SymVal.containsLoanMut] at h

theorem symVal_containsLoan_of_shrLoans {v : SymVal} {ℓ : LLBC.Loan}
    (h : ℓ ∈ shrLoansInVal v) : v.containsLoan ℓ = true := by
  rw [mem_shrLoansInVal_iff] at h
  induction v using SymVal.ind with
  | loanShr _ _ ih =>
    simp only [SymVal.containsLoanShr, Bool.or_eq_true] at h
    simp only [SymVal.containsLoan, Bool.or_eq_true]
    exact h.imp id ih
  | borrowMut _ _ ih =>
    simp only [SymVal.containsLoanShr] at h; simp [SymVal.containsLoan, ih h]
  | box _ ih => simp only [SymVal.containsLoanShr] at h; simp [SymVal.containsLoan, ih h]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsLoanShr, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    obtain ⟨f, hf, hcf⟩ := h; exact ⟨f, hf, ih f hf hcf⟩
  | _ => simp [SymVal.containsLoanShr] at h

theorem symVal_containsLoan_of_mutBorrows {v : SymVal} {ℓ : LLBC.Loan}
    (h : ℓ ∈ mutBorrowsInVal v) : v.containsLoan ℓ = true := by
  rw [mem_mutBorrowsInVal_iff] at h
  induction v using SymVal.ind with
  | borrowMut _ _ ih =>
    simp only [SymVal.containsBorrowMut, Bool.or_eq_true] at h
    simp only [SymVal.containsLoan, Bool.or_eq_true]
    exact h.imp id ih
  | loanShr _ _ ih | box _ ih =>
    simp only [SymVal.containsBorrowMut] at h; simp [SymVal.containsLoan, ih h]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at h
    simp only [SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    obtain ⟨f, hf, hcf⟩ := h; exact ⟨f, hf, ih f hf hcf⟩
  | _ => simp [SymVal.containsBorrowMut] at h

theorem symVal_containsLoan_of_shrBorrows {v : SymVal} {ℓ : LLBC.Loan}
    (h : ℓ ∈ shrBorrowsInVal v) : v.containsLoan ℓ = true := by
  have hc : v.containsBorrowShrRes ℓ = true := (mem_shrOrResBorrowsInVal_iff ℓ v).mp (Or.inl h)
  exact SymVal.containsLoan_of_containsBorrowShrRes hc

theorem absProjEntry_containsLoan_of_mutLoans {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : ℓ ∈ mutLoansInAbsEntry e) : e.containsLoan ℓ = true := by
  cases e with
  | loanMut _ _ => simpa [mutLoansInAbsEntry, AbsProjEntry.containsLoan] using h
  | borrowMut _ v | loanShr _ v =>
    simp only [mutLoansInAbsEntry] at h
    simp [AbsProjEntry.containsLoan, symVal_containsLoan_of_mutLoans h]
  | _ => simp [mutLoansInAbsEntry] at h

theorem absProjEntry_containsLoan_of_shrLoans {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : ℓ ∈ shrLoansInAbsEntry e) : e.containsLoan ℓ = true := by
  cases e with
  | loanShr _ v =>
    simp only [shrLoansInAbsEntry, List.mem_cons] at h
    rcases h with rfl | htl
    · simp [AbsProjEntry.containsLoan]
    · simp [AbsProjEntry.containsLoan, symVal_containsLoan_of_shrLoans htl]
  | borrowMut _ v =>
    simp only [shrLoansInAbsEntry] at h
    simp [AbsProjEntry.containsLoan, symVal_containsLoan_of_shrLoans h]
  | _ => simp [shrLoansInAbsEntry] at h

theorem absProjEntry_containsLoan_of_mutBorrows {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : ℓ ∈ mutBorrowsInAbsEntry e) : e.containsLoan ℓ = true := by
  cases e with
  | borrowMut _ v =>
    simp only [mutBorrowsInAbsEntry, List.mem_cons] at h
    rcases h with rfl | htl
    · simp [AbsProjEntry.containsLoan]
    · simp [AbsProjEntry.containsLoan, symVal_containsLoan_of_mutBorrows htl]
  | loanShr _ v =>
    simp only [mutBorrowsInAbsEntry] at h
    simp [AbsProjEntry.containsLoan, symVal_containsLoan_of_mutBorrows h]
  | _ => simp [mutBorrowsInAbsEntry] at h

theorem absProjEntry_containsLoan_of_shrBorrows {e : AbsProjEntry} {ℓ : LLBC.Loan}
    (h : ℓ ∈ shrBorrowsInAbsEntry e) : e.containsLoan ℓ = true := by
  cases e with
  | borrowShr _ _ => simpa [shrBorrowsInAbsEntry, AbsProjEntry.containsLoan] using h
  | borrowMut _ v | loanShr _ v =>
    simp only [shrBorrowsInAbsEntry] at h
    simp [AbsProjEntry.containsLoan, symVal_containsLoan_of_shrBorrows h]
  | _ => simp [shrBorrowsInAbsEntry] at h

theorem absProjEntry_containsSym_of_valSyms {e : AbsProjEntry} {σ : SymId}
    (h : σ ∈ valSymsInAbsEntry e) : e.containsSym σ = true := by
  rw [mem_valSymsInAbsEntry_iff] at h
  exact AbsProjEntry.containsSym_of_containsValSym h

mutual
  theorem dagWellScoped_traitRef_allRegions {nt nc : Nat} {regOk : RegionVar → Bool}
      (tr : SymTraitRef) (h : tr.dagWellScoped nt nc regOk = true) :
      ∀ r ∈ tr.allRegions, regOk r = true := by
    cases tr with
    | clause _ | selfId => intro r hr; simp [SymTraitRef.allRegions] at hr
    | parentClause b _ | itemClause b _ _ =>
      simpa [SymTraitRef.allRegions] using
        dagWellScoped_traitRef_allRegions b (by simpa [SymTraitRef.dagWellScoped] using h)
    | traitImpl id rs ts cs trs =>
      rw [SymTraitRef.dagWellScoped] at h
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at h
      intro r hr; simp only [SymTraitRef.allRegions, List.mem_append, List.mem_flatMap,
        List.mem_attach, true_and, Subtype.exists] at hr
      rcases hr with (h1 | ⟨t, ht, hrt⟩) | ⟨tr', htr', hrtr⟩
      · exact h.1.1 r h1
      · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact dagWellScoped_ty_allRegions t (h.1.2 ⟨t, ht⟩) r hrt
      · have : sizeOf tr' < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt htr'
        exact dagWellScoped_traitRef_allRegions tr' (h.2 ⟨tr', htr'⟩) r hrtr
    | builtinOrAuto tid assocTys =>
      rw [SymTraitRef.dagWellScoped] at h
      simp only [List.all_eq_true, List.mem_attach, true_implies] at h
      intro r hr; simp only [SymTraitRef.allRegions, List.mem_flatMap, List.mem_attach,
        true_and, Subtype.exists, Prod.exists] at hr
      obtain ⟨aid, t, ht, hrt⟩ := hr
      have : sizeOf t < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) :=
        SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      exact dagWellScoped_ty_allRegions t (h ⟨(aid, t), ht⟩) r hrt
  termination_by sizeOf tr

  theorem dagWellScoped_ty_allRegions {nt nc : Nat} {regOk : RegionVar → Bool}
      (τ : SymTy) (h : τ.dagWellScoped nt nc regOk = true) :
      ∀ r ∈ τ.allRegions, regOk r = true := by
    cases τ with
    | scalar _ | typeVar _ | never => intro r hr; simp [SymTy.allRegions] at hr
    | tuple elems =>
      rw [SymTy.dagWellScoped] at h
      simp only [List.all_eq_true, List.mem_attach, true_implies] at h
      intro r hr; simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
      obtain ⟨e, he, hre⟩ := hr
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact dagWellScoped_ty_allRegions e (h ⟨e, he⟩) r hre
    | array elem _ | slice elem | box elem | rawPtr elem _ | pattern elem _ =>
      simpa [SymTy.allRegions] using dagWellScoped_ty_allRegions elem (by simpa [SymTy.dagWellScoped] using h)
    | ref ρ inner _ =>
      rw [SymTy.dagWellScoped] at h; simp only [Bool.and_eq_true] at h
      intro r hr; rw [SymTy.allRegions] at hr; rcases List.mem_cons.mp hr with rfl | htl
      · exact h.1
      · exact dagWellScoped_ty_allRegions inner h.2 r htl
    | fnDef _ rs =>
      rw [SymTy.dagWellScoped] at h; simp only [List.all_eq_true] at h
      intro r hr; rw [SymTy.allRegions] at hr; exact h r hr
    | fnPtr inputs output =>
      rw [SymTy.dagWellScoped] at h
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at h
      intro r hr; simp only [SymTy.allRegions, List.mem_append, List.mem_flatMap,
        List.mem_attach, true_and, Subtype.exists] at hr
      rcases hr with ⟨e, he, hre⟩ | hro
      · have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact dagWellScoped_ty_allRegions e (h.1 ⟨e, he⟩) r hre
      · exact dagWellScoped_ty_allRegions output h.2 r hro
    | adt id rs ts cs trs =>
      rw [SymTy.dagWellScoped] at h
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at h
      intro r hr; simp only [SymTy.allRegions, List.mem_append, List.mem_flatMap,
        List.mem_attach, true_and, Subtype.exists] at hr
      rcases hr with (h1 | ⟨e, he, hre⟩) | ⟨tr, htr, hrtr⟩
      · exact h.1.1 r h1
      · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact dagWellScoped_ty_allRegions e (h.1.2 ⟨e, he⟩) r hre
      · have : sizeOf tr < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt htr
        exact dagWellScoped_traitRef_allRegions tr (h.2 ⟨tr, htr⟩) r hrtr
    | traitType tr _ =>
      simpa [SymTy.allRegions] using dagWellScoped_traitRef_allRegions tr (by simpa [SymTy.dagWellScoped] using h)
  termination_by sizeOf τ
end

theorem dagWellScopedFor_inputs_activeRegions {fd : FunDecl} {sig : SymFunSig}
    {extraTys : List SymTy} (h : sig.dagWellScopedFor fd extraTys = true) :
    ∀ τ ∈ sig.inputs, ∀ r ∈ τ.allRegions, r ≠ .erased → r ∈ sig.activeRegions := by
  simp only [SymFunSig.dagWellScopedFor, Bool.and_eq_true, List.all_eq_true] at h
  intro τ hτ r hr hne
  have hok := dagWellScoped_ty_allRegions τ (h.1.1.2 τ hτ) r hr
  cases r with
  | erased => exact absurd rfl hne
  | bound _ _ | body _ => simp at hok
  | free rid =>
    simp only [Bool.and_eq_true, List.contains_iff_mem] at hok
    exact hok.2

theorem extractExtraBodyLocals?_spec {krate : Crate} {aliasFuel : Nat} {fd : FunDecl}
    {argCount : Nat} {extraLocals : List (LocalId × SymTy)}
    (h : extractExtraBodyLocals? krate aliasFuel fd argCount = some extraLocals) :
    (extraLocals.map Prod.fst).Nodup ∧ ∀ p ∈ extraLocals, argCount < p.1 := by
  dsimp only [extractExtraBodyLocals?] at h
  cases hbody : fd.body with
  | none => rw [hbody] at h; simp only [Option.some.injEq] at h; subst h; exact ⟨.nil, fun _ hm => by cases hm⟩
  | some body =>
    rw [hbody] at h
    cases hc : (body.argCount != argCount) with
    | true => simp [hc] at h
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      have hgo : ∀ (lds : List LocalDecl) (pairs : List (LocalId × SymTy)),
          (∀ ld ∈ lds, argCount < ld.index) →
          extractExtraBodyLocals?.go krate aliasFuel lds = some pairs →
          ∀ p ∈ pairs, argCount < p.1 := by
        intro lds; induction lds with
        | nil => intro pairs _ hg; simp only [extractExtraBodyLocals?.go, Option.some.injEq] at hg; subst hg; intro _ hm; cases hm
        | cons ld rest ih =>
          intro pairs hgt hg
          dsimp only [extractExtraBodyLocals?.go] at hg
          cases hty : SymTy.ofLLBCTy? krate aliasFuel ld.ty <;> simp only [hty] at hg
          · cases hg
          · cases htl : extractExtraBodyLocals?.go krate aliasFuel rest <;> simp only [htl] at hg
            · cases hg
            · simp only [Option.some.injEq] at hg; subst hg
              intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
              · exact hgt ld (.head _)
              · exact ih _ (fun x hx => hgt x (.tail _ hx)) htl p hp'
      cases hg : extractExtraBodyLocals?.go krate aliasFuel (body.locals.filter fun ld => ld.index > argCount) with
      | none => simp [hg] at h
      | some pairs =>
        simp only [hg] at h
        split at h <;> try contradiction
        rename_i hnd'
        injection h with heq; subst heq
        exact ⟨hnd', hgo _ _ (fun ld hld => of_decide_eq_true (List.mem_filter.mp hld).2) hg⟩

end InitWFHelpers

/-! ## Section 2: `ProjOutputDag` & `InitExternDag` WF + Counting Conservation -/

section DagOutputAndExternWF

private def extProjsOf (regs : List RegionVar) (A P : RegionVar → List AbsProjEntry) :
    List (SymId × RegionVar) :=
  regs.flatMap fun ρ =>
    let hasPipeLoan (σ : SymId) : Bool :=
      (P ρ).any fun | .symProj σ' _ _ true => σ' == σ | _ => false
    (A ρ).filterMap fun
      | .projBorrows σ _ [ρ'] => if ρ' == ρ && !hasPipeLoan σ then some (σ, ρ) else none
      | _ => none

private theorem extProjsOf_mem_spec {regs : List RegionVar} {A P : RegionVar → List AbsProjEntry}
    {σ : SymId} {ρ : RegionVar} (h : (σ, ρ) ∈ extProjsOf regs A P) :
    ρ ∈ regs ∧ ∃ τ, .projBorrows σ τ [ρ] ∈ A ρ ∧
      (P ρ).any (fun | .symProj σ' _ _ true => σ' == σ | _ => false) = false := by
  simp only [extProjsOf, List.mem_flatMap, List.mem_filterMap] at h
  rcases h with ⟨r, hr, e, he, hif⟩
  cases e with
  | projBorrows σ' τ' rs' =>
    cases rs' with
    | nil => simp at hif
    | cons ρ' tl =>
      cases tl with
      | cons _ _ => simp at hif
      | nil =>
        dsimp only at hif; split at hif <;> try contradiction
        rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
        injection hif with hp; cases hp
        exact ⟨hr, τ', hc.1.symm ▸ he, hc.2⟩
  | _ => simp at hif

private theorem list_filterMap_congr_mem {α β : Type} {f g : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filterMap_cons, h x (.head _)]
    cases f x <;> simp [ih (fun y hy => h y (.tail _ hy))]

private theorem extProjsOf_nil {regs : List RegionVar} :
    extProjsOf regs (fun _ => []) (fun _ => []) = [] := by
  induction regs with | nil => rfl | cons _ _ _ => dsimp only [extProjsOf] at *; simp [List.flatMap_eq_nil_iff]

private theorem extProjsOf_append_perm {regs : List RegionVar}
    {Ah Ph At Pt : RegionVar → List AbsProjEntry} (hdisj : DisjAbsDagSym Ah Ph At Pt) :
    (extProjsOf regs (fun r => Ah r ++ At r) (fun r => Ph r ++ Pt r)).Perm
      (extProjsOf regs Ah Ph ++ extProjsOf regs At Pt) := by
  induction regs with
  | nil => simp [extProjsOf]
  | cons r rs ih =>
    simp only [extProjsOf, List.flatMap_cons] at ih ⊢
    have hstep : (let hasPipeLoan := fun σ => (Ph r ++ Pt r).any fun | .symProj σ' _ _ true => σ' == σ | _ => false
        (Ah r ++ At r).filterMap fun | .projBorrows σ _ [ρ'] => if ρ' == r && !hasPipeLoan σ then some (σ, r) else none | _ => none) =
        ((let hasPipeLoan := fun σ => (Ph r).any fun | .symProj σ' _ _ true => σ' == σ | _ => false
          (Ah r).filterMap fun | .projBorrows σ _ [ρ'] => if ρ' == r && !hasPipeLoan σ then some (σ, r) else none | _ => none) ++
         (let hasPipeLoan := fun σ => (Pt r).any fun | .symProj σ' _ _ true => σ' == σ | _ => false
          (At r).filterMap fun | .projBorrows σ _ [ρ'] => if ρ' == r && !hasPipeLoan σ then some (σ, r) else none | _ => none)) := by
      dsimp only; rw [List.filterMap_append]; congr 1
      · apply list_filterMap_congr_mem; intro e he
        cases e with
        | projBorrows σ _ rs' =>
          cases rs' with
          | nil => rfl
          | cons ρ' tl =>
            cases tl with
            | cons _ _ => rfl
            | nil =>
              have hnot : (Pt r).any (fun | .symProj σ' _ _ true => σ' == σ | _ => false) = false := by
                cases h : (Pt r).any (fun | .symProj σ' _ _ true => σ' == σ | _ => false) with
                | false => rfl
                | true =>
                  exfalso; obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp h
                  exact (hdisj σ (Or.inl ⟨r, _, he, by simp [AbsProjEntry.containsSym]⟩)).2
                    ⟨r, e', he', by cases e' with | symProj _ _ _ il => cases il <;> simp at hc' ⊢; simp [AbsProjEntry.containsSym, hc'] | _ => simp at hc'⟩
              simp [List.any_append, hnot]
        | _ => rfl
      · apply list_filterMap_congr_mem; intro e he
        cases e with
        | projBorrows σ _ rs' =>
          cases rs' with
          | nil => rfl
          | cons ρ' tl =>
            cases tl with
            | cons _ _ => rfl
            | nil =>
              have hnot : (Ph r).any (fun | .symProj σ' _ _ true => σ' == σ | _ => false) = false := by
                cases h : (Ph r).any (fun | .symProj σ' _ _ true => σ' == σ | _ => false) with
                | false => rfl
                | true =>
                  exfalso; obtain ⟨e', he', hc'⟩ := List.any_eq_true.mp h
                  exact (hdisj σ (Or.inr ⟨r, e', he', by cases e' with | symProj _ _ _ il => cases il <;> simp at hc' ⊢; simp [AbsProjEntry.containsSym, hc'] | _ => simp at hc'⟩)).1
                    ⟨r, _, he, by simp [AbsProjEntry.containsSym]⟩
              simp [List.any_append, hnot]
        | _ => rfl
    rw [hstep]
    let a := (Ah r).filterMap fun | .projBorrows σ _ [ρ'] => if ρ' == r && !((Ph r).any fun | .symProj σ' _ _ true => σ' == σ | _ => false) then some (σ, r) else none | _ => none
    let b := (At r).filterMap fun | .projBorrows σ _ [ρ'] => if ρ' == r && !((Pt r).any fun | .symProj σ' _ _ true => σ' == σ | _ => false) then some (σ, r) else none | _ => none
    change ((a ++ b) ++ _).Perm ((a ++ _) ++ (b ++ _))
    refine (List.Perm.append_left (a ++ b) ih).trans ?_
    simp only [List.append_assoc]
    exact List.Perm.append_left a (List.perm_append_comm_assoc b _ _)

private theorem nodup_append_of_disj {α : Type} {xs ys : List α}
    (hx : xs.Nodup) (hy : ys.Nodup) (hdisj : ∀ a ∈ xs, a ∉ ys) : (xs ++ ys).Nodup :=
  List.nodup_append.mpr ⟨hx, hy, fun a ha _ hb he => hdisj a ha (he ▸ hb)⟩

private theorem perm_interleave_4 {α : Type} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simp only [List.append_assoc]
  exact List.Perm.append_left a (List.perm_append_comm_assoc b c d)

private theorem flatMap_const_nil (regs : List RegionVar) {α : Type} :
    (regs.flatMap fun _ => ([] : List α)) = [] :=
  List.flatMap_eq_nil_iff.mpr fun _ _ => rfl

private theorem flatMap_append_abs_perm {α : Type} (regs : List RegionVar)
    (A₁ A₂ : RegionVar → List AbsProjEntry) (f : AbsProjEntry → List α) :
    (regs.flatMap fun r => (A₁ r ++ A₂ r).flatMap f).Perm
      (regs.flatMap (fun r => (A₁ r).flatMap f) ++ regs.flatMap (fun r => (A₂ r).flatMap f)) := by
  induction regs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons]
    have hr : ((A₁ r ++ A₂ r).flatMap f) = (A₁ r).flatMap f ++ (A₂ r).flatMap f := List.flatMap_append
    rw [hr]
    exact (List.Perm.append_left ((A₁ r).flatMap f ++ (A₂ r).flatMap f) ih).trans
      (perm_interleave_4 _ _ _ _)

private theorem flatMap_append_entries_perm (regs : List RegionVar)
    (A₁ A₂ : RegionVar → List AbsProjEntry) :
    (regs.flatMap fun r => A₁ r ++ A₂ r).Perm (regs.flatMap A₁ ++ regs.flatMap A₂) := by
  induction regs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatMap_cons]
    exact (List.Perm.append_left (A₁ r ++ A₂ r) ih).trans (perm_interleave_4 _ _ _ _)

private theorem list_map_append_sum {α : Type} (xs ys : List α) (f : α → Nat) :
    ((xs ++ ys).map f).sum = (xs.map f).sum + (ys.map f).sum := by
  simp [List.map_append, List.sum_append]

private theorem symsInVal_sym (σ : SymId) (τ : SymTy) : symsInVal (.sym σ τ) = [σ] := by
  simp [symsInVal, collectInVal.eq_def]
private theorem symsInVal_borrowShr (ℓ : LLBC.Loan) (τ : SymTy) : symsInVal (.borrowShr ℓ τ) = [] := by
  simp [symsInVal, collectInVal.eq_def]
private theorem symsInVal_borrowMut (ℓ : LLBC.Loan) (v : SymVal) : symsInVal (.borrowMut ℓ v) = symsInVal v := by
  simp [symsInVal, collectInVal_borrowMut]
private theorem mutLoansInVal_sym (σ : SymId) (τ : SymTy) : mutLoansInVal (.sym σ τ) = [] := by
  simp [mutLoansInVal, collectInVal.eq_def]
private theorem shrLoansInVal_sym (σ : SymId) (τ : SymTy) : shrLoansInVal (.sym σ τ) = [] := by
  simp [shrLoansInVal, collectInVal.eq_def]
private theorem mutBorrowsInVal_sym (σ : SymId) (τ : SymTy) : mutBorrowsInVal (.sym σ τ) = [] := by
  simp [mutBorrowsInVal, collectInVal.eq_def]
private theorem mutBorrowsInVal_borrowShr (ℓ : LLBC.Loan) (τ : SymTy) : mutBorrowsInVal (.borrowShr ℓ τ) = [] := by
  simp [mutBorrowsInVal, collectInVal.eq_def]
private theorem mutBorrowsInVal_borrowMut (ℓ : LLBC.Loan) (v : SymVal) : mutBorrowsInVal (.borrowMut ℓ v) = ℓ :: mutBorrowsInVal v := by
  simp [mutBorrowsInVal, collectInVal_borrowMut]
private theorem shrBorrowsInVal_sym (σ : SymId) (τ : SymTy) : shrBorrowsInVal (.sym σ τ) = [] := by
  simp [shrBorrowsInVal, collectInVal.eq_def]
private theorem shrBorrowsInVal_borrowShr (ℓ : LLBC.Loan) (τ : SymTy) : shrBorrowsInVal (.borrowShr ℓ τ) = [ℓ] := by
  simp [shrBorrowsInVal, collectInVal.eq_def]
private theorem shrBorrowsInVal_borrowMut (ℓ : LLBC.Loan) (v : SymVal) : shrBorrowsInVal (.borrowMut ℓ v) = shrBorrowsInVal v := by
  simp [shrBorrowsInVal, collectInVal_borrowMut]
private theorem symVal_countSymBRegion_borrowMut (σ' : SymId) (r' : RegionVar) (ℓ : LLBC.Loan) (v : SymVal) :
    (SymVal.borrowMut ℓ v).countSymBRegion σ' r' = v.countSymBRegion σ' r' := by
  rw [SymVal.countSymBRegion.eq_def]
private theorem symVal_countSymBRegion_symB (σ' : SymId) (r' : RegionVar) (σ : SymId) (τ : SymTy) :
    (SymVal.symB σ τ).countSymBRegion σ' r' = if σ == σ' && r' != .erased && τ.containsRegion r' then 1 else 0 := by
  rw [SymVal.countSymBRegion.eq_def]

private theorem nodup_map_snd_const {α β : Type} (c : α) :
    ∀ {xs : List β}, xs.Nodup → (xs.map fun b => (c, b)).Nodup
  | [], _ => .nil
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, nodup_map_snd_const c hnd.2⟩
    obtain ⟨y, hy, hye⟩ := List.mem_map.mp hm
    have hyx : y = x := by simpa using (Prod.ext_iff.mp hye).2
    subst hyx; exact hnd.1 hy

private theorem flatMap_map_sum_eq (F : RegionVar → List AbsProjEntry) (g : AbsProjEntry → Nat) :
    ∀ rs : List RegionVar, ((rs.flatMap F).map g).sum = (rs.map fun r => ((F r).map g).sum).sum
  | [] => rfl
  | r :: rs => by simp [List.flatMap_cons, List.map_append, List.sum_append, flatMap_map_sum_eq F g rs]

private theorem sum_region_indicator_eq (r : RegionVar) (b : Bool) :
    ∀ {xs : List RegionVar}, xs.Nodup → (b = true → r ∈ xs) →
      (xs.map fun r₀ => if r₀ == r && b then 1 else 0).sum = if b then 1 else 0 := by
  intro xs hnd hcov
  by_cases hr : r ∈ xs
  · induction xs with
    | nil => cases hr
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hr with rfl | htl
      · have h0 : (xs.map fun r₀ => if r₀ == r && b then 1 else 0).sum = 0 :=
          cntList_sum_eq_zero_of_all fun r₀ hr₀ => by
            have hne0 : r₀ ≠ r := fun he => hnd.1 (he ▸ hr₀); simp [beq_false_of_ne hne0]
        rw [h0, Nat.add_zero]; cases b <;> simp
      · have hne_x : x ≠ r := fun he => hnd.1 (he ▸ htl)
        simp only [beq_false_of_ne hne_x, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih hnd.2 (fun _ => htl) htl
  · have hbf : b = false := by cases hb : b with | false => rfl | true => exact absurd (hcov hb) hr
    subst hbf; simp [cntList_sum_eq_zero_of_all (fun _ _ => rfl)]

private theorem count_region_filter_pair (σ₀ σ : SymId) (r : RegionVar) (p : RegionVar → Bool) :
    ∀ {xs : List RegionVar}, xs.Nodup → (p r = true → r ∈ xs) →
      ((xs.filter p).map fun r₀ => (σ₀, r₀)).count (σ, r) = if σ = σ₀ && p r then 1 else 0 := by
  intro xs hnd hcov
  by_cases hr : r ∈ xs
  · induction xs with
    | nil => cases hr
    | cons x xs ih =>
      rw [List.nodup_cons] at hnd
      rcases List.mem_cons.mp hr with rfl | htl
      · have h0 : ((xs.filter p).map fun r₀ => (σ₀, r₀)).count (σ, r) = 0 := by
          rw [List.count_eq_zero, List.mem_map]; rintro ⟨y, hy, hye⟩
          have hye' : y = r := by simpa using (Prod.ext_iff.mp hye).2
          subst hye'; exact hnd.1 (List.mem_filter.mp hy).1
        simp only [List.filter_cons]; cases hpx : p r with
        | false => simp [h0]
        | true =>
          simp only [↓reduceIte, List.map_cons, List.count_cons]
          by_cases hσ : σ = σ₀
          · subst hσ; simp [h0]
          · simp [hσ, h0, Ne.symm]
      · have hne_x : x ≠ r := fun he => hnd.1 (he ▸ htl)
        simp only [List.filter_cons]
        split
        · simp only [List.map_cons, List.count_cons, show ((σ₀, x) == (σ, r)) = false by simp [hne_x]]
          simpa using ih hnd.2 (fun _ => htl) htl
        · exact ih hnd.2 (fun _ => htl) htl
  · have hpf : p r = false := by cases hp : p r with | false => rfl | true => exact absurd (hcov hp) hr
    have h0 : ((xs.filter p).map fun r₀ => (σ₀, r₀)).count (σ, r) = 0 := by
      rw [List.count_eq_zero, List.mem_map]; rintro ⟨y, hy, hye⟩
      have hye' : y = r := by simpa using (Prod.ext_iff.mp hye).2
      subst hye'; exact hr (List.mem_filter.mp hy).1
    rw [h0, hpf]; simp

private theorem sum_if_region_count (r₀ r : RegionVar) (hr : r ≠ .erased) (σ σ₀ : SymId) (τ : SymTy)
    (e : AbsProjEntry) (g : AbsProjEntry → Nat) (hg : g e = if σ₀ == σ && [r₀].contains r then 1 else 0) :
    ((if r₀ != .erased && τ.containsRegion r₀ then [e] else []).map g).sum =
      if r₀ == r && (σ == σ₀ && τ.containsRegion r) then 1 else 0 := by
  by_cases hcon : (r₀ != .erased && τ.containsRegion r₀) = true
  · simp only [hcon, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, hg,
      List.contains_eq_mem, List.mem_singleton]
    by_cases hr₀ : r₀ = r <;> by_cases hσ : σ₀ = σ <;> by_cases htr : τ.containsRegion r = true <;>
      simp [hr₀, hσ, htr, Ne.symm, hr] at hcon ⊢
  · have hcf : (r₀ != .erased && τ.containsRegion r₀) = false := Bool.eq_false_iff.mpr hcon
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil]
    by_cases hr₀ : r₀ = r <;> by_cases htr : τ.containsRegion r = true
    · subst hr₀; simp [hr, htr] at hcf
    · simp [htr]
    · simp [hr₀, Ne.symm]
    · simp [hr₀, Ne.symm]

private theorem mutBorrowsInVal_ignored (τ : SymTy) : mutBorrowsInVal (.ignored τ) = [] := by
  simp [mutBorrowsInVal, collectInVal.eq_def]
private theorem shrBorrowsInVal_ignored (τ : SymTy) : shrBorrowsInVal (.ignored τ) = [] := by
  simp [shrBorrowsInVal, collectInVal.eq_def]

private theorem absEntry_containsSym_of_countProjLoanRegion_pos {e : AbsProjEntry} {σ : SymId} {r : RegionVar}
    (h : 1 ≤ e.countProjLoanRegion σ r) : e.containsSym σ = true := by
  cases e with
  | projLoans σ' _ R =>
    simp only [AbsProjEntry.countProjLoanRegion] at h
    split at h <;> try omega
    rename_i hc; rw [Bool.and_eq_true, beq_iff_eq] at hc; simp [AbsProjEntry.containsSym, hc.1]
  | symProj σ' _ R il =>
    cases il
    · simp [AbsProjEntry.countProjLoanRegion] at h
    · simp only [AbsProjEntry.countProjLoanRegion] at h
      split at h <;> try omega
      rename_i hc; rw [Bool.and_eq_true, beq_iff_eq] at hc; simp [AbsProjEntry.containsSym, hc.1]
  | _ => simp [AbsProjEntry.countProjLoanRegion] at h

mutual
  private theorem projOutputDag_props (krate : Crate) (regs : List RegionVar) (hnd : regs.Nodup) :
      ∀ {Ω : SymState} {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry}
        {S : List (LLBC.Loan × SymTy)},
        ProjOutputDag Ω τ v A P S →
        (∀ r ∈ τ.allRegions, r ≠ .erased → r ∈ regs) →
        ValWF krate false v false ∧
        v.isLoanShr = false ∧ v.hasLoans = false ∧ v.hasOuterLoan = false ∧ v.hasResBorrow = false ∧
        (∀ r, P r = []) ∧
        (∀ r, ∀ e ∈ A r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
        (∀ r, (A r).isEmpty = false → r ≠ .erased ∧ r ∈ τ.allRegions) ∧
        (symsInVal v ++ regs.flatMap (fun r => (A r).flatMap valSymsInAbsEntry)).Nodup ∧
        (regs.flatMap (fun r => (A r).flatMap mutLoansInAbsEntry)).Nodup ∧
        (mutBorrowsInVal v ++ regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry)).Nodup ∧
        (∀ ℓ, (mutBorrowsInVal v).count ℓ + (regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry)).count ℓ =
          (regs.flatMap (fun r => (A r).flatMap mutLoansInAbsEntry)).count ℓ) ∧
        (S.map Prod.fst ++ regs.flatMap (fun r => (A r).flatMap shrLoansInAbsEntry)).Nodup ∧
        (∀ ℓ, (shrBorrowsInVal v).count ℓ + (regs.flatMap (fun r => (A r).flatMap shrBorrowsInAbsEntry)).count ℓ =
          (S.map Prod.fst).count ℓ + (regs.flatMap (fun r => (A r).flatMap shrLoansInAbsEntry)).count ℓ) ∧
        (∀ ℓ, ℓ ∈ regs.flatMap (fun r => (A r).flatMap mutLoansInAbsEntry) →
          ℓ ∉ S.map Prod.fst ++ regs.flatMap (fun r => (A r).flatMap shrLoansInAbsEntry)) ∧
        (∀ σ r, r ≠ .erased →
          v.countSymBRegion σ r + ((regs.flatMap A).map (AbsProjEntry.countProjBorrowRegion σ r)).sum =
            ((regs.flatMap A).map (AbsProjEntry.countProjLoanRegion σ r)).sum ∧
          ((regs.flatMap A).map (AbsProjEntry.countProjLoanRegion σ r)).sum ≤ 1)
    | _, _, _, _, _, _, .symbolic _ _, _ => by
      refine ⟨ValWF.sym _ _, rfl, by simp [SymVal.hasLoans], by simp [SymVal.hasOuterLoan],
        by simp [SymVal.hasResBorrow], fun _ => rfl, fun _ _ h => (by cases h), fun _ h => (by simp at h),
        by simp [symsInVal_sym, flatMap_const_nil], by simp [flatMap_const_nil],
        by simp [mutBorrowsInVal_sym, flatMap_const_nil], fun _ => by simp [mutBorrowsInVal_sym, flatMap_const_nil],
        by simp [flatMap_const_nil], fun _ => by simp [shrBorrowsInVal_sym, flatMap_const_nil],
        fun _ hm => (by simp [List.mem_flatMap] at hm), fun _ _ _ => by simp [SymVal.countSymBRegion, flatMap_const_nil]⟩
    | _, _, _, _, _, _, .tuple hlist, hcov => by
      have ih := projOutputDagList_props krate regs hnd hlist (fun r hr hne => by
        simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hcov
        obtain ⟨t, ht, hrt⟩ := List.mem_flatMap.mp hr
        exact hcov r ⟨t, ht, hrt⟩ hne)
      rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
      have hfm_all : ∀ (xs : List SymTy), (xs.attach.flatMap fun x => x.1.allRegions) = xs.flatMap SymTy.allRegions := fun xs => by
        induction xs with | nil => rfl | cons x xs ihs => simp [List.attach_cons, List.flatMap_map, ihs]
      refine ⟨(ValWF.tuple_iff _).mpr h1, rfl, ?_, ?_, ?_,
        h3, h4, fun r hr => ?_, ?_, h7, ?_, fun ℓ => ?_, h10, fun ℓ => ?_, h12, fun σ r hne => ?_⟩
      · simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact fun ⟨f, hf⟩ => (h2 f hf).2.1
      · simp only [SymVal.hasOuterLoan, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact fun ⟨f, hf⟩ => (h2 f hf).2.2.1
      · simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact fun ⟨f, hf⟩ => (h2 f hf).2.2.2
      · have := h5 r hr; exact ⟨this.1, by simpa [SymTy.allRegions, hfm_all] using this.2⟩
      · simpa [symsInVal, collectInVal_tuple] using h6
      · simpa [mutBorrowsInVal, collectInVal_tuple] using h8
      · simpa [mutBorrowsInVal, collectInVal_tuple] using h9 ℓ
      · simpa [shrBorrowsInVal, collectInVal_tuple] using h11 ℓ
      · have hsum := h13 σ r hne
        rw [SymVal.countSymBRegion.eq_def]; simp only [List.map_attach_eq_pmap, List.pmap_eq_map]; exact hsum
    | _, _, _, _, _, _, .box _ hinner, hcov => by
      have ih := projOutputDag_props krate regs hnd hinner (fun r hr hne => hcov r (by simpa [SymTy.allRegions] using hr) hne)
      rcases ih with ⟨h1, _, h3, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      refine ⟨(ValWF.box_iff _).mpr h1, rfl, by simpa [SymVal.hasLoans] using h3,
        by simp [SymVal.hasOuterLoan], by simpa [SymVal.hasResBorrow] using h5,
        h6, h7, fun r hr => let ⟨a, b⟩ := h8 r hr; ⟨a, by simpa [SymTy.allRegions] using b⟩,
        by simpa [symsInVal, collectInVal_box] using h9, h10,
        by simpa [mutBorrowsInVal, collectInVal_box] using h11,
        fun ℓ => by simpa [mutBorrowsInVal, collectInVal_box] using h12 ℓ, h13,
        fun ℓ => by simpa [shrBorrowsInVal, collectInVal_box] using h14 ℓ, h15, fun σ r hne => ?_⟩
      have hsum := h16 σ r hne; conv => lhs; lhs; rw [SymVal.countSymBRegion.eq_def]
      exact hsum
    | _, _, _, _, _, _, .pattern _ hinner, hcov => by
      have ih := projOutputDag_props krate regs hnd hinner (fun r hr hne => hcov r (by simpa [SymTy.allRegions] using hr) hne)
      rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, fun r hr => let ⟨a, b⟩ := h8 r hr; ⟨a, by simpa [SymTy.allRegions] using b⟩,
        h9, h10, h11, h12, h13, h14, h15, h16⟩
    | _, _, _, _, _, _, .sharedStatic (τ := τ) (ℓ := ℓ) _ _, _ => by
      refine ⟨ValWF.borrowShr _ _, rfl, by simp [SymVal.hasLoans], by simp [SymVal.hasOuterLoan],
        by simp [SymVal.hasResBorrow], fun _ => rfl, fun _ _ h => (by cases h), fun _ h => (by simp at h),
        by simp [symsInVal_borrowShr, flatMap_const_nil], by simp [flatMap_const_nil],
        by simp [mutBorrowsInVal_borrowShr, flatMap_const_nil], fun _ => by simp [mutBorrowsInVal_borrowShr, flatMap_const_nil],
        by simp [flatMap_const_nil], fun _ => by simp [shrBorrowsInVal_borrowShr, flatMap_const_nil],
        fun _ hm => (by simp [List.mem_flatMap] at hm), fun _ _ _ => by simp [SymVal.countSymBRegion, flatMap_const_nil]⟩
    | _, _, _, _, _, _, .shared (ρ := ρ) (τ := τ) (σ := σ) (ℓ := ℓ) hne _ _ _, hcov => by
      have hρ_reg : ρ ∈ regs := hcov ρ (by simp [SymTy.allRegions]) hne
      have hp_shr : (regs.flatMap fun r => ((if r == ρ then [.loanShr ℓ (.sym σ τ)] else ([] : List AbsProjEntry)).flatMap shrLoansInAbsEntry)).Perm [ℓ] := by
        simpa [shrLoansInAbsEntry, shrLoansInVal_sym, flatMap_const_nil] using
          flatMap_if_beq_append_map_perm regs hnd ρ hρ_reg (.loanShr ℓ (.sym σ τ)) (fun _ => []) shrLoansInAbsEntry
      have hp_sym : (regs.flatMap fun r => ((if r == ρ then [.loanShr ℓ (.sym σ τ)] else ([] : List AbsProjEntry)).flatMap valSymsInAbsEntry)).Perm [σ] := by
        simpa [valSymsInAbsEntry, symsInVal_sym, flatMap_const_nil] using
          flatMap_if_beq_append_map_perm regs hnd ρ hρ_reg (.loanShr ℓ (.sym σ τ)) (fun _ => []) valSymsInAbsEntry
      have hp_ml : (regs.flatMap fun r => ((if r == ρ then [.loanShr ℓ (.sym σ τ)] else ([] : List AbsProjEntry)).flatMap mutLoansInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [mutLoansInAbsEntry, mutLoansInVal_sym]
      have hp_mb : (regs.flatMap fun r => ((if r == ρ then [.loanShr ℓ (.sym σ τ)] else ([] : List AbsProjEntry)).flatMap mutBorrowsInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [mutBorrowsInAbsEntry, mutBorrowsInVal_sym]
      have hp_sb : (regs.flatMap fun r => ((if r == ρ then [.loanShr ℓ (.sym σ τ)] else ([] : List AbsProjEntry)).flatMap shrBorrowsInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [shrBorrowsInAbsEntry, shrBorrowsInVal_sym]
      have hp_abs : (regs.flatMap fun r => if r == ρ then [.loanShr ℓ (.sym σ τ)] else ([] : List AbsProjEntry)).Perm [.loanShr ℓ (.sym σ τ)] := by
        simpa [flatMap_const_nil] using flatMap_if_beq_append_perm regs hnd ρ hρ_reg (.loanShr ℓ (.sym σ τ) : AbsProjEntry) (fun _ => [])
      refine ⟨ValWF.borrowShr _ _, rfl, by simp [SymVal.hasLoans], by simp [SymVal.hasOuterLoan],
        by simp [SymVal.hasResBorrow], fun _ => rfl, fun r e he => ?_, fun r hr => ?_,
        by simp only [symsInVal_borrowShr, List.nil_append]; exact hp_sym.nodup_iff.mpr (by simp),
        by rw [hp_ml]; exact .nil, by rw [hp_mb]; simp [mutBorrowsInVal_borrowShr],
        fun _ => by rw [hp_mb, hp_ml]; simp [mutBorrowsInVal_borrowShr],
        by simpa using hp_shr.nodup_iff.mpr (by simp),
        fun ℓ' => (by rw [hp_sb, hp_shr.count_eq ℓ']; simp [shrBorrowsInVal_borrowShr]),
        fun _ hm => (by rw [hp_ml] at hm; cases hm), fun σ' r' _ => ?_⟩
      · dsimp only at he; split at he <;> simp at he; subst he; exact ⟨by simp [AbsEntryWF, SymVal.isLoanShr], trivial⟩
      · dsimp only at hr; split at hr <;> simp at hr; exact ⟨beq_iff_eq.mp ‹_› ▸ hne, by simp [SymTy.allRegions, beq_iff_eq.mp ‹_›]⟩
      · rw [cntPerm_sum_map hp_abs (AbsProjEntry.countProjBorrowRegion σ' r'), cntPerm_sum_map hp_abs (AbsProjEntry.countProjLoanRegion σ' r')]
        simp [SymVal.countSymBRegion, AbsProjEntry.countProjBorrowRegion, AbsProjEntry.countProjLoanRegion]
    | _, _, _, _, _, _, .sharedUnfold (ρ := ρ) (τ := τ) (ℓ := ℓ) (v_in := v_in) (A_in := A_in) (S_in := S_in) hne _ _ _ hinner hdisj, hcov => by
      have hρ_reg : ρ ∈ regs := hcov ρ (by simp [SymTy.allRegions]) hne
      have ih := projOutputDag_props krate regs hnd hinner (fun r hr hne' => hcov r (by simp [SymTy.allRegions, hr]) hne')
      rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      have hp_sym := flatMap_if_beq_append_map_perm regs hnd ρ hρ_reg (.loanShr ℓ v_in) A_in valSymsInAbsEntry
      have hp_ml := flatMap_if_beq_append_map_perm regs hnd ρ hρ_reg (.loanShr ℓ v_in) A_in mutLoansInAbsEntry
      have hp_mb := flatMap_if_beq_append_map_perm regs hnd ρ hρ_reg (.loanShr ℓ v_in) A_in mutBorrowsInAbsEntry
      have hp_sl := flatMap_if_beq_append_map_perm regs hnd ρ hρ_reg (.loanShr ℓ v_in) A_in shrLoansInAbsEntry
      have hp_sb := flatMap_if_beq_append_map_perm regs hnd ρ hρ_reg (.loanShr ℓ v_in) A_in shrBorrowsInAbsEntry
      have hml_v : mutLoansInVal v_in = [] := ((SymVal.hasLoans_false_iff v_in).mp h3).1
      have hsl_v : shrLoansInVal v_in = [] := ((SymVal.hasLoans_false_iff v_in).mp h3).2
      have hdisj_ℓ_S : ℓ ∉ S_in.map Prod.fst := hdisj.2.2.2
      have hdisj_ℓ_A : ℓ ∉ regs.flatMap (fun r => (A_in r).flatMap shrLoansInAbsEntry) := fun hm => by
        obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp hm; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
        exact hdisj.2.1 ⟨r, e, he, absProjEntry_containsLoan_of_shrLoans hmem⟩
      have hp_abs := flatMap_if_beq_append_perm regs hnd ρ hρ_reg (.loanShr ℓ v_in) A_in
      refine ⟨ValWF.borrowShr _ _, rfl, by simp [SymVal.hasLoans], by simp [SymVal.hasOuterLoan],
        by simp [SymVal.hasResBorrow], h6, fun r e he => ?_, fun r hr => ?_, ?_, ?_, ?_, fun ℓ' => ?_, ?_, fun ℓ' => ?_, fun ℓ' hm => ?_, fun σ' r' hne' => ?_⟩
      · rcases List.mem_append.mp he with h_if | h_in
        · split at h_if <;> simp at h_if; subst h_if
          exact ⟨(AbsEntryWF.loanShr_iff krate ℓ v_in).mpr ⟨h2, h1⟩, trivial⟩
        · exact h7 r e h_in
      · dsimp only at hr; cases he : (if r == ρ then [AbsProjEntry.loanShr ℓ v_in] else []) ++ A_in r with
        | nil => rw [he] at hr; simp at hr
        | cons x xs =>
          rcases List.mem_append.mp (he ▸ List.mem_cons_self) with h_if | h_in
          · split at h_if <;> simp at h_if
            exact ⟨beq_iff_eq.mp ‹_› ▸ hne, by simp [SymTy.allRegions, beq_iff_eq.mp ‹_›]⟩
          · obtain ⟨a, b⟩ := h8 r (by cases hA : A_in r <;> simp_all)
            exact ⟨a, by simp [SymTy.allRegions, b]⟩
      · simp only [symsInVal_borrowShr, List.nil_append]
        exact hp_sym.nodup_iff.mpr (by simpa [valSymsInAbsEntry] using h9)
      · exact hp_ml.nodup_iff.mpr (by simpa [mutLoansInAbsEntry, hml_v] using h10)
      · simp only [mutBorrowsInVal_borrowShr, List.nil_append]
        exact hp_mb.nodup_iff.mpr (by simpa [mutBorrowsInAbsEntry] using h11)
      · rw [hp_mb.count_eq ℓ', hp_ml.count_eq ℓ']
        simp only [mutBorrowsInVal_borrowShr, List.count_nil, Nat.zero_add,
          mutBorrowsInAbsEntry, mutLoansInAbsEntry, hml_v, List.count_append, List.count_nil]
        exact h12 ℓ'
      · refine (List.Perm.append_left _ hp_sl).nodup_iff.mpr ?_
        simp only [shrLoansInAbsEntry, hsl_v, List.singleton_append]
        have hperm : (S_in.map Prod.fst ++ ℓ :: regs.flatMap (fun r => (A_in r).flatMap shrLoansInAbsEntry)).Perm
            (ℓ :: (S_in.map Prod.fst ++ regs.flatMap (fun r => (A_in r).flatMap shrLoansInAbsEntry))) :=
          List.perm_middle
        exact hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun hm =>
          (List.mem_append.mp hm).elim hdisj_ℓ_S hdisj_ℓ_A, h13⟩)
      · rw [hp_sb.count_eq ℓ', hp_sl.count_eq ℓ']
        simp only [shrBorrowsInVal_borrowShr, List.count_cons, List.count_nil,
          shrBorrowsInAbsEntry, shrLoansInAbsEntry, hsl_v, List.count_append, List.singleton_append]
        have := h14 ℓ'
        by_cases hℓ : ℓ' = ℓ
        · subst hℓ; simp only [beq_self_eq_true, ↓reduceIte] at this ⊢; omega
        · simp only [beq_false_of_ne (Ne.symm hℓ), Bool.false_eq_true, ↓reduceIte] at this ⊢; omega
      · rw [hp_ml.mem_iff, List.mem_append] at hm
        have hm' : ℓ' ∈ regs.flatMap (fun r => (A_in r).flatMap mutLoansInAbsEntry) := by
          rcases hm with h0 | h1'; simp [mutLoansInAbsEntry, hml_v] at h0; exact h1'
        rw [List.mem_append, hp_sl.mem_iff]
        intro hc
        rcases hc with hs | h_sl
        · exact h15 ℓ' hm' (List.mem_append_left _ hs)
        · simp only [shrLoansInAbsEntry, hsl_v, List.singleton_append, List.mem_cons] at h_sl
          rcases h_sl with rfl | hs
          · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp hm'; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
            exact hdisj.2.1 ⟨r, e, he, absProjEntry_containsLoan_of_mutLoans hmem⟩
          · exact h15 ℓ' hm' (List.mem_append_right _ hs)
      · rw [cntPerm_sum_map hp_abs (AbsProjEntry.countProjBorrowRegion σ' r'),
          cntPerm_sum_map hp_abs (AbsProjEntry.countProjLoanRegion σ' r')]
        simp only [List.map_cons, List.sum_cons, AbsProjEntry.countProjBorrowRegion,
          AbsProjEntry.countProjLoanRegion, SymVal.countSymBRegion]
        have hsum := h16 σ' r' hne'
        omega
    | _, _, _, _, _, _, .«mut» (ρ := ρ) (τ := τ) (σ := σ) (ℓ := ℓ) hne _ _ _, hcov => by
      have hρ_reg : ρ ∈ regs := hcov ρ (by simp [SymTy.allRegions]) hne
      have hp_ml : (regs.flatMap fun r => ((if r == ρ then [.loanMut ℓ τ] else ([] : List AbsProjEntry)).flatMap mutLoansInAbsEntry)).Perm [ℓ] := by
        have hp := flatMap_if_beq_append_map_perm regs hnd ρ hρ_reg (.loanMut ℓ τ) (fun _ => []) mutLoansInAbsEntry
        simpa [mutLoansInAbsEntry, flatMap_const_nil] using hp
      have hp_sl : (regs.flatMap fun r => ((if r == ρ then [.loanMut ℓ τ] else ([] : List AbsProjEntry)).flatMap shrLoansInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [shrLoansInAbsEntry]
      have hp_mb : (regs.flatMap fun r => ((if r == ρ then [.loanMut ℓ τ] else ([] : List AbsProjEntry)).flatMap mutBorrowsInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [mutBorrowsInAbsEntry]
      have hp_sb : (regs.flatMap fun r => ((if r == ρ then [.loanMut ℓ τ] else ([] : List AbsProjEntry)).flatMap shrBorrowsInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [shrBorrowsInAbsEntry]
      have hp_sym : (regs.flatMap fun r => ((if r == ρ then [.loanMut ℓ τ] else ([] : List AbsProjEntry)).flatMap valSymsInAbsEntry)) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [valSymsInAbsEntry]
      have hp_abs : (regs.flatMap fun r => if r == ρ then [.loanMut ℓ τ] else ([] : List AbsProjEntry)).Perm [.loanMut ℓ τ] := by
        have hp := flatMap_if_beq_append_perm regs hnd ρ hρ_reg (.loanMut ℓ τ : AbsProjEntry) (fun _ => [])
        simpa [flatMap_const_nil] using hp
      refine ⟨(ValWF.borrowMut_iff _ _).mpr (ValWF.sym _ _), rfl, by simp [SymVal.hasLoans],
        by simp [SymVal.hasOuterLoan], by simp [SymVal.hasResBorrow], fun _ => rfl,
        fun r e he => ?_, fun r hr => ?_, ?_, ?_, ?_, fun ℓ' => ?_, ?_, fun ℓ' => ?_, fun _ _ hc => ?_, fun σ' r' _ => ?_⟩
      · dsimp only at he; split at he <;> simp at he; subst he; exact ⟨trivial, trivial⟩
      · dsimp only at hr; split at hr <;> simp at hr; exact ⟨beq_iff_eq.mp ‹_› ▸ hne, by simp [SymTy.allRegions, beq_iff_eq.mp ‹_›]⟩
      · rw [hp_sym]; simp [symsInVal_sym]
      · exact hp_ml.nodup_iff.mpr (by simp)
      · rw [hp_mb]; simp [mutBorrowsInVal_sym]
      · rw [hp_mb, hp_ml.count_eq ℓ']; simp [mutBorrowsInVal_sym]
      · rw [hp_sl]; simp
      · rw [hp_sb, hp_sl]; simp [shrBorrowsInVal_sym]
      · rw [hp_sl] at hc; simp at hc
      · rw [cntPerm_sum_map hp_abs (AbsProjEntry.countProjBorrowRegion σ' r'),
          cntPerm_sum_map hp_abs (AbsProjEntry.countProjLoanRegion σ' r')]
        rw [symVal_countSymBRegion_borrowMut, SymVal.countSymBRegion.eq_def]
        simp [AbsProjEntry.countProjBorrowRegion, AbsProjEntry.countProjLoanRegion]
    | _, _, _, _, _, _, .refMutNested (ρ' := ρ') (τ_in := τ_in) (ℓ := ℓ) (σ := σ) hne hbor _ _ _ _ _ _, hcov => by
      have hρ'_reg : ρ' ∈ regs := hcov ρ' (by simp [SymTy.allRegions]) hne
      let A_fn : RegionVar → List AbsProjEntry := fun r =>
        (if r == ρ' then [.loanMut ℓ τ_in] else []) ++
        (if r != .erased && τ_in.containsRegion r then [.projLoans σ τ_in [r]] else [])
      have hp_ml : (regs.flatMap fun r => (A_fn r).flatMap mutLoansInAbsEntry).Perm [ℓ] := by
        have h1 : ∀ r, (A_fn r).flatMap mutLoansInAbsEntry =
            ((if r == ρ' then [.loanMut ℓ τ_in] else []).flatMap mutLoansInAbsEntry) ++
            ((if r != .erased && τ_in.containsRegion r then [.projLoans σ τ_in [r]] else []).flatMap mutLoansInAbsEntry) := fun r =>
          List.flatMap_append
        have h2 : (regs.flatMap fun r => (A_fn r).flatMap mutLoansInAbsEntry) =
            (regs.flatMap fun r => (if r == ρ' then [.loanMut ℓ τ_in] else ([] : List AbsProjEntry)).flatMap mutLoansInAbsEntry) := by
          apply list_flatMap_eq_of_mem_local; intro r _
          rw [h1 r]; have h0 : (if r != .erased && τ_in.containsRegion r then [.projLoans σ τ_in [r]] else ([] : List AbsProjEntry)).flatMap mutLoansInAbsEntry = [] := by
            split <;> simp [mutLoansInAbsEntry]
          rw [h0, List.append_nil]
        rw [h2]
        have hp := flatMap_if_beq_append_map_perm regs hnd ρ' hρ'_reg (.loanMut ℓ τ_in) (fun _ => []) mutLoansInAbsEntry
        simpa [mutLoansInAbsEntry, flatMap_const_nil] using hp
      have hp_sl : (regs.flatMap fun r => (A_fn r).flatMap shrLoansInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; rw [List.flatMap_append]; split <;> split <;> simp [shrLoansInAbsEntry]
      have hp_mb : (regs.flatMap fun r => (A_fn r).flatMap mutBorrowsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; rw [List.flatMap_append]; split <;> split <;> simp [mutBorrowsInAbsEntry]
      have hp_sb : (regs.flatMap fun r => (A_fn r).flatMap shrBorrowsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; rw [List.flatMap_append]; split <;> split <;> simp [shrBorrowsInAbsEntry]
      have hp_sym : (regs.flatMap fun r => (A_fn r).flatMap valSymsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; rw [List.flatMap_append]; split <;> split <;> simp [valSymsInAbsEntry]
      refine ⟨(ValWF.borrowMut_iff _ _).mpr ((ValWF.symB_iff _ _).mpr hbor), rfl, by simp [SymVal.hasLoans],
        by simp [SymVal.hasOuterLoan], by simp [SymVal.hasResBorrow], fun _ => rfl,
        fun r e he => ?_, fun r hr => ?_, ?_, ?_, ?_, fun ℓ' => ?_, ?_, fun ℓ' => ?_, fun _ _ hc => ?_, fun σ' r' hne' => ?_⟩
      · rcases List.mem_append.mp he with h1 | h2
        · split at h1 <;> simp at h1; subst h1; exact ⟨trivial, trivial⟩
        · split at h2 <;> simp at h2; rename_i hc; subst h2
          simp only [Bool.and_eq_true, bne_iff_ne] at hc
          exact ⟨hbor, List.cons_ne_nil _ _, by simp, by simp [hc.1.symm], fun r₀ hr₀ => by simp at hr₀; subst hr₀; exact hc.2⟩
      · by_cases h1 : (r == ρ') = true <;> by_cases h2 : (r != .erased && τ_in.containsRegion r) = true <;>
          simp [h1, h2] at hr
        · exact ⟨beq_iff_eq.mp h1 ▸ hne, by simp [SymTy.allRegions, beq_iff_eq.mp h1]⟩
        · exact ⟨beq_iff_eq.mp h1 ▸ hne, by simp [SymTy.allRegions, beq_iff_eq.mp h1]⟩
        · simp only [Bool.and_eq_true, bne_iff_ne] at h2
          exact ⟨h2.1, by simp [SymTy.allRegions, (SymTy.containsRegion_iff_mem_allRegions r τ_in).mp h2.2]⟩
      · rw [hp_sym]; simp [symsInVal, collectInVal.eq_def]
      · exact hp_ml.nodup_iff.mpr (by simp)
      · rw [hp_mb]; simp [mutBorrowsInVal, collectInVal.eq_def]
      · rw [hp_mb, hp_ml.count_eq ℓ']; simp [mutBorrowsInVal, collectInVal.eq_def]
      · rw [hp_sl]; simp
      · rw [hp_sb, hp_sl]; simp [shrBorrowsInVal, collectInVal.eq_def]
      · rw [hp_sl] at hc; simp at hc
      · have hB0 : ((regs.flatMap A_fn).map (AbsProjEntry.countProjBorrowRegion σ' r')).sum = 0 :=
          cntList_sum_eq_zero_of_all fun e he => by
            obtain ⟨r, _, hre⟩ := List.mem_flatMap.mp he
            rcases List.mem_append.mp hre with h1 | h2
            · split at h1 <;> simp at h1; subst h1; rfl
            · split at h2 <;> simp at h2; subst h2; rfl
        have hL_eq : ((regs.flatMap A_fn).map (AbsProjEntry.countProjLoanRegion σ' r')).sum =
            if σ' = σ && τ_in.containsRegion r' then 1 else 0 := by
          rw [flatMap_map_sum_eq]
          have hsum_single : ∀ r, ((A_fn r).map (AbsProjEntry.countProjLoanRegion σ' r')).sum =
              if r == r' && (σ' == σ && τ_in.containsRegion r') then 1 else 0 := fun r => by
            dsimp only [A_fn]; rw [List.map_append, List.sum_append]
            have h1 : ((if r == ρ' then [AbsProjEntry.loanMut ℓ τ_in] else []).map (AbsProjEntry.countProjLoanRegion σ' r')).sum = 0 := by
              split <;> simp [AbsProjEntry.countProjLoanRegion]
            rw [h1, Nat.zero_add]
            exact sum_if_region_count r r' hne' σ' σ τ_in (.projLoans σ τ_in [r]) (AbsProjEntry.countProjLoanRegion σ' r') rfl
          rw [List.map_congr_left (fun r _ => hsum_single r)]
          have hcov_r' : (σ' == σ && τ_in.containsRegion r') = true → r' ∈ regs := fun hc =>
            hcov r' (by simp [SymTy.allRegions, (SymTy.containsRegion_iff_mem_allRegions r' τ_in).mp (Bool.and_eq_true _ _ |>.mp hc).2]) hne'
          simpa [beq_iff_eq] using sum_region_indicator_eq r' (σ' == σ && τ_in.containsRegion r') hnd hcov_r'
        have hval : (SymVal.borrowMut ℓ (.symB σ τ_in)).countSymBRegion σ' r' =
            if σ' = σ && τ_in.containsRegion r' then 1 else 0 := by
          rw [symVal_countSymBRegion_borrowMut, symVal_countSymBRegion_symB]
          by_cases hσ : σ = σ' <;> by_cases htr : τ_in.containsRegion r' = true <;> simp [hσ, htr, hne', Ne.symm]
        rw [hB0, Nat.add_zero, hL_eq, hval]; exact ⟨rfl, by split <;> omega⟩
    | _, _, _, _, _, _, .symProj (τ := τ) (σ := σ) hbor _ _ _ _, hcov => by
      let A_fn : RegionVar → List AbsProjEntry := fun r =>
        if r != .erased && τ.containsRegion r then [.projLoans σ τ [r]] else []
      have hp0 : ∀ {β} (f : AbsProjEntry → List β), (∀ r, f (.projLoans σ τ [r]) = []) →
          (regs.flatMap fun r => (A_fn r).flatMap f) = [] := fun f hf =>
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; split <;> simp [hf]
      have hp_ml := hp0 mutLoansInAbsEntry (fun _ => rfl); have hp_sl := hp0 shrLoansInAbsEntry (fun _ => rfl)
      have hp_mb := hp0 mutBorrowsInAbsEntry (fun _ => rfl); have hp_sb := hp0 shrBorrowsInAbsEntry (fun _ => rfl)
      have hp_sym := hp0 valSymsInAbsEntry (fun _ => rfl)
      refine ⟨(ValWF.symB_iff _ _).mpr hbor, rfl, by simp [SymVal.hasLoans],
        by simp [SymVal.hasOuterLoan], by simp [SymVal.hasResBorrow], fun _ => rfl,
        fun r e he => ?_, fun r hr => ?_, ?_, ?_, ?_, fun _ => ?_, ?_, fun _ => ?_, fun _ _ hc => ?_, fun σ' r' hne' => ?_⟩
      · dsimp only at he; split at he <;> simp at he; rename_i hc; subst he
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact ⟨hbor, List.cons_ne_nil _ _, by simp, by simp [hc.1.symm], fun r₀ hr₀ => by simp at hr₀; subst hr₀; exact hc.2⟩
      · dsimp only at hr; split at hr <;> simp at hr; rename_i hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact ⟨hc.1, (SymTy.containsRegion_iff_mem_allRegions r τ).mp hc.2⟩
      · rw [hp_sym]; simp [symsInVal, collectInVal.eq_def]
      · rw [hp_ml]; exact .nil
      · rw [hp_mb]; simp [mutBorrowsInVal, collectInVal.eq_def]
      · rw [hp_mb, hp_ml]; simp [mutBorrowsInVal, collectInVal.eq_def]
      · rw [hp_sl]; simp
      · rw [hp_sb, hp_sl]; simp [shrBorrowsInVal, collectInVal.eq_def]
      · rw [hp_sl] at hc; simp at hc
      · have hB0 : ((regs.flatMap A_fn).map (AbsProjEntry.countProjBorrowRegion σ' r')).sum = 0 :=
          cntList_sum_eq_zero_of_all fun e he => by
            obtain ⟨r, _, hre⟩ := List.mem_flatMap.mp he
            dsimp only [A_fn] at hre; split at hre <;> simp at hre; subst hre; rfl
        have hL_eq : ((regs.flatMap A_fn).map (AbsProjEntry.countProjLoanRegion σ' r')).sum =
            if σ' = σ && τ.containsRegion r' then 1 else 0 := by
          rw [flatMap_map_sum_eq]
          rw [List.map_congr_left (fun r _ =>
            sum_if_region_count r r' hne' σ' σ τ (.projLoans σ τ [r]) (AbsProjEntry.countProjLoanRegion σ' r') rfl)]
          have hcov_r' : (σ' == σ && τ.containsRegion r') = true → r' ∈ regs := fun hc =>
            hcov r' ((SymTy.containsRegion_iff_mem_allRegions r' τ).mp (Bool.and_eq_true _ _ |>.mp hc).2) hne'
          simpa [beq_iff_eq] using sum_region_indicator_eq r' (σ' == σ && τ.containsRegion r') hnd hcov_r'
        have hval : (SymVal.symB σ τ).countSymBRegion σ' r' =
            if σ' = σ && τ.containsRegion r' then 1 else 0 := by
          rw [symVal_countSymBRegion_symB]
          by_cases hσ : σ = σ' <;> by_cases htr : τ.containsRegion r' = true <;> simp [hσ, htr, hne', Ne.symm]
        rw [hB0, Nat.add_zero, hL_eq, hval]; exact ⟨rfl, by split <;> omega⟩
  termination_by _ τ _ _ _ _ _ => sizeOf τ

  private theorem projOutputDagList_props (krate : Crate) (regs : List RegionVar) (hnd : regs.Nodup) :
      ∀ {Ω : SymState} {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
        {S : List (LLBC.Loan × SymTy)},
        ProjOutputDagList Ω τs vs A P S →
        (∀ r ∈ τs.flatMap SymTy.allRegions, r ≠ .erased → r ∈ regs) →
        (∀ v ∈ vs, ValWF krate false v false) ∧
        (∀ v ∈ vs, v.isLoanShr = false ∧ v.hasLoans = false ∧ v.hasOuterLoan = false ∧ v.hasResBorrow = false) ∧
        (∀ r, P r = []) ∧
        (∀ r, ∀ e ∈ A r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
        (∀ r, (A r).isEmpty = false → r ≠ .erased ∧ r ∈ τs.flatMap SymTy.allRegions) ∧
        (vs.flatMap symsInVal ++ regs.flatMap (fun r => (A r).flatMap valSymsInAbsEntry)).Nodup ∧
        (regs.flatMap (fun r => (A r).flatMap mutLoansInAbsEntry)).Nodup ∧
        (vs.flatMap mutBorrowsInVal ++ regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry)).Nodup ∧
        (∀ ℓ, (vs.flatMap mutBorrowsInVal).count ℓ + (regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry)).count ℓ =
          (regs.flatMap (fun r => (A r).flatMap mutLoansInAbsEntry)).count ℓ) ∧
        (S.map Prod.fst ++ regs.flatMap (fun r => (A r).flatMap shrLoansInAbsEntry)).Nodup ∧
        (∀ ℓ, (vs.flatMap shrBorrowsInVal).count ℓ + (regs.flatMap (fun r => (A r).flatMap shrBorrowsInAbsEntry)).count ℓ =
          (S.map Prod.fst).count ℓ + (regs.flatMap (fun r => (A r).flatMap shrLoansInAbsEntry)).count ℓ) ∧
        (∀ ℓ, ℓ ∈ regs.flatMap (fun r => (A r).flatMap mutLoansInAbsEntry) →
          ℓ ∉ S.map Prod.fst ++ regs.flatMap (fun r => (A r).flatMap shrLoansInAbsEntry)) ∧
        (∀ σ r, r ≠ .erased →
          (vs.map (SymVal.countSymBRegion σ r)).sum + ((regs.flatMap A).map (AbsProjEntry.countProjBorrowRegion σ r)).sum =
            ((regs.flatMap A).map (AbsProjEntry.countProjLoanRegion σ r)).sum ∧
          ((regs.flatMap A).map (AbsProjEntry.countProjLoanRegion σ r)).sum ≤ 1)
    | _, _, _, _, _, _, .nil, _ => by
      refine ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ => rfl, fun _ _ h => (by cases h),
        fun _ h => (by simp at h), ?_, ?_, ?_, fun _ => ?_, ?_, fun _ => ?_, ?_, fun _ _ _ => ?_⟩
      all_goals try simp [flatMap_const_nil] at *
    | _, t :: ts, v :: vs, _, _, _, .cons (A_head := Ah) (P_head := Ph) (A_tail := At) (P_tail := Pt)
        (S_head := Sh) (S_tail := St) hhead htail hdisj hdisjS, hcov => by
      have ih1 := projOutputDag_props krate regs hnd hhead (fun r hr => hcov r (List.mem_append_left _ hr))
      have ih2 := projOutputDagList_props krate regs hnd htail (fun r hr => hcov r (List.mem_append_right _ hr))
      rcases ih1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      rcases ih2 with ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13⟩
      have hsym_disj : ∀ σ ∈ symsInVal v ++ regs.flatMap (fun r => (Ah r).flatMap valSymsInAbsEntry),
          σ ∉ vs.flatMap symsInVal ++ regs.flatMap (fun r => (At r).flatMap valSymsInAbsEntry) := fun σ hm1 hm2 => by
        have hc1 : v.containsSym σ = true ∨ AbsMapDag.containsSym Ah σ := by
          rcases List.mem_append.mp hm1 with h_v | h_A
          · exact Or.inl ((mem_symsInVal_iff σ v).mp h_v)
          · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
            exact Or.inr ⟨r, e, he, absProjEntry_containsSym_of_valSyms hmem⟩
        have d := (hdisj.1 σ (hc1.imp id Or.inl))
        rcases List.mem_append.mp hm2 with h_vs | h_At
        · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp h_vs
          have ha : vs.any (·.containsSym σ) = true := List.any_eq_true.mpr ⟨w, hw, (mem_symsInVal_iff σ w).mp hwm⟩
          rw [d.1] at ha; cases ha
        · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_At
          obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
          exact d.2.1 ⟨r, e, he, absProjEntry_containsSym_of_valSyms hmem⟩
      have hloan_disj_head : ∀ ℓ, (ℓ ∈ mutLoansInVal v ++ regs.flatMap (fun r => (Ah r).flatMap mutLoansInAbsEntry) ∨
          ℓ ∈ mutBorrowsInVal v ++ regs.flatMap (fun r => (Ah r).flatMap mutBorrowsInAbsEntry) ∨
          ℓ ∈ Sh.map Prod.fst ++ regs.flatMap (fun r => (Ah r).flatMap shrLoansInAbsEntry) ∨
          ℓ ∈ shrBorrowsInVal v ++ regs.flatMap (fun r => (Ah r).flatMap shrBorrowsInAbsEntry)) →
          ℓ ∉ vs.flatMap mutLoansInVal ++ regs.flatMap (fun r => (At r).flatMap mutLoansInAbsEntry) ∧
          ℓ ∉ vs.flatMap mutBorrowsInVal ++ regs.flatMap (fun r => (At r).flatMap mutBorrowsInAbsEntry) ∧
          ℓ ∉ St.map Prod.fst ++ regs.flatMap (fun r => (At r).flatMap shrLoansInAbsEntry) ∧
          ℓ ∉ vs.flatMap shrBorrowsInVal ++ regs.flatMap (fun r => (At r).flatMap shrBorrowsInAbsEntry) := fun ℓ hℓ => by
        have hc1 : v.containsLoan ℓ = true ∨ AbsMapDag.containsLoan Ah ℓ := by
          rcases hℓ with hm | hm | hm | hm
          · rcases List.mem_append.mp hm with h_v | h_A
            · exact Or.inl (symVal_containsLoan_of_mutLoans h_v)
            · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
              obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
              exact Or.inr ⟨r, e, he, absProjEntry_containsLoan_of_mutLoans hmem⟩
          · rcases List.mem_append.mp hm with h_v | h_A
            · exact Or.inl (symVal_containsLoan_of_mutBorrows h_v)
            · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
              obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
              exact Or.inr ⟨r, e, he, absProjEntry_containsLoan_of_mutBorrows hmem⟩
          · rcases List.mem_append.mp hm with h_S | h_A
            · have hcnt := h14 ℓ
              have hp1 : 1 ≤ (Sh.map Prod.fst).count ℓ := List.count_pos_iff.mpr h_S
              by_cases hvs : ℓ ∈ shrBorrowsInVal v
              · exact Or.inl (symVal_containsLoan_of_shrBorrows hvs)
              · have hvs0 : (shrBorrowsInVal v).count ℓ = 0 := List.count_eq_zero.mpr hvs
                have h_sb : 1 ≤ (regs.flatMap (fun r => (Ah r).flatMap shrBorrowsInAbsEntry)).count ℓ := by omega
                obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h_sb)
                obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
                exact Or.inr ⟨r, e, he, absProjEntry_containsLoan_of_shrBorrows hmem⟩
            · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
              obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
              exact Or.inr ⟨r, e, he, absProjEntry_containsLoan_of_shrLoans hmem⟩
          · rcases List.mem_append.mp hm with h_v | h_A
            · exact Or.inl (symVal_containsLoan_of_shrBorrows h_v)
            · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
              obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
              exact Or.inr ⟨r, e, he, absProjEntry_containsLoan_of_shrBorrows hmem⟩
        have d := hdisj.2 ℓ (hc1.imp id Or.inl)
        refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
        · rcases List.mem_append.mp hm with h_v | h_A
          · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp h_v
            have ha : vs.any (·.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨w, hw, symVal_containsLoan_of_mutLoans hwm⟩
            rw [d.1] at ha; cases ha
          · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
            exact d.2.1 ⟨r, e, he, absProjEntry_containsLoan_of_mutLoans hmem⟩
        · rcases List.mem_append.mp hm with h_v | h_A
          · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp h_v
            have ha : vs.any (·.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨w, hw, symVal_containsLoan_of_mutBorrows hwm⟩
            rw [d.1] at ha; cases ha
          · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
            exact d.2.1 ⟨r, e, he, absProjEntry_containsLoan_of_mutBorrows hmem⟩
        · rcases List.mem_append.mp hm with h_S | h_A
          · have hcnt := t11 ℓ
            have hp1 : 1 ≤ (St.map Prod.fst).count ℓ := List.count_pos_iff.mpr h_S
            by_cases hvs : ℓ ∈ vs.flatMap shrBorrowsInVal
            · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hvs
              have ha : vs.any (·.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨w, hw, symVal_containsLoan_of_shrBorrows hwm⟩
              rw [d.1] at ha; cases ha
            · have hvs0 : (vs.flatMap shrBorrowsInVal).count ℓ = 0 := List.count_eq_zero.mpr hvs
              have h_sb : 1 ≤ (regs.flatMap (fun r => (At r).flatMap shrBorrowsInAbsEntry)).count ℓ := by omega
              obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h_sb)
              obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
              exact d.2.1 ⟨r, e, he, absProjEntry_containsLoan_of_shrBorrows hmem⟩
          · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
            exact d.2.1 ⟨r, e, he, absProjEntry_containsLoan_of_shrLoans hmem⟩
        · rcases List.mem_append.mp hm with h_v | h_A
          · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp h_v
            have ha : vs.any (·.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨w, hw, symVal_containsLoan_of_shrBorrows hwm⟩
            rw [d.1] at ha; cases ha
          · obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp h_A
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
            exact d.2.1 ⟨r, e, he, absProjEntry_containsLoan_of_shrBorrows hmem⟩
      have hp_sym := flatMap_append_abs_perm regs Ah At valSymsInAbsEntry
      have hp_ml := flatMap_append_abs_perm regs Ah At mutLoansInAbsEntry
      have hp_mb := flatMap_append_abs_perm regs Ah At mutBorrowsInAbsEntry
      have hp_sl := flatMap_append_abs_perm regs Ah At shrLoansInAbsEntry
      have hp_sb := flatMap_append_abs_perm regs Ah At shrBorrowsInAbsEntry
      have hp_abs := flatMap_append_entries_perm regs Ah At
      have hml_v : mutLoansInVal v = [] := ((SymVal.hasLoans_false_iff v).mp h3).1
      have hsl_v : shrLoansInVal v = [] := ((SymVal.hasLoans_false_iff v).mp h3).2
      have hml_vs : vs.flatMap mutLoansInVal = [] := List.flatMap_eq_nil_iff.mpr fun w hw =>
        ((SymVal.hasLoans_false_iff w).mp (t2 w hw).2.1).1
      have hsl_vs : vs.flatMap shrLoansInVal = [] := List.flatMap_eq_nil_iff.mpr fun w hw =>
        ((SymVal.hasLoans_false_iff w).mp (t2 w hw).2.1).2
      refine ⟨fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ h1) (t1 w),
        fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ ⟨h2, h3, h4, h5⟩) (t2 w),
        fun r => by dsimp only; rw [h6 r, t3 r]; rfl, fun r e he => (List.mem_append.mp he).elim (h7 r e) (t4 r e),
        fun r hr => ?_, ?_, ?_, ?_, fun ℓ => ?_, ?_, fun ℓ => ?_, fun ℓ hm => ?_, fun σ r hne => ?_⟩
      · dsimp only at hr; cases he : Ah r ++ At r with | nil => rw [he] at hr; simp at hr | cons _ _ =>
          rcases List.mem_append.mp (he ▸ List.mem_cons_self) with h_a | h_b
          · obtain ⟨a, b⟩ := h8 r (by cases hAh : Ah r <;> simp_all); exact ⟨a, by simp [b]⟩
          · obtain ⟨a, b⟩ := t5 r (by cases hAt : At r <;> simp_all); exact ⟨a, by simp [b]⟩
      · have hp : (List.flatMap symsInVal (v :: vs) ++ regs.flatMap (fun r => (Ah r ++ At r).flatMap valSymsInAbsEntry)).Perm
            ((symsInVal v ++ regs.flatMap (fun r => (Ah r).flatMap valSymsInAbsEntry)) ++ (vs.flatMap symsInVal ++ regs.flatMap (fun r => (At r).flatMap valSymsInAbsEntry))) := by
          rw [List.flatMap_cons]; exact (List.Perm.append_left _ hp_sym).trans (perm_interleave_4 _ _ _ _)
        exact hp.nodup_iff.mpr (nodup_append_of_disj h9 t6 hsym_disj)
      · exact hp_ml.nodup_iff.mpr (nodup_append_of_disj h10 t7 fun ℓ hm1 hm2 => (hloan_disj_head ℓ (Or.inl (List.mem_append_right _ hm1))).1 (List.mem_append_right _ hm2))
      · have hp : (List.flatMap mutBorrowsInVal (v :: vs) ++ regs.flatMap (fun r => (Ah r ++ At r).flatMap mutBorrowsInAbsEntry)).Perm
            ((mutBorrowsInVal v ++ regs.flatMap (fun r => (Ah r).flatMap mutBorrowsInAbsEntry)) ++ (vs.flatMap mutBorrowsInVal ++ regs.flatMap (fun r => (At r).flatMap mutBorrowsInAbsEntry))) := by
          rw [List.flatMap_cons]; exact (List.Perm.append_left _ hp_mb).trans (perm_interleave_4 _ _ _ _)
        exact hp.nodup_iff.mpr (nodup_append_of_disj h11 t8 fun ℓ hm1 hm2 => (hloan_disj_head ℓ (Or.inr (Or.inl hm1))).2.1 hm2)
      · rw [List.flatMap_cons, List.count_append, hp_mb.count_eq ℓ, List.count_append, hp_ml.count_eq ℓ, List.count_append]; have := h12 ℓ; have := t9 ℓ; omega
      · have hp : ((Sh ++ St).map Prod.fst ++ regs.flatMap (fun r => (Ah r ++ At r).flatMap shrLoansInAbsEntry)).Perm
            ((Sh.map Prod.fst ++ regs.flatMap (fun r => (Ah r).flatMap shrLoansInAbsEntry)) ++ (St.map Prod.fst ++ regs.flatMap (fun r => (At r).flatMap shrLoansInAbsEntry))) := by
          rw [List.map_append]; exact (List.Perm.append_left _ hp_sl).trans (perm_interleave_4 _ _ _ _)
        exact hp.nodup_iff.mpr (nodup_append_of_disj h13 t10 fun ℓ hm1 hm2 => (hloan_disj_head ℓ (Or.inr (Or.inr (Or.inl hm1)))).2.2.1 hm2)
      · rw [List.flatMap_cons, List.count_append, hp_sb.count_eq ℓ, List.count_append, List.map_append, List.count_append, hp_sl.count_eq ℓ, List.count_append]
        have := h14 ℓ; have := t11 ℓ; omega
      · dsimp only at hm ⊢; rw [hp_ml.mem_iff, List.mem_append] at hm; intro hc
        rcases List.mem_append.mp hc with hS | hA
        · rw [List.map_append] at hS; rcases List.mem_append.mp hS with hS1 | hS2
          · rcases hm with hM1 | hM2
            · exact h15 ℓ hM1 (List.mem_append_left _ hS1)
            · exact (hloan_disj_head ℓ (Or.inr (Or.inr (Or.inl (List.mem_append_left _ hS1))))).1 (List.mem_append_right _ hM2)
          · rcases hm with hM1 | hM2
            · exact (hloan_disj_head ℓ (Or.inl (List.mem_append_right _ hM1))).2.2.1 (List.mem_append_left _ hS2)
            · exact t12 ℓ hM2 (List.mem_append_left _ hS2)
        · rw [hp_sl.mem_iff] at hA; rcases List.mem_append.mp hA with hA1 | hA2
          · rcases hm with hM1 | hM2
            · exact h15 ℓ hM1 (List.mem_append_right _ hA1)
            · exact (hloan_disj_head ℓ (Or.inr (Or.inr (Or.inl (List.mem_append_right _ hA1))))).1 (List.mem_append_right _ hM2)
          · rcases hm with hM1 | hM2
            · exact (hloan_disj_head ℓ (Or.inl (List.mem_append_right _ hM1))).2.2.1 (List.mem_append_right _ hA2)
            · exact t12 ℓ hM2 (List.mem_append_right _ hA2)
      · rw [List.map_cons, List.sum_cons, cntPerm_sum_map hp_abs (AbsProjEntry.countProjBorrowRegion σ r),
          list_map_append_sum, cntPerm_sum_map hp_abs (AbsProjEntry.countProjLoanRegion σ r), list_map_append_sum]
        have ⟨hs1, hle1⟩ := h16 σ r hne; have ⟨hs2, hle2⟩ := t13 σ r hne
        have hnotBoth : ¬ (1 ≤ ((regs.flatMap Ah).map (AbsProjEntry.countProjLoanRegion σ r)).sum ∧
            1 ≤ ((regs.flatMap At).map (AbsProjEntry.countProjLoanRegion σ r)).sum) := by
          rintro ⟨hp1, hp2⟩; obtain ⟨e1, he1, hc1⟩ := ProjCoverageWF.cntExists_pos_of_sum_pos hp1
          obtain ⟨e2, he2, hc2⟩ := ProjCoverageWF.cntExists_pos_of_sum_pos hp2
          obtain ⟨r1, _, he1'⟩ := List.mem_flatMap.mp he1; obtain ⟨r2, _, he2'⟩ := List.mem_flatMap.mp he2
          exact (hdisj.1 σ (Or.inr (Or.inl ⟨r1, e1, he1', absEntry_containsSym_of_countProjLoanRegion_pos hc1⟩))).2.1
            ⟨r2, e2, he2', absEntry_containsSym_of_countProjLoanRegion_pos hc2⟩
        omega
  termination_by _ τs _ _ _ _ _ => sizeOf τs
end

private theorem collectNestedOuterRegions_mem_iff_outer_ne {ρ' ρ : RegionVar} {τ_in : SymTy}
    (h1 : ρ' ≠ .erased) (h2 : ρ' ≠ ρ) (h3 : τ_in.hasBorrows = true)
    (h4 : τ_in.nestedMutShapeOk = true) (h5 : τ_in.containsRegion ρ = true) :
    (SymTy.ref ρ' τ_in .Mut).collectNestedOuterRegions ρ ≠ [] := by
  rw [SymTy.collectNestedOuterRegions.eq_def]
  have hc : (ρ' != .erased && ρ' != ρ && τ_in.hasBorrows && τ_in.nestedMutShapeOk && τ_in.containsRegion ρ) = true := by
    simp [h1, h2, h3, h4, h5]
  simp only [hc, ↓reduceIte]
  intro hnil
  have hm : ρ' ∈ (ρ' :: τ_in.collectNestedOuterRegions ρ).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_cons_self)
  rw [hnil] at hm; cases hm

private theorem collectNestedOuterRegions_tuple_ne {r : RegionVar} {elems : List SymTy} {t : SymTy}
    (ht : t ∈ elems) (hne : t.collectNestedOuterRegions r ≠ []) :
    (SymTy.tuple elems).collectNestedOuterRegions r ≠ [] := by
  intro hnil
  rw [SymTy.collectNestedOuterRegions.eq_def] at hnil
  dsimp only at hnil
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
  have hm : x ∈ (elems.attach.flatMap fun e => e.1.collectNestedOuterRegions r).eraseDups :=
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨⟨t, ht⟩, List.mem_attach _ _, hx⟩)
  rw [hnil] at hm; cases hm

private theorem symTy_allRegions_tuple_mem {elems : List SymTy} {t : SymTy} {r : RegionVar}
    (ht : t ∈ elems) (hr : r ∈ t.allRegions) : r ∈ (SymTy.tuple elems).allRegions := by
  simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
  exact ⟨t, ht, hr⟩

mutual
  private theorem initExternDag_props (krate : Crate) (regs : List RegionVar) (hnd : regs.Nodup) :
      ∀ {Ω : SymState} {τ : SymTy} {A P : RegionVar → List AbsProjEntry},
        InitExternDag Ω τ A P →
        (∀ r ∈ τ.allRegions, r ≠ .erased → r ∈ regs) →
        (∀ r, ∀ e ∈ A r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
        (∀ r, ∀ e ∈ P r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
        (∀ r, ∀ e ∈ A r, (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨
          (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ σ ty, e = .projBorrows σ ty [r])) ∧
        (∀ r, ∀ e ∈ P r, ∃ σ ty, e = .symProj σ ty [r] true) ∧
        (∀ r, (A r).isEmpty = false → r ≠ .erased ∧ r ∈ τ.allRegions) ∧
        (∀ r, (P r).isEmpty = false → r ≠ .erased ∧ r ∈ τ.allRegions ∧ τ.collectNestedOuterRegions r ≠ []) ∧
        (regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry)).Nodup ∧
        (regs.flatMap (fun r => (A r).flatMap shrBorrowsInAbsEntry)).Nodup ∧
        (∀ ℓ, ℓ ∈ regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry) →
          ℓ ∉ regs.flatMap (fun r => (A r).flatMap shrBorrowsInAbsEntry)) ∧
        (extProjsOf regs A P).Nodup ∧
        (∀ p ∈ extProjsOf regs A P, p.2 ≠ .erased) ∧
        (∀ σ r, r ≠ .erased →
          ((regs.flatMap A).map (AbsProjEntry.countProjBorrowRegion σ r)).sum =
            ((regs.flatMap P).map (AbsProjEntry.countProjLoanRegion σ r)).sum + (extProjsOf regs A P).count (σ, r) ∧
          ((regs.flatMap P).map (AbsProjEntry.countProjLoanRegion σ r)).sum + (extProjsOf regs A P).count (σ, r) ≤ 1)
    | _, _, _, _, .symbolic _, _ => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => ?_⟩ <;> try (intro _ _ h; cases h)
      all_goals try simp [flatMap_const_nil, extProjsOf_nil] at *
    | _, _, _, _, .sharedStatic _, _ => by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => ?_⟩ <;> try (intro _ _ h; cases h)
      all_goals try simp [flatMap_const_nil, extProjsOf_nil] at *
    | _, _, _, _, .tuple hlist, hcov => by
      have ih := initExternDagList_props krate regs hnd hlist fun r hr hne => by
        obtain ⟨t, ht, hrt⟩ := List.mem_flatMap.mp hr; exact hcov r (symTy_allRegions_tuple_mem ht hrt) hne
      rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨h1, h2, h3, h4, fun r hr => ?_, fun r hr => ?_, h7, h8, h9, h10, h11, h12⟩
      · obtain ⟨a, b⟩ := h5 r hr; obtain ⟨t, ht, hrt⟩ := List.mem_flatMap.mp b; exact ⟨a, symTy_allRegions_tuple_mem ht hrt⟩
      · obtain ⟨a, b, t', ht', c⟩ := h6 r hr; obtain ⟨t, ht, hrt⟩ := List.mem_flatMap.mp b
        exact ⟨a, symTy_allRegions_tuple_mem ht hrt, collectNestedOuterRegions_tuple_ne ht' c⟩
    | _, _, _, _, .box _ hinner, hcov | _, _, _, _, .pattern _ hinner, hcov => by
      rcases initExternDag_props krate regs hnd hinner (fun r hr hne => hcov r (by simpa [SymTy.allRegions] using hr) hne) with
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      refine ⟨h1, h2, h3, h4, fun r hr => let ⟨a, b⟩ := h5 r hr; ⟨a, by simpa [SymTy.allRegions] using b⟩,
        fun r hr => let ⟨a, b, c⟩ := h6 r hr; ⟨a, by simpa [SymTy.allRegions] using b,
          by simpa [SymTy.collectNestedOuterRegions] using c⟩, h7, h8, h9, h10, h11, h12⟩
    | _, _, _, _, .shared (ρ := ρ) (τ := τ) (ℓ := ℓ) hne _ _, hcov => by
      have hρ_reg : ρ ∈ regs := hcov ρ (by simp [SymTy.allRegions]) hne
      have hp_sb := flatMap_if_beq_append_map_perm regs hnd ρ hρ_reg (.borrowShr ℓ τ) (fun _ => []) shrBorrowsInAbsEntry
      simp only [List.append_nil] at hp_sb
      have hp_mb : (regs.flatMap fun r => (if r == ρ then [.borrowShr ℓ τ] else ([] : List AbsProjEntry)).flatMap mutBorrowsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [mutBorrowsInAbsEntry]
      have hp_abs := flatMap_if_beq_append_perm regs hnd ρ hρ_reg (.borrowShr ℓ τ : AbsProjEntry) (fun _ => [])
      simp only [List.append_nil] at hp_abs
      have hproj_nil : extProjsOf regs (fun r => if r == ρ then [.borrowShr ℓ τ] else []) (fun _ => []) = [] := by
        dsimp only [extProjsOf]; rw [List.flatMap_eq_nil_iff]; intro r _; rw [List.filterMap_eq_nil_iff]; intro e he; split at he <;> simp at he; subst he; rfl
      refine ⟨fun r e he => ?_, fun _ _ h => (by cases h), fun r e he => ?_, fun _ _ h => (by cases h),
        fun r hr => ?_, fun _ h => (by simp at h), by rw [hp_mb]; exact .nil, ?_,
        fun _ h => (by rw [hp_mb] at h; cases h), by rw [hproj_nil]; exact .nil,
        fun p hp => (by rw [hproj_nil] at hp; cases hp), fun σ r _ => ?_⟩
      · dsimp only at he; split at he <;> simp at he; subst he; exact ⟨trivial, trivial⟩
      · dsimp only at he; split at he <;> simp at he; subst he; exact Or.inr (Or.inl ⟨ℓ, τ, rfl⟩)
      · dsimp only at hr; split at hr <;> simp at hr; exact ⟨beq_iff_eq.mp ‹_› ▸ hne, by simp [SymTy.allRegions, beq_iff_eq.mp ‹_›]⟩
      · have hsb : shrBorrowsInAbsEntry (.borrowShr ℓ τ) = [ℓ] := rfl
        have hnil_sb : (regs.flatMap fun _ => ([] : List AbsProjEntry).flatMap shrBorrowsInAbsEntry) = [] := flatMap_const_nil regs
        rw [hp_sb.nodup_iff, hnil_sb, hsb]; simp
      · rw [hproj_nil, cntPerm_sum_map hp_abs (AbsProjEntry.countProjBorrowRegion σ r)]; simp [AbsProjEntry.countProjBorrowRegion, flatMap_const_nil]
    | _, _, _, _, .sharedUnfold (ρ := ρ) (τ := τ) (ℓ := ℓ) (A_in := A_in) (P_in := P_in) hne _ _ _ hinner hdisj, hcov => by
      have hρ_reg : ρ ∈ regs := hcov ρ (by simp [SymTy.allRegions]) hne
      have ih := initExternDag_props krate regs hnd hinner (fun r hr hne' => hcov r (by simp [SymTy.allRegions, hr]) hne')
      rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      have hp_mb := flatMap_if_beq_append_map_perm regs hnd ρ hρ_reg (.borrowShr ℓ τ) A_in mutBorrowsInAbsEntry
      have hp_sb := flatMap_if_beq_append_map_perm regs hnd ρ hρ_reg (.borrowShr ℓ τ) A_in shrBorrowsInAbsEntry
      have hp_abs := flatMap_if_beq_append_perm regs hnd ρ hρ_reg (.borrowShr ℓ τ) A_in
      have hdisj_ℓ_sb : ℓ ∉ regs.flatMap (fun r => (A_in r).flatMap shrBorrowsInAbsEntry) := fun hm => by
        obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp hm; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
        exact hdisj.1 ⟨r, e, he, absProjEntry_containsLoan_of_shrBorrows hmem⟩
      have hdisj_ℓ_mb : ℓ ∉ regs.flatMap (fun r => (A_in r).flatMap mutBorrowsInAbsEntry) := fun hm => by
        obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp hm; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
        exact hdisj.1 ⟨r, e, he, absProjEntry_containsLoan_of_mutBorrows hmem⟩
      have hproj_eq : extProjsOf regs (fun r => (if r == ρ then [.borrowShr ℓ τ] else []) ++ A_in r) P_in = extProjsOf regs A_in P_in := by
        apply list_flatMap_eq_of_mem_local; intro r _
        rw [List.filterMap_append]
        have hnil : ((if r == ρ then [AbsProjEntry.borrowShr ℓ τ] else []).filterMap fun
            | .projBorrows σ _ [ρ'] => if ρ' == r && !((P_in r).any fun | .symProj σ' _ _ true => σ' == σ | _ => false) then some (σ, r) else none
            | _ => none) = [] := by split <;> simp
        rw [hnil, List.nil_append]
      have hmb_e : mutBorrowsInAbsEntry (.borrowShr ℓ τ) = [] := rfl
      have hsb_e : shrBorrowsInAbsEntry (.borrowShr ℓ τ) = [ℓ] := rfl
      refine ⟨fun r e he => ?_, h2, fun r e he => ?_, h4, fun r hr => ?_, fun r hr => ?_, ?_, ?_, fun ℓ' hm => ?_,
        by rw [hproj_eq]; exact h10, by rw [hproj_eq]; exact h11, fun σ r hne' => ?_⟩
      · rcases List.mem_append.mp he with h_if | h_in
        · split at h_if <;> simp at h_if; subst h_if; exact ⟨trivial, trivial⟩
        · exact h1 r e h_in
      · rcases List.mem_append.mp he with h_if | h_in
        · split at h_if <;> simp at h_if; subst h_if; exact Or.inr (Or.inl ⟨ℓ, τ, rfl⟩)
        · exact h3 r e h_in
      · dsimp only at hr; cases he : (if r == ρ then [AbsProjEntry.borrowShr ℓ τ] else []) ++ A_in r with
        | nil => rw [he] at hr; simp at hr
        | cons x xs =>
          rcases List.mem_append.mp (he ▸ List.mem_cons_self) with h_if | h_in
          · split at h_if <;> simp at h_if; exact ⟨beq_iff_eq.mp ‹_› ▸ hne, by simp [SymTy.allRegions, beq_iff_eq.mp ‹_›]⟩
          · obtain ⟨a, b⟩ := h5 r (by cases hA : A_in r <;> simp_all); exact ⟨a, by simp [SymTy.allRegions, b]⟩
      · obtain ⟨a, b, c⟩ := h6 r hr
        exact ⟨a, by simp [SymTy.allRegions, b], by simpa [SymTy.collectNestedOuterRegions] using c⟩
      · exact hp_mb.nodup_iff.mpr (by simpa [hmb_e] using h7)
      · exact hp_sb.nodup_iff.mpr (by rw [hsb_e, List.singleton_append, List.nodup_cons]; exact ⟨hdisj_ℓ_sb, h8⟩)
      · rw [hp_mb.mem_iff] at hm
        have hm' : ℓ' ∈ regs.flatMap (fun r => (A_in r).flatMap mutBorrowsInAbsEntry) := by
          simpa [hmb_e] using hm
        rw [hp_sb.mem_iff]; simp only [hsb_e, List.singleton_append, List.mem_cons]
        rintro (rfl | hs)
        · exact hdisj_ℓ_mb hm'
        · exact h9 ℓ' hm' hs
      · rw [hproj_eq, cntPerm_sum_map hp_abs (AbsProjEntry.countProjBorrowRegion σ r)]
        simp only [List.map_cons, List.sum_cons, AbsProjEntry.countProjBorrowRegion, Nat.zero_add]
        exact h12 σ r hne'
    | _, _, _, _, .«mut» (ρ := ρ) (τ := τ) (ℓ := ℓ) hne _ _, hcov => by
      have hρ_reg : ρ ∈ regs := hcov ρ (by simp [SymTy.allRegions]) hne
      have hp_mb := flatMap_if_beq_append_map_perm regs hnd ρ hρ_reg (.borrowMut ℓ (.ignored τ)) (fun _ => []) mutBorrowsInAbsEntry
      simp only [List.append_nil] at hp_mb
      have hp_sb : (regs.flatMap fun r => (if r == ρ then [.borrowMut ℓ (.ignored τ)] else ([] : List AbsProjEntry)).flatMap shrBorrowsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by split <;> simp [shrBorrowsInAbsEntry, shrBorrowsInVal_ignored]
      have hp_abs := flatMap_if_beq_append_perm regs hnd ρ hρ_reg (.borrowMut ℓ (.ignored τ) : AbsProjEntry) (fun _ => [])
      simp only [List.append_nil] at hp_abs
      have hproj_nil : extProjsOf regs (fun r => if r == ρ then [.borrowMut ℓ (.ignored τ)] else []) (fun _ => []) = [] := by
        dsimp only [extProjsOf]; rw [List.flatMap_eq_nil_iff]; intro r _; rw [List.filterMap_eq_nil_iff]; intro e he; split at he <;> simp at he; subst he; rfl
      refine ⟨fun r e he => ?_, fun _ _ h => (by cases h), fun r e he => ?_, fun _ _ h => (by cases h),
        fun r hr => ?_, fun _ h => (by simp at h), ?_, by rw [hp_sb]; exact .nil,
        fun _ _ hc => (by rw [hp_sb] at hc; cases hc), by rw [hproj_nil]; exact .nil,
        fun p hp => (by rw [hproj_nil] at hp; cases hp), fun σ r _ => ?_⟩
      · dsimp only at he; split at he <;> simp at he; subst he; exact ⟨by simp [AbsEntryWF], trivial⟩
      · dsimp only at he; split at he <;> simp at he; subst he; exact Or.inl ⟨ℓ, τ, rfl⟩
      · dsimp only at hr; split at hr <;> simp at hr; exact ⟨beq_iff_eq.mp ‹_› ▸ hne, by simp [SymTy.allRegions, beq_iff_eq.mp ‹_›]⟩
      · have hmb : mutBorrowsInAbsEntry (.borrowMut ℓ (.ignored τ)) = [ℓ] := by simp [mutBorrowsInAbsEntry, mutBorrowsInVal_ignored]
        have hnil_mb : (regs.flatMap fun _ => ([] : List AbsProjEntry).flatMap mutBorrowsInAbsEntry) = [] := flatMap_const_nil regs
        rw [hp_mb.nodup_iff, hnil_mb, hmb]; simp
      · rw [hproj_nil, cntPerm_sum_map hp_abs (AbsProjEntry.countProjBorrowRegion σ r)]
        simp [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion, flatMap_const_nil]
    | _, _, _, _, .refMutNested (ρ' := ρ') (τ_in := τ_in) (ℓ_ext := ℓ_ext) (σ_ext := σ_ext)
        hne hbor hshape hnoSelf _ _ _ _, hcov => by
      have hρ'_reg : ρ' ∈ regs := hcov ρ' (by simp [SymTy.allRegions]) hne
      let A_fn : RegionVar → List AbsProjEntry := fun r =>
        (if r == ρ' then [.borrowMut ℓ_ext (.ignored τ_in)] else []) ++
        (if r != .erased && τ_in.containsRegion r then [.projBorrows σ_ext τ_in [r]] else [])
      let P_fn : RegionVar → List AbsProjEntry := fun r =>
        if r != .erased && τ_in.containsRegion r then [.symProj σ_ext τ_in [r] true] else []
      have hp_mb : (regs.flatMap fun r => (A_fn r).flatMap mutBorrowsInAbsEntry).Perm [ℓ_ext] := by
        have h2 : (regs.flatMap fun r => (A_fn r).flatMap mutBorrowsInAbsEntry) =
            (regs.flatMap fun r => (if r == ρ' then [.borrowMut ℓ_ext (.ignored τ_in)] else ([] : List AbsProjEntry)).flatMap mutBorrowsInAbsEntry) := by
          apply list_flatMap_eq_of_mem_local; intro r _
          dsimp only [A_fn]; rw [List.flatMap_append]
          have h0 : (if r != .erased && τ_in.containsRegion r then [.projBorrows σ_ext τ_in [r]] else ([] : List AbsProjEntry)).flatMap mutBorrowsInAbsEntry = [] := by
            split <;> simp [mutBorrowsInAbsEntry]
          rw [h0, List.append_nil]
        rw [h2]
        have hmb : mutBorrowsInAbsEntry (.borrowMut ℓ_ext (.ignored τ_in)) = [ℓ_ext] := by
          simp [mutBorrowsInAbsEntry, mutBorrowsInVal_ignored]
        have hp := flatMap_if_beq_append_map_perm regs hnd ρ' hρ'_reg (.borrowMut ℓ_ext (.ignored τ_in)) (fun _ => []) mutBorrowsInAbsEntry
        simpa [hmb, flatMap_const_nil] using hp
      have hp_sb : (regs.flatMap fun r => (A_fn r).flatMap shrBorrowsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by
          dsimp only [A_fn]; rw [List.flatMap_append]
          split <;> split <;> simp [shrBorrowsInAbsEntry, shrBorrowsInVal_ignored]
      have hproj_nil : extProjsOf regs A_fn P_fn = [] := by
        dsimp only [extProjsOf]; rw [List.flatMap_eq_nil_iff]
        intro r _; rw [List.filterMap_eq_nil_iff]; intro e he
        rcases List.mem_append.mp he with h1 | h2
        · split at h1 <;> simp at h1; subst h1; rfl
        · split at h2 <;> simp at h2; rename_i hc; subst h2; dsimp only [P_fn]; simp [hc]
      refine ⟨fun r e he => ?_, fun r e he => ?_, fun r e he => ?_, fun r e he => ?_, fun r hr => ?_, fun r hr => ?_,
        hp_mb.nodup_iff.mpr (by simp), ?_, ?_, ?_, ?_, fun σ r hne' => ?_⟩
      · rcases List.mem_append.mp he with h1 | h2
        · split at h1 <;> simp at h1; subst h1; exact ⟨by simp [AbsEntryWF], trivial⟩
        · split at h2 <;> simp at h2; rename_i hc; subst h2
          simp only [Bool.and_eq_true, bne_iff_ne] at hc
          exact ⟨hbor, List.cons_ne_nil _ _, by simp, by simp [hc.1.symm], fun r₀ hr₀ => by simp at hr₀; subst hr₀; exact hc.2⟩
      · dsimp only at he; split at he <;> simp at he; rename_i hc; subst he
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact ⟨hbor, List.cons_ne_nil _ _, by simp, by simp [hc.1.symm], fun r₀ hr₀ => by simp at hr₀; subst hr₀; exact hc.2⟩
      · rcases List.mem_append.mp he with h1 | h2
        · split at h1 <;> simp at h1; subst h1; exact Or.inl ⟨ℓ_ext, τ_in, rfl⟩
        · split at h2 <;> simp at h2; subst h2; exact Or.inr (Or.inr ⟨σ_ext, τ_in, rfl⟩)
      · dsimp only at he; split at he <;> simp at he; subst he; exact ⟨σ_ext, τ_in, rfl⟩
      · by_cases h1 : (r == ρ') = true <;> by_cases h2 : (r != .erased && τ_in.containsRegion r) = true <;>
          simp [h1, h2] at hr
        · exact ⟨beq_iff_eq.mp h1 ▸ hne, by simp [SymTy.allRegions, beq_iff_eq.mp h1]⟩
        · exact ⟨beq_iff_eq.mp h1 ▸ hne, by simp [SymTy.allRegions, beq_iff_eq.mp h1]⟩
        · simp only [Bool.and_eq_true, bne_iff_ne] at h2
          exact ⟨h2.1, by simp [SymTy.allRegions, (SymTy.containsRegion_iff_mem_allRegions r τ_in).mp h2.2]⟩
      · dsimp only at hr; split at hr <;> simp at hr; rename_i hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc
        have hne_r : ρ' ≠ r := fun he => by subst he; simp [hc.2] at hnoSelf
        exact ⟨hc.1, by simp [SymTy.allRegions, (SymTy.containsRegion_iff_mem_allRegions r τ_in).mp hc.2],
          collectNestedOuterRegions_mem_iff_outer_ne hne hne_r hbor hshape hc.2⟩
      · rw [hp_sb]; exact .nil
      · intro _ _ hc; rw [hp_sb] at hc; cases hc
      · rw [hproj_nil]; exact .nil
      · intro p hp; rw [hproj_nil] at hp; cases hp
      · rw [hproj_nil, List.count_nil, Nat.add_zero, flatMap_map_sum_eq A_fn, flatMap_map_sum_eq P_fn]
        have hB_single : ∀ r₀, ((A_fn r₀).map (AbsProjEntry.countProjBorrowRegion σ r)).sum =
            if r₀ == r && (σ == σ_ext && τ_in.containsRegion r) then 1 else 0 := fun r₀ => by
          dsimp only [A_fn]; rw [List.map_append, List.sum_append]
          have h1 : ((if r₀ == ρ' then [AbsProjEntry.borrowMut ℓ_ext (.ignored τ_in)] else []).map (AbsProjEntry.countProjBorrowRegion σ r)).sum = 0 := by
            split <;> simp [AbsProjEntry.countProjBorrowRegion, SymVal.countSymBRegion]
          rw [h1, Nat.zero_add]
          exact sum_if_region_count r₀ r hne' σ σ_ext τ_in (.projBorrows σ_ext τ_in [r₀]) (AbsProjEntry.countProjBorrowRegion σ r) rfl
        have hL_single : ∀ r₀, ((P_fn r₀).map (AbsProjEntry.countProjLoanRegion σ r)).sum =
            if r₀ == r && (σ == σ_ext && τ_in.containsRegion r) then 1 else 0 := fun r₀ =>
          sum_if_region_count r₀ r hne' σ σ_ext τ_in (.symProj σ_ext τ_in [r₀] true) (AbsProjEntry.countProjLoanRegion σ r) rfl
        rw [List.map_congr_left (fun r₀ _ => hB_single r₀), List.map_congr_left (fun r₀ _ => hL_single r₀)]
        have hcov_r : (σ == σ_ext && τ_in.containsRegion r) = true → r ∈ regs := fun hc =>
          hcov r (by simp [SymTy.allRegions, (SymTy.containsRegion_iff_mem_allRegions r τ_in).mp (Bool.and_eq_true _ _ |>.mp hc).2]) hne'
        rw [sum_region_indicator_eq r (σ == σ_ext && τ_in.containsRegion r) hnd hcov_r]
        exact ⟨rfl, by split <;> omega⟩
    | _, _, _, _, .symProj (τ := τ) (σ_ext := σ_ext) hbor _ _ _ _, hcov => by
      let A_fn : RegionVar → List AbsProjEntry := fun r =>
        if r != .erased && τ.containsRegion r then [.projBorrows σ_ext τ [r]] else []
      have hp_mb : (regs.flatMap fun r => (A_fn r).flatMap mutBorrowsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; split <;> simp [mutBorrowsInAbsEntry]
      have hp_sb : (regs.flatMap fun r => (A_fn r).flatMap shrBorrowsInAbsEntry) = [] :=
        List.flatMap_eq_nil_iff.mpr fun r _ => by dsimp only [A_fn]; split <;> simp [shrBorrowsInAbsEntry]
      have hproj_eq : extProjsOf regs A_fn (fun _ => []) =
          (regs.filter fun r => r != .erased && τ.containsRegion r).map fun r => (σ_ext, r) := by
        dsimp only [extProjsOf]
        have hgo : ∀ rs : List RegionVar,
            (rs.flatMap fun ρ => (A_fn ρ).filterMap fun
              | .projBorrows σ _ [ρ'] => if ρ' == ρ && !([] : List AbsProjEntry).any (fun | .symProj σ' _ _ true => σ' == σ | _ => false) then some (σ, ρ) else none
              | _ => none) = (rs.filter fun r => r != .erased && τ.containsRegion r).map fun r => (σ_ext, r) := fun rs => by
          induction rs with | nil => simp | cons r rs ih =>
            simp only [List.flatMap_cons, List.filter_cons]
            by_cases hc : (r != .erased && τ.containsRegion r) = true
            · simp only [hc, ↓reduceIte, List.map_cons, ← ih]; dsimp only [A_fn]
              simp only [hc, ↓reduceIte, List.filterMap_cons, List.filterMap_nil, beq_self_eq_true, List.any_nil, Bool.not_false, Bool.and_self, ↓reduceIte, List.singleton_append]
            · have hcf : (r != .erased && τ.containsRegion r) = false := Bool.eq_false_iff.mpr hc
              simp only [hcf, Bool.false_eq_true, ↓reduceIte, ← ih]; dsimp only [A_fn]
              simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil, List.nil_append]
        exact hgo regs
      refine ⟨fun r e he => ?_, ?_, fun r e he => ?_, ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, fun p hp => ?_, fun σ r hne' => ?_⟩
      · dsimp only at he; split at he <;> simp at he; rename_i hc; subst he
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact ⟨hbor, List.cons_ne_nil _ _, by simp, by simp [hc.1.symm], fun r₀ hr₀ => by simp at hr₀; subst hr₀; exact hc.2⟩
      · intro _ _ h; cases h
      · dsimp only at he; split at he <;> simp at he; subst he; exact Or.inr (Or.inr ⟨σ_ext, τ, rfl⟩)
      · intro _ _ h; cases h
      · dsimp only at hr; split at hr <;> simp at hr; rename_i hc; simp only [Bool.and_eq_true, bne_iff_ne] at hc
        exact ⟨hc.1, (SymTy.containsRegion_iff_mem_allRegions r τ).mp hc.2⟩
      · intro _ h; simp at h
      · rw [hp_mb]; exact .nil
      · rw [hp_sb]; exact .nil
      · intro _ h; rw [hp_mb] at h; cases h
      · rw [hproj_eq]; exact nodup_map_snd_const σ_ext (hnd.filter _)
      · rw [hproj_eq, List.mem_map] at hp; obtain ⟨r, hr, heq⟩ := hp; subst heq
        simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hr; exact hr.2.1
      · have hP0 : ((regs.flatMap fun _ => ([] : List AbsProjEntry)).map (AbsProjEntry.countProjLoanRegion σ r)).sum = 0 := by
          simp [flatMap_const_nil]
        rw [hP0, Nat.zero_add, hproj_eq, flatMap_map_sum_eq A_fn]
        rw [List.map_congr_left (fun r₀ _ =>
          sum_if_region_count r₀ r hne' σ σ_ext τ (.projBorrows σ_ext τ [r₀]) (AbsProjEntry.countProjBorrowRegion σ r) rfl)]
        have hcov_p : ((r != .erased && τ.containsRegion r) = true → r ∈ regs) := fun hc =>
          hcov r ((SymTy.containsRegion_iff_mem_allRegions r τ).mp (Bool.and_eq_true _ _ |>.mp hc).2) hne'
        have hcov_r : (σ == σ_ext && τ.containsRegion r) = true → r ∈ regs := fun hc =>
          hcov r ((SymTy.containsRegion_iff_mem_allRegions r τ).mp (Bool.and_eq_true _ _ |>.mp hc).2) hne'
        rw [count_region_filter_pair σ_ext σ r (fun r₀ => r₀ != .erased && τ.containsRegion r₀) hnd hcov_p,
          sum_region_indicator_eq r (σ == σ_ext && τ.containsRegion r) hnd hcov_r]
        have hb_eq : (r != .erased && τ.containsRegion r) = τ.containsRegion r := by simp [hne']
        rw [hb_eq]; by_cases hσ : σ = σ_ext <;> by_cases htr : τ.containsRegion r = true <;> simp [hσ, htr]
  termination_by _ τ _ _ => sizeOf τ

  private theorem initExternDagList_props (krate : Crate) (regs : List RegionVar) (hnd : regs.Nodup) :
      ∀ {Ω : SymState} {τs : List SymTy} {A P : RegionVar → List AbsProjEntry},
        InitExternDagList Ω τs A P →
        (∀ r ∈ τs.flatMap SymTy.allRegions, r ≠ .erased → r ∈ regs) →
        (∀ r, ∀ e ∈ A r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
        (∀ r, ∀ e ∈ P r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
        (∀ r, ∀ e ∈ A r, (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨
          (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ σ ty, e = .projBorrows σ ty [r])) ∧
        (∀ r, ∀ e ∈ P r, ∃ σ ty, e = .symProj σ ty [r] true) ∧
        (∀ r, (A r).isEmpty = false → r ≠ .erased ∧ r ∈ τs.flatMap SymTy.allRegions) ∧
        (∀ r, (P r).isEmpty = false → r ≠ .erased ∧ r ∈ τs.flatMap SymTy.allRegions ∧
          ∃ t ∈ τs, t.collectNestedOuterRegions r ≠ []) ∧
        (regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry)).Nodup ∧
        (regs.flatMap (fun r => (A r).flatMap shrBorrowsInAbsEntry)).Nodup ∧
        (∀ ℓ, ℓ ∈ regs.flatMap (fun r => (A r).flatMap mutBorrowsInAbsEntry) →
          ℓ ∉ regs.flatMap (fun r => (A r).flatMap shrBorrowsInAbsEntry)) ∧
        (extProjsOf regs A P).Nodup ∧
        (∀ p ∈ extProjsOf regs A P, p.2 ≠ .erased) ∧
        (∀ σ r, r ≠ .erased →
          ((regs.flatMap A).map (AbsProjEntry.countProjBorrowRegion σ r)).sum =
            ((regs.flatMap P).map (AbsProjEntry.countProjLoanRegion σ r)).sum + (extProjsOf regs A P).count (σ, r) ∧
          ((regs.flatMap P).map (AbsProjEntry.countProjLoanRegion σ r)).sum + (extProjsOf regs A P).count (σ, r) ≤ 1)
    | _, _, _, _, .nil, _ => by
      refine ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ => ?_⟩
      all_goals try simp [flatMap_const_nil, extProjsOf_nil] at *
    | _, t :: ts, _, _, .cons (A_head := Ah) (P_head := Ph) (A_tail := At) (P_tail := Pt)
        hhead htail hdisjLoan hdisjSym, hcov => by
      rcases initExternDag_props krate regs hnd hhead (fun r hr => hcov r (List.mem_append_left _ hr)) with
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      rcases initExternDagList_props krate regs hnd htail (fun r hr => hcov r (List.mem_append_right _ hr)) with
        ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩
      have hp_mb := flatMap_append_abs_perm regs Ah At mutBorrowsInAbsEntry
      have hp_sb := flatMap_append_abs_perm regs Ah At shrBorrowsInAbsEntry
      have hp_A := flatMap_append_entries_perm regs Ah At
      have hp_P := flatMap_append_entries_perm regs Ph Pt
      have hp_ext := extProjsOf_append_perm (regs := regs) hdisjSym
      have hdisj_mb : ∀ ℓ ∈ regs.flatMap (fun r => (Ah r).flatMap mutBorrowsInAbsEntry),
          ℓ ∉ regs.flatMap (fun r => (At r).flatMap mutBorrowsInAbsEntry) := fun ℓ hm1 hm2 => by
        obtain ⟨r1, _, hm1_r⟩ := List.mem_flatMap.mp hm1; obtain ⟨e1, he1, hm1'⟩ := List.mem_flatMap.mp hm1_r
        obtain ⟨r2, _, hm2_r⟩ := List.mem_flatMap.mp hm2; obtain ⟨e2, he2, hm2'⟩ := List.mem_flatMap.mp hm2_r
        exact (hdisjLoan ℓ (Or.inl ⟨r1, e1, he1, absProjEntry_containsLoan_of_mutBorrows hm1'⟩)).1
          ⟨r2, e2, he2, absProjEntry_containsLoan_of_mutBorrows hm2'⟩
      have hdisj_sb : ∀ ℓ ∈ regs.flatMap (fun r => (Ah r).flatMap shrBorrowsInAbsEntry),
          ℓ ∉ regs.flatMap (fun r => (At r).flatMap shrBorrowsInAbsEntry) := fun ℓ hm1 hm2 => by
        obtain ⟨r1, _, hm1_r⟩ := List.mem_flatMap.mp hm1; obtain ⟨e1, he1, hm1'⟩ := List.mem_flatMap.mp hm1_r
        obtain ⟨r2, _, hm2_r⟩ := List.mem_flatMap.mp hm2; obtain ⟨e2, he2, hm2'⟩ := List.mem_flatMap.mp hm2_r
        exact (hdisjLoan ℓ (Or.inl ⟨r1, e1, he1, absProjEntry_containsLoan_of_shrBorrows hm1'⟩)).1
          ⟨r2, e2, he2, absProjEntry_containsLoan_of_shrBorrows hm2'⟩
      have hdisj_ext : ∀ p ∈ extProjsOf regs Ah Ph, p ∉ extProjsOf regs At Pt := fun ⟨σ, r⟩ hm1 hm2 => by
        obtain ⟨_, _, he1, _⟩ := extProjsOf_mem_spec hm1; obtain ⟨_, _, he2, _⟩ := extProjsOf_mem_spec hm2
        exact (hdisjSym σ (Or.inl ⟨r, _, he1, by simp [AbsProjEntry.containsSym]⟩)).1 ⟨r, _, he2, by simp [AbsProjEntry.containsSym]⟩
      refine ⟨fun r e he => (List.mem_append.mp he).elim (h1 r e) (t1 r e),
        fun r e he => (List.mem_append.mp he).elim (h2 r e) (t2 r e),
        fun r e he => (List.mem_append.mp he).elim (h3 r e) (t3 r e),
        fun r e he => (List.mem_append.mp he).elim (h4 r e) (t4 r e),
        fun r hr => ?_, fun r hr => ?_, hp_mb.nodup_iff.mpr (nodup_append_of_disj h7 t7 hdisj_mb),
        hp_sb.nodup_iff.mpr (nodup_append_of_disj h8 t8 hdisj_sb), fun ℓ hm hc => ?_,
        hp_ext.nodup_iff.mpr (nodup_append_of_disj h10 t10 hdisj_ext),
        fun p hp => (List.mem_append.mp (hp_ext.mem_iff.mp hp)).elim (h11 p) (t11 p), fun σ r hne => ?_⟩
      · by_cases hAh : (Ah r).isEmpty = true
        · have hAt : (At r).isEmpty = false := by dsimp only at hr; rw [List.isEmpty_iff.mp hAh, List.nil_append] at hr; exact hr
          obtain ⟨a, b⟩ := t5 r hAt; exact ⟨a, by rw [List.flatMap_cons]; exact List.mem_append_right _ b⟩
        · obtain ⟨a, b⟩ := h5 r (Bool.eq_false_iff.mpr hAh); exact ⟨a, by rw [List.flatMap_cons]; exact List.mem_append_left _ b⟩
      · by_cases hPh : (Ph r).isEmpty = true
        · have hPt : (Pt r).isEmpty = false := by dsimp only at hr; rw [List.isEmpty_iff.mp hPh, List.nil_append] at hr; exact hr
          obtain ⟨a, b, x', hx', c⟩ := t6 r hPt; exact ⟨a, by rw [List.flatMap_cons]; exact List.mem_append_right _ b, x', .tail _ hx', c⟩
        · obtain ⟨a, b, c⟩ := h6 r (Bool.eq_false_iff.mpr hPh); exact ⟨a, by rw [List.flatMap_cons]; exact List.mem_append_left _ b, t, .head _, c⟩
      · dsimp only at hm hc; rw [hp_mb.mem_iff, List.mem_append] at hm; rw [hp_sb.mem_iff, List.mem_append] at hc
        rcases hm with hm1 | hm2 <;> rcases hc with hs1 | hs2
        · exact h9 ℓ hm1 hs1
        · obtain ⟨r1, _, hm1_r⟩ := List.mem_flatMap.mp hm1; obtain ⟨e1, he1, hm1'⟩ := List.mem_flatMap.mp hm1_r
          obtain ⟨r2, _, hs2_r⟩ := List.mem_flatMap.mp hs2; obtain ⟨e2, he2, hs2'⟩ := List.mem_flatMap.mp hs2_r
          exact (hdisjLoan ℓ (Or.inl ⟨r1, e1, he1, absProjEntry_containsLoan_of_mutBorrows hm1'⟩)).1 ⟨r2, e2, he2, absProjEntry_containsLoan_of_shrBorrows hs2'⟩
        · obtain ⟨r1, _, hs1_r⟩ := List.mem_flatMap.mp hs1; obtain ⟨e1, he1, hs1'⟩ := List.mem_flatMap.mp hs1_r
          obtain ⟨r2, _, hm2_r⟩ := List.mem_flatMap.mp hm2; obtain ⟨e2, he2, hm2'⟩ := List.mem_flatMap.mp hm2_r
          exact (hdisjLoan ℓ (Or.inl ⟨r1, e1, he1, absProjEntry_containsLoan_of_shrBorrows hs1'⟩)).1 ⟨r2, e2, he2, absProjEntry_containsLoan_of_mutBorrows hm2'⟩
        · exact t9 ℓ hm2 hs2
      · rw [cntPerm_sum_map hp_A (AbsProjEntry.countProjBorrowRegion σ r), list_map_append_sum,
          cntPerm_sum_map hp_P (AbsProjEntry.countProjLoanRegion σ r), list_map_append_sum, hp_ext.count_eq (σ, r), List.count_append]
        have ⟨hs1, hle1⟩ := h12 σ r hne; have ⟨hs2, hle2⟩ := t12 σ r hne
        have hnotBoth : ¬ (1 ≤ ((regs.flatMap Ph).map (AbsProjEntry.countProjLoanRegion σ r)).sum + (extProjsOf regs Ah Ph).count (σ, r) ∧
            1 ≤ ((regs.flatMap Pt).map (AbsProjEntry.countProjLoanRegion σ r)).sum + (extProjsOf regs At Pt).count (σ, r)) := by
          rintro ⟨hp1, hp2⟩
          have hsym1 : AbsMapDag.containsSym Ah σ ∨ AbsMapDag.containsSym Ph σ := by
            by_cases hP1 : 1 ≤ ((regs.flatMap Ph).map (AbsProjEntry.countProjLoanRegion σ r)).sum
            · obtain ⟨e1, he1, hc1⟩ := ProjCoverageWF.cntExists_pos_of_sum_pos hP1; obtain ⟨r1, _, he1'⟩ := List.mem_flatMap.mp he1
              exact Or.inr ⟨r1, e1, he1', absEntry_containsSym_of_countProjLoanRegion_pos hc1⟩
            · obtain ⟨_, _, he1, _⟩ := extProjsOf_mem_spec (List.count_pos_iff.mp (by omega : 1 ≤ (extProjsOf regs Ah Ph).count (σ, r)))
              exact Or.inl ⟨r, _, he1, by simp [AbsProjEntry.containsSym]⟩
          have hsym2 : AbsMapDag.containsSym At σ ∨ AbsMapDag.containsSym Pt σ := by
            by_cases hP2 : 1 ≤ ((regs.flatMap Pt).map (AbsProjEntry.countProjLoanRegion σ r)).sum
            · obtain ⟨e2, he2, hc2⟩ := ProjCoverageWF.cntExists_pos_of_sum_pos hP2; obtain ⟨r2, _, he2'⟩ := List.mem_flatMap.mp he2
              exact Or.inr ⟨r2, e2, he2', absEntry_containsSym_of_countProjLoanRegion_pos hc2⟩
            · obtain ⟨_, _, he2, _⟩ := extProjsOf_mem_spec (List.count_pos_iff.mp (by omega : 1 ≤ (extProjsOf regs At Pt).count (σ, r)))
              exact Or.inl ⟨r, _, he2, by simp [AbsProjEntry.containsSym]⟩
          exact hsym2.elim (hdisjSym σ hsym1).1 (hdisjSym σ hsym1).2
        omega
  termination_by _ τs _ _ => sizeOf τs
end

end DagOutputAndExternWF

/-! ## Section 3: `ExtSigEnv.ofInitEntries`, `InitSymDag.stateWF`, & `StateWF.initDropGlue` -/

section InitSymAndDropGlueWF

/-- External caller signature witnesses collected from `InitSymDag` entry abstractions:
    - `mutLoans`: `.borrowMut ℓ _` entries in `A_ext ρ ++ P_ext ρ`;
    - `shrLoans`: `.borrowShr ℓ _` entries in `A_ext ρ ++ P_ext ρ`;
    - `projs`: unpaired `(σ, ρ)` from `.projBorrows σ _ [ρ]` without a matching `.symProj σ _ _ true`
      in `P_ext ρ`, across `info.outlivesDagOrder`. -/
def ExtSigEnv.ofInitEntries (info : InferredSigSlots)
    (A_ext P_ext : RegionVar → List AbsProjEntry) : ExtSigEnv :=
  let regs := info.outlivesDagOrder
  { mutLoans := regs.flatMap fun ρ =>
      (A_ext ρ ++ P_ext ρ).filterMap fun | .borrowMut ℓ _ => some ℓ | _ => none
    shrLoans := regs.flatMap fun ρ =>
      (A_ext ρ ++ P_ext ρ).filterMap fun | .borrowShr ℓ _ => some ℓ | _ => none
    projs := regs.flatMap fun ρ =>
      let hasPipeLoan (σ : SymId) : Bool :=
        (P_ext ρ).any fun | .symProj σ' _ _ true => σ' == σ | _ => false
      (A_ext ρ ++ P_ext ρ).filterMap fun
        | .projBorrows σ _ [ρ'] => if ρ' == ρ && !hasPipeLoan σ then some (σ, ρ) else none
        | _ => none }

private theorem zipIdx_live_keys_nodup_range :
    ∀ (vs : List SymVal) (k : Nat),
      (((vs.zipIdx k).map fun (v, i) => (i, LocalSlot.live v)).map Prod.fst).Nodup ∧
      ∀ p ∈ (vs.zipIdx k).map (fun (v, i) => (i, LocalSlot.live v)), k ≤ p.1 ∧ p.1 < k + vs.length
  | [], _ => ⟨.nil, fun _ h => by cases h⟩
  | v :: vs, k => by
    have ih := zipIdx_live_keys_nodup_range vs (k + 1)
    simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.nodup_cons, List.mem_map]
    refine ⟨⟨fun hm => ?_, ih.1⟩, ?_⟩
    · obtain ⟨p, hp, hpe⟩ := hm
      have hr := ih.2 p (by simpa [List.mem_map] using hp)
      omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨Nat.le_refl _, by omega⟩
      · have hr := ih.2 p hp'; exact ⟨by omega, by omega⟩

private theorem mkInitSymState_locals_perm {sig : SymFunSig} {paramVals : List SymVal}
    {extraLocals : List (LocalId × SymTy)}
    (hlen : paramVals.length = sig.inputs.length)
    (hex_nd : (extraLocals.map Prod.fst).Nodup)
    (hex_gt : ∀ p ∈ extraLocals, sig.inputs.length < p.1) :
    let locs0 := (∅ : Std.ExtTreeMap LocalId LocalSlot compare).insert 0 (.live (.bot sig.output))
    let locs1 := (paramVals.zipIdx 1).foldl (fun m (v, i) => m.insert i (.live v)) locs0
    let locs2 := extraLocals.foldl (fun m (i, ty) => m.insert i (.dead ty)) locs1
    locs2.toList.Perm
      ((extraLocals.map fun (i, ty) => (i, LocalSlot.dead ty)) ++
       ((paramVals.zipIdx 1).map fun (v, i) => (i, LocalSlot.live v)) ++
       [(0, .live (.bot sig.output))]) := by
  intro locs0 locs1 locs2
  have hz := zipIdx_live_keys_nodup_range paramVals 1
  have h0_perm : locs0.toList.Perm [(0, LocalSlot.live (.bot sig.output))] := by
    have hp := foldl_insert_perm (cmp := compare) [(0, LocalSlot.live (.bot sig.output))] ∅
      (by simp) (fun _ _ => by simp)
    rw [cntExtTreeMap_empty_toList, List.append_nil] at hp
    exact hp
  have h1_eq : locs1 = ((paramVals.zipIdx 1).map fun (v, i) => (i, LocalSlot.live v)).foldl
      (fun acc p => acc.insert p.1 p.2) locs0 := by
    dsimp only [locs1]; generalize paramVals.zipIdx 1 = zs; generalize locs0 = m
    induction zs generalizing m with | nil => rfl | cons p ps ih => simp [List.foldl_cons, List.map_cons, ih]
  have h1_disj : ∀ p ∈ (paramVals.zipIdx 1).map (fun (v, i) => (i, LocalSlot.live v)), locs0[p.1]? = none := fun p hp => by
    have hgt : 1 ≤ p.1 := (hz.2 p hp).1
    have hne : p.1 ≠ 0 := by omega
    simp only [locs0, Std.ExtTreeMap.getElem?_insert]
    split
    · exact absurd (Std.LawfulEqCmp.eq_of_compare ‹_›).symm hne
    · simp
  have h1_perm : locs1.toList.Perm (((paramVals.zipIdx 1).map fun (v, i) => (i, LocalSlot.live v)) ++ [(0, .live (.bot sig.output))]) := by
    rw [h1_eq]
    exact (foldl_insert_perm _ locs0 hz.1 h1_disj).trans (List.Perm.append_left _ h0_perm)
  have h2_eq : locs2 = (extraLocals.map fun (i, ty) => (i, LocalSlot.dead ty)).foldl
      (fun acc p => acc.insert p.1 p.2) locs1 := by
    dsimp only [locs2]; generalize extraLocals = zs; generalize locs1 = m
    induction zs generalizing m with | nil => rfl | cons p ps ih => simp [List.foldl_cons, List.map_cons, ih]
  have h2_nd : ((extraLocals.map fun (i, ty) => (i, LocalSlot.dead ty)).map Prod.fst).Nodup := by
    simpa [List.map_map, Function.comp_def] using hex_nd
  have h2_disj : ∀ p ∈ extraLocals.map (fun (i, ty) => (i, LocalSlot.dead ty)), locs1[p.1]? = none := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    have hgt := hex_gt q hq
    cases hs : locs1[q.1]? with
    | none => rfl
    | some sl =>
      exfalso
      have hmem := h1_perm.subset (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hs)
      rcases List.mem_append.mp hmem with h_in | h_zero
      · have hr : q.1 < sig.inputs.length + 1 := by
          have hr' := (hz.2 (q.1, sl) h_in).2; dsimp only at hr'; rw [hlen, Nat.add_comm] at hr'; exact hr'
        exact Nat.not_lt_of_ge (Nat.le_of_lt_succ hr) hgt
      · rw [List.mem_singleton] at h_zero
        exact absurd (Prod.mk.inj h_zero).1 (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hgt))
  rw [h2_eq]
  simpa [List.append_assoc] using (foldl_insert_perm _ locs1 h2_nd h2_disj).trans (List.Perm.append_left _ h1_perm)

private theorem buildDagAbsList_entries_perm {α : Type} (info : InferredSigSlots)
    (mainPairs pipePairs : List (RegionVar × AbsId))
    (P_ext P_out A_ext A_out : RegionVar → List AbsProjEntry)
    (hP_nil : ∀ ρ, P_out ρ = []) (hP_ni : ∀ ρ, ρ ∉ info.sig.nestedInnerRegions → P_ext ρ = [])
    (g : AbsProjEntry → List α) :
    ((buildDagAbsList info mainPairs pipePairs (fun ρ => P_ext ρ ++ P_out ρ) (fun ρ => A_ext ρ ++ A_out ρ) false).flatMap
        fun A => A.entries.flatMap g).Perm
      ((info.outlivesDagOrder.flatMap fun ρ => (P_ext ρ).flatMap g) ++
       (info.outlivesDagOrder.flatMap fun ρ => (A_ext ρ).flatMap g) ++
       (info.outlivesDagOrder.flatMap fun ρ => (A_out ρ).flatMap g)) := by
  dsimp only [buildDagAbsList]
  have hgo : ∀ xs : List RegionVar, (∀ ρ ∈ xs, ρ ∉ info.sig.nestedInnerRegions → P_ext ρ = []) →
      ((xs.flatMap fun ρ =>
        let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
        let mainOutlParents := (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? mainPairs)
        if info.sig.nestedInnerRegions.contains ρ then
          let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
          let pipeParents := ((info.sig.outerRegionsOfInner ρ).filter (info.sig.activeRegions.contains ·)).filterMap (lookupDagAbsId? mainPairs)
          [ ({ id := id_pipe, regions := [ρ], parents := pipeParents, entries := P_ext ρ ++ P_out ρ, canEnd := false } : RegionAbs),
            ({ id := id_main, regions := [ρ], parents := id_pipe :: mainOutlParents, entries := A_ext ρ ++ A_out ρ, canEnd := false } : RegionAbs) ]
        else [ ({ id := id_main, regions := [ρ], parents := mainOutlParents, entries := A_ext ρ ++ A_out ρ, canEnd := false } : RegionAbs) ]).flatMap
          fun (A : RegionAbs) => A.entries.flatMap g).Perm
        ((xs.flatMap fun ρ => (P_ext ρ).flatMap g) ++ (xs.flatMap fun ρ => (A_ext ρ).flatMap g) ++ (xs.flatMap fun ρ => (A_out ρ).flatMap g)) := by
    intro xs hxs; induction xs with | nil => simp | cons ρ rs ih =>
      have iht := ih (fun r hr => hxs r (.tail _ hr)); rw [List.flatMap_cons, List.flatMap_append]
      have hhead : ((if info.sig.nestedInnerRegions.contains ρ then
            [ ({ id := (lookupDagAbsId? pipePairs ρ).getD 0, regions := [ρ],
                 parents := ((info.sig.outerRegionsOfInner ρ).filter (info.sig.activeRegions.contains ·)).filterMap (lookupDagAbsId? mainPairs),
                 entries := P_ext ρ ++ P_out ρ, canEnd := false } : RegionAbs),
              ({ id := (lookupDagAbsId? mainPairs ρ).getD 0, regions := [ρ],
                 parents := (lookupDagAbsId? pipePairs ρ).getD 0 :: (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? mainPairs),
                 entries := A_ext ρ ++ A_out ρ, canEnd := false } : RegionAbs) ]
          else [ ({ id := (lookupDagAbsId? mainPairs ρ).getD 0, regions := [ρ],
                    parents := (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? mainPairs),
                    entries := A_ext ρ ++ A_out ρ, canEnd := false } : RegionAbs) ]).flatMap fun (A : RegionAbs) => A.entries.flatMap g) =
          (P_ext ρ).flatMap g ++ ((A_ext ρ).flatMap g ++ (A_out ρ).flatMap g) := by
        by_cases hni : info.sig.nestedInnerRegions.contains ρ = true
        · simp only [hni, ↓reduceIte, hP_nil ρ, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.flatMap_append]
        · have hpn : P_ext ρ = [] := hxs ρ (.head _) (fun hm => hni (List.contains_iff_mem.mpr hm))
          simp only [Bool.eq_false_iff.mpr hni, Bool.false_eq_true, ↓reduceIte, hpn, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, List.flatMap_append]
      rw [hhead]; have hstep := List.Perm.append_left ((P_ext ρ).flatMap g ++ ((A_ext ρ).flatMap g ++ (A_out ρ).flatMap g)) iht
      simp only [List.flatMap_cons, List.append_assoc] at hstep ⊢
      refine hstep.trans (List.Perm.append_left _ ?_); rw [← List.append_assoc ((A_ext ρ).flatMap g) ((A_out ρ).flatMap g)]
      refine (List.perm_append_comm_assoc _ _ _).trans (List.Perm.append_left _ ?_)
      simpa only [List.append_assoc] using perm_interleave_4 ((A_ext ρ).flatMap g) ((A_out ρ).flatMap g)
        (rs.flatMap fun ρ => (A_ext ρ).flatMap g) (rs.flatMap fun ρ => (A_out ρ).flatMap g)
  exact hgo info.outlivesDagOrder (fun ρ _ => hP_ni ρ)

private theorem buildDagAbsList_entries_sum (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (P_ext P_out A_ext A_out : RegionVar → List AbsProjEntry)
    (hP_nil : ∀ ρ, P_out ρ = []) (hP_ni : ∀ ρ, ρ ∉ info.sig.nestedInnerRegions → P_ext ρ = []) (f : AbsProjEntry → Nat) :
    ((buildDagAbsList info mainPairs pipePairs (fun ρ => P_ext ρ ++ P_out ρ) (fun ρ => A_ext ρ ++ A_out ρ) false).map
        fun A => (A.entries.map f).sum).sum =
      ((info.outlivesDagOrder.flatMap P_ext).map f).sum + ((info.outlivesDagOrder.flatMap A_ext).map f).sum +
      ((info.outlivesDagOrder.flatMap A_out).map f).sum := by
  classical
  have h1 : ∀ As : List RegionAbs, (As.flatMap fun A => A.entries.flatMap (fun e => List.replicate (f e) ())).count () =
      (As.map fun A => (A.entries.map f).sum).sum := fun As => by
    rw [count_flatMap_eq_sum]; congr 1; apply List.map_congr_left; intro A _
    rw [count_flatMap_eq_sum]; congr 1; apply List.map_congr_left; intro e _; simp
  have h2 : ∀ F : RegionVar → List AbsProjEntry, (info.outlivesDagOrder.flatMap fun ρ => (F ρ).flatMap (fun e => List.replicate (f e) ())).count () =
      ((info.outlivesDagOrder.flatMap F).map f).sum := fun F => by
    rw [flatMap_flatMap_assoc, count_flatMap_eq_sum]; congr 1; apply List.map_congr_left; intro e _; simp
  have hp := (buildDagAbsList_entries_perm info mainPairs pipePairs P_ext P_out A_ext A_out hP_nil hP_ni (fun e => List.replicate (f e) ())).count_eq ()
  rw [h1, List.count_append, List.count_append, h2, h2, h2] at hp; exact hp

private theorem mem_of_mem_zipIdx_local {α : Type} {a : α} {i : Nat} :
    ∀ {k : Nat} {xs : List α}, (a, i) ∈ xs.zipIdx k → a ∈ xs
  | _, [], h => by cases h
  | k, x :: xs, h => by
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with heq | htl
    · exact (Prod.mk.inj heq).1 ▸ .head _
    · exact .tail _ (mem_of_mem_zipIdx_local htl)

private theorem initSymDag_stateWF_aux {krate : Crate} {opaqueAdts : List TypeDeclId}
    {info : InferredSigSlots} {mainPairs pipePairs : List (RegionVar × AbsId)}
    {A_ext P_ext A_out P_out : RegionVar → List AbsProjEntry}
    {paramVals : List SymVal} {extraLocals : List (LocalId × SymTy)}
    {staticLoans : List (LLBC.Loan × SymTy)} {Ω : SymState} {ext : ExtSigEnv}
    (hord : info.outlivesDagOrder = outlivesDagOrder info.sig) (hdag : isDagSig info.sig = true)
    (hregs_nd : info.outlivesDagOrder.Nodup)
    (hmain_keys : mainPairs.map Prod.fst = info.outlivesDagOrder)
    (hpipe_keys : pipePairs.map Prod.fst = info.sig.nestedInnerRegions)
    (hall_ids_nd : (mainPairs.map Prod.snd ++ pipePairs.map Prod.snd).Nodup)
    (hloc_perm : Ω.locals.toList.Perm
      ((extraLocals.map fun (i, ty) => (i, LocalSlot.dead ty)) ++
       ((paramVals.zipIdx 1).map fun (v, i) => (i, LocalSlot.live v)) ++
       [(0, .live (.bot info.sig.output))]))
    (han_eq : Ω.anons = ∅) (hstat_perm : Ω.staticLoans.toList.Perm staticLoans)
    (habs_eq : Ω.abs = buildDagAbsList info mainPairs pipePairs
      (fun ρ => P_ext ρ ++ P_out ρ) (fun ρ => A_ext ρ ++ A_out ρ) false)
    (hext_mut : ext.mutLoans = info.outlivesDagOrder.flatMap fun r => (A_ext r).flatMap mutBorrowsInAbsEntry)
    (hext_shr : ext.shrLoans = info.outlivesDagOrder.flatMap fun r => (A_ext r).flatMap shrBorrowsInAbsEntry)
    (hext_projs : ext.projs = extProjsOf info.outlivesDagOrder A_ext P_ext)
    (hP_ni : ∀ r, r ∉ info.sig.nestedInnerRegions → P_ext r = [])
    (hdisjLoan : ∀ ℓ, (AbsMapDag.containsLoan A_ext ℓ ∨ AbsMapDag.containsLoan P_ext ℓ) →
      (paramVals.any (fun v => v.containsLoan ℓ)) = false ∧
        ¬ AbsMapDag.containsLoan A_out ℓ ∧ ¬ AbsMapDag.containsLoan P_out ℓ ∧ ℓ ∉ staticLoans.map Prod.fst)
    (hdisjSym : ∀ σ, (AbsMapDag.containsSym A_ext σ ∨ AbsMapDag.containsSym P_ext σ) →
      (paramVals.any (fun v => v.containsSym σ)) = false ∧
        ¬ AbsMapDag.containsSym A_out σ ∧ ¬ AbsMapDag.containsSym P_out σ)
    (eh :
      (∀ r, ∀ e ∈ A_ext r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
      (∀ r, ∀ e ∈ P_ext r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
      (∀ r, ∀ e ∈ A_ext r, (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨
        (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ σ ty, e = .projBorrows σ ty [r])) ∧
      (∀ r, ∀ e ∈ P_ext r, ∃ σ ty, e = .symProj σ ty [r] true) ∧
      (info.outlivesDagOrder.flatMap (fun r => (A_ext r).flatMap mutBorrowsInAbsEntry)).Nodup ∧
      (info.outlivesDagOrder.flatMap (fun r => (A_ext r).flatMap shrBorrowsInAbsEntry)).Nodup ∧
      (∀ ℓ, ℓ ∈ info.outlivesDagOrder.flatMap (fun r => (A_ext r).flatMap mutBorrowsInAbsEntry) →
        ℓ ∉ info.outlivesDagOrder.flatMap (fun r => (A_ext r).flatMap shrBorrowsInAbsEntry)) ∧
      (extProjsOf info.outlivesDagOrder A_ext P_ext).Nodup ∧
      (∀ p ∈ extProjsOf info.outlivesDagOrder A_ext P_ext, p.2 ≠ .erased) ∧
      (∀ σ r, r ≠ .erased →
        ((info.outlivesDagOrder.flatMap A_ext).map (AbsProjEntry.countProjBorrowRegion σ r)).sum =
          ((info.outlivesDagOrder.flatMap P_ext).map (AbsProjEntry.countProjLoanRegion σ r)).sum +
          (extProjsOf info.outlivesDagOrder A_ext P_ext).count (σ, r) ∧
        ((info.outlivesDagOrder.flatMap P_ext).map (AbsProjEntry.countProjLoanRegion σ r)).sum +
          (extProjsOf info.outlivesDagOrder A_ext P_ext).count (σ, r) ≤ 1))
    (oh :
      (∀ v ∈ paramVals, ValWF krate false v false) ∧
      (∀ v ∈ paramVals, v.isLoanShr = false ∧ v.hasLoans = false ∧ v.hasOuterLoan = false ∧ v.hasResBorrow = false) ∧
      (∀ r, P_out r = []) ∧
      (∀ r, ∀ e ∈ A_out r, AbsEntryWF krate e ∧ AbsEntryMaskWF e) ∧
      (paramVals.flatMap symsInVal ++ info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap valSymsInAbsEntry)).Nodup ∧
      (info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap mutLoansInAbsEntry)).Nodup ∧
      (paramVals.flatMap mutBorrowsInVal ++ info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap mutBorrowsInAbsEntry)).Nodup ∧
      (∀ ℓ, (paramVals.flatMap mutBorrowsInVal).count ℓ +
          (info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap mutBorrowsInAbsEntry)).count ℓ =
        (info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap mutLoansInAbsEntry)).count ℓ) ∧
      (staticLoans.map Prod.fst ++ info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap shrLoansInAbsEntry)).Nodup ∧
      (∀ ℓ, (paramVals.flatMap shrBorrowsInVal).count ℓ +
          (info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap shrBorrowsInAbsEntry)).count ℓ =
        (staticLoans.map Prod.fst).count ℓ +
          (info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap shrLoansInAbsEntry)).count ℓ) ∧
      (∀ ℓ, ℓ ∈ info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap mutLoansInAbsEntry) →
        ℓ ∉ staticLoans.map Prod.fst ++ info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap shrLoansInAbsEntry)) ∧
      (∀ σ r, r ≠ .erased →
        (paramVals.map (SymVal.countSymBRegion σ r)).sum +
          ((info.outlivesDagOrder.flatMap A_out).map (AbsProjEntry.countProjBorrowRegion σ r)).sum =
          ((info.outlivesDagOrder.flatMap A_out).map (AbsProjEntry.countProjLoanRegion σ r)).sum ∧
        ((info.outlivesDagOrder.flatMap A_out).map (AbsProjEntry.countProjLoanRegion σ r)).sum ≤ 1)) :
    StateWF krate opaqueAdts ext Ω := by
  rcases eh with ⟨eh1, eh2, eh3, eh4, eh7, eh8, eh9, eh10, eh11, eh12⟩
  rcases oh with ⟨oh1, oh2, oh3, oh4, oh6, oh7, oh8, oh9, oh10, oh11, oh12, oh13⟩
  have hloc_fm : ∀ {α : Type} (fl : LocalSlot → List α) (fv : SymVal → List α),
      (∀ ty, fl (.dead ty) = []) → (∀ ty, fl (.live (.bot ty)) = []) → (∀ v, fl (.live v) = fv v) →
      (Ω.locals.toList.flatMap fun p => fl p.2).Perm (paramVals.flatMap fv) := fun fl fv hd hb hl => by
    have hp := cntPerm_flatMap hloc_perm (fun p : LocalId × LocalSlot => fl p.2)
    have hdead_nil : ((extraLocals.map fun (i, ty) => (i, LocalSlot.dead ty)).flatMap fun p => fl p.2) = [] := by
      rw [List.flatMap_eq_nil_iff]; intro p hp'; obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp'; exact hd _
    have hzip : ∀ (vs : List SymVal) (k : Nat),
        (((vs.zipIdx k).map fun (v, i) => (i, LocalSlot.live v)).flatMap fun p => fl p.2) = vs.flatMap fv := fun vs k => by
      induction vs generalizing k with | nil => rfl | cons v vs ih =>
        simp only [List.zipIdx_cons, List.map_cons, List.flatMap_cons, hl, ih (k + 1)]
    rw [List.flatMap_append, List.flatMap_append, hdead_nil, List.nil_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, hb, List.append_nil, hzip] at hp
    exact hp
  have hp_loc_syms := hloc_fm LocalSlot.syms symsInVal (fun _ => rfl) (fun _ => by simp [LocalSlot.syms, symsInVal, collectInVal.eq_def]) (fun _ => rfl)
  have hp_loc_ml := hloc_fm LocalSlot.mutLoans mutLoansInVal (fun _ => rfl) (fun _ => by simp [LocalSlot.mutLoans, mutLoansInVal, collectInVal.eq_def]) (fun _ => rfl)
  have hp_loc_sl := hloc_fm LocalSlot.shrLoans shrLoansInVal (fun _ => rfl) (fun _ => by simp [LocalSlot.shrLoans, shrLoansInVal, collectInVal.eq_def]) (fun _ => rfl)
  have hp_loc_mb := hloc_fm LocalSlot.mutBorrows mutBorrowsInVal (fun _ => rfl) (fun _ => by simp [LocalSlot.mutBorrows, mutBorrowsInVal, collectInVal.eq_def]) (fun _ => rfl)
  have hp_loc_sb := hloc_fm LocalSlot.shrBorrows shrBorrowsInVal (fun _ => rfl) (fun _ => by simp [LocalSlot.shrBorrows, shrBorrowsInVal, collectInVal.eq_def]) (fun _ => rfl)
  have hp_loc_rb := hloc_fm LocalSlot.resBorrows resBorrowsInVal (fun _ => rfl) (fun _ => by simp [LocalSlot.resBorrows, resBorrowsInVal, collectInVal.eq_def]) (fun _ => rfl)
  have hP0 : ∀ {β : Type} (f : AbsProjEntry → List β), (∀ σ ty r, f (.symProj σ ty [r] true) = []) →
      (info.outlivesDagOrder.flatMap fun r => (P_ext r).flatMap f) = [] := fun f hf =>
    List.flatMap_eq_nil_iff.mpr fun r _ => List.flatMap_eq_nil_iff.mpr fun e he => let ⟨_, _, h⟩ := eh4 r e he; h ▸ hf _ _ _
  have hA0 : ∀ {β : Type} (f : AbsProjEntry → List β), (∀ ℓ ty, f (.borrowMut ℓ (.ignored ty)) = []) →
      (∀ ℓ ty, f (.borrowShr ℓ ty) = []) → (∀ σ ty r, f (.projBorrows σ ty [r]) = []) →
      (info.outlivesDagOrder.flatMap fun r => (A_ext r).flatMap f) = [] := fun f h1 h2 h3 =>
    List.flatMap_eq_nil_iff.mpr fun r _ => List.flatMap_eq_nil_iff.mpr fun e he => by
      rcases eh3 r e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact h1 _ _
      · exact h2 _ _
      · exact h3 _ _ _
  have hP_valSyms := hP0 valSymsInAbsEntry fun _ _ _ => rfl; have hP_ml := hP0 mutLoansInAbsEntry fun _ _ _ => rfl
  have hP_sl := hP0 shrLoansInAbsEntry fun _ _ _ => rfl; have hP_mb := hP0 mutBorrowsInAbsEntry fun _ _ _ => rfl
  have hP_sb := hP0 shrBorrowsInAbsEntry fun _ _ _ => rfl
  have hA_valSyms := hA0 valSymsInAbsEntry (fun _ _ => by simp [valSymsInAbsEntry, symsInVal, collectInVal.eq_def]) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hA_ml := hA0 mutLoansInAbsEntry (fun _ _ => by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal.eq_def]) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hA_sl := hA0 shrLoansInAbsEntry (fun _ _ => by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal.eq_def]) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have hparam_ml : paramVals.flatMap mutLoansInVal = [] := List.flatMap_eq_nil_iff.mpr fun v hv => ((SymVal.hasLoans_false_iff v).mp (oh2 v hv).2.1).1
  have hparam_sl : paramVals.flatMap shrLoansInVal = [] := List.flatMap_eq_nil_iff.mpr fun v hv => ((SymVal.hasLoans_false_iff v).mp (oh2 v hv).2.1).2
  have hparam_rb : paramVals.flatMap resBorrowsInVal = [] := List.flatMap_eq_nil_iff.mpr fun v hv => (oh1 v hv).resBorrowsInVal_eq_nil
  have hmain_keys_ok : ∀ ρ ∈ info.outlivesDagOrder, (lookupDagAbsId? mainPairs ρ).isSome = true := fun ρ hρ => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hmain_keys ▸ hρ)
    rw [lookupDagAbsId?_mem (by rw [hmain_keys]; exact hregs_nd) hp]; rfl
  have hmain_act_ok : ∀ ρ ∈ info.sig.activeRegions, (lookupDagAbsId? mainPairs ρ).isSome = true := fun ρ hρ =>
    hmain_keys_ok ρ (by rw [hord]; exact outlivesDagOrder_complete_of_isDag hdag ρ hρ)
  have hpipe_keys_ok : ∀ ρ ∈ info.sig.nestedInnerRegions, (lookupDagAbsId? pipePairs ρ).isSome = true := fun ρ hρ => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hpipe_keys ▸ hρ)
    rw [lookupDagAbsId?_mem (by rw [hpipe_keys]; exact info.sig.nestedInnerRegions_nodup) hp]; rfl
  have hp_abs : ∀ {α : Type} (g : AbsProjEntry → List α),
      (Ω.abs.flatMap fun A => A.entries.flatMap g).Perm
        ((info.outlivesDagOrder.flatMap fun ρ => (P_ext ρ).flatMap g) ++
         (info.outlivesDagOrder.flatMap fun ρ => (A_ext ρ).flatMap g) ++
         (info.outlivesDagOrder.flatMap fun ρ => (A_out ρ).flatMap g)) := fun g => by
    rw [habs_eq]; exact buildDagAbsList_entries_perm info mainPairs pipePairs P_ext P_out A_ext A_out oh3 hP_ni g
  have habs_wf : ∀ A ∈ Ω.abs, AbsWF krate A := fun A hA => by
    rw [habs_eq] at hA
    have hnoEr := buildDagAbsList_no_erased hord hA
    have hentries : ∀ e ∈ A.entries, AbsEntryWF krate e := fun e he => by
      rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, _, rfl⟩ | ⟨ρ, _, rfl⟩
      · rcases List.mem_append.mp he with h1 | h2; exact (eh2 ρ e h1).1; rw [oh3 ρ] at h2; cases h2
      · rcases List.mem_append.mp he with h1 | h2; exact (eh1 ρ e h1).1; exact (oh4 ρ e h2).1
    have hpar_nd : A.parents.Nodup := by
      have hm_id_nd := (List.nodup_append.mp hall_ids_nd).1
      rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, _, rfl⟩ | ⟨ρ, _, rfl⟩
      · apply nodup_filterMap_of_inj
        · exact ((cntNoDup_eraseDups _ _ (Nat.le_refl _) : (info.sig.outerRegionsOfInner ρ).Nodup)).filter _
        · intro r1 _ r2 _ aid hl1 hl2; exact lookupDagAbsId?_inj hm_id_nd hl1 hl2
      · have houtl_nd : ((outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? mainPairs)).Nodup :=
          nodup_filterMap_of_inj (outlivesChildrenFor_nodup info.sig ρ)
            (fun _ _ _ _ _ hl1 hl2 => lookupDagAbsId?_inj hm_id_nd hl1 hl2)
        dsimp only; split
        · rw [List.nodup_cons]; refine ⟨fun hm => ?_, houtl_nd⟩
          obtain ⟨rs, _, hlk⟩ := List.mem_filterMap.mp hm
          have hm1 : (lookupDagAbsId? pipePairs ρ).getD 0 ∈ pipePairs.map Prod.snd := by
            obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp (hpipe_keys_ok ρ (List.contains_iff_mem.mp ‹_›))
            rw [ha]; exact List.mem_map_of_mem (lookupDagAbsId?_some_iff_mem ha)
          exact (List.nodup_append.mp hall_ids_nd).2.2 _ (List.mem_map_of_mem (lookupDagAbsId?_some_iff_mem hlk)) _ hm1 rfl
        · exact houtl_nd
    exact ⟨List.all_eq_true.mpr fun r hr => bne_iff_ne.mpr (hnoEr r hr), hpar_nd, hentries⟩
  have han0 : Ω.anons.toList = [] := by rw [han_eq, cntExtTreeMap_empty_toList]
  have hp_A : (Ω.abs.flatMap fun A => A.entries.flatMap valSymsInAbsEntry).Perm (info.outlivesDagOrder.flatMap fun r => (A_out r).flatMap valSymsInAbsEntry) := by
    have hp := hp_abs valSymsInAbsEntry; rw [hP_valSyms, hA_valSyms, List.nil_append, List.nil_append] at hp; exact hp
  have hallValSyms_perm : Ω.allValSyms.Perm
      (paramVals.flatMap symsInVal ++ info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap valSymsInAbsEntry)) := by
    dsimp only [SymState.allValSyms, valSymsInAbs]; rw [han0, List.flatMap_nil, List.append_nil]; exact hp_loc_syms.append hp_A
  have hmutLoans_perm : Ω.allMutLoans.Perm (info.outlivesDagOrder.flatMap fun r => (A_out r).flatMap mutLoansInAbsEntry) := by
    have hpA : (Ω.abs.flatMap fun A => A.entries.flatMap mutLoansInAbsEntry).Perm (info.outlivesDagOrder.flatMap fun r => (A_out r).flatMap mutLoansInAbsEntry) := by
      have hp := hp_abs mutLoansInAbsEntry; rw [hP_ml, hA_ml, List.nil_append, List.nil_append] at hp; exact hp
    have hloc : (Ω.locals.toList.flatMap fun p => p.2.mutLoans) = [] := List.Perm.eq_nil (by rw [← hparam_ml]; exact hp_loc_ml)
    dsimp only [SymState.allMutLoans, mutLoansInAbs]; rw [hloc, han0, List.flatMap_nil, List.nil_append, List.nil_append]; exact hpA
  have hshrLoans_perm : Ω.allShrLoans.Perm
      (staticLoans.map Prod.fst ++ info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap shrLoansInAbsEntry)) := by
    have hpA : (Ω.abs.flatMap fun A => A.entries.flatMap shrLoansInAbsEntry).Perm (info.outlivesDagOrder.flatMap fun r => (A_out r).flatMap shrLoansInAbsEntry) := by
      have hp := hp_abs shrLoansInAbsEntry; rw [hP_sl, hA_sl, List.nil_append, List.nil_append] at hp; exact hp
    have hloc : (Ω.locals.toList.flatMap fun p => p.2.shrLoans) = [] := List.Perm.eq_nil (by rw [← hparam_sl]; exact hp_loc_sl)
    dsimp only [SymState.allShrLoans, shrLoansInAbs]; rw [hloc, han0, List.flatMap_nil, List.nil_append, List.nil_append]
    exact (hstat_perm.map Prod.fst).append hpA
  have hmutBorrows_perm : Ω.allMutBorrows.Perm
      ((paramVals.flatMap mutBorrowsInVal ++ info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap mutBorrowsInAbsEntry)) ++ ext.mutLoans) := by
    have hpA : (Ω.abs.flatMap fun A => A.entries.flatMap mutBorrowsInAbsEntry).Perm
        (ext.mutLoans ++ info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap mutBorrowsInAbsEntry)) := by
      have hp := hp_abs mutBorrowsInAbsEntry; rw [hP_mb, ← hext_mut, List.nil_append] at hp; exact hp
    dsimp only [SymState.allMutBorrows, mutBorrowsInAbs]; rw [han0, List.flatMap_nil, List.append_nil]
    exact (hp_loc_mb.append hpA).trans (List.Perm.append_left _ List.perm_append_comm |>.trans (by simp [List.append_assoc]))
  have hshrRes_perm : Ω.allShrResBorrows.Perm
      ((paramVals.flatMap shrBorrowsInVal ++ info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap shrBorrowsInAbsEntry)) ++ ext.shrLoans) := by
    have hpA : (Ω.abs.flatMap fun A => A.entries.flatMap shrBorrowsInAbsEntry).Perm
        (ext.shrLoans ++ info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap shrBorrowsInAbsEntry)) := by
      have hp := hp_abs shrBorrowsInAbsEntry; rw [hP_sb, ← hext_shr, List.nil_append] at hp; exact hp
    have hloc_rb : (Ω.locals.toList.flatMap fun p => p.2.resBorrows) = [] := List.Perm.eq_nil (by rw [← hparam_rb]; exact hp_loc_rb)
    have hloc_eq : (Ω.locals.toList.flatMap fun p => p.2.shrBorrows ++ p.2.resBorrows) = Ω.locals.toList.flatMap fun p => p.2.shrBorrows :=
      list_flatMap_eq_of_mem_local fun p hp => by rw [List.flatMap_eq_nil_iff.mp hloc_rb p hp, List.append_nil]
    have habs_eq' : (Ω.abs.flatMap fun A => A.entries.flatMap shrBorrowsInAbsEntry ++ A.entries.flatMap resBorrowsInAbsEntry) =
        Ω.abs.flatMap fun A => A.entries.flatMap shrBorrowsInAbsEntry :=
      list_flatMap_eq_of_mem_local fun A hA => by
        have hrb : A.entries.flatMap resBorrowsInAbsEntry = [] := (habs_wf A hA).resBorrowsInAbs_eq_nil
        rw [hrb, List.append_nil]
    dsimp only [SymState.allShrResBorrows, shrBorrowsInAbs, resBorrowsInAbs]
    rw [han0, List.flatMap_nil, List.append_nil, hloc_eq, habs_eq']
    exact (hp_loc_sb.append hpA).trans (List.Perm.append_left _ List.perm_append_comm |>.trans (by simp [List.append_assoc]))
  have hdisj_extM_out : ∀ ℓ ∈ ext.mutLoans, ℓ ∉ (paramVals.flatMap mutBorrowsInVal ++ info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap mutBorrowsInAbsEntry)) := fun ℓ hm hc => by
    rw [hext_mut] at hm; obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp hm; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
    have hd := hdisjLoan ℓ (Or.inl ⟨r, e, he, absProjEntry_containsLoan_of_mutBorrows hmem⟩)
    rcases List.mem_append.mp hc with hv | hA
    · obtain ⟨w, hw, hwm⟩ := List.mem_flatMap.mp hv
      have ha : paramVals.any (·.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨w, hw, symVal_containsLoan_of_mutBorrows hwm⟩; rw [hd.1] at ha; cases ha
    · obtain ⟨r', _, hmr'⟩ := List.mem_flatMap.mp hA; obtain ⟨e', he', hmem'⟩ := List.mem_flatMap.mp hmr'
      exact hd.2.1 ⟨r', e', he', absProjEntry_containsLoan_of_mutBorrows hmem'⟩
  have hdisj_mut_shr : ∀ ℓ, Ω.containsLoanMut ℓ → ¬ Ω.containsLoanShr ℓ := fun ℓ hm hs => by
    rw [← mem_allMutLoans_iff_containsLoanMut, hmutLoans_perm.mem_iff] at hm
    rw [← mem_allShrLoans_iff_containsLoanShr, hshrLoans_perm.mem_iff] at hs; exact oh12 ℓ hm hs
  have hmb_imp_ml : ∀ ℓ, Ω.containsBorrowMut ℓ → Ω.containsLoanMut ℓ ∨ ℓ ∈ ext.mutLoans := fun ℓ hb => by
    rw [← mem_allMutBorrows_iff_containsBorrowMut, hmutBorrows_perm.mem_iff, List.mem_append] at hb
    rcases hb with h_out | h_ext
    · rw [← mem_allMutLoans_iff_containsLoanMut, hmutLoans_perm.mem_iff]; have hcnt := oh9 ℓ
      have hp1 : 1 ≤ (paramVals.flatMap mutBorrowsInVal).count ℓ + (info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap mutBorrowsInAbsEntry)).count ℓ := by
        rw [← List.count_append]; exact List.count_pos_iff.mpr h_out
      exact Or.inl (List.count_pos_iff.mp (by omega))
    · exact Or.inr h_ext
  have hext_mut_not_shr : ∀ ℓ ∈ ext.mutLoans, ¬ Ω.containsLoanShr ℓ := fun ℓ hm hs => by
    rw [hext_mut] at hm; obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp hm; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
    have hd := hdisjLoan ℓ (Or.inl ⟨r, e, he, absProjEntry_containsLoan_of_mutBorrows hmem⟩)
    rw [← mem_allShrLoans_iff_containsLoanShr, hshrLoans_perm.mem_iff, List.mem_append] at hs
    rcases hs with hS | hA
    · exact hd.2.2.2 hS
    · obtain ⟨r', _, hmr'⟩ := List.mem_flatMap.mp hA; obtain ⟨e', he', hmem'⟩ := List.mem_flatMap.mp hmr'
      exact hd.2.1 ⟨r', e', he', absProjEntry_containsLoan_of_shrLoans hmem'⟩
  have hnoMix : Ω.NoMixedLoans := fun ℓ hs =>
    ⟨fun hm => hdisj_mut_shr ℓ hm hs, fun hb => (hmb_imp_ml ℓ hb).elim (fun hm => hdisj_mut_shr ℓ hm hs) (fun hm => hext_mut_not_shr ℓ hm hs)⟩
  have huniqLoan : Ω.UniqueLoanDefs :=
    (hmutLoans_perm.append hshrLoans_perm).nodup_iff.mpr (nodup_append_of_disj oh7 oh10 oh12)
  have hpar_ranked := buildDagAbsList_parents_ranked
    (pipeEntries := fun ρ => P_ext ρ ++ P_out ρ) (mainEntries := fun ρ => A_ext ρ ++ A_out ρ) (canEnd := false)
    hdag hord hmain_act_ok hpipe_keys_ok hall_ids_nd
  have hpartial : PartialStateWF krate Ω :=
    { localsWF := fun x s hx => by
        have hm := hloc_perm.subset (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hx)
        rcases List.mem_append.mp hm with h1 | h0
        · rcases List.mem_append.mp h1 with hd | hl
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp hd; cases heq; trivial
          · obtain ⟨p, hp, heq⟩ := List.mem_map.mp hl; cases heq
            exact (oh1 p.1 (mem_of_mem_zipIdx_local hp)).mono (fun h => by cases h) (fun h => by cases h)
        · simp only [List.mem_singleton, Prod.mk.injEq] at h0
          rcases h0 with ⟨_, hslot⟩; rw [hslot]; simp [SlotWF]
      anonsWF := fun _ _ hu => by simp [SymState.getAnon?, han_eq] at hu
      absWF := habs_wf
      allUniqueAbs := by dsimp only [SymState.AllUniqueAbs]; rw [habs_eq]; exact buildDagAbsList_ids_nodup hregs_nd hmain_keys_ok hpipe_keys_ok hall_ids_nd
      parentsWF :=
        { targets_exist := fun A hA p hp => let ⟨B, hB, hid⟩ := hpar_ranked.1 A (habs_eq ▸ hA) p hp; ⟨B, habs_eq ▸ hB, hid⟩
          irrefl := fun A hA hc => let ⟨rank, hr⟩ := hpar_ranked.2; Nat.lt_irrefl _ (hr A (habs_eq ▸ hA) A.id hc)
          nodup := fun A hA => (habs_wf A hA).parentsNodup
          acyclic := let ⟨rank, hr⟩ := hpar_ranked.2; ⟨rank, fun A hA => hr A (habs_eq ▸ hA)⟩ }
      noMixedLoans := hnoMix
      staticLoansWF := fun ℓ ty hst => by
        have hshr : Ω.containsLoanShr ℓ := Or.inr (Or.inr (Or.inl (by simp [hst])))
        have hnm := hnoMix ℓ hshr
        refine ⟨hnm.1, hnm.2, ?_⟩
        rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, _⟩)
        · have hm := hloc_perm.subset (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hx)
          rcases List.mem_append.mp hm with h1 | h0
          · rcases List.mem_append.mp h1 with hd | hl
            · obtain ⟨_, _, heq⟩ := List.mem_map.mp hd; cases heq
            · obtain ⟨p, hp, heq⟩ := List.mem_map.mp hl; cases heq
              have := (oh1 p.1 (mem_of_mem_zipIdx_local hp)).containsBorrowRes_false ℓ
              rw [this] at hv; cases hv
          · simp only [List.mem_singleton, Prod.mk.injEq] at h0
            rcases h0 with ⟨_, hslot⟩; injection hslot with hveq; subst hveq
            have h0 := (ValWF.bot (krate := krate) (allowIgnored := false) info.sig.output).containsBorrowRes_false ℓ
            rw [h0] at hv; cases hv
        · simp [SymState.getAnon?, han_eq] at hu
      uniqueSym := hallValSyms_perm.nodup_iff.mpr oh6
      uniqueLoanDefs := huniqLoan
      uniqueBorrowMut := (SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mpr
        (hmutBorrows_perm.nodup_iff.mpr (nodup_append_of_disj oh8 (hext_mut ▸ eh7) (fun ℓ hc hm => hdisj_extM_out ℓ hm hc))) }
  have hshrBacked : ShrBorrowsBacked ext.shrLoans Ω :=
    { extShrNodup := hext_shr ▸ eh8
      extShrDisjMut := fun ℓ hm hmut => by
        rw [hext_shr] at hm; obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp hm; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
        rw [← mem_allMutLoans_iff_containsLoanMut, hmutLoans_perm.mem_iff] at hmut
        obtain ⟨r', _, hmr'⟩ := List.mem_flatMap.mp hmut; obtain ⟨e', he', hmem'⟩ := List.mem_flatMap.mp hmr'
        exact (hdisjLoan ℓ (Or.inl ⟨r, e, he, absProjEntry_containsLoan_of_shrBorrows hmem⟩)).2.1 ⟨r', e', he', absProjEntry_containsLoan_of_mutLoans hmem'⟩
      extShrDisjShr := fun ℓ hm hshr => by
        rw [hext_shr] at hm; obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp hm; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
        have hd := hdisjLoan ℓ (Or.inl ⟨r, e, he, absProjEntry_containsLoan_of_shrBorrows hmem⟩)
        rw [← mem_allShrLoans_iff_containsLoanShr, hshrLoans_perm.mem_iff, List.mem_append] at hshr
        rcases hshr with hS | hA
        · exact hd.2.2.2 hS
        · obtain ⟨r', _, hmr'⟩ := List.mem_flatMap.mp hA; obtain ⟨e', he', hmem'⟩ := List.mem_flatMap.mp hmr'
          exact hd.2.1 ⟨r', e', he', absProjEntry_containsLoan_of_shrLoans hmem'⟩
      extShrInNonEndAbs := fun ℓ hm => by
        rw [hext_shr] at hm; obtain ⟨r, hr, hmr⟩ := List.mem_flatMap.mp hm; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
        have he_eq : ∃ ty, e = .borrowShr ℓ ty := by
          rcases eh3 r e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
          · simp [shrBorrowsInAbsEntry, shrBorrowsInVal_ignored] at hmem
          · simp only [shrBorrowsInAbsEntry, List.mem_singleton] at hmem; subst hmem; exact ⟨_, rfl⟩
          · simp [shrBorrowsInAbsEntry] at hmem
        obtain ⟨ty, rfl⟩ := he_eq
        refine ⟨_, habs_eq ▸ buildDagAbsList_mem_main hr, rfl, List.any_eq_true.mpr
          ⟨.borrowShr ℓ ty, List.mem_append_left _ he, by simp [AbsProjEntry.containsBorrowShrRes]⟩⟩
      extShrNotOutside := fun ℓ hm => by
        rw [hext_shr] at hm; obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp hm; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
        have hd := hdisjLoan ℓ (Or.inl ⟨r, e, he, absProjEntry_containsLoan_of_shrBorrows hmem⟩)
        refine ⟨?_, fun ⟨u, _, hu, _⟩ => by simp [SymState.getAnon?, han_eq] at hu, fun ⟨A, hA, hcan, _⟩ => by
          rw [habs_eq] at hA; rcases buildDagAbsList_mem_cases hA with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp at hcan⟩
        rintro ⟨x, v, hx, hv⟩
        rcases List.mem_append.mp (hloc_perm.subset (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hx)) with h1 | h0
        · rcases List.mem_append.mp h1 with hdl | hl
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp hdl; cases heq
          · obtain ⟨p, hp, heq⟩ := List.mem_map.mp hl; cases heq
            have ha : paramVals.any (·.containsLoan ℓ) = true := List.any_eq_true.mpr ⟨p.1, mem_of_mem_zipIdx_local hp, SymVal.containsLoan_of_containsBorrowShrRes hv⟩
            rw [hd.1] at ha; cases ha
        · simp only [List.mem_singleton, Prod.mk.injEq] at h0; rcases h0 with ⟨_, hslot⟩; injection hslot with hveq; subst hveq
          rw [← mem_shrOrResBorrowsInVal_iff] at hv; simp [shrBorrowsInVal, resBorrowsInVal, collectInVal.eq_def] at hv
      backed := fun ℓ hb => by
        rw [← mem_allShrResBorrows_iff_containsBorrowShrRes, hshrRes_perm.mem_iff, List.mem_append] at hb
        rcases hb with h_out | h_ext
        · rw [← mem_allShrLoans_iff_containsLoanShr, hshrLoans_perm.mem_iff]
          have hcnt := oh11 ℓ
          have hp1 : 1 ≤ (paramVals.flatMap shrBorrowsInVal).count ℓ + (info.outlivesDagOrder.flatMap (fun r => (A_out r).flatMap shrBorrowsInAbsEntry)).count ℓ := by
            rw [← List.count_append]; exact List.count_pos_iff.mpr h_out
          exact Or.inl (List.count_pos_iff.mp (by rw [List.count_append]; omega))
        · exact Or.inr h_ext }
  have hmutCons : MutLoanConservation ext.mutLoans Ω :=
    MutLoanConservation.of_uniqueLoanDefs huniqLoan (hext_mut ▸ eh7)
      (fun ℓ hm hmut => by
        rw [hext_mut] at hm; obtain ⟨r, _, hmr⟩ := List.mem_flatMap.mp hm; obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hmr
        rw [← mem_allMutLoans_iff_containsLoanMut, hmutLoans_perm.mem_iff] at hmut
        obtain ⟨r', _, hmr'⟩ := List.mem_flatMap.mp hmut; obtain ⟨e', he', hmem'⟩ := List.mem_flatMap.mp hmr'
        exact (hdisjLoan ℓ (Or.inl ⟨r, e, he, absProjEntry_containsLoan_of_mutBorrows hmem⟩)).2.1 ⟨r', e', he', absProjEntry_containsLoan_of_mutLoans hmem'⟩)
      hext_mut_not_shr (fun ℓ => by simp only [mutBorrowCount, mutLoanCount, hmutBorrows_perm.count_eq ℓ, hmutLoans_perm.count_eq ℓ, List.count_append]; have := oh9 ℓ; omega)
  have hprojCov : ProjCoverageWF ext.projs Ω :=
    { maskWF := fun A hA e he => by
        rw [habs_eq] at hA; rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, _, rfl⟩ | ⟨ρ, _, rfl⟩
        · rcases List.mem_append.mp he with h1 | h2; exact (eh2 ρ e h1).2; rw [oh3 ρ] at h2; cases h2
        · rcases List.mem_append.mp he with h1 | h2; exact (eh1 ρ e h1).2; exact (oh4 ρ e h2).2
      extProjNodup := hext_projs ▸ eh10
      extProjNoErased := fun p hp => eh11 p (hext_projs ▸ hp)
      extProjDisjLoan := fun ⟨σ, ρ⟩ hp => by
        rw [hext_projs] at hp; obtain ⟨_, τ, heA, hnoP⟩ := extProjsOf_mem_spec hp
        have hdisjσ := hdisjSym σ (Or.inl ⟨ρ, _, heA, by simp [AbsProjEntry.containsSym]⟩)
        dsimp only [projLoanRegionCount]
        rw [show (Ω.abs.map (RegionAbs.countProjLoanRegion σ ρ)).sum =
            ((info.outlivesDagOrder.flatMap P_ext).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum +
            ((info.outlivesDagOrder.flatMap A_ext).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum +
            ((info.outlivesDagOrder.flatMap A_out).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum from by
          rw [habs_eq]; exact buildDagAbsList_entries_sum info mainPairs pipePairs P_ext P_out A_ext A_out oh3 hP_ni (AbsProjEntry.countProjLoanRegion σ ρ)]
        have h1 : ((info.outlivesDagOrder.flatMap P_ext).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum = 0 :=
          cntList_sum_eq_zero_of_all fun e he => by
            obtain ⟨r, _, hre⟩ := List.mem_flatMap.mp he; obtain ⟨σ', ty', rfl⟩ := eh4 r e hre
            simp only [AbsProjEntry.countProjLoanRegion, List.contains_eq_mem, List.mem_singleton]
            by_cases hσ : σ' = σ <;> by_cases hrρ : r = ρ
            · subst hσ hrρ; exfalso; have ha : (P_ext r).any (fun | .symProj σ'' _ _ true => σ'' == σ' | _ => false) = true :=
                List.any_eq_true.mpr ⟨.symProj σ' ty' [r] true, hre, by simp⟩
              rw [hnoP] at ha; cases ha
            · simp [hσ, Ne.symm hrρ]
            · simp [beq_false_of_ne hσ]
            · simp [beq_false_of_ne hσ]
        have h2 : ((info.outlivesDagOrder.flatMap A_ext).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum = 0 :=
          cntList_sum_eq_zero_of_all fun e he => by
            obtain ⟨r, _, hre⟩ := List.mem_flatMap.mp he; rcases eh3 r e hre with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
        have h3 : ((info.outlivesDagOrder.flatMap A_out).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum = 0 :=
          cntList_sum_eq_zero_of_all fun e he => by
            obtain ⟨r, _, hre⟩ := List.mem_flatMap.mp he
            by_cases hc : e.countProjLoanRegion σ ρ = 0; exact hc
            exfalso; exact hdisjσ.2.1 ⟨r, e, hre, absEntry_containsSym_of_countProjLoanRegion_pos (Nat.pos_of_ne_zero hc)⟩
        omega
      extProjInNonEndAbs := fun ⟨σ, ρ⟩ hp => by
        rw [hext_projs] at hp; obtain ⟨hρ, τ, heA, _⟩ := extProjsOf_mem_spec hp
        exact ⟨_, habs_eq ▸ buildDagAbsList_mem_main hρ, rfl, τ, [ρ], List.mem_append_left _ heA, List.mem_cons_self⟩
      conservation := fun σ ρ hne => by
        have hB_loc : (Ω.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum = (paramVals.map (SymVal.countSymBRegion σ ρ)).sum := by
          have hs := cntPerm_sum_map hloc_perm (fun p : LocalId × LocalSlot => p.2.countSymBRegion σ ρ)
          have hd : ((extraLocals.map fun (i, ty) => (i, LocalSlot.dead ty)).map fun p => p.2.countSymBRegion σ ρ).sum = 0 :=
            cntList_sum_eq_zero_of_all fun p hp => by obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp; rfl
          have hz : ∀ (vs : List SymVal) (k : Nat), (((vs.zipIdx k).map fun (v, i) => (i, LocalSlot.live v)).map fun p => p.2.countSymBRegion σ ρ).sum =
              (vs.map (SymVal.countSymBRegion σ ρ)).sum := fun vs k => by
            induction vs generalizing k with | nil => rfl | cons v vs ih =>
              simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]; exact congrArg (SymVal.countSymBRegion σ ρ v + ·) (ih (k + 1))
          have hb : (LocalSlot.live (.bot info.sig.output)).countSymBRegion σ ρ = 0 := by simp [LocalSlot.countSymBRegion, SymVal.countSymBRegion]
          rw [list_map_append_sum, list_map_append_sum, hd, Nat.zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hb, hz] at hs; exact hs
        have hB_an : (Ω.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum = 0 := by rw [han0]; rfl
        have hB_abs : (Ω.abs.map (RegionAbs.countProjBorrowRegion σ ρ)).sum =
            ((info.outlivesDagOrder.flatMap P_ext).map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum +
            ((info.outlivesDagOrder.flatMap A_ext).map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum +
            ((info.outlivesDagOrder.flatMap A_out).map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum := by
          rw [habs_eq]; exact buildDagAbsList_entries_sum info mainPairs pipePairs P_ext P_out A_ext A_out oh3 hP_ni (AbsProjEntry.countProjBorrowRegion σ ρ)
        have hB_P : ((info.outlivesDagOrder.flatMap P_ext).map (AbsProjEntry.countProjBorrowRegion σ ρ)).sum = 0 :=
          cntList_sum_eq_zero_of_all fun e he => by obtain ⟨r, _, hre⟩ := List.mem_flatMap.mp he; obtain ⟨_, _, rfl⟩ := eh4 r e hre; rfl
        have hL_abs : (Ω.abs.map (RegionAbs.countProjLoanRegion σ ρ)).sum =
            ((info.outlivesDagOrder.flatMap P_ext).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum +
            ((info.outlivesDagOrder.flatMap A_ext).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum +
            ((info.outlivesDagOrder.flatMap A_out).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum := by
          rw [habs_eq]; exact buildDagAbsList_entries_sum info mainPairs pipePairs P_ext P_out A_ext A_out oh3 hP_ni (AbsProjEntry.countProjLoanRegion σ ρ)
        have hL_Ae : ((info.outlivesDagOrder.flatMap A_ext).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum = 0 :=
          cntList_sum_eq_zero_of_all fun e he => by
            obtain ⟨r, _, hre⟩ := List.mem_flatMap.mp he; rcases eh3 r e hre with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
        have h1 := oh13 σ ρ hne; have h2 := eh12 σ ρ hne
        have hnotBoth : ¬ (1 ≤ ((info.outlivesDagOrder.flatMap A_out).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum ∧
            1 ≤ ((info.outlivesDagOrder.flatMap P_ext).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum + (extProjsOf info.outlivesDagOrder A_ext P_ext).count (σ, ρ)) := by
          rintro ⟨hp1, hp2⟩; obtain ⟨e1, he1, hc1⟩ := ProjCoverageWF.cntExists_pos_of_sum_pos hp1; obtain ⟨r1, _, he1'⟩ := List.mem_flatMap.mp he1
          have hsym_ext : AbsMapDag.containsSym A_ext σ ∨ AbsMapDag.containsSym P_ext σ := by
            by_cases hP1 : 1 ≤ ((info.outlivesDagOrder.flatMap P_ext).map (AbsProjEntry.countProjLoanRegion σ ρ)).sum
            · obtain ⟨e2, he2, hc2⟩ := ProjCoverageWF.cntExists_pos_of_sum_pos hP1; obtain ⟨r2, _, he2'⟩ := List.mem_flatMap.mp he2
              exact Or.inr ⟨r2, e2, he2', absEntry_containsSym_of_countProjLoanRegion_pos hc2⟩
            · obtain ⟨_, τ2, he2, _⟩ := extProjsOf_mem_spec (List.count_pos_iff.mp (by omega : 1 ≤ (extProjsOf info.outlivesDagOrder A_ext P_ext).count (σ, ρ)))
              exact Or.inl ⟨ρ, _, he2, by simp [AbsProjEntry.containsSym]⟩
          exact (hdisjSym σ hsym_ext).2.1 ⟨r1, e1, he1', absEntry_containsSym_of_countProjLoanRegion_pos hc1⟩
        dsimp only [projBorrowRegionCount, projLoanRegionCount]; rw [hB_loc, hB_an, hB_abs, hB_P, hL_abs, hL_Ae, hext_projs]; omega }
  exact ⟨hpartial, ⟨hshrBacked, hmutCons, hprojCov, fun ℓ hm => by rw [hext_shr]; exact eh9 ℓ (hext_mut ▸ hm)⟩⟩

/-- Core `PartialStateWF` + `CountingWF` bridge for `InitSymDag`. -/
theorem InitSymDag.stateWF {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {aliasFuel : Nat} {info : InferredSigSlots}
    {mainPairs pipePairs : List (RegionVar × AbsId)}
    {A_ext P_ext : RegionVar → List AbsProjEntry} {paramVals : List SymVal} {Ω₀ : SymState}
    (hinit : InitSymDag krate fd aliasFuel info mainPairs pipePairs A_ext P_ext paramVals Ω₀) :
    StateWF krate opaqueAdts (ExtSigEnv.ofInitEntries info A_ext P_ext) Ω₀ := by
  cases hinit
  rename_i A_out P_out extraLocals staticLoans hsig hdag hmain_keys hpipe_keys
    hall_ids_nd hext hextra hscope hstatic_nd hparams hdisjLoan hdisjSym
  have hregs_nd : info.outlivesDagOrder.Nodup := inferSigSlots?_outlivesDagOrder_nodup hsig
  obtain ⟨sig0, _, hinfo_eq⟩ := Option.map_eq_some_iff.mp hsig
  have hord : info.outlivesDagOrder = outlivesDagOrder info.sig := by rw [← hinfo_eq]; rfl
  have hdag' : isDagSig info.sig = true := by
    have h0 := hdag; rw [← hinfo_eq] at h0 ⊢; exact h0
  have hcov : ∀ r ∈ info.sig.inputs.flatMap SymTy.allRegions, r ≠ .erased → r ∈ info.outlivesDagOrder := fun r hr hne => by
    obtain ⟨t, ht, hrt⟩ := List.mem_flatMap.mp hr
    rw [hord]; exact outlivesDagOrder_complete_of_isDag hdag' r (dagWellScopedFor_inputs_activeRegions hscope t ht r hrt hne)
  obtain ⟨eh1, eh2, eh3, eh4, _, eh6, eh7, eh8, eh9, eh10, eh11, eh12⟩ :=
    initExternDagList_props krate info.outlivesDagOrder hregs_nd hext hcov
  obtain ⟨oh1, oh2, oh3, oh4, _, oh6, oh7, oh8, oh9, oh10, oh11, oh12, oh13⟩ :=
    projOutputDagList_props krate info.outlivesDagOrder hregs_nd hparams hcov
  have hP_ni : ∀ r, r ∉ info.sig.nestedInnerRegions → P_ext r = [] := fun r hnr => by
    cases hp : (P_ext r).isEmpty with
    | true => exact List.isEmpty_iff.mp hp
    | false =>
      exfalso; apply hnr
      obtain ⟨hne, hmem_all, t, ht, hcne⟩ := eh6 r hp
      obtain ⟨t₀, ht₀, hrt₀⟩ := List.mem_flatMap.mp hmem_all
      have hact := dagWellScopedFor_inputs_activeRegions hscope t₀ ht₀ r hrt₀ hne
      have hnonempty : (info.sig.outerRegionsOfInner r).isEmpty = false := by
        cases he : (info.sig.outerRegionsOfInner r).isEmpty with
        | false => rfl
        | true =>
          exfalso
          obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hcne
          have hm : x ∈ info.sig.outerRegionsOfInner r := by
            dsimp only [SymFunSig.outerRegionsOfInner]
            exact List.mem_eraseDups.mpr (List.mem_append_left _ (List.mem_flatMap.mpr ⟨t, ht, hx⟩))
          rw [List.isEmpty_iff.mp he] at hm; cases hm
      exact List.mem_filter.mpr ⟨hact, by simp [SymFunSig.isNestedInnerRegion, hne, hnonempty]⟩
  have hloc_spec := extractExtraBodyLocals?_spec hextra
  have hloc_perm := mkInitSymState_locals_perm (sig := info.sig) hparams.length_eq hloc_spec.1 hloc_spec.2
  have hstat_perm : ((staticLoans.foldl (fun (m : Std.ExtTreeMap LLBC.Loan SymTy compare) (ℓ, ty) => m.insert ℓ ty) ∅)).toList.Perm
      staticLoans := by
    simpa [cntExtTreeMap_empty_toList] using
      foldl_insert_perm (cmp := compare) staticLoans ∅ hstatic_nd (fun _ _ => by simp)
  have hext_mut : (ExtSigEnv.ofInitEntries info A_ext P_ext).mutLoans =
      info.outlivesDagOrder.flatMap fun r => (A_ext r).flatMap mutBorrowsInAbsEntry := by
    apply list_flatMap_eq_of_mem_local; intro r _; rw [List.filterMap_append]
    rw [List.filterMap_eq_nil_iff.mpr (fun e he => let ⟨_, _, h⟩ := eh4 r e he; h ▸ rfl), List.append_nil]
    have hA : ∀ es : List AbsProjEntry, (∀ e ∈ es, (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨ (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ σ ty, e = .projBorrows σ ty [r])) →
        (es.filterMap fun | .borrowMut ℓ _ => some ℓ | _ => none) = es.flatMap mutBorrowsInAbsEntry := fun es hes => by
      induction es with | nil => rfl | cons e es ih =>
        rw [List.filterMap_cons, List.flatMap_cons, ih (fun e' he' => hes e' (.tail _ he'))]
        rcases hes e (.head _) with ⟨ℓ, ty, rfl⟩ | ⟨ℓ, ty, rfl⟩ | ⟨σ, ty, rfl⟩ <;> simp [mutBorrowsInAbsEntry, mutBorrowsInVal_ignored]
    exact hA (A_ext r) (eh3 r)
  have hext_shr : (ExtSigEnv.ofInitEntries info A_ext P_ext).shrLoans =
      info.outlivesDagOrder.flatMap fun r => (A_ext r).flatMap shrBorrowsInAbsEntry := by
    apply list_flatMap_eq_of_mem_local; intro r _; rw [List.filterMap_append]
    rw [List.filterMap_eq_nil_iff.mpr (fun e he => let ⟨_, _, h⟩ := eh4 r e he; h ▸ rfl), List.append_nil]
    have hA : ∀ es : List AbsProjEntry, (∀ e ∈ es, (∃ ℓ ty, e = .borrowMut ℓ (.ignored ty)) ∨ (∃ ℓ ty, e = .borrowShr ℓ ty) ∨ (∃ σ ty, e = .projBorrows σ ty [r])) →
        (es.filterMap fun | .borrowShr ℓ _ => some ℓ | _ => none) = es.flatMap shrBorrowsInAbsEntry := fun es hes => by
      induction es with | nil => rfl | cons e es ih =>
        rw [List.filterMap_cons, List.flatMap_cons, ih (fun e' he' => hes e' (.tail _ he'))]
        rcases hes e (.head _) with ⟨ℓ, ty, rfl⟩ | ⟨ℓ, ty, rfl⟩ | ⟨σ, ty, rfl⟩ <;> simp [shrBorrowsInAbsEntry, shrBorrowsInVal_ignored]
    exact hA (A_ext r) (eh3 r)
  have hext_projs : (ExtSigEnv.ofInitEntries info A_ext P_ext).projs = extProjsOf info.outlivesDagOrder A_ext P_ext := by
    apply list_flatMap_eq_of_mem_local; intro r _; rw [List.filterMap_append]
    rw [List.filterMap_eq_nil_iff.mpr (fun e he => let ⟨_, _, h⟩ := eh4 r e he; h ▸ rfl), List.append_nil]
  exact initSymDag_stateWF_aux hord hdag' hregs_nd hmain_keys hpipe_keys hall_ids_nd hloc_perm rfl hstat_perm rfl
    hext_mut hext_shr hext_projs hP_ni hdisjLoan hdisjSym
    ⟨eh1, eh2, eh3, eh4, eh7, eh8, eh9, eh10, eh11, eh12⟩
    ⟨oh1, oh2, oh3, oh4, oh6, oh7, oh8, oh9, oh10, oh11, oh12, oh13⟩

theorem StateWF.of_mkInitSymResult? {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {aliasFuel : Nat} {res : InitSymResult}
    (h : mkInitSymResult? krate fd aliasFuel = some res) :
    StateWF krate opaqueAdts (ExtSigEnv.ofInitEntries res.info res.extEntries res.extEntriesPipe) res.state :=
  InitSymDag.stateWF (mkInitSymResult?_sound h)

theorem StateWF.of_mkInitSymState? {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {aliasFuel : Nat} {Ω₀ : SymState}
    (h : mkInitSymState? krate fd aliasFuel = some Ω₀) :
    ∃ ext : ExtSigEnv, StateWF krate opaqueAdts ext Ω₀ := by
  simp only [mkInitSymState?, Option.map_eq_some_iff] at h
  rcases h with ⟨res, hres, rfl⟩
  exact ⟨ExtSigEnv.ofInitEntries res.info res.extEntries res.extEntriesPipe, StateWF.of_mkInitSymResult? hres⟩

private theorem dropGlue_locals_flatMap_perm {α : Type} {ty : SymTy} {ℓ_self : LLBC.Loan} {v_init : SymVal}
    {Ω₀ : SymState} (hinit : InitSymDropGlue ty ℓ_self v_init Ω₀)
    (hdead : ∀ x, x ≠ 0 → x ≠ 1 → ∀ s, Ω₀.getLocal? x = some s → ∃ τ, s = .dead τ)
    (fl : LocalSlot → List α) (hdead0 : ∀ τ, fl (.dead τ) = []) (hbot0 : ∀ τ, fl (.live (.bot τ)) = []) :
    (Ω₀.locals.toList.flatMap fun p => fl p.2).Perm (fl (.live (.borrowMut ℓ_self v_init))) := by
  have hmem1 : (1, LocalSlot.live (.borrowMut ℓ_self v_init)) ∈ Ω₀.locals.toList :=
    (Ω₀.getLocal?_eq_some_iff_mem_toList 1 _).mp hinit.argPtrInit
  obtain ⟨pre, post, heq⟩ := List.append_of_mem hmem1
  have hmid : Ω₀.locals.toList.Perm ((1, LocalSlot.live (.borrowMut ℓ_self v_init)) :: (pre ++ post)) :=
    heq ▸ List.perm_middle
  have hpw := (hmid.pairwise_iff (fun h => h.symm)).mp (cntExtTreeMap_toList_pairwise_ne Ω₀.locals)
  have hrest_nil : ((pre ++ post).flatMap fun p => fl p.2) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro p hp
    have hne1 : p.1 ≠ 1 := fun he => (List.pairwise_cons.mp hpw).1 p hp he.symm
    have hmem_orig : p ∈ Ω₀.locals.toList := hmid.symm.subset (.tail _ hp)
    have hget := (Ω₀.getLocal?_eq_some_iff_mem_toList p.1 p.2).mpr hmem_orig
    by_cases h0 : p.1 = 0
    · rw [h0, hinit.retBot] at hget; injection hget with hs; rw [← hs]; exact hbot0 .unit
    · obtain ⟨τ, hτ⟩ := hdead p.1 h0 hne1 p.2 hget; rw [hτ]; exact hdead0 τ
  have hp := cntPerm_flatMap hmid (fun p : LocalId × LocalSlot => fl p.2)
  rw [List.flatMap_cons, hrest_nil, List.append_nil] at hp
  exact hp

/-- `StateWF` for arbitrary `InitSymDropGlue` entry states with clean `anons`/`staticLoans`/`abs`
    and a plain, symbol-linear target value `v_init`. -/
theorem StateWF.of_initSymDropGlue {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ty : SymTy} {ℓ_self : LLBC.Loan} {v_init : SymVal} {Ω₀ : SymState}
    (hinit : InitSymDropGlue ty ℓ_self v_init Ω₀)
    (hanons : Ω₀.anons = ∅) (hstat : Ω₀.staticLoans = ∅) (habs : Ω₀.abs = [])
    (hdead : ∀ x, x ≠ 0 → x ≠ 1 → ∀ s, Ω₀.getLocal? x = some s → ∃ τ, s = .dead τ)
    (hval : ValWF krate false v_init false)
    (hnoLB : v_init.hasLoans = false ∧ v_init.hasBorrows = false)
    (huniqSym : (symsInVal v_init).Nodup) :
    StateWF krate opaqueAdts { mutLoans := [ℓ_self] } Ω₀ := by
  have hml0 : mutLoansInVal v_init = [] := ((SymVal.hasLoans_false_iff v_init).mp hnoLB.1).1
  have hsl0 : shrLoansInVal v_init = [] := ((SymVal.hasLoans_false_iff v_init).mp hnoLB.1).2
  obtain ⟨hmb0, hsb0, hrb0, _⟩ := SymVal.hasBorrows_false_imp v_init hnoLB.2
  have hbot0 : ∀ {α : Type} (fl : LocalSlot → List α) (fv : SymVal → List α), (∀ ty, fl (.dead ty) = []) →
      (∀ ty, fl (.live (.bot ty)) = []) → (∀ v, fl (.live v) = fv v) →
      (Ω₀.locals.toList.flatMap fun p => fl p.2).Perm (fv (.borrowMut ℓ_self v_init)) := fun fl fv hd hb hl => by
    simpa [hl] using dropGlue_locals_flatMap_perm hinit hdead fl hd hb
  have hp_syms := hbot0 LocalSlot.syms symsInVal (fun _ => rfl) (fun _ => by simp [LocalSlot.syms, symsInVal, collectInVal.eq_def]) (fun _ => rfl)
  have hp_ml := hbot0 LocalSlot.mutLoans mutLoansInVal (fun _ => rfl) (fun _ => by simp [LocalSlot.mutLoans, mutLoansInVal, collectInVal.eq_def]) (fun _ => rfl)
  have hp_sl := hbot0 LocalSlot.shrLoans shrLoansInVal (fun _ => rfl) (fun _ => by simp [LocalSlot.shrLoans, shrLoansInVal, collectInVal.eq_def]) (fun _ => rfl)
  have hp_mb := hbot0 LocalSlot.mutBorrows mutBorrowsInVal (fun _ => rfl) (fun _ => by simp [LocalSlot.mutBorrows, mutBorrowsInVal, collectInVal.eq_def]) (fun _ => rfl)
  have hp_sb := hbot0 LocalSlot.shrBorrows shrBorrowsInVal (fun _ => rfl) (fun _ => by simp [LocalSlot.shrBorrows, shrBorrowsInVal, collectInVal.eq_def]) (fun _ => rfl)
  have hp_rb := hbot0 LocalSlot.resBorrows resBorrowsInVal (fun _ => rfl) (fun _ => by simp [LocalSlot.resBorrows, resBorrowsInVal, collectInVal.eq_def]) (fun _ => rfl)
  have hml_bm : mutLoansInVal (.borrowMut ℓ_self v_init) = [] := List.eq_nil_iff_forall_not_mem.mpr fun ℓ h => by
    rw [mem_mutLoansInVal_iff] at h; simp only [SymVal.containsLoanMut] at h
    have := (mem_mutLoansInVal_iff ℓ v_init).mpr h; rw [hml0] at this; cases this
  have hsl_bm : shrLoansInVal (.borrowMut ℓ_self v_init) = [] := List.eq_nil_iff_forall_not_mem.mpr fun ℓ h => by
    rw [mem_shrLoansInVal_iff] at h; simp only [SymVal.containsLoanShr] at h
    have := (mem_shrLoansInVal_iff ℓ v_init).mpr h; rw [hsl0] at this; cases this
  have hsb_bm : shrBorrowsInVal (.borrowMut ℓ_self v_init) = [] := by rw [shrBorrowsInVal_borrowMut, hsb0]
  have hrb_bm : resBorrowsInVal (.borrowMut ℓ_self v_init) = [] := List.eq_nil_iff_forall_not_mem.mpr fun ℓ h => by
    have hc : (SymVal.borrowMut ℓ_self v_init).containsBorrowRes ℓ = true := (mem_resBorrowsInVal_iff ℓ _).mp h
    simp only [SymVal.containsBorrowRes] at hc; have := (mem_resBorrowsInVal_iff ℓ v_init).mpr hc; rw [hrb0] at this; cases this
  have hmb_bm : mutBorrowsInVal (.borrowMut ℓ_self v_init) = [ℓ_self] := by rw [mutBorrowsInVal_borrowMut, hmb0]
  have han0 : Ω₀.anons.toList = [] := by rw [hanons, cntExtTreeMap_empty_toList]
  have hstat0 : Ω₀.staticLoans.toList = [] := by rw [hstat, cntExtTreeMap_empty_toList]
  have hmutLoans0 : Ω₀.allMutLoans = [] := by
    simp only [SymState.allMutLoans, han0, habs, List.flatMap_nil, List.append_nil]; exact List.Perm.eq_nil (by simpa [hml_bm] using hp_ml)
  have hshrLoans0 : Ω₀.allShrLoans = [] := by
    simp only [SymState.allShrLoans, han0, hstat0, habs, List.flatMap_nil, List.map_nil, List.append_nil]; exact List.Perm.eq_nil (by simpa [hsl_bm] using hp_sl)
  have hmutBors_perm : Ω₀.allMutBorrows.Perm [ℓ_self] := by
    simp only [SymState.allMutBorrows, han0, habs, List.flatMap_nil, List.append_nil]; simpa [hmb_bm] using hp_mb
  have hshrRes0 : Ω₀.allShrResBorrows = [] := by
    simp only [SymState.allShrResBorrows, han0, habs, List.flatMap_nil, List.append_nil]
    have hs : (Ω₀.locals.toList.flatMap fun p => p.2.shrBorrows) = [] := List.Perm.eq_nil (by simpa [hsb_bm] using hp_sb)
    have hr : (Ω₀.locals.toList.flatMap fun p => p.2.resBorrows) = [] := List.Perm.eq_nil (by simpa [hrb_bm] using hp_rb)
    rw [List.flatMap_eq_nil_iff]; intro p hp
    simp [List.flatMap_eq_nil_iff.mp hs p hp, List.flatMap_eq_nil_iff.mp hr p hp]
  have hpartial : PartialStateWF krate Ω₀ :=
    { localsWF := fun x s hx => by
        by_cases h0 : x = 0
        · subst h0; rw [hinit.retBot] at hx; injection hx with hs; rw [← hs]; simp [SlotWF]
        · by_cases h1 : x = 1
          · subst h1; rw [hinit.argPtrInit] at hx; injection hx with hs; rw [← hs]
            exact (ValWF.borrowMut_iff ℓ_self v_init).mpr (hval.mono (fun h => by cases h) (fun _ => rfl))
          · obtain ⟨τ, hτ⟩ := hdead x h0 h1 s hx; rw [hτ]; trivial
      anonsWF := fun _ _ hu => by simp [SymState.getAnon?, hanons] at hu
      absWF := fun _ hA => by rw [habs] at hA; cases hA
      allUniqueAbs := by simp [SymState.AllUniqueAbs, habs]
      parentsWF := SymState.ParentsWF.of_all_nil fun _ hA => by rw [habs] at hA; cases hA
      noMixedLoans := fun ℓ hshr => by exfalso; rw [← mem_allShrLoans_iff_containsLoanShr, hshrLoans0] at hshr; cases hshr
      staticLoansWF := fun ℓ _ hst => by simp [SymState.getStaticLoan?, hstat] at hst
      uniqueSym := (by
        simp only [SymState.UniqueSym, SymState.allValSyms, han0, habs, List.flatMap_nil, List.append_nil]
        exact hp_syms.nodup_iff.mpr (by simpa [symsInVal_borrowMut] using huniqSym))
      uniqueLoanDefs := by simp [SymState.UniqueLoanDefs, SymState.allLoanDefs, hmutLoans0, hshrLoans0]
      uniqueBorrowMut := (SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω₀).mpr (hmutBors_perm.nodup_iff.mpr (by simp)) }
  have hshrBacked : ShrBorrowsBacked [] Ω₀ :=
    { extShrNodup := .nil
      extShrDisjMut := fun _ h => (by cases h)
      extShrDisjShr := fun _ h => (by cases h)
      extShrInNonEndAbs := fun _ h => (by cases h)
      extShrNotOutside := fun _ h => (by cases h)
      backed := fun ℓ hb => (by exfalso; rw [← mem_allShrResBorrows_iff_containsBorrowShrRes, hshrRes0] at hb; cases hb) }
  have hmutCons : MutLoanConservation [ℓ_self] Ω₀ :=
    { extNodup := by simp
      extDisjMut := fun ℓ _ hm => (by rw [← mem_allMutLoans_iff_containsLoanMut, hmutLoans0] at hm; cases hm)
      extDisjShr := fun ℓ _ hs => (by rw [← mem_allShrLoans_iff_containsLoanShr, hshrLoans0] at hs; cases hs)
      countEq := fun ℓ => (by simp only [mutBorrowCount, mutLoanCount, hmutBors_perm.count_eq ℓ, hmutLoans0, List.count_nil, Nat.zero_add])
      loanCountLe := fun ℓ => (by simp only [mutLoanCount, hmutLoans0, List.count_nil, Nat.zero_add]; exact (nodup_iff_count_le_one [ℓ_self]).mp (by simp) ℓ) }
  have hprojCov : ProjCoverageWF [] Ω₀ :=
    { maskWF := fun _ hA => (by rw [habs] at hA; cases hA)
      extProjNodup := .nil
      extProjNoErased := fun _ h => (by cases h)
      extProjDisjLoan := fun _ h => (by cases h)
      extProjInNonEndAbs := fun _ h => (by cases h)
      conservation := fun σ ρ _ => by
        have hloc : (Ω₀.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum = 0 :=
          cntList_sum_eq_zero_of_all fun p hp => by
            have hget := (Ω₀.getLocal?_eq_some_iff_mem_toList p.1 p.2).mpr hp
            by_cases h0 : p.1 = 0
            · rw [h0, hinit.retBot] at hget; injection hget with hs; rw [← hs]; simp [LocalSlot.countSymBRegion, SymVal.countSymBRegion]
            · by_cases h1 : p.1 = 1
              · rw [h1, hinit.argPtrInit] at hget; injection hget with hs; rw [← hs]
                dsimp only [LocalSlot.countSymBRegion]; rw [symVal_countSymBRegion_borrowMut, SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hnoLB.2]
              · obtain ⟨τ, hτ⟩ := hdead p.1 h0 h1 p.2 hget; rw [hτ]; rfl
        simp [projBorrowRegionCount, projLoanRegionCount, hloc, han0, habs] }
  exact ⟨hpartial, ⟨hshrBacked, hmutCons, hprojCov, fun _ _ h => by cases h⟩⟩

/-- Canonical `drop_glue` entry `StateWF` for `(SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.borrowMut ℓ_self v_init))`. -/
theorem StateWF.initDropGlue {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ty : SymTy} {ℓ_self : LLBC.Loan} {v_init : SymVal}
    (hnonBot : v_init.hasNoBot = true) (hval : ValWF krate false v_init false)
    (hnoLB : v_init.hasLoans = false ∧ v_init.hasBorrows = false) (huniqSym : (symsInVal v_init).Nodup) :
    let Ω_init : SymState :=
      (SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1 (.live (.borrowMut ℓ_self v_init))
    StateWF krate opaqueAdts { mutLoans := [ℓ_self] } Ω_init := by
  intro Ω_init
  refine StateWF.of_initSymDropGlue (ty := ty)
    { initNonBot := hnonBot
      retBot := by dsimp only [Ω_init, SymState.getLocal?, SymState.setLocal]; rw [Std.ExtTreeMap.getElem?_insert]; split
                   · exact absurd (Std.LawfulEqCmp.eq_of_compare ‹_›) (by decide)
                   · rw [Std.ExtTreeMap.getElem?_insert]; simp
      argPtrInit := by dsimp only [Ω_init, SymState.getLocal?, SymState.setLocal]; rw [Std.ExtTreeMap.getElem?_insert]; simp }
    rfl rfl rfl (fun x h0 h1 s hs => by
      exfalso; simp only [Ω_init, SymState.getLocal?, SymState.setLocal, Std.ExtTreeMap.getElem?_insert,
        SymState.empty, Std.ExtTreeMap.getElem?_empty] at hs
      split at hs
      · exact h1 (Std.LawfulEqCmp.eq_of_compare ‹_›).symm
      · split at hs
        · exact h0 (Std.LawfulEqCmp.eq_of_compare ‹_›).symm
        · cases hs) hval hnoLB huniqSym

end InitSymAndDropGlueWF

/-! ## Section 4: Kernel-Checked Sanity Canaries -/

section SanityCanaries

private def initCanCrate : Crate :=
  { crateName := "init_wf_canary", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private def initCanFd : FunDecl :=
  let r0 : Region := .Var { depth := 0, id := 0, isFree := true }
  let tMut : MiniRust.LLBC.Reg.Ty := .Ref (.Scalar (.Integer (.Unsigned .U64))) .Mut r0
  { id := 0, itemMeta := { name := "id_mut", shortName := "id_mut" },
    generics := { numRegions := 1 }, signature := { inputs := [tMut], output := tMut },
    body := some { argCount := 1, locals := [{ index := 0, ty := tMut }, { index := 1, ty := tMut }],
                   body := { statements := [.Return] } } }

/-- Canary 1: `StateWF.of_mkInitSymResult?` on `&'0 mut u64 -> &'0 mut u64`. -/
private example : ∃ res, mkInitSymResult? initCanCrate initCanFd 64 = some res ∧
    StateWF initCanCrate [] (ExtSigEnv.ofInitEntries res.info res.extEntries res.extEntriesPipe) res.state := by
  obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp (by cbv : (mkInitSymResult? initCanCrate initCanFd 64).isSome = true)
  exact ⟨res, hres, StateWF.of_mkInitSymResult? hres⟩

/-- Canary 2: `StateWF.initDropGlue` on `u64` (`ℓ_self = 1`, `v_init = .sym 1 u64S`). -/
private example : StateWF initCanCrate [] { mutLoans := [1] }
    ((SymState.empty.setLocal 0 (.live (.bot .unit))).setLocal 1
      (.live (.borrowMut 1 (.sym 1 (.scalar (.Integer (.Unsigned .U64))))))) :=
  StateWF.initDropGlue (ty := .scalar (.Integer (.Unsigned .U64)))
    (by cbv) (ValWF.sym _ _) ⟨by cbv, by cbv⟩ (by simp [symsInVal_sym])

end SanityCanaries

end Aeneas.Sym
