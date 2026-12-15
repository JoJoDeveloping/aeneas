import Proofs.Aeneas.Sym.StateWF.ReorgWF
import Proofs.Aeneas.Sym.StateWF.StateRelWF
import Proofs.Aeneas.Sym.SemanticsITree

/-!
# Operational Symbolic Execution `StateWF` Preservation (`Aeneas.Sym.StateWF.SymEvalWF`)

Proves `StateWF krate opaqueAdts ext` preservation across `SemanticsITreeCore` and
`SemanticsITreeStmts` (`M26b`):

1. **Section 1 — Open-Values Conservation (`StateWFWithPending`)**:
   - Models pending in-flight operand/rvalue values as virtual anonymous slots
     (`pushPendingAnons Ω pending`), turning `Move`, `Ref`, `Unsize`, `Aggregate`, `Assign`,
     and `Call` into exact `PartialStateWF` + `CountingWF` conservation bijections.
2. **Section 2 — `EvalPlaceExpr`, `EvalOperand`, `EvalOperands`, & `EvalRval` Preservation**:
   - Unconditional `StateWF.evalPlaceExpr`, `StateWF.evalOperand_scalar`, `StateWF.evalOperand`,
     `StateWF.evalOperands`, and `StateWF.evalRval`.
3. **Section 3 — `ReorgWithEnv` & `StateRelWithEnv` `StateWF` Bridges**:
   - Direct bridges via `ReorgOneWithEnv.to_reorgOne` and `StateRelStepWithEnv.to_stepRel`.
4. **Section 4 — `CallSiteAbsMatch` & `SymEval` `StateWF` Preservation**:
   - `StateWF.callSiteAbsMatch` for callee DAG entry/exit abstractions and static loans,
     per-statement `StateWF.symEval_*` lemmas, and unified `StateWF.symEval_tight`.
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
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree)
open _root_.MiniRust.Iris (termE)

/-! ## Section 1: Open-Values Conservation (`StateWFWithPending`) -/

section PendingAnons

/-- Push a single pending in-flight `SymVal` into a fresh anonymous slot of `Ω`. -/
def pushPendingAnon (Ω : SymState) (v : SymVal) : SymState :=
  Ω.setAnon Ω.freshAnon v

/-- Push a list of pending in-flight `SymVal`s left-to-right into fresh anonymous slots of `Ω`. -/
def pushPendingAnons (Ω : SymState) (vs : List SymVal) : SymState :=
  vs.foldl pushPendingAnon Ω

/-- Open-values `StateWF` invariant treating in-flight `pending` values as virtual anon slots. -/
def StateWFWithPending (krate : Crate) (opaqueAdts : List TypeDeclId)
    (ext : ExtSigEnv) (Ω : SymState) (pending : List SymVal) : Prop :=
  StateWF krate opaqueAdts ext (pushPendingAnons Ω pending)

@[simp] theorem pushPendingAnons_nil (Ω : SymState) :
    pushPendingAnons Ω [] = Ω := rfl

@[simp] theorem pushPendingAnons_cons (Ω : SymState) (v : SymVal) (vs : List SymVal) :
    pushPendingAnons Ω (v :: vs) = pushPendingAnons (pushPendingAnon Ω v) vs := rfl

theorem pushPendingAnons_append (Ω : SymState) (vs₁ vs₂ : List SymVal) :
    pushPendingAnons Ω (vs₁ ++ vs₂) = pushPendingAnons (pushPendingAnons Ω vs₁) vs₂ :=
  List.foldl_append

theorem StateWFWithPending.nil_iff {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} :
    StateWFWithPending krate opaqueAdts ext Ω [] ↔ StateWF krate opaqueAdts ext Ω :=
  Iff.rfl

theorem listMaxNat_perm {xs ys : List Nat} (hp : xs.Perm ys) :
    listMaxNat xs = listMaxNat ys := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp [listMaxNat, ih]
  | swap x y l => simp [listMaxNat]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem staticLoans_count_eq_ite (Ω : SymState) (ℓ : LLBC.Loan) :
    (Ω.staticLoans.toList.map Prod.fst).count ℓ = if (Ω.getStaticLoan? ℓ).isSome then 1 else 0 := by
  have hnd : (Ω.staticLoans.toList.map Prod.fst).Nodup := by
    have hpw := cntExtTreeMap_toList_pairwise_ne Ω.staticLoans
    generalize Ω.staticLoans.toList = ps at hpw
    induction ps with | nil => exact .nil | cons p ps ih =>
      rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => let ⟨q, hq, heq⟩ := List.mem_map.mp hm; hpw.1 q hq heq.symm, ih hpw.2⟩
  cases hget : Ω.getStaticLoan? ℓ with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    apply List.count_eq_zero.mpr; intro hm
    obtain ⟨⟨ℓ', ty⟩, hmem, heq⟩ := List.mem_map.mp hm
    dsimp only at heq; subst heq
    have h1 := (Ω.getStaticLoan?_eq_some_iff_mem_toList ℓ' ty).mpr hmem
    rw [hget] at h1; cases h1
  | some ty =>
    simp only [Option.isSome_some, ↓reduceIte]
    have hmem : ℓ ∈ Ω.staticLoans.toList.map Prod.fst :=
      List.mem_map.mpr ⟨(ℓ, ty), (Ω.getStaticLoan?_eq_some_iff_mem_toList ℓ ty).mp hget, rfl⟩
    have hpos := List.count_pos_iff.mpr hmem
    have hle := (nodup_iff_count_le_one _).mp hnd ℓ
    omega

private theorem allLoanDefs_count_eq_mut_add_shr (Ω : SymState) (ℓ : LLBC.Loan) :
    Ω.allLoanDefs.count ℓ = Ω.allMutLoans.count ℓ + Ω.allShrLoans.count ℓ := by
  rw [SymState.count_allLoanDefs_eq, count_allMutLoans_eq, count_allShrLoans_eq, staticLoans_count_eq_ite]

section OccSimpHelpers

private theorem countSymBRegion_attach_sum (xs : List SymVal) (σ : SymId) (ρ : RegionVar) :
    (xs.attach.map (fun p : {f // f ∈ xs} => p.1.countSymBRegion σ ρ)).sum =
    (xs.map (SymVal.countSymBRegion σ ρ)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    exact congrArg (x.countSymBRegion σ ρ + ·) ih

theorem symVal_countSymBRegion_tuple (fs : List SymVal) (σ : SymId) (ρ : RegionVar) :
    (SymVal.tuple fs).countSymBRegion σ ρ = (fs.map (SymVal.countSymBRegion σ ρ)).sum := by
  rw [SymVal.countSymBRegion.eq_def]; exact countSymBRegion_attach_sum fs σ ρ

theorem symVal_countSymBRegion_variant (tid vid disc) (fs : List SymVal) (σ : SymId) (ρ : RegionVar) :
    (SymVal.variant tid vid disc fs).countSymBRegion σ ρ = (fs.map (SymVal.countSymBRegion σ ρ)).sum := by
  rw [SymVal.countSymBRegion.eq_def]; exact countSymBRegion_attach_sum fs σ ρ

theorem symVal_countSymBRegion_array (elemTy : SymTy) (es : List SymVal) (σ : SymId) (ρ : RegionVar) :
    (SymVal.array elemTy es).countSymBRegion σ ρ = (es.map (SymVal.countSymBRegion σ ρ)).sum := by
  rw [SymVal.countSymBRegion.eq_def]; exact countSymBRegion_attach_sum es σ ρ

theorem symVal_countSymBRegion_slice (elemTy : SymTy) (es : List SymVal) (σ : SymId) (ρ : RegionVar) :
    (SymVal.slice elemTy es).countSymBRegion σ ρ = (es.map (SymVal.countSymBRegion σ ρ)).sum := by
  rw [SymVal.countSymBRegion.eq_def]; exact countSymBRegion_attach_sum es σ ρ

theorem symVal_countSymBRegion_box (inner : SymVal) (σ : SymId) (ρ : RegionVar) :
    (SymVal.box inner).countSymBRegion σ ρ = inner.countSymBRegion σ ρ := by
  rw [SymVal.countSymBRegion.eq_def]

theorem symVal_countSymBRegion_borrowMut (ℓ : LLBC.Loan) (inner : SymVal) (σ : SymId) (ρ : RegionVar) :
    (SymVal.borrowMut ℓ inner).countSymBRegion σ ρ = inner.countSymBRegion σ ρ := by
  rw [SymVal.countSymBRegion.eq_def]

theorem symVal_countSymBRegion_loanShr (ℓ : LLBC.Loan) (snap : SymVal) (σ : SymId) (ρ : RegionVar) :
    (SymVal.loanShr ℓ snap).countSymBRegion σ ρ = snap.countSymBRegion σ ρ := by
  rw [SymVal.countSymBRegion.eq_def]

theorem symVal_countSymBRegion_leaf (v : SymVal)
    (hl : match v with
      | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _
      | .loanMut _ _ | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _ | .sym _ _ | .ignored _ => True
      | _ => False) (σ : SymId) (ρ : RegionVar) : v.countSymBRegion σ ρ = 0 := by
  cases v <;> first | contradiction | rw [SymVal.countSymBRegion.eq_def]

theorem mutLoansInVal_loanMut (ℓ : LLBC.Loan) (ty : SymTy) :
    mutLoansInVal (.loanMut ℓ ty) = [ℓ] := by rw [mutLoansInVal, collectInVal.eq_def]
theorem mutLoansInVal_loanShr (ℓ : LLBC.Loan) (snap : SymVal) :
    mutLoansInVal (.loanShr ℓ snap) = mutLoansInVal snap := by rw [mutLoansInVal, collectInVal_loanShr]; rfl
theorem mutLoansInVal_borrowMut (ℓ : LLBC.Loan) (v : SymVal) :
    mutLoansInVal (.borrowMut ℓ v) = mutLoansInVal v := by rw [mutLoansInVal, collectInVal_borrowMut]; rfl
theorem mutLoansInVal_leaf (v : SymVal)
    (hl : match v with
      | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _
      | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _ | .sym _ _ | .symB _ _ | .ignored _ => True
      | _ => False) : mutLoansInVal v = [] := by
  cases v <;> first | contradiction | rw [mutLoansInVal, collectInVal.eq_def]

theorem mutBorrowsInVal_loanShr (ℓ : LLBC.Loan) (snap : SymVal) :
    mutBorrowsInVal (.loanShr ℓ snap) = mutBorrowsInVal snap := by rw [mutBorrowsInVal, collectInVal_loanShr]; rfl
theorem mutBorrowsInVal_leaf (v : SymVal)
    (hl : match v with
      | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _ | .loanMut _ _
      | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _ | .sym _ _ | .symB _ _ | .ignored _ => True
      | _ => False) : mutBorrowsInVal v = [] := by
  cases v <;> first | contradiction | rw [mutBorrowsInVal, collectInVal.eq_def]

theorem shrLoansInVal_loanShr (ℓ : LLBC.Loan) (snap : SymVal) :
    shrLoansInVal (.loanShr ℓ snap) = ℓ :: shrLoansInVal snap := by rw [shrLoansInVal, collectInVal_loanShr]; rfl
theorem shrLoansInVal_borrowMut (ℓ : LLBC.Loan) (v : SymVal) :
    shrLoansInVal (.borrowMut ℓ v) = shrLoansInVal v := by rw [shrLoansInVal, collectInVal_borrowMut]; rfl
theorem shrLoansInVal_leaf (v : SymVal)
    (hl : match v with
      | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _ | .loanMut _ _
      | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _ | .sym _ _ | .symB _ _ | .ignored _ => True
      | _ => False) : shrLoansInVal v = [] := by
  cases v <;> first | contradiction | rw [shrLoansInVal, collectInVal.eq_def]

theorem shrBorrowsInVal_borrowShr (ℓ : LLBC.Loan) (ty : SymTy) :
    shrBorrowsInVal (.borrowShr ℓ ty) = [ℓ] := by rw [shrBorrowsInVal, collectInVal.eq_def]
theorem shrBorrowsInVal_loanShr (ℓ : LLBC.Loan) (snap : SymVal) :
    shrBorrowsInVal (.loanShr ℓ snap) = shrBorrowsInVal snap := by rw [shrBorrowsInVal, collectInVal_loanShr]; rfl
theorem shrBorrowsInVal_borrowMut (ℓ : LLBC.Loan) (v : SymVal) :
    shrBorrowsInVal (.borrowMut ℓ v) = shrBorrowsInVal v := by rw [shrBorrowsInVal, collectInVal_borrowMut]; rfl
theorem shrBorrowsInVal_leaf (v : SymVal)
    (hl : match v with
      | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _ | .loanMut _ _
      | .borrowRes _ _ | .borrowFake _ | .sym _ _ | .symB _ _ | .ignored _ => True
      | _ => False) : shrBorrowsInVal v = [] := by
  cases v <;> first | contradiction | rw [shrBorrowsInVal, collectInVal.eq_def]

theorem resBorrowsInVal_borrowRes (ℓ : LLBC.Loan) (ty : SymTy) :
    resBorrowsInVal (.borrowRes ℓ ty) = [ℓ] := by rw [resBorrowsInVal, collectInVal.eq_def]
theorem resBorrowsInVal_loanShr (ℓ : LLBC.Loan) (snap : SymVal) :
    resBorrowsInVal (.loanShr ℓ snap) = resBorrowsInVal snap := by rw [resBorrowsInVal, collectInVal_loanShr]; rfl
theorem resBorrowsInVal_borrowMut (ℓ : LLBC.Loan) (v : SymVal) :
    resBorrowsInVal (.borrowMut ℓ v) = resBorrowsInVal v := by rw [resBorrowsInVal, collectInVal_borrowMut]; rfl
theorem resBorrowsInVal_leaf (v : SymVal)
    (hl : match v with
      | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _ | .loanMut _ _
      | .borrowShr _ _ | .borrowFake _ | .sym _ _ | .symB _ _ | .ignored _ => True
      | _ => False) : resBorrowsInVal v = [] := by
  cases v <;> first | contradiction | rw [resBorrowsInVal, collectInVal.eq_def]

theorem symsInVal_sym (σ : SymId) (ty : SymTy) :
    symsInVal (.sym σ ty) = [σ] := by rw [symsInVal, collectInVal.eq_def]
theorem symsInVal_loanShr (ℓ : LLBC.Loan) (snap : SymVal) :
    symsInVal (.loanShr ℓ snap) = symsInVal snap := by rw [symsInVal, collectInVal_loanShr]; rfl
theorem symsInVal_borrowMut (ℓ : LLBC.Loan) (v : SymVal) :
    symsInVal (.borrowMut ℓ v) = symsInVal v := by rw [symsInVal, collectInVal_borrowMut]; rfl
theorem symsInVal_leaf (v : SymVal)
    (hl : match v with
      | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _ | .bot _ | .loanMut _ _
      | .borrowShr _ _ | .borrowRes _ _ | .borrowFake _ | .ignored _ => True
      | _ => False) : symsInVal v = [] := by
  cases v <;> first | contradiction | rw [symsInVal, collectInVal.eq_def]

end OccSimpHelpers

private theorem pushPendingAnon_getLocal? (Ω : SymState) (v : SymVal) (x : LocalId) :
    (pushPendingAnon Ω v).getLocal? x = Ω.getLocal? x := rfl

private theorem pushPendingAnon_getStaticLoan? (Ω : SymState) (v : SymVal) (ℓ : LLBC.Loan) :
    (pushPendingAnon Ω v).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := rfl

private theorem pushPendingAnon_abs (Ω : SymState) (v : SymVal) :
    (pushPendingAnon Ω v).abs = Ω.abs := rfl

private theorem pushPendingAnon_getAnon?_of_some {Ω : SymState} {v w : SymVal} {u : LLBC.Unnamed}
    (hu : Ω.getAnon? u = some w) : (pushPendingAnon Ω v).getAnon? u = some w := by
  have hfr := Ω.freshAnon_isFresh
  have hne : Ω.freshAnon ≠ u := fun he => by
    simp only [SymState.AnonFresh, he] at hfr; rw [hu] at hfr; cases hfr
  dsimp only [pushPendingAnon]
  rw [SymState.getAnon?_setAnon_ne Ω v hne, hu]

private theorem pushPendingAnon_read?_hole {Ω : SymState} {h : SymHole} {v w : SymVal}
    (hread : h.read? Ω = some v) : h.read? (pushPendingAnon Ω w) = some v := by
  cases h with
  | localHole x C =>
    simpa [SymHole.read?, pushPendingAnon_getLocal?] using hread
  | anonHole u C =>
    simp only [SymHole.read?] at hread ⊢
    cases hu : Ω.getAnon? u with
    | none => simp [hu] at hread
    | some vu =>
      simp only [hu] at hread
      rw [pushPendingAnon_getAnon?_of_some hu]
      exact hread

theorem pushPendingAnons_read?_hole {Ω : SymState} {h : SymHole} {v : SymVal}
    (hread : h.read? Ω = some v) :
    ∀ vs : List SymVal, h.read? (pushPendingAnons Ω vs) = some v := by
  intro vs
  induction vs generalizing Ω with
  | nil => exact hread
  | cons w rest ih => exact ih (pushPendingAnon_read?_hole hread)

theorem pushPendingAnons_locals (Ω : SymState) (vs : List SymVal) :
    (pushPendingAnons Ω vs).locals = Ω.locals := by
  induction vs generalizing Ω with
  | nil => rfl
  | cons w rest ih => exact (ih _).trans rfl

theorem pushPendingAnons_getLocal? (Ω : SymState) (vs : List SymVal) (x : LocalId) :
    (pushPendingAnons Ω vs).getLocal? x = Ω.getLocal? x := by
  simp [SymState.getLocal?, pushPendingAnons_locals]

theorem pushPendingAnons_getStaticLoan? (Ω : SymState) (vs : List SymVal) (ℓ : LLBC.Loan) :
    (pushPendingAnons Ω vs).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := by
  induction vs generalizing Ω with
  | nil => rfl
  | cons w rest ih => exact (ih _).trans (pushPendingAnon_getStaticLoan? Ω w ℓ)

theorem pushPendingAnons_staticLoans (Ω : SymState) (vs : List SymVal) :
    (pushPendingAnons Ω vs).staticLoans = Ω.staticLoans := by
  induction vs generalizing Ω with
  | nil => rfl
  | cons w rest ih => exact (ih _).trans rfl

theorem pushPendingAnons_abs (Ω : SymState) (vs : List SymVal) :
    (pushPendingAnons Ω vs).abs = Ω.abs := by
  induction vs generalizing Ω with
  | nil => rfl
  | cons w rest ih => exact (ih _).trans (pushPendingAnon_abs Ω w)

theorem pushPendingAnons_read?_target {Ω : SymState} {t : SymReadTarget} {v : SymVal}
    (ht : t.isHoleTarget = true) (hread : t.read? Ω = some v) (vs : List SymVal) :
    t.read? (pushPendingAnons Ω vs) = some v := by
  cases t with
  | symHole h => exact pushPendingAnons_read?_hole hread vs
  | absHole aid idx C =>
    simpa [SymReadTarget.read?, SymState.findAbs?, pushPendingAnons_abs] using hread
  | staticLoan _ _ _ | global _ _ => simp [SymReadTarget.isHoleTarget] at ht

theorem pushPendingAnons_containsLoanShr {Ω : SymState} {ℓ : LLBC.Loan}
    (h : Ω.containsLoanShr ℓ) (vs : List SymVal) :
    (pushPendingAnons Ω vs).containsLoanShr ℓ := by
  induction vs generalizing Ω with
  | nil => exact h
  | cons w rest ih =>
    apply ih
    rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | hst | ⟨A, hA, hAc⟩
    · exact Or.inl ⟨x, v, hx, hv⟩
    · exact Or.inr (Or.inl ⟨u, v, pushPendingAnon_getAnon?_of_some hu, hv⟩)
    · exact Or.inr (Or.inr (Or.inl hst))
    · exact Or.inr (Or.inr (Or.inr ⟨A, hA, hAc⟩))

theorem pushPendingAnons_count_anons (Ω : SymState) (vs : List SymVal)
    (fv : SymVal → List Nat) (a : Nat) :
    ((pushPendingAnons Ω vs).anons.toList.flatMap (fun p => fv p.2)).count a =
    (Ω.anons.toList.flatMap (fun p => fv p.2)).count a + (vs.flatMap fv).count a := by
  induction vs generalizing Ω with
  | nil => simp
  | cons v rest ih =>
    rw [pushPendingAnons_cons, ih (pushPendingAnon Ω v), List.flatMap_cons, List.count_append]
    have hfr := Ω.freshAnon_isFresh
    simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
    have hins := count_flatMap_extTreeMap_insert Ω.anons fv Ω.freshAnon v a
    simp only [pushPendingAnon, SymState.setAnon] at hins ⊢
    rw [hfr] at hins; dsimp only at hins; omega

theorem pushPendingAnons_sum_symB (Ω : SymState) (vs : List SymVal)
    (σ : SymId) (ρ : RegionVar) :
    ((pushPendingAnons Ω vs).anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum =
    (Ω.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum +
    (vs.map (SymVal.countSymBRegion σ ρ)).sum := by
  induction vs generalizing Ω with
  | nil => simp
  | cons v rest ih =>
    rw [pushPendingAnons_cons, ih (pushPendingAnon Ω v), List.map_cons, List.sum_cons]
    have hfr := Ω.freshAnon_isFresh
    simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
    have hins := cntSum_extTreeMap_insert Ω.anons (SymVal.countSymBRegion σ ρ) Ω.freshAnon v
    simp only [pushPendingAnon, SymState.setAnon] at hins ⊢
    rw [hfr] at hins; dsimp only at hins; omega

theorem pushPendingAnons_exists_anon_iff (Ω : SymState) (vs : List SymVal) (w : SymVal) :
    (∃ u, (pushPendingAnons Ω vs).getAnon? u = some w) ↔
    (∃ u, Ω.getAnon? u = some w) ∨ w ∈ vs := by
  induction vs generalizing Ω with
  | nil => simp
  | cons v rest ih =>
    rw [pushPendingAnons_cons, ih (pushPendingAnon Ω v), List.mem_cons]
    have hstep : (∃ u, (pushPendingAnon Ω v).getAnon? u = some w) ↔
        (∃ u, Ω.getAnon? u = some w) ∨ w = v := by
      constructor
      · rintro ⟨u, hu⟩
        by_cases heq : u = Ω.freshAnon
        · subst heq; simp only [pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
          exact Or.inr hu.symm
        · rw [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ (Ne.symm heq)] at hu
          exact Or.inl ⟨u, hu⟩
      · rintro (⟨u, hu⟩ | rfl)
        · exact ⟨u, pushPendingAnon_getAnon?_of_some hu⟩
        · exact ⟨Ω.freshAnon, by simp [pushPendingAnon, SymState.getAnon?_setAnon_self]⟩
    exact ⟨fun h => h.elim (fun h1 => (hstep.mp h1).elim Or.inl (fun r => Or.inr (Or.inl r)))
        (fun r => Or.inr (Or.inr r)),
      fun h => h.elim (fun h1 => Or.inl (hstep.mpr (Or.inl h1)))
        (fun h1 => h1.elim (fun r => Or.inl (hstep.mpr (Or.inr r))) Or.inr)⟩

theorem pushPendingAnons_exists_anon_P_iff (Ω : SymState) (vs : List SymVal) (P : SymVal → Bool) :
    (∃ u w, (pushPendingAnons Ω vs).getAnon? u = some w ∧ P w = true) ↔
    (∃ u w, Ω.getAnon? u = some w ∧ P w = true) ∨ (∃ w ∈ vs, P w = true) := by
  constructor
  · rintro ⟨u, w, hu, hPw⟩
    rcases (pushPendingAnons_exists_anon_iff Ω vs w).mp ⟨u, hu⟩ with ⟨u₀, hu₀⟩ | hw
    · exact Or.inl ⟨u₀, w, hu₀, hPw⟩
    · exact Or.inr ⟨w, hw, hPw⟩
  · rintro (⟨u, w, hu, hPw⟩ | ⟨w, hw, hPw⟩)
    · obtain ⟨u', hu'⟩ := (pushPendingAnons_exists_anon_iff Ω vs w).mpr (Or.inl ⟨u, hu⟩)
      exact ⟨u', w, hu', hPw⟩
    · obtain ⟨u', hu'⟩ := (pushPendingAnons_exists_anon_iff Ω vs w).mpr (Or.inr hw)
      exact ⟨u', w, hu', hPw⟩

private theorem unnamedTreeMap_insert_existing_keys_perm
    (m : Std.ExtTreeMap LLBC.Unnamed SymVal compare) {k : LLBC.Unnamed} {v₀ : SymVal}
    (hk : m[k]? = some v₀) (v₁ : SymVal) :
    ((m.insert k v₁).toList.map Prod.fst).Perm (m.toList.map Prod.fst) := by
  classical
  refine cntPerm_of_nodup_iff ?_ ?_ fun a => ?_
  · have hpw := cntExtTreeMap_toList_pairwise_ne (m.insert k v₁)
    generalize (m.insert k v₁).toList = ps at hpw
    induction ps with | nil => exact .nil | cons p ps ih =>
      rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => let ⟨q, hq, heq⟩ := List.mem_map.mp hm; hpw.1 q hq heq.symm, ih hpw.2⟩
  · have hpw := cntExtTreeMap_toList_pairwise_ne m
    generalize m.toList = ps at hpw
    induction ps with | nil => exact .nil | cons p ps ih =>
      rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => let ⟨q, hq, heq⟩ := List.mem_map.mp hm; hpw.1 q hq heq.symm, ih hpw.2⟩
  · simp only [List.mem_map]
    constructor
    · rintro ⟨⟨k', w⟩, hw, rfl⟩
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some] at hw
      by_cases heq : k = k'
      · subst heq; exact ⟨(k, v₀), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hk, rfl⟩
      · rw [Std.ExtTreeMap.getElem?_insert] at hw
        split at hw
        · rename_i hcmp; exact absurd (Std.LawfulEqCmp.eq_of_compare hcmp) heq
        · exact ⟨(k', w), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hw, rfl⟩
    · rintro ⟨⟨k', w⟩, hw, rfl⟩
      rw [Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some] at hw
      by_cases heq : k = k'
      · subst heq; exact ⟨(k, v₁), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr (by simp), rfl⟩
      · refine ⟨(k', w), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr ?_, rfl⟩
        simp [Std.ExtTreeMap.getElem?_insert, heq, hw]

private theorem symHole_write?_freshAnon_eq {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω') :
    Ω'.freshAnon = Ω.freshAnon := by
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread
    cases hx : Ω.getLocal? x <;> simp only [hx] at hread <;> try contradiction
    rename_i s; cases s <;> simp only at hread <;> try contradiction
    simp only [SymHole.write?, hx] at hwrite
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    simp only [SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hwrite
    subst hwrite; rfl
  | anonHole u C =>
    simp only [SymHole.read?] at hread
    cases hu : Ω.getAnon? u <;> simp only [hu] at hread <;> try contradiction
    simp only [SymHole.write?, hu] at hwrite
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    simp only [SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hwrite
    subst hwrite
    simp only [SymState.freshAnon, SymState.allAnonIds, SymState.setAnon]
    congr 1; exact listMaxNat_perm (unnamedTreeMap_insert_existing_keys_perm Ω.anons hu _)

private theorem pushPendingAnon_write?_hole_comm {Ω Ω' : SymState} {h : SymHole}
    {v_old w v_pend : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω') :
    h.write? (pushPendingAnon Ω v_pend) w = some (pushPendingAnon Ω' v_pend) := by
  have hfresh_eq : Ω'.freshAnon = Ω.freshAnon := symHole_write?_freshAnon_eq hread hwrite
  rw [pushPendingAnon, pushPendingAnon, hfresh_eq]
  cases h with
  | localHole x C =>
    simp only [SymHole.read?] at hread
    cases hx : Ω.getLocal? x <;> simp only [hx] at hread <;> try contradiction
    rename_i s; cases s <;> simp only at hread <;> try contradiction
    simp only [SymHole.write?, hx] at hwrite ⊢
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    simp only [SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hwrite
    subst hwrite
    simp only [SymState.getLocal?] at hx ⊢
    simp [hx, SymValCtx.extract?_plug, SymState.setLocal, SymState.setAnon]
  | anonHole u C =>
    simp only [SymHole.read?] at hread
    cases hu : Ω.getAnon? u <;> simp only [hu] at hread <;> try contradiction
    have hfr := Ω.freshAnon_isFresh
    have hne : Ω.freshAnon ≠ u := fun he => by
      simp only [SymState.AnonFresh, he] at hfr; rw [hu] at hfr; cases hfr
    have hu_p : (Ω.setAnon Ω.freshAnon v_pend).getAnon? u = Ω.getAnon? u :=
      SymState.getAnon?_setAnon_ne Ω v_pend hne
    rw [hu] at hu_p
    simp only [SymHole.write?, hu, hu_p] at hwrite ⊢
    rw [SymValCtx.extract?_eq_some_iff] at hread; subst hread
    simp only [SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte, Option.some.injEq] at hwrite
    subst hwrite
    simp only [SymValCtx.extract?_plug, Option.isSome_some, ↓reduceIte, Option.some.injEq]
    refine SymState.ext rfl ?_ rfl rfl
    apply Std.ExtTreeMap.ext_getElem?; intro k
    change ((Ω.setAnon Ω.freshAnon v_pend).setAnon u (C.plug w)).getAnon? k =
      ((Ω.setAnon u (C.plug w)).setAnon Ω.freshAnon v_pend).getAnon? k
    by_cases hku : u = k
    · subst hku; rw [SymState.getAnon?_setAnon_self, SymState.getAnon?_setAnon_ne _ _ hne, SymState.getAnon?_setAnon_self]
    · by_cases hkf : Ω.freshAnon = k
      · subst hkf; rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm hne), SymState.getAnon?_setAnon_self, SymState.getAnon?_setAnon_self]
      · rw [SymState.getAnon?_setAnon_ne _ _ hku, SymState.getAnon?_setAnon_ne _ _ hkf,
          SymState.getAnon?_setAnon_ne _ _ hkf, SymState.getAnon?_setAnon_ne _ _ hku]

theorem pushPendingAnons_write?_hole_comm {Ω Ω' : SymState} {h : SymHole} {v_old w : SymVal}
    (hread : h.read? Ω = some v_old) (hwrite : h.write? Ω w = some Ω') :
    ∀ vs : List SymVal,
      h.write? (pushPendingAnons Ω vs) w = some (pushPendingAnons Ω' vs) := by
  intro vs
  induction vs generalizing Ω Ω' with
  | nil => exact hwrite
  | cons v_p rest ih =>
    exact ih (pushPendingAnon_read?_hole hread) (pushPendingAnon_write?_hole_comm hread hwrite)

private theorem partialStateWF_moveToAnon_uncond {krate : Crate} {Ω Ω₁ : SymState}
    {h : SymHole} {v : SymVal} {u : LLBC.Unnamed} {ty : SymTy}
    (hwf : PartialStateWF krate Ω) (hread : h.read? Ω = some v)
    (hfresh : Ω.AnonFresh u) (hwrite : h.write? Ω (.bot ty) = some Ω₁) :
    PartialStateWF krate (Ω₁.setAnon u v) := by
  have hrc := cntWrite?_root_replace hread hwrite
  have habs₁ := SymHole.write?_abs_eq hwrite
  have hstat₁ := SymHole.write?_staticLoans_eq hwrite
  have hvWF := PartialStateWF_read?_hole hwf hread
  have hΩ₁WF : PartialStateWF krate Ω₁ := PartialStateWF_write?_hole hwf hread hwrite (ValWF.bot ty) (Or.inr rfl)
    (fun _ => Or.inl (by simp [srelWF_symsInVal_bot]))
    (fun _ => Or.inl (by simp [srelWF_mutLoansInVal_bot]))
    (fun _ => Or.inl (by simp [srelWF_shrLoansInVal_bot]))
    (fun _ => Or.inl (by simp [srelWF_mutBorrowsInVal_bot]))
    (fun _ hc => by simp [SymVal.containsLoanShr] at hc)
    (fun _ hc => by simp [SymVal.containsLoanMut, SymVal.containsBorrowMut] at hc)
    (fun _ hc => by simp [SymVal.containsBorrowRes] at hc)
  have han₁ : Ω₁.anons[u]? = none := by
    simp only [SymState.AnonFresh, SymState.getAnon?] at hfresh
    rcases hrc with ⟨_, _, _, _, _, rfl⟩ | ⟨u', _, _, hu', _, rfl⟩
    · exact hfresh
    · have hne : u ≠ u' := fun he => by subst he; simp only [SymState.getAnon?] at hu'; rw [hu'] at hfresh; cases hfresh
      change (Ω.anons.insert u' _)[u]? = none; rw [Std.ExtTreeMap.getElem?_insert]
      split; exact absurd (Std.LawfulEqCmp.eq_of_compare ‹_›).symm hne; exact hfresh
  have hbal_eq : ∀ (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat),
      (∀ w, fs (.live w) = fv w) → fv (.bot ty) = [] →
      (∀ (C : SymValCtx) (w : SymVal), (fv (C.plug w)).count a + (fv v).count a = (fv (C.plug v)).count a + (fv w).count a) →
      ((Ω₁.setAnon u v).locals.toList.flatMap (fun p => fs p.2)).count a +
        ((Ω₁.setAnon u v).anons.toList.flatMap (fun p => fv p.2)).count a =
      (Ω.locals.toList.flatMap (fun p => fs p.2)).count a +
        (Ω.anons.toList.flatMap (fun p => fv p.2)).count a := fun fs fv a hl hb hp => by
    have hbal := cntWrite?_hole_count_bal hread hwrite fs fv a hl hp
    have hinsA := count_flatMap_extTreeMap_insert Ω₁.anons fv u v a
    rw [han₁] at hinsA; dsimp only at hinsA; rw [hb, List.count_nil] at hbal; simp only [SymState.setAnon]; omega
  have hsub_env : ∀ (P : SymVal → Bool) (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat),
      (∀ w, a ∈ fv w ↔ P w = true) → (∀ ty₀, fs (.dead ty₀) = []) → (∀ w, fs (.live w) = fv w) →
      fv (.bot ty) = [] →
      (∀ (C : SymValCtx) (w : SymVal), (fv (C.plug w)).count a + (fv v).count a = (fv (C.plug v)).count a + (fv w).count a) →
      ((∃ x w, (Ω₁.setAnon u v).getLocal? x = some (.live w) ∧ P w = true) ∨
       (∃ u' w, (Ω₁.setAnon u v).getAnon? u' = some w ∧ P w = true)) →
      ((∃ x w, Ω.getLocal? x = some (.live w) ∧ P w = true) ∨
       (∃ u' w, Ω.getAnon? u' = some w ∧ P w = true)) := by
    intro P fs fv a hiff hdead hlive hbot hplug hr
    have hpos : 1 ≤ ((Ω₁.setAnon u v).locals.toList.flatMap (fun p => fs p.2)).count a +
        ((Ω₁.setAnon u v).anons.toList.flatMap (fun p => fv p.2)).count a := by
      rcases hr with ⟨x, w, hx, hc⟩ | ⟨u', w, hu', hc⟩
      · have hm : a ∈ ((Ω₁.setAnon u v).locals.toList.flatMap (fun p => fs p.2)) :=
          List.mem_flatMap.mpr ⟨(x, .live w), ((Ω₁.setAnon u v).getLocal?_eq_some_iff_mem_toList x (.live w)).mp hx,
            by rw [hlive]; exact (hiff w).mpr hc⟩
        have := List.count_pos_iff.mpr hm; omega
      · have hm : a ∈ ((Ω₁.setAnon u v).anons.toList.flatMap (fun p => fv p.2)) :=
          List.mem_flatMap.mpr ⟨(u', w), ((Ω₁.setAnon u v).getAnon?_eq_some_iff_mem_toList u' w).mp hu',
            (hiff w).mpr hc⟩
        have := List.count_pos_iff.mpr hm; omega
    rw [hbal_eq fs fv a hlive hbot hplug] at hpos
    by_cases h1 : 1 ≤ (Ω.locals.toList.flatMap (fun p => fs p.2)).count a
    · obtain ⟨⟨x, s⟩, hm, ha⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h1)
      cases s with
      | dead ty₀ => rw [hdead ty₀] at ha; cases ha
      | live w => rw [hlive] at ha; exact Or.inl ⟨x, w, (Ω.getLocal?_eq_some_iff_mem_toList x (.live w)).mpr hm, (hiff w).mp ha⟩
    · have h2 : 1 ≤ (Ω.anons.toList.flatMap (fun p => fv p.2)).count a := by omega
      obtain ⟨⟨u', w⟩, hm, ha⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h2)
      exact Or.inr ⟨u', w, (Ω.getAnon?_eq_some_iff_mem_toList u' w).mpr hm, (hiff w).mp ha⟩
  have hnoMix' : (Ω₁.setAnon u v).NoMixedLoans :=
    srelWF_noMixedLoans_of_sub hwf.noMixedLoans
      (fun ℓ hr => hr.elim (fun h1 => (hsub_env _ LocalSlot.shrLoans shrLoansInVal ℓ
          (mem_shrLoansInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [shrLoansInVal, collectInVal.eq_def])
          (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v ℓ; omega)
          (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl))
        (fun h2 => h2.elim (fun h2' => (hsub_env _ LocalSlot.shrLoans shrLoansInVal ℓ
            (mem_shrLoansInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [shrLoansInVal, collectInVal.eq_def])
            (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v ℓ; omega)
            (Or.inr h2')).elim Or.inl (Or.inr ∘ Or.inl))
          (fun h3 => h3.elim (fun h3' => Or.inr (Or.inr (Or.inl (by
              have hst_anon : (Ω₁.setAnon u v).staticLoans = Ω₁.staticLoans := rfl
              rw [SymState.getStaticLoan?, hst_anon, hstat₁] at h3'; exact h3'))))
            (fun h4 => Or.inr (Or.inr (Or.inr (by simpa [SymState.setAnon_abs, habs₁] using h4)))))))
      (fun ℓ hr => hr.elim (fun h1 => (hsub_env _ LocalSlot.mutLoans mutLoansInVal ℓ
          (mem_mutLoansInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [mutLoansInVal, collectInVal.eq_def])
          (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v ℓ; omega)
          (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl))
        (fun h2 => h2.elim (fun h2' => (hsub_env _ LocalSlot.mutLoans mutLoansInVal ℓ
            (mem_mutLoansInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [mutLoansInVal, collectInVal.eq_def])
            (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v ℓ; omega)
            (Or.inr h2')).elim Or.inl (Or.inr ∘ Or.inl))
          (fun h3 => Or.inr (Or.inr (by simpa [SymState.setAnon_abs, habs₁] using h3)))))
      (fun ℓ hr => hr.elim (fun h1 => (hsub_env _ LocalSlot.mutBorrows mutBorrowsInVal ℓ
          (mem_mutBorrowsInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [mutBorrowsInVal, collectInVal.eq_def])
          (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v ℓ; omega)
          (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl))
        (fun h2 => h2.elim (fun h2' => (hsub_env _ LocalSlot.mutBorrows mutBorrowsInVal ℓ
            (mem_mutBorrowsInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [mutBorrowsInVal, collectInVal.eq_def])
            (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v ℓ; omega)
            (Or.inr h2')).elim Or.inl (Or.inr ∘ Or.inl))
          (fun h3 => Or.inr (Or.inr (by simpa [SymState.setAnon_abs, habs₁] using h3)))))
  exact
    { localsWF := hΩ₁WF.localsWF
      anonsWF := fun u' w hu' => by
        by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact hvWF
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact hΩ₁WF.anonsWF u' w hu'
      absWF := by simpa [SymState.setAnon_abs, habs₁] using hwf.absWF
      allUniqueAbs := hΩ₁WF.allUniqueAbs
      parentsWF := hΩ₁WF.parentsWF.of_abs_eq rfl
      noMixedLoans := hnoMix'
      staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun _ => False) hwf.staticLoansWF hnoMix'
        (fun ℓ => by change (Ω₁.setAnon u v).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ; simp only [SymState.getStaticLoan?, SymState.setAnon]; rw [hstat₁])
        (fun ℓ hr => Or.inl (hsub_env _ LocalSlot.resBorrows resBorrowsInVal ℓ
          (mem_resBorrowsInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) (by simp [resBorrowsInVal, collectInVal.eq_def])
          (fun C w => by have h1 := count_resBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C v ℓ; omega)
          hr))
        (fun _ _ _ hf => hf)
      uniqueSym := srelWF_uniqueSym_of_le hwf.uniqueSym fun σ => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have hb := hbal_eq LocalSlot.syms symsInVal σ (fun _ => rfl) (by simp [symsInVal, collectInVal.eq_def])
          (fun C w => by have h1 := count_symsInVal_plug C w σ; have h2 := count_symsInVal_plug C v σ; omega)
        have hab : (Ω₁.setAnon u v).absCountValSym σ = Ω.absCountValSym σ := by
          simp [SymState.absCountValSym, habs₁]
        rw [hab, hb]
      uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hwf.uniqueLoanDefs fun ℓ => by
        rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
        have hbM := hbal_eq LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl) (by simp [mutLoansInVal, collectInVal.eq_def])
          (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v ℓ; omega)
        have hbS := hbal_eq LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl) (by simp [shrLoansInVal, collectInVal.eq_def])
          (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v ℓ; omega)
        have hab : (Ω₁.setAnon u v).abs = Ω.abs := habs₁
        have hst : (Ω₁.setAnon u v).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ := by
          simp only [SymState.getStaticLoan?, SymState.setAnon]; rw [hstat₁]
        rw [hab, hst]; omega
      uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hwf.uniqueBorrowMut fun ℓ => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have hb := hbal_eq LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl) (by simp [mutBorrowsInVal, collectInVal.eq_def])
          (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v ℓ; omega)
        have hab : (Ω₁.setAnon u v).abs = Ω.abs := habs₁
        rw [hab]; omega }

/-- Moving `v` out of hole `h` in `Ω` (writing `.bot τ` to `h`) into `pending` preserves `StateWFWithPending`. -/
theorem StateWFWithPending.hole_move_out {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {pending : List SymVal}
    {h : SymHole} {v : SymVal} {τ : SymTy}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hread : h.read? Ω = some v) (hwrite : h.write? Ω (.bot τ) = some Ω') :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ [v]) := by
  rw [StateWFWithPending, pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon]
  have hrp := pushPendingAnons_read?_hole hread pending
  have hwp := pushPendingAnons_write?_hole_comm hread hwrite pending
  have hfeq : (pushPendingAnons Ω' pending).freshAnon = (pushPendingAnons Ω pending).freshAnon :=
    symHole_write?_freshAnon_eq hrp hwp
  have hfr_pre : (pushPendingAnons Ω pending).AnonFresh (pushPendingAnons Ω' pending).freshAnon := by
    rw [hfeq]; exact (pushPendingAnons Ω pending).freshAnon_isFresh
  exact ⟨partialStateWF_moveToAnon_uncond hwf.partialWF hrp hfr_pre hwp,
    hwf.countingWF.moveToAnon hrp hfr_pre hwp⟩

private theorem hasMutOrResBorrows_false_imp (v : SymVal) (h : v.hasMutOrResBorrows = false) :
    mutBorrowsInVal v = [] ∧ resBorrowsInVal v = [] := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [mutBorrowsInVal, resBorrowsInVal, collectInVal]
  | borrowMut _ _ | borrowRes _ _ => simp [SymVal.hasMutOrResBorrows] at h
  | loanShr _ _ ih =>
    obtain ⟨h1, h2⟩ := ih (by simpa [SymVal.hasMutOrResBorrows] using h)
    simp [mutBorrowsInVal, resBorrowsInVal, collectInVal_loanShr, h1, h2]
  | box _ ih =>
    obtain ⟨h1, h2⟩ := ih (by simpa [SymVal.hasMutOrResBorrows] using h)
    simp [mutBorrowsInVal, resBorrowsInVal, collectInVal_box, h1, h2]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    have hm : ∀ f ∈ fs, mutBorrowsInVal f = [] ∧ resBorrowsInVal f = [] := fun f hf => ih f hf (h ⟨f, hf⟩)
    refine ⟨?_, ?_⟩
    · first | rw [mutBorrowsInVal, collectInVal_tuple] | rw [mutBorrowsInVal, collectInVal_variant]
            | rw [mutBorrowsInVal, collectInVal_array] | rw [mutBorrowsInVal, collectInVal_slice]
      exact List.flatMap_eq_nil_iff.mpr fun f hf => (hm f hf).1
    · first | rw [resBorrowsInVal, collectInVal_tuple] | rw [resBorrowsInVal, collectInVal_variant]
            | rw [resBorrowsInVal, collectInVal_array] | rw [resBorrowsInVal, collectInVal_slice]
      exact List.flatMap_eq_nil_iff.mpr fun f hf => (hm f hf).2

/-- Insert a fresh copyable / borrow-only `v` into a fresh anon slot of `Ω`, preserving `StateWF`. -/
theorem StateWF.setAnon_fresh_copy {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {u : LLBC.Unnamed} {v : SymVal}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hfresh : Ω.AnonFresh u)
    (hvWF : ValWF krate false v)
    (hnoLoans : v.hasLoans = false)
    (hnoMut : v.hasMutOrResBorrows = false)
    (hnoSymB : ∀ σ ρ, v.countSymBRegion σ ρ = 0)
    (hsymsNodup : (symsInVal v).Nodup)
    (hsymsFresh : ∀ σ ∈ symsInVal v, ¬ Ω.containsValSym σ)
    (hshrBacked : ∀ ℓ ∈ shrBorrowsInVal v, Ω.containsLoanShr ℓ ∧ ℓ ∉ ext.shrLoans) :
    StateWF krate opaqueAdts ext (Ω.setAnon u v) := by
  have hl := (SymVal.hasLoans_false_iff v).mp hnoLoans
  have hmb_rb := hasMutOrResBorrows_false_imp v hnoMut
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfresh
  have han_count : ∀ (fv : SymVal → List Nat) (a : Nat),
      ((Ω.setAnon u v).anons.toList.flatMap (fun p => fv p.2)).count a =
      (Ω.anons.toList.flatMap (fun p => fv p.2)).count a + (fv v).count a := fun fv a => by
    have hins := count_flatMap_extTreeMap_insert Ω.anons fv u v a
    simp only [SymState.setAnon]; rw [hfresh] at hins; dsimp only at hins; omega
  have hnoMix' : (Ω.setAnon u v).NoMixedLoans := by
    refine fun ℓ hs => ?_
    have hΩs : Ω.containsLoanShr ℓ := by
      rcases hs with h1 | ⟨u', v', hu', hc'⟩ | h3 | h4
      · exact Or.inl h1
      · by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          exfalso; have hm := (mem_shrLoansInVal_iff ℓ v).mpr hc'; rw [hl.2] at hm; cases hm
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inr (Or.inl ⟨u', v', hu', hc'⟩)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    have hnm := hwf.partialWF.noMixedLoans ℓ hΩs
    refine ⟨fun hm => hnm.1 ?_, fun hb => hnm.2 ?_⟩
    · rcases hm with h1 | ⟨u', v', hu', hc'⟩ | h3
      · exact Or.inl h1
      · by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          exfalso; have hm' := (mem_mutLoansInVal_iff ℓ v).mpr hc'; rw [hl.1] at hm'; cases hm'
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inr (Or.inl ⟨u', v', hu', hc'⟩)
      · exact Or.inr (Or.inr h3)
    · rcases hb with h1 | ⟨u', v', hu', hc'⟩ | h3
      · exact Or.inl h1
      · by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          exfalso; have hm' := (mem_mutBorrowsInVal_iff ℓ v).mpr hc'; rw [hmb_rb.1] at hm'; cases hm'
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inr (Or.inl ⟨u', v', hu', hc'⟩)
      · exact Or.inr (Or.inr h3)
  have hpWF : PartialStateWF krate (Ω.setAnon u v) :=
    { localsWF := hwf.partialWF.localsWF
      anonsWF := fun u' w hu' => by
        by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact hvWF
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact hwf.partialWF.anonsWF u' w hu'
      absWF := hwf.partialWF.absWF
      allUniqueAbs := hwf.partialWF.allUniqueAbs
      parentsWF := hwf.partialWF.parentsWF.of_abs_eq rfl
      noMixedLoans := hnoMix'
      staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun _ => False) hwf.partialWF.staticLoansWF hnoMix'
        (fun _ => rfl) (fun ℓ hr => Or.inl (hr.elim Or.inl fun ⟨u', w, hu', hc'⟩ => Or.inr (by
          by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
            exfalso; have hm := (mem_resBorrowsInVal_iff ℓ v).mpr hc'; rw [hmb_rb.2] at hm; cases hm
          · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact ⟨u', w, hu', hc'⟩)))
        (fun _ _ _ hf => hf)
      uniqueSym := by
        rw [SymState.UniqueSym, nodup_iff_count_le_one]
        intro σ
        rw [SymState.count_allValSyms_eq, han_count symsInVal σ]
        have huni := (nodup_iff_count_le_one _).mp hwf.partialWF.uniqueSym σ
        rw [SymState.count_allValSyms_eq] at huni
        have hloc : (Ω.setAnon u v).locals = Ω.locals := rfl
        have habs : (Ω.setAnon u v).absCountValSym σ = Ω.absCountValSym σ := rfl
        rw [hloc, habs]
        by_cases hm : σ ∈ symsInVal v
        · have hz := srelWF_allValSyms_count_zero_of_not_containsValSym (hsymsFresh σ hm)
          rw [SymState.count_allValSyms_eq] at hz
          have hc1 := (nodup_iff_count_le_one _).mp hsymsNodup σ
          omega
        · have hc0 := List.count_eq_zero.mpr hm; omega
      uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hwf.partialWF.uniqueLoanDefs fun ℓ => by
        rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq,
          han_count mutLoansInVal ℓ, han_count shrLoansInVal ℓ, hl.1, hl.2]
        exact Nat.le_refl _
      uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hwf.partialWF.uniqueBorrowMut fun ℓ => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq,
          han_count mutBorrowsInVal ℓ, hmb_rb.1]
        exact Nat.le_refl _ }
  have hcWF : CountingWF ext (Ω.setAnon u v) :=
    cntCountingWF_of_counts_abs_eq hwf.countingWF rfl
      (fun ℓ => by rw [count_allMutLoans_eq, count_allMutLoans_eq, han_count mutLoansInVal ℓ, hl.1]; rfl)
      (fun ℓ => by rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, han_count mutBorrowsInVal ℓ, hmb_rb.1]; rfl)
      (fun ℓ => by rw [count_allShrLoans_eq, count_allShrLoans_eq, han_count shrLoansInVal ℓ, hl.2]; rfl)
      (fun ℓ hpos => by
        have hSL_eq : (Ω.setAnon u v).allShrLoans.count ℓ = Ω.allShrLoans.count ℓ := by
          rw [count_allShrLoans_eq, count_allShrLoans_eq, han_count shrLoansInVal ℓ, hl.2]; rfl
        rw [hSL_eq]
        rw [count_allShrResBorrows_eq, han_count (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ] at hpos
        by_cases hm : ℓ ∈ shrBorrowsInVal v
        · have hcon := (hshrBacked ℓ hm).1
          have hc1 := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω ℓ).mpr hcon)
          omega
        · have hc0 : (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ = 0 := by
            simp only [List.count_append, List.count_eq_zero.mpr hm, hmb_rb.2, List.count_nil]
          have hposΩ : 1 ≤ Ω.allShrResBorrows.count ℓ := by
            rw [count_allShrResBorrows_eq]; simp only [SymState.setAnon] at hpos; omega
          exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hwf.countingWF.shrBacked.backed ℓ hposΩ)
      (fun ℓ hl_ext => (cntLocalShrResCount_eq_zero_iff Ω ℓ).mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ hl_ext).1)
      (fun ℓ hl_ext => by
        have h0 := (cntAnonShrResCount_eq_zero_iff Ω ℓ).mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ hl_ext).2.1
        have hnm : ℓ ∉ shrBorrowsInVal v := fun hm => (hshrBacked ℓ hm).2 hl_ext
        have hc0 : (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ = 0 := by
          simp only [List.count_append, List.count_eq_zero.mpr hnm, hmb_rb.2, List.count_nil]
        change ((Ω.setAnon u v).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ = 0
        rw [han_count (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ, hc0, h0])
      (fun _ _ _ => rfl)
      (fun σ ρ _ => by
        dsimp only [projBorrowRegionCount]
        have hins := cntSum_extTreeMap_insert Ω.anons (SymVal.countSymBRegion σ ρ) u v
        simp only [SymState.setAnon] at hins ⊢; rw [hfresh, hnoSymB σ ρ] at hins; dsimp only at hins; omega)
  exact ⟨hpWF, hcWF⟩

/-- Push a fresh copyable / borrow-only `v` into `pending`, preserving `StateWFWithPending`. -/
theorem StateWFWithPending.push_copy {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {pending : List SymVal} {v : SymVal}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hvWF : ValWF krate false v)
    (hnoLoans : v.hasLoans = false)
    (hnoMut : v.hasMutOrResBorrows = false)
    (hnoSymB : ∀ σ ρ, v.countSymBRegion σ ρ = 0)
    (hsymsNodup : (symsInVal v).Nodup)
    (hsymsFresh : ∀ σ ∈ symsInVal v, ¬ (pushPendingAnons Ω pending).containsValSym σ)
    (hshrBacked : ∀ ℓ ∈ shrBorrowsInVal v,
      (pushPendingAnons Ω pending).containsLoanShr ℓ ∧ ℓ ∉ ext.shrLoans) :
    StateWFWithPending krate opaqueAdts ext Ω (pending ++ [v]) := by
  rw [StateWFWithPending, pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon]
  exact hwf.setAnon_fresh_copy (pushPendingAnons Ω pending).freshAnon_isFresh
    hvWF hnoLoans hnoMut hnoSymB hsymsNodup hsymsFresh hshrBacked

/-- Push `.borrowRes ℓ ty` into a fresh anon slot of `Ω` (`EvalRval.refTwoPhase`). -/
theorem StateWF.setAnon_fresh_borrowRes {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {u : LLBC.Unnamed} {ℓ : LLBC.Loan} {ty : SymTy}
    (hwf : StateWF krate opaqueAdts ext Ω)
    (hfresh : Ω.AnonFresh u)
    (hshr : Ω.containsLoanShr ℓ)
    (hnotExt : ℓ ∉ ext.shrLoans)
    (hnotStat : Ω.getStaticLoan? ℓ = none) :
    StateWF krate opaqueAdts ext (Ω.setAnon u (.borrowRes ℓ ty)) := by
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfresh
  have han_count : ∀ (fv : SymVal → List Nat) (a : Nat),
      ((Ω.setAnon u (.borrowRes ℓ ty)).anons.toList.flatMap (fun p => fv p.2)).count a =
      (Ω.anons.toList.flatMap (fun p => fv p.2)).count a + (fv (.borrowRes ℓ ty)).count a := fun fv a => by
    have hins := count_flatMap_extTreeMap_insert Ω.anons fv u (.borrowRes ℓ ty) a
    simp only [SymState.setAnon]; rw [hfresh] at hins; dsimp only at hins; omega
  have hnoMix' : (Ω.setAnon u (.borrowRes ℓ ty)).NoMixedLoans :=
    srelWF_noMixedLoans_of_sub hwf.partialWF.noMixedLoans
      (fun ℓ' hr => hr.elim Or.inl (fun h => h.elim (fun ⟨u', w, hu', hc⟩ => Or.inr (Or.inl (by
        by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; simp [SymVal.containsLoanShr] at hc
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact ⟨u', w, hu', hc⟩))) (Or.inr ∘ Or.inr)))
      (fun ℓ' hr => hr.elim Or.inl (fun h => h.elim (fun ⟨u', w, hu', hc⟩ => Or.inr (Or.inl (by
        by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; simp [SymVal.containsLoanMut] at hc
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact ⟨u', w, hu', hc⟩))) (Or.inr ∘ Or.inr)))
      (fun ℓ' hr => hr.elim Or.inl (fun h => h.elim (fun ⟨u', w, hu', hc⟩ => Or.inr (Or.inl (by
        by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; simp [SymVal.containsBorrowMut] at hc
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact ⟨u', w, hu', hc⟩))) (Or.inr ∘ Or.inr)))
  have hrb_br : resBorrowsInVal (.borrowRes ℓ ty) = [ℓ] := by rw [resBorrowsInVal, collectInVal.eq_def]
  have hsb_br : shrBorrowsInVal (.borrowRes ℓ ty) = [] := by rw [shrBorrowsInVal, collectInVal.eq_def]
  have hpWF : PartialStateWF krate (Ω.setAnon u (.borrowRes ℓ ty)) :=
    { localsWF := hwf.partialWF.localsWF
      anonsWF := fun u' w hu' => by
        by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; simp
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact hwf.partialWF.anonsWF u' w hu'
      absWF := hwf.partialWF.absWF
      allUniqueAbs := hwf.partialWF.allUniqueAbs
      parentsWF := hwf.partialWF.parentsWF.of_abs_eq rfl
      noMixedLoans := hnoMix'
      staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun ℓ' => ℓ' = ℓ) hwf.partialWF.staticLoansWF hnoMix'
        (fun _ => rfl) (fun ℓ' hr => hr.elim (fun h1 => Or.inl (Or.inl h1)) (fun ⟨u', w, hu', hc⟩ => by
          by_cases huu : u' = u
          · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
            simp only [SymVal.containsBorrowRes, beq_iff_eq] at hc; exact Or.inr hc
          · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inl (Or.inr ⟨u', w, hu', hc⟩)))
        (fun ℓ' ty' hst he => by subst he; rw [hnotStat] at hst; cases hst)
      uniqueSym := srelWF_uniqueSym_of_le hwf.partialWF.uniqueSym fun σ => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq, han_count symsInVal σ,
          show symsInVal (.borrowRes ℓ ty) = [] from by simp [symsInVal, collectInVal.eq_def]]
        exact Nat.le_refl _
      uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hwf.partialWF.uniqueLoanDefs fun ℓ' => by
        rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq,
          han_count mutLoansInVal ℓ', han_count shrLoansInVal ℓ',
          show mutLoansInVal (.borrowRes ℓ ty) = [] from by simp [mutLoansInVal, collectInVal.eq_def],
          show shrLoansInVal (.borrowRes ℓ ty) = [] from by simp [shrLoansInVal, collectInVal.eq_def]]
        exact Nat.le_refl _
      uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hwf.partialWF.uniqueBorrowMut fun ℓ' => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, han_count mutBorrowsInVal ℓ',
          show mutBorrowsInVal (.borrowRes ℓ ty) = [] from by simp [mutBorrowsInVal, collectInVal.eq_def]]
        exact Nat.le_refl _ }
  have hcWF : CountingWF ext (Ω.setAnon u (.borrowRes ℓ ty)) :=
    cntCountingWF_of_counts_abs_eq hwf.countingWF rfl
      (fun ℓ' => by rw [count_allMutLoans_eq, count_allMutLoans_eq, han_count mutLoansInVal ℓ',
        show mutLoansInVal (.borrowRes ℓ ty) = [] from by simp [mutLoansInVal, collectInVal.eq_def]]; rfl)
      (fun ℓ' => by rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, han_count mutBorrowsInVal ℓ',
        show mutBorrowsInVal (.borrowRes ℓ ty) = [] from by simp [mutBorrowsInVal, collectInVal.eq_def]]; rfl)
      (fun ℓ' => by rw [count_allShrLoans_eq, count_allShrLoans_eq, han_count shrLoansInVal ℓ',
        show shrLoansInVal (.borrowRes ℓ ty) = [] from by simp [shrLoansInVal, collectInVal.eq_def]]; rfl)
      (fun ℓ' hpos => by
        have hSL_eq : (Ω.setAnon u (.borrowRes ℓ ty)).allShrLoans.count ℓ' = Ω.allShrLoans.count ℓ' := by
          rw [count_allShrLoans_eq, count_allShrLoans_eq, han_count shrLoansInVal ℓ',
            show shrLoansInVal (.borrowRes ℓ ty) = [] from by simp [shrLoansInVal, collectInVal.eq_def]]; rfl
        rw [hSL_eq]
        rw [count_allShrResBorrows_eq, han_count (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ'] at hpos
        by_cases he : ℓ' = ℓ
        · subst he; have hc1 := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω ℓ').mpr hshr); omega
        · have hz : (shrBorrowsInVal (.borrowRes ℓ ty) ++ resBorrowsInVal (.borrowRes ℓ ty)).count ℓ' = 0 := by
            rw [hsb_br, hrb_br]; simp [Ne.symm he]
          have hposΩ : 1 ≤ Ω.allShrResBorrows.count ℓ' := by
            rw [count_allShrResBorrows_eq]; simp only [SymState.setAnon] at hpos; omega
          exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω).mp hwf.countingWF.shrBacked.backed ℓ' hposΩ)
      (fun ℓ' hl_ext => (cntLocalShrResCount_eq_zero_iff Ω ℓ').mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ' hl_ext).1)
      (fun ℓ' hl_ext => by
        have h0 := (cntAnonShrResCount_eq_zero_iff Ω ℓ').mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ' hl_ext).2.1
        have hne : ℓ' ≠ ℓ := fun he => hnotExt (he ▸ hl_ext)
        have hz : (shrBorrowsInVal (.borrowRes ℓ ty) ++ resBorrowsInVal (.borrowRes ℓ ty)).count ℓ' = 0 := by
          rw [hsb_br, hrb_br, List.nil_append, List.count_cons, List.count_nil]
          simp [hne.symm]
        change ((Ω.setAnon u (.borrowRes ℓ ty)).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ' = 0
        rw [han_count (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ', hz, h0])
      (fun _ _ _ => rfl)
      (fun σ ρ _ => by
        dsimp only [projBorrowRegionCount]
        have hins := cntSum_extTreeMap_insert Ω.anons (SymVal.countSymBRegion σ ρ) u (.borrowRes ℓ ty)
        simp only [SymState.setAnon] at hins ⊢
        rw [hfresh, show (SymVal.borrowRes ℓ ty).countSymBRegion σ ρ = 0 from by simp [SymVal.countSymBRegion]] at hins
        dsimp only at hins; omega)
  exact ⟨hpWF, hcWF⟩

/-- `SymHole.write? Ω (.loanMut ℓ ty)` paired with pushing `.borrowMut ℓ v` into `pending`
    (`EvalRval.refMut`) preserves `StateWFWithPending`. -/
theorem StateWFWithPending.refMut {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {pending : List SymVal}
    {h : SymHole} {v : SymVal} {ℓ : LLBC.Loan} {ty : SymTy}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hread : h.read? Ω = some v) (hnoLoans : v.hasLoans = false) (hnoRes : v.hasResBorrow = false)
    (hnotInShr : h.insideLoanShr = false) (hfresh : Ω.LoanFresh ℓ)
    (hfreshPend : ∀ w ∈ pending, w.containsLoan ℓ = false)
    (hwrite : h.write? Ω (.loanMut ℓ ty) = some Ω') :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ [.borrowMut ℓ v]) := by
  rw [StateWFWithPending, pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon]
  have hrp := pushPendingAnons_read?_hole hread pending
  have hwp := pushPendingAnons_write?_hole_comm hread hwrite pending
  let Ωp := pushPendingAnons Ω pending
  let Ωp' := pushPendingAnons Ω' pending
  have hfr_u : Ωp'.AnonFresh Ωp'.freshAnon := Ωp'.freshAnon_isFresh
  have hfr_ℓ : Ωp.LoanFresh ℓ := by
    intro hcon
    suffices hsub : ∀ (Ω₀ : SymState) (ws : List SymVal),
        (∀ w ∈ ws, w.containsLoan ℓ = false) → Ω₀.LoanFresh ℓ → (pushPendingAnons Ω₀ ws).LoanFresh ℓ by
      exact hsub Ω pending hfreshPend hfresh hcon
    intro Ω₀ ws hws hf
    induction ws generalizing Ω₀ with
    | nil => exact hf
    | cons w rest ih =>
      apply ih _ (fun x hx => hws x (.tail _ hx))
      intro hc
      rcases ((pushPendingAnon Ω₀ w).containsLoan_iff_five ℓ).mp hc with h1 | h2 | h3 | h4
      · rcases h1 with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | hA
        · exact hf (SymState.containsLoan_of_containsLoanMut (Or.inl ⟨x, v', hx, hv'⟩))
        · by_cases huu : u = Ω₀.freshAnon
          · subst huu; simp only [pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
            subst hu; have := SymVal.containsLoan_of_containsLoanMut hv'; simp [hws w (.head _)] at this
          · rw [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu
            exact hf (SymState.containsLoan_of_containsLoanMut (Or.inr (Or.inl ⟨u, v', hu, hv'⟩)))
        · exact hf (SymState.containsLoan_of_containsLoanMut (Or.inr (Or.inr hA)))
      · rcases h2 with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | hst | hA
        · exact hf (SymState.containsLoan_of_containsLoanShr (Or.inl ⟨x, v', hx, hv'⟩))
        · by_cases huu : u = Ω₀.freshAnon
          · subst huu; simp only [pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
            subst hu; have := SymVal.containsLoan_of_containsLoanShr hv'; simp [hws w (.head _)] at this
          · rw [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu
            exact hf (SymState.containsLoan_of_containsLoanShr (Or.inr (Or.inl ⟨u, v', hu, hv'⟩)))
        · exact hf (SymState.containsLoan_of_containsLoanShr (Or.inr (Or.inr (Or.inl hst))))
        · exact hf (SymState.containsLoan_of_containsLoanShr (Or.inr (Or.inr (Or.inr hA))))
      · rcases h3 with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | hA
        · exact hf (SymState.containsLoan_of_containsBorrowMut (Or.inl ⟨x, v', hx, hv'⟩))
        · by_cases huu : u = Ω₀.freshAnon
          · subst huu; simp only [pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
            subst hu; have := SymVal.containsLoan_of_containsBorrowMut hv'; simp [hws w (.head _)] at this
          · rw [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu
            exact hf (SymState.containsLoan_of_containsBorrowMut (Or.inr (Or.inl ⟨u, v', hu, hv'⟩)))
        · exact hf (SymState.containsLoan_of_containsBorrowMut (Or.inr (Or.inr hA)))
      · rcases h4 with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | hA
        · exact hf (SymState.containsLoan_of_containsBorrowShrRes (Or.inl ⟨x, v', hx, hv'⟩))
        · by_cases huu : u = Ω₀.freshAnon
          · subst huu; simp only [pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
            subst hu; have := SymVal.containsLoan_of_containsBorrowShrRes hv'; simp [hws w (.head _)] at this
          · rw [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu
            exact hf (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inl ⟨u, v', hu, hv'⟩)))
        · exact hf (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr hA)))
  have hvWF := PartialStateWF_read?_hole hwf.partialWF hrp
  have hl_v := (SymVal.hasLoans_false_iff v).mp hnoLoans
  have hrb_v := SymVal.hasResBorrow_false_imp v hnoRes
  have hΩp'WF : PartialStateWF krate Ωp' :=
    PartialStateWF_write?_hole hwf.partialWF hrp hwp (ValWF.loanMut ℓ ty)
      (Or.inl (SymValCtx.endsInLoanShr_eq_false_of_not_insideLoanShr hnotInShr))
      (fun σ => Or.inl (by simp [srelWF_symsInVal_loanMut]))
      (fun ℓ' => by
        by_cases hEq : ℓ' = ℓ
        · subst hEq; right; exact ⟨hfr_ℓ, by simp [srelWF_mutLoansInVal_loanMut]⟩
        · left; simp [srelWF_mutLoansInVal_loanMut, Ne.symm hEq])
      (fun ℓ' => Or.inl (by simp [srelWF_shrLoansInVal_loanMut]))
      (fun ℓ' => Or.inl (by simp [srelWF_mutBorrowsInVal_loanMut]))
      (fun ℓ' hc => by simp [SymVal.containsLoanShr] at hc)
      (fun ℓ' hor => by
        rcases hor with hc | hc
        · simp only [SymVal.containsLoanMut, beq_iff_eq] at hc; subst hc; exact Or.inr (Or.inr hfr_ℓ.not_containsLoanShr)
        · simp [SymVal.containsBorrowMut] at hc)
      (fun ℓ' hc => by simp [SymVal.containsBorrowRes] at hc)
  have habs_p : Ωp'.abs = Ωp.abs := SymHole.write?_abs_eq hwp
  have hstat_p : Ωp'.staticLoans = Ωp.staticLoans := SymHole.write?_staticLoans_eq hwp
  let u := Ωp'.freshAnon
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr_u
  have han_count : ∀ (fv : SymVal → List Nat) (a : Nat),
      ((Ωp'.setAnon u (.borrowMut ℓ v)).anons.toList.flatMap (fun p => fv p.2)).count a =
      (Ωp'.anons.toList.flatMap (fun p => fv p.2)).count a + (fv (.borrowMut ℓ v)).count a := fun fv a => by
    have hins := count_flatMap_extTreeMap_insert Ωp'.anons fv u (.borrowMut ℓ v) a
    simp only [SymState.setAnon]; rw [hfr_u] at hins; dsimp only at hins; omega
  have hbal_env : ∀ (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat),
      (∀ w, fs (.live w) = fv w) →
      (∀ (C : SymValCtx) (w : SymVal), (fv (C.plug w)).count a + (fv v).count a = (fv (C.plug v)).count a + (fv w).count a) →
      ((Ωp'.setAnon u (.borrowMut ℓ v)).locals.toList.flatMap (fun p => fs p.2)).count a +
        ((Ωp'.setAnon u (.borrowMut ℓ v)).anons.toList.flatMap (fun p => fv p.2)).count a +
        (fv v).count a =
      (Ωp.locals.toList.flatMap (fun p => fs p.2)).count a +
        (Ωp.anons.toList.flatMap (fun p => fv p.2)).count a +
        (fv (.loanMut ℓ ty)).count a +
        (fv (.borrowMut ℓ v)).count a := fun fs fv a hlive hplug => by
    have hbal := cntWrite?_hole_count_bal hrp hwp fs fv a hlive hplug
    have hloc : (Ωp'.setAnon u (.borrowMut ℓ v)).locals = Ωp'.locals := rfl
    have h1 := han_count fv a
    rw [hloc, h1]; dsimp only [Ωp, Ωp'] at *; omega
  have hML : ∀ ℓ', (Ωp'.setAnon u (.borrowMut ℓ v)).allMutLoans.count ℓ' =
      Ωp.allMutLoans.count ℓ' + if ℓ' = ℓ then 1 else 0 := fun ℓ' => by
    rw [count_allMutLoans_eq, count_allMutLoans_eq, show (Ωp'.setAnon u (.borrowMut ℓ v)).abs = Ωp.abs from habs_p]
    have hb := hbal_env LocalSlot.mutLoans mutLoansInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ'; have h2 := count_mutLoansInVal_plug C v ℓ'; omega)
    have hlm : (mutLoansInVal (.loanMut ℓ ty)).count ℓ' = if ℓ' = ℓ then 1 else 0 := by
      rw [mutLoansInVal_loanMut]; simp [List.count_cons]; by_cases h : ℓ' = ℓ <;> simp [h, Ne.symm]
    have hbm : (mutLoansInVal (.borrowMut ℓ v)).count ℓ' = (mutLoansInVal v).count ℓ' := by
      rw [mutLoansInVal_borrowMut]
    rw [hlm, hbm] at hb; dsimp only [Ωp, Ωp'] at hb ⊢; omega
  have hMB : ∀ ℓ', (Ωp'.setAnon u (.borrowMut ℓ v)).allMutBorrows.count ℓ' =
      Ωp.allMutBorrows.count ℓ' + if ℓ' = ℓ then 1 else 0 := fun ℓ' => by
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, show (Ωp'.setAnon u (.borrowMut ℓ v)).abs = Ωp.abs from habs_p]
    have hb := hbal_env LocalSlot.mutBorrows mutBorrowsInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ'; have h2 := count_mutBorrowsInVal_plug C v ℓ'; omega)
    have hlm : (mutBorrowsInVal (.loanMut ℓ ty)).count ℓ' = 0 := by
      rw [mutBorrowsInVal_leaf _ trivial]; rfl
    have hbm : (mutBorrowsInVal (.borrowMut ℓ v)).count ℓ' = (if ℓ' = ℓ then 1 else 0) + (mutBorrowsInVal v).count ℓ' := by
      rw [cntMutBorrowsInVal_borrowMut, List.count_cons]; by_cases h : ℓ' = ℓ <;> simp [h, Ne.symm]; omega
    rw [hlm, hbm] at hb; dsimp only [Ωp, Ωp'] at hb ⊢; omega
  have hSL : ∀ ℓ', (Ωp'.setAnon u (.borrowMut ℓ v)).allShrLoans.count ℓ' = Ωp.allShrLoans.count ℓ' := fun ℓ' => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, show (Ωp'.setAnon u (.borrowMut ℓ v)).abs = Ωp.abs from habs_p,
      show (Ωp'.setAnon u (.borrowMut ℓ v)).staticLoans = Ωp.staticLoans from hstat_p]
    have hb := hbal_env LocalSlot.shrLoans shrLoansInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ'; have h2 := count_shrLoansInVal_plug C v ℓ'; omega)
    have hlm : shrLoansInVal (.loanMut ℓ ty) = [] := shrLoansInVal_leaf _ trivial
    have hbm : shrLoansInVal (.borrowMut ℓ v) = shrLoansInVal v := shrLoansInVal_borrowMut ℓ v
    rw [hlm, hbm] at hb; simp only [List.count_nil, Nat.add_zero] at hb
    dsimp only [Ωp, Ωp'] at hb ⊢; omega
  have hSRB_env : ∀ ℓ',
      ((Ωp'.setAnon u (.borrowMut ℓ v)).locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ' +
      ((Ωp'.setAnon u (.borrowMut ℓ v)).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ' =
      (Ωp.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ' +
      (Ωp.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ' := fun ℓ' => by
    have hb := hbal_env (fun s => s.shrBorrows ++ s.resBorrows) (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ'
      (fun _ => rfl) (fun C w => by
        have h1 := count_shrBorrowsInVal_plug C w ℓ'; have h2 := count_resBorrowsInVal_plug C w ℓ'
        have h3 := count_shrBorrowsInVal_plug C v ℓ'; have h4 := count_resBorrowsInVal_plug C v ℓ'
        simp only [List.count_append] at *; omega)
    have hlm : shrBorrowsInVal (.loanMut ℓ ty) = [] ∧ resBorrowsInVal (.loanMut ℓ ty) = [] :=
      ⟨shrBorrowsInVal_leaf _ trivial, resBorrowsInVal_leaf _ trivial⟩
    have hbm : shrBorrowsInVal (.borrowMut ℓ v) = shrBorrowsInVal v ∧
        resBorrowsInVal (.borrowMut ℓ v) = resBorrowsInVal v :=
      ⟨shrBorrowsInVal_borrowMut ℓ v, resBorrowsInVal_borrowMut ℓ v⟩
    rw [hlm.1, hlm.2, hbm.1, hbm.2] at hb
    simp only [List.nil_append, List.count_nil, Nat.add_zero] at hb
    dsimp only [Ωp, Ωp'] at hb ⊢; omega
  have hSRB : ∀ ℓ', (Ωp'.setAnon u (.borrowMut ℓ v)).allShrResBorrows.count ℓ' = Ωp.allShrResBorrows.count ℓ' := fun ℓ' => by
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq, show (Ωp'.setAnon u (.borrowMut ℓ v)).abs = Ωp.abs from habs_p]
    have hb := hSRB_env ℓ'; omega
  have hPB : ∀ σ ρ, projBorrowRegionCount (Ωp'.setAnon u (.borrowMut ℓ v)) σ ρ = projBorrowRegionCount Ωp σ ρ := fun σ ρ => by
    dsimp only [projBorrowRegionCount]; rw [show (Ωp'.setAnon u (.borrowMut ℓ v)).abs = Ωp.abs from habs_p]
    have hbal := cntWrite?_hole_sum_bal hrp hwp (LocalSlot.countSymBRegion σ ρ) (SymVal.countSymBRegion σ ρ)
      (fun _ => rfl) (fun C w => by
        have h1 := SymVal.countSymBRegion_plug σ ρ C w; have h2 := SymVal.countSymBRegion_plug σ ρ C v; omega)
    have hins := cntSum_extTreeMap_insert Ωp'.anons (SymVal.countSymBRegion σ ρ) u (.borrowMut ℓ v)
    simp only [SymState.setAnon] at hins ⊢; rw [hfr_u] at hins; dsimp only at hins
    have hlm0 : (SymVal.loanMut ℓ ty).countSymBRegion σ ρ = 0 := symVal_countSymBRegion_leaf _ trivial σ ρ
    have hbmv : (SymVal.borrowMut ℓ v).countSymBRegion σ ρ = v.countSymBRegion σ ρ := symVal_countSymBRegion_borrowMut ℓ v σ ρ
    rw [hlm0] at hbal; rw [hbmv] at hins
    dsimp only [Ωp, Ωp'] at hbal hins ⊢; omega
  have hnotExtMut : ℓ ∉ ext.mutLoans := hwf.countingWF.mutCons.loanFresh_not_mem_extLoans hfr_ℓ
  have hnoMix'' : (Ωp'.setAnon u (.borrowMut ℓ v)).NoMixedLoans := by
    intro ℓ' hs
    rw [← mem_allShrLoans_iff_containsLoanShr, ← List.count_pos_iff, hSL ℓ',
      List.count_pos_iff, mem_allShrLoans_iff_containsLoanShr] at hs
    have hnm := hwf.partialWF.noMixedLoans ℓ' hs
    exact ⟨fun hm => hnm.1 ((mem_allMutLoans_iff_containsLoanMut Ωp ℓ').mp (List.count_pos_iff.mp (by
        have hpos := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ').mpr hm)
        rw [hML ℓ'] at hpos
        by_cases he : ℓ' = ℓ
        · subst he; exact absurd hs hfr_ℓ.not_containsLoanShr
        · simp only [he, ↓reduceIte, Nat.add_zero] at hpos; exact hpos))),
      fun hb => hnm.2 ((mem_allMutBorrows_iff_containsBorrowMut Ωp ℓ').mp (List.count_pos_iff.mp (by
        have hpos := List.count_pos_iff.mpr ((mem_allMutBorrows_iff_containsBorrowMut _ ℓ').mpr hb)
        rw [hMB ℓ'] at hpos
        by_cases he : ℓ' = ℓ
        · subst he; exact absurd hs hfr_ℓ.not_containsLoanShr
        · simp only [he, ↓reduceIte, Nat.add_zero] at hpos; exact hpos)))⟩
  have hrb_bal : ∀ ℓ',
      ((Ωp'.setAnon u (.borrowMut ℓ v)).locals.toList.flatMap (fun p => p.2.resBorrows)).count ℓ' +
      ((Ωp'.setAnon u (.borrowMut ℓ v)).anons.toList.flatMap (fun p => resBorrowsInVal p.2)).count ℓ' =
      (Ωp.locals.toList.flatMap (fun p => p.2.resBorrows)).count ℓ' +
      (Ωp.anons.toList.flatMap (fun p => resBorrowsInVal p.2)).count ℓ' := fun ℓ' => by
    have hb := hbal_env LocalSlot.resBorrows resBorrowsInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_resBorrowsInVal_plug C w ℓ'; have h2 := count_resBorrowsInVal_plug C v ℓ'; omega)
    rw [resBorrowsInVal_leaf (.loanMut ℓ ty) trivial, resBorrowsInVal_borrowMut, hrb_v] at hb
    simp only [List.count_nil, Nat.add_zero] at hb
    dsimp only [Ωp, Ωp'] at hb ⊢; omega
  have hpWF : PartialStateWF krate (Ωp'.setAnon u (.borrowMut ℓ v)) :=
    { localsWF := hΩp'WF.localsWF
      anonsWF := fun u' w hu' => by
        by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
          exact (ValWF.borrowMut_iff _ _).mpr hvWF
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact hΩp'WF.anonsWF u' w hu'
      absWF := by simpa [SymState.setAnon_abs, habs_p] using hwf.partialWF.absWF
      allUniqueAbs := hΩp'WF.allUniqueAbs
      parentsWF := hΩp'WF.parentsWF.of_abs_eq rfl
      noMixedLoans := hnoMix''
      staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun _ => False) hwf.partialWF.staticLoansWF hnoMix''
        (fun ℓ' => by change (Ωp'.setAnon u (.borrowMut ℓ v)).getStaticLoan? ℓ' = Ωp.getStaticLoan? ℓ'
                      simp only [SymState.getStaticLoan?, SymState.setAnon]; rw [hstat_p])
        (fun ℓ' hr => Or.inl (by
          have hpos : 1 ≤ ((Ωp'.setAnon u (.borrowMut ℓ v)).locals.toList.flatMap (fun p => p.2.resBorrows)).count ℓ' +
              ((Ωp'.setAnon u (.borrowMut ℓ v)).anons.toList.flatMap (fun p => resBorrowsInVal p.2)).count ℓ' := by
            rcases hr with ⟨x, w, hx, hc⟩ | ⟨u', w, hu', hc⟩
            · have hm : ℓ' ∈ (Ωp'.setAnon u (.borrowMut ℓ v)).locals.toList.flatMap (fun p => p.2.resBorrows) :=
                List.mem_flatMap.mpr ⟨(x, .live w), ((Ωp'.setAnon u (.borrowMut ℓ v)).getLocal?_eq_some_iff_mem_toList x _).mp hx,
                  (mem_resBorrowsInVal_iff ℓ' w).mpr hc⟩
              have := List.count_pos_iff.mpr hm; omega
            · have hm : ℓ' ∈ (Ωp'.setAnon u (.borrowMut ℓ v)).anons.toList.flatMap (fun p => resBorrowsInVal p.2) :=
                List.mem_flatMap.mpr ⟨(u', w), ((Ωp'.setAnon u (.borrowMut ℓ v)).getAnon?_eq_some_iff_mem_toList u' w).mp hu',
                  (mem_resBorrowsInVal_iff ℓ' w).mpr hc⟩
              have := List.count_pos_iff.mpr hm; omega
          rw [hrb_bal ℓ'] at hpos
          by_cases h1 : 1 ≤ (Ωp.locals.toList.flatMap (fun p => p.2.resBorrows)).count ℓ'
          · obtain ⟨⟨y, s⟩, hm, hy⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h1)
            cases s with | dead _ => simp [LocalSlot.resBorrows] at hy | live w' =>
            exact Or.inl ⟨y, w', (Ωp.getLocal?_eq_some_iff_mem_toList y _).mpr hm, (mem_resBorrowsInVal_iff ℓ' w').mp hy⟩
          · have h2 : 1 ≤ (Ωp.anons.toList.flatMap (fun p => resBorrowsInVal p.2)).count ℓ' := by omega
            obtain ⟨⟨u', w'⟩, hm, hy⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h2)
            exact Or.inr ⟨u', w', (Ωp.getAnon?_eq_some_iff_mem_toList u' w').mpr hm, (mem_resBorrowsInVal_iff ℓ' w').mp hy⟩))
        (fun _ _ _ hf => hf)
      uniqueSym := srelWF_uniqueSym_of_le hwf.partialWF.uniqueSym fun σ => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have hb := hbal_env LocalSlot.syms symsInVal σ (fun _ => rfl)
          (fun C w => by have h1 := count_symsInVal_plug C w σ; have h2 := count_symsInVal_plug C v σ; omega)
        rw [symsInVal_leaf (.loanMut ℓ ty) trivial, symsInVal_borrowMut, List.count_nil, Nat.add_zero] at hb
        have hab : (Ωp'.setAnon u (.borrowMut ℓ v)).absCountValSym σ = Ωp.absCountValSym σ := by
          simp [SymState.absCountValSym, habs_p]
        dsimp only [Ωp, Ωp'] at hb hab ⊢; rw [hab]; omega
      uniqueLoanDefs := by
        rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one]; intro ℓ'
        rw [allLoanDefs_count_eq_mut_add_shr, hML ℓ', hSL ℓ']
        have huni := (nodup_iff_count_le_one _).mp hwf.partialWF.uniqueLoanDefs ℓ'
        rw [allLoanDefs_count_eq_mut_add_shr] at huni
        by_cases he : ℓ' = ℓ
        · subst he
          have hm0 : Ωp.allMutLoans.count ℓ' = 0 :=
            List.count_eq_zero.mpr (mt (mem_allMutLoans_iff_containsLoanMut Ωp ℓ').mp (fun h => hfr_ℓ (SymState.containsLoan_of_containsLoanMut h)))
          have hs0 : Ωp.allShrLoans.count ℓ' = 0 :=
            List.count_eq_zero.mpr (mt (mem_allShrLoans_iff_containsLoanShr Ωp ℓ').mp (fun h => hfr_ℓ (SymState.containsLoan_of_containsLoanShr h)))
          simp only [↓reduceIte]; omega
        · simp only [he, ↓reduceIte, Nat.add_zero]; dsimp only [Ωp] at huni ⊢; omega
      uniqueBorrowMut := by
        rw [SymState.uniqueBorrowMut_iff_nodup_allMutBorrows, nodup_iff_count_le_one]; intro ℓ'
        rw [hMB ℓ']
        have huni := (nodup_iff_count_le_one _).mp ((SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ωp).mp hwf.partialWF.uniqueBorrowMut) ℓ'
        by_cases he : ℓ' = ℓ
        · subst he; have hz := srelWF_allMutBorrows_count_zero_of_not hfr_ℓ.not_containsBorrowMut
          simp only [↓reduceIte]; omega
        · simp only [he, ↓reduceIte, Nat.add_zero]; exact huni }
  have hcWF : CountingWF ext (Ωp'.setAnon u (.borrowMut ℓ v)) :=
    { shrBacked :=
        { extShrNodup := hwf.countingWF.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ' hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ').mpr hm)
            rw [hML ℓ'] at hp
            by_cases he : ℓ' = ℓ
            · subst he
              obtain ⟨A, hA, _, hcA⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ' hl
              exact hfr_ℓ (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr ⟨A, hA, hcA⟩)))
            · simp only [he, ↓reduceIte, Nat.add_zero] at hp
              exact hwf.countingWF.shrBacked.extShrDisjMut ℓ' hl ((mem_allMutLoans_iff_containsLoanMut Ωp ℓ').mp (List.count_pos_iff.mp hp))
          extShrDisjShr := fun ℓ' hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ').mpr hs)
            rw [hSL ℓ'] at hp
            exact hwf.countingWF.shrBacked.extShrDisjShr ℓ' hl ((mem_allShrLoans_iff_containsLoanShr Ωp ℓ').mp (List.count_pos_iff.mp hp))
          extShrInNonEndAbs := fun ℓ' hl => by simpa [habs_p] using hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ' hl
          extShrNotOutside := fun ℓ' hl => by
            have h0 := (cntLocalShrResCount_eq_zero_iff Ωp ℓ').mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ' hl).1
            have h1 := (cntAnonShrResCount_eq_zero_iff Ωp ℓ').mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ' hl).2.1
            have hb := hSRB_env ℓ'
            exact ⟨(cntLocalShrResCount_eq_zero_iff _ ℓ').mp (by omega),
                   (cntAnonShrResCount_eq_zero_iff _ ℓ').mp (by omega),
                   by dsimp only [Ωp, Ωp'] at *; rw [SymState.setAnon_abs, habs_p]; exact (hwf.countingWF.shrBacked.extShrNotOutside ℓ' hl).2.2⟩
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mpr fun ℓ' hpos => by
            rw [hSL ℓ']; rw [hSRB ℓ'] at hpos
            exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ωp).mp hwf.countingWF.shrBacked.backed ℓ' hpos }
      mutCons :=
        { extNodup := hwf.countingWF.mutCons.extNodup
          extDisjMut := fun ℓ' hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ').mpr hm)
            rw [hML ℓ'] at hp
            by_cases he : ℓ' = ℓ
            · subst he; exact hnotExtMut hl
            · simp only [he, ↓reduceIte, Nat.add_zero] at hp
              exact hwf.countingWF.mutCons.extDisjMut ℓ' hl ((mem_allMutLoans_iff_containsLoanMut Ωp ℓ').mp (List.count_pos_iff.mp hp))
          extDisjShr := fun ℓ' hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ').mpr hs)
            rw [hSL ℓ'] at hp
            exact hwf.countingWF.mutCons.extDisjShr ℓ' hl ((mem_allShrLoans_iff_containsLoanShr Ωp ℓ').mp (List.count_pos_iff.mp hp))
          countEq := fun ℓ' => by
            dsimp only [mutBorrowCount, mutLoanCount]
            rw [hMB ℓ', hML ℓ']
            have := hwf.countingWF.mutCons.countEq ℓ'; dsimp only [mutBorrowCount, mutLoanCount] at this
            dsimp only [Ωp] at this ⊢; omega
          loanCountLe := fun ℓ' => by
            dsimp only [mutLoanCount]; rw [hML ℓ']
            by_cases he : ℓ' = ℓ
            · subst he
              have hm0 : Ωp.allMutLoans.count ℓ' = 0 :=
                List.count_eq_zero.mpr (mt (mem_allMutLoans_iff_containsLoanMut Ωp ℓ').mp (fun h => hfr_ℓ (SymState.containsLoan_of_containsLoanMut h)))
              have hce0 : ext.mutLoans.count ℓ' = 0 := List.count_eq_zero.mpr hnotExtMut
              simp only [↓reduceIte]; omega
            · have hle := hwf.countingWF.mutCons.loanCountLe ℓ'; dsimp only [mutLoanCount] at hle
              simp only [he, ↓reduceIte, Nat.add_zero]; dsimp only [Ωp] at hle ⊢; exact hle }
      projCov :=
        { maskWF := fun A hA => hwf.countingWF.projCov.maskWF A (by simpa [habs_p] using hA)
          extProjNodup := hwf.countingWF.projCov.extProjNodup
          extProjNoErased := hwf.countingWF.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by
            simpa [projLoanRegionCount, habs_p] using hwf.countingWF.projCov.extProjDisjLoan p hp
          extProjInNonEndAbs := fun p hp => by
            simpa [habs_p] using hwf.countingWF.projCov.extProjInNonEndAbs p hp
          conservation := fun σ ρ hne => by
            dsimp only [ProjRegionConservation]
            rw [show projLoanRegionCount (Ωp'.setAnon u (.borrowMut ℓ v)) σ ρ = projLoanRegionCount Ωp σ ρ from by
                simp [projLoanRegionCount, habs_p],
              hPB σ ρ]
            exact hwf.countingWF.projCov.conservation σ ρ hne }
      extMutShrDisj := hwf.countingWF.extMutShrDisj }
  exact ⟨hpWF, hcWF⟩

private theorem flatMap_shrResBorrows_count (vs : List SymVal) (ℓ : LLBC.Loan) :
    (vs.flatMap (fun w => shrBorrowsInVal w ++ resBorrowsInVal w)).count ℓ =
    (vs.flatMap shrBorrowsInVal).count ℓ + (vs.flatMap resBorrowsInVal).count ℓ := by
  induction vs with
  | nil => rfl
  | cons w rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
      List.count_append, List.count_append, List.count_append, List.count_append, ih]
    omega

/-- Repack the tail `vs` of `pending` into a single `v_new` with identical loan/borrow/sym/symB counts. -/
theorem StateWFWithPending.repack_tail {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {pre vs : List SymVal} {v_new : SymVal}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω (pre ++ vs))
    (hvWF : ValWF krate false v_new)
    (hML : ∀ ℓ, (mutLoansInVal v_new).count ℓ = (vs.flatMap mutLoansInVal).count ℓ)
    (hMB : ∀ ℓ, (mutBorrowsInVal v_new).count ℓ = (vs.flatMap mutBorrowsInVal).count ℓ)
    (hSL : ∀ ℓ, (shrLoansInVal v_new).count ℓ = (vs.flatMap shrLoansInVal).count ℓ)
    (hSB : ∀ ℓ, (shrBorrowsInVal v_new).count ℓ = (vs.flatMap shrBorrowsInVal).count ℓ)
    (hRB : ∀ ℓ, (resBorrowsInVal v_new).count ℓ = (vs.flatMap resBorrowsInVal).count ℓ)
    (hSy : ∀ σ, (symsInVal v_new).count σ = (vs.flatMap symsInVal).count σ)
    (hSB_r : ∀ σ ρ, v_new.countSymBRegion σ ρ = (vs.map (SymVal.countSymBRegion σ ρ)).sum) :
    StateWFWithPending krate opaqueAdts ext Ω (pre ++ [v_new]) := by
  rw [StateWFWithPending, pushPendingAnons_append] at hwf ⊢
  rw [pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon]
  let Ω₀ := pushPendingAnons Ω pre
  let Ω₁ := pushPendingAnons Ω₀ vs
  let u := Ω₀.freshAnon
  have hfr : Ω₀.AnonFresh u := Ω₀.freshAnon_isFresh
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
  have han_eq : ∀ (fv : SymVal → List Nat) (a : Nat),
      ((Ω₀.setAnon u v_new).anons.toList.flatMap (fun p => fv p.2)).count a + (vs.flatMap fv).count a =
      (Ω₁.anons.toList.flatMap (fun p => fv p.2)).count a + (fv v_new).count a := fun fv a => by
    have hins := count_flatMap_extTreeMap_insert Ω₀.anons fv u v_new a
    simp only [SymState.setAnon] at hins ⊢; rw [hfr] at hins; dsimp only at hins
    have hc := pushPendingAnons_count_anons Ω₀ vs fv a
    change (Ω₁.anons.toList.flatMap (fun p => fv p.2)).count a = _ at hc
    omega
  have hML_eq : ∀ ℓ, (Ω₀.setAnon u v_new).allMutLoans.count ℓ = Ω₁.allMutLoans.count ℓ := fun ℓ => by
    rw [count_allMutLoans_eq, count_allMutLoans_eq,
      show (Ω₀.setAnon u v_new).locals = Ω₁.locals from (pushPendingAnons_locals Ω₀ vs).symm,
      show (Ω₀.setAnon u v_new).abs = Ω₁.abs from (pushPendingAnons_abs Ω₀ vs).symm]
    have h := han_eq mutLoansInVal ℓ; have := hML ℓ; omega
  have hMB_eq : ∀ ℓ, (Ω₀.setAnon u v_new).allMutBorrows.count ℓ = Ω₁.allMutBorrows.count ℓ := fun ℓ => by
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq,
      show (Ω₀.setAnon u v_new).locals = Ω₁.locals from (pushPendingAnons_locals Ω₀ vs).symm,
      show (Ω₀.setAnon u v_new).abs = Ω₁.abs from (pushPendingAnons_abs Ω₀ vs).symm]
    have h := han_eq mutBorrowsInVal ℓ; have := hMB ℓ; omega
  have hSL_eq : ∀ ℓ, (Ω₀.setAnon u v_new).allShrLoans.count ℓ = Ω₁.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq,
      show (Ω₀.setAnon u v_new).locals = Ω₁.locals from (pushPendingAnons_locals Ω₀ vs).symm,
      show (Ω₀.setAnon u v_new).staticLoans = Ω₁.staticLoans from (pushPendingAnons_staticLoans Ω₀ vs).symm,
      show (Ω₀.setAnon u v_new).abs = Ω₁.abs from (pushPendingAnons_abs Ω₀ vs).symm]
    have h := han_eq shrLoansInVal ℓ; have := hSL ℓ; omega
  have hSRB_an_eq : ∀ ℓ,
      ((Ω₀.setAnon u v_new).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ =
      (Ω₁.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ := fun ℓ => by
    have h := han_eq (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ
    have h1 := flatMap_shrResBorrows_count vs ℓ
    have h2 : (shrBorrowsInVal v_new ++ resBorrowsInVal v_new).count ℓ =
        (shrBorrowsInVal v_new).count ℓ + (resBorrowsInVal v_new).count ℓ := List.count_append
    have := hSB ℓ; have := hRB ℓ; omega
  have hSRB_eq : ∀ ℓ, (Ω₀.setAnon u v_new).allShrResBorrows.count ℓ = Ω₁.allShrResBorrows.count ℓ := fun ℓ => by
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq,
      show (Ω₀.setAnon u v_new).locals = Ω₁.locals from (pushPendingAnons_locals Ω₀ vs).symm,
      show (Ω₀.setAnon u v_new).abs = Ω₁.abs from (pushPendingAnons_abs Ω₀ vs).symm, hSRB_an_eq ℓ]
  have hsub_anon : ∀ (fv : SymVal → List Nat) (P : SymVal → Bool) (a : Nat),
      (∀ w, a ∈ fv w ↔ P w = true) →
      (vs.flatMap fv).count a = (fv v_new).count a →
      (∃ u' w, (Ω₀.setAnon u v_new).getAnon? u' = some w ∧ P w = true) →
      (∃ u' w, Ω₁.getAnon? u' = some w ∧ P w = true) := by
    intro fv P a hiff hcnt ⟨u', w, hu', hPw⟩
    rw [pushPendingAnons_exists_anon_P_iff]
    by_cases huu : u' = u
    · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'
      right; have hpos : 0 < (fv v_new).count a := List.count_pos_iff.mpr ((hiff v_new).mpr hPw)
      rw [← hcnt, List.count_pos_iff, List.mem_flatMap] at hpos
      obtain ⟨w₀, hw₀, hfw₀⟩ := hpos; exact ⟨w₀, hw₀, (hiff w₀).mp hfw₀⟩
    · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inl ⟨u', w, hu', hPw⟩
  have hnoMix' : (Ω₀.setAnon u v_new).NoMixedLoans :=
    srelWF_noMixedLoans_of_sub hwf.partialWF.noMixedLoans
      (fun ℓ hr => hr.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by rw [pushPendingAnons_getLocal? _ vs]; exact hx, hv⟩)
        (fun h => h.elim (fun h2 => Or.inr (Or.inl (hsub_anon shrLoansInVal _ ℓ (mem_shrLoansInVal_iff ℓ) (hSL ℓ).symm h2)))
          (fun h3 => h3.elim (fun h4 => Or.inr (Or.inr (Or.inl (by rw [pushPendingAnons_getStaticLoan? _ vs]; exact h4))))
            (fun h4 => Or.inr (Or.inr (Or.inr (by rw [pushPendingAnons_abs _ vs]; exact h4)))))))
      (fun ℓ hr => hr.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by rw [pushPendingAnons_getLocal? _ vs]; exact hx, hv⟩)
        (fun h => h.elim (fun h2 => Or.inr (Or.inl (hsub_anon mutLoansInVal _ ℓ (mem_mutLoansInVal_iff ℓ) (hML ℓ).symm h2)))
          (fun h3 => Or.inr (Or.inr (by rw [pushPendingAnons_abs _ vs]; exact h3)))))
      (fun ℓ hr => hr.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by rw [pushPendingAnons_getLocal? _ vs]; exact hx, hv⟩)
        (fun h => h.elim (fun h2 => Or.inr (Or.inl (hsub_anon mutBorrowsInVal _ ℓ (mem_mutBorrowsInVal_iff ℓ) (hMB ℓ).symm h2)))
          (fun h3 => Or.inr (Or.inr (by rw [pushPendingAnons_abs _ vs]; exact h3)))))
  have hpWF : PartialStateWF krate (Ω₀.setAnon u v_new) :=
    { localsWF := fun x s hx => hwf.partialWF.localsWF x s (by rwa [pushPendingAnons_getLocal? Ω₀ vs])
      anonsWF := fun u' w hu' => by
        by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact hvWF
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'
          obtain ⟨u'', hu''⟩ := (pushPendingAnons_exists_anon_iff Ω₀ vs w).mpr (Or.inl ⟨u', hu'⟩)
          exact hwf.partialWF.anonsWF u'' w hu''
      absWF := fun A hA => hwf.partialWF.absWF A (by rwa [pushPendingAnons_abs Ω₀ vs])
      allUniqueAbs := hwf.partialWF.allUniqueAbs.of_abs_map_id_eq (by
        rw [show (Ω₀.setAnon u v_new).abs = Ω₀.abs from rfl, pushPendingAnons_abs Ω₀ vs])
      parentsWF := hwf.partialWF.parentsWF.of_abs_eq (pushPendingAnons_abs Ω₀ vs).symm
      noMixedLoans := hnoMix'
      staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun _ => False) hwf.partialWF.staticLoansWF hnoMix'
        (fun ℓ => (pushPendingAnons_getStaticLoan? Ω₀ vs ℓ).symm)
        (fun ℓ hr => Or.inl (hr.elim (fun ⟨x, v, hx, hv⟩ => Or.inl ⟨x, v, by rw [pushPendingAnons_getLocal? _ vs]; exact hx, hv⟩)
          (fun h2 => Or.inr (hsub_anon resBorrowsInVal _ ℓ (mem_resBorrowsInVal_iff ℓ) (hRB ℓ).symm h2))))
        (fun _ _ _ hf => hf)
      uniqueSym := srelWF_uniqueSym_of_le hwf.partialWF.uniqueSym fun σ => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq,
          show (Ω₀.setAnon u v_new).locals = Ω₁.locals from (pushPendingAnons_locals Ω₀ vs).symm,
          show (Ω₀.setAnon u v_new).absCountValSym σ = Ω₁.absCountValSym σ from by
            dsimp only [SymState.absCountValSym]; rw [SymState.setAnon_abs, pushPendingAnons_abs Ω₀ vs]]
        have h := han_eq symsInVal σ; have := hSy σ
        dsimp only [Ω₀, Ω₁] at h ⊢; omega
      uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hwf.partialWF.uniqueLoanDefs fun ℓ => by
        rw [allLoanDefs_count_eq_mut_add_shr, allLoanDefs_count_eq_mut_add_shr, hML_eq ℓ, hSL_eq ℓ]
      uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hwf.partialWF.uniqueBorrowMut fun ℓ => by
        have hm := hMB_eq ℓ
        dsimp only [Ω₀, Ω₁] at hm ⊢; exact Nat.le_of_eq hm }
  have hcWF : CountingWF ext (Ω₀.setAnon u v_new) :=
    cntCountingWF_of_counts_abs_eq hwf.countingWF (pushPendingAnons_abs Ω₀ vs).symm
      hML_eq hMB_eq (fun ℓ => Nat.le_of_eq (hSL_eq ℓ))
      (fun ℓ hpos => by
        have hback := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω₁).mp hwf.countingWF.shrBacked.backed ℓ
          (by rw [← hSRB_eq ℓ]; exact hpos)
        rw [← hSL_eq ℓ] at hback; exact hback)
      (fun ℓ hl => by
        rw [show (Ω₀.setAnon u v_new).locals = Ω₁.locals from (pushPendingAnons_locals Ω₀ vs).symm]
        exact (cntLocalShrResCount_eq_zero_iff Ω₁ ℓ).mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ hl).1)
      (fun ℓ hl => by
        rw [hSRB_an_eq ℓ]
        exact (cntAnonShrResCount_eq_zero_iff Ω₁ ℓ).mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ hl).2.1)
      (fun σ ρ _ => by
        dsimp only [projLoanRegionCount]; rw [show (Ω₀.setAnon u v_new).abs = Ω₀.abs from rfl, pushPendingAnons_abs Ω₀ vs])
      (fun σ ρ _ => by
        dsimp only [projBorrowRegionCount]
        rw [show (Ω₀.setAnon u v_new).locals = Ω₁.locals from (pushPendingAnons_locals Ω₀ vs).symm,
          show (Ω₀.setAnon u v_new).abs = Ω₁.abs from (pushPendingAnons_abs Ω₀ vs).symm]
        have hins := cntSum_extTreeMap_insert Ω₀.anons (SymVal.countSymBRegion σ ρ) u v_new
        simp only [SymState.setAnon] at hins ⊢; rw [hfr] at hins; dsimp only at hins
        have hsum := pushPendingAnons_sum_symB Ω₀ vs σ ρ
        change (Ω₁.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum = _ at hsum
        have hsb := hSB_r σ ρ; dsimp only [Ω₀, Ω₁] at hins hsum ⊢; omega)
  exact ⟨hpWF, hcWF⟩

/-- Write `v_new` (currently the unique pending value) into `h_dest` replacing a
    loans/borrows-free `v_old` (`SymEval.assign` and `SymEval.call` destination write). -/
theorem StateWFWithPending.hole_write_in {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {h_dest : SymHole} {v_old v_new : SymVal}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω [v_new])
    (hread : h_dest.read? Ω = some v_old)
    (hnoLB : v_old.hasNoLoansOrBorrows = true)
    (hnotLS : v_new.isLoanShr = false)
    (hwrite : h_dest.write? Ω v_new = some Ω') :
    StateWF krate opaqueAdts ext Ω' := by
  dsimp only [StateWFWithPending, pushPendingAnons, List.foldl_cons, List.foldl_nil, pushPendingAnon] at hwf
  let u := Ω.freshAnon
  have hfr : Ω.AnonFresh u := Ω.freshAnon_isFresh
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
  have hrp := pushPendingAnon_read?_hole (w := v_new) hread
  let Ω₁ := pushPendingAnon Ω v_new
  have hv_new_WF : ValWF krate false v_new :=
    hwf.partialWF.anonsWF u v_new (SymState.getAnon?_setAnon_self Ω u v_new)
  obtain ⟨hl1, hl2, hb1, hb2, hb3, _⟩ := SymVal.hasNoLoansOrBorrows_true_imp _ hnoLB
  have hnb_old := (SymVal.hasNoLoansOrBorrows_iff v_old).mp hnoLB |>.2
  have hrc := cntWrite?_root_replace hread hwrite
  have habs_eq : Ω'.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hstat_eq : Ω'.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
  have han_count : ∀ (fv : SymVal → List Nat) (a : Nat),
      (Ω₁.anons.toList.flatMap (fun p => fv p.2)).count a =
        (Ω.anons.toList.flatMap (fun p => fv p.2)).count a + (fv v_new).count a := fun fv a => by
    have hins := count_flatMap_extTreeMap_insert Ω.anons fv u v_new a
    simp only [Ω₁, pushPendingAnon, SymState.setAnon]; rw [hfr] at hins; dsimp only at hins; omega
  have hbal_write : ∀ (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat),
      (∀ w, fs (.live w) = fv w) → fv v_old = [] →
      (∀ (C : SymValCtx) (w : SymVal), (fv (C.plug w)).count a + (fv v_old).count a = (fv (C.plug v_old)).count a + (fv w).count a) →
      (Ω'.locals.toList.flatMap (fun p => fs p.2)).count a +
        (Ω'.anons.toList.flatMap (fun p => fv p.2)).count a =
      (Ω₁.locals.toList.flatMap (fun p => fs p.2)).count a +
        (Ω₁.anons.toList.flatMap (fun p => fv p.2)).count a := fun fs fv a hlive hold hplug => by
    have hb := cntWrite?_hole_count_bal hread hwrite fs fv a hlive hplug
    have hloc : Ω₁.locals = Ω.locals := rfl
    have h1 := han_count fv a
    rw [hold, List.count_nil] at hb; rw [hloc]; omega
  have hML : ∀ ℓ, Ω'.allMutLoans.count ℓ = Ω₁.allMutLoans.count ℓ := fun ℓ => by
    rw [count_allMutLoans_eq, count_allMutLoans_eq, habs_eq, show Ω₁.abs = Ω.abs from rfl]
    have hb := hbal_write LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl) hl1
      (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; omega)
    omega
  have hMB : ∀ ℓ, Ω'.allMutBorrows.count ℓ = Ω₁.allMutBorrows.count ℓ := fun ℓ => by
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, habs_eq, show Ω₁.abs = Ω.abs from rfl]
    have hb := hbal_write LocalSlot.mutBorrows mutBorrowsInVal ℓ (fun _ => rfl) hb1
      (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; omega)
    omega
  have hSL : ∀ ℓ, Ω'.allShrLoans.count ℓ = Ω₁.allShrLoans.count ℓ := fun ℓ => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, habs_eq, hstat_eq,
      show Ω₁.abs = Ω.abs from rfl, show Ω₁.staticLoans = Ω.staticLoans from rfl]
    have hb := hbal_write LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl) hl2
      (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
    omega
  have hSRB_env : ∀ ℓ,
      (Ω'.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
      (Ω'.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ =
      (Ω₁.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ +
      (Ω₁.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ := fun ℓ =>
    hbal_write (fun s => s.shrBorrows ++ s.resBorrows) (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ
      (fun _ => rfl) (by simp [hb2, hb3]) (fun C w => by
        have h1 := count_shrBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C w ℓ
        have h3 := count_shrBorrowsInVal_plug C v_old ℓ; have h4 := count_resBorrowsInVal_plug C v_old ℓ
        simp only [List.count_append] at *; omega)
  have hSRB : ∀ ℓ, Ω'.allShrResBorrows.count ℓ = Ω₁.allShrResBorrows.count ℓ := fun ℓ => by
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq, habs_eq, show Ω₁.abs = Ω.abs from rfl]
    have := hSRB_env ℓ; omega
  have hsub_env : ∀ (P : SymVal → Bool) (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat),
      (∀ w, a ∈ fv w ↔ P w = true) → (∀ ty₀, fs (.dead ty₀) = []) → (∀ w, fs (.live w) = fv w) →
      fv v_old = [] →
      (∀ (C : SymValCtx) (w : SymVal), (fv (C.plug w)).count a + (fv v_old).count a = (fv (C.plug v_old)).count a + (fv w).count a) →
      ((∃ x w, Ω'.getLocal? x = some (.live w) ∧ P w = true) ∨ (∃ u' w, Ω'.getAnon? u' = some w ∧ P w = true)) →
      ((∃ x w, Ω₁.getLocal? x = some (.live w) ∧ P w = true) ∨ (∃ u' w, Ω₁.getAnon? u' = some w ∧ P w = true)) := by
    intro P fs fv a hiff hdead hlive hold hplug hr
    have hpos : 1 ≤ (Ω'.locals.toList.flatMap (fun p => fs p.2)).count a +
        (Ω'.anons.toList.flatMap (fun p => fv p.2)).count a := by
      rcases hr with ⟨x, w, hx, hc⟩ | ⟨u', w, hu', hc⟩
      · have hm : a ∈ Ω'.locals.toList.flatMap (fun p => fs p.2) :=
          List.mem_flatMap.mpr ⟨(x, .live w), (Ω'.getLocal?_eq_some_iff_mem_toList x _).mp hx, by rw [hlive]; exact (hiff w).mpr hc⟩
        have := List.count_pos_iff.mpr hm; omega
      · have hm : a ∈ Ω'.anons.toList.flatMap (fun p => fv p.2) :=
          List.mem_flatMap.mpr ⟨(u', w), (Ω'.getAnon?_eq_some_iff_mem_toList u' w).mp hu', (hiff w).mpr hc⟩
        have := List.count_pos_iff.mpr hm; omega
    rw [hbal_write fs fv a hlive hold hplug] at hpos
    by_cases h1 : 1 ≤ (Ω₁.locals.toList.flatMap (fun p => fs p.2)).count a
    · obtain ⟨⟨x, s⟩, hm, ha⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h1)
      cases s with | dead ty₀ => rw [hdead ty₀] at ha; cases ha | live w =>
        rw [hlive] at ha; exact Or.inl ⟨x, w, (Ω₁.getLocal?_eq_some_iff_mem_toList x _).mpr hm, (hiff w).mp ha⟩
    · have h2 : 1 ≤ (Ω₁.anons.toList.flatMap (fun p => fv p.2)).count a := by omega
      obtain ⟨⟨u', w⟩, hm, ha⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h2)
      exact Or.inr ⟨u', w, (Ω₁.getAnon?_eq_some_iff_mem_toList u' w).mpr hm, (hiff w).mp ha⟩
  have hnoMix' : Ω'.NoMixedLoans :=
    srelWF_noMixedLoans_of_sub hwf.partialWF.noMixedLoans
      (fun ℓ hr => hr.elim (fun h1 => (hsub_env _ LocalSlot.shrLoans shrLoansInVal ℓ (mem_shrLoansInVal_iff ℓ)
          (fun _ => rfl) (fun _ => rfl) hl2 (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
          (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)) (fun h2 => h2.elim (fun h2' => (hsub_env _ LocalSlot.shrLoans shrLoansInVal ℓ
            (mem_shrLoansInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) hl2 (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
            (Or.inr h2')).elim Or.inl (Or.inr ∘ Or.inl))
          (fun h3 => h3.elim (fun h4 => Or.inr (Or.inr (Or.inl (by
              rw [SymState.getStaticLoan?] at h4 ⊢; rw [hstat_eq] at h4; exact h4))))
            (fun h4 => Or.inr (Or.inr (Or.inr (by simpa [habs_eq] using h4)))))))
      (fun ℓ hr => hr.elim (fun h1 => (hsub_env _ LocalSlot.mutLoans mutLoansInVal ℓ (mem_mutLoansInVal_iff ℓ)
          (fun _ => rfl) (fun _ => rfl) hl1 (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; omega)
          (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)) (fun h2 => h2.elim (fun h2' => (hsub_env _ LocalSlot.mutLoans mutLoansInVal ℓ
            (mem_mutLoansInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) hl1 (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; omega)
            (Or.inr h2')).elim Or.inl (Or.inr ∘ Or.inl))
          (fun h3 => Or.inr (Or.inr (by simpa [habs_eq] using h3)))))
      (fun ℓ hr => hr.elim (fun h1 => (hsub_env _ LocalSlot.mutBorrows mutBorrowsInVal ℓ (mem_mutBorrowsInVal_iff ℓ)
          (fun _ => rfl) (fun _ => rfl) hb1 (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; omega)
          (Or.inl h1)).elim Or.inl (Or.inr ∘ Or.inl)) (fun h2 => h2.elim (fun h2' => (hsub_env _ LocalSlot.mutBorrows mutBorrowsInVal ℓ
            (mem_mutBorrowsInVal_iff ℓ) (fun _ => rfl) (fun _ => rfl) hb1 (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ; have h2 := count_mutBorrowsInVal_plug C v_old ℓ; omega)
            (Or.inr h2')).elim Or.inl (Or.inr ∘ Or.inl))
          (fun h3 => Or.inr (Or.inr (by simpa [habs_eq] using h3)))))
  have hloc_an_wf : (∀ x s, Ω'.getLocal? x = some s → SlotWF krate s) ∧
      (∀ u' w, Ω'.getAnon? u' = some w → ValWF krate false w) := by
    have hnoStack : h_dest.ctx.endsInLoanShr = false ∨ v_new.isLoanShr = false := Or.inr hnotLS
    rcases hrc with ⟨x, v_r, _, hx, rfl, rfl⟩ | ⟨u', v_r, _, hu', rfl, rfl⟩
    · refine ⟨fun y s hy => ?_, fun u'' w hu'' => ?_⟩
      · by_cases hyx : y = x
        · subst hyx; simp only [SymState.getLocal?_setLocal_self, Option.some.injEq] at hy; subst hy
          exact ValWF_plug (hwf.partialWF.localsWF y _ hx) hv_new_WF hnoStack
        · rw [SymState.getLocal?_setLocal_ne _ _ (Ne.symm hyx)] at hy; exact hwf.partialWF.localsWF y s hy
      · have hu''_orig : Ω.getAnon? u'' = some w := hu''
        have hne : u'' ≠ u := fun he => by subst he; simp only [SymState.getAnon?] at hu''_orig; rw [hu''_orig] at hfr; cases hfr
        exact hwf.partialWF.anonsWF u'' w (by rw [← SymState.getAnon?_setAnon_ne Ω v_new hne.symm] at hu''_orig; exact hu''_orig)
    · refine ⟨hwf.partialWF.localsWF, fun u'' w hu'' => ?_⟩
      by_cases huu : u'' = u'
      · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu''; subst hu''
        have hne : u'' ≠ u := fun he => by subst he; simp only [SymState.getAnon?] at hu'; rw [hu'] at hfr; cases hfr
        have hu1 := hwf.partialWF.anonsWF u'' _ (by rw [← SymState.getAnon?_setAnon_ne Ω v_new hne.symm] at hu'; exact hu')
        exact ValWF_plug hu1 hv_new_WF hnoStack
      · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu''
        have hne : u'' ≠ u := fun he => by subst he; simp only [SymState.getAnon?] at hu''; rw [hu''] at hfr; cases hfr
        exact hwf.partialWF.anonsWF u'' w (by rw [← SymState.getAnon?_setAnon_ne Ω v_new hne.symm] at hu''; exact hu'')
  have hsy_bal : ∀ σ, (Ω'.locals.toList.flatMap (fun p => p.2.syms)).count σ +
      (Ω'.anons.toList.flatMap (fun p => symsInVal p.2)).count σ ≤
      (Ω₁.locals.toList.flatMap (fun p => p.2.syms)).count σ +
      (Ω₁.anons.toList.flatMap (fun p => symsInVal p.2)).count σ := fun σ => by
    have hb := cntWrite?_hole_count_bal hread hwrite LocalSlot.syms symsInVal σ (fun _ => rfl)
      (fun C w => by have h1 := count_symsInVal_plug C w σ; have h2 := count_symsInVal_plug C v_old σ; omega)
    have h1 := han_count symsInVal σ
    have hloc : Ω₁.locals = Ω.locals := rfl
    rw [hloc]; omega
  have hpWF : PartialStateWF krate Ω' :=
    { localsWF := hloc_an_wf.1
      anonsWF := hloc_an_wf.2
      absWF := fun A hA => hwf.partialWF.absWF A (by
        show A ∈ (Ω.setAnon Ω.freshAnon v_new).abs
        rw [SymState.setAnon_abs, ← habs_eq]; exact hA)
      allUniqueAbs := hwf.partialWF.allUniqueAbs.of_abs_map_id_eq (by simp [habs_eq])
      parentsWF := hwf.partialWF.parentsWF.of_abs_eq (by rw [habs_eq]; rfl)
      noMixedLoans := hnoMix'
      staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun _ => False) hwf.partialWF.staticLoansWF hnoMix'
        (fun ℓ => by simp only [SymState.getStaticLoan?]; rw [hstat_eq]; rfl)
        (fun ℓ hr => Or.inl (hr.elim (fun h1 => (hsub_env _ LocalSlot.resBorrows resBorrowsInVal ℓ (mem_resBorrowsInVal_iff ℓ)
            (fun _ => rfl) (fun _ => rfl) hb3 (fun C w => by have h1 := count_resBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C v_old ℓ; omega)
            (Or.inl h1)).elim Or.inl Or.inr)
          (fun h2 => (hsub_env _ LocalSlot.resBorrows resBorrowsInVal ℓ (mem_resBorrowsInVal_iff ℓ)
            (fun _ => rfl) (fun _ => rfl) hb3 (fun C w => by have h1 := count_resBorrowsInVal_plug C w ℓ; have h2 := count_resBorrowsInVal_plug C v_old ℓ; omega)
            (Or.inr h2)).elim Or.inl Or.inr)))
        (fun _ _ _ hf => hf)
      uniqueSym := srelWF_uniqueSym_of_le hwf.partialWF.uniqueSym fun σ => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq,
          show Ω'.absCountValSym σ = Ω₁.absCountValSym σ from by simp [SymState.absCountValSym, habs_eq, Ω₁, pushPendingAnon]]
        have hb := hsy_bal σ; dsimp only [Ω₁, pushPendingAnon] at hb ⊢; omega
      uniqueLoanDefs := srelWF_uniqueLoanDefs_of_le hwf.partialWF.uniqueLoanDefs fun ℓ => by
        rw [allLoanDefs_count_eq_mut_add_shr, allLoanDefs_count_eq_mut_add_shr, hML ℓ, hSL ℓ]
        dsimp only [Ω₁, pushPendingAnon]; exact Nat.le_refl _
      uniqueBorrowMut := srelWF_uniqueBorrowMut_of_le hwf.partialWF.uniqueBorrowMut fun ℓ => by
        exact Nat.le_of_eq (by simpa [Ω₁, pushPendingAnon] using hMB ℓ) }
  have hcWF : CountingWF ext Ω' :=
    cntCountingWF_of_counts_abs_eq hwf.countingWF (by rw [habs_eq]; rfl)
      hML hMB (fun ℓ => Nat.le_of_eq (hSL ℓ))
      (fun ℓ hpos => by
        have hback := (shrBorrowsBacked_backed_iff_count ext.shrLoans Ω₁).mp hwf.countingWF.shrBacked.backed ℓ
          (by rw [← hSRB ℓ]; exact hpos)
        rw [← hSL ℓ] at hback; exact hback)
      (fun ℓ hl => by
        have h0 := (cntLocalShrResCount_eq_zero_iff Ω₁ ℓ).mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ hl).1
        have h1 := (cntAnonShrResCount_eq_zero_iff Ω₁ ℓ).mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ hl).2.1
        have hb := hSRB_env ℓ
        exact (cntLocalShrResCount_eq_zero_iff Ω' ℓ).mpr (fun ⟨x, w, hx, hc⟩ => by
          have hm : ℓ ∈ Ω'.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows) :=
            List.mem_flatMap.mpr ⟨(x, .live w), (Ω'.getLocal?_eq_some_iff_mem_toList x _).mp hx,
              List.mem_append.mpr ((mem_shrOrResBorrowsInVal_iff ℓ w).mpr hc)⟩
          have hp := List.count_pos_iff.mpr hm
          dsimp only [Ω₁, pushPendingAnon] at h0 h1 hb; omega))
      (fun ℓ hl => by
        have h0 := (cntLocalShrResCount_eq_zero_iff Ω₁ ℓ).mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ hl).1
        have h1 := (cntAnonShrResCount_eq_zero_iff Ω₁ ℓ).mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ hl).2.1
        have hb := hSRB_env ℓ
        exact (cntAnonShrResCount_eq_zero_iff Ω' ℓ).mpr (fun ⟨u', w, hu', hc⟩ => by
          have hm : ℓ ∈ Ω'.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2) :=
            List.mem_flatMap.mpr ⟨(u', w), (Ω'.getAnon?_eq_some_iff_mem_toList u' w).mp hu',
              List.mem_append.mpr ((mem_shrOrResBorrowsInVal_iff ℓ w).mpr hc)⟩
          have hp := List.count_pos_iff.mpr hm
          dsimp only [Ω₁, pushPendingAnon] at h0 h1 hb; omega))
      (fun σ ρ _ => by dsimp only [projLoanRegionCount]; rw [habs_eq]; rfl)
      (fun σ ρ _ => by
        dsimp only [projBorrowRegionCount]; rw [habs_eq]
        have hb := cntWrite?_hole_sum_bal hread hwrite (LocalSlot.countSymBRegion σ ρ) (SymVal.countSymBRegion σ ρ)
          (fun _ => rfl) (fun C w => by
            have h1 := SymVal.countSymBRegion_plug σ ρ C w; have h2 := SymVal.countSymBRegion_plug σ ρ C v_old; omega)
        have hins := cntSum_extTreeMap_insert Ω.anons (SymVal.countSymBRegion σ ρ) u v_new
        simp only [SymState.setAnon] at hins ⊢; rw [hfr] at hins; dsimp only at hins
        rw [SymVal.countSymBRegion_eq_zero_of_hasBorrows_false hnb_old] at hb
        dsimp only [u, Ω₁, pushPendingAnon, SymState.setAnon] at *; omega)
  exact ⟨hpWF, hcWF⟩

/-- Dropping a single borrow/loan-free value from the tail of `pending` preserves `StateWFWithPending`. -/
theorem StateWFWithPending.drop_noBorrows {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {pre : List SymVal} {v : SymVal}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω (pre ++ [v]))
    (hnoLoans : v.hasLoans = false) (hnoBor : v.hasBorrows = false) :
    StateWFWithPending krate opaqueAdts ext Ω pre := by
  rw [StateWFWithPending, pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon] at hwf
  rw [StateWFWithPending]
  let Ω₀ := pushPendingAnons Ω pre
  let u := Ω₀.freshAnon
  have hfr : Ω₀.AnonFresh u := Ω₀.freshAnon_isFresh
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
  have herase : (Ω₀.setAnon u v).eraseAnon u = Ω₀ := by
    refine SymState.ext rfl ?_ rfl rfl
    apply Std.ExtTreeMap.ext_getElem?; intro k
    by_cases heq : k = u
    · subst heq; simp [SymState.eraseAnon, SymState.setAnon, hfr]
    · simp [SymState.eraseAnon, SymState.setAnon, Std.ExtTreeMap.getElem?_erase, Std.ExtTreeMap.getElem?_insert, Ne.symm heq]
  have hnoLB : v.hasNoLoansOrBorrows = true := by simp [SymVal.hasNoLoansOrBorrows, hnoLoans, hnoBor]
  have hp := srelWF_partialStateWF_eraseAnon hwf.partialWF u
  have hc := hwf.countingWF.eraseAnon (u := u) (v := v) (SymState.getAnon?_setAnon_self Ω₀ u v) hnoLB
  rw [herase] at hp hc
  exact ⟨hp, hc⟩

/-- Shared helper for `EvalRval.refSharedAlloc` and `EvalRval.refTwoPhase`: writing `.loanShr ℓ v`
    at `h` paired with pushing `w_bor` (carrying the single borrow `ℓ` and zero mut/sym/symB occurrences)
    into `pending` preserves `StateWFWithPending`. -/
private theorem StateWFWithPending.refLoanShrCore {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {pending : List SymVal}
    {h : SymHole} {v w_bor : SymVal} {ℓ : LLBC.Loan}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hread : h.read? Ω = some v)
    (hnotLoanShr : v.isLoanShr = false) (hnoLoans : v.hasLoans = false)
    (hnoRes : v.hasResBorrow = false)
    (hnotInShr : h.insideLoanShr = false) (hfresh : Ω.LoanFresh ℓ)
    (hfreshPend : ∀ w ∈ pending, w.containsLoan ℓ = false)
    (hwrite : h.write? Ω (.loanShr ℓ v) = some Ω')
    (hwWF : ValWF krate false w_bor)
    (hwML : mutLoansInVal w_bor = []) (hwSL : shrLoansInVal w_bor = [])
    (hwMB : mutBorrowsInVal w_bor = []) (hwSy : symsInVal w_bor = [])
    (hwSB_r : ∀ σ ρ, w_bor.countSymBRegion σ ρ = 0)
    (hwBor : ∀ ℓ', (shrBorrowsInVal w_bor ++ resBorrowsInVal w_bor).count ℓ' = if ℓ' = ℓ then 1 else 0)
    (hwRes : ∀ ℓ', w_bor.containsBorrowRes ℓ' = true → ℓ' = ℓ) :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ [w_bor]) := by
  rw [StateWFWithPending, pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon]
  have hrp := pushPendingAnons_read?_hole hread pending
  have hwp := pushPendingAnons_write?_hole_comm hread hwrite pending
  let Ωp := pushPendingAnons Ω pending
  let Ωp' := pushPendingAnons Ω' pending
  have hfr_u : Ωp'.AnonFresh Ωp'.freshAnon := Ωp'.freshAnon_isFresh
  have hfr_ℓ : Ωp.LoanFresh ℓ := by
    intro hcon
    suffices hsub : ∀ (Ω₀ : SymState) (ws : List SymVal),
        (∀ w ∈ ws, w.containsLoan ℓ = false) → Ω₀.LoanFresh ℓ → (pushPendingAnons Ω₀ ws).LoanFresh ℓ by
      exact hsub Ω pending hfreshPend hfresh hcon
    intro Ω₀ ws hws hf
    induction ws generalizing Ω₀ with
    | nil => exact hf
    | cons w rest ih =>
      apply ih _ (fun x hx => hws x (.tail _ hx))
      intro hc
      rcases ((pushPendingAnon Ω₀ w).containsLoan_iff_five ℓ).mp hc with h1 | h2 | h3 | h4
      · rcases h1 with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | hA
        · exact hf (SymState.containsLoan_of_containsLoanMut (Or.inl ⟨x, v', hx, hv'⟩))
        · by_cases huu : u = Ω₀.freshAnon
          · subst huu; simp only [pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
            subst hu; have := SymVal.containsLoan_of_containsLoanMut hv'; simp [hws w (.head _)] at this
          · rw [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu
            exact hf (SymState.containsLoan_of_containsLoanMut (Or.inr (Or.inl ⟨u, v', hu, hv'⟩)))
        · exact hf (SymState.containsLoan_of_containsLoanMut (Or.inr (Or.inr hA)))
      · rcases h2 with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | hst | hA
        · exact hf (SymState.containsLoan_of_containsLoanShr (Or.inl ⟨x, v', hx, hv'⟩))
        · by_cases huu : u = Ω₀.freshAnon
          · subst huu; simp only [pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
            subst hu; have := SymVal.containsLoan_of_containsLoanShr hv'; simp [hws w (.head _)] at this
          · rw [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu
            exact hf (SymState.containsLoan_of_containsLoanShr (Or.inr (Or.inl ⟨u, v', hu, hv'⟩)))
        · exact hf (SymState.containsLoan_of_containsLoanShr (Or.inr (Or.inr (Or.inl hst))))
        · exact hf (SymState.containsLoan_of_containsLoanShr (Or.inr (Or.inr (Or.inr hA))))
      · rcases h3 with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | hA
        · exact hf (SymState.containsLoan_of_containsBorrowMut (Or.inl ⟨x, v', hx, hv'⟩))
        · by_cases huu : u = Ω₀.freshAnon
          · subst huu; simp only [pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
            subst hu; have := SymVal.containsLoan_of_containsBorrowMut hv'; simp [hws w (.head _)] at this
          · rw [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu
            exact hf (SymState.containsLoan_of_containsBorrowMut (Or.inr (Or.inl ⟨u, v', hu, hv'⟩)))
        · exact hf (SymState.containsLoan_of_containsBorrowMut (Or.inr (Or.inr hA)))
      · rcases h4 with ⟨x, v', hx, hv'⟩ | ⟨u, v', hu, hv'⟩ | hA
        · exact hf (SymState.containsLoan_of_containsBorrowShrRes (Or.inl ⟨x, v', hx, hv'⟩))
        · by_cases huu : u = Ω₀.freshAnon
          · subst huu; simp only [pushPendingAnon, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu
            subst hu; have := SymVal.containsLoan_of_containsBorrowShrRes hv'; simp [hws w (.head _)] at this
          · rw [pushPendingAnon, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu
            exact hf (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inl ⟨u, v', hu, hv'⟩)))
        · exact hf (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr hA)))
  have hvWF := PartialStateWF_read?_hole hwf.partialWF hrp
  have hl_v := (SymVal.hasLoans_false_iff v).mp hnoLoans
  have hrb_v := SymVal.hasResBorrow_false_imp v hnoRes
  have hΩp'WF : PartialStateWF krate Ωp' :=
    PartialStateWF_write?_hole hwf.partialWF hrp hwp ((ValWF.loanShr_iff ℓ v).mpr ⟨hnotLoanShr, hvWF⟩)
      (Or.inl (SymValCtx.endsInLoanShr_eq_false_of_not_insideLoanShr hnotInShr))
      (fun σ => Or.inl (by simp [symsInVal, collectInVal_loanShr]))
      (fun ℓ' => Or.inl (by simp [mutLoansInVal, collectInVal_loanShr]))
      (fun ℓ' => by
        by_cases hEq : ℓ' = ℓ
        · subst hEq; right; exact ⟨hfr_ℓ, by simp [shrLoansInVal, collectInVal_loanShr, hl_v.2]⟩
        · left; simp [shrLoansInVal, collectInVal_loanShr, Ne.symm hEq])
      (fun ℓ' => Or.inl (by simp [mutBorrowsInVal, collectInVal_loanShr]))
      (fun ℓ' hc => by
        simp only [SymVal.containsLoanShr, Bool.or_eq_true, beq_iff_eq] at hc
        have hm0 : ∀ ℓ₀, v.containsLoanMut ℓ₀ = false := fun ℓ₀ => by
          cases hc_m : v.containsLoanMut ℓ₀ with | false => rfl | true =>
          have hm := (mem_mutLoansInVal_iff ℓ₀ v).mpr hc_m; rw [hl_v.1] at hm; cases hm
        have hm_shr : ∀ ℓ₀, v.containsLoanShr ℓ₀ = true →
            v.containsLoanMut ℓ₀ = false ∧ v.containsBorrowMut ℓ₀ = false ∧
            ¬ Ωp.containsLoanMut ℓ₀ ∧ ¬ Ωp.containsBorrowMut ℓ₀ := fun ℓ₀ hcv => by
          have hmem := srelWF_hole_read?_contains_env hrp (SymVal.containsLoanShr ℓ₀) shrLoansInVal ℓ₀
            (fun w => mem_shrLoansInVal_iff ℓ₀ w)
            (fun C hm => (mem_shrLoansInVal_plug C v ℓ₀).mpr (Or.inr hm)) hcv
          have hs_p : Ωp.containsLoanShr ℓ₀ :=
            hmem.elim (fun ⟨x, w, hx, hcw⟩ => Or.inl ⟨x, w, hx, hcw⟩)
              (fun ⟨u', w, hu', hcw⟩ => Or.inr (Or.inl ⟨u', w, hu', hcw⟩))
          have hnm := hwf.partialWF.noMixedLoans ℓ₀ hs_p
          refine ⟨hm0 ℓ₀, ?_, hnm.1, hnm.2⟩
          cases hc_b : v.containsBorrowMut ℓ₀ with | false => rfl | true =>
          have hmb := srelWF_hole_read?_contains_env hrp (SymVal.containsBorrowMut ℓ₀) mutBorrowsInVal ℓ₀
            (fun w => mem_mutBorrowsInVal_iff ℓ₀ w)
            (fun C hm => (mem_mutBorrowsInVal_plug C v ℓ₀).mpr (Or.inr hm)) hc_b
          exact absurd (hmb.elim (fun ⟨x, w, hx, hcw⟩ => Or.inl ⟨x, w, hx, hcw⟩)
            (fun ⟨u', w, hu', hcw⟩ => Or.inr (Or.inl ⟨u', w, hu', hcw⟩))) hnm.2
        rcases hc with rfl | hcv
        · have hb0 : v.containsBorrowMut ℓ' = false := by
            cases hc_b : v.containsBorrowMut ℓ' with | false => rfl | true =>
            have hmb := srelWF_hole_read?_contains_env hrp (SymVal.containsBorrowMut ℓ') mutBorrowsInVal ℓ'
              (fun w => mem_mutBorrowsInVal_iff ℓ' w)
              (fun C hm => (mem_mutBorrowsInVal_plug C v ℓ').mpr (Or.inr hm)) hc_b
            exact absurd (SymState.containsLoan_of_containsBorrowMut
              (hmb.elim (fun ⟨x, w, hx, hcw⟩ => Or.inl ⟨x, w, hx, hcw⟩)
                (fun ⟨u', w, hu', hcw⟩ => Or.inr (Or.inl ⟨u', w, hu', hcw⟩)))) hfr_ℓ
          exact ⟨by simp [SymVal.containsLoanMut, hm0 ℓ'], by simp [SymVal.containsBorrowMut, hb0],
            Or.inr ⟨hfr_ℓ.not_containsLoanMut, hfr_ℓ.not_containsBorrowMut⟩⟩
        · obtain ⟨_, hvb, hnm1, hnm2⟩ := hm_shr ℓ' hcv
          exact ⟨by simp [SymVal.containsLoanMut, hm0 ℓ'], by simp [SymVal.containsBorrowMut, hvb],
            Or.inr ⟨hnm1, hnm2⟩⟩)
      (fun ℓ' hor => by
        rcases hor with hc | hc
        · simp [SymVal.containsLoanMut] at hc; exact Or.inl hc
        · simp [SymVal.containsBorrowMut] at hc; exact Or.inr (Or.inl hc))
      (fun ℓ' hc => by
        simp [SymVal.containsBorrowRes] at hc
        have hm := (mem_resBorrowsInVal_iff ℓ' v).mpr hc; rw [hrb_v] at hm; cases hm)
  have habs_p : Ωp'.abs = Ωp.abs := SymHole.write?_abs_eq hwp
  have hstat_p : Ωp'.staticLoans = Ωp.staticLoans := SymHole.write?_staticLoans_eq hwp
  let u := Ωp'.freshAnon
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr_u
  have han_count : ∀ (fv : SymVal → List Nat) (a : Nat),
      ((Ωp'.setAnon u w_bor).anons.toList.flatMap (fun p => fv p.2)).count a =
      (Ωp'.anons.toList.flatMap (fun p => fv p.2)).count a + (fv w_bor).count a := fun fv a => by
    have hins := count_flatMap_extTreeMap_insert Ωp'.anons fv u w_bor a
    simp only [SymState.setAnon]; rw [hfr_u] at hins; dsimp only at hins; omega
  have hbal_env : ∀ (fs : LocalSlot → List Nat) (fv : SymVal → List Nat) (a : Nat),
      (∀ w, fs (.live w) = fv w) →
      (∀ (C : SymValCtx) (w : SymVal), (fv (C.plug w)).count a + (fv v).count a = (fv (C.plug v)).count a + (fv w).count a) →
      ((Ωp'.setAnon u w_bor).locals.toList.flatMap (fun p => fs p.2)).count a +
        ((Ωp'.setAnon u w_bor).anons.toList.flatMap (fun p => fv p.2)).count a +
        (fv v).count a =
      (Ωp.locals.toList.flatMap (fun p => fs p.2)).count a +
        (Ωp.anons.toList.flatMap (fun p => fv p.2)).count a +
        (fv (.loanShr ℓ v)).count a +
        (fv w_bor).count a := fun fs fv a hlive hplug => by
    have hbal := cntWrite?_hole_count_bal hrp hwp fs fv a hlive hplug
    have hloc : (Ωp'.setAnon u w_bor).locals = Ωp'.locals := rfl
    have h1 := han_count fv a
    rw [hloc, h1]; dsimp only [Ωp, Ωp'] at *; omega
  have hML : ∀ ℓ', (Ωp'.setAnon u w_bor).allMutLoans.count ℓ' = Ωp.allMutLoans.count ℓ' := fun ℓ' => by
    rw [count_allMutLoans_eq, count_allMutLoans_eq, show (Ωp'.setAnon u w_bor).abs = Ωp.abs from habs_p]
    have hb := hbal_env LocalSlot.mutLoans mutLoansInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_mutLoansInVal_plug C w ℓ'; have h2 := count_mutLoansInVal_plug C v ℓ'; omega)
    rw [mutLoansInVal_loanShr, hwML, List.count_nil] at hb
    dsimp only [Ωp, Ωp'] at hb ⊢; omega
  have hMB : ∀ ℓ', (Ωp'.setAnon u w_bor).allMutBorrows.count ℓ' = Ωp.allMutBorrows.count ℓ' := fun ℓ' => by
    rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq, show (Ωp'.setAnon u w_bor).abs = Ωp.abs from habs_p]
    have hb := hbal_env LocalSlot.mutBorrows mutBorrowsInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_mutBorrowsInVal_plug C w ℓ'; have h2 := count_mutBorrowsInVal_plug C v ℓ'; omega)
    rw [mutBorrowsInVal_loanShr, hwMB, List.count_nil] at hb
    dsimp only [Ωp, Ωp'] at hb ⊢; omega
  have hSL : ∀ ℓ', (Ωp'.setAnon u w_bor).allShrLoans.count ℓ' =
      Ωp.allShrLoans.count ℓ' + if ℓ' = ℓ then 1 else 0 := fun ℓ' => by
    rw [count_allShrLoans_eq, count_allShrLoans_eq, show (Ωp'.setAnon u w_bor).abs = Ωp.abs from habs_p,
      show (Ωp'.setAnon u w_bor).staticLoans = Ωp.staticLoans from hstat_p]
    have hb := hbal_env LocalSlot.shrLoans shrLoansInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_shrLoansInVal_plug C w ℓ'; have h2 := count_shrLoansInVal_plug C v ℓ'; omega)
    have hls : (shrLoansInVal (.loanShr ℓ v)).count ℓ' = (if ℓ' = ℓ then 1 else 0) + (shrLoansInVal v).count ℓ' := by
      rw [shrLoansInVal_loanShr, List.count_cons]; by_cases h : ℓ' = ℓ <;> simp [h, Ne.symm]; omega
    have hwb : (shrLoansInVal w_bor).count ℓ' = 0 := by rw [hwSL]; rfl
    rw [hls, hwb] at hb
    dsimp only [Ωp, Ωp'] at hb ⊢; omega
  have hSRB_env : ∀ ℓ',
      ((Ωp'.setAnon u w_bor).locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ' +
      ((Ωp'.setAnon u w_bor).anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ' =
      (Ωp.locals.toList.flatMap (fun p => p.2.shrBorrows ++ p.2.resBorrows)).count ℓ' +
      (Ωp.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ' +
      (if ℓ' = ℓ then 1 else 0) := fun ℓ' => by
    have hb := hbal_env (fun s => s.shrBorrows ++ s.resBorrows) (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ'
      (fun _ => rfl) (fun C w => by
        have h1 := count_shrBorrowsInVal_plug C w ℓ'; have h2 := count_resBorrowsInVal_plug C w ℓ'
        have h3 := count_shrBorrowsInVal_plug C v ℓ'; have h4 := count_resBorrowsInVal_plug C v ℓ'
        simp only [List.count_append] at *; omega)
    have h1 : (shrBorrowsInVal (.loanShr ℓ v) ++ resBorrowsInVal (.loanShr ℓ v)).count ℓ' =
        (shrBorrowsInVal v ++ resBorrowsInVal v).count ℓ' := by
      rw [shrBorrowsInVal_loanShr, resBorrowsInVal_loanShr]
    have h2 := hwBor ℓ'
    rw [h1, h2] at hb
    dsimp only [Ωp, Ωp'] at hb ⊢; omega
  have hSRB : ∀ ℓ', (Ωp'.setAnon u w_bor).allShrResBorrows.count ℓ' =
      Ωp.allShrResBorrows.count ℓ' + if ℓ' = ℓ then 1 else 0 := fun ℓ' => by
    rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq, show (Ωp'.setAnon u w_bor).abs = Ωp.abs from habs_p]
    have hb := hSRB_env ℓ'; omega
  have hrb_bal : ∀ ℓ',
      ((Ωp'.setAnon u w_bor).locals.toList.flatMap (fun p => p.2.resBorrows)).count ℓ' +
      ((Ωp'.setAnon u w_bor).anons.toList.flatMap (fun p => resBorrowsInVal p.2)).count ℓ' =
      (Ωp.locals.toList.flatMap (fun p => p.2.resBorrows)).count ℓ' +
      (Ωp.anons.toList.flatMap (fun p => resBorrowsInVal p.2)).count ℓ' +
      (resBorrowsInVal w_bor).count ℓ' := fun ℓ' => by
    have hb := hbal_env LocalSlot.resBorrows resBorrowsInVal ℓ' (fun _ => rfl)
      (fun C w => by have h1 := count_resBorrowsInVal_plug C w ℓ'; have h2 := count_resBorrowsInVal_plug C v ℓ'; omega)
    rw [resBorrowsInVal_loanShr] at hb
    dsimp only [Ωp, Ωp'] at hb ⊢; omega
  have hPB : ∀ σ ρ, projBorrowRegionCount (Ωp'.setAnon u w_bor) σ ρ = projBorrowRegionCount Ωp σ ρ := fun σ ρ => by
    dsimp only [projBorrowRegionCount]; rw [show (Ωp'.setAnon u w_bor).abs = Ωp.abs from habs_p]
    have hbal := cntWrite?_hole_sum_bal hrp hwp (LocalSlot.countSymBRegion σ ρ) (SymVal.countSymBRegion σ ρ)
      (fun _ => rfl) (fun C w => by
        have h1 := SymVal.countSymBRegion_plug σ ρ C w; have h2 := SymVal.countSymBRegion_plug σ ρ C v; omega)
    have hins := cntSum_extTreeMap_insert Ωp'.anons (SymVal.countSymBRegion σ ρ) u w_bor
    simp only [SymState.setAnon] at hins ⊢; rw [hfr_u] at hins; dsimp only at hins
    have hls0 : (SymVal.loanShr ℓ v).countSymBRegion σ ρ = v.countSymBRegion σ ρ := by
      rw [symVal_countSymBRegion_loanShr]
    rw [hls0] at hbal; rw [hwSB_r σ ρ] at hins
    dsimp only [Ωp, Ωp'] at hbal hins ⊢; omega
  have hnotExtShr : ℓ ∉ ext.shrLoans := fun hl => by
    obtain ⟨A, hA, _, hcA⟩ := hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ hl
    exact hfr_ℓ (SymState.containsLoan_of_containsBorrowShrRes (Or.inr (Or.inr ⟨A, hA, hcA⟩)))
  have hnoMix'' : (Ωp'.setAnon u w_bor).NoMixedLoans := by
    intro ℓ' hs
    rw [← mem_allShrLoans_iff_containsLoanShr, ← List.count_pos_iff, hSL ℓ'] at hs
    by_cases he : ℓ' = ℓ
    · subst he
      exact ⟨fun hm => hfr_ℓ (SymState.containsLoan_of_containsLoanMut ((mem_allMutLoans_iff_containsLoanMut Ωp ℓ').mp
          (List.count_pos_iff.mp (hML ℓ' ▸ List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ').mpr hm))))),
        fun hb => hfr_ℓ (SymState.containsLoan_of_containsBorrowMut ((mem_allMutBorrows_iff_containsBorrowMut Ωp ℓ').mp
          (List.count_pos_iff.mp (hMB ℓ' ▸ List.count_pos_iff.mpr ((mem_allMutBorrows_iff_containsBorrowMut _ ℓ').mpr hb)))))⟩
    · simp only [he, ↓reduceIte, Nat.add_zero, List.count_pos_iff, mem_allShrLoans_iff_containsLoanShr] at hs
      have hnm := hwf.partialWF.noMixedLoans ℓ' hs
      exact ⟨fun hm => hnm.1 ((mem_allMutLoans_iff_containsLoanMut Ωp ℓ').mp (List.count_pos_iff.mp
          (hML ℓ' ▸ List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ').mpr hm)))),
        fun hb => hnm.2 ((mem_allMutBorrows_iff_containsBorrowMut Ωp ℓ').mp (List.count_pos_iff.mp
          (hMB ℓ' ▸ List.count_pos_iff.mpr ((mem_allMutBorrows_iff_containsBorrowMut _ ℓ').mpr hb))))⟩
  have hnotStat_ℓ : (Ωp'.setAnon u w_bor).getStaticLoan? ℓ = none := by
    have h0 : Ωp.getStaticLoan? ℓ = none := by
      cases hs : Ωp.getStaticLoan? ℓ with
      | none => rfl
      | some ty => exfalso; exact hfr_ℓ (SymState.containsLoan_of_containsLoanShr (Or.inr (Or.inr (Or.inl (by simp [hs])))))
    change (Ωp'.staticLoans)[ℓ]? = none; rw [hstat_p]; exact h0
  have hpWF : PartialStateWF krate (Ωp'.setAnon u w_bor) :=
    { localsWF := hΩp'WF.localsWF
      anonsWF := fun u' w hu' => by
        by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact hwWF
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact hΩp'WF.anonsWF u' w hu'
      absWF := by simpa [SymState.setAnon_abs, habs_p] using hwf.partialWF.absWF
      allUniqueAbs := hΩp'WF.allUniqueAbs
      parentsWF := hΩp'WF.parentsWF.of_abs_eq rfl
      noMixedLoans := hnoMix''
      staticLoansWF := srelWF_staticLoansWF_of_sub (Pr := fun ℓ' => ℓ' = ℓ) hwf.partialWF.staticLoansWF hnoMix''
        (fun ℓ' => by change Ωp'.staticLoans[ℓ']? = Ωp.staticLoans[ℓ']?; rw [hstat_p])
        (fun ℓ' hr => by
          by_cases hres_w : w_bor.containsBorrowRes ℓ' = true
          · exact Or.inr (hwRes ℓ' hres_w)
          · have hcw0 : (resBorrowsInVal w_bor).count ℓ' = 0 :=
              List.count_eq_zero.mpr (mt (mem_resBorrowsInVal_iff ℓ' w_bor).mp (by simp [hres_w]))
            have hpos : 1 ≤ ((Ωp'.setAnon u w_bor).locals.toList.flatMap (fun p => p.2.resBorrows)).count ℓ' +
                ((Ωp'.setAnon u w_bor).anons.toList.flatMap (fun p => resBorrowsInVal p.2)).count ℓ' := by
              rcases hr with ⟨x, w, hx, hc⟩ | ⟨u', w, hu', hc⟩
              · have hm : ℓ' ∈ (Ωp'.setAnon u w_bor).locals.toList.flatMap (fun p => p.2.resBorrows) :=
                  List.mem_flatMap.mpr ⟨(x, .live w), ((Ωp'.setAnon u w_bor).getLocal?_eq_some_iff_mem_toList x _).mp hx,
                    (mem_resBorrowsInVal_iff ℓ' w).mpr hc⟩
                have := List.count_pos_iff.mpr hm; omega
              · have hm : ℓ' ∈ (Ωp'.setAnon u w_bor).anons.toList.flatMap (fun p => resBorrowsInVal p.2) :=
                  List.mem_flatMap.mpr ⟨(u', w), ((Ωp'.setAnon u w_bor).getAnon?_eq_some_iff_mem_toList u' w).mp hu',
                    (mem_resBorrowsInVal_iff ℓ' w).mpr hc⟩
                have := List.count_pos_iff.mpr hm; omega
            rw [hrb_bal ℓ', hcw0, Nat.add_zero] at hpos
            dsimp only [Ωp] at hpos
            apply Or.inl
            by_cases h1 : 1 ≤ ((pushPendingAnons Ω pending).locals.toList.flatMap (fun p => p.2.resBorrows)).count ℓ'
            · obtain ⟨⟨y, s⟩, hm, hy⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h1)
              cases s with | dead _ => simp [LocalSlot.resBorrows] at hy | live w' =>
              exact Or.inl ⟨y, w', ((pushPendingAnons Ω pending).getLocal?_eq_some_iff_mem_toList y _).mpr hm, (mem_resBorrowsInVal_iff ℓ' w').mp hy⟩
            · have h2 : 1 ≤ ((pushPendingAnons Ω pending).anons.toList.flatMap (fun p => resBorrowsInVal p.2)).count ℓ' := by omega
              obtain ⟨⟨u', w'⟩, hm, hy⟩ := List.mem_flatMap.mp (List.count_pos_iff.mp h2)
              exact Or.inr ⟨u', w', ((pushPendingAnons Ω pending).getAnon?_eq_some_iff_mem_toList u' w').mpr hm, (mem_resBorrowsInVal_iff ℓ' w').mp hy⟩)
        (fun ℓ' ty' hst he => by
          subst he; change (pushPendingAnons Ω pending).staticLoans[ℓ']? = some ty' at hst
          change Ωp'.staticLoans[ℓ']? = none at hnotStat_ℓ; rw [hstat_p] at hnotStat_ℓ
          dsimp only [Ωp] at hnotStat_ℓ; rw [hst] at hnotStat_ℓ; cases hnotStat_ℓ)
      uniqueSym := srelWF_uniqueSym_of_le hwf.partialWF.uniqueSym fun σ => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have hb := hbal_env LocalSlot.syms symsInVal σ (fun _ => rfl)
          (fun C w => by have h1 := count_symsInVal_plug C w σ; have h2 := count_symsInVal_plug C v σ; omega)
        rw [symsInVal_loanShr, hwSy, List.count_nil, Nat.add_zero] at hb
        have hab : (Ωp'.setAnon u w_bor).absCountValSym σ = (pushPendingAnons Ω pending).absCountValSym σ := by
          simp [SymState.absCountValSym, habs_p, Ωp]
        dsimp only [Ωp, Ωp'] at hb ⊢; rw [hab]; omega
      uniqueLoanDefs := by
        rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one]; intro ℓ'
        rw [allLoanDefs_count_eq_mut_add_shr, hML ℓ', hSL ℓ']
        have huni := (nodup_iff_count_le_one _).mp hwf.partialWF.uniqueLoanDefs ℓ'
        rw [allLoanDefs_count_eq_mut_add_shr] at huni
        by_cases he : ℓ' = ℓ
        · subst he
          have hm0 : Ωp.allMutLoans.count ℓ' = 0 :=
            List.count_eq_zero.mpr (mt (mem_allMutLoans_iff_containsLoanMut Ωp ℓ').mp (fun h => hfr_ℓ (SymState.containsLoan_of_containsLoanMut h)))
          have hs0 : Ωp.allShrLoans.count ℓ' = 0 :=
            List.count_eq_zero.mpr (mt (mem_allShrLoans_iff_containsLoanShr Ωp ℓ').mp (fun h => hfr_ℓ (SymState.containsLoan_of_containsLoanShr h)))
          simp only [↓reduceIte]; omega
        · simp only [he, ↓reduceIte, Nat.add_zero]
          dsimp only [Ωp] at huni ⊢; omega
      uniqueBorrowMut := by
        rw [SymState.uniqueBorrowMut_iff_nodup_allMutBorrows, nodup_iff_count_le_one]; intro ℓ'
        rw [hMB ℓ']
        exact (nodup_iff_count_le_one _).mp ((SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ωp).mp hwf.partialWF.uniqueBorrowMut) ℓ' }
  have hcWF : CountingWF ext (Ωp'.setAnon u w_bor) :=
    { shrBacked :=
        { extShrNodup := hwf.countingWF.shrBacked.extShrNodup
          extShrDisjMut := fun ℓ' hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ').mpr hm)
            rw [hML ℓ'] at hp
            exact hwf.countingWF.shrBacked.extShrDisjMut ℓ' hl ((mem_allMutLoans_iff_containsLoanMut Ωp ℓ').mp (List.count_pos_iff.mp hp))
          extShrDisjShr := fun ℓ' hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ').mpr hs)
            rw [hSL ℓ'] at hp
            by_cases he : ℓ' = ℓ
            · subst he; exact hnotExtShr hl
            · simp only [he, ↓reduceIte, Nat.add_zero] at hp
              exact hwf.countingWF.shrBacked.extShrDisjShr ℓ' hl ((mem_allShrLoans_iff_containsLoanShr Ωp ℓ').mp (List.count_pos_iff.mp hp))
          extShrInNonEndAbs := fun ℓ' hl => by simpa [habs_p] using hwf.countingWF.shrBacked.extShrInNonEndAbs ℓ' hl
          extShrNotOutside := fun ℓ' hl => by
            have h0 := (cntLocalShrResCount_eq_zero_iff Ωp ℓ').mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ' hl).1
            have h1 := (cntAnonShrResCount_eq_zero_iff Ωp ℓ').mpr (hwf.countingWF.shrBacked.extShrNotOutside ℓ' hl).2.1
            have hb := hSRB_env ℓ'
            have hne : ℓ' ≠ ℓ := fun he => hnotExtShr (he ▸ hl)
            simp only [hne, ↓reduceIte, Nat.add_zero] at hb
            dsimp only [Ωp, Ωp'] at h0 h1 hb ⊢
            exact ⟨(cntLocalShrResCount_eq_zero_iff _ ℓ').mp (by omega),
                   (cntAnonShrResCount_eq_zero_iff _ ℓ').mp (by omega),
                   by dsimp only [Ωp, Ωp'] at *; rw [SymState.setAnon_abs, habs_p]; exact (hwf.countingWF.shrBacked.extShrNotOutside ℓ' hl).2.2⟩
          backed := (shrBorrowsBacked_backed_iff_count ext.shrLoans _).mpr fun ℓ' hpos => by
            rw [hSL ℓ']; rw [hSRB ℓ'] at hpos
            by_cases he : ℓ' = ℓ
            · subst he; simp only [↓reduceIte]; omega
            · simp only [he, ↓reduceIte, Nat.add_zero] at hpos ⊢
              exact (shrBorrowsBacked_backed_iff_count ext.shrLoans Ωp).mp hwf.countingWF.shrBacked.backed ℓ' hpos }
      mutCons :=
        { extNodup := hwf.countingWF.mutCons.extNodup
          extDisjMut := fun ℓ' hl hm => by
            have hp := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut _ ℓ').mpr hm)
            rw [hML ℓ'] at hp
            exact hwf.countingWF.mutCons.extDisjMut ℓ' hl ((mem_allMutLoans_iff_containsLoanMut Ωp ℓ').mp (List.count_pos_iff.mp hp))
          extDisjShr := fun ℓ' hl hs => by
            have hp := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ').mpr hs)
            rw [hSL ℓ'] at hp
            by_cases he : ℓ' = ℓ
            · subst he; exact hwf.countingWF.mutCons.loanFresh_not_mem_extLoans hfr_ℓ hl
            · simp only [he, ↓reduceIte, Nat.add_zero] at hp
              exact hwf.countingWF.mutCons.extDisjShr ℓ' hl ((mem_allShrLoans_iff_containsLoanShr Ωp ℓ').mp (List.count_pos_iff.mp hp))
          countEq := fun ℓ' => by
            dsimp only [mutBorrowCount, mutLoanCount]; rw [hMB ℓ', hML ℓ']
            exact hwf.countingWF.mutCons.countEq ℓ'
          loanCountLe := fun ℓ' => by
            dsimp only [mutLoanCount]; rw [hML ℓ']
            exact hwf.countingWF.mutCons.loanCountLe ℓ' }
      projCov :=
        { maskWF := fun A hA => hwf.countingWF.projCov.maskWF A (by simpa [habs_p] using hA)
          extProjNodup := hwf.countingWF.projCov.extProjNodup
          extProjNoErased := hwf.countingWF.projCov.extProjNoErased
          extProjDisjLoan := fun p hp => by simpa [projLoanRegionCount, habs_p] using hwf.countingWF.projCov.extProjDisjLoan p hp
          extProjInNonEndAbs := fun p hp => by simpa [habs_p] using hwf.countingWF.projCov.extProjInNonEndAbs p hp
          conservation := fun σ ρ hne => by
            dsimp only [ProjRegionConservation]
            rw [show projLoanRegionCount (Ωp'.setAnon u w_bor) σ ρ = projLoanRegionCount Ωp σ ρ from by
                dsimp only [projLoanRegionCount]; rw [show (Ωp'.setAnon u w_bor).abs = Ωp.abs from habs_p],
              hPB σ ρ]
            exact hwf.countingWF.projCov.conservation σ ρ hne }
      extMutShrDisj := hwf.countingWF.extMutShrDisj }
  exact ⟨hpWF, hcWF⟩

/-- `SymHole.write? Ω (.loanShr ℓ v)` paired with pushing `.borrowShr ℓ ty` (`EvalRval.refSharedAlloc`). -/
theorem StateWFWithPending.refSharedAlloc {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {pending : List SymVal}
    {h : SymHole} {v : SymVal} {ℓ : LLBC.Loan} {ty : SymTy}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hread : h.read? Ω = some v)
    (hnotLoanShr : v.isLoanShr = false) (hnoLoans : v.hasLoans = false)
    (hnoRes : v.hasResBorrow = false)
    (hnotInShr : h.insideLoanShr = false) (hfresh : Ω.LoanFresh ℓ)
    (hfreshPend : ∀ w ∈ pending, w.containsLoan ℓ = false)
    (hwrite : h.write? Ω (.loanShr ℓ v) = some Ω') :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ [.borrowShr ℓ ty]) :=
  StateWFWithPending.refLoanShrCore hwf hread hnotLoanShr hnoLoans hnoRes hnotInShr
    hfresh hfreshPend hwrite (ValWF.borrowShr ℓ ty)
    (mutLoansInVal_leaf _ trivial)
    (shrLoansInVal_leaf _ trivial)
    (mutBorrowsInVal_leaf _ trivial)
    (symsInVal_leaf _ trivial)
    (symVal_countSymBRegion_leaf _ trivial)
    (fun ℓ' => by
      rw [shrBorrowsInVal_borrowShr, resBorrowsInVal_leaf _ trivial, List.append_nil, List.count_cons, List.count_nil]
      by_cases he : ℓ' = ℓ <;> simp [he, Ne.symm])
    (fun ℓ' hc => by simp [SymVal.containsBorrowRes] at hc)

/-- `SymHole.write? Ω (.loanShr ℓ v)` paired with pushing `.borrowRes ℓ ty` (`EvalRval.refTwoPhase`). -/
theorem StateWFWithPending.refTwoPhase {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω Ω' : SymState} {pending : List SymVal}
    {h : SymHole} {v : SymVal} {ℓ : LLBC.Loan} {ty : SymTy}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω pending)
    (hread : h.read? Ω = some v)
    (hnotLoanShr : v.isLoanShr = false) (hnoLoans : v.hasLoans = false)
    (hnoRes : v.hasResBorrow = false)
    (hnotInShr : h.insideLoanShr = false) (hfresh : Ω.LoanFresh ℓ)
    (hfreshPend : ∀ w ∈ pending, w.containsLoan ℓ = false)
    (hwrite : h.write? Ω (.loanShr ℓ v) = some Ω') :
    StateWFWithPending krate opaqueAdts ext Ω' (pending ++ [.borrowRes ℓ ty]) :=
  StateWFWithPending.refLoanShrCore hwf hread hnotLoanShr hnoLoans hnoRes hnotInShr
    hfresh hfreshPend hwrite ((ValWF.borrowRes_iff ℓ ty).mpr rfl)
    (mutLoansInVal_leaf _ trivial)
    (shrLoansInVal_leaf _ trivial)
    (mutBorrowsInVal_leaf _ trivial)
    (symsInVal_leaf _ trivial)
    (symVal_countSymBRegion_leaf _ trivial)
    (fun ℓ' => by
      rw [shrBorrowsInVal_leaf _ trivial, resBorrowsInVal_borrowRes, List.nil_append, List.count_cons, List.count_nil]
      by_cases he : ℓ' = ℓ <;> simp [he, Ne.symm])
    (fun ℓ' hc => by simpa [SymVal.containsBorrowRes, beq_iff_eq] using hc)

/-- Direct `setAnon` drop of a copyable (`hasLoans = false ∧ hasMutOrResBorrows = false ∧ countSymBRegion = 0`)
    value at fresh key `u`, preserving `StateWF`. -/
theorem StateWF.setAnon_fresh_drop_copyable {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω₀ : SymState} {u : LLBC.Unnamed} {v : SymVal}
    (hwf : StateWF krate opaqueAdts ext (Ω₀.setAnon u v))
    (hfr : Ω₀.AnonFresh u)
    (hnoLoans : v.hasLoans = false)
    (hnoMut : v.hasMutOrResBorrows = false)
    (hnoSymB : ∀ σ ρ, v.countSymBRegion σ ρ = 0) :
    StateWF krate opaqueAdts ext Ω₀ := by
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
  have herase : (Ω₀.setAnon u v).eraseAnon u = Ω₀ := by
    refine SymState.ext rfl ?_ rfl rfl
    apply Std.ExtTreeMap.ext_getElem?; intro k
    by_cases heq : k = u
    · subst heq; simp [SymState.eraseAnon, SymState.setAnon, hfr]
    · simp [SymState.eraseAnon, SymState.setAnon, Std.ExtTreeMap.getElem?_erase,
        Std.ExtTreeMap.getElem?_insert, Ne.symm heq]
  have hp := srelWF_partialStateWF_eraseAnon hwf.partialWF u
  rw [herase] at hp
  have hl := (SymVal.hasLoans_false_iff v).mp hnoLoans
  have hmb_rb := hasMutOrResBorrows_false_imp v hnoMut
  have han_count : ∀ (fv : SymVal → List Nat) (a : Nat),
      ((Ω₀.setAnon u v).anons.toList.flatMap (fun p => fv p.2)).count a =
      (Ω₀.anons.toList.flatMap (fun p => fv p.2)).count a + (fv v).count a := fun fv a => by
    have hins := count_flatMap_extTreeMap_insert Ω₀.anons fv u v a
    simp only [SymState.setAnon]; rw [hfr] at hins; dsimp only at hins; omega
  have hc : CountingWF ext Ω₀ :=
    cntCountingWF_of_counts_abs_eq hwf.countingWF rfl
      (fun ℓ => by
        rw [count_allMutLoans_eq, count_allMutLoans_eq, han_count mutLoansInVal ℓ, hl.1, List.count_nil, Nat.add_zero]; rfl)
      (fun ℓ => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq,
          han_count mutBorrowsInVal ℓ, hmb_rb.1, List.count_nil, Nat.add_zero]; rfl)
      (fun ℓ => by
        rw [count_allShrLoans_eq, count_allShrLoans_eq, han_count shrLoansInVal ℓ, hl.2, List.count_nil, Nat.add_zero]; rfl)
      (fun ℓ hpos => by
        have hSL_eq : Ω₀.allShrLoans.count ℓ = (Ω₀.setAnon u v).allShrLoans.count ℓ := by
          rw [count_allShrLoans_eq, count_allShrLoans_eq, han_count shrLoansInVal ℓ, hl.2, List.count_nil, Nat.add_zero]; rfl
        have hSRB_le : Ω₀.allShrResBorrows.count ℓ ≤ (Ω₀.setAnon u v).allShrResBorrows.count ℓ := by
          rw [count_allShrResBorrows_eq, count_allShrResBorrows_eq,
            han_count (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ]
          simp [SymState.setAnon]
        rw [hSL_eq]
        exact (shrBorrowsBacked_backed_iff_count ext.shrLoans (Ω₀.setAnon u v)).mp hwf.countingWF.shrBacked.backed ℓ (by omega))
      (fun ℓ hl_ext => (cntLocalShrResCount_eq_zero_iff (Ω₀.setAnon u v) ℓ).mpr
        (hwf.countingWF.shrBacked.extShrNotOutside ℓ hl_ext).1)
      (fun ℓ hl_ext => by
        have h1 := (cntAnonShrResCount_eq_zero_iff (Ω₀.setAnon u v) ℓ).mpr
          (hwf.countingWF.shrBacked.extShrNotOutside ℓ hl_ext).2.1
        change (Ω₀.anons.toList.flatMap (fun p => shrBorrowsInVal p.2 ++ resBorrowsInVal p.2)).count ℓ = 0
        have := han_count (fun w => shrBorrowsInVal w ++ resBorrowsInVal w) ℓ
        change ((Ω₀.setAnon u v).anons.toList.flatMap _).count ℓ = _ at this
        omega)
      (fun _ _ _ => rfl)
      (fun σ ρ _ => by
        dsimp only [projBorrowRegionCount]
        have hins := cntSum_extTreeMap_insert Ω₀.anons (SymVal.countSymBRegion σ ρ) u v
        simp only [SymState.setAnon] at hins ⊢; rw [hfr, hnoSymB σ ρ] at hins; dsimp only at hins; omega)
  exact ⟨hp, hc⟩

/-- Drop a copyable (`hasLoans = false ∧ hasMutOrResBorrows = false ∧ countSymBRegion = 0`)
    value from the tail of `pending`, preserving `StateWFWithPending`. -/
theorem StateWFWithPending.drop_copyable {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {Ω : SymState} {pre : List SymVal} {v : SymVal}
    (hwf : StateWFWithPending krate opaqueAdts ext Ω (pre ++ [v]))
    (hnoLoans : v.hasLoans = false)
    (hnoMut : v.hasMutOrResBorrows = false)
    (hnoSymB : ∀ σ ρ, v.countSymBRegion σ ρ = 0) :
    StateWFWithPending krate opaqueAdts ext Ω pre := by
  rw [StateWFWithPending, pushPendingAnons_append, pushPendingAnons_cons, pushPendingAnons_nil, pushPendingAnon] at hwf
  exact hwf.setAnon_fresh_drop_copyable (pushPendingAnons Ω pre).freshAnon_isFresh hnoLoans hnoMut hnoSymB

end PendingAnons

end Aeneas.Sym
