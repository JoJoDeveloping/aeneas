import Proofs.Aeneas.Sym.StateWF.ReorgWFCore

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

section PartialStateWFReorg

/-! ### 2.4 Pending Mutable-Borrow Splitting (`splitPendingMutBorrow`, `splitPendingMutBorrowMulti`) -/

theorem reorgWF_canSplitPendingMut_imp {v : SymVal}
    (h : v.canSplitPendingMut = true) :
    v.hasResBorrow = false ∧ reorgWF_loanShrFree v = true := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | borrowShr _ _ | borrowFake _
  | loanMut _ _ | sym _ _ | symB _ _ =>
    exact ⟨by simp [SymVal.hasResBorrow], by rw [reorgWF_loanShrFree.eq_def]⟩
  | bot _ | loanShr _ _ | borrowRes _ _ | ignored _ =>
    rw [SymVal.canSplitPendingMut.eq_def] at h; cases h
  | box inner ih | borrowMut _ inner ih =>
    rw [SymVal.canSplitPendingMut.eq_def] at h
    have hr := ih h
    exact ⟨by simpa [SymVal.hasResBorrow] using hr.1,
           by rw [reorgWF_loanShrFree.eq_def]; exact hr.2⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    rw [SymVal.canSplitPendingMut.eq_def] at h
    simp only [List.all_eq_true, List.mem_attach, true_implies] at h
    refine ⟨?_, ?_⟩
    · simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      intro ⟨f, hf⟩; exact (ih f hf (h ⟨f, hf⟩)).1
    · rw [reorgWF_loanShrFree.eq_def]
      simp only [List.all_eq_true, List.mem_attach, true_implies]
      intro ⟨f, hf⟩; exact (ih f hf (h ⟨f, hf⟩)).2

private theorem reorgWF_list_map_prod_spec_le {α : Type} {krate : Crate} (xs : List α)
    (f : α → SymVal × List AbsProjEntry) (fx : α → SymVal)
    (h : ∀ x ∈ xs,
      ValWF krate true (f x).1 false ∧ reorgWF_loanShrFree (f x).1 = true ∧
      (∀ e ∈ (f x).2, AbsEntryWF krate e) ∧
      (f x).2.flatMap mutLoansInAbsEntry = [] ∧ (f x).2.flatMap shrLoansInAbsEntry = [] ∧
      (f x).2.flatMap valSymsInAbsEntry = [] ∧
      (∀ ℓ, (mutBorrowsInVal (f x).1).count ℓ + ((f x).2.flatMap mutBorrowsInAbsEntry).count ℓ = (mutBorrowsInVal (fx x)).count ℓ) ∧
      (∀ ℓ, (shrBorrowsInVal (f x).1).count ℓ + ((f x).2.flatMap shrBorrowsInAbsEntry).count ℓ = (shrBorrowsInVal (fx x)).count ℓ) ∧
      (∀ σ, (symsInVal (f x).1).count σ ≤ (symsInVal (fx x)).count σ) ∧
      (∀ ℓ, (mutLoansInVal (f x).1).count ℓ = (mutLoansInVal (fx x)).count ℓ) ∧
      (∀ ℓ, (shrLoansInVal (f x).1).count ℓ = (shrLoansInVal (fx x)).count ℓ)) :
    let vs' := (xs.map f).map Prod.fst
    let es' := ((xs.map f).map Prod.snd).flatten
    (∀ v ∈ vs', ValWF krate true v false) ∧
    (∀ v ∈ vs', reorgWF_loanShrFree v = true) ∧
    (∀ e ∈ es', AbsEntryWF krate e) ∧
    es'.flatMap mutLoansInAbsEntry = [] ∧ es'.flatMap shrLoansInAbsEntry = [] ∧
    es'.flatMap valSymsInAbsEntry = [] ∧
    (∀ ℓ, (vs'.flatMap mutBorrowsInVal).count ℓ + (es'.flatMap mutBorrowsInAbsEntry).count ℓ = ((xs.map fx).flatMap mutBorrowsInVal).count ℓ) ∧
    (∀ ℓ, (vs'.flatMap shrBorrowsInVal).count ℓ + (es'.flatMap shrBorrowsInAbsEntry).count ℓ = ((xs.map fx).flatMap shrBorrowsInVal).count ℓ) ∧
    (∀ σ, (vs'.flatMap symsInVal).count σ ≤ ((xs.map fx).flatMap symsInVal).count σ) ∧
    (∀ ℓ, (vs'.flatMap mutLoansInVal).count ℓ = ((xs.map fx).flatMap mutLoansInVal).count ℓ) ∧
    (∀ ℓ, (vs'.flatMap shrLoansInVal).count ℓ = ((xs.map fx).flatMap shrLoansInVal).count ℓ) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (.head _)
    have hxs := ih (fun y hy => h y (.tail _ hy))
    refine ⟨fun v hv => ?_, fun v hv => ?_, fun e he => ?_, ?_, ?_, ?_, fun ℓ => ?_, fun ℓ => ?_, fun σ => ?_, fun ℓ => ?_, fun ℓ => ?_⟩
    · rcases List.mem_cons.mp hv with rfl | h1; exact hx.1; exact hxs.1 v h1
    · rcases List.mem_cons.mp hv with rfl | h1; exact hx.2.1; exact hxs.2.1 v h1
    · rcases List.mem_append.mp he with h1 | h2; exact hx.2.2.1 e h1; exact hxs.2.2.1 e h2
    · simp only [List.map_cons, List.flatten_cons, List.flatMap_append, hx.2.2.2.1, hxs.2.2.2.1, List.append_nil]
    · simp only [List.map_cons, List.flatten_cons, List.flatMap_append, hx.2.2.2.2.1, hxs.2.2.2.2.1, List.append_nil]
    · simp only [List.map_cons, List.flatten_cons, List.flatMap_append, hx.2.2.2.2.2.1, hxs.2.2.2.2.2.1, List.append_nil]
    · simp only [List.map_cons, List.flatMap_cons, List.flatten_cons, List.flatMap_append, List.count_append]
      have a := hx.2.2.2.2.2.2.1 ℓ; have b := hxs.2.2.2.2.2.2.1 ℓ; omega
    · simp only [List.map_cons, List.flatMap_cons, List.flatten_cons, List.flatMap_append, List.count_append]
      have a := hx.2.2.2.2.2.2.2.1 ℓ; have b := hxs.2.2.2.2.2.2.2.1 ℓ; omega
    · simp only [List.map_cons, List.flatMap_cons, List.count_append]
      have a := hx.2.2.2.2.2.2.2.2.1 σ; have b := hxs.2.2.2.2.2.2.2.2.1 σ; omega
    · simp only [List.map_cons, List.flatMap_cons, List.count_append]
      have a := hx.2.2.2.2.2.2.2.2.2.1 ℓ; have b := hxs.2.2.2.2.2.2.2.2.2.1 ℓ; omega
    · simp only [List.map_cons, List.flatMap_cons, List.count_append]
      have a := hx.2.2.2.2.2.2.2.2.2.2 ℓ; have b := hxs.2.2.2.2.2.2.2.2.2.2 ℓ; omega

private def isSplitPendingPlainLeaf : SymVal → Bool
  | .bool _ | .int _ _ | .char _ | .fnDef _ | .loanMut _ _ | .sym _ _ => true
  | _ => false

private theorem splitPendingByTy_plainLeaf {R : List RegionVar} {v : SymVal} {ty : SymTy}
    (hv : isSplitPendingPlainLeaf v = true) :
    splitPendingByTy R v ty = (v, []) ∧ splitPendingByTyDag R v ty = (v, []) := by
  cases v <;> simp [isSplitPendingPlainLeaf] at hv
  all_goals exact ⟨by cases ty <;> simp [splitPendingByTy], by cases ty <;> simp [splitPendingByTyDag]⟩

private def isSplitPendingInvalidLeaf : SymVal → Bool
  | .boxDerefPtr _ _ | .bot _ | .loanShr _ _ | .borrowRes _ _
  | .borrowFake _ | .ignored _ | .variant _ _ _ _ => true
  | _ => false

private theorem splitPendingArgOK_invalidLeaf {R : List RegionVar} {v : SymVal} {ty : SymTy}
    (hv : isSplitPendingInvalidLeaf v = true) (hsp : splitPendingArgOK R v ty = true) : False := by
  have hf : splitPendingArgOK R v ty = false := by
    cases v <;> simp [isSplitPendingInvalidLeaf] at hv
    all_goals cases ty <;> simp [splitPendingArgOK]
  rw [hf] at hsp; cases hsp

private theorem splitPendingArgOKDag_invalidLeaf {R : List RegionVar} {v : SymVal} {ty : SymTy}
    (hv : isSplitPendingInvalidLeaf v = true) (hsp : splitPendingArgOKDag R v ty = true) : False := by
  have hf : splitPendingArgOKDag R v ty = false := by
    cases v <;> simp [isSplitPendingInvalidLeaf] at hv
    all_goals cases ty <;> simp [splitPendingArgOKDag]
  rw [hf] at hsp; cases hsp

private theorem reorgWF_splitPending_plain_goal {krate : Crate} {v : SymVal}
    (hv : ValWF krate false v false) (hls : reorgWF_loanShrFree v = true) :
    ValWF krate true v false ∧ reorgWF_loanShrFree v = true ∧
    (∀ e ∈ ([] : List AbsProjEntry), AbsEntryWF krate e) ∧
    ([] : List AbsProjEntry).flatMap mutLoansInAbsEntry = [] ∧
    ([] : List AbsProjEntry).flatMap shrLoansInAbsEntry = [] ∧
    ([] : List AbsProjEntry).flatMap valSymsInAbsEntry = [] ∧
    (∀ ℓ, (mutBorrowsInVal v).count ℓ + (([] : List AbsProjEntry).flatMap mutBorrowsInAbsEntry).count ℓ = (mutBorrowsInVal v).count ℓ) ∧
    (∀ ℓ, (shrBorrowsInVal v).count ℓ + (([] : List AbsProjEntry).flatMap shrBorrowsInAbsEntry).count ℓ = (shrBorrowsInVal v).count ℓ) ∧
    (∀ σ, (symsInVal v).count σ ≤ (symsInVal v).count σ) ∧
    (∀ ℓ, (mutLoansInVal v).count ℓ = (mutLoansInVal v).count ℓ) ∧
    (∀ ℓ, (shrLoansInVal v).count ℓ = (shrLoansInVal v).count ℓ) :=
  ⟨hv.mono (fun h => by cases h) id, hls, (fun _ hm => by cases hm), rfl, rfl, rfl,
    fun _ => rfl, fun _ => rfl, fun _ => Nat.le_refl _, fun _ => rfl, fun _ => rfl⟩

theorem reorgWF_splitPendingByTy_of_noBorrows (R : List RegionVar) (v : SymVal) (ty : SymTy)
    {krate : Crate} (hv : ValWF krate false v false) (hnoB : ty.hasBorrows = false)
    (hsp : splitPendingArgOK R v ty = true) :
    splitPendingByTy R v ty = (v, []) := by
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | loanMut _ _ | sym _ _ =>
    exact (splitPendingByTy_plainLeaf (by rfl)).1
  | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ | variant _ _ _ _ =>
    exact False.elim (splitPendingArgOK_invalidLeaf (by rfl) hsp)
  | borrowMut _ w =>
    cases ty with
    | ref _ _ k => cases k <;> simp [SymTy.hasBorrows] at hnoB
    | _ => simp [splitPendingArgOK] at hsp
  | borrowShr _ _ =>
    cases ty with
    | ref _ _ k => cases k <;> simp [SymTy.hasBorrows] at hnoB
    | _ => simp [splitPendingArgOK] at hsp
  | symB σ ty_s =>
    rw [splitPendingArgOK] at hsp
    simp only [Bool.and_eq_true, beq_iff_eq] at hsp
    have htb : ty_s.hasBorrows = true := (ValWF.symB_iff σ ty_s).mp hv
    rw [hsp.1, hnoB] at htb; cases htb
  | box w =>
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      have hrec := reorgWF_splitPendingByTy_of_noBorrows R w ty' ((ValWF.box_iff w).mp hv)
        (by simpa [SymTy.hasBorrows] using hnoB) (by simpa [splitPendingArgOK] using hsp)
      simp [splitPendingByTy, hrec]
    | _ => simp [splitPendingArgOK] at hsp
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingArgOK] at hsp
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsp
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnoB
      rw [splitPendingByTy]
      have hmap : ((vs.attach.zip ts).map fun (⟨vᵢ, hvᵢ⟩, tᵢ) =>
          have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
          splitPendingByTy R vᵢ tᵢ) = (vs.attach.zip ts).map fun p => (p.1.1, []) :=
        List.map_congr_left fun ⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩ hm =>
          have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
          reorgWF_splitPendingByTy_of_noBorrows R vᵢ tᵢ ((ValWF.tuple_iff vs).mp hv vᵢ hvᵢ)
            (hnoB ⟨tᵢ, (List.of_mem_zip hm).2⟩) (hsp.2 ⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩ hm)
      rw [hmap]
      refine Prod.ext (congrArg SymVal.tuple ?_) (by simp [List.map_map, Function.comp_def, List.flatten_eq_nil_iff])
      have hlen' : vs.length = ts.length := hsp.1
      clear hmap hsp hv hnoB
      exact List.ext_getElem (by simp [hlen']) fun i hi _ => by simp
    | _ => simp [splitPendingArgOK] at hsp
  | array elemTy vs =>
    cases ty with
    | array ty' len =>
      rw [splitPendingArgOK] at hsp
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at hsp
      simp only [SymTy.hasBorrows] at hnoB
      rw [splitPendingByTy]
      have hmap : (vs.attach.map fun ⟨vᵢ, hvᵢ⟩ =>
          have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
          splitPendingByTy R vᵢ ty') = vs.attach.map fun p => (p.1, []) :=
        List.map_congr_left fun ⟨vᵢ, hvᵢ⟩ _ =>
          have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
          reorgWF_splitPendingByTy_of_noBorrows R vᵢ ty' ((ValWF.array_iff elemTy vs).mp hv vᵢ hvᵢ) hnoB (hsp.2 ⟨vᵢ, hvᵢ⟩)
      rw [hmap]
      refine Prod.ext (congrArg (SymVal.array elemTy) ?_) (by simp [List.map_map, Function.comp_def, List.flatten_eq_nil_iff])
      simp [List.map_map, Function.comp_def]
    | _ => simp [splitPendingArgOK] at hsp
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingArgOK] at hsp
      simp only [List.all_eq_true, List.mem_attach, true_implies] at hsp
      simp only [SymTy.hasBorrows] at hnoB
      rw [splitPendingByTy]
      have hmap : (vs.attach.map fun ⟨vᵢ, hvᵢ⟩ =>
          have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
          splitPendingByTy R vᵢ ty') = vs.attach.map fun p => (p.1, []) :=
        List.map_congr_left fun ⟨vᵢ, hvᵢ⟩ _ =>
          have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
          reorgWF_splitPendingByTy_of_noBorrows R vᵢ ty' ((ValWF.slice_iff elemTy vs).mp hv vᵢ hvᵢ) hnoB (hsp ⟨vᵢ, hvᵢ⟩)
      rw [hmap]
      refine Prod.ext (congrArg (SymVal.slice elemTy) ?_) (by simp [List.map_map, Function.comp_def, List.flatten_eq_nil_iff])
      simp [List.map_map, Function.comp_def]
    | _ => simp [splitPendingArgOK] at hsp
termination_by sizeOf v

theorem reorgWF_splitPendingByTy_spec (R : List RegionVar) (v : SymVal) (ty : SymTy)
    {krate : Crate} (hv : ValWF krate false v false) (hcan : v.canSplitPendingMut = true)
    (hsp : splitPendingArgOK R v ty = true) :
    let vo := (splitPendingByTy R v ty).1
    let es := (splitPendingByTy R v ty).2
    ValWF krate true vo false ∧ reorgWF_loanShrFree vo = true ∧
    (∀ e ∈ es, AbsEntryWF krate e) ∧
    es.flatMap mutLoansInAbsEntry = [] ∧ es.flatMap shrLoansInAbsEntry = [] ∧
    es.flatMap valSymsInAbsEntry = [] ∧
    (∀ ℓ, (mutBorrowsInVal vo).count ℓ + (es.flatMap mutBorrowsInAbsEntry).count ℓ = (mutBorrowsInVal v).count ℓ) ∧
    (∀ ℓ, (shrBorrowsInVal vo).count ℓ + (es.flatMap shrBorrowsInAbsEntry).count ℓ = (shrBorrowsInVal v).count ℓ) ∧
    (∀ σ, (symsInVal vo).count σ ≤ (symsInVal v).count σ) ∧
    (∀ ℓ, (mutLoansInVal vo).count ℓ = (mutLoansInVal v).count ℓ) ∧
    (∀ ℓ, (shrLoansInVal vo).count ℓ = (shrLoansInVal v).count ℓ) := by
  have hcan' := reorgWF_canSplitPendingMut_imp hcan
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | loanMut _ _ | sym _ _ =>
    rw [(splitPendingByTy_plainLeaf (by rfl)).1]
    exact reorgWF_splitPending_plain_goal hv hcan'.2
  | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ | variant _ _ _ _ =>
    exact False.elim (splitPendingArgOK_invalidLeaf (by rfl) hsp)
  | borrowMut ℓ w =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOK] at hsp
      | Mut =>
        simp only [splitPendingArgOK, Bool.and_eq_true] at hsp
        have hw_wf := (ValWF.borrowMut_iff ℓ w).mp hv
        have hw_can : w.canSplitPendingMut = true := by simpa [SymVal.canSplitPendingMut] using hcan
        have hw_eq := reorgWF_splitPendingByTy_of_noBorrows R w ty' hw_wf (by simpa using hsp.1.2) hsp.2
        simp only [splitPendingByTy, hsp.1.1, ↓reduceIte, hw_eq]
        refine ⟨hw_wf.mono (fun h => by cases h) id, (reorgWF_canSplitPendingMut_imp hw_can).2,
          fun e he => by simp only [List.mem_singleton] at he; subst he; simp [AbsEntryWF],
          by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal],
          by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal],
          by simp [valSymsInAbsEntry, symsInVal, collectInVal],
          fun ℓ' => ?_, fun ℓ' => ?_, fun σ => ?_, fun ℓ' => ?_, fun ℓ' => ?_⟩
        · have h0 : mutBorrowsInVal (.ignored ty') = [] := by simp [mutBorrowsInVal, collectInVal]
          simp [mutBorrowsInAbsEntry, h0, List.count_cons]
        · simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal_borrowMut, collectInVal]
        · simp [symsInVal, collectInVal_borrowMut]
        · simp [mutLoansInVal, collectInVal_borrowMut]
        · simp [shrLoansInVal, collectInVal_borrowMut]
    | _ => simp [splitPendingArgOK] at hsp
  | borrowShr ℓ ty_v =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingArgOK] at hsp
      | Shared =>
        simp only [splitPendingArgOK, Bool.and_eq_true] at hsp
        simp only [splitPendingByTy, hsp.1.1, ↓reduceIte]
        refine ⟨by simp, by rw [reorgWF_loanShrFree.eq_def],
          fun e he => by simp only [List.mem_singleton] at he; subst he; simp [AbsEntryWF],
          by simp [mutLoansInAbsEntry], by simp [shrLoansInAbsEntry], by simp [valSymsInAbsEntry],
          fun ℓ' => by simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal],
          fun ℓ' => by simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal],
          fun σ => by simp [symsInVal, collectInVal],
          fun ℓ' => by simp [mutLoansInVal, collectInVal],
          fun ℓ' => by simp [shrLoansInVal, collectInVal]⟩
    | _ => simp [splitPendingArgOK] at hsp
  | symB σ ty_s =>
    simp only [splitPendingArgOK, Bool.and_eq_true, beq_iff_eq] at hsp
    have htb : ty_s.hasBorrows = true := (ValWF.symB_iff σ ty_s).mp hv
    have hty_eq : ty = ty_s := hsp.1.symm; subst hty_eq
    by_cases hc : ty.containsAnyRegion R = true
    · simp only [splitPendingByTy, hc, ↓reduceIte]
      refine ⟨by simp, by rw [reorgWF_loanShrFree.eq_def],
        fun e he => by simp only [List.mem_singleton] at he; subst he; exact htb,
        by simp [mutLoansInAbsEntry], by simp [shrLoansInAbsEntry], by simp [valSymsInAbsEntry],
        fun ℓ' => by simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal],
        fun ℓ' => by simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal],
        fun σ' => by simp [symsInVal, collectInVal],
        fun ℓ' => by simp [mutLoansInVal, collectInVal],
        fun ℓ' => by simp [shrLoansInVal, collectInVal]⟩
    · simp only [splitPendingByTy, Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hv.mono (fun h => by cases h) id, hcan'.2, (fun _ hm => by cases hm),
        by simp, by simp, by simp,
        fun _ => by simp, fun _ => by simp, fun _ => Nat.le_refl _, fun _ => by simp, fun _ => by simp⟩
  | box w =>
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      have ih := reorgWF_splitPendingByTy_spec R w ty' ((ValWF.box_iff w).mp hv)
        (by simpa [SymVal.canSplitPendingMut] using hcan) (by simpa [splitPendingArgOK] using hsp)
      rw [splitPendingByTy]; rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨(ValWF.box_iff _).mpr h1, by rw [reorgWF_loanShrFree.eq_def]; exact h2, h3, h4, h5, h6,
        fun ℓ => by simpa [mutBorrowsInVal, collectInVal_box] using h7 ℓ,
        fun ℓ => by simpa [shrBorrowsInVal, collectInVal_box] using h8 ℓ,
        fun σ => by simpa [symsInVal, collectInVal_box] using h9 σ,
        fun ℓ => by simpa [mutLoansInVal, collectInVal_box] using h10 ℓ,
        fun ℓ => by simpa [shrLoansInVal, collectInVal_box] using h11 ℓ⟩
    | _ => simp [splitPendingArgOK] at hsp
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingArgOK] at hsp
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsp
      rw [splitPendingByTy]
      simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies] at hcan
      let f : { x // x ∈ vs } × SymTy → SymVal × List AbsProjEntry := fun p => splitPendingByTy R p.1.1 p.2
      have hsub := reorgWF_list_map_prod_spec_le (vs.attach.zip ts) f (fun p => p.1.1) fun ⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩ hm => by
        have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTy_spec R vᵢ tᵢ ((ValWF.tuple_iff vs).mp hv vᵢ hvᵢ) (hcan ⟨vᵢ, hvᵢ⟩) (hsp.2 _ hm)
      have hm_eq : (vs.attach.zip ts).map (fun p => p.1.1) = vs :=
        List.ext_getElem (by simp [hsp.1]) fun i hi _ => by simp
      refine ⟨(ValWF.tuple_iff _).mpr hsub.1,
        by rw [reorgWF_loanShrFree.eq_def]; simp only [List.all_eq_true, List.mem_attach, true_implies]
           exact fun ⟨v', hv'⟩ => hsub.2.1 v' hv',
        hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1,
        fun ℓ => by simpa [mutBorrowsInVal, collectInVal_tuple, hm_eq] using hsub.2.2.2.2.2.2.1 ℓ,
        fun ℓ => by simpa [shrBorrowsInVal, collectInVal_tuple, hm_eq] using hsub.2.2.2.2.2.2.2.1 ℓ,
        fun σ => by simpa [symsInVal, collectInVal_tuple, hm_eq] using hsub.2.2.2.2.2.2.2.2.1 σ,
        fun ℓ => by simpa [mutLoansInVal, collectInVal_tuple, hm_eq] using hsub.2.2.2.2.2.2.2.2.2.1 ℓ,
        fun ℓ => by simpa [shrLoansInVal, collectInVal_tuple, hm_eq] using hsub.2.2.2.2.2.2.2.2.2.2 ℓ⟩
    | _ => simp [splitPendingArgOK] at hsp
  | array elemTy vs =>
    cases ty with
    | array ty' len =>
      rw [splitPendingArgOK] at hsp
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at hsp
      rw [splitPendingByTy]
      simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies] at hcan
      let f : { x // x ∈ vs } → SymVal × List AbsProjEntry := fun p => splitPendingByTy R p.1 ty'
      have hsub := reorgWF_list_map_prod_spec_le vs.attach f Subtype.val fun ⟨vᵢ, hvᵢ⟩ _ => by
        have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTy_spec R vᵢ ty' ((ValWF.array_iff elemTy vs).mp hv vᵢ hvᵢ) (hcan ⟨vᵢ, hvᵢ⟩) (hsp.2 ⟨vᵢ, hvᵢ⟩)
      have hm_eq : vs.attach.map Subtype.val = vs := List.ext_getElem (by simp) fun i hi _ => by simp
      have hm1 : vs.attach.map (Prod.fst ∘ f) = vs.map (Prod.fst ∘ fun x => splitPendingByTy R x ty') :=
        List.ext_getElem (by simp) fun i hi _ => by simp [f]
      have hm2 : vs.attach.map (Prod.snd ∘ f) = vs.map (Prod.snd ∘ fun x => splitPendingByTy R x ty') :=
        List.ext_getElem (by simp) fun i hi _ => by simp [f]
      refine ⟨(ValWF.array_iff _ _).mpr hsub.1,
        by rw [reorgWF_loanShrFree.eq_def]; simp only [List.all_eq_true, List.mem_attach, true_implies]
           exact fun ⟨v', hv'⟩ => hsub.2.1 v' hv',
        hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1,
        fun ℓ => by simpa [mutBorrowsInVal, collectInVal_array, hm_eq, hm1, hm2] using hsub.2.2.2.2.2.2.1 ℓ,
        fun ℓ => by simpa [shrBorrowsInVal, collectInVal_array, hm_eq, hm1, hm2] using hsub.2.2.2.2.2.2.2.1 ℓ,
        fun σ => by simpa [symsInVal, collectInVal_array, hm_eq, hm1] using hsub.2.2.2.2.2.2.2.2.1 σ,
        fun ℓ => by simpa [mutLoansInVal, collectInVal_array, hm_eq, hm1] using hsub.2.2.2.2.2.2.2.2.2.1 ℓ,
        fun ℓ => by simpa [shrLoansInVal, collectInVal_array, hm_eq, hm1] using hsub.2.2.2.2.2.2.2.2.2.2 ℓ⟩
    | _ => simp [splitPendingArgOK] at hsp
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingArgOK] at hsp
      simp only [List.all_eq_true, List.mem_attach, true_implies] at hsp
      rw [splitPendingByTy]
      simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies] at hcan
      let f : { x // x ∈ vs } → SymVal × List AbsProjEntry := fun p => splitPendingByTy R p.1 ty'
      have hsub := reorgWF_list_map_prod_spec_le vs.attach f Subtype.val fun ⟨vᵢ, hvᵢ⟩ _ => by
        have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTy_spec R vᵢ ty' ((ValWF.slice_iff elemTy vs).mp hv vᵢ hvᵢ) (hcan ⟨vᵢ, hvᵢ⟩) (hsp ⟨vᵢ, hvᵢ⟩)
      have hm_eq : vs.attach.map Subtype.val = vs := List.ext_getElem (by simp) fun i hi _ => by simp
      have hm1 : vs.attach.map (Prod.fst ∘ f) = vs.map (Prod.fst ∘ fun x => splitPendingByTy R x ty') :=
        List.ext_getElem (by simp) fun i hi _ => by simp [f]
      have hm2 : vs.attach.map (Prod.snd ∘ f) = vs.map (Prod.snd ∘ fun x => splitPendingByTy R x ty') :=
        List.ext_getElem (by simp) fun i hi _ => by simp [f]
      refine ⟨(ValWF.slice_iff _ _).mpr hsub.1,
        by rw [reorgWF_loanShrFree.eq_def]; simp only [List.all_eq_true, List.mem_attach, true_implies]
           exact fun ⟨v', hv'⟩ => hsub.2.1 v' hv',
        hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1,
        fun ℓ => by simpa [mutBorrowsInVal, collectInVal_slice, hm_eq, hm1, hm2] using hsub.2.2.2.2.2.2.1 ℓ,
        fun ℓ => by simpa [shrBorrowsInVal, collectInVal_slice, hm_eq, hm1, hm2] using hsub.2.2.2.2.2.2.2.1 ℓ,
        fun σ => by simpa [symsInVal, collectInVal_slice, hm_eq, hm1] using hsub.2.2.2.2.2.2.2.2.1 σ,
        fun ℓ => by simpa [mutLoansInVal, collectInVal_slice, hm_eq, hm1] using hsub.2.2.2.2.2.2.2.2.2.1 ℓ,
        fun ℓ => by simpa [shrLoansInVal, collectInVal_slice, hm_eq, hm1] using hsub.2.2.2.2.2.2.2.2.2.2 ℓ⟩
    | _ => simp [splitPendingArgOK] at hsp
termination_by sizeOf v

theorem reorgWF_splitPendingByTyDag_spec (R : List RegionVar) (v : SymVal) (ty : SymTy)
    {krate : Crate} (hv : ValWF krate false v false) (hcan : v.canSplitPendingMut = true)
    (hsp : splitPendingArgOKDag R v ty = true) :
    let vo := (splitPendingByTyDag R v ty).1
    let es := (splitPendingByTyDag R v ty).2
    ValWF krate true vo false ∧ reorgWF_loanShrFree vo = true ∧
    (∀ e ∈ es, AbsEntryWF krate e) ∧
    es.flatMap mutLoansInAbsEntry = [] ∧ es.flatMap shrLoansInAbsEntry = [] ∧
    es.flatMap valSymsInAbsEntry = [] ∧
    (∀ ℓ, (mutBorrowsInVal vo).count ℓ + (es.flatMap mutBorrowsInAbsEntry).count ℓ = (mutBorrowsInVal v).count ℓ) ∧
    (∀ ℓ, (shrBorrowsInVal vo).count ℓ + (es.flatMap shrBorrowsInAbsEntry).count ℓ = (shrBorrowsInVal v).count ℓ) ∧
    (∀ σ, (symsInVal vo).count σ ≤ (symsInVal v).count σ) ∧
    (∀ ℓ, (mutLoansInVal vo).count ℓ = (mutLoansInVal v).count ℓ) ∧
    (∀ ℓ, (shrLoansInVal vo).count ℓ = (shrLoansInVal v).count ℓ) := by
  have hcan' := reorgWF_canSplitPendingMut_imp hcan
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | loanMut _ _ | sym _ _ =>
    rw [(splitPendingByTy_plainLeaf (by rfl)).2]
    exact reorgWF_splitPending_plain_goal hv hcan'.2
  | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ | variant _ _ _ _ =>
    exact False.elim (splitPendingArgOKDag_invalidLeaf (by rfl) hsp)
  | borrowMut ℓ w =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOKDag] at hsp
      | Mut =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at hsp
        have : sizeOf w < sizeOf (SymVal.borrowMut ℓ w) := by simp_wf; omega
        have ih := reorgWF_splitPendingByTyDag_spec R w ty' ((ValWF.borrowMut_iff ℓ w).mp hv)
          (by simpa [SymVal.canSplitPendingMut] using hcan) hsp.2
        rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
        rw [splitPendingByTyDag]; dsimp only
        by_cases hc : R.contains ρ' = true
        · simp only [hc, ↓reduceIte]
          refine ⟨h1, h2, fun e he => ?_, by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal, h4],
            by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal, h5],
            by simp [valSymsInAbsEntry, symsInVal, collectInVal, h6],
            fun ℓ' => ?_, fun ℓ' => ?_, fun σ => ?_, fun ℓ' => ?_, fun ℓ' => ?_⟩
          · rcases List.mem_cons.mp he with rfl | he'; simp [AbsEntryWF]; exact h3 e he'
          · have h0 : mutBorrowsInVal (.ignored ty') = [] := by simp [mutBorrowsInVal, collectInVal]
            simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.count_append,
              List.count_nil, mutBorrowsInAbsEntry, h0, List.count_cons, cntMutBorrowsInVal_borrowMut]
            have := h7 ℓ'; omega
          · have h0 : shrBorrowsInVal (.ignored ty') = [] := by simp [shrBorrowsInVal, collectInVal]
            simpa [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal_borrowMut, h0] using h8 ℓ'
          · simpa [symsInVal, collectInVal_borrowMut] using h9 σ
          · simpa [mutLoansInVal, collectInVal_borrowMut] using h10 ℓ'
          · simpa [shrLoansInVal, collectInVal_borrowMut] using h11 ℓ'
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
          exact ⟨(ValWF.borrowMut_iff _ _).mpr h1, by rw [reorgWF_loanShrFree.eq_def]; exact h2, h3, h4, h5, h6,
            fun ℓ' => by simp only [cntMutBorrowsInVal_borrowMut, List.count_cons]; have := h7 ℓ'; omega,
            fun ℓ' => by simpa [shrBorrowsInVal, collectInVal_borrowMut] using h8 ℓ',
            fun σ => by simpa [symsInVal, collectInVal_borrowMut] using h9 σ,
            fun ℓ' => by simpa [mutLoansInVal, collectInVal_borrowMut] using h10 ℓ',
            fun ℓ' => by simpa [shrLoansInVal, collectInVal_borrowMut] using h11 ℓ'⟩
    | _ => simp [splitPendingArgOKDag] at hsp
  | borrowShr ℓ ty_v =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingArgOKDag] at hsp
      | Shared =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at hsp
        simp only [splitPendingByTyDag, hsp.1.1, ↓reduceIte]
        refine ⟨by simp, by rw [reorgWF_loanShrFree.eq_def],
          fun e he => by simp only [List.mem_singleton] at he; subst he; simp [AbsEntryWF],
          by simp [mutLoansInAbsEntry], by simp [shrLoansInAbsEntry], by simp [valSymsInAbsEntry],
          fun _ => by simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal],
          fun _ => by simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal],
          fun _ => by simp [symsInVal, collectInVal],
          fun _ => by simp [mutLoansInVal, collectInVal],
          fun _ => by simp [shrLoansInVal, collectInVal]⟩
    | _ => simp [splitPendingArgOKDag] at hsp
  | symB σ ty_s =>
    simp only [splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsp
    have htb : ty_s.hasBorrows = true := (ValWF.symB_iff σ ty_s).mp hv
    have hty_eq : ty = ty_s := hsp.1.symm; subst hty_eq
    by_cases hc : ty.containsAnyRegion R = true
    · simp only [splitPendingByTyDag, hc, ↓reduceIte]
      refine ⟨by simp, by rw [reorgWF_loanShrFree.eq_def],
        fun e he => by simp only [List.mem_singleton] at he; subst he; exact htb,
        by simp [mutLoansInAbsEntry], by simp [shrLoansInAbsEntry], by simp [valSymsInAbsEntry],
        fun _ => by simp [mutBorrowsInAbsEntry, mutBorrowsInVal, collectInVal],
        fun _ => by simp [shrBorrowsInAbsEntry, shrBorrowsInVal, collectInVal],
        fun _ => by simp [symsInVal, collectInVal],
        fun _ => by simp [mutLoansInVal, collectInVal],
        fun _ => by simp [shrLoansInVal, collectInVal]⟩
    · simp only [splitPendingByTyDag, Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hv.mono (fun h => by cases h) id, hcan'.2, (fun _ hm => by cases hm),
        by simp, by simp, by simp,
        fun _ => by simp, fun _ => by simp, fun _ => Nat.le_refl _, fun _ => by simp, fun _ => by simp⟩
  | box w =>
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      have ih := reorgWF_splitPendingByTyDag_spec R w ty' ((ValWF.box_iff w).mp hv)
        (by simpa [SymVal.canSplitPendingMut] using hcan) (by simpa [splitPendingArgOKDag] using hsp)
      rw [splitPendingByTyDag]; rcases ih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
      exact ⟨(ValWF.box_iff _).mpr h1, by rw [reorgWF_loanShrFree.eq_def]; exact h2, h3, h4, h5, h6,
        fun ℓ => by simpa [mutBorrowsInVal, collectInVal_box] using h7 ℓ,
        fun ℓ => by simpa [shrBorrowsInVal, collectInVal_box] using h8 ℓ,
        fun σ => by simpa [symsInVal, collectInVal_box] using h9 σ,
        fun ℓ => by simpa [mutLoansInVal, collectInVal_box] using h10 ℓ,
        fun ℓ => by simpa [shrLoansInVal, collectInVal_box] using h11 ℓ⟩
    | _ => simp [splitPendingArgOKDag] at hsp
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingArgOKDag] at hsp; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hsp
      rw [splitPendingByTyDag]; simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies] at hcan
      let f : { x // x ∈ vs } × SymTy → SymVal × List AbsProjEntry := fun p => splitPendingByTyDag R p.1.1 p.2
      have hsub := reorgWF_list_map_prod_spec_le (vs.attach.zip ts) f (fun p => p.1.1) fun ⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩ hm => by
        have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTyDag_spec R vᵢ tᵢ ((ValWF.tuple_iff vs).mp hv vᵢ hvᵢ) (hcan ⟨vᵢ, hvᵢ⟩) (hsp.2 _ hm)
      have hm_eq : (vs.attach.zip ts).map (fun p => p.1.1) = vs := List.ext_getElem (by simp [hsp.1]) fun i hi _ => by simp
      refine ⟨(ValWF.tuple_iff _).mpr hsub.1,
        by rw [reorgWF_loanShrFree.eq_def]; simp only [List.all_eq_true, List.mem_attach, true_implies]; exact fun ⟨v', hv'⟩ => hsub.2.1 v' hv',
        hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1,
        fun ℓ => by simpa [mutBorrowsInVal, collectInVal_tuple, hm_eq] using hsub.2.2.2.2.2.2.1 ℓ,
        fun ℓ => by simpa [shrBorrowsInVal, collectInVal_tuple, hm_eq] using hsub.2.2.2.2.2.2.2.1 ℓ,
        fun σ => by simpa [symsInVal, collectInVal_tuple, hm_eq] using hsub.2.2.2.2.2.2.2.2.1 σ,
        fun ℓ => by simpa [mutLoansInVal, collectInVal_tuple, hm_eq] using hsub.2.2.2.2.2.2.2.2.2.1 ℓ,
        fun ℓ => by simpa [shrLoansInVal, collectInVal_tuple, hm_eq] using hsub.2.2.2.2.2.2.2.2.2.2 ℓ⟩
    | _ => simp [splitPendingArgOKDag] at hsp
  | array elemTy vs =>
    cases ty with
    | array ty' len =>
      rw [splitPendingArgOKDag] at hsp; simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at hsp
      rw [splitPendingByTyDag]; simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies] at hcan
      let f : { x // x ∈ vs } → SymVal × List AbsProjEntry := fun p => splitPendingByTyDag R p.1 ty'
      have hsub := reorgWF_list_map_prod_spec_le vs.attach f Subtype.val fun ⟨vᵢ, hvᵢ⟩ _ => by
        have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTyDag_spec R vᵢ ty' ((ValWF.array_iff elemTy vs).mp hv vᵢ hvᵢ) (hcan ⟨vᵢ, hvᵢ⟩) (hsp.2 ⟨vᵢ, hvᵢ⟩)
      have hm_eq : vs.attach.map Subtype.val = vs := List.ext_getElem (by simp) fun i hi _ => by simp
      have hm1 : vs.attach.map (Prod.fst ∘ f) = vs.map (Prod.fst ∘ fun x => splitPendingByTyDag R x ty') :=
        List.ext_getElem (by simp) fun i hi _ => by simp [f]
      have hm2 : vs.attach.map (Prod.snd ∘ f) = vs.map (Prod.snd ∘ fun x => splitPendingByTyDag R x ty') :=
        List.ext_getElem (by simp) fun i hi _ => by simp [f]
      refine ⟨(ValWF.array_iff _ _).mpr hsub.1,
        by rw [reorgWF_loanShrFree.eq_def]; simp only [List.all_eq_true, List.mem_attach, true_implies]; exact fun ⟨v', hv'⟩ => hsub.2.1 v' hv',
        hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1,
        fun ℓ => by simpa [mutBorrowsInVal, collectInVal_array, hm_eq, hm1, hm2] using hsub.2.2.2.2.2.2.1 ℓ,
        fun ℓ => by simpa [shrBorrowsInVal, collectInVal_array, hm_eq, hm1, hm2] using hsub.2.2.2.2.2.2.2.1 ℓ,
        fun σ => by simpa [symsInVal, collectInVal_array, hm_eq, hm1] using hsub.2.2.2.2.2.2.2.2.1 σ,
        fun ℓ => by simpa [mutLoansInVal, collectInVal_array, hm_eq, hm1] using hsub.2.2.2.2.2.2.2.2.2.1 ℓ,
        fun ℓ => by simpa [shrLoansInVal, collectInVal_array, hm_eq, hm1] using hsub.2.2.2.2.2.2.2.2.2.2 ℓ⟩
    | _ => simp [splitPendingArgOKDag] at hsp
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingArgOKDag] at hsp; simp only [List.all_eq_true, List.mem_attach, true_implies] at hsp
      rw [splitPendingByTyDag]; simp only [SymVal.canSplitPendingMut, List.all_eq_true, List.mem_attach, true_implies] at hcan
      let f : { x // x ∈ vs } → SymVal × List AbsProjEntry := fun p => splitPendingByTyDag R p.1 ty'
      have hsub := reorgWF_list_map_prod_spec_le vs.attach f Subtype.val fun ⟨vᵢ, hvᵢ⟩ _ => by
        have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTyDag_spec R vᵢ ty' ((ValWF.slice_iff elemTy vs).mp hv vᵢ hvᵢ) (hcan ⟨vᵢ, hvᵢ⟩) (hsp ⟨vᵢ, hvᵢ⟩)
      have hm_eq : vs.attach.map Subtype.val = vs := List.ext_getElem (by simp) fun i hi _ => by simp
      have hm1 : vs.attach.map (Prod.fst ∘ f) = vs.map (Prod.fst ∘ fun x => splitPendingByTyDag R x ty') :=
        List.ext_getElem (by simp) fun i hi _ => by simp [f]
      have hm2 : vs.attach.map (Prod.snd ∘ f) = vs.map (Prod.snd ∘ fun x => splitPendingByTyDag R x ty') :=
        List.ext_getElem (by simp) fun i hi _ => by simp [f]
      refine ⟨(ValWF.slice_iff _ _).mpr hsub.1,
        by rw [reorgWF_loanShrFree.eq_def]; simp only [List.all_eq_true, List.mem_attach, true_implies]; exact fun ⟨v', hv'⟩ => hsub.2.1 v' hv',
        hsub.2.2.1, hsub.2.2.2.1, hsub.2.2.2.2.1, hsub.2.2.2.2.2.1,
        fun ℓ => by simpa [mutBorrowsInVal, collectInVal_slice, hm_eq, hm1, hm2] using hsub.2.2.2.2.2.2.1 ℓ,
        fun ℓ => by simpa [shrBorrowsInVal, collectInVal_slice, hm_eq, hm1, hm2] using hsub.2.2.2.2.2.2.2.1 ℓ,
        fun σ => by simpa [symsInVal, collectInVal_slice, hm_eq, hm1] using hsub.2.2.2.2.2.2.2.2.1 σ,
        fun ℓ => by simpa [mutLoansInVal, collectInVal_slice, hm_eq, hm1] using hsub.2.2.2.2.2.2.2.2.2.1 ℓ,
        fun ℓ => by simpa [shrLoansInVal, collectInVal_slice, hm_eq, hm1] using hsub.2.2.2.2.2.2.2.2.2.2 ℓ⟩
    | _ => simp [splitPendingArgOKDag] at hsp
termination_by sizeOf v

theorem reorgWF_splitPendingByTyDag_entries_ok (R R_all : List RegionVar)
    (v : SymVal) (ty : SymTy) {krate : Crate}
    (hv : ValWF krate false v false) (hsp : splitPendingArgOKDag R_all v ty = true) :
    ∀ e ∈ (splitPendingByTyDag R v ty).2,
      AbsEntryWF krate e ∧ mutLoansInAbsEntry e = [] ∧
      shrLoansInAbsEntry e = [] ∧ valSymsInAbsEntry e = [] := by
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | loanMut _ _ | sym _ _ =>
    cases ty <;> simp [splitPendingByTyDag]
  | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ | variant _ _ _ _ =>
    cases ty <;> simp [splitPendingArgOKDag] at hsp
  | borrowMut ℓ w =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOKDag] at hsp
      | Mut =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at hsp
        have : sizeOf w < sizeOf (SymVal.borrowMut ℓ w) := by simp_wf; omega
        have ih := reorgWF_splitPendingByTyDag_entries_ok R R_all w ty' ((ValWF.borrowMut_iff ℓ w).mp hv) hsp.2
        rw [splitPendingByTyDag]; dsimp only
        split
        · intro e he; rcases List.mem_cons.mp he with rfl | he'
          · exact ⟨by simp [AbsEntryWF], by simp [mutLoansInAbsEntry, mutLoansInVal, collectInVal],
              by simp [shrLoansInAbsEntry, shrLoansInVal, collectInVal],
              by simp [valSymsInAbsEntry, symsInVal, collectInVal]⟩
          · exact ih e he'
        · exact ih
    | _ => simp [splitPendingArgOKDag] at hsp
  | borrowShr ℓ ty_v =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingArgOKDag] at hsp
      | Shared =>
        rw [splitPendingByTyDag]
        split
        · intro e he; simp only [List.mem_singleton] at he; subst he
          exact ⟨by simp [AbsEntryWF], rfl, rfl, rfl⟩
        · intro _ hm; cases hm
    | _ => simp [splitPendingArgOKDag] at hsp
  | symB σ ty_s =>
    simp only [splitPendingArgOKDag, Bool.and_eq_true, beq_iff_eq] at hsp
    have htb : ty_s.hasBorrows = true := (ValWF.symB_iff σ ty_s).mp hv
    rw [splitPendingByTyDag]; split
    · intro e he; simp only [List.mem_singleton] at he; subst he
      exact ⟨by simpa [← hsp.1] using htb, rfl, rfl, rfl⟩
    · intro _ hm; cases hm
  | box w =>
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      rw [splitPendingByTyDag]
      exact reorgWF_splitPendingByTyDag_entries_ok R R_all w ty' ((ValWF.box_iff w).mp hv) (by simpa [splitPendingArgOKDag] using hsp)
    | _ => simp [splitPendingArgOKDag] at hsp
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingArgOKDag] at hsp; simp only [Bool.and_eq_true, List.all_eq_true] at hsp
      rw [splitPendingByTyDag]; intro e he
      simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
      rcases he with ⟨_, ⟨⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩, hm, rfl⟩, he'⟩
      have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
      exact reorgWF_splitPendingByTyDag_entries_ok R R_all vᵢ tᵢ ((ValWF.tuple_iff vs).mp hv vᵢ hvᵢ) (hsp.2 _ hm) e he'
    | _ => simp [splitPendingArgOKDag] at hsp
  | array elemTy vs =>
    cases ty with
    | array ty' len =>
      rw [splitPendingArgOKDag] at hsp; simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at hsp
      rw [splitPendingByTyDag]; intro e he
      simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
      rcases he with ⟨_, ⟨⟨vᵢ, hvᵢ⟩, _, rfl⟩, he'⟩
      have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
      exact reorgWF_splitPendingByTyDag_entries_ok R R_all vᵢ ty' ((ValWF.array_iff elemTy vs).mp hv vᵢ hvᵢ) (hsp.2 ⟨vᵢ, hvᵢ⟩) e he'
    | _ => simp [splitPendingArgOKDag] at hsp
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingArgOKDag] at hsp; simp only [List.all_eq_true, List.mem_attach, true_implies] at hsp
      rw [splitPendingByTyDag]; intro e he
      simp only [List.mem_flatten, List.map_map, Function.comp_def, List.mem_map] at he
      rcases he with ⟨_, ⟨⟨vᵢ, hvᵢ⟩, _, rfl⟩, he'⟩
      have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
      exact reorgWF_splitPendingByTyDag_entries_ok R R_all vᵢ ty' ((ValWF.slice_iff elemTy vs).mp hv vᵢ hvᵢ) (hsp ⟨vᵢ, hvᵢ⟩) e he'
    | _ => simp [splitPendingArgOKDag] at hsp
termination_by sizeOf v

theorem reorgWF_targets_contains_sum_eq_one {targets : List SplitPendingTarget}
    (hdisj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg)) {ρ : RegionVar}
    (hmem : (targets.flatMap SplitPendingTarget.R_reg).contains ρ = true) :
    (targets.map fun t => if t.R_reg.contains ρ then 1 else 0).sum = 1 := by
  induction targets with
  | nil => simp at hmem
  | cons t ts ih =>
    rw [List.pairwise_cons] at hdisj
    simp only [List.map_cons, List.sum_cons]
    by_cases ht : t.R_reg.contains ρ = true
    · simp only [List.contains_iff_mem] at ht
      have hzero : ∀ (xs : List Nat), (∀ x ∈ xs, x = 0) → xs.sum = 0 := by
        intro xs hx; induction xs with | nil => simp | cons x xs ixs => simp [hx x (.head _), ixs (fun y hy => hx y (.tail _ hy))]
      have hrest : (ts.map fun t' => if ρ ∈ t'.R_reg then 1 else 0).sum = 0 := by
        apply hzero; rintro n hn; obtain ⟨t', ht', rfl⟩ := List.mem_map.mp hn
        have hnot : ρ ∉ t'.R_reg := hdisj.1 t' ht' ht
        simp [hnot]
      simp only [List.contains_eq_mem, decide_eq_true_eq, ht, ↓reduceIte, hrest, Nat.add_zero]
    · simp only [List.contains_iff_mem] at ht
      have hmem' : (ts.flatMap SplitPendingTarget.R_reg).contains ρ = true := by
        simp only [List.flatMap_cons, List.contains_eq_mem, decide_eq_true_eq, List.mem_append] at hmem
        exact List.contains_iff_mem.mpr (hmem.elim (fun h => absurd h ht) id)
      simp only [List.contains_eq_mem, decide_eq_true_eq, ht, ↓reduceIte, Nat.zero_add]
      simpa [List.contains_eq_mem] using ih hdisj.2 hmem'

private theorem reorgWF_sum_flatten_count {α : Type} (targets : List SplitPendingTarget)
    (xs : List α) (f : List RegionVar → α → List AbsProjEntry) (g : AbsProjEntry → List Nat) (a : Nat)
    (h : ∀ x ∈ xs, ((targets.map fun t => f t.R_reg x).flatten.flatMap g).count a =
      ((f (targets.flatMap SplitPendingTarget.R_reg) x).flatMap g).count a) :
    ((targets.map fun t => (xs.map (f t.R_reg)).flatten).flatten.flatMap g).count a =
    ((xs.map (f (targets.flatMap SplitPendingTarget.R_reg))).flatten.flatMap g).count a := by
  have hxs_sum : ∀ (R : List RegionVar) (ys : List α),
      ((ys.map (f R)).flatten.flatMap g).count a = (ys.map fun y => ((f R y).flatMap g).count a).sum := by
    intro R ys; induction ys with
    | nil => simp
    | cons y ys ihy => simp only [List.map_cons, List.flatten_cons, List.flatMap_append, List.count_append, List.sum_cons, ihy]
  have hts_sum : ∀ (ts : List SplitPendingTarget) (x : α),
      ((ts.map fun t => f t.R_reg x).flatten.flatMap g).count a =
      (ts.map fun t => ((f t.R_reg x).flatMap g).count a).sum := by
    intro ts x; induction ts with
    | nil => simp
    | cons t ts iht => simp only [List.map_cons, List.flatten_cons, List.flatMap_append, List.count_append, List.sum_cons, iht]
  have hL : ∀ (ts : List SplitPendingTarget),
      ((ts.map fun t => (xs.map (f t.R_reg)).flatten).flatten.flatMap g).count a =
      (ts.map fun t => (xs.map fun x => ((f t.R_reg x).flatMap g).count a).sum).sum := by
    intro ts; induction ts with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.flatten_cons, List.flatMap_append, List.count_append, List.sum_cons, ih, hxs_sum]
  have hR : ∀ (ts : List SplitPendingTarget),
      ((xs.map fun x => (ts.map fun t => f t.R_reg x).flatten).flatten.flatMap g).count a =
      (xs.map fun x => (ts.map fun t => ((f t.R_reg x).flatMap g).count a).sum).sum := by
    clear h hL; intro ts; induction xs with
    | nil => simp
    | cons x xs ihx => simp only [List.map_cons, List.flatten_cons, List.flatMap_append, List.count_append, List.sum_cons, hts_sum]; rw [ihx]
  have hswap : ∀ (ts : List SplitPendingTarget) (ys : List α) (cnt : SplitPendingTarget → α → Nat),
      (ts.map fun t => (ys.map fun y => cnt t y).sum).sum =
      (ys.map fun y => (ts.map fun t => cnt t y).sum).sum := by
    intro ts ys cnt; induction ts with
    | nil => induction ys with | nil => simp | cons _ _ ih => simp only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons, Nat.zero_add] at ih ⊢; exact ih
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih; induction ys with | nil => simp | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; have := ihy; omega
  rw [hL, hswap, ← hR]
  clear hL hR hswap
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.flatMap_append, List.count_append]
    rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

theorem reorgWF_splitPendingByTyDag_targets_counts (targets : List SplitPendingTarget)
    (v : SymVal) (ty : SymTy)
    (hdisj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hsp : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v ty = true) :
    (∀ ℓ, ((targets.map fun t => (splitPendingByTyDag t.R_reg v ty).2).flatten.flatMap mutBorrowsInAbsEntry).count ℓ =
      ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v ty).2.flatMap mutBorrowsInAbsEntry).count ℓ) ∧
    (∀ ℓ, ((targets.map fun t => (splitPendingByTyDag t.R_reg v ty).2).flatten.flatMap shrBorrowsInAbsEntry).count ℓ =
      ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v ty).2.flatMap shrBorrowsInAbsEntry).count ℓ) := by
  cases v with
  | bool _ | int _ _ | char _ | fnDef _ | loanMut _ _ | sym _ _ =>
    have hnil : (targets.map fun (_ : SplitPendingTarget) => ([] : List AbsProjEntry)).flatten = [] :=
      List.flatten_eq_nil_iff.mpr fun _ hm => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm; rfl
    cases ty <;> exact ⟨fun _ => by simp [splitPendingByTyDag, hnil], fun _ => by simp [splitPendingByTyDag, hnil]⟩
  | boxDerefPtr _ _ | bot _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ | variant _ _ _ _ =>
    cases ty <;> simp [splitPendingArgOKDag] at hsp
  | borrowMut ℓ w =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOKDag] at hsp
      | Mut =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at hsp
        have : sizeOf w < sizeOf (SymVal.borrowMut ℓ w) := by simp_wf; omega
        have ih := reorgWF_splitPendingByTyDag_targets_counts targets w ty' hdisj hsp.2
        have hsum := reorgWF_targets_contains_sum_eq_one hdisj hsp.1.1
        have hsplit : ∀ (g : AbsProjEntry → List Nat) (a : Nat),
            ((targets.map fun t => (splitPendingByTyDag t.R_reg w ty').2).flatten.flatMap g).count a =
              ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) w ty').2.flatMap g).count a →
            ((targets.map fun t => (splitPendingByTyDag t.R_reg (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).2).flatten.flatMap g).count a =
            ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).2.flatMap g).count a := by
          intro g a hih
          have hL : ∀ ts : List SplitPendingTarget,
              ((ts.map fun t => (splitPendingByTyDag t.R_reg (.borrowMut ℓ w) (.ref ρ' ty' .Mut)).2).flatten.flatMap g).count a =
              (ts.map fun t => (if t.R_reg.contains ρ' then (g (.borrowMut ℓ (.ignored ty'))).count a else 0) +
                ((splitPendingByTyDag t.R_reg w ty').2.flatMap g).count a).sum := by
            intro ts; induction ts with
            | nil => simp
            | cons t ts iht =>
              simp only [List.map_cons, List.flatten_cons, List.flatMap_append, List.count_append, List.sum_cons, iht]
              rw [splitPendingByTyDag]; dsimp only
              split <;> simp [List.flatMap_cons, List.count_append]
          have hsep : ∀ (ts : List SplitPendingTarget) (f1 f2 : SplitPendingTarget → Nat),
              (ts.map fun t => f1 t + f2 t).sum = (ts.map f1).sum + (ts.map f2).sum := by
            intro ts f1 f2; induction ts with | nil => simp | cons t ts iht => simp [List.map_cons, List.sum_cons]; omega
          have hsum_f : ∀ (ts : List SplitPendingTarget),
              ((ts.map fun t => (splitPendingByTyDag t.R_reg w ty').2).flatten.flatMap g).count a =
              (ts.map fun t => ((splitPendingByTyDag t.R_reg w ty').2.flatMap g).count a).sum := by
            intro ts; induction ts with | nil => simp | cons t ts iht => simp [List.map_cons, List.flatten_cons, List.flatMap_append, List.count_append, iht]
          have hmap_eq : ∀ (ts : List SplitPendingTarget) (c : Nat),
              (ts.map fun t => if t.R_reg.contains ρ' then c else 0).sum =
              c * (ts.map fun t => if t.R_reg.contains ρ' then 1 else 0).sum := by
            intro ts c; induction ts with
            | nil => simp
            | cons t ts iht => simp only [List.map_cons, List.sum_cons, iht, Nat.mul_add]; split <;> simp
          rw [hL, hsep, ← hsum_f, hmap_eq, hsum, Nat.mul_one, hih]
          rw [splitPendingByTyDag]; dsimp only
          simp only [hsp.1.1, ↓reduceIte, List.flatMap_cons, List.flatMap_append, List.count_append, List.flatMap_nil, List.append_nil]
        exact ⟨fun ℓ' => hsplit mutBorrowsInAbsEntry ℓ' (ih.1 ℓ'),
               fun ℓ' => hsplit shrBorrowsInAbsEntry ℓ' (ih.2 ℓ')⟩
    | _ => simp [splitPendingArgOKDag] at hsp
  | borrowShr ℓ ty_v =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingArgOKDag] at hsp
      | Shared =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at hsp
        have hsum := reorgWF_targets_contains_sum_eq_one hdisj hsp.1.1
        have hsplit : ∀ (g : AbsProjEntry → List Nat) (a : Nat),
            ((targets.map fun t => (splitPendingByTyDag t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2).flatten.flatMap g).count a =
            ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2.flatMap g).count a := by
          intro g a
          have hL : ∀ ts : List SplitPendingTarget,
              ((ts.map fun t => (splitPendingByTyDag t.R_reg (.borrowShr ℓ ty_v) (.ref ρ' ty' .Shared)).2).flatten.flatMap g).count a =
              (ts.map fun t => if t.R_reg.contains ρ' then (g (.borrowShr ℓ ty_v)).count a else 0).sum := by
            intro ts; induction ts with
            | nil => simp
            | cons t ts iht =>
              simp only [List.map_cons, List.flatten_cons, List.flatMap_append, List.count_append, List.sum_cons, iht]
              rw [splitPendingByTyDag]; split <;> simp
          have hmap_eq : ∀ (ts : List SplitPendingTarget) (c : Nat),
              (ts.map fun t => if t.R_reg.contains ρ' then c else 0).sum =
              c * (ts.map fun t => if t.R_reg.contains ρ' then 1 else 0).sum := by
            intro ts c; induction ts with
            | nil => simp
            | cons t ts iht => simp only [List.map_cons, List.sum_cons, iht, Nat.mul_add]; split <;> simp
          rw [hL, hmap_eq, hsum, Nat.mul_one, splitPendingByTyDag]
          simp only [hsp.1.1, ↓reduceIte, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact ⟨fun ℓ' => hsplit mutBorrowsInAbsEntry ℓ', fun ℓ' => hsplit shrBorrowsInAbsEntry ℓ'⟩
    | _ => simp [splitPendingArgOKDag] at hsp
  | symB σ ty_s =>
    have hzero : ∀ (g : AbsProjEntry → List Nat) (hg : ∀ R', g (.projBorrows σ ty R') = []) (a : Nat),
        ((targets.map fun t => (splitPendingByTyDag t.R_reg (.symB σ ty_s) ty).2).flatten.flatMap g).count a = 0 := by
      intro g hg a; apply List.count_eq_zero.mpr; intro hm
      rw [List.mem_flatMap] at hm; rcases hm with ⟨e, he, ha⟩
      simp only [List.mem_flatten, List.mem_map] at he; rcases he with ⟨_, ⟨t, _, rfl⟩, he'⟩
      rw [splitPendingByTyDag] at he'; split at he'
      · simp only [List.mem_singleton] at he'; subst he'; rw [hg] at ha; cases ha
      · cases he'
    refine ⟨fun ℓ' => ?_, fun ℓ' => ?_⟩
    · rw [hzero mutBorrowsInAbsEntry (fun _ => rfl) ℓ']
      rw [splitPendingByTyDag]; split <;> simp [mutBorrowsInAbsEntry]
    · rw [hzero shrBorrowsInAbsEntry (fun _ => rfl) ℓ']
      rw [splitPendingByTyDag]; split <;> simp [shrBorrowsInAbsEntry]
  | box w =>
    cases ty with
    | box ty' =>
      have : sizeOf w < sizeOf (SymVal.box w) := by simp_wf
      simpa [splitPendingByTyDag] using reorgWF_splitPendingByTyDag_targets_counts targets w ty' hdisj
        (by simpa [splitPendingArgOKDag] using hsp)
    | _ => simp [splitPendingArgOKDag] at hsp
  | tuple vs =>
    cases ty with
    | tuple ts =>
      rw [splitPendingArgOKDag] at hsp; simp only [Bool.and_eq_true, List.all_eq_true] at hsp
      have hsub : ∀ p ∈ vs.attach.zip ts,
          (∀ ℓ, ((targets.map fun t => (splitPendingByTyDag t.R_reg p.1.1 p.2).2).flatten.flatMap mutBorrowsInAbsEntry).count ℓ =
            ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) p.1.1 p.2).2.flatMap mutBorrowsInAbsEntry).count ℓ) ∧
          (∀ ℓ, ((targets.map fun t => (splitPendingByTyDag t.R_reg p.1.1 p.2).2).flatten.flatMap shrBorrowsInAbsEntry).count ℓ =
            ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) p.1.1 p.2).2.flatMap shrBorrowsInAbsEntry).count ℓ) := by
        rintro ⟨⟨vᵢ, hvᵢ⟩, tᵢ⟩ hm
        have : sizeOf vᵢ < sizeOf (SymVal.tuple vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTyDag_targets_counts targets vᵢ tᵢ hdisj (hsp.2 _ hm)
      refine ⟨fun ℓ' => ?_, fun ℓ' => ?_⟩
      · have heq := reorgWF_sum_flatten_count targets (vs.attach.zip ts)
          (fun R p => (splitPendingByTyDag R p.1.1 p.2).2) mutBorrowsInAbsEntry ℓ' (fun p hp => (hsub p hp).1 ℓ')
        simpa [splitPendingByTyDag, List.map_map, Function.comp_def] using heq
      · have heq := reorgWF_sum_flatten_count targets (vs.attach.zip ts)
          (fun R p => (splitPendingByTyDag R p.1.1 p.2).2) shrBorrowsInAbsEntry ℓ' (fun p hp => (hsub p hp).2 ℓ')
        simpa [splitPendingByTyDag, List.map_map, Function.comp_def] using heq
    | _ => simp [splitPendingArgOKDag] at hsp
  | array elemTy vs =>
    cases ty with
    | array ty' len =>
      rw [splitPendingArgOKDag] at hsp; simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at hsp
      have hsub : ∀ p ∈ vs.attach,
          (∀ ℓ, ((targets.map fun t => (splitPendingByTyDag t.R_reg p.1 ty').2).flatten.flatMap mutBorrowsInAbsEntry).count ℓ =
            ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) p.1 ty').2.flatMap mutBorrowsInAbsEntry).count ℓ) ∧
          (∀ ℓ, ((targets.map fun t => (splitPendingByTyDag t.R_reg p.1 ty').2).flatten.flatMap shrBorrowsInAbsEntry).count ℓ =
            ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) p.1 ty').2.flatMap shrBorrowsInAbsEntry).count ℓ) := by
        rintro ⟨vᵢ, hvᵢ⟩ _
        have : sizeOf vᵢ < sizeOf (SymVal.array elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTyDag_targets_counts targets vᵢ ty' hdisj (hsp.2 ⟨vᵢ, hvᵢ⟩)
      refine ⟨fun ℓ' => ?_, fun ℓ' => ?_⟩
      · have heq := reorgWF_sum_flatten_count targets vs.attach
          (fun R p => (splitPendingByTyDag R p.1 ty').2) mutBorrowsInAbsEntry ℓ' (fun p hp => (hsub p hp).1 ℓ')
        simpa [splitPendingByTyDag, List.map_map, Function.comp_def] using heq
      · have heq := reorgWF_sum_flatten_count targets vs.attach
          (fun R p => (splitPendingByTyDag R p.1 ty').2) shrBorrowsInAbsEntry ℓ' (fun p hp => (hsub p hp).2 ℓ')
        simpa [splitPendingByTyDag, List.map_map, Function.comp_def] using heq
    | _ => simp [splitPendingArgOKDag] at hsp
  | slice elemTy vs =>
    cases ty with
    | slice ty' =>
      rw [splitPendingArgOKDag] at hsp; simp only [List.all_eq_true, List.mem_attach, true_implies] at hsp
      have hsub : ∀ p ∈ vs.attach,
          (∀ ℓ, ((targets.map fun t => (splitPendingByTyDag t.R_reg p.1 ty').2).flatten.flatMap mutBorrowsInAbsEntry).count ℓ =
            ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) p.1 ty').2.flatMap mutBorrowsInAbsEntry).count ℓ) ∧
          (∀ ℓ, ((targets.map fun t => (splitPendingByTyDag t.R_reg p.1 ty').2).flatten.flatMap shrBorrowsInAbsEntry).count ℓ =
            ((splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) p.1 ty').2.flatMap shrBorrowsInAbsEntry).count ℓ) := by
        rintro ⟨vᵢ, hvᵢ⟩ _
        have : sizeOf vᵢ < sizeOf (SymVal.slice elemTy vs) := by have := list_mem_sizeOf_lt hvᵢ; simp_wf; omega
        exact reorgWF_splitPendingByTyDag_targets_counts targets vᵢ ty' hdisj (hsp ⟨vᵢ, hvᵢ⟩)
      refine ⟨fun ℓ' => ?_, fun ℓ' => ?_⟩
      · have heq := reorgWF_sum_flatten_count targets vs.attach
          (fun R p => (splitPendingByTyDag R p.1 ty').2) mutBorrowsInAbsEntry ℓ' (fun p hp => (hsub p hp).1 ℓ')
        simpa [splitPendingByTyDag, List.map_map, Function.comp_def] using heq
      · have heq := reorgWF_sum_flatten_count targets vs.attach
          (fun R p => (splitPendingByTyDag R p.1 ty').2) shrBorrowsInAbsEntry ℓ' (fun p hp => (hsub p hp).2 ℓ')
        simpa [splitPendingByTyDag, List.map_map, Function.comp_def] using heq
    | _ => simp [splitPendingArgOKDag] at hsp
termination_by sizeOf v

private theorem reorgWF_find?_perm_cons_filter (targets : List SplitPendingTarget)
    (aid : AbsId) (t : SplitPendingTarget)
    (ht_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (hf : targets.find? (fun t' => t'.pipeId == aid) = some t) :
    targets.Perm (t :: targets.filter (fun t' => t'.pipeId != aid)) := by
  induction targets with
  | nil => simp at hf
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at ht_nd
    simp only [List.find?_cons] at hf
    by_cases hx : (x.pipeId == aid) = true
    · simp only [hx, Option.some.injEq] at hf; subst hf
      have haid : x.pipeId = aid := beq_iff_eq.mp hx
      have hfilt : xs.filter (fun t' => t'.pipeId != aid) = xs :=
        List.filter_eq_self.mpr fun t' ht' => bne_iff_ne.mpr fun he => ht_nd.1 ⟨t', ht', he.trans haid.symm⟩
      have hxf : (x.pipeId != aid) = false := by simp [haid]
      simp only [List.filter_cons, hxf, Bool.false_eq_true, ↓reduceIte, hfilt]
      exact List.Perm.refl _
    · have hxf : (x.pipeId == aid) = false := Bool.eq_false_iff.mpr hx
      have hne : x.pipeId ≠ aid := fun he => hx (beq_iff_eq.mpr he)
      simp only [hxf] at hf
      simp only [List.filter_cons, bne_iff_ne.mpr hne, ↓reduceIte]
      exact (List.Perm.cons x (ih ht_nd.2 hf)).trans (List.Perm.swap t x _)

private theorem reorgWF_find?_filter_ne (ts : List SplitPendingTarget) {a b : AbsId} (hne : b ≠ a) :
    ts.find? (fun t' => t'.pipeId == b) = (ts.filter (fun t' => t'.pipeId != a)).find? (fun t' => t'.pipeId == b) := by
  induction ts with
  | nil => simp
  | cons y ys ih =>
    simp only [List.filter_cons, List.find?_cons]
    by_cases hyA : (y.pipeId != a) = true
    · simp only [hyA, ↓reduceIte, List.find?_cons]
      split
      · rfl
      · exact ih
    · have hy_eq : y.pipeId = a := by simpa using hyA
      have hyB : (y.pipeId == b) = false := beq_false_of_ne (hy_eq.symm ▸ hne.symm)
      simp [hyA, hyB, ih]

theorem reorgWF_abs_map_multiSplit_counts (As : List RegionAbs) (targets : List SplitPendingTarget)
    (es : SplitPendingTarget → List AbsProjEntry) (g : AbsProjEntry → List Nat) (a : Nat)
    (hAs_nd : (As.map RegionAbs.id).Nodup)
    (ht_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (ht_mem : ∀ t ∈ targets, t.pipeId ∈ As.map RegionAbs.id) :
    ((As.map fun A => match targets.find? (fun t => t.pipeId == A.id) with
      | some t => { A with entries := A.entries ++ es t }
      | none => A).flatMap (fun A => A.entries.flatMap g)).count a =
    (As.flatMap (fun A => A.entries.flatMap g)).count a + ((targets.map es).flatten.flatMap g).count a := by
  induction As generalizing targets with
  | nil =>
    have hnil : targets = [] := by
      cases targets with | nil => rfl | cons t _ => have := ht_mem t (.head _); simp at this
    subst hnil; simp
  | cons A As ih =>
    simp only [List.map_cons, List.nodup_cons] at hAs_nd
    cases hfind : targets.find? (fun t => t.pipeId == A.id) with
    | none =>
      have hne_t : ∀ t ∈ targets, t.pipeId ≠ A.id := fun t ht he => by
        have hm := List.find?_eq_none.mp hfind t ht; simp [he] at hm
      have hmem' : ∀ t ∈ targets, t.pipeId ∈ As.map RegionAbs.id := fun t ht =>
        (List.mem_cons.mp (ht_mem t ht)).elim (fun he => absurd he (hne_t t ht)) id
      simp only [List.map_cons, hfind, List.flatMap_cons, List.count_append, ih targets hAs_nd.2 ht_nd hmem']
      omega
    | some t =>
      let targets' := targets.filter (fun t' => t'.pipeId != A.id)
      have hperm : targets.Perm (t :: targets') := reorgWF_find?_perm_cons_filter targets A.id t ht_nd hfind
      have hnd' : (targets'.map SplitPendingTarget.pipeId).Nodup :=
        (hperm.map SplitPendingTarget.pipeId |>.nodup_iff.mp ht_nd).of_cons
      have hmem' : ∀ t' ∈ targets', t'.pipeId ∈ As.map RegionAbs.id := fun t' ht' => by
        have hm := List.mem_filter.mp ht'
        exact (List.mem_cons.mp (ht_mem t' hm.1)).elim (fun he => absurd (beq_iff_eq.mpr he) (by simpa using hm.2)) id
      have hcongr : As.map (fun B => match targets.find? (fun t' => t'.pipeId == B.id) with
            | some t' => { B with entries := B.entries ++ es t' } | none => B) =
          As.map (fun B => match targets'.find? (fun t' => t'.pipeId == B.id) with
            | some t' => { B with entries := B.entries ++ es t' } | none => B) := by
        apply List.map_congr_left; intro B hB
        have hne : B.id ≠ A.id := fun he => hAs_nd.1 (he ▸ List.mem_map.mpr ⟨B, hB, rfl⟩)
        rw [reorgWF_find?_filter_ne targets hne]
      have hp_es : ((targets.map es).flatten.flatMap g).count a =
          ((es t).flatMap g).count a + ((targets'.map es).flatten.flatMap g).count a := by
        have hp1 : (targets.map es).Perm (es t :: targets'.map es) := hperm.map es
        have hfl : ∀ {α : Type} (xs ys : List (List α)), xs.Perm ys → xs.flatten.Perm ys.flatten := by
          intro α xs ys hp; induction hp with
          | nil => exact .nil
          | cons _ _ ih => simp only [List.flatten_cons]; exact .append_left _ ih
          | swap a b l => simp only [List.flatten_cons, ← List.append_assoc]; exact .append_right l.flatten List.perm_append_comm
          | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
        rw [(cntPerm_flatMap (hfl _ _ hp1) g).count_eq a]
        simp [List.flatten_cons, List.flatMap_append, List.count_append]
      simp only [List.map_cons, hfind, hcongr, List.flatMap_cons, List.flatMap_append, List.count_append,
        ih targets' hAs_nd.2 hnd' hmem', hp_es]
      omega

theorem reorgWF_hole_erase_uniqueLoanMut {krate : Crate} {Ω Ω₁ : SymState}
    {h : SymHole} {v_old v_bot : SymVal}
    (hwf : PartialStateWF krate Ω) (hread : h.read? Ω = some v_old)
    (hwrite : h.write? Ω v_bot = some Ω₁)
    (hbotM : mutLoansInVal v_bot = []) (hbotS : shrLoansInVal v_bot = [])
    {ℓ : LLBC.Loan} (hmem : ℓ ∈ mutLoansInVal v_old) :
    ¬ Ω₁.containsLoanMut ℓ ∧ ¬ Ω₁.containsLoanShr ℓ ∧ (mutLoansInVal v_old).count ℓ ≤ 1 := by
  have hbalM := cntWrite?_hole_count_bal hread hwrite LocalSlot.mutLoans mutLoansInVal ℓ (fun _ => rfl)
    (fun C v => by have h1 := count_mutLoansInVal_plug C v ℓ; have h2 := count_mutLoansInVal_plug C v_old ℓ; omega)
  have hbalS := cntWrite?_hole_count_bal hread hwrite LocalSlot.shrLoans shrLoansInVal ℓ (fun _ => rfl)
    (fun C v => by have h1 := count_shrLoansInVal_plug C v ℓ; have h2 := count_shrLoansInVal_plug C v_old ℓ; omega)
  have hcΩ : Ω.allLoanDefs.count ℓ ≤ 1 := (nodup_iff_count_le_one Ω.allLoanDefs).mp hwf.uniqueLoanDefs ℓ
  have hdef0 : Ω.allLoanDefs.count ℓ = Ω.allMutLoans.count ℓ + Ω.allShrLoans.count ℓ := by
    simp [SymState.allLoanDefs, List.count_append]
  have hmΩ : Ω.containsLoanMut ℓ := by
    rcases cntWrite?_root_replace hread (SymHole.write?_read?_self hread) with ⟨x, _, _, hx, rfl, _⟩ | ⟨u, _, _, hu, rfl, _⟩
    · exact Or.inl ⟨x, _, hx, (mem_mutLoansInVal_iff ℓ _).mp ((mem_mutLoansInVal_plug h.ctx v_old ℓ).mpr (Or.inr hmem))⟩
    · exact Or.inr (Or.inl ⟨u, _, hu, (mem_mutLoansInVal_iff ℓ _).mp ((mem_mutLoansInVal_plug h.ctx v_old ℓ).mpr (Or.inr hmem))⟩)
  have hnsΩ : ¬ Ω.containsLoanShr ℓ := fun hs => (hwf.noMixedLoans ℓ hs).1 hmΩ
  have hzeroS0 : Ω.allShrLoans.count ℓ = 0 :=
    List.count_eq_zero.mpr (mt (mem_allShrLoans_iff_containsLoanShr Ω ℓ).mp hnsΩ)
  have hm1 := count_allMutLoans_eq Ω₁ ℓ; have hm0 := count_allMutLoans_eq Ω ℓ
  have hs1 := count_allShrLoans_eq Ω₁ ℓ; have hs0 := count_allShrLoans_eq Ω ℓ
  have habs : Ω₁.abs = Ω.abs := SymHole.write?_abs_eq hwrite
  have hstat : Ω₁.staticLoans = Ω.staticLoans := SymHole.write?_staticLoans_eq hwrite
  have hpos := List.count_pos_iff.mpr hmem
  rw [hbotM, List.count_nil] at hbalM; rw [hbotS, List.count_nil] at hbalS
  change ((Ω₁.locals.toList.flatMap fun p => p.2.mutLoans).count ℓ +
    (Ω₁.anons.toList.flatMap fun p => mutLoansInVal p.2).count ℓ) + (mutLoansInVal v_old).count ℓ =
    ((Ω.locals.toList.flatMap fun p => p.2.mutLoans).count ℓ +
    (Ω.anons.toList.flatMap fun p => mutLoansInVal p.2).count ℓ) + 0 at hbalM
  change ((Ω₁.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ +
    (Ω₁.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ) + (shrLoansInVal v_old).count ℓ =
    ((Ω.locals.toList.flatMap fun p => p.2.shrLoans).count ℓ +
    (Ω.anons.toList.flatMap fun p => shrLoansInVal p.2).count ℓ) + 0 at hbalS
  rw [habs] at hm1; rw [habs, hstat] at hs1
  have hzeroM1 : Ω₁.allMutLoans.count ℓ = 0 := by omega
  have hzeroS1 : Ω₁.allShrLoans.count ℓ = 0 := by omega
  refine ⟨fun hm => ?_, fun hs => ?_, by omega⟩
  · have := List.count_pos_iff.mpr ((mem_allMutLoans_iff_containsLoanMut Ω₁ ℓ).mpr hm); omega
  · have := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr Ω₁ ℓ).mpr hs); omega

private theorem reorgWF_splitPending_replaceWithVal?_PartialStateWF {krate : Crate}
    {Ω Ω₁ Ω₂ : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner vo : SymVal}
    (hwf : PartialStateWF krate Ω)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hcan : v_inner.canSplitPendingMut = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁ vo = some Ω₂)
    (hvo_wf : ValWF krate true vo false) (hvo_lsf : reorgWF_loanShrFree vo = true)
    (hvo_sy : ∀ σ, (symsInVal vo).count σ ≤ (symsInVal v_inner).count σ)
    (hvo_ml : ∀ ℓ', (mutLoansInVal vo).count ℓ' = (mutLoansInVal v_inner).count ℓ')
    (hvo_sl : ∀ ℓ', (shrLoansInVal vo).count ℓ' = (shrLoansInVal v_inner).count ℓ')
    (hvo_mb : ∀ ℓ', (mutBorrowsInVal vo).count ℓ' ≤ (mutBorrowsInVal v_inner).count ℓ') :
    PartialStateWF krate Ω₂ ∧
    (∀ ℓ', ℓ' ∈ mutBorrowsInVal v_inner → (mutBorrowsInVal vo).count ℓ' = 0 →
      ¬ Ω₂.containsBorrowMut ℓ' ∧ ¬ Ω₂.containsLoanShr ℓ' ∧ (mutBorrowsInVal v_inner).count ℓ' ≤ 1) := by
  have hwf₁ := reorgWF_write?_bot_PartialStateWF hwf hbor hupd₁
  have hcan' := reorgWF_canSplitPendingMut_imp hcan
  have hbotSyms : symsInVal (.bot (.ref .erased ty_in .Mut)) = [] := by simp [symsInVal, collectInVal]
  have hbotML : mutLoansInVal (.bot (.ref .erased ty_in .Mut)) = [] := by simp [mutLoansInVal, collectInVal]
  have hbotMB : mutBorrowsInVal (.bot (.ref .erased ty_in .Mut)) = [] := by simp [mutBorrowsInVal, collectInVal]
  have hbotSL : shrLoansInVal (.bot (.ref .erased ty_in .Mut)) = [] := by simp [shrLoansInVal, collectInVal]
  have hvin_sl : shrLoansInVal v_inner = [] := List.eq_nil_iff_forall_not_mem.mpr fun ℓ' hm => by
    rw [mem_shrLoansInVal_iff] at hm
    have : ∀ v, reorgWF_loanShrFree v = true → v.containsLoanShr ℓ' = false := fun v hls => by
      induction v using SymVal.ind with
      | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _
      | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ => simp [SymVal.containsLoanShr]
      | loanShr _ _ => rw [reorgWF_loanShrFree.eq_def] at hls; cases hls
      | box _ ih | borrowMut _ _ ih => rw [reorgWF_loanShrFree.eq_def] at hls; simpa [SymVal.containsLoanShr] using ih hls
      | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
        rw [reorgWF_loanShrFree.eq_def] at hls; simp only [List.all_eq_true, List.mem_attach, true_implies] at hls
        simp only [SymVal.containsLoanShr, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        intro ⟨f, hf⟩; exact ih f hf (hls ⟨f, hf⟩)
    have hc := this v_inner hcan'.2; rw [hm] at hc; cases hc
  have hvo_sl0 : ∀ ℓ', (shrLoansInVal vo).count ℓ' = 0 := fun ℓ' => by rw [hvo_sl ℓ', hvin_sl, List.count_nil]
  have hvo_noLS : ∀ ℓ', vo.containsLoanShr ℓ' = false := fun ℓ' => by
    cases h : vo.containsLoanShr ℓ' with | false => rfl | true =>
      have := List.count_pos_iff.mpr ((mem_shrLoansInVal_iff ℓ' vo).mpr h); have := hvo_sl0 ℓ'; omega
  have hnoLoans_bot : (SymVal.bot (.ref .erased ty_in .Mut)).hasLoans = false := by simp [SymVal.hasLoans]
  obtain ⟨A, e, v_root, hfa, hA_mem, he, hv, hex⟩ := reorgWF_absHole_read?_mem_abs hloan
  have hloan₁ : (SymLoanTarget.absHole outerId idx .hole).read? Ω₁ = some (.loanMut ℓ ty_in) := by
    simpa [SymLoanTarget.read?, SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hloan
  have huniq₁ : Ω₁.UniqueAbsAt outerId := by simpa [SymState.UniqueAbsAt, SymHole.write?_abs_eq hupd₁] using huniqOuter
  have hwf₂ : PartialStateWF krate Ω₂ := by
    refine PartialStateWF_replaceWithVal? hwf₁ hloan₁ (fun _ ha => by injection ha with h'; subst h'; exact huniq₁) hupd₂
      (fun _ _ _ es hes => valToAbsEntries?_absEntryWF hes hvo_wf (Or.inl hvo_lsf))
      (fun _ hc => by cases hc) (fun _ _ _ heq hne => by cases heq; exact absurd rfl hne)
      (fun _ hc => by cases hc) (fun _ _ _ heq => by cases heq; exact Or.inl rfl)
      (fun σ => by
        by_cases hm : σ ∈ symsInVal v_inner
        · right; have hm' : σ ∈ symsInVal (.borrowMut ℓ v_inner) := by simpa [symsInVal, collectInVal_borrowMut] using hm
          obtain ⟨hnf, hle⟩ := reorgWF_hole_erase_uniqueSym hwf hbor hupd₁ hbotSyms hm'
          refine ⟨hnf, Nat.le_trans (hvo_sy σ) ?_⟩
          simpa [symsInVal, collectInVal_borrowMut] using hle
        · left; have := hvo_sy σ; simp [List.count_eq_zero.mpr hm] at this; omega)
      (fun ℓ' => by
        by_cases hm : ℓ' ∈ mutLoansInVal v_inner
        · right; have hm' : ℓ' ∈ mutLoansInVal (.borrowMut ℓ v_inner) := by simpa [mutLoansInVal, collectInVal_borrowMut] using hm
          obtain ⟨hnm, hns, hle⟩ := reorgWF_hole_erase_uniqueLoanMut hwf hbor hupd₁ hbotML hbotSL hm'
          refine ⟨Or.inr ⟨rfl, hnm, hns⟩, ?_⟩
          rw [hvo_ml ℓ']; simpa [mutLoansInVal, collectInVal_borrowMut] using hle
        · left; rw [hvo_ml ℓ', List.count_eq_zero.mpr hm]; omega)
      (fun ℓ' => by left; rw [hvo_sl0 ℓ']; omega)
      (fun ℓ' => by
        by_cases hm : ℓ' ∈ mutBorrowsInVal v_inner
        · right; have hm' : ℓ' ∈ mutBorrowsInVal (.borrowMut ℓ v_inner) := by simp [mutBorrowsInVal, collectInVal_borrowMut, hm]
          obtain ⟨hnb, hns, hle⟩ := reorgWF_hole_erase_uniqueBorrowMut hwf hbor hupd₁ hbotMB hbotSL hm'
          refine ⟨hnb, hns, Nat.le_trans (hvo_mb ℓ') ?_⟩
          simp only [cntMutBorrowsInVal_borrowMut, List.count_cons] at hle; split at hle <;> omega
        · left; have := hvo_mb ℓ'; simp [List.count_eq_zero.mpr hm] at this; omega)
      (fun ℓ' hc => by rw [hvo_noLS ℓ'] at hc; cases hc)
      (fun ℓ' hc => by
        right; right
        rcases hc with hm | hb
        · have hm_vo : ℓ' ∈ mutLoansInVal v_inner :=
            List.count_pos_iff.mp (hvo_ml ℓ' ▸ List.count_pos_iff.mpr ((mem_mutLoansInVal_iff ℓ' vo).mpr hm))
          have hm' : ℓ' ∈ mutLoansInVal (.borrowMut ℓ v_inner) := by simpa [mutLoansInVal, collectInVal_borrowMut] using hm_vo
          exact (reorgWF_hole_erase_uniqueLoanMut hwf hbor hupd₁ hbotML hbotSL hm').2.1
        · have hm_vo : ℓ' ∈ mutBorrowsInVal v_inner :=
            List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr ((mem_mutBorrowsInVal_iff ℓ' vo).mpr hb)) (hvo_mb ℓ'))
          have hm' : ℓ' ∈ mutBorrowsInVal (.borrowMut ℓ v_inner) := by
            simp [mutBorrowsInVal, collectInVal_borrowMut, hm_vo]
          exact (reorgWF_hole_erase_uniqueBorrowMut hwf hbor hupd₁ hbotMB hbotSL hm').2.1)
      (fun ℓ' hc => by exfalso; rw [← mem_resBorrowsInVal_iff, hvo_wf.resBorrowsInVal_eq_nil] at hc; cases hc)
  refine ⟨hwf₂, fun ℓ' hm hvo0 => ?_⟩
  have hm' : ℓ' ∈ mutBorrowsInVal (.borrowMut ℓ v_inner) := by simp [mutBorrowsInVal, collectInVal_borrowMut, hm]
  obtain ⟨hnb, hns, hle⟩ := reorgWF_hole_erase_uniqueBorrowMut hwf hbor hupd₁ hbotMB hbotSL hm'
  have hle' : (mutBorrowsInVal v_inner).count ℓ' ≤ 1 := by
    simp only [cntMutBorrowsInVal_borrowMut, List.count_cons] at hle; split at hle <;> omega
  have hfa₁ : Ω₁.findAbs? outerId = some A := by simpa [SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using hfa
  have he₁ := he
  simp only [SymLoanTarget.replaceWithVal?, hfa₁, he, hv, SymValCtx.extract?_hole,
    Option.isSome_some, ↓reduceIte, Option.map_eq_some_iff] at hupd₂
  rcases hupd₂ with ⟨es, hes, rfl⟩
  obtain ⟨_, c2, c3, _, _, _, _⟩ := valToAbsEntries?_counts vo es hes
  have hpermΩ₁ := cntPerm_cons_removeAbs_of_findAbs? hfa₁ huniq₁
  have hpermΩ₂ := cntPerm_updateAbsEntries_of_findAbs? (A.entries.take idx ++ es ++ A.entries.drop (idx + 1)) hfa₁ huniq₁
  obtain ⟨hA_eq, _⟩ := reorgWF_list_set_eq_take_drop A.entries idx e e he
  obtain ⟨_, e2, e3, _⟩ := reorgWF_absEntry_loanVal?_valSyms hv
  simp only [SymValCtx.extract?_hole] at hex; injection hex with hex'; subst hex'
  have hnotB₂ : ¬ (Ω₁.updateAbsEntries outerId (A.entries.take idx ++ es ++ A.entries.drop (idx + 1))).containsBorrowMut ℓ' := fun hc => by
    have hpos := List.count_pos_iff.mpr ((mem_allMutBorrows_iff_containsBorrowMut _ ℓ').mpr hc)
    have hz1 : Ω₁.allMutBorrows.count ℓ' = 0 := List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω₁ ℓ').mp hnb)
    rw [SymState.count_allMutBorrows_eq] at hpos hz1
    have hp1 := (cntPerm_flatMap hpermΩ₁ mutBorrowsInAbs).count_eq ℓ'
    have hp2 := (cntPerm_flatMap hpermΩ₂ mutBorrowsInAbs).count_eq ℓ'
    simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 hpos hz1
    dsimp only [mutBorrowsInAbs] at hp1 hp2
    have hsplit : ((A.entries.take idx ++ es ++ A.entries.drop (idx + 1)).flatMap mutBorrowsInAbsEntry).count ℓ' + (mutBorrowsInAbsEntry e).count ℓ' =
        (A.entries.flatMap mutBorrowsInAbsEntry).count ℓ' + (es.flatMap mutBorrowsInAbsEntry).count ℓ' := by
      have hA' : A.entries.flatMap mutBorrowsInAbsEntry =
          (A.entries.take idx).flatMap mutBorrowsInAbsEntry ++ mutBorrowsInAbsEntry e ++
          (A.entries.drop (idx + 1)).flatMap mutBorrowsInAbsEntry := by
        conv => lhs; rw [hA_eq]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hA']; simp only [List.flatMap_append, List.count_append]; omega
    have he0 : (mutBorrowsInAbsEntry e).count ℓ' = 0 := by rw [e2 ℓ']; simp [mutBorrowsInVal, collectInVal]
    rw [c2 ℓ', hvo0, he0] at hsplit; omega
  have hnotS₂ : ¬ (Ω₁.updateAbsEntries outerId (A.entries.take idx ++ es ++ A.entries.drop (idx + 1))).containsLoanShr ℓ' := fun hc => by
    have hpos := List.count_pos_iff.mpr ((mem_allShrLoans_iff_containsLoanShr _ ℓ').mpr hc)
    have hz1 : Ω₁.allShrLoans.count ℓ' = 0 := List.count_eq_zero.mpr (mt (mem_allShrLoans_iff_containsLoanShr Ω₁ ℓ').mp hns)
    rw [count_allShrLoans_eq] at hpos hz1
    have hp1 := (cntPerm_flatMap hpermΩ₁ shrLoansInAbs).count_eq ℓ'
    have hp2 := (cntPerm_flatMap hpermΩ₂ shrLoansInAbs).count_eq ℓ'
    simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons, cntUpdateAbsEntries_staticLoans] at hp1 hp2 hpos hz1
    dsimp only [shrLoansInAbs] at hp1 hp2
    have hsplit : ((A.entries.take idx ++ es ++ A.entries.drop (idx + 1)).flatMap shrLoansInAbsEntry).count ℓ' + (shrLoansInAbsEntry e).count ℓ' =
        (A.entries.flatMap shrLoansInAbsEntry).count ℓ' + (es.flatMap shrLoansInAbsEntry).count ℓ' := by
      have hA' : A.entries.flatMap shrLoansInAbsEntry =
          (A.entries.take idx).flatMap shrLoansInAbsEntry ++ shrLoansInAbsEntry e ++
          (A.entries.drop (idx + 1)).flatMap shrLoansInAbsEntry := by
        conv => lhs; rw [hA_eq]; simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [hA']; simp only [List.flatMap_append, List.count_append]; omega
    have he0 : (shrLoansInAbsEntry e).count ℓ' = 0 := by rw [e3 ℓ']; simp [shrLoansInVal, collectInVal]
    rw [c3 ℓ', hvo_sl0 ℓ', he0] at hsplit; omega
  exact ⟨hnotB₂, hnotS₂, hle'⟩

theorem PartialStateWF.splitPendingMutBorrow {krate : Crate} {Ω Ω₁ Ω₂ : SymState}
    {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {R_reg : List RegionVar} {A_pipe : RegionAbs}
    (hwf : PartialStateWF krate Ω)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hvalid : v_inner.canSplitPendingMut = true)
    (hsplitOK : splitPendingArgOK R_reg v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTy R_reg v_inner ty_in).1 = some Ω₂)
    (hpipe : Ω₂.findAbs? pipeId = some A_pipe)
    (huniqPipe : Ω₂.UniqueAbsAt pipeId) :
    PartialStateWF krate (Ω₂.updateAbsEntries pipeId
      (A_pipe.entries ++ (splitPendingByTy R_reg v_inner ty_in).2)) := by
  have hvWF : ValWF krate false v_inner := (ValWF.borrowMut_iff ℓ v_inner).mp (PartialStateWF_read?_hole hwf hbor)
  have hvWF_false := reorgWF_valWF_allowRes_false hvWF (reorgWF_canSplitPendingMut_imp hvalid).1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, h9, h10, h11⟩ :=
    reorgWF_splitPendingByTy_spec R_reg v_inner ty_in hvWF_false hvalid hsplitOK
  obtain ⟨hwf₂, hdisj₂⟩ := reorgWF_splitPending_replaceWithVal?_PartialStateWF hwf hloan huniqOuter hbor hvalid
    hupd₁ hupd₂ h1 h2 h9 h10 h11 (fun ℓ' => by have := h7 ℓ'; omega)
  let es := (splitPendingByTy R_reg v_inner ty_in).2
  have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hpipe huniqPipe
  have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (A_pipe.entries ++ es) hpipe huniqPipe
  have hA_mem : A_pipe ∈ Ω₂.abs := List.mem_of_find?_eq_some hpipe
  have hes_mb : ∀ ℓ', ℓ' ∈ es.flatMap mutBorrowsInAbsEntry →
      ¬ Ω₂.containsBorrowMut ℓ' ∧ ¬ Ω₂.containsLoanShr ℓ' ∧ (es.flatMap mutBorrowsInAbsEntry).count ℓ' ≤ 1 := by
    intro ℓ' hm
    dsimp only [es] at hm
    have hpos := List.count_pos_iff.mpr hm
    have heq := h7 ℓ'
    have hmem_v : ℓ' ∈ mutBorrowsInVal v_inner := List.count_pos_iff.mp (by omega)
    have hmb_le : (mutBorrowsInVal v_inner).count ℓ' ≤ 1 := by
      have hm' : ℓ' ∈ mutBorrowsInVal (.borrowMut ℓ v_inner) := by simp [mutBorrowsInVal, collectInVal_borrowMut, hmem_v]
      have hle := (reorgWF_hole_erase_uniqueBorrowMut hwf hbor hupd₁
        (by simp [mutBorrowsInVal, collectInVal]) (by simp [shrLoansInVal, collectInVal]) hm').2.2
      simp only [cntMutBorrowsInVal_borrowMut, List.count_cons] at hle; split at hle <;> omega
    have hvo0 : (mutBorrowsInVal (splitPendingByTy R_reg v_inner ty_in).1).count ℓ' = 0 := by omega
    obtain ⟨hnb, hns, hle⟩ := hdisj₂ ℓ' hmem_v hvo0
    dsimp only [es]; exact ⟨hnb, hns, by omega⟩
  have hnoMix' : (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ es)).NoMixedLoans := by
    refine reorgWF_noMixedLoans_of_sub (Ps := fun _ => False) (Pm := fun _ => False)
      (Pb := fun ℓ' => ℓ' ∈ es.flatMap mutBorrowsInAbsEntry) hwf₂.noMixedLoans
      (fun ℓ' => ⟨?_, ?_, ?_⟩) (fun _ h => False.elim h) (fun _ h => False.elim h)
      (fun ℓ' hb => (hes_mb ℓ' hb).2.1)
    · rintro (h | h | h | ⟨B, hB, hBc⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · simp only [RegionAbs.containsLoanShr, List.any_append, List.any_eq_true, Bool.or_eq_true] at hBc
          rcases hBc with hA | ⟨e, he, hc⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨A_pipe, hA_mem, List.any_eq_true.mpr hA⟩)))
          · exfalso; have hmem := (mem_shrLoansInAbsEntry_iff ℓ' e).mpr hc
            have hnil : e ∈ es → shrLoansInAbsEntry e = [] := fun hx => List.flatMap_eq_nil_iff.mp h5 e hx
            rw [hnil he] at hmem; cases hmem
        · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨B, hpΩ.symm.subset (.tail _ hBrem), hBc⟩)))
    · rintro (h | h | ⟨B, hB, hBc⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · simp only [RegionAbs.containsLoanMut, List.any_append, List.any_eq_true, Bool.or_eq_true] at hBc
          rcases hBc with hA | ⟨e, he, hc⟩
          · exact Or.inl (Or.inr (Or.inr ⟨A_pipe, hA_mem, List.any_eq_true.mpr hA⟩))
          · exfalso; have hmem := (mem_mutLoansInAbsEntry_iff ℓ' e).mpr hc
            have hnil : e ∈ es → mutLoansInAbsEntry e = [] := fun hx => List.flatMap_eq_nil_iff.mp h4 e hx
            rw [hnil he] at hmem; cases hmem
        · exact Or.inl (Or.inr (Or.inr ⟨B, hpΩ.symm.subset (.tail _ hBrem), hBc⟩))
    · rintro (h | h | ⟨B, hB, hBc⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · simp only [RegionAbs.containsBorrowMut, List.any_append, List.any_eq_true, Bool.or_eq_true] at hBc
          rcases hBc with hA | ⟨e, he, hc⟩
          · exact Or.inl (Or.inr (Or.inr ⟨A_pipe, hA_mem, List.any_eq_true.mpr hA⟩))
          · exact Or.inr (List.mem_flatMap.mpr ⟨e, he, (mem_mutBorrowsInAbsEntry_iff ℓ' e).mpr hc⟩)
        · exact Or.inl (Or.inr (Or.inr ⟨B, hpΩ.symm.subset (.tail _ hBrem), hBc⟩))
  refine
    { localsWF := hwf₂.localsWF
      anonsWF := hwf₂.anonsWF
      absWF := fun B hB => by
        rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · exact (hwf₂.absWF A_pipe hA_mem).withEntries fun e he =>
            (List.mem_append.mp he).elim ((hwf₂.absWF A_pipe hA_mem).entriesWF e) (h3 e)
        · exact hwf₂.absWF B (hpΩ.symm.subset (.tail _ hBrem))
      allUniqueAbs := hwf₂.allUniqueAbs.updateAbsEntries pipeId _
      parentsWF := hwf₂.parentsWF.updateAbsEntries pipeId _
      noMixedLoans := hnoMix'
      staticLoansWF := reorgWF_staticLoansWF_of_sub hwf₂.staticLoansWF hnoMix' (fun _ => rfl) (fun _ hr => Or.inl hr) (fun _ _ _ h => h)
      uniqueSym := reorgWF_uniqueSym_of_delta hwf₂.uniqueSym fun σ => by
        left; rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have hp1 := cntPerm_sum_map hpΩ (fun B : RegionAbs => (valSymsInAbs B).count σ)
        have hp2 := cntPerm_sum_map hpΩ' (fun B : RegionAbs => (valSymsInAbs B).count σ)
        simp only [List.map_cons, List.sum_cons, SymState.absCountValSym, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
        have hcA : (valSymsInAbs { A_pipe with entries := A_pipe.entries ++ es }).count σ = (valSymsInAbs A_pipe).count σ := by
          dsimp only [es]; simp [valSymsInAbs, List.flatMap_append, h6]
        dsimp only [es] at hp1 hp2 hcA ⊢; omega
      uniqueLoanDefs := reorgWF_uniqueLoanDefs_of_delta hwf₂.uniqueLoanDefs fun ℓ' => by
        left; rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
        have hpM1 := (cntPerm_flatMap hpΩ mutLoansInAbs).count_eq ℓ'
        have hpM2 := (cntPerm_flatMap hpΩ' mutLoansInAbs).count_eq ℓ'
        have hpS1 := (cntPerm_flatMap hpΩ shrLoansInAbs).count_eq ℓ'
        have hpS2 := (cntPerm_flatMap hpΩ' shrLoansInAbs).count_eq ℓ'
        simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hpM1 hpM2 hpS1 hpS2 ⊢
        have hst_eq : (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ es)).getStaticLoan? ℓ' = Ω₂.getStaticLoan? ℓ' := rfl
        have hmA : (mutLoansInAbs { A_pipe with entries := A_pipe.entries ++ es }).count ℓ' = (mutLoansInAbs A_pipe).count ℓ' := by
          dsimp only [es]; simp [mutLoansInAbs, List.flatMap_append, h4]
        have hsA : (shrLoansInAbs { A_pipe with entries := A_pipe.entries ++ es }).count ℓ' = (shrLoansInAbs A_pipe).count ℓ' := by
          dsimp only [es]; simp [shrLoansInAbs, List.flatMap_append, h5]
        dsimp only [es] at hpM1 hpM2 hpS1 hpS2 hmA hsA hst_eq ⊢
        rw [hst_eq]; omega
      uniqueBorrowMut := reorgWF_uniqueBorrowMut_of_delta hwf₂.uniqueBorrowMut fun ℓ' => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have hp1 := (cntPerm_flatMap hpΩ mutBorrowsInAbs).count_eq ℓ'
        have hp2 := (cntPerm_flatMap hpΩ' mutBorrowsInAbs).count_eq ℓ'
        simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
        have hmbA : (mutBorrowsInAbs { A_pipe with entries := A_pipe.entries ++ es }).count ℓ' =
            (mutBorrowsInAbs A_pipe).count ℓ' + (es.flatMap mutBorrowsInAbsEntry).count ℓ' := by
          simp [mutBorrowsInAbs, List.flatMap_append, List.count_append]
        by_cases hm : ℓ' ∈ es.flatMap mutBorrowsInAbsEntry
        · obtain ⟨hnb, _, hle⟩ := hes_mb ℓ' hm
          right; refine ⟨hnb, ?_⟩
          have hz : Ω₂.allMutBorrows.count ℓ' = 0 := List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω₂ ℓ').mp hnb)
          rw [SymState.count_allMutBorrows_eq] at hz
          dsimp only [es] at hp1 hp2 hmbA hle ⊢; omega
        · left; have hc0 := List.count_eq_zero.mpr hm
          dsimp only [es] at hp1 hp2 hmbA hc0 ⊢; omega }

theorem PartialStateWF.splitPendingMutBorrowMulti {krate : Crate} {Ω Ω₁ Ω₂ : SymState}
    {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_in : SymTy} {v_inner : SymVal}
    {targets : List SplitPendingTarget}
    (hwf : PartialStateWF krate Ω)
    (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_in))
    (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_inner))
    (hvalid : v_inner.canSplitPendingMut = true)
    (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_in .Mut)) = some Ω₁)
    (hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1 = some Ω₂)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe, Ω₂.findAbs? t.pipeId = some A_pipe) :
    PartialStateWF krate (updateAbsListMultiSplit Ω₂ targets v_inner ty_in) := by
  have hvWF : ValWF krate false v_inner := (ValWF.borrowMut_iff ℓ v_inner).mp (PartialStateWF_read?_hole hwf hbor)
  have hvWF_false := reorgWF_valWF_allowRes_false hvWF (reorgWF_canSplitPendingMut_imp hvalid).1
  obtain ⟨h1, h2, _, _, _, _, h7, _, h9, h10, h11⟩ :=
    reorgWF_splitPendingByTyDag_spec (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in hvWF_false hvalid hsplitOK
  obtain ⟨hwf₂, hdisj₂⟩ := reorgWF_splitPending_replaceWithVal?_PartialStateWF hwf hloan huniqOuter hbor hvalid
    hupd₁ hupd₂ h1 h2 h9 h10 h11 (fun ℓ' => by have := h7 ℓ'; omega)
  let es_of : SplitPendingTarget → List AbsProjEntry := fun t => (splitPendingByTyDag t.R_reg v_inner ty_in).2
  have h_ok : ∀ t ∈ targets, ∀ e ∈ es_of t, AbsEntryWF krate e ∧ mutLoansInAbsEntry e = [] ∧
      shrLoansInAbsEntry e = [] ∧ valSymsInAbsEntry e = [] :=
    fun t _ => reorgWF_splitPendingByTyDag_entries_ok t.R_reg (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in hvWF_false hsplitOK
  have htc := (reorgWF_splitPendingByTyDag_targets_counts targets v_inner ty_in htargets_disj hsplitOK).1
  have hmem_ids : ∀ t ∈ targets, t.pipeId ∈ Ω₂.abs.map RegionAbs.id := fun t ht => by
    obtain ⟨A, hA⟩ := hpipes t ht
    exact List.mem_map.mpr ⟨A, List.mem_of_find?_eq_some hA,
      beq_iff_eq.mp (List.find?_some (p := fun B : RegionAbs => B.id == t.pipeId) hA)⟩
  have hes_mb : ∀ ℓ', ℓ' ∈ ((targets.map es_of).flatten.flatMap mutBorrowsInAbsEntry) →
      ¬ Ω₂.containsBorrowMut ℓ' ∧ ¬ Ω₂.containsLoanShr ℓ' ∧
      ((targets.map es_of).flatten.flatMap mutBorrowsInAbsEntry).count ℓ' ≤ 1 := by
    intro ℓ' hm
    dsimp only [es_of] at hm ⊢
    have hpos := List.count_pos_iff.mpr hm
    rw [htc ℓ'] at hpos ⊢
    have heq := h7 ℓ'
    have hmem_v : ℓ' ∈ mutBorrowsInVal v_inner := List.count_pos_iff.mp (by omega)
    have hmb_le : (mutBorrowsInVal v_inner).count ℓ' ≤ 1 := by
      have hm' : ℓ' ∈ mutBorrowsInVal (.borrowMut ℓ v_inner) := by simp [mutBorrowsInVal, collectInVal_borrowMut, hmem_v]
      have hle := (reorgWF_hole_erase_uniqueBorrowMut hwf hbor hupd₁
        (by simp [mutBorrowsInVal, collectInVal]) (by simp [shrLoansInVal, collectInVal]) hm').2.2
      simp only [cntMutBorrowsInVal_borrowMut, List.count_cons] at hle; split at hle <;> omega
    have hvo0 : (mutBorrowsInVal (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inner ty_in).1).count ℓ' = 0 := by omega
    obtain ⟨hnb, hns, hle⟩ := hdisj₂ ℓ' hmem_v hvo0
    exact ⟨hnb, hns, by omega⟩
  have hnoMix' : (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).NoMixedLoans := by
    refine reorgWF_noMixedLoans_of_sub (Ps := fun _ => False) (Pm := fun _ => False)
      (Pb := fun ℓ' => ℓ' ∈ (targets.map es_of).flatten.flatMap mutBorrowsInAbsEntry) hwf₂.noMixedLoans
      (fun ℓ' => ⟨?_, ?_, ?_⟩) (fun _ h => False.elim h) (fun _ h => False.elim h)
      (fun ℓ' hb => (hes_mb ℓ' hb).2.1)
    · rintro (h | h | h | ⟨B, hB, hBc⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · simp only [updateAbsListMultiSplit, List.mem_map] at hB
        rcases hB with ⟨A, hA, rfl⟩
        cases hfind : targets.find? (fun t => t.pipeId == A.id) with
        | none => simp only [hfind] at hBc; exact Or.inl (Or.inr (Or.inr (Or.inr ⟨A, hA, hBc⟩)))
        | some t =>
          simp only [hfind, RegionAbs.containsLoanShr, List.any_append, List.any_eq_true, Bool.or_eq_true] at hBc
          rcases hBc with h1' | ⟨e, he, hc⟩
          · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr h1'⟩)))
          · exfalso; have hmem := (mem_shrLoansInAbsEntry_iff ℓ' e).mpr hc
            rw [(h_ok t (List.mem_of_find?_eq_some hfind) e he).2.2.1] at hmem; cases hmem
    · rintro (h | h | ⟨B, hB, hBc⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · simp only [updateAbsListMultiSplit, List.mem_map] at hB
        rcases hB with ⟨A, hA, rfl⟩
        cases hfind : targets.find? (fun t => t.pipeId == A.id) with
        | none => simp only [hfind] at hBc; exact Or.inl (Or.inr (Or.inr ⟨A, hA, hBc⟩))
        | some t =>
          simp only [hfind, RegionAbs.containsLoanMut, List.any_append, List.any_eq_true, Bool.or_eq_true] at hBc
          rcases hBc with h1' | ⟨e, he, hc⟩
          · exact Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr h1'⟩))
          · exfalso; have hmem := (mem_mutLoansInAbsEntry_iff ℓ' e).mpr hc
            rw [(h_ok t (List.mem_of_find?_eq_some hfind) e he).2.1] at hmem; cases hmem
    · rintro (h | h | ⟨B, hB, hBc⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · simp only [updateAbsListMultiSplit, List.mem_map] at hB
        rcases hB with ⟨A, hA, rfl⟩
        cases hfind : targets.find? (fun t => t.pipeId == A.id) with
        | none => simp only [hfind] at hBc; exact Or.inl (Or.inr (Or.inr ⟨A, hA, hBc⟩))
        | some t =>
          simp only [hfind, RegionAbs.containsBorrowMut, List.any_append, List.any_eq_true, Bool.or_eq_true] at hBc
          rcases hBc with h1' | ⟨e, he, hc⟩
          · exact Or.inl (Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr h1'⟩))
          · exact Or.inr (List.mem_flatMap.mpr ⟨e, List.mem_flatten.mpr
              ⟨es_of t, List.mem_map.mpr ⟨t, List.mem_of_find?_eq_some hfind, rfl⟩, he⟩,
              (mem_mutBorrowsInAbsEntry_iff ℓ' e).mpr hc⟩)
  refine
    { localsWF := hwf₂.localsWF
      anonsWF := hwf₂.anonsWF
      absWF := fun B hB => by
        simp only [updateAbsListMultiSplit, List.mem_map] at hB
        rcases hB with ⟨A, hA, rfl⟩
        cases hfind : targets.find? (fun t => t.pipeId == A.id) with
        | none => exact hwf₂.absWF A hA
        | some t =>
          exact (hwf₂.absWF A hA).withEntries fun e he =>
            (List.mem_append.mp he).elim ((hwf₂.absWF A hA).entriesWF e) (fun he' => (h_ok t (List.mem_of_find?_eq_some hfind) e he').1)
      allUniqueAbs := hwf₂.allUniqueAbs.of_abs_map_id_eq (by
        simp only [updateAbsListMultiSplit, List.map_map, Function.comp_def]
        apply List.map_congr_left; intro A _; split <;> rfl)
      parentsWF := hwf₂.parentsWF.of_map_abs (fun _ => by split <;> rfl) (fun _ => by split <;> rfl)
      noMixedLoans := hnoMix'
      staticLoansWF := reorgWF_staticLoansWF_of_sub hwf₂.staticLoansWF hnoMix' (fun _ => rfl) (fun _ hr => Or.inl hr) (fun _ _ _ h => h)
      uniqueSym := reorgWF_uniqueSym_of_delta hwf₂.uniqueSym fun σ => by
        left; rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have hloc : (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).locals = Ω₂.locals := rfl
        have han : (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).anons = Ω₂.anons := rfl
        have hsum := reorgWF_abs_map_multiSplit_counts Ω₂.abs targets es_of valSymsInAbsEntry σ hwf₂.allUniqueAbs htargets_nd hmem_ids
        have hzero : ((targets.map es_of).flatten.flatMap valSymsInAbsEntry).count σ = 0 :=
          List.count_eq_zero.mpr fun hm => by
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hm
            obtain ⟨l, hl, he'⟩ := List.mem_flatten.mp he
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
            rw [(h_ok t ht e he').2.2.2] at hmem; cases hmem
        have hconv : ∀ As : List RegionAbs, (As.map fun B => (valSymsInAbs B).count σ).sum =
            (As.flatMap fun B => B.entries.flatMap valSymsInAbsEntry).count σ := fun As => by
          rw [count_flatMap_eq_sum]; rfl
        dsimp only [SymState.absCountValSym, updateAbsListMultiSplit]
        dsimp only [es_of] at hsum hzero
        erw [hconv, hconv, hsum, hzero, Nat.add_zero]
      uniqueLoanDefs := reorgWF_uniqueLoanDefs_of_delta hwf₂.uniqueLoanDefs fun ℓ' => by
        left; rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
        have hsumM := reorgWF_abs_map_multiSplit_counts Ω₂.abs targets es_of mutLoansInAbsEntry ℓ' hwf₂.allUniqueAbs htargets_nd hmem_ids
        have hsumS := reorgWF_abs_map_multiSplit_counts Ω₂.abs targets es_of shrLoansInAbsEntry ℓ' hwf₂.allUniqueAbs htargets_nd hmem_ids
        have hzM : ((targets.map es_of).flatten.flatMap mutLoansInAbsEntry).count ℓ' = 0 :=
          List.count_eq_zero.mpr fun hm => by
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hm
            obtain ⟨l, hl, he'⟩ := List.mem_flatten.mp he
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
            rw [(h_ok t ht e he').2.1] at hmem; cases hmem
        have hzS : ((targets.map es_of).flatten.flatMap shrLoansInAbsEntry).count ℓ' = 0 :=
          List.count_eq_zero.mpr fun hm => by
            obtain ⟨e, he, hmem⟩ := List.mem_flatMap.mp hm
            obtain ⟨l, hl, he'⟩ := List.mem_flatten.mp he
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hl
            rw [(h_ok t ht e he').2.2.1] at hmem; cases hmem
        have hloc : (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).locals = Ω₂.locals := rfl
        have han : (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).anons = Ω₂.anons := rfl
        have hst : (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).getStaticLoan? ℓ' = Ω₂.getStaticLoan? ℓ' := rfl
        rw [hloc, han, hst]
        have hM_rhs : (Ω₂.abs.flatMap mutLoansInAbs).count ℓ' =
            (Ω₂.abs.flatMap fun A => A.entries.flatMap mutLoansInAbsEntry).count ℓ' := rfl
        have hS_rhs : (Ω₂.abs.flatMap shrLoansInAbs).count ℓ' =
            (Ω₂.abs.flatMap fun A => A.entries.flatMap shrLoansInAbsEntry).count ℓ' := rfl
        dsimp only [es_of, updateAbsListMultiSplit] at hsumM hsumS hzM hzS ⊢
        rw [hM_rhs, hS_rhs]; erw [hsumM, hsumS, hzM, hzS]; omega
      uniqueBorrowMut := reorgWF_uniqueBorrowMut_of_delta hwf₂.uniqueBorrowMut fun ℓ' => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have hsumB := reorgWF_abs_map_multiSplit_counts Ω₂.abs targets es_of mutBorrowsInAbsEntry ℓ' hwf₂.allUniqueAbs htargets_nd hmem_ids
        have hloc : (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).locals = Ω₂.locals := rfl
        have han : (updateAbsListMultiSplit Ω₂ targets v_inner ty_in).anons = Ω₂.anons := rfl
        rw [hloc, han]
        have hB_rhs : (Ω₂.abs.flatMap mutBorrowsInAbs).count ℓ' =
            (Ω₂.abs.flatMap fun A => A.entries.flatMap mutBorrowsInAbsEntry).count ℓ' := rfl
        dsimp only [es_of, updateAbsListMultiSplit] at hsumB ⊢
        rw [hB_rhs]; erw [hsumB]
        by_cases hm : ℓ' ∈ (targets.map es_of).flatten.flatMap mutBorrowsInAbsEntry
        · obtain ⟨hnb, _, hle⟩ := hes_mb ℓ' hm
          right; refine ⟨hnb, ?_⟩
          have hz : Ω₂.allMutBorrows.count ℓ' = 0 := List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω₂ ℓ').mp hnb)
          rw [SymState.count_allMutBorrows_eq] at hz
          dsimp only [es_of] at hle; omega
        · left; have hc0 := List.count_eq_zero.mpr hm
          dsimp only [es_of] at hc0; omega }

/-! ### 2.5 Flat & DAG Region-Abstraction Ending (`endAbsFlat`, `endAbsDag`) -/

theorem reorgWF_hasBorrows_false_mutBorrows {v : SymVal} (h : v.hasBorrows = false) :
    mutBorrowsInVal v = [] := by
  induction v using SymVal.ind with
  | borrowMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | symB _ _ => simp [SymVal.hasBorrows] at h
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | loanMut _ _ | sym _ _ | ignored _ =>
    simp [mutBorrowsInVal, collectInVal]
  | box _ ih | loanShr _ _ ih => simpa [mutBorrowsInVal] using ih (by simpa [SymVal.hasBorrows] using h)
  | tuple _ ih =>
    simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [mutBorrowsInVal, collectInVal_tuple, List.flatMap_eq_nil_iff]
    exact fun f hf => ih f hf (h ⟨f, hf⟩)
  | variant _ _ _ _ ih =>
    simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [mutBorrowsInVal, collectInVal_variant, List.flatMap_eq_nil_iff]
    exact fun f hf => ih f hf (h ⟨f, hf⟩)
  | array _ _ ih =>
    simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [mutBorrowsInVal, collectInVal_array, List.flatMap_eq_nil_iff]
    exact fun f hf => ih f hf (h ⟨f, hf⟩)
  | slice _ _ ih =>
    simp only [SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [mutBorrowsInVal, collectInVal_slice, List.flatMap_eq_nil_iff]
    exact fun f hf => ih f hf (h ⟨f, hf⟩)

private structure reorgWF_PreParentsWF (krate : Crate) (releasingAid : AbsId) (Ω : SymState) : Prop where
  localsWF       : ∀ x s, Ω.getLocal? x = some s → SlotWF krate s
  anonsWF        : ∀ u v, Ω.getAnon? u = some v → ValWF krate false v
  absWF          : ∀ A ∈ Ω.abs, AbsWF krate A
  allUniqueAbs   : Ω.AllUniqueAbs
  parentsWF      : (Ω.removeParentAll releasingAid).ParentsWF
  absFresh       : Ω.AbsIdFresh releasingAid
  noMixedLoans   : Ω.NoMixedLoans
  staticLoansWF  : Ω.StaticLoansWF
  uniqueSym      : Ω.UniqueSym
  uniqueLoanDefs : Ω.UniqueLoanDefs
  uniqueBorrowMut : Ω.UniqueBorrowMut

private theorem reorgWF_PreParentsWF.removeParentAll {krate : Crate} {aid : AbsId} {Ω : SymState}
    (h : reorgWF_PreParentsWF krate aid Ω) : PartialStateWF krate (Ω.removeParentAll aid) :=
  { localsWF := h.localsWF
    anonsWF := h.anonsWF
    absWF := fun B hB => by
      simp only [SymState.removeParentAll, List.mem_map] at hB
      rcases hB with ⟨A, hA, rfl⟩; exact (h.absWF A hA).removeParent aid
    allUniqueAbs := h.allUniqueAbs.removeParentAll aid
    parentsWF := h.parentsWF
    noMixedLoans := fun ℓ hs => by
      have hss : Ω.containsLoanShr ℓ := by
        rcases hs with h1 | h2 | h3 | ⟨B, hB, hBc⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB; exact Or.inr (Or.inr (Or.inr ⟨A, hA, hBc⟩))
      have hm := h.noMixedLoans ℓ hss
      refine ⟨fun hcm => hm.1 ?_, fun hcb => hm.2 ?_⟩
      · rcases hcm with h1 | h2 | ⟨B, hB, hBc⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB; exact Or.inr (Or.inr ⟨A, hA, hBc⟩)
      · rcases hcb with h1 | h2 | ⟨B, hB, hBc⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB; exact Or.inr (Or.inr ⟨A, hA, hBc⟩)
    staticLoansWF := fun ℓ ty hget => by
      have hst := h.staticLoansWF ℓ ty hget
      refine ⟨fun hcm => hst.1 ?_, fun hcb => hst.2.1 ?_, hst.2.2⟩
      · rcases hcm with h1 | h2 | ⟨B, hB, hBc⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB; exact Or.inr (Or.inr ⟨A, hA, hBc⟩)
      · rcases hcb with h1 | h2 | ⟨B, hB, hBc⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB; exact Or.inr (Or.inr ⟨A, hA, hBc⟩)
    uniqueSym := by
      have hsy : (Ω.removeParentAll aid).allValSyms = Ω.allValSyms := by
        simp only [SymState.allValSyms, SymState.removeParentAll, List.flatMap_map]; rfl
      rw [SymState.UniqueSym, hsy]; exact h.uniqueSym
    uniqueLoanDefs := by
      have hld : (Ω.removeParentAll aid).allLoanDefs = Ω.allLoanDefs := by
        simp only [SymState.allLoanDefs, SymState.allMutLoans, SymState.allShrLoans, SymState.removeParentAll, List.flatMap_map]; rfl
      rw [SymState.UniqueLoanDefs, hld]; exact h.uniqueLoanDefs
    uniqueBorrowMut := by
      have hbm : (Ω.removeParentAll aid).allMutBorrows = Ω.allMutBorrows := by
        simp only [SymState.allMutBorrows, SymState.removeParentAll, List.flatMap_map]; rfl
      rw [SymState.uniqueBorrowMut_iff_nodup_allMutBorrows, hbm]
      exact (SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mp h.uniqueBorrowMut }

private theorem reorgWF_PreParentsWF.toPartialStateWF {krate : Crate} {aid : AbsId} {Ω : SymState}
    (h : reorgWF_PreParentsWF krate aid Ω) (hnoWait : ∀ C ∈ Ω.abs, aid ∉ C.parents) :
    PartialStateWF krate Ω := by
  have heq : Ω.removeParentAll aid = Ω := by
    refine SymState.ext rfl rfl rfl ?_
    change Ω.abs.map (fun A => A.removeParent aid) = Ω.abs
    have hmap_id : ∀ (xs : List RegionAbs), (∀ A ∈ xs, A.removeParent aid = A) →
        xs.map (RegionAbs.removeParent aid) = xs := fun xs hx => by
      induction xs with | nil => simp | cons x xs ih => simp [hx x (.head _), ih (fun y hy => hx y (.tail _ hy))]
    apply hmap_id; intro A hA
    simp only [RegionAbs.removeParent]
    have hfilt : A.parents.filter (· != aid) = A.parents :=
      List.filter_eq_self.mpr fun p hp => bne_iff_ne.mpr fun he => hnoWait A hA (he ▸ hp)
    rw [hfilt]
  exact heq ▸ h.removeParentAll

private theorem reorgWF_PreParentsWF.setAnon_borrowShr {krate : Crate} {aid : AbsId} {Ω : SymState}
    (h : reorgWF_PreParentsWF krate aid Ω) {u : LLBC.Unnamed} (hfr : Ω.AnonFresh u)
    (ℓ : LLBC.Loan) (ty : SymTy) :
    reorgWF_PreParentsWF krate aid (Ω.setAnon u (.borrowShr ℓ ty)) := by
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
  have han : ∀ (fv : SymVal → List Nat) (a : Nat),
      ((Ω.setAnon u (.borrowShr ℓ ty)).anons.toList.flatMap fun p => fv p.2).count a =
      (Ω.anons.toList.flatMap fun p => fv p.2).count a + (fv (.borrowShr ℓ ty)).count a := fun fv a => by
    have hins := count_flatMap_extTreeMap_insert Ω.anons fv u (.borrowShr ℓ ty) a
    simp only [SymState.setAnon]; rw [hfr] at hins; dsimp only at hins; omega
  have hsub : ∀ {P : SymVal → Bool}, P (.borrowShr ℓ ty) = false →
      (∃ u' v', (Ω.setAnon u (.borrowShr ℓ ty)).getAnon? u' = some v' ∧ P v' = true) →
      ∃ u' v', Ω.getAnon? u' = some v' ∧ P v' = true := by
    intro P hz ⟨u', v', hu', hc⟩; by_cases huu : u' = u
    · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; rw [hz] at hc; cases hc
    · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact ⟨u', v', hu', hc⟩
  have hnoMix' : (Ω.setAnon u (.borrowShr ℓ ty)).NoMixedLoans :=
    reorgWF_noMixedLoans_of_sub (Ps := fun _ => False) (Pm := fun _ => False) (Pb := fun _ => False) h.noMixedLoans
      (fun ℓ' => ⟨fun hr => hr.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => h2.elim (fun ha => Or.inl (Or.inr (Or.inl (hsub (by simp [SymVal.containsLoanShr]) ha)))) (fun hb => Or.inl (Or.inr (Or.inr hb)))),
                  fun hr => hr.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => h2.elim (fun ha => Or.inl (Or.inr (Or.inl (hsub (by simp [SymVal.containsLoanMut]) ha)))) (fun hb => Or.inl (Or.inr (Or.inr hb)))),
                  fun hr => hr.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => h2.elim (fun ha => Or.inl (Or.inr (Or.inl (hsub (by simp [SymVal.containsBorrowMut]) ha)))) (fun hb => Or.inl (Or.inr (Or.inr hb))))⟩)
      (fun _ hp => False.elim hp) (fun _ hp => False.elim hp) (fun _ hp => False.elim hp)
  exact
    { localsWF := h.localsWF
      anonsWF := fun u' v' hu' => by
        by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact ValWF.borrowShr ℓ ty
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact h.anonsWF u' v' hu'
      absWF := h.absWF
      allUniqueAbs := h.allUniqueAbs
      parentsWF := h.parentsWF.of_abs_eq rfl
      absFresh := h.absFresh
      noMixedLoans := hnoMix'
      staticLoansWF := reorgWF_staticLoansWF_of_sub h.staticLoansWF hnoMix' (fun _ => rfl)
        (fun ℓ' hr => hr.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => Or.inl (Or.inr (hsub (by simp [SymVal.containsBorrowRes]) h2))))
        (fun _ _ _ hp => hp)
      uniqueSym := reorgWF_uniqueSym_of_delta h.uniqueSym fun σ => by
        left; rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have hloc : (Ω.setAnon u (.borrowShr ℓ ty)).locals = Ω.locals := rfl
        have habs : (Ω.setAnon u (.borrowShr ℓ ty)).absCountValSym σ = Ω.absCountValSym σ := rfl
        have hz : symsInVal (.borrowShr ℓ ty) = [] := by simp [symsInVal, collectInVal]
        rw [hloc, habs, han symsInVal σ, hz, List.count_nil]; omega
      uniqueLoanDefs := reorgWF_uniqueLoanDefs_of_delta h.uniqueLoanDefs fun ℓ' => by
        left; rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
        have hloc : (Ω.setAnon u (.borrowShr ℓ ty)).locals = Ω.locals := rfl
        have habs : (Ω.setAnon u (.borrowShr ℓ ty)).abs = Ω.abs := rfl
        have hst : (Ω.setAnon u (.borrowShr ℓ ty)).getStaticLoan? ℓ' = Ω.getStaticLoan? ℓ' := rfl
        have hzM : mutLoansInVal (.borrowShr ℓ ty) = [] := by simp [mutLoansInVal, collectInVal]
        have hzS : shrLoansInVal (.borrowShr ℓ ty) = [] := by simp [shrLoansInVal, collectInVal]
        rw [hloc, habs, hst, han mutLoansInVal ℓ', han shrLoansInVal ℓ', hzM, hzS, List.count_nil]; omega
      uniqueBorrowMut := reorgWF_uniqueBorrowMut_of_delta h.uniqueBorrowMut fun ℓ' => by
        left; rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have hloc : (Ω.setAnon u (.borrowShr ℓ ty)).locals = Ω.locals := rfl
        have habs : (Ω.setAnon u (.borrowShr ℓ ty)).abs = Ω.abs := rfl
        have hz : mutBorrowsInVal (.borrowShr ℓ ty) = [] := by simp [mutBorrowsInVal, collectInVal]
        rw [hloc, habs, han mutBorrowsInVal ℓ', hz, List.count_nil]; omega }

private theorem reorgWF_PreParentsWF.setAnon_borrowMut_deposit {krate : Crate} {aid : AbsId} {Ω : SymState}
    (h : reorgWF_PreParentsWF krate aid Ω) {u : LLBC.Unnamed} (hfr : Ω.AnonFresh u)
    {σ : SymId} (hfrSym : Ω.SymFresh σ) {ℓ : LLBC.Loan} (hnb : ¬ Ω.containsBorrowMut ℓ)
    (hns : ¬ Ω.containsLoanShr ℓ) (ty : SymTy) :
    let Ω₁ := Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))
    let Ω' := if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁
    reorgWF_PreParentsWF krate aid Ω' := by
  simp only [SymState.AnonFresh, SymState.getAnon?] at hfr
  let w := SymVal.mkSym σ ty
  let Ω₁ := Ω.setAnon u (.borrowMut ℓ w)
  have hwf_w : ValWF krate false w false := by
    dsimp only [w, SymVal.mkSym]; split <;> simp [ValWF.symB_iff, *]
  have hsy_w : symsInVal w = [σ] := by dsimp only [w, SymVal.mkSym]; split <;> simp [symsInVal, collectInVal]
  have hml_w : mutLoansInVal w = [] := by dsimp only [w, SymVal.mkSym]; split <;> simp [mutLoansInVal, collectInVal]
  have hsl_w : shrLoansInVal w = [] := by dsimp only [w, SymVal.mkSym]; split <;> simp [shrLoansInVal, collectInVal]
  have hmb_w : mutBorrowsInVal w = [] := by dsimp only [w, SymVal.mkSym]; split <;> simp [mutBorrowsInVal, collectInVal]
  have han : ∀ (fv : SymVal → List Nat) (a : Nat),
      (Ω₁.anons.toList.flatMap fun p => fv p.2).count a =
      (Ω.anons.toList.flatMap fun p => fv p.2).count a + (fv (.borrowMut ℓ w)).count a := fun fv a => by
    have hins := count_flatMap_extTreeMap_insert Ω.anons fv u (.borrowMut ℓ w) a
    simp only [Ω₁, SymState.setAnon]; rw [hfr] at hins; dsimp only at hins; omega
  have hsub : ∀ {P : SymVal → Bool},
      (∃ u' v', Ω₁.getAnon? u' = some v' ∧ P v' = true) →
      (∃ u' v', Ω.getAnon? u' = some v' ∧ P v' = true) ∨ P (.borrowMut ℓ w) = true := by
    intro P ⟨u', v', hu', hc⟩; by_cases huu : u' = u
    · subst huu; simp only [Ω₁, SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; exact Or.inr hc
    · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inl ⟨u', v', hu', hc⟩
  have hdep_id : ∀ As : List RegionAbs, ((depositChildProjLoans aid σ ty As).map RegionAbs.id) = As.map RegionAbs.id := by
    intro As; simp only [depositChildProjLoans, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _; split
    · split <;> rfl
    · rfl
  have hdep_par : ∀ As : List RegionAbs, ((depositChildProjLoans aid σ ty As).map RegionAbs.parents) = As.map RegionAbs.parents := by
    intro As; simp only [depositChildProjLoans, List.map_map, Function.comp_def]
    apply List.map_congr_left; intro A _; split
    · split <;> rfl
    · rfl
  have hdep_flat : ∀ (g : AbsProjEntry → List Nat) (hg : ∀ R', g (.projLoans σ ty R') = []) (a : Nat) (As : List RegionAbs),
      ((depositChildProjLoans aid σ ty As).flatMap fun A => A.entries.flatMap g).count a =
      (As.flatMap fun A => A.entries.flatMap g).count a := by
    intro g hg a As; induction As with | nil => simp [depositChildProjLoans] | cons A As ih =>
      simp only [depositChildProjLoans, List.map_cons, List.flatMap_cons, List.count_append] at ih ⊢
      have hA : (((if A.parents.contains aid = true then if (childProjRegs ty A).isEmpty = true then A
          else { A with entries := A.entries ++ [.projLoans σ ty (childProjRegs ty A)] } else A).entries.flatMap g).count a) =
          (A.entries.flatMap g).count a := by
        by_cases hp : A.parents.contains aid = true
        · simp only [hp, ↓reduceIte]
          by_cases he : (childProjRegs ty A).isEmpty = true
          · simp only [he, ↓reduceIte]
          · simp only [Bool.eq_false_iff.mpr he, Bool.false_eq_true, ↓reduceIte,
              List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, hg]
        · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]
      omega
  have hdep_any : ∀ (P : AbsProjEntry → Bool) (hP : ∀ R', P (.projLoans σ ty R') = false) (As : List RegionAbs),
      (∃ B ∈ depositChildProjLoans aid σ ty As, B.entries.any P = true) → ∃ A ∈ As, A.entries.any P = true := by
    intro P hP As ⟨B, hB, hBP⟩
    obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
    refine ⟨A, hA, ?_⟩
    by_cases hp : A.parents.contains aid = true
    · simp only [hp, ↓reduceIte] at hBP; split at hBP
      · exact hBP
      · simpa [List.any_append, hP] using hBP
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hBP; exact hBP
  let Ω' := if ty.hasBorrows then { Ω₁ with abs := depositChildProjLoans aid σ ty Ω₁.abs } else Ω₁
  have hnoLS_w : ∀ ℓ', w.containsLoanShr ℓ' = false := fun ℓ' => by
    cases h : w.containsLoanShr ℓ' with | false => rfl | true =>
      have := (mem_shrLoansInVal_iff ℓ' w).mpr h; rw [hsl_w] at this; cases this
  have hnoLM_w : ∀ ℓ', w.containsLoanMut ℓ' = false := fun ℓ' => by
    cases h : w.containsLoanMut ℓ' with | false => rfl | true =>
      have := (mem_mutLoansInVal_iff ℓ' w).mpr h; rw [hml_w] at this; cases this
  have hnoBM_w : ∀ ℓ', w.containsBorrowMut ℓ' = false := fun ℓ' => by
    cases h : w.containsBorrowMut ℓ' with | false => rfl | true =>
      have := (mem_mutBorrowsInVal_iff ℓ' w).mpr h; rw [hmb_w] at this; cases this
  have habs_ls : ∀ ℓ', (∃ B ∈ Ω'.abs, B.containsLoanShr ℓ' = true) → ∃ A ∈ Ω.abs, A.containsLoanShr ℓ' = true := by
    intro ℓ' ⟨B, hB, hBc⟩; dsimp only [Ω'] at hB; split at hB
    · exact hdep_any _ (fun _ => rfl) _ ⟨B, hB, hBc⟩
    · exact ⟨B, hB, hBc⟩
  have habs_lm : ∀ ℓ', (∃ B ∈ Ω'.abs, B.containsLoanMut ℓ' = true) → ∃ A ∈ Ω.abs, A.containsLoanMut ℓ' = true := by
    intro ℓ' ⟨B, hB, hBc⟩; dsimp only [Ω'] at hB; split at hB
    · exact hdep_any _ (fun _ => rfl) _ ⟨B, hB, hBc⟩
    · exact ⟨B, hB, hBc⟩
  have habs_bm : ∀ ℓ', (∃ B ∈ Ω'.abs, B.containsBorrowMut ℓ' = true) → ∃ A ∈ Ω.abs, A.containsBorrowMut ℓ' = true := by
    intro ℓ' ⟨B, hB, hBc⟩; dsimp only [Ω'] at hB; split at hB
    · exact hdep_any _ (fun _ => rfl) _ ⟨B, hB, hBc⟩
    · exact ⟨B, hB, hBc⟩
  have hloc_eq : Ω'.locals = Ω.locals := by dsimp only [Ω']; split <;> rfl
  have han_eq : Ω'.anons = Ω₁.anons := by dsimp only [Ω']; split <;> rfl
  have hst_eq : Ω'.staticLoans = Ω.staticLoans := by dsimp only [Ω']; split <;> rfl
  have hnoMix' : Ω'.NoMixedLoans := by
    refine reorgWF_noMixedLoans_of_sub (Ps := fun _ => False) (Pm := fun _ => False)
      (Pb := fun ℓ' => ℓ' = ℓ) h.noMixedLoans (fun ℓ' => ⟨?_, ?_, ?_⟩)
      (fun _ hp => False.elim hp) (fun _ hp => False.elim hp) (fun ℓ' he => by subst he; exact hns)
    · rintro (h1 | h2 | h3 | h4)
      · exact Or.inl (Or.inl (by rcases h1 with ⟨x, v, hx, hc⟩; exact ⟨x, v, by simpa [SymState.getLocal?, hloc_eq] using hx, hc⟩))
      · simp only [SymState.getAnon?, han_eq] at h2
        exact Or.inl ((hsub (P := fun v => v.containsLoanShr ℓ') h2).elim (fun ha => Or.inr (Or.inl ha))
          (fun hc => by simp [SymVal.containsLoanShr, hnoLS_w] at hc))
      · exact Or.inl (Or.inr (Or.inr (Or.inl (by simpa [SymState.getStaticLoan?, hst_eq] using h3))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (habs_ls ℓ' h4))))
    · rintro (h1 | h2 | h3)
      · exact Or.inl (Or.inl (by rcases h1 with ⟨x, v, hx, hc⟩; exact ⟨x, v, by simpa [SymState.getLocal?, hloc_eq] using hx, hc⟩))
      · simp only [SymState.getAnon?, han_eq] at h2
        exact Or.inl ((hsub (P := fun v => v.containsLoanMut ℓ') h2).elim (fun ha => Or.inr (Or.inl ha))
          (fun hc => by simp [SymVal.containsLoanMut, hnoLM_w] at hc))
      · exact Or.inl (Or.inr (Or.inr (habs_lm ℓ' h3)))
    · rintro (h1 | h2 | h3)
      · exact Or.inl (Or.inl (by rcases h1 with ⟨x, v, hx, hc⟩; exact ⟨x, v, by simpa [SymState.getLocal?, hloc_eq] using hx, hc⟩))
      · simp only [SymState.getAnon?, han_eq] at h2
        exact (hsub (P := fun v => v.containsBorrowMut ℓ') h2).elim (fun ha => Or.inl (Or.inr (Or.inl ha)))
          (fun hc => by simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hc
                        exact hc.elim (fun he => Or.inr he) (fun hw => by rw [hnoBM_w] at hw; cases hw))
      · exact Or.inl (Or.inr (Or.inr (habs_bm ℓ' h3)))
  change reorgWF_PreParentsWF krate aid Ω'
  exact
    { localsWF := by dsimp only [Ω']; split <;> exact h.localsWF
      anonsWF := fun u' v' hu' => by
        rw [SymState.getAnon?, han_eq] at hu'
        by_cases huu : u' = u
        · subst huu; simp only [Ω₁, SymState.setAnon, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq] at hu'
          subst hu'; exact (ValWF.borrowMut_iff ℓ w).mpr (hwf_w.mono (fun h => by cases h) (fun _ => rfl))
        · have : Ω₁.getAnon? u' = Ω.getAnon? u' := SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)
          rw [← SymState.getAnon?, this] at hu'; exact h.anonsWF u' v' hu'
      absWF := fun B hB => by
        dsimp only [Ω'] at hB; split at hB
        · rename_i htb; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
          split
          · dsimp only; split
            · exact h.absWF A hA
            · exact (h.absWF A hA).withEntries fun e he => (List.mem_append.mp he).elim
                ((h.absWF A hA).entriesWF e) (fun he' => by simp only [List.mem_singleton] at he'; subst he'; exact htb)
          · exact h.absWF A hA
        · exact h.absWF B hB
      allUniqueAbs := by
        dsimp only [Ω']; split
        · exact h.allUniqueAbs.of_abs_map_id_eq (hdep_id _)
        · exact h.allUniqueAbs
      parentsWF := by
        dsimp only [Ω']; split
        · rw [SymState.removeParentAll]; dsimp only
          exact h.parentsWF.of_abs_parents_preserved
            (fun C hC => by
              simp only [List.mem_map] at hC
              rcases hC with ⟨B, hB, rfl⟩
              obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
              refine ⟨A.removeParent aid, List.mem_map.mpr ⟨A, hA, rfl⟩, ?_, ?_⟩
              · split
                · dsimp only; split <;> rfl
                · rfl
              · split
                · dsimp only; split <;> rfl
                · rfl)
            (fun C hC => by
              simp only [SymState.removeParentAll, List.mem_map] at hC
              rcases hC with ⟨A, hA, rfl⟩
              let B := if A.parents.contains aid then let R_c := childProjRegs ty A
                if R_c.isEmpty then A else { A with entries := A.entries ++ [.projLoans σ ty R_c] } else A
              refine ⟨B.removeParent aid, List.mem_map.mpr ⟨B, List.mem_map.mpr ⟨A, hA, rfl⟩, rfl⟩, ?_⟩
              dsimp only [B, RegionAbs.removeParent]; split
              · split <;> rfl
              · rfl)
        · exact h.parentsWF.of_abs_eq rfl
      absFresh := by
        dsimp only [Ω']; split
        · intro ⟨B, hB, hBid⟩; obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
          have hidA : A.id = aid := by
            rw [← hBid]; dsimp only; split
            · split <;> rfl
            · rfl
          exact h.absFresh ⟨A, hA, hidA⟩
        · exact h.absFresh
      noMixedLoans := hnoMix'
      staticLoansWF := reorgWF_staticLoansWF_of_sub h.staticLoansWF hnoMix' (fun ℓ' => by simp only [SymState.getStaticLoan?, hst_eq])
        (fun ℓ' hr => by
          rcases hr with h1 | h2
          · exact Or.inl (Or.inl (by rcases h1 with ⟨x, v, hx, hc⟩; exact ⟨x, v, by simpa [SymState.getLocal?, hloc_eq] using hx, hc⟩))
          · simp only [SymState.getAnon?, han_eq] at h2
            exact (hsub (P := fun v => v.containsBorrowRes ℓ') h2).elim (fun ha => Or.inl (Or.inr ha))
              (fun hc => by exfalso; rw [← mem_resBorrowsInVal_iff, (ValWF.borrowMut_iff ℓ w |>.mpr hwf_w).resBorrowsInVal_eq_nil] at hc; cases hc))
        (fun _ _ _ hp => hp)
      uniqueSym := reorgWF_uniqueSym_of_delta h.uniqueSym fun σ' => by
        rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have habs : Ω'.absCountValSym σ' = Ω.absCountValSym σ' := by
          dsimp only [Ω', SymState.absCountValSym, valSymsInAbs]; split
          · have hc := hdep_flat valSymsInAbsEntry (fun _ => rfl) σ' Ω₁.abs
            rw [count_flatMap_eq_sum, count_flatMap_eq_sum] at hc; exact hc
          · rfl
        rw [hloc_eq, han_eq, habs, han symsInVal σ']
        have hsy' : symsInVal (.borrowMut ℓ w) = symsInVal w := by simp [symsInVal, collectInVal_borrowMut]
        rw [hsy', hsy_w]
        by_cases hσ : σ' = σ
        · subst hσ; right; refine ⟨reorgWF_symFresh_not_containsValSym hfrSym, ?_⟩
          have hz : Ω.allValSyms.count σ' = 0 := List.count_eq_zero.mpr (mt (Ω.mem_allValSyms_iff_containsValSym σ').mp (reorgWF_symFresh_not_containsValSym hfrSym))
          rw [SymState.count_allValSyms_eq] at hz; simp; omega
        · left; simp [Ne.symm hσ]
      uniqueLoanDefs := reorgWF_uniqueLoanDefs_of_delta h.uniqueLoanDefs fun ℓ' => by
        left; rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
        have hst : Ω'.getStaticLoan? ℓ' = Ω.getStaticLoan? ℓ' := by simp only [SymState.getStaticLoan?, hst_eq]
        have habsM : (Ω'.abs.flatMap mutLoansInAbs).count ℓ' = (Ω.abs.flatMap mutLoansInAbs).count ℓ' := by
          dsimp only [Ω']; split; exact hdep_flat mutLoansInAbsEntry (fun _ => rfl) ℓ' _; rfl
        have habsS : (Ω'.abs.flatMap shrLoansInAbs).count ℓ' = (Ω.abs.flatMap shrLoansInAbs).count ℓ' := by
          dsimp only [Ω']; split; exact hdep_flat shrLoansInAbsEntry (fun _ => rfl) ℓ' _; rfl
        have hzM : mutLoansInVal (.borrowMut ℓ w) = [] := by simp [mutLoansInVal, collectInVal_borrowMut, hml_w]
        have hzS : shrLoansInVal (.borrowMut ℓ w) = [] := by simp [shrLoansInVal, collectInVal_borrowMut, hsl_w]
        rw [hloc_eq, han_eq, hst, habsM, habsS, han mutLoansInVal ℓ', han shrLoansInVal ℓ', hzM, hzS, List.count_nil]; omega
      uniqueBorrowMut := reorgWF_uniqueBorrowMut_of_delta h.uniqueBorrowMut fun ℓ' => by
        rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have habs : (Ω'.abs.flatMap mutBorrowsInAbs).count ℓ' = (Ω.abs.flatMap mutBorrowsInAbs).count ℓ' := by
          dsimp only [Ω']; split; exact hdep_flat mutBorrowsInAbsEntry (fun _ => rfl) ℓ' _; rfl
        rw [hloc_eq, han_eq, habs, han mutBorrowsInVal ℓ', cntMutBorrowsInVal_borrowMut, hmb_w]
        by_cases h1 : ℓ' = ℓ
        · subst h1; right; refine ⟨hnb, ?_⟩
          have hz : Ω.allMutBorrows.count ℓ' = 0 := List.count_eq_zero.mpr (mt (mem_allMutBorrows_iff_containsBorrowMut Ω ℓ').mp hnb)
          rw [SymState.count_allMutBorrows_eq] at hz; simp; omega
        · left; simp [Ne.symm h1] }

private theorem reorgWF_PreParentsWF.removeProj {krate : Crate} {aid : AbsId} {Ω : SymState}
    (h : reorgWF_PreParentsWF krate aid Ω) {ancId : AbsId} {A_anc : RegionAbs}
    {pre suf : List AbsProjEntry} {e_proj : AbsProjEntry}
    (hanc : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
    (hentries : A_anc.entries = pre ++ [e_proj] ++ suf)
    (he_proj : ∃ σ ty' R', e_proj = .projLoans σ ty' R' ∨ e_proj = .symProj σ ty' R' true) :
    reorgWF_PreParentsWF krate aid (Ω.updateAbsEntries ancId (pre ++ suf)) := by
  have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hanc huniq
  have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hanc huniq
  have hA_mem : A_anc ∈ Ω.abs := List.mem_of_find?_eq_some hanc
  have he_noLB : mutLoansInAbsEntry e_proj = [] ∧ shrLoansInAbsEntry e_proj = [] ∧
      mutBorrowsInAbsEntry e_proj = [] ∧ valSymsInAbsEntry e_proj = [] ∧ resBorrowsInAbsEntry e_proj = [] := by
    rcases he_proj with ⟨σ, ty', R', rfl | rfl⟩ <;> simp [mutLoansInAbsEntry, shrLoansInAbsEntry, mutBorrowsInAbsEntry, valSymsInAbsEntry, resBorrowsInAbsEntry]
  have he_false : e_proj.containsLoanShr 0 = false := by
    rcases he_proj with ⟨_, _, _, rfl | rfl⟩ <;> rfl
  have hsplit : ∀ (g : AbsProjEntry → List Nat) (a : Nat),
      g e_proj = [] → ((pre ++ suf).flatMap g).count a = (A_anc.entries.flatMap g).count a := fun g a hg => by
    rw [hentries]; simp [List.flatMap_append, hg]
  have habs_sub : ∀ (P : AbsProjEntry → Bool),
      (∃ B ∈ (Ω.updateAbsEntries ancId (pre ++ suf)).abs, B.entries.any P = true) → ∃ B ∈ Ω.abs, B.entries.any P = true := by
    intro P ⟨B, hB, hBP⟩
    rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
    · refine ⟨A_anc, hA_mem, ?_⟩
      rw [hentries]; simp only [List.any_append, Bool.or_eq_true] at hBP ⊢
      rcases hBP with h1 | h2; exact Or.inl (Or.inl h1); exact Or.inr h2
    · exact ⟨B, hpΩ.symm.subset (.tail _ hBrem), hBP⟩
  have hnoMix' : (Ω.updateAbsEntries ancId (pre ++ suf)).NoMixedLoans :=
    reorgWF_noMixedLoans_of_sub (Ps := fun _ => False) (Pm := fun _ => False) (Pb := fun _ => False) h.noMixedLoans
      (fun ℓ => ⟨fun hr => hr.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => h2.elim (fun a => Or.inl (Or.inr (Or.inl a)))
                    (fun h3 => h3.elim (fun a => Or.inl (Or.inr (Or.inr (Or.inl a)))) (fun a => Or.inl (Or.inr (Or.inr (Or.inr (habs_sub _ a))))))),
                  fun hr => hr.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => h2.elim (fun a => Or.inl (Or.inr (Or.inl a))) (fun a => Or.inl (Or.inr (Or.inr (habs_sub _ a))))),
                  fun hr => hr.elim (fun h1 => Or.inl (Or.inl h1)) (fun h2 => h2.elim (fun a => Or.inl (Or.inr (Or.inl a))) (fun a => Or.inl (Or.inr (Or.inr (habs_sub _ a)))))⟩)
      (fun _ hp => False.elim hp) (fun _ hp => False.elim hp) (fun _ hp => False.elim hp)
  exact
    { localsWF := h.localsWF
      anonsWF := h.anonsWF
      absWF := fun B hB => by
        rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · exact (h.absWF A_anc hA_mem).withEntries fun e he =>
            (h.absWF A_anc hA_mem).entriesWF e (by rw [hentries]; simp only [List.mem_append] at he ⊢; exact he.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr)
        · exact h.absWF B (hpΩ.symm.subset (.tail _ hBrem))
      allUniqueAbs := h.allUniqueAbs.updateAbsEntries ancId _
      parentsWF := by
        rw [SymState.removeParentAll]
        exact h.parentsWF.of_abs_parents_preserved
          (fun C hC => by
            obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hC
            dsimp only [SymState.updateAbsEntries] at hB
            obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
            refine ⟨A.removeParent aid, List.mem_map.mpr ⟨A, hA, rfl⟩, ?_, ?_⟩
            · split <;> rfl
            · split <;> rfl)
          (fun C hC => by
            obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
            let B := if A.id == ancId then { A with entries := pre ++ suf } else A
            refine ⟨B.removeParent aid, List.mem_map.mpr ⟨B, List.mem_map.mpr ⟨A, hA, rfl⟩, rfl⟩, ?_⟩
            dsimp only [B, RegionAbs.removeParent]; split <;> rfl)
      absFresh := SymState.absIdFresh_updateAbsEntries h.absFresh
      noMixedLoans := hnoMix'
      staticLoansWF := reorgWF_staticLoansWF_of_sub h.staticLoansWF hnoMix' (fun _ => rfl) (fun _ hr => Or.inl hr) (fun _ _ _ hp => hp)
      uniqueSym := reorgWF_uniqueSym_of_delta h.uniqueSym fun σ => by
        left; rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
        have hp1 := cntPerm_sum_map hpΩ (fun B : RegionAbs => (valSymsInAbs B).count σ)
        have hp2 := cntPerm_sum_map hpΩ' (fun B : RegionAbs => (valSymsInAbs B).count σ)
        simp only [List.map_cons, List.sum_cons, SymState.absCountValSym, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
        have hs := hsplit valSymsInAbsEntry σ he_noLB.2.2.2.1
        dsimp only [valSymsInAbs] at hp1 hp2 hs ⊢; omega
      uniqueLoanDefs := reorgWF_uniqueLoanDefs_of_delta h.uniqueLoanDefs fun ℓ => by
        left; rw [SymState.count_allLoanDefs_eq, SymState.count_allLoanDefs_eq]
        have hpM1 := (cntPerm_flatMap hpΩ mutLoansInAbs).count_eq ℓ
        have hpM2 := (cntPerm_flatMap hpΩ' mutLoansInAbs).count_eq ℓ
        have hpS1 := (cntPerm_flatMap hpΩ shrLoansInAbs).count_eq ℓ
        have hpS2 := (cntPerm_flatMap hpΩ' shrLoansInAbs).count_eq ℓ
        simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons,
          show (Ω.updateAbsEntries ancId (pre ++ suf)).getStaticLoan? ℓ = Ω.getStaticLoan? ℓ from rfl] at hpM1 hpM2 hpS1 hpS2 ⊢
        have hsM := hsplit mutLoansInAbsEntry ℓ he_noLB.1
        have hsS := hsplit shrLoansInAbsEntry ℓ he_noLB.2.1
        dsimp only [mutLoansInAbs, shrLoansInAbs] at hpM1 hpM2 hpS1 hpS2 hsM hsS; omega
      uniqueBorrowMut := reorgWF_uniqueBorrowMut_of_delta h.uniqueBorrowMut fun ℓ => by
        left; rw [SymState.count_allMutBorrows_eq, SymState.count_allMutBorrows_eq]
        have hp1 := (cntPerm_flatMap hpΩ mutBorrowsInAbs).count_eq ℓ
        have hp2 := (cntPerm_flatMap hpΩ' mutBorrowsInAbs).count_eq ℓ
        simp only [List.flatMap_cons, List.count_append, cntUpdateAbsEntries_locals, cntUpdateAbsEntries_anons] at hp1 hp2 ⊢
        have hs := hsplit mutBorrowsInAbsEntry ℓ he_noLB.2.2.1
        dsimp only [mutBorrowsInAbs] at hp1 hp2 hs; omega }

private theorem reorgWF_releaseAbsEntries_PreParentsWF {krate : Crate} {allowNested : Bool}
    {releasingAid : AbsId} {Ω Ω' : SymState} {es : List AbsProjEntry}
    (hrel : ReleaseAbsEntries allowNested releasingAid Ω es Ω')
    (hpre : reorgWF_PreParentsWF krate releasingAid Ω)
    (hflat : allowNested = false → ∀ C ∈ Ω.abs, releasingAid ∉ C.parents)
    (hmb_nd : (es.flatMap mutBorrowsInAbsEntry).Nodup)
    (hmb_disj : ∀ ℓ ∈ es.flatMap mutBorrowsInAbsEntry, ¬ Ω.containsBorrowMut ℓ ∧ ¬ Ω.containsLoanShr ℓ) :
    reorgWF_PreParentsWF krate releasingAid Ω' ∧
    (allowNested = false → ∀ C ∈ Ω'.abs, releasingAid ∉ C.parents) := by
  induction hrel with
  | nil _ => exact ⟨hpre, hflat⟩
  | @borrowShr Ω Ω' ℓ ty es u hfresh hrest ih =>
    simp only [List.flatMap_cons, mutBorrowsInAbsEntry, List.nil_append] at hmb_nd hmb_disj
    refine ih (hpre.setAnon_borrowShr hfresh ℓ ty)
      (fun hf C hC => hflat hf C (by simpa [SymState.setAnon] using hC)) hmb_nd fun ℓ' hm => ?_
    obtain ⟨hnb, hns⟩ := hmb_disj ℓ' hm
    refine ⟨fun hc => hnb ?_, fun hc => hns ?_⟩
    · rcases hc with ⟨x, _, hx, hb⟩ | ⟨u', _, hu', hb⟩ | ⟨B, hB, hb⟩
      · exact Or.inl ⟨x, _, hx, hb⟩
      · by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; simp [SymVal.containsBorrowMut] at hb
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inr (Or.inl ⟨u', _, hu', hb⟩)
      · exact Or.inr (Or.inr ⟨B, hB, hb⟩)
    · rcases hc with ⟨x, _, hx, hs⟩ | ⟨u', _, hu', hs⟩ | hs | ⟨B, hB, hs⟩
      · exact Or.inl ⟨x, _, hx, hs⟩
      · by_cases huu : u' = u
        · subst huu; simp only [SymState.getAnon?_setAnon_self, Option.some.injEq] at hu'; subst hu'; simp [SymVal.containsLoanShr] at hs
        · rw [SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inr (Or.inl ⟨u', _, hu', hs⟩)
      · exact Or.inr (Or.inr (Or.inl hs))
      · exact Or.inr (Or.inr (Or.inr ⟨B, hB, hs⟩))
  | @borrowMut Ω Ω' ℓ v' ty es u σ hty hclean hfl_ty hfreshAnon hfreshSym hcover hrest ih =>
    have hv_mb : mutBorrowsInVal v' = [] := reorgWF_hasBorrows_false_mutBorrows hclean.2
    have hmb_entry : mutBorrowsInAbsEntry (.borrowMut ℓ v') = [ℓ] := by simp [mutBorrowsInAbsEntry, hv_mb]
    rw [List.flatMap_cons, hmb_entry, List.singleton_append, List.nodup_cons] at hmb_nd
    simp only [List.flatMap_cons, hmb_entry, List.singleton_append, List.mem_cons] at hmb_disj
    have hℓ_disj := hmb_disj ℓ (.inl rfl)
    refine ih (hpre.setAnon_borrowMut_deposit hfreshAnon hfreshSym hℓ_disj.1 hℓ_disj.2 ty)
      (fun hf => by rw [hfl_ty hf]; intro C hC; exact hflat hf C (by simpa [SymState.setAnon] using hC))
      hmb_nd.2 fun ℓ' hm => ?_
    have hne : ℓ' ≠ ℓ := fun he => hmb_nd.1 (he ▸ hm)
    obtain ⟨hnb, hns⟩ := hmb_disj ℓ' (.inr hm)
    have hmk_noBM : ∀ ℓ₀, (SymVal.mkSym σ ty).containsBorrowMut ℓ₀ = false := fun ℓ₀ => by
      dsimp only [SymVal.mkSym]; split <;> simp [SymVal.containsBorrowMut]
    have hmk_noLS : ∀ ℓ₀, (SymVal.mkSym σ ty).containsLoanShr ℓ₀ = false := fun ℓ₀ => by
      dsimp only [SymVal.mkSym]; split <;> simp [SymVal.containsLoanShr]
    refine ⟨fun hc => hnb ?_, fun hc => hns ?_⟩
    · rcases hc with ⟨x, _, hx, hb⟩ | ⟨u', _, hu', hb⟩ | ⟨B, hB, hb⟩
      · exact Or.inl ⟨x, _, (by dsimp only at hx; split at hx <;> exact hx), hb⟩
      · have han' : (if ty.hasBorrows then { (Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))) with
            abs := depositChildProjLoans releasingAid σ ty (Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))).abs }
            else Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))).anons = (Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))).anons := by
          split <;> rfl
        rw [SymState.getAnon?, han'] at hu'
        by_cases huu : u' = u
        · subst huu; simp only [SymState.setAnon, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq] at hu'; subst hu'
          simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq, hmk_noBM, Bool.false_eq_true, or_false] at hb
          exact absurd hb hne
        · rw [← SymState.getAnon?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inr (Or.inl ⟨u', _, hu', hb⟩)
      · dsimp only at hB; split at hB
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
          refine Or.inr (Or.inr ⟨A, hA, ?_⟩)
          dsimp only at hb; split at hb
          · split at hb
            · exact hb
            · simpa [RegionAbs.containsBorrowMut, AbsProjEntry.containsBorrowMut, List.any_append] using hb
          · exact hb
        · exact Or.inr (Or.inr ⟨B, hB, hb⟩)
    · rcases hc with ⟨x, _, hx, hs⟩ | ⟨u', _, hu', hs⟩ | hs | ⟨B, hB, hs⟩
      · exact Or.inl ⟨x, _, (by dsimp only at hx; split at hx <;> exact hx), hs⟩
      · have han' : (if ty.hasBorrows then { (Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))) with
            abs := depositChildProjLoans releasingAid σ ty (Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))).abs }
            else Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))).anons = (Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))).anons := by
          split <;> rfl
        rw [SymState.getAnon?, han'] at hu'
        by_cases huu : u' = u
        · subst huu; simp only [SymState.setAnon, Std.ExtTreeMap.getElem?_insert_self, Option.some.injEq] at hu'; subst hu'
          simp only [SymVal.containsLoanShr, hmk_noLS] at hs; cases hs
        · rw [← SymState.getAnon?, SymState.getAnon?_setAnon_ne _ _ (Ne.symm huu)] at hu'; exact Or.inr (Or.inl ⟨u', _, hu', hs⟩)
      · have hst' : (if ty.hasBorrows then { (Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))) with
            abs := depositChildProjLoans releasingAid σ ty (Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))).abs }
            else Ω.setAnon u (.borrowMut ℓ (SymVal.mkSym σ ty))).staticLoans = Ω.staticLoans := by
          split <;> rfl
        exact Or.inr (Or.inr (Or.inl (by simp only [SymState.getStaticLoan?, hst'] at hs ⊢; exact hs)))
      · dsimp only at hB; split at hB
        · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hB
          refine Or.inr (Or.inr (Or.inr ⟨A, hA, ?_⟩))
          dsimp only at hs; split at hs
          · split at hs
            · exact hs
            · simpa [RegionAbs.containsLoanShr, AbsProjEntry.containsLoanShr, List.any_append] using hs
          · exact hs
        · exact Or.inr (Or.inr (Or.inr ⟨B, hB, hs⟩))
  | @projBorrows Ω Ω' σ ty ty' R R' es ancId A_anc pre suf hanc huniq hentries _ _ _ hrest ih =>
    simp only [List.flatMap_cons, mutBorrowsInAbsEntry, List.nil_append] at hmb_nd hmb_disj
    refine ih (hpre.removeProj hanc huniq hentries ⟨σ, ty', R', Or.inl rfl⟩)
      (fun hf C hC => by
        simp only [SymState.updateAbsEntries, List.mem_map] at hC
        rcases hC with ⟨B, hB, rfl⟩
        have heq : (if B.id == ancId then { B with entries := pre ++ suf } else B).parents = B.parents := by split <;> rfl
        rw [heq]; exact hflat hf B hB) hmb_nd fun ℓ' hm => ?_
    obtain ⟨hnb, hns⟩ := hmb_disj ℓ' hm
    have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hanc huniq
    have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hanc huniq
    have hA_mem := List.mem_of_find?_eq_some hanc
    refine ⟨fun hc => hnb ?_, fun hc => hns ?_⟩
    · rcases hc with h1 | h2 | ⟨B, hB, hb⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · exact Or.inr (Or.inr ⟨A_anc, hA_mem, by
            simp only [RegionAbs.containsBorrowMut, List.any_append, Bool.or_eq_true] at hb ⊢
            rw [hentries]; simp only [List.any_append, Bool.or_eq_true]
            exact hb.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr⟩)
        · exact Or.inr (Or.inr ⟨B, hpΩ.symm.subset (.tail _ hBrem), hb⟩)
    · rcases hc with h1 | h2 | h3 | ⟨B, hB, hs⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · exact Or.inr (Or.inr (Or.inr ⟨A_anc, hA_mem, by
            simp only [RegionAbs.containsLoanShr, List.any_append, Bool.or_eq_true] at hs ⊢
            rw [hentries]; simp only [List.any_append, Bool.or_eq_true]
            exact hs.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨B, hpΩ.symm.subset (.tail _ hBrem), hs⟩))
  | @symProjBorrow Ω Ω' σ ty ty' R R' es ancId A_anc pre suf hanc huniq hentries _ _ _ hrest ih =>
    simp only [List.flatMap_cons, mutBorrowsInAbsEntry, List.nil_append] at hmb_nd hmb_disj
    refine ih (hpre.removeProj hanc huniq hentries ⟨σ, ty', R', Or.inr rfl⟩)
      (fun hf C hC => by
        simp only [SymState.updateAbsEntries, List.mem_map] at hC
        rcases hC with ⟨B, hB, rfl⟩
        have heq : (if B.id == ancId then { B with entries := pre ++ suf } else B).parents = B.parents := by split <;> rfl
        rw [heq]; exact hflat hf B hB) hmb_nd fun ℓ' hm => ?_
    obtain ⟨hnb, hns⟩ := hmb_disj ℓ' hm
    have hpΩ := cntPerm_cons_removeAbs_of_findAbs? hanc huniq
    have hpΩ' := cntPerm_updateAbsEntries_of_findAbs? (pre ++ suf) hanc huniq
    have hA_mem := List.mem_of_find?_eq_some hanc
    refine ⟨fun hc => hnb ?_, fun hc => hns ?_⟩
    · rcases hc with h1 | h2 | ⟨B, hB, hb⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · exact Or.inr (Or.inr ⟨A_anc, hA_mem, by
            simp only [RegionAbs.containsBorrowMut, List.any_append, Bool.or_eq_true] at hb ⊢
            rw [hentries]; simp only [List.any_append, Bool.or_eq_true]
            exact hb.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr⟩)
        · exact Or.inr (Or.inr ⟨B, hpΩ.symm.subset (.tail _ hBrem), hb⟩)
    · rcases hc with h1 | h2 | h3 | ⟨B, hB, hs⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · rcases List.mem_cons.mp (hpΩ'.subset hB) with rfl | hBrem
        · exact Or.inr (Or.inr (Or.inr ⟨A_anc, hA_mem, by
            simp only [RegionAbs.containsLoanShr, List.any_append, Bool.or_eq_true] at hs ⊢
            rw [hentries]; simp only [List.any_append, Bool.or_eq_true]
            exact hs.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨B, hpΩ.symm.subset (.tail _ hBrem), hs⟩))

private theorem reorgWF_removeAbs_PreParentsWF {krate : Crate} {Ω : SymState} {aid : AbsId} {A : RegionAbs}
    (hwf : PartialStateWF krate Ω) (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid) :
    reorgWF_PreParentsWF krate aid (Ω.removeAbs aid) ∧
    (A.entries.flatMap mutBorrowsInAbsEntry).Nodup ∧
    (∀ ℓ ∈ A.entries.flatMap mutBorrowsInAbsEntry,
      ¬ (Ω.removeAbs aid).containsBorrowMut ℓ ∧ ¬ (Ω.removeAbs aid).containsLoanShr ℓ) := by
  have hp := cntPerm_cons_removeAbs_of_findAbs? hA huniq
  have hsub : ∀ {B}, B ∈ (Ω.removeAbs aid).abs → B ∈ Ω.abs := fun hB => hp.symm.subset (.tail _ hB)
  have hpre : reorgWF_PreParentsWF krate aid (Ω.removeAbs aid) :=
    { localsWF := hwf.localsWF
      anonsWF := hwf.anonsWF
      absWF := fun B hB => hwf.absWF B (hsub hB)
      allUniqueAbs := hwf.allUniqueAbs.removeAbs aid
      parentsWF := hwf.parentsWF.removeAbs_removeParentAll aid
      absFresh := fun ⟨B, hB, hid⟩ => by
        simp only [SymState.removeAbs, List.mem_filter, bne_iff_ne] at hB
        exact hB.2 hid
      noMixedLoans := fun ℓ hs => by
        have hs0 : Ω.containsLoanShr ℓ := by
          rcases hs with h1 | h2 | h3 | ⟨B, hB, hBc⟩
          · exact Or.inl h1
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr (Or.inl h3))
          · exact Or.inr (Or.inr (Or.inr ⟨B, hsub hB, hBc⟩))
        have h := hwf.noMixedLoans ℓ hs0
        refine ⟨fun hm => h.1 ?_, fun hb => h.2 ?_⟩
        · rcases hm with h1 | h2 | ⟨B, hB, hBc⟩; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr ⟨B, hsub hB, hBc⟩)
        · rcases hb with h1 | h2 | ⟨B, hB, hBc⟩; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr ⟨B, hsub hB, hBc⟩)
      staticLoansWF := fun ℓ ty hget => by
        have h := hwf.staticLoansWF ℓ ty hget
        refine ⟨fun hm => h.1 ?_, fun hb => h.2.1 ?_, fun hr => h.2.2 ?_⟩
        · rcases hm with h1 | h2 | ⟨B, hB, hBc⟩; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr ⟨B, hsub hB, hBc⟩)
        · rcases hb with h1 | h2 | ⟨B, hB, hBc⟩; exact Or.inl h1; exact Or.inr (Or.inl h2); exact Or.inr (Or.inr ⟨B, hsub hB, hBc⟩)
        · exact hr
      uniqueSym := by
        rw [SymState.UniqueSym, nodup_iff_count_le_one]; intro σ
        have hc := (nodup_iff_count_le_one Ω.allValSyms).mp hwf.uniqueSym σ
        rw [SymState.count_allValSyms_eq] at hc ⊢
        have hs := cntPerm_sum_map hp (fun B => (valSymsInAbs B).count σ)
        simp only [List.map_cons, List.sum_cons] at hs
        dsimp only [SymState.absCountValSym, cntRemoveAbs_locals, cntRemoveAbs_anons] at *; omega
      uniqueLoanDefs := by
        rw [SymState.UniqueLoanDefs, nodup_iff_count_le_one]; intro ℓ
        have hc := (nodup_iff_count_le_one Ω.allLoanDefs).mp hwf.uniqueLoanDefs ℓ
        rw [SymState.count_allLoanDefs_eq] at hc ⊢
        have hm := (cntPerm_flatMap hp mutLoansInAbs).count_eq ℓ
        have hs := (cntPerm_flatMap hp shrLoansInAbs).count_eq ℓ
        simp only [List.flatMap_cons, List.count_append] at hm hs
        rw [cntRemoveAbs_locals, cntRemoveAbs_anons]; change _ + _ + _ + (_ + _ + (if (Ω.getStaticLoan? ℓ).isSome then 1 else 0) + _) ≤ 1; omega
      uniqueBorrowMut := by
        rw [SymState.uniqueBorrowMut_iff_nodup_allMutBorrows, nodup_iff_count_le_one]; intro ℓ
        have hc := (nodup_iff_count_le_one Ω.allMutBorrows).mp ((SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mp hwf.uniqueBorrowMut) ℓ
        rw [SymState.count_allMutBorrows_eq] at hc ⊢
        have hm := (cntPerm_flatMap hp mutBorrowsInAbs).count_eq ℓ
        simp only [List.flatMap_cons, List.count_append] at hm
        rw [cntRemoveAbs_locals, cntRemoveAbs_anons]; omega }
  have hnd : (A.entries.flatMap mutBorrowsInAbsEntry).Nodup := by
    rw [nodup_iff_count_le_one]; intro ℓ
    have hc := (nodup_iff_count_le_one Ω.allMutBorrows).mp ((SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mp hwf.uniqueBorrowMut) ℓ
    rw [SymState.count_allMutBorrows_eq] at hc
    have hm := (cntPerm_flatMap hp mutBorrowsInAbs).count_eq ℓ
    simp only [List.flatMap_cons, List.count_append] at hm
    change (mutBorrowsInAbs A).count ℓ ≤ 1; omega
  have hdisj : ∀ ℓ ∈ A.entries.flatMap mutBorrowsInAbsEntry,
      ¬ (Ω.removeAbs aid).containsBorrowMut ℓ ∧ ¬ (Ω.removeAbs aid).containsLoanShr ℓ := by
    intro ℓ hm
    have hc := (nodup_iff_count_le_one Ω.allMutBorrows).mp ((SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω).mp hwf.uniqueBorrowMut) ℓ
    rw [SymState.count_allMutBorrows_eq] at hc
    have hm_p := (cntPerm_flatMap hp mutBorrowsInAbs).count_eq ℓ
    simp only [List.flatMap_cons, List.count_append] at hm_p
    have hpos : 1 ≤ (mutBorrowsInAbs A).count ℓ := List.count_pos_iff.mpr hm
    refine ⟨fun hcb => ?_, fun hcs => ?_⟩
    · have hc' := List.count_pos_iff.mpr ((mem_allMutBorrows_iff_containsBorrowMut (Ω.removeAbs aid) ℓ).mpr hcb)
      rw [SymState.count_allMutBorrows_eq, cntRemoveAbs_locals, cntRemoveAbs_anons] at hc'; omega
    · have hbmΩ : Ω.containsBorrowMut ℓ :=
        Or.inr (Or.inr ⟨A, List.mem_of_find?_eq_some hA, List.any_eq_true.mpr
          (let ⟨e, he, hmem⟩ := List.mem_flatMap.mp hm; ⟨e, he, (mem_mutBorrowsInAbsEntry_iff ℓ e).mp hmem⟩)⟩)
      have hsΩ : Ω.containsLoanShr ℓ := by
        rcases hcs with h1 | h2 | h3 | ⟨B, hB, hBc⟩
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h3))
        · exact Or.inr (Or.inr (Or.inr ⟨B, hsub hB, hBc⟩))
      exact (hwf.noMixedLoans ℓ hsΩ).2 hbmΩ
  exact ⟨hpre, hnd, hdisj⟩

theorem PartialStateWF.endAbsFlat {krate : Crate} {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    (hwf : PartialStateWF krate Ω) (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents) (hrel : ReleaseAbsEntries false aid (Ω.removeAbs aid) A.entries Ω') :
    PartialStateWF krate Ω' := by
  obtain ⟨hpre, hnd, hdisj⟩ := reorgWF_removeAbs_PreParentsWF hwf hA huniq
  obtain ⟨hpre', hflat'⟩ := reorgWF_releaseAbsEntries_PreParentsWF hrel hpre
    (fun _ C hC => hnoWaiter C ((cntPerm_cons_removeAbs_of_findAbs? hA huniq).symm.subset (.tail _ hC))) hnd hdisj
  exact hpre'.toPartialStateWF (hflat' rfl)

theorem PartialStateWF.endAbsDag {krate : Crate} {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    (hwf : PartialStateWF krate Ω) (hA : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hrel : ReleaseAbsEntries true aid (Ω.removeAbs aid) A.entries Ω_mid) :
    PartialStateWF krate (Ω_mid.removeParentAll aid) := by
  obtain ⟨hpre, hnd, hdisj⟩ := reorgWF_removeAbs_PreParentsWF hwf hA huniq
  obtain ⟨hpre', _⟩ := reorgWF_releaseAbsEntries_PreParentsWF hrel hpre (fun h => by cases h) hnd hdisj
  exact hpre'.removeParentAll

end PartialStateWFReorg

end Aeneas.Sym
