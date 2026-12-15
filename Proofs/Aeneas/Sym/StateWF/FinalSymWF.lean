import Proofs.Aeneas.Sym.StateWF.NestedAndDagWFCore
import Proofs.Aeneas.Sym.StateWF.ReorgWF
import Proofs.Aeneas.Sym.StateWF.StateRelWF
import Proofs.Aeneas.Sym.Checker.DagOutlivesPrepCore

/-!
# Function Exit (`FinalSymDag` & `FinalSymDropGlue`) `StateWF` Preservation (`Aeneas.Sym.StateWF.FinalSymWF`)

Proves `M26c` (Wave-2A `B2` bridge for `M64` `FnSoundInitAndFinal` and `M65` `FnSoundDropGlue`):
1. **Section 1 — Exit-Predicate & `mkFinalSymState` Local-Map Bridges**:
   - `hasMutOrResBorrows = false`, `dagHasSymB = false`, `isOwnedReturned = true`,
     `hasNonRetOuterEnvLoan = false`, `noLeakedNonRetBorrows = true`,
     `noLeakedDropGlueBorrows = true`, and `RegionAbs.hasNoLoans = true` specs.
   - `mkFinalSymState` local-map key disjointness, permutation, and `countSymBRegion` bridges.
2. **Section 2 — `FinalSymDag` & `prepFinalSymDag?` `StateWF` Preservation**:
   - `FinalSymDag.retVal_wf`, `FinalSymDag.partialStateWF`, `FinalSymDag.countingWF`,
     `FinalSymDag.stateWF`, `FinalSymDag.exitFacts`, `StateWF.finalSymDag`,
     `StateWF.of_checkFinalSymDag?`, and `StateWF.prepFinalSymDag?`.
3. **Section 3 — `FinalSymDropGlue` `StateWF` Exit Theorem**:
   - `FinalSymDropGlueFacts` bundle & `StateWF.finalSymDropGlue` / `StateWF.of_checkFinalSymDropGlue?`.
4. **Section 4 — Kernel-Checked Sanity Canaries (`0` banned tokens)**.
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

/-! ## Section 1: Exit-Predicate & `mkFinalSymState` Local-Map Bridges -/

section FinalWFHelpers

theorem SymVal.hasMutOrResBorrows_false_imp (v : SymVal) (h : v.hasMutOrResBorrows = false) :
    mutBorrowsInVal v = [] ∧ resBorrowsInVal v = [] := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ | symB _ _ | ignored _ =>
    simp [mutBorrowsInVal, resBorrowsInVal, collectInVal.eq_def]
  | borrowMut _ _ | borrowRes _ _ => simp [SymVal.hasMutOrResBorrows] at h
  | loanShr _ _ ih =>
    simp only [SymVal.hasMutOrResBorrows] at h
    have ih' := ih h
    exact ⟨by simpa [mutBorrowsInVal, collectInVal_loanShr] using ih'.1,
           by simpa [resBorrowsInVal, collectInVal_loanShr] using ih'.2⟩
  | box _ ih =>
    simp only [SymVal.hasMutOrResBorrows] at h
    have ih' := ih h
    exact ⟨by simpa [mutBorrowsInVal, collectInVal_box] using ih'.1,
           by simpa [resBorrowsInVal, collectInVal_box] using ih'.2⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.hasMutOrResBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [mutBorrowsInVal, resBorrowsInVal, collectInVal_tuple, collectInVal_variant,
      collectInVal_array, collectInVal_slice, List.flatMap_eq_nil_iff]
    exact ⟨fun f hf => (ih f hf (h ⟨f, hf⟩)).1, fun f hf => (ih f hf (h ⟨f, hf⟩)).2⟩

theorem SymVal.hasMutOrResBorrows_false_contains_false {v : SymVal}
    (h : v.hasMutOrResBorrows = false) (ℓ : LLBC.Loan) :
    v.containsBorrowMut ℓ = false ∧ v.containsBorrowRes ℓ = false := by
  have himp := v.hasMutOrResBorrows_false_imp h
  refine ⟨?_, ?_⟩
  · cases hc : v.containsBorrowMut ℓ with
    | false => rfl
    | true => have hm := (mem_mutBorrowsInVal_iff ℓ v).mpr hc; rw [himp.1] at hm; cases hm
  · cases hc : v.containsBorrowRes ℓ with
    | false => rfl
    | true => have hm := (mem_resBorrowsInVal_iff ℓ v).mpr hc; rw [himp.2] at hm; cases hm

theorem SymVal.dagHasSymB_false_symBs_nil (v : SymVal) (h : v.dagHasSymB = false) :
    symBsInVal v = [] := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    simp [symBsInVal, collectInVal.eq_def]
  | symB _ _ => simp [SymVal.dagHasSymB] at h
  | borrowMut _ _ ih =>
    simp only [SymVal.dagHasSymB] at h
    simpa [symBsInVal, collectInVal_borrowMut] using ih h
  | loanShr _ _ ih =>
    simp only [SymVal.dagHasSymB] at h
    simpa [symBsInVal, collectInVal_loanShr] using ih h
  | box _ ih =>
    simp only [SymVal.dagHasSymB] at h
    simpa [symBsInVal, collectInVal_box] using ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.dagHasSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [symBsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array,
      collectInVal_slice, List.flatMap_eq_nil_iff]
    exact fun f hf => ih f hf (h ⟨f, hf⟩)

theorem SymVal.dagHasSymB_false_countSymBRegion_zero (v : SymVal) (h : v.dagHasSymB = false)
    (σ : SymId) (ρ : RegionVar) : v.countSymBRegion σ ρ = 0 := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _
  | loanMut _ _ | borrowShr _ _ | borrowRes _ _ | borrowFake _ | sym _ _ | ignored _ =>
    simp [SymVal.countSymBRegion]
  | symB _ _ => simp [SymVal.dagHasSymB] at h
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih =>
    simp only [SymVal.dagHasSymB] at h
    rw [SymVal.countSymBRegion.eq_def]
    exact ih h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.dagHasSymB, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    rw [SymVal.countSymBRegion.eq_def]
    exact cntList_sum_eq_zero_of_all fun n _ => ih n.1 n.2 (h n)

theorem SymVal.isOwnedReturned_props (v : SymVal) (h : v.isOwnedReturned = true) :
    v.hasLoans = false ∧ v.hasOuterLoan = false ∧ v.hasResBorrow = false ∧
    mutLoansInVal v = [] ∧ shrLoansInVal v = [] ∧ resBorrowsInVal v = [] := by
  have hbasic : v.hasLoans = false ∧ v.hasOuterLoan = false ∧ v.hasResBorrow = false := by
    induction v using SymVal.ind with
    | bool _ | int _ _ | char _ | fnDef _ | borrowShr _ _ | sym _ _ | symB _ _ =>
      simp [SymVal.hasLoans, SymVal.hasOuterLoan, SymVal.hasResBorrow]
    | boxDerefPtr _ _ | bot _ | loanMut _ _ | loanShr _ _ | borrowRes _ _ | borrowFake _ | ignored _ =>
      simp [SymVal.isOwnedReturned] at h
    | borrowMut _ _ ih =>
      simp only [SymVal.isOwnedReturned] at h
      have ih' := ih h
      exact ⟨by simpa [SymVal.hasLoans] using ih'.1, by simp [SymVal.hasOuterLoan],
             by simpa [SymVal.hasResBorrow] using ih'.2.2⟩
    | box _ ih =>
      simp only [SymVal.isOwnedReturned] at h
      have ih' := ih h
      exact ⟨by simpa [SymVal.hasLoans] using ih'.1, by simp [SymVal.hasOuterLoan],
             by simpa [SymVal.hasResBorrow] using ih'.2.2⟩
    | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
      simp only [SymVal.isOwnedReturned, List.all_eq_true, List.mem_attach, true_implies] at h
      refine ⟨?_, ?_, ?_⟩
      · simp only [SymVal.hasLoans, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact fun ⟨f, hf⟩ => (ih f hf (h ⟨f, hf⟩)).1
      · simp only [SymVal.hasOuterLoan, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact fun ⟨f, hf⟩ => (ih f hf (h ⟨f, hf⟩)).2.1
      · simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
        exact fun ⟨f, hf⟩ => (ih f hf (h ⟨f, hf⟩)).2.2
  have hl := (SymVal.hasLoans_false_iff v).mp hbasic.1
  exact ⟨hbasic.1, hbasic.2.1, hbasic.2.2, hl.1, hl.2, SymVal.hasResBorrow_false_imp v hbasic.2.2⟩

theorem hasNonRetOuterEnvLoan_false_spec {Ω : SymState}
    (h : hasNonRetOuterEnvLoan Ω = false) :
    (∀ x v, x ≠ 0 → Ω.getLocal? x = some (.live v) →
      v.hasOuterLoan = false ∧ v.hasLoans = false ∧ v.dagHasSymB = false) ∧
    (∀ u v, Ω.getAnon? u = some v →
      v.hasOuterLoan = false ∧ v.hasLoans = false ∧ v.dagHasSymB = false) := by
  simp only [hasNonRetOuterEnvLoan, Bool.or_eq_false_iff, List.any_eq_false, Bool.not_eq_true] at h
  refine ⟨fun x v hne hx => ?_, fun u v hu => ?_⟩
  · have h1 := h.1 (x, .live v) ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx)
    simp only [bne_iff_ne, Bool.and_eq_false_imp, Bool.or_eq_false_iff] at h1
    rcases h1 hne with ⟨⟨h1a, h1b⟩, h1c⟩
    exact ⟨h1a, h1b, h1c⟩
  · have h2 := h.2 (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
    exact ⟨h2.1.1, h2.1.2, h2.2⟩

theorem noLeakedNonRetBorrows_true_spec {Ω : SymState}
    (h : noLeakedNonRetBorrows Ω = true) :
    (∀ x v, x ≠ 0 → Ω.getLocal? x = some (.live v) →
      v.hasMutOrResBorrows = false ∧ ∀ ℓ ∈ shrBorrowsInVal v, ℓ ∈ Ω.allShrLoans) ∧
    (∀ u v, Ω.getAnon? u = some v →
      v.hasMutOrResBorrows = false ∧ ∀ ℓ ∈ shrBorrowsInVal v, ℓ ∈ Ω.allShrLoans) := by
  simp only [noLeakedNonRetBorrows, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun x v hne hx => ?_, fun u v hu => ?_⟩
  · have h1 := h.1 (x, .live v) ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx)
    simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h1
    exact h1
  · have h2 := h.2 (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at h2
    exact h2

theorem noLeakedDropGlueBorrows_true_spec {Ω : SymState}
    (h : noLeakedDropGlueBorrows Ω = true) :
    (∀ x v, x ≠ 0 → x ≠ 1 → Ω.getLocal? x = some (.live v) →
      v.hasMutOrResBorrows = false ∧ ∀ ℓ ∈ shrBorrowsInVal v, ℓ ∈ Ω.allShrLoans) ∧
    (∀ u v, Ω.getAnon? u = some v →
      v.hasMutOrResBorrows = false ∧ ∀ ℓ ∈ shrBorrowsInVal v, ℓ ∈ Ω.allShrLoans) := by
  simp only [noLeakedDropGlueBorrows, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun x v h0 h1 hx => ?_, fun u v hu => ?_⟩
  · have hm := h.1 (x, .live v) ((Ω.getLocal?_eq_some_iff_mem_toList x _).mp hx)
    simp only [Bool.or_eq_true, beq_iff_eq, h0, h1, false_or, Bool.and_eq_true, Bool.not_eq_true',
      List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hm
    exact hm
  · have hm := h.2 (u, v) ((Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu)
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq] at hm
    exact hm

theorem RegionAbs.hasNoLoans_true_spec {A : RegionAbs} (h : A.hasNoLoans = true) :
    ∀ e ∈ A.entries, e.isActiveLoan = false := by
  simp only [RegionAbs.hasNoLoans, List.all_eq_true, Bool.not_eq_true'] at h
  exact h

private theorem zipIdx_bot_keys_nodup_range :
    ∀ (tys : List SymTy) (k : Nat),
      (((tys.zipIdx k).map fun (ty, i) => (i, LocalSlot.live (.bot ty))).map Prod.fst).Nodup ∧
      ∀ p ∈ (tys.zipIdx k).map (fun (ty, i) => (i, LocalSlot.live (.bot ty))), k ≤ p.1 ∧ p.1 < k + tys.length
  | [], _ => ⟨.nil, fun _ h => by cases h⟩
  | _ :: tys, k => by
    have ih := zipIdx_bot_keys_nodup_range tys (k + 1)
    simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.nodup_cons, List.mem_map]
    refine ⟨⟨fun hm => ?_, ih.1⟩, ?_⟩
    · obtain ⟨p, hp, hpe⟩ := hm
      have hr := ih.2 p (by simpa [List.mem_map] using hp)
      omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨Nat.le_refl _, by omega⟩
      · have hr := ih.2 p hp'; exact ⟨by omega, by omega⟩

private theorem mkFinalSymState_locals_perm (inputs : List SymTy) (v_ret : SymVal) :
    let locs0 := (∅ : Std.ExtTreeMap LocalId LocalSlot compare).insert 0 (.live v_ret)
    let locs1 := (inputs.zipIdx 1).foldl (fun m (ty, i) => m.insert i (.live (.bot ty))) locs0
    locs1.toList.Perm
      (((inputs.zipIdx 1).map fun (ty, i) => (i, LocalSlot.live (.bot ty))) ++ [(0, .live v_ret)]) := by
  intro locs0 locs1
  have hz := zipIdx_bot_keys_nodup_range inputs 1
  have h0_perm : locs0.toList.Perm [(0, LocalSlot.live v_ret)] := by
    have hp := foldl_insert_perm (cmp := compare) [(0, LocalSlot.live v_ret)] ∅ (by simp) (fun _ _ => by simp)
    rw [cntExtTreeMap_empty_toList, List.append_nil] at hp
    exact hp
  have h1_eq : locs1 = ((inputs.zipIdx 1).map fun (ty, i) => (i, LocalSlot.live (.bot ty))).foldl
      (fun acc p => acc.insert p.1 p.2) locs0 := by
    dsimp only [locs1]; generalize inputs.zipIdx 1 = zs; generalize locs0 = m
    induction zs generalizing m with | nil => rfl | cons p ps ih => simp [List.foldl_cons, List.map_cons, ih]
  have h1_disj : ∀ p ∈ (inputs.zipIdx 1).map (fun (ty, i) => (i, LocalSlot.live (.bot ty))), locs0[p.1]? = none := fun p hp => by
    have hgt : 1 ≤ p.1 := (hz.2 p hp).1
    have hne : p.1 ≠ 0 := by omega
    simp only [locs0, Std.ExtTreeMap.getElem?_insert]
    split
    · exact absurd (Std.LawfulEqCmp.eq_of_compare ‹_›).symm hne
    · simp
  rw [h1_eq]
  exact (foldl_insert_perm _ locs0 hz.1 h1_disj).trans (List.Perm.append_left _ h0_perm)

private theorem mkFinalSymState_locals_flatMap_perm {α : Type} {inputs : List SymTy} {v_ret : SymVal}
    (hloc : (let locs0 := (∅ : Std.ExtTreeMap LocalId LocalSlot compare).insert 0 (.live v_ret)
      (inputs.zipIdx 1).foldl (fun m (ty, i) => m.insert i (.live (.bot ty))) locs0).toList.Perm
        (((inputs.zipIdx 1).map fun (ty, i) => (i, LocalSlot.live (.bot ty))) ++ [(0, .live v_ret)]))
    (fl : LocalSlot → List α) (hbot : ∀ ty, fl (.live (.bot ty)) = []) :
    (((inputs.zipIdx 1).foldl (fun m (ty, i) => m.insert i (.live (.bot ty)))
        ((∅ : Std.ExtTreeMap LocalId LocalSlot compare).insert 0 (.live v_ret))).toList.flatMap
        fun p => fl p.2).Perm (fl (.live v_ret)) := by
  have hp := cntPerm_flatMap hloc (fun p : LocalId × LocalSlot => fl p.2)
  have hzip : ∀ (tys : List SymTy) (k : Nat),
      (((tys.zipIdx k).map fun (ty, i) => (i, LocalSlot.live (.bot ty))).flatMap fun p => fl p.2) = [] := fun tys k => by
    induction tys generalizing k with
    | nil => rfl
    | cons ty tys ih => simp only [List.zipIdx_cons, List.map_cons, List.flatMap_cons, hbot, List.nil_append, ih (k + 1)]
  rw [List.flatMap_append, hzip, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp
  exact hp

private theorem mkFinalSymState_locals_sum {inputs : List SymTy} {v_ret : SymVal}
    (hloc : (let locs0 := (∅ : Std.ExtTreeMap LocalId LocalSlot compare).insert 0 (.live v_ret)
      (inputs.zipIdx 1).foldl (fun m (ty, i) => m.insert i (.live (.bot ty))) locs0).toList.Perm
        (((inputs.zipIdx 1).map fun (ty, i) => (i, LocalSlot.live (.bot ty))) ++ [(0, .live v_ret)]))
    (σ : SymId) (ρ : RegionVar) :
    (((inputs.zipIdx 1).foldl (fun m (ty, i) => m.insert i (.live (.bot ty)))
        ((∅ : Std.ExtTreeMap LocalId LocalSlot compare).insert 0 (.live v_ret))).toList.map
        fun p => p.2.countSymBRegion σ ρ).sum =
      v_ret.countSymBRegion σ ρ := by
  have hs := cntPerm_sum_map hloc (fun p : LocalId × LocalSlot => p.2.countSymBRegion σ ρ)
  have hzip : ∀ (tys : List SymTy) (k : Nat),
      (((tys.zipIdx k).map fun (ty, i) => (i, LocalSlot.live (.bot ty))).map fun p => p.2.countSymBRegion σ ρ).sum = 0 := fun tys k => by
    induction tys generalizing k with
    | nil => rfl
    | cons ty tys ih =>
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (k + 1), Nat.add_zero]
      simp [LocalSlot.countSymBRegion, SymVal.countSymBRegion]
  rw [List.map_append, List.sum_append, hzip, Nat.zero_add, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero] at hs
  exact hs

end FinalWFHelpers

/-! ## Section 2: `FinalSymDag` & `prepFinalSymDag?` `StateWF` Preservation -/

section FinalSymDagWF

private theorem ValWF.noResBorrow {krate : Crate} {allowIgnored : Bool} {v : SymVal}
    (hv : ValWF krate allowIgnored v true) (hno : v.hasResBorrow = false) :
    ValWF krate allowIgnored v false := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | bot _ | loanMut _ _ | borrowShr _ _ | borrowFake _ | sym _ _ => simp
  | boxDerefPtr _ _ | symB _ _ | ignored _ => simpa using hv
  | borrowRes _ _ => simp [SymVal.hasResBorrow] at hno
  | box _ ih => rw [ValWF.box_iff] at hv ⊢; exact ih hv (by simpa [SymVal.hasResBorrow] using hno)
  | borrowMut _ _ ih => rw [ValWF.borrowMut_iff] at hv ⊢; exact ih hv (by simpa [SymVal.hasResBorrow] using hno)
  | loanShr _ _ ih =>
    have h := (ValWF.loanShr_iff _ _).mp hv
    exact (ValWF.loanShr_iff _ _).mpr ⟨h.1, ih h.2 (by simpa [SymVal.hasResBorrow] using hno)⟩
  | tuple _ ih | array _ _ ih | slice _ _ ih =>
    simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hno
    simp only [ValWF.tuple_iff, ValWF.array_iff, ValWF.slice_iff] at hv ⊢
    exact fun f hf => ih f hf (hv f hf) (hno ⟨f, hf⟩)
  | variant _ _ _ _ ih =>
    simp only [SymVal.hasResBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hno
    simp only [ValWF.variant_iff] at hv ⊢
    exact ⟨hv.1, fun f hf => ih f hf (hv.2 f hf) (hno ⟨f, hf⟩)⟩

theorem FinalSymDag.retVal_wf {krate : Crate} {opaqueAdts : List TypeDeclId}
    {initRes : InitSymResult} {Ω' Ω_fin : SymState} {contract : FinalSymContract}
    (hwf : PartialStateWF krate Ω')
    (hfin : FinalSymDag krate initRes Ω' opaqueAdts Ω_fin contract) :
    ValWF krate false contract.retVal false ∧
    contract.retVal.isOwnedReturned = true ∧
    contract.retVal.hasLoans = false ∧
    contract.retVal.hasOuterLoan = false ∧
    contract.retVal.hasResBorrow = false := by
  cases hfin with
  | @mk v_ret _ _ _ _ _ _ _ _ _ _ hret_loc hret_owned _ _ _ _ _ _ _ _ _ _ _ _ _ hcon_eq =>
    have hprops := v_ret.isOwnedReturned_props hret_owned
    have hvwf : ValWF krate false v_ret false :=
      (hwf.localsWF 0 (.live v_ret) hret_loc).noResBorrow hprops.2.2.1
    rw [hcon_eq]; dsimp only [mkFinalSymContract]
    exact ⟨hvwf, hret_owned, hprops.1, hprops.2.1, hprops.2.2.1⟩

private theorem finalSymDag_stateWF_aux {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {inputs : List SymTy} {v_ret : SymVal} {Ω' Ω_fin : SymState}
    (hwf : StateWF krate opaqueAdts ext Ω')
    (hclean_env : hasNonRetOuterEnvLoan Ω' = false)
    (hclean_bor : noLeakedNonRetBorrows Ω' = true)
    (hret_loc : Ω'.getLocal? 0 = some (.live v_ret))
    (hret_owned : v_ret.isOwnedReturned = true)
    (hloc_perm : Ω_fin.locals.toList.Perm
      (((inputs.zipIdx 1).map fun (ty, i) => (i, LocalSlot.live (.bot ty))) ++ [(0, .live v_ret)]))
    (han_eq : Ω_fin.anons = ∅)
    (hstat_eq : Ω_fin.staticLoans = Ω'.staticLoans)
    (habs_eq : Ω_fin.abs = Ω'.abs) :
    StateWF krate opaqueAdts ext Ω_fin := by
  have hp := hwf.partialWF
  have hc := hwf.countingWF
  have hretProps := v_ret.isOwnedReturned_props hret_owned
  have hretWF : ValWF krate false v_ret false :=
    (hp.localsWF 0 (.live v_ret) hret_loc).noResBorrow hretProps.2.2.1
  have henv := hasNonRetOuterEnvLoan_false_spec hclean_env
  have hbor := noLeakedNonRetBorrows_true_spec hclean_bor
  have han0 : Ω_fin.anons.toList = [] := by rw [han_eq, cntExtTreeMap_empty_toList]
  have hmem0 : (0, LocalSlot.live v_ret) ∈ Ω'.locals.toList :=
    (Ω'.getLocal?_eq_some_iff_mem_toList 0 (.live v_ret)).mp hret_loc
  obtain ⟨pre0, post0, heq0⟩ := List.append_of_mem hmem0
  have hloc'_perm : Ω'.locals.toList.Perm ((0, LocalSlot.live v_ret) :: (pre0 ++ post0)) :=
    heq0 ▸ List.perm_middle
  have hpw0 := (hloc'_perm.pairwise_iff (fun h => h.symm)).mp (cntExtTreeMap_toList_pairwise_ne Ω'.locals)
  have hrest_prop : ∀ p ∈ pre0 ++ post0, p.1 ≠ 0 ∧
      match p.2 with
      | .dead _ => True
      | .live v => v.hasLoans = false ∧ v.dagHasSymB = false ∧ v.hasMutOrResBorrows = false := fun p hp_mem => by
    have hne0 : p.1 ≠ 0 := fun he => (List.pairwise_cons.mp hpw0).1 p hp_mem he.symm
    refine ⟨hne0, ?_⟩
    cases hs : p.2 with
    | dead _ => trivial
    | live v =>
      have hget : Ω'.getLocal? p.1 = some (.live v) :=
        (Ω'.getLocal?_eq_some_iff_mem_toList p.1 (.live v)).mpr (hs ▸ hloc'_perm.symm.subset (.tail _ hp_mem))
      exact ⟨(henv.1 p.1 v hne0 hget).2.1, (henv.1 p.1 v hne0 hget).2.2, (hbor.1 p.1 v hne0 hget).1⟩
  have hrest_nil : ∀ (fl : LocalSlot → List Nat),
      (∀ ty, fl (.dead ty) = []) →
      (∀ v, v.hasLoans = false → v.dagHasSymB = false → v.hasMutOrResBorrows = false → fl (.live v) = []) →
      ((pre0 ++ post0).flatMap fun p => fl p.2) = [] := fun fl hd hl =>
    List.flatMap_eq_nil_iff.mpr fun p hp_mem => by
      have hpr := hrest_prop p hp_mem
      cases hs : p.2 with
      | dead ty => exact hd ty
      | live v => rw [hs] at hpr; exact hl v hpr.2.1 hpr.2.2.1 hpr.2.2.2
  have han'_nil : ∀ (fv : SymVal → List Nat),
      (∀ v, v.hasLoans = false → v.dagHasSymB = false → v.hasMutOrResBorrows = false → fv v = []) →
      (Ω'.anons.toList.flatMap fun p => fv p.2) = [] := fun fv hf =>
    List.flatMap_eq_nil_iff.mpr fun p hp_mem => by
      have hget : Ω'.getAnon? p.1 = some p.2 := (Ω'.getAnon?_eq_some_iff_mem_toList p.1 p.2).mpr hp_mem
      exact hf p.2 (henv.2 p.1 p.2 hget).2.1 (henv.2 p.1 p.2 hget).2.2 (hbor.2 p.1 p.2 hget).1
  have hfin_fm : ∀ {α : Type} (fl : LocalSlot → List α), (∀ ty, fl (.live (.bot ty)) = []) →
      (Ω_fin.locals.toList.flatMap fun p => fl p.2).Perm (fl (.live v_ret)) := fun fl hbot => by
    have hp1 := cntPerm_flatMap hloc_perm (fun p : LocalId × LocalSlot => fl p.2)
    have hzip : ∀ (tys : List SymTy) (k : Nat),
        (((tys.zipIdx k).map fun (ty, i) => (i, LocalSlot.live (.bot ty))).flatMap fun p => fl p.2) = [] := fun tys k => by
      induction tys generalizing k with
      | nil => rfl
      | cons ty tys ih => simp only [List.zipIdx_cons, List.map_cons, List.flatMap_cons, hbot, List.nil_append, ih (k + 1)]
    rw [List.flatMap_append, hzip, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hp1
    exact hp1
  have hbot_ml : ∀ ty, LocalSlot.mutLoans (.live (.bot ty)) = [] := fun _ => by simp [LocalSlot.mutLoans, mutLoansInVal, collectInVal.eq_def]
  have hbot_sl : ∀ ty, LocalSlot.shrLoans (.live (.bot ty)) = [] := fun _ => by simp [LocalSlot.shrLoans, shrLoansInVal, collectInVal.eq_def]
  have hbot_mb : ∀ ty, LocalSlot.mutBorrows (.live (.bot ty)) = [] := fun _ => by simp [LocalSlot.mutBorrows, mutBorrowsInVal, collectInVal.eq_def]
  have hbot_sb : ∀ ty, LocalSlot.shrBorrows (.live (.bot ty)) = [] := fun _ => by simp [LocalSlot.shrBorrows, shrBorrowsInVal, collectInVal.eq_def]
  have hbot_rb : ∀ ty, LocalSlot.resBorrows (.live (.bot ty)) = [] := fun _ => by simp [LocalSlot.resBorrows, resBorrowsInVal, collectInVal.eq_def]
  have hbot_sy : ∀ ty, LocalSlot.syms (.live (.bot ty)) = [] := fun _ => by simp [LocalSlot.syms, symsInVal, collectInVal.eq_def]
  have hml_loc'_eq : (Ω'.locals.toList.flatMap fun p => p.2.mutLoans) = [] := by
    have h1 := cntPerm_flatMap hloc'_perm (fun p : LocalId × LocalSlot => p.2.mutLoans)
    rw [List.flatMap_cons, show (LocalSlot.live v_ret).mutLoans = [] from hretProps.2.2.2.1, List.nil_append,
      hrest_nil LocalSlot.mutLoans (fun _ => rfl) fun v hl _ _ => ((SymVal.hasLoans_false_iff v).mp hl).1] at h1
    exact h1.eq_nil
  have hsl_loc'_eq : (Ω'.locals.toList.flatMap fun p => p.2.shrLoans) = [] := by
    have h1 := cntPerm_flatMap hloc'_perm (fun p : LocalId × LocalSlot => p.2.shrLoans)
    rw [List.flatMap_cons, show (LocalSlot.live v_ret).shrLoans = [] from hretProps.2.2.2.2.1, List.nil_append,
      hrest_nil LocalSlot.shrLoans (fun _ => rfl) fun v hl _ _ => ((SymVal.hasLoans_false_iff v).mp hl).2] at h1
    exact h1.eq_nil
  have hml_fin_eq : (Ω_fin.locals.toList.flatMap fun p => p.2.mutLoans) = [] :=
    ((hfin_fm LocalSlot.mutLoans hbot_ml).trans (by simp [LocalSlot.mutLoans, hretProps.2.2.2.1])).eq_nil
  have hsl_fin_eq : (Ω_fin.locals.toList.flatMap fun p => p.2.shrLoans) = [] :=
    ((hfin_fm LocalSlot.shrLoans hbot_sl).trans (by simp [LocalSlot.shrLoans, hretProps.2.2.2.2.1])).eq_nil
  have hmb_loc'_perm : (Ω'.locals.toList.flatMap fun p => p.2.mutBorrows).Perm (mutBorrowsInVal v_ret) := by
    have h1 := cntPerm_flatMap hloc'_perm (fun p : LocalId × LocalSlot => p.2.mutBorrows)
    rw [List.flatMap_cons, hrest_nil LocalSlot.mutBorrows (fun _ => rfl) fun v _ _ hb => (v.hasMutOrResBorrows_false_imp hb).1,
      List.append_nil] at h1
    exact h1
  have hmb_fin_perm : (Ω_fin.locals.toList.flatMap fun p => p.2.mutBorrows).Perm (mutBorrowsInVal v_ret) :=
    hfin_fm LocalSlot.mutBorrows hbot_mb
  have hmutLoans_perm : Ω_fin.allMutLoans.Perm Ω'.allMutLoans := by
    have ha1 := hml_loc'_eq
    have ha2 : (Ω'.anons.toList.flatMap fun p => mutLoansInVal p.2) = [] :=
      han'_nil mutLoansInVal fun v hl _ _ => ((SymVal.hasLoans_false_iff v).mp hl).1
    dsimp only [SymState.allMutLoans]
    rw [hml_fin_eq, han0, List.flatMap_nil, habs_eq, ha1, ha2]
  have hshrLoans_perm : Ω_fin.allShrLoans.Perm Ω'.allShrLoans := by
    have ha2 : (Ω'.anons.toList.flatMap fun p => shrLoansInVal p.2) = [] :=
      han'_nil shrLoansInVal fun v hl _ _ => ((SymVal.hasLoans_false_iff v).mp hl).2
    dsimp only [SymState.allShrLoans]
    rw [hsl_fin_eq, han0, List.flatMap_nil, hstat_eq, habs_eq, hsl_loc'_eq, ha2]
  have hmutBorrows_perm : Ω_fin.allMutBorrows.Perm Ω'.allMutBorrows := by
    have ha2 : (Ω'.anons.toList.flatMap fun p => mutBorrowsInVal p.2) = [] :=
      han'_nil mutBorrowsInVal fun v _ _ hb => (v.hasMutOrResBorrows_false_imp hb).1
    dsimp only [SymState.allMutBorrows]
    rw [han0, List.flatMap_nil, ha2, List.append_nil, List.append_nil, habs_eq]
    exact List.Perm.append_right _ (hmb_fin_perm.trans hmb_loc'_perm.symm)
  have hvalSyms_le : ∀ σ, Ω_fin.allValSyms.count σ ≤ Ω'.allValSyms.count σ := fun σ => by
    rw [SymState.count_allValSyms_eq, SymState.count_allValSyms_eq]
    have h1 := (hfin_fm LocalSlot.syms hbot_sy).count_eq σ
    have h2 := (cntPerm_flatMap hloc'_perm (fun p : LocalId × LocalSlot => p.2.syms)).count_eq σ
    rw [List.flatMap_cons, List.count_append] at h2
    dsimp only at h2
    have habs_sy : Ω_fin.absCountValSym σ = Ω'.absCountValSym σ := by simp [SymState.absCountValSym, habs_eq]
    rw [h1, h2, han0, List.flatMap_nil, List.count_nil, habs_sy]; omega
  have hsub_mutLoan : ∀ ℓ, Ω_fin.containsLoanMut ℓ → Ω'.containsLoanMut ℓ := fun ℓ hm => by
    rw [← mem_allMutLoans_iff_containsLoanMut, hmutLoans_perm.mem_iff, mem_allMutLoans_iff_containsLoanMut] at hm; exact hm
  have hsub_shrLoan : ∀ ℓ, Ω_fin.containsLoanShr ℓ → Ω'.containsLoanShr ℓ := fun ℓ hs => by
    rw [← mem_allShrLoans_iff_containsLoanShr, hshrLoans_perm.mem_iff, mem_allShrLoans_iff_containsLoanShr] at hs; exact hs
  have hsup_shrLoan : ∀ ℓ, Ω'.containsLoanShr ℓ → Ω_fin.containsLoanShr ℓ := fun ℓ hs => by
    rw [← mem_allShrLoans_iff_containsLoanShr, ← hshrLoans_perm.mem_iff, mem_allShrLoans_iff_containsLoanShr] at hs; exact hs
  have hsub_mutBor : ∀ ℓ, Ω_fin.containsBorrowMut ℓ → Ω'.containsBorrowMut ℓ := fun ℓ hb => by
    rw [← mem_allMutBorrows_iff_containsBorrowMut, hmutBorrows_perm.mem_iff, mem_allMutBorrows_iff_containsBorrowMut] at hb; exact hb
  have hsub_shrRes : ∀ ℓ, Ω_fin.containsBorrowShrRes ℓ → Ω'.containsBorrowShrRes ℓ := fun ℓ hb => by
    rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hAc⟩
    · have hm := hloc_perm.subset ((Ω_fin.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
      rcases List.mem_append.mp hm with h_in | h_zero
      · obtain ⟨p, _, heq⟩ := List.mem_map.mp h_in
        injection heq with _ hs; injection hs with hveq; subst hveq
        rw [← mem_shrOrResBorrowsInVal_iff] at hv
        simp [shrBorrowsInVal, resBorrowsInVal, collectInVal.eq_def] at hv
      · simp only [List.mem_singleton, Prod.mk.injEq] at h_zero
        rcases h_zero with ⟨rfl, hslot⟩; injection hslot with hveq; rw [hveq] at hv
        exact Or.inl ⟨0, v_ret, hret_loc, hv⟩
    · simp [SymState.getAnon?, han_eq] at hu
    · rw [habs_eq] at hA; exact Or.inr (Or.inr ⟨A, hA, hAc⟩)
  have hnoMix_fin : Ω_fin.NoMixedLoans := fun ℓ hs =>
    let hm := hp.noMixedLoans ℓ (hsub_shrLoan ℓ hs)
    ⟨fun h => hm.1 (hsub_mutLoan ℓ h), fun h => hm.2 (hsub_mutBor ℓ h)⟩
  have hpartial_fin : PartialStateWF krate Ω_fin :=
    { localsWF := fun x s hx => by
        have hm := hloc_perm.subset ((Ω_fin.getLocal?_eq_some_iff_mem_toList x s).mp hx)
        rcases List.mem_append.mp hm with h_in | h_zero
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h_in
          injection heq with _ hseq; rw [← hseq]; exact ValWF.bot _
        · simp only [List.mem_singleton, Prod.mk.injEq] at h_zero
          rcases h_zero with ⟨_, hslot⟩; rw [hslot]; exact hretWF.mono (fun h => h) (fun _ => rfl)
      anonsWF := fun _ _ hu => by simp [SymState.getAnon?, han_eq] at hu
      absWF := fun A hA => hp.absWF A (habs_eq ▸ hA)
      allUniqueAbs := by dsimp only [SymState.AllUniqueAbs]; rw [habs_eq]; exact hp.allUniqueAbs
      parentsWF := hp.parentsWF.of_abs_eq habs_eq
      noMixedLoans := hnoMix_fin
      staticLoansWF := fun ℓ ty hst => by
        have horig := hp.staticLoansWF ℓ ty (by simpa [SymState.getStaticLoan?, hstat_eq] using hst)
        refine ⟨fun h => horig.1 (hsub_mutLoan ℓ h), fun h => horig.2.1 (hsub_mutBor ℓ h), ?_⟩
        rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, _⟩)
        · have hm := hloc_perm.subset ((Ω_fin.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
          rcases List.mem_append.mp hm with h_in | h_zero
          · obtain ⟨_, _, heq⟩ := List.mem_map.mp h_in
            injection heq with _ hs; injection hs with hveq; rw [← hveq] at hv
            simp only [SymVal.containsBorrowRes] at hv; cases hv
          · simp only [List.mem_singleton, Prod.mk.injEq] at h_zero
            rcases h_zero with ⟨rfl, hslot⟩; injection hslot with hveq; rw [hveq] at hv
            exact horig.2.2 (Or.inl ⟨0, v_ret, hret_loc, hv⟩)
        · simp [SymState.getAnon?, han_eq] at hu
      uniqueSym := (nodup_iff_count_le_one _).mpr fun σ =>
        Nat.le_trans (hvalSyms_le σ) ((nodup_iff_count_le_one _).mp hp.uniqueSym σ)
      uniqueLoanDefs := (hmutLoans_perm.append hshrLoans_perm).nodup_iff.mpr hp.uniqueLoanDefs
      uniqueBorrowMut := (SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω_fin).mpr
        (hmutBorrows_perm.nodup_iff.mpr ((SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω').mp hp.uniqueBorrowMut)) }
  have hshrBacked_fin : ShrBorrowsBacked ext.shrLoans Ω_fin :=
    { extShrNodup := hc.shrBacked.extShrNodup
      extShrDisjMut := fun ℓ hm hmut => hc.shrBacked.extShrDisjMut ℓ hm (hsub_mutLoan ℓ hmut)
      extShrDisjShr := fun ℓ hm hshr => hc.shrBacked.extShrDisjShr ℓ hm (hsub_shrLoan ℓ hshr)
      extShrInNonEndAbs := fun ℓ hm => by
        obtain ⟨A, hA, hcan, hcA⟩ := hc.shrBacked.extShrInNonEndAbs ℓ hm
        exact ⟨A, habs_eq ▸ hA, hcan, hcA⟩
      extShrNotOutside := fun ℓ hm => by
        have horig := hc.shrBacked.extShrNotOutside ℓ hm
        refine ⟨?_, fun ⟨u, _, hu, _⟩ => by simp [SymState.getAnon?, han_eq] at hu, fun ⟨A, hA, hcan, hcA⟩ =>
          horig.2.2 ⟨A, habs_eq ▸ hA, hcan, hcA⟩⟩
        rintro ⟨x, v, hx, hv⟩
        have hm' := hloc_perm.subset ((Ω_fin.getLocal?_eq_some_iff_mem_toList x (.live v)).mp hx)
        rcases List.mem_append.mp hm' with h_in | h_zero
        · obtain ⟨_, _, heq⟩ := List.mem_map.mp h_in
          injection heq with _ hs; injection hs with hveq; rw [← hveq] at hv
          simp [SymVal.containsBorrowShrRes] at hv
        · simp only [List.mem_singleton, Prod.mk.injEq] at h_zero
          rcases h_zero with ⟨_, hslot⟩; injection hslot with hveq; rw [hveq] at hv
          exact horig.1 ⟨0, v_ret, hret_loc, hv⟩
      backed := fun ℓ hb => (hc.shrBacked.backed ℓ (hsub_shrRes ℓ hb)).imp (hsup_shrLoan ℓ) id }
  have hmutCons_fin : MutLoanConservation ext.mutLoans Ω_fin :=
    { extNodup := hc.mutCons.extNodup
      extDisjMut := fun ℓ hm hmut => hc.mutCons.extDisjMut ℓ hm (hsub_mutLoan ℓ hmut)
      extDisjShr := fun ℓ hm hshr => hc.mutCons.extDisjShr ℓ hm (hsub_shrLoan ℓ hshr)
      countEq := fun ℓ => by
        dsimp only [mutBorrowCount, mutLoanCount]
        rw [hmutBorrows_perm.count_eq ℓ, hmutLoans_perm.count_eq ℓ]
        exact hc.mutCons.countEq ℓ
      loanCountLe := fun ℓ => by
        dsimp only [mutLoanCount]
        rw [hmutLoans_perm.count_eq ℓ]
        exact hc.mutCons.loanCountLe ℓ }
  have hprojCov_fin : ProjCoverageWF ext.projs Ω_fin :=
    { maskWF := fun A hA => hc.projCov.maskWF A (habs_eq ▸ hA)
      extProjNodup := hc.projCov.extProjNodup
      extProjNoErased := hc.projCov.extProjNoErased
      extProjDisjLoan := fun p hp' => by
        dsimp only [projLoanRegionCount]; rw [habs_eq]; exact hc.projCov.extProjDisjLoan p hp'
      extProjInNonEndAbs := fun p hp' => by
        obtain ⟨A, hA, hcan, τ, R, he, hmem⟩ := hc.projCov.extProjInNonEndAbs p hp'
        exact ⟨A, habs_eq ▸ hA, hcan, τ, R, he, hmem⟩
      conservation := fun σ ρ hne => by
        have hloc_fin : (Ω_fin.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum =
            v_ret.countSymBRegion σ ρ := by
          have hs := cntPerm_sum_map hloc_perm (fun p : LocalId × LocalSlot => p.2.countSymBRegion σ ρ)
          have hzip : ∀ (tys : List SymTy) (k : Nat),
              (((tys.zipIdx k).map fun (ty, i) => (i, LocalSlot.live (.bot ty))).map fun p => p.2.countSymBRegion σ ρ).sum = 0 := fun tys k => by
            induction tys generalizing k with
            | nil => rfl
            | cons _ tys ih => simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (k + 1), Nat.add_zero]
                               simp [LocalSlot.countSymBRegion, SymVal.countSymBRegion]
          rw [List.map_append, List.sum_append, hzip, Nat.zero_add, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Nat.add_zero] at hs
          exact hs
        have hloc'_eq : (Ω'.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum =
            v_ret.countSymBRegion σ ρ := by
          have hs := cntPerm_sum_map hloc'_perm (fun p : LocalId × LocalSlot => p.2.countSymBRegion σ ρ)
          have hrest0 : ((pre0 ++ post0).map fun p => p.2.countSymBRegion σ ρ).sum = 0 :=
            cntList_sum_eq_zero_of_all fun p hp_mem => by
              have hpr := hrest_prop p hp_mem
              cases hps : p.2 with
              | dead _ => rfl
              | live v => rw [hps] at hpr; exact v.dagHasSymB_false_countSymBRegion_zero hpr.2.2.1 σ ρ
          rw [List.map_cons, List.sum_cons, hrest0, Nat.add_zero] at hs
          exact hs
        have han'_eq : (Ω'.anons.toList.map fun p => p.2.countSymBRegion σ ρ).sum = 0 :=
          cntList_sum_eq_zero_of_all fun p hp_mem =>
            p.2.dagHasSymB_false_countSymBRegion_zero
              (henv.2 p.1 p.2 ((Ω'.getAnon?_eq_some_iff_mem_toList p.1 p.2).mpr hp_mem)).2.2 σ ρ
        have hcons := hc.projCov.conservation σ ρ hne
        dsimp only [projBorrowRegionCount, projLoanRegionCount] at hcons ⊢
        rw [hloc_fin, han0, List.map_nil, List.sum_nil, habs_eq]
        rw [hloc'_eq, han'_eq] at hcons
        exact hcons }
  exact ⟨hpartial_fin, ⟨hshrBacked_fin, hmutCons_fin, hprojCov_fin, hc.extMutShrDisj⟩⟩

theorem FinalSymDag.partialStateWF {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {initRes : InitSymResult} {Ω' Ω_fin : SymState} {contract : FinalSymContract}
    (hwf : StateWF krate opaqueAdts ext Ω')
    (hfin : FinalSymDag krate initRes Ω' opaqueAdts Ω_fin contract) :
    PartialStateWF krate Ω_fin := by
  cases hfin with
  | @mk v_ret _ _ _ _ _ _ _ _ hclean_env hclean_bor hret_loc hret_owned _ _ _ _ _ _ _ _ _ _ _ habs_eq hfin_eq _ =>
    have hloc_perm := mkFinalSymState_locals_perm initRes.info.sig.inputs v_ret
    exact (finalSymDag_stateWF_aux hwf hclean_env hclean_bor hret_loc hret_owned
      (by rw [hfin_eq]; exact hloc_perm) (by rw [hfin_eq]; rfl) (by rw [hfin_eq]; rfl)
      (by rw [hfin_eq]; exact habs_eq.symm)).partialWF

theorem FinalSymDag.countingWF {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {initRes : InitSymResult} {Ω' Ω_fin : SymState} {contract : FinalSymContract}
    (hwf : StateWF krate opaqueAdts ext Ω')
    (hfin : FinalSymDag krate initRes Ω' opaqueAdts Ω_fin contract) :
    CountingWF ext Ω_fin := by
  cases hfin with
  | @mk v_ret _ _ _ _ _ _ _ _ hclean_env hclean_bor hret_loc hret_owned _ _ _ _ _ _ _ _ _ _ _ habs_eq hfin_eq _ =>
    have hloc_perm := mkFinalSymState_locals_perm initRes.info.sig.inputs v_ret
    exact (finalSymDag_stateWF_aux hwf hclean_env hclean_bor hret_loc hret_owned
      (by rw [hfin_eq]; exact hloc_perm) (by rw [hfin_eq]; rfl) (by rw [hfin_eq]; rfl)
      (by rw [hfin_eq]; exact habs_eq.symm)).countingWF

/-- `StateWF` preservation from `Ω'` to `Ω_fin` across `FinalSymDag`. -/
theorem FinalSymDag.stateWF {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {initRes : InitSymResult} {Ω' Ω_fin : SymState} {contract : FinalSymContract}
    (hwf : StateWF krate opaqueAdts ext Ω')
    (hfin : FinalSymDag krate initRes Ω' opaqueAdts Ω_fin contract) :
    StateWF krate opaqueAdts ext Ω_fin := by
  cases hfin with
  | @mk v_ret _ _ _ _ _ _ _ _ hclean_env hclean_bor hret_loc hret_owned _ _ _ _ _ _ _ _ _ _ _ habs_eq hfin_eq _ =>
    have hloc_perm := mkFinalSymState_locals_perm initRes.info.sig.inputs v_ret
    exact finalSymDag_stateWF_aux hwf hclean_env hclean_bor hret_loc hret_owned
      (by rw [hfin_eq]; exact hloc_perm) (by rw [hfin_eq]; rfl) (by rw [hfin_eq]; rfl)
      (by rw [hfin_eq]; exact habs_eq.symm)

/-- Alias matching `StateWF.finalSymDag` naming for Wave-3 `FnSoundInitAndFinal` (`M64`). -/
theorem StateWF.finalSymDag {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {initRes : InitSymResult} {Ω' Ω_fin : SymState} {contract : FinalSymContract}
    (hwf : StateWF krate opaqueAdts ext Ω')
    (hfin : FinalSymDag krate initRes Ω' opaqueAdts Ω_fin contract) :
    StateWF krate opaqueAdts ext Ω_fin :=
  FinalSymDag.stateWF hwf hfin

/-- Key structural exit facts on `Ω_fin` and `contract.retVal` for `M64`. -/
theorem FinalSymDag.exitFacts {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {initRes : InitSymResult} {Ω' Ω_fin : SymState} {contract : FinalSymContract}
    (hwf : StateWF krate opaqueAdts ext Ω')
    (hfin : FinalSymDag krate initRes Ω' opaqueAdts Ω_fin contract) :
    ValWF krate false contract.retVal false ∧
    contract.retVal.isOwnedReturned = true ∧
    contract.retVal.hasLoans = false ∧
    contract.retVal.hasOuterLoan = false ∧
    contract.retVal.hasResBorrow = false ∧
    Ω_fin.getLocal? 0 = some (.live contract.retVal) ∧
    Ω_fin.anons = ∅ ∧
    (∀ x s, x ≠ 0 → Ω_fin.getLocal? x = some s → ∃ ty, s = .live (.bot ty)) ∧
    (∀ A ∈ Ω_fin.abs, A.canEnd = false) := by
  have hret := FinalSymDag.retVal_wf hwf.partialWF hfin
  cases hfin with
  | @mk v_ret _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfin_eq hcon_eq =>
    have hloc_perm := mkFinalSymState_locals_perm initRes.info.sig.inputs v_ret
    have h0_mem : (0, LocalSlot.live v_ret) ∈ Ω_fin.locals.toList := by
      rw [hfin_eq]; exact hloc_perm.symm.subset (by simp)
    have hget0 : Ω_fin.getLocal? 0 = some (.live contract.retVal) := by
      rw [hcon_eq]; dsimp only [mkFinalSymContract]
      exact (Ω_fin.getLocal?_eq_some_iff_mem_toList 0 (.live v_ret)).mpr h0_mem
    refine ⟨hret.1, hret.2.1, hret.2.2.1, hret.2.2.2.1, hret.2.2.2.2, hget0, by rw [hfin_eq]; rfl, ?_, ?_⟩
    · intro x s hne hx
      have hm : (x, s) ∈ ((initRes.info.sig.inputs.zipIdx 1).map fun (ty, i) => (i, LocalSlot.live (.bot ty))) ++ [(0, .live v_ret)] := by
        have hx' := (Ω_fin.getLocal?_eq_some_iff_mem_toList x s).mp hx
        rw [hfin_eq] at hx'; exact hloc_perm.subset hx'
      rcases List.mem_append.mp hm with h_in | h_zero
      · obtain ⟨⟨ty, i⟩, _, heq⟩ := List.mem_map.mp h_in
        injection heq with _ hs; exact ⟨ty, hs.symm⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at h_zero
        exact absurd h_zero.1 hne
    · intro A hA
      rw [hfin_eq] at hA; dsimp only [mkFinalSymState] at hA
      rcases buildDagAbsList_mem_cases hA with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem StateWF.of_checkFinalSymDag? {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {initRes : InitSymResult} {Ω' Ω_fin : SymState} {contract : FinalSymContract}
    (hwf : StateWF krate opaqueAdts ext Ω')
    (h : checkFinalSymDag? krate initRes Ω' opaqueAdts = some (Ω_fin, contract)) :
    StateWF krate opaqueAdts ext Ω_fin ∧ ValWF krate false contract.retVal false := by
  have hfin := checkFinalSymDag?_sound h
  exact ⟨FinalSymDag.stateWF hwf hfin, (FinalSymDag.retVal_wf hwf.partialWF hfin).1⟩

/-- End-to-end `StateWF` preservation through `Checker.prepFinalSymDag?` (`Reorg` + `StateRel` + `FinalSymDag`). -/
theorem StateWF.prepFinalSymDag? {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ext : ExtSigEnv} {initRes : InitSymResult} {Ω_pre : SymState} {fuel : Nat}
    {localTyHint? : LocalId → Option SymTy}
    {prepRes : Checker.FinalSymPrepResult}
    (hwf : StateWF krate opaqueAdts ext Ω_pre)
    (h : Checker.prepFinalSymDag? krate opaqueAdts initRes Ω_pre fuel localTyHint? = some prepRes) :
    StateWF krate opaqueAdts ext prepRes.midState ∧
    StateWF krate opaqueAdts ext prepRes.endState ∧
    StateWF krate opaqueAdts ext prepRes.finalState ∧
    ValWF krate false prepRes.contract.retVal false := by
  obtain ⟨_, _, hreorg, hrel, hfin⟩ := Checker.prepFinalSymDag?_sound h
  have hmid := hwf.reorg hreorg
  have hend := hmid.stateRel hrel
  have hwf_fin := FinalSymDag.stateWF hend hfin
  exact ⟨hmid, hend, hwf_fin, (FinalSymDag.retVal_wf hend.partialWF hfin).1⟩

end FinalSymDagWF

/-! ## Section 3: `FinalSymDropGlue` `StateWF` Exit Theorem (`M65`) -/

section FinalSymDropGlueWF

/-- Bundled `StateWF` + exit facts for `FinalSymDropGlue` (`M65` `FnSoundDropGlue`). -/
structure FinalSymDropGlueFacts (krate : Crate) (ty : SymTy) (ptrLoan : LLBC.Loan)
    (v_init : SymVal) (Ω_end : SymState) : Prop where
  retUnit             : ∃ v_ret, Ω_end.getLocal? 0 = some (.live v_ret) ∧
                          ValWF krate false v_ret false ∧
                          (v_ret = .tuple [] ∨ ∃ σ, v_ret = .sym σ (.tuple [])) ∧
                          v_ret.isOwnedReturned = true ∧ v_ret.hasLoans = false ∧ v_ret.hasBorrows = false
  targetBot           : Ω_end.getLocal? 1 = some (.live (.borrowMut ptrLoan (.bot ty)))
  otherLocalsClean    : ∀ x s, x ≠ 0 → x ≠ 1 → Ω_end.getLocal? x = some s →
                          match s with
                          | .dead _ => True
                          | .live v => v.hasOuterLoan = false ∧ v.hasLoans = false ∧ v.dagHasSymB = false ∧
                              v.hasMutOrResBorrows = false ∧ ∀ ℓ ∈ shrBorrowsInVal v, ℓ ∈ Ω_end.allShrLoans
  anonsClean          : ∀ u v, Ω_end.getAnon? u = some v →
                          v.hasOuterLoan = false ∧ v.hasLoans = false ∧ v.dagHasSymB = false ∧
                          v.hasMutOrResBorrows = false ∧ ∀ ℓ ∈ shrBorrowsInVal v, ℓ ∈ Ω_end.allShrLoans
  innerLoansEnded     : ∀ ℓ ∈ loansInVal v_init, Ω_end.getStaticLoan? ℓ = none → ¬ Ω_end.containsLoan ℓ
  noPendingAbs        : ∀ A ∈ Ω_end.abs, A.hasNoLoans = true
  ptrLoanNotLoanMut   : ¬ Ω_end.containsLoanMut ptrLoan
  ptrLoanNotLoanShr   : ¬ Ω_end.containsLoanShr ptrLoan
  ptrLoanBorrowCount1 : mutBorrowCount Ω_end ptrLoan = 1
  noOtherMutBorLoc    : ∀ x v, x ≠ 1 → Ω_end.getLocal? x = some (.live v) → v.containsBorrowMut ptrLoan = false
  noOtherMutBorAnon   : ∀ u v, Ω_end.getAnon? u = some v → v.containsBorrowMut ptrLoan = false
  noOtherMutBorAbs    : ∀ A ∈ Ω_end.abs, A.containsBorrowMut ptrLoan = false

/-- Extract full `FinalSymDropGlueFacts` from `StateWF` and `FinalSymDropGlue`. -/
theorem StateWF.finalSymDropGlue {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal} {Ω_end : SymState}
    (hwf : StateWF krate opaqueAdts { mutLoans := [ptrLoan] } Ω_end)
    (hfin : FinalSymDropGlue ty ptrLoan v_init Ω_end) :
    FinalSymDropGlueFacts krate ty ptrLoan v_init Ω_end := by
  have henv := hasNonRetOuterEnvLoan_false_spec hfin.cleanEnv
  have hbor := noLeakedDropGlueBorrows_true_spec hfin.noLeakedBorrows
  rcases hfin.retUnit with ⟨v_ret, hget0, hshape, hown, hnl, hnb⟩
  have hret_cases : v_ret = .tuple [] ∨ ∃ σ, v_ret = .sym σ (.tuple []) := by
    simp only [Bool.or_eq_true, beq_iff_eq] at hshape
    rcases hshape with rfl | hsym
    · exact Or.inl rfl
    · cases v_ret with
      | sym σ t => simp only [beq_iff_eq] at hsym; subst hsym; exact Or.inr ⟨σ, rfl⟩
      | _ => simp at hsym
  have hat1 := hwf.partialWF.uniqueBorrowMut ptrLoan
  have hptr_in_1 : (SymVal.borrowMut ptrLoan (.bot ty)).containsBorrowMut ptrLoan = true := by
    simp [SymVal.containsBorrowMut]
  have hnotLoanMut : ¬ Ω_end.containsLoanMut ptrLoan :=
    hwf.countingWF.mutCons.extDisjMut ptrLoan (by simp)
  have hnotLoanShr : ¬ Ω_end.containsLoanShr ptrLoan :=
    hwf.countingWF.mutCons.extDisjShr ptrLoan (by simp)
  have hcnt1 : mutBorrowCount Ω_end ptrLoan = 1 := by
    have hml0 : Ω_end.allMutLoans.count ptrLoan = 0 := by
      apply List.count_eq_zero.mpr
      intro hm
      exact hnotLoanMut ((mem_allMutLoans_iff_containsLoanMut Ω_end ptrLoan).mp hm)
    have hceq := hwf.countingWF.mutCons.countEq ptrLoan
    dsimp only [mutLoanCount] at hceq
    rw [hml0] at hceq
    simpa using hceq
  have hno_abs : ∀ A ∈ Ω_end.abs, A.containsBorrowMut ptrLoan = false := fun A hA => by
    cases hc : A.containsBorrowMut ptrLoan with
    | false => rfl
    | true =>
      exfalso
      have hloc1 : ∃ x v, Ω_end.getLocal? x = some (.live v) ∧ v.containsBorrowMut ptrLoan = true :=
        ⟨1, .borrowMut ptrLoan (.bot ty), hfin.targetBot, hptr_in_1⟩
      have habs1 : 1 ≤ Ω_end.absCountBorrowMut ptrLoan := by
        obtain ⟨e, he, hce⟩ := List.any_eq_true.mp hc
        have he1 : 1 ≤ e.countBorrowMut ptrLoan := by
          have hm : ptrLoan ∈ mutBorrowsInAbsEntry e := (mem_mutBorrowsInAbsEntry_iff ptrLoan e).mpr hce
          have hvpos : ∀ (v : SymVal), v.containsBorrowMut ptrLoan = true → 1 ≤ v.countBorrowMut ptrLoan := by
            intro v hv; induction v using SymVal.ind with
            | borrowMut ℓ₂ _ ih =>
              rw [SymVal.countBorrowMut.eq_def]; simp only [SymVal.containsBorrowMut, Bool.or_eq_true, beq_iff_eq] at hv
              rcases hv with rfl | h'
              · simp
              · exact Nat.le_trans (ih h') (Nat.le_add_left _ _)
            | loanShr _ _ ih | box _ ih =>
              rw [SymVal.countBorrowMut.eq_def]
              exact ih (by simpa [SymVal.containsBorrowMut] using hv)
            | tuple _ ih | variant _ _ _ _ ih | array _ _ ih | slice _ _ ih =>
              rw [SymVal.countBorrowMut.eq_def]
              simp only [SymVal.containsBorrowMut, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hv
              obtain ⟨f, hf, hcf⟩ := hv
              exact Nat.le_trans (ih f hf hcf)
                (ProjCoverageWF.cntLe_sum_of_mem (f := fun p : { x // x ∈ _ } => p.1.countBorrowMut ptrLoan) (List.mem_attach _ ⟨f, hf⟩))
            | _ => simp [SymVal.containsBorrowMut] at hv
          cases e with
          | borrowMut ℓ' v =>
            simp only [mutBorrowsInAbsEntry, List.mem_cons] at hm
            simp only [AbsProjEntry.countBorrowMut]
            rcases hm with rfl | hv
            · simp
            · have := hvpos v ((mem_mutBorrowsInVal_iff ptrLoan v).mp hv); omega
          | loanShr _ v =>
            simp only [mutBorrowsInAbsEntry] at hm
            exact hvpos v ((mem_mutBorrowsInVal_iff ptrLoan v).mp hm)
          | _ => simp [mutBorrowsInAbsEntry] at hm
        have hpos : 1 ≤ A.countBorrowMut ptrLoan := by
          have hmem_le := ProjCoverageWF.cntLe_sum_of_mem (f := fun e : AbsProjEntry => e.countBorrowMut ptrLoan) he
          change 1 ≤ (A.entries.map fun e : AbsProjEntry => e.countBorrowMut ptrLoan).sum
          omega
        have hle := ProjCoverageWF.cntLe_sum_of_mem (f := fun A : RegionAbs => A.countBorrowMut ptrLoan) hA
        change 1 ≤ (Ω_end.abs.map fun A : RegionAbs => A.countBorrowMut ptrLoan).sum
        omega
      exact hat1.2.2.2.2.2.2.1 ⟨hloc1, habs1⟩
  exact
    { retUnit := ⟨v_ret, hget0,
        (hwf.partialWF.localsWF 0 (.live v_ret) hget0).noResBorrow (v_ret.isOwnedReturned_props hown).2.2.1,
        hret_cases, hown, hnl, hnb⟩
      targetBot := hfin.targetBot
      otherLocalsClean := fun x s h0 h1 hx => by
        cases hs : s with
        | dead _ => trivial
        | live v =>
          rw [hs] at hx
          exact ⟨(henv.1 x v h0 hx).1, (henv.1 x v h0 hx).2.1, (henv.1 x v h0 hx).2.2,
                 (hbor.1 x v h0 h1 hx).1, (hbor.1 x v h0 h1 hx).2⟩
      anonsClean := fun u v hu =>
        ⟨(henv.2 u v hu).1, (henv.2 u v hu).2.1, (henv.2 u v hu).2.2,
         (hbor.2 u v hu).1, (hbor.2 u v hu).2⟩
      innerLoansEnded := hfin.innerLoansEnded
      noPendingAbs := hfin.noPendingAbs
      ptrLoanNotLoanMut := hnotLoanMut
      ptrLoanNotLoanShr := hnotLoanShr
      ptrLoanBorrowCount1 := hcnt1
      noOtherMutBorLoc := fun x v hne hx =>
        hat1.2.2.1 1 x (.borrowMut ptrLoan (.bot ty)) v hne.symm hfin.targetBot hx hptr_in_1
      noOtherMutBorAnon := fun u v hu =>
        hat1.2.2.2.2.1 1 u (.borrowMut ptrLoan (.bot ty)) v hfin.targetBot hu hptr_in_1
      noOtherMutBorAbs := hno_abs }

theorem StateWF.of_checkFinalSymDropGlue? {krate : Crate} {opaqueAdts : List TypeDeclId}
    {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal} {Ω_end : SymState}
    (hwf : StateWF krate opaqueAdts { mutLoans := [ptrLoan] } Ω_end)
    (h : checkFinalSymDropGlue? ty ptrLoan v_init Ω_end = true) :
    FinalSymDropGlueFacts krate ty ptrLoan v_init Ω_end :=
  hwf.finalSymDropGlue (checkFinalSymDropGlue?_sound h)

end FinalSymDropGlueWF

/-! ## Section 4: Kernel-Checked Sanity Canaries -/

section SanityCanaries

private def finCanCrate : Crate :=
  { crateName := "final_wf_canary", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private def finCanFdU64 : FunDecl :=
  let u64 := MiniRust.LLBC.Reg.Ty.Scalar (.Integer (.Unsigned .U64))
  { id := 0, itemMeta := { name := "id_u64", shortName := "id_u64" },
    generics := {}, signature := { inputs := [u64], output := u64 },
    body := some { argCount := 1, locals := [{ index := 0, ty := u64 }, { index := 1, ty := u64 }],
                   body := { statements := [.Return] } } }

private def finCanBoolProp : Bool :=
  let u64 := SymTy.scalar (.Integer (.Unsigned .U64))
  let Ω_pre : SymState := (SymState.empty.setLocal 0 (.live (.int (.Unsigned .U64) 42))).setLocal 1 (.live (.bot u64))
  match mkInitSymResult? finCanCrate finCanFdU64 64 with
  | some initRes =>
    (Checker.prepFinalSymDag? finCanCrate [] initRes Ω_pre 64).isSome && initRes.info.outlivesDagOrder.isEmpty
  | none => false

private theorem finCanBoolProp_eq : finCanBoolProp = true := by cbv

/-- Canary 1: `StateWF.prepFinalSymDag?` preserves `StateWF` through `Reorg` + `StateRel` + `FinalSymDag` on `u64 -> u64`. -/
private example :
    ∃ initRes prepRes,
      mkInitSymResult? finCanCrate finCanFdU64 64 = some initRes ∧
      Checker.prepFinalSymDag? finCanCrate [] initRes
        ((SymState.empty.setLocal 0 (.live (.int (.Unsigned .U64) 42))).setLocal 1 (.live (.bot (.scalar (.Integer (.Unsigned .U64)))))) 64 =
        some prepRes ∧
      StateWF finCanCrate [] (ExtSigEnv.ofInitEntries initRes.info initRes.extEntries initRes.extEntriesPipe) prepRes.finalState ∧
      ValWF finCanCrate false prepRes.contract.retVal false := by
  have hcbv := finCanBoolProp_eq
  dsimp only [finCanBoolProp] at hcbv
  have hinit_some : ∃ initRes, mkInitSymResult? finCanCrate finCanFdU64 64 = some initRes := by
    cases h : mkInitSymResult? finCanCrate finCanFdU64 64 with
    | none => simp [h] at hcbv
    | some r => exact ⟨r, rfl⟩
  obtain ⟨initRes, hinit⟩ := hinit_some
  rw [hinit] at hcbv
  let u64 := SymTy.scalar (.Integer (.Unsigned .U64))
  let Ω_pre : SymState := (SymState.empty.setLocal 0 (.live (.int (.Unsigned .U64) 42))).setLocal 1 (.live (.bot u64))
  have hprep_some : ∃ prepRes, Checker.prepFinalSymDag? finCanCrate [] initRes Ω_pre 64 = some prepRes := by
    dsimp only [Ω_pre, u64]
    cases h : Checker.prepFinalSymDag? finCanCrate [] initRes
        ((SymState.empty.setLocal 0 (.live (.int (.Unsigned .U64) 42))).setLocal 1 (.live (.bot (.scalar (.Integer (.Unsigned .U64)))))) 64 with
    | none => simp [h] at hcbv
    | some p => exact ⟨p, rfl⟩
  obtain ⟨prepRes, hprep⟩ := hprep_some
  simp only [Bool.and_eq_true] at hcbv
  have hext0 : ExtSigEnv.ofInitEntries initRes.info initRes.extEntries initRes.extEntriesPipe = {} := by
    simp [ExtSigEnv.ofInitEntries, List.isEmpty_iff.mp hcbv.2]
  have hloc_cases : ∀ x v, Ω_pre.getLocal? x = some (.live v) →
      v = .bot u64 ∨ v = .int (.Unsigned .U64) 42 := fun x v hx => by
    simp only [Ω_pre, SymState.getLocal?, SymState.setLocal, Std.ExtTreeMap.getElem?_insert,
      SymState.empty, Std.ExtTreeMap.getElem?_empty] at hx
    split at hx
    · cases hx; exact .inl rfl
    · split at hx
      · cases hx; exact .inr rfl
      · cases hx
  have hpart : PartialStateWF finCanCrate Ω_pre :=
    { localsWF := fun x s hx => by
        simp only [Ω_pre, SymState.getLocal?, SymState.setLocal, Std.ExtTreeMap.getElem?_insert,
          SymState.empty, Std.ExtTreeMap.getElem?_empty] at hx
        split at hx
        · cases hx; exact ValWF.bot _
        · split at hx
          · cases hx; simp [SlotWF]
          · cases hx
      anonsWF := fun _ _ h => by simp [Ω_pre, SymState.getAnon?, SymState.setLocal, SymState.empty] at h
      absWF := fun _ h => by simp [Ω_pre, SymState.setLocal, SymState.empty] at h
      allUniqueAbs := by simp [Ω_pre, SymState.AllUniqueAbs, SymState.setLocal, SymState.empty]
      parentsWF := SymState.ParentsWF.of_all_nil fun _ h => by simp [Ω_pre, SymState.setLocal, SymState.empty] at h
      noMixedLoans := fun ℓ h => by
        rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, _⟩ | hst | ⟨A, hA, _⟩
        · rcases hloc_cases x v hx with rfl | rfl <;> simp [SymVal.containsLoanShr] at hv
        · simp [Ω_pre, SymState.getAnon?, SymState.setLocal, SymState.empty] at hu
        · simp [Ω_pre, SymState.getStaticLoan?, SymState.setLocal, SymState.empty] at hst
        · simp [Ω_pre, SymState.setLocal, SymState.empty] at hA
      staticLoansWF := fun _ _ h => by simp [Ω_pre, SymState.getStaticLoan?, SymState.setLocal, SymState.empty] at h
      uniqueSym := by
        have : Ω_pre.allValSyms = [] := by cbv
        rw [SymState.UniqueSym, this]; exact .nil
      uniqueLoanDefs := by
        have : Ω_pre.allLoanDefs = [] := by cbv
        rw [SymState.UniqueLoanDefs, this]; exact .nil
      uniqueBorrowMut := (SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω_pre).mpr (by
        have : Ω_pre.allMutBorrows = [] := by cbv
        rw [this]; exact .nil) }
  have hcnt : CountingWF {} Ω_pre :=
    { shrBacked :=
        { extShrNodup := .nil, extShrDisjMut := fun _ h => (by cases h), extShrDisjShr := fun _ h => (by cases h)
          extShrInNonEndAbs := fun _ h => (by cases h), extShrNotOutside := fun _ h => (by cases h)
          backed := fun ℓ hb => by
            rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, _⟩ | ⟨A, hA, _⟩
            · rcases hloc_cases x v hx with rfl | rfl <;> simp [SymVal.containsBorrowShrRes] at hv
            · simp [Ω_pre, SymState.getAnon?, SymState.setLocal, SymState.empty] at hu
            · simp [Ω_pre, SymState.setLocal, SymState.empty] at hA }
      mutCons :=
        { extNodup := .nil, extDisjMut := fun _ h => (by cases h), extDisjShr := fun _ h => (by cases h)
          countEq := fun ℓ => by
            have h1 : Ω_pre.allMutBorrows = [] := by cbv
            have h2 : Ω_pre.allMutLoans = [] := by cbv
            simp [mutBorrowCount, mutLoanCount, h1, h2]
          loanCountLe := fun ℓ => by
            have h2 : Ω_pre.allMutLoans = [] := by cbv
            simp [mutLoanCount, h2] }
      projCov :=
        { maskWF := fun _ hA => (by simp [Ω_pre, SymState.setLocal, SymState.empty] at hA)
          extProjNodup := .nil, extProjNoErased := fun _ h => (by cases h)
          extProjDisjLoan := fun _ h => (by cases h), extProjInNonEndAbs := fun _ h => (by cases h)
          conservation := fun σ ρ _ => by
            have h1 : (Ω_pre.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum = 0 :=
              cntList_sum_eq_zero_of_all fun p hp => by
                have hget := (Ω_pre.getLocal?_eq_some_iff_mem_toList p.1 p.2).mpr hp
                cases hs : p.2 with
                | dead _ => rfl
                | live v => rcases hloc_cases p.1 v (hs ▸ hget) with rfl | rfl <;> simp [LocalSlot.countSymBRegion, SymVal.countSymBRegion]
            rw [projBorrowRegionCount, projLoanRegionCount, h1]
            simp [Ω_pre, SymState.setLocal, SymState.empty, cntExtTreeMap_empty_toList] }
      extMutShrDisj := fun _ h => (by cases h) }
  have hfin := StateWF.prepFinalSymDag? (ext := ExtSigEnv.ofInitEntries initRes.info initRes.extEntries initRes.extEntriesPipe)
    ⟨hpart, hext0 ▸ hcnt⟩ hprep
  exact ⟨initRes, prepRes, hinit, by simpa [Ω_pre, u64] using hprep, hfin.2.2.1, hfin.2.2.2⟩

/-- Canary 2: `StateWF.of_checkFinalSymDropGlue?` on canonical `drop_glue` exit state (`u64`, `ptrLoan = 1`). -/
private example :
    let u64 := SymTy.scalar (.Integer (.Unsigned .U64))
    let v_init : SymVal := .sym 1 u64
    let Ω_end : SymState :=
      (SymState.empty.setLocal 0 (.live (.tuple []))).setLocal 1 (.live (.borrowMut 1 (.bot u64)))
    FinalSymDropGlueFacts finCanCrate u64 1 v_init Ω_end := by
  intro u64 v_init Ω_end
  have hloc_cases : ∀ x v, Ω_end.getLocal? x = some (.live v) →
      v = .borrowMut 1 (.bot u64) ∨ v = .tuple [] := fun x v hx => by
    simp only [Ω_end, SymState.getLocal?, SymState.setLocal, Std.ExtTreeMap.getElem?_insert,
      SymState.empty, Std.ExtTreeMap.getElem?_empty] at hx
    split at hx
    · cases hx; exact .inl rfl
    · split at hx
      · cases hx; exact .inr rfl
      · cases hx
  have hpart : PartialStateWF finCanCrate Ω_end :=
    { localsWF := fun x s hx => by
        simp only [Ω_end, SymState.getLocal?, SymState.setLocal, Std.ExtTreeMap.getElem?_insert,
          SymState.empty, Std.ExtTreeMap.getElem?_empty] at hx
        split at hx
        · cases hx; exact (ValWF.borrowMut_iff 1 (.bot u64)).mpr (ValWF.bot u64)
        · split at hx
          · cases hx; simp [SlotWF]
          · cases hx
      anonsWF := fun _ _ h => by simp [Ω_end, SymState.getAnon?, SymState.setLocal, SymState.empty] at h
      absWF := fun _ h => by simp [Ω_end, SymState.setLocal, SymState.empty] at h
      allUniqueAbs := by simp [Ω_end, SymState.AllUniqueAbs, SymState.setLocal, SymState.empty]
      parentsWF := SymState.ParentsWF.of_all_nil fun _ h => by simp [Ω_end, SymState.setLocal, SymState.empty] at h
      noMixedLoans := fun ℓ h => by
        rcases h with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, _⟩ | hst | ⟨A, hA, _⟩
        · rcases hloc_cases x v hx with rfl | rfl <;> simp [SymVal.containsLoanShr] at hv
        · simp [Ω_end, SymState.getAnon?, SymState.setLocal, SymState.empty] at hu
        · simp [Ω_end, SymState.getStaticLoan?, SymState.setLocal, SymState.empty] at hst
        · simp [Ω_end, SymState.setLocal, SymState.empty] at hA
      staticLoansWF := fun _ _ h => by simp [Ω_end, SymState.getStaticLoan?, SymState.setLocal, SymState.empty] at h
      uniqueSym := by
        have : Ω_end.allValSyms = [] := by cbv
        rw [SymState.UniqueSym, this]; exact .nil
      uniqueLoanDefs := by
        have : Ω_end.allLoanDefs = [] := by cbv
        rw [SymState.UniqueLoanDefs, this]; exact .nil
      uniqueBorrowMut := (SymState.uniqueBorrowMut_iff_nodup_allMutBorrows Ω_end).mpr (by
        have : Ω_end.allMutBorrows = [1] := by cbv
        rw [this]; simp) }
  have hcnt : CountingWF { mutLoans := [1] } Ω_end :=
    { shrBacked :=
        { extShrNodup := .nil, extShrDisjMut := fun _ h => (by cases h), extShrDisjShr := fun _ h => (by cases h)
          extShrInNonEndAbs := fun _ h => (by cases h), extShrNotOutside := fun _ h => (by cases h)
          backed := fun ℓ hb => by
            rcases hb with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, _⟩ | ⟨A, hA, _⟩
            · rcases hloc_cases x v hx with rfl | rfl <;> simp [SymVal.containsBorrowShrRes] at hv
            · simp [Ω_end, SymState.getAnon?, SymState.setLocal, SymState.empty] at hu
            · simp [Ω_end, SymState.setLocal, SymState.empty] at hA }
      mutCons :=
        { extNodup := by simp
          extDisjMut := fun ℓ _ hm => by
            rcases hm with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, _⟩ | ⟨A, hA, _⟩
            · rcases hloc_cases x v hx with rfl | rfl <;> simp [SymVal.containsLoanMut] at hv
            · simp [Ω_end, SymState.getAnon?, SymState.setLocal, SymState.empty] at hu
            · simp [Ω_end, SymState.setLocal, SymState.empty] at hA
          extDisjShr := fun ℓ _ hs => by
            rcases hs with ⟨x, v, hx, hv⟩ | ⟨u, v, hu, _⟩ | hst | ⟨A, hA, _⟩
            · rcases hloc_cases x v hx with rfl | rfl <;> simp [SymVal.containsLoanShr] at hv
            · simp [Ω_end, SymState.getAnon?, SymState.setLocal, SymState.empty] at hu
            · simp [Ω_end, SymState.getStaticLoan?, SymState.setLocal, SymState.empty] at hst
            · simp [Ω_end, SymState.setLocal, SymState.empty] at hA
          countEq := fun ℓ => by
            have h1 : Ω_end.allMutBorrows = [1] := by cbv
            have h2 : Ω_end.allMutLoans = [] := by cbv
            simp [mutBorrowCount, mutLoanCount, h1, h2]
          loanCountLe := fun ℓ => by
            have h2 : Ω_end.allMutLoans = [] := by cbv
            simp only [mutLoanCount, h2, List.count_nil, Nat.zero_add]
            exact (nodup_iff_count_le_one [1]).mp (by simp) ℓ }
      projCov :=
        { maskWF := fun _ hA => (by simp [Ω_end, SymState.setLocal, SymState.empty] at hA)
          extProjNodup := .nil, extProjNoErased := fun _ h => (by cases h)
          extProjDisjLoan := fun _ h => (by cases h), extProjInNonEndAbs := fun _ h => (by cases h)
          conservation := fun σ ρ _ => by
            have h1 : (Ω_end.locals.toList.map fun p => p.2.countSymBRegion σ ρ).sum = 0 :=
              cntList_sum_eq_zero_of_all fun p hp => by
                have hget := (Ω_end.getLocal?_eq_some_iff_mem_toList p.1 p.2).mpr hp
                cases hs : p.2 with
                | dead _ => rfl
                | live v => rcases hloc_cases p.1 v (hs ▸ hget) with rfl | rfl <;> simp [LocalSlot.countSymBRegion, SymVal.countSymBRegion]
            rw [projBorrowRegionCount, projLoanRegionCount, h1]
            simp [Ω_end, SymState.setLocal, SymState.empty, cntExtTreeMap_empty_toList] }
      extMutShrDisj := fun _ _ h => by cases h }
  exact StateWF.of_checkFinalSymDropGlue? (opaqueAdts := []) ⟨hpart, hcnt⟩ (by dsimp only [u64, v_init, Ω_end]; cbv)

end SanityCanaries

end Aeneas.Sym
