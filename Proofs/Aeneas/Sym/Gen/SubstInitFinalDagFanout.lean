import Proofs.Aeneas.Sym.Gen.SubstCoreFanout
import Proofs.Aeneas.Sym.DagAndSig

/-!
# Generic `InitSymDag` / `FinalSymDag` Fan-Out Lowering & `combineTupleBackTy` (`Aeneas.Sym.Gen.SubstInitFinalDagFanout`)

Implements `M32` (`AENEAS_LLBC_PORT_PLAN.md` `§5.4` items 1 & 2, `§7.2`, `[AU-3]`) over
`Proofs.Aeneas.Sym.Gen.SubstCoreFanout` (`M28`) and `Proofs.Aeneas.Sym.DagAndSig` (`M20`):

1. **Section 1 — `combineTupleBackTy`, Leaf-Tuple Reconstruction, & 0-`HiTy` `.symProj` Link Algebra (`[AU-3]`)**:
   - `combineTupleBackTy`, exact agreement `combineTupleBackTy_eq_giveBackSlotTy?`,
     `ValidTyArgFlat.combineTupleBackTy_singleton_isSome_iff`, and
     `ValidTyArgFlat.isZeroHiTyLinkShape_iff_forall_combineTupleBackTy_none`.
   - `FlatRegionLinkPair`, `mutLeafSlotTys`, `reconstructFlatBackVal?`, and 0-`HiTy` `.symProj` link helpers.
2. **Section 2 — `GenSubst.substSymTy` Commutation & `ValidTyArgFlat` Shape Lemmas**:
   - `@[simp]` rewriting for `GenSubst.substSymTy`, plus `ValidTyArgFlat` preservation of
     `flatMut`, `nestedMutShapeOk`, `dagNoSelfNestedMut`, and `noRefInRef`.
3. **Section 3 — Function Entry (`InitSymDag`) Multi- & Repeated-Lifetime Fan-Out Lowering**:
   - `InitExternDag` & `ProjOutputDag` synthesis on `ValidTyArgFlat` and `&'ρ' mut τ_T`,
     `InitSymFanoutBridge` & `mkInitSymFanoutBridge` relating concrete `mkInitSymResult?`
     (`canEnd = false`) and `substGSymState ... Ω₀_gen` (recording per-region `[ρ]`
     `.projLoans`/`.projBorrows`/`.symProj` leaf entries and `(pipe_{ρ_leaf}, main_{ρ_leaf})`
     alongside `main_'0`).
4. **Section 4 — Function Exit (`FinalSymDag`) Multi- & Repeated-Lifetime Fan-Out Lowering**:
   - `RetProjDag` lowering under `ValidTySubstMulti` (`RetProjDag.plain`, `RetProjDag.symProj`,
     `RetProjDag.refMutNestedSym`, and cross-disjointness / `dagAppendDedupLoanShr`),
     `InternalLink` lowering (`lowerGenInternalLinks`) preserving `mutBeforeSymProjDag`,
     `combineTupleBackTy` / 0-`HiTy` `.symProj` slots, and `dagRetEntriesDisjLinks`, plus
     `checkSubstGFinalSymDag?` & `checkSubstGFinalSymDag?_sound`.
5. **Section 5 — Kernel-Checked `private example` Canaries (`by cbv`, NO `#check`!)**.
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

/-! ## Internal List Helpers -/

section Helpers

private theorem map_attach_eq_m32 {α β : Type} (xs : List α) (g : α → β) :
    xs.attach.map (fun x => g x.val) = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]
    exact congrArg (g x :: ·) ih

private theorem filterMap_attach_eq_m32 {α β : Type} (xs : List α) (g : α → Option β) :
    xs.attach.filterMap (fun x => g x.val) = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.filterMap_cons, List.filterMap_map]
    cases hgx : g x with
    | none => simp [hgx, ih, Function.comp_def]
    | some v => simp [hgx, ih, Function.comp_def]

private theorem all_attach_eq_m32 {α : Type} (xs : List α) (p : α → Bool) :
    xs.attach.all (fun x => p x.val) = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.all_cons, List.all_cons, List.all_map]
    exact congrArg (p x && ·) ih

private theorem mem_if_singleton_m32 {α : Type} {c : Bool} {x y : α}
    (h : y ∈ (if c then [x] else [])) : y = x := by
  split at h
  · simp only [List.mem_singleton] at h; exact h
  · cases h

private theorem getElem?_map_range_m32 {α : Type} (n : Nat) (f : Nat → α) (id : Nat) :
    ((List.range n).map f)[id]? = if id < n then some (f id) else none := by
  by_cases h : id < n
  · simp [h]
  · simp [h]

end Helpers

/-! ## Section 1: `combineTupleBackTy` & 0-`HiTy` `.symProj` Link Algebra (`[AU-3]`) -/

section CombineTupleBackTy

/-- Combined erased give-back carrier `SymTy` for all mutable reference leaves of `τ`
    whose region lies in `R`. Matches `SymTy.giveBackSlotTy? R τ` on single-region `[ρ]`
    and multi-region masks, combining repeated-lifetime tuple leaves (e.g. `(&'2 mut U, &'2 mut V)`
    at `[r2]` ↦ `some (U, V)`) and returning `none` for 0-`HiTy` shapes (`isZeroHiTyLinkShape τ`). -/
def combineTupleBackTy (R : List RegionVar) : SymTy → Option SymTy
  | .ref ρ inner .Mut =>
    if R.contains ρ then some inner.eraseSlotTy else combineTupleBackTy R inner
  | .box inner | .pattern inner _ => combineTupleBackTy R inner
  | .array elem len => (combineTupleBackTy R elem).map (fun t => .array t len)
  | .slice elem => (combineTupleBackTy R elem).map .slice
  | .tuple elems =>
    combineTupleBackTys (elems.attach.filterMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he
      combineTupleBackTy R e)
  | .adt id rs ts cs trs =>
    let ts' := ts.attach.filterMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf ts := list_mem_sizeOf_lt he
      combineTupleBackTy R e
    if rs.any (R.contains ·) || !ts'.isEmpty then
      some (.adt id (rs.map fun _ => .erased)
        (ts.attach.map fun ⟨e, _⟩ => e.eraseSlotTy)
        cs
        (trs.attach.map fun ⟨r, _⟩ => r.eraseSlotRegions))
    else
      none
  | _ => none
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega

/-- Exact agreement between `combineTupleBackTy R τ` and `SymTy.giveBackSlotTy? R τ`. -/
theorem combineTupleBackTy_eq_giveBackSlotTy? (R : List RegionVar) (τ : SymTy) :
    combineTupleBackTy R τ = τ.giveBackSlotTy? R := by
  cases hτ : τ with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ =>
    rw [combineTupleBackTy.eq_def, SymTy.giveBackSlotTy?.eq_def]
  | ref ρ inner kind =>
    cases kind with
    | Shared => rw [combineTupleBackTy.eq_def, SymTy.giveBackSlotTy?.eq_def]
    | Mut =>
      rw [combineTupleBackTy.eq_def, SymTy.giveBackSlotTy?.eq_def]
      dsimp only
      split
      · rfl
      · exact combineTupleBackTy_eq_giveBackSlotTy? R inner
  | box inner | pattern inner _ =>
    rw [combineTupleBackTy.eq_def, SymTy.giveBackSlotTy?.eq_def]
    exact combineTupleBackTy_eq_giveBackSlotTy? R inner
  | array elem len =>
    rw [combineTupleBackTy.eq_def, SymTy.giveBackSlotTy?.eq_def]
    dsimp only; rw [combineTupleBackTy_eq_giveBackSlotTy? R elem]
  | slice elem =>
    rw [combineTupleBackTy.eq_def, SymTy.giveBackSlotTy?.eq_def]
    dsimp only; rw [combineTupleBackTy_eq_giveBackSlotTy? R elem]
  | tuple elems =>
    rw [combineTupleBackTy.eq_def, SymTy.giveBackSlotTy?.eq_def]
    dsimp only; congr 1
    rw [filterMap_attach_eq_m32, filterMap_attach_eq_m32]
    have hmem : ∀ e ∈ elems, sizeOf e < sizeOf (SymTy.tuple elems) →
        combineTupleBackTy R e = e.giveBackSlotTy? R :=
      fun e _ _ => combineTupleBackTy_eq_giveBackSlotTy? R e
    clear hτ
    induction elems with
    | nil => rfl
    | cons e es ih =>
      simp only [List.filterMap_cons]
      have he := hmem e (.head _) (by simp [SymTy.tuple.sizeOf_spec]; omega)
      rw [he]
      have ih' := ih (fun u hu hsz => hmem u (.tail _ hu) (by
        simp [SymTy.tuple.sizeOf_spec] at hsz ⊢; omega))
      cases SymTy.giveBackSlotTy? R e <;> simp [ih']
  | adt id rs ts cs trs =>
    rw [combineTupleBackTy.eq_def, SymTy.giveBackSlotTy?.eq_def]
    dsimp only
    have hfm : (ts.attach.filterMap fun ⟨e, he⟩ => combineTupleBackTy R e) =
        (ts.attach.filterMap fun ⟨e, he⟩ => e.giveBackSlotTy? R) := by
      rw [filterMap_attach_eq_m32, filterMap_attach_eq_m32]
      have hts : ∀ t ∈ ts, sizeOf t < sizeOf (SymTy.adt id rs ts cs trs) →
          combineTupleBackTy R t = t.giveBackSlotTy? R :=
        fun t _ _ => combineTupleBackTy_eq_giveBackSlotTy? R t
      clear hτ
      induction ts with
      | nil => rfl
      | cons t ts' ih =>
        simp only [List.filterMap_cons]
        have ht := hts t (.head _) (by simp [SymTy.adt.sizeOf_spec]; omega)
        rw [ht]
        have iht := ih (fun u hu hsz => hts u (.tail _ hu) (by
          simp [SymTy.adt.sizeOf_spec] at hsz ⊢; omega))
        cases SymTy.giveBackSlotTy? R t <;> simp [iht]
    rw [hfm]
termination_by sizeOf τ
decreasing_by
  all_goals simp_wf
  all_goals try subst hτ
  all_goals try (simp only [SymTy.tuple.sizeOf_spec, SymTy.adt.sizeOf_spec] at *; omega)
  all_goals try omega

@[simp] theorem combineTupleBackTys_nil : combineTupleBackTys [] = none := rfl
@[simp] theorem combineTupleBackTys_singleton (t : SymTy) : combineTupleBackTys [t] = some t := rfl

theorem combineTupleBackTys_isSome_iff (ts : List SymTy) :
    (combineTupleBackTys ts).isSome = true ↔ ts ≠ [] := by
  cases ts with
  | nil => simp [combineTupleBackTys]
  | cons x xs => cases xs <;> simp [combineTupleBackTys]

theorem combineTupleBackTys_eq_none_iff (ts : List SymTy) :
    combineTupleBackTys ts = none ↔ ts = [] := by
  cases ts with
  | nil => simp [combineTupleBackTys]
  | cons x xs => cases xs <;> simp [combineTupleBackTys]

private theorem filterMap_ne_nil_iff_m32 {α β : Type} (xs : List α) (f : α → Option β) :
    xs.filterMap f ≠ [] ↔ ∃ x ∈ xs, (f x).isSome = true := by
  constructor
  · intro hne
    cases hfm : xs.filterMap f with
    | nil => exact absurd hfm hne
    | cons y _ =>
      have hy : y ∈ xs.filterMap f := by rw [hfm]; exact .head _
      obtain ⟨x, hx, hfx⟩ := List.mem_filterMap.mp hy
      exact ⟨x, hx, by simp [hfx]⟩
  · rintro ⟨x, hx, hfx⟩ heq
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hfx
    have hym : y ∈ xs.filterMap f := List.mem_filterMap.mpr ⟨x, hx, hy⟩
    rw [heq] at hym; cases hym

theorem combineTupleBackTy_eq_none_of_noRegions_noBorrows (R : List RegionVar) {τ : SymTy}
    (hno : τ.hasNoRegions = true) (hnb : τ.hasBorrows = false) :
    combineTupleBackTy R τ = none := by
  rw [SymTy.hasNoRegions_iff_allRegions_nil] at hno
  cases hτ : τ with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ =>
    rw [combineTupleBackTy.eq_def]
  | ref _ _ _ => subst hτ; simp [SymTy.hasBorrows] at hnb
  | box inner =>
    subst hτ
    have h1 : inner.hasNoRegions = true := (SymTy.hasNoRegions_iff_allRegions_nil _).mpr
      (by simpa [SymTy.allRegions] using hno)
    have h2 : inner.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
    rw [combineTupleBackTy.eq_def]; exact combineTupleBackTy_eq_none_of_noRegions_noBorrows R h1 h2
  | pattern inner _ =>
    subst hτ
    have h1 : inner.hasNoRegions = true := (SymTy.hasNoRegions_iff_allRegions_nil _).mpr
      (by simpa [SymTy.allRegions] using hno)
    have h2 : inner.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
    rw [combineTupleBackTy.eq_def]; exact combineTupleBackTy_eq_none_of_noRegions_noBorrows R h1 h2
  | array elem _ =>
    subst hτ
    have h1 : elem.hasNoRegions = true := (SymTy.hasNoRegions_iff_allRegions_nil _).mpr
      (by simpa [SymTy.allRegions] using hno)
    have h2 : elem.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
    rw [combineTupleBackTy.eq_def]; dsimp only
    rw [combineTupleBackTy_eq_none_of_noRegions_noBorrows R h1 h2]; rfl
  | slice elem =>
    subst hτ
    have h1 : elem.hasNoRegions = true := (SymTy.hasNoRegions_iff_allRegions_nil _).mpr
      (by simpa [SymTy.allRegions] using hno)
    have h2 : elem.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
    rw [combineTupleBackTy.eq_def]; dsimp only
    rw [combineTupleBackTy_eq_none_of_noRegions_noBorrows R h1 h2]; rfl
  | tuple elems =>
    subst hτ
    simp only [SymTy.allRegions, List.flatMap_eq_nil_iff, List.mem_attach, true_implies] at hno
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb
    rw [combineTupleBackTy.eq_def]; dsimp only; rw [filterMap_attach_eq_m32]
    have hem : elems.filterMap (combineTupleBackTy R) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e he
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact combineTupleBackTy_eq_none_of_noRegions_noBorrows R
        ((SymTy.hasNoRegions_iff_allRegions_nil _).mpr (hno ⟨e, he⟩)) (hnb ⟨e, he⟩)
    rw [hem]; rfl
  | adt id rs ts cs trs =>
    subst hτ
    simp only [SymTy.allRegions, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
      List.mem_attach, true_implies] at hno
    simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, List.any_eq_false, List.mem_attach,
      true_implies, Bool.not_eq_true] at hnb
    rcases hno with ⟨⟨rfl, hts⟩, _⟩
    rw [combineTupleBackTy.eq_def]; dsimp only
    have hem : (ts.attach.filterMap fun ⟨e, _⟩ => combineTupleBackTy R e) = [] := by
      rw [filterMap_attach_eq_m32, List.filterMap_eq_nil_iff]
      intro t ht
      have : sizeOf t < sizeOf (SymTy.adt id [] ts cs trs) := SymTy.mem_adt_types_sizeOf_lt ht
      exact combineTupleBackTy_eq_none_of_noRegions_noBorrows R
        ((SymTy.hasNoRegions_iff_allRegions_nil _).mpr (hts ⟨t, ht⟩)) (hnb.1.2 ⟨t, ht⟩)
    rw [hem]; rfl
termination_by sizeOf τ

theorem ValidTyArgFlat.combineTupleBackTy_singleton_isSome_iff {krate : Crate}
    {opaqueAdts : List TypeDeclId} {τ : SymTy}
    (hv : ValidTyArgFlat krate opaqueAdts τ) (ρ : RegionVar) :
    (combineTupleBackTy [ρ] τ).isSome = true ↔ ρ ∈ mutRegionsOf τ := by
  induction hv with
  | @plain τ₀ hno hnb =>
    rw [combineTupleBackTy_eq_none_of_noRegions_noBorrows [ρ] hno hnb]
    have hzero : isZeroHiTyLinkShape τ₀ = true := by
      simpa [isZeroHiTyLinkShape] using SymTy.hasBorrows_false_imp_hasMutBorrow_false τ₀ hnb
    rw [isZeroHiTyLinkShape_imp_mutRegionsOf_nil hzero]
    simp
  | @mutRef ρ' inner hne hno hnb =>
    rw [combineTupleBackTy.eq_def]; dsimp only
    have hbeq : (RefKind.Mut == RefKind.Mut) = true := rfl
    have hraw : inner.refRegionsRaw .Mut = [] :=
      SymTy.hasMutBorrow_false_imp_refRegionsRaw_nil inner
        (SymTy.hasBorrows_false_imp_hasMutBorrow_false inner hnb)
    have hmut : mutRegionsOf (.ref ρ' inner .Mut) = [ρ'] := by
      simp [mutRegionsOf, SymTy.refRegionsRaw, hbeq, hraw, hne, dedupRegions, dedupRegionsAux]
    rw [hmut, List.mem_singleton]
    by_cases heq : ρ' = ρ
    · subst heq; simp
    · have hcon : ([ρ].contains ρ') = false :=
        Bool.eq_false_iff.mpr fun hc => heq (List.mem_singleton.mp (List.contains_iff_mem.mp hc))
      rw [hcon]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [combineTupleBackTy_eq_none_of_noRegions_noBorrows [ρ] hno hnb]
      simpa using Ne.symm heq
  | @shrRef ρ' inner _ _ hnb =>
    rw [combineTupleBackTy.eq_def]
    have hzero : isZeroHiTyLinkShape (.ref ρ' inner .Shared) = true := by
      simpa [isZeroHiTyLinkShape, SymTy.hasMutBorrow] using
        SymTy.hasBorrows_false_imp_hasMutBorrow_false inner hnb
    rw [isZeroHiTyLinkShape_imp_mutRegionsOf_nil hzero]; simp
  | box _ ih =>
    rw [combineTupleBackTy.eq_def]
    simpa [mutRegionsOf, SymTy.refRegionsRaw] using ih
  | @tuple elems _ ih =>
    rw [combineTupleBackTy.eq_def]; dsimp only
    rw [filterMap_attach_eq_m32, combineTupleBackTys_isSome_iff, filterMap_ne_nil_iff_m32]
    constructor
    · rintro ⟨e, he, hs⟩
      have hmem : ρ ∈ mutRegionsOf e := (ih e he).mp hs
      simp only [mutRegionsOf, mem_dedupRegions_iff, List.mem_filter, SymTy.refRegionsRaw,
        List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hmem ⊢
      exact ⟨⟨e, he, hmem.1⟩, hmem.2⟩
    · intro hmem
      simp only [mutRegionsOf, mem_dedupRegions_iff, List.mem_filter, SymTy.refRegionsRaw,
        List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hmem
      obtain ⟨⟨e, he, hre⟩, hne⟩ := hmem
      have hme : ρ ∈ mutRegionsOf e := by
        simp only [mutRegionsOf, mem_dedupRegions_iff, List.mem_filter]; exact ⟨hre, hne⟩
      exact ⟨e, he, (ih e he).mpr hme⟩
  | @adt id ts cs trs fieldTys _ _ htrs _ _ _ ih_ts _ =>
    have h_isSome_ite : ∀ (xs : List SymTy) (a : SymTy),
        (if !xs.isEmpty then some a else none).isSome = true ↔ xs ≠ [] := by
      intro xs a; cases xs <;> simp
    rw [combineTupleBackTy.eq_def]; dsimp only
    have hany : ([].any ([ρ].contains ·)) = false := rfl
    rw [hany, Bool.false_or, filterMap_attach_eq_m32, h_isSome_ite, filterMap_ne_nil_iff_m32]
    constructor
    · rintro ⟨t, ht, hs⟩
      have hmem : ρ ∈ mutRegionsOf t := (ih_ts t ht).mp hs
      simp only [mutRegionsOf, mem_dedupRegions_iff, List.mem_filter, SymTy.refRegionsRaw,
        List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hmem ⊢
      exact ⟨Or.inl ⟨t, ht, hmem.1⟩, hmem.2⟩
    · intro hmem
      simp only [mutRegionsOf, mem_dedupRegions_iff, List.mem_filter, SymTy.refRegionsRaw,
        List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hmem
      rcases hmem with ⟨⟨t, ht, hrt⟩ | ⟨tr, htr, hrtr⟩, hne⟩
      · have hmt : ρ ∈ mutRegionsOf t := by
          simp only [mutRegionsOf, mem_dedupRegions_iff, List.mem_filter]; exact ⟨hrt, hne⟩
        exact ⟨t, ht, (ih_ts t ht).mpr hmt⟩
      · have hraw := SymTraitRef.hasMutBorrow_false_imp_refRegionsRaw_nil tr
          (SymTraitRef.hasBorrows_false_imp_hasMutBorrow_false tr (htrs tr htr).2)
        rw [hraw] at hrtr; cases hrtr

theorem ValidTyArgFlat.combineTupleBackTy_singleton_eq_none_iff {krate : Crate}
    {opaqueAdts : List TypeDeclId} {τ : SymTy}
    (hv : ValidTyArgFlat krate opaqueAdts τ) (ρ : RegionVar) :
    combineTupleBackTy [ρ] τ = none ↔ ρ ∉ mutRegionsOf τ := by
  constructor
  · intro h hm
    have hs := (hv.combineTupleBackTy_singleton_isSome_iff ρ).mpr hm
    rw [h] at hs; cases hs
  · intro h
    cases hc : combineTupleBackTy [ρ] τ with
    | none => rfl
    | some _ => exfalso; exact h ((hv.combineTupleBackTy_singleton_isSome_iff ρ).mp (by simp [hc]))

theorem ValidTyArgFlat.isZeroHiTyLinkShape_iff_forall_combineTupleBackTy_none {krate : Crate}
    {opaqueAdts : List TypeDeclId} {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) :
    isZeroHiTyLinkShape τ = true ↔ ∀ ρ, combineTupleBackTy [ρ] τ = none := by
  rw [hv.isZeroHiTyLinkShape_iff_mutRegionsOf_nil, List.eq_nil_iff_forall_not_mem]
  exact forall_congr' fun ρ => (hv.combineTupleBackTy_singleton_eq_none_iff ρ).symm

theorem ValidTyArgFlat.combineTupleBackTy_eq_none_of_isZeroHiTyLinkShape {krate : Crate}
    {opaqueAdts : List TypeDeclId} {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ)
    (hz : isZeroHiTyLinkShape τ = true) (R : List RegionVar) :
    combineTupleBackTy R τ = none := by
  induction hv with
  | plain hno hnb => exact combineTupleBackTy_eq_none_of_noRegions_noBorrows R hno hnb
  | mutRef => simp [isZeroHiTyLinkShape, SymTy.hasMutBorrow] at hz
  | shrRef => rw [combineTupleBackTy.eq_def]
  | box _ ih =>
    rw [combineTupleBackTy.eq_def]; exact ih (by simpa [isZeroHiTyLinkShape, SymTy.hasMutBorrow] using hz)
  | @tuple elems _ ih =>
    rw [combineTupleBackTy.eq_def]; dsimp only; rw [filterMap_attach_eq_m32]
    simp only [isZeroHiTyLinkShape, Bool.not_eq_true', SymTy.hasMutBorrow, List.any_eq_false,
      List.mem_attach, true_implies, Bool.not_eq_true] at hz
    have hem : elems.filterMap (combineTupleBackTy R) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro e he; exact ih e he (by simpa [isZeroHiTyLinkShape] using hz ⟨e, he⟩)
    rw [hem]; rfl
  | @adt id ts cs trs fieldTys _ _ htrs _ _ _ ih_ts _ =>
    rw [combineTupleBackTy.eq_def]; dsimp only
    rw [filterMap_attach_eq_m32]
    simp only [isZeroHiTyLinkShape, Bool.not_eq_true', SymTy.hasMutBorrow, Bool.or_eq_false_iff,
      List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hz
    have hem : ts.filterMap (combineTupleBackTy R) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro t ht; exact ih_ts t ht (by simpa [isZeroHiTyLinkShape] using hz.1 ⟨t, ht⟩)
    rw [hem]; rfl

/-! ### Leaf-Tuple Reconstructor & 0-`HiTy` `.symProj` Link Pairing -/

/-- Per-region projection link pairing for a `ValidTyArgFlat` type argument `τ` at region `ρ`.
    When `backSlot? = some slotTy`, `.symProj σ τ` carries a `1`-component `HiTy` give-back slot
    (combining any repeated-lifetime mutable leaves at `ρ`); when `backSlot? = none` (in particular
    when `isZeroHiTyLinkShape τ = true`), `.symProj σ τ` is a 0-`HiTy` symbolic projection link. -/
structure FlatRegionLinkPair where
  region     : RegionVar
  symId      : SymId
  ty         : SymTy
  backSlot?  : Option SymTy
  isZeroHiTy : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Construct the `FlatRegionLinkPair` for `(σ, τ)` at caller region `ρ`. -/
def mkFlatRegionLinkPair (σ : SymId) (τ : SymTy) (ρ : RegionVar) : FlatRegionLinkPair :=
  let slot? := combineTupleBackTy [ρ] τ
  { region := ρ, symId := σ, ty := τ, backSlot? := slot?, isZeroHiTy := slot?.isNone }

theorem mkFlatRegionLinkPair_slotTy (σ : SymId) (τ : SymTy) (ρ : RegionVar) :
    InternalLink.slotTy ρ (.symProj σ τ) = (mkFlatRegionLinkPair σ τ ρ).backSlot? := by
  simp [InternalLink.slotTy, mkFlatRegionLinkPair, combineTupleBackTy_eq_giveBackSlotTy?]

theorem mkFlatRegionLinkPair_zeroHiTy_iff {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) (σ : SymId) (ρ : RegionVar) :
    (mkFlatRegionLinkPair σ τ ρ).isZeroHiTy = true ↔ ρ ∉ mutRegionsOf τ := by
  simp [mkFlatRegionLinkPair, Option.isNone_iff_eq_none, hv.combineTupleBackTy_singleton_eq_none_iff]

/-- Pair of 0-`HiTy` abstraction entries `(pipeEntry, mainEntry)` emitted for `.symProj σ τ [ρ]`. -/
def symProjZeroHiTyEntries (σ : SymId) (τ : SymTy) (ρ : RegionVar) :
    AbsProjEntry × AbsProjEntry :=
  (.projBorrows σ τ [ρ], .projLoans σ τ [ρ])

theorem symProjZeroHiTyEntries_slot_none {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ)
    (hz : isZeroHiTyLinkShape τ = true) (σ : SymId) (ρ : RegionVar) :
    InternalLink.slotTy ρ (.symProj σ τ) = none := by
  rw [mkFlatRegionLinkPair_slotTy]
  simp [mkFlatRegionLinkPair, hv.combineTupleBackTy_eq_none_of_isZeroHiTyLinkShape hz [ρ]]

/-- Flat list of erased give-back slot types across mutable leaves of `τ` with `ρ ∈ R`. -/
def mutLeafSlotTys (R : List RegionVar) : SymTy → List SymTy
  | .ref ρ inner .Mut => if R.contains ρ then [inner.eraseSlotTy] else mutLeafSlotTys R inner
  | .box inner | .pattern inner _ | .array inner _ | .slice inner => mutLeafSlotTys R inner
  | .tuple elems =>
    elems.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he
      mutLeafSlotTys R e
  | .adt _ _ ts _ _ =>
    ts.attach.flatMap fun ⟨t, ht⟩ =>
      have : sizeOf t < sizeOf ts := list_mem_sizeOf_lt ht
      mutLeafSlotTys R t
  | _ => []
termination_by t => sizeOf t
decreasing_by all_goals simp_wf; all_goals try omega

/-- Combine give-back leaf `SymVal`s in lockstep with `combineTupleBackTys`. -/
def combineTupleBackVals : List SymVal → Option SymVal
  | [] => none
  | [v] => some v
  | vs => some (.tuple vs)

mutual
  /-- Structural leaf-tuple value reconstructor matching `combineTupleBackTy R τ` on all
      `ValidTyArgFlat` shapes (`plain`, `mutRef`, `shrRef`, `box`, `tuple`, `adt`). -/
  def reconstructFlatBackVal? (R : List RegionVar) (τ : SymTy) (leaves : List SymVal) :
      Option (Option SymVal × List SymVal) :=
    match τ with
    | .ref ρ _ .Mut =>
      if R.contains ρ then
        match leaves with
        | v :: rest => some (some v, rest)
        | [] => none
      else some (none, leaves)
    | .box inner | .pattern inner _ => reconstructFlatBackVal? R inner leaves
    | .tuple elems =>
      (reconstructFlatBackValList? R elems leaves).map fun (vs, rest) =>
        (combineTupleBackVals vs, rest)
    | .adt _ rs ts _ _ =>
      if rs.any (R.contains ·) || (ts.any fun t => (combineTupleBackTy R t).isSome) then
        match leaves with
        | v :: rest => some (some v, rest)
        | [] => none
      else
        (reconstructFlatBackValList? R ts leaves).map fun (vs, rest) =>
          (combineTupleBackVals vs, rest)
    | _ => some (none, leaves)
  termination_by sizeOf τ

  /-- List helper for `reconstructFlatBackVal?`. -/
  def reconstructFlatBackValList? (R : List RegionVar) (ts : List SymTy) (leaves : List SymVal) :
      Option (List SymVal × List SymVal) :=
    match ts with
    | [] => some ([], leaves)
    | t :: rest =>
      match reconstructFlatBackVal? R t leaves with
      | none => none
      | some (v?, leaves1) =>
        match reconstructFlatBackValList? R rest leaves1 with
        | none => none
        | some (vs, leaves2) =>
          some (match v? with | some v => v :: vs | none => vs, leaves2)
  termination_by sizeOf ts
end

private theorem reconstructFlatBackVal?_noRegions_noBorrows (R : List RegionVar) {τ : SymTy}
    (hno : τ.hasNoRegions = true) (hnb : τ.hasBorrows = false) (leaves : List SymVal) :
    reconstructFlatBackVal? R τ leaves = some (none, leaves) := by
  rw [SymTy.hasNoRegions_iff_allRegions_nil] at hno
  cases hτ : τ with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _
  | array _ _ | slice _ =>
    rw [reconstructFlatBackVal?.eq_def]
  | ref _ _ _ => subst hτ; simp [SymTy.hasBorrows] at hnb
  | box inner =>
    subst hτ
    have h1 : inner.hasNoRegions = true := (SymTy.hasNoRegions_iff_allRegions_nil _).mpr
      (by simpa [SymTy.allRegions] using hno)
    have h2 : inner.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
    rw [reconstructFlatBackVal?.eq_def]; exact reconstructFlatBackVal?_noRegions_noBorrows R h1 h2 leaves
  | pattern inner _ =>
    subst hτ
    have h1 : inner.hasNoRegions = true := (SymTy.hasNoRegions_iff_allRegions_nil _).mpr
      (by simpa [SymTy.allRegions] using hno)
    have h2 : inner.hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb
    rw [reconstructFlatBackVal?.eq_def]; exact reconstructFlatBackVal?_noRegions_noBorrows R h1 h2 leaves
  | tuple elems =>
    subst hτ
    simp only [SymTy.allRegions, List.flatMap_eq_nil_iff, List.mem_attach, true_implies] at hno
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb
    rw [reconstructFlatBackVal?.eq_def]; dsimp only
    have hrec : ∀ (es : List SymTy), (∀ e ∈ es, e.hasNoRegions = true ∧ e.hasBorrows = false) →
        (∀ e ∈ es, sizeOf e < sizeOf (SymTy.tuple elems)) →
        reconstructFlatBackValList? R es leaves = some ([], leaves) := by
      intro es hes hsz
      induction es with
      | nil => rw [reconstructFlatBackValList?.eq_def]
      | cons e es' ih =>
        rw [reconstructFlatBackValList?.eq_def]; dsimp only
        have h1 := hes e (.head _)
        have hlt := hsz e (.head _)
        rw [reconstructFlatBackVal?_noRegions_noBorrows R h1.1 h1.2 leaves]
        simp only
        rw [ih (fun x hx => hes x (.tail _ hx)) (fun x hx => hsz x (.tail _ hx))]
    rw [hrec elems (fun e he => ⟨(SymTy.hasNoRegions_iff_allRegions_nil _).mpr (hno ⟨e, he⟩), hnb ⟨e, he⟩⟩)
      (fun e he => SymTy.mem_tuple_sizeOf_lt he)]
    rfl
  | adt id rs ts cs trs =>
    subst hτ
    simp only [SymTy.allRegions, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
      List.mem_attach, true_implies] at hno
    simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, List.any_eq_false, List.mem_attach,
      true_implies, Bool.not_eq_true] at hnb
    rcases hno with ⟨⟨rfl, hts⟩, _⟩
    rw [reconstructFlatBackVal?.eq_def]; dsimp only
    have hts_none : (ts.any fun t => (combineTupleBackTy R t).isSome) = false := by
      rw [List.any_eq_false]
      intro t ht
      rw [combineTupleBackTy_eq_none_of_noRegions_noBorrows R
        ((SymTy.hasNoRegions_iff_allRegions_nil _).mpr (hts ⟨t, ht⟩)) (hnb.1.2 ⟨t, ht⟩)]
      simp
    have hany : ([].any (R.contains ·)) = false := rfl
    rw [hany, hts_none]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hrec : ∀ (us : List SymTy), (∀ t ∈ us, t.hasNoRegions = true ∧ t.hasBorrows = false) →
        (∀ t ∈ us, sizeOf t < sizeOf (SymTy.adt id [] ts cs trs)) →
        reconstructFlatBackValList? R us leaves = some ([], leaves) := by
      intro us hus hsz
      induction us with
      | nil => rw [reconstructFlatBackValList?.eq_def]
      | cons t us' ih =>
        rw [reconstructFlatBackValList?.eq_def]; dsimp only
        have h1 := hus t (.head _)
        have hlt := hsz t (.head _)
        rw [reconstructFlatBackVal?_noRegions_noBorrows R h1.1 h1.2 leaves]
        simp only
        rw [ih (fun x hx => hus x (.tail _ hx)) (fun x hx => hsz x (.tail _ hx))]
    rw [hrec ts (fun t ht => ⟨(SymTy.hasNoRegions_iff_allRegions_nil _).mpr (hts ⟨t, ht⟩), hnb.1.2 ⟨t, ht⟩⟩)
      (fun t ht => SymTy.mem_adt_types_sizeOf_lt ht)]
    rfl
termination_by sizeOf τ

theorem ValidTyArgFlat.reconstructFlatBackVal?_zeroHiTy {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ)
    (hz : isZeroHiTyLinkShape τ = true) (R : List RegionVar) (leaves : List SymVal) :
    reconstructFlatBackVal? R τ leaves = some (none, leaves) := by
  induction hv generalizing leaves with
  | plain hno hnb => exact reconstructFlatBackVal?_noRegions_noBorrows R hno hnb leaves
  | mutRef => simp [isZeroHiTyLinkShape, SymTy.hasMutBorrow] at hz
  | shrRef => rw [reconstructFlatBackVal?.eq_def]
  | box _ ih =>
    rw [reconstructFlatBackVal?.eq_def]
    exact ih (by simpa [isZeroHiTyLinkShape, SymTy.hasMutBorrow] using hz) leaves
  | @tuple elems _ ih =>
    rw [reconstructFlatBackVal?.eq_def]; dsimp only
    simp only [isZeroHiTyLinkShape, Bool.not_eq_true', SymTy.hasMutBorrow, List.any_eq_false,
      List.mem_attach, true_implies, Bool.not_eq_true] at hz
    have hrec : ∀ (es : List SymTy),
        (∀ e ∈ es, ∀ ls, reconstructFlatBackVal? R e ls = some (none, ls)) →
        reconstructFlatBackValList? R es leaves = some ([], leaves) := by
      intro es hes
      induction es with
      | nil => rw [reconstructFlatBackValList?.eq_def]
      | cons e es' ih_es =>
        rw [reconstructFlatBackValList?.eq_def]; dsimp only
        rw [hes e (.head _) leaves]
        simp only
        rw [ih_es (fun x hx => hes x (.tail _ hx))]
    rw [hrec elems (fun e he => ih e he (by simpa [isZeroHiTyLinkShape] using hz ⟨e, he⟩))]; rfl
  | @adt id ts cs trs fieldTys _ _ htrs hv_ts _ _ ih_ts _ =>
    rw [reconstructFlatBackVal?.eq_def]; dsimp only
    simp only [isZeroHiTyLinkShape, Bool.not_eq_true', SymTy.hasMutBorrow, Bool.or_eq_false_iff,
      List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hz
    have hany : ([].any (R.contains ·)) = false := rfl
    have hts_none : (ts.any fun t => (combineTupleBackTy R t).isSome) = false := by
      rw [List.any_eq_false]
      intro t ht
      rw [(hv_ts t ht).combineTupleBackTy_eq_none_of_isZeroHiTyLinkShape
        (by simpa [isZeroHiTyLinkShape] using hz.1 ⟨t, ht⟩) R]
      simp
    rw [hany, hts_none]; simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hrec : ∀ (us : List SymTy),
        (∀ t ∈ us, ∀ ls, reconstructFlatBackVal? R t ls = some (none, ls)) →
        reconstructFlatBackValList? R us leaves = some ([], leaves) := by
      intro us hus
      induction us with
      | nil => rw [reconstructFlatBackValList?.eq_def]
      | cons t us' ih_us =>
        rw [reconstructFlatBackValList?.eq_def]; dsimp only
        rw [hus t (.head _) leaves]
        simp only
        rw [ih_us (fun x hx => hus x (.tail _ hx))]
    rw [hrec ts (fun t ht => ih_ts t ht (by simpa [isZeroHiTyLinkShape] using hz.1 ⟨t, ht⟩))]; rfl

end CombineTupleBackTy

/-! ## Section 2: `GenSubst.substSymTy` Commutation & `ValidTyArgFlat` Shape Lemmas -/

section SubstSymTyAndFlatShapes

@[simp] private theorem initFinal_substSymTy_scalar (gs : GenSubst) (ntc : Nat) (s : ScalarTy) :
    gs.substSymTy ntc (.scalar s) = .scalar s := by
  simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]

@[simp] private theorem initFinal_substSymTy_never (gs : GenSubst) (ntc : Nat) :
    gs.substSymTy ntc .never = .never := by
  simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]

@[simp] private theorem initFinal_substSymTy_typeVar (gs : GenSubst) (ntc : Nat) (vid : TypeVarId) :
    gs.substSymTy ntc (.typeVar vid) = if vid < gs.numTypes then gs.tySubst vid else .typeVar vid := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.tyArgs]
  rw [getElem?_map_range_m32]
  split <;> rfl

@[simp] private theorem initFinal_substSymTy_box (gs : GenSubst) (ntc : Nat) (inner : SymTy) :
    gs.substSymTy ntc (.box inner) = .box (gs.substSymTy ntc inner) := by
  simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]

@[simp] private theorem initFinal_substSymTy_pattern (gs : GenSubst) (ntc : Nat) (base : SymTy)
    (pat : TcbTypePattern) :
    gs.substSymTy ntc (.pattern base pat) = .pattern (gs.substSymTy ntc base) pat := by
  simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]

@[simp] private theorem initFinal_substSymTy_array (gs : GenSubst) (ntc : Nat) (elem : SymTy) (len : Nat) :
    gs.substSymTy ntc (.array elem len) = .array (gs.substSymTy ntc elem) len := by
  simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]

@[simp] private theorem initFinal_substSymTy_slice (gs : GenSubst) (ntc : Nat) (elem : SymTy) :
    gs.substSymTy ntc (.slice elem) = .slice (gs.substSymTy ntc elem) := by
  simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]

@[simp] private theorem initFinal_substSymTy_rawPtr (gs : GenSubst) (ntc : Nat) (inner : SymTy) (k : RefKind) :
    gs.substSymTy ntc (.rawPtr inner k) = .rawPtr (gs.substSymTy ntc inner) k := by
  simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]

@[simp] private theorem initFinal_substSymTy_tuple (gs : GenSubst) (ntc : Nat) (elems : List SymTy) :
    gs.substSymTy ntc (.tuple elems) = .tuple (elems.map (gs.substSymTy ntc)) := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics,
    map_attach_eq_m32, List.map_map]
  rfl

@[simp] private theorem initFinal_substSymTy_ref (gs : GenSubst) (ntc : Nat) (ρ : RegionVar)
    (inner : SymTy) (k : RefKind) :
    gs.substSymTy ntc (.ref ρ inner k) = .ref (gs.mapRegionSingle ρ) (gs.substSymTy ntc inner) k := by
  cases ρ with
  | free rid =>
    simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.substBodyRegion,
      GenSubst.mapRegionSingle]
    congr 1
    refine Eq.trans (rfl : _ = (gs.regArgs[rid]?).getD (.free rid)) ?_
    simp only [GenSubst.regArgs, getElem?_map_range_m32]; split <;> rfl
  | bound d rid =>
    cases d with
    | zero =>
      simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.substBodyRegion,
        GenSubst.mapRegionSingle]
      congr 1
      refine Eq.trans (rfl : _ = (gs.regArgs[rid]?).getD (.bound 0 rid)) ?_
      simp only [GenSubst.regArgs, getElem?_map_range_m32]; split <;> rfl
    | succ d' =>
      simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.substBodyRegion,
        GenSubst.mapRegionSingle]
      congr 1
  | body bid =>
    simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.substBodyRegion,
      GenSubst.mapRegionSingle]
    congr 1
  | erased =>
    simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.substBodyRegion,
      GenSubst.mapRegionSingle]
    congr 1

private theorem initFinal_hasBorrows_false_imp_dagNoSelfNestedMut (t : SymTy) (h : t.hasBorrows = false) :
    t.dagNoSelfNestedMut = true := by
  cases ht : t with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ =>
    simp [SymTy.dagNoSelfNestedMut]
  | ref _ _ _ => subst ht; simp [SymTy.hasBorrows] at h
  | array e _ | slice e | box e | pattern e _ =>
    subst ht
    simpa [SymTy.dagNoSelfNestedMut] using
      initFinal_hasBorrows_false_imp_dagNoSelfNestedMut e (by simpa [SymTy.hasBorrows] using h)
  | tuple elems =>
    subst ht
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [SymTy.dagNoSelfNestedMut, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨e, he⟩; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact initFinal_hasBorrows_false_imp_dagNoSelfNestedMut e (h ⟨e, he⟩)
  | adt id rs ts cs trs =>
    subst ht
    simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [SymTy.dagNoSelfNestedMut, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨e, he⟩; have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
    exact initFinal_hasBorrows_false_imp_dagNoSelfNestedMut e (h.1.2 ⟨e, he⟩)
termination_by sizeOf t

private theorem initFinal_hasBorrows_false_imp_hasTopRef_false (t : SymTy) (h : t.hasBorrows = false) :
    t.hasTopRef = false := by
  cases ht : t with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _
  | adt _ _ _ _ _ | array _ _ | slice _ =>
    simp [SymTy.hasTopRef]
  | ref _ _ _ => subst ht; simp [SymTy.hasBorrows] at h
  | box e | pattern e _ =>
    subst ht
    simpa [SymTy.hasTopRef] using
      initFinal_hasBorrows_false_imp_hasTopRef_false e (by simpa [SymTy.hasBorrows] using h)
  | tuple elems =>
    subst ht
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [SymTy.hasTopRef, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
    intro ⟨e, he⟩; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact initFinal_hasBorrows_false_imp_hasTopRef_false e (h ⟨e, he⟩)
termination_by sizeOf t

private theorem initFinal_hasBorrows_false_imp_noRefInRef (t : SymTy) (h : t.hasBorrows = false) :
    t.noRefInRef = true := by
  cases ht : t with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never | traitType _ _ | adt _ _ _ _ _ =>
    simp [SymTy.noRefInRef]
  | ref _ _ _ => subst ht; simp [SymTy.hasBorrows] at h
  | array e _ | slice e | box e | pattern e _ =>
    subst ht
    simpa [SymTy.noRefInRef] using
      initFinal_hasBorrows_false_imp_noRefInRef e (by simpa [SymTy.hasBorrows] using h)
  | tuple elems =>
    subst ht
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
    simp only [SymTy.noRefInRef, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨e, he⟩; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact initFinal_hasBorrows_false_imp_noRefInRef e (h ⟨e, he⟩)
termination_by sizeOf t

private theorem initFinal_ValidTyArgFlat_flatMut {krate : Crate} {opaqueAdts : List TypeDeclId} {τ : SymTy}
    (hv : ValidTyArgFlat krate opaqueAdts τ) : τ.flatMut = true := by
  induction hv with
  | plain _ hnb => exact SymTy.hasBorrows_false_imp_flatMut _ hnb
  | mutRef _ _ hnb => simp [SymTy.flatMut, hnb]
  | shrRef _ _ hnb => simpa [SymTy.flatMut] using SymTy.hasBorrows_false_imp_flatMut _ hnb
  | box _ ih => simpa [SymTy.flatMut] using ih
  | tuple _ ih =>
    simp only [SymTy.flatMut, all_attach_eq_m32, List.all_eq_true]; exact ih
  | adt _ _ htrs _ _ _ ih_ts _ =>
    simp only [SymTy.flatMut, Bool.and_eq_true, all_attach_eq_m32, List.all_eq_true]
    exact ⟨ih_ts, fun tr htr => SymTraitRef.hasBorrows_false_imp_flatMut _ (htrs tr htr).2⟩

private theorem initFinal_ValidTyArgFlat_nestedMutShapeOk {krate : Crate} {opaqueAdts : List TypeDeclId} {τ : SymTy}
    (hv : ValidTyArgFlat krate opaqueAdts τ) : τ.nestedMutShapeOk = true :=
  SymTy.flatMut_imp_nestedMutShapeOk _ (initFinal_ValidTyArgFlat_flatMut hv)

private theorem initFinal_ValidTyArgFlat_dagNoSelfNestedMut {krate : Crate} {opaqueAdts : List TypeDeclId} {τ : SymTy}
    (hv : ValidTyArgFlat krate opaqueAdts τ) : τ.dagNoSelfNestedMut = true := by
  induction hv with
  | plain _ hnb => exact initFinal_hasBorrows_false_imp_dagNoSelfNestedMut _ hnb
  | @mutRef ρ inner _ hno hnb =>
    have hcr : inner.containsRegion ρ = false := by
      rw [SymTy.hasNoRegions_iff_allRegions_nil] at hno
      cases hc : inner.containsRegion ρ with
      | false => rfl
      | true => have hm := (SymTy.containsRegion_iff_mem_allRegions ρ inner).mp hc; rw [hno] at hm; cases hm
    simp [SymTy.dagNoSelfNestedMut, hcr, initFinal_hasBorrows_false_imp_dagNoSelfNestedMut _ hnb]
  | shrRef _ _ hnb =>
    simpa [SymTy.dagNoSelfNestedMut] using initFinal_hasBorrows_false_imp_dagNoSelfNestedMut _ hnb
  | box _ ih => simpa [SymTy.dagNoSelfNestedMut] using ih
  | tuple _ ih =>
    simp only [SymTy.dagNoSelfNestedMut, all_attach_eq_m32, List.all_eq_true]; exact ih
  | adt _ _ _ _ _ _ ih_ts _ =>
    simp only [SymTy.dagNoSelfNestedMut, all_attach_eq_m32, List.all_eq_true]; exact ih_ts

private theorem initFinal_ValidTyArgFlat_noRefInRef {krate : Crate} {opaqueAdts : List TypeDeclId} {τ : SymTy}
    (hv : ValidTyArgFlat krate opaqueAdts τ) : τ.noRefInRef = true := by
  induction hv with
  | plain _ hnb => exact initFinal_hasBorrows_false_imp_noRefInRef _ hnb
  | mutRef _ _ hnb =>
    simpa [SymTy.noRefInRef] using initFinal_hasBorrows_false_imp_noRefInRef _ hnb
  | @shrRef _ inner _ _ hnb =>
    simp [SymTy.noRefInRef, initFinal_hasBorrows_false_imp_hasTopRef_false _ hnb,
      initFinal_hasBorrows_false_imp_noRefInRef _ hnb]
  | box _ ih => simpa [SymTy.noRefInRef] using ih
  | tuple _ ih =>
    simp only [SymTy.noRefInRef, all_attach_eq_m32, List.all_eq_true]; exact ih
  | adt _ _ _ _ _ _ _ _ => simp [SymTy.noRefInRef]

end SubstSymTyAndFlatShapes

/-! ## Section 3: Function Entry (`InitSymDag`) Multi- & Repeated-Lifetime Fan-Out Lowering -/

section InitSymFanout

private theorem m32_empty_symFresh (σ : SymId) : SymState.empty.SymFresh σ := by
  rintro (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩); simp at hx; simp at hu; cases hA

private theorem m32_empty_loanFresh (ℓ : LLBC.Loan) : SymState.empty.LoanFresh ℓ := by
  rintro (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | hstat | ⟨_, hA, _⟩); simp at hx; simp at hu; simp at hstat; cases hA

private theorem m32_range_nil (st : InitGenState) :
    InitGenRange st st [] (fun _ => []) (fun _ => []) [] where
  symMono := Nat.le_refl _; loanMono := Nat.le_refl _
  symBound _ h := by rcases h with h | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩; simp at h; cases hm; cases hm
  loanBound _ h := by rcases h with h | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩ | hm; simp at h; cases hm; cases hm; cases hm
  staticNodup := .nil

private theorem m32_range_sym1 {st : InitGenState} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
    (hs_v : ∀ v ∈ vs, ∀ σ, v.containsSym σ = true → σ = st.nextSym)
    (hs_A : ∀ ρ, ∀ e ∈ A ρ, ∀ σ, e.containsSym σ = true → σ = st.nextSym)
    (hs_P : ∀ ρ, ∀ e ∈ P ρ, ∀ σ, e.containsSym σ = true → σ = st.nextSym)
    (hl_v : ∀ v ∈ vs, ∀ ℓ, v.containsLoan ℓ = true → False)
    (hl_A : ∀ ρ, ∀ e ∈ A ρ, ∀ ℓ, e.containsLoan ℓ = true → False)
    (hl_P : ∀ ρ, ∀ e ∈ P ρ, ∀ ℓ, e.containsLoan ℓ = true → False) :
    InitGenRange st { st with nextSym := st.nextSym + 1 } vs A P [] where
  symMono := Nat.le_succ _; loanMono := Nat.le_refl _
  symBound σ hσ := by
    have heq : σ = st.nextSym := by
      rcases hσ with hs | ⟨ρ, e, he, hcs⟩ | ⟨ρ, e, he, hcs⟩
      · obtain ⟨v, hv, hcv⟩ := List.any_eq_true.mp hs; exact hs_v v hv σ hcv
      · exact hs_A ρ e he σ hcs
      · exact hs_P ρ e he σ hcs
    subst heq; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  loanBound ℓ hℓ := by
    exfalso; rcases hℓ with hl | ⟨ρ, e, he, hcl⟩ | ⟨ρ, e, he, hcl⟩ | hS
    · obtain ⟨v, hv, hcl⟩ := List.any_eq_true.mp hl; exact hl_v v hv ℓ hcl
    · exact hl_A ρ e he ℓ hcl
    · exact hl_P ρ e he ℓ hcl
    · cases hS
  staticNodup := .nil

private theorem m32_range_loan1 {st : InitGenState} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (hs_v : ∀ v ∈ vs, ∀ σ, v.containsSym σ = true → False)
    (hs_A : ∀ ρ, ∀ e ∈ A ρ, ∀ σ, e.containsSym σ = true → False)
    (hs_P : ∀ ρ, ∀ e ∈ P ρ, ∀ σ, e.containsSym σ = true → False)
    (hl_v : ∀ v ∈ vs, ∀ ℓ, v.containsLoan ℓ = true → ℓ = st.nextLoan)
    (hl_A : ∀ ρ, ∀ e ∈ A ρ, ∀ ℓ, e.containsLoan ℓ = true → ℓ = st.nextLoan)
    (hl_P : ∀ ρ, ∀ e ∈ P ρ, ∀ ℓ, e.containsLoan ℓ = true → ℓ = st.nextLoan)
    (hl_S : ∀ ℓ ∈ S.map Prod.fst, ℓ = st.nextLoan) (hnd : (S.map Prod.fst).Nodup) :
    InitGenRange st { st with nextLoan := st.nextLoan + 1 } vs A P S where
  symMono := Nat.le_refl _; loanMono := Nat.le_succ _
  symBound σ hσ := by
    exfalso; rcases hσ with hs | ⟨ρ, e, he, hcs⟩ | ⟨ρ, e, he, hcs⟩
    · obtain ⟨v, hv, hcv⟩ := List.any_eq_true.mp hs; exact hs_v v hv σ hcv
    · exact hs_A ρ e he σ hcs
    · exact hs_P ρ e he σ hcs
  loanBound ℓ hℓ := by
    have heq : ℓ = st.nextLoan := by
      rcases hℓ with hl | ⟨ρ, e, he, hcl⟩ | ⟨ρ, e, he, hcl⟩ | hS
      · obtain ⟨v, hv, hcl⟩ := List.any_eq_true.mp hl; exact hl_v v hv ℓ hcl
      · exact hl_A ρ e he ℓ hcl
      · exact hl_P ρ e he ℓ hcl
      · exact hl_S ℓ hS
    subst heq; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  staticNodup := hnd

private theorem m32_range_symLoan1 {st : InitGenState} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry}
    (hs_v : ∀ v ∈ vs, ∀ σ, v.containsSym σ = true → σ = st.nextSym)
    (hs_A : ∀ ρ, ∀ e ∈ A ρ, ∀ σ, e.containsSym σ = true → σ = st.nextSym)
    (hs_P : ∀ ρ, ∀ e ∈ P ρ, ∀ σ, e.containsSym σ = true → σ = st.nextSym)
    (hl_v : ∀ v ∈ vs, ∀ ℓ, v.containsLoan ℓ = true → ℓ = st.nextLoan)
    (hl_A : ∀ ρ, ∀ e ∈ A ρ, ∀ ℓ, e.containsLoan ℓ = true → ℓ = st.nextLoan)
    (hl_P : ∀ ρ, ∀ e ∈ P ρ, ∀ ℓ, e.containsLoan ℓ = true → ℓ = st.nextLoan) :
    InitGenRange st { nextSym := st.nextSym + 1, nextLoan := st.nextLoan + 1 } vs A P [] where
  symMono := Nat.le_succ _; loanMono := Nat.le_succ _
  symBound σ hσ := by
    have heq : σ = st.nextSym := by
      rcases hσ with hs | ⟨ρ, e, he, hcs⟩ | ⟨ρ, e, he, hcs⟩
      · obtain ⟨v, hv, hcv⟩ := List.any_eq_true.mp hs; exact hs_v v hv σ hcv
      · exact hs_A ρ e he σ hcs
      · exact hs_P ρ e he σ hcs
    subst heq; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  loanBound ℓ hℓ := by
    have heq : ℓ = st.nextLoan := by
      rcases hℓ with hl | ⟨ρ, e, he, hcl⟩ | ⟨ρ, e, he, hcl⟩ | hS
      · obtain ⟨v, hv, hcl⟩ := List.any_eq_true.mp hl; exact hl_v v hv ℓ hcl
      · exact hl_A ρ e he ℓ hcl
      · exact hl_P ρ e he ℓ hcl
      · cases hS
    subst heq; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
  staticNodup := .nil

private theorem m32_range_weaken {st₀ st₁ st₀' st₁' : InitGenState} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (h : InitGenRange st₀ st₁ vs A P S) (hs0 : st₀'.nextSym ≤ st₀.nextSym)
    (hl0 : st₀'.nextLoan ≤ st₀.nextLoan) (hs1 : st₁.nextSym ≤ st₁'.nextSym)
    (hl1 : st₁.nextLoan ≤ st₁'.nextLoan) : InitGenRange st₀' st₁' vs A P S where
  symMono := Nat.le_trans hs0 (Nat.le_trans h.symMono hs1)
  loanMono := Nat.le_trans hl0 (Nat.le_trans h.loanMono hl1)
  symBound σ hσ := let ⟨a, b⟩ := h.symBound σ hσ; ⟨Nat.le_trans hs0 a, Nat.lt_of_lt_of_le b hs1⟩
  loanBound ℓ hℓ := let ⟨a, b⟩ := h.loanBound ℓ hℓ; ⟨Nat.le_trans hl0 a, Nat.lt_of_lt_of_le b hl1⟩
  staticNodup := h.staticNodup

private theorem m32_range_disj_of_seq {st₀ st₁ st₂ : InitGenState} {vs₀ vs₁ : List SymVal}
    {A₀ P₀ A₁ P₁ : RegionVar → List AbsProjEntry} {S₀ S₁ : List (LLBC.Loan × SymTy)}
    (h₀ : InitGenRange st₀ st₁ vs₀ A₀ P₀ S₀) (h₁ : InitGenRange st₁ st₂ vs₁ A₁ P₁ S₁) :
    (∀ σ, (vs₀.any (·.containsSym σ) = true ∨ AbsMapDag.containsSym A₀ σ ∨ AbsMapDag.containsSym P₀ σ) →
      (vs₁.any (·.containsSym σ)) = false ∧ ¬ AbsMapDag.containsSym A₁ σ ∧ ¬ AbsMapDag.containsSym P₁ σ) ∧
    (∀ ℓ, (vs₀.any (·.containsLoan ℓ) = true ∨ AbsMapDag.containsLoan A₀ ℓ ∨ AbsMapDag.containsLoan P₀ ℓ ∨ ℓ ∈ S₀.map Prod.fst) →
      (vs₁.any (·.containsLoan ℓ)) = false ∧ ¬ AbsMapDag.containsLoan A₁ ℓ ∧ ¬ AbsMapDag.containsLoan P₁ ℓ ∧ ℓ ∉ S₁.map Prod.fst) := by
  refine ⟨fun σ hσ => ?_, fun ℓ hℓ => ?_⟩
  · have hb0 := (h₀.symBound σ hσ).2
    refine ⟨?_, ?_, ?_⟩
    · cases hv : vs₁.any (·.containsSym σ)
      · rfl
      · exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.symBound σ (Or.inl hv)).1) (Nat.lt_irrefl _)
    · intro hm; exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.symBound σ (Or.inr (Or.inl hm))).1) (Nat.lt_irrefl _)
    · intro hm; exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.symBound σ (Or.inr (Or.inr hm))).1) (Nat.lt_irrefl _)
  · have hb0 := (h₀.loanBound ℓ hℓ).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · cases hv : vs₁.any (·.containsLoan ℓ)
      · rfl
      · exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.loanBound ℓ (Or.inl hv)).1) (Nat.lt_irrefl _)
    · intro hm; exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.loanBound ℓ (Or.inr (Or.inl hm))).1) (Nat.lt_irrefl _)
    · intro hm; exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.loanBound ℓ (Or.inr (Or.inr (Or.inl hm)))).1) (Nat.lt_irrefl _)
    · intro hm; exact absurd (Nat.lt_of_lt_of_le hb0 (h₁.loanBound ℓ (Or.inr (Or.inr (Or.inr hm)))).1) (Nat.lt_irrefl _)

private theorem m32_range_append {st₀ st₁ st₂ : InitGenState} {vs₁ vs₂ : List SymVal}
    {A₁ P₁ A₂ P₂ : RegionVar → List AbsProjEntry} {S₁ S₂ : List (LLBC.Loan × SymTy)}
    (h₁ : InitGenRange st₀ st₁ vs₁ A₁ P₁ S₁) (h₂ : InitGenRange st₁ st₂ vs₂ A₂ P₂ S₂) :
    InitGenRange st₀ st₂ (vs₁ ++ vs₂) (fun ρ => A₁ ρ ++ A₂ ρ) (fun ρ => P₁ ρ ++ P₂ ρ) (S₁ ++ S₂) := by
  have w₁ := m32_range_weaken h₁ (Nat.le_refl _) (Nat.le_refl _) h₂.symMono h₂.loanMono
  have w₂ := m32_range_weaken h₂ h₁.symMono h₁.loanMono (Nat.le_refl _) (Nat.le_refl _)
  refine ⟨Nat.le_trans h₁.symMono h₂.symMono, Nat.le_trans h₁.loanMono h₂.loanMono, ?_, ?_, ?_⟩
  · rintro σ (hs | ⟨ρ, e, he, hcs⟩ | ⟨ρ, e, he, hcs⟩)
    · simp only [List.any_append, Bool.or_eq_true] at hs
      rcases hs with h | h; exact w₁.symBound σ (Or.inl h); exact w₂.symBound σ (Or.inl h)
    · rcases List.mem_append.mp he with h | h; exact w₁.symBound σ (Or.inr (Or.inl ⟨ρ, e, h, hcs⟩)); exact w₂.symBound σ (Or.inr (Or.inl ⟨ρ, e, h, hcs⟩))
    · rcases List.mem_append.mp he with h | h; exact w₁.symBound σ (Or.inr (Or.inr ⟨ρ, e, h, hcs⟩)); exact w₂.symBound σ (Or.inr (Or.inr ⟨ρ, e, h, hcs⟩))
  · rintro ℓ (hl | ⟨ρ, e, he, hcl⟩ | ⟨ρ, e, he, hcl⟩ | hS)
    · simp only [List.any_append, Bool.or_eq_true] at hl
      rcases hl with h | h; exact w₁.loanBound ℓ (Or.inl h); exact w₂.loanBound ℓ (Or.inl h)
    · rcases List.mem_append.mp he with h | h; exact w₁.loanBound ℓ (Or.inr (Or.inl ⟨ρ, e, h, hcl⟩)); exact w₂.loanBound ℓ (Or.inr (Or.inl ⟨ρ, e, h, hcl⟩))
    · rcases List.mem_append.mp he with h | h; exact w₁.loanBound ℓ (Or.inr (Or.inr (Or.inl ⟨ρ, e, h, hcl⟩))); exact w₂.loanBound ℓ (Or.inr (Or.inr (Or.inl ⟨ρ, e, h, hcl⟩)))
    · rw [List.map_append, List.mem_append] at hS
      rcases hS with h | h; exact w₁.loanBound ℓ (Or.inr (Or.inr (Or.inr h))); exact w₂.loanBound ℓ (Or.inr (Or.inr (Or.inr h)))
  · rw [List.map_append, List.nodup_append]
    exact ⟨h₁.staticNodup, h₂.staticNodup, fun a ha b hb heq => by
      subst heq; exact absurd (Nat.lt_of_lt_of_le (h₁.loanBound a (Or.inr (Or.inr (Or.inr ha)))).2
        (h₂.loanBound a (Or.inr (Or.inr (Or.inr hb)))).1) (Nat.lt_irrefl _)⟩

private theorem m32_range_wrapBox {st₀ st₁ : InitGenState} {v : SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (h : InitGenRange st₀ st₁ [v] A P S) : InitGenRange st₀ st₁ [.box v] A P S where
  symMono := h.symMono; loanMono := h.loanMono
  symBound σ hσ := by rcases hσ with hs | hA | hP; exact h.symBound σ (Or.inl (by simpa [SymVal.containsSym] using hs)); exact h.symBound σ (Or.inr (Or.inl hA)); exact h.symBound σ (Or.inr (Or.inr hP))
  loanBound ℓ hℓ := by rcases hℓ with hl | hA | hP | hS; exact h.loanBound ℓ (Or.inl (by simpa [SymVal.containsLoan] using hl)); exact h.loanBound ℓ (Or.inr (Or.inl hA)); exact h.loanBound ℓ (Or.inr (Or.inr (Or.inl hP))); exact h.loanBound ℓ (Or.inr (Or.inr (Or.inr hS)))
  staticNodup := h.staticNodup

private theorem m32_range_wrapTuple {st₀ st₁ : InitGenState} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (h : InitGenRange st₀ st₁ vs A P S) : InitGenRange st₀ st₁ [.tuple vs] A P S where
  symMono := h.symMono; loanMono := h.loanMono
  symBound σ hσ := by
    rcases hσ with hs | hA | hP
    · simp only [List.any_cons, List.any_nil, Bool.or_false, SymVal.containsSym, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hs
      obtain ⟨x, hx, hcx⟩ := hs; exact h.symBound σ (Or.inl (List.any_eq_true.mpr ⟨x, hx, hcx⟩))
    · exact h.symBound σ (Or.inr (Or.inl hA))
    · exact h.symBound σ (Or.inr (Or.inr hP))
  loanBound ℓ hℓ := by
    rcases hℓ with hl | hA | hP | hS
    · simp only [List.any_cons, List.any_nil, Bool.or_false, SymVal.containsLoan, List.any_eq_true, List.mem_attach, true_and, Subtype.exists] at hl
      obtain ⟨x, hx, hcx⟩ := hl; exact h.loanBound ℓ (Or.inl (List.any_eq_true.mpr ⟨x, hx, hcx⟩))
    · exact h.loanBound ℓ (Or.inr (Or.inl hA))
    · exact h.loanBound ℓ (Or.inr (Or.inr (Or.inl hP)))
    · exact h.loanBound ℓ (Or.inr (Or.inr (Or.inr hS)))
  staticNodup := h.staticNodup

/-- Every `ValidTyArgFlat` type argument `τ` succeeds in `initExternDagBuild?` and satisfies
    `InitExternDag SymState.empty τ A P`. -/
theorem ValidTyArgFlat.initExternDagBuild?_spec {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) (st : InitGenState) :
    ∃ A P st', initExternDagBuild? τ st = some (A, P, st') ∧
      InitExternDag SymState.empty τ A P ∧ InitGenRange st st' [] A P [] := by
  induction hv generalizing st with
  | plain _ hnb =>
    refine ⟨fun _ => [], fun _ => [], st, ?_, .symbolic hnb, m32_range_nil st⟩
    rw [initExternDagBuild?.eq_def]; simp [hnb]
  | @mutRef ρ inner hne _ hnb =>
    have hbeq : (ρ == .erased) = false := beq_false_of_ne hne
    refine ⟨fun ρ' => if ρ' == ρ then [.borrowMut st.nextLoan (.ignored inner)] else [],
      fun _ => [], { st with nextLoan := st.nextLoan + 1 }, ?_, .«mut» hne hnb (m32_empty_loanFresh _), ?_⟩
    · rw [initExternDagBuild?.eq_def]; simp [SymTy.hasBorrows, hbeq, hnb]
    · exact m32_range_loan1 (fun _ h _ => by cases h)
        (fun _ _ he _ hcs => by
          obtain rfl := mem_if_singleton_m32 he
          simp only [AbsProjEntry.containsSym] at hcs
          rw [SymVal.containsSym.eq_def] at hcs
          cases hcs)
        (fun _ _ hm => by cases hm) (fun _ h _ => by cases h)
        (fun _ _ he _ hcl => by
          obtain rfl := mem_if_singleton_m32 he
          simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcl
          rcases hcl with rfl | hcl
          · rfl
          · rw [SymVal.containsLoan.eq_def] at hcl; cases hcl)
        (fun _ _ hm => by cases hm) (fun _ h => by cases h) .nil
  | @shrRef ρ inner hne _ hnb =>
    have hbeq : (ρ == .erased) = false := beq_false_of_ne hne
    refine ⟨fun ρ' => if ρ' == ρ then [.borrowShr st.nextLoan inner] else [],
      fun _ => [], { st with nextLoan := st.nextLoan + 1 }, ?_, .shared hne hnb (m32_empty_loanFresh _), ?_⟩
    · rw [initExternDagBuild?.eq_def]; simp [SymTy.hasBorrows, hbeq, hnb]
    · exact m32_range_loan1 (fun _ h _ => by cases h)
        (fun _ _ he _ hcs => by
          obtain rfl := mem_if_singleton_m32 he
          dsimp only [AbsProjEntry.containsSym] at hcs; cases hcs)
        (fun _ _ hm => by cases hm) (fun _ h _ => by cases h)
        (fun _ _ he _ hcl => by
          obtain rfl := mem_if_singleton_m32 he
          simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; exact hcl)
        (fun _ _ hm => by cases hm) (fun _ h => by cases h) .nil
  | @box inner _ ih =>
    by_cases hbi : inner.hasBorrows = true
    · obtain ⟨A, P, st', hbuild, hext, hr⟩ := ih st
      refine ⟨A, P, st', ?_, .box hbi hext, hr⟩
      rw [initExternDagBuild?.eq_def]; simp [SymTy.hasBorrows, hbi, hbuild]
    · have hnb : inner.hasBorrows = false := Bool.eq_false_iff.mpr hbi
      refine ⟨fun _ => [], fun _ => [], st, ?_, .symbolic (by simp [SymTy.hasBorrows, hnb]), m32_range_nil st⟩
      rw [initExternDagBuild?.eq_def]; simp [SymTy.hasBorrows, hnb]
  | @tuple elems _ ih =>
    by_cases hbt : (SymTy.tuple elems).hasBorrows = true
    · have hlist : ∀ (es : List SymTy),
          (∀ e ∈ es, ∀ s, ∃ A P s', initExternDagBuild? e s = some (A, P, s') ∧
            InitExternDag SymState.empty e A P ∧ InitGenRange s s' [] A P []) →
          ∀ s, ∃ A P s', initExternDagListBuild? es s = some (A, P, s') ∧
            InitExternDagList SymState.empty es A P ∧ InitGenRange s s' [] A P [] := by
        intro es hes s
        induction es generalizing s with
        | nil =>
          refine ⟨fun _ => [], fun _ => [], s, ?_, .nil, m32_range_nil s⟩
          rw [initExternDagListBuild?.eq_def]
        | cons e es' ih_es =>
          obtain ⟨Ah, Ph, s1, hb1, hext1, hr1⟩ := hes e (.head _) s
          obtain ⟨At, Pt, s2, hb2, hext2, hr2⟩ := ih_es (fun x hx => hes x (.tail _ hx)) s1
          have hdisj := m32_range_disj_of_seq hr1 hr2
          refine ⟨fun ρ => Ah ρ ++ At ρ, fun ρ => Ph ρ ++ Pt ρ, s2, ?_,
            .cons hext1 hext2
              (fun ℓ hℓ => let d := hdisj.2 ℓ (by rcases hℓ with h | h <;> simp [h]); ⟨d.2.1, d.2.2.1⟩)
              (fun σ hσ => let d := hdisj.1 σ (by rcases hσ with h | h <;> simp [h]); ⟨d.2.1, d.2.2⟩),
            by simpa using m32_range_append hr1 hr2⟩
          rw [initExternDagListBuild?.eq_def]; simp [hb1, hb2]
      obtain ⟨A, P, st', hbuild, hextL, hr⟩ := hlist elems ih st
      refine ⟨A, P, st', ?_, .tuple hextL, hr⟩
      rw [initExternDagBuild?.eq_def]; simp [hbt, hbuild]
    · have hnb : (SymTy.tuple elems).hasBorrows = false := Bool.eq_false_iff.mpr hbt
      refine ⟨fun _ => [], fun _ => [], st, ?_, .symbolic hnb, m32_range_nil st⟩
      rw [initExternDagBuild?.eq_def]; simp [hnb]
  | @adt id ts cs trs fieldTys hnop hadt htrs hv_ts hf hvf ih_ts _ =>
    have hv_full : ValidTyArgFlat krate opaqueAdts (.adt id [] ts cs trs) :=
      .adt hnop hadt htrs hv_ts hf hvf
    by_cases hba : (SymTy.adt id [] ts cs trs).hasBorrows = true
    · have hfm := initFinal_ValidTyArgFlat_flatMut hv_full
      have hnrr := initFinal_ValidTyArgFlat_noRefInRef hv_full
      refine ⟨fun ρ => if ρ != .erased && (SymTy.adt id [] ts cs trs).containsRegion ρ then
          [.projBorrows st.nextSym (.adt id [] ts cs trs) [ρ]] else [],
        fun _ => [], { st with nextSym := st.nextSym + 1 }, ?_,
        .symProj hba hfm (m32_empty_symFresh _) rfl hnrr, ?_⟩
      · rw [initExternDagBuild?.eq_def]; simp [hba, hfm, hnrr]
      · exact m32_range_sym1 (fun _ h _ => by cases h)
          (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton_m32 he; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
          (fun _ _ hm => by cases hm) (fun _ h _ => by cases h)
          (fun _ _ he _ hcl => by obtain rfl := mem_if_singleton_m32 he; simp [AbsProjEntry.containsLoan] at hcl)
          (fun _ _ hm => by cases hm)
    · have hnb : (SymTy.adt id [] ts cs trs).hasBorrows = false := Bool.eq_false_iff.mpr hba
      refine ⟨fun _ => [], fun _ => [], st, ?_, .symbolic hnb, m32_range_nil st⟩
      rw [initExternDagBuild?.eq_def]; simp [hnb]

/-- Every `ValidTyArgFlat` type argument `τ` succeeds in `projOutputDagBuild?` and satisfies
    `ProjOutputDag SymState.empty τ v A P S`. -/
theorem ValidTyArgFlat.projOutputDagBuild?_spec {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) (st : InitGenState) :
    ∃ v A P S st', projOutputDagBuild? τ st = some (v, A, P, S, st') ∧
      ProjOutputDag SymState.empty τ v A P S ∧ InitGenRange st st' [v] A P S := by
  induction hv generalizing st with
  | plain _ hnb =>
    refine ⟨.sym st.nextSym _, fun _ => [], fun _ => [], [], { st with nextSym := st.nextSym + 1 },
      ?_, .symbolic hnb (m32_empty_symFresh _), ?_⟩
    · rw [projOutputDagBuild?.eq_def]; simp [hnb]
    · exact m32_range_sym1
        (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
        (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
        (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsLoan] at hcl)
        (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
  | @mutRef ρ inner hne _ hnb =>
    have hbeq : (ρ == .erased) = false := beq_false_of_ne hne
    refine ⟨.borrowMut st.nextLoan (.sym st.nextSym inner),
      fun ρ' => if ρ' == ρ then [.loanMut st.nextLoan inner] else [],
      fun _ => [], [], { nextSym := st.nextSym + 1, nextLoan := st.nextLoan + 1 }, ?_,
      .«mut» hne hnb (m32_empty_symFresh _) (m32_empty_loanFresh _), ?_⟩
    · rw [projOutputDagBuild?.eq_def]; simp [SymTy.hasBorrows, hbeq, hnb]
    · exact m32_range_symLoan1
        (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
        (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton_m32 he; simp [AbsProjEntry.containsSym] at hcs)
        (fun _ _ hm => by cases hm)
        (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; exact hcl)
        (fun _ _ he _ hcl => by obtain rfl := mem_if_singleton_m32 he; simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; exact hcl)
        (fun _ _ hm => by cases hm)
  | @shrRef ρ inner hne _ hnb =>
    have hbeq : (ρ == .erased) = false := beq_false_of_ne hne
    refine ⟨.borrowShr st.nextLoan inner,
      fun ρ' => if ρ' == ρ then [.loanShr st.nextLoan (.sym st.nextSym inner)] else [],
      fun _ => [], [], { nextSym := st.nextSym + 1, nextLoan := st.nextLoan + 1 }, ?_,
      .shared hne hnb (m32_empty_symFresh _) (m32_empty_loanFresh _), ?_⟩
    · rw [projOutputDagBuild?.eq_def]; simp [SymTy.hasBorrows, hbeq, hnb]
    · exact m32_range_symLoan1
        (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsSym] at hcs)
        (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton_m32 he; simp only [AbsProjEntry.containsSym, SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
        (fun _ _ hm => by cases hm)
        (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsLoan, beq_iff_eq] at hcl; exact hcl)
        (fun _ _ he _ hcl => by
          obtain rfl := mem_if_singleton_m32 he
          simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcl
          rcases hcl with rfl | hcl
          · rfl
          · simp [SymVal.containsLoan] at hcl)
        (fun _ _ hm => by cases hm)
  | @box inner _ ih =>
    by_cases hbi : inner.hasBorrows = true
    · obtain ⟨v, A, P, S, st', hbuild, hp, hr⟩ := ih st
      refine ⟨.box v, A, P, S, st', ?_, .box hbi hp, m32_range_wrapBox hr⟩
      rw [projOutputDagBuild?.eq_def]; simp [SymTy.hasBorrows, hbi, hbuild]
    · have hnb : inner.hasBorrows = false := Bool.eq_false_iff.mpr hbi
      refine ⟨.sym st.nextSym (.box inner), fun _ => [], fun _ => [], [],
        { st with nextSym := st.nextSym + 1 }, ?_,
        .symbolic (by simp [SymTy.hasBorrows, hnb]) (m32_empty_symFresh _), ?_⟩
      · rw [projOutputDagBuild?.eq_def]; simp [SymTy.hasBorrows, hnb]
      · exact m32_range_sym1
          (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
          (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
          (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsLoan] at hcl)
          (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
  | @tuple elems _ ih =>
    by_cases hbt : (SymTy.tuple elems).hasBorrows = true
    · have hlist : ∀ (es : List SymTy),
          (∀ e ∈ es, ∀ s, ∃ v A P S s', projOutputDagBuild? e s = some (v, A, P, S, s') ∧
            ProjOutputDag SymState.empty e v A P S ∧ InitGenRange s s' [v] A P S) →
          ∀ s, ∃ vs A P S s', projOutputDagListBuild? es s = some (vs, A, P, S, s') ∧
            ProjOutputDagList SymState.empty es vs A P S ∧ InitGenRange s s' vs A P S := by
        intro es hes s
        induction es generalizing s with
        | nil =>
          refine ⟨[], fun _ => [], fun _ => [], [], s, ?_, .nil, m32_range_nil s⟩
          rw [projOutputDagListBuild?.eq_def]
        | cons e es' ih_es =>
          obtain ⟨v, Ah, Ph, Sh, s1, hb1, hp1, hr1⟩ := hes e (.head _) s
          obtain ⟨vs, At, Pt, St, s2, hb2, hp2, hr2⟩ := ih_es (fun x hx => hes x (.tail _ hx)) s1
          have hdisj := m32_range_disj_of_seq hr1 hr2
          refine ⟨v :: vs, fun ρ => Ah ρ ++ At ρ, fun ρ => Ph ρ ++ Pt ρ, Sh ++ St, s2, ?_,
            .cons hp1 hp2
              ⟨fun σ hσ => hdisj.1 σ (by rcases hσ with h | h | h <;> simp [h]),
               fun ℓ hℓ => let d := hdisj.2 ℓ (by rcases hℓ with h | h | h <;> simp [h]); ⟨d.1, d.2.1, d.2.2.1⟩⟩
              (fun p hp => (hdisj.2 p.1 (Or.inr (Or.inr (Or.inr (List.mem_map_of_mem hp))))).2.2.2),
            by simpa [List.singleton_append] using m32_range_append hr1 hr2⟩
          rw [projOutputDagListBuild?.eq_def]; simp [hb1, hb2]
      obtain ⟨vs, A, P, S, st', hbuild, hpL, hr⟩ := hlist elems ih st
      refine ⟨.tuple vs, A, P, S, st', ?_, .tuple hpL, m32_range_wrapTuple hr⟩
      rw [projOutputDagBuild?.eq_def]; simp [hbt, hbuild]
    · have hnb : (SymTy.tuple elems).hasBorrows = false := Bool.eq_false_iff.mpr hbt
      refine ⟨.sym st.nextSym (.tuple elems), fun _ => [], fun _ => [], [],
        { st with nextSym := st.nextSym + 1 }, ?_, .symbolic hnb (m32_empty_symFresh _), ?_⟩
      · rw [projOutputDagBuild?.eq_def]; simp [hnb]
      · exact m32_range_sym1
          (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
          (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
          (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsLoan] at hcl)
          (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
  | @adt id ts cs trs fieldTys hnop hadt htrs hv_ts hf hvf ih_ts _ =>
    have hv_full : ValidTyArgFlat krate opaqueAdts (.adt id [] ts cs trs) :=
      .adt hnop hadt htrs hv_ts hf hvf
    by_cases hba : (SymTy.adt id [] ts cs trs).hasBorrows = true
    · have hfm := initFinal_ValidTyArgFlat_flatMut hv_full
      have hnrr := initFinal_ValidTyArgFlat_noRefInRef hv_full
      refine ⟨.symB st.nextSym (.adt id [] ts cs trs),
        fun ρ => if ρ != .erased && (SymTy.adt id [] ts cs trs).containsRegion ρ then
          [.projLoans st.nextSym (.adt id [] ts cs trs) [ρ]] else [],
        fun _ => [], [], { st with nextSym := st.nextSym + 1 }, ?_,
        .symProj hba hfm (m32_empty_symFresh _) rfl hnrr, ?_⟩
      · rw [projOutputDagBuild?.eq_def]; simp [hba, hfm, hnrr]
      · exact m32_range_sym1
          (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
          (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton_m32 he; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
          (fun _ _ hm => by cases hm)
          (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsLoan] at hcl)
          (fun _ _ he _ hcl => by obtain rfl := mem_if_singleton_m32 he; simp [AbsProjEntry.containsLoan] at hcl)
          (fun _ _ hm => by cases hm)
    · have hnb : (SymTy.adt id [] ts cs trs).hasBorrows = false := Bool.eq_false_iff.mpr hba
      refine ⟨.sym st.nextSym (.adt id [] ts cs trs), fun _ => [], fun _ => [], [],
        { st with nextSym := st.nextSym + 1 }, ?_, .symbolic hnb (m32_empty_symFresh _), ?_⟩
      · rw [projOutputDagBuild?.eq_def]; simp [hnb]
      · exact m32_range_sym1
          (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
          (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
          (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsLoan] at hcl)
          (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)

/-- For `&'ρ mut τ_T` with `ValidTyArgFlat krate opaqueAdts τ_T`, `τ_T.hasBorrows = true`, `ρ ≠ .erased`,
    and `τ_T.containsRegion ρ = false`, `initExternDagBuild?` initializes `(pipe_{ρ_leaf}, main_{ρ_leaf})`
    alongside `main_ρ`. -/
theorem ValidTyArgFlat.refMut_initExternDagBuild?_spec {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ_T : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ_T) (hbor : τ_T.hasBorrows = true)
    {ρ : RegionVar} (hne : ρ ≠ .erased) (hnoSelf : τ_T.containsRegion ρ = false) (st : InitGenState) :
    let A : RegionVar → List AbsProjEntry := fun ρ' =>
      (if ρ' == ρ then [.borrowMut st.nextLoan (.ignored τ_T)] else []) ++
      (if ρ' != .erased && τ_T.containsRegion ρ' then [.projBorrows st.nextSym τ_T [ρ']] else [])
    let P : RegionVar → List AbsProjEntry := fun ρ' =>
      if ρ' != .erased && τ_T.containsRegion ρ' then [.symProj st.nextSym τ_T [ρ'] true] else []
    let st' : InitGenState := { nextSym := st.nextSym + 1, nextLoan := st.nextLoan + 1 }
    initExternDagBuild? (.ref ρ τ_T .Mut) st = some (A, P, st') ∧
    InitExternDag SymState.empty (.ref ρ τ_T .Mut) A P ∧
    InitGenRange st st' [] A P [] := by
  have hbeq : (ρ == .erased) = false := beq_false_of_ne hne
  have hshape := initFinal_ValidTyArgFlat_nestedMutShapeOk hv
  have hrec := initFinal_ValidTyArgFlat_dagNoSelfNestedMut hv
  have hnrr := initFinal_ValidTyArgFlat_noRefInRef hv
  refine ⟨?_, .refMutNested hne hbor hshape hnoSelf hrec (m32_empty_loanFresh _) (m32_empty_symFresh _) hnrr, ?_⟩
  · rw [initExternDagBuild?.eq_def]
    simp [SymTy.hasBorrows, hbeq, hbor, hshape, hnoSelf, hrec, hnrr]
  · exact m32_range_symLoan1 (fun _ h _ => by cases h)
      (fun _ _ he _ hcs => by
        rcases List.mem_append.mp he with he1 | he2
        · obtain rfl := mem_if_singleton_m32 he1; simp [AbsProjEntry.containsSym, SymVal.containsSym] at hcs
        · obtain rfl := mem_if_singleton_m32 he2; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
      (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton_m32 he; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
      (fun _ h _ => by cases h)
      (fun _ _ he _ hcl => by
        rcases List.mem_append.mp he with he1 | he2
        · obtain rfl := mem_if_singleton_m32 he1
          simp only [AbsProjEntry.containsLoan, SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; exact hcl
        · obtain rfl := mem_if_singleton_m32 he2; simp [AbsProjEntry.containsLoan] at hcl)
      (fun _ _ he _ hcl => by obtain rfl := mem_if_singleton_m32 he; simp [AbsProjEntry.containsLoan] at hcl)

/-- For `&'ρ mut τ_T` with `ValidTyArgFlat krate opaqueAdts τ_T`, `τ_T.hasBorrows = true`, `ρ ≠ .erased`,
    and `τ_T.containsRegion ρ = false`, `projOutputDagBuild?` produces `.borrowMut ℓ (.symB σ τ_T)`
    with `.loanMut ℓ τ_T` at `ρ` and `[.projLoans σ τ_T [ρ']]` at every `ρ' ∈ activeRegionsOf τ_T`. -/
theorem ValidTyArgFlat.refMut_projOutputDagBuild?_spec {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ_T : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ_T) (hbor : τ_T.hasBorrows = true)
    {ρ : RegionVar} (hne : ρ ≠ .erased) (hnoSelf : τ_T.containsRegion ρ = false) (st : InitGenState) :
    let v : SymVal := .borrowMut st.nextLoan (.symB st.nextSym τ_T)
    let A : RegionVar → List AbsProjEntry := fun ρ' =>
      (if ρ' == ρ then [.loanMut st.nextLoan τ_T] else []) ++
      (if ρ' != .erased && τ_T.containsRegion ρ' then [.projLoans st.nextSym τ_T [ρ']] else [])
    let st' : InitGenState := { nextSym := st.nextSym + 1, nextLoan := st.nextLoan + 1 }
    projOutputDagBuild? (.ref ρ τ_T .Mut) st = some (v, A, (fun _ => []), [], st') ∧
    ProjOutputDag SymState.empty (.ref ρ τ_T .Mut) v A (fun _ => []) [] ∧
    InitGenRange st st' [v] A (fun _ => []) [] := by
  have hbeq : (ρ == .erased) = false := beq_false_of_ne hne
  have hshape := initFinal_ValidTyArgFlat_nestedMutShapeOk hv
  have hrec := initFinal_ValidTyArgFlat_dagNoSelfNestedMut hv
  have hnrr := initFinal_ValidTyArgFlat_noRefInRef hv
  refine ⟨?_, .refMutNested hne hbor hshape hnoSelf hrec (m32_empty_loanFresh _) (m32_empty_symFresh _) hnrr, ?_⟩
  · rw [projOutputDagBuild?.eq_def]
    simp [SymTy.hasBorrows, hbeq, hbor, hshape, hnoSelf, hrec, hnrr]
  · exact m32_range_symLoan1
      (fun _ hv' _ hcs => by simp only [List.mem_singleton] at hv'; subst hv'; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
      (fun _ _ he _ hcs => by
        rcases List.mem_append.mp he with he1 | he2
        · obtain rfl := mem_if_singleton_m32 he1; simp [AbsProjEntry.containsSym] at hcs
        · obtain rfl := mem_if_singleton_m32 he2; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
      (fun _ _ hm => by cases hm)
      (fun _ hv' _ hcl => by simp only [List.mem_singleton] at hv'; subst hv'; simp only [SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; exact hcl)
      (fun _ _ he _ hcl => by
        rcases List.mem_append.mp he with he1 | he2
        · obtain rfl := mem_if_singleton_m32 he1; simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; exact hcl
        · obtain rfl := mem_if_singleton_m32 he2; simp [AbsProjEntry.containsLoan] at hcl)
      (fun _ _ hm => by cases hm)

/-! ### `InitSymDag` & `mkInitSymResult?` Bridge (`InitSymFanoutBridge`) -/

/-- Instantiate a polymorphic `SymFunSig` under `gs`, replacing signature regions and outlives
    with caller regions `callerRegs` and `callerOutlives`. -/
def initFinalSubstGSymFunSig (gs : GenSubst) (ntc : Nat) (callerRegs : List RegionVar)
    (callerOutlives : List (RegionVar × RegionVar)) (sig : SymFunSig) : SymFunSig :=
  { regions := callerRegs
    inputs := sig.inputs.map (gs.substSymTy ntc)
    output := gs.substSymTy ntc sig.output
    outlives := callerOutlives }

theorem ProjOutputDagList.getElem? {Ω : SymState} :
    ∀ {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
      {S : List (LLBC.Loan × SymTy)},
      ProjOutputDagList Ω τs vs A P S →
      ∀ (i : Nat) {τ : SymTy} {v : SymVal},
        τs[i]? = some τ → vs[i]? = some v →
        ∃ A_i P_i S_i, ProjOutputDag Ω τ v A_i P_i S_i ∧
          (∀ ρ e, e ∈ A_i ρ → e ∈ A ρ) ∧ (∀ ρ e, e ∈ P_i ρ → e ∈ P ρ)
  | [], _, _, _, _, .nil, _, _, _, hτ, _ => by simp at hτ
  | _ :: _, _ :: _, _, _, _, .cons hhead htail _ _, 0, _, _, hτ, hv => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hτ hv
    subst hτ hv
    exact ⟨_, _, _, hhead, fun _ _ h => List.mem_append_left _ h, fun _ _ h => List.mem_append_left _ h⟩
  | _ :: _, _ :: _, _, _, _, .cons _ htail _ _, i + 1, τ, v, hτ, hv => by
    simp only [List.getElem?_cons_succ] at hτ hv
    obtain ⟨A_i, P_i, S_i, hp, hA, hP⟩ := ProjOutputDagList.getElem? htail i hτ hv
    exact ⟨A_i, P_i, S_i, hp, fun ρ e he => List.mem_append_right _ (hA ρ e he),
      fun ρ e he => List.mem_append_right _ (hP ρ e he)⟩

theorem InitExternDagList.getElem? {Ω : SymState} :
    ∀ {τs : List SymTy} {A P : RegionVar → List AbsProjEntry},
      InitExternDagList Ω τs A P →
      ∀ (i : Nat) {τ : SymTy}, τs[i]? = some τ →
        ∃ A_i P_i, InitExternDag Ω τ A_i P_i ∧
          (∀ ρ e, e ∈ A_i ρ → e ∈ A ρ) ∧ (∀ ρ e, e ∈ P_i ρ → e ∈ P ρ)
  | [], _, _, .nil, _, _, hτ => by simp at hτ
  | _ :: _, _, _, .cons hhead htail _ _, 0, _, hτ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hτ
    subst hτ
    exact ⟨_, _, hhead, fun _ _ h => List.mem_append_left _ h, fun _ _ h => List.mem_append_left _ h⟩
  | _ :: _, _, _, .cons _ htail _ _, i + 1, τ, hτ => by
    simp only [List.getElem?_cons_succ] at hτ
    obtain ⟨A_i, P_i, hext, hA, hP⟩ := InitExternDagList.getElem? htail i hτ
    exact ⟨A_i, P_i, hext, fun ρ e he => List.mem_append_right _ (hA ρ e he),
      fun ρ e he => List.mem_append_right _ (hP ρ e he)⟩

private theorem extractExtraBodyLocals?_not_mem_zero {krate : Crate} {aliasFuel : Nat}
    {fd : FunDecl} {argCount : Nat} {extraLocals : List (LocalId × SymTy)}
    (h : extractExtraBodyLocals? krate aliasFuel fd argCount = some extraLocals) :
    ∀ p ∈ extraLocals, p.1 ≠ 0 := by
  dsimp only [extractExtraBodyLocals?] at h
  cases hbody : fd.body with
  | none => simp [hbody] at h; subst h; intro _ hp; cases hp
  | some body =>
    simp only [hbody] at h
    split at h
    · cases h
    · let extras := body.locals.filter (fun ld => ld.index > argCount)
      have hgo : ∀ (ls : List LocalDecl) {pairs : List (LocalId × SymTy)},
          (∀ ld ∈ ls, ld.index > argCount) →
          extractExtraBodyLocals?.go krate aliasFuel ls = some pairs →
          ∀ p ∈ pairs, p.1 ≠ 0 := by
        intro ls
        induction ls with
        | nil =>
          intro pairs _ hgs p hp
          simp only [extractExtraBodyLocals?.go, Option.some.injEq] at hgs
          subst hgs; cases hp
        | cons ld rest ih =>
          intro pairs hgt hgs p hp
          dsimp only [extractExtraBodyLocals?.go] at hgs
          cases hty : SymTy.ofLLBCTy? krate aliasFuel ld.ty with
          | none => simp [hty] at hgs
          | some ty =>
            simp only [hty] at hgs
            cases hrec : extractExtraBodyLocals?.go krate aliasFuel rest with
            | none => simp [hrec] at hgs
            | some rest' =>
              simp only [hrec, Option.some.injEq] at hgs
              subst hgs
              rcases List.mem_cons.mp hp with rfl | htl
              · have hgt1 : argCount < ld.index := hgt ld (.head _)
                exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le argCount) hgt1)
              · exact ih (fun l hl => hgt l (.tail _ hl)) hrec p htl
      change (match extractExtraBodyLocals?.go krate aliasFuel extras with
        | some pairs => if (pairs.map Prod.fst).Nodup then some pairs else none
        | none => none) = some extraLocals at h
      cases hg : extractExtraBodyLocals?.go krate aliasFuel extras with
      | none => rw [hg] at h; cases h
      | some pairs =>
        rw [hg] at h
        by_cases hnd : (pairs.map Prod.fst).Nodup
        · simp only [hnd, ↓reduceIte, Option.some.injEq] at h; subst h
          exact hgo extras (fun ld hld => by simpa [extras] using (List.mem_filter.mp hld).2) hg
        · simp [hnd] at h

private theorem foldl_insert_dead_getElem?_zero
    (xs : List (LocalId × SymTy)) (m : Std.ExtTreeMap LocalId LocalSlot compare)
    (hne : ∀ p ∈ xs, p.1 ≠ 0) :
    (xs.foldl (fun m (i, ty) => m.insert i (.dead ty)) m)[0]? = m[0]? := by
  induction xs generalizing m with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i, ty⟩
    simp only [List.foldl_cons]
    rw [ih _ (fun q hq => hne q (.tail _ hq))]
    have hne0 : i ≠ 0 := hne (i, ty) (.head _)
    simp only [Std.ExtTreeMap.getElem?_insert]
    split
    · rename_i hc
      exact absurd (Std.LawfulEqCmp.eq_of_compare hc) hne0
    · rfl

private theorem foldl_insert_zipIdx_getElem?_zero {ν : Type} (xs : List ν)
    (f : ν → LocalSlot) (m : Std.ExtTreeMap LocalId LocalSlot compare) (start : Nat)
    (hstart : 0 < start) :
    ((xs.zipIdx start).foldl (fun acc (x, i) => acc.insert i (f x)) m)[0]? = m[0]? := by
  induction xs generalizing m start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.foldl_cons]
    rw [ih _ (start + 1) (by omega)]
    have hne0 : start ≠ 0 := by omega
    simp [Std.ExtTreeMap.getElem?_insert, hne0]

theorem mkInitSymState_getLocal_zero (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (paramVals : List SymVal) (extraLocals : List (LocalId × SymTy))
    (staticLoans : List (LLBC.Loan × SymTy)) (pipeEntries mainEntries : RegionVar → List AbsProjEntry)
    (hnz : ∀ p ∈ extraLocals, p.1 ≠ 0) :
    (mkInitSymState info mainPairs pipePairs paramVals extraLocals staticLoans pipeEntries mainEntries).getLocal? 0 =
      some (.live (.bot info.sig.output)) := by
  dsimp only [mkInitSymState, SymState.getLocal?]
  rw [foldl_insert_dead_getElem?_zero _ _ hnz]
  rw [foldl_insert_zipIdx_getElem?_zero _ _ _ 1 (by omega)]
  simp

mutual
  private theorem SymTraitRef.dagWellScoped_mem_allRegions (nt nc : Nat) (regOk : RegionVar → Bool)
      (tr : SymTraitRef) (h : tr.dagWellScoped nt nc regOk = true) :
      ∀ r ∈ tr.allRegions, regOk r = true := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.allRegions]
    | parentClause b _ | itemClause b _ _ =>
      subst htr; simp only [SymTraitRef.allRegions]
      exact SymTraitRef.dagWellScoped_mem_allRegions nt nc regOk b
        (by simpa [SymTraitRef.dagWellScoped] using h)
    | traitImpl id rs ts cs trs =>
      subst htr
      simp only [SymTraitRef.dagWellScoped, Bool.and_eq_true, List.all_eq_true, List.mem_attach,
        true_implies] at h
      simp only [SymTraitRef.allRegions, List.mem_append, List.mem_flatMap, List.mem_attach,
        true_and, Subtype.exists]
      rintro r ((hr | ⟨t, ht, hrt⟩) | ⟨tr', htr', hrtr⟩)
      · exact h.1.1 r hr
      · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact SymTy.dagWellScoped_mem_allRegions nt nc regOk t (h.1.2 ⟨t, ht⟩) r hrt
      · have : sizeOf tr' < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt htr'
        exact SymTraitRef.dagWellScoped_mem_allRegions nt nc regOk tr' (h.2 ⟨tr', htr'⟩) r hrtr
    | builtinOrAuto tid assocTys =>
      subst htr
      simp only [SymTraitRef.dagWellScoped, List.all_eq_true, List.mem_attach, true_implies] at h
      simp only [SymTraitRef.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
      rintro r ⟨⟨aid, t⟩, hp, hrt⟩
      have h1 : sizeOf t < sizeOf (aid, t) := by simp_wf; omega
      have h2 := list_mem_sizeOf_lt hp
      have : sizeOf t < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) := by
        simp only [SymTraitRef.builtinOrAuto.sizeOf_spec]; omega
      exact SymTy.dagWellScoped_mem_allRegions nt nc regOk t (h ⟨⟨aid, t⟩, hp⟩) r hrt
  termination_by sizeOf tr

  private theorem SymTy.dagWellScoped_mem_allRegions (nt nc : Nat) (regOk : RegionVar → Bool)
      (t : SymTy) (h : t.dagWellScoped nt nc regOk = true) :
      ∀ r ∈ t.allRegions, regOk r = true := by
    cases ht : t with
    | scalar _ | never | typeVar _ => simp [SymTy.allRegions]
    | tuple elems =>
      subst ht
      simp only [SymTy.dagWellScoped, List.all_eq_true, List.mem_attach, true_implies] at h
      simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
      rintro r ⟨e, he, hre⟩
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.dagWellScoped_mem_allRegions nt nc regOk e (h ⟨e, he⟩) r hre
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ =>
      subst ht; simp only [SymTy.allRegions]
      exact SymTy.dagWellScoped_mem_allRegions nt nc regOk e (by simpa [SymTy.dagWellScoped] using h)
    | ref ρ inner _ =>
      subst ht
      simp only [SymTy.dagWellScoped, Bool.and_eq_true] at h
      simp only [SymTy.allRegions, List.mem_cons]
      rintro r (rfl | hri)
      · exact h.1
      · exact SymTy.dagWellScoped_mem_allRegions nt nc regOk inner h.2 r hri
    | fnDef _ rs =>
      subst ht; simp only [SymTy.dagWellScoped, List.all_eq_true] at h
      simpa [SymTy.allRegions] using h
    | fnPtr inputs output =>
      subst ht
      simp only [SymTy.dagWellScoped, Bool.and_eq_true, List.all_eq_true, List.mem_attach,
        true_implies] at h
      simp only [SymTy.allRegions, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
        Subtype.exists]
      rintro r (⟨e, he, hre⟩ | hro)
      · have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact SymTy.dagWellScoped_mem_allRegions nt nc regOk e (h.1 ⟨e, he⟩) r hre
      · exact SymTy.dagWellScoped_mem_allRegions nt nc regOk output h.2 r hro
    | adt id rs ts cs trs =>
      subst ht
      simp only [SymTy.dagWellScoped, Bool.and_eq_true, List.all_eq_true, List.mem_attach,
        true_implies] at h
      simp only [SymTy.allRegions, List.mem_append, List.mem_flatMap, List.mem_attach, true_and,
        Subtype.exists]
      rintro r ((hr | ⟨e, he, hre⟩) | ⟨tr, htr, hrtr⟩)
      · exact h.1.1 r hr
      · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact SymTy.dagWellScoped_mem_allRegions nt nc regOk e (h.1.2 ⟨e, he⟩) r hre
      · have : sizeOf tr < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt htr
        exact SymTraitRef.dagWellScoped_mem_allRegions nt nc regOk tr (h.2 ⟨tr, htr⟩) r hrtr
    | traitType tr _ =>
      subst ht; simp only [SymTy.allRegions]
      exact SymTraitRef.dagWellScoped_mem_allRegions nt nc regOk tr
        (by simpa [SymTy.dagWellScoped] using h)
  termination_by sizeOf t
end

private theorem SymFunSig.dagWellScoped_mem_activeRegions {fd : FunDecl} {sig : SymFunSig}
    {extraTys : List SymTy} (hscope : sig.dagWellScopedFor fd extraTys = true)
    {τ : SymTy} (hτ : τ ∈ sig.inputs) {ρ : RegionVar} (hρ : ρ ∈ τ.allRegions) (hne : ρ ≠ .erased) :
    ρ ∈ sig.activeRegions := by
  simp only [SymFunSig.dagWellScopedFor, Bool.and_eq_true, List.all_eq_true] at hscope
  have hreg := SymTy.dagWellScoped_mem_allRegions fd.generics.numTypes fd.generics.numTraitClauses
    _ τ (hscope.1.1.2 τ hτ) ρ hρ
  cases ρ with
  | erased => exact absurd rfl hne
  | free rid =>
    simp only [Bool.and_eq_true] at hreg
    exact List.contains_iff_mem.mp hreg.2
  | bound _ _ | body _ => simp at hreg

private theorem mem_collectNestedOuterRegions_of_flat {ρ ρ' : RegionVar} {τ_in : SymTy}
    (hne_ρ' : ρ' ≠ .erased) (hnoSelf : τ_in.containsRegion ρ' = false)
    (hbor : τ_in.hasBorrows = true) (hshape : τ_in.nestedMutShapeOk = true)
    (hcon : τ_in.containsRegion ρ = true) :
    ρ' ∈ (SymTy.ref ρ' τ_in .Mut).collectNestedOuterRegions ρ := by
  have hne' : ρ' ≠ ρ := fun heq => by subst heq; rw [hcon] at hnoSelf; cases hnoSelf
  rw [SymTy.collectNestedOuterRegions.eq_def]
  simp [hne_ρ', hne', hbor, hshape, hcon]

/-- Entry bridge relating polymorphic `Ω₀_gen` (under `substGSymState`) and concrete
    instantiated `initResInst` (`InitSymDag`, `canEnd = false` on all signature abstractions),
    recording per-region `[ρ]` `.projLoans` / `.projBorrows` / `.symProj` fan-out slices for
    by-value `T` (`τ_T.hasBorrows = true`) and `&'0 mut T` (`(pipe_{ρ_leaf}, main_{ρ_leaf})`
    alongside `main_{ρ_0}`) so `M33` and `M34` plug straight in. -/
structure InitSymFanoutBridge (krate : Crate) (opaqueAdts : List TypeDeclId)
    (generics : GenericParams) (callerOutlives : List (RegionVar × RegionVar))
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (carrierPairs : List (Nat × TypeVarId))
    (info_gen : InferredSigSlots) (paramVals_gen : List SymVal) (Ω₀_gen : SymState)
    (initResInst : InitSymResult) : Prop where
  validSubst       : ValidTySubstMulti krate opaqueAdts generics callerOutlives gs carrierPairs
  sigInputsEq      : initResInst.info.sig.inputs = info_gen.sig.inputs.map (gs.substSymTy ntc)
  sigOutputEq      : initResInst.info.sig.output = gs.substSymTy ntc info_gen.sig.output
  sigOutlivesEq    : initResInst.info.sig.outlives = callerOutlives
  isDagInst        : initResInst.info.isDag = true
  allCanEndFalse   : ∀ A ∈ initResInst.state.abs, A.canEnd = false
  retBotMatch      : initResInst.state.getLocal? 0 =
                       (substGSymState gs ntc tyVarsOfReg Ω₀_gen).getLocal? 0
  paramLenEq       : initResInst.paramVals.length = paramVals_gen.length
  paramSubstSlots  : ∀ (i : Nat) (τ_gen : SymTy) (v_gen v_inst : SymVal),
                       info_gen.sig.inputs[i]? = some τ_gen →
                       paramVals_gen[i]? = some v_gen →
                       initResInst.paramVals[i]? = some v_inst →
                       (τ_gen.hasBorrows = false → τ_gen.hasTypeVar = false →
                         (gs.substSymTy ntc τ_gen).hasBorrows = false →
                         v_gen.hasLoans = false ∧ v_gen.hasBorrows = false ∧
                         v_inst.hasLoans = false ∧ v_inst.hasBorrows = false) ∧
                       (∀ vid, τ_gen = .typeVar vid → vid < generics.numTypes →
                         let τ_T := gs.tySubst vid
                         (τ_T.hasBorrows = false →
                           ∃ σ_g σ_i, v_gen = .sym σ_g (.typeVar vid) ∧
                             substGSymVal gs ntc v_gen = .sym σ_g τ_T ∧
                             v_inst = .sym σ_i τ_T) ∧
                         (τ_T.hasBorrows = true →
                           ∃ σ_g, v_gen = .sym σ_g (.typeVar vid) ∧
                             substGSymVal gs ntc v_gen = .symB σ_g τ_T ∧
                             (τ_T.isSymProjHeadDag = true →
                               ∃ σ_i σ_ext, v_inst = .symB σ_i τ_T ∧
                                 ∀ ρ ∈ activeRegionsOf τ_T,
                                   .projBorrows σ_ext τ_T [ρ] ∈ initResInst.extEntries ρ))) ∧
                       (∀ rid vid, τ_gen = .ref (.free rid) (.typeVar vid) .Mut →
                         rid < generics.numRegions → vid < generics.numTypes →
                         let ρ' := gs.regSubst rid
                         let τ_T := gs.tySubst vid
                         (τ_T.hasBorrows = false →
                           ∃ ℓ_g σ_g ℓ_i σ_i,
                             v_gen = .borrowMut ℓ_g (.sym σ_g (.typeVar vid)) ∧
                             substGSymVal gs ntc v_gen = .borrowMut ℓ_g (.sym σ_g τ_T) ∧
                             v_inst = .borrowMut ℓ_i (.sym σ_i τ_T)) ∧
                         (τ_T.hasBorrows = true → τ_T.containsRegion ρ' = false →
                           ∃ ℓ_g σ_g ℓ_i σ_i ℓ_ext σ_ext,
                             v_gen = .borrowMut ℓ_g (.sym σ_g (.typeVar vid)) ∧
                             substGSymVal gs ntc v_gen = .borrowMut ℓ_g (.symB σ_g τ_T) ∧
                             v_inst = .borrowMut ℓ_i (.symB σ_i τ_T) ∧
                             .borrowMut ℓ_ext (.ignored τ_T) ∈ initResInst.extEntries ρ' ∧
                             (∀ ρ ∈ activeRegionsOf τ_T,
                               ρ ∈ initResInst.info.sig.nestedInnerRegions ∧
                               .projBorrows σ_ext τ_T [ρ] ∈ initResInst.extEntries ρ ∧
                               .symProj σ_ext τ_T [ρ] true ∈ initResInst.extEntriesPipe ρ) ∧
                             (∃ A_outer ∈ initResInst.state.abs,
                               A_outer.regions = [ρ'] ∧ A_outer.canEnd = false ∧
                               .borrowMut ℓ_ext (.ignored τ_T) ∈ A_outer.entries) ∧
                             (∀ ρ ∈ activeRegionsOf τ_T,
                               ∃ A_pipe A_main, A_pipe ∈ initResInst.state.abs ∧
                                 A_main ∈ initResInst.state.abs ∧
                                 A_pipe.regions = [ρ] ∧ A_pipe.canEnd = false ∧
                                 .symProj σ_ext τ_T [ρ] true ∈ A_pipe.entries ∧
                                 A_main.regions = [ρ] ∧ A_main.canEnd = false ∧
                                 .projBorrows σ_ext τ_T [ρ] ∈ A_main.entries)))

mutual
  private theorem projOutputDag_hasLoans_hasBorrows_false {Ω : SymState}
      {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry}
      {S : List (LLBC.Loan × SymTy)}
      (hp : ProjOutputDag Ω τ v A P S) (hnb : τ.hasBorrows = false) :
      v.hasLoans = false ∧ v.hasBorrows = false := by
    cases hp with
    | symbolic _ _ => simp [SymVal.hasLoans, SymVal.hasBorrows]
    | tuple hlist =>
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb
      have hmem := projOutputDagList_hasLoans_hasBorrows_false hlist (fun t ht => hnb ⟨t, ht⟩)
      simp only [SymVal.hasLoans, SymVal.hasBorrows, List.any_eq_false, List.mem_attach, true_implies,
        Bool.not_eq_true]
      exact ⟨fun ⟨w, hw⟩ => (hmem w hw).1, fun ⟨w, hw⟩ => (hmem w hw).2⟩
    | sharedStatic _ _ | shared _ _ _ _ | «mut» _ _ _ _ =>
      simp [SymTy.hasBorrows] at hnb
    | box hbor _ | pattern hbor _ | sharedUnfold _ hbor _ _ _ _
    | refMutNested _ hbor _ _ _ _ _ _ | symProj hbor _ _ _ _ =>
      simp [SymTy.hasBorrows, hbor] at hnb

  private theorem projOutputDagList_hasLoans_hasBorrows_false {Ω : SymState}
      {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
      {S : List (LLBC.Loan × SymTy)}
      (hl : ProjOutputDagList Ω τs vs A P S) (hnb : ∀ t ∈ τs, t.hasBorrows = false) :
      ∀ w ∈ vs, w.hasLoans = false ∧ w.hasBorrows = false := by
    cases hl with
    | nil => intro _ hw; cases hw
    | cons hh htl _ _ =>
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact projOutputDag_hasLoans_hasBorrows_false hh (hnb _ (.head _))
      · exact projOutputDagList_hasLoans_hasBorrows_false htl (fun t ht => hnb t (.tail _ ht)) w hmem
end

private theorem projOutputDagListBuild?_elem_noBorrows :
    ∀ (τs : List SymTy) (st st' : InitGenState) (vs : List SymVal)
      (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy)),
      projOutputDagListBuild? τs st = some (vs, A, P, S, st') →
      ∀ (i : Nat) (τ : SymTy) (v : SymVal),
        τs[i]? = some τ → vs[i]? = some v → τ.hasBorrows = false →
        ∃ σ, v = .sym σ τ
  | [], _, _, [], _, _, _, _, _, _, _, hτ, _, _ => by simp at hτ
  | [], _, _, _ :: _, _, _, _, h, _, _, _, _, _, _ => by rw [projOutputDagListBuild?.eq_def] at h; cases h
  | t :: ts, st, st', vs, A, P, S, h, i, τ, v, hτ, hv, hnb => by
    rw [projOutputDagListBuild?.eq_def] at h
    cases hb1 : projOutputDagBuild? t st with
    | none => simp [hb1] at h
    | some r1 =>
      rcases r1 with ⟨vh, Ah, Ph, Sh, s1⟩; simp only [hb1] at h
      cases hb2 : projOutputDagListBuild? ts s1 with
      | none => simp [hb2] at h
      | some r2 =>
        rcases r2 with ⟨vt, At, Pt, St, s2⟩
        simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hτ hv
          subst hτ hv
          rw [projOutputDagBuild?.eq_def] at hb1
          simp only [hnb, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hb1
          exact ⟨st.nextSym, hb1.1.symm⟩
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hτ hv
          exact projOutputDagListBuild?_elem_noBorrows ts s1 s2 vt At Pt St hb2 i' τ v hτ hv hnb

private theorem projOutputDag_of_typeVar {Ω : SymState} {vid : TypeVarId} {v : SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (hp : ProjOutputDag Ω (.typeVar vid) v A P S) :
    ∃ σ, v = .sym σ (.typeVar vid) := by
  generalize hτ : SymTy.typeVar vid = τ at hp
  cases hp with
  | symbolic _ _ => exact ⟨_, rfl⟩
  | symProj _ _ _ hhead _ => cases hτ; simp [SymTy.isSymProjHeadDag] at hhead
  | box _ _ | pattern _ _ | sharedStatic _ _ | shared _ _ _ _ | sharedUnfold _ _ _ _ _ _
  | «mut» _ _ _ _ | refMutNested _ _ _ _ _ _ _ _ | tuple _ =>
    cases hτ

private theorem projOutputDag_of_isSymProjHeadDag {Ω : SymState} {τ : SymTy} {v : SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (hp : ProjOutputDag Ω τ v A P S) (hb : τ.hasBorrows = true)
    (hhead : τ.isSymProjHeadDag = true) :
    ∃ σ, v = .symB σ τ := by
  cases hp with
  | symProj _ _ _ _ _ => exact ⟨_, rfl⟩
  | symbolic hnb _ => simp [hb] at hnb
  | tuple _ | box _ _ | pattern _ _ | sharedStatic _ _ | shared _ _ _ _
  | sharedUnfold _ _ _ _ _ _ | «mut» _ _ _ _ | refMutNested _ _ _ _ _ _ _ _ =>
    simp [SymTy.isSymProjHeadDag] at hhead

private theorem initExternDag_of_isSymProjHeadDag {Ω : SymState} {τ : SymTy}
    {A P : RegionVar → List AbsProjEntry}
    (hext : InitExternDag Ω τ A P) (hb : τ.hasBorrows = true)
    (hhead : τ.isSymProjHeadDag = true) :
    ∃ σ_ext, ∀ ρ ∈ activeRegionsOf τ, .projBorrows σ_ext τ [ρ] ∈ A ρ := by
  cases hext with
  | @symProj _ σ_ext _ _ _ _ _ =>
    refine ⟨σ_ext, fun ρ hρ => ?_⟩
    simp only [activeRegionsOf, mem_dedupRegions_iff, List.mem_filter, bne_iff_ne] at hρ
    have hcon := (SymTy.containsRegion_iff_mem_allRegions ρ τ).mpr hρ.1
    simp [hρ.2, hcon]
  | symbolic hnb => simp [hb] at hnb
  | tuple _ | box _ _ | pattern _ _ | sharedStatic _ | shared _ _ _
  | sharedUnfold _ _ _ _ _ _ | «mut» _ _ _ | refMutNested _ _ _ _ _ _ _ _ =>
    simp [SymTy.isSymProjHeadDag] at hhead

private theorem projOutputDag_of_refMut_noBor {Ω : SymState} {ρ : RegionVar} {τ_in : SymTy}
    {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (hp : ProjOutputDag Ω (.ref ρ τ_in .Mut) v A P S) (hnb : τ_in.hasBorrows = false) :
    ∃ ℓ σ, v = .borrowMut ℓ (.sym σ τ_in) := by
  generalize hτ : SymTy.ref ρ τ_in .Mut = τ at hp
  cases hp with
  | «mut» _ _ _ _ => cases hτ; exact ⟨_, _, rfl⟩
  | refMutNested _ hb _ _ _ _ _ _ => cases hτ; simp [hnb] at hb
  | symbolic hnb' _ => cases hτ; simp [SymTy.hasBorrows] at hnb'
  | symProj _ _ _ hhead _ => cases hτ; simp [SymTy.isSymProjHeadDag] at hhead
  | tuple _ | box _ _ | pattern _ _ | sharedStatic _ _ | shared _ _ _ _
  | sharedUnfold _ _ _ _ _ _ => cases hτ

private theorem projOutputDag_of_refMut_bor {Ω : SymState} {ρ : RegionVar} {τ_in : SymTy}
    {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (hp : ProjOutputDag Ω (.ref ρ τ_in .Mut) v A P S) (hb : τ_in.hasBorrows = true) :
    ∃ ℓ σ, v = .borrowMut ℓ (.symB σ τ_in) := by
  generalize hτ : SymTy.ref ρ τ_in .Mut = τ at hp
  cases hp with
  | refMutNested _ _ _ _ _ _ _ _ => cases hτ; exact ⟨_, _, rfl⟩
  | «mut» _ hnb _ _ => cases hτ; simp [hb] at hnb
  | symbolic hnb' _ => cases hτ; simp [SymTy.hasBorrows] at hnb'
  | symProj _ _ _ hhead _ => cases hτ; simp [SymTy.isSymProjHeadDag] at hhead
  | tuple _ | box _ _ | pattern _ _ | sharedStatic _ _ | shared _ _ _ _
  | sharedUnfold _ _ _ _ _ _ => cases hτ

private theorem initExternDag_of_refMut_bor {Ω : SymState} {ρ : RegionVar} {τ_in : SymTy}
    {A P : RegionVar → List AbsProjEntry}
    (hext : InitExternDag Ω (.ref ρ τ_in .Mut) A P) (hb : τ_in.hasBorrows = true) :
    ∃ ℓ_ext σ_ext,
      .borrowMut ℓ_ext (.ignored τ_in) ∈ A ρ ∧
      ∀ ρ' ∈ activeRegionsOf τ_in,
        .projBorrows σ_ext τ_in [ρ'] ∈ A ρ' ∧ .symProj σ_ext τ_in [ρ'] true ∈ P ρ' := by
  generalize hτ : SymTy.ref ρ τ_in .Mut = τ at hext
  cases hext with
  | @refMutNested _ _ ℓ_ext σ_ext _ _ _ _ _ _ _ _ =>
    cases hτ
    refine ⟨ℓ_ext, σ_ext, by simp, fun ρ' hρ' => ?_⟩
    simp only [activeRegionsOf, mem_dedupRegions_iff, List.mem_filter, bne_iff_ne] at hρ'
    have hcon := (SymTy.containsRegion_iff_mem_allRegions ρ' τ_in).mpr hρ'.1
    simp [hρ'.2, hcon]
  | «mut» _ hnb _ => cases hτ; simp [hb] at hnb
  | symbolic hnb' => cases hτ; simp [SymTy.hasBorrows] at hnb'
  | symProj _ _ _ hhead _ => cases hτ; simp [SymTy.isSymProjHeadDag] at hhead
  | tuple _ | box _ _ | pattern _ _ | sharedStatic _ | shared _ _ _
  | sharedUnfold _ _ _ _ _ _ => cases hτ

/-- Build the `InitSymFanoutBridge` from a polymorphic `InitSymDag` derivation on `fd_gen` and a
    concrete `mkInitSymResult?` on the instantiated `FunDecl` `fd_inst`. -/
theorem mkInitSymFanoutBridge {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd_gen fd_inst : FunDecl} {aliasFuel ntc : Nat}
    {callerOutlives : List (RegionVar × RegionVar)} {gs : GenSubst}
    {tyVarsOfReg : RegionVar → List TypeVarId} {carrierPairs : List (Nat × TypeVarId)}
    {info_gen : InferredSigSlots} {mainPairs_gen pipePairs_gen : List (RegionVar × AbsId)}
    {A_ext_gen P_ext_gen : RegionVar → List AbsProjEntry} {paramVals_gen : List SymVal}
    {Ω₀_gen : SymState} {initResInst : InitSymResult}
    (hval : ValidTySubstMulti krate opaqueAdts fd_gen.generics callerOutlives gs carrierPairs)
    (hinit_gen : InitSymDag krate fd_gen aliasFuel info_gen mainPairs_gen pipePairs_gen
      A_ext_gen P_ext_gen paramVals_gen Ω₀_gen)
    (hinit_inst : mkInitSymResult? krate fd_inst aliasFuel = some initResInst)
    (hsig_in : initResInst.info.sig.inputs = info_gen.sig.inputs.map (gs.substSymTy ntc))
    (hsig_out : initResInst.info.sig.output = gs.substSymTy ntc info_gen.sig.output)
    (hsig_outl : initResInst.info.sig.outlives = callerOutlives) :
    InitSymFanoutBridge krate opaqueAdts fd_gen.generics callerOutlives gs ntc tyVarsOfReg
      carrierPairs info_gen paramVals_gen Ω₀_gen initResInst := by
  have hdag_inst := mkInitSymResult?_sound hinit_inst
  have hbuild_noBor : ∀ (i : Nat) (τ : SymTy) (v : SymVal),
      initResInst.info.sig.inputs[i]? = some τ →
      initResInst.paramVals[i]? = some v → τ.hasBorrows = false → ∃ σ, v = .sym σ τ := by
    intro i τ v hτ hv hnb
    dsimp only [mkInitSymResult?] at hinit_inst
    cases h1 : inferSigSlots? krate aliasFuel fd_inst with
    | none => simp [h1] at hinit_inst
    | some info' =>
      simp only [h1] at hinit_inst; split at hinit_inst; · cases hinit_inst
      · cases h2 : extractExtraBodyLocals? krate aliasFuel fd_inst info'.sig.inputs.length with
        | none => simp [h2] at hinit_inst
        | some ex' =>
          simp only [h2] at hinit_inst; split at hinit_inst; · cases hinit_inst
          · cases h3 : initExternDagListBuild? info'.sig.inputs { nextSym := 1, nextLoan := 1 } with
            | none => simp [h3] at hinit_inst
            | some extR =>
              rcases extR with ⟨_, _, s1⟩; simp only [h3] at hinit_inst
              cases h4 : projOutputDagListBuild? info'.sig.inputs s1 with
              | none => simp [h4] at hinit_inst
              | some parR =>
                rcases parR with ⟨pvs, A_o, P_o, S_o, s2⟩
                simp only [h4, Option.some.injEq] at hinit_inst; subst hinit_inst
                exact projOutputDagListBuild?_elem_noBorrows info'.sig.inputs s1 s2 pvs A_o P_o S_o h4 i τ v hτ hv hnb
  generalize hΩg : Ω₀_gen = Ω_g at hinit_gen
  generalize hΩi : initResInst.state = Ω_i at hdag_inst
  cases hinit_gen with
  | mk _ _ _ _ _ _ hpar_gen _ _ hextra_gen _ _ =>
    cases hdag_inst with
    | mk hsig_i hdag_i _ _ _ hext_i hpar_i _ _ hextra_i hscope_i _ =>
      have hallCanEnd : ∀ A ∈ initResInst.state.abs, A.canEnd = false := by
        intro A hA
        rw [hΩi] at hA
        dsimp only [mkInitSymState] at hA
        rcases buildDagAbsList_mem_cases hA with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      have hretBot : initResInst.state.getLocal? 0 =
          (substGSymState gs ntc tyVarsOfReg Ω₀_gen).getLocal? 0 := by
        rw [hΩi, mkInitSymState_getLocal_zero _ _ _ _ _ _ _ _ (extractExtraBodyLocals?_not_mem_zero hextra_i)]
        rw [getLocal?_substGSymState, hΩg, mkInitSymState_getLocal_zero _ _ _ _ _ _ _ _
          (extractExtraBodyLocals?_not_mem_zero hextra_gen)]
        simp [substGLocalSlot, hsig_out]
      have hlen : initResInst.paramVals.length = paramVals_gen.length := by
        rw [hpar_i.length_eq, hpar_gen.length_eq, hsig_in, List.length_map]
      refine ⟨hval, hsig_in, hsig_out, hsig_outl, hdag_i, hallCanEnd, hΩg ▸ hretBot, hlen, ?_⟩
      intro i τ_gen v_gen v_inst hτ_g hv_g hv_i
      have hτ_inst : initResInst.info.sig.inputs[i]? = some (gs.substSymTy ntc τ_gen) := by
        rw [hsig_in, List.getElem?_map, hτ_g]; rfl
      obtain ⟨_, _, _, hp_gen, _, _⟩ := _root_.Aeneas.Sym.Gen.ProjOutputDagList.getElem? hpar_gen i hτ_g hv_g
      obtain ⟨_, _, _, hp_inst, _, _⟩ := _root_.Aeneas.Sym.Gen.ProjOutputDagList.getElem? hpar_i i hτ_inst hv_i
      obtain ⟨A_ext_i, P_ext_i, hext_el, hAext_i, hPext_i⟩ := _root_.Aeneas.Sym.Gen.InitExternDagList.getElem? hext_i i hτ_inst
      have hord_eq : initResInst.info.outlivesDagOrder = outlivesDagOrder initResInst.info.sig := by
        simp only [inferSigSlots?, Option.map_eq_some_iff] at hsig_i
        rcases hsig_i with ⟨sig', _, hinf_eq⟩
        rw [← hinf_eq]; rfl
      have hdag_sig : isDagSig initResInst.info.sig = true := by
        simp only [inferSigSlots?, Option.map_eq_some_iff] at hsig_i
        rcases hsig_i with ⟨sig', _, hinf_eq⟩
        have hsig_eq : initResInst.info.sig = sig' := by rw [← hinf_eq]; rfl
        rw [hsig_eq]; rw [← hinf_eq] at hdag_i; exact hdag_i
      have hcomplete : ∀ ρ ∈ initResInst.info.sig.activeRegions, ρ ∈ initResInst.info.outlivesDagOrder := by
        intro ρ hρ; rw [hord_eq]; exact outlivesDagOrder_complete_of_isDag hdag_sig ρ hρ
      refine ⟨?_, ?_, ?_⟩
      · intro hnb_g _ hnb_i
        have h1 := projOutputDag_hasLoans_hasBorrows_false hp_gen hnb_g
        have h2 := projOutputDag_hasLoans_hasBorrows_false hp_inst hnb_i
        exact ⟨h1.1, h1.2, h2.1, h2.2⟩
      · intro vid htv hvid
        subst htv
        have hlt_nt : vid < gs.numTypes := Nat.lt_of_lt_of_le hvid hval.2.1
        have hτ_eq : gs.substSymTy ntc (.typeVar vid) = gs.tySubst vid := by simp [hlt_nt]
        rw [hτ_eq] at hτ_inst hp_inst hext_el
        obtain ⟨σ_g, rfl⟩ := projOutputDag_of_typeVar hp_gen
        refine ⟨fun hnb => ?_, fun hb => ?_⟩
        · obtain ⟨σ_i, hv_sym⟩ := hbuild_noBor i (gs.tySubst vid) v_inst hτ_inst hv_i hnb
          exact ⟨σ_g, σ_i, rfl, by simp [hlt_nt, SymVal.mkSym, hnb], hv_sym⟩
        · refine ⟨σ_g, rfl, by simp [hlt_nt, SymVal.mkSym, hb], fun hhead => ?_⟩
          obtain ⟨σ_i, rfl⟩ := projOutputDag_of_isSymProjHeadDag hp_inst hb hhead
          obtain ⟨σ_ext, hbor_ext⟩ := initExternDag_of_isSymProjHeadDag hext_el hb hhead
          exact ⟨σ_i, σ_ext, rfl, fun ρ hρ => hAext_i ρ _ (hbor_ext ρ hρ)⟩
      · intro rid vid htv hrid hvid
        subst htv
        have hlt_nr : rid < gs.numRegions := Nat.lt_of_lt_of_le hrid hval.1
        have hlt_nt : vid < gs.numTypes := Nat.lt_of_lt_of_le hvid hval.2.1
        have hτ_eq : gs.substSymTy ntc (.ref (.free rid) (.typeVar vid) .Mut) =
            .ref (gs.regSubst rid) (gs.tySubst vid) .Mut := by
          simp [GenSubst.mapRegionSingle, hlt_nr, hlt_nt]
        rw [hτ_eq] at hτ_inst hp_inst hext_el
        have hne_ρ' : gs.regSubst rid ≠ .erased := (hval.2.2.2.1 rid hrid).1
        have hτ_flat : ValidTyArgFlat krate opaqueAdts (gs.tySubst vid) := (hval.2.2.1 vid hvid).1
        obtain ⟨ℓ_g, σ_g, rfl⟩ := projOutputDag_of_refMut_noBor hp_gen (by simp [SymTy.hasBorrows])
        refine ⟨fun hnb => ?_, fun hb hnoSelf => ?_⟩
        · obtain ⟨ℓ_i, σ_i, rfl⟩ := projOutputDag_of_refMut_noBor hp_inst hnb
          exact ⟨ℓ_g, σ_g, ℓ_i, σ_i, rfl, by simp [hlt_nt, SymVal.mkSym, hnb], rfl⟩
        · obtain ⟨ℓ_i, σ_i, rfl⟩ := projOutputDag_of_refMut_bor hp_inst hb
          obtain ⟨ℓ_ext, σ_ext, houter_ext, hinner_ext⟩ := initExternDag_of_refMut_bor hext_el hb
          have hτ_mem : SymTy.ref (gs.regSubst rid) (gs.tySubst vid) .Mut ∈
              initResInst.info.sig.inputs := List.mem_of_getElem? hτ_inst
          have hρ'_act : gs.regSubst rid ∈ initResInst.info.sig.activeRegions :=
            SymFunSig.dagWellScoped_mem_activeRegions hscope_i hτ_mem
              (by simp [SymTy.allRegions]) hne_ρ'
          have hni_of_act : ∀ ρ ∈ activeRegionsOf (gs.tySubst vid),
              ρ ∈ initResInst.info.sig.nestedInnerRegions := by
            intro ρ hρ
            simp only [activeRegionsOf, mem_dedupRegions_iff, List.mem_filter, bne_iff_ne] at hρ
            have hρ_act : ρ ∈ initResInst.info.sig.activeRegions :=
              SymFunSig.dagWellScoped_mem_activeRegions hscope_i hτ_mem
                (by simp [SymTy.allRegions, hρ.1]) hρ.2
            have hcon := (SymTy.containsRegion_iff_mem_allRegions ρ (gs.tySubst vid)).mpr hρ.1
            have hcol := mem_collectNestedOuterRegions_of_flat hne_ρ' hnoSelf hb
              (initFinal_ValidTyArgFlat_nestedMutShapeOk hτ_flat) hcon
            have hne_b : (ρ != .erased) = true := by simp [hρ.2]
            have hout : gs.regSubst rid ∈ initResInst.info.sig.outerRegionsOfInner ρ := by
              simp only [SymFunSig.outerRegionsOfInner, List.mem_eraseDups, List.mem_append, List.mem_flatMap]
              exact Or.inl ⟨_, hτ_mem, hcol⟩
            have hnem : (initResInst.info.sig.outerRegionsOfInner ρ).isEmpty = false := by
              cases ho : initResInst.info.sig.outerRegionsOfInner ρ with
              | nil => rw [ho] at hout; cases hout
              | cons _ _ => rfl
            simp only [SymFunSig.nestedInnerRegions, List.mem_filter, SymFunSig.isNestedInnerRegion,
              hne_b, hnem, Bool.not_false, Bool.and_self]
            exact ⟨hρ_act, trivial⟩
          refine ⟨ℓ_g, σ_g, ℓ_i, σ_i, ℓ_ext, σ_ext, rfl, by simp [hlt_nt, SymVal.mkSym, hb], rfl,
            hAext_i (gs.regSubst rid) _ houter_ext, ?_, ?_, ?_⟩
          · intro ρ hρ
            exact ⟨hni_of_act ρ hρ,
              hAext_i ρ _ (hinner_ext ρ hρ).1,
              hPext_i ρ _ (hinner_ext ρ hρ).2⟩
          · rw [hΩi]; dsimp only [mkInitSymState]
            refine ⟨_, buildDagAbsList_mem_main (hcomplete _ hρ'_act), rfl, rfl, ?_⟩
            exact List.mem_append_left _ (hAext_i (gs.regSubst rid) _ houter_ext)
          · intro ρ hρ
            have hni := hni_of_act ρ hρ
            have hρ_act : ρ ∈ initResInst.info.sig.activeRegions :=
              initResInst.info.sig.nestedInnerRegions_subset ρ hni
            have hρ_ord := hcomplete ρ hρ_act
            rw [hΩi]; dsimp only [mkInitSymState]
            refine ⟨_, _, buildDagAbsList_mem_pipe hρ_ord hni, buildDagAbsList_mem_main hρ_ord,
              rfl, rfl, List.mem_append_left _ (hPext_i ρ _ (hinner_ext ρ hρ).2),
              rfl, rfl, List.mem_append_left _ (hAext_i ρ _ (hinner_ext ρ hρ).1)⟩

end InitSymFanout

/-! ## Section 4: Function Exit (`FinalSymDag`) Multi- & Repeated-Lifetime Fan-Out Lowering -/

section FinalSymFanout

/-! ### `RetProjDag` Lowering Under `ValidTySubstMulti` -/

theorem dagValMatchesErasedTy_sym_self (krate : Crate) (opaqueAdts : List TypeDeclId)
    (σ : SymId) (τ : SymTy) :
    dagValMatchesErasedTy krate opaqueAdts 32 (.sym σ τ) τ = true := by
  cases τ with
  | pattern _ _ =>
    rw [dagValMatchesErasedTy.eq_def]; dsimp only
    simp [SymTy.dagEqUpToErasedRegions]
  | _ =>
    rw [dagValMatchesErasedTy.eq_def]; dsimp only
    simp [SymTy.dagEqUpToErasedRegions]

/-- When `τ_T = gs.tySubst vid` is borrow-free (`τ_T.hasBorrows = false`), `substGSymVal gs ntc (.sym σ (.typeVar vid))`
    stays `.sym σ τ_T` and lowers via `RetProjDag.plain`. -/
theorem retProjDag_subst_typeVar_plain {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω' : SymState} {gs : GenSubst} {ntc : Nat} {vid : TypeVarId}
    (hvid : vid < gs.numTypes) (hnb : (gs.tySubst vid).hasBorrows = false) (σ : SymId) :
    let τ_T := gs.tySubst vid
    substGSymVal gs ntc (.sym σ (.typeVar vid)) = .sym σ τ_T ∧
    RetProjDag krate opaqueAdts Ω' τ_T (.sym σ τ_T) (fun _ => []) (fun _ => []) [] := by
  have hτ : gs.substSymTy ntc (.typeVar vid) = gs.tySubst vid := by simp [hvid]
  refine ⟨by simp [hτ, SymVal.mkSym, hnb], ?_⟩
  exact .plain hnb (by simp [SymVal.isOwnedReturned]) (by simp [SymVal.hasLoans])
    (by simp [SymVal.hasBorrows]) (dagValMatchesErasedTy_sym_self krate opaqueAdts σ (gs.tySubst vid))

/-- When `τ_T = gs.tySubst vid` is borrow-bearing with `isSymProjHeadDag = true` (`.adt`),
    `substGSymVal gs ntc (.sym σ (.typeVar vid))` upgrades to `.symB σ τ_T` and lowers via
    `RetProjDag.symProj`, emitting `[.projLoans σ τ_T [ρ]]` for every `ρ ∈ activeRegionsOf τ_T`. -/
theorem retProjDag_subst_typeVar_symProj {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω' : SymState} {gs : GenSubst} {ntc : Nat} {vid : TypeVarId}
    (hvid : vid < gs.numTypes) (hv : ValidTyArgFlat krate opaqueAdts (gs.tySubst vid))
    (hb : (gs.tySubst vid).hasBorrows = true)
    (hhead : (gs.tySubst vid).isSymProjHeadDag = true) (σ : SymId) :
    let τ_T := gs.tySubst vid
    substGSymVal gs ntc (.sym σ (.typeVar vid)) = .symB σ τ_T ∧
    RetProjDag krate opaqueAdts Ω' τ_T (.symB σ τ_T)
      (fun ρ => if ρ != .erased && τ_T.containsRegion ρ then [.projLoans σ τ_T [ρ]] else [])
      (fun _ => []) [] := by
  have hτ : gs.substSymTy ntc (.typeVar vid) = gs.tySubst vid := by simp [hvid]
  exact ⟨by simp [hτ, SymVal.mkSym, hb],
    .symProj hb (initFinal_ValidTyArgFlat_flatMut hv) hhead (initFinal_ValidTyArgFlat_noRefInRef hv)⟩

/-- When `&'rid mut vid` is instantiated at borrow-bearing `τ_T` (`ValidTyArgFlat`,
    `τ_T.containsRegion (gs.regSubst rid) = false`), `substGSymVal` upgrades
    `.borrowMut ℓ (.sym σ (.typeVar vid))` to `.borrowMut ℓ (.symB σ τ_T)` and lowers via
    `RetProjDag.refMutNestedSym`. -/
theorem retProjDag_subst_refMut_typeVar {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω' : SymState} {gs : GenSubst} {ntc : Nat} {rid : Nat} {vid : TypeVarId}
    (_hrid : rid < gs.numRegions) (hvid : vid < gs.numTypes)
    (hne : gs.regSubst rid ≠ .erased)
    (hv : ValidTyArgFlat krate opaqueAdts (gs.tySubst vid))
    (hb : (gs.tySubst vid).hasBorrows = true)
    (hnoSelf : (gs.tySubst vid).containsRegion (gs.regSubst rid) = false)
    (ℓ : LLBC.Loan) (σ : SymId) :
    let ρ' := gs.regSubst rid
    let τ_T := gs.tySubst vid
    substGSymVal gs ntc (.borrowMut ℓ (.sym σ (.typeVar vid))) = .borrowMut ℓ (.symB σ τ_T) ∧
    RetProjDag krate opaqueAdts Ω' (.ref ρ' τ_T .Mut) (.borrowMut ℓ (.symB σ τ_T))
      (fun ρ => (if ρ == ρ' then [.loanMut ℓ τ_T] else []) ++
                (if ρ != .erased && τ_T.containsRegion ρ then [.projLoans σ τ_T [ρ]] else []))
      (fun _ => []) [] := by
  have hτ : gs.substSymTy ntc (.typeVar vid) = gs.tySubst vid := by simp [hvid]
  have hsub : substGSymVal gs ntc (.borrowMut ℓ (.sym σ (.typeVar vid))) =
      .borrowMut ℓ (.symB σ (gs.tySubst vid)) := by
    simp [hτ, SymVal.mkSym, hb]
  exact ⟨hsub, .refMutNestedSym hne hb (initFinal_ValidTyArgFlat_nestedMutShapeOk hv)
    hnoSelf (initFinal_ValidTyArgFlat_dagNoSelfNestedMut hv) (initFinal_ValidTyArgFlat_noRefInRef hv)⟩

theorem dagAbsEntriesCrossDisj_projLoans_of_ne {σ₁ σ₂ : SymId} (hne : σ₁ ≠ σ₂)
    (τ₁ τ₂ : SymTy) :
    dagAbsEntriesCrossDisj
      (fun ρ => if ρ != .erased && τ₁.containsRegion ρ then [.projLoans σ₁ τ₁ [ρ]] else [])
      (fun ρ => if ρ != .erased && τ₂.containsRegion ρ then [.projLoans σ₂ τ₂ [ρ]] else []) := by
  intro ρ₁ ρ₂ e₁ he₁ e₂ he₂
  obtain rfl := mem_if_singleton_m32 he₁
  obtain rfl := mem_if_singleton_m32 he₂
  refine ⟨fun ℓ hl => by simp [mutLoansInAbsEntry] at hl,
    fun σ hproj t₂ R₂ hcon => ?_, fun ℓ s₁ s₂ hs₁ => by cases hs₁⟩
  rcases hproj with ⟨_, _, h1⟩; cases h1; cases hcon; exact hne rfl

theorem dagAbsEntriesCrossDisj_symProj_tail {σ : SymId} {τ : SymTy}
    {A_tail : RegionVar → List AbsProjEntry}
    (hf : ∀ ρ, ∀ e ∈ A_tail ρ, ∀ t R, e ≠ .projLoans σ t R) :
    dagAbsEntriesCrossDisj
      (fun ρ => if ρ != .erased && τ.containsRegion ρ then [.projLoans σ τ [ρ]] else [])
      A_tail := by
  intro ρ₁ ρ₂ e₁ he₁ e₂ he₂
  obtain rfl := mem_if_singleton_m32 he₁
  refine ⟨fun ℓ hl => by simp [mutLoansInAbsEntry] at hl,
    fun σ' ⟨_, _, h1⟩ t₂ R₂ h2 => by cases h1; exact hf ρ₂ e₂ he₂ t₂ R₂ h2,
    fun ℓ s₁ s₂ hs₁ => by cases hs₁⟩

theorem dagAppendDedupLoanShr_eq_append_of_no_loanShr (xs : List AbsProjEntry)
    {ys : List AbsProjEntry} (hno : ∀ e ∈ ys, ∀ ℓ s, e ≠ .loanShr ℓ s) :
    dagAppendDedupLoanShr xs ys = xs ++ ys := by
  dsimp only [dagAppendDedupLoanShr]
  congr 1
  apply List.filter_eq_self.mpr
  intro e he
  cases he' : e with
  | loanShr ℓ s => exact False.elim (hno e he ℓ s he')
  | _ => rfl

/-! ### `InternalLink` Lowering (`pipeLinks` / `outlLinks`) & 0-`HiTy` `.symProj` Preservation -/

/-- Lower a polymorphic `InternalLink` under `gs`:
    - `.mutLoan ℓ τ` becomes `.symProj (symForLoan ℓ) τ'` when `τ' := gs.substSymTy ntc τ`
      satisfies `τ'.hasBorrows = true` (emitting a 0-`HiTy` `.symProj` link whenever
      `isZeroHiTyLinkShape τ' = true`, or combining repeated-lifetime mutable slots via
      `combineTupleBackTy [ρ] τ'`), and remains `.mutLoan ℓ τ'` when `τ'.hasBorrows = false`;
    - `.symProj σ τ` becomes `.symProj σ (gs.substSymTy ntc τ)`. -/
def substGInternalLink (gs : GenSubst) (ntc : Nat) (symForLoan : LLBC.Loan → SymId) :
    InternalLink → InternalLink
  | .mutLoan ℓ τ =>
    let τ' := gs.substSymTy ntc τ
    if τ'.hasBorrows then .symProj (symForLoan ℓ) τ' else .mutLoan ℓ τ'
  | .symProj σ τ => .symProj σ (gs.substSymTy ntc τ)

/-- Lower a list of polymorphic `InternalLink`s and partition `.mutLoan` links strictly before
    `.symProj` links so `InternalLink.mutBeforeSymProjDag` is always preserved. -/
def lowerGenInternalLinks (gs : GenSubst) (ntc : Nat) (symForLoan : LLBC.Loan → SymId)
    (ls : List InternalLink) : List InternalLink :=
  let mapped := ls.map (substGInternalLink gs ntc symForLoan)
  mapped.filter (fun | .mutLoan _ _ => true | .symProj _ _ => false) ++
  mapped.filter (fun | .symProj _ _ => true | .mutLoan _ _ => false)

private theorem mutBeforeSymProjDag_append_of_mut_proj {muts projs : List InternalLink}
    (hm : ∀ l ∈ muts, ∃ ℓ τ, l = .mutLoan ℓ τ ∧ (!τ.hasBorrows || τ.nestedMutShapeOk) = true)
    (hp : ∀ l ∈ projs, ∃ σ τ, l = .symProj σ τ) :
    InternalLink.mutBeforeSymProjDag (muts ++ projs) = true := by
  induction muts with
  | nil =>
    cases projs with
    | nil => rfl
    | cons p ps =>
      obtain ⟨σ, τ, rfl⟩ := hp p (.head _)
      simp only [List.nil_append, InternalLink.mutBeforeSymProjDag, List.all_eq_true]
      intro q hq; obtain ⟨σ', τ', rfl⟩ := hp q (.tail _ hq); rfl
  | cons m ms ih =>
    obtain ⟨ℓ, τ, rfl, hok⟩ := hm m (.head _)
    simp only [List.cons_append, InternalLink.mutBeforeSymProjDag, Bool.and_eq_true]
    exact ⟨hok, ih (fun q hq => hm q (.tail _ hq))⟩

theorem lowerGenInternalLinks_mutBeforeSymProjDag (gs : GenSubst) (ntc : Nat)
    (symForLoan : LLBC.Loan → SymId) (ls : List InternalLink) :
    InternalLink.mutBeforeSymProjDag (lowerGenInternalLinks gs ntc symForLoan ls) = true := by
  dsimp only [lowerGenInternalLinks]
  refine mutBeforeSymProjDag_append_of_mut_proj ?_ ?_
  · intro l hl
    rw [List.mem_filter] at hl
    rcases hl with ⟨hmem, hpred⟩
    rcases List.mem_map.mp hmem with ⟨l₀, _, rfl⟩
    cases l₀ with
    | mutLoan ℓ τ =>
      by_cases hb : (gs.substSymTy ntc τ).hasBorrows = true
      · simp [substGInternalLink, hb] at hpred
      · have hnb : (gs.substSymTy ntc τ).hasBorrows = false := Bool.eq_false_iff.mpr hb
        exact ⟨ℓ, gs.substSymTy ntc τ, by simp [substGInternalLink, hnb], by simp [hnb]⟩
    | symProj σ τ => simp [substGInternalLink] at hpred
  · intro l hl
    rw [List.mem_filter] at hl
    rcases hl with ⟨hmem, hpred⟩
    rcases List.mem_map.mp hmem with ⟨l₀, _, rfl⟩
    cases l₀ with
    | mutLoan ℓ τ =>
      by_cases hb : (gs.substSymTy ntc τ).hasBorrows = true
      · exact ⟨symForLoan ℓ, gs.substSymTy ntc τ, by simp [substGInternalLink, hb]⟩
      · have hnb : (gs.substSymTy ntc τ).hasBorrows = false := Bool.eq_false_iff.mpr hb
        simp [substGInternalLink, hnb] at hpred
    | symProj σ τ => exact ⟨σ, gs.substSymTy ntc τ, rfl⟩

theorem substGInternalLink_slotTy_typeVar {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {vid : TypeVarId}
    (hvid : vid < gs.numTypes) (_hv : ValidTyArgFlat krate opaqueAdts (gs.tySubst vid))
    (symForLoan : LLBC.Loan → SymId) (ℓ : LLBC.Loan) (ρ : RegionVar) :
    let τ_T := gs.tySubst vid
    (τ_T.hasBorrows = false →
      InternalLink.slotTy ρ (substGInternalLink gs ntc symForLoan (.mutLoan ℓ (.typeVar vid))) =
        some τ_T.eraseSlotTy) ∧
    (τ_T.hasBorrows = true →
      InternalLink.slotTy ρ (substGInternalLink gs ntc symForLoan (.mutLoan ℓ (.typeVar vid))) =
        combineTupleBackTy [ρ] τ_T) := by
  have hτ : gs.substSymTy ntc (.typeVar vid) = gs.tySubst vid := by simp [hvid]
  refine ⟨fun hnb => ?_, fun hb => ?_⟩
  · simp [substGInternalLink, hτ, hnb, InternalLink.slotTy]
  · simp [substGInternalLink, hτ, hb, InternalLink.slotTy, combineTupleBackTy_eq_giveBackSlotTy?]

theorem substGInternalLink_slotTy_zeroHiTy {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {vid : TypeVarId}
    (hvid : vid < gs.numTypes) (hv : ValidTyArgFlat krate opaqueAdts (gs.tySubst vid))
    (hb : (gs.tySubst vid).hasBorrows = true)
    (hz : isZeroHiTyLinkShape (gs.tySubst vid) = true)
    (symForLoan : LLBC.Loan → SymId) (ℓ : LLBC.Loan) (ρ : RegionVar) :
    InternalLink.slotTy ρ (substGInternalLink gs ntc symForLoan (.mutLoan ℓ (.typeVar vid))) = none := by
  rw [(substGInternalLink_slotTy_typeVar hvid hv symForLoan ℓ ρ).2 hb]
  exact hv.combineTupleBackTy_eq_none_of_isZeroHiTyLinkShape hz [ρ]

theorem dagRetEntriesDisjLinks_lowerGenInternalLinks (gs : GenSubst) (ntc : Nat)
    (symForLoan : LLBC.Loan → SymId) (es : List AbsProjEntry) (ls : List InternalLink)
    (hmut : ∀ ℓ τ, .mutLoan ℓ τ ∈ ls → ℓ ∉ es.flatMap mutLoansInAbsEntry)
    (hproj : ∀ σ τ, .symProj σ τ ∈ ls →
      σ ∉ es.filterMap (fun | .projLoans σ' _ _ => some σ' | _ => none))
    (hf : ∀ ℓ τ, .mutLoan ℓ τ ∈ ls → (gs.substSymTy ntc τ).hasBorrows = true →
      symForLoan ℓ ∉ es.filterMap (fun | .projLoans σ' _ _ => some σ' | _ => none)) :
    dagRetEntriesDisjLinks es (lowerGenInternalLinks gs ntc symForLoan ls) = true := by
  simp only [dagRetEntriesDisjLinks, List.all_eq_true]
  intro lk hlk
  dsimp only [lowerGenInternalLinks] at hlk
  rcases List.mem_append.mp hlk with h1 | h2
  · rcases List.mem_filter.mp h1 with ⟨hm, _⟩
    rcases List.mem_map.mp hm with ⟨l₀, hl₀, rfl⟩
    cases l₀ with
    | mutLoan ℓ τ =>
      by_cases hb : (gs.substSymTy ntc τ).hasBorrows = true
      · simp only [substGInternalLink, hb, ↓reduceIte, Bool.not_eq_true']
        rw [Bool.eq_false_iff]; intro hc
        obtain ⟨x, hx, hcon⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp hc)
        cases x with
        | projLoans σ' t' rs' =>
          simp only at hcon; cases hcon
          exact hf ℓ τ hl₀ hb (List.mem_filterMap.mpr ⟨.projLoans (symForLoan ℓ) t' rs', hx, rfl⟩)
        | _ => simp at hcon
      · have hnb : (gs.substSymTy ntc τ).hasBorrows = false := Bool.eq_false_iff.mpr hb
        simp only [substGInternalLink, hnb, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
        rw [Bool.eq_false_iff]; intro hc
        exact hmut ℓ τ hl₀ (List.contains_iff_mem.mp hc)
    | symProj σ τ =>
      simp only [substGInternalLink, Bool.not_eq_true']
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨x, hx, hcon⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp hc)
      cases x with
      | projLoans σ' t' rs' =>
        simp only at hcon; cases hcon
        exact hproj σ τ hl₀ (List.mem_filterMap.mpr ⟨.projLoans σ t' rs', hx, rfl⟩)
      | _ => simp at hcon
  · rcases List.mem_filter.mp h2 with ⟨hm, _⟩
    rcases List.mem_map.mp hm with ⟨l₀, hl₀, rfl⟩
    cases l₀ with
    | mutLoan ℓ τ =>
      by_cases hb : (gs.substSymTy ntc τ).hasBorrows = true
      · simp only [substGInternalLink, hb, ↓reduceIte, Bool.not_eq_true']
        rw [Bool.eq_false_iff]; intro hc
        obtain ⟨x, hx, hcon⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp hc)
        cases x with
        | projLoans σ' t' rs' =>
          simp only at hcon; cases hcon
          exact hf ℓ τ hl₀ hb (List.mem_filterMap.mpr ⟨.projLoans (symForLoan ℓ) t' rs', hx, rfl⟩)
        | _ => simp at hcon
      · have hnb : (gs.substSymTy ntc τ).hasBorrows = false := Bool.eq_false_iff.mpr hb
        simp only [substGInternalLink, hnb, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
        rw [Bool.eq_false_iff]; intro hc
        exact hmut ℓ τ hl₀ (List.contains_iff_mem.mp hc)
    | symProj σ τ =>
      simp only [substGInternalLink, Bool.not_eq_true']
      rw [Bool.eq_false_iff]; intro hc
      obtain ⟨x, hx, hcon⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp hc)
      cases x with
      | projLoans σ' t' rs' =>
        simp only at hcon; cases hcon
        exact hproj σ τ hl₀ (List.mem_filterMap.mpr ⟨.projLoans σ t' rs', hx, rfl⟩)
      | _ => simp at hcon

/-! ### Computable Exit Validator `checkSubstGFinalSymDag?` & Soundness -/

/-- Computable validator for instantiated generic `FinalSymDag` exit states (`canEnd = false`),
    checking `ValidTySubstMulti`, `canEnd = false` on all abstractions, and `checkFinalSymDag?`. -/
def checkSubstGFinalSymDag? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (generics : GenericParams) (callerOutlives : List (RegionVar × RegionVar))
    (gs : GenSubst) (carrierPairs : List (Nat × TypeVarId) := [])
    (initResInst : InitSymResult) (Ω' : SymState) (fuel : Nat := 32) :
    Option (SymState × FinalSymContract) :=
  if !checkValidTySubstMulti krate opaqueAdts generics callerOutlives gs carrierPairs fuel then none
  else if !Ω'.abs.all (fun A => !A.canEnd) then none
  else checkFinalSymDag? krate initResInst Ω' opaqueAdts

theorem checkSubstGFinalSymDag?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {generics : GenericParams} {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)}
    {initResInst : InitSymResult} {Ω' Ω_fin : SymState} {fuel : Nat}
    {contract : FinalSymContract}
    (h : checkSubstGFinalSymDag? krate opaqueAdts generics callerOutlives gs carrierPairs
      initResInst Ω' fuel = some (Ω_fin, contract)) :
    ValidTySubstMulti krate opaqueAdts generics callerOutlives gs carrierPairs ∧
    (∀ A ∈ Ω'.abs, A.canEnd = false) ∧
    (∀ A ∈ Ω_fin.abs, A.canEnd = false) ∧
    FinalSymDag krate initResInst Ω' opaqueAdts Ω_fin contract := by
  dsimp only [checkSubstGFinalSymDag?] at h
  cases hv : checkValidTySubstMulti krate opaqueAdts generics callerOutlives gs carrierPairs fuel with
  | false => simp [hv] at h
  | true =>
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hce : Ω'.abs.all (fun A => !A.canEnd) with
    | false => simp [hce] at h
    | true =>
      simp only [hce, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hfin := checkFinalSymDag?_sound h
      have hcan' : ∀ A ∈ Ω'.abs, A.canEnd = false := by
        intro A hA
        have := List.all_eq_true.mp hce A hA
        simpa using this
      have hcanFin : ∀ A ∈ Ω_fin.abs, A.canEnd = false := by
        cases hfin with
        | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hfin_eq _ =>
          intro A hA
          rw [hfin_eq] at hA
          dsimp only [mkFinalSymState] at hA
          rcases buildDagAbsList_mem_cases hA with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      exact ⟨checkValidTySubstMulti_sound hv, hcan', hcanFin, hfin⟩

end FinalSymFanout

/-! ## Section 5: Kernel-Checked `private example` Canaries (`by cbv`, NO `#check`!) -/

section FanoutCanaries

private def emptyTestCrate : Crate :=
  { crateName := "m32_test"
    targets := []
    typeDecls := #[]
    funDecls := #[]
    globalDecls := #[]
    traitDecls := #[]
    traitImpls := #[] }

private abbrev cU32 : SymTy := .scalar (.Integer (.Unsigned .U32))
private abbrev cU64 : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev cU32LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U32))
private abbrev cU64LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev cr0 : RegionVar := .free 0
private abbrev cr2 : RegionVar := .free 2
private abbrev cr3 : RegionVar := .free 3
private abbrev r0LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 0, isFree := true }
private abbrev r2LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 2, isFree := true }
private abbrev r3LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 3, isFree := true }

private abbrev idGenGenerics : GenericParams :=
  { numRegions := 0, numTypes := 1, numConsts := 0, numTraitClauses := 0 }

private abbrev swapGenGenerics : GenericParams :=
  { numRegions := 1
    numTypes := 1
    numConsts := 0
    numTraitClauses := 0
    typesOutlive := [(.TypeVar { depth := 0, id := 0, isFree := true },
                      .Var { depth := 0, id := 0, isFree := true })] }

-- Canary 1: `id<T>(x: T) -> T` instantiated at repeated-lifetime `T = (&'2 mut u32, &'2 mut u64)`
-- verifies concrete `mkInitSymResult?` (`canEnd = false`), `combineTupleBackTy [cr2] T = some (u32, u64)`,
-- and `checkFinalSymDag?` / `checkSubstGFinalSymDag?` returning a `2`-component back closure on `'2`.
private def idInstMutTupleFd : FunDecl :=
  let pairLLBC : MiniRust.LLBC.Reg.Ty :=
    .Adt ⟨0, ⟨[.Ref cU32LLBC .Mut r2LLBC, .Ref cU64LLBC .Mut r2LLBC], [], [], []⟩, some (.Tuple 2)⟩
  { id := 0, itemMeta := { name := "id_mut_pair", shortName := "id_mut_pair" }
    generics := { numRegions := 3 }
    signature := { inputs := [pairLLBC], output := pairLLBC } }

private def testCanary1 : Bool :=
  let T : SymTy := .tuple [.ref cr2 cU32 .Mut, .ref cr2 cU64 .Mut]
  let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
  if combineTupleBackTy [cr2] T != some (.tuple [cU32, cU64]) then false
  else match mkInitSymResult? emptyTestCrate idInstMutTupleFd with
  | none => false
  | some initRes =>
    let allNoEnd := initRes.state.abs.all (fun A => !A.canEnd)
    let vRet := SymVal.tuple [.borrowMut 3 (.sym 1 cU32), .borrowMut 4 (.sym 2 cU64)]
    let Ω' : SymState :=
      { locals := ((∅ : Std.ExtTreeMap LocalId LocalSlot compare)
          |>.insert 0 (.live vRet)
          |>.insert 1 (.live (.bot T)))
        anons := ∅, staticLoans := ∅
        abs :=
          [ { id := 0, regions := [.free 0], parents := [], entries := [], canEnd := false },
            { id := 1, regions := [.free 1], parents := [], entries := [], canEnd := false },
            { id := 2, regions := [cr2], parents := [],
              entries := [.loanMut 3 cU32, .loanMut 4 cU64] ++ initRes.extEntries cr2,
              canEnd := false } ] }
    match checkSubstGFinalSymDag? emptyTestCrate [] idGenGenerics [] gs [] initRes Ω' with
    | none => false
    | some (_, contract) =>
      allNoEnd &&
      contract.retVal == vRet &&
      match contract.backClosures.find? (fun bc => bc.region == cr2) with
      | some bc => bc.inSlotTys == [cU32, cU64] && bc.outSlotTys == [cU32, cU64]
      | none => false

private example : testCanary1 = true := by cbv

-- Canary 2: `id<T>(x: T) -> T` instantiated at shared repeated-lifetime pair `T = (&'2 u32, &'2 u64)`
-- verifies `isZeroHiTyLinkShape T = true`, `combineTupleBackTy [cr2] T = none` (`0` `HiTy` back slots),
-- `InternalLink.slotTy cr2 (.symProj 1 T) = none`, and `checkSubstGFinalSymDag?` succeeding with `0` `HiTy` slots.
private def idInstShrTupleFd : FunDecl :=
  let pairLLBC : MiniRust.LLBC.Reg.Ty :=
    .Adt ⟨0, ⟨[.Ref cU32LLBC .Shared r2LLBC, .Ref cU64LLBC .Shared r2LLBC], [], [], []⟩, some (.Tuple 2)⟩
  { id := 1, itemMeta := { name := "id_shr_pair", shortName := "id_shr_pair" }
    generics := { numRegions := 3 }
    signature := { inputs := [pairLLBC], output := pairLLBC } }

private def testCanary2 : Bool :=
  let T : SymTy := .tuple [.ref cr2 cU32 .Shared, .ref cr2 cU64 .Shared]
  let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
  if !isZeroHiTyLinkShape T then false
  else if combineTupleBackTy [cr2] T != none then false
  else if InternalLink.slotTy cr2 (.symProj 1 T) != none then false
  else match mkInitSymResult? emptyTestCrate idInstShrTupleFd with
  | none => false
  | some initRes =>
    let allNoEnd := initRes.state.abs.all (fun A => !A.canEnd)
    let vRet := SymVal.tuple [.borrowShr 3 cU32, .borrowShr 4 cU64]
    let Ω' : SymState :=
      { locals := ((∅ : Std.ExtTreeMap LocalId LocalSlot compare)
          |>.insert 0 (.live vRet)
          |>.insert 1 (.live (.bot T)))
        anons := ∅, staticLoans := ∅
        abs :=
          [ { id := 0, regions := [.free 0], parents := [], entries := [], canEnd := false },
            { id := 1, regions := [.free 1], parents := [], entries := [], canEnd := false },
            { id := 2, regions := [cr2], parents := [],
              entries := [.loanShr 3 (.sym 1 cU32), .loanShr 4 (.sym 2 cU64)] ++ initRes.extEntries cr2,
              canEnd := false } ] }
    match checkSubstGFinalSymDag? emptyTestCrate [] idGenGenerics [] gs [] initRes Ω' with
    | none => false
    | some (_, contract) =>
      allNoEnd &&
      contract.retVal == vRet &&
      match contract.backClosures.find? (fun bc => bc.region == cr2) with
      | some bc => bc.inSlotTys == [] && bc.outSlotTys == []
      | none => false

private example : testCanary2 = true := by cbv

-- Canary 3: `swap<'0, T>(x: &'0 mut T, y: &'0 mut T)` instantiated at `T = (&'2 mut u32, &'3 mut u64)`
-- (`'2 : '0`, `'3 : '0`) verifies `(pipe_'2, main_'2, pipe_'3, main_'3, main_'0)` `mkInitSymResult?`
-- (`canEnd = false`) and `checkFinalSymDag?` / `checkSubstGFinalSymDag?`!
private def swapInstFd : FunDecl :=
  let pairLLBC : MiniRust.LLBC.Reg.Ty :=
    .Adt ⟨0, ⟨[.Ref cU32LLBC .Mut r2LLBC, .Ref cU64LLBC .Mut r3LLBC], [], [], []⟩, some (.Tuple 2)⟩
  let refPairLLBC : MiniRust.LLBC.Reg.Ty := .Ref pairLLBC .Mut r0LLBC
  { id := 2, itemMeta := { name := "swap_inst", shortName := "swap_inst" }
    generics :=
      { numRegions := 4
        regionsOutlive := [(r2LLBC, r0LLBC), (r3LLBC, r0LLBC)] }
    signature := { inputs := [refPairLLBC, refPairLLBC], output := .Adt ⟨0, ⟨[], [], [], []⟩, some (.Tuple 0)⟩ } }

private def testCanary3 : Bool :=
  let T : SymTy := .tuple [.ref cr2 cU32 .Mut, .ref cr3 cU64 .Mut]
  let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => cr0, tySubst := fun _ => T }
  if combineTupleBackTy [cr2] T != some cU32 || combineTupleBackTy [cr3] T != some cU64 then false
  else match mkInitSymResult? emptyTestCrate swapInstFd with
  | none => false
  | some initRes =>
    let allNoEnd := initRes.state.abs.all (fun A => !A.canEnd)
    let hasMain0 := initRes.state.abs.any (fun A => A.regions == [cr0] && !A.canEnd)
    let hasPipe2 := initRes.pipeAbsIds.any (fun p => p.1 == cr2)
    let hasPipe3 := initRes.pipeAbsIds.any (fun p => p.1 == cr3)
    let pipeLinks : RegionVar → List InternalLink := fun ρ =>
      if ρ == cr2 || ρ == cr3 then [.symProj 3 T, .symProj 4 T] else []
    let Ω' : SymState :=
      { locals := ((∅ : Std.ExtTreeMap LocalId LocalSlot compare)
          |>.insert 0 (.live .unit)
          |>.insert 1 (.live (.bot (.ref cr0 T .Mut)))
          |>.insert 2 (.live (.bot (.ref cr0 T .Mut))))
        anons := ∅, staticLoans := ∅
        abs := buildDagAbsList initRes.info initRes.mainAbsIds initRes.pipeAbsIds
          (finalPipeEntries initRes (fun _ => []) pipeLinks)
          (finalMainEntries initRes (fun _ => []) pipeLinks (fun _ => []))
          false }
    match checkSubstGFinalSymDag? emptyTestCrate [] swapGenGenerics [(cr2, cr0), (cr3, cr0)] gs [(0, 0)] initRes Ω' with
    | none => false
    | some (_, contract) =>
      allNoEnd && hasMain0 && hasPipe2 && hasPipe3 &&
      contract.retVal == .unit &&
      (contract.backClosures.any fun bc => bc.region == cr2 && bc.isPipe && bc.outSlotTys == [cU32, cU32]) &&
      (contract.backClosures.any fun bc => bc.region == cr3 && bc.isPipe && bc.outSlotTys == [cU64, cU64])

private example : testCanary3 = true := by cbv

end FanoutCanaries

end Gen

end Aeneas.Sym
