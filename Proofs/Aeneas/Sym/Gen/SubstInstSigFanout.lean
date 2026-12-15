import Proofs.Aeneas.Sym.Gen.SubstCoreFanout
import Proofs.Aeneas.Sym.DagAndSig

/-!
# Generic Signature Instantiation, DAG Acyclicity, Residual Slot Lowering, & Layer-1 Agreement (`Aeneas.Sym.Gen.SubstInstSigFanout`)

Implements `M29` (`AENEAS_LLBC_PORT_PLAN.md` `§5.4`, `§7.2`, `[AU-3]`) over
`Proofs.Aeneas.Sym.Gen.SubstCoreFanout` (`M28` + `M27`) and `Proofs.Aeneas.Sym.DagAndSig`
(`M20` + `M06`):

1. **Section 1 — Mode-2 Signature Lowering (`substGSymFunSig` & Carrier/Nested Outlives Synthesis)**:
   - `substGSymFunSig`, `substGExtraLocals`, `instSigGRegions`, `instSigGOutlives`,
     `instSigGCarrierPairsOfTy`, `instSigGNested2OutlivesOfTy`, `dedupOutlives`.
   - `Nodup` and `.erased`-freedom invariants on `sig'.regions`, `sig'.activeRegions`, and
     `sig'.outlives`, plus Mode-1 region/outlives graph isomorphism (`substGSymFunSig_mode1` and
     `outlivesClos_substGSymFunSig_mode1_iff`).
2. **Section 2 — Acyclicity, `isDag = true`, & Well-Scopedness Under `ValidTySubstMulti` / `ValidTySubstNested2`**:
   - `OutlivesAcyclic sig'.outlives`, `ValidTyArgFlat.dagNoSelfNestedMut`,
     `ValidTyArgNested2.dagNoSelfNestedMut`, `dagNoSelfNestedMut_substSymTy`.
   - Finite-DAG Kahn peeling completeness (`isOutlivesDag_of_outlivesAcyclic`,
     `isDagSig_of_justified`, `substGSymFunSig_isDag_of_valid`),
     `dagWellScopedFor_substGSymFunSig`, and computable `checkSubstGSigIsDag` /
     `checkSubstGSigIsDag_sound`.
3. **Section 3 — Residual Borrow Slot Lowering (`remSlotTys`, `remEdgeSlotTys`, & Per-Region Give-Back Slot Mapping)**:
   - `SymTy.eraseSlotTy_substRegion`, `GenSubst.hasBorrows_substSymTy_false`, whole-slot-first
     `subtractSlotTys` preservation, and per-region slot characterizations across borrow-free `T = U`,
     flat/repeated-lifetime `T = (&'2 mut U, &'2 mut V)`, shared-only `isZeroHiTyLinkShape`
     `T = (&'2 U, &'2 V)`, and 2-tier nested `T = &'2 mut (&'3 mut U)`.
4. **Section 4 — Layer-1 `evalHiCarrier` Agreement & Kernel-Checked `cbv` Canaries**:
   - `evalHiCarrier_substSymTy` (for Mode-1 region/borrow-free type arguments) and 4
     kernel-checked `private example` (`by cbv`) canaries.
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

/-! ## Internal List & `GenSubst` Helpers -/

section Helpers

private theorem map_attach_eq_sig.{u, v} {α : Type u} {β : Type v} (xs : List α) (g : α → β) :
    xs.attach.map (fun x => g x.val) = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]; exact congrArg (g x :: ·) ih

private theorem flatMap_attach_eq_sig {α β : Type} (xs : List α) (g : α → List β) :
    xs.attach.flatMap (fun x => g x.val) = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]; exact congrArg (g x ++ ·) ih

private theorem all_attach_eq_sig {α : Type} (xs : List α) (p : α → Bool) :
    xs.attach.all (fun x => p x.val) = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.all_cons, List.all_cons, List.all_map]; exact congrArg (p x && ·) ih

private theorem any_attach_eq_sig {α : Type} (xs : List α) (p : α → Bool) :
    xs.attach.any (fun x => p x.val) = xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.any_cons, List.any_cons, List.any_map]; exact congrArg (p x || ·) ih

private theorem flatMap_eq_of_mem_sig {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons]; rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem flatMap_attach_snd_sig {α β γ : Type} (xs : List (α × β)) (g : β → List γ) :
    xs.attach.flatMap (fun p => g p.val.2) = xs.flatMap (fun p => g p.2) := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]; exact congrArg (g p.2 ++ ·) ih

private theorem filter_length_lt_of_mem_false {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {m : α}, m ∈ xs → p m = false → (xs.filter p).length < xs.length
  | [], _, hm, _ => by cases hm
  | _ :: xs, m, hm, hpm => by
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hm with rfl | hm'
    · simp only [hpm, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (List.length_filter_le p xs)
    · have ih := filter_length_lt_of_mem_false p hm' hpm; split <;> simp only [List.length_cons] <;> omega

private theorem findSome?_attach_eq {α β : Type} (xs : List α) (fn : α → Option β) :
    (xs.attach.findSome? fun p => fn p.1) = xs.findSome? fn := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.findSome?_cons, List.findSome?_cons, List.findSome?_map]
    cases fn x with
    | none => exact ih
    | some _ => rfl

private def localSubstRegArg (regArgs : List RegionVar) : RegionVar → RegionVar
  | .free id => (regArgs[id]?).getD (.free id)
  | .bound 0 id => (regArgs[id]?).getD (.bound 0 id)
  | r => r

theorem GenSubst.getElem?_regArgs (gs : GenSubst) (rid : Nat) :
    gs.regArgs[rid]? = if rid < gs.numRegions then some (gs.regSubst rid) else none := by
  dsimp only [GenSubst.regArgs]
  by_cases h : rid < gs.numRegions
  · rw [List.getElem?_map, List.getElem?_range h]; simp [h]
  · rw [List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt h)]; simp [h]

theorem GenSubst.getElem?_tyArgs (gs : GenSubst) (vid : TypeVarId) :
    gs.tyArgs[vid]? = if vid < gs.numTypes then some (gs.tySubst vid) else none := by
  dsimp only [GenSubst.tyArgs]
  by_cases h : vid < gs.numTypes
  · rw [List.getElem?_map, List.getElem?_range h]; simp [h]
  · rw [List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt h)]; simp [h]

theorem GenSubst.getElem?_trArgs (gs : GenSubst) (ntc : Nat) (cid : TraitClauseId) :
    (gs.trArgs ntc)[cid]? = if cid < ntc then some (gs.traitSubst cid) else none := by
  dsimp only [GenSubst.trArgs]
  by_cases h : cid < ntc
  · rw [List.getElem?_map, List.getElem?_range h]; simp [h]
  · rw [List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; exact Nat.le_of_not_lt h)]; simp [h]

private theorem localSubstRegArg_substBodyRegion (gs : GenSubst) (r : RegionVar) :
    localSubstRegArg gs.regArgs (gs.substBodyRegion r) = gs.mapRegionSingle r := by
  cases r with
  | free rid => simp only [GenSubst.substBodyRegion, localSubstRegArg, GenSubst.mapRegionSingle, gs.getElem?_regArgs]; split <;> rfl
  | bound d rid => cases d with
    | zero => simp only [GenSubst.substBodyRegion, localSubstRegArg, GenSubst.mapRegionSingle, gs.getElem?_regArgs]; split <;> rfl
    | succ _ => rfl
  | body _ | erased => rfl

@[simp] theorem GenSubst.substSymTy_scalar (gs : GenSubst) (ntc : Nat) (s : ScalarTy) :
    gs.substSymTy ntc (.scalar s) = .scalar s := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem GenSubst.substSymTy_never (gs : GenSubst) (ntc : Nat) :
    gs.substSymTy ntc .never = .never := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem GenSubst.substSymTy_tuple (gs : GenSubst) (ntc : Nat) (elems : List SymTy) :
    gs.substSymTy ntc (.tuple elems) = .tuple (elems.map (gs.substSymTy ntc)) := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, map_attach_eq_sig, List.map_map]; rfl
@[simp] theorem GenSubst.substSymTy_array (gs : GenSubst) (ntc : Nat) (elem : SymTy) (len : Nat) :
    gs.substSymTy ntc (.array elem len) = .array (gs.substSymTy ntc elem) len := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem GenSubst.substSymTy_slice (gs : GenSubst) (ntc : Nat) (elem : SymTy) :
    gs.substSymTy ntc (.slice elem) = .slice (gs.substSymTy ntc elem) := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem GenSubst.substSymTy_box (gs : GenSubst) (ntc : Nat) (inner : SymTy) :
    gs.substSymTy ntc (.box inner) = .box (gs.substSymTy ntc inner) := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem GenSubst.substSymTy_rawPtr (gs : GenSubst) (ntc : Nat) (inner : SymTy) (k : RefKind) :
    gs.substSymTy ntc (.rawPtr inner k) = .rawPtr (gs.substSymTy ntc inner) k := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem GenSubst.substSymTy_pattern (gs : GenSubst) (ntc : Nat) (base : SymTy) (pat : TcbTypePattern) :
    gs.substSymTy ntc (.pattern base pat) = .pattern (gs.substSymTy ntc base) pat := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]

theorem GenSubst.substSymTy_ref (gs : GenSubst) (ntc : Nat) (ρ : RegionVar) (inner : SymTy) (k : RefKind) :
    gs.substSymTy ntc (.ref ρ inner k) = .ref (gs.mapRegionSingle ρ) (gs.substSymTy ntc inner) k := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
  congr 1; rw [← localSubstRegArg_substBodyRegion gs ρ]
  cases ρ with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl

theorem GenSubst.substSymTy_typeVar (gs : GenSubst) (ntc : Nat) {vid : TypeVarId} (hvid : vid < gs.numTypes) :
    gs.substSymTy ntc (.typeVar vid) = gs.tySubst vid := by
  simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, gs.getElem?_tyArgs, hvid]

@[simp] theorem GenSubst.substSymTy_fnPtr (gs : GenSubst) (ntc : Nat) (inputs : List SymTy) (output : SymTy) :
    gs.substSymTy ntc (.fnPtr inputs output) = .fnPtr (inputs.map (gs.substSymTy ntc)) (gs.substSymTy ntc output) := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, map_attach_eq_sig, List.map_map]; rfl

@[simp] theorem GenSubst.substSymTy_traitType (gs : GenSubst) (ntc : Nat) (tr : SymTraitRef) (aid : AssocTypeId) :
    gs.substSymTy ntc (.traitType tr aid) =
      .traitType ((tr.substRegion gs.substBodyRegion).substGenerics gs.regArgs gs.tyArgs (gs.trArgs ntc)) aid := by
  simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]

end Helpers

/-! ## Section 1: Mode-2 Signature Lowering (`substGSymFunSig` & Carrier/Nested Outlives Synthesis) -/

section SignatureLowering

/-- Order-preserving duplicate removal on `List (RegionVar × RegionVar)`. -/
def dedupOutlivesAux (seen : List (RegionVar × RegionVar)) :
    List (RegionVar × RegionVar) → List (RegionVar × RegionVar)
  | [] => []
  | p :: ps => if seen.contains p then dedupOutlivesAux seen ps else p :: dedupOutlivesAux (p :: seen) ps

/-- Order-preserving duplicate removal on `List (RegionVar × RegionVar)`. -/
def dedupOutlives (ols : List (RegionVar × RegionVar)) : List (RegionVar × RegionVar) :=
  dedupOutlivesAux [] ols

@[simp] theorem dedupOutlives_nil : dedupOutlives [] = [] := rfl

theorem mem_dedupOutlivesAux_iff (seen : List (RegionVar × RegionVar))
    (ols : List (RegionVar × RegionVar)) (p : RegionVar × RegionVar) :
    p ∈ dedupOutlivesAux seen ols ↔ p ∈ ols ∧ p ∉ seen := by
  induction ols generalizing seen with
  | nil => simp [dedupOutlivesAux]
  | cons x xs ih =>
    dsimp only [dedupOutlivesAux]
    by_cases hseen : seen.contains x = true
    · have hxm : x ∈ seen := List.contains_iff_mem.mp hseen
      simp only [hseen, ↓reduceIte, ih, List.mem_cons]
      exact ⟨fun ⟨hx, hnot⟩ => ⟨Or.inr hx, hnot⟩,
        fun ⟨hm, hnot⟩ => ⟨hm.elim (fun h => absurd (h ▸ hxm) hnot) id, hnot⟩⟩
    · have hsf : seen.contains x = false := Bool.eq_false_iff.mpr hseen
      have hxnm : x ∉ seen := fun h => hseen (List.contains_iff_mem.mpr h)
      simp only [hsf, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun hm => hm.elim (fun h => ⟨Or.inl h, h ▸ hxnm⟩) (fun ⟨hx, hnot⟩ => ⟨Or.inr hx, fun h' => hnot (Or.inr h')⟩),
        fun ⟨hm, hnot⟩ => hm.elim Or.inl (fun hx => if hpx : p = x then Or.inl hpx else Or.inr ⟨hx, fun h' => h'.elim hpx hnot⟩)⟩

@[simp] theorem mem_dedupOutlives_iff (ols : List (RegionVar × RegionVar)) (p : RegionVar × RegionVar) :
    p ∈ dedupOutlives ols ↔ p ∈ ols := by simp [dedupOutlives, mem_dedupOutlivesAux_iff]

theorem dedupOutlivesAux_nodup (seen : List (RegionVar × RegionVar)) (ols : List (RegionVar × RegionVar)) :
    (dedupOutlivesAux seen ols).Nodup := by
  induction ols generalizing seen with
  | nil => exact .nil
  | cons x xs ih =>
    dsimp only [dedupOutlivesAux]; split
    · exact ih seen
    · exact List.nodup_cons.mpr ⟨fun hm => ((mem_dedupOutlivesAux_iff (x :: seen) xs x).mp hm).2 List.mem_cons_self, ih (x :: seen)⟩

theorem dedupOutlives_nodup (ols : List (RegionVar × RegionVar)) : (dedupOutlives ols).Nodup :=
  dedupOutlivesAux_nodup [] ols

private theorem dedupRegionsAux_append_subset_eq (seen xs ys : List RegionVar)
    (hnd : xs.Nodup) (hdisj : ∀ r ∈ xs, r ∉ seen) (hsub : ∀ r ∈ ys, r ∈ xs ∨ r ∈ seen) :
    dedupRegionsAux seen (xs ++ ys) = xs := by
  induction xs generalizing seen with
  | nil =>
    simp only [List.nil_append]
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      have hy : y ∈ seen := (hsub y (.head _)).elim (fun h => by cases h) id
      simp only [dedupRegionsAux, List.contains_iff_mem.mpr hy, ↓reduceIte]; exact ih (fun r hr => hsub r (.tail _ hr))
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have hxn : x ∉ seen := hdisj x (.head _)
    have hbf : seen.contains x = false := Bool.eq_false_iff.mpr fun hc => hxn (List.contains_iff_mem.mp hc)
    simp only [List.cons_append, dedupRegionsAux, hbf, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and]
    exact ih (x :: seen) hnd.2
      (fun r hr hm => (List.mem_cons.mp hm).elim (fun h => hnd.1 (h ▸ hr)) (hdisj r (.tail _ hr)))
      (fun r hr => (hsub r hr).elim (fun hm => (List.mem_cons.mp hm).elim (fun h => Or.inr (h ▸ .head _)) Or.inl)
        (fun hm => Or.inr (.tail _ hm)))

private theorem dedupOutlivesAux_eq_self_of_nodup (seen ols : List (RegionVar × RegionVar))
    (hnd : ols.Nodup) (hdisj : ∀ p ∈ ols, p ∉ seen) : dedupOutlivesAux seen ols = ols := by
  induction ols generalizing seen with
  | nil => rfl
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd; have hxn : x ∉ seen := hdisj x (.head _)
    have hbf : seen.contains x = false := Bool.eq_false_iff.mpr fun hc => hxn (List.contains_iff_mem.mp hc)
    dsimp only [dedupOutlivesAux]; rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and]
    exact ih (x :: seen) hnd.2 fun p hp hm => (List.mem_cons.mp hm).elim (fun h => hnd.1 (h ▸ hp)) (hdisj p (.tail _ hp))

/-- Extract `(rid, vid)` carrier-outlives pairs whenever `.ref (.free rid) inner _` (or
    `.bound 0 rid`) inside `τ` carries `.typeVar vid`. -/
def instSigGCarrierPairsOfTy : SymTy → List (Nat × TypeVarId)
  | .tuple elems => elems.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he; instSigGCarrierPairsOfTy e
  | .array elem _ | .slice elem | .box elem | .rawPtr elem _ | .pattern elem _ => instSigGCarrierPairsOfTy elem
  | .ref (.free rid) inner _ | .ref (.bound 0 rid) inner _ => (inner.allTypeVars.map (rid, ·)) ++ instSigGCarrierPairsOfTy inner
  | .ref _ inner _ => instSigGCarrierPairsOfTy inner
  | .adt id rs ts cs trs => ts.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he; instSigGCarrierPairsOfTy e
  | .fnPtr inputs output =>
      (inputs.attach.flatMap fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he; instSigGCarrierPairsOfTy e) ++
      instSigGCarrierPairsOfTy output
  | _ => []
termination_by t => sizeOf t

/-- Extract 2-tier nested `(spec.ρ_in, spec.ρ_out)` outlives pairs from `Mode2TyArgShape`
    `.nested2` / `.tupleOf` components of a caller type argument. -/
def instSigGNested2OutlivesOfTy : SymTy → List (RegionVar × RegionVar)
  | .ref ρ_out (.ref ρ_in innerTy .Mut) .Mut =>
      let spec : Nested2Spec := { ρ_out, ρ_in, innerTy }
      if spec.wf then [(ρ_in, ρ_out)] else []
  | .tuple elems => elems.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      instSigGNested2OutlivesOfTy e
  | _ => []
termination_by t => sizeOf t

theorem instSigGNested2OutlivesOfTy_eq_nil_of_hasNoRegions {τ : SymTy}
    (h : τ.hasNoRegions = true) : instSigGNested2OutlivesOfTy τ = [] := by
  cases τ with
  | ref ρ_out inner k => cases k with
    | Shared => simp [instSigGNested2OutlivesOfTy]
    | Mut => cases inner <;> simp [SymTy.hasNoRegions, SymTy.allRegions] at h ⊢
  | tuple elems =>
    simp only [SymTy.hasNoRegions, List.isEmpty_iff, SymTy.allRegions, flatMap_attach_eq_sig, List.flatMap_eq_nil_iff] at h
    simp only [instSigGNested2OutlivesOfTy, flatMap_attach_eq_sig, List.flatMap_eq_nil_iff]
    intro e he; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact instSigGNested2OutlivesOfTy_eq_nil_of_hasNoRegions ((SymTy.hasNoRegions_iff_allRegions_nil e).mpr (h e he))
  | _ => simp [instSigGNested2OutlivesOfTy]
termination_by sizeOf τ

theorem instSigGNested2OutlivesOfTy_mem_activeRegions {τ : SymTy} {rl rs : RegionVar}
    (h : (rl, rs) ∈ instSigGNested2OutlivesOfTy τ) :
    rl ∈ activeRegionsOf τ ∧ rs ∈ activeRegionsOf τ := by
  cases hτ : τ with
  | ref ρ_out inner k =>
    subst hτ; cases k with
    | Shared => simp [instSigGNested2OutlivesOfTy] at h
    | Mut => cases inner with
      | ref ρ_in innerTy k_in => cases k_in with
        | Shared => simp [instSigGNested2OutlivesOfTy] at h
        | Mut =>
          simp only [instSigGNested2OutlivesOfTy] at h; split at h
          · rename_i hwf; simp only [List.mem_singleton, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
            have hwf' := (Nested2Spec.wf_iff _).mp hwf
            simp [activeRegionsOf, SymTy.allRegions, hwf'.1, hwf'.2.1]
          · cases h
      | _ => simp [instSigGNested2OutlivesOfTy] at h
  | tuple elems =>
    subst hτ; simp only [instSigGNested2OutlivesOfTy, flatMap_attach_eq_sig, List.mem_flatMap] at h
    obtain ⟨e, he, hmem⟩ := h; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    have ih := instSigGNested2OutlivesOfTy_mem_activeRegions hmem
    simp only [activeRegionsOf, mem_dedupRegions_iff, List.mem_filter, SymTy.allRegions,
      flatMap_attach_eq_sig, List.mem_flatMap, bne_iff_ne] at ih ⊢
    exact ⟨⟨⟨e, he, ih.1.1⟩, ih.1.2⟩, ⟨⟨e, he, ih.2.1⟩, ih.2.2⟩⟩
  | _ => subst hτ; simp [instSigGNested2OutlivesOfTy] at h
termination_by sizeOf τ

/-- Synthesize deduplicated active caller regions for `substGSymFunSig`. -/
def instSigGRegions (sig : SymFunSig) (gs : GenSubst) (inputs' : List SymTy)
    (output' : SymTy) : List RegionVar :=
  let mappedSigRegs := (sig.regions.map gs.mapRegionSingle).filter (· != .erased)
  let ioRegs := (inputs'.flatMap activeRegionsOf) ++ activeRegionsOf output'
  dedupRegions (mappedSigRegs ++ ioRegs)

/-- Synthesize deduplicated, self-loop-free, region-restricted outlives constraints for
    `substGSymFunSig`. -/
def instSigGOutlives (sig : SymFunSig) (gs : GenSubst)
    (callerOutlives : List (RegionVar × RegionVar)) (regions' : List RegionVar) :
    List (RegionVar × RegionVar) :=
  let lifted := sig.outlives.map fun (rl, rs) => (gs.mapRegionSingle rl, gs.mapRegionSingle rs)
  let sigCarrierPairs :=
    (sig.inputs.flatMap instSigGCarrierPairsOfTy) ++ instSigGCarrierPairsOfTy sig.output
  let carrier := sigCarrierPairs.flatMap fun (rid, vid) =>
    if rid < gs.numRegions && vid < gs.numTypes then
      (activeRegionsOf (gs.tySubst vid)).map fun ρ_leaf => (ρ_leaf, gs.regSubst rid)
    else []
  let sigTVs := (sig.inputs.flatMap SymTy.allTypeVars) ++ sig.output.allTypeVars
  let nested := sigTVs.flatMap fun vid =>
    if vid < gs.numTypes then
      (instSigGNested2OutlivesOfTy (gs.tySubst vid)).filter fun (ri, ro) =>
        outlivesReachable callerOutlives ri ro
    else []
  dedupOutlives ((lifted ++ carrier ++ nested).filter fun (rl, rs) =>
    rl != rs && regions'.contains rl && regions'.contains rs)

/-- Mode-2 polymorphic-to-caller signature lowering (`[AU-3]`). -/
def substGSymFunSig (sig : SymFunSig) (gs : GenSubst) (numTraitClauses : Nat := 0)
    (callerOutlives : List (RegionVar × RegionVar) := []) : SymFunSig :=
  let inputs' := sig.inputs.map (gs.substSymTy numTraitClauses)
  let output' := gs.substSymTy numTraitClauses sig.output
  let regions' := instSigGRegions sig gs inputs' output'
  let outlives' := instSigGOutlives sig gs callerOutlives regions'
  { regions := regions', inputs := inputs', output := output', outlives := outlives' }

/-- Instantiate extra body-local slot types under `gs`. -/
def substGExtraLocals (gs : GenSubst) (numTraitClauses : Nat := 0)
    (extraLocals : List (LocalId × SymTy)) : List (LocalId × SymTy) :=
  extraLocals.map fun (id, ty) => (id, gs.substSymTy numTraitClauses ty)

theorem substGSymFunSig_regions_nodup (sig : SymFunSig) (gs : GenSubst) (ntc : Nat)
    (callerOutlives : List (RegionVar × RegionVar)) :
    (substGSymFunSig sig gs ntc callerOutlives).regions.Nodup := dedupRegions_nodup _

theorem erased_not_mem_substGSymFunSig_regions (sig : SymFunSig) (gs : GenSubst) (ntc : Nat)
    (callerOutlives : List (RegionVar × RegionVar)) :
    .erased ∉ (substGSymFunSig sig gs ntc callerOutlives).regions := by
  intro hm
  simp only [substGSymFunSig, instSigGRegions, mem_dedupRegions_iff, List.mem_append,
    List.mem_filter, List.mem_flatMap, bne_self_eq_false, Bool.false_eq_true, and_false] at hm
  rcases hm with h | ⟨⟨t, _, hact⟩ | hact⟩
  · cases h
  · exact erased_not_mem_activeRegionsOf t hact
  · exact erased_not_mem_activeRegionsOf _ hact

theorem erased_not_mem_substGSymFunSig_activeRegions (sig : SymFunSig) (gs : GenSubst) (ntc : Nat)
    (callerOutlives : List (RegionVar × RegionVar)) :
    .erased ∉ (substGSymFunSig sig gs ntc callerOutlives).activeRegions :=
  SymFunSig.activeRegions_no_erased _

theorem mem_substGSymFunSig_activeRegions_iff (sig : SymFunSig) (gs : GenSubst) (ntc : Nat)
    (callerOutlives : List (RegionVar × RegionVar)) (r : RegionVar) :
    r ∈ (substGSymFunSig sig gs ntc callerOutlives).activeRegions ↔
      r ∈ (substGSymFunSig sig gs ntc callerOutlives).regions := by
  simp only [SymFunSig.activeRegions, List.mem_filter, List.mem_eraseDups, bne_iff_ne]
  exact ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, fun heq => erased_not_mem_substGSymFunSig_regions sig gs ntc callerOutlives (heq ▸ h)⟩⟩

theorem substGSymFunSig_outlives_nodup (sig : SymFunSig) (gs : GenSubst) (ntc : Nat)
    (callerOutlives : List (RegionVar × RegionVar)) :
    (substGSymFunSig sig gs ntc callerOutlives).outlives.Nodup := dedupOutlives_nodup _

theorem substGSymFunSig_outlives_props (sig : SymFunSig) (gs : GenSubst) (ntc : Nat)
    (callerOutlives : List (RegionVar × RegionVar)) {rl rs : RegionVar}
    (h : (rl, rs) ∈ (substGSymFunSig sig gs ntc callerOutlives).outlives) :
    rl ≠ rs ∧ rl ∈ (substGSymFunSig sig gs ntc callerOutlives).regions ∧
      rs ∈ (substGSymFunSig sig gs ntc callerOutlives).regions := by
  simp only [substGSymFunSig, instSigGOutlives, mem_dedupOutlives_iff, List.mem_filter,
    Bool.and_eq_true, bne_iff_ne, List.contains_iff_mem] at h
  exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩

/-! ### `substSymTy` Region & Borrow Helpers + Mode-1 Specialization -/

mutual
  theorem SymTraitRef.allRegions_substGenerics_subset (regArgs : List RegionVar)
      (tyArgs : List SymTy) (trArgs : List SymTraitRef) (tr : SymTraitRef) :
      ∀ ρ ∈ (tr.substGenerics regArgs tyArgs trArgs).allRegions,
        (∃ r ∈ tr.allRegions, ρ = localSubstRegArg regArgs r) ∨
        (∃ vid ∈ tr.allTypeVars, ∃ t, tyArgs[vid]? = some t ∧ ρ ∈ t.allRegions) ∨
        (∃ tr' ∈ trArgs, ρ ∈ tr'.allRegions) := by
    cases htr : tr with
    | clause cid =>
      subst htr; intro ρ hρ; simp only [SymTraitRef.substGenerics] at hρ
      cases hget : trArgs[cid]? with
      | none => rw [hget] at hρ; simp [SymTraitRef.allRegions] at hρ
      | some tr' => rw [hget] at hρ; exact Or.inr (Or.inr ⟨tr', List.mem_of_getElem? hget, hρ⟩)
    | selfId => subst htr; simp [SymTraitRef.substGenerics, SymTraitRef.allRegions]
    | parentClause b _ | itemClause b _ _ =>
      subst htr; intro ρ hρ; simp only [SymTraitRef.substGenerics, SymTraitRef.allRegions] at hρ
      rcases SymTraitRef.allRegions_substGenerics_subset regArgs tyArgs trArgs b ρ hρ with
        ⟨r, hr, hreq⟩ | ⟨vid, hvid, t, hget, ht⟩ | htr'
      · exact Or.inl ⟨r, by simpa [SymTraitRef.allRegions] using hr, hreq⟩
      · exact Or.inr (Or.inl ⟨vid, by simpa [SymTraitRef.allTypeVars] using hvid, t, hget, ht⟩)
      · exact Or.inr (Or.inr htr')
    | traitImpl id rs ts cs trs =>
      subst htr; intro ρ hρ
      simp only [SymTraitRef.substGenerics, SymTraitRef.allRegions, flatMap_attach_eq_sig,
        List.mem_append, List.mem_map, List.mem_flatMap] at hρ
      rcases hρ with (⟨r, hr, rfl⟩ | ⟨t', ht', hρt⟩) | ⟨tr'', htr', hρtr⟩
      · refine Or.inl ⟨r, by simp [SymTraitRef.allRegions, hr], ?_⟩
        cases r with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl
      · obtain ⟨⟨t, ht⟩, -, rfl⟩ := ht'
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        rcases SymTy.allRegions_substGenerics_subset regArgs tyArgs trArgs t ρ hρt with
          ⟨r, hr, hreq⟩ | ⟨vid, hvid, u, hget, hu⟩ | htr''
        · exact Or.inl ⟨r, by simp only [SymTraitRef.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨t, ht, hr⟩), hreq⟩
        · exact Or.inr (Or.inl ⟨vid, by simp only [SymTraitRef.allTypeVars, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨t, ht, hvid⟩, u, hget, hu⟩)
        · exact Or.inr (Or.inr htr'')
      · obtain ⟨⟨tr', htr'⟩, -, rfl⟩ := htr'
        have : sizeOf tr' < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt htr'
        rcases SymTraitRef.allRegions_substGenerics_subset regArgs tyArgs trArgs tr' ρ hρtr with
          ⟨r, hr, hreq⟩ | ⟨vid, hvid, u, hget, hu⟩ | htr''
        · exact Or.inl ⟨r, by simp only [SymTraitRef.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨tr', htr', hr⟩, hreq⟩
        · exact Or.inr (Or.inl ⟨vid, by simp only [SymTraitRef.allTypeVars, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨tr', htr', hvid⟩, u, hget, hu⟩)
        · exact Or.inr (Or.inr htr'')
    | builtinOrAuto tid assocTys =>
      subst htr; intro ρ hρ
      simp only [SymTraitRef.substGenerics, SymTraitRef.allRegions, List.mem_flatMap,
        List.mem_attach, true_and, Subtype.exists, List.mem_map] at hρ
      obtain ⟨_, ⟨⟨aid, t⟩, ht, rfl⟩, hρt⟩ := hρ
      have : sizeOf t < 1 + tid + sizeOf assocTys := by
        have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
        simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
      rcases SymTy.allRegions_substGenerics_subset regArgs tyArgs trArgs t ρ hρt with
        ⟨r, hr, hreq⟩ | ⟨vid, hvid, u, hget, hu⟩ | htr''
      · have hmemr : r ∈ (SymTraitRef.builtinOrAuto tid assocTys).allRegions := by
          simp only [SymTraitRef.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
          exact ⟨(aid, t), ht, hr⟩
        exact Or.inl ⟨r, hmemr, hreq⟩
      · have hmemv : vid ∈ (SymTraitRef.builtinOrAuto tid assocTys).allTypeVars := by
          simp only [SymTraitRef.allTypeVars, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
          exact ⟨(aid, t), ht, hvid⟩
        exact Or.inr (Or.inl ⟨vid, hmemv, u, hget, hu⟩)
      · exact Or.inr (Or.inr htr'')
  termination_by sizeOf tr

  theorem SymTy.allRegions_substGenerics_subset (regArgs : List RegionVar)
      (tyArgs : List SymTy) (trArgs : List SymTraitRef) (t : SymTy) :
      ∀ ρ ∈ (t.substGenerics regArgs tyArgs trArgs).allRegions,
        (∃ r ∈ t.allRegions, ρ = localSubstRegArg regArgs r) ∨
        (∃ vid ∈ t.allTypeVars, ∃ u, tyArgs[vid]? = some u ∧ ρ ∈ u.allRegions) ∨
        (∃ tr' ∈ trArgs, ρ ∈ tr'.allRegions) := by
    cases ht : t with
    | scalar _ | never => simp [SymTy.substGenerics, SymTy.allRegions]
    | typeVar vid =>
      subst ht; intro ρ hρ; simp only [SymTy.substGenerics] at hρ
      cases hget : tyArgs[vid]? with
      | none => rw [hget] at hρ; simp [SymTy.allRegions] at hρ
      | some u => rw [hget] at hρ; exact Or.inr (Or.inl ⟨vid, by simp [SymTy.allTypeVars], u, hget, hρ⟩)
    | tuple elems =>
      subst ht; intro ρ hρ
      simp only [SymTy.substGenerics, SymTy.allRegions, List.mem_flatMap, List.mem_attach,
        true_and, Subtype.exists, List.mem_map] at hρ
      obtain ⟨_, ⟨e, he, rfl⟩, hρe⟩ := hρ; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      rcases SymTy.allRegions_substGenerics_subset regArgs tyArgs trArgs e ρ hρe with
        ⟨r, hr, hreq⟩ | ⟨vid, hvid, u, hget, hu⟩ | htr'
      · exact Or.inl ⟨r, by simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_flatMap]; exact ⟨e, he, hr⟩, hreq⟩
      · exact Or.inr (Or.inl ⟨vid, by simp only [SymTy.allTypeVars, flatMap_attach_eq_sig, List.mem_flatMap]; exact ⟨e, he, hvid⟩, u, hget, hu⟩)
      · exact Or.inr (Or.inr htr')
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ =>
      subst ht; intro ρ hρ; simp only [SymTy.substGenerics, SymTy.allRegions] at hρ
      rcases SymTy.allRegions_substGenerics_subset regArgs tyArgs trArgs e ρ hρ with
        ⟨r, hr, hreq⟩ | ⟨vid, hvid, u, hget, hu⟩ | htr'
      · exact Or.inl ⟨r, by simpa [SymTy.allRegions] using hr, hreq⟩
      · exact Or.inr (Or.inl ⟨vid, by simpa [SymTy.allTypeVars] using hvid, u, hget, hu⟩)
      · exact Or.inr (Or.inr htr')
    | ref ρ₀ inner k =>
      subst ht; intro ρ hρ; simp only [SymTy.substGenerics, SymTy.allRegions, List.mem_cons] at hρ
      rcases hρ with rfl | hρi
      · refine Or.inl ⟨ρ₀, by simp [SymTy.allRegions], ?_⟩
        cases ρ₀ with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl
      · rcases SymTy.allRegions_substGenerics_subset regArgs tyArgs trArgs inner ρ hρi with
          ⟨r, hr, hreq⟩ | ⟨vid, hvid, u, hget, hu⟩ | htr'
        · exact Or.inl ⟨r, by simp [SymTy.allRegions, hr], hreq⟩
        · exact Or.inr (Or.inl ⟨vid, by simpa [SymTy.allTypeVars] using hvid, u, hget, hu⟩)
        · exact Or.inr (Or.inr htr')
    | fnDef fp rs =>
      subst ht; intro ρ hρ; simp only [SymTy.substGenerics, SymTy.allRegions, List.mem_map] at hρ
      obtain ⟨r, hr, rfl⟩ := hρ; refine Or.inl ⟨r, by simpa [SymTy.allRegions] using hr, ?_⟩
      cases r with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl
    | fnPtr inputs output =>
      subst ht; intro ρ hρ
      simp only [SymTy.substGenerics, SymTy.allRegions, List.mem_append, List.mem_flatMap,
        List.mem_attach, true_and, Subtype.exists, List.mem_map] at hρ
      rcases hρ with ⟨_, ⟨e, he, rfl⟩, hρe⟩ | hρo
      · have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        rcases SymTy.allRegions_substGenerics_subset regArgs tyArgs trArgs e ρ hρe with
          ⟨r, hr, hreq⟩ | ⟨vid, hvid, u, hget, hu⟩ | htr'
        · exact Or.inl ⟨r, by simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hr⟩, hreq⟩
        · exact Or.inr (Or.inl ⟨vid, by simp only [SymTy.allTypeVars, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hvid⟩, u, hget, hu⟩)
        · exact Or.inr (Or.inr htr')
      · rcases SymTy.allRegions_substGenerics_subset regArgs tyArgs trArgs output ρ hρo with
          ⟨r, hr, hreq⟩ | ⟨vid, hvid, u, hget, hu⟩ | htr'
        · exact Or.inl ⟨r, by simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inr hr, hreq⟩
        · exact Or.inr (Or.inl ⟨vid, by simp only [SymTy.allTypeVars, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inr hvid, u, hget, hu⟩)
        · exact Or.inr (Or.inr htr')
    | adt id rs ts cs trs =>
      subst ht; intro ρ hρ
      simp only [SymTy.substGenerics, SymTy.allRegions, List.mem_append, List.mem_map,
        List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hρ
      rcases hρ with (⟨r, hr, rfl⟩ | ⟨_, ⟨e, he, rfl⟩, hρe⟩) | ⟨_, ⟨tr, htr, rfl⟩, hρtr⟩
      · refine Or.inl ⟨r, by simp [SymTy.allRegions, hr], ?_⟩
        cases r with | free _ => rfl | bound d _ => cases d <;> rfl | body _ | erased => rfl
      · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        rcases SymTy.allRegions_substGenerics_subset regArgs tyArgs trArgs e ρ hρe with
          ⟨r, hr, hreq⟩ | ⟨vid, hvid, u, hget, hu⟩ | htr'
        · exact Or.inl ⟨r, by simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨e, he, hr⟩), hreq⟩
        · exact Or.inr (Or.inl ⟨vid, by simp only [SymTy.allTypeVars, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hvid⟩, u, hget, hu⟩)
        · exact Or.inr (Or.inr htr')
      · have : sizeOf tr < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt htr
        rcases SymTraitRef.allRegions_substGenerics_subset regArgs tyArgs trArgs tr ρ hρtr with
          ⟨r, hr, hreq⟩ | ⟨vid, hvid, u, hget, hu⟩ | htr'
        · exact Or.inl ⟨r, by simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨tr, htr, hr⟩, hreq⟩
        · exact Or.inr (Or.inl ⟨vid, by simp only [SymTy.allTypeVars, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨tr, htr, hvid⟩, u, hget, hu⟩)
        · exact Or.inr (Or.inr htr')
    | traitType tr aid =>
      subst ht; intro ρ hρ; simp only [SymTy.substGenerics, SymTy.allRegions] at hρ
      rcases SymTraitRef.allRegions_substGenerics_subset regArgs tyArgs trArgs tr ρ hρ with
        ⟨r, hr, hreq⟩ | ⟨vid, hvid, u, hget, hu⟩ | htr'
      · exact Or.inl ⟨r, by simpa [SymTy.allRegions] using hr, hreq⟩
      · exact Or.inr (Or.inl ⟨vid, by simpa [SymTy.allTypeVars] using hvid, u, hget, hu⟩)
      · exact Or.inr (Or.inr htr')
  termination_by sizeOf t
end

mutual
  theorem SymTraitRef.allTypeVars_substRegion (f : RegionVar → RegionVar) (tr : SymTraitRef) :
      (tr.substRegion f).allTypeVars = tr.allTypeVars := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion, SymTraitRef.allTypeVars]
    | parentClause b _ | itemClause b _ _ =>
      subst htr; simpa [SymTraitRef.substRegion, SymTraitRef.allTypeVars] using SymTraitRef.allTypeVars_substRegion f b
    | traitImpl id rs ts cs trs =>
      subst htr; simp only [SymTraitRef.substRegion, SymTraitRef.allTypeVars]
      rw [flatMap_attach_eq_sig _ SymTy.allTypeVars, flatMap_attach_eq_sig _ SymTraitRef.allTypeVars,
          flatMap_attach_eq_sig ts SymTy.allTypeVars, flatMap_attach_eq_sig trs SymTraitRef.allTypeVars,
          map_attach_eq_sig ts (SymTy.substRegion f), map_attach_eq_sig trs (SymTraitRef.substRegion f),
          List.flatMap_map, List.flatMap_map]
      congr 1
      · refine flatMap_eq_of_mem_sig fun t ht => ?_
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact SymTy.allTypeVars_substRegion f t
      · refine flatMap_eq_of_mem_sig fun r hr => ?_
        have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        exact SymTraitRef.allTypeVars_substRegion f r
    | builtinOrAuto tid assocTys =>
      subst htr; simp only [SymTraitRef.substRegion, SymTraitRef.allTypeVars]
      rw [flatMap_attach_snd_sig, flatMap_attach_snd_sig,
          map_attach_eq_sig assocTys (fun p => (p.1, p.2.substRegion f)), List.flatMap_map]
      refine flatMap_eq_of_mem_sig fun ⟨aid, t⟩ ht => ?_
      have h1 : sizeOf t < sizeOf (aid, t) := by simp_wf; omega
      have h2 := list_mem_sizeOf_lt ht
      have : sizeOf t < 1 + tid + sizeOf assocTys := by omega
      exact SymTy.allTypeVars_substRegion f t
  termination_by sizeOf tr

  theorem SymTy.allTypeVars_substRegion (f : RegionVar → RegionVar) (t : SymTy) :
      (t.substRegion f).allTypeVars = t.allTypeVars := by
    cases ht : t with
    | scalar _ | never | fnDef _ _ | typeVar _ => simp [SymTy.substRegion, SymTy.allTypeVars]
    | tuple elems =>
      subst ht; simp only [SymTy.substRegion, SymTy.allTypeVars]
      rw [flatMap_attach_eq_sig _ SymTy.allTypeVars, flatMap_attach_eq_sig elems SymTy.allTypeVars,
          map_attach_eq_sig elems (SymTy.substRegion f), List.flatMap_map]
      refine flatMap_eq_of_mem_sig fun e he => ?_
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.allTypeVars_substRegion f e
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ | ref _ e _ =>
      subst ht; simpa [SymTy.substRegion, SymTy.allTypeVars] using SymTy.allTypeVars_substRegion f e
    | fnPtr inputs output =>
      subst ht; simp only [SymTy.substRegion, SymTy.allTypeVars]
      rw [flatMap_attach_eq_sig _ SymTy.allTypeVars, flatMap_attach_eq_sig inputs SymTy.allTypeVars,
          map_attach_eq_sig inputs (SymTy.substRegion f), List.flatMap_map]
      congr 1
      · refine flatMap_eq_of_mem_sig fun e he => ?_
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact SymTy.allTypeVars_substRegion f e
      · exact SymTy.allTypeVars_substRegion f output
    | adt id rs ts cs trs =>
      subst ht; simp only [SymTy.substRegion, SymTy.allTypeVars]
      rw [flatMap_attach_eq_sig _ SymTy.allTypeVars, flatMap_attach_eq_sig _ SymTraitRef.allTypeVars,
          flatMap_attach_eq_sig ts SymTy.allTypeVars, flatMap_attach_eq_sig trs SymTraitRef.allTypeVars,
          map_attach_eq_sig ts (SymTy.substRegion f), map_attach_eq_sig trs (SymTraitRef.substRegion f),
          List.flatMap_map, List.flatMap_map]
      congr 1
      · refine flatMap_eq_of_mem_sig fun e he => ?_
        have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact SymTy.allTypeVars_substRegion f e
      · refine flatMap_eq_of_mem_sig fun r hr => ?_
        have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        exact SymTraitRef.allTypeVars_substRegion f r
    | traitType tr _ =>
      subst ht; simpa [SymTy.substRegion, SymTy.allTypeVars] using SymTraitRef.allTypeVars_substRegion f tr
  termination_by sizeOf t
end

theorem GenSubst.allRegions_substSymTy_subset (gs : GenSubst) (ntc : Nat) (τ : SymTy) :
    ∀ ρ ∈ (gs.substSymTy ntc τ).allRegions,
      (∃ r ∈ τ.allRegions, ρ = gs.mapRegionSingle r) ∨
      (∃ vid ∈ τ.allTypeVars, vid < gs.numTypes ∧ ρ ∈ (gs.tySubst vid).allRegions) ∨
      (∃ cid < ntc, ρ ∈ (gs.traitSubst cid).allRegions) := by
  intro ρ hρ
  rcases SymTy.allRegions_substGenerics_subset gs.regArgs gs.tyArgs (gs.trArgs ntc)
      (τ.substRegion gs.substBodyRegion) ρ hρ with
    ⟨r', hr', rfl⟩ | ⟨vid, hvid, u, hget, hu⟩ | ⟨tr', htr', hρtr⟩
  · rw [SymTy.allRegions_substRegion, List.mem_map] at hr'
    obtain ⟨r, hr, rfl⟩ := hr'; exact Or.inl ⟨r, hr, localSubstRegArg_substBodyRegion gs r⟩
  · rw [SymTy.allTypeVars_substRegion] at hvid; rw [gs.getElem?_tyArgs] at hget; split at hget
    · simp only [Option.some.injEq] at hget; subst hget; exact Or.inr (Or.inl ⟨vid, hvid, ‹_›, hu⟩)
    · cases hget
  · obtain ⟨cid, hcid, rfl⟩ := List.mem_map.mp htr'; exact Or.inr (Or.inr ⟨cid, List.mem_range.mp hcid, hρtr⟩)

/-- Mode-1 specialization of `substGSymFunSig`: preserves `sig`'s region list and outlives graph
    up to `gs.mapRegionSingle` isomorphism! -/
theorem substGSymFunSig_mode1 {sig : SymFunSig} {gs : GenSubst} {ntc : Nat}
    {callerOutlives : List (RegionVar × RegionVar)}
    (hreg_nd : sig.regions.Nodup)
    (hreg_ne : ∀ r ∈ sig.regions, r ≠ .erased ∧ gs.mapRegionSingle r ≠ .erased)
    (hreg_inj : ∀ r₁ ∈ sig.regions, ∀ r₂ ∈ sig.regions, gs.mapRegionSingle r₁ = gs.mapRegionSingle r₂ → r₁ = r₂)
    (hin_scope : ∀ t ∈ sig.inputs, ∀ r ∈ t.allRegions, r ≠ .erased → r ∈ sig.regions)
    (hout_scope : ∀ r ∈ sig.output.allRegions, r ≠ .erased → r ∈ sig.regions)
    (hty_noReg : ∀ vid < gs.numTypes, (gs.tySubst vid).hasNoRegions = true)
    (htr_noReg : ∀ cid < ntc, (gs.traitSubst cid).hasNoRegions = true)
    (houtl_nd : sig.outlives.Nodup)
    (houtl_scope : ∀ p ∈ sig.outlives, p.1 ≠ p.2 ∧ p.1 ∈ sig.regions ∧ p.2 ∈ sig.regions) :
    let sig' := substGSymFunSig sig gs ntc callerOutlives
    sig'.regions = sig.regions.map gs.mapRegionSingle ∧
    sig'.outlives = sig.outlives.map (fun (rl, rs) => (gs.mapRegionSingle rl, gs.mapRegionSingle rs)) ∧
    sig'.inputs = sig.inputs.map (gs.substSymTy ntc) ∧
    sig'.output = gs.substSymTy ntc sig.output := by
  dsimp only [substGSymFunSig]
  have hmap_filter : (sig.regions.map gs.mapRegionSingle).filter (· != .erased) = sig.regions.map gs.mapRegionSingle := by
    rw [List.filter_eq_self]; intro ρ hρ; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hρ; exact bne_iff_ne.mpr (hreg_ne r hr).2
  have hmap_nd : (sig.regions.map gs.mapRegionSingle).Nodup := by
    have aux : ∀ regs : List RegionVar, regs.Nodup →
        (∀ r₁ ∈ regs, ∀ r₂ ∈ regs, gs.mapRegionSingle r₁ = gs.mapRegionSingle r₂ → r₁ = r₂) →
        (regs.map gs.mapRegionSingle).Nodup := fun regs hnd hinj => by
      induction regs with
      | nil => simp
      | cons r rs ih =>
        rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun a ha b hb => hinj a (.tail _ ha) b (.tail _ hb))⟩
        obtain ⟨r', hr', heq⟩ := List.mem_map.mp hm; exact hnd.1 ((hinj r (.head _) r' (.tail _ hr') heq.symm) ▸ hr')
    exact aux sig.regions hreg_nd hreg_inj
  have hact_sub : ∀ (τ : SymTy), (∀ r ∈ τ.allRegions, r ≠ .erased → r ∈ sig.regions) →
      ∀ ρ ∈ activeRegionsOf (gs.substSymTy ntc τ), ρ ∈ sig.regions.map gs.mapRegionSingle := by
    intro τ hτ ρ hρ; simp only [activeRegionsOf, mem_dedupRegions_iff, List.mem_filter, bne_iff_ne] at hρ
    rcases gs.allRegions_substSymTy_subset ntc τ ρ hρ.1 with ⟨r, hr, rfl⟩ | ⟨_, _, hlt, hmem⟩ | ⟨cid, hlt, hmem⟩
    · exact List.mem_map_of_mem (hτ r hr (fun heq => hρ.2 (by subst heq; rfl)))
    · rw [(SymTy.hasNoRegions_iff_allRegions_nil _).mp (hty_noReg _ hlt)] at hmem; cases hmem
    · rw [(SymTraitRef.hasNoRegions_iff_allRegions_nil _).mp (htr_noReg cid hlt)] at hmem; cases hmem
  have hreg_eq : instSigGRegions sig gs (sig.inputs.map (gs.substSymTy ntc)) (gs.substSymTy ntc sig.output) =
      sig.regions.map gs.mapRegionSingle := by
    dsimp only [instSigGRegions]; rw [hmap_filter]
    refine dedupRegionsAux_append_subset_eq [] _ _ hmap_nd (fun _ _ => List.not_mem_nil) ?_
    intro ρ hρ; rw [List.mem_append, List.mem_flatMap] at hρ; refine Or.inl ?_
    rcases hρ with ⟨t', ht', hact⟩ | hact
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'; exact hact_sub t (hin_scope t ht) ρ hact
    · exact hact_sub sig.output hout_scope ρ hact
  have hcar_nil : (((sig.inputs.flatMap instSigGCarrierPairsOfTy) ++ instSigGCarrierPairsOfTy sig.output).flatMap
      fun (rid, vid) => if rid < gs.numRegions && vid < gs.numTypes then
        (activeRegionsOf (gs.tySubst vid)).map fun ρ_leaf => (ρ_leaf, gs.regSubst rid) else []) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro ⟨rid, vid⟩ _
    by_cases hc : (rid < gs.numRegions && vid < gs.numTypes) = true
    · simp only [hc, ↓reduceIte]; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      simp [hasNoRegions_imp_activeRegionsOf_nil (hty_noReg vid hc.2)]
    · simp [hc]
  have hnest_nil : (((sig.inputs.flatMap SymTy.allTypeVars) ++ sig.output.allTypeVars).flatMap fun vid =>
      if vid < gs.numTypes then (instSigGNested2OutlivesOfTy (gs.tySubst vid)).filter fun (ri, ro) =>
        outlivesReachable callerOutlives ri ro else []) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro vid _
    by_cases hlt : vid < gs.numTypes
    · simp [hlt, instSigGNested2OutlivesOfTy_eq_nil_of_hasNoRegions (hty_noReg vid hlt)]
    · simp [hlt]
  have houtl_map_nd : (sig.outlives.map (fun (rl, rs) => (gs.mapRegionSingle rl, gs.mapRegionSingle rs))).Nodup := by
    have aux : ∀ ols : List (RegionVar × RegionVar), ols.Nodup →
        (∀ p ∈ ols, p.1 ∈ sig.regions ∧ p.2 ∈ sig.regions) →
        (ols.map (fun (rl, rs) => (gs.mapRegionSingle rl, gs.mapRegionSingle rs))).Nodup := fun ols hnd hsc => by
      induction ols with
      | nil => simp
      | cons p ps ih =>
        rw [List.nodup_cons] at hnd; rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hnd.2 (fun q hq => hsc q (.tail _ hq))⟩
        obtain ⟨q, hq, heq⟩ := List.mem_map.mp hm; have hp := hsc p (.head _); have hq' := hsc q (.tail _ hq)
        exact hnd.1 ((Prod.ext (hreg_inj q.1 hq'.1 p.1 hp.1 (Prod.ext_iff.mp heq).1)
          (hreg_inj q.2 hq'.2 p.2 hp.2 (Prod.ext_iff.mp heq).2)) ▸ hq)
    exact aux sig.outlives houtl_nd (fun p hp => (houtl_scope p hp).2)
  have houtl_filter : ((sig.outlives.map fun (rl, rs) => (gs.mapRegionSingle rl, gs.mapRegionSingle rs)).filter
      fun (rl, rs) => rl != rs && (sig.regions.map gs.mapRegionSingle).contains rl &&
        (sig.regions.map gs.mapRegionSingle).contains rs) =
      sig.outlives.map fun (rl, rs) => (gs.mapRegionSingle rl, gs.mapRegionSingle rs) := by
    rw [List.filter_eq_self]; intro ⟨rl', rs'⟩ hm
    obtain ⟨⟨rl, rs⟩, hp, heq⟩ := List.mem_map.mp hm; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    have hs := houtl_scope (rl, rs) hp
    have hne : gs.mapRegionSingle rl ≠ gs.mapRegionSingle rs := fun heq => hs.1 (hreg_inj rl hs.2.1 rs hs.2.2 heq)
    simp [hne, List.mem_map_of_mem hs.2.1, List.mem_map_of_mem hs.2.2]
  have houtl_eq : instSigGOutlives sig gs callerOutlives
      (instSigGRegions sig gs (sig.inputs.map (gs.substSymTy ntc)) (gs.substSymTy ntc sig.output)) =
      sig.outlives.map (fun (rl, rs) => (gs.mapRegionSingle rl, gs.mapRegionSingle rs)) := by
    dsimp only [instSigGOutlives]; rw [hreg_eq, hcar_nil, hnest_nil, List.append_nil, List.append_nil, houtl_filter]
    exact dedupOutlivesAux_eq_self_of_nodup [] _ houtl_map_nd (fun _ _ => List.not_mem_nil)
  exact ⟨hreg_eq, houtl_eq, rfl, rfl⟩

/-- Outlives graph isomorphism under Mode-1 `substGSymFunSig_mode1`. -/
theorem outlivesClos_substGSymFunSig_mode1_iff {sig : SymFunSig} {gs : GenSubst} {ntc : Nat}
    {callerOutlives : List (RegionVar × RegionVar)}
    (hreg_inj : ∀ r₁ ∈ sig.regions, ∀ r₂ ∈ sig.regions, gs.mapRegionSingle r₁ = gs.mapRegionSingle r₂ → r₁ = r₂)
    (houtl_scope : ∀ p ∈ sig.outlives, p.1 ∈ sig.regions ∧ p.2 ∈ sig.regions)
    (houtl_eq : (substGSymFunSig sig gs ntc callerOutlives).outlives =
      sig.outlives.map (fun (rl, rs) => (gs.mapRegionSingle rl, gs.mapRegionSingle rs)))
    {rl rs : RegionVar} (hrl : rl ∈ sig.regions) (hrs : rs ∈ sig.regions) :
    OutlivesClos sig.outlives rl rs ↔
      OutlivesClos (substGSymFunSig sig gs ntc callerOutlives).outlives
        (gs.mapRegionSingle rl) (gs.mapRegionSingle rs) := by
  constructor
  · intro h; clear hrl hrs; induction h with
    | refl _ => exact .refl _
    | step h1 _ ih => exact .step (by rw [houtl_eq]; exact List.mem_map.mpr ⟨(_, _), h1, rfl⟩) ih
  · intro h
    have aux : ∀ a' b', OutlivesClos (substGSymFunSig sig gs ntc callerOutlives).outlives a' b' →
        ∀ a ∈ sig.regions, gs.mapRegionSingle a = a' → ∀ b ∈ sig.regions, gs.mapRegionSingle b = b' →
        OutlivesClos sig.outlives a b := fun a' b' hclos => by
      induction hclos with
      | refl _ =>
        intro a ha haeq b hb hbeq
        have hsub := hreg_inj a ha b hb (haeq.trans hbeq.symm); subst hsub; exact .refl _
      | @step x' y' z' hxy _ ih =>
        intro a ha hax b hb hbz; change (_, _) ∈ (substGSymFunSig sig gs ntc callerOutlives).outlives at hxy
        rw [houtl_eq, List.mem_map] at hxy; obtain ⟨⟨u, v⟩, huv, heq⟩ := hxy; simp only [Prod.mk.injEq] at heq
        have hus := houtl_scope (u, v) huv
        have hsub := hreg_inj u hus.1 a ha (heq.1.trans hax.symm); subst hsub
        exact .step huv (ih v hus.2 heq.2 b hb hbz)
    exact aux _ _ h rl hrl rfl rs hrs rfl

end SignatureLowering

/-! ## Section 2: Acyclicity, `isDag = true`, & Well-Scopedness Under `ValidTySubstMulti` / `ValidTySubstNested2` -/

section AcyclicityAndDagWellScoped

theorem OutlivesClos.mono_of_clos {ol₁ ol₂ : List (RegionVar × RegionVar)}
    (hsub : ∀ p ∈ ol₁, OutlivesClos ol₂ p.1 p.2) : ∀ {a b : RegionVar}, OutlivesClos ol₁ a b → OutlivesClos ol₂ a b := by
  intro a b h; induction h with | refl _ => exact .refl _ | step h1 _ ih => exact (hsub _ h1).trans ih

theorem OutlivesAcyclic_of_clos_subset {ol₁ ol₂ : List (RegionVar × RegionVar)}
    (hsub : ∀ p ∈ ol₁, OutlivesClos ol₂ p.1 p.2) (hacyc : OutlivesAcyclic ol₂) : OutlivesAcyclic ol₁ :=
  fun r₁ r₂ hne h12 h21 => hacyc r₁ r₂ hne (OutlivesClos.mono_of_clos hsub h12) (OutlivesClos.mono_of_clos hsub h21)

/-- Every outlives edge synthesized by `instSigGOutlives` is justified by `OutlivesClos callerOutlives`. -/
theorem instSigGOutlives_justified {tyArgOk : SymTy → Prop} {krate : Crate}
    {generics : GenericParams} {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)}
    (hv : ValidTySubstCore tyArgOk krate generics callerOutlives gs carrierPairs)
    {sig : SymFunSig} {ntc : Nat}
    (hsig_outl : ∀ p ∈ sig.outlives,
      ∃ rid_l rid_s, rid_l < generics.numRegions ∧ rid_s < generics.numRegions ∧
        p.1 = .free rid_l ∧ p.2 = .free rid_s ∧ OutlivesClos callerOutlives (gs.regSubst rid_l) (gs.regSubst rid_s))
    (hsig_carrier : ∀ p ∈ (sig.inputs.flatMap instSigGCarrierPairsOfTy) ++ instSigGCarrierPairsOfTy sig.output,
      p ∈ carrierPairs) :
    ∀ p ∈ (substGSymFunSig sig gs ntc callerOutlives).outlives, OutlivesClos callerOutlives p.1 p.2 := by
  intro ⟨rl, rs⟩ hp
  simp only [substGSymFunSig, instSigGOutlives, mem_dedupOutlives_iff, List.mem_filter,
    List.mem_append, List.mem_map, List.mem_flatMap] at hp
  rcases hp.1 with (⟨⟨rl₀, rs₀⟩, hmem, heq⟩ | ⟨⟨rid, vid⟩, hmem, hflat⟩) | ⟨vid, _, hflat⟩
  · simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    obtain ⟨rid_l, rid_s, hl, hs, h1, h2, hclos⟩ := hsig_outl (rl₀, rs₀) hmem; dsimp only at h1 h2; rw [h1, h2]
    simpa [GenSubst.mapRegionSingle, Nat.lt_of_lt_of_le hl hv.1, Nat.lt_of_lt_of_le hs hv.1] using hclos
  · split at hflat
    · simp only [List.mem_map, Prod.mk.injEq] at hflat; rcases hflat with ⟨ρ_leaf, hρ_leaf, rfl, rfl⟩
      have hmem' : (rid, vid) ∈ sig.inputs.flatMap instSigGCarrierPairsOfTy ++ instSigGCarrierPairsOfTy sig.output := by
        simpa [List.mem_append, List.mem_flatMap] using hmem
      exact (hv.2.2.2.2.2.2.1 (rid, vid) (hsig_carrier (rid, vid) hmem')).2.2 ρ_leaf hρ_leaf (gs.regSubst rid) List.mem_cons_self
    · cases hflat
  · split at hflat
    · simp only [List.mem_filter] at hflat; exact outlivesReachable_sound hflat.2
    · cases hflat

theorem outlivesAcyclic_substGSymFunSig {tyArgOk : SymTy → Prop} {krate : Crate}
    {generics : GenericParams} {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)}
    (hv : ValidTySubstCore tyArgOk krate generics callerOutlives gs carrierPairs)
    {sig : SymFunSig} {ntc : Nat}
    (hsig_outl : ∀ p ∈ sig.outlives,
      ∃ rid_l rid_s, rid_l < generics.numRegions ∧ rid_s < generics.numRegions ∧
        p.1 = .free rid_l ∧ p.2 = .free rid_s ∧ OutlivesClos callerOutlives (gs.regSubst rid_l) (gs.regSubst rid_s))
    (hsig_carrier : ∀ p ∈ (sig.inputs.flatMap instSigGCarrierPairsOfTy) ++ instSigGCarrierPairsOfTy sig.output,
      p ∈ carrierPairs) :
    OutlivesAcyclic (substGSymFunSig sig gs ntc callerOutlives).outlives :=
  OutlivesAcyclic_of_clos_subset (instSigGOutlives_justified hv hsig_outl hsig_carrier) hv.2.2.2.2.2.2.2.1

theorem SymTy.hasBorrows_false_imp_dagNoSelfNestedMut :
    ∀ (t : SymTy), t.hasBorrows = false → t.dagNoSelfNestedMut = true
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _
  | .typeVar _, _ | .never, _ | .traitType _ _, _ => by simp [SymTy.dagNoSelfNestedMut]
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true] at h
    simp only [SymTy.dagNoSelfNestedMut, all_attach_eq_sig, List.all_eq_true]; intro e he
    have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact SymTy.hasBorrows_false_imp_dagNoSelfNestedMut e (h e he)
  | .array e _, h | .slice e, h | .box e, h | .pattern e _, h => by
    simpa [SymTy.dagNoSelfNestedMut] using SymTy.hasBorrows_false_imp_dagNoSelfNestedMut e (by simpa [SymTy.hasBorrows] using h)
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .adt id rs ts cs trs, h => by
    simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true] at h
    simp only [SymTy.dagNoSelfNestedMut, all_attach_eq_sig, List.all_eq_true]; intro e he
    have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
    exact SymTy.hasBorrows_false_imp_dagNoSelfNestedMut e (h.1.2 e he)
termination_by t => sizeOf t

theorem ValidTyArgFlat.dagNoSelfNestedMut {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) : τ.dagNoSelfNestedMut = true := by
  induction hv with
  | plain _ hnb => exact SymTy.hasBorrows_false_imp_dagNoSelfNestedMut _ hnb
  | @mutRef ρ inner _ hno hnb =>
    simp [SymTy.dagNoSelfNestedMut, SymTy.hasNoRegions_imp_containsRegion_false hno, SymTy.hasBorrows_false_imp_dagNoSelfNestedMut inner hnb]
  | shrRef _ _ hnb => simpa [SymTy.dagNoSelfNestedMut] using SymTy.hasBorrows_false_imp_dagNoSelfNestedMut _ hnb
  | box _ ih => simpa [SymTy.dagNoSelfNestedMut] using ih
  | tuple _ ih | @adt _ _ _ _ _ _ _ _ _ _ _ ih _ =>
    simp only [SymTy.dagNoSelfNestedMut, all_attach_eq_sig, List.all_eq_true]; exact fun e he => ih e he

theorem ValidTyArgNested2.dagNoSelfNestedMut {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgNested2 krate opaqueAdts τ) : τ.dagNoSelfNestedMut = true := by
  induction hv with
  | flat hf => exact hf.dagNoSelfNestedMut
  | @nested2 spec hwf =>
    rcases hwf with ⟨_, _, hne, _, _, hno, hnb⟩
    simp [Nested2Spec.toSymTy, SymTy.dagNoSelfNestedMut, SymTy.containsRegion, SymTy.allRegions,
      (SymTy.hasNoRegions_iff_allRegions_nil _).mp hno, SymTy.hasBorrows_false_imp_dagNoSelfNestedMut _ hnb]; exact hne
  | tupleOf _ ih => simp only [SymTy.dagNoSelfNestedMut, all_attach_eq_sig, List.all_eq_true]; exact fun e he => ih e he

theorem ValidTyArgNested2WithOutlives.dagNoSelfNestedMut {krate : Crate}
    {opaqueAdts : List TypeDeclId} {callerOutlives : List (RegionVar × RegionVar)}
    {τ : SymTy} (hv : ValidTyArgNested2WithOutlives krate opaqueAdts callerOutlives τ) : τ.dagNoSelfNestedMut = true :=
  hv.toValidTyArgNested2.dagNoSelfNestedMut

theorem dagNoSelfNestedMut_substSymTy {gs : GenSubst} (ntc : Nat) (τ : SymTy)
    (hτ : τ.dagNoSelfNestedMut = true)
    (hty : ∀ vid ∈ τ.allTypeVars, vid < gs.numTypes ∧ (gs.tySubst vid).dagNoSelfNestedMut = true)
    (htr : ∀ cid < ntc, (gs.traitSubst cid).hasNoRegions = true)
    (hreg_inj : ∀ r₁ ∈ τ.allRegions, ∀ r₂ ∈ τ.allRegions, gs.mapRegionSingle r₁ = gs.mapRegionSingle r₂ → r₁ = r₂)
    (hdisj : ∀ (ρ : RegionVar) (inner : SymTy),
      (∀ r ∈ inner.allRegions, r ∈ τ.allRegions) → (∀ v ∈ inner.allTypeVars, v ∈ τ.allTypeVars) →
      ρ ∈ τ.allRegions → inner.containsRegion ρ = false →
      ∀ vid ∈ inner.allTypeVars, gs.mapRegionSingle ρ ∉ (gs.tySubst vid).allRegions) :
    (gs.substSymTy ntc τ).dagNoSelfNestedMut = true := by
  cases hτ_c : τ with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | never | traitType _ _ =>
    subst hτ_c; simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, SymTy.dagNoSelfNestedMut]
  | typeVar vid =>
    subst hτ_c; obtain ⟨hlt, hdg⟩ := hty vid (by simp [SymTy.allTypeVars]); rw [gs.substSymTy_typeVar ntc hlt]; exact hdg
  | tuple elems =>
    subst hτ_c; simp only [SymTy.dagNoSelfNestedMut, all_attach_eq_sig, List.all_eq_true] at hτ
    simp only [GenSubst.substSymTy_tuple, SymTy.dagNoSelfNestedMut, all_attach_eq_sig, List.all_eq_true, List.mem_map]
    rintro _ ⟨e, he, rfl⟩; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    have hsub_r : ∀ r ∈ e.allRegions, r ∈ (SymTy.tuple elems).allRegions := fun r hr => by
      simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_flatMap]; exact ⟨e, he, hr⟩
    have hsub_v : ∀ v ∈ e.allTypeVars, v ∈ (SymTy.tuple elems).allTypeVars := fun v hv => by
      simp only [SymTy.allTypeVars, flatMap_attach_eq_sig, List.mem_flatMap]; exact ⟨e, he, hv⟩
    exact dagNoSelfNestedMut_substSymTy ntc e (hτ e he) (fun v hv => hty v (hsub_v v hv)) htr
      (fun r₁ h1 r₂ h2 => hreg_inj r₁ (hsub_r r₁ h1) r₂ (hsub_r r₂ h2))
      (fun ρ inner hir hiv hρ => hdisj ρ inner (fun r hr => hsub_r r (hir r hr)) (fun v hv => hsub_v v (hiv v hv)) (hsub_r ρ hρ))
  | array elem _ | slice elem | box elem | pattern elem _ =>
    subst hτ_c
    simpa [SymTy.dagNoSelfNestedMut] using dagNoSelfNestedMut_substSymTy ntc elem
      (by simpa [SymTy.dagNoSelfNestedMut] using hτ) (by simpa [SymTy.allTypeVars] using hty) htr
      (by simpa [SymTy.allRegions] using hreg_inj) (by simpa [SymTy.allRegions, SymTy.allTypeVars] using hdisj)
  | adt id rs ts cs trs =>
    subst hτ_c; simp only [SymTy.dagNoSelfNestedMut, all_attach_eq_sig, List.all_eq_true] at hτ
    simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics,
      SymTy.dagNoSelfNestedMut, all_attach_eq_sig, List.all_eq_true, List.mem_map]
    intro _ hm; obtain ⟨⟨e', he'⟩, -, rfl⟩ := hm; rw [List.mem_map] at he'; obtain ⟨⟨e, he⟩, -, rfl⟩ := he'
    have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
    have hsub_r : ∀ r ∈ e.allRegions, r ∈ (SymTy.adt id rs ts cs trs).allRegions := fun r hr => by
      simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨e, he, hr⟩)
    have hsub_v : ∀ v ∈ e.allTypeVars, v ∈ (SymTy.adt id rs ts cs trs).allTypeVars := fun v hv => by
      simp only [SymTy.allTypeVars, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hv⟩
    exact dagNoSelfNestedMut_substSymTy ntc e (hτ e he) (fun v hv => hty v (hsub_v v hv)) htr
      (fun r₁ h1 r₂ h2 => hreg_inj r₁ (hsub_r r₁ h1) r₂ (hsub_r r₂ h2))
      (fun ρ inner hir hiv hρ => hdisj ρ inner (fun r hr => hsub_r r (hir r hr)) (fun v hv => hsub_v v (hiv v hv)) (hsub_r ρ hρ))
  | ref ρ inner kind =>
    subst hτ_c
    have hsub_r : ∀ r ∈ inner.allRegions, r ∈ (SymTy.ref ρ inner kind).allRegions := fun r hr => by simp [SymTy.allRegions, hr]
    have hsub_v : ∀ v ∈ inner.allTypeVars, v ∈ (SymTy.ref ρ inner kind).allTypeVars := fun v hv => by simpa [SymTy.allTypeVars] using hv
    cases kind with
    | Shared =>
      rw [gs.substSymTy_ref]
      simpa [SymTy.dagNoSelfNestedMut] using dagNoSelfNestedMut_substSymTy ntc inner
        (by simpa [SymTy.dagNoSelfNestedMut] using hτ) (fun v hv => hty v (hsub_v v hv)) htr
        (fun r₁ h1 r₂ h2 => hreg_inj r₁ (hsub_r r₁ h1) r₂ (hsub_r r₂ h2))
        (fun ρ' in' hir hiv hρ' => hdisj ρ' in' (fun r hr => hsub_r r (hir r hr)) (fun v hv => hsub_v v (hiv v hv)) (hsub_r ρ' hρ'))
    | Mut =>
      simp only [SymTy.dagNoSelfNestedMut, Bool.and_eq_true, Bool.not_eq_true'] at hτ
      rw [gs.substSymTy_ref]; simp only [SymTy.dagNoSelfNestedMut, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, dagNoSelfNestedMut_substSymTy ntc inner hτ.2 (fun v hv => hty v (hsub_v v hv)) htr
        (fun r₁ h1 r₂ h2 => hreg_inj r₁ (hsub_r r₁ h1) r₂ (hsub_r r₂ h2))
        (fun ρ' in' hir hiv hρ' => hdisj ρ' in' (fun r hr => hsub_r r (hir r hr)) (fun v hv => hsub_v v (hiv v hv)) (hsub_r ρ' hρ'))⟩
      cases hc : (gs.substSymTy ntc inner).containsRegion (gs.mapRegionSingle ρ) with
      | false => rfl
      | true =>
        exfalso; rw [SymTy.containsRegion_iff_mem_allRegions] at hc
        rcases gs.allRegions_substSymTy_subset ntc inner _ hc with ⟨r, hr, heq⟩ | ⟨vid, hvid, _, hmem⟩ | ⟨cid, hlt, hmem⟩
        · have hsub := hreg_inj ρ (by simp [SymTy.allRegions]) r (hsub_r r hr) heq; subst hsub
          have hmem' := (SymTy.containsRegion_iff_mem_allRegions ρ inner).mpr hr; rw [hτ.1] at hmem'; cases hmem'
        · exact hdisj ρ inner hsub_r hsub_v (by simp [SymTy.allRegions]) hτ.1 vid hvid hmem
        · rw [(SymTraitRef.hasNoRegions_iff_allRegions_nil _).mp (htr cid hlt)] at hmem; cases hmem
termination_by sizeOf τ

/-! ### Finite-DAG Peeling Completeness & `isDagSig` Under `ValidTySubstMulti` / `ValidTySubstNested2` -/

private theorem exists_min_of_irrefl_trans {α : Type} (R : α → α → Prop)
    (hirr : ∀ x, ¬ R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z) :
    ∀ (xs : List α), xs ≠ [] → ∃ m ∈ xs, ∀ y ∈ xs, ¬ R y m
  | [], h => absurd rfl h
  | [x], _ => ⟨x, .head _, fun y hy => by simp only [List.mem_singleton] at hy; subst hy; exact hirr _⟩
  | x :: y :: ys, _ => by
    classical
    obtain ⟨m, hm, hmin⟩ := exists_min_of_irrefl_trans R hirr htrans (y :: ys) (by simp)
    by_cases hxm : R x m
    · refine ⟨x, .head _, fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hirr _) (fun hz' hzx => hmin z hz' (htrans hzx hxm))⟩
    · refine ⟨m, .tail _ hm, fun z hz => (List.mem_cons.mp hz).elim (fun h => h ▸ hxm) (fun hz' => hmin z hz')⟩

private theorem kahnOutlivesLayers_complete_of_rel (outlChildren : RegionVar → List RegionVar)
    (R : RegionVar → RegionVar → Prop) (hirr : ∀ x, ¬ R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z) :
    ∀ (n : Nat) (rem : List RegionVar), rem.length ≤ n →
      (∀ u ∈ rem, ∀ anc ∈ rem, u ∈ outlChildren anc → R anc u) →
      ∀ u ∈ rem, u ∈ (kahnOutlivesLayers outlChildren n rem).flatten
  | 0, rem, hlen, _, u, hu => by
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen); subst hnil; cases hu
  | n + 1, rem, hlen, hrel, u, hu => by
    dsimp only [kahnOutlivesLayers]
    by_cases hemp : rem.isEmpty = true
    · rw [List.isEmpty_iff] at hemp; subst hemp; cases hu
    · have hne : rem ≠ [] := fun h => hemp (by simp [h])
      have hbf : rem.isEmpty = false := Bool.eq_false_iff.mpr hemp; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨m, hm_rem, hm_min⟩ := exists_min_of_irrefl_trans R hirr htrans rem hne
      let ready := rem.filter fun v => rem.all fun anc => !(outlChildren anc).contains v
      let blocked := rem.filter fun v => rem.any fun anc => (outlChildren anc).contains v
      have hm_ready : m ∈ ready := by
        rw [List.mem_filter]; refine ⟨hm_rem, List.all_eq_true.mpr fun anc hanc => ?_⟩
        cases hc : (outlChildren anc).contains m
        · rfl
        · exact absurd (hrel m hm_rem anc hanc (List.contains_iff_mem.mp hc)) (hm_min anc hanc)
      have hready_ne : ready.isEmpty = false := by cases hr : ready with | nil => rw [hr] at hm_ready; cases hm_ready | cons _ _ => rfl
      dsimp only [ready] at hready_ne; simp only [hready_ne, Bool.false_eq_true, ↓reduceIte, List.flatten_cons, List.mem_append]
      by_cases hu_ready : u ∈ ready
      · exact Or.inl hu_ready
      · refine Or.inr ?_
        have hu_blk : u ∈ blocked := by
          rw [List.mem_filter]; refine ⟨hu, ?_⟩; rw [List.mem_filter] at hu_ready
          cases hany : rem.any (fun anc => (outlChildren anc).contains u)
          · exfalso; apply hu_ready; refine ⟨hu, List.all_eq_true.mpr fun anc hanc => ?_⟩
            cases hc : (outlChildren anc).contains u
            · rfl
            · have htrue : (rem.any fun anc => (outlChildren anc).contains u) = true := List.any_eq_true.mpr ⟨anc, hanc, hc⟩
              rw [htrue] at hany; cases hany
          · rfl
        have hblk_sub : ∀ x ∈ blocked, x ∈ rem := fun x hx => (List.mem_filter.mp hx).1
        have hm_false : (rem.any fun anc => (outlChildren anc).contains m) = false := by
          rw [List.any_eq_false]; intro anc hanc hc; exact hm_min anc hanc (hrel m hm_rem anc hanc (List.contains_iff_mem.mp hc))
        have hsub_len : blocked.length < rem.length := filter_length_lt_of_mem_false _ hm_rem hm_false
        exact kahnOutlivesLayers_complete_of_rel outlChildren R hirr htrans n blocked (by omega)
          (fun a ha b hb => hrel a (hblk_sub a ha) b (hblk_sub b hb)) u hu_blk

private theorem peelDagLayers_complete_of_rel (preds : DagNode → List DagNode)
    (R : DagNode → DagNode → Prop) (hirr : ∀ x, ¬ R x x) (htrans : ∀ {x y z}, R x y → R y z → R x z) :
    ∀ (n : Nat) (rem : List DagNode), rem.length ≤ n →
      (∀ u ∈ rem, ∀ p ∈ preds u, p ∈ rem → R p u) →
      ∀ u ∈ rem, ∃ l ∈ peelDagLayers preds n rem, u ∈ l
  | 0, rem, hlen, _, u, hu => by
    have hnil : rem = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen); subst hnil; cases hu
  | n + 1, rem, hlen, hrel, u, hu => by
    dsimp only [peelDagLayers]
    by_cases hemp : rem.isEmpty = true
    · rw [List.isEmpty_iff] at hemp; subst hemp; cases hu
    · have hne : rem ≠ [] := fun h => hemp (by simp [h])
      have hbf : rem.isEmpty = false := Bool.eq_false_iff.mpr hemp; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨m, hm_rem, hm_min⟩ := exists_min_of_irrefl_trans R hirr htrans rem hne
      have hm_ready : m ∈ (peelDagStep preds rem).1 := by
        dsimp only [peelDagStep]; rw [List.mem_filter]; refine ⟨hm_rem, List.all_eq_true.mpr fun p hp => ?_⟩
        cases hc : rem.contains p
        · rfl
        · exact absurd (hrel m hm_rem p hp (List.contains_iff_mem.mp hc)) (hm_min p (List.contains_iff_mem.mp hc))
      have hready_ne : (peelDagStep preds rem).1.isEmpty = false := by
        cases hr : (peelDagStep preds rem).1 with | nil => rw [hr] at hm_ready; cases hm_ready | cons _ _ => rfl
      simp only [hready_ne, Bool.false_eq_true, ↓reduceIte]
      by_cases hu_ready : u ∈ (peelDagStep preds rem).1
      · exact ⟨(peelDagStep preds rem).1, .head _, hu_ready⟩
      · have hu_blk : u ∈ (peelDagStep preds rem).2 := by
          dsimp only [peelDagStep] at hu_ready ⊢; rw [List.mem_filter]; refine ⟨hu, ?_⟩; rw [List.mem_filter] at hu_ready
          cases hany : (preds u).any (fun p => rem.contains p)
          · exfalso; apply hu_ready; refine ⟨hu, List.all_eq_true.mpr fun p hp => ?_⟩
            cases hc : rem.contains p
            · rfl
            · have := List.any_eq_true.mpr ⟨p, hp, hc⟩; rw [this] at hany; cases hany
          · rfl
        have hblk_sub : ∀ x ∈ (peelDagStep preds rem).2, x ∈ rem := fun x hx => (List.mem_filter.mp hx).1
        have hm_false : ((preds m).any fun p => rem.contains p) = false := by
          rw [List.any_eq_false]; intro p hp hc; exact hm_min p (List.contains_iff_mem.mp hc) (hrel m hm_rem p hp (List.contains_iff_mem.mp hc))
        have hsub_len : (peelDagStep preds rem).2.length < rem.length := filter_length_lt_of_mem_false _ hm_rem hm_false
        obtain ⟨l, hl, hul⟩ := peelDagLayers_complete_of_rel preds R hirr htrans n (peelDagStep preds rem).2 (by omega)
          (fun a ha p hp hpm => hrel a (hblk_sub a ha) p hp (hblk_sub p hpm)) u hu_blk
        exact ⟨l, .tail _ hl, hul⟩

private theorem outlivesChildrenFor_mem_outlives {sig : SymFunSig} {r_long r_short : RegionVar}
    (h : r_short ∈ outlivesChildrenFor sig r_long) : r_long ≠ r_short ∧ outlivesRel sig.outlives r_long r_short := by
  simp only [outlivesChildrenFor, List.mem_eraseDups, List.mem_filterMap] at h
  rcases h with ⟨⟨rl, rs⟩, hmem, hif⟩; split at hif
  · rename_i hc; simp only [Option.some.injEq] at hif; subst hif
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc; rcases hc with ⟨⟨⟨rfl, _⟩, hne⟩, _⟩; exact ⟨Ne.symm hne, hmem⟩
  · cases hif

/-- Whenever `OutlivesAcyclic sig.outlives` holds, Kahn peeling covers every active region of `sig`. -/
theorem isOutlivesDag_of_outlivesAcyclic {sig : SymFunSig} (hacyc : OutlivesAcyclic sig.outlives) :
    isOutlivesDag sig = true := by
  let R : RegionVar → RegionVar → Prop := fun a b => a ≠ b ∧ OutlivesClos sig.outlives a b
  have hirr : ∀ x, ¬ R x x := fun x h => h.1 rfl
  have htrans : ∀ {x y z}, R x y → R y z → R x z := fun ⟨hxy, h1⟩ ⟨_, h2⟩ => ⟨fun heq => hacyc _ _ hxy h1 (heq ▸ h2), h1.trans h2⟩
  simp only [isOutlivesDag, List.all_eq_true]; intro r hr
  exact List.contains_iff_mem.mpr (kahnOutlivesLayers_complete_of_rel (outlivesChildrenFor sig) R hirr htrans
    sig.activeRegions.length sig.activeRegions (Nat.le_refl _)
    (fun u _ anc _ hu => let h := outlivesChildrenFor_mem_outlives hu; ⟨h.1, .single h.2⟩) r hr)

/-- Whenever `callerOutlives` is acyclic, every `sig.outlives` edge is justified by
    `OutlivesClos callerOutlives`, and every nested inner region `ρ` outlives each of its
    `outerRegionsOfInner ρ`, `isDagSig sig = true ∧ (inferSigSlots sig).isDag = true`. -/
theorem isDagSig_of_justified {sig : SymFunSig} {callerOutlives : List (RegionVar × RegionVar)}
    (hacyc : OutlivesAcyclic callerOutlives)
    (houtl_just : ∀ p ∈ sig.outlives, OutlivesClos callerOutlives p.1 p.2)
    (hnested_just : ∀ ρ ∈ sig.nestedInnerRegions,
      ∀ ρ' ∈ sig.outerRegionsOfInner ρ, ρ' ≠ ρ ∧ OutlivesClos callerOutlives ρ ρ') :
    isDagSig sig = true ∧ (inferSigSlots sig).isDag = true := by
  have ho := isOutlivesDag_of_outlivesAcyclic (OutlivesAcyclic_of_clos_subset houtl_just hacyc)
  let R : DagNode → DagNode → Prop := fun p u =>
    (p.1 ≠ u.1 ∧ OutlivesClos callerOutlives u.1 p.1) ∨ (p.1 = u.1 ∧ p.2 = true ∧ u.2 = false)
  have hirr : ∀ x, ¬ R x x := by rintro ⟨r, b⟩ (⟨hne, _⟩ | ⟨_, h1, h2⟩); exact hne rfl; rw [h1] at h2; cases h2
  have htrans : ∀ {x y z}, R x y → R y z → R x z := by
    rintro ⟨rx, bx⟩ ⟨ry, by_⟩ ⟨rz, bz⟩ hxy hyz
    rcases hxy with ⟨hne1, hc1⟩ | ⟨heq1, ht1, hf1⟩ <;> rcases hyz with ⟨hne2, hc2⟩ | ⟨heq2, ht2, hf2⟩
    · refine Or.inl ⟨fun heq => ?_, hc2.trans hc1⟩; dsimp only at heq hc1 hc2 hne1 hne2; subst heq; exact hacyc ry rx (Ne.symm hne1) hc1 hc2
    · dsimp only at heq2; subst heq2; exact Or.inl ⟨hne1, hc1⟩
    · dsimp only at heq1; subst heq1; exact Or.inl ⟨hne2, hc2⟩
    · dsimp only at hf1 ht2; rw [hf1] at ht2; cases ht2
  have hreg_acyc : isRegionDagAcyclic sig = true := by
    simp only [isRegionDagAcyclic, List.all_eq_true]; intro u hu
    have hcomp := peelDagLayers_complete_of_rel (dagPredsOfNode sig) R hirr htrans
      (dagNodeList sig).length (dagNodeList sig) (Nat.le_refl _)
      (fun ⟨r, b⟩ ha p hp _ => by
        dsimp only [dagPredsOfNode] at hp
        cases b with
        | true =>
          simp only [↓reduceIte, List.mem_map, List.mem_filter] at hp; rcases hp with ⟨ρ', ⟨hρ', _⟩, rfl⟩
          have hni : r ∈ sig.nestedInnerRegions := by
            dsimp only [SymFunSig.nestedInnerRegions]; rw [List.mem_filter]
            have hr_act : r ∈ sig.activeRegions := by
              dsimp only [dagNodeList] at ha; obtain ⟨r₀, hr₀, hm⟩ := List.mem_flatMap.mp ha
              by_cases hni₀ : sig.nestedInnerRegions.contains r₀ = true
              · simp only [hni₀, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hm
                rcases hm with h1 | h2; cases h1; exact hr₀; cases h2
              · have hnf := Bool.eq_false_iff.mpr hni₀; simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hm; cases hm
            refine ⟨hr_act, ?_⟩; simp only [SymFunSig.isNestedInnerRegion, Bool.and_eq_true, bne_iff_ne]
            refine ⟨fun heq => SymFunSig.activeRegions_no_erased sig (heq ▸ hr_act), ?_⟩
            cases hnil : (sig.outerRegionsOfInner r).isEmpty with
            | false => rfl
            | true => rw [List.isEmpty_iff] at hnil; rw [hnil] at hρ'; cases hρ'
          exact Or.inl (hnested_just r hni ρ' hρ')
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map] at hp
          rcases hp with hpipe | ⟨rs, hrs, rfl⟩
          · split at hpipe
            · simp only [List.mem_singleton] at hpipe; subst hpipe; exact Or.inr ⟨rfl, rfl, rfl⟩
            · cases hpipe
          · have hch := outlivesChildrenFor_mem_outlives hrs; exact Or.inl ⟨Ne.symm hch.1, houtl_just _ hch.2⟩) u hu
    obtain ⟨l, hl, hul⟩ := hcomp; exact List.any_eq_true.mpr ⟨l, hl, List.contains_iff_mem.mpr hul⟩
  have hdag : isDagSig sig = true := by simp [isDagSig, ho, hreg_acyc]
  exact ⟨hdag, hdag⟩

/-- Mode-2 instantiation `isDag = true` theorem under `ValidTySubstMulti` / `ValidTySubstNested2`. -/
theorem substGSymFunSig_isDag_of_valid {tyArgOk : SymTy → Prop} {krate : Crate}
    {generics : GenericParams} {callerOutlives : List (RegionVar × RegionVar)}
    {gs : GenSubst} {carrierPairs : List (Nat × TypeVarId)}
    (hv : ValidTySubstCore tyArgOk krate generics callerOutlives gs carrierPairs)
    {sig : SymFunSig} {ntc : Nat}
    (hsig_outl : ∀ p ∈ sig.outlives,
      ∃ rid_l rid_s, rid_l < generics.numRegions ∧ rid_s < generics.numRegions ∧
        p.1 = .free rid_l ∧ p.2 = .free rid_s ∧ OutlivesClos callerOutlives (gs.regSubst rid_l) (gs.regSubst rid_s))
    (hsig_carrier : ∀ p ∈ (sig.inputs.flatMap instSigGCarrierPairsOfTy) ++ instSigGCarrierPairsOfTy sig.output, p ∈ carrierPairs)
    (hnested_just : let sig' := substGSymFunSig sig gs ntc callerOutlives
      ∀ ρ ∈ sig'.nestedInnerRegions, ∀ ρ' ∈ sig'.outerRegionsOfInner ρ, ρ' ≠ ρ ∧ OutlivesClos callerOutlives ρ ρ') :
    let sig' := substGSymFunSig sig gs ntc callerOutlives
    OutlivesAcyclic sig'.outlives ∧ .erased ∉ sig'.activeRegions ∧ isDagSig sig' = true ∧ (inferSigSlots sig').isDag = true := by
  have hjust := instSigGOutlives_justified (ntc := ntc) hv hsig_outl hsig_carrier
  have hacyc := OutlivesAcyclic_of_clos_subset hjust hv.2.2.2.2.2.2.2.1
  have hdag := isDagSig_of_justified hv.2.2.2.2.2.2.2.1 hjust hnested_just
  exact ⟨hacyc, erased_not_mem_substGSymFunSig_activeRegions sig gs ntc callerOutlives, hdag.1, hdag.2⟩

/-! ### `SymFunSig.dagWellScopedFor` Preservation & `checkSubstGSigIsDag` -/

mutual
  theorem SymTraitRef.dagWellScoped_allRegions {nt nc : Nat} {regOk : RegionVar → Bool}
      (tr : SymTraitRef) (hw : tr.dagWellScoped nt nc regOk = true) : ∀ r ∈ tr.allRegions, regOk r = true := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.allRegions]
    | parentClause b _ | itemClause b _ _ =>
      rw [htr] at hw; intro r hr
      exact SymTraitRef.dagWellScoped_allRegions b (by simpa [SymTraitRef.dagWellScoped] using hw) r (by simpa [htr, SymTraitRef.allRegions] using hr)
    | traitImpl id rs ts cs trs =>
      rw [htr] at hw; intro r hr
      simp only [SymTraitRef.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hw
      simp only [SymTraitRef.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap] at hr
      rcases hr with (h | ⟨t, ht, hrt⟩) | ⟨tr', htr', hrtr⟩
      · exact hw.1.1 r h
      · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact SymTy.dagWellScoped_allRegions t (hw.1.2 t ht) r hrt
      · have : sizeOf tr' < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt htr'
        exact SymTraitRef.dagWellScoped_allRegions tr' (hw.2 tr' htr') r hrtr
    | builtinOrAuto tid assocTys =>
      rw [htr] at hw; intro r hr
      simp only [SymTraitRef.dagWellScoped, List.all_eq_true] at hw
      simp only [SymTraitRef.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
      obtain ⟨⟨aid, t⟩, ht, hrt⟩ := hr
      have : sizeOf t < 1 + tid + sizeOf assocTys := by
        have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
        simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
      exact SymTy.dagWellScoped_allRegions t (hw ⟨(aid, t), ht⟩ (List.mem_attach _ _)) r hrt
  termination_by sizeOf tr
  decreasing_by
    all_goals first | decreasing_tactic | (simp_wf; rw [htr]; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec]; omega)

  theorem SymTy.dagWellScoped_allRegions {nt nc : Nat} {regOk : RegionVar → Bool}
      (t : SymTy) (hw : t.dagWellScoped nt nc regOk = true) : ∀ r ∈ t.allRegions, regOk r = true := by
    cases ht : t with
    | scalar _ | typeVar _ | never => simp [SymTy.allRegions]
    | tuple elems =>
      subst ht; intro r hr; simp only [SymTy.dagWellScoped, all_attach_eq_sig, List.all_eq_true] at hw
      simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_flatMap] at hr; obtain ⟨e, he, hre⟩ := hr
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.dagWellScoped_allRegions e (hw e he) r hre
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ =>
      subst ht; intro r hr; exact SymTy.dagWellScoped_allRegions e (by simpa [SymTy.dagWellScoped] using hw) r (by simpa [SymTy.allRegions] using hr)
    | ref ρ inner k =>
      subst ht; intro r hr; simp only [SymTy.dagWellScoped, Bool.and_eq_true] at hw; simp only [SymTy.allRegions, List.mem_cons] at hr
      rcases hr with rfl | hri; exact hw.1; exact SymTy.dagWellScoped_allRegions inner hw.2 r hri
    | fnDef fp rs =>
      subst ht; intro r hr; simp only [SymTy.dagWellScoped, List.all_eq_true] at hw; exact hw r (by simpa [SymTy.allRegions] using hr)
    | fnPtr inputs output =>
      subst ht; intro r hr; simp only [SymTy.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hw
      simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap] at hr
      rcases hr with ⟨e, he, hre⟩ | hro
      · have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact SymTy.dagWellScoped_allRegions e (hw.1 e he) r hre
      · exact SymTy.dagWellScoped_allRegions output hw.2 r hro
    | adt id rs ts cs trs =>
      subst ht; intro r hr; simp only [SymTy.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hw
      simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap] at hr
      rcases hr with (h | ⟨e, he, hre⟩) | ⟨tr, htr, hrtr⟩
      · exact hw.1.1 r h
      · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact SymTy.dagWellScoped_allRegions e (hw.1.2 e he) r hre
      · have : sizeOf tr < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt htr
        exact SymTraitRef.dagWellScoped_allRegions tr (hw.2 tr htr) r hrtr
    | traitType tr aid =>
      subst ht; intro r hr; exact SymTraitRef.dagWellScoped_allRegions tr (by simpa [SymTy.dagWellScoped] using hw) r (by simpa [SymTy.allRegions] using hr)
  termination_by sizeOf t
end

mutual
  theorem SymTraitRef.dagWellScoped_substGenerics {nt_p nc_p nt_c nc_c : Nat}
      {regOk_p regOk_c : RegionVar → Bool} (regArgs : List RegionVar) (tyArgs : List SymTy) (trArgs : List SymTraitRef)
      (hreg : ∀ r, regOk_p r = true → regOk_c (localSubstRegArg regArgs r) = true)
      (hty : ∀ vid < nt_p, ∃ t, tyArgs[vid]? = some t ∧ t.dagWellScoped nt_c nc_c regOk_c = true)
      (htr : ∀ cid < nc_p, ∃ tr', trArgs[cid]? = some tr' ∧ tr'.dagWellScoped nt_c nc_c regOk_c = true)
      (tr : SymTraitRef) (hw : tr.dagWellScoped nt_p nc_p regOk_p = true) :
      (tr.substGenerics regArgs tyArgs trArgs).dagWellScoped nt_c nc_c regOk_c = true := by
    cases htr_c : tr with
    | clause cid =>
      rw [htr_c] at hw; simp only [SymTraitRef.dagWellScoped, decide_eq_true_eq] at hw
      obtain ⟨tr', hget, hw'⟩ := htr cid hw; simp [SymTraitRef.substGenerics, hget, hw']
    | selfId => simp [SymTraitRef.substGenerics, SymTraitRef.dagWellScoped]
    | parentClause b _ | itemClause b _ _ =>
      rw [htr_c] at hw
      simpa [SymTraitRef.substGenerics, SymTraitRef.dagWellScoped] using
        SymTraitRef.dagWellScoped_substGenerics regArgs tyArgs trArgs hreg hty htr b (by simpa [SymTraitRef.dagWellScoped] using hw)
    | traitImpl id rs ts cs trs =>
      rw [htr_c] at hw; simp only [SymTraitRef.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hw
      simp only [SymTraitRef.substGenerics, SymTraitRef.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true, List.mem_map]
      refine ⟨⟨fun _ hrm => ?_, fun _ htm => ?_⟩, fun _ hrm => ?_⟩
      · obtain ⟨r, hr, rfl⟩ := hrm; have := hreg r (hw.1.1 r hr)
        cases r with | free _ => exact this | bound d _ => cases d <;> exact this | body _ | erased => exact this
      · obtain ⟨⟨t, ht⟩, -, rfl⟩ := htm; have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact SymTy.dagWellScoped_substGenerics regArgs tyArgs trArgs hreg hty htr t (hw.1.2 t ht)
      · obtain ⟨⟨r, hr⟩, -, rfl⟩ := hrm; have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        exact SymTraitRef.dagWellScoped_substGenerics regArgs tyArgs trArgs hreg hty htr r (hw.2 r hr)
    | builtinOrAuto tid assocTys =>
      rw [htr_c] at hw; simp only [SymTraitRef.dagWellScoped, List.all_eq_true] at hw
      simp only [SymTraitRef.substGenerics, SymTraitRef.dagWellScoped, List.all_eq_true, List.mem_attach, true_implies]
      rintro ⟨⟨aid, t'⟩, ht'⟩; rw [List.mem_map] at ht'; obtain ⟨⟨⟨aid₀, t⟩, ht⟩, -, heq⟩ := ht'; cases heq
      have : sizeOf t < 1 + tid + sizeOf assocTys := by
        have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
      exact SymTy.dagWellScoped_substGenerics regArgs tyArgs trArgs hreg hty htr t (hw ⟨(aid₀, t), ht⟩ (List.mem_attach _ _))
  termination_by sizeOf tr
  decreasing_by
    all_goals first | decreasing_tactic | (simp_wf; rw [htr_c]; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec]; omega)

  theorem SymTy.dagWellScoped_substGenerics {nt_p nc_p nt_c nc_c : Nat}
      {regOk_p regOk_c : RegionVar → Bool} (regArgs : List RegionVar) (tyArgs : List SymTy) (trArgs : List SymTraitRef)
      (hreg : ∀ r, regOk_p r = true → regOk_c (localSubstRegArg regArgs r) = true)
      (hty : ∀ vid < nt_p, ∃ t, tyArgs[vid]? = some t ∧ t.dagWellScoped nt_c nc_c regOk_c = true)
      (htr : ∀ cid < nc_p, ∃ tr', trArgs[cid]? = some tr' ∧ tr'.dagWellScoped nt_c nc_c regOk_c = true)
      (t : SymTy) (hw : t.dagWellScoped nt_p nc_p regOk_p = true) :
      (t.substGenerics regArgs tyArgs trArgs).dagWellScoped nt_c nc_c regOk_c = true := by
    cases ht_c : t with
    | scalar _ | never => simp [SymTy.substGenerics, SymTy.dagWellScoped]
    | typeVar vid =>
      subst ht_c; simp only [SymTy.dagWellScoped, decide_eq_true_eq] at hw
      obtain ⟨u, hget, hu⟩ := hty vid hw; simp [SymTy.substGenerics, hget, hu]
    | tuple elems =>
      subst ht_c; simp only [SymTy.dagWellScoped, all_attach_eq_sig, List.all_eq_true] at hw
      simp only [SymTy.substGenerics, SymTy.dagWellScoped, all_attach_eq_sig, List.all_eq_true, List.mem_map]
      intro _ hm; obtain ⟨⟨e, he⟩, -, rfl⟩ := hm; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.dagWellScoped_substGenerics regArgs tyArgs trArgs hreg hty htr e (hw e he)
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ =>
      subst ht_c; simpa [SymTy.substGenerics, SymTy.dagWellScoped] using
        SymTy.dagWellScoped_substGenerics regArgs tyArgs trArgs hreg hty htr e (by simpa [SymTy.dagWellScoped] using hw)
    | ref ρ inner k =>
      subst ht_c; simp only [SymTy.dagWellScoped, Bool.and_eq_true] at hw; simp only [SymTy.substGenerics, SymTy.dagWellScoped, Bool.and_eq_true]
      refine ⟨?_, SymTy.dagWellScoped_substGenerics regArgs tyArgs trArgs hreg hty htr inner hw.2⟩
      have := hreg ρ hw.1; cases ρ with | free _ => exact this | bound d _ => cases d <;> exact this | body _ | erased => exact this
    | fnDef fp rs =>
      subst ht_c; simp only [SymTy.dagWellScoped, List.all_eq_true] at hw
      simp only [SymTy.substGenerics, SymTy.dagWellScoped, List.all_eq_true, List.mem_map]
      rintro _ ⟨r, hr, rfl⟩; have := hreg r (hw r hr)
      cases r with | free _ => exact this | bound d _ => cases d <;> exact this | body _ | erased => exact this
    | fnPtr inputs output =>
      subst ht_c; simp only [SymTy.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hw
      simp only [SymTy.substGenerics, SymTy.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true, List.mem_map]
      refine ⟨fun _ hm => ?_, SymTy.dagWellScoped_substGenerics regArgs tyArgs trArgs hreg hty htr output hw.2⟩
      obtain ⟨⟨e, he⟩, -, rfl⟩ := hm; have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
      exact SymTy.dagWellScoped_substGenerics regArgs tyArgs trArgs hreg hty htr e (hw.1 e he)
    | adt id rs ts cs trs =>
      subst ht_c; simp only [SymTy.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hw
      simp only [SymTy.substGenerics, SymTy.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true, List.mem_map]
      refine ⟨⟨fun _ hrm => ?_, fun _ htm => ?_⟩, fun _ hrm => ?_⟩
      · obtain ⟨r, hr, rfl⟩ := hrm; have := hreg r (hw.1.1 r hr)
        cases r with | free _ => exact this | bound d _ => cases d <;> exact this | body _ | erased => exact this
      · obtain ⟨⟨e, he⟩, -, rfl⟩ := htm; have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact SymTy.dagWellScoped_substGenerics regArgs tyArgs trArgs hreg hty htr e (hw.1.2 e he)
      · obtain ⟨⟨r, hr⟩, -, rfl⟩ := hrm; have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        exact SymTraitRef.dagWellScoped_substGenerics regArgs tyArgs trArgs hreg hty htr r (hw.2 r hr)
    | traitType tr aid =>
      subst ht_c; simpa [SymTy.substGenerics, SymTy.dagWellScoped] using
        SymTraitRef.dagWellScoped_substGenerics regArgs tyArgs trArgs hreg hty htr tr (by simpa [SymTy.dagWellScoped] using hw)
  termination_by sizeOf t
end

mutual
  theorem SymTraitRef.dagWellScoped_substRegion {nt nc : Nat} {regOk₁ regOk₂ : RegionVar → Bool} (f : RegionVar → RegionVar)
      (hreg : ∀ r, regOk₁ r = true → regOk₂ (f r) = true) (tr : SymTraitRef) (hw : tr.dagWellScoped nt nc regOk₁ = true) :
      (tr.substRegion f).dagWellScoped nt nc regOk₂ = true := by
    cases htr : tr with
    | clause _ => rw [htr] at hw; simp only [SymTraitRef.substRegion, SymTraitRef.dagWellScoped] at hw ⊢; exact hw
    | selfId => simp [SymTraitRef.substRegion, SymTraitRef.dagWellScoped]
    | parentClause b _ | itemClause b _ _ =>
      rw [htr] at hw; simpa [SymTraitRef.substRegion, SymTraitRef.dagWellScoped] using
        SymTraitRef.dagWellScoped_substRegion f hreg b (by simpa [SymTraitRef.dagWellScoped] using hw)
    | traitImpl id rs ts cs trs =>
      rw [htr] at hw; simp only [SymTraitRef.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hw
      simp only [SymTraitRef.substRegion, SymTraitRef.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true, List.mem_map]
      refine ⟨⟨fun _ hrm => by obtain ⟨r, hr, rfl⟩ := hrm; exact hreg r (hw.1.1 r hr), fun _ htm => ?_⟩, fun _ hrm => ?_⟩
      · obtain ⟨⟨t, ht⟩, -, rfl⟩ := htm; have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact SymTy.dagWellScoped_substRegion f hreg t (hw.1.2 t ht)
      · obtain ⟨⟨r, hr⟩, -, rfl⟩ := hrm; have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        exact SymTraitRef.dagWellScoped_substRegion f hreg r (hw.2 r hr)
    | builtinOrAuto tid assocTys =>
      rw [htr] at hw; simp only [SymTraitRef.dagWellScoped, List.all_eq_true] at hw
      simp only [SymTraitRef.substRegion, SymTraitRef.dagWellScoped, List.all_eq_true, List.mem_attach, true_implies]
      rintro ⟨⟨aid, t'⟩, ht'⟩; rw [List.mem_map] at ht'; obtain ⟨⟨⟨aid₀, t⟩, ht⟩, -, heq⟩ := ht'; cases heq
      have : sizeOf t < 1 + tid + sizeOf assocTys := by
        have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
      exact SymTy.dagWellScoped_substRegion f hreg t (hw ⟨(aid₀, t), ht⟩ (List.mem_attach _ _))
  termination_by sizeOf tr
  decreasing_by
    all_goals first | decreasing_tactic | (simp_wf; rw [htr]; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec]; omega)

  theorem SymTy.dagWellScoped_substRegion {nt nc : Nat} {regOk₁ regOk₂ : RegionVar → Bool} (f : RegionVar → RegionVar)
      (hreg : ∀ r, regOk₁ r = true → regOk₂ (f r) = true) (t : SymTy) (hw : t.dagWellScoped nt nc regOk₁ = true) :
      (t.substRegion f).dagWellScoped nt nc regOk₂ = true := by
    cases ht : t with
    | scalar _ | never => simp [SymTy.substRegion, SymTy.dagWellScoped]
    | typeVar _ => subst ht; simp only [SymTy.substRegion, SymTy.dagWellScoped] at hw ⊢; exact hw
    | tuple elems =>
      subst ht; simp only [SymTy.dagWellScoped, all_attach_eq_sig, List.all_eq_true] at hw
      simp only [SymTy.substRegion, SymTy.dagWellScoped, all_attach_eq_sig, List.all_eq_true, List.mem_map]
      intro _ hm; obtain ⟨⟨e, he⟩, -, rfl⟩ := hm; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.dagWellScoped_substRegion f hreg e (hw e he)
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ =>
      subst ht; simpa [SymTy.substRegion, SymTy.dagWellScoped] using
        SymTy.dagWellScoped_substRegion f hreg e (by simpa [SymTy.dagWellScoped] using hw)
    | ref ρ inner k =>
      subst ht; simp only [SymTy.dagWellScoped, Bool.and_eq_true] at hw; simp only [SymTy.substRegion, SymTy.dagWellScoped, Bool.and_eq_true]
      exact ⟨hreg ρ hw.1, SymTy.dagWellScoped_substRegion f hreg inner hw.2⟩
    | fnDef fp rs =>
      subst ht; simp only [SymTy.dagWellScoped, List.all_eq_true] at hw
      simp only [SymTy.substRegion, SymTy.dagWellScoped, List.all_eq_true, List.mem_map]; rintro _ ⟨r, hr, rfl⟩; exact hreg r (hw r hr)
    | fnPtr inputs output =>
      subst ht; simp only [SymTy.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hw
      simp only [SymTy.substRegion, SymTy.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true, List.mem_map]
      refine ⟨fun _ hm => ?_, SymTy.dagWellScoped_substRegion f hreg output hw.2⟩
      obtain ⟨⟨e, he⟩, -, rfl⟩ := hm; have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
      exact SymTy.dagWellScoped_substRegion f hreg e (hw.1 e he)
    | adt id rs ts cs trs =>
      subst ht; simp only [SymTy.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hw
      simp only [SymTy.substRegion, SymTy.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true, List.mem_map]
      refine ⟨⟨fun _ hrm => by obtain ⟨r, hr, rfl⟩ := hrm; exact hreg r (hw.1.1 r hr), fun _ htm => ?_⟩, fun _ hrm => ?_⟩
      · obtain ⟨⟨e, he⟩, -, rfl⟩ := htm; have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact SymTy.dagWellScoped_substRegion f hreg e (hw.1.2 e he)
      · obtain ⟨⟨r, hr⟩, -, rfl⟩ := hrm; have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        exact SymTraitRef.dagWellScoped_substRegion f hreg r (hw.2 r hr)
    | traitType tr aid =>
      subst ht; simpa [SymTy.substRegion, SymTy.dagWellScoped] using
        SymTraitRef.dagWellScoped_substRegion f hreg tr (by simpa [SymTy.dagWellScoped] using hw)
  termination_by sizeOf t
end

mutual
  theorem SymTraitRef.dagWellScoped_of_allRegions {nt nc : Nat} {regOk₁ regOk₂ : RegionVar → Bool}
      (tr : SymTraitRef) (hw : tr.dagWellScoped nt nc regOk₁ = true)
      (hreg : ∀ r ∈ tr.allRegions, regOk₁ r = true → regOk₂ r = true) : tr.dagWellScoped nt nc regOk₂ = true := by
    cases htr : tr with
    | clause _ => rw [htr] at hw; simp only [SymTraitRef.dagWellScoped] at hw ⊢; exact hw
    | selfId => simp [SymTraitRef.dagWellScoped]
    | parentClause b _ | itemClause b _ _ =>
      rw [htr] at hw hreg; simpa [SymTraitRef.dagWellScoped] using
        SymTraitRef.dagWellScoped_of_allRegions b (by simpa [SymTraitRef.dagWellScoped] using hw) (by simpa [SymTraitRef.allRegions] using hreg)
    | traitImpl id rs ts cs trs =>
      rw [htr] at hw hreg; simp only [SymTraitRef.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hw ⊢
      refine ⟨⟨fun r hr => hreg r (by simp [SymTraitRef.allRegions, hr]) (hw.1.1 r hr), fun t ht => ?_⟩, fun r hr => ?_⟩
      · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact SymTy.dagWellScoped_of_allRegions t (hw.1.2 t ht) fun r' hr' =>
          hreg r' (by simp only [SymTraitRef.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨t, ht, hr'⟩))
      · have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        exact SymTraitRef.dagWellScoped_of_allRegions r (hw.2 r hr) fun r' hr' =>
          hreg r' (by simp only [SymTraitRef.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨r, hr, hr'⟩)
    | builtinOrAuto tid assocTys =>
      rw [htr] at hw hreg; simp only [SymTraitRef.dagWellScoped, List.all_eq_true] at hw ⊢
      rintro ⟨⟨aid, t⟩, ht⟩ _
      have : sizeOf t < 1 + tid + sizeOf assocTys := by
        have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
      exact SymTy.dagWellScoped_of_allRegions t (hw ⟨(aid, t), ht⟩ (List.mem_attach _ _)) fun r' hr' =>
        hreg r' (by simp only [SymTraitRef.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]; exact ⟨(aid, t), ht, hr'⟩)
  termination_by sizeOf tr
  decreasing_by
    all_goals first | decreasing_tactic | (simp_wf; rw [htr]; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec]; omega)

  theorem SymTy.dagWellScoped_of_allRegions {nt nc : Nat} {regOk₁ regOk₂ : RegionVar → Bool}
      (t : SymTy) (hw : t.dagWellScoped nt nc regOk₁ = true)
      (hreg : ∀ r ∈ t.allRegions, regOk₁ r = true → regOk₂ r = true) : t.dagWellScoped nt nc regOk₂ = true := by
    cases ht : t with
    | scalar _ | never => simp [SymTy.dagWellScoped]
    | typeVar _ => subst ht; simp only [SymTy.dagWellScoped] at hw ⊢; exact hw
    | tuple elems =>
      subst ht; simp only [SymTy.dagWellScoped, all_attach_eq_sig, List.all_eq_true] at hw ⊢
      intro e he; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.dagWellScoped_of_allRegions e (hw e he) fun r' hr' =>
        hreg r' (by simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_flatMap]; exact ⟨e, he, hr'⟩)
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ =>
      subst ht; simpa [SymTy.dagWellScoped] using
        SymTy.dagWellScoped_of_allRegions e (by simpa [SymTy.dagWellScoped] using hw) (by simpa [SymTy.allRegions] using hreg)
    | ref ρ inner k =>
      subst ht; simp only [SymTy.dagWellScoped, Bool.and_eq_true] at hw ⊢
      exact ⟨hreg ρ (by simp [SymTy.allRegions]) hw.1, SymTy.dagWellScoped_of_allRegions inner hw.2 fun r' hr' => hreg r' (by simp [SymTy.allRegions, hr'])⟩
    | fnDef fp rs =>
      subst ht; simp only [SymTy.dagWellScoped, List.all_eq_true] at hw ⊢; intro r hr; exact hreg r (by simpa [SymTy.allRegions] using hr) (hw r hr)
    | fnPtr inputs output =>
      subst ht; simp only [SymTy.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hw ⊢
      refine ⟨fun e he => ?_, SymTy.dagWellScoped_of_allRegions output hw.2 fun r' hr' =>
        hreg r' (by simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_append]; exact Or.inr hr')⟩
      have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
      exact SymTy.dagWellScoped_of_allRegions e (hw.1 e he) fun r' hr' =>
        hreg r' (by simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hr'⟩)
    | adt id rs ts cs trs =>
      subst ht; simp only [SymTy.dagWellScoped, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hw ⊢
      refine ⟨⟨fun r hr => hreg r (by simp [SymTy.allRegions, hr]) (hw.1.1 r hr), fun e he => ?_⟩, fun r hr => ?_⟩
      · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact SymTy.dagWellScoped_of_allRegions e (hw.1.2 e he) fun r' hr' =>
          hreg r' (by simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inr ⟨e, he, hr'⟩))
      · have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        exact SymTraitRef.dagWellScoped_of_allRegions r (hw.2 r hr) fun r' hr' =>
          hreg r' (by simp only [SymTy.allRegions, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨r, hr, hr'⟩)
    | traitType tr aid =>
      subst ht; simpa [SymTy.dagWellScoped] using
        SymTraitRef.dagWellScoped_of_allRegions tr (by simpa [SymTy.dagWellScoped] using hw) (by simpa [SymTy.allRegions] using hreg)
  termination_by sizeOf t
end

/-- Preservation of `SymFunSig.dagWellScopedFor` across `substGSymFunSig` and `substGExtraLocals`. -/
theorem dagWellScopedFor_substGSymFunSig (fd_poly fd_inst : FunDecl) (sig : SymFunSig)
    (gs : GenSubst) (callerOutlives : List (RegionVar × RegionVar)) (extraLocals : List (LocalId × SymTy))
    (hnt_le : fd_poly.generics.numTypes ≤ gs.numTypes) (hnr_le : fd_poly.generics.numRegions ≤ gs.numRegions)
    (hpoly : sig.dagWellScopedFor fd_poly (extraLocals.map Prod.snd) = true)
    (hreg_free : ∀ rid < fd_poly.generics.numRegions, ∃ rid', gs.regSubst rid = .free rid' ∧ rid' < fd_inst.generics.numRegions)
    (hty_ws : ∀ vid < fd_poly.generics.numTypes,
      (gs.tySubst vid).dagWellScoped fd_inst.generics.numTypes fd_inst.generics.numTraitClauses
        (fun | .erased => true | .free rid => rid < fd_inst.generics.numRegions | _ => false) = true)
    (htr_ws : ∀ cid < fd_poly.generics.numTraitClauses,
      (gs.traitSubst cid).dagWellScoped fd_inst.generics.numTypes fd_inst.generics.numTraitClauses
        (fun | .erased => true | .free rid => rid < fd_inst.generics.numRegions | _ => false) = true) :
    let sig' := substGSymFunSig sig gs fd_poly.generics.numTraitClauses callerOutlives
    sig'.dagWellScopedFor fd_inst ((substGExtraLocals gs fd_poly.generics.numTraitClauses extraLocals).map Prod.snd) = true := by
  let sig' := substGSymFunSig sig gs fd_poly.generics.numTraitClauses callerOutlives
  let nr_c := fd_inst.generics.numRegions; let nt_c := fd_inst.generics.numTypes; let nc_c := fd_inst.generics.numTraitClauses
  let freeOk_c : RegionVar → Bool | .erased => true | .free rid => rid < nr_c | _ => false
  simp only [SymFunSig.dagWellScopedFor, Bool.and_eq_true, List.all_eq_true] at hpoly
  rcases hpoly with ⟨⟨⟨hact_p, hins_p⟩, hout_p⟩, hext_p⟩
  have hall_dag_free : ∀ (t : SymTy),
      t.dagWellScoped fd_poly.generics.numTypes fd_poly.generics.numTraitClauses
        (fun | .erased => true | .free rid => rid < fd_poly.generics.numRegions && sig.activeRegions.contains (.free rid) | .bound _ _ | .body _ => false) = true →
      (gs.substSymTy fd_poly.generics.numTraitClauses t).dagWellScoped nt_c nc_c freeOk_c = true := by
    intro t ht
    let polySigRegOk : RegionVar → Bool := fun | .erased => true | .free rid => rid < fd_poly.generics.numRegions && sig.activeRegions.contains (.free rid) | .bound _ _ | .body _ => false
    refine SymTy.dagWellScoped_substGenerics (regOk_p := polySigRegOk)
      gs.regArgs gs.tyArgs (gs.trArgs fd_poly.generics.numTraitClauses) (fun r hr => ?_)
      (fun vid hvid => ⟨gs.tySubst vid, by simp [gs.getElem?_tyArgs, Nat.lt_of_lt_of_le hvid hnt_le], hty_ws vid hvid⟩)
      (fun cid hcid => ⟨gs.traitSubst cid, by simp [gs.getElem?_trArgs, hcid], htr_ws cid hcid⟩)
      (t.substRegion gs.substBodyRegion) (SymTy.dagWellScoped_substRegion gs.substBodyRegion (fun r hr => ?_) t ht)
    · cases r with
      | erased => rfl
      | free rid =>
        simp only [polySigRegOk, Bool.and_eq_true, decide_eq_true_eq] at hr
        obtain ⟨rid', heq, hlt'⟩ := hreg_free rid hr.1
        simp [localSubstRegArg, gs.getElem?_regArgs, Nat.lt_of_lt_of_le hr.1 hnr_le, heq, hlt']
      | bound _ _ | body _ => simp [polySigRegOk] at hr
    · cases r with | erased => rfl | free rid => simpa [polySigRegOk, GenSubst.substBodyRegion] using hr | bound _ _ | body _ => simp at hr
  have hact_c : sig'.activeRegions.all (fun | .free rid => rid < nr_c | _ => false) = true := by
    rw [List.all_eq_true]; intro ρ hρ; rw [mem_substGSymFunSig_activeRegions_iff] at hρ
    simp only [substGSymFunSig, instSigGRegions, mem_dedupRegions_iff, List.mem_append, List.mem_filter, List.mem_map, List.mem_flatMap, bne_iff_ne] at hρ
    rcases hρ with ⟨⟨r, hr, hreq⟩, hne⟩ | (⟨t', ht', hact⟩ | hact)
    · rw [← hreq] at hne ⊢
      have hfr := hact_p r (by simp only [SymFunSig.activeRegions, List.mem_filter, List.mem_eraseDups, bne_iff_ne]; exact ⟨hr, fun heq => hne (by subst heq; rfl)⟩)
      cases r with
      | free rid => simp only [decide_eq_true_eq] at hfr; obtain ⟨rid', heq, hlt'⟩ := hreg_free rid hfr; simp [GenSubst.mapRegionSingle, Nat.lt_of_lt_of_le hfr hnr_le, heq, hlt', nr_c]
      | bound _ _ | body _ | erased => simp at hfr
    · obtain ⟨t, ht, rfl⟩ := ht'; have hw_f := hall_dag_free t (hins_p t ht)
      simp only [activeRegionsOf, mem_dedupRegions_iff, List.mem_filter, bne_iff_ne] at hact
      have hok := SymTy.dagWellScoped_allRegions _ hw_f ρ hact.1
      cases ρ with | free rid => simpa [freeOk_c] using hok | erased => exact absurd rfl hact.2 | bound _ _ | body _ => simp [freeOk_c] at hok
    · have hw_f := hall_dag_free sig.output hout_p; simp only [activeRegionsOf, mem_dedupRegions_iff, List.mem_filter, bne_iff_ne] at hact
      have hok := SymTy.dagWellScoped_allRegions _ hw_f ρ hact.1
      cases ρ with | free rid => simpa [freeOk_c] using hok | erased => exact absurd rfl hact.2 | bound _ _ | body _ => simp [freeOk_c] at hok
  have hin_mem_sig : ∀ t ∈ sig.inputs, ∀ r ∈ (gs.substSymTy fd_poly.generics.numTraitClauses t).allRegions, r ≠ .erased → r ∈ sig'.activeRegions := fun t ht r hr hne => by
    rw [mem_substGSymFunSig_activeRegions_iff]; simp only [substGSymFunSig, instSigGRegions, mem_dedupRegions_iff, List.mem_append, List.mem_flatMap]
    exact Or.inr (Or.inl ⟨_, List.mem_map_of_mem ht, by simp [activeRegionsOf, hr, hne]⟩)
  have hout_mem_sig : ∀ r ∈ (gs.substSymTy fd_poly.generics.numTraitClauses sig.output).allRegions, r ≠ .erased → r ∈ sig'.activeRegions := fun r hr hne => by
    rw [mem_substGSymFunSig_activeRegions_iff]; simp only [substGSymFunSig, instSigGRegions, mem_dedupRegions_iff, List.mem_append]
    exact Or.inr (Or.inr (by simp [activeRegionsOf, hr, hne]))
  have hin_ws : sig'.inputs.all (SymTy.dagWellScoped nt_c nc_c (fun | .erased => true | .free rid => rid < nr_c && sig'.activeRegions.contains (.free rid) | .bound _ _ | .body _ => false)) = true := by
    rw [List.all_eq_true]; intro t' ht'; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    exact SymTy.dagWellScoped_of_allRegions _ (hall_dag_free t (hins_p t ht)) fun r hr hok => by
      cases r with | erased => rfl | free rid => simp only [freeOk_c] at hok; simp [hok, hin_mem_sig t ht _ hr (by intro h; cases h)] | bound _ _ | body _ => simp [freeOk_c] at hok
  have hout_ws : sig'.output.dagWellScoped nt_c nc_c (fun | .erased => true | .free rid => rid < nr_c && sig'.activeRegions.contains (.free rid) | .bound _ _ | .body _ => false) = true :=
    SymTy.dagWellScoped_of_allRegions _ (hall_dag_free sig.output hout_p) fun r hr hok => by
      cases r with | erased => rfl | free rid => simp only [freeOk_c] at hok; simp [hok, hout_mem_sig _ hr (by intro h; cases h)] | bound _ _ | body _ => simp [freeOk_c] at hok
  have hext_ws : ((substGExtraLocals gs fd_poly.generics.numTraitClauses extraLocals).map Prod.snd).all
      (SymTy.dagWellScoped nt_c nc_c (fun | .erased | .body _ => true | .free rid => rid < nr_c | .bound _ _ => false)) = true := by
    rw [List.all_eq_true]; intro t' ht'; simp only [substGExtraLocals, List.map_map, Function.comp_def, List.mem_map] at ht'
    obtain ⟨⟨id, t⟩, hmem, rfl⟩ := ht'; have ht := hext_p t (List.mem_map.mpr ⟨(id, t), hmem, rfl⟩)
    let polyLocRegOk : RegionVar → Bool := fun | .erased | .body _ => true | .free rid => rid < fd_poly.generics.numRegions | .bound _ _ => false
    refine SymTy.dagWellScoped_substGenerics (regOk_p := polyLocRegOk)
      gs.regArgs gs.tyArgs (gs.trArgs fd_poly.generics.numTraitClauses) (fun r hr => ?_)
      (fun vid hvid => ⟨gs.tySubst vid, by simp [gs.getElem?_tyArgs, Nat.lt_of_lt_of_le hvid hnt_le],
        SymTy.dagWellScoped_of_allRegions _ (hty_ws vid hvid) fun r' _ hr' => by dsimp only [nr_c]; cases r' <;> simp_all⟩)
      (fun cid hcid => ⟨gs.traitSubst cid, by simp [gs.getElem?_trArgs, hcid],
        SymTraitRef.dagWellScoped_of_allRegions _ (htr_ws cid hcid) fun r' _ hr' => by dsimp only [nr_c]; cases r' <;> simp_all⟩)
      (t.substRegion gs.substBodyRegion) (SymTy.dagWellScoped_substRegion gs.substBodyRegion (fun r hr => ?_) t ht)
    · cases r with
      | erased | body _ => rfl
      | free rid =>
        simp only [polyLocRegOk, decide_eq_true_eq] at hr; obtain ⟨rid', heq, hlt'⟩ := hreg_free rid hr
        dsimp only [nr_c]; simp [localSubstRegArg, gs.getElem?_regArgs, Nat.lt_of_lt_of_le hr hnr_le, heq, hlt']
      | bound _ _ => simp [polyLocRegOk] at hr
    · cases r with | erased | body _ => rfl | free rid => simpa [polyLocRegOk, GenSubst.substBodyRegion] using hr | bound _ _ => simp at hr
  simp only [SymFunSig.dagWellScopedFor, Bool.and_eq_true]; exact ⟨⟨⟨hact_c, hin_ws⟩, hout_ws⟩, hext_ws⟩

/-- Computable checker verifying that the Mode-2 instantiated signature `sig'` has
    `(inferSigSlots sig').isDag = true` and `sig'.dagWellScopedFor fd_inst extraLocals' = true`. -/
def checkSubstGSigIsDag (fd_inst : FunDecl) (sig : SymFunSig) (gs : GenSubst)
    (numTraitClauses : Nat := 0) (callerOutlives : List (RegionVar × RegionVar) := [])
    (extraLocals : List (LocalId × SymTy) := []) : Bool :=
  let sig' := substGSymFunSig sig gs numTraitClauses callerOutlives
  let extraLocals' := substGExtraLocals gs numTraitClauses extraLocals
  (inferSigSlots sig').isDag && sig'.dagWellScopedFor fd_inst (extraLocals'.map Prod.snd)

theorem checkSubstGSigIsDag_sound {fd_inst : FunDecl} {sig : SymFunSig} {gs : GenSubst}
    {numTraitClauses : Nat} {callerOutlives : List (RegionVar × RegionVar)} {extraLocals : List (LocalId × SymTy)}
    (h : checkSubstGSigIsDag fd_inst sig gs numTraitClauses callerOutlives extraLocals = true) :
    let sig' := substGSymFunSig sig gs numTraitClauses callerOutlives
    let extraLocals' := substGExtraLocals gs numTraitClauses extraLocals
    (inferSigSlots sig').isDag = true ∧ SymFunSig.dagWellScopedFor fd_inst sig' (extraLocals'.map Prod.snd) = true := by
  simpa [checkSubstGSigIsDag, Bool.and_eq_true] using h

end AcyclicityAndDagWellScoped

/-! ## Section 3: Residual Borrow Slot Lowering (`remSlotTys`, `remEdgeSlotTys`, & Per-Region Give-Back Slots) -/

section ResidualSlotLowering

private theorem map_attach_snd_sig {α β γ : Type} (xs : List (α × β)) (g : β → γ) :
    (xs.attach.map fun x => (x.1.1, g x.1.2)) = xs.map fun p => (p.1, g p.2) := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]; exact congrArg ((p.1, g p.2) :: ·) ih

mutual
  theorem SymTraitRef.eraseSlotRegions_substRegion (f : RegionVar → RegionVar) (tr : SymTraitRef) :
      (tr.substRegion f).eraseSlotRegions = tr.eraseSlotRegions := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions]
    | parentClause b _ | itemClause b _ _ =>
      simp [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions, SymTraitRef.eraseSlotRegions_substRegion f b]
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions, List.map_map, Function.comp_def]
      congr 1
      · rw [map_attach_eq_sig _ SymTy.eraseSlotTy, map_attach_eq_sig ts (SymTy.substRegion f),
            map_attach_eq_sig ts SymTy.eraseSlotTy, List.map_map]
        exact List.map_congr_left fun t ht => by
          have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
          exact SymTy.eraseSlotTy_substRegion f t
      · rw [map_attach_eq_sig _ SymTraitRef.eraseSlotRegions, map_attach_eq_sig trs (SymTraitRef.substRegion f),
            map_attach_eq_sig trs SymTraitRef.eraseSlotRegions, List.map_map]
        exact List.map_congr_left fun r hr => by
          have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
          exact SymTraitRef.eraseSlotRegions_substRegion f r
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.substRegion, SymTraitRef.eraseSlotRegions]
      rw [map_attach_snd_sig _ SymTy.eraseSlotTy,
          map_attach_snd_sig assocTys (SymTy.substRegion f),
          map_attach_snd_sig assocTys SymTy.eraseSlotTy, List.map_map]
      congr 1; refine List.map_congr_left fun ⟨aid, t⟩ ht => ?_
      have h1 : sizeOf t < sizeOf (aid, t) := by simp_wf; omega
      have h2 := list_mem_sizeOf_lt ht
      have : sizeOf t < 1 + tid + sizeOf assocTys := by omega
      exact Prod.ext rfl (SymTy.eraseSlotTy_substRegion f t)
  termination_by sizeOf tr

  theorem SymTy.eraseSlotTy_substRegion (f : RegionVar → RegionVar) (t : SymTy) :
      (t.substRegion f).eraseSlotTy = t.eraseSlotTy := by
    cases t with
    | scalar _ | fnDef _ _ | typeVar _ | never => simp [SymTy.substRegion, SymTy.eraseSlotTy]
    | tuple elems =>
      simp only [SymTy.substRegion, SymTy.eraseSlotTy]
      rw [map_attach_eq_sig _ SymTy.eraseSlotTy, map_attach_eq_sig elems (SymTy.substRegion f),
          map_attach_eq_sig elems SymTy.eraseSlotTy, List.map_map]
      congr 1; refine List.map_congr_left fun e he => ?_
      have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he; exact SymTy.eraseSlotTy_substRegion f e
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ =>
      simp [SymTy.substRegion, SymTy.eraseSlotTy, SymTy.eraseSlotTy_substRegion f e]
    | fnPtr inputs output =>
      simp only [SymTy.substRegion, SymTy.eraseSlotTy]
      rw [map_attach_eq_sig _ SymTy.eraseSlotTy, map_attach_eq_sig inputs (SymTy.substRegion f),
          map_attach_eq_sig inputs SymTy.eraseSlotTy, List.map_map]
      congr 1
      · refine List.map_congr_left fun e he => ?_
        have : sizeOf e < sizeOf inputs := list_mem_sizeOf_lt he; exact SymTy.eraseSlotTy_substRegion f e
      · exact SymTy.eraseSlotTy_substRegion f output
    | adt id rs ts cs trs =>
      simp only [SymTy.substRegion, SymTy.eraseSlotTy, List.map_map, Function.comp_def]
      congr 1
      · rw [map_attach_eq_sig _ SymTy.eraseSlotTy, map_attach_eq_sig ts (SymTy.substRegion f),
            map_attach_eq_sig ts SymTy.eraseSlotTy, List.map_map]
        exact List.map_congr_left fun e he => by
          have : sizeOf e < sizeOf ts := list_mem_sizeOf_lt he; exact SymTy.eraseSlotTy_substRegion f e
      · rw [map_attach_eq_sig _ SymTraitRef.eraseSlotRegions, map_attach_eq_sig trs (SymTraitRef.substRegion f),
            map_attach_eq_sig trs SymTraitRef.eraseSlotRegions, List.map_map]
        exact List.map_congr_left fun r hr => by
          have : sizeOf r < sizeOf trs := list_mem_sizeOf_lt hr; exact SymTraitRef.eraseSlotRegions_substRegion f r
    | traitType tr _ => simp [SymTy.substRegion, SymTy.eraseSlotTy, SymTraitRef.eraseSlotRegions_substRegion f tr]
  termination_by sizeOf t
end

mutual
  theorem SymTraitRef.hasBorrows_substGenerics_false (regArgs : List RegionVar)
      (tyArgs : List SymTy) (trArgs : List SymTraitRef)
      (hty : ∀ t ∈ tyArgs, t.hasBorrows = false) (htr : ∀ tr' ∈ trArgs, tr'.hasBorrows = false)
      (tr : SymTraitRef) (hb : tr.hasBorrows = false) :
      (tr.substGenerics regArgs tyArgs trArgs).hasBorrows = false := by
    cases htr_c : tr with
    | clause cid =>
      simp only [SymTraitRef.substGenerics]; cases hget : trArgs[cid]?
      · simp [SymTraitRef.hasBorrows]
      · exact htr _ (List.mem_of_getElem? hget)
    | selfId => simp [SymTraitRef.substGenerics, SymTraitRef.hasBorrows]
    | parentClause b _ | itemClause b _ _ =>
      rw [htr_c] at hb; simpa [SymTraitRef.substGenerics, SymTraitRef.hasBorrows] using
        SymTraitRef.hasBorrows_substGenerics_false regArgs tyArgs trArgs hty htr b (by simpa [SymTraitRef.hasBorrows] using hb)
    | traitImpl id rs ts cs trs =>
      rw [htr_c] at hb; simp only [SymTraitRef.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true] at hb
      simp only [SymTraitRef.substGenerics, SymTraitRef.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_map, any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true, List.mem_map]
      refine ⟨⟨hb.1.1, fun _ htm => ?_⟩, fun _ hrm => ?_⟩
      · obtain ⟨⟨t, ht⟩, -, rfl⟩ := htm; have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact SymTy.hasBorrows_substGenerics_false regArgs tyArgs trArgs hty htr t (hb.1.2 t ht)
      · obtain ⟨⟨r, hr⟩, -, rfl⟩ := hrm; have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        exact SymTraitRef.hasBorrows_substGenerics_false regArgs tyArgs trArgs hty htr r (hb.2 r hr)
    | builtinOrAuto tid assocTys =>
      rw [htr_c] at hb; simp only [SymTraitRef.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hb
      simp only [SymTraitRef.substGenerics, SymTraitRef.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      rintro ⟨⟨aid, t'⟩, ht'⟩; rw [List.mem_map] at ht'; obtain ⟨⟨⟨aid₀, t⟩, ht⟩, -, heq⟩ := ht'; cases heq
      have : sizeOf t < 1 + tid + sizeOf assocTys := by
        have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
      exact SymTy.hasBorrows_substGenerics_false regArgs tyArgs trArgs hty htr t (hb ⟨(aid₀, t), ht⟩)
  termination_by sizeOf tr
  decreasing_by all_goals first | decreasing_tactic | (simp_wf; rw [htr_c]; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec]; omega)

  theorem SymTy.hasBorrows_substGenerics_false (regArgs : List RegionVar)
      (tyArgs : List SymTy) (trArgs : List SymTraitRef)
      (hty : ∀ t ∈ tyArgs, t.hasBorrows = false) (htr : ∀ tr' ∈ trArgs, tr'.hasBorrows = false)
      (t : SymTy) (hb : t.hasBorrows = false) :
      (t.substGenerics regArgs tyArgs trArgs).hasBorrows = false := by
    cases ht_c : t with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | never => simp [SymTy.substGenerics, SymTy.hasBorrows]
    | typeVar vid =>
      simp only [SymTy.substGenerics]; cases hget : tyArgs[vid]?
      · simp [SymTy.hasBorrows]
      · exact hty _ (List.mem_of_getElem? hget)
    | tuple elems =>
      rw [ht_c] at hb; simp only [SymTy.hasBorrows, any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true] at hb
      simp only [SymTy.substGenerics, SymTy.hasBorrows, any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true, List.mem_map]
      intro _ hm; obtain ⟨⟨e, he⟩, -, rfl⟩ := hm; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.hasBorrows_substGenerics_false regArgs tyArgs trArgs hty htr e (hb e he)
    | array e _ | slice e | box e | pattern e _ =>
      rw [ht_c] at hb; simpa [SymTy.substGenerics, SymTy.hasBorrows] using
        SymTy.hasBorrows_substGenerics_false regArgs tyArgs trArgs hty htr e (by simpa [SymTy.hasBorrows] using hb)
    | ref _ _ _ => rw [ht_c] at hb; simp [SymTy.hasBorrows] at hb
    | adt id rs ts cs trs =>
      rw [ht_c] at hb; simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true] at hb
      simp only [SymTy.substGenerics, SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_map, any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true, List.mem_map]
      refine ⟨⟨hb.1.1, fun _ htm => ?_⟩, fun _ hrm => ?_⟩
      · obtain ⟨⟨e, he⟩, -, rfl⟩ := htm; have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact SymTy.hasBorrows_substGenerics_false regArgs tyArgs trArgs hty htr e (hb.1.2 e he)
      · obtain ⟨⟨r, hr⟩, -, rfl⟩ := hrm; have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        exact SymTraitRef.hasBorrows_substGenerics_false regArgs tyArgs trArgs hty htr r (hb.2 r hr)
    | traitType tr aid =>
      rw [ht_c] at hb; simpa [SymTy.substGenerics, SymTy.hasBorrows] using
        SymTraitRef.hasBorrows_substGenerics_false regArgs tyArgs trArgs hty htr tr (by simpa [SymTy.hasBorrows] using hb)
  termination_by sizeOf t
end

theorem GenSubst.hasBorrows_substSymTy_false (gs : GenSubst) (ntc : Nat)
    (hty : ∀ vid < gs.numTypes, (gs.tySubst vid).hasBorrows = false)
    (htr : ∀ cid < ntc, (gs.traitSubst cid).hasBorrows = false)
    {τ : SymTy} (hb : τ.hasBorrows = false) : (gs.substSymTy ntc τ).hasBorrows = false := by
  refine SymTy.hasBorrows_substGenerics_false _ _ _ ?_ ?_ _ ((SymTy.hasBorrows_substRegion _ τ).trans hb)
  · intro u hu; obtain ⟨vid, hvid, rfl⟩ := List.mem_map.mp hu; exact hty vid (List.mem_range.mp hvid)
  · intro tr' htr'; obtain ⟨cid, hcid, rfl⟩ := List.mem_map.mp htr'; exact htr cid (List.mem_range.mp hcid)

/-- Borrow-free types (`hasBorrows = false`) produce zero mutable/nested slots and `none` give-back. -/
theorem slotTys_eq_empty_of_hasBorrows_false :
    ∀ (τ : SymTy), τ.hasBorrows = false →
      (∀ R, τ.giveBackSlotTy? R = none) ∧
      (∀ ρ, τ.directMutSlotTysAt ρ = [] ∧ τ.projMutSlotTysAt ρ = [] ∧
        τ.flatDirectMutSlotsAt ρ = [] ∧ τ.nestedMutInnerSlotsAt ρ = [] ∧
        ∀ ρ', τ.dagOuterEdgeSlotTysFor ρ' ρ = [])
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _
  | .typeVar _, _ | .never, _ | .traitType _ _, _ => by
    refine ⟨fun _ => by simp [SymTy.giveBackSlotTy?], fun _ => ⟨by simp [SymTy.directMutSlotTysAt],
      by simp [SymTy.projMutSlotTysAt], by simp [SymTy.flatDirectMutSlotsAt],
      by simp [SymTy.nestedMutInnerSlotsAt], fun _ => by simp [SymTy.dagOuterEdgeSlotTysFor]⟩⟩
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .box e, h => by
    have ih := slotTys_eq_empty_of_hasBorrows_false e (by simpa [SymTy.hasBorrows] using h)
    exact ⟨fun R => by simp [SymTy.giveBackSlotTy?, ih.1 R], fun ρ =>
      let hρ := ih.2 ρ
      ⟨by simp [SymTy.directMutSlotTysAt, hρ.1], by simp [SymTy.projMutSlotTysAt, hρ.2.1],
       by simp [SymTy.flatDirectMutSlotsAt, hρ.2.2.1], by simp [SymTy.nestedMutInnerSlotsAt, hρ.2.2.2.1],
       fun ρ' => by simp [SymTy.dagOuterEdgeSlotTysFor, hρ.2.2.2.2 ρ']⟩⟩
  | .pattern e _, h => by
    have ih := slotTys_eq_empty_of_hasBorrows_false e (by simpa [SymTy.hasBorrows] using h)
    exact ⟨fun R => by simp [SymTy.giveBackSlotTy?, ih.1 R], fun ρ =>
      let hρ := ih.2 ρ
      ⟨by simp [SymTy.directMutSlotTysAt, hρ.1], by simp [SymTy.projMutSlotTysAt, hρ.2.1],
       by simp [SymTy.flatDirectMutSlotsAt, hρ.2.2.1], by simp [SymTy.nestedMutInnerSlotsAt, hρ.2.2.2.1],
       fun ρ' => by simp [SymTy.dagOuterEdgeSlotTysFor, hρ.2.2.2.2 ρ']⟩⟩
  | .array e _, h | .slice e, h => by
    have ih := slotTys_eq_empty_of_hasBorrows_false e (by simpa [SymTy.hasBorrows] using h)
    exact ⟨fun R => by simp [SymTy.giveBackSlotTy?, ih.1 R], fun _ =>
      ⟨by simp [SymTy.directMutSlotTysAt], by simp [SymTy.projMutSlotTysAt],
       by simp [SymTy.flatDirectMutSlotsAt], by simp [SymTy.nestedMutInnerSlotsAt],
       fun _ => by simp [SymTy.dagOuterEdgeSlotTysFor]⟩⟩
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true] at h
    have ih : ∀ e ∈ elems, (∀ R, e.giveBackSlotTy? R = none) ∧
        ∀ ρ, e.directMutSlotTysAt ρ = [] ∧ e.projMutSlotTysAt ρ = [] ∧
          e.flatDirectMutSlotsAt ρ = [] ∧ e.nestedMutInnerSlotsAt ρ = [] ∧
          ∀ ρ', e.dagOuterEdgeSlotTysFor ρ' ρ = [] := fun e he => by
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact slotTys_eq_empty_of_hasBorrows_false e (h e he)
    refine ⟨fun R => ?_, fun ρ => ?_⟩
    · simp only [SymTy.giveBackSlotTy?]
      have hnil : (elems.attach.filterMap fun ⟨e, he⟩ => e.giveBackSlotTy? R) = [] := by
        rw [List.filterMap_eq_nil_iff]; rintro ⟨e, he⟩ _; simp [(ih e he).1 R]
      rw [hnil]; rfl
    · refine ⟨?_, ?_, ?_, ?_, fun ρ' => ?_⟩ <;>
      · simp only [SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, SymTy.flatDirectMutSlotsAt,
          SymTy.nestedMutInnerSlotsAt, SymTy.dagOuterEdgeSlotTysFor, List.flatMap_eq_nil_iff, List.mem_attach, true_implies]
        rintro ⟨e, he⟩; have hρ := (ih e he).2 ρ
        first | exact hρ.1 | exact hρ.2.1 | exact hρ.2.2.1 | exact hρ.2.2.2.1 | exact hρ.2.2.2.2 ρ'
  | .adt id rs ts cs trs, h => by
    simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff,
      any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true] at h
    rcases h with ⟨⟨rfl, hts⟩, _⟩
    refine ⟨fun R => ?_, fun ρ => ⟨by simp [SymTy.directMutSlotTysAt], ?_,
      by simp [SymTy.flatDirectMutSlotsAt], by simp [SymTy.nestedMutInnerSlotsAt],
      fun _ => by simp [SymTy.dagOuterEdgeSlotTysFor]⟩⟩
    · simp only [SymTy.giveBackSlotTy?, List.any_nil]
      have hnil : (ts.attach.filterMap fun ⟨e, he⟩ => e.giveBackSlotTy? R) = [] := by
        rw [List.filterMap_eq_nil_iff]; rintro ⟨e, he⟩ _
        have : sizeOf e < sizeOf (SymTy.adt id [] ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        simp [(slotTys_eq_empty_of_hasBorrows_false e (hts e he)).1 R]
      rw [hnil]; rfl
    · simp only [SymTy.projMutSlotTysAt]
      have hnil : (ts.attach.filterMap fun ⟨e, he⟩ => e.giveBackSlotTy? [ρ]) = [] := by
        rw [List.filterMap_eq_nil_iff]; rintro ⟨e, he⟩ _
        have : sizeOf e < sizeOf (SymTy.adt id [] ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        simp [(slotTys_eq_empty_of_hasBorrows_false e (hts e he)).1 [ρ]]
      simp [SymTy.giveBackSlotTy?, hnil]
termination_by τ => sizeOf τ

/-- Case 1 (Borrow-free `T = U`): on `&'r mut τ` with borrow-free `τ` and borrow-free type/trait
    arguments, `directMutSlotTysAt`, `flatDirectMutSlotsAt`, and `giveBackSlotTy?` substitute
    `T ↦ U` cleanly with zero nested inner slots. -/
theorem instSigG_borrowFree_refMut_spec (gs : GenSubst) (ntc : Nat)
    (hty : ∀ vid < gs.numTypes, (gs.tySubst vid).hasBorrows = false)
    (htr : ∀ cid < ntc, (gs.traitSubst cid).hasBorrows = false)
    (r : RegionVar) (τ : SymTy) (hb : τ.hasBorrows = false) (hne : gs.mapRegionSingle r ≠ .erased) :
    let τ' := gs.substSymTy ntc (.ref r τ .Mut)
    let U' := gs.substSymTy ntc τ
    let ρ' := gs.mapRegionSingle r
    U'.hasBorrows = false ∧ τ'.directMutSlotTysAt ρ' = [U'.eraseSlotTy] ∧
      τ'.flatDirectMutSlotsAt ρ' = [U'.eraseSlotTy] ∧ τ'.giveBackSlotTy? [ρ'] = some U'.eraseSlotTy ∧
      (∀ ρ, τ'.nestedMutInnerSlotsAt ρ = []) := by
  have hnb := gs.hasBorrows_substSymTy_false ntc hty htr hb; rw [gs.substSymTy_ref]
  refine ⟨hnb, by simp [SymTy.directMutSlotTysAt], by simp [SymTy.flatDirectMutSlotsAt, hne, hnb],
    by simp [SymTy.giveBackSlotTy?], fun ρ => by simp [SymTy.nestedMutInnerSlotsAt, hnb]⟩

@[simp] theorem eraseOneExact?_self (d : SymTy) (xs : List SymTy) : eraseOneExact? d (d :: xs) = some xs := by simp [eraseOneExact?]
@[simp] theorem eraseAllExact?_singleton (s : SymTy) (xs : List SymTy) : eraseAllExact? (s :: xs) [s] = some xs := by simp [eraseAllExact?]
@[simp] theorem subtractSlotTys_cons_singleton (s : SymTy) (xs : List SymTy) : subtractSlotTys (s :: xs) [s] = xs := by simp [subtractSlotTys]
@[simp] theorem subtractSlotTys_singleton_self (s : SymTy) : subtractSlotTys [s] [s] = [] := by simp [subtractSlotTys]

theorem ValidTyArgFlat.flatMut {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) : τ.flatMut = true := by
  induction hv with
  | plain _ hnb => exact SymTy.hasBorrows_false_imp_flatMut _ hnb
  | mutRef _ _ hnb => simp [SymTy.flatMut, hnb]
  | shrRef _ _ hnb => simpa [SymTy.flatMut] using SymTy.hasBorrows_false_imp_flatMut _ hnb
  | box _ ih => simpa [SymTy.flatMut] using ih
  | tuple _ ih => simp only [SymTy.flatMut, all_attach_eq_sig, List.all_eq_true]; exact fun e he => ih e he
  | adt _ _ htrs _ _ _ ih_ts _ =>
    simp only [SymTy.flatMut, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true]
    exact ⟨fun e he => ih_ts e he, fun tr htr => SymTraitRef.hasBorrows_false_imp_flatMut tr (htrs tr htr).2⟩

theorem ValidTyArgFlat.nestedMutShapeOk {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) : τ.nestedMutShapeOk = true :=
  SymTy.flatMut_imp_nestedMutShapeOk τ hv.flatMut

/-- Case 2 (Repeated-lifetime flat `T = (&'2 mut U, &'2 mut V)`): `giveBackSlotTy? [ρ₂]` produces
    the unsplit tuple slot `s := .tuple [U.eraseSlotTy, V.eraseSlotTy]`, and whole-slot-first
    `subtractSlotTys` preserves `s` unsplit across `inferRemSlotTys`! -/
theorem instSigG_repeatedFlatPair_slots (ρ₀ ρ₂ : RegionVar) (U V : SymTy)
    (hne₀ : ρ₀ ≠ .erased) (hne₂ : ρ₂ ≠ .erased) (hdiff : ρ₀ ≠ ρ₂)
    (_hU_noReg : U.hasNoRegions = true) (hU_noBor : U.hasBorrows = false)
    (_hV_noReg : V.hasNoRegions = true) (hV_noBor : V.hasBorrows = false) :
    let T : SymTy := .tuple [.ref ρ₂ U .Mut, .ref ρ₂ V .Mut]
    let τ : SymTy := .ref ρ₀ T .Mut
    let s : SymTy := .tuple [U.eraseSlotTy, V.eraseSlotTy]
    T.giveBackSlotTy? [ρ₂] = some s ∧ τ.directMutSlotTysAt ρ₀ = [s] ∧ τ.flatDirectMutSlotsAt ρ₀ = [] ∧
      τ.nestedMutInnerSlotsAt ρ₂ = [s] ∧ subtractSlotTys [s, s] [s] = [s] ∧ subtractSlotTys [s] [s] = [] := by
  have hT_shape : (SymTy.tuple [.ref ρ₂ U .Mut, .ref ρ₂ V .Mut]).nestedMutShapeOk = true :=
    SymTy.flatMut_imp_nestedMutShapeOk _ (by simp [SymTy.flatMut, hU_noBor, hV_noBor])
  have hT_bor : (SymTy.tuple [.ref ρ₂ U .Mut, .ref ρ₂ V .Mut]).hasBorrows = true := by simp [SymTy.hasBorrows]
  have hT_con : (SymTy.tuple [.ref ρ₂ U .Mut, .ref ρ₂ V .Mut]).containsRegion ρ₂ = true := by simp [SymTy.containsRegion, SymTy.allRegions]
  have hgb : (SymTy.tuple [.ref ρ₂ U .Mut, .ref ρ₂ V .Mut]).giveBackSlotTy? [ρ₂] = some (.tuple [U.eraseSlotTy, V.eraseSlotTy]) := by
    simp [SymTy.giveBackSlotTy?, combineTupleBackTys]
  exact ⟨hgb, by simp [SymTy.directMutSlotTysAt, SymTy.eraseSlotTy], by simp [SymTy.flatDirectMutSlotsAt, hT_bor, hT_shape],
    by simp [SymTy.nestedMutInnerSlotsAt, hne₂, hne₀, hdiff, hT_bor, hT_shape, hT_con, hgb],
    subtractSlotTys_cons_singleton _ _, subtractSlotTys_singleton_self _⟩

theorem ValidTyArgFlat.giveBackSlotTy?_eq_none_of_zeroHiTy {krate : Crate}
    {opaqueAdts : List TypeDeclId} {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ)
    (hzero : isZeroHiTyLinkShape τ = true) (R : List RegionVar) : τ.giveBackSlotTy? R = none := by
  simp only [isZeroHiTyLinkShape, Bool.not_eq_true'] at hzero
  induction hv with
  | plain _ hnb => exact (slotTys_eq_empty_of_hasBorrows_false _ hnb).1 R
  | mutRef _ _ _ => simp [SymTy.hasMutBorrow] at hzero
  | shrRef _ _ _ => simp [SymTy.giveBackSlotTy?]
  | box _ ih => simpa [SymTy.giveBackSlotTy?] using ih (by simpa [SymTy.hasMutBorrow] using hzero)
  | @tuple elems _ ih =>
    simp only [SymTy.hasMutBorrow, any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true] at hzero
    simp only [SymTy.giveBackSlotTy?]
    have hnil : (elems.attach.filterMap fun ⟨e, he⟩ => e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]; rintro ⟨e, he⟩ _; simp [ih e he (hzero e he)]
    rw [hnil]; rfl
  | @adt _ ts _ _ _ _ _ _ _ _ _ ih_ts _ =>
    simp only [SymTy.hasMutBorrow, Bool.or_eq_false_iff, any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true] at hzero
    simp only [SymTy.giveBackSlotTy?, List.any_nil]
    have hnil : (ts.attach.filterMap fun ⟨e, he⟩ => e.giveBackSlotTy? R) = [] := by
      rw [List.filterMap_eq_nil_iff]; rintro ⟨e, he⟩ _; simp [ih_ts e he (hzero.1 e he)]
    rw [hnil]; rfl

/-- Case 3 (Shared-only `T`): `isZeroHiTyLinkShape T = true` yields `0` mutable `HiTy` give-back
    slots at every inner region `ρ` (including under outer `&'ρ₀ mut T` or `&'ρ₀ T`). -/
theorem instSigG_zeroHiTyLink_slots_empty {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) (hzero : isZeroHiTyLinkShape τ = true)
    (ρ₀ ρ ρ_out : RegionVar) :
    τ.giveBackSlotTy? [ρ] = none ∧ (SymTy.ref ρ₀ τ .Mut).nestedMutInnerSlotsAt ρ = [] ∧
      (SymTy.ref ρ₀ τ .Shared).nestedMutInnerSlotsAt ρ = [] ∧
      (SymTy.ref ρ₀ τ .Mut).dagOuterEdgeSlotTysFor ρ_out ρ = [] := by
  have hgb := hv.giveBackSlotTy?_eq_none_of_zeroHiTy hzero [ρ]
  exact ⟨hgb, by simp [SymTy.nestedMutInnerSlotsAt, hgb], by simp [SymTy.nestedMutInnerSlotsAt], by simp [SymTy.dagOuterEdgeSlotTysFor, hgb]⟩

private theorem collectNestedOuterRegions_eq_nil_of_hasBorrows_false (ρ : RegionVar) :
    ∀ (t : SymTy), t.hasBorrows = false → t.collectNestedOuterRegions ρ = []
  | .scalar _, _ | .rawPtr _ _, _ | .fnDef _ _, _ | .fnPtr _ _, _ | .typeVar _, _
  | .never, _ | .traitType _ _, _ | .array _ _, _ | .slice _, _ | .adt _ _ _ _ _, _ => by
    simp [SymTy.collectNestedOuterRegions]
  | .ref _ _ _, h => by simp [SymTy.hasBorrows] at h
  | .box e, h | .pattern e _, h => by
    simpa [SymTy.collectNestedOuterRegions] using collectNestedOuterRegions_eq_nil_of_hasBorrows_false ρ e (by simpa [SymTy.hasBorrows] using h)
  | .tuple elems, h => by
    simp only [SymTy.hasBorrows, any_attach_eq_sig, List.any_eq_false, Bool.not_eq_true] at h
    simp only [SymTy.collectNestedOuterRegions]
    have hnil : (elems.attach.flatMap fun ⟨e, he⟩ => e.collectNestedOuterRegions ρ) = [] := by
      rw [List.flatMap_eq_nil_iff]; rintro ⟨e, he⟩ _
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact collectNestedOuterRegions_eq_nil_of_hasBorrows_false ρ e (h e he)
    rw [hnil]; rfl
termination_by t => sizeOf t

/-- Case 4 (2-tier nested `T = &'ρ_out mut (&'ρ_in mut innerTy)`): characterizes all `pipe` and
    `main` give-back slots on `spec.toSymTy` and on `id<T>(x: T) -> T`. -/
theorem instSigG_nested2_slots_spec (spec : Nested2Spec) (hwf : spec.WF)
    (callerOutlives : List (RegionVar × RegionVar)) (houtl : OutlivesClos callerOutlives spec.ρ_in spec.ρ_out) :
    let T := spec.toSymTy
    let s := spec.innerTy.eraseSlotTy
    let idSig : SymFunSig := { regions := [], inputs := [.typeVar 0], output := .typeVar 0, outlives := [] }
    let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
    let sig' := substGSymFunSig idSig gs 0 callerOutlives
    let info := inferSigSlots sig'
    T.flatDirectMutSlotsAt spec.ρ_out = [] ∧ T.flatDirectMutSlotsAt spec.ρ_in = [] ∧
      T.nestedMutInnerSlotsAt spec.ρ_in = [s] ∧ T.dagOuterEdgeSlotTysFor spec.ρ_out spec.ρ_in = [s] ∧
      info.remSlotTysFor spec.ρ_in = [] ∧ pipeInSlotTysAt info spec.ρ_in = [s, s] ∧
      pipeOutSlotTysAt info spec.ρ_in = [s] ∧ mainInSlotTysAt info spec.ρ_in = [s] ∧
      mainOutSlotTysAt info spec.ρ_in = [s] := by
  rcases hwf with ⟨ho, hi, hne, hbo, hbi, hno, hnb⟩
  have hin_shape : (SymTy.ref spec.ρ_in spec.innerTy .Mut).nestedMutShapeOk = true := by
    simp [SymTy.nestedMutShapeOk, SymTy.hasBorrows_false_imp_nestedMutShapeOk _ hnb]
  have hin_bor : (SymTy.ref spec.ρ_in spec.innerTy .Mut).hasBorrows = true := by simp [SymTy.hasBorrows]
  have hin_con : (SymTy.ref spec.ρ_in spec.innerTy .Mut).containsRegion spec.ρ_in = true := by simp [SymTy.containsRegion, SymTy.allRegions]
  have hgb : (SymTy.ref spec.ρ_in spec.innerTy .Mut).giveBackSlotTy? [spec.ρ_in] = some spec.innerTy.eraseSlotTy := by simp [SymTy.giveBackSlotTy?]
  have hflat_out : spec.toSymTy.flatDirectMutSlotsAt spec.ρ_out = [] := by simp [Nested2Spec.toSymTy, SymTy.flatDirectMutSlotsAt, hin_bor, hin_shape]
  have hflat_in : spec.toSymTy.flatDirectMutSlotsAt spec.ρ_in = [] := by simp [Nested2Spec.toSymTy, SymTy.flatDirectMutSlotsAt, hin_bor, hin_shape]
  have hnest_in : spec.toSymTy.nestedMutInnerSlotsAt spec.ρ_in = [spec.innerTy.eraseSlotTy] := by
    simp [Nested2Spec.toSymTy, SymTy.nestedMutInnerSlotsAt, hi, ho, hne, hin_bor, hin_shape, hin_con, hgb]
  have hdag_edge : spec.toSymTy.dagOuterEdgeSlotTysFor spec.ρ_out spec.ρ_in = [spec.innerTy.eraseSlotTy] := by
    simp [Nested2Spec.toSymTy, SymTy.dagOuterEdgeSlotTysFor, hne, hin_bor, hin_shape, hin_con, hgb]
  have hno_in : spec.innerTy.containsRegion spec.ρ_in = false := SymTy.hasNoRegions_imp_containsRegion_false hno
  have hcol_in : spec.toSymTy.collectNestedOuterRegions spec.ρ_in = [spec.ρ_out] := by
    simp [Nested2Spec.toSymTy, SymTy.collectNestedOuterRegions, hno_in, ho, hne, hin_bor, hin_shape, hin_con,
      collectNestedOuterRegions_eq_nil_of_hasBorrows_false _ _ hnb, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  have hcol_out : spec.toSymTy.collectNestedOuterRegions spec.ρ_out = [] := by
    simp [Nested2Spec.toSymTy, SymTy.collectNestedOuterRegions, hne, SymTy.containsRegion, SymTy.allRegions,
      (SymTy.hasNoRegions_iff_allRegions_nil _).mp hno, collectNestedOuterRegions_eq_nil_of_hasBorrows_false _ _ hnb]
  let idSig : SymFunSig := { regions := [], inputs := [.typeVar 0], output := .typeVar 0, outlives := [] }
  let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => spec.toSymTy }
  let sig' := substGSymFunSig idSig gs 0 callerOutlives
  have hsub0 : gs.substSymTy 0 (.typeVar 0) = spec.toSymTy := gs.substSymTy_typeVar 0 (by simp [gs])
  have hsig_in : sig'.inputs = [spec.toSymTy] := by simp [sig', substGSymFunSig, idSig, hsub0]
  have hsig_out : sig'.output = spec.toSymTy := by simp [sig', substGSymFunSig, idSig, hsub0]
  have hregs' : sig'.regions = [spec.ρ_out, spec.ρ_in] := by
    simp [sig', substGSymFunSig, instSigGRegions, idSig, hsub0, activeRegionsOf, Nested2Spec.toSymTy,
      SymTy.allRegions, (SymTy.hasNoRegions_iff_allRegions_nil _).mp hno, ho, hi, dedupRegions, dedupRegionsAux,
      hne.symm]
  have hact' : sig'.activeRegions = [spec.ρ_out, spec.ρ_in] := by
    simp [SymFunSig.activeRegions, hregs', ho, hi, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, beq_false_of_ne hne.symm]
  have hwf_b : ({ ρ_out := spec.ρ_out, ρ_in := spec.ρ_in, innerTy := spec.innerTy } : Nested2Spec).wf = true :=
    (Nested2Spec.wf_iff _).mpr ⟨ho, hi, hne, hbo, hbi, hno, hnb⟩
  have hnest2 : instSigGNested2OutlivesOfTy spec.toSymTy = [(spec.ρ_in, spec.ρ_out)] := by
    simp [Nested2Spec.toSymTy, instSigGNested2OutlivesOfTy, hwf_b]
  have houtl_sig' : sig'.outlives = [(spec.ρ_in, spec.ρ_out)] := by
    have hreach := outlivesReachable_complete houtl
    dsimp only [sig', substGSymFunSig]; rw [show instSigGRegions idSig gs (idSig.inputs.map (gs.substSymTy 0)) (gs.substSymTy 0 idSig.output) = [spec.ρ_out, spec.ρ_in] from hregs']
    simp [instSigGOutlives, idSig, gs, instSigGCarrierPairsOfTy, SymTy.allTypeVars, hnest2, hreach, hne.symm, dedupOutlives, dedupOutlivesAux]
  have houter_in : sig'.outerRegionsOfInner spec.ρ_in = [spec.ρ_out] := by
    simp [SymFunSig.outerRegionsOfInner, hsig_in, hsig_out, hcol_in, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  have houter_out : sig'.outerRegionsOfInner spec.ρ_out = [] := by
    simp [SymFunSig.outerRegionsOfInner, hsig_in, hsig_out, hcol_out, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  have hni' : sig'.nestedInnerRegions = [spec.ρ_in] := by
    simp [SymFunSig.nestedInnerRegions, hact', SymFunSig.isNestedInnerRegion, houter_in, houter_out, hi]
  have houtl_ch_in : outlivesChildrenFor sig' spec.ρ_in = [] := by simp [outlivesChildrenFor, houtl_sig', hact', hni', houter_in]
  have houtl_ch_out : outlivesChildrenFor sig' spec.ρ_out = [] := by simp [outlivesChildrenFor, houtl_sig', hne.symm]
  have hrem_nil : inferRemSlotTys sig' = [] := by simp [inferRemSlotTys, hni', hsig_in, hsig_out, hnest_in]
  have hrem_for : (inferSigSlots sig').remSlotTysFor spec.ρ_in = [] := by simp [inferSigSlots, InferredSigSlots.remSlotTysFor, lookupSlotTys, hrem_nil]
  have hmut_in : spec.toSymTy.mutBorrowSlotTysAt spec.ρ_in = [] := by simp [SymTy.mutBorrowSlotTysAt, SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, Nested2Spec.toSymTy, hne]
  have hback_in : sig'.backOutSlotTysAt spec.ρ_in = [] := by simp [SymFunSig.backOutSlotTysAt, hsig_in, SymTy.directMutSlotTysAt, SymTy.projMutSlotTysAt, Nested2Spec.toSymTy, hne]
  refine ⟨hflat_out, hflat_in, hnest_in, hdag_edge, hrem_for, ?_, ?_, ?_, ?_⟩
  · dsimp only [pipeInSlotTysAt]; rw [show (inferSigSlots sig').sig = sig' from rfl, hsig_in, hsig_out, houter_in, hact']; simp [hnest_in, hdag_edge]
  · dsimp only [pipeOutSlotTysAt]; rw [show (inferSigSlots sig').sig = sig' from rfl, hsig_out, hrem_for]; simp [hnest_in]
  · dsimp only [mainInSlotTysAt, outlInSlotTysAt]; rw [show (inferSigSlots sig').sig = sig' from rfl, hsig_out, hni', hrem_for, houtl_ch_in]; simp [hmut_in, hnest_in]
  · dsimp only [mainOutSlotTysAt, outerChildSlotTysAt]; rw [show (inferSigSlots sig').sig = sig' from rfl, hback_in, hni', hsig_in, hact']; simp [houter_in, houtl_ch_out, houtl_ch_in, hnest_in, hne.symm]

end ResidualSlotLowering

/-! ## Section 4: Layer-1 `evalHiCarrier` Agreement & Kernel-Checked `cbv` Canaries -/

section Layer1AndCanaries

open Aeneas.Std Aeneas.ITree

mutual
  /-- Whether a `SymTraitRef` contains no `.traitImpl` nodes (making `evalHiCarrierCore`
      fuel-invariant and region-invariant). -/
  def instSigGTraitHasNoTraitImpl : SymTraitRef → Bool
    | .clause _ | .selfId => true
    | .parentClause b _ | .itemClause b _ _ => instSigGTraitHasNoTraitImpl b
    | .traitImpl _ _ _ _ _ => false
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.all fun ⟨⟨aid, t⟩, ht⟩ =>
        have h1 : sizeOf t < sizeOf (aid, t) := by simp_wf; omega
        have h2 := list_mem_sizeOf_lt ht
        have : sizeOf t < 1 + tid + sizeOf assocTys := by omega
        instSigGTyHasNoTraitImpl t
  termination_by tr => sizeOf tr

  /-- Whether a `SymTy` contains no `.traitImpl` nodes in any evaluated position. -/
  def instSigGTyHasNoTraitImpl : SymTy → Bool
    | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .typeVar _ | .never => true
    | .tuple elems => elems.attach.all fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he; instSigGTyHasNoTraitImpl e
    | .array elem _ | .slice elem | .box elem | .ref _ elem _ | .pattern elem _ => instSigGTyHasNoTraitImpl elem
    | .fnPtr inputs output =>
      (inputs.attach.all fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        instSigGTyHasNoTraitImpl e) && instSigGTyHasNoTraitImpl output
    | .adt id rs ts cs trs =>
      ts.attach.all fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        instSigGTyHasNoTraitImpl e
    | .traitType tr _ => instSigGTraitHasNoTraitImpl tr
  termination_by t => sizeOf t
end

mutual
  theorem instSigGTraitHasNoTraitImpl_substRegion (f : RegionVar → RegionVar) (tr : SymTraitRef)
      (h : instSigGTraitHasNoTraitImpl tr = true) : instSigGTraitHasNoTraitImpl (tr.substRegion f) = true := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion, instSigGTraitHasNoTraitImpl]
    | parentClause b _ | itemClause b _ _ =>
      rw [htr] at h; simpa [SymTraitRef.substRegion, instSigGTraitHasNoTraitImpl] using
        instSigGTraitHasNoTraitImpl_substRegion f b (by simpa [instSigGTraitHasNoTraitImpl] using h)
    | traitImpl _ _ _ _ _ => rw [htr] at h; simp [instSigGTraitHasNoTraitImpl] at h
    | builtinOrAuto tid assocTys =>
      rw [htr] at h; simp only [instSigGTraitHasNoTraitImpl, List.all_eq_true] at h
      simp only [SymTraitRef.substRegion, instSigGTraitHasNoTraitImpl, List.all_eq_true, List.mem_attach, true_implies]
      rintro ⟨⟨aid, t'⟩, ht'⟩; rw [List.mem_map] at ht'; obtain ⟨⟨⟨aid₀, t⟩, ht⟩, -, heq⟩ := ht'; cases heq
      have : sizeOf t < 1 + tid + sizeOf assocTys := by
        have h' := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h'; exact h'
      exact instSigGTyHasNoTraitImpl_substRegion f t (h ⟨(aid₀, t), ht⟩ (List.mem_attach _ _))
  termination_by sizeOf tr
  decreasing_by all_goals first | decreasing_tactic | (simp_wf; rw [htr]; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec]; omega)

  theorem instSigGTyHasNoTraitImpl_substRegion (f : RegionVar → RegionVar) (t : SymTy)
      (h : instSigGTyHasNoTraitImpl t = true) : instSigGTyHasNoTraitImpl (t.substRegion f) = true := by
    cases ht : t with
    | scalar _ | rawPtr _ _ | fnDef _ _ | typeVar _ | never => simp [SymTy.substRegion, instSigGTyHasNoTraitImpl]
    | tuple elems =>
      subst ht; simp only [instSigGTyHasNoTraitImpl, all_attach_eq_sig, List.all_eq_true] at h
      simp only [SymTy.substRegion, instSigGTyHasNoTraitImpl, all_attach_eq_sig, List.all_eq_true, List.mem_map]
      intro _ hm; obtain ⟨⟨e, he⟩, -, rfl⟩ := hm; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact instSigGTyHasNoTraitImpl_substRegion f e (h e he)
    | array e _ | slice e | box e | ref _ e _ | pattern e _ =>
      subst ht; simpa [SymTy.substRegion, instSigGTyHasNoTraitImpl] using instSigGTyHasNoTraitImpl_substRegion f e (by simpa [instSigGTyHasNoTraitImpl] using h)
    | fnPtr inputs output =>
      subst ht; simp only [instSigGTyHasNoTraitImpl, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at h
      simp only [SymTy.substRegion, instSigGTyHasNoTraitImpl, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true, List.mem_map]
      refine ⟨fun _ hm => ?_, instSigGTyHasNoTraitImpl_substRegion f output h.2⟩
      obtain ⟨⟨e, he⟩, -, rfl⟩ := hm; have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
      exact instSigGTyHasNoTraitImpl_substRegion f e (h.1 e he)
    | adt id rs ts cs trs =>
      subst ht; simp only [instSigGTyHasNoTraitImpl, all_attach_eq_sig, List.all_eq_true] at h
      simp only [SymTy.substRegion, instSigGTyHasNoTraitImpl, all_attach_eq_sig, List.all_eq_true, List.mem_map]
      intro _ hm; obtain ⟨⟨e, he⟩, -, rfl⟩ := hm; have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      exact instSigGTyHasNoTraitImpl_substRegion f e (h e he)
    | traitType tr _ =>
      subst ht; simpa [SymTy.substRegion, instSigGTyHasNoTraitImpl] using instSigGTraitHasNoTraitImpl_substRegion f tr (by simpa [instSigGTyHasNoTraitImpl] using h)
  termination_by sizeOf t
end

private theorem findSome?_assoc_map {α : Type} (xs : List (AssocTypeId × α))
    (f : α → α) (g₁ g₂ : α → Type) (aid : AssocTypeId) (h : ∀ p ∈ xs, g₁ (f p.2) = g₂ p.2) :
    ((xs.map fun p => (p.1, f p.2)).attach.findSome? fun p => if p.1.1 == aid then some (g₁ p.1.2) else none) =
    (xs.attach.findSome? fun p => if p.1.1 == aid then some (g₂ p.1.2) else none) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a, x⟩
    rw [List.map_cons, List.attach_cons, List.attach_cons, List.findSome?_cons, List.findSome?_cons,
      List.findSome?_map, List.findSome?_map]
    dsimp only [Function.comp_def]
    by_cases ha : (a == aid) = true
    · simp [ha, h (a, x) (.head _)]
    · have hbf : (a == aid) = false := Bool.eq_false_iff.mpr ha
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun q hq => h q (.tail _ hq))

private theorem resolveTraitDict?_substRegion {Eff : _root_.ITree.Effect.{0}}
    {krate : MiniRust.LLBC.Reg.Crate} {nt nc : Nat} {tyCarriers : Fin nt → Type}
    {constVals : Fin nc → Int} {layouts : Fin nt → RustLayout}
    (clauseDict? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    (f : RegionVar → RegionVar) :
    ∀ tr : SymTraitRef, instSigGTraitHasNoTraitImpl tr = true →
      resolveTraitDict? clauseDict? (tr.substRegion f) = resolveTraitDict? clauseDict? tr
  | .clause _, _ | .selfId, _ | .builtinOrAuto _ _, _ => by simp [SymTraitRef.substRegion, resolveTraitDict?]
  | .parentClause b _, h => by simp only [SymTraitRef.substRegion, resolveTraitDict?]; rw [resolveTraitDict?_substRegion clauseDict? f b (by simpa [instSigGTraitHasNoTraitImpl] using h)]
  | .itemClause b _ _, h => by simp only [SymTraitRef.substRegion, resolveTraitDict?]; rw [resolveTraitDict?_substRegion clauseDict? f b (by simpa [instSigGTraitHasNoTraitImpl] using h)]
  | .traitImpl _ _ _ _ _, h => by simp [instSigGTraitHasNoTraitImpl] at h

private theorem evalHiCarrierCore_tuple {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Reg.Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat) (elems : List SymTy) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.tuple elems) =
      rightProdType (elems.map (evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel)) := by
  rw [show evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.tuple elems) =
      rightProdType (elems.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel e)
    from by rw [evalHiCarrierCore.eq_def], map_attach_eq_sig]

private theorem evalHiCarrierCore_fnPtr {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Reg.Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat) (inputs : List SymTy) (output : SymTy) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.fnPtr inputs output) =
      (rightProdType (inputs.map (evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel)) →
        evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel output) := by
  rw [show evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.fnPtr inputs output) =
      (rightProdType (inputs.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel e) →
        evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel output)
    from by rw [evalHiCarrierCore.eq_def], map_attach_eq_sig]

private theorem evalHiCarrierCore_adt_congr {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Reg.Crate) {nt₁ nc₁ nt₂ nc₂ : Nat}
    (tyC₁ : Fin nt₁ → Type) (cV₁ : Fin nc₁ → Int) (lay₁ : Fin nt₁ → RustLayout) (cd₁? : TraitClauseId → Option (TraitClauseDict Eff krate tyC₁ cV₁ lay₁))
    (tyC₂ : Fin nt₂ → Type) (cV₂ : Fin nc₂ → Int) (lay₂ : Fin nt₂ → RustLayout) (cd₂? : TraitClauseId → Option (TraitClauseDict Eff krate tyC₂ cV₂ lay₂))
    (adtMap : AdtCarrierMap) (fuel : Nat) (id : TypeDeclId) (rs₁ rs₂ : List RegionVar) (ts₁ ts₂ : List SymTy) (cs : List Int) (trs₁ trs₂ : List SymTraitRef)
    (h : ts₁.map (evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel) = ts₂.map (evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel)) :
    evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel (.adt id rs₁ ts₁ cs trs₁) =
      evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel (.adt id rs₂ ts₂ cs trs₂) := by
  let evalAdt := fun (argCarriers : List Type) =>
    match adtMap id argCarriers cs with
    | some T => T
    | none => match (krate.typeDecls[id]?).join with
      | some td => if isVecTypeDecl krate td then List (argCarriers.headD Unit) else if isArcTypeDecl krate td then argCarriers.headD Unit
        else if isCellTypeDecl krate td then CellId else if isSpinMutexTypeDecl krate td then MutexId else Unit
      | none => Unit
  have h1 : evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel (.adt id rs₁ ts₁ cs trs₁) =
      evalAdt (ts₁.map (evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel)) := by
    rw [show evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel (.adt id rs₁ ts₁ cs trs₁) =
        evalAdt (ts₁.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC₁ cV₁ lay₁ cd₁? adtMap fuel e)
      from by rw [evalHiCarrierCore.eq_def]; rfl, map_attach_eq_sig]
  have h2 : evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel (.adt id rs₂ ts₂ cs trs₂) =
      evalAdt (ts₂.map (evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel)) := by
    rw [show evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel (.adt id rs₂ ts₂ cs trs₂) =
        evalAdt (ts₂.attach.map fun ⟨e, _⟩ => evalHiCarrierCore Eff krate tyC₂ cV₂ lay₂ cd₂? adtMap fuel e)
      from by rw [evalHiCarrierCore.eq_def]; rfl, map_attach_eq_sig]
  rw [h1, h2, h]

private theorem evalHiCarrierCore_builtinOrAuto {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Reg.Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat) (tid : TraitDeclId)
    (assocTys : List (AssocTypeId × SymTy)) (aid : AssocTypeId) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.traitType (.builtinOrAuto tid assocTys) aid) =
      (assocTys.attach.findSome? fun p => if p.1.1 == aid then some (evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel p.1.2) else none).getD Unit := by
  rw [evalHiCarrierCore.eq_def]

private theorem evalHiCarrierCore_traitClause {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Reg.Crate) {nt nc : Nat} (tyC : Fin nt → Type) (cV : Fin nc → Int) (lay : Fin nt → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyC cV lay)) (adtMap : AdtCarrierMap) (fuel : Nat)
    (tr : SymTraitRef) (aid : AssocTypeId)
    (h : match tr with | .clause _ | .parentClause _ _ | .itemClause _ _ _ => True | _ => False) :
    evalHiCarrierCore Eff krate tyC cV lay cd? adtMap fuel (.traitType tr aid) =
      (match resolveTraitDict? cd? tr with | some d => d.assocTyOf aid | none => Unit) := by
  cases tr with
  | clause _ | parentClause _ _ | itemClause _ _ _ => rw [evalHiCarrierCore.eq_def]; rfl
  | builtinOrAuto _ _ | traitImpl _ _ _ _ _ | selfId => contradiction

theorem evalHiCarrierCore_substRegion {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Reg.Crate) {nt nc : Nat} (tyCarriers : Fin nt → Type)
    (constVals : Fin nc → Int) (layouts : Fin nt → RustLayout)
    (clauseDict? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    (adtMap : AdtCarrierMap) (fuel : Nat) (f : RegionVar → RegionVar)
    (t : SymTy) (hno : instSigGTyHasNoTraitImpl t = true) :
    evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel (t.substRegion f) =
      evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel t := by
  cases ht : t with
  | scalar _ | typeVar _ | never => simp only [SymTy.substRegion]
  | rawPtr _ _ | fnDef _ _ => simp only [SymTy.substRegion]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
  | array e _ =>
    rw [ht] at hno; simp only [SymTy.substRegion]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact congrArg List (evalHiCarrierCore_substRegion krate tyCarriers constVals layouts clauseDict? adtMap fuel f e (by simpa [instSigGTyHasNoTraitImpl] using hno))
  | slice e =>
    rw [ht] at hno; simp only [SymTy.substRegion]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact congrArg List (evalHiCarrierCore_substRegion krate tyCarriers constVals layouts clauseDict? adtMap fuel f e (by simpa [instSigGTyHasNoTraitImpl] using hno))
  | box e | ref _ e _ | pattern e _ =>
    rw [ht] at hno; simp only [SymTy.substRegion]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact evalHiCarrierCore_substRegion krate tyCarriers constVals layouts clauseDict? adtMap fuel f e (by simpa [instSigGTyHasNoTraitImpl] using hno)
  | tuple elems =>
    rw [ht] at hno; simp only [instSigGTyHasNoTraitImpl, all_attach_eq_sig, List.all_eq_true] at hno
    rw [SymTy.substRegion, map_attach_eq_sig elems (SymTy.substRegion f), evalHiCarrierCore_tuple, evalHiCarrierCore_tuple, List.map_map]
    congr 1; refine List.map_congr_left fun e he => ?_
    have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact evalHiCarrierCore_substRegion krate tyCarriers constVals layouts clauseDict? adtMap fuel f e (hno e he)
  | fnPtr inputs output =>
    rw [ht] at hno; simp only [instSigGTyHasNoTraitImpl, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hno
    rw [SymTy.substRegion, map_attach_eq_sig inputs (SymTy.substRegion f), evalHiCarrierCore_fnPtr, evalHiCarrierCore_fnPtr, List.map_map]
    have hin : List.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel ∘ SymTy.substRegion f) inputs =
        List.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel) inputs :=
      List.map_congr_left fun e he => by
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact evalHiCarrierCore_substRegion krate tyCarriers constVals layouts clauseDict? adtMap fuel f e (hno.1 e he)
    have hout := evalHiCarrierCore_substRegion krate tyCarriers constVals layouts clauseDict? adtMap fuel f output hno.2
    rw [hin, hout]
  | adt id rs ts cs trs =>
    rw [ht] at hno; simp only [instSigGTyHasNoTraitImpl, all_attach_eq_sig, List.all_eq_true] at hno
    rw [SymTy.substRegion, map_attach_eq_sig ts (SymTy.substRegion f)]
    refine evalHiCarrierCore_adt_congr krate tyCarriers constVals layouts clauseDict? tyCarriers constVals layouts clauseDict?
      adtMap fuel id _ rs _ ts cs _ trs ?_
    rw [List.map_map]; exact List.map_congr_left fun e he => by
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      exact evalHiCarrierCore_substRegion krate tyCarriers constVals layouts clauseDict? adtMap fuel f e (hno e he)
  | traitType tr aid =>
    rw [ht] at hno; simp only [instSigGTyHasNoTraitImpl] at hno
    cases htr : tr with
    | traitImpl _ _ _ _ _ => rw [htr] at hno; simp [instSigGTraitHasNoTraitImpl] at hno
    | selfId => simp [SymTy.substRegion, SymTraitRef.substRegion]
    | clause _ => cases htr; simp [SymTy.substRegion, SymTraitRef.substRegion]
    | parentClause _ _ | itemClause _ _ _ =>
      have hres := resolveTraitDict?_substRegion clauseDict? f tr hno
      rw [SymTy.substRegion]; cases htr; simp only [SymTraitRef.substRegion] at hres ⊢
      rw [evalHiCarrierCore_traitClause _ _ _ _ _ _ _ _ aid trivial,
          evalHiCarrierCore_traitClause _ _ _ _ _ _ _ _ aid trivial, hres]
    | builtinOrAuto tid assocTys =>
      rw [htr] at hno; simp only [instSigGTraitHasNoTraitImpl, List.all_eq_true] at hno
      rw [SymTy.substRegion, SymTraitRef.substRegion, map_attach_snd_sig assocTys (SymTy.substRegion f),
        evalHiCarrierCore_builtinOrAuto, evalHiCarrierCore_builtinOrAuto]
      exact congrArg (Option.getD · Unit) (findSome?_assoc_map assocTys (SymTy.substRegion f)
        (evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel)
        (evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel) aid
        fun ⟨aid₀, t₀⟩ ht₀ => by
          have : sizeOf t₀ < sizeOf (SymTy.traitType (SymTraitRef.builtinOrAuto tid assocTys) aid) :=
            Nat.lt_of_lt_of_le (SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht₀) (by simp only [SymTy.traitType.sizeOf_spec]; omega)
          exact evalHiCarrierCore_substRegion krate tyCarriers constVals layouts clauseDict? adtMap fuel f t₀ (hno ⟨(aid₀, t₀), ht₀⟩ (List.mem_attach _ _)))
termination_by sizeOf t

theorem evalHiCarrierCore_substGenerics {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Reg.Crate) {nt_p nc_p nt_c nc_c : Nat}
    (tyCarriers_p : Fin nt_p → Type) (constVals_p : Fin nc_p → Int) (layouts_p : Fin nt_p → RustLayout)
    (clauseDict_p? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers_p constVals_p layouts_p))
    (tyCarriers_c : Fin nt_c → Type) (constVals_c : Fin nc_c → Int) (layouts_c : Fin nt_c → RustLayout)
    (clauseDict_c? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers_c constVals_c layouts_c))
    (adtMap : AdtCarrierMap) (fuel : Nat) (regArgs : List RegionVar) (tyArgs : List SymTy) (trArgs : List SymTraitRef)
    (hty : ∀ (vid : Nat) (h : vid < nt_p), ∃ u, tyArgs[vid]? = some u ∧
      evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel u = tyCarriers_p ⟨vid, h⟩)
    (htr : ∀ (tr : SymTraitRef) (aid : AssocTypeId), instSigGTraitHasNoTraitImpl tr = true →
      (match tr with | .clause _ | .parentClause _ _ | .itemClause _ _ _ => True | _ => False) →
      evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel
          (.traitType (tr.substGenerics regArgs tyArgs trArgs) aid) =
        evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel (.traitType tr aid))
    (t : SymTy) (hno : instSigGTyHasNoTraitImpl t = true) (htv : ∀ vid ∈ t.allTypeVars, vid < nt_p) :
    evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel (t.substGenerics regArgs tyArgs trArgs) =
      evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel t := by
  cases ht : t with
  | scalar s =>
    simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    cases s with | Integer i => cases i <;> rfl | Bool => rfl | Char => rfl | Float _ => rfl
  | rawPtr _ _ | fnDef _ _ | never =>
    simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
  | typeVar vid =>
    rw [ht] at htv
    have hlt := htv vid (by simp [SymTy.allTypeVars]); obtain ⟨u, hget, hu⟩ := hty vid hlt
    rw [SymTy.substGenerics, hget]; dsimp only [Option.getD]; rw [hu]; symm; rw [evalHiCarrierCore.eq_def]; simp [hlt]
  | array e _ =>
    rw [ht] at hno htv; simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact congrArg List (evalHiCarrierCore_substGenerics krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs trArgs hty htr e
      (by simpa [instSigGTyHasNoTraitImpl] using hno) (by simpa [SymTy.allTypeVars] using htv))
  | slice e =>
    rw [ht] at hno htv; simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact congrArg List (evalHiCarrierCore_substGenerics krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs trArgs hty htr e
      (by simpa [instSigGTyHasNoTraitImpl] using hno) (by simpa [SymTy.allTypeVars] using htv))
  | box e | ref _ e _ | pattern e _ =>
    rw [ht] at hno htv; simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]; conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact evalHiCarrierCore_substGenerics krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs trArgs hty htr e
      (by simpa [instSigGTyHasNoTraitImpl] using hno) (by simpa [SymTy.allTypeVars] using htv)
  | tuple elems =>
    rw [ht] at hno htv; simp only [instSigGTyHasNoTraitImpl, all_attach_eq_sig, List.all_eq_true] at hno
    rw [SymTy.substGenerics, map_attach_eq_sig elems (SymTy.substGenerics regArgs tyArgs trArgs),
      evalHiCarrierCore_tuple, evalHiCarrierCore_tuple, List.map_map]
    congr 1; refine List.map_congr_left fun e he => ?_; have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact evalHiCarrierCore_substGenerics krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs trArgs hty htr e (hno e he)
      (fun v hv => htv v (by simp only [SymTy.allTypeVars, flatMap_attach_eq_sig, List.mem_flatMap]; exact ⟨e, he, hv⟩))
  | fnPtr inputs output =>
    rw [ht] at hno htv; simp only [instSigGTyHasNoTraitImpl, Bool.and_eq_true, all_attach_eq_sig, List.all_eq_true] at hno
    rw [SymTy.substGenerics, map_attach_eq_sig inputs (SymTy.substGenerics regArgs tyArgs trArgs),
      evalHiCarrierCore_fnPtr, evalHiCarrierCore_fnPtr, List.map_map]
    have hin : List.map (evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel ∘
        SymTy.substGenerics regArgs tyArgs trArgs) inputs =
        List.map (evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel) inputs :=
      List.map_congr_left fun e he => by
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact evalHiCarrierCore_substGenerics krate tyCarriers_p constVals_p layouts_p clauseDict_p?
          tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs trArgs hty htr e (hno.1 e he)
          (fun v hv => htv v (by simp only [SymTy.allTypeVars, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hv⟩))
    have hout := evalHiCarrierCore_substGenerics krate tyCarriers_p constVals_p layouts_p clauseDict_p?
      tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs trArgs hty htr output hno.2
      (fun v hv => htv v (by simp only [SymTy.allTypeVars, flatMap_attach_eq_sig, List.mem_append]; exact Or.inr hv))
    rw [hin, hout]
  | adt id rs ts cs trs =>
    rw [ht] at hno htv; simp only [instSigGTyHasNoTraitImpl, all_attach_eq_sig, List.all_eq_true] at hno
    rw [SymTy.substGenerics, map_attach_eq_sig ts (SymTy.substGenerics regArgs tyArgs trArgs)]
    refine evalHiCarrierCore_adt_congr krate tyCarriers_c constVals_c layouts_c clauseDict_c?
      tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel id _ rs _ ts cs _ trs ?_
    rw [List.map_map]; exact List.map_congr_left fun e he => by
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      exact evalHiCarrierCore_substGenerics krate tyCarriers_p constVals_p layouts_p clauseDict_p?
        tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs trArgs hty htr e (hno e he)
        (fun v hv => htv v (by simp only [SymTy.allTypeVars, flatMap_attach_eq_sig, List.mem_append, List.mem_flatMap]; exact Or.inl ⟨e, he, hv⟩))
  | traitType tr aid =>
    rw [ht] at hno htv; simp only [instSigGTyHasNoTraitImpl] at hno
    cases htr_c : tr with
    | traitImpl _ _ _ _ _ => rw [htr_c] at hno; simp [instSigGTraitHasNoTraitImpl] at hno
    | selfId => simp [SymTy.substGenerics, SymTraitRef.substGenerics]; rw [evalHiCarrierCore.eq_def]; symm; rw [evalHiCarrierCore.eq_def]
    | clause _ | parentClause _ _ | itemClause _ _ _ =>
      rw [htr_c] at hno; rw [SymTy.substGenerics]; exact htr _ aid hno (by trivial)
    | builtinOrAuto tid assocTys =>
      rw [htr_c] at hno htv; simp only [instSigGTraitHasNoTraitImpl, List.all_eq_true] at hno
      rw [SymTy.substGenerics, SymTraitRef.substGenerics, map_attach_snd_sig assocTys (SymTy.substGenerics regArgs tyArgs trArgs),
        evalHiCarrierCore_builtinOrAuto, evalHiCarrierCore_builtinOrAuto]
      exact congrArg (Option.getD · Unit) (findSome?_assoc_map assocTys (SymTy.substGenerics regArgs tyArgs trArgs)
        (evalHiCarrierCore Eff krate tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel)
        (evalHiCarrierCore Eff krate tyCarriers_p constVals_p layouts_p clauseDict_p? adtMap fuel) aid
        fun ⟨aid₀, t₀⟩ ht₀ => by
          have : sizeOf t₀ < sizeOf (SymTy.traitType (SymTraitRef.builtinOrAuto tid assocTys) aid) :=
            Nat.lt_of_lt_of_le (SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht₀) (by simp only [SymTy.traitType.sizeOf_spec]; omega)
          exact evalHiCarrierCore_substGenerics krate tyCarriers_p constVals_p layouts_p clauseDict_p?
            tyCarriers_c constVals_c layouts_c clauseDict_c? adtMap fuel regArgs tyArgs trArgs hty htr t₀
            (hno ⟨(aid₀, t₀), ht₀⟩ (List.mem_attach _ _))
            (fun v hv => htv v (by simp only [SymTy.allTypeVars, SymTraitRef.allTypeVars, List.mem_flatMap]; exact ⟨⟨(aid₀, t₀), ht₀⟩, List.mem_attach _ _, hv⟩)))
termination_by sizeOf t

/-- Layer-1 `evalHiCarrier` substitution agreement (`§5.4`): for Mode-1 region/borrow-free
    type arguments (`hasNoRegions = true ∧ hasBorrows = false`), `evalHiCarrier` on
    `gs.substSymTy fd_poly.generics.numTraitClauses τ` agrees with `evalHiCarrier` on `τ` using
    instantiated `tyCarriers' vid := evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid) adtMap fuel`. -/
theorem evalHiCarrier_substSymTy {Eff : _root_.ITree.Effect.{0}}
    (krate : MiniRust.LLBC.Reg.Crate) (fd_poly fd_inst : MiniRust.LLBC.Reg.FunDecl) (gs : GenSubst) (hnt_le : fd_poly.generics.numTypes ≤ gs.numTypes)
    (tyCarriers_c : Fin fd_inst.generics.numTypes → Type) (constVals_c : Fin fd_inst.generics.numConsts → Int)
    (layouts_c : Fin fd_inst.generics.numTypes → RustLayout) (dicts_c : TraitDictTuple Eff krate fd_inst tyCarriers_c constVals_c layouts_c)
    (constVals_p : Fin fd_poly.generics.numConsts → Int) (layouts_p : Fin fd_poly.generics.numTypes → RustLayout)
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (fuel : Nat := 64)
    (dicts_p : TraitDictTuple Eff krate fd_poly
      (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap fuel) constVals_p layouts_p)
    (_hmode1 : ∀ vid < fd_poly.generics.numTypes, (gs.tySubst vid).hasNoRegions = true ∧ (gs.tySubst vid).hasBorrows = false)
    (htr_compat : ∀ (tr : SymTraitRef) (aid : AssocTypeId), instSigGTraitHasNoTraitImpl tr = true →
      (match tr with | .clause _ | .parentClause _ _ | .itemClause _ _ _ => True | _ => False) →
      evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c
          (.traitType (tr.substGenerics gs.regArgs gs.tyArgs (gs.trArgs fd_poly.generics.numTraitClauses)) aid) adtMap fuel =
        evalHiCarrier krate fd_poly (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap fuel)
          constVals_p (layouts := layouts_p) dicts_p (.traitType tr aid) adtMap fuel)
    (τ : SymTy) (hno : instSigGTyHasNoTraitImpl τ = true) (htv : ∀ vid ∈ τ.allTypeVars, vid < fd_poly.generics.numTypes) :
    evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.substSymTy fd_poly.generics.numTraitClauses τ) adtMap fuel =
      evalHiCarrier krate fd_poly (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap fuel)
        constVals_p (layouts := layouts_p) dicts_p τ adtMap fuel := by
  dsimp only [evalHiCarrier, GenSubst.substSymTy]
  have h1 := evalHiCarrierCore_substGenerics krate
    (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap fuel)
    constVals_p layouts_p (TraitDictTupleAux.get? fd_poly.generics.numTraitClauses dicts_p)
    tyCarriers_c constVals_c layouts_c (TraitDictTupleAux.get? fd_inst.generics.numTraitClauses dicts_c)
    adtMap fuel gs.regArgs gs.tyArgs (gs.trArgs fd_poly.generics.numTraitClauses)
    (fun vid h => ⟨gs.tySubst vid, by simp [gs.getElem?_tyArgs, Nat.lt_of_lt_of_le h hnt_le], rfl⟩)
    htr_compat (τ.substRegion gs.substBodyRegion) (instSigGTyHasNoTraitImpl_substRegion gs.substBodyRegion τ hno)
    (by simpa [SymTy.allTypeVars_substRegion] using htv)
  have h2 := evalHiCarrierCore_substRegion krate
    (fun vid => evalHiCarrier krate fd_inst tyCarriers_c constVals_c dicts_c (gs.tySubst vid.val) adtMap fuel)
    constVals_p layouts_p (TraitDictTupleAux.get? fd_poly.generics.numTraitClauses dicts_p) adtMap fuel gs.substBodyRegion τ hno
  exact h1.trans h2

/-! ### Kernel-Checked `private example` Canaries (`by cbv`) -/

section InstSigCanaries

private abbrev sU32 : SymTy := .scalar (.Integer (.Unsigned .U32))
private abbrev sU64 : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev sr0 : RegionVar := .free 0
private abbrev sr2 : RegionVar := .free 2
private abbrev sr3 : RegionVar := .free 3

private def idPolySig : SymFunSig :=
  { regions := [], inputs := [.typeVar 0], output := .typeVar 0, outlives := [] }

private def swapPolySig : SymFunSig :=
  { regions := [sr0], inputs := [.ref sr0 (.typeVar 0) .Mut, .ref sr0 (.typeVar 0) .Mut],
    output := .unit, outlives := [] }

-- Canary 1: `id<T>(x: T) -> T` at `T = (&'2 mut u32, &'2 mut u64)` (repeated lifetime `'2`!)
private example :
    let T : SymTy := .tuple [.ref sr2 sU32 .Mut, .ref sr2 sU64 .Mut]
    let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
    let sig' := substGSymFunSig idPolySig gs 0 []
    let info := inferSigSlots sig'
    sig'.regions = [sr2] ∧ sig'.outlives = [] ∧ info.isDag = true ∧
    info.remSlotTys = [] ∧ info.remEdgeSlotTys = [] ∧ info.outlivesDagOrder = [sr2] := by cbv

-- Canary 2: `id<T>(x: T) -> T` at `T = (&'2 u32, &'2 u64)` (0-`HiTy` shared pair!)
private example :
    let T : SymTy := .tuple [.ref sr2 sU32 .Shared, .ref sr2 sU64 .Shared]
    let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
    let sig' := substGSymFunSig idPolySig gs 0 []
    let info := inferSigSlots sig'
    sig'.regions = [sr2] ∧ sig'.outlives = [] ∧ info.isDag = true ∧ info.remSlotTys = [] ∧
    info.remEdgeSlotTys = [] ∧ info.outlivesDagOrder = [sr2] ∧ sig'.hasNonStaticMutSignature = false := by cbv

-- Canary 3: `swap<'0, T>(x: &'0 mut T, y: &'0 mut T)` at `T = &'2 mut u32` (`'2 : '0`, `pipe_'2` / `main_'2` / `main_'0` slots!)
private example :
    let T : SymTy := .ref sr2 sU32 .Mut
    let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => sr0, tySubst := fun _ => T }
    let sig' := substGSymFunSig swapPolySig gs 0 []
    let info := inferSigSlots sig'
    sig'.regions = [sr0, sr2] ∧ sig'.outlives = [(sr2, sr0)] ∧ info.isDag = true ∧
    info.remSlotTys = [(sr2, [sU32, sU32])] ∧ info.remEdgeSlotTys = [] ∧ info.outlivesDagOrder = [sr0, sr2] ∧
    pipeInSlotTysAt info sr2 = [sU32, sU32] ∧ pipeOutSlotTysAt info sr2 = [sU32, sU32] ∧
    mainInSlotTysAt info sr2 = [sU32, sU32] ∧ mainOutSlotTysAt info sr0 = [sU32, sU32] := by cbv

-- Canary 4: `id<T>(x: T) -> T` at `T = &'2 mut (&'3 mut u32)` (`'3 : '2`, 2-tier nested `&mut`!)
private example :
    let T : SymTy := .ref sr2 (.ref sr3 sU32 .Mut) .Mut
    let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun _ => T }
    let sig' := substGSymFunSig idPolySig gs 0 [(sr3, sr2)]
    let info := inferSigSlots sig'
    sig'.regions = [sr2, sr3] ∧ sig'.outlives = [(sr3, sr2)] ∧ info.isDag = true ∧
    info.remSlotTys = [] ∧ info.remEdgeSlotTys = [] ∧ info.outlivesDagOrder = [sr2, sr3] ∧
    pipeInSlotTysAt info sr3 = [sU32, sU32] ∧ pipeOutSlotTysAt info sr3 = [sU32] ∧
    mainInSlotTysAt info sr3 = [sU32] ∧ mainOutSlotTysAt info sr3 = [sU32] := by cbv

end InstSigCanaries

end Layer1AndCanaries

end Gen

end Aeneas.Sym