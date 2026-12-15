import Proofs.Aeneas.Sym.Gen.SubstCoreFanout
import Proofs.Aeneas.Sym.StateRelAndJoin

/-!
# Generic `StateRel`, `MergeAbs`, `ToAbs`, & `ExpandSymEnum` Fan-Out Lowering (`Aeneas.Sym.Gen.SubstStateRelFanout`)

Implements `M31` (`AENEAS_LLBC_PORT_PLAN.md` `§5.4` item 1, `§7.2`, `[AU-3]`) over
`Proofs.Aeneas.Sym.Gen.SubstCoreFanout` (`M28` + `M27`) and `Proofs.Aeneas.Sym.StateRelAndJoin` (`M19`):

1. **Section 1 — `valMatchesErasedTy`, `ToAbs`, & `MergeAbs` Under `GenSubst`**:
   - `valMatchesErasedTy_substGSymVal`, `toAbs_substGSymVal`, `toAbs_substGSymVal_of_isPlain`,
     `stateRelG_projMaskMatch_substSymTy_same`, and `mergeAbs_substGRegionAbsDedup`.
2. **Section 2 — `StateRelStepRel`, `StateRel`, & `JoinBranches` Lowering**:
   - Step-by-step preservation and Mode-2 upgrades (`valToSym` → `valToSym` / `valToSymB` / `substSymB`,
     `weakenToBot` → `weakenToBot` / `borToAbs`, `splitProj*`, `mergeAbs`, `mergeParentChild`,
     `absEndSharedLoanDrop`, `absEndDupSharedBorrow`, `absPerm`, `clearAbs`, `pushEmptyAbs`, `substLoan`),
     lifting to `stateRel_substGSymState` and `joinBranches_substGSymState`.
3. **Section 3 — $N$-Variant `ExpandSymEnum` Fan-Out (`expandSym` → `expandSym` / `expandSymB`)**:
   - `stateRelGSubstSymLoanTargetInState`, `stateRelG_read?_substGSymLoanTargetInState`,
     `stateRelG_replaceWithVal?_substGSymLoanTargetInState_nonTop`, and `expandSymEnum_substG`.
4. **Section 4 — Computable `substGStateRelTrace?` Lowerer & Kernel `cbv` Canaries**:
   - `substGStateRelStep?`, `substGStateRelTrace?`, `substGStateRelTrace?_sound`,
     `substGJoinBranches?`, `substGJoinBranches?_sound`, and kernel-checked `private example` canaries.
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

/-! ## Helpers & `GenSubst.substSymTy` Bridges -/

section StateRelGenHelpers

private theorem map_attach_eq_sr {α β : Type} (xs : List α) (g : α → β) :
    xs.attach.map (fun x => g x.val) = xs.map g := by
  induction xs with | nil => rfl | cons x xs ih => rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]; exact congrArg (g x :: ·) ih

private theorem map_attach_pair_sr {α β γ : Type} (xs : List (α × β)) (g : β → γ) :
    xs.attach.map (fun x => (x.1.1, g x.1.2)) = xs.map (fun p => (p.1, g p.2)) := by
  induction xs with | nil => rfl | cons p xs ih => rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]; exact congrArg ((p.1, g p.2) :: ·) ih

private theorem all_attach_eq_sr {α : Type} (xs : List α) (p : α → Bool) :
    xs.attach.all (fun x => p x.val) = xs.all p := by
  induction xs with | nil => rfl | cons x xs ih => rw [List.attach_cons, List.all_cons, List.all_cons, List.all_map]; exact congrArg (p x && ·) ih

private theorem any_attach_eq_sr {α : Type} (xs : List α) (p : α → Bool) :
    xs.attach.any (fun x => p x.val) = xs.any p := by
  induction xs with | nil => rfl | cons x xs ih => rw [List.attach_cons, List.any_cons, List.any_cons, List.any_map]; exact congrArg (p x || ·) ih

private theorem flatMap_attach_eq_sr {α β : Type} (xs : List α) (g : α → List β) :
    xs.attach.flatMap (fun x => g x.val) = xs.flatMap g := by
  induction xs with | nil => rfl | cons x xs ih => rw [List.attach_cons, List.flatMap_cons, List.flatMap_map]; exact congrArg (g x ++ ·) ih

private theorem flatMap_eq_of_mem_sr {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.flatMap_cons]; rw [h x (.head _), ih (fun y hy => h y (.tail _ hy))]

private theorem getElem?_map_range_sr {α : Type} (n : Nat) (f : Nat → α) (id : Nat) :
    ((List.range n).map f)[id]? = if id < n then some (f id) else none := by
  by_cases h : id < n <;> simp [h]

/-- `SymTraitRef` generic substitution under `gs` (collision-free with `M30`). -/
def stateRelGSubstSymTraitRef (gs : GenSubst) (numTraitClauses : Nat := 0) (tr : SymTraitRef) :
    SymTraitRef :=
  (tr.substRegion gs.substBodyRegion).substGenerics gs.regArgs gs.tyArgs (gs.trArgs numTraitClauses)

private theorem stateRelG_mapRegionSingle_eq (gs : GenSubst) (r : RegionVar) :
    gs.substSymTy 0 (.ref r .never .Mut) = .ref (gs.mapRegionSingle r) .never .Mut := by
  cases r with
  | free rid =>
    simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.substBodyRegion,
      GenSubst.mapRegionSingle]; congr 1
    refine Eq.trans (rfl : _ = (gs.regArgs[rid]?).getD (.free rid)) ?_
    simp only [GenSubst.regArgs, getElem?_map_range_sr]; split <;> rfl
  | bound d rid =>
    cases d with
    | zero =>
      simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.substBodyRegion,
        GenSubst.mapRegionSingle]; congr 1
      refine Eq.trans (rfl : _ = (gs.regArgs[rid]?).getD (.bound 0 rid)) ?_
      simp only [GenSubst.regArgs, getElem?_map_range_sr]; split <;> rfl
    | succ d' =>
      simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.substBodyRegion,
        GenSubst.mapRegionSingle]; congr 1
  | body _ | erased =>
    simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.substBodyRegion,
      GenSubst.mapRegionSingle]; congr 1

@[simp] theorem stateRelG_substSymTy_scalar (gs : GenSubst) (ntc : Nat) (s : ScalarTy) :
    gs.substSymTy ntc (.scalar s) = .scalar s := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem stateRelG_substSymTy_never (gs : GenSubst) (ntc : Nat) :
    gs.substSymTy ntc .never = .never := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem stateRelG_substSymTy_tuple (gs : GenSubst) (ntc : Nat) (elems : List SymTy) :
    gs.substSymTy ntc (.tuple elems) = .tuple (elems.map (gs.substSymTy ntc)) := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, map_attach_eq_sr, List.map_map]; rfl
@[simp] theorem stateRelG_substSymTy_array (gs : GenSubst) (ntc : Nat) (elem : SymTy) (len : Nat) :
    gs.substSymTy ntc (.array elem len) = .array (gs.substSymTy ntc elem) len := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem stateRelG_substSymTy_slice (gs : GenSubst) (ntc : Nat) (elem : SymTy) :
    gs.substSymTy ntc (.slice elem) = .slice (gs.substSymTy ntc elem) := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem stateRelG_substSymTy_box (gs : GenSubst) (ntc : Nat) (inner : SymTy) :
    gs.substSymTy ntc (.box inner) = .box (gs.substSymTy ntc inner) := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem stateRelG_substSymTy_ref (gs : GenSubst) (ntc : Nat) (ρ : RegionVar) (inner : SymTy) (k : RefKind) :
    gs.substSymTy ntc (.ref ρ inner k) = .ref (gs.mapRegionSingle ρ) (gs.substSymTy ntc inner) k := by
  have h := stateRelG_mapRegionSingle_eq gs ρ
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, SymTy.ref.injEq] at h
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]; congr 1; exact h.1
@[simp] theorem stateRelG_substSymTy_rawPtr (gs : GenSubst) (ntc : Nat) (inner : SymTy) (k : RefKind) :
    gs.substSymTy ntc (.rawPtr inner k) = .rawPtr (gs.substSymTy ntc inner) k := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem stateRelG_substSymTy_pattern (gs : GenSubst) (ntc : Nat) (base : SymTy) (pat : TcbTypePattern) :
    gs.substSymTy ntc (.pattern base pat) = .pattern (gs.substSymTy ntc base) pat := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem stateRelG_substSymTy_fnDef (gs : GenSubst) (ntc : Nat) (fp : TcbFnPtr) (rs : List RegionVar) :
    gs.substSymTy ntc (.fnDef fp rs) = .fnDef fp (rs.map gs.mapRegionSingle) := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, List.map_map, Function.comp_def]
  congr 1; refine List.map_congr_left fun r _ => ?_
  have h := stateRelG_mapRegionSingle_eq gs r
  rw [GenSubst.substSymTy, SymTy.substRegion.eq_def, SymTy.substGenerics.eq_def] at h; exact (SymTy.ref.inj h).1
@[simp] theorem stateRelG_substSymTy_fnPtr (gs : GenSubst) (ntc : Nat) (inputs : List SymTy) (output : SymTy) :
    gs.substSymTy ntc (.fnPtr inputs output) = .fnPtr (inputs.map (gs.substSymTy ntc)) (gs.substSymTy ntc output) := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, map_attach_eq_sr, List.map_map]; rfl
@[simp] theorem stateRelG_substSymTy_typeVar (gs : GenSubst) (ntc : Nat) (vid : TypeVarId) :
    gs.substSymTy ntc (.typeVar vid) = if vid < gs.numTypes then gs.tySubst vid else .typeVar vid := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.tyArgs]; rw [getElem?_map_range_sr]; split <;> rfl
@[simp] theorem stateRelG_substSymTy_adt (gs : GenSubst) (ntc : Nat) (id : TypeDeclId) (rs : List RegionVar)
    (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) :
    gs.substSymTy ntc (.adt id rs ts cs trs) =
      .adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs (trs.map (stateRelGSubstSymTraitRef gs ntc)) := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, map_attach_eq_sr, List.map_map, Function.comp_def]
  congr 1; refine List.map_congr_left fun r _ => ?_
  have h := stateRelG_mapRegionSingle_eq gs r
  rw [GenSubst.substSymTy, SymTy.substRegion.eq_def, SymTy.substGenerics.eq_def] at h; exact (SymTy.ref.inj h).1
@[simp] theorem stateRelG_substSymTy_traitType (gs : GenSubst) (ntc : Nat) (tr : SymTraitRef) (aid : AssocTypeId) :
    gs.substSymTy ntc (.traitType tr aid) = .traitType (stateRelGSubstSymTraitRef gs ntc tr) aid := by
  simp [GenSubst.substSymTy, stateRelGSubstSymTraitRef, SymTy.substRegion, SymTy.substGenerics]
@[simp] theorem stateRelG_substSymTraitRef_clause (gs : GenSubst) (ntc : Nat) (cid : TraitClauseId) :
    stateRelGSubstSymTraitRef gs ntc (.clause cid) = if cid < ntc then gs.traitSubst cid else .clause cid := by
  simp only [stateRelGSubstSymTraitRef, SymTraitRef.substRegion, SymTraitRef.substGenerics, GenSubst.trArgs]; rw [getElem?_map_range_sr]; split <;> rfl
@[simp] theorem stateRelG_substSymTraitRef_selfId (gs : GenSubst) (ntc : Nat) :
    stateRelGSubstSymTraitRef gs ntc .selfId = .selfId := by simp [stateRelGSubstSymTraitRef, SymTraitRef.substRegion, SymTraitRef.substGenerics]
@[simp] theorem stateRelG_substSymTraitRef_parentClause (gs : GenSubst) (ntc : Nat) (b : SymTraitRef) (cid : TraitClauseId) :
    stateRelGSubstSymTraitRef gs ntc (.parentClause b cid) = .parentClause (stateRelGSubstSymTraitRef gs ntc b) cid := by
  simp [stateRelGSubstSymTraitRef, SymTraitRef.substRegion, SymTraitRef.substGenerics]
@[simp] theorem stateRelG_substSymTraitRef_itemClause (gs : GenSubst) (ntc : Nat) (b : SymTraitRef) (aid : AssocTypeId) (cid : TraitClauseId) :
    stateRelGSubstSymTraitRef gs ntc (.itemClause b aid cid) = .itemClause (stateRelGSubstSymTraitRef gs ntc b) aid cid := by
  simp [stateRelGSubstSymTraitRef, SymTraitRef.substRegion, SymTraitRef.substGenerics]
@[simp] theorem stateRelG_substSymTraitRef_traitImpl (gs : GenSubst) (ntc : Nat) (id : TraitImplId)
    (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) :
    stateRelGSubstSymTraitRef gs ntc (.traitImpl id rs ts cs trs) =
      .traitImpl id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs (trs.map (stateRelGSubstSymTraitRef gs ntc)) := by
  simp only [stateRelGSubstSymTraitRef, SymTraitRef.substRegion, SymTraitRef.substGenerics, map_attach_eq_sr, List.map_map, Function.comp_def]
  congr 1; refine List.map_congr_left fun r _ => ?_
  have h := stateRelG_mapRegionSingle_eq gs r
  rw [GenSubst.substSymTy, SymTy.substRegion.eq_def, SymTy.substGenerics.eq_def] at h; exact (SymTy.ref.inj h).1
@[simp] theorem stateRelG_substSymTraitRef_builtinOrAuto (gs : GenSubst) (ntc : Nat)
    (tid : TraitDeclId) (assocTys : List (AssocTypeId × SymTy)) :
    stateRelGSubstSymTraitRef gs ntc (.builtinOrAuto tid assocTys) =
      .builtinOrAuto tid (assocTys.map fun (a, t) => (a, gs.substSymTy ntc t)) := by
  simp only [stateRelGSubstSymTraitRef, GenSubst.substSymTy, SymTraitRef.substRegion, SymTraitRef.substGenerics]
  congr 1; rw [map_attach_pair_sr, map_attach_pair_sr, List.map_map]; rfl

/-! ### Region-Erasure Commutation Under `GenSubst` -/

mutual
  theorem stateRelG_substTraitRef_erase_substRegion (f : RegionVar → RegionVar) (tr : SymTraitRef) :
      (tr.substRegion f).substRegion (fun _ => .erased) = tr.substRegion (fun _ => .erased) := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion]
    | parentClause b _ | itemClause b _ _ =>
      subst htr; simp [SymTraitRef.substRegion, stateRelG_substTraitRef_erase_substRegion f b]
    | traitImpl id rs ts cs trs =>
      subst htr; simp only [SymTraitRef.substRegion, map_attach_eq_sr, List.map_map, Function.comp_def]; congr 1
      · refine List.map_congr_left fun t ht => ?_
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact stateRelG_substTy_erase_substRegion f t
      · refine List.map_congr_left fun r hr => ?_
        have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        exact stateRelG_substTraitRef_erase_substRegion f r
    | builtinOrAuto tid assocTys =>
      subst htr; simp only [SymTraitRef.substRegion]; congr 1
      simp only [map_attach_pair_sr, List.map_map]
      refine List.map_congr_left fun p hm => ?_
      have : sizeOf p.2 < 1 + tid + sizeOf assocTys := by
        have h1 : sizeOf p.2 < sizeOf p := by rw [← Prod.eta p]; simp_wf; omega
        have h2 := list_mem_sizeOf_lt hm; omega
      exact Prod.ext rfl (stateRelG_substTy_erase_substRegion f p.2)
  termination_by sizeOf tr

  theorem stateRelG_substTy_erase_substRegion (f : RegionVar → RegionVar) (t : SymTy) :
      (t.substRegion f).substRegion (fun _ => .erased) = t.substRegion (fun _ => .erased) := by
    cases ht : t with
    | scalar _ | typeVar _ | never => simp [SymTy.substRegion]
    | tuple elems =>
      subst ht; simp only [SymTy.substRegion, map_attach_eq_sr, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; stateRelG_substTy_erase_substRegion f e
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ => subst ht; simp [SymTy.substRegion, stateRelG_substTy_erase_substRegion f e]
    | ref _ inner _ => subst ht; simp [SymTy.substRegion, stateRelG_substTy_erase_substRegion f inner]
    | adt id rs ts cs trs =>
      subst ht; simp only [SymTy.substRegion, map_attach_eq_sr, List.map_map, Function.comp_def]; congr 1
      · refine List.map_congr_left fun e he => ?_; have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he; exact stateRelG_substTy_erase_substRegion f e
      · refine List.map_congr_left fun r hr => ?_; have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr; exact stateRelG_substTraitRef_erase_substRegion f r
    | fnDef _ _ => simp only [SymTy.substRegion, List.map_map]; congr 1
    | fnPtr inputs output =>
      subst ht; simp only [SymTy.substRegion, map_attach_eq_sr, List.map_map, Function.comp_def]; congr 1
      · refine List.map_congr_left fun e he => ?_; have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he; exact stateRelG_substTy_erase_substRegion f e
      · exact stateRelG_substTy_erase_substRegion f output
    | traitType tr _ => subst ht; simp [SymTy.substRegion, stateRelG_substTraitRef_erase_substRegion f tr]
  termination_by sizeOf t
end

mutual
  theorem stateRelG_erase_substGenerics_traitRef (regArgs : List RegionVar) (tyArgs : List SymTy) (trArgs : List SymTraitRef) (tr : SymTraitRef) :
      (tr.substGenerics regArgs tyArgs trArgs).substRegion (fun _ => .erased) =
        (tr.substRegion (fun _ => .erased)).substGenerics [] (tyArgs.map (SymTy.substRegion (fun _ => .erased))) (trArgs.map (SymTraitRef.substRegion (fun _ => .erased))) := by
    cases htr : tr with
    | clause cid => subst htr; simp only [SymTraitRef.substRegion, SymTraitRef.substGenerics]; rw [List.getElem?_map]; cases trArgs[cid]? <;> simp [SymTraitRef.substRegion]
    | selfId => simp [SymTraitRef.substRegion, SymTraitRef.substGenerics]
    | parentClause b _ | itemClause b _ _ => subst htr; simp [SymTraitRef.substRegion, SymTraitRef.substGenerics, stateRelG_erase_substGenerics_traitRef regArgs tyArgs trArgs b]
    | traitImpl id rs ts cs trs =>
      subst htr; simp only [SymTraitRef.substRegion, SymTraitRef.substGenerics, map_attach_eq_sr, List.map_map, Function.comp_def]; congr 1
      · refine List.map_congr_left fun t ht => ?_; have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht; exact stateRelG_erase_substGenerics_ty regArgs tyArgs trArgs t
      · refine List.map_congr_left fun r hr => ?_; have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr; exact stateRelG_erase_substGenerics_traitRef regArgs tyArgs trArgs r
    | builtinOrAuto tid assocTys =>
      subst htr; simp only [SymTraitRef.substRegion, SymTraitRef.substGenerics]; congr 1; simp only [map_attach_pair_sr, List.map_map]
      refine List.map_congr_left fun p hm => ?_
      have : sizeOf p.2 < 1 + tid + sizeOf assocTys := by
        have h1 : sizeOf p.2 < sizeOf p := by rw [← Prod.eta p]; simp_wf; omega
        have h2 := list_mem_sizeOf_lt hm; omega
      exact Prod.ext rfl (stateRelG_erase_substGenerics_ty regArgs tyArgs trArgs p.2)
  termination_by sizeOf tr

  theorem stateRelG_erase_substGenerics_ty (regArgs : List RegionVar) (tyArgs : List SymTy) (trArgs : List SymTraitRef) (t : SymTy) :
      (t.substGenerics regArgs tyArgs trArgs).substRegion (fun _ => .erased) =
        (t.substRegion (fun _ => .erased)).substGenerics [] (tyArgs.map (SymTy.substRegion (fun _ => .erased))) (trArgs.map (SymTraitRef.substRegion (fun _ => .erased))) := by
    cases ht : t with
    | scalar _ | never => simp [SymTy.substRegion, SymTy.substGenerics]
    | typeVar vid => subst ht; simp only [SymTy.substRegion, SymTy.substGenerics]; rw [List.getElem?_map]; cases tyArgs[vid]? <;> simp [SymTy.substRegion]
    | tuple elems =>
      subst ht; simp only [SymTy.substRegion, SymTy.substGenerics, map_attach_eq_sr, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; stateRelG_erase_substGenerics_ty regArgs tyArgs trArgs e
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ => subst ht; simp [SymTy.substRegion, SymTy.substGenerics, stateRelG_erase_substGenerics_ty regArgs tyArgs trArgs e]
    | ref _ inner _ => subst ht; simp [SymTy.substRegion, SymTy.substGenerics, stateRelG_erase_substGenerics_ty regArgs tyArgs trArgs inner]; rfl
    | adt id rs ts cs trs =>
      subst ht; simp only [SymTy.substRegion, SymTy.substGenerics, map_attach_eq_sr, List.map_map, Function.comp_def]; congr 1
      · refine List.map_congr_left fun e he => ?_; have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he; exact stateRelG_erase_substGenerics_ty regArgs tyArgs trArgs e
      · refine List.map_congr_left fun r hr => ?_; have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr; exact stateRelG_erase_substGenerics_traitRef regArgs tyArgs trArgs r
    | fnDef _ _ => subst ht; simp only [SymTy.substRegion, SymTy.substGenerics, List.map_map, Function.comp_def]; congr 1
    | fnPtr inputs output =>
      subst ht; simp only [SymTy.substRegion, SymTy.substGenerics, map_attach_eq_sr, List.map_map, Function.comp_def]; congr 1
      · refine List.map_congr_left fun e he => ?_; have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he; exact stateRelG_erase_substGenerics_ty regArgs tyArgs trArgs e
      · exact stateRelG_erase_substGenerics_ty regArgs tyArgs trArgs output
    | traitType tr _ => subst ht; simp [SymTy.substRegion, SymTy.substGenerics, stateRelG_erase_substGenerics_traitRef regArgs tyArgs trArgs tr]
  termination_by sizeOf t
end

theorem stateRelG_eraseAllRegions_substSymTy (gs : GenSubst) (ntc : Nat) (t : SymTy) :
    (gs.substSymTy ntc t).eraseAllRegions =
      t.eraseAllRegions.substGenerics []
        (gs.tyArgs.map SymTy.eraseAllRegions)
        ((gs.trArgs ntc).map (SymTraitRef.substRegion (fun _ => .erased))) := by
  unfold SymTy.eraseAllRegions GenSubst.substSymTy
  rw [stateRelG_erase_substGenerics_ty, stateRelG_substTy_erase_substRegion]

theorem stateRelG_eqUpToErased_substSymTy (gs : GenSubst) (ntc : Nat) {t₁ t₂ : SymTy}
    (h : t₁.substRegion (fun _ => .erased) = t₂.substRegion (fun _ => .erased)) :
    (gs.substSymTy ntc t₁).substRegion (fun _ => .erased) =
      (gs.substSymTy ntc t₂).substRegion (fun _ => .erased) := by
  change (gs.substSymTy ntc t₁).eraseAllRegions = (gs.substSymTy ntc t₂).eraseAllRegions
  rw [stateRelG_eraseAllRegions_substSymTy, stateRelG_eraseAllRegions_substSymTy]
  change (t₁.substRegion (fun _ => .erased)).substGenerics _ _ _ =
    (t₂.substRegion (fun _ => .erased)).substGenerics _ _ _
  rw [h]

/-! ### `ValidTyArgFlat`, `flatMut`, & `nestedMutShapeOk` Bridges -/

theorem stateRelG_flatMut_of_validTyArgFlat {krate : Crate} {opaqueAdts : List TypeDeclId}
    {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) : τ.flatMut = true := by
  induction hv with
  | plain _ hnb => exact SymTy.hasBorrows_false_imp_flatMut _ hnb
  | mutRef _ _ hnb => simp [SymTy.flatMut, hnb]
  | shrRef _ _ hnb => simpa [SymTy.flatMut] using SymTy.hasBorrows_false_imp_flatMut _ hnb
  | box _ ih => simpa [SymTy.flatMut] using ih
  | tuple _ ih => simp only [SymTy.flatMut, all_attach_eq_sr, List.all_eq_true]; exact ih
  | adt _ _ htrs _ _ _ ih_ts _ =>
    simp only [SymTy.flatMut, Bool.and_eq_true, all_attach_eq_sr, List.all_eq_true]
    exact ⟨ih_ts, fun tr htr => SymTraitRef.hasBorrows_false_imp_flatMut _ (htrs tr htr).2⟩

theorem stateRelG_nestedMutShapeOk_of_validTyArgFlat {krate : Crate}
    {opaqueAdts : List TypeDeclId} {τ : SymTy} (hv : ValidTyArgFlat krate opaqueAdts τ) :
    τ.nestedMutShapeOk = true :=
  SymTy.flatMut_imp_nestedMutShapeOk _ (stateRelG_flatMut_of_validTyArgFlat hv)

private def srRegGenClosed (nr : Nat) : RegionVar → Bool
  | .free id => id < nr
  | .bound 0 id => id < nr
  | .erased => true
  | _ => false

mutual
  def stateRelGSymTraitRefGenClosed (nr nt nc : Nat) : SymTraitRef → Bool
    | .clause cid => cid < nc
    | .selfId => true
    | .parentClause b _ | .itemClause b _ _ => stateRelGSymTraitRefGenClosed nr nt nc b
    | .traitImpl id rs ts cs trs =>
      rs.all (srRegGenClosed nr) &&
      (ts.attach.all fun ⟨t, ht⟩ => have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht; stateRelGSymTyGenClosed nr nt nc t) &&
      (trs.attach.all fun ⟨r, hr⟩ => have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr; stateRelGSymTraitRefGenClosed nr nt nc r)
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.all fun ⟨⟨_, t⟩, hm⟩ => have : sizeOf t < 1 + tid + sizeOf assocTys := by have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) hm; simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        stateRelGSymTyGenClosed nr nt nc t
  termination_by tr => sizeOf tr

  def stateRelGSymTyGenClosed (nr nt nc : Nat) : SymTy → Bool
    | .scalar _ | .never => true
    | .typeVar vid => vid < nt
    | .tuple elems => elems.attach.all fun ⟨e, he⟩ => have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he; stateRelGSymTyGenClosed nr nt nc e
    | .array e _ | .slice e | .box e | .rawPtr e _ | .pattern e _ => stateRelGSymTyGenClosed nr nt nc e
    | .ref ρ inner _ => srRegGenClosed nr ρ && stateRelGSymTyGenClosed nr nt nc inner
    | .adt id rs ts cs trs =>
      rs.all (srRegGenClosed nr) &&
      (ts.attach.all fun ⟨e, he⟩ => have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he; stateRelGSymTyGenClosed nr nt nc e) &&
      (trs.attach.all fun ⟨r, hr⟩ => have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr; stateRelGSymTraitRefGenClosed nr nt nc r)
    | .fnDef _ rs => rs.all (srRegGenClosed nr)
    | .fnPtr inputs output =>
      (inputs.attach.all fun ⟨e, he⟩ => have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he; stateRelGSymTyGenClosed nr nt nc e) && stateRelGSymTyGenClosed nr nt nc output
    | .traitType tr _ => stateRelGSymTraitRefGenClosed nr nt nc tr
  termination_by t => sizeOf t
end

private theorem srRegMap_eq (gs : GenSubst) (rs : List RegionVar) {r : RegionVar} (hr : srRegGenClosed rs.length r = true) :
    gs.substSymTy 0 ((SymTy.ref r .never .Mut).substGenerics rs [] []) = (SymTy.ref r .never .Mut).substGenerics (rs.map gs.mapRegionSingle) [] [] := by
  simp only [SymTy.substGenerics]; rw [stateRelG_substSymTy_ref, stateRelG_substSymTy_never, SymTy.ref.injEq]; refine ⟨?_, rfl, rfl⟩
  cases r with
  | free rid => have hlt : rid < rs.length := by simpa [srRegGenClosed] using hr
                exact Eq.trans (congrArg gs.mapRegionSingle (rfl : _ = (rs[rid]?).getD (.free rid))) (Eq.trans (by simp [hlt]) (rfl : ((rs.map gs.mapRegionSingle)[rid]?).getD (.free rid) = _))
  | bound d rid => cases d with
    | zero => have hlt : rid < rs.length := by simpa [srRegGenClosed] using hr
              exact Eq.trans (congrArg gs.mapRegionSingle (rfl : _ = (rs[rid]?).getD (.bound 0 rid))) (Eq.trans (by simp [hlt]) (rfl : ((rs.map gs.mapRegionSingle)[rid]?).getD (.bound 0 rid) = _))
    | succ _ => simp [srRegGenClosed] at hr
  | erased => exact Eq.trans (congrArg gs.mapRegionSingle (rfl : _ = RegionVar.erased)) (rfl : RegionVar.erased = _)
  | body _ => simp [srRegGenClosed] at hr

mutual
  theorem stateRelG_substSymTraitRef_substGenerics_closed (gs : GenSubst) (ntc : Nat) (rs : List RegionVar) (ts : List SymTy) (trs : List SymTraitRef)
      (tr : SymTraitRef) (hcl : stateRelGSymTraitRefGenClosed rs.length ts.length trs.length tr = true) :
      stateRelGSubstSymTraitRef gs ntc (tr.substGenerics rs ts trs) =
        tr.substGenerics (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) (trs.map (stateRelGSubstSymTraitRef gs ntc)) := by
    cases htr : tr with
    | clause cid => subst htr; simp only [stateRelGSymTraitRefGenClosed, decide_eq_true_eq] at hcl; simp [SymTraitRef.substGenerics, hcl]
    | selfId => simp [SymTraitRef.substGenerics]
    | parentClause b _ | itemClause b _ _ => subst htr; have ih := stateRelG_substSymTraitRef_substGenerics_closed gs ntc rs ts trs b (by simpa [stateRelGSymTraitRefGenClosed] using hcl); simp [SymTraitRef.substGenerics, ih]
    | traitImpl id rs₀ ts₀ cs₀ trs₀ =>
      subst htr; simp only [stateRelGSymTraitRefGenClosed, Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at hcl
      simp only [SymTraitRef.substGenerics, stateRelG_substSymTraitRef_traitImpl, map_attach_eq_sr, List.map_map, Function.comp_def]; congr 1
      · exact List.map_congr_left fun r hr => by simpa [SymTy.substGenerics, stateRelG_substSymTy_ref] using srRegMap_eq gs rs (hcl.1.1 r hr)
      · refine List.map_congr_left fun t ht => ?_; have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs₀ ts₀ cs₀ trs₀) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht; exact stateRelG_substSymTy_substGenerics_closed gs ntc rs ts trs t (hcl.1.2 ⟨t, ht⟩)
      · refine List.map_congr_left fun r hr => ?_; have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs₀ ts₀ cs₀ trs₀) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr; exact stateRelG_substSymTraitRef_substGenerics_closed gs ntc rs ts trs r (hcl.2 ⟨r, hr⟩)
    | builtinOrAuto tid assocTys =>
      subst htr; simp only [stateRelGSymTraitRefGenClosed, List.all_eq_true, List.mem_attach, true_implies] at hcl
      simp only [SymTraitRef.substGenerics, stateRelG_substSymTraitRef_builtinOrAuto]; congr 1; simp only [map_attach_pair_sr, List.map_map]
      refine List.map_congr_left fun p hm => ?_; have h1 : sizeOf p.2 < sizeOf p := by rw [← Prod.eta p]; simp_wf; omega
      have h2 : sizeOf p < sizeOf assocTys := list_mem_sizeOf_lt hm; have : sizeOf p.2 < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) := by simp_wf; omega
      exact Prod.ext rfl (stateRelG_substSymTy_substGenerics_closed gs ntc rs ts trs p.2 (hcl ⟨p, hm⟩))
  termination_by sizeOf tr

  theorem stateRelG_substSymTy_substGenerics_closed (gs : GenSubst) (ntc : Nat) (rs : List RegionVar) (ts : List SymTy) (trs : List SymTraitRef)
      (t : SymTy) (hcl : stateRelGSymTyGenClosed rs.length ts.length trs.length t = true) :
      gs.substSymTy ntc (t.substGenerics rs ts trs) =
        t.substGenerics (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) (trs.map (stateRelGSubstSymTraitRef gs ntc)) := by
    cases ht : t with
    | scalar _ | never => simp [SymTy.substGenerics]
    | typeVar vid => subst ht; simp only [stateRelGSymTyGenClosed, decide_eq_true_eq] at hcl; simp [SymTy.substGenerics, hcl]
    | tuple elems =>
      subst ht; simp only [stateRelGSymTyGenClosed, List.all_eq_true, List.mem_attach, true_implies] at hcl
      simp only [SymTy.substGenerics, stateRelG_substSymTy_tuple, map_attach_eq_sr, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun e he => have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he; stateRelG_substSymTy_substGenerics_closed gs ntc rs ts trs e (hcl ⟨e, he⟩)
    | array e _ | slice e | box e | rawPtr e _ | pattern e _ =>
      subst ht; have ih := stateRelG_substSymTy_substGenerics_closed gs ntc rs ts trs e (by simpa [stateRelGSymTyGenClosed] using hcl); simp [SymTy.substGenerics, ih]
    | ref ρ inner k =>
      subst ht; simp only [stateRelGSymTyGenClosed, Bool.and_eq_true] at hcl; have ih := stateRelG_substSymTy_substGenerics_closed gs ntc rs ts trs inner hcl.2
      simp only [SymTy.substGenerics, stateRelG_substSymTy_ref, ih]; congr 1; simpa [SymTy.substGenerics, stateRelG_substSymTy_ref] using srRegMap_eq gs rs hcl.1
    | adt id rs₀ ts₀ cs₀ trs₀ =>
      subst ht; simp only [stateRelGSymTyGenClosed, Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at hcl
      simp only [SymTy.substGenerics, stateRelG_substSymTy_adt, map_attach_eq_sr, List.map_map, Function.comp_def]; congr 1
      · exact List.map_congr_left fun r hr => by simpa [SymTy.substGenerics, stateRelG_substSymTy_ref] using srRegMap_eq gs rs (hcl.1.1 r hr)
      · refine List.map_congr_left fun e he => ?_; have : sizeOf e < sizeOf (SymTy.adt id rs₀ ts₀ cs₀ trs₀) := SymTy.mem_adt_types_sizeOf_lt he; exact stateRelG_substSymTy_substGenerics_closed gs ntc rs ts trs e (hcl.1.2 ⟨e, he⟩)
      · refine List.map_congr_left fun r hr => ?_; have : sizeOf r < sizeOf (SymTy.adt id rs₀ ts₀ cs₀ trs₀) := SymTy.mem_adt_traitRefs_sizeOf_lt hr; exact stateRelG_substSymTraitRef_substGenerics_closed gs ntc rs ts trs r (hcl.2 ⟨r, hr⟩)
    | fnDef fp rs₀ =>
      subst ht; simp only [stateRelGSymTyGenClosed, List.all_eq_true] at hcl; simp only [SymTy.substGenerics, stateRelG_substSymTy_fnDef, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun r hr => by simpa [SymTy.substGenerics, stateRelG_substSymTy_ref] using srRegMap_eq gs rs (hcl r hr)
    | fnPtr inputs output =>
      subst ht; simp only [stateRelGSymTyGenClosed, Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies] at hcl
      simp only [SymTy.substGenerics, stateRelG_substSymTy_fnPtr, map_attach_eq_sr, List.map_map, Function.comp_def]; congr 1
      · exact List.map_congr_left fun e he => have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he; stateRelG_substSymTy_substGenerics_closed gs ntc rs ts trs e (hcl.1 ⟨e, he⟩)
      · exact stateRelG_substSymTy_substGenerics_closed gs ntc rs ts trs output hcl.2
    | traitType tr aid =>
      subst ht; have ih := stateRelG_substSymTraitRef_substGenerics_closed gs ntc rs ts trs tr (by simpa [stateRelGSymTyGenClosed] using hcl); simp [SymTy.substGenerics, ih]
  termination_by sizeOf t
end

/-- Closedness of all struct/enum field types in `krate` w.r.t. `TypeDecl.generics` arities. -/
def StateRelCrateAdtsClosed (krate : Crate) : Prop :=
  ∀ (tyId : TypeDeclId) (td : TypeDecl) (cs : List Int),
    (krate.typeDecls[tyId]?).join = some td →
    cs.length = td.generics.numConsts →
    let substC := fun ty =>
      if cs.isEmpty then ty
      else substLLBCTy
        { types := []
          constGenerics := cs.map (fun n =>
            { kind := .Integer { ty := .Unsigned .Usize, value := n }
              ty := .Scalar (.Integer (.Unsigned .Usize)) })
          traitRefs := [], regions := [] } ty
    match td.kind with
    | .Struct fields =>
      ∀ rawTys, SymTy.ofLLBCTyList? krate 16 (fields.map (substC ∘ FieldDecl.ty)) 0 = some rawTys →
      ∀ raw ∈ rawTys, stateRelGSymTyGenClosed td.generics.numRegions td.generics.numTypes td.generics.numTraitClauses raw = true
    | .Enum variants =>
      ∀ vd ∈ variants, ∀ rawTys,
        SymTy.ofLLBCTyList? krate 16 (vd.fields.map (substC ∘ FieldDecl.ty)) 0 = some rawTys →
      ∀ raw ∈ rawTys, stateRelGSymTyGenClosed td.generics.numRegions td.generics.numTypes td.generics.numTraitClauses raw = true
    | _ => True

end StateRelGenHelpers

/-! ## Section 1: `valMatchesErasedTy`, `ToAbs`, & `MergeAbs` Under `GenSubst` -/

section ValMatchesToAbsMergeAbs

/-- Whether `τ` is a `.pattern _ _` refinement type. -/
def stateRelGIsPatternTy : SymTy → Bool
  | .pattern _ _ => true
  | _ => false

private theorem eqErasedRegionsB_substSymTy_aux (gs : GenSubst) (ntc : Nat) {t₁ t₂ : SymTy}
    (h : (t₁.substRegion (fun _ => .erased) == t₂.substRegion (fun _ => .erased)) = true) :
    ((gs.substSymTy ntc t₁).substRegion (fun _ => .erased) ==
      (gs.substSymTy ntc t₂).substRegion (fun _ => .erased)) = true := by
  rw [beq_iff_eq] at h ⊢; exact stateRelG_eqUpToErased_substSymTy gs ntc h

private theorem eq_of_eqErasedRegionsB_sr {t₁ t₂ : SymTy}
    (h : (t₁.substRegion (fun _ => .erased) == t₂.substRegion (fun _ => .erased)) = true) :
    t₁.substRegion (fun _ => .erased) = t₂.substRegion (fun _ => .erased) := beq_iff_eq.mp h

private theorem stateRelG_mkSym_isErasedTyLeaf (σ : SymId) (τ : SymTy) :
    (SymVal.mkSym σ τ).isErasedTyLeaf = true := by dsimp only [SymVal.mkSym]; split <;> rfl

private theorem stateRelG_mkSym_ty? (σ : SymId) (τ : SymTy) :
    (SymVal.mkSym σ τ).ty? = some τ := by dsimp only [SymVal.mkSym, SymVal.ty?]; split <;> simp [SymVal.ty?]

private theorem valMatchesErasedTy_sym_self (krate : Crate) (opaqueAdts : List TypeDeclId)
    (σ : SymId) (τ : SymTy) (fuel : Nat) :
    valMatchesErasedTy krate opaqueAdts (SymVal.mkSym σ τ) τ (fuel + 1) = true :=
  valMatchesErasedTy_of_ty?_eq (stateRelG_mkSym_isErasedTyLeaf _ _) (stateRelG_mkSym_ty? _ _) rfl

private theorem valMatchesErasedTy_bot_self (krate : Crate) (opaqueAdts : List TypeDeclId)
    (τ : SymTy) (fuel : Nat) : valMatchesErasedTy krate opaqueAdts (.bot τ) τ (fuel + 1) = true :=
  valMatchesErasedTy_of_ty?_eq rfl (by simp [SymVal.ty?]) rfl

private theorem valMatchesErasedTy_loanMut_self (krate : Crate) (opaqueAdts : List TypeDeclId)
    (ℓ : LLBC.Loan) (τ : SymTy) (fuel : Nat) : valMatchesErasedTy krate opaqueAdts (.loanMut ℓ τ) τ (fuel + 1) = true :=
  valMatchesErasedTy_of_ty?_eq rfl (by simp [SymVal.ty?]) rfl

private theorem valMatchesErasedTy_ignored_self (krate : Crate) (opaqueAdts : List TypeDeclId)
    (τ : SymTy) (fuel : Nat) : valMatchesErasedTy krate opaqueAdts (.ignored τ) τ (fuel + 1) = true :=
  valMatchesErasedTy_of_ty?_eq rfl (by simp [SymVal.ty?]) rfl

private theorem stateRelG_valMatches_genLeaf_subst {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) :
    ∀ (fuel : Nat) (v : SymVal) (ty : SymTy),
      ((∃ t, v = .bot t) ∨ (∃ ℓ t, v = .loanMut ℓ t) ∨ (∃ t, v = .ignored t) ∨
        (∃ σ t, v = .sym σ t) ∨ (∃ σ t, v = .symB σ t)) →
      valMatchesErasedTy krate opaqueAdts v ty (fuel + 1) = true →
      valMatchesErasedTy krate opaqueAdts (substGSymVal gs ntc v) (gs.substSymTy ntc ty) (fuel + 1) = true
  | fuel, v, .pattern base pat, hv, h => by
    dsimp only [valMatchesErasedTy] at h
    rcases (Bool.or_eq_true _ _).mp h with hdir | hrec
    · rcases hv with ⟨t, rfl⟩ | ⟨ℓ, t, rfl⟩ | ⟨t, rfl⟩ | ⟨σ, t, rfl⟩ | ⟨σ, t, rfl⟩
      · rw [substGSymVal_bot]; exact valMatchesErasedTy_of_ty?_eq rfl (by simp [SymVal.ty?]) (stateRelG_eqUpToErased_substSymTy gs ntc (beq_iff_eq.mp hdir))
      · rw [substGSymVal_loanMut]; exact valMatchesErasedTy_of_ty?_eq rfl (by simp [SymVal.ty?]) (stateRelG_eqUpToErased_substSymTy gs ntc (beq_iff_eq.mp hdir))
      · rw [substGSymVal_ignored]; exact valMatchesErasedTy_of_ty?_eq rfl (by simp [SymVal.ty?]) (stateRelG_eqUpToErased_substSymTy gs ntc (beq_iff_eq.mp hdir))
      · rw [substGSymVal_sym]; exact valMatchesErasedTy_of_ty?_eq (stateRelG_mkSym_isErasedTyLeaf _ _) (stateRelG_mkSym_ty? _ _) (stateRelG_eqUpToErased_substSymTy gs ntc (beq_iff_eq.mp hdir))
      · rw [substGSymVal_symB]; exact valMatchesErasedTy_of_ty?_eq (stateRelG_mkSym_isErasedTyLeaf _ _) (stateRelG_mkSym_ty? _ _) (stateRelG_eqUpToErased_substSymTy gs ntc (beq_iff_eq.mp hdir))
    · cases fuel with
      | zero => simp [valMatchesErasedTy] at hrec
      | succ fuel' => rw [stateRelG_substSymTy_pattern]; dsimp only [valMatchesErasedTy]; exact (Bool.or_eq_true _ _).mpr (Or.inr (stateRelG_valMatches_genLeaf_subst gs ntc fuel' v base hv hrec))
  | _, v, .scalar _, hv, h | _, v, .tuple _, hv, h | _, v, .array _ _, hv, h | _, v, .slice _, hv, h | _, v, .adt _ _ _ _ _, hv, h
  | _, v, .box _, hv, h | _, v, .ref _ _ _, hv, h | _, v, .rawPtr _ _, hv, h | _, v, .fnDef _ _, hv, h | _, v, .fnPtr _ _, hv, h
  | _, v, .typeVar _, hv, h | _, v, .traitType _ _, hv, h | _, v, .never, hv, h => by
    rcases hv with ⟨t, rfl⟩ | ⟨ℓ, t, rfl⟩ | ⟨t, rfl⟩ | ⟨σ, t, rfl⟩ | ⟨σ, t, rfl⟩
    · rw [substGSymVal_bot]; exact valMatchesErasedTy_of_ty?_eq rfl (by simp [SymVal.ty?]) (stateRelG_eqUpToErased_substSymTy gs ntc (beq_iff_eq.mp h))
    · rw [substGSymVal_loanMut]; exact valMatchesErasedTy_of_ty?_eq rfl (by simp [SymVal.ty?]) (stateRelG_eqUpToErased_substSymTy gs ntc (beq_iff_eq.mp h))
    · rw [substGSymVal_ignored]; exact valMatchesErasedTy_of_ty?_eq rfl (by simp [SymVal.ty?]) (stateRelG_eqUpToErased_substSymTy gs ntc (beq_iff_eq.mp h))
    · rw [substGSymVal_sym]; exact valMatchesErasedTy_of_ty?_eq (stateRelG_mkSym_isErasedTyLeaf _ _) (stateRelG_mkSym_ty? _ _) (stateRelG_eqUpToErased_substSymTy gs ntc (beq_iff_eq.mp h))
    · rw [substGSymVal_symB]; exact valMatchesErasedTy_of_ty?_eq (stateRelG_mkSym_isErasedTyLeaf _ _) (stateRelG_mkSym_ty? _ _) (stateRelG_eqUpToErased_substSymTy gs ntc (beq_iff_eq.mp h))

private theorem match_opt_symty_subst (x : Option (List SymTy)) (f g : List SymTy → Bool) :
    (match x with | none => false | some ys => f ys) = true →
    (∀ ys, x = some ys → f ys = true → g ys = true) →
    (match x with | none => false | some ys => g ys) = true := by
  intro hf hfg
  cases x with
  | none => simp at hf
  | some ys => exact hfg ys rfl hf

private theorem stateRelG_adt_rawTys_fields_eq (gs : GenSubst) (ntc : Nat)
    (rs : List RegionVar) (ts : List SymTy) (trs : List SymTraitRef)
    (nr nt nc : Nat) (h1 : rs.length = nr) (h2 : ts.length = nt) (h3 : trs.length = nc)
    (rawTys : List SymTy) (hcl : ∀ raw ∈ rawTys, stateRelGSymTyGenClosed nr nt nc raw = true) :
    rawTys.map (SymTy.substGenerics (rs.map gs.mapRegionSingle)
      (ts.map (gs.substSymTy ntc)) (trs.map (stateRelGSubstSymTraitRef gs ntc))) =
      (rawTys.map (SymTy.substGenerics rs ts trs)).map (gs.substSymTy ntc) := by
  rw [List.map_map]; refine List.map_congr_left fun raw hm => ?_
  have hr := hcl raw hm; rw [← h1, ← h2, ← h3] at hr
  exact (stateRelG_substSymTy_substGenerics_closed gs ntc rs ts trs raw hr).symm

/-- Preservation of `valMatchesErasedTy` under `substGSymVal` and `gs.substSymTy`:
    handles both borrow-free and borrow-bearing Mode-2 instantiations (including `.sym` → `.symB`
    upgrades and Charon `Struct`/`Enum` ADT field substitution under `StateRelCrateAdtsClosed`). -/
theorem valMatchesErasedTy_substGSymVal {krate : Crate} {opaqueAdts : List TypeDeclId}
    (hclosed : StateRelCrateAdtsClosed krate)
    {gs : GenSubst} (ntc : Nat)
    (hnoPat : ∀ vid < gs.numTypes, stateRelGIsPatternTy (gs.tySubst vid) = false) :
    ∀ (fuel : Nat) (v : SymVal) (ty : SymTy),
      valMatchesErasedTy krate opaqueAdts v ty fuel = true →
      valMatchesErasedTy krate opaqueAdts (substGSymVal gs ntc v) (gs.substSymTy ntc ty) fuel = true
  | 0, _, _, h => by simp [valMatchesErasedTy] at h
  | fuel' + 1, v, ty, h => by
    cases ty with
    | pattern base pat =>
      dsimp only [valMatchesErasedTy] at h
      rw [Bool.or_eq_true] at h
      rcases h with hdir | hrec
      · cases v with
        | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ =>
          exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ (.pattern base pat) (by simp) (by simpa [valMatchesErasedTy] using Or.inl hdir)
        | _ => cases hdir
      · rw [stateRelG_substSymTy_pattern]; dsimp only [valMatchesErasedTy]
        exact (Bool.or_eq_true _ _).mpr (Or.inr (valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' v base hrec))
    | typeVar vid =>
      by_cases hlt : vid < gs.numTypes
      · rw [stateRelG_substSymTy_typeVar]; simp only [hlt, ↓reduceIte]; have hnp : stateRelGIsPatternTy (gs.tySubst vid) = false := hnoPat vid hlt
        induction v using SymVal.ind generalizing fuel' with
        | bot t => have htv : t = .typeVar vid := by have heq := eq_of_eqErasedRegionsB_sr h; cases t <;> simp [SymTy.substRegion] at heq; subst heq; rfl
                   subst htv; rw [substGSymVal_bot, stateRelG_substSymTy_typeVar]; simp only [hlt, ↓reduceIte]; exact valMatchesErasedTy_bot_self krate opaqueAdts _ fuel'
        | loanMut ℓ t => have htv : t = .typeVar vid := by have heq := eq_of_eqErasedRegionsB_sr h; cases t <;> simp [SymTy.substRegion] at heq; subst heq; rfl
                         subst htv; rw [substGSymVal_loanMut, stateRelG_substSymTy_typeVar]; simp only [hlt, ↓reduceIte]; exact valMatchesErasedTy_loanMut_self krate opaqueAdts ℓ _ fuel'
        | sym σ t | symB σ t => have htv : t = .typeVar vid := by have heq := eq_of_eqErasedRegionsB_sr h; cases t <;> simp [SymTy.substRegion] at heq; subst heq; rfl
                                subst htv; simp only [substGSymVal_sym, substGSymVal_symB, stateRelG_substSymTy_typeVar, hlt, ↓reduceIte]; exact valMatchesErasedTy_sym_self krate opaqueAdts σ _ fuel'
        | ignored t => have htv : t = .typeVar vid := by have heq := eq_of_eqErasedRegionsB_sr h; cases t <;> simp [SymTy.substRegion] at heq; subst heq; rfl
                       subst htv; rw [substGSymVal_ignored, stateRelG_substSymTy_typeVar]; simp only [hlt, ↓reduceIte]; exact valMatchesErasedTy_ignored_self krate opaqueAdts _ fuel'
        | loanShr ℓ snap ih =>
          cases fuel' with | zero => simp [valMatchesErasedTy] at h | succ f'' =>
            have ihs := ih f'' h; rw [substGSymVal_loanShr]; cases hτ : gs.tySubst vid <;> simp only [hτ] at hnp ihs ⊢; all_goals try exact ihs
            cases hnp
        | _ => simp [valMatchesErasedTy] at h
      · cases v with
        | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ => exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
        | loanShr ℓ snap =>
          cases fuel' with | zero => simp [valMatchesErasedTy] at h | succ f'' =>
            have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat (f'' + 1) snap (.typeVar vid) h
            rw [stateRelG_substSymTy_typeVar] at ih ⊢; simp only [hlt, ↓reduceIte] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
        | _ => simp [valMatchesErasedTy] at h
    | scalar s =>
      cases v with
      | bool _ | int _ _ | char _ => rw [stateRelG_substSymTy_scalar]; simpa [valMatchesErasedTy] using h
      | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ => exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
      | loanShr ℓ snap => have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' snap (.scalar s) h; rw [stateRelG_substSymTy_scalar] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
      | _ => simp [valMatchesErasedTy] at h
    | fnDef fp' rs' =>
      cases v with
      | fnDef fp => rw [stateRelG_substSymTy_fnDef]; simpa [valMatchesErasedTy] using h
      | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ => exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
      | loanShr ℓ snap => have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' snap (.fnDef fp' rs') h; rw [stateRelG_substSymTy_fnDef] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
      | _ => simp [valMatchesErasedTy] at h
    | fnPtr inputs output =>
      cases v with
      | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ => exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
      | loanShr ℓ snap => have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' snap (.fnPtr inputs output) h; rw [stateRelG_substSymTy_fnPtr] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
      | _ => simp [valMatchesErasedTy] at h
    | tuple ts =>
      cases v with
      | tuple fs =>
        rw [stateRelG_substSymTy_tuple]; simp only [valMatchesErasedTy, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        simp only [substGSymVal_tuple, valMatchesErasedTy, Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true]
        refine ⟨h.1, fun ⟨f', t'⟩ hmem => ?_⟩; rw [List.zip_map] at hmem; obtain ⟨⟨f, t⟩, hm, rfl, rfl⟩ := List.mem_map.mp hmem
        exact valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' f t (h.2 (f, t) hm)
      | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ => exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
      | loanShr ℓ snap => have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' snap (.tuple ts) h; rw [stateRelG_substSymTy_tuple] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
      | _ => simp [valMatchesErasedTy] at h
    | array et' len =>
      cases v with
      | array et es =>
        rw [stateRelG_substSymTy_array]; simp only [valMatchesErasedTy, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
        simp only [substGSymVal_array, valMatchesErasedTy, Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true, List.mem_map]
        refine ⟨⟨h.1.1, eqErasedRegionsB_substSymTy_aux gs ntc h.1.2⟩, ?_⟩; rintro _ ⟨e, he, rfl⟩; exact valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' e et' (h.2 e he)
      | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ => exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
      | loanShr ℓ snap => have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' snap (.array et' len) h; rw [stateRelG_substSymTy_array] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
      | _ => simp [valMatchesErasedTy] at h
    | slice et' =>
      cases v with
      | slice et es =>
        rw [stateRelG_substSymTy_slice]; simp only [valMatchesErasedTy, Bool.and_eq_true, List.all_eq_true] at h
        simp only [substGSymVal_slice, valMatchesErasedTy, Bool.and_eq_true, List.all_eq_true, List.mem_map]
        refine ⟨eqErasedRegionsB_substSymTy_aux gs ntc h.1, ?_⟩; rintro _ ⟨e, he, rfl⟩; exact valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' e et' (h.2 e he)
      | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ => exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
      | loanShr ℓ snap => have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' snap (.slice et') h; rw [stateRelG_substSymTy_slice] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
      | _ => simp [valMatchesErasedTy] at h
    | box innerTy =>
      cases v with
      | box inner =>
        rw [stateRelG_substSymTy_box, substGSymVal_box]
        exact valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' inner innerTy h
      | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ =>
        exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
      | loanShr ℓ snap =>
        have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' snap (.box innerTy) h
        rw [stateRelG_substSymTy_box] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
      | _ => simp [valMatchesErasedTy] at h
    | rawPtr innerTy' rk =>
      cases v with
      | boxDerefPtr p innerTy =>
        rw [substGSymVal_boxDerefPtr, stateRelG_substSymTy_rawPtr]
        dsimp only [valMatchesErasedTy] at h ⊢
        exact beq_iff_eq.mpr (stateRelG_eqUpToErased_substSymTy gs ntc (beq_iff_eq.mp h))
      | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ =>
        exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
      | loanShr ℓ snap =>
        have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' snap (.rawPtr innerTy' rk) h
        rw [stateRelG_substSymTy_rawPtr] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
      | _ => simp [valMatchesErasedTy] at h
    | ref ρ innerTy rk =>
      cases v with
      | borrowShr ℓ t =>
        cases rk with
        | Mut => simp [valMatchesErasedTy] at h
        | Shared =>
          rw [substGSymVal_borrowShr, stateRelG_substSymTy_ref]
          exact @valMatchesErasedTy_of_ty?_eq krate opaqueAdts _
            (.ref .erased (gs.substSymTy ntc t) .Shared) _ fuel'
            rfl (by simp [SymVal.ty?])
            (by simp [SymTy.substRegion, stateRelG_eqUpToErased_substSymTy gs ntc (eq_of_eqErasedRegionsB_sr h)])
      | borrowFake t =>
        cases rk with
        | Mut => simp [valMatchesErasedTy] at h
        | Shared =>
          rw [substGSymVal_borrowFake, stateRelG_substSymTy_ref]
          exact @valMatchesErasedTy_of_ty?_eq krate opaqueAdts _
            (.ref .erased (gs.substSymTy ntc t) .Shared) _ fuel'
            rfl (by simp [SymVal.ty?])
            (by simp [SymTy.substRegion, stateRelG_eqUpToErased_substSymTy gs ntc (eq_of_eqErasedRegionsB_sr h)])
      | borrowRes ℓ t =>
        cases rk with
        | Shared => simp [valMatchesErasedTy] at h
        | Mut =>
          rw [substGSymVal_borrowRes, stateRelG_substSymTy_ref]
          exact @valMatchesErasedTy_of_ty?_eq krate opaqueAdts _
            (.ref .erased (gs.substSymTy ntc t) .Mut) _ fuel'
            rfl (by simp [SymVal.ty?])
            (by simp [SymTy.substRegion, stateRelG_eqUpToErased_substSymTy gs ntc (eq_of_eqErasedRegionsB_sr h)])
      | borrowMut ℓ inner =>
        cases rk with
        | Shared => simp [valMatchesErasedTy] at h
        | Mut =>
          rw [stateRelG_substSymTy_ref, substGSymVal_borrowMut]
          exact valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' inner innerTy h
      | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ =>
        exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
      | loanShr ℓ snap =>
        have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' snap (.ref ρ innerTy rk) h
        rw [stateRelG_substSymTy_ref] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
      | _ => simp [valMatchesErasedTy] at h
    | adt tyId' rs ts cs trs =>
      cases v with
      | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ =>
        exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
      | loanShr ℓ snap =>
        have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' snap (.adt tyId' rs ts cs trs) h
        rw [stateRelG_substSymTy_adt] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
      | tuple fs =>
        rw [stateRelG_substSymTy_adt]
        dsimp only [valMatchesErasedTy] at h
        rw [substGSymVal_tuple]; dsimp only [valMatchesErasedTy]
        split at h <;> try contradiction
        rename_i hnopId
        simp only [hnopId, Bool.false_eq_true, ↓reduceIte]
        cases htd : (krate.typeDecls[tyId']?).join with
        | none => simp [htd] at h
        | some td =>
          simp only [htd] at h ⊢
          split at h <;> try contradiction
          rename_i hnopTd
          simp only [hnopTd, Bool.false_eq_true, ↓reduceIte]
          split at h <;> try contradiction
          rename_i har
          have har' : ((rs.map gs.mapRegionSingle).length != td.generics.numRegions ||
              (ts.map (gs.substSymTy ntc)).length != td.generics.numTypes || cs.length != td.generics.numConsts ||
              (trs.map (stateRelGSubstSymTraitRef gs ntc)).length != td.generics.numTraitClauses) = false := by
            simpa [List.length_map] using har
          simp only [har', Bool.false_eq_true, ↓reduceIte]
          cases hk : td.kind <;> simp only [hk] at h ⊢ <;> try contradiction
          rename_i fields
          cases hraw : SymTy.ofLLBCTyList? krate 16 _ 0 <;> simp only [hraw] at h ⊢ <;> try contradiction
          rename_i rawTys
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at har
          have hcl := hclosed tyId' td cs htd har.1.2; simp only [hk] at hcl
          rw [stateRelG_adt_rawTys_fields_eq gs ntc rs ts trs _ _ _ har.1.1.1 har.1.1.2 har.2 rawTys (hcl rawTys hraw)]
          simp only [Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true]
          refine ⟨by simpa [List.length_map] using h.1, fun ⟨f', t'⟩ hmem => ?_⟩
          rw [List.zip_map] at hmem; obtain ⟨⟨f, t⟩, hm, rfl, rfl⟩ := List.mem_map.mp hmem
          exact valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' f t (h.2 (f, t) hm)
      | variant tyId vid disc fs =>
        rw [stateRelG_substSymTy_adt]
        dsimp only [valMatchesErasedTy] at h
        rw [substGSymVal_variant]; dsimp only [valMatchesErasedTy]
        split at h <;> try contradiction
        rename_i hcond; simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        cases htd : (krate.typeDecls[tyId]?).join with
        | none => simp [htd] at h
        | some td =>
          simp only [htd] at h ⊢
          split at h <;> try contradiction
          rename_i hnopTd; simp only [hnopTd, Bool.false_eq_true, ↓reduceIte]
          split at h <;> try contradiction
          rename_i har
          have har' : ((rs.map gs.mapRegionSingle).length != td.generics.numRegions ||
              (ts.map (gs.substSymTy ntc)).length != td.generics.numTypes || cs.length != td.generics.numConsts ||
              (trs.map (stateRelGSubstSymTraitRef gs ntc)).length != td.generics.numTraitClauses) = false := by
            simpa [List.length_map] using har
          simp only [har', Bool.false_eq_true, ↓reduceIte]
          cases hk : td.kind <;> simp only [hk] at h ⊢ <;> try contradiction
          rename_i variants
          cases hvar : variants[vid]? <;> simp only [hvar] at h ⊢ <;> try contradiction
          rename_i vd
          cases hdisc : (vd.discriminant.value == disc)
          · simp [hdisc] at h
          · simp only [hdisc, ↓reduceIte] at h ⊢
            refine match_opt_symty_subst _ _ _ h fun rawTys hraw h => ?_
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
            simp only [Bool.not_eq_true, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at har
            have hcl := hclosed tyId td cs htd har.1.2; simp only [hk] at hcl
            rw [stateRelG_adt_rawTys_fields_eq gs ntc rs ts trs _ _ _ har.1.1.1 har.1.1.2 har.2 rawTys
              (hcl vd (List.mem_of_getElem? hvar) rawTys hraw)]
            simp only [Bool.and_eq_true, beq_iff_eq, List.length_map, List.all_eq_true]
            refine ⟨by simpa [List.length_map] using h.1, fun ⟨f', t'⟩ hmem => ?_⟩
            rw [List.zip_map] at hmem; obtain ⟨⟨f, t⟩, hm, rfl, rfl⟩ := List.mem_map.mp hmem
            exact valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' f t (h.2 (f, t) hm)
      | _ => simp [valMatchesErasedTy] at h
    | traitType tr aid =>
      cases v with
      | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ =>
        exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
      | loanShr ℓ snap =>
        have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' snap (.traitType tr aid) h
        rw [stateRelG_substSymTy_traitType] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
      | _ => simp [valMatchesErasedTy] at h
    | never =>
      cases v with
      | bot _ | loanMut _ _ | ignored _ | sym _ _ | symB _ _ =>
        exact stateRelG_valMatches_genLeaf_subst gs ntc fuel' _ _ (by simp) h
      | loanShr ℓ snap =>
        have ih := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat fuel' snap .never h
        rw [stateRelG_substSymTy_never] at ih ⊢; rw [substGSymVal_loanShr]; exact ih
      | _ => simp [valMatchesErasedTy] at h

/-! ### `ToAbs` Lowering Under `substGSymVal` -/

private theorem stateRelG_mapRegionDedup_all_ne_erased {gs : GenSubst}
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased)
    (tyVarsOfReg : RegionVar → List TypeVarId) (rs : List RegionVar) :
    (mapRegionDedup gs tyVarsOfReg rs).all (· != .erased) = true := by
  simp only [List.all_eq_true, bne_iff_ne]
  intro ρ hρ heq; subst heq; exact erased_not_mem_mapRegionDedup hreg tyVarsOfReg rs hρ

@[simp] theorem stateRelG_hasResBorrow_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    (substGSymVal gs ntc v).hasResBorrow = v.hasResBorrow := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ => simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]; split <;> simp [SymVal.hasResBorrow]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymVal.hasResBorrow] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice, SymVal.hasResBorrow, any_attach_eq_sr, List.any_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; exact ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf) ▸ h⟩, fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf).trans h⟩⟩
  | _ => simp [SymVal.hasResBorrow]

private theorem toAbsList_of_forall_subst {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat}
    (fs : List SymVal)
    (hrec : ∀ f ∈ fs, ∀ nextId₀ : AbsId,
      ∃ As nextId₁,
        ToAbs krate opaqueAdts (substGSymVal gs ntc f) As ∧
        nextId₀ ≤ nextId₁ ∧
        (∀ id ∈ As.map RegionAbs.id, nextId₀ ≤ id ∧ id < nextId₁)) :
    ∀ nextId₀ : AbsId,
      ∃ As nextId₁,
        ToAbsList krate opaqueAdts (fs.map (substGSymVal gs ntc)) As ∧
        nextId₀ ≤ nextId₁ ∧
        (∀ id ∈ As.map RegionAbs.id, nextId₀ ≤ id ∧ id < nextId₁) := by
  induction fs with
  | nil =>
    intro nextId₀
    exact ⟨[], nextId₀, .nil, Nat.le_refl _, by simp⟩
  | cons f rest ih =>
    intro nextId₀
    obtain ⟨As₁, next₁, hto₁, hle₁, hrng₁⟩ := hrec f (.head _) nextId₀
    obtain ⟨As₂, next₂, hto₂, hle₂, hrng₂⟩ := ih (fun x hx => hrec x (.tail _ hx)) next₁
    refine ⟨As₁ ++ As₂, next₂, .cons hto₁ hto₂ ?_, Nat.le_trans hle₁ hle₂, ?_⟩
    · intro id hid hm₂
      exact Nat.not_lt_of_ge (hrng₂ id hm₂).1 (hrng₁ id hid).2
    · intro id hid
      rw [List.map_append, List.mem_append] at hid
      rcases hid with h1 | h2
      · exact ⟨(hrng₁ id h1).1, Nat.lt_of_lt_of_le (hrng₁ id h1).2 hle₂⟩
      · exact ⟨Nat.le_trans hle₁ (hrng₂ id h2).1, (hrng₂ id h2).2⟩

private theorem stateRelG_mapRegionSingle_ne_erased {gs : GenSubst}
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased)
    {r : RegionVar} (hr : r ≠ .erased) : gs.mapRegionSingle r ≠ .erased := by
  cases r with
  | erased => exact absurd rfl hr
  | free rid =>
    simp only [GenSubst.mapRegionSingle]; split
    · exact hreg rid ‹_›
    · simp
  | bound d rid =>
    cases d with
    | zero =>
      simp only [GenSubst.mapRegionSingle]; split
      · exact hreg rid ‹_›
      · simp
    | succ _ => simp [GenSubst.mapRegionSingle]
  | body _ => simp [GenSubst.mapRegionSingle]

private theorem stateRelG_mapRegionSingle_eq_substRegArg (gs : GenSubst) (r : RegionVar) :
    gs.mapRegionSingle r =
      (match gs.substBodyRegion r with
       | .free id => gs.regArgs[id]?.getD (.free id)
       | .bound 0 id => gs.regArgs[id]?.getD (.bound 0 id)
       | r' => r') := by
  have h := stateRelG_mapRegionSingle_eq gs r
  rw [GenSubst.substSymTy, SymTy.substRegion.eq_def, SymTy.substGenerics.eq_def] at h
  exact (SymTy.ref.inj h).1.symm

mutual
  private theorem stateRelG_mem_allRegions_substTraitRef (gs : GenSubst) (ntc : Nat) :
      ∀ (tr : SymTraitRef) {r : RegionVar}, r ∈ tr.allRegions →
        gs.mapRegionSingle r ∈ (stateRelGSubstSymTraitRef gs ntc tr).allRegions
    | .clause _, _, hr => by simp [SymTraitRef.allRegions] at hr
    | .selfId, _, hr => by simp [SymTraitRef.allRegions] at hr
    | .parentClause b _, r, hr => by
      simp only [SymTraitRef.allRegions] at hr
      simpa [SymTraitRef.allRegions] using stateRelG_mem_allRegions_substTraitRef gs ntc b hr
    | .itemClause b _ _, r, hr => by
      simp only [SymTraitRef.allRegions] at hr
      simpa [SymTraitRef.allRegions] using stateRelG_mem_allRegions_substTraitRef gs ntc b hr
    | .traitImpl id rs ts cs trs, r, hr => by
      simp only [SymTraitRef.allRegions, List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
      rw [stateRelG_substSymTraitRef_traitImpl, SymTraitRef.allRegions]
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
      rcases hr with (hr0 | ⟨t, ht, hrt⟩) | ⟨tr, htr, hrtr⟩
      · exact Or.inl (Or.inl ⟨r, hr0, rfl⟩)
      · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact Or.inl (Or.inr ⟨gs.substSymTy ntc t, ⟨t, ht, rfl⟩, stateRelG_mem_allRegions_substSymTy gs ntc t hrt⟩)
      · have : sizeOf tr < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt htr
        exact Or.inr ⟨stateRelGSubstSymTraitRef gs ntc tr, ⟨tr, htr, rfl⟩, stateRelG_mem_allRegions_substTraitRef gs ntc tr hrtr⟩
    | .builtinOrAuto tid assocTys, r, hr => by
      simp only [SymTraitRef.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
      obtain ⟨⟨a, t⟩, hm, hrt⟩ := hr
      have : sizeOf t < 1 + tid + sizeOf assocTys := by
        have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) hm
        simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
      rw [stateRelG_substSymTraitRef_builtinOrAuto, SymTraitRef.allRegions]
      simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map]
      exact ⟨(a, gs.substSymTy ntc t), ⟨(a, t), hm, rfl⟩, stateRelG_mem_allRegions_substSymTy gs ntc t hrt⟩
  termination_by tr => sizeOf tr

  private theorem stateRelG_mem_allRegions_substSymTy (gs : GenSubst) (ntc : Nat) :
      ∀ (t : SymTy) {r : RegionVar}, r ∈ t.allRegions →
        gs.mapRegionSingle r ∈ (gs.substSymTy ntc t).allRegions
    | .scalar _, _, hr | .typeVar _, _, hr | .never, _, hr => by simp [SymTy.allRegions] at hr
    | .tuple elems, r, hr => by
      simp only [SymTy.allRegions, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
      obtain ⟨e, he, hre⟩ := hr
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      rw [stateRelG_substSymTy_tuple, SymTy.allRegions]
      simp only [List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map]
      exact ⟨gs.substSymTy ntc e, ⟨e, he, rfl⟩, stateRelG_mem_allRegions_substSymTy gs ntc e hre⟩
    | .array e len, r, hr => by
      simp only [SymTy.allRegions] at hr
      rw [stateRelG_substSymTy_array, SymTy.allRegions]
      exact stateRelG_mem_allRegions_substSymTy gs ntc e hr
    | .slice e, r, hr => by
      simp only [SymTy.allRegions] at hr
      rw [stateRelG_substSymTy_slice, SymTy.allRegions]
      exact stateRelG_mem_allRegions_substSymTy gs ntc e hr
    | .box e, r, hr => by
      simp only [SymTy.allRegions] at hr
      rw [stateRelG_substSymTy_box, SymTy.allRegions]
      exact stateRelG_mem_allRegions_substSymTy gs ntc e hr
    | .rawPtr e k, r, hr => by
      simp only [SymTy.allRegions] at hr
      rw [stateRelG_substSymTy_rawPtr, SymTy.allRegions]
      exact stateRelG_mem_allRegions_substSymTy gs ntc e hr
    | .pattern e p, r, hr => by
      simp only [SymTy.allRegions] at hr
      rw [stateRelG_substSymTy_pattern, SymTy.allRegions]
      exact stateRelG_mem_allRegions_substSymTy gs ntc e hr
    | .ref ρ inner k, r, hr => by
      simp only [SymTy.allRegions, List.mem_cons] at hr
      rw [stateRelG_substSymTy_ref, SymTy.allRegions, List.mem_cons]
      exact hr.imp (fun heq => by subst heq; rfl) (fun hri => stateRelG_mem_allRegions_substSymTy gs ntc inner hri)
    | .adt id rs ts cs trs, r, hr => by
      simp only [SymTy.allRegions, List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
      rw [stateRelG_substSymTy_adt, SymTy.allRegions]
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists]
      rcases hr with (hr0 | ⟨e, he, hre⟩) | ⟨tr, htr, hrtr⟩
      · exact Or.inl (Or.inl ⟨r, hr0, rfl⟩)
      · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact Or.inl (Or.inr ⟨gs.substSymTy ntc e, ⟨e, he, rfl⟩, stateRelG_mem_allRegions_substSymTy gs ntc e hre⟩)
      · have : sizeOf tr < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt htr
        exact Or.inr ⟨stateRelGSubstSymTraitRef gs ntc tr, ⟨tr, htr, rfl⟩, stateRelG_mem_allRegions_substTraitRef gs ntc tr hrtr⟩
    | .fnDef fp rs, r, hr => by
      simp only [SymTy.allRegions] at hr
      rw [stateRelG_substSymTy_fnDef, SymTy.allRegions]
      exact List.mem_map.mpr ⟨r, hr, rfl⟩
    | .fnPtr inputs output, r, hr => by
      simp only [SymTy.allRegions, List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists] at hr
      rw [stateRelG_substSymTy_fnPtr, SymTy.allRegions]
      simp only [List.mem_append, List.mem_flatMap, List.mem_attach, true_and, Subtype.exists, List.mem_map]
      rcases hr with ⟨e, he, hre⟩ | hro
      · have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        exact Or.inl ⟨gs.substSymTy ntc e, ⟨e, he, rfl⟩, stateRelG_mem_allRegions_substSymTy gs ntc e hre⟩
      · exact Or.inr (stateRelG_mem_allRegions_substSymTy gs ntc output hro)
    | .traitType tr aid, r, hr => by
      simp only [SymTy.allRegions] at hr
      rw [stateRelG_substSymTy_traitType, SymTy.allRegions]
      exact stateRelG_mem_allRegions_substTraitRef gs ntc tr hr
  termination_by t => sizeOf t
end

private theorem stateRelG_projRegions_ne_nil {gs : GenSubst} (ntc : Nat)
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased)
    {τ : SymTy} (hproj : τ.projRegions ≠ []) :
    (gs.substSymTy ntc τ).projRegions ≠ [] := by
  obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hproj
  have hf := List.mem_filter.mp (List.mem_eraseDups.mp hr)
  have hne : r ≠ .erased := bne_iff_ne.mp hf.2
  have hm' := stateRelG_mem_allRegions_substSymTy gs ntc τ hf.1
  have hne' := stateRelG_mapRegionSingle_ne_erased hreg hne
  intro hnil
  have hm'' : gs.mapRegionSingle r ∈ (gs.substSymTy ntc τ).projRegions :=
    List.mem_eraseDups.mpr (List.mem_filter.mpr ⟨hm', bne_iff_ne.mpr hne'⟩)
  rw [hnil] at hm''; cases hm''

private theorem toAbs_substGSymVal_of_noLoansOrBorrows {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {regions : List RegionVar}
    (hnoEr : regions.all (· != .erased) = true) :
    ∀ (v : SymVal) (nextId₀ : AbsId),
      v.hasNoLoansOrBorrows = true →
      (∀ σ τ, (∃ C : SymValCtx, C.extract? v = some (.sym σ τ)) →
        (gs.substSymTy ntc τ).hasBorrows = true → (gs.substSymTy ntc τ).projRegions ≠ []) →
      ∃ As nextId₁, ToAbs krate opaqueAdts (substGSymVal gs ntc v) As ∧ nextId₀ ≤ nextId₁ ∧
        (∀ id ∈ As.map RegionAbs.id, nextId₀ ≤ id ∧ id < nextId₁) := by
  intro v; induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | ignored _ =>
    intro nextId₀ _ _; exact ⟨[], nextId₀, .empty (by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]), Nat.le_refl _, by simp⟩
  | sym σ τ =>
    intro nextId₀ _ hsymProj; rw [substGSymVal_sym]; dsimp only [SymVal.mkSym]; split
    · rename_i hbor
      exact ⟨[{ id := nextId₀, regions, entries := (gs.substSymTy ntc τ).projRegions.map (fun r => .projBorrows σ (gs.substSymTy ntc τ) [r]) }],
        nextId₀ + 1, .symB nextId₀ regions σ (gs.substSymTy ntc τ) hbor (hsymProj σ τ ⟨.hole, rfl⟩ hbor) hnoEr, Nat.le_succ _,
        fun id hid => by simp at hid; subst hid; exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
    · exact ⟨[], nextId₀, .empty (by simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows]), Nat.le_refl _, by simp⟩
  | borrowFake _ => intro _ hnlb _; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasBorrows] at hnlb
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ | borrowRes _ _ | symB _ _ =>
    intro _ hnlb _; simp [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] at hnlb
  | box inner ih =>
    intro nextId₀ hnlb hsymProj
    obtain ⟨As, nextId₁, hTA, hle, hrng⟩ := ih nextId₀
      (by simpa [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows] using hnlb)
      (fun σ τ ⟨C, hC⟩ => hsymProj σ τ ⟨.box C, by simpa [SymValCtx.extract?] using hC⟩)
    exact ⟨As, nextId₁, by rw [substGSymVal_box]; exact .box hTA, hle, hrng⟩
  | tuple fs ih =>
    intro nextId₀ hnlb hsymProj
    simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, any_attach_eq_sr,
      Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hnlb
    obtain ⟨As, nextId₁, hTAL, hle, hrng⟩ :=
      toAbsList_of_forall_subst (gs := gs) (ntc := ntc) fs (fun f hf nid =>
        ih f hf nid (by simp [SymVal.hasNoLoansOrBorrows, hnlb.1 f hf, hnlb.2 f hf])
          (fun σ τ ⟨C, hC⟩ => by
            obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
            exact hsymProj σ τ ⟨.tuple pre C post, by simpa [SymValCtx.extract?] using hC⟩)) nextId₀
    exact ⟨As, nextId₁, by rw [substGSymVal_tuple]; exact .container (Or.inl rfl) hTAL, hle, hrng⟩
  | variant tid vid disc fs ih =>
    intro nextId₀ hnlb hsymProj
    simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, any_attach_eq_sr,
      Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hnlb
    obtain ⟨As, nextId₁, hTAL, hle, hrng⟩ :=
      toAbsList_of_forall_subst (gs := gs) (ntc := ntc) fs (fun f hf nid =>
        ih f hf nid (by simp [SymVal.hasNoLoansOrBorrows, hnlb.1 f hf, hnlb.2 f hf])
          (fun σ τ ⟨C, hC⟩ => by
            obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
            exact hsymProj σ τ ⟨.variant tid vid disc pre C post, by simpa [SymValCtx.extract?] using hC⟩)) nextId₀
    exact ⟨As, nextId₁, by rw [substGSymVal_variant]; exact .container (Or.inr (Or.inl ⟨_, _, _, rfl⟩)) hTAL, hle, hrng⟩
  | array et fs ih =>
    intro nextId₀ hnlb hsymProj
    simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, any_attach_eq_sr,
      Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hnlb
    obtain ⟨As, nextId₁, hTAL, hle, hrng⟩ :=
      toAbsList_of_forall_subst (gs := gs) (ntc := ntc) fs (fun f hf nid =>
        ih f hf nid (by simp [SymVal.hasNoLoansOrBorrows, hnlb.1 f hf, hnlb.2 f hf])
          (fun σ τ ⟨C, hC⟩ => by
            obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
            exact hsymProj σ τ ⟨.array et pre C post, by simpa [SymValCtx.extract?] using hC⟩)) nextId₀
    exact ⟨As, nextId₁, by rw [substGSymVal_array]; exact .container (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))) hTAL, hle, hrng⟩
  | slice et fs ih =>
    intro nextId₀ hnlb hsymProj
    simp only [SymVal.hasNoLoansOrBorrows, SymVal.hasLoans, SymVal.hasBorrows, any_attach_eq_sr,
      Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hnlb
    obtain ⟨As, nextId₁, hTAL, hle, hrng⟩ :=
      toAbsList_of_forall_subst (gs := gs) (ntc := ntc) fs (fun f hf nid =>
        ih f hf nid (by simp [SymVal.hasNoLoansOrBorrows, hnlb.1 f hf, hnlb.2 f hf])
          (fun σ τ ⟨C, hC⟩ => by
            obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
            exact hsymProj σ τ ⟨.slice et pre C post, by simpa [SymValCtx.extract?] using hC⟩)) nextId₀
    exact ⟨As, nextId₁, by rw [substGSymVal_slice]; exact .container (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))) hTAL, hle, hrng⟩

/-- Any plain polymorphic value (`v.isPlain = true`, possibly containing `.sym σ (.typeVar vid)`
    leaves) lowers to a valid `ToAbs` decomposition on `substGSymVal gs ntc v` using fresh `AbsId`s
    `≥ nextId₀`, upgrading borrow-bearing instantiated `.sym` leaves via `ToAbs.symB`. -/
theorem toAbs_substGSymVal_of_isPlain {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {regions : List RegionVar}
    (hnoEr : regions.all (· != .erased) = true)
    (v : SymVal) (nextId₀ : AbsId) (hp : v.isPlain = true)
    (hsymProj : ∀ σ τ, (∃ C : SymValCtx, C.extract? v = some (.sym σ τ)) →
      (gs.substSymTy ntc τ).hasBorrows = true → (gs.substSymTy ntc τ).projRegions ≠ []) :
    ∃ As nextId₁,
      ToAbs krate opaqueAdts (substGSymVal gs ntc v) As ∧
      nextId₀ ≤ nextId₁ ∧
      (∀ id ∈ As.map RegionAbs.id, nextId₀ ≤ id ∧ id < nextId₁) :=
  toAbs_substGSymVal_of_noLoansOrBorrows hnoEr v nextId₀ (SymVal.isPlain_imp_hasNoLoansOrBorrows v hp) hsymProj

mutual
  /-- General `ToAbs` lowering theorem under `substGSymVal`: any polymorphic `ToAbs krate opaqueAdts v As`
      lowers to a valid `ToAbs krate opaqueAdts (substGSymVal gs ntc v) As'` (upgrading `.sym` leaves
      that become borrow-bearing to `ToAbs.symB`), keeping original `AbsId`s disjoint from any fresh
      `AbsId`s `≥ nextId₀` allocated above `As`. -/
  theorem toAbs_substGSymVal {krate : Crate} {opaqueAdts : List TypeDeclId}
      (hclosed : StateRelCrateAdtsClosed krate)
      {gs : GenSubst} (ntc : Nat)
      (hnoPat : ∀ vid < gs.numTypes, stateRelGIsPatternTy (gs.tySubst vid) = false)
      (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased)
      {regionsFresh : List RegionVar} (hnoErFresh : regionsFresh.all (· != .erased) = true)
      (tyVarsOfReg : RegionVar → List TypeVarId) :
      ∀ {v : SymVal} {As : List RegionAbs},
        ToAbs krate opaqueAdts v As →
        (∀ σ τ, (∃ C : SymValCtx, C.extract? v = some (.sym σ τ)) →
          (gs.substSymTy ntc τ).hasBorrows = true → (gs.substSymTy ntc τ).projRegions ≠ []) →
        ∀ nextId₀ : AbsId, (∀ a ∈ As.map RegionAbs.id, a < nextId₀) →
        ∃ As' nextId₁,
          ToAbs krate opaqueAdts (substGSymVal gs ntc v) As' ∧
          nextId₀ ≤ nextId₁ ∧
          (∀ id ∈ As'.map RegionAbs.id, id ∈ As.map RegionAbs.id ∨ (nextId₀ ≤ id ∧ id < nextId₁))
    | _, _, .empty hplain, hsymProj, nextId₀, _ => by
      obtain ⟨As', nextId₁, hTA, hle, hrng⟩ := toAbs_substGSymVal_of_noLoansOrBorrows (gs := gs) (ntc := ntc) hnoErFresh _ nextId₀ hplain hsymProj
      exact ⟨As', nextId₁, hTA, hle, fun id hid => Or.inr (hrng id hid)⟩
    | _, _, .borrowFake ty, _, nextId₀, _ => ⟨[], nextId₀, by rw [substGSymVal_borrowFake]; exact .borrowFake _, Nat.le_refl _, by simp⟩
    | _, _, .container hfs hinner, hsymProj, nextId₀, hbound => by
      rcases hfs with rfl | ⟨tid, vid, disc, rfl⟩ | ⟨ty, rfl⟩ | ⟨ty, rfl⟩
      · obtain ⟨As', nextId₁, hTAL, hle, hrng⟩ := toAbsList_substGSymVal hclosed ntc hnoPat hreg hnoErFresh tyVarsOfReg hinner
          (fun f hf σ τ ⟨C, hC⟩ => by
            obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
            exact hsymProj σ τ ⟨.tuple pre C post, by simpa [SymValCtx.extract?] using hC⟩)
          nextId₀ hbound
        exact ⟨As', nextId₁, by rw [substGSymVal_tuple]; exact .container (Or.inl rfl) hTAL, hle, hrng⟩
      · obtain ⟨As', nextId₁, hTAL, hle, hrng⟩ := toAbsList_substGSymVal hclosed ntc hnoPat hreg hnoErFresh tyVarsOfReg hinner
          (fun f hf σ τ ⟨C, hC⟩ => by
            obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
            exact hsymProj σ τ ⟨.variant tid vid disc pre C post, by simpa [SymValCtx.extract?] using hC⟩)
          nextId₀ hbound
        exact ⟨As', nextId₁, by rw [substGSymVal_variant]; exact .container (Or.inr (Or.inl ⟨tid, vid, disc, rfl⟩)) hTAL, hle, hrng⟩
      · obtain ⟨As', nextId₁, hTAL, hle, hrng⟩ := toAbsList_substGSymVal hclosed ntc hnoPat hreg hnoErFresh tyVarsOfReg hinner
          (fun f hf σ τ ⟨C, hC⟩ => by
            obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
            exact hsymProj σ τ ⟨.array ty pre C post, by simpa [SymValCtx.extract?] using hC⟩)
          nextId₀ hbound
        exact ⟨As', nextId₁, by rw [substGSymVal_array]; exact .container (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))) hTAL, hle, hrng⟩
      · obtain ⟨As', nextId₁, hTAL, hle, hrng⟩ := toAbsList_substGSymVal hclosed ntc hnoPat hreg hnoErFresh tyVarsOfReg hinner
          (fun f hf σ τ ⟨C, hC⟩ => by
            obtain ⟨pre, post, rfl⟩ := List.append_of_mem hf
            exact hsymProj σ τ ⟨.slice ty pre C post, by simpa [SymValCtx.extract?] using hC⟩)
          nextId₀ hbound
        exact ⟨As', nextId₁, by rw [substGSymVal_slice]; exact .container (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))) hTAL, hle, hrng⟩
    | _, _, .box hinner, hsymProj, nextId₀, hbound => by
      obtain ⟨As', nextId₁, hTA, hle, hrng⟩ := toAbs_substGSymVal hclosed ntc hnoPat hreg hnoErFresh tyVarsOfReg hinner
        (fun σ τ ⟨C, hC⟩ => hsymProj σ τ ⟨.box C, by simpa [SymValCtx.extract?] using hC⟩) nextId₀ hbound
      exact ⟨As', nextId₁, by rw [substGSymVal_box]; exact .box hTA, hle, hrng⟩
    | _, _, .sharedBorrow aid regs ℓ ty hnoEr, _, nextId₀, _ =>
      let A' : RegionAbs := { id := aid, regions := mapRegionDedup gs tyVarsOfReg regs, entries := [.borrowShr ℓ (gs.substSymTy ntc ty)] }
      ⟨[A'], nextId₀, by rw [substGSymVal_borrowShr]; exact .sharedBorrow aid _ ℓ _ (stateRelG_mapRegionDedup_all_ne_erased hreg tyVarsOfReg regs), Nat.le_refl _, fun id hid => Or.inl (by simp only [A', List.map_cons, List.map_nil, List.mem_singleton] at hid; simp [hid])⟩
    | _, _, .sharedLoan aid regs ℓ snap hnoEr hnoRes, _, nextId₀, _ =>
      let A' : RegionAbs := { id := aid, regions := mapRegionDedup gs tyVarsOfReg regs, entries := [.loanShr ℓ (substGSymVal gs ntc snap)] }
      ⟨[A'], nextId₀, by rw [substGSymVal_loanShr]; exact .sharedLoan aid _ ℓ _ (stateRelG_mapRegionDedup_all_ne_erased hreg tyVarsOfReg regs) (by rw [stateRelG_hasResBorrow_substGSymVal]; exact hnoRes), Nat.le_refl _, fun id hid => Or.inl (by simp only [A', List.map_cons, List.map_nil, List.mem_singleton] at hid; simp [hid])⟩
    | _, _, .mutLoan aid regs ℓ ty hnoEr, _, nextId₀, _ =>
      let A' : RegionAbs := { id := aid, regions := mapRegionDedup gs tyVarsOfReg regs, entries := [.loanMut ℓ (gs.substSymTy ntc ty)] }
      ⟨[A'], nextId₀, by rw [substGSymVal_loanMut]; exact .mutLoan aid _ ℓ _ (stateRelG_mapRegionDedup_all_ne_erased hreg tyVarsOfReg regs), Nat.le_refl _, fun id hid => Or.inl (by simp only [A', List.map_cons, List.map_nil, List.mem_singleton] at hid; simp [hid])⟩
    | _, _, .mutBorrow (ℓ := ℓ) (v := v) (As := As) aid regs ty hinner hnotMem hty hnoEr, hsymProj, nextId₀, hbound => by
      have haid_lt : aid < nextId₀ := hbound aid (by simp)
      obtain ⟨As', nextId₁, hTA, hle, hrng⟩ := toAbs_substGSymVal hclosed ntc hnoPat hreg hnoErFresh tyVarsOfReg hinner
        (fun σ τ ⟨C, hC⟩ => hsymProj σ τ ⟨.borrowMut ℓ C, by simpa [SymValCtx.extract?] using hC⟩)
        (max nextId₀ (listMaxNat (As.map RegionAbs.id) + 1))
        fun a ha => Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (le_listMaxNat ha)) (Nat.le_max_right _ _)
      have hnotMem' : aid ∉ As'.map RegionAbs.id := fun hm => (hrng aid hm).elim hnotMem fun ⟨hle0, _⟩ => absurd haid_lt (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_max_left _ _) hle0))
      let A' : RegionAbs := { id := aid, regions := mapRegionDedup gs tyVarsOfReg regs, entries := .borrowMut ℓ (.ignored (gs.substSymTy ntc ty)) :: As'.flatMap RegionAbs.entries }
      refine ⟨[A'], max nextId₀ nextId₁, ?_, Nat.le_max_left _ _, fun id hid => Or.inl (by simp only [A', List.map_cons, List.map_nil, List.mem_singleton] at hid; simp [hid])⟩
      rw [substGSymVal_borrowMut]; exact .mutBorrow aid _ _ hTA hnotMem' (valMatchesErasedTy_substGSymVal hclosed ntc hnoPat 32 v ty hty) (stateRelG_mapRegionDedup_all_ne_erased hreg tyVarsOfReg regs)
    | _, _, .symB aid regs σ ty hbor hproj hnoEr, _, nextId₀, _ => by
      have hbor' := gs.hasBorrows_substSymTy ntc hbor
      have hproj' := stateRelG_projRegions_ne_nil ntc hreg hproj
      let A' : RegionAbs := { id := aid, regions := mapRegionDedup gs tyVarsOfReg regs, entries := (gs.substSymTy ntc ty).projRegions.map (fun r => .projBorrows σ (gs.substSymTy ntc ty) [r]) }
      refine ⟨[A'], nextId₀, ?_, Nat.le_refl _, fun id hid => Or.inl (by simp only [A', List.map_cons, List.map_nil, List.mem_singleton] at hid; simp [hid])⟩
      rw [substGSymVal_symB, SymVal.mkSym]; simp only [hbor', ↓reduceIte]; exact .symB aid _ σ _ hbor' hproj' (stateRelG_mapRegionDedup_all_ne_erased hreg tyVarsOfReg regs)

  theorem toAbsList_substGSymVal {krate : Crate} {opaqueAdts : List TypeDeclId}
      (hclosed : StateRelCrateAdtsClosed krate)
      {gs : GenSubst} (ntc : Nat)
      (hnoPat : ∀ vid < gs.numTypes, stateRelGIsPatternTy (gs.tySubst vid) = false)
      (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased)
      {regionsFresh : List RegionVar} (hnoErFresh : regionsFresh.all (· != .erased) = true)
      (tyVarsOfReg : RegionVar → List TypeVarId) :
      ∀ {fs : List SymVal} {As : List RegionAbs},
        ToAbsList krate opaqueAdts fs As →
        (∀ f ∈ fs, ∀ σ τ, (∃ C : SymValCtx, C.extract? f = some (.sym σ τ)) →
          (gs.substSymTy ntc τ).hasBorrows = true → (gs.substSymTy ntc τ).projRegions ≠ []) →
        ∀ nextId₀ : AbsId, (∀ a ∈ As.map RegionAbs.id, a < nextId₀) →
        ∃ As' nextId₁,
          ToAbsList krate opaqueAdts (fs.map (substGSymVal gs ntc)) As' ∧
          nextId₀ ≤ nextId₁ ∧
          (∀ id ∈ As'.map RegionAbs.id, id ∈ As.map RegionAbs.id ∨ (nextId₀ ≤ id ∧ id < nextId₁))
    | _, _, .nil, _, nextId₀, _ => ⟨[], nextId₀, .nil, Nat.le_refl _, by simp⟩
    | _, _, .cons (As₁ := As₁) (As₂ := As₂) hd tl hdisj, hsymProj, nextId₀, hbound => by
      have hb₁ : ∀ a ∈ As₁.map RegionAbs.id, a < nextId₀ := fun a ha => hbound a (by simp [ha])
      have hb₂ : ∀ a ∈ As₂.map RegionAbs.id, a < nextId₀ := fun a ha => hbound a (by simp [ha])
      obtain ⟨As₁', nextId₁, hTA₁, hle₁, hrng₁⟩ := toAbs_substGSymVal hclosed ntc hnoPat hreg hnoErFresh tyVarsOfReg hd (hsymProj _ (.head _)) nextId₀ hb₁
      obtain ⟨As₂', nextId₂, hTA₂, hle₂, hrng₂⟩ := toAbsList_substGSymVal hclosed ntc hnoPat hreg hnoErFresh tyVarsOfReg tl (fun z hz => hsymProj z (.tail _ hz)) nextId₁ fun a ha => Nat.lt_of_lt_of_le (hb₂ a ha) hle₁
      refine ⟨As₁' ++ As₂', nextId₂, .cons hTA₁ hTA₂ ?_, Nat.le_trans hle₁ hle₂, ?_⟩
      · intro id hm₁ hm₂
        rcases hrng₁ id hm₁ with h1 | ⟨hle0, hlt1⟩ <;> rcases hrng₂ id hm₂ with h2 | ⟨hleTwo, _⟩
        · exact hdisj id h1 h2
        · exact Nat.not_lt_of_ge hleTwo (Nat.lt_of_lt_of_le (hb₁ id h1) hle₁)
        · exact absurd (hb₂ id h2) (Nat.not_lt_of_ge hle0)
        · exact Nat.not_lt_of_ge hleTwo hlt1
      · intro id hid; rw [List.map_append, List.mem_append] at hid
        rcases hid with h1 | h2
        · rcases hrng₁ id h1 with hAs₁ | ⟨ha, hb⟩; exact Or.inl (by simp [hAs₁]); exact Or.inr ⟨ha, Nat.lt_of_lt_of_le hb hle₂⟩
        · rcases hrng₂ id h2 with hAs₂ | ⟨ha, hb⟩; exact Or.inl (by simp [hAs₂]); exact Or.inr ⟨Nat.le_trans hle₁ ha, hb⟩
end

/-! ### `MergeAbs` & `projMaskMatch` Lowering Under `substGAbsProjDedup` / `substGRegionAbsDedup` -/

private theorem dedupRegionsAux_congr_seen {s₁ s₂ : List RegionVar} (hiff : ∀ r, r ∈ s₁ ↔ r ∈ s₂) :
    ∀ rs : List RegionVar, dedupRegionsAux s₁ rs = dedupRegionsAux s₂ rs
  | [] => rfl
  | r :: rs => by
    dsimp only [dedupRegionsAux]
    have hc : s₁.contains r = s₂.contains r := Bool.eq_iff_iff.mpr (by simp [List.contains_eq_mem, hiff r])
    rw [hc]; split; exact dedupRegionsAux_congr_seen hiff rs; exact congrArg (r :: ·) (dedupRegionsAux_congr_seen (fun x => by simp [hiff x]) rs)

private theorem dedupRegionsAux_append (seen xs ys : List RegionVar) :
    dedupRegionsAux seen (xs ++ ys) = dedupRegionsAux seen xs ++ dedupRegionsAux (seen ++ xs) ys := by
  induction xs generalizing seen with
  | nil => simp [dedupRegionsAux]
  | cons x xs ih =>
    simp only [List.cons_append, dedupRegionsAux]
    by_cases hc : seen.contains x = true
    · have hxm := List.contains_iff_mem.mp hc; simp only [hc, ↓reduceIte]; rw [ih seen]; congr 1
      exact dedupRegionsAux_congr_seen (fun r => by simp only [List.mem_append, List.mem_cons]; exact ⟨fun h => h.elim Or.inl (Or.inr ∘ Or.inr), fun h => h.elim Or.inl (fun h' => h'.elim (fun heq => Or.inl (heq ▸ hxm)) Or.inr)⟩) ys
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, List.cons_append]; rw [ih (x :: seen)]; congr 2
      exact dedupRegionsAux_congr_seen (fun r => by simp only [List.mem_append, List.mem_cons]; exact ⟨fun h => h.elim (fun h' => h'.elim (fun rfl => Or.inr (Or.inl rfl)) Or.inl) (Or.inr ∘ Or.inr), fun h => h.elim (Or.inl ∘ Or.inr) (fun h' => h'.elim (fun rfl => Or.inl (Or.inl rfl)) Or.inr)⟩) ys

private theorem dedupRegionsAux_eq_nil_of_subset {seen xs : List RegionVar} (hsub : ∀ r ∈ xs, r ∈ seen) : dedupRegionsAux seen xs = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro r hr; rw [mem_dedupRegionsAux_iff] at hr; exact hr.2 (hsub r hr.1)

private theorem eraseDupsBy_loop_eq_reverse_append (rs seen : List RegionVar) :
    List.eraseDupsBy.loop (· == ·) rs seen = seen.reverse ++ dedupRegionsAux seen rs := by
  induction rs generalizing seen with
  | nil => simp [List.eraseDupsBy.loop, dedupRegionsAux]
  | cons x xs ih =>
    dsimp only [List.eraseDupsBy.loop, dedupRegionsAux]
    have hbeq : (seen.any fun y => x == y) = seen.contains x := Bool.eq_iff_iff.mpr (by simp only [List.any_eq_true, beq_iff_eq, List.contains_iff_mem]; exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩)
    rw [hbeq]; by_cases hc : seen.contains x = true
    · simp only [hc, ↓reduceIte]; exact ih seen
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]; rw [ih (x :: seen), List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem dedupRegionsAux_dedupRegionsAux (s₁ s₂ : List RegionVar) (hsub : ∀ r ∈ s₂, r ∈ s₁) (ys : List RegionVar) :
    dedupRegionsAux s₁ (dedupRegionsAux s₂ ys) = dedupRegionsAux s₁ ys := by
  induction ys generalizing s₁ s₂ with
  | nil => rfl
  | cons y ys' ih =>
    dsimp only [dedupRegionsAux]; by_cases h2 : s₂.contains y = true
    · simp only [h2, List.contains_iff_mem.mpr (hsub y (List.contains_iff_mem.mp h2)), ↓reduceIte]; exact ih s₁ s₂ hsub
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte, dedupRegionsAux]; by_cases h1 : s₁.contains y = true
      · have hym := List.contains_iff_mem.mp h1; simp only [h1, ↓reduceIte]; exact ih s₁ (y :: s₂) (fun r hr => (List.mem_cons.mp hr).elim (· ▸ hym) (hsub r))
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and]; exact ih (y :: s₁) (y :: s₂) (fun r hr => (List.mem_cons.mp hr).elim (· ▸ .head _) (fun hm => .tail _ (hsub r hm)))

theorem stateRelG_dedupRegions_eq_eraseDups (rs : List RegionVar) : dedupRegions rs = rs.eraseDups := by
  change dedupRegionsAux [] rs = List.eraseDupsBy (· == ·) rs; dsimp only [List.eraseDupsBy]; simpa using (eraseDupsBy_loop_eq_reverse_append rs []).symm

theorem stateRelG_dedupRegions_append (xs ys : List RegionVar) : dedupRegions (xs ++ ys) = (dedupRegions xs ++ dedupRegions ys).eraseDups := by
  rw [← stateRelG_dedupRegions_eq_eraseDups]; have hId := dedupRegions_idem xs; unfold dedupRegions at hId ⊢
  rw [dedupRegionsAux_append, dedupRegionsAux_append, hId, dedupRegionsAux_dedupRegionsAux _ [] (fun _ h => by cases h) ys]
  congr 1; exact (dedupRegionsAux_congr_seen (fun r => by simp [mem_dedupRegionsAux_iff]) ys).symm

private theorem dedupRegionsAux_flatMap_dedup (f : RegionVar → List RegionVar) (seen s₀ xs : List RegionVar) (hsub : ∀ x ∈ s₀, ∀ r ∈ f x, r ∈ seen) :
    dedupRegionsAux seen ((dedupRegionsAux s₀ xs).flatMap f) = dedupRegionsAux seen (xs.flatMap f) := by
  induction xs generalizing seen s₀ with
  | nil => rfl
  | cons x xs' ih =>
    dsimp only [dedupRegionsAux]; by_cases hc : s₀.contains x = true
    · simp only [hc, ↓reduceIte, List.flatMap_cons]
      rw [dedupRegionsAux_append, dedupRegionsAux_eq_nil_of_subset (hsub x (List.contains_iff_mem.mp hc)), List.nil_append]
      rw [dedupRegionsAux_congr_seen (s₁ := seen ++ f x) (s₂ := seen) (fun r => by simp only [List.mem_append]; exact ⟨fun h => h.elim id (hsub x (List.contains_iff_mem.mp hc) r), Or.inl⟩)]
      exact ih seen s₀ hsub
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]; rw [dedupRegionsAux_append, dedupRegionsAux_append]; congr 1
      exact ih (seen ++ f x) (x :: s₀) fun y hy r hr => by rw [List.mem_append]; exact (List.mem_cons.mp hy).elim (· ▸ Or.inr hr) (fun hy' => Or.inl (hsub y hy' r hr))

theorem stateRelG_mapRegionDedup_eraseDups (gs : GenSubst) (tyVarsOfReg : RegionVar → List TypeVarId) (rs₁ rs₂ : List RegionVar) :
    mapRegionDedup gs tyVarsOfReg (rs₁ ++ rs₂).eraseDups = (mapRegionDedup gs tyVarsOfReg rs₁ ++ mapRegionDedup gs tyVarsOfReg rs₂).eraseDups := by
  rw [← stateRelG_dedupRegions_eq_eraseDups]; unfold mapRegionDedup mapRegionDedupCore
  rw [← stateRelG_dedupRegions_append, ← List.flatMap_append]; exact dedupRegionsAux_flatMap_dedup _ [] [] (rs₁ ++ rs₂) (fun _ h => by cases h)

theorem stateRelG_projPosMask_congr_mem {R₁ R₂ : List RegionVar}
    (hiff : ∀ ρ, ρ ∈ R₁ ↔ ρ ∈ R₂) :
    ∀ (τ : SymTy), τ.projPosMask R₁ = τ.projPosMask R₂
  | .ref ρ inner _ => by
    rw [SymTy.projPosMask, SymTy.projPosMask]
    have hc : R₁.contains ρ = R₂.contains ρ := by
      apply Bool.eq_iff_iff.mpr; simp [List.contains_eq_mem, hiff ρ]
    rw [hc, stateRelG_projPosMask_congr_mem hiff inner]
  | .tuple elems => by
    rw [SymTy.projPosMask, SymTy.projPosMask]
    rw [flatMap_attach_eq_sr, flatMap_attach_eq_sr]
    exact flatMap_eq_of_mem_sr fun e _ => stateRelG_projPosMask_congr_mem hiff e
  | .array e _ | .slice e | .box e | .pattern e _ => by
    rw [SymTy.projPosMask, SymTy.projPosMask]
    exact stateRelG_projPosMask_congr_mem hiff e
  | .adt id rs ts cs trs => by
    rw [SymTy.projPosMask, SymTy.projPosMask]
    congr 1
    · refine List.map_congr_left fun r _ => ?_
      apply Bool.eq_iff_iff.mpr; simp [List.contains_eq_mem, hiff r]
    · rw [flatMap_attach_eq_sr, flatMap_attach_eq_sr]
      exact flatMap_eq_of_mem_sr fun e _ => stateRelG_projPosMask_congr_mem hiff e
  | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .traitType _ _ | .never => by
    simp [SymTy.projPosMask]
termination_by τ => sizeOf τ

theorem stateRelG_projMaskMatch_substSymTy_same (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId)
    {τ : SymTy} {R₁ R₂ : List RegionVar}
    (hEq : (gs.substSymTy ntc τ).eqUpToRegions (gs.substSymTy ntc τ) = true)
    (hiff : ∀ r, r ∈ R₁ ↔ r ∈ R₂) :
    let τ' := gs.substSymTy ntc τ
    let R₁' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₁) τ'
    let R₂' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₂) τ'
    projMaskMatch τ' R₁' τ' R₂' = true := by
  intro τ' R₁' R₂'
  have hiff' : ∀ ρ, ρ ∈ R₁' ↔ ρ ∈ R₂' := fun ρ => by
    simp only [R₁', R₂', mem_restrictMaskToTy_iff, mem_mapRegionDedup_iff]
    exact ⟨fun ⟨⟨r, hr, hfan⟩, ha⟩ => ⟨⟨r, (hiff r).mp hr, hfan⟩, ha⟩,
           fun ⟨⟨r, hr, hfan⟩, ha⟩ => ⟨⟨r, (hiff r).mpr hr, hfan⟩, ha⟩⟩
  simp only [projMaskMatch, Bool.and_eq_true, List.all_eq_true,
    List.contains_iff_mem, beq_iff_eq]
  exact ⟨⟨⟨hEq, fun ρ hρ => (hiff' ρ).mp hρ⟩, fun ρ hρ => (hiff' ρ).mpr hρ⟩,
    stateRelG_projPosMask_congr_mem hiff' _⟩

private theorem mergeAbs_hmut_drop {gs : GenSubst} {ntc : Nat}
    {A : RegionAbs} {pre suf : List AbsProjEntry} {mid : AbsProjEntry}
    (hes : A.entries = pre ++ [mid] ++ suf)
    (hmut : ∀ ℓ v, .borrowMut ℓ v ∈ A.entries → v.hasNoLoansOrBorrows = true → (substGSymVal gs ntc v).hasNoLoansOrBorrows = true) :
    ∀ ℓ' v', .borrowMut ℓ' v' ∈ ({ A with entries := pre ++ suf } : RegionAbs).entries →
      v'.hasNoLoansOrBorrows = true → (substGSymVal gs ntc v').hasNoLoansOrBorrows = true :=
  fun ℓ' v' hm => hmut ℓ' v' (by rw [hes]; simp only [List.mem_append, List.mem_singleton] at hm ⊢; exact hm.elim (Or.inl ∘ Or.inl) Or.inr)

private theorem flatMap_split_single_sr {α β : Type} {xs pre suf : List α} {e : α} {e' : β}
    (f : α → List β) (h : xs = pre ++ [e] ++ suf) (hf : f e = [e']) :
    xs.flatMap f = pre.flatMap f ++ [e'] ++ suf.flatMap f := by
  subst h; simp [List.flatMap_append, hf]

private theorem mergeAbs_hproj_drop1 {gs : GenSubst} {ntc : Nat} {tyVarsOfReg : RegionVar → List TypeVarId}
    {A₁ A₂ : RegionAbs} {pre₁ suf₁ : List AbsProjEntry} {mid₁ : AbsProjEntry}
    (hes₁ : A₁.entries = pre₁ ++ [mid₁] ++ suf₁)
    (hproj : ∀ σ τ₁ R₁ τ₂ R₂, .projLoans σ τ₁ R₁ ∈ A₁.entries → .projBorrows σ τ₂ R₂ ∈ A₂.entries → projMaskMatch τ₁ R₁ τ₂ R₂ = true →
      let τ₁' := gs.substSymTy ntc τ₁; let τ₂' := gs.substSymTy ntc τ₂
      let R₁' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₁) τ₁'
      let R₂' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₂) τ₂'
      ((τ₁'.hasBorrows = false ∨ R₁'.isEmpty = true) ∧ (τ₂'.hasBorrows = false ∨ R₂'.isEmpty = true)) ∨
      (τ₁'.hasBorrows = true ∧ R₁'.isEmpty = false ∧ τ₂'.hasBorrows = true ∧ R₂'.isEmpty = false ∧ projMaskMatch τ₁' R₁' τ₂' R₂' = true)) :
    ∀ σ τ₁ R₁ τ₂ R₂, .projLoans σ τ₁ R₁ ∈ ({ A₁ with entries := pre₁ ++ suf₁ } : RegionAbs).entries →
      .projBorrows σ τ₂ R₂ ∈ A₂.entries → projMaskMatch τ₁ R₁ τ₂ R₂ = true →
      let τ₁' := gs.substSymTy ntc τ₁; let τ₂' := gs.substSymTy ntc τ₂
      let R₁' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₁) τ₁'
      let R₂' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₂) τ₂'
      ((τ₁'.hasBorrows = false ∨ R₁'.isEmpty = true) ∧ (τ₂'.hasBorrows = false ∨ R₂'.isEmpty = true)) ∨
      (τ₁'.hasBorrows = true ∧ R₁'.isEmpty = false ∧ τ₂'.hasBorrows = true ∧ R₂'.isEmpty = false ∧ projMaskMatch τ₁' R₁' τ₂' R₂' = true) :=
  fun σ τ₁ R₁ τ₂ R₂ h1 h2 => hproj σ τ₁ R₁ τ₂ R₂ (by rw [hes₁]; simp only [List.mem_append] at h1 ⊢; exact h1.elim (Or.inl ∘ Or.inl) Or.inr) h2

private theorem mergeAbs_hproj_drop2 {gs : GenSubst} {ntc : Nat} {tyVarsOfReg : RegionVar → List TypeVarId}
    {A₁ A₂ : RegionAbs} {pre₂ suf₂ : List AbsProjEntry} {mid₂ : AbsProjEntry}
    (hes₂ : A₂.entries = pre₂ ++ [mid₂] ++ suf₂)
    (hproj : ∀ σ τ₁ R₁ τ₂ R₂, .projLoans σ τ₁ R₁ ∈ A₁.entries → .projBorrows σ τ₂ R₂ ∈ A₂.entries → projMaskMatch τ₁ R₁ τ₂ R₂ = true →
      let τ₁' := gs.substSymTy ntc τ₁; let τ₂' := gs.substSymTy ntc τ₂
      let R₁' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₁) τ₁'
      let R₂' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₂) τ₂'
      ((τ₁'.hasBorrows = false ∨ R₁'.isEmpty = true) ∧ (τ₂'.hasBorrows = false ∨ R₂'.isEmpty = true)) ∨
      (τ₁'.hasBorrows = true ∧ R₁'.isEmpty = false ∧ τ₂'.hasBorrows = true ∧ R₂'.isEmpty = false ∧ projMaskMatch τ₁' R₁' τ₂' R₂' = true)) :
    ∀ σ τ₁ R₁ τ₂ R₂, .projLoans σ τ₁ R₁ ∈ A₁.entries →
      .projBorrows σ τ₂ R₂ ∈ ({ A₂ with entries := pre₂ ++ suf₂ } : RegionAbs).entries → projMaskMatch τ₁ R₁ τ₂ R₂ = true →
      let τ₁' := gs.substSymTy ntc τ₁; let τ₂' := gs.substSymTy ntc τ₂
      let R₁' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₁) τ₁'
      let R₂' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₂) τ₂'
      ((τ₁'.hasBorrows = false ∨ R₁'.isEmpty = true) ∧ (τ₂'.hasBorrows = false ∨ R₂'.isEmpty = true)) ∨
      (τ₁'.hasBorrows = true ∧ R₁'.isEmpty = false ∧ τ₂'.hasBorrows = true ∧ R₂'.isEmpty = false ∧ projMaskMatch τ₁' R₁' τ₂' R₂' = true) :=
  fun σ τ₁ R₁ τ₂ R₂ h1 h2 => hproj σ τ₁ R₁ τ₂ R₂ h1 (by rw [hes₂]; simp only [List.mem_append] at h2 ⊢; exact h2.elim (Or.inl ∘ Or.inl) Or.inr)

/-- Preservation of `MergeAbs` under `substGRegionAbsDedup`:
    handles `union`, `mutCancel` (whenever cancelled `.borrowMut` payloads remain
    borrow/loan-free, e.g. `.ignored ty`), `shrCancel` (unconditionally), and `projCancel`
    (both when instantiated types become borrow-free / empty-mask so both entries vanish to `[]`,
    and when borrow-bearing `τ₁', τ₂'` satisfy `projMaskMatch`). -/
theorem mergeAbs_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId)
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased) :
    ∀ {A₁ A₂ A_merged : RegionAbs},
      MergeAbs A₁ A₂ A_merged →
      (∀ ℓ v, .borrowMut ℓ v ∈ A₂.entries → v.hasNoLoansOrBorrows = true →
        (substGSymVal gs ntc v).hasNoLoansOrBorrows = true) →
      (∀ σ τ₁ R₁ τ₂ R₂,
        .projLoans σ τ₁ R₁ ∈ A₁.entries → .projBorrows σ τ₂ R₂ ∈ A₂.entries →
        projMaskMatch τ₁ R₁ τ₂ R₂ = true →
        let τ₁' := gs.substSymTy ntc τ₁; let τ₂' := gs.substSymTy ntc τ₂
        let R₁' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₁) τ₁'
        let R₂' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₂) τ₂'
        ((τ₁'.hasBorrows = false ∨ R₁'.isEmpty = true) ∧ (τ₂'.hasBorrows = false ∨ R₂'.isEmpty = true)) ∨
        (τ₁'.hasBorrows = true ∧ R₁'.isEmpty = false ∧ τ₂'.hasBorrows = true ∧ R₂'.isEmpty = false ∧
          projMaskMatch τ₁' R₁' τ₂' R₂' = true)) →
      MergeAbs (substGRegionAbsDedup gs ntc tyVarsOfReg A₁)
        (substGRegionAbsDedup gs ntc tyVarsOfReg A₂)
        (substGRegionAbsDedup gs ntc tyVarsOfReg A_merged)
  | A₁, A₂, _, .union _ _ newId hne hwaits _, _, _ => by
    dsimp only [substGRegionAbsDedup]
    have hm := MergeAbs.union
      { id := A₁.id, regions := mapRegionDedup gs tyVarsOfReg A₁.regions, parents := A₁.parents,
        entries := A₁.entries.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg), canEnd := A₁.canEnd }
      { id := A₂.id, regions := mapRegionDedup gs tyVarsOfReg A₂.regions, parents := A₂.parents,
        entries := A₂.entries.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg), canEnd := A₂.canEnd }
      newId hne hwaits ⟨stateRelG_mapRegionDedup_all_ne_erased hreg _ _, stateRelG_mapRegionDedup_all_ne_erased hreg _ _⟩
    dsimp only at hm; rw [stateRelG_mapRegionDedup_eraseDups gs tyVarsOfReg A₁.regions A₂.regions]
    simpa only [List.flatMap_append] using hm
  | A₁, A₂, A_merged, .mutCancel (ℓ := ℓ) (ty := ty) (v := v) (pre₁ := pre₁) (suf₁ := suf₁)
      (pre₂ := pre₂) (suf₂ := suf₂) hes₁ hes₂ hplain hsub, hmut, hproj => by
    have hv' := hmut ℓ v (by rw [hes₂]; simp) hplain
    have ih := mergeAbs_substGRegionAbsDedup gs ntc tyVarsOfReg hreg hsub (mergeAbs_hmut_drop hes₂ hmut)
      (mergeAbs_hproj_drop1 hes₁ (mergeAbs_hproj_drop2 hes₂ hproj))
    refine MergeAbs.mutCancel (ℓ := ℓ) (ty := gs.substSymTy ntc ty)
      (flatMap_split_single_sr (substGAbsProjDedup gs ntc tyVarsOfReg) hes₁ (by simp [substGAbsProjDedup, substGAbsProjDedup?]))
      (flatMap_split_single_sr (substGAbsProjDedup gs ntc tyVarsOfReg) hes₂ (by simp [substGAbsProjDedup, substGAbsProjDedup?]))
      hv' (by simpa [substGRegionAbsDedup, List.flatMap_append] using ih)
  | A₁, A₂, A_merged, .shrCancel (ℓ := ℓ) (snap := snap) (ty := ty)
      (pre₂ := pre₂) (suf₂ := suf₂) hloan hes₂ hsub, hmut, hproj => by
    have ih := mergeAbs_substGRegionAbsDedup gs ntc tyVarsOfReg hreg hsub (mergeAbs_hmut_drop hes₂ hmut)
      (mergeAbs_hproj_drop2 hes₂ hproj)
    have hloan' : .loanShr ℓ (substGSymVal gs ntc snap) ∈ (substGRegionAbsDedup gs ntc tyVarsOfReg A₁).entries := by
      simp only [substGRegionAbsDedup, List.mem_flatMap]
      exact ⟨.loanShr ℓ snap, hloan, by simp [substGAbsProjDedup, substGAbsProjDedup?]⟩
    refine MergeAbs.shrCancel (ty := gs.substSymTy ntc ty) hloan'
      (flatMap_split_single_sr (substGAbsProjDedup gs ntc tyVarsOfReg) hes₂ (by simp [substGAbsProjDedup, substGAbsProjDedup?]))
      (by simpa [substGRegionAbsDedup, List.flatMap_append] using ih)
  | A₁, A₂, A_merged, .projCancel (σ := σ) (τ₁ := τ₁) (τ₂ := τ₂) (R₁ := R₁) (R₂ := R₂)
      (pre₁ := pre₁) (suf₁ := suf₁) (pre₂ := pre₂) (suf₂ := suf₂) hes₁ hes₂ hmatch hsub, hmut, hproj => by
    have ih := mergeAbs_substGRegionAbsDedup gs ntc tyVarsOfReg hreg hsub (mergeAbs_hmut_drop hes₂ hmut)
      (mergeAbs_hproj_drop1 hes₁ (mergeAbs_hproj_drop2 hes₂ hproj))
    rcases hproj σ τ₁ R₁ τ₂ R₂ (by rw [hes₁]; simp) (by rw [hes₂]; simp) hmatch with ⟨hc₁, hc₂⟩ | ⟨hb₁, hr₁, hb₂, hr₂, hpm⟩
    · have hd₁ : substGAbsProjDedup gs ntc tyVarsOfReg (.projLoans σ τ₁ R₁) = [] := by
        simp only [substGAbsProjDedup, substGAbsProjDedup?]; rcases hc₁ with h | h <;> simp [h]
      have hd₂ : substGAbsProjDedup gs ntc tyVarsOfReg (.projBorrows σ τ₂ R₂) = [] := by
        simp only [substGAbsProjDedup, substGAbsProjDedup?]; rcases hc₂ with h | h <;> simp [h]
      simpa [substGRegionAbsDedup, hes₁, hes₂, hd₁, hd₂, List.flatMap_append] using ih
    · have hd₁ : substGAbsProjDedup gs ntc tyVarsOfReg (.projLoans σ τ₁ R₁) =
          [.projLoans σ (gs.substSymTy ntc τ₁) (restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₁) (gs.substSymTy ntc τ₁))] := by
        simp [substGAbsProjDedup, substGAbsProjDedup?, hb₁, hr₁]
      have hd₂ : substGAbsProjDedup gs ntc tyVarsOfReg (.projBorrows σ τ₂ R₂) =
          [.projBorrows σ (gs.substSymTy ntc τ₂) (restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₂) (gs.substSymTy ntc τ₂))] := by
        simp [substGAbsProjDedup, substGAbsProjDedup?, hb₂, hr₂]
      refine MergeAbs.projCancel
        (flatMap_split_single_sr (substGAbsProjDedup gs ntc tyVarsOfReg) hes₁ hd₁)
        (flatMap_split_single_sr (substGAbsProjDedup gs ntc tyVarsOfReg) hes₂ hd₂)
        hpm (by simpa [substGRegionAbsDedup, List.flatMap_append] using ih)

end ValMatchesToAbsMergeAbs

/-! ## Section 2: `StateRelStepRel`, `StateRel`, & `JoinBranches` Lowering Under Multi/Repeated-Lifetime Fan-Out -/

section StateRelStepLowering

/-! ### Structural Predicate & State Commutation Bridges -/

private theorem stateRelG_srHasNoBot_list_eq {gs : GenSubst} {ntc : Nat} {fs : List SymVal}
    (ih : ∀ f ∈ fs, (substGSymVal gs ntc f).srHasNoBot = f.srHasNoBot) :
    (!(fs.map (substGSymVal gs ntc)).attach.any fun ⟨f, _⟩ => !f.srHasNoBot) =
      !(fs.attach.any fun ⟨f, _⟩ => !f.srHasNoBot) := by
  apply Bool.eq_iff_iff.mpr; simp only [Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies]
  constructor
  · intro h ⟨f, hf⟩; have h' := h ⟨substGSymVal gs ntc f, List.mem_map.mpr ⟨f, hf, rfl⟩⟩
    simp only [Bool.not_eq_false] at h' ⊢; rwa [← ih f hf]
  · intro h ⟨_, hx⟩; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    have h' := h ⟨f, hf⟩; simp only [Bool.not_eq_false] at h' ⊢; rwa [ih f hf]

@[simp] theorem stateRelG_srHasNoBot_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    (substGSymVal gs ntc v).srHasNoBot = v.srHasNoBot := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ => simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]; split <;> simp [SymVal.srHasNoBot]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymVal.srHasNoBot] using ih
  | tuple fs ih => rw [substGSymVal_tuple]; simp only [SymVal.srHasNoBot]; exact stateRelG_srHasNoBot_list_eq ih
  | variant _ _ _ fs ih => rw [substGSymVal_variant]; simp only [SymVal.srHasNoBot]; exact stateRelG_srHasNoBot_list_eq ih
  | array _ fs ih => rw [substGSymVal_array]; simp only [SymVal.srHasNoBot]; exact stateRelG_srHasNoBot_list_eq ih
  | slice _ fs ih => rw [substGSymVal_slice]; simp only [SymVal.srHasNoBot]; exact stateRelG_srHasNoBot_list_eq ih
  | _ => simp [SymVal.srHasNoBot]

@[simp] theorem stateRelG_canMove_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    (substGSymVal gs ntc v).canMove = v.canMove := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ => simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]; split <;> simp [SymVal.canMove]
  | box _ ih | borrowMut _ _ ih => simpa [SymVal.canMove] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice, SymVal.canMove, all_attach_eq_sr, List.all_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]; exact ⟨fun h f hf => (ih f hf) ▸ h f hf, fun h f hf => (ih f hf).trans (h f hf)⟩
  | _ => simp [SymVal.canMove]

@[simp] theorem stateRelG_hasIgnored_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    (substGSymVal gs ntc v).hasIgnored = v.hasIgnored := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ => simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]; split <;> simp [SymVal.hasIgnored]
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih => simpa [SymVal.hasIgnored] using ih
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [substGSymVal_tuple, substGSymVal_variant, substGSymVal_array, substGSymVal_slice, SymVal.hasIgnored, any_attach_eq_sr, List.any_map, Function.comp_def]
    apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]; exact ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf) ▸ h⟩, fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf).trans h⟩⟩
  | _ => simp [SymVal.hasIgnored]

@[simp] theorem stateRelG_hasPhysicalPlace_substGSymHole (gs : GenSubst) (ntc : Nat) (h : SymHole) :
    (substGSymHole gs ntc h).hasPhysicalPlace = h.hasPhysicalPlace := by simp [SymHole.hasPhysicalPlace, SymHole.insideBorrowMut, SymHole.insideBox]

private theorem stateRelG_list_hasBorrows_false {gs : GenSubst} {ntc : Nat} {fs : List SymVal}
    (h : ((fs.map (substGSymVal gs ntc)).attach.any fun ⟨f, _⟩ => f.hasBorrows) = false) :
    ∀ f ∈ fs, (substGSymVal gs ntc f).hasBorrows = false := by
  simp only [any_attach_eq_sr, List.any_map, List.any_eq_false, Function.comp_def] at h
  exact fun f hf => Bool.eq_false_iff.mpr (h f hf)

theorem stateRelG_isPlain_of_noBor (gs : GenSubst) (ntc : Nat) {v : SymVal}
    (hp : v.isPlain = true) (hnb : (substGSymVal gs ntc v).hasBorrows = false) :
    (substGSymVal gs ntc v).isPlain = true := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ => simp [SymVal.isPlain]
  | sym σ τ => rw [substGSymVal_sym] at hnb ⊢; dsimp only [SymVal.mkSym] at hnb ⊢; split at hnb <;> simp_all [SymVal.hasBorrows, SymVal.isPlain]
  | box inner ih => simpa [SymVal.isPlain] using ih (by simpa [SymVal.isPlain] using hp) (by simpa [SymVal.hasBorrows] using hnb)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hp' : ∀ f ∈ fs, f.isPlain = true := by simpa [SymVal.isPlain, all_attach_eq_sr] using hp
    first
    | (rw [substGSymVal_tuple, SymVal.hasBorrows] at hnb; rw [substGSymVal_tuple]; simpa [SymVal.isPlain, all_attach_eq_sr] using fun f hf => ih f hf (hp' f hf) (stateRelG_list_hasBorrows_false hnb f hf))
    | (rw [substGSymVal_variant, SymVal.hasBorrows] at hnb; rw [substGSymVal_variant]; simpa [SymVal.isPlain, all_attach_eq_sr] using fun f hf => ih f hf (hp' f hf) (stateRelG_list_hasBorrows_false hnb f hf))
    | (rw [substGSymVal_array, SymVal.hasBorrows] at hnb; rw [substGSymVal_array]; simpa [SymVal.isPlain, all_attach_eq_sr] using fun f hf => ih f hf (hp' f hf) (stateRelG_list_hasBorrows_false hnb f hf))
    | (rw [substGSymVal_slice, SymVal.hasBorrows] at hnb; rw [substGSymVal_slice]; simpa [SymVal.isPlain, all_attach_eq_sr] using fun f hf => ih f hf (hp' f hf) (stateRelG_list_hasBorrows_false hnb f hf))
  | _ => simp [SymVal.isPlain] at hp

private theorem stateRelG_hasNoSymB_list_mem {gs : GenSubst} {ntc : Nat} {fs : List SymVal}
    (h : (!(fs.map (substGSymVal gs ntc)).attach.any fun ⟨f, _⟩ => !f.hasNoSymB) = true) :
    ∀ f ∈ fs, (substGSymVal gs ntc f).hasNoSymB = true := by
  intro f hf; simp only [Bool.not_eq_true', List.any_eq_false, List.mem_attach, true_implies] at h
  simpa using h ⟨substGSymVal gs ntc f, List.mem_map.mpr ⟨f, hf, rfl⟩⟩

theorem stateRelG_hasBorrows_false_of_isPlain_noSymB (gs : GenSubst) (ntc : Nat) {v : SymVal}
    (hp : v.isPlain = true) (hns : (substGSymVal gs ntc v).hasNoSymB = true) :
    (substGSymVal gs ntc v).hasBorrows = false := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ => simp [SymVal.hasBorrows]
  | sym σ τ => rw [substGSymVal_sym] at hns ⊢; dsimp only [SymVal.mkSym] at hns ⊢; split at hns <;> simp_all [SymVal.hasNoSymB, SymVal.hasBorrows]
  | box inner ih => simpa [SymVal.hasBorrows] using ih (by simpa [SymVal.isPlain] using hp) (by simpa [SymVal.hasNoSymB] using hns)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hp' : ∀ f ∈ fs, f.isPlain = true := by simpa [SymVal.isPlain, all_attach_eq_sr] using hp
    first
    | (rw [substGSymVal_tuple, SymVal.hasNoSymB] at hns; rw [substGSymVal_tuple]; simpa [SymVal.hasBorrows, any_attach_eq_sr] using fun f hf => ih f hf (hp' f hf) (stateRelG_hasNoSymB_list_mem hns f hf))
    | (rw [substGSymVal_variant, SymVal.hasNoSymB] at hns; rw [substGSymVal_variant]; simpa [SymVal.hasBorrows, any_attach_eq_sr] using fun f hf => ih f hf (hp' f hf) (stateRelG_hasNoSymB_list_mem hns f hf))
    | (rw [substGSymVal_array, SymVal.hasNoSymB] at hns; rw [substGSymVal_array]; simpa [SymVal.hasBorrows, any_attach_eq_sr] using fun f hf => ih f hf (hp' f hf) (stateRelG_hasNoSymB_list_mem hns f hf))
    | (rw [substGSymVal_slice, SymVal.hasNoSymB] at hns; rw [substGSymVal_slice]; simpa [SymVal.hasBorrows, any_attach_eq_sr] using fun f hf => ih f hf (hp' f hf) (stateRelG_hasNoSymB_list_mem hns f hf))
  | _ => simp [SymVal.isPlain] at hp

theorem stateRelG_mutBorrowPayloadsPlain_of_noSymB (gs : GenSubst) (ntc : Nat) {v : SymVal}
    (hmp : v.mutBorrowPayloadsPlain = true) (hns : (substGSymVal gs ntc v).hasNoSymB = true) :
    (substGSymVal gs ntc v).mutBorrowPayloadsPlain = true := by
  induction v using SymVal.ind with
  | sym _ _ | symB _ _ => simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]; split <;> simp [SymVal.mutBorrowPayloadsPlain]
  | borrowMut ℓ inner =>
    rw [substGSymVal_borrowMut, SymVal.mutBorrowPayloadsPlain]
    have hns' : (substGSymVal gs ntc inner).hasNoSymB = true := by simpa [substGSymVal_borrowMut, SymVal.hasNoSymB] using hns
    exact stateRelG_isPlain_of_noBor gs ntc (by simpa [SymVal.mutBorrowPayloadsPlain] using hmp)
      (stateRelG_hasBorrows_false_of_isPlain_noSymB gs ntc (by simpa [SymVal.mutBorrowPayloadsPlain] using hmp) hns')
  | loanShr _ _ ih | box _ ih =>
    simpa [SymVal.mutBorrowPayloadsPlain] using ih (by simpa [SymVal.mutBorrowPayloadsPlain] using hmp) (by simpa [SymVal.hasNoSymB] using hns)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hmp' : ∀ f ∈ fs, f.mutBorrowPayloadsPlain = true := by simpa [SymVal.mutBorrowPayloadsPlain, all_attach_eq_sr] using hmp
    first
    | (rw [substGSymVal_tuple, SymVal.hasNoSymB] at hns; rw [substGSymVal_tuple]; simpa [SymVal.mutBorrowPayloadsPlain, all_attach_eq_sr] using fun f hf => ih f hf (hmp' f hf) (stateRelG_hasNoSymB_list_mem hns f hf))
    | (rw [substGSymVal_variant, SymVal.hasNoSymB] at hns; rw [substGSymVal_variant]; simpa [SymVal.mutBorrowPayloadsPlain, all_attach_eq_sr] using fun f hf => ih f hf (hmp' f hf) (stateRelG_hasNoSymB_list_mem hns f hf))
    | (rw [substGSymVal_array, SymVal.hasNoSymB] at hns; rw [substGSymVal_array]; simpa [SymVal.mutBorrowPayloadsPlain, all_attach_eq_sr] using fun f hf => ih f hf (hmp' f hf) (stateRelG_hasNoSymB_list_mem hns f hf))
    | (rw [substGSymVal_slice, SymVal.hasNoSymB] at hns; rw [substGSymVal_slice]; simpa [SymVal.mutBorrowPayloadsPlain, all_attach_eq_sr] using fun f hf => ih f hf (hmp' f hf) (stateRelG_hasNoSymB_list_mem hns f hf))
  | _ => simp [SymVal.mutBorrowPayloadsPlain]

theorem stateRelG_isShrDropVal_of_noSymB (gs : GenSubst) (ntc : Nat) {v : SymVal}
    (hd : v.isShrDropVal = true) (hns : (substGSymVal gs ntc v).hasNoSymB = true) :
    (substGSymVal gs ntc v).isShrDropVal = true := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | ignored _ | borrowShr _ _ | borrowFake _ => simp [SymVal.isShrDropVal]
  | sym σ τ => rw [substGSymVal_sym] at hns ⊢; dsimp only [SymVal.mkSym] at hns ⊢; split at hns <;> simp_all [SymVal.hasNoSymB, SymVal.isShrDropVal]
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowRes _ _ | symB _ _ => simp [SymVal.isShrDropVal] at hd
  | box inner ih => simpa [SymVal.isShrDropVal] using ih (by simpa [SymVal.isShrDropVal] using hd) (by simpa [SymVal.hasNoSymB] using hns)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hd' : ∀ f ∈ fs, f.isShrDropVal = true := by simpa [SymVal.isShrDropVal, all_attach_eq_sr] using hd
    first
    | (rw [substGSymVal_tuple, SymVal.hasNoSymB] at hns; rw [substGSymVal_tuple]; simpa [SymVal.isShrDropVal, all_attach_eq_sr] using fun f hf => ih f hf (hd' f hf) (stateRelG_hasNoSymB_list_mem hns f hf))
    | (rw [substGSymVal_variant, SymVal.hasNoSymB] at hns; rw [substGSymVal_variant]; simpa [SymVal.isShrDropVal, all_attach_eq_sr] using fun f hf => ih f hf (hd' f hf) (stateRelG_hasNoSymB_list_mem hns f hf))
    | (rw [substGSymVal_array, SymVal.hasNoSymB] at hns; rw [substGSymVal_array]; simpa [SymVal.isShrDropVal, all_attach_eq_sr] using fun f hf => ih f hf (hd' f hf) (stateRelG_hasNoSymB_list_mem hns f hf))
    | (rw [substGSymVal_slice, SymVal.hasNoSymB] at hns; rw [substGSymVal_slice]; simpa [SymVal.isShrDropVal, all_attach_eq_sr] using fun f hf => ih f hf (hd' f hf) (stateRelG_hasNoSymB_list_mem hns f hf))

theorem stateRelG_hasUncancProj_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {A₁ A₂ A_m : RegionAbs} (h : hasUncancProj A₁ A₂ A_m = false) :
    hasUncancProj (substGRegionAbsDedup gs ntc tyVarsOfReg A₁) (substGRegionAbsDedup gs ntc tyVarsOfReg A₂) (substGRegionAbsDedup gs ntc tyVarsOfReg A_m) = false := by
  simp only [hasUncancProj, substGRegionAbsDedup, List.any_eq_false] at h ⊢
  intro e₁ he₁; obtain ⟨e₁₀, he₁₀, hm₁⟩ := List.mem_flatMap.mp he₁; cases e₁₀ with
  | projLoans σ τ₁ R₁ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?] at hm₁; split at hm₁ <;> simp at hm₁; subst hm₁
    dsimp only; rw [Bool.not_eq_true, List.any_eq_false]; intro e₂ he₂; obtain ⟨e₂₀, he₂₀, hm₂⟩ := List.mem_flatMap.mp he₂; cases e₂₀ with
    | projBorrows σ' τ₂ R₂ =>
      simp only [substGAbsProjDedup, substGAbsProjDedup?] at hm₂; split at hm₂ <;> simp at hm₂; subst hm₂
      have hf₂ := h (.projLoans σ τ₁ R₁) he₁₀; simp only [Bool.not_eq_true, List.any_eq_false] at hf₂
      have hf₃ := hf₂ (.projBorrows σ' τ₂ R₂) he₂₀; simp only [Bool.not_eq_true, Bool.and_eq_false_iff] at hf₃ ⊢
      exact hf₃.elim Or.inl fun hno => Or.inr (List.any_eq_false.mpr fun em hem => by
        obtain ⟨em₀, hem₀, hmm⟩ := List.mem_flatMap.mp hem; have hnone := List.any_eq_false.mp hno em₀ hem₀; cases em₀ with
        | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ =>
          simp only [substGAbsProjDedup, substGAbsProjDedup?] at hmm; split at hmm
          · simp only [Option.toList_some, List.mem_singleton] at hmm; subst hmm; simpa [AbsProjEntry.symId?] using hnone
          · simp at hmm
        | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
          simp only [substGAbsProjDedup, substGAbsProjDedup?, Option.toList_some, List.mem_singleton] at hmm; subst hmm; simp [AbsProjEntry.symId?])
    | projLoans _ _ _ | symProj _ _ _ _ => simp only [substGAbsProjDedup, substGAbsProjDedup?] at hm₂; split at hm₂ <;> simp at hm₂; subst hm₂; simp
    | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?] at hm₂; subst hm₂; simp
  | projBorrows _ _ _ | symProj _ _ _ _ => simp only [substGAbsProjDedup, substGAbsProjDedup?] at hm₁; split at hm₁ <;> simp at hm₁; subst hm₁; simp
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?] at hm₁; subst hm₁; simp

private theorem stateRelG_parentsReachableAux_subst (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId) (abs : List RegionAbs) :
    ∀ fuel src dst, SymState.parentsReachableAux (abs.map (substGRegionAbsDedup gs ntc tyVarsOfReg)) fuel src dst = SymState.parentsReachableAux abs fuel src dst
  | 0, _, _ => rfl
  | fuel + 1, src, dst => by
    simp only [SymState.parentsReachableAux, List.find?_map, Function.comp_def, substGRegionAbsDedup_id]
    cases abs.find? (fun A => A.id == src) with
    | none => rfl
    | some A =>
      simp only [Option.map_some, substGRegionAbsDedup_parents]; congr 1; apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true]
      exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, (stateRelG_parentsReachableAux_subst gs ntc tyVarsOfReg abs fuel p dst) ▸ h⟩,
        fun ⟨p, hp, h⟩ => ⟨p, hp, (stateRelG_parentsReachableAux_subst gs ntc tyVarsOfReg abs fuel p dst).trans h⟩⟩

@[simp] theorem stateRelG_parentsReachable_substGSymState (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (src dst : AbsId) :
    (substGSymState gs ntc tyVarsOfReg Ω).parentsReachable src dst = Ω.parentsReachable src dst := by
  simp [SymState.parentsReachable, substGSymState, List.length_map, stateRelG_parentsReachableAux_subst]

private theorem stateRelG_substGAbsProjDedup_substSymB (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId) (σ_new σ_old : SymId) {e : AbsProjEntry}
    (hsb : match e with | .borrowMut _ v | .loanShr _ v => symBTypesHaveBorrows v = true | _ => True)
    (hnps : match e with | .borrowMut _ v | .loanShr _ v => noPlainSymEq σ_old v = true | _ => True) :
    substGAbsProjDedup gs ntc tyVarsOfReg (e.substSymB σ_new σ_old) = (substGAbsProjDedup gs ntc tyVarsOfReg e).map (AbsProjEntry.substSymB σ_new σ_old) := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => simp only [AbsProjEntry.substSymB, substGAbsProjDedup, substGAbsProjDedup?]; split <;> simp [AbsProjEntry.substSymB]
  | loanMut _ _ | borrowShr _ _ => simp [AbsProjEntry.substSymB, substGAbsProjDedup, substGAbsProjDedup?]
  | borrowMut _ v | loanShr _ v => simp [AbsProjEntry.substSymB, substGAbsProjDedup, substGAbsProjDedup?, substGSymVal_substSymB gs ntc σ_new σ_old hsb hnps]

theorem stateRelG_substGSymState_substSymB (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (σ_new σ_old : SymId)
    (hsbLoc : ∀ x v, Ω.getLocal? x = some (.live v) → symBTypesHaveBorrows v = true)
    (hnpsLoc : ∀ x v, Ω.getLocal? x = some (.live v) → noPlainSymEq σ_old v = true)
    (hsbAn : ∀ u v, Ω.getAnon? u = some v → symBTypesHaveBorrows v = true)
    (hnpsAn : ∀ u v, Ω.getAnon? u = some v → noPlainSymEq σ_old v = true)
    (hsbAbs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, match e with | .borrowMut _ v | .loanShr _ v => symBTypesHaveBorrows v = true | _ => True)
    (hnpsAbs : ∀ A ∈ Ω.abs, ∀ e ∈ A.entries, match e with | .borrowMut _ v | .loanShr _ v => noPlainSymEq σ_old v = true | _ => True) :
    substGSymState gs ntc tyVarsOfReg (Ω.substSymB σ_new σ_old) =
      (substGSymState gs ntc tyVarsOfReg Ω).substSymB σ_new σ_old := by
  refine SymState.ext ?_ ?_ rfl ?_
  · apply Std.ExtTreeMap.ext_getElem?; intro x
    change (substGSymState gs ntc tyVarsOfReg (Ω.substSymB σ_new σ_old)).getLocal? x = ((substGSymState gs ntc tyVarsOfReg Ω).substSymB σ_new σ_old).getLocal? x
    simp only [getLocal?_substGSymState, SymState.substSymB_getLocal?, Option.map_map]
    cases hx : Ω.getLocal? x with | none => rfl | some slot => cases slot with
      | dead _ => rfl | live v => simp [substGLocalSlot, LocalSlot.substSymB, substGSymVal_substSymB gs ntc σ_new σ_old (hsbLoc x v hx) (hnpsLoc x v hx)]
  · apply Std.ExtTreeMap.ext_getElem?; intro u
    change (substGSymState gs ntc tyVarsOfReg (Ω.substSymB σ_new σ_old)).getAnon? u = ((substGSymState gs ntc tyVarsOfReg Ω).substSymB σ_new σ_old).getAnon? u
    simp only [getAnon?_substGSymState, SymState.substSymB_getAnon?, Option.map_map]
    cases hu : Ω.getAnon? u with | none => rfl | some v => simp [substGSymVal_substSymB gs ntc σ_new σ_old (hsbAn u v hu) (hnpsAn u v hu)]
  · simp only [substGSymState, SymState.substSymB, List.map_map, Function.comp_def]; refine List.map_congr_left fun A hA => ?_
    simp only [RegionAbs.substSymB, substGRegionAbsDedup, List.flatMap_map, List.map_flatMap]; congr 1
    exact flatMap_eq_of_mem_sr fun e he => by have h1 := hsbAbs A hA e he; have h2 := hnpsAbs A hA e he; cases e <;> exact stateRelG_substGAbsProjDedup_substSymB gs ntc tyVarsOfReg σ_new σ_old h1 h2

private theorem perm_flatMap_sr {α β : Type} (f : α → List β) :
    ∀ {xs ys : List α}, xs.Perm ys → (xs.flatMap f).Perm (ys.flatMap f)
  | _, _, .nil => .nil
  | _, _, .cons x h => List.Perm.append_left (f x) (perm_flatMap_sr f h)
  | _, _, .swap x y l => by
    simpa [List.flatMap_cons, List.append_assoc] using List.Perm.append_right (l.flatMap f) List.perm_append_comm
  | _, _, .trans h₁ h₂ => (perm_flatMap_sr f h₁).trans (perm_flatMap_sr f h₂)

private theorem foldl_erase_getElem?_sr (p : SymVal → Bool) :
    ∀ (xs : List (LLBC.Unnamed × SymVal)) (m acc : Std.ExtTreeMap LLBC.Unnamed SymVal compare) (k : LLBC.Unnamed),
      (∀ u v, (u, v) ∈ xs → m[u]? = some v) →
      (xs.foldl (fun a (u, v) => if p v then a.erase u else a) acc)[k]? =
        if xs.any (fun (u, v) => u == k && p v) then none else acc[k]?
  | [], _, acc, k, _ => by simp
  | (u, v) :: xs, m, acc, k, hm => by
    have hm' : ∀ u' v', (u', v') ∈ xs → m[u']? = some v' := fun u' v' h => hm u' v' (.tail _ h)
    dsimp only [List.foldl_cons, List.any_cons]
    by_cases hpv : p v = true
    · simp only [hpv, ↓reduceIte, Bool.and_true]
      rw [foldl_erase_getElem?_sr p xs m (acc.erase u) k hm']
      by_cases huk : u = k
      · subst huk; simp
      · have hb : (u == k) = false := beq_false_of_ne huk
        have hne : ¬ (compare u k = .eq) := fun hc => huk (Std.LawfulEqCmp.eq_of_compare hc)
        simp only [hb, Bool.false_or, Std.ExtTreeMap.getElem?_erase, hne, ↓reduceIte]
    · have hpf : p v = false := Bool.eq_false_iff.mpr hpv
      simp only [hpf, Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_or]
      exact foldl_erase_getElem?_sr p xs m acc k hm'

/-! ### Step-by-Step `StateRelStepRel` Lowering, Mode-2 Upgrades, `StateRel`, & `JoinBranches` -/

/-- Direct `valToSym` lowering when the instantiated type & value remain borrow-free. -/
theorem valToSym_substG_plain {krate : Crate} {opaqueAdts : List TypeDeclId}
    (hclosed : StateRelCrateAdtsClosed krate)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (hnoPat : ∀ vid < gs.numTypes, stateRelGIsPatternTy (gs.tySubst vid) = false)
    {Ω Ω' : SymState} {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
    (hread : h.read? Ω = some v) (hnoLB : v.hasNoLoansOrBorrows = true)
    (hplain : v.isPlain = true)
    (hnoBorV' : (substGSymVal gs ntc v).hasBorrows = false)
    (hnoBorTy' : (gs.substSymTy ntc ty).hasBorrows = false)
    (hty : valMatchesErasedTy krate opaqueAdts v ty = true)
    (hfresh : Ω.SymFresh σ) (hwrite : h.write? Ω (.sym σ ty) = some Ω') :
    StateRelStepRel krate opaqueAdts
      (substGSymState gs ntc tyVarsOfReg Ω)
      (.valToSym (substGSymHole gs ntc h) σ (gs.substSymTy ntc ty))
      (substGSymState gs ntc tyVarsOfReg Ω') := by
  have hread' := read?_substGSymHole gs ntc tyVarsOfReg hread
  have hnoLB' : (substGSymVal gs ntc v).hasNoLoansOrBorrows = true := by
    rw [SymVal.hasNoLoansOrBorrows_iff] at hnoLB ⊢
    exact ⟨by simpa using hnoLB.1, hnoBorV'⟩
  have hplain' := stateRelG_isPlain_of_noBor gs ntc hplain hnoBorV'
  have hty' := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat 32 v ty hty
  have hfresh' := symFresh_substGSymState gs ntc tyVarsOfReg hfresh
  have hwrite' := write?_substGSymHole gs ntc tyVarsOfReg hwrite
  rw [substGSymVal_sym, SymVal.mkSym] at hwrite'; simp only [hnoBorTy', Bool.false_eq_true, ↓reduceIte] at hwrite'
  exact .valToSym hread' hnoLB' hplain' hnoBorTy' hty' hfresh' hwrite'

private theorem stateRelG_isPlain_imp_mutPlain_canMove (v : SymVal) (hp : v.isPlain = true) :
    v.mutBorrowPayloadsPlain = true ∧ v.canMove = true := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => simp [SymVal.mutBorrowPayloadsPlain, SymVal.canMove]
  | box _ ih => have h := ih (by simpa [SymVal.isPlain] using hp); exact ⟨by simpa [SymVal.mutBorrowPayloadsPlain] using h.1, by simpa [SymVal.canMove] using h.2⟩
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have hp' : ∀ f ∈ fs, f.isPlain = true := by simpa [SymVal.isPlain, all_attach_eq_sr] using hp
    exact ⟨by simpa [SymVal.mutBorrowPayloadsPlain, all_attach_eq_sr] using fun f hf => (ih f hf (hp' f hf)).1,
      by simpa [SymVal.canMove, all_attach_eq_sr] using fun f hf => (ih f hf (hp' f hf)).2⟩
  | _ => simp [SymVal.isPlain] at hp

private theorem stateRelG_hasLoans_false_imp_hasOuterLoan_false (v : SymVal) (h : v.hasLoans = false) :
    v.hasOuterLoan = false := by
  induction v using SymVal.ind with
  | loanMut _ _ | loanShr _ _ => simp [SymVal.hasLoans] at h
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    have h' : ∀ f ∈ fs, f.hasLoans = false := by simpa [SymVal.hasLoans, any_attach_eq_sr] using h
    simpa [SymVal.hasOuterLoan, any_attach_eq_sr] using fun f hf => ih f hf (h' f hf)
  | _ => simp [SymVal.hasOuterLoan]

/-- Critical Mode-2 upgrade: polymorphic `valToSym` on a value whose instantiated type `ty'`
    becomes borrow-bearing (`ty'.hasBorrows = true`, e.g. `Option<T>::None` at `T = (&'2 mut u32, &'2 mut u64)`)
    lowers cleanly via `StateRelStepRel.valToSymB`, emitting `.projLoans σ ty' [r]` entries. -/
theorem valToSym_substG_valToSymB {krate : Crate} {opaqueAdts : List TypeDeclId}
    (hclosed : StateRelCrateAdtsClosed krate)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (hnoPat : ∀ vid < gs.numTypes, stateRelGIsPatternTy (gs.tySubst vid) = false)
    {Ω Ω' : SymState} {h : SymHole} {v : SymVal} {σ : SymId} {ty : SymTy}
    {aid : AbsId} {regions : List RegionVar}
    (hread : h.read? Ω = some v) (hnotInBor : h.insideBorrowMut = false)
    (hnotInShr : h.insideLoanShr = false)
    (hplain : v.isPlain = true) (hnoSymB' : (substGSymVal gs ntc v).hasNoSymB = true)
    (hborTy' : (gs.substSymTy ntc ty).hasBorrows = true)
    (hprojTy' : (gs.substSymTy ntc ty).projRegions ≠ [])
    (hflatTy' : (gs.substSymTy ntc ty).flatMut = true)
    (hnoEr : regions.all (· != .erased) = true)
    (hty : valMatchesErasedTy krate opaqueAdts v ty = true)
    (hfreshSym : Ω.SymFresh σ) (hfreshAbs : (substGSymState gs ntc tyVarsOfReg Ω).AbsIdFresh aid)
    (hwrite : h.write? Ω (.sym σ ty) = some Ω') :
    let ty' := gs.substSymTy ntc ty
    StateRelStepRel krate opaqueAdts
      (substGSymState gs ntc tyVarsOfReg Ω)
      (.valToSymB (substGSymHole gs ntc h) σ ty' aid regions)
      ((substGSymState gs ntc tyVarsOfReg Ω').pushAbs
        { id := aid, regions, entries := ty'.projRegions.map (fun r => .projLoans σ ty' [r]) }) := by
  have hread' := read?_substGSymHole gs ntc tyVarsOfReg hread
  have hnbV' := stateRelG_hasBorrows_false_of_isPlain_noSymB gs ntc hplain hnoSymB'
  have hplV' := stateRelG_isPlain_of_noBor gs ntc hplain hnbV'
  have hnoLB' := SymVal.isPlain_imp_hasNoLoansOrBorrows _ hplV'
  have hnoLoans' : (substGSymVal gs ntc v).hasNoLoans = true := by
    simp [SymVal.hasNoLoans, (SymVal.hasNoLoansOrBorrows_iff _).mp hnoLB' |>.1]
  have ⟨hvmp, hvcm⟩ := stateRelG_isPlain_imp_mutPlain_canMove v hplain
  have hmp' := stateRelG_mutBorrowPayloadsPlain_of_noSymB gs ntc hvmp hnoSymB'
  have hcm' : (substGSymVal gs ntc v).canMove = true := by rw [stateRelG_canMove_substGSymVal]; exact hvcm
  have hty' := valMatchesErasedTy_substGSymVal hclosed ntc hnoPat 32 v ty hty
  have hfreshSym' := symFresh_substGSymState gs ntc tyVarsOfReg hfreshSym
  have hwrite' := write?_substGSymHole gs ntc tyVarsOfReg hwrite
  rw [substGSymVal_sym, SymVal.mkSym] at hwrite'; simp only [hborTy', ↓reduceIte] at hwrite'
  have hTA : ToAbs krate opaqueAdts (substGSymVal gs ntc v) [] := .empty hnoLB'
  have hnb' : (substGSymHole gs ntc h).insideBorrowMut = false := by
    simpa [SymHole.insideBorrowMut] using hnotInBor
  have hns' : (substGSymHole gs ntc h).insideLoanShr = false := by
    simpa [SymHole.insideLoanShr] using hnotInShr
  exact StateRelStepRel.valToSymB hread' hnb' hns' hnoLoans' hnoSymB' hmp' hcm' hborTy' hprojTy' hflatTy' hnoEr hty' hfreshSym' hfreshAbs hTA hwrite'

/-- Mode-2 upgrade of `valToSym` when `v = .sym σ₀ τ₀` instantiates to `.symB σ₀ ty'`:
    lowers directly via `StateRelStepRel.substSymB σ σ₀`. -/
theorem valToSym_substG_substSymB {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω : SymState} {σ σ₀ : SymId}
    (hbound : (substGSymState gs ntc tyVarsOfReg Ω).containsSymB σ₀)
    (hfresh : Ω.SymFresh σ)
    (hvalid : (substGSymState gs ntc tyVarsOfReg Ω).ValidSubstSymB σ₀) :
    StateRelStepRel krate opaqueAdts
      (substGSymState gs ntc tyVarsOfReg Ω)
      (.substSymB σ σ₀)
      ((substGSymState gs ntc tyVarsOfReg Ω).substSymB σ σ₀) :=
  .substSymB hbound (symFresh_substGSymState gs ntc tyVarsOfReg hfresh) hvalid

/-- Mode-2 upgrade of `weakenToBot` on a value whose instantiation carries borrows:
    lowers cleanly via `StateRelStepRel.borToAbs`. -/
theorem weakenToBot_substG_borToAbs {krate : Crate} {opaqueAdts : List TypeDeclId}
    (hclosed : StateRelCrateAdtsClosed krate)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (hnoPat : ∀ vid < gs.numTypes, stateRelGIsPatternTy (gs.tySubst vid) = false)
    {Ω Ω' : SymState} {h : SymHole} {v : SymVal} {ty : SymTy}
    {aidBase : AbsId} {regions : List RegionVar}
    (hread : h.read? Ω = some v) (hnotInBor : h.insideBorrowMut = false)
    (hnotInShr : h.insideLoanShr = false) (hnoLB : v.hasNoLoansOrBorrows = true)
    (hborV' : (substGSymVal gs ntc v).hasBorrows = true)
    (hnoEr : regions.all (· != .erased) = true)
    (hty : valMatchesErasedTy krate opaqueAdts v ty = true)
    (hwrite : h.write? Ω (.bot ty) = some Ω')
    (hsymProj : ∀ σ τ, (∃ C : SymValCtx, C.extract? v = some (.sym σ τ)) →
      (gs.substSymTy ntc τ).hasBorrows = true → (gs.substSymTy ntc τ).projRegions ≠ []) :
    ∃ As',
      ToAbs krate opaqueAdts (substGSymVal gs ntc v) As' ∧
      StateRelStepRel krate opaqueAdts
        (substGSymState gs ntc tyVarsOfReg Ω)
        (.borToAbs (substGSymHole gs ntc h) aidBase regions (gs.substSymTy ntc ty))
        ((substGSymState gs ntc tyVarsOfReg Ω').pushAbsList As') := by
  let nextId₀ := listMaxNat Ω.allAbsIds + 1
  obtain ⟨As', _, hTA, _, hrng⟩ := toAbs_substGSymVal_of_noLoansOrBorrows (krate := krate)
    (opaqueAdts := opaqueAdts) (gs := gs) (ntc := ntc) hnoEr v nextId₀ hnoLB hsymProj
  have hnotBot' : (substGSymVal gs ntc v).isBot = false := by
    cases hv' : substGSymVal gs ntc v <;> simp [SymVal.isBot]
    rw [hv'] at hborV'; simp [SymVal.hasBorrows] at hborV'
  have hfresh' : ∀ A ∈ As', (substGSymState gs ntc tyVarsOfReg Ω).AbsIdFresh A.id := by
    intro A hA
    rw [absIdFresh_substGSymState_iff, SymState.AbsIdFresh_iff_not_mem_allAbsIds]
    exact not_mem_of_listMaxNat_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hrng A.id (List.mem_map.mpr ⟨A, hA, rfl⟩)).1)
  have hwrite' := write?_substGSymHole gs ntc tyVarsOfReg hwrite
  rw [substGSymVal_bot] at hwrite'
  exact ⟨As', hTA, .borToAbs (read?_substGSymHole gs ntc tyVarsOfReg hread)
    (by rw [substGSymVal_hasOuterLoan]; exact stateRelG_hasLoans_false_imp_hasOuterLoan_false v ((SymVal.hasNoLoansOrBorrows_iff v).mp hnoLB).1)
    hnotBot' (by simpa [SymHole.insideBorrowMut] using hnotInBor)
    (by simpa [SymHole.insideLoanShr] using hnotInShr) hnoEr
    (valMatchesErasedTy_substGSymVal hclosed ntc hnoPat 32 v ty hty) hTA hfresh' hwrite'⟩

/-- Compatibility condition for merging `A₁` and `A₂` under `substGRegionAbsDedup`. -/
def StateRelMergeCompat (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (A₁ A₂ : RegionAbs) : Prop :=
  (∀ ℓ v, .borrowMut ℓ v ∈ A₂.entries → v.hasNoLoansOrBorrows = true → (substGSymVal gs ntc v).hasNoLoansOrBorrows = true) ∧
  (∀ σ τ₁ R₁ τ₂ R₂, .projLoans σ τ₁ R₁ ∈ A₁.entries → .projBorrows σ τ₂ R₂ ∈ A₂.entries → projMaskMatch τ₁ R₁ τ₂ R₂ = true →
    let τ₁' := gs.substSymTy ntc τ₁; let τ₂' := gs.substSymTy ntc τ₂
    let R₁' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₁) τ₁'
    let R₂' := restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₂) τ₂'
    ((τ₁'.hasBorrows = false ∨ R₁'.isEmpty = true) ∧ (τ₂'.hasBorrows = false ∨ R₂'.isEmpty = true)) ∨
    (τ₁'.hasBorrows = true ∧ R₁'.isEmpty = false ∧ τ₂'.hasBorrows = true ∧ R₂'.isEmpty = false ∧ projMaskMatch τ₁' R₁' τ₂' R₂' = true))

/-- Stepwise compatibility predicate characterizing polymorphic `StateRelStepRel` steps whose
    instantiation under `(gs, ntc, tyVarsOfReg)` refines directly to `substGSymState gs ntc tyVarsOfReg Ω'`. -/
private theorem mem_shrBorrowsInVal_iff_containsBorrowShr (ℓ : LLBC.Loan) (v : SymVal) :
    ℓ ∈ shrBorrowsInVal v ↔ v.containsBorrowShr ℓ = true := by
  induction v using SymVal.ind with
  | borrowShr _ _ => simp [shrBorrowsInVal, collectInVal, SymVal.containsBorrowShr]
  | borrowMut _ _ ih | loanShr _ _ ih | box _ ih => simp [shrBorrowsInVal, SymVal.containsBorrowShr, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [shrBorrowsInVal, collectInVal_tuple, collectInVal_variant, collectInVal_array, collectInVal_slice,
      SymVal.containsBorrowShr, List.mem_flatMap, List.any_eq_true, List.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf).mp h⟩, fun ⟨f, hf, h⟩ => ⟨f, hf, (ih f hf).mpr h⟩⟩
  | _ => simp [shrBorrowsInVal, collectInVal, SymVal.containsBorrowShr]

private theorem mem_shrBorrowsInAbsEntry_iff_containsBorrowShr (ℓ : LLBC.Loan) (e : AbsProjEntry) :
    ℓ ∈ shrBorrowsInAbsEntry e ↔ e.containsBorrowShr ℓ = true := by
  cases e with
  | borrowShr _ _ => simp [shrBorrowsInAbsEntry, AbsProjEntry.containsBorrowShr]
  | borrowMut _ _ | loanShr _ _ => simp [shrBorrowsInAbsEntry, AbsProjEntry.containsBorrowShr, mem_shrBorrowsInVal_iff_containsBorrowShr]
  | _ => simp [shrBorrowsInAbsEntry, AbsProjEntry.containsBorrowShr]

private theorem containsBorrowShr_substGSymState_iff (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (ℓ : LLBC.Loan) :
    (substGSymState gs ntc tyVarsOfReg Ω).containsBorrowShr ℓ ↔ Ω.containsBorrowShr ℓ := by
  have hloc : ∀ x v', (substGSymState gs ntc tyVarsOfReg Ω).getLocal? x = some (.live v') ↔
      ∃ v, Ω.getLocal? x = some (.live v) ∧ substGSymVal gs ntc v = v' := fun x v' => by
    rw [getLocal?_substGSymState]; cases Ω.getLocal? x with | none => simp | some slot => cases slot <;> simp [substGLocalSlot, eq_comm]
  have hanon : ∀ u v', (substGSymState gs ntc tyVarsOfReg Ω).getAnon? u = some v' ↔
      ∃ v, Ω.getAnon? u = some v ∧ substGSymVal gs ntc v = v' := fun u v' => by
    rw [getAnon?_substGSymState]; cases Ω.getAnon? u <;> simp [eq_comm]
  simp only [SymState.containsBorrowShr, hloc, hanon, ← mem_shrBorrowsInVal_iff_containsBorrowShr]
  constructor
  · rintro (⟨x, _, ⟨v, hx, rfl⟩, hv⟩ | ⟨u, _, ⟨v, hu, rfl⟩, hv⟩ | ⟨A', hA', hc⟩)
    · exact Or.inl ⟨x, v, hx, by simpa using hv⟩
    · exact Or.inr (Or.inl ⟨u, v, hu, by simpa using hv⟩)
    · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
      simp only [RegionAbs.containsBorrowShr, List.any_eq_true, ← mem_shrBorrowsInAbsEntry_iff_containsBorrowShr] at hc
      have hsh := congrArg (ℓ ∈ ·) (shrBorrowsInAbs_substGRegionAbsDedup gs ntc tyVarsOfReg A)
      simp only [shrBorrowsInAbs, List.mem_flatMap] at hsh
      obtain ⟨e₀, he₀, h0⟩ := hsh.mp hc
      exact Or.inr (Or.inr ⟨A, hA, List.any_eq_true.mpr ⟨e₀, he₀, (mem_shrBorrowsInAbsEntry_iff_containsBorrowShr ℓ e₀).mp h0⟩⟩)
  · rintro (⟨x, v, hx, hv⟩ | ⟨u, v, hu, hv⟩ | ⟨A, hA, hc⟩)
    · exact Or.inl ⟨x, _, ⟨v, hx, rfl⟩, by simpa using hv⟩
    · exact Or.inr (Or.inl ⟨u, _, ⟨v, hu, rfl⟩, by simpa using hv⟩)
    · simp only [RegionAbs.containsBorrowShr, List.any_eq_true, ← mem_shrBorrowsInAbsEntry_iff_containsBorrowShr] at hc
      have hsh := congrArg (ℓ ∈ ·) (shrBorrowsInAbs_substGRegionAbsDedup gs ntc tyVarsOfReg A)
      simp only [shrBorrowsInAbs, List.mem_flatMap] at hsh
      refine Or.inr (Or.inr ⟨_, List.mem_map.mpr ⟨A, hA, rfl⟩, ?_⟩)
      simp only [RegionAbs.containsBorrowShr, List.any_eq_true, ← mem_shrBorrowsInAbsEntry_iff_containsBorrowShr]
      exact hsh.mpr hc

def StateRelStepCompat (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (Ω : SymState) : StateRelStep → Prop
  | .valToSym h _ ty =>
    (gs.substSymTy ntc ty).hasBorrows = false ∧
    (∀ v, h.read? Ω = some v → (substGSymVal gs ntc v).hasBorrows = false)
  | .valToSymB _ _ _ _ _ | .anonToAbs _ _ _ | .borToAbs _ _ _ _ => False
  | .weakenToBot h _ =>
    ∀ v, h.read? Ω = some v → (substGSymVal gs ntc v).hasNoLoansOrBorrows = true
  | .substSymB _ σ_old =>
    (substGSymState gs ntc tyVarsOfReg Ω).containsSymB σ_old ∧
    (∀ x v, Ω.getLocal? x = some (.live v) → symBTypesHaveBorrows v = true ∧ noPlainSymEq σ_old v = true) ∧
    (∀ u v, Ω.getAnon? u = some v → symBTypesHaveBorrows v = true ∧ noPlainSymEq σ_old v = true) ∧
    (∀ A ∈ Ω.abs, ∀ e ∈ A.entries, match e with | .borrowMut _ v | .loanShr _ v => symBTypesHaveBorrows v = true ∧ noPlainSymEq σ_old v = true | _ => True)
  | .moveToAnon _ _ _ | .freshSharedBorrow _ _ _ _ | .absEndDupSharedBorrow _ _
  | .absPerm _ _ | .clearAbs _ | .pushEmptyAbs _ _ | .substLoan _ _ => True
  | .eraseAnon u => ∀ v, Ω.getAnon? u = some v → (substGSymVal gs ntc v).hasNoLoansOrBorrows = true
  | .eraseAllAnons => ∀ u v, Ω.getAnon? u = some v → (substGSymVal gs ntc v).hasNoLoansOrBorrows = v.hasNoLoansOrBorrows
  | .freshMutLoanAbs h _ _ _ ty? =>
    (∀ v, h.read? Ω = some v → (substGSymVal gs ntc v).hasBorrows = false) ∧
    (∀ ty, ty?.isNone → ∀ v, h.read? Ω = some v → v.ty? = some ty →
      (gs.substSymTy ntc ty).hasBorrows = false ∧ (substGSymVal gs ntc v).ty? = some (gs.substSymTy ntc ty)) ∧
    (∀ ty, ty? = some ty → (gs.substSymTy ntc ty).hasBorrows = false)
  | .reborrowMutBorAbs h _ _ _ ty? =>
    (∀ ℓ₀ v ty, h.read? Ω = some (.borrowMut ℓ₀ v) → ty?.orElse (fun _ => v.ty?) = some ty →
      (!(gs.substSymTy ntc ty).hasBorrows || (gs.substSymTy ntc ty).nestedMutShapeOk) = true) ∧
    (∀ ℓ₀ v ty, ty?.isNone → h.read? Ω = some (.borrowMut ℓ₀ v) → v.ty? = some ty →
      (substGSymVal gs ntc v).ty? = some (gs.substSymTy ntc ty))
  | .reborrowMutLoanAbs h _ _ _ =>
    ∀ ℓ₀ ty, h.read? Ω = some (.loanMut ℓ₀ ty) →
      (!(gs.substSymTy ntc ty).hasBorrows || (gs.substSymTy ntc ty).nestedMutShapeOk) = true
  | .freshSharedLoan h _ => ∀ v, h.read? Ω = some v → (substGSymVal gs ntc v).hasNoSymB = true
  | .splitProjTuple aid idx =>
    ∀ A pre e suf repl, Ω.findAbs? aid = some A → A.entries = pre ++ [e] ++ suf → pre.length = idx →
      splitProjTupleEntry? e = some repl →
      (substGAbsProjDedup gs ntc tyVarsOfReg e = [] ∧ repl.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) = []) ∨
      (∃ e' repl', substGAbsProjDedup gs ntc tyVarsOfReg e = [e'] ∧
        splitProjTupleEntry? e' = some repl' ∧ repl.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) = repl')
  | .splitProjAdt aid idx =>
    ∀ A pre e suf repl, Ω.findAbs? aid = some A → A.entries = pre ++ [e] ++ suf → pre.length = idx →
      splitProjAdtEntry? krate opaqueAdts 16 e = some repl →
      (substGAbsProjDedup gs ntc tyVarsOfReg e = [] ∧ repl.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) = []) ∨
      (∃ e' repl', substGAbsProjDedup gs ntc tyVarsOfReg e = [e'] ∧
        splitProjAdtEntry? krate opaqueAdts 16 e' = some repl' ∧ repl.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) = repl')
  | .splitProjRegions aid idx R₁ R₂ =>
    ∀ A pre e suf repl, Ω.findAbs? aid = some A → A.entries = pre ++ [e] ++ suf → pre.length = idx →
      splitProjRegionsEntry? R₁ R₂ e = some repl →
      (substGAbsProjDedup gs ntc tyVarsOfReg e = [] ∧ repl.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) = []) ∨
      (∃ e' repl', substGAbsProjDedup gs ntc tyVarsOfReg e = [e'] ∧
        splitProjRegionsEntry? (restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₁) (e'.ty?.getD .never))
          (restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₂) (e'.ty?.getD .never)) e' = some repl' ∧
        repl.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) = repl')
  | .mergeAbs aid₁ aid₂ _ | .mergeParentChild aid₁ aid₂ _ =>
    ∃ A₁ A₂, Ω.findAbs? aid₁ = some A₁ ∧ Ω.findAbs? aid₂ = some A₂ ∧
      StateRelMergeCompat gs ntc tyVarsOfReg A₁ A₂
  | .absEndSharedLoanDrop aid idx =>
    ∀ A pre ℓ snap suf, Ω.findAbs? aid = some A → A.entries = pre ++ [.loanShr ℓ snap] ++ suf → pre.length = idx →
      (substGSymVal gs ntc snap).hasNoSymB = true ∧
      (substGSymState gs ntc tyVarsOfReg Ω).hasSymBOrProjBorrows = false

private theorem stateRelG_findAbs?_mem_unique {Ω : SymState} {aid : AbsId} {A B : RegionAbs}
    (hfind : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hmem : B ∈ Ω.abs) (hid : B.id = aid) : B = A := by
  subst hid; rcases Ω with ⟨_, _, _, abs⟩; simp only [SymState.findAbs?] at hfind
  have hun : abs.countP (fun C => C.id == B.id) ≤ 1 := huniq; clear huniq
  induction abs with
  | nil => cases hmem
  | cons C Cs ih =>
    simp only [List.find?_cons] at hfind
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [beq_self_eq_true, Option.some.injEq] at hfind; exact hfind
    · by_cases hc : (C.id == B.id) = true
      · have hpos : 1 ≤ Cs.countP (fun X => X.id == B.id) := List.countP_pos_iff.mpr ⟨B, htl, beq_self_eq_true _⟩
        simp only [List.countP_cons, hc, ↓reduceIte] at hun; omega
      · have hcf : (C.id == B.id) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf] at hfind; simp only [List.countP_cons, hcf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hun
        exact ih htl hfind hun

private theorem stateRelG_splitProj_aux {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω : SymState} {A : RegionAbs} {e e' : AbsProjEntry}
    {pre suf repl repl' : List AbsProjEntry}
    (_hA : Ω.findAbs? A.id = some A) (_huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf)
    (he' : substGAbsProjDedup gs ntc tyVarsOfReg e = [e'])
    (hrepl : repl.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) = repl')
    (mkStep : AbsId → Nat → StateRelStep)
    (hstep : (substGRegionAbsDedup gs ntc tyVarsOfReg A).entries =
        pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) ++ [e'] ++ suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) →
      (pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)).length = (pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)).length →
      StateRelStepRel krate opaqueAdts (substGSymState gs ntc tyVarsOfReg Ω)
        (mkStep A.id (pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)).length)
        ((substGSymState gs ntc tyVarsOfReg Ω).updateAbsEntries A.id
          (pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) ++ repl' ++ suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)))) :
    StateRel krate opaqueAdts (substGSymState gs ntc tyVarsOfReg Ω)
      (substGSymState gs ntc tyVarsOfReg (Ω.updateAbsEntries A.id (pre ++ repl ++ suf))) := by
  have hent : (substGRegionAbsDedup gs ntc tyVarsOfReg A).entries =
      pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) ++ [e'] ++ suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) := by
    simp [substGRegionAbsDedup, hes, List.flatMap_append, he']
  have heq : substGSymState gs ntc tyVarsOfReg (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) =
      (substGSymState gs ntc tyVarsOfReg Ω).updateAbsEntries A.id
        (pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) ++ repl' ++ suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)) := by
    refine SymState.ext rfl rfl rfl ?_
    simp only [substGSymState, SymState.updateAbsEntries, List.map_map, Function.comp_def]
    refine List.map_congr_left fun B _ => ?_
    by_cases hid : (B.id == A.id) = true
    · simp only [substGRegionAbsDedup, hid, ↓reduceIte, List.flatMap_append, hrepl]
    · have hbf := Bool.eq_false_iff.mpr hid
      simp only [substGRegionAbsDedup, hbf, Bool.false_eq_true, ↓reduceIte]
  rw [heq]; exact .of_step (hstep hent rfl)

private theorem stateRelG_splitProj_nil {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω : SymState} {A : RegionAbs} {e : AbsProjEntry} {pre suf repl : List AbsProjEntry}
    (hA : Ω.findAbs? A.id = some A) (huniq : Ω.UniqueAbsAt A.id)
    (hes : A.entries = pre ++ [e] ++ suf)
    (he0 : substGAbsProjDedup gs ntc tyVarsOfReg e = [])
    (hrepl0 : repl.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) = []) :
    StateRel krate opaqueAdts (substGSymState gs ntc tyVarsOfReg Ω)
      (substGSymState gs ntc tyVarsOfReg (Ω.updateAbsEntries A.id (pre ++ repl ++ suf))) := by
  have heq : substGSymState gs ntc tyVarsOfReg (Ω.updateAbsEntries A.id (pre ++ repl ++ suf)) =
      substGSymState gs ntc tyVarsOfReg Ω := by
    refine SymState.ext rfl rfl rfl ?_
    simp only [substGSymState, SymState.updateAbsEntries, List.map_map, Function.comp_def]
    refine List.map_congr_left fun B hB => ?_
    by_cases hid : B.id = A.id
    · have hba := stateRelG_findAbs?_mem_unique hA huniq hB hid; subst hba
      simp [substGRegionAbsDedup, hes, List.flatMap_append, he0, hrepl0]
    · have hne : (B.id == A.id) = false := beq_false_of_ne hid; simp [hne]
  rw [heq]; exact .nil _

private theorem stateRelG_updateAbs_eq (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (aid : AbsId) (es es' : List AbsProjEntry)
    (hes : es' = es.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)) :
    substGSymState gs ntc tyVarsOfReg (Ω.updateAbsEntries aid es) =
      (substGSymState gs ntc tyVarsOfReg Ω).updateAbsEntries aid es' := by
  refine SymState.ext rfl rfl rfl ?_
  simp only [substGSymState, SymState.updateAbsEntries, List.map_map, Function.comp_def]
  refine List.map_congr_left fun A _ => ?_
  by_cases hid : (A.id == aid) = true
  · simp only [substGRegionAbsDedup, hid, ↓reduceIte, hes]
  · have hbf := Bool.eq_false_iff.mpr hid
    simp only [substGRegionAbsDedup, hbf, Bool.false_eq_true, ↓reduceIte]

private theorem dedupParentsAll_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) :
    substGSymState gs ntc tyVarsOfReg Ω.dedupParentsAll =
      (substGSymState gs ntc tyVarsOfReg Ω).dedupParentsAll := by
  refine SymState.ext rfl rfl rfl ?_
  simp [substGSymState, SymState.dedupParentsAll, substGRegionAbsDedup, List.map_map, Function.comp_def]

private theorem validSubstSymB_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω : SymState} {σ : SymId}
    (hv : Ω.ValidSubstSymB σ) : (substGSymState gs ntc tyVarsOfReg Ω).ValidSubstSymB σ := by
  intro A' hA' hcan' e' he'
  obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hA'
  have hcan : A.canEnd = false := hcan'
  obtain ⟨e, he, hm⟩ := List.mem_flatMap.mp he'
  have hve := hv A hA hcan e he
  cases e with
  | projBorrows s _ _ | symProj s _ _ _ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?] at hm
    split at hm
    · simp only [Option.toList_some, List.mem_singleton] at hm; subst hm; exact hve
    · simp at hm
  | projLoans _ _ _ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?] at hm
    split at hm
    · simp only [Option.toList_some, List.mem_singleton] at hm; subst hm; trivial
    · simp at hm
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?, Option.toList_some, List.mem_singleton] at hm
    subst hm; trivial

private theorem stateRelG_isBot_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    (substGSymVal gs ntc v).isBot = v.isBot := by
  cases v with
  | sym _ _ | symB _ _ => simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]; split <;> rfl
  | _ => simp [SymVal.isBot]

private theorem stateRelG_isLoanShr_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    (substGSymVal gs ntc v).isLoanShr = v.isLoanShr := by
  cases v with
  | sym _ _ | symB _ _ => simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]; split <;> rfl
  | _ => simp [SymVal.isLoanShr]

/-- Lower a compatible `StateRelStepRel` step under `substGSymState`. -/
theorem stateRelStepRel_substG_compat {krate : Crate} {opaqueAdts : List TypeDeclId}
    (hclosed : StateRelCrateAdtsClosed krate)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (hnoPat : ∀ vid < gs.numTypes, stateRelGIsPatternTy (gs.tySubst vid) = false)
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased) :
    ∀ {Ω Ω' : SymState} {step : StateRelStep},
      StateRelStepRel krate opaqueAdts Ω step Ω' →
      StateRelStepCompat krate opaqueAdts gs ntc tyVarsOfReg Ω step →
      StateRel krate opaqueAdts (substGSymState gs ntc tyVarsOfReg Ω) (substGSymState gs ntc tyVarsOfReg Ω')
  | _, _, _, .valToSym hread hnoLB hplain _ hty hfresh hwrite, ⟨hnbT, hnbV⟩ =>
    .of_step (valToSym_substG_plain hclosed gs ntc tyVarsOfReg hnoPat hread hnoLB hplain
      (hnbV _ hread) hnbT hty hfresh hwrite)
  | _, _, _, .weakenToBot hread hnb hns _ hty hwrite, hcompat => by
    have hw' := write?_substGSymHole gs ntc tyVarsOfReg hwrite; rw [substGSymVal_bot] at hw'
    exact .of_step (.weakenToBot (read?_substGSymHole gs ntc tyVarsOfReg hread)
      (by simpa [SymHole.insideBorrowMut] using hnb) (by simpa [SymHole.insideLoanShr] using hns)
      (hcompat _ hread) (valMatchesErasedTy_substGSymVal hclosed ntc hnoPat 32 _ _ hty) hw')
  | _, _, _, .substSymB hbound hfresh hvalid, ⟨hbc, hloc, han, habs⟩ => by
    rw [stateRelG_substGSymState_substSymB gs ntc tyVarsOfReg _ _ _
      (fun x v hx => (hloc x v hx).1) (fun x v hx => (hloc x v hx).2)
      (fun u v hu => (han u v hu).1) (fun u v hu => (han u v hu).2)
      (fun A hA e he => by cases e <;> first | exact (habs A hA _ he).1 | trivial)
      (fun A hA e he => by cases e <;> first | exact (habs A hA _ he).2 | trivial)]
    exact .of_step (.substSymB hbc (symFresh_substGSymState gs ntc tyVarsOfReg hfresh)
      (validSubstSymB_substGSymState gs ntc tyVarsOfReg hvalid))
  | _, _, _, .moveToAnon hread hnoOut hnotBot hnb hns hfresh hty hwrite, _ => by
    have hw' := write?_substGSymHole gs ntc tyVarsOfReg hwrite; rw [substGSymVal_bot] at hw'
    rw [setAnon_substGSymState]
    exact .of_step (.moveToAnon (read?_substGSymHole gs ntc tyVarsOfReg hread)
      (by simpa using hnoOut) (by rw [stateRelG_isBot_substGSymVal]; exact hnotBot)
      (by simpa [SymHole.insideBorrowMut] using hnb) (by simpa [SymHole.insideLoanShr] using hns)
      ((anonFresh_substGSymState_iff gs ntc tyVarsOfReg _ _).mpr hfresh)
      (valMatchesErasedTy_substGSymVal hclosed ntc hnoPat 32 _ _ hty) hw')
  | _, _, _, .eraseAnon hlook _, hcompat => by
    rw [eraseAnon_substGSymState]
    exact .of_step (.eraseAnon (by simp [getAnon?_substGSymState, hlook]) (hcompat _ hlook))
  | Ω, _, _, .eraseAllAnons hclean, hcompat => by
    refine .of_step (.eraseAllAnons ?_); subst hclean; refine SymState.ext rfl ?_ rfl rfl; apply Std.ExtTreeMap.ext_getElem?; intro k
    change (substGSymState gs ntc tyVarsOfReg { Ω with anons := _ }).anons[k]? = _; simp only [substGSymState, Std.ExtTreeMap.getElem?_map]
    rw [foldl_erase_getElem?_sr SymVal.hasNoLoansOrBorrows Ω.anons.toList Ω.anons Ω.anons k (fun u v hu => (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hu)]
    rw [foldl_erase_getElem?_sr SymVal.hasNoLoansOrBorrows (Ω.anons.map fun _ v => substGSymVal gs ntc v).toList
      (Ω.anons.map fun _ v => substGSymVal gs ntc v) (Ω.anons.map fun _ v => substGSymVal gs ntc v) k (fun _ _ hu => Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hu)]
    have hany : (Ω.anons.map (fun _ v => substGSymVal gs ntc v)).toList.any (fun (u, v) => u == k && v.hasNoLoansOrBorrows) =
        Ω.anons.toList.any (fun (u, v) => u == k && v.hasNoLoansOrBorrows) := by
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]; constructor
      · rintro ⟨⟨u, v'⟩, hm, rfl, hnl⟩; have hg := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mp hm; rw [Std.ExtTreeMap.getElem?_map] at hg
        cases hu : Ω.anons[u]? with | none => simp [hu] at hg | some v => simp only [hu, Option.map_some, Option.some.injEq] at hg; subst hg; exact ⟨(u, v), (Ω.getAnon?_eq_some_iff_mem_toList u v).mp hu, rfl, (hcompat u v hu) ▸ hnl⟩
      · rintro ⟨⟨u, v⟩, hm, rfl, hnl⟩; have hu := (Ω.getAnon?_eq_some_iff_mem_toList u v).mpr hm
        exact ⟨(u, substGSymVal gs ntc v), Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr (by rw [Std.ExtTreeMap.getElem?_map, (by simpa [SymState.getAnon?] using hu : Ω.anons[u]? = some v)]; rfl), rfl, (hcompat u v hu).symm ▸ hnl⟩
    rw [hany]; cases Ω.anons.toList.any _ <;> simp [Std.ExtTreeMap.getElem?_map]
  | _, _, _, .freshMutLoanAbs (v := v) (ty? := ty?) (ty := ty) (ℓ_new := ℓ_new) (aid := aid) (regions := regions)
      hread hphys hns hplain hty _ hmatch hnoEr hfl hfa hwrite, ⟨hnbV, hnbNone, hnbSome⟩ => by
    have hnbT : (gs.substSymTy ntc ty).hasBorrows = false := by cases ty? with | none => exact (hnbNone _ rfl _ hread hty).1 | some t => simp only [Option.orElse_some, Option.some.injEq] at hty; subst hty; exact hnbSome _ rfl
    have hty' : (ty?.map (gs.substSymTy ntc)).orElse (fun _ => (substGSymVal gs ntc v).ty?) = some (gs.substSymTy ntc ty) := by
      cases ty? with | none => simp only [Option.orElse_none] at hty ⊢; exact (hnbNone _ rfl _ hread hty).2 | some t => simp only [Option.orElse_some, Option.some.injEq] at hty; subst hty; rfl
    have hw' := write?_substGSymHole gs ntc tyVarsOfReg hwrite; rw [substGSymVal_loanMut] at hw'
    have hAbs : substGRegionAbsDedup gs ntc tyVarsOfReg { id := aid, regions := regions, entries := [.borrowMut ℓ_new (.ignored ty)] } =
        { id := aid, regions := mapRegionDedup gs tyVarsOfReg regions, entries := [.borrowMut ℓ_new (.ignored (gs.substSymTy ntc ty))] } := by
      simp [substGRegionAbsDedup, substGAbsProjDedup, substGAbsProjDedup?, substGSymVal_ignored]
    rw [pushAbs_substGSymState, hAbs]
    exact .of_step (.freshMutLoanAbs (read?_substGSymHole gs ntc tyVarsOfReg hread) (by simp [hphys]) (by simpa [SymHole.insideLoanShr] using hns)
      (stateRelG_isPlain_of_noBor gs ntc hplain (hnbV _ hread)) hty' hnbT (valMatchesErasedTy_substGSymVal hclosed ntc hnoPat 32 _ _ hmatch)
      (stateRelG_mapRegionDedup_all_ne_erased hreg tyVarsOfReg _) ((loanFresh_substGSymState_iff gs ntc tyVarsOfReg _ _).mpr hfl) ((absIdFresh_substGSymState_iff gs ntc tyVarsOfReg _ _).mpr hfa) hw')
  | _, _, _, .reborrowMutBorAbs (v := v) (ty? := ty?) (ty := ty) (ℓ₀ := ℓ₀) (ℓ_new := ℓ_new) (aid := aid) (regions := regions)
      hread hns hnoBot hty _ hmatch hnoEr hfl hfa hwrite, ⟨hcompat, htyNone⟩ => by
    have hty' : (ty?.map (gs.substSymTy ntc)).orElse (fun _ => (substGSymVal gs ntc v).ty?) = some (gs.substSymTy ntc ty) := by
      cases ty? with | none => simp only [Option.orElse_none] at hty ⊢; exact htyNone _ _ _ rfl hread hty | some t => simp only [Option.orElse_some, Option.some.injEq] at hty; subst hty; rfl
    have hw' := write?_substGSymHole gs ntc tyVarsOfReg hwrite; rw [substGSymVal_borrowMut] at hw'
    have hAbs : substGRegionAbsDedup gs ntc tyVarsOfReg { id := aid, regions := regions, entries := [.borrowMut ℓ₀ (.ignored ty), .loanMut ℓ_new ty] } =
        { id := aid, regions := mapRegionDedup gs tyVarsOfReg regions, entries := [.borrowMut ℓ₀ (.ignored (gs.substSymTy ntc ty)), .loanMut ℓ_new (gs.substSymTy ntc ty)] } := by
      simp [substGRegionAbsDedup, substGAbsProjDedup, substGAbsProjDedup?, substGSymVal_ignored]
    rw [pushAbs_substGSymState, hAbs]
    exact .of_step (.reborrowMutBorAbs (by simpa [substGSymVal_borrowMut] using read?_substGSymHole gs ntc tyVarsOfReg hread)
      (by simpa [SymHole.insideLoanShr] using hns) (by simpa using hnoBot) hty' (hcompat _ _ _ hread hty) (valMatchesErasedTy_substGSymVal hclosed ntc hnoPat 32 _ _ hmatch)
      (stateRelG_mapRegionDedup_all_ne_erased hreg tyVarsOfReg _) ((loanFresh_substGSymState_iff gs ntc tyVarsOfReg _ _).mpr hfl) ((absIdFresh_substGSymState_iff gs ntc tyVarsOfReg _ _).mpr hfa) hw')
  | _, _, _, .reborrowMutLoanAbs hread hphys hns _ hnoEr hfl hfa hwrite, hcompat => by
    have hw' := write?_substGSymHole gs ntc tyVarsOfReg hwrite; rw [substGSymVal_loanMut] at hw'; rw [pushAbs_substGSymState]
    simpa [substGRegionAbsDedup, substGAbsProjDedup, substGAbsProjDedup?] using
      StateRel.of_step (.reborrowMutLoanAbs (by simpa [substGSymVal_loanMut] using read?_substGSymHole gs ntc tyVarsOfReg hread)
        (by simp [hphys]) (by simpa [SymHole.insideLoanShr] using hns) (hcompat _ _ hread) (stateRelG_mapRegionDedup_all_ne_erased hreg tyVarsOfReg _)
        ((loanFresh_substGSymState_iff gs ntc tyVarsOfReg _ _).mpr hfl) ((absIdFresh_substGSymState_iff gs ntc tyVarsOfReg _ _).mpr hfa) hw')
  | _, _, _, .freshSharedLoan hread hphys hns hnls hnl hnb hnr hni _ hfl hwrite, hcompat => by
    have hw' := write?_substGSymHole gs ntc tyVarsOfReg hwrite; rw [substGSymVal_loanShr] at hw'
    exact .of_step (.freshSharedLoan (read?_substGSymHole gs ntc tyVarsOfReg hread) (by simp [hphys]) (by simpa [SymHole.insideLoanShr] using hns)
      (by rw [stateRelG_isLoanShr_substGSymVal]; exact hnls) (by simp [hnl]) (by simp [hnb]) (by simp [hnr]) (by simp [hni])
      (hcompat _ hread) ((loanFresh_substGSymState_iff gs ntc tyVarsOfReg _ _).mpr hfl) hw')
  | _, _, _, .freshSharedBorrow hread hfa hty, _ => by
    rw [setAnon_substGSymState]; simpa [substGSymVal_borrowShr] using
      StateRel.of_step (.freshSharedBorrow (by simpa [substGSymVal_loanShr] using read?_substGSymHole gs ntc tyVarsOfReg hread)
        ((anonFresh_substGSymState_iff gs ntc tyVarsOfReg _ _).mpr hfa) (valMatchesErasedTy_substGSymVal hclosed ntc hnoPat 32 _ _ hty))
  | _, _, _, .splitProjTuple hA huniq hes hlen hsp, hcompat => by
    rcases hcompat _ _ _ _ _ hA hes hlen hsp with ⟨he0, hrep0⟩ | ⟨e', repl', he', hsp', hrep'⟩
    · exact stateRelG_splitProj_nil gs ntc tyVarsOfReg hA huniq hes he0 hrep0
    · exact stateRelG_splitProj_aux gs ntc tyVarsOfReg hA huniq hes he' hrep' _ fun hent hlen' =>
        .splitProjTuple (A := substGRegionAbsDedup gs ntc tyVarsOfReg _) (by simp [findAbs?_substGSymState, hA]) ((uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg _ _).mpr huniq) hent hlen' hsp'
  | _, _, _, .splitProjAdt hA huniq hes hlen hsp, hcompat => by
    rcases hcompat _ _ _ _ _ hA hes hlen hsp with ⟨he0, hrep0⟩ | ⟨e', repl', he', hsp', hrep'⟩
    · exact stateRelG_splitProj_nil gs ntc tyVarsOfReg hA huniq hes he0 hrep0
    · exact stateRelG_splitProj_aux gs ntc tyVarsOfReg hA huniq hes he' hrep' _ fun hent hlen' =>
        .splitProjAdt (A := substGRegionAbsDedup gs ntc tyVarsOfReg _) (by simp [findAbs?_substGSymState, hA]) ((uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg _ _).mpr huniq) hent hlen' hsp'
  | _, _, _, .splitProjRegions (R₁ := R₁) (R₂ := R₂) hA huniq hes hlen hsp, hcompat => by
    rcases hcompat _ _ _ _ _ hA hes hlen hsp with ⟨he0, hrep0⟩ | ⟨e', repl', he', hsp', hrep'⟩
    · exact stateRelG_splitProj_nil gs ntc tyVarsOfReg hA huniq hes he0 hrep0
    · exact stateRelG_splitProj_aux gs ntc tyVarsOfReg hA huniq hes he' hrep'
        (fun a i => .splitProjRegions a i (restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₁) (e'.ty?.getD .never)) (restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₂) (e'.ty?.getD .never)))
        fun hent hlen' => .splitProjRegions (A := substGRegionAbsDedup gs ntc tyVarsOfReg _) (by simp [findAbs?_substGSymState, hA]) ((uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg _ _).mpr huniq) hent hlen' hsp'
  | Ω, _, _, .mergeAbs (A₁ := A₁) (A₂ := A₂) (A_merged := A_m) hA₁ hA₂ hne hu₁ hu₂ ⟨hr1, hr2⟩ hf hmerge hmut hnup hdmut hdshr,
      ⟨A₁', A₂', hfa₁', hfa₂', hmc⟩ => by
    rw [hA₁] at hfa₁'; injection hfa₁' with e1; subst e1
    rw [hA₂] at hfa₂'; injection hfa₂' with e2; subst e2
    rw [pushAbs_substGSymState, dedupParentsAll_substGSymState, rewriteParentAll_substGSymState, rewriteParentAll_substGSymState, removeAbs_substGSymState, removeAbs_substGSymState]
    exact .of_step (.mergeAbs (A₁ := substGRegionAbsDedup gs ntc tyVarsOfReg A₁)
      (A₂ := substGRegionAbsDedup gs ntc tyVarsOfReg A₂) (A_merged := substGRegionAbsDedup gs ntc tyVarsOfReg A_m)
      (by simp [findAbs?_substGSymState, hA₁]) (by simp [findAbs?_substGSymState, hA₂])
      hne ((uniqueAbsAt_substGSymState_iff _ _ _ _ _).mpr hu₁) ((uniqueAbsAt_substGSymState_iff _ _ _ _ _).mpr hu₂)
      ⟨by simpa using hr1, by simpa using hr2⟩ (by simpa [removeAbs_substGSymState] using (absIdFresh_substGSymState_iff _ _ _ _ _).mpr hf)
      (mergeAbs_substGRegionAbsDedup gs ntc tyVarsOfReg hreg hmerge hmc.1 hmc.2)
      ⟨fun ℓ h1 h2 => by simpa using hmut.1 ℓ (by simpa using h1) (by simpa using h2),
       fun ℓ h1 h2 => by simpa using hmut.2 ℓ (by simpa using h1) (by simpa using h2)⟩
      ⟨stateRelG_hasUncancProj_substGRegionAbsDedup gs ntc tyVarsOfReg hnup.1, stateRelG_hasUncancProj_substGRegionAbsDedup gs ntc tyVarsOfReg hnup.2⟩
      (fun ℓ h1 h2 => let ⟨hfℓ, hncℓ⟩ := hdmut ℓ (by simpa using h1) (by simpa using h2)
        ⟨by simpa [removeAbs_substGSymState] using (loanFresh_substGSymState_iff _ _ _ _ _).mpr hfℓ, by simpa using hncℓ⟩)
      (fun ℓ h1 h2 hc => by
        rw [← removeAbs_substGSymState, ← removeAbs_substGSymState, containsLoanShr_substGSymState_iff] at hc
        exact hdshr ℓ ((containsBorrowShrRes_substGRegionAbsDedup_iff _ _ _ _ _).mp h1)
          (Bool.eq_false_iff.mpr fun ht => by rw [(containsBorrowShrRes_substGRegionAbsDedup_iff _ _ _ _ _).mpr ht] at h2; cases h2) hc))
  | Ω, _, _, .mergeParentChild (A₁ := A₁) (A₂ := A₂) (A_merged := A_m) hA₁ hA₂ hne hch hnr hu₁ hu₂ hnb hnoInd hf hmerge hmut hnup hdmut hdshr,
      ⟨A₁', A₂', hfa₁', hfa₂', hmc⟩ => by
    rw [hA₁] at hfa₁'; injection hfa₁' with e1; subst e1
    rw [hA₂] at hfa₂'; injection hfa₂' with e2; subst e2
    rw [pushAbs_substGSymState, dedupParentsAll_substGSymState, rewriteParentAll_substGSymState, rewriteParentAll_substGSymState, removeAbs_substGSymState, removeAbs_substGSymState]
    exact .of_step (.mergeParentChild (A₁ := substGRegionAbsDedup gs ntc tyVarsOfReg A₁)
      (A₂ := substGRegionAbsDedup gs ntc tyVarsOfReg A₂) (A_merged := substGRegionAbsDedup gs ntc tyVarsOfReg A_m)
      (by simp [findAbs?_substGSymState, hA₁]) (by simp [findAbs?_substGSymState, hA₂])
      hne (by simpa [substGRegionAbsDedup] using hch) (by simpa [substGRegionAbsDedup] using hnr)
      ((uniqueAbsAt_substGSymState_iff _ _ _ _ _).mpr hu₁) ((uniqueAbsAt_substGSymState_iff _ _ _ _ _).mpr hu₂)
      (by simpa using hnb) (by simpa [substGRegionAbsDedup] using hnoInd) (by simpa [removeAbs_substGSymState] using (absIdFresh_substGSymState_iff _ _ _ _ _).mpr hf)
      (by simpa [substGRegionAbsDedup] using mergeAbs_substGRegionAbsDedup gs ntc tyVarsOfReg hreg hmerge hmc.1 hmc.2)
      ⟨fun ℓ h1 h2 => by simpa using hmut.1 ℓ (by simpa using h1) (by simpa using h2),
       fun ℓ h1 h2 => by simpa using hmut.2 ℓ (by simpa using h1) (by simpa using h2)⟩
      (stateRelG_hasUncancProj_substGRegionAbsDedup gs ntc tyVarsOfReg hnup)
      (fun ℓ h1 h2 => let ⟨hfℓ, hncℓ⟩ := hdmut ℓ (by simpa using h1) (by simpa using h2)
        ⟨by simpa [removeAbs_substGSymState] using (loanFresh_substGSymState_iff _ _ _ _ _).mpr hfℓ, by simpa using hncℓ⟩)
      (fun ℓ h1 h2 hc => by
        rw [← removeAbs_substGSymState, ← removeAbs_substGSymState, containsLoanShr_substGSymState_iff] at hc
        exact hdshr ℓ ((containsBorrowShrRes_substGRegionAbsDedup_iff _ _ _ _ _).mp h1)
          (Bool.eq_false_iff.mpr fun ht => by rw [(containsBorrowShrRes_substGRegionAbsDedup_iff _ _ _ _ _).mpr ht] at h2; cases h2) hc))
  | Ω, _, _, .absEndSharedLoanDrop (A := A) (ℓ := ℓ) (snap := snap) (pre := pre) (suf := suf)
      hA huniq hes hlen hnb hdrop hfr hback hnoSymB, hcompat => by
    have hupd := stateRelG_updateAbs_eq gs ntc tyVarsOfReg Ω A.id (pre ++ suf)
      (pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) ++ suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)) (by simp [List.flatMap_append])
    have hsb0 := (hcompat _ _ _ _ _ hA hes hlen).2
    have hsb_upd : (substGSymState gs ntc tyVarsOfReg (Ω.updateAbsEntries A.id (pre ++ suf))).hasSymBOrProjBorrows = false := by
      rw [hupd]
      have hsub : ∀ e ∈ pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) ++ suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg),
          e ∈ (substGRegionAbsDedup gs ntc tyVarsOfReg A).entries := fun e he => by
        simp only [substGRegionAbsDedup, hes, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_append] at he ⊢
        rcases he with h1 | h2
        · exact .inl (.inl h1)
        · exact .inr h2
      dsimp only [SymState.hasSymBOrProjBorrows, SymState.updateAbsEntries] at hsb0 ⊢
      simp only [Bool.or_eq_false_iff, List.any_eq_false] at hsb0 ⊢
      refine ⟨⟨hsb0.1.1, hsb0.1.2⟩, fun B hB => ?_⟩
      simp only [List.mem_map] at hB
      rcases hB with ⟨B₀, hB₀, rfl⟩
      split
      · rename_i hid
        have hB₀_eq : B₀ = substGRegionAbsDedup gs ntc tyVarsOfReg A := by
          have hu' := (uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg Ω A.id).mpr huniq
          exact stateRelG_findAbs?_mem_unique (by simp [findAbs?_substGSymState, hA]) hu' hB₀
            (by simpa [substGRegionAbsDedup_id] using beq_iff_eq.mp hid)
        subst hB₀_eq; intro hbad
        obtain ⟨e, he, hbad'⟩ := List.any_eq_true.mp hbad
        exact (hsb0.2 _ hB₀) (List.any_eq_true.mpr ⟨e, hsub e he, hbad'⟩)
      · exact hsb0.2 B₀ hB₀
    rw [hupd]
    exact .of_step (.absEndSharedLoanDrop (A := substGRegionAbsDedup gs ntc tyVarsOfReg A) (ℓ := ℓ)
      (snap := substGSymVal gs ntc snap) (pre := pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg))
      (suf := suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)) (by simp [findAbs?_substGSymState, hA])
      ((uniqueAbsAt_substGSymState_iff _ _ _ _ _).mpr huniq)
      (by simp [substGRegionAbsDedup, hes, List.flatMap_append, substGAbsProjDedup, substGAbsProjDedup?]) rfl
      (by rwa [containsBorrowShrRes_substGSymState_iff])
      (stateRelG_isShrDropVal_of_noSymB gs ntc hdrop (hcompat _ _ _ _ _ hA hes hlen).1)
      (by rw [substGRegionAbsDedup_id, ← hupd, loanFresh_substGSymState_iff]; exact hfr)
      (fun ℓ₂ hm => by
        rw [shrBorrowsInVal_substGSymVal] at hm
        rw [substGRegionAbsDedup_id, ← hupd]
        exact ⟨(containsLoanShr_substGSymState_iff _ _ _ _ _).mpr (hback ℓ₂ hm).1,
          fun hsb => False.elim (Bool.false_ne_true (hsb_upd ▸ hsb))⟩)
      hsb0)
  | Ω, _, _, .absEndDupSharedBorrow (A := A) (ℓ := ℓ) (ty₁ := ty₁) (ty₂ := ty₂) (pre := pre) (suf := suf)
      hA huniq hes _ hls, _ => by
    have hupd := stateRelG_updateAbs_eq gs ntc tyVarsOfReg Ω A.id (pre ++ [.borrowShr ℓ ty₁] ++ suf)
      (pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) ++ [.borrowShr ℓ (gs.substSymTy ntc ty₁)] ++ suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg))
      (by simp [List.flatMap_append, substGAbsProjDedup, substGAbsProjDedup?])
    rw [hupd]
    exact .of_step (.absEndDupSharedBorrow (A := substGRegionAbsDedup gs ntc tyVarsOfReg A) (ℓ := ℓ)
      (ty₁ := gs.substSymTy ntc ty₁) (ty₂ := gs.substSymTy ntc ty₂)
      (pre := pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)) (suf := suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg))
      (by simp [findAbs?_substGSymState, hA]) ((uniqueAbsAt_substGSymState_iff _ _ _ _ _).mpr huniq)
      (by simp [substGRegionAbsDedup, hes, List.flatMap_append, substGAbsProjDedup, substGAbsProjDedup?]) rfl
      ((containsLoanShr_substGSymState_iff _ _ _ _ _).mpr hls))
  | _, _, _, .absPerm (A := A) hA huniq hperm, _ => by
    rw [stateRelG_updateAbs_eq gs ntc tyVarsOfReg _ _ _ _ rfl]
    exact .of_step (.absPerm (A := substGRegionAbsDedup gs ntc tyVarsOfReg A)
      (by simp [findAbs?_substGSymState, hA])
      ((uniqueAbsAt_substGSymState_iff _ _ _ _ _).mpr huniq) (perm_flatMap_sr _ hperm))
  | _, _, _, .clearAbs (A := A) hA huniq hem hpar hce hnw, _ => by
    rw [removeAbs_substGSymState]
    exact .of_step (.clearAbs (A := substGRegionAbsDedup gs ntc tyVarsOfReg A)
      (by simp [findAbs?_substGSymState, hA])
      ((uniqueAbsAt_substGSymState_iff _ _ _ _ _).mpr huniq)
      (by simp [substGRegionAbsDedup, hem]) (by simp [substGRegionAbsDedup, hpar]) hce
      (fun C' hC' => by
        simp only [substGSymState, List.mem_map] at hC'
        obtain ⟨C, hC, rfl⟩ := hC'; simpa [substGRegionAbsDedup] using hnw C hC))
  | _, _, _, .pushEmptyAbs hfr _, _ => by
    rw [pushAbs_substGSymState]
    exact .of_step (.pushEmptyAbs ((absIdFresh_substGSymState_iff _ _ _ _ _).mpr hfr)
      (stateRelG_mapRegionDedup_all_ne_erased hreg tyVarsOfReg _))
  | _, _, _, .substLoan hfr hv hns, _ => by
    rw [substGSymState_substLoan]
    exact .of_step (.substLoan ((loanFresh_substGSymState_iff _ _ _ _ _).mpr hfr)
      ((validSubstLoan_substGSymState_iff _ _ _ _ _).mpr hv)
      (by simp [getStaticLoan?_substGSymState, hns]))

/-- Lift a polymorphic `StateRel` derivation whose steps satisfy `StateRelStepCompat` to
    the instantiated `substGSymState`. -/
theorem stateRel_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (hclosed : StateRelCrateAdtsClosed krate)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (hnoPat : ∀ vid < gs.numTypes, stateRelGIsPatternTy (gs.tySubst vid) = false)
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased) :
    ∀ {Ω₀ Ω₁ : SymState},
      StateRel krate opaqueAdts Ω₀ Ω₁ →
      (∀ Ω Ω' step, StateRelStepRel krate opaqueAdts Ω step Ω' →
        StateRelStepCompat krate opaqueAdts gs ntc tyVarsOfReg Ω step) →
      StateRel krate opaqueAdts (substGSymState gs ntc tyVarsOfReg Ω₀) (substGSymState gs ntc tyVarsOfReg Ω₁)
  | _, _, .nil _, _ => .nil _
  | _, _, .cons _ hstep hrest, hc =>
    .trans (stateRelStepRel_substG_compat hclosed gs ntc tyVarsOfReg hnoPat hreg hstep (hc _ _ _ hstep))
      (stateRel_substGSymState hclosed gs ntc tyVarsOfReg hnoPat hreg hrest hc)
  | _, _, .trans h₁ h₂, hc =>
    .trans (stateRel_substGSymState hclosed gs ntc tyVarsOfReg hnoPat hreg h₁ hc)
      (stateRel_substGSymState hclosed gs ntc tyVarsOfReg hnoPat hreg h₂ hc)

/-- Lift multi-branch `JoinBranches` under `substGSymState`. -/
theorem joinBranches_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (hclosed : StateRelCrateAdtsClosed krate)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (hnoPat : ∀ vid < gs.numTypes, stateRelGIsPatternTy (gs.tySubst vid) = false)
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased)
    {branches : List SymState} {Ω_join : SymState}
    (hj : JoinBranches krate opaqueAdts branches Ω_join)
    (hc : ∀ Ω Ω' step, StateRelStepRel krate opaqueAdts Ω step Ω' →
      StateRelStepCompat krate opaqueAdts gs ntc tyVarsOfReg Ω step) :
    JoinBranches krate opaqueAdts (branches.map (substGSymState gs ntc tyVarsOfReg))
      (substGSymState gs ntc tyVarsOfReg Ω_join) := by
  intro Ω' hmem
  obtain ⟨Ω, hΩ, rfl⟩ := List.mem_map.mp hmem
  exact stateRel_substGSymState hclosed gs ntc tyVarsOfReg hnoPat hreg (hj Ω hΩ) hc

end StateRelStepLowering

/-! ## Section 3: $N$-Variant `ExpandSymEnum` Fan-Out (`expandSym` → `expandSym` / `expandSymB`) -/

section ExpandSymEnumFanout

def stateRelGSubstAbsEntryIdx (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (A : RegionAbs) (idx : Nat) : Nat :=
  ((A.entries.take idx).flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)).length

def stateRelGSubstSymLoanTargetInState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) : SymLoanTarget → SymLoanTarget
  | .symHole h => .symHole (substGSymHole gs ntc h)
  | .absHole aid idx C =>
    match Ω.findAbs? aid with
    | some A => .absHole aid (stateRelGSubstAbsEntryIdx gs ntc tyVarsOfReg A idx) (substGSymValCtx gs ntc C)
    | none => .absHole aid idx (substGSymValCtx gs ntc C)

private theorem stateRelG_substGSymVal_mkSym (gs : GenSubst) (ntc : Nat) (σ : SymId) (ty : SymTy) :
    substGSymVal gs ntc (SymVal.mkSym σ ty) = SymVal.mkSym σ (gs.substSymTy ntc ty) := by
  dsimp only [SymVal.mkSym]; split
  · rw [substGSymVal_symB]; rfl
  · rw [substGSymVal_sym]; rfl

private theorem stateRelG_loanVal?_subst (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {e : AbsProjEntry} {v_root : SymVal} (hv : e.loanVal? = some v_root) :
    ∃ e', substGAbsProjDedup gs ntc tyVarsOfReg e = [e'] ∧ e'.loanVal? = some (substGSymVal gs ntc v_root) := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => simp [AbsProjEntry.loanVal?] at hv
  | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
    simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv; subst hv; exact ⟨_, rfl, by simp [AbsProjEntry.loanVal?]⟩

private theorem stateRelG_getElem?_flatMap_singleton {α β : Type} :
    ∀ (xs : List α) (f : α → List β) {idx : Nat} {a : α} {b : β},
      xs[idx]? = some a → f a = [b] → (xs.flatMap f)[((xs.take idx).flatMap f).length]? = some b
  | [], _, _, _, _, h, _ => by simp at h
  | x :: xs, f, 0, a, b, h, hf => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [hf]
  | x :: xs, f, idx + 1, a, b, h, hf => by
    simp only [List.getElem?_cons_succ] at h; have ih := stateRelG_getElem?_flatMap_singleton xs f h hf
    simp only [List.flatMap_cons, List.take_succ_cons, List.length_append]; rw [List.getElem?_append_right (Nat.le_add_right _ _)]; simpa [Nat.add_sub_cancel_left] using ih

theorem stateRelG_read?_substGSymLoanTargetInState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω : SymState} {t : SymLoanTarget} {v : SymVal}
    (hread : t.read? Ω = some v) :
    (stateRelGSubstSymLoanTargetInState gs ntc tyVarsOfReg Ω t).read? (substGSymState gs ntc tyVarsOfReg Ω) =
      some (substGSymVal gs ntc v) := by
  cases t with
  | symHole h => simpa [stateRelGSubstSymLoanTargetInState, SymLoanTarget.read?] using read?_substGSymHole gs ntc tyVarsOfReg hread
  | absHole aid idx C =>
    simp only [SymLoanTarget.read?] at hread; cases hfa : Ω.findAbs? aid with
    | none => simp [hfa] at hread
    | some A =>
      simp only [hfa] at hread; cases hget : A.entries[idx]? with
      | none => simp [hget] at hread
      | some e =>
        simp only [hget, Option.bind_eq_some_iff] at hread; obtain ⟨v_root, hv_root, hex⟩ := hread
        obtain ⟨e', hfe', hv'⟩ := stateRelG_loanVal?_subst gs ntc tyVarsOfReg hv_root
        have hget' := stateRelG_getElem?_flatMap_singleton A.entries (substGAbsProjDedup gs ntc tyVarsOfReg) hget hfe'
        simp only [stateRelGSubstSymLoanTargetInState, hfa, SymLoanTarget.read?, findAbs?_substGSymState,
          Option.map_some, substGRegionAbsDedup, stateRelGSubstAbsEntryIdx, hget', hv', Option.bind_some]
        exact substGSymVal_extract? gs ntc hex

private theorem sr_list_set_append_add {α : Type} :
    ∀ (l₁ l₂ : List α) (k : Nat) (a : α), (l₁ ++ l₂).set (l₁.length + k) a = l₁ ++ l₂.set k a
  | [], _, _, _ => by simp
  | _ :: l₁, l₂, k, a => by simp [List.length_cons, Nat.add_right_comm, List.set_cons_succ, sr_list_set_append_add l₁ l₂ k a]

private theorem sr_flatMap_set_singleton {α β : Type} :
    ∀ (xs : List α) (f : α → List β) {idx : Nat} {a a_new : α} {b b_new : β},
      xs[idx]? = some a → f a = [b] → f a_new = [b_new] →
      (xs.flatMap f).set ((xs.take idx).flatMap f).length b_new = (xs.set idx a_new).flatMap f
  | [], _, _, _, _, _, _, h, _, _ => by simp at h
  | x :: xs, f, 0, a, a_new, b, b_new, h, hfa, hfnew => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [hfa, hfnew]
  | x :: xs, f, idx + 1, a, a_new, b, b_new, h, hfa, hfnew => by
    simp only [List.getElem?_cons_succ] at h; have ih := sr_flatMap_set_singleton xs f h hfa hfnew
    simp only [List.flatMap_cons, List.take_succ_cons, List.length_append, List.set_cons_succ]; rw [sr_list_set_append_add, ih]

private def srMatchPlugAbs (e : AbsProjEntry) (v_plug : SymVal) : Option AbsProjEntry :=
  match e, v_plug with
  | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty') | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
  | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap') | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
  | _, _ => none

private theorem sr_replaceWithVal?_nonHole {Ω : SymState} {aid : AbsId} {idx : Nat} {C : SymValCtx} {w : SymVal} (hne : C ≠ .hole) :
    (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω w =
      match Ω.findAbs? aid with | none => none | some A => match A.entries[idx]? with
        | none => none | some e => match e.loanVal? with
          | none => none | some v_root => if (C.extract? v_root).isSome then
              (srMatchPlugAbs e (C.plug w)).map fun e' => Ω.updateAbsEntries aid (A.entries.set idx e') else none := by
  cases C <;> first | exact absurd rfl hne | rfl

theorem stateRelG_replaceWithVal?_substGSymLoanTargetInState_nonTop (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω Ω' : SymState} {t : SymLoanTarget} {w : SymVal}
    (hnonTop : t.isNonTopAbsHole = true) (hrep : t.replaceWithVal? Ω w = some Ω') :
    (stateRelGSubstSymLoanTargetInState gs ntc tyVarsOfReg Ω t).replaceWithVal?
        (substGSymState gs ntc tyVarsOfReg Ω) (substGSymVal gs ntc w) =
      some (substGSymState gs ntc tyVarsOfReg Ω') := by
  cases t with
  | symHole h => simpa [stateRelGSubstSymLoanTargetInState, SymLoanTarget.replaceWithVal?] using write?_substGSymHole gs ntc tyVarsOfReg hrep
  | absHole aid idx C =>
    have hne : C ≠ .hole := fun hc => by subst hc; simp [SymLoanTarget.isNonTopAbsHole] at hnonTop
    have hne' : substGSymValCtx gs ntc C ≠ .hole := by cases C; exact absurd rfl hne; all_goals (intro h; cases h)
    rw [sr_replaceWithVal?_nonHole hne] at hrep
    cases hfa : Ω.findAbs? aid with
    | none => simp [hfa] at hrep
    | some A =>
      simp only [hfa] at hrep; cases hget : A.entries[idx]? with
      | none => simp [hget] at hrep
      | some e =>
        simp only [hget] at hrep; cases hv : e.loanVal? with
        | none => simp [hv] at hrep
        | some v_root =>
          simp only [hv] at hrep; split at hrep <;> try contradiction
          rename_i hex; obtain ⟨v_mid, hv_mid⟩ := Option.isSome_iff_exists.mp hex
          have hex' : ((substGSymValCtx gs ntc C).extract? (substGSymVal gs ntc v_root)).isSome = true := by simp [substGSymVal_extract? gs ntc hv_mid]
          simp only [Option.map_eq_some_iff] at hrep; rcases hrep with ⟨e_new, he_new, rfl⟩
          have hplug : ∃ e' e_new', substGAbsProjDedup gs ntc tyVarsOfReg e = [e'] ∧ substGAbsProjDedup gs ntc tyVarsOfReg e_new = [e_new'] ∧
              e'.loanVal? = some (substGSymVal gs ntc v_root) ∧ srMatchPlugAbs e' (substGSymVal gs ntc (C.plug w)) = some e_new' := by
            cases e with
            | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => simp [AbsProjEntry.loanVal?] at hv
            | loanMut _ _ | borrowMut _ _ | loanShr _ _ | borrowShr _ _ =>
              simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv; subst hv
              cases hpw : C.plug w <;> simp [hpw, srMatchPlugAbs] at he_new
              all_goals (subst he_new; exact ⟨_, _, rfl, rfl, by simp [AbsProjEntry.loanVal?], by simp [srMatchPlugAbs]⟩)
          obtain ⟨e', e_new', hfe', hfe_new', hv', hm'⟩ := hplug
          have hget' := stateRelG_getElem?_flatMap_singleton A.entries (substGAbsProjDedup gs ntc tyVarsOfReg) hget hfe'
          simp only [stateRelGSubstSymLoanTargetInState, hfa]; rw [sr_replaceWithVal?_nonHole hne']
          simp only [findAbs?_substGSymState, hfa, Option.map_some, substGRegionAbsDedup, stateRelGSubstAbsEntryIdx,
            hget', hv', hex', ↓reduceIte, ← substGSymVal_plug, hm', Option.map_some, Option.some.injEq]
          exact (stateRelG_updateAbs_eq gs ntc tyVarsOfReg Ω aid (A.entries.set idx e_new) _
            (sr_flatMap_set_singleton A.entries (substGAbsProjDedup gs ntc tyVarsOfReg) hget hfe' hfe_new')).symm

/-- Lower an `ExpandEnumBranch` under `(gs, ntc, tyVarsOfReg)` (handling both borrow-free `.expandSym`
    and Mode-2 `.expandSymB` upgrades via `expandEnumAbs`). -/
def substGExpandEnumBranch (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (Ω_inst : SymState) (t_inst : SymLoanTarget) (tyId : TypeDeclId) (σ : SymId) (adtTy' : SymTy)
    (br : ExpandEnumBranch) : ExpandEnumBranch :=
  let fields' := br.fields.map fun (σ_f, ty_f) => (σ_f, gs.substSymTy ntc ty_f)
  let val' := SymVal.variant tyId br.variantId br.disc (fields'.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)
  let state' := if adtTy'.hasBorrows then
      match t_inst.replaceWithVal? Ω_inst val' with
      | some Ω_mid' => expandEnumAbs Ω_mid' σ adtTy' fields'
      | none => expandEnumAbs (substGSymState gs ntc tyVarsOfReg br.state) σ adtTy' fields'
    else substGSymState gs ntc tyVarsOfReg br.state
  { variantId := br.variantId, disc := br.disc, fields := fields', state := state' }

private theorem stateRelG_target_props (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω : SymState} {t : SymLoanTarget} (hn : t.isNonTopAbsHole = true) (hu : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) :
    (stateRelGSubstSymLoanTargetInState gs ntc tyVarsOfReg Ω t).isNonTopAbsHole = true ∧
    (∀ aid, (stateRelGSubstSymLoanTargetInState gs ntc tyVarsOfReg Ω t).absId? = some aid → (substGSymState gs ntc tyVarsOfReg Ω).UniqueAbsAt aid) := by
  refine ⟨?_, ?_⟩
  · cases t with
    | symHole _ => rfl
    | absHole aid idx C =>
      have hne : C ≠ .hole := fun hc => by subst hc; simp [SymLoanTarget.isNonTopAbsHole] at hn
      have hne' : substGSymValCtx gs ntc C ≠ .hole := by cases C; exact absurd rfl hne; all_goals (intro h; cases h)
      simp only [stateRelGSubstSymLoanTargetInState]; cases Ω.findAbs? aid
      · cases hC : substGSymValCtx gs ntc C <;> first | exact absurd hC hne' | rfl
      · cases hC : substGSymValCtx gs ntc C <;> first | exact absurd hC hne' | rfl
  · intro aid haid; cases t with
    | symHole _ => simp [stateRelGSubstSymLoanTargetInState, SymLoanTarget.absId?] at haid
    | absHole aid' idx C =>
      simp only [stateRelGSubstSymLoanTargetInState] at haid
      cases hfa : Ω.findAbs? aid' <;> simp only [hfa, SymLoanTarget.absId?, Option.some.injEq] at haid <;>
        (subst haid; exact (uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg Ω aid').mpr (hu aid' rfl))

private theorem sr_expandSymEnum_branch_core {krate : Crate} (hclosed : StateRelCrateAdtsClosed krate) (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω Ω_mid : SymState} {t : SymLoanTarget} {tyId : TypeDeclId}
    {regArgs : List RegionVar} {tyArgs : List SymTy} {constArgs : List Int} {trArgs : List SymTraitRef}
    {td : TypeDecl} {variants : List VariantDecl} {vd : VariantDecl} {br : ExpandEnumBranch} {i : Nat}
    (htd : (krate.typeDecls[tyId]?).join = some td)
    (harity : regArgs.length = td.generics.numRegions ∧ tyArgs.length = td.generics.numTypes ∧
      constArgs.length = td.generics.numConsts ∧ trArgs.length = td.generics.numTraitClauses)
    (henum : td.kind = .Enum variants) (hvar : variants[i]? = some vd) (hnonHole : t.isNonTopAbsHole = true)
    (hvid : br.variantId = i) (hdisc : br.disc = vd.discriminant.value) (hflen : br.fields.length = vd.fields.length)
    (hnd : (br.fields.map Prod.fst).Nodup) (hfr : ∀ p ∈ br.fields, Ω.SymFresh p.1)
    (hraw_ex : ∃ rawTys, SymTy.ofLLBCTyList? krate 16
      (vd.fields.map (fun f => if constArgs.isEmpty then f.ty else substLLBCTy
        { types := [], constGenerics := constArgs.map (fun n => { kind := .Integer { ty := .Unsigned .Usize, value := n }, ty := .Scalar (.Integer (.Unsigned .Usize)) }),
          traitRefs := [], regions := [] } f.ty)) 0 = some rawTys ∧
      br.fields.map Prod.snd = rawTys.map (SymTy.substGenerics regArgs tyArgs trArgs))
    (hrep : t.replaceWithVal? Ω (.variant tyId i vd.discriminant.value (br.fields.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)) = some Ω_mid) :
    let fields' := br.fields.map fun (σ_f, ty_f) => (σ_f, gs.substSymTy ntc ty_f)
    br.variantId = i ∧ br.disc = vd.discriminant.value ∧ fields'.length = vd.fields.length ∧ (fields'.map Prod.fst).Nodup ∧
    (∀ p ∈ fields', (substGSymState gs ntc tyVarsOfReg Ω).SymFresh p.1) ∧
    (∃ rawTys, SymTy.ofLLBCTyList? krate 16 (vd.fields.map (fun f => if constArgs.isEmpty then f.ty else substLLBCTy
        { types := [], constGenerics := constArgs.map (fun n => { kind := .Integer { ty := .Unsigned .Usize, value := n }, ty := .Scalar (.Integer (.Unsigned .Usize)) }),
          traitRefs := [], regions := [] } f.ty)) 0 = some rawTys ∧
      fields'.map Prod.snd = rawTys.map (SymTy.substGenerics (regArgs.map gs.mapRegionSingle)
        (tyArgs.map (gs.substSymTy ntc)) (trArgs.map (stateRelGSubstSymTraitRef gs ntc)))) ∧
    (stateRelGSubstSymLoanTargetInState gs ntc tyVarsOfReg Ω t).replaceWithVal?
      (substGSymState gs ntc tyVarsOfReg Ω) (.variant tyId i vd.discriminant.value (fields'.map fun (σ_f, ty_f) => SymVal.mkSym σ_f ty_f)) =
        some (substGSymState gs ntc tyVarsOfReg Ω_mid) := by
  obtain ⟨rawTys, hraw, hflds⟩ := hraw_ex
  have hcl := hclosed tyId _ _ htd harity.2.2.1; simp only [henum] at hcl
  have hrep_inst := stateRelG_replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg hnonHole hrep
  rw [substGSymVal_variant] at hrep_inst
  have hval_eq : (br.fields.map (fun x => SymVal.mkSym x.1 x.2)).map (substGSymVal gs ntc) =
      ((br.fields.map fun p => (p.1, gs.substSymTy ntc p.2)).map fun x => SymVal.mkSym x.1 x.2) := by
    simp only [List.map_map, Function.comp_def]; exact List.map_congr_left fun p _ => stateRelG_substGSymVal_mkSym gs ntc p.1 p.2
  rw [hval_eq] at hrep_inst
  refine ⟨hvid, hdisc, by simpa using hflen, by simpa [Function.comp_def] using hnd,
    fun p hp => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact symFresh_substGSymState gs ntc tyVarsOfReg (hfr q hq),
    ⟨rawTys, hraw, ?_⟩, hrep_inst⟩
  simp only [List.map_map, Function.comp_def]
  rw [show (fun x : SymId × SymTy => gs.substSymTy ntc x.2) = (gs.substSymTy ntc ∘ Prod.snd) from rfl, ← List.map_map, hflds]
  exact (stateRelG_adt_rawTys_fields_eq gs ntc _ _ _ _ _ _ harity.1 harity.2.1 harity.2.2.2 rawTys
    (hcl _ (List.mem_of_getElem? hvar) rawTys hraw)).symm

/-- Unified $N$-variant `ExpandSymEnum` lowering under `GenSubst`:
    lowers `.expandSym` to `.expandSym` when `adtTy'` and all instantiated variant fields remain
    borrow-free, upgrades `.expandSym` to `.expandSymB` when `adtTy'` becomes borrow-bearing, and lowers
    `.expandSymB` to `.expandSymB` directly. -/
theorem expandSymEnum_substG {krate : Crate} {opaqueAdts : List TypeDeclId}
    (hclosed : StateRelCrateAdtsClosed krate) (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω : SymState} {t : SymLoanTarget}
    {tyId : TypeDeclId} {branches : List ExpandEnumBranch}
    (hexp : ExpandSymEnum krate opaqueAdts Ω t tyId branches) :
    ∀ {σ : SymId} {regArgs : List RegionVar} {tyArgs : List SymTy} {constArgs : List Int} {trArgs : List SymTraitRef},
      t.read? Ω = some (.sym σ (.adt tyId regArgs tyArgs constArgs trArgs)) ∨
        t.read? Ω = some (.symB σ (.adt tyId regArgs tyArgs constArgs trArgs)) →
      let adtTy' := gs.substSymTy ntc (.adt tyId regArgs tyArgs constArgs trArgs)
      (adtTy'.hasBorrows = true →
        ∀ A ∈ (substGSymState gs ntc tyVarsOfReg Ω).abs, ∀ e ∈ A.entries, e.symId? = some σ →
          e.kind = .projLoans ∧
          e.ty?.any (·.eqUpToErasedRegions adtTy') = true ∧
          ∀ r ∈ e.regions, adtTy'.containsRegion r = true) →
      (adtTy'.hasBorrows = true ∨
        (t.read? Ω = some (.sym σ (.adt tyId regArgs tyArgs constArgs trArgs)) ∧
         ∀ br ∈ branches, ∀ p ∈ br.fields, (gs.substSymTy ntc p.2).hasBorrows = false)) →
      ExpandSymEnum krate opaqueAdts (substGSymState gs ntc tyVarsOfReg Ω)
        (stateRelGSubstSymLoanTargetInState gs ntc tyVarsOfReg Ω t) tyId
        (branches.map (substGExpandEnumBranch gs ntc tyVarsOfReg
          (substGSymState gs ntc tyVarsOfReg Ω) (stateRelGSubstSymLoanTargetInState gs ntc tyVarsOfReg Ω t)
          tyId σ adtTy')) := by
  intro σ regArgs tyArgs constArgs trArgs hσ adtTy' halign' hmode
  cases hexp with
  | expandSym hread huniq hnonHole hnotOpaqueId htd hnotOpaqueTd harity henum hlen hbranches =>
    rcases hσ with h | h <;> rw [hread] at h <;> cases h
    have hread' := stateRelG_read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hread
    rw [substGSymVal_sym, SymVal.mkSym, stateRelG_substSymTy_adt] at hread'
    obtain ⟨hnonHole', huniq'⟩ := stateRelG_target_props gs ntc tyVarsOfReg hnonHole huniq
    by_cases hbor : (gs.substSymTy ntc (.adt tyId regArgs tyArgs constArgs trArgs)).hasBorrows = true
    · have halignA' := halign' hbor
      rw [stateRelG_substSymTy_adt] at hbor; dsimp only [adtTy'] at halignA'; rw [stateRelG_substSymTy_adt] at halignA'
      simp only [hbor, ↓reduceIte] at hread'
      refine .expandSymB hread' huniq' hnonHole' hnotOpaqueId htd hnotOpaqueTd (by simpa [List.length_map] using harity) henum halignA' (by simpa using hlen) fun i hi br' hget' => ?_
      rw [List.getElem?_map] at hget'; cases hget : branches[i]? <;> simp only [hget, Option.map_none, Option.map_some] at hget' <;> try contradiction
      rename_i br; obtain ⟨rfl⟩ := Option.some.inj hget'
      obtain ⟨hvid, hdisc, hflen, hnd, hfr, hraw_ex, _, hrep⟩ := hbranches i (by rw [← hlen]; simpa [hlen] using hi) br hget
      obtain ⟨h1, h2, h3, h4, h5, h6, hrep_inst⟩ := sr_expandSymEnum_branch_core hclosed gs ntc tyVarsOfReg htd harity henum (List.getElem?_eq_getElem _) hnonHole hvid hdisc hflen hnd hfr hraw_ex hrep
      exact ⟨h1, h2, h3, h4, h5, h6, substGSymState gs ntc tyVarsOfReg br.state, hrep_inst, by
        simp only [List.map_map, Function.comp_def] at hrep_inst
        simp only [substGExpandEnumBranch, adtTy', stateRelG_substSymTy_adt, List.map_map, Function.comp_def]
        rw [ite_eq_left (by simp [hbor]), h1, h2, hrep_inst]⟩
    · have hbf : (gs.substSymTy ntc (.adt tyId regArgs tyArgs constArgs trArgs)).hasBorrows = false := Bool.eq_false_iff.mpr hbor
      have hfields : ∀ br ∈ branches, ∀ p ∈ br.fields, (gs.substSymTy ntc p.2).hasBorrows = false := hmode.elim (fun ht => absurd ht hbor) (·.2)
      rw [stateRelG_substSymTy_adt] at hbf; simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hread'
      refine .expandSym hread' huniq' hnonHole' hnotOpaqueId htd hnotOpaqueTd (by simpa [List.length_map] using harity) henum (by simpa using hlen) fun i hi br' hget' => ?_
      rw [List.getElem?_map] at hget'; cases hget : branches[i]? <;> simp only [hget, Option.map_none, Option.map_some] at hget' <;> try contradiction
      rename_i br; obtain ⟨rfl⟩ := Option.some.inj hget'
      obtain ⟨hvid, hdisc, hflen, hnd, hfr, hraw_ex, _, hrep⟩ := hbranches i (by rw [← hlen]; simpa [hlen] using hi) br hget
      obtain ⟨h1, h2, h3, h4, h5, h6, hrep_inst⟩ := sr_expandSymEnum_branch_core hclosed gs ntc tyVarsOfReg htd harity henum (List.getElem?_eq_getElem _) hnonHole hvid hdisc hflen hnd hfr hraw_ex hrep
      exact ⟨h1, h2, h3, h4, h5, h6, fun p hp => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp; exact hfields br (List.mem_of_getElem? hget) q hq, by
        simp only [List.map_map, Function.comp_def] at hrep_inst
        simp only [substGExpandEnumBranch, adtTy', stateRelG_substSymTy_adt, List.map_map, Function.comp_def]
        rw [ite_eq_right (fun h => by rw [← stateRelG_substSymTy_adt] at h; exact hbor h)]; exact hrep_inst⟩
  | expandSymB hread huniq hnonHole hnotOpaqueId htd hnotOpaqueTd harity henum _ hlen hbranches =>
    rcases hσ with h | h <;> rw [hread] at h <;> cases h
    have hbor : (gs.substSymTy ntc (.adt tyId regArgs tyArgs constArgs trArgs)).hasBorrows = true := by
      rcases hmode with h | ⟨hs, _⟩; exact h; rw [hread] at hs; cases hs
    have halignA' := halign' hbor
    dsimp only [adtTy'] at halignA'; rw [stateRelG_substSymTy_adt] at halignA'
    have hread' := stateRelG_read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hread
    rw [substGSymVal_symB, SymVal.mkSym, stateRelG_substSymTy_adt] at hread'
    rw [stateRelG_substSymTy_adt] at hbor; simp only [hbor, ↓reduceIte] at hread'
    obtain ⟨hnonHole', huniq'⟩ := stateRelG_target_props gs ntc tyVarsOfReg hnonHole huniq
    refine .expandSymB hread' huniq' hnonHole' hnotOpaqueId htd hnotOpaqueTd (by simpa [List.length_map] using harity) henum halignA' (by simpa using hlen) fun i hi br' hget' => ?_
    rw [List.getElem?_map] at hget'; cases hget : branches[i]? <;> simp only [hget, Option.map_none, Option.map_some] at hget' <;> try contradiction
    rename_i br; obtain ⟨rfl⟩ := Option.some.inj hget'
    obtain ⟨hvid, hdisc, hflen, hnd, hfr, hraw_ex, Ω_mid, hrep, _⟩ := hbranches i (by rw [← hlen]; simpa [hlen] using hi) br hget
    obtain ⟨h1, h2, h3, h4, h5, h6, hrep_inst⟩ := sr_expandSymEnum_branch_core hclosed gs ntc tyVarsOfReg htd harity henum (List.getElem?_eq_getElem _) hnonHole hvid hdisc hflen hnd hfr hraw_ex hrep
    exact ⟨h1, h2, h3, h4, h5, h6, substGSymState gs ntc tyVarsOfReg Ω_mid, hrep_inst, by
      simp only [List.map_map, Function.comp_def] at hrep_inst
      simp only [substGExpandEnumBranch, adtTy', stateRelG_substSymTy_adt, List.map_map, Function.comp_def]
      rw [ite_eq_left hbor, h1, h2, hrep_inst]⟩

end ExpandSymEnumFanout

/-! ## Section 4: Computable Trace Lowerer `substGStateRelTrace?` & Kernel `cbv` Canaries -/

section TraceLowererAndCanaries

private def srFreshRegMask (ty' : SymTy) : List RegionVar :=
  (ty'.projRegions.filter (· != .erased)).eraseDups

/-- Lower a single polymorphic `StateRelStep` against `(Ω_poly, nextAbsId)` under `(gs, ntc, tyVarsOfReg)`,
    emitting Mode-2 upgrades (`valToSym` → `valToSymB` / `substSymB`, `weakenToBot` → `borToAbs`) and
    remapped projector indices / entries (`splitProj*`, `absEnd*`, `absPerm`). -/
def substGStateRelStep? (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (nextAbsId : AbsId) (Ω_poly : SymState) (step : StateRelStep) : Option (List StateRelStep × AbsId) :=
  match step with
  | .valToSym h σ ty =>
    let ty' := gs.substSymTy ntc ty; let h' := substGSymHole gs ntc h
    match h.read? Ω_poly with
    | some (.sym σ₀ _) =>
      if ty'.hasBorrows then some ([.substSymB σ σ₀], nextAbsId) else some ([.valToSym h' σ ty'], nextAbsId)
    | some _ =>
      if ty'.hasBorrows then some ([.valToSymB h' σ ty' nextAbsId (srFreshRegMask ty')], nextAbsId + 1)
      else some ([.valToSym h' σ ty'], nextAbsId)
    | none => none
  | .weakenToBot h ty =>
    let ty' := gs.substSymTy ntc ty; let h' := substGSymHole gs ntc h
    match h.read? Ω_poly with
    | some v =>
      let v' := substGSymVal gs ntc v
      if v'.hasNoLoansOrBorrows then some ([.weakenToBot h' ty'], nextAbsId)
      else some ([.borToAbs h' nextAbsId (srFreshRegMask ty') ty'], nextAbsId + 1)
    | none => none
  | .valToSymB h σ ty aid regs => some ([.valToSymB (substGSymHole gs ntc h) σ (gs.substSymTy ntc ty) aid (mapRegionDedup gs tyVarsOfReg regs)], nextAbsId)
  | .substSymB σ₁ σ₀ => some ([.substSymB σ₁ σ₀], nextAbsId)
  | .moveToAnon h u ty => some ([.moveToAnon (substGSymHole gs ntc h) u (gs.substSymTy ntc ty)], nextAbsId)
  | .eraseAnon u => some ([.eraseAnon u], nextAbsId)
  | .eraseAllAnons => some ([.eraseAllAnons], nextAbsId)
  | .anonToAbs u aid regs => some ([.anonToAbs u aid (mapRegionDedup gs tyVarsOfReg regs)], nextAbsId)
  | .borToAbs h aid regs ty => some ([.borToAbs (substGSymHole gs ntc h) aid (mapRegionDedup gs tyVarsOfReg regs) (gs.substSymTy ntc ty)], nextAbsId)
  | .freshMutLoanAbs h ℓ aid regs ty? => some ([.freshMutLoanAbs (substGSymHole gs ntc h) ℓ aid (mapRegionDedup gs tyVarsOfReg regs) (ty?.map (gs.substSymTy ntc))], nextAbsId)
  | .reborrowMutBorAbs h ℓ aid regs ty? => some ([.reborrowMutBorAbs (substGSymHole gs ntc h) ℓ aid (mapRegionDedup gs tyVarsOfReg regs) (ty?.map (gs.substSymTy ntc))], nextAbsId)
  | .reborrowMutLoanAbs h ℓ aid regs => some ([.reborrowMutLoanAbs (substGSymHole gs ntc h) ℓ aid (mapRegionDedup gs tyVarsOfReg regs)], nextAbsId)
  | .freshSharedLoan h ℓ => some ([.freshSharedLoan (substGSymHole gs ntc h) ℓ], nextAbsId)
  | .freshSharedBorrow h ℓ u ty => some ([.freshSharedBorrow (substGSymHole gs ntc h) ℓ u (gs.substSymTy ntc ty)], nextAbsId)
  | .splitProjTuple aid idx =>
    match Ω_poly.findAbs? aid with
    | some A => match splitListAt? A.entries idx with
      | some (pre, e, _) => if (substGAbsProjDedup gs ntc tyVarsOfReg e).isEmpty then some ([], nextAbsId)
        else some ([.splitProjTuple aid (pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)).length], nextAbsId)
      | none => none
    | none => none
  | .splitProjAdt aid idx =>
    match Ω_poly.findAbs? aid with
    | some A => match splitListAt? A.entries idx with
      | some (pre, e, _) => if (substGAbsProjDedup gs ntc tyVarsOfReg e).isEmpty then some ([], nextAbsId)
        else some ([.splitProjAdt aid (pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)).length], nextAbsId)
      | none => none
    | none => none
  | .splitProjRegions aid idx R₁ R₂ =>
    match Ω_poly.findAbs? aid with
    | some A => match splitListAt? A.entries idx with
      | some (pre, e, _) => match substGAbsProjDedup gs ntc tyVarsOfReg e with
        | [] => some ([], nextAbsId)
        | e' :: _ => let ty' := e'.ty?.getD .never; some ([.splitProjRegions aid (pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)).length
            (restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₁) ty') (restrictMaskToTy (mapRegionDedup gs tyVarsOfReg R₂) ty')], nextAbsId)
      | none => none
    | none => none
  | .mergeAbs a₁ a₂ na => some ([.mergeAbs a₁ a₂ na], nextAbsId)
  | .mergeParentChild a₁ a₂ na => some ([.mergeParentChild a₁ a₂ na], nextAbsId)
  | .absEndSharedLoanDrop aid idx =>
    match Ω_poly.findAbs? aid with
    | some A => match splitListAt? A.entries idx with
      | some (pre, _, _) => some ([.absEndSharedLoanDrop aid (pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)).length], nextAbsId)
      | none => none
    | none => none
  | .absEndDupSharedBorrow aid idx =>
    match Ω_poly.findAbs? aid with
    | some A => match splitListAt? A.entries idx with
      | some (pre, _, _) => some ([.absEndDupSharedBorrow aid (pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)).length], nextAbsId)
      | none => none
    | none => none
  | .absPerm aid es' => some ([.absPerm aid (es'.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg))], nextAbsId)
  | .clearAbs aid => some ([.clearAbs aid], nextAbsId)
  | .pushEmptyAbs aid regs => some ([.pushEmptyAbs aid (mapRegionDedup gs tyVarsOfReg regs)], nextAbsId)
  | .substLoan ℓ₁ ℓ₀ => some ([.substLoan ℓ₁ ℓ₀], nextAbsId)

/-- Lower a finite polymorphic `StateRelStep` trace and certify concrete `runStateRelTrace?`
    execution on `substGSymState gs ntc tyVarsOfReg Ω_poly`. -/
def substGStateRelTrace? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (nextAbsId : AbsId) (Ω_poly : SymState) (steps : List StateRelStep) :
    Option (List StateRelStep × AbsId × SymState) :=
  let rec go : AbsId → SymState → List StateRelStep → Option (List StateRelStep × AbsId)
    | nid, _, [] => some ([], nid)
    | nid, Ωp, s :: rest => do
      let Ωp' ← applyStateRelStep? krate opaqueAdts Ωp s
      let (s', nid') ← substGStateRelStep? gs ntc tyVarsOfReg nid Ωp s
      let (r', nid'') ← go nid' Ωp' rest
      return (s' ++ r', nid'')
  (go nextAbsId Ω_poly steps).bind fun (steps', nidEnd) =>
    (runStateRelTrace? krate opaqueAdts (substGSymState gs ntc tyVarsOfReg Ω_poly) steps').map fun Ω_end =>
      (steps', nidEnd, Ω_end)

theorem substGStateRelTrace?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {tyVarsOfReg : RegionVar → List TypeVarId}
    {nextAbsId : AbsId} {Ω_poly Ω_end : SymState} {steps steps' : List StateRelStep} {nidEnd : AbsId}
    (h : substGStateRelTrace? krate opaqueAdts gs ntc tyVarsOfReg nextAbsId Ω_poly steps = some (steps', nidEnd, Ω_end)) :
    StateRel krate opaqueAdts (substGSymState gs ntc tyVarsOfReg Ω_poly) Ω_end := by
  simp only [substGStateRelTrace?, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  rcases h with ⟨⟨st, nid⟩, _, Ω_end', hrun, hEq⟩; cases hEq; exact runStateRelTrace?_sound hrun

private def substGJoinBranchesAux (krate : Crate) (opaqueAdts : List TypeDeclId)
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId) :
    AbsId → List (SymState × List StateRelStep) → Option (List (SymState × List StateRelStep))
  | _, [] => some []
  | nid, (Ω_i, tr_i) :: rest =>
    match substGStateRelTrace? krate opaqueAdts gs ntc tyVarsOfReg nid Ω_i tr_i with
    | none => none
    | some (tr_i', nid', _) =>
      (substGJoinBranchesAux krate opaqueAdts gs ntc tyVarsOfReg nid' rest).map fun rest' =>
        (substGSymState gs ntc tyVarsOfReg Ω_i, tr_i') :: rest'

/-- Lower a polymorphic branch-trace table into instantiated `(Ω_i', trace_i')` pairs certified by `checkJoinBranches?`. -/
def substGJoinBranches? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    (nextAbsId : AbsId) (branches : List (SymState × List StateRelStep))
    (Ω_join_inst : SymState) : Option (List (SymState × List StateRelStep)) :=
  (substGJoinBranchesAux krate opaqueAdts gs ntc tyVarsOfReg nextAbsId branches).bind fun branches' =>
    if checkJoinBranches? krate opaqueAdts branches' Ω_join_inst then some branches' else none

private theorem sr_join_fst_eq (krate : Crate) (opaqueAdts : List TypeDeclId) (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (nid : AbsId) (bs bs' : List (SymState × List StateRelStep))
    (h : substGJoinBranchesAux krate opaqueAdts gs ntc tyVarsOfReg nid bs = some bs') :
    bs'.map Prod.fst = bs.map (fun p => substGSymState gs ntc tyVarsOfReg p.1) := by
  induction bs generalizing nid bs' with
  | nil => simp [substGJoinBranchesAux] at h; subst h; rfl
  | cons p rest ih =>
    dsimp only [substGJoinBranchesAux] at h
    cases htr : substGStateRelTrace? krate opaqueAdts gs ntc tyVarsOfReg nid p.1 p.2 with
    | none => simp [htr] at h
    | some r =>
      rcases r with ⟨tr', nid', Ωe⟩; rw [htr] at h
      simp only [Option.map_eq_some_iff] at h; rcases h with ⟨rest', hgo, heq⟩
      subst heq; simp [ih nid' rest' hgo]

theorem substGJoinBranches?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {tyVarsOfReg : RegionVar → List TypeVarId}
    {nextAbsId : AbsId} {branches branches' : List (SymState × List StateRelStep)} {Ω_join_inst : SymState}
    (h : substGJoinBranches? krate opaqueAdts gs ntc tyVarsOfReg nextAbsId branches Ω_join_inst = some branches') :
    JoinBranches krate opaqueAdts (branches.map (fun p => substGSymState gs ntc tyVarsOfReg p.1)) Ω_join_inst := by
  simp only [substGJoinBranches?, Option.bind_eq_some_iff] at h; rcases h with ⟨bs', hgo, hchk⟩
  split at hchk <;> cases hchk; rename_i hc
  rw [← sr_join_fst_eq krate opaqueAdts gs ntc tyVarsOfReg nextAbsId branches branches' hgo]
  exact checkJoinBranches?_sound hc

private def srCanaryCrate : Crate :=
  let optDecl : TypeDecl :=
    { id := 0, itemMeta := { name := "Option", shortName := "Option" }, generics := { numRegions := 0, numTypes := 1 }
      kind := .Enum
        [ { name := "None", fields := [], discriminant := { ty := .Signed .Isize, value := 0 } }
        , { name := "Some", fields := [{ name := "0", ty := .TypeVar { depth := 0, id := 0 } }], discriminant := { ty := .Signed .Isize, value := 1 } } ]
      layouts := [], monoLayouts := [] }
  { crateName := "m31_canary", targets := [], typeDecls := #[some optDecl], funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

/-- Canary 1: Joining `Option<T>::None` (`valToSym` lowered automatically via `substGStateRelTrace?` to `valToSymB`)
    with `Option<(&'2 mut u32, &'2 mut u64)>::Some(x)` (`valToSymB` + `mergeAbs`), then `expandSymEnum?`
    (`ExpandSymEnum.expandSymB`) producing `None` with `[]` and `Some` with `[r2]` projector! -/
private example :
    let u32Sym : SymTy := .scalar (.Integer (.Unsigned .U32))
    let u64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
    let r2 : RegionVar := .free 2
    let pairTy : SymTy := .tuple [.ref r2 u32Sym .Mut, .ref r2 u64Sym .Mut]
    let optGenTy : SymTy := .adt 0 [] [.typeVar 0] [] []
    let optInstTy : SymTy := .adt 0 [] [pairTy] [] []
    let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun | 0 => pairTy | _ => .never }
    let Ω_A_poly := SymState.empty.setLocal 0 (.live (.variant 0 0 0 []))
    let Ω_B_inst : SymState :=
      { (SymState.empty.setLocal 0 (.live (.variant 0 1 1 [.tuple [.borrowMut 10 (.int (.Unsigned .U32) 7), .borrowMut 11 (.int (.Unsigned .U64) 9)]]))) with
        abs := [{ id := 1, regions := [r2], entries := [.loanMut 10 u32Sym, .loanMut 11 u64Sym] }] }
    let Ω_join : SymState :=
      { (SymState.empty.setLocal 0 (.live (.symB 99 optInstTy))) with
        abs := [{ id := 5, regions := [r2], entries := [.projLoans 99 optInstTy [r2]] }] }
    (match substGStateRelTrace? srCanaryCrate [] gs 0 (fun _ => []) 5 Ω_A_poly [.valToSym (.localHole 0 .hole) 99 optGenTy] with
    | some (trA', _, _) =>
      trA' == [.valToSymB (.localHole 0 .hole) 99 optInstTy 5 [r2]] &&
      checkJoinBranches? srCanaryCrate []
        [ (substGSymState gs 0 (fun _ => []) Ω_A_poly, trA')
        , (Ω_B_inst, [.valToSymB (.localHole 0 .hole) 99 optInstTy 2 [r2], .mergeAbs 1 2 5]) ] Ω_join &&
      match expandSymEnum? srCanaryCrate [] Ω_join (.symHole (.localHole 0 .hole)) 0 with
      | some bs =>
        (bs.length == 2) &&
        (((bs[0]?).bind (·.state.findAbs? 5)).map RegionAbs.entries == some []) &&
        (((bs[1]?).bind (·.state.findAbs? 5)).map RegionAbs.entries == some [.projLoans 100 pairTy [r2]])
      | none => false
    | none => false) = true := by
  cbv

/-- Canary 2: Borrow-free `T = u64` instantiation via `substGJoinBranches?` on two `Option<T>` branches,
    keeping `.valToSym` and `.expandSym`. -/
private example :
    let u64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
    let optGenTy : SymTy := .adt 0 [] [.typeVar 0] [] []
    let optU64Ty : SymTy := .adt 0 [] [u64Sym] [] []
    let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun | 0 => u64Sym | _ => .never }
    let Ω_A_poly := SymState.empty.setLocal 0 (.live (.variant 0 0 0 []))
    let Ω_B_poly := SymState.empty.setLocal 0 (.live (.variant 0 1 1 [.sym 1 (.typeVar 0)]))
    let Ω_join := SymState.empty.setLocal 0 (.live (.sym 99 optU64Ty))
    (match substGJoinBranches? srCanaryCrate [] gs 0 (fun _ => []) 1
        [ (Ω_A_poly, [.valToSym (.localHole 0 .hole) 99 optGenTy])
        , (Ω_B_poly, [.valToSym (.localHole 0 .hole) 99 optGenTy]) ] Ω_join with
    | some bs' =>
      checkJoinBranches? srCanaryCrate [] bs' Ω_join &&
      ((expandSymEnum? srCanaryCrate [] Ω_join (.symHole (.localHole 0 .hole)) 0).map List.length == some 2)
    | none => false) = true := by
  cbv

/-- Canary 3: Multi-kind `absPerm`, `absEndDupSharedBorrow`, and `substLoan` trace lowered via `substGStateRelTrace?`. -/
private example :
    let u64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
    let r2 : RegionVar := .free 2
    let gs : GenSubst := { numRegions := 0, numTypes := 1, tySubst := fun | 0 => .ref r2 u64Sym .Shared | _ => .never }
    let Ω₀ : SymState :=
      { SymState.empty with
        abs := [{ id := 1, regions := [], entries := [.borrowShr 10 (.typeVar 0), .borrowShr 10 (.typeVar 0), .loanShr 10 (.int (.Unsigned .U64) 3)] }] }
    let tr := [.absEndDupSharedBorrow 1 0, .absPerm 1 [.loanShr 10 (.int (.Unsigned .U64) 3), .borrowShr 10 (.typeVar 0)], .substLoan 20 10]
    (match substGStateRelTrace? srCanaryCrate [] gs 0 (fun _ => []) 10 Ω₀ tr with
    | some (tr', _, Ω_end) =>
      ((Ω_end.findAbs? 1).map RegionAbs.entries == some [.loanShr 20 (.int (.Unsigned .U64) 3), .borrowShr 20 (.ref r2 u64Sym .Shared)]) &&
      (match runStateRelTrace? srCanaryCrate [] (substGSymState gs 0 (fun _ => []) Ω₀) tr' with | some Ω_end' => Ω_end'.beq Ω_end | none => false)
    | none => false) = true := by
  cbv

end TraceLowererAndCanaries

end Gen

end Aeneas.Sym
