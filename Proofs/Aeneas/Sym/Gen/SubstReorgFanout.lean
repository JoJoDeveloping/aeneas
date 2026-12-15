import Proofs.Aeneas.Sym.Gen.SubstCoreFanout
import Proofs.Aeneas.Sym.Reorg

/-!
# Generic Reorganization Lowering & Mode-2 Fan-Out Soundness (`Aeneas.Sym.Gen.SubstReorgFanout`)

Implements `M30` (`AENEAS_LLBC_PORT_PLAN.md` `§5.4` items 1 & 2, `§7.2`, `[AU-3]`) over
`Proofs.Aeneas.Sym.Gen.SubstCoreFanout` (`M28` + `M27`) and `Proofs.Aeneas.Sym.Reorg` (`M18`):

1. **Section 1 — `SymLoanTarget` & `ReleaseAbsEntries` Substitution Under `substGSymState`**:
   - `substGSymLoanTarget`, shifted-index resolver `substAbsEntryIdx` / `findSubstAbsEntryIdx?`,
     and `substGSymLoanTargetInState` accounting for vacuous projector drops in `substGAbsProjDedup`.
   - `read?`, `replaceWithVal?`, `insideLoanShr`, `isNonTopAbsHole`, `absId?`, and
     `ReleaseAbsEntries` substitution laws under `substGSymState`.
2. **Section 2 — Direct `ReorgOne` Preservation & Upgrade Rules Under Multi/Repeated-Lifetime Fan-Out**:
   - Preservation of `endShrLoan`, `endShrBorHole`, `activateResBor`, and borrow-free `endMutLoan`.
   - Upgrade of polymorphic `endMutLoan` on `.loanMut ℓ ty_poly` inside `outerId` to
     `ReorgOne.splitPendingMutBorrow` / `splitPendingMutBorrowMulti` when `gs.substSymTy ntc ty_poly`
     is borrow-bearing (including Stage 3b-1 `&'a U` shared-borrow linear transfer into `A_pipe`,
     `(&'2 mut U, &'2 mut V)` repeated-lifetime fan-out, and multi-region DAG splitting).
   - Upgrade of `expandSym{Tuple,Struct,Box}` to `expandSymB{Tuple,Struct,Box}` when instantiated
     types become borrow-bearing, preservation of `expandSymB*`, `expandSymRefShr` (including
     nested `&'0 (&'2 U)` via `expandSymRefShrInEntries`), `expandSymRefMut`, and `endAbsFlat` /
     `endAbsDag` (including `endAbsFlat → endAbsDag` upgrade via `childProjLoansCover`).
3. **Section 3 — Computable `substGReorgStep?` / `substGReorgTrace?` Lowerer & Soundness + Canaries**:
   - `PendingSplitPlan`, `substGReorgStep?`, `substGReorgTraceState?`, `substGReorgTrace?`,
     `substGReorgTrace?_sound : ... → Reorg krate opaqueAdts Ω_inst Ω'_inst`, and kernel-checked
     `private example` (`by cbv`) canaries for `expandSymTuple → expandSymBTuple` and Stage 3b-1
     `&'2 u32` linear transfer.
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

/-! ## Helpers & Structural Bridges -/

section ReorgFanoutHelpers

private theorem map_attach_eq_rf {α β : Type} (xs : List α) (g : α → β) :
    xs.attach.map (fun x => g x.1) = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]
    exact congrArg (g x :: ·) ih

private theorem all_attach_eq_rf {α : Type} (xs : List α) (p : α → Bool) :
    xs.attach.all (fun x => p x.1) = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.all_cons, List.all_cons, List.all_map]
    exact congrArg (p x && ·) ih

private theorem map_attach_pair_rf {α β γ : Type} (xs : List (α × β)) (f : β → γ) :
    xs.attach.map (fun x => (x.1.1, f x.1.2)) = xs.map (fun p => (p.1, f p.2)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.attach_cons, List.map_cons, List.map_cons, List.map_map]
    exact congrArg ((x.1, f x.2) :: ·) ih

/-- Apply `gs` to a `SymTraitRef`, shifting body regions and instantiating generic parameters. -/
def GenSubst.reorgSubstSymTraitRef (gs : GenSubst) (numTraitClauses : Nat := 0) (tr : SymTraitRef) :
    SymTraitRef :=
  (tr.substRegion gs.substBodyRegion).substGenerics gs.regArgs gs.tyArgs (gs.trArgs numTraitClauses)

private theorem substRegArg_substBodyRegion_eq (gs : GenSubst) (ρ : RegionVar) :
    gs.substSymTy 0 (.ref ρ .never .Mut) = .ref (gs.mapRegionSingle ρ) .never .Mut := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
  cases ρ with
  | free rid =>
    change SymTy.ref ((gs.regArgs[rid]?).getD (.free rid)) .never .Mut = _
    by_cases hlt : rid < gs.numRegions <;> simp [GenSubst.mapRegionSingle, GenSubst.regArgs, hlt]
  | bound d rid =>
    cases d with
    | zero =>
      change SymTy.ref ((gs.regArgs[rid]?).getD (.bound 0 rid)) .never .Mut = _
      by_cases hlt : rid < gs.numRegions <;> simp [GenSubst.mapRegionSingle, GenSubst.regArgs, hlt]
    | succ d' =>
      change SymTy.ref (.bound (d' + 1) rid) .never .Mut = _; simp [GenSubst.mapRegionSingle]
  | body bid => change SymTy.ref (.body (gs.bodyRegShift + bid)) .never .Mut = _; simp [GenSubst.mapRegionSingle]
  | erased => change SymTy.ref .erased .never .Mut = _; simp [GenSubst.mapRegionSingle]

private theorem map_substRegArg_substBodyRegion (gs : GenSubst) (rs : List RegionVar) :
    ((SymTy.fnDef ⟨.Fun 0, ⟨[], [], []⟩⟩ rs).substRegion gs.substBodyRegion).substGenerics
        gs.regArgs gs.tyArgs [] = .fnDef ⟨.Fun 0, ⟨[], [], []⟩⟩ (rs.map gs.mapRegionSingle) := by
  induction rs with
  | nil => simp [SymTy.substRegion, SymTy.substGenerics]
  | cons r rs ih =>
    have hr := substRegArg_substBodyRegion_eq gs r
    simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, SymTy.ref.injEq] at hr
    simp only [SymTy.substRegion, SymTy.substGenerics, List.map_cons, SymTy.fnDef.injEq,
      List.cons.injEq, true_and] at ih ⊢
    exact ⟨hr.1, ih⟩

private theorem reorg_mapRegionSingle_ne_erased {gs : GenSubst}
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased)
    {ρ : RegionVar} (hρ : ρ ≠ .erased) : gs.mapRegionSingle ρ ≠ .erased := by
  cases ρ with
  | free rid => by_cases hlt : rid < gs.numRegions; exact (by simpa [GenSubst.mapRegionSingle, hlt] using hreg rid hlt); simp [GenSubst.mapRegionSingle, hlt]
  | bound d rid =>
    cases d with
    | zero => by_cases hlt : rid < gs.numRegions; exact (by simpa [GenSubst.mapRegionSingle, hlt] using hreg rid hlt); simp [GenSubst.mapRegionSingle, hlt]
    | succ _ => simp [GenSubst.mapRegionSingle]
  | body _ => simp [GenSubst.mapRegionSingle]
  | erased => exact absurd rfl hρ

@[simp] private theorem reorg_substSymTy_scalar (gs : GenSubst) (ntc : Nat) (s : ScalarTy) :
    gs.substSymTy ntc (.scalar s) = .scalar s := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] private theorem reorg_substSymTy_never (gs : GenSubst) (ntc : Nat) :
    gs.substSymTy ntc .never = .never := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] private theorem reorg_substSymTy_tuple (gs : GenSubst) (ntc : Nat) (elems : List SymTy) :
    gs.substSymTy ntc (.tuple elems) = .tuple (elems.map (gs.substSymTy ntc)) := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, SymTy.tuple.injEq]
  rw [map_attach_eq_rf, map_attach_eq_rf, List.map_map]; rfl
@[simp] private theorem reorg_substSymTy_array (gs : GenSubst) (ntc : Nat) (elem : SymTy) (len : Nat) :
    gs.substSymTy ntc (.array elem len) = .array (gs.substSymTy ntc elem) len := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] private theorem reorg_substSymTy_slice (gs : GenSubst) (ntc : Nat) (elem : SymTy) :
    gs.substSymTy ntc (.slice elem) = .slice (gs.substSymTy ntc elem) := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] private theorem reorg_substSymTy_box (gs : GenSubst) (ntc : Nat) (inner : SymTy) :
    gs.substSymTy ntc (.box inner) = .box (gs.substSymTy ntc inner) := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] private theorem reorg_substSymTy_ref (gs : GenSubst) (ntc : Nat) (ρ : RegionVar) (inner : SymTy) (k : RefKind) :
    gs.substSymTy ntc (.ref ρ inner k) = .ref (gs.mapRegionSingle ρ) (gs.substSymTy ntc inner) k := by
  have h := substRegArg_substBodyRegion_eq gs ρ
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, SymTy.ref.injEq] at h
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]; congr 1; exact h.1
@[simp] private theorem reorg_substSymTy_rawPtr (gs : GenSubst) (ntc : Nat) (inner : SymTy) (k : RefKind) :
    gs.substSymTy ntc (.rawPtr inner k) = .rawPtr (gs.substSymTy ntc inner) k := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] private theorem reorg_substSymTy_pattern (gs : GenSubst) (ntc : Nat) (base : SymTy) (pat : TcbTypePattern) :
    gs.substSymTy ntc (.pattern base pat) = .pattern (gs.substSymTy ntc base) pat := by simp [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
@[simp] private theorem reorg_substSymTy_fnDef (gs : GenSubst) (ntc : Nat) (fp : TcbFnPtr) (rs : List RegionVar) :
    gs.substSymTy ntc (.fnDef fp rs) = .fnDef fp (rs.map gs.mapRegionSingle) := by
  have h := map_substRegArg_substBodyRegion gs rs
  simp only [SymTy.substRegion, SymTy.substGenerics, SymTy.fnDef.injEq, true_and] at h
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, SymTy.fnDef.injEq, true_and]
  exact h
@[simp] private theorem reorg_substSymTy_fnPtr (gs : GenSubst) (ntc : Nat) (inputs : List SymTy) (output : SymTy) :
    gs.substSymTy ntc (.fnPtr inputs output) = .fnPtr (inputs.map (gs.substSymTy ntc)) (gs.substSymTy ntc output) := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, SymTy.fnPtr.injEq, and_true]
  rw [map_attach_eq_rf, map_attach_eq_rf, List.map_map]; rfl
@[simp] private theorem reorg_substSymTy_typeVar (gs : GenSubst) (ntc : Nat) (vid : TypeVarId) :
    gs.substSymTy ntc (.typeVar vid) = if vid < gs.numTypes then gs.tySubst vid else .typeVar vid := by
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics, GenSubst.tyArgs]
  by_cases hlt : vid < gs.numTypes <;> simp [hlt]
@[simp] private theorem reorg_substSymTy_adt (gs : GenSubst) (ntc : Nat)
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) :
    gs.substSymTy ntc (.adt id rs ts cs trs) =
      .adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs (trs.map (gs.reorgSubstSymTraitRef ntc)) := by
  have hr := map_substRegArg_substBodyRegion gs rs
  simp only [SymTy.substRegion, SymTy.substGenerics, SymTy.fnDef.injEq, true_and] at hr
  simp only [GenSubst.substSymTy, SymTy.substRegion, SymTy.substGenerics]
  congr 1
  · rw [map_attach_eq_rf, map_attach_eq_rf, List.map_map]; rfl
  · rw [map_attach_eq_rf, map_attach_eq_rf, List.map_map]; rfl
@[simp] private theorem reorg_substSymTy_traitType (gs : GenSubst) (ntc : Nat) (tr : SymTraitRef) (aid : AssocTypeId) :
    gs.substSymTy ntc (.traitType tr aid) = .traitType (gs.reorgSubstSymTraitRef ntc tr) aid := by
  simp [GenSubst.substSymTy, GenSubst.reorgSubstSymTraitRef, SymTy.substRegion, SymTy.substGenerics]
@[simp] private theorem reorg_substSymTraitRef_clause (gs : GenSubst) (ntc : Nat) (cid : TraitClauseId) :
    gs.reorgSubstSymTraitRef ntc (.clause cid) = if cid < ntc then gs.traitSubst cid else .clause cid := by
  simp only [GenSubst.reorgSubstSymTraitRef, SymTraitRef.substRegion, SymTraitRef.substGenerics, GenSubst.trArgs]
  by_cases hlt : cid < ntc <;> simp [hlt]
@[simp] private theorem reorg_substSymTraitRef_selfId (gs : GenSubst) (ntc : Nat) :
    gs.reorgSubstSymTraitRef ntc .selfId = .selfId := by
  simp [GenSubst.reorgSubstSymTraitRef, SymTraitRef.substRegion, SymTraitRef.substGenerics]
@[simp] private theorem reorg_substSymTraitRef_parentClause (gs : GenSubst) (ntc : Nat) (b : SymTraitRef) (cid : TraitClauseId) :
    gs.reorgSubstSymTraitRef ntc (.parentClause b cid) = .parentClause (gs.reorgSubstSymTraitRef ntc b) cid := by
  simp [GenSubst.reorgSubstSymTraitRef, SymTraitRef.substRegion, SymTraitRef.substGenerics]
@[simp] private theorem reorg_substSymTraitRef_itemClause (gs : GenSubst) (ntc : Nat) (b : SymTraitRef) (aid : AssocTypeId) (cid : TraitClauseId) :
    gs.reorgSubstSymTraitRef ntc (.itemClause b aid cid) = .itemClause (gs.reorgSubstSymTraitRef ntc b) aid cid := by
  simp [GenSubst.reorgSubstSymTraitRef, SymTraitRef.substRegion, SymTraitRef.substGenerics]
@[simp] private theorem reorg_substSymTraitRef_traitImpl (gs : GenSubst) (ntc : Nat)
    (id : TraitImplId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef) :
    gs.reorgSubstSymTraitRef ntc (.traitImpl id rs ts cs trs) =
      .traitImpl id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs (trs.map (gs.reorgSubstSymTraitRef ntc)) := by
  have hr := map_substRegArg_substBodyRegion gs rs
  simp only [SymTy.substRegion, SymTy.substGenerics, SymTy.fnDef.injEq, true_and] at hr
  simp only [GenSubst.reorgSubstSymTraitRef, SymTraitRef.substRegion, SymTraitRef.substGenerics]
  congr 1
  · rw [map_attach_eq_rf, map_attach_eq_rf, List.map_map]; rfl
  · rw [map_attach_eq_rf, map_attach_eq_rf, List.map_map]; rfl
@[simp] private theorem reorg_substSymTraitRef_builtinOrAuto (gs : GenSubst) (ntc : Nat)
    (tid : TraitDeclId) (assocTys : List (AssocTypeId × SymTy)) :
    gs.reorgSubstSymTraitRef ntc (.builtinOrAuto tid assocTys) =
      .builtinOrAuto tid (assocTys.map fun (a, t) => (a, gs.substSymTy ntc t)) := by
  simp only [GenSubst.reorgSubstSymTraitRef, GenSubst.substSymTy, SymTraitRef.substRegion,
    SymTraitRef.substGenerics, SymTraitRef.builtinOrAuto.injEq, true_and]
  rw [map_attach_pair_rf, map_attach_pair_rf, List.map_map]; rfl

/-! ### `SymVal` Predicate Bridges (`canEndMutBor`, `canSplitPendingMut`, `isPlain`) -/

private theorem reorg_genCanEndMutBor_eq (v : SymVal) : genCanEndMutBor v = v.canEndMutBor := by
  induction v using SymVal.ind with
  | box _ ih | borrowMut _ _ ih => simp [genCanEndMutBor, SymVal.canEndMutBor, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [genCanEndMutBor, SymVal.canEndMutBor, all_attach_eq_rf]
    apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
    exact ⟨fun h f hf => (ih f hf) ▸ h f hf, fun h f hf => (ih f hf).trans (h f hf)⟩
  | _ => simp [genCanEndMutBor, SymVal.canEndMutBor]

private theorem reorg_genCanSplitPendingMut_eq (v : SymVal) :
    genCanSplitPendingMut v = v.canSplitPendingMut := by
  induction v using SymVal.ind with
  | box _ ih | borrowMut _ _ ih => simp [genCanSplitPendingMut, SymVal.canSplitPendingMut, ih]
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [genCanSplitPendingMut, SymVal.canSplitPendingMut, all_attach_eq_rf]
    apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true]
    exact ⟨fun h f hf => (ih f hf) ▸ h f hf, fun h f hf => (ih f hf).trans (h f hf)⟩
  | _ => simp [genCanSplitPendingMut, SymVal.canSplitPendingMut]

@[simp] theorem canEndMutBor_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    (substGSymVal gs ntc v).canEndMutBor = v.canEndMutBor := by
  rw [← reorg_genCanEndMutBor_eq, substGSymVal_canEndMutBor, reorg_genCanEndMutBor_eq]

@[simp] theorem canSplitPendingMut_substGSymVal (gs : GenSubst) (ntc : Nat) (v : SymVal) :
    (substGSymVal gs ntc v).canSplitPendingMut = v.canSplitPendingMut := by
  rw [← reorg_genCanSplitPendingMut_eq, substGSymVal_canSplitPendingMut, reorg_genCanSplitPendingMut_eq]

private theorem isPlain_imp_canSplitPendingMut {v : SymVal} (h : v.isPlain = true) :
    v.canSplitPendingMut = true := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | sym _ _ => simp [SymVal.canSplitPendingMut]
  | box _ ih => simpa [SymVal.canSplitPendingMut] using ih (by simpa [SymVal.isPlain] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.isPlain, all_attach_eq_rf, List.all_eq_true] at h
    simp only [SymVal.canSplitPendingMut, all_attach_eq_rf, List.all_eq_true]
    exact fun f hf => ih f hf (h f hf)
  | _ => simp [SymVal.isPlain] at h

private theorem valToAbsEntries?_of_isPlainOrBot {v : SymVal} (h : v.isPlainOrBot = true) :
    valToAbsEntries? v = some [] := by
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ | boxDerefPtr _ _ | bot _ | sym _ _ => simp [valToAbsEntries?]
  | box inner ih => simpa [valToAbsEntries?] using ih (by simpa [SymVal.isPlainOrBot] using h)
  | tuple fs ih | variant _ _ _ fs ih | array _ fs ih | slice _ fs ih =>
    simp only [SymVal.isPlainOrBot, all_attach_eq_rf, List.all_eq_true] at h
    simp only [valToAbsEntries?]
    induction fs with
    | nil => simp [valListToAbsEntries?]
    | cons x xs ihxs =>
      simp only [valListToAbsEntries?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq]
      exact ⟨[], ih x (.head _) (h x (.head _)), [],
        ihxs (fun y hy => ih y (.tail _ hy)) (fun y hy => h y (.tail _ hy)), rfl⟩
  | _ => simp [SymVal.isPlainOrBot] at h

private theorem valToAbsEntries?_of_isPlain {v : SymVal} (h : v.isPlain = true) :
    valToAbsEntries? v = some [] :=
  valToAbsEntries?_of_isPlainOrBot (SymVal.isPlain_imp_isPlainOrBot v h)

/-! ### `ValidTyArgFlat`, `splitPendingArgOK`, & `hasMutBorrow` / `flatMut` Bridges -/

private theorem reorg_ValidTyArgFlat_flatMut {krate : Crate} {opaqueAdts : List TypeDeclId} {τ : SymTy}
    (hv : ValidTyArgFlat krate opaqueAdts τ) : τ.flatMut = true := by
  induction hv with
  | plain _ hnb => exact SymTy.hasBorrows_false_imp_flatMut _ hnb
  | mutRef _ _ hnb => simp [SymTy.flatMut, hnb]
  | shrRef _ _ hnb => simp [SymTy.flatMut, SymTy.hasBorrows_false_imp_flatMut _ hnb]
  | box _ ih => simpa [SymTy.flatMut] using ih
  | tuple _ ih => simp only [SymTy.flatMut, all_attach_eq_rf, List.all_eq_true]; exact ih
  | @adt id ts cs trs fieldTys _ _ htrs _ _ _ ih_ts _ =>
    simp only [SymTy.flatMut, Bool.and_eq_true, all_attach_eq_rf, List.all_eq_true]
    exact ⟨ih_ts, fun tr htr => SymTraitRef.hasBorrows_false_imp_flatMut tr (htrs tr htr).2⟩

private theorem reorg_ValidTyArgFlat_nestedMutShapeOk {krate : Crate} {opaqueAdts : List TypeDeclId} {τ : SymTy}
    (hv : ValidTyArgFlat krate opaqueAdts τ) : τ.nestedMutShapeOk = true :=
  SymTy.flatMut_imp_nestedMutShapeOk τ (reorg_ValidTyArgFlat_flatMut hv)

private theorem reorg_splitPendingArgOK_mkSym_of_regions_subset (σ : SymId) {τ : SymTy} {R : List RegionVar}
    (hsub : ∀ r ∈ τ.allRegions, r = .erased ∨ r ∈ R) :
    splitPendingArgOK R (SymVal.mkSym σ τ) τ = true := by
  dsimp only [SymVal.mkSym]
  split
  · simp only [splitPendingArgOK, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      List.all_eq_true, List.contains_eq_mem]
    exact Or.inl fun r hr => by simpa [beq_iff_eq, decide_eq_true_eq] using hsub r hr
  · rename_i hnb; simpa [splitPendingArgOK] using Bool.eq_false_iff.mpr hnb

private theorem reorg_splitPendingArgOK_mkSym_activeRegions (σ : SymId) {τ : SymTy}
    (hnoEr : .erased ∉ τ.allRegions) {R : List RegionVar}
    (hsub : ∀ r ∈ activeRegionsOf τ, r ∈ R) :
    splitPendingArgOK R (SymVal.mkSym σ τ) τ = true := by
  refine reorg_splitPendingArgOK_mkSym_of_regions_subset σ fun r hr => ?_
  by_cases her : r = .erased
  · exact absurd (her ▸ hr) hnoEr
  · exact Or.inr (hsub r (by simp [activeRegionsOf, hr, her]))

private theorem reorg_splitPendingArgOKDag_mkSym_of_regions_subset (σ : SymId) {τ : SymTy} {R : List RegionVar}
    (hsub : ∀ r ∈ τ.allRegions, r = .erased ∨ r ∈ R) :
    splitPendingArgOKDag R (SymVal.mkSym σ τ) τ = true := by
  dsimp only [SymVal.mkSym]
  split
  · simp only [splitPendingArgOKDag, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
      List.all_eq_true, List.contains_eq_mem]
    exact Or.inl fun r hr => by simpa [beq_iff_eq, decide_eq_true_eq] using hsub r hr
  · rename_i hnb; simpa [splitPendingArgOKDag] using Bool.eq_false_iff.mpr hnb

private theorem reorg_splitPendingArgOK_imp_dag {R : List RegionVar} :
    ∀ (v : SymVal) (ty : SymTy),
      splitPendingArgOK R v ty = true → splitPendingArgOKDag R v ty = true := by
  intro v
  induction v using SymVal.ind with
  | bool _ | int _ _ | char _ | fnDef _ =>
    intro ty h
    cases ty with
    | scalar s => cases s <;> simp [splitPendingArgOK] at h <;> simp [splitPendingArgOKDag]
    | fnDef _ _ => simp [splitPendingArgOK] at h; try simp [splitPendingArgOKDag]
    | _ => simp [splitPendingArgOK] at h
  | sym _ _ | symB _ _ =>
    intro ty h; rw [splitPendingArgOK] at h; rw [splitPendingArgOKDag]; exact h
  | loanMut _ ty_r =>
    intro ty h
    simp only [splitPendingArgOK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
    rcases h with ⟨rfl, hnb⟩; cases ty_r <;> simp_all [splitPendingArgOKDag, SymTy.hasBorrows]
  | borrowMut _ w ih =>
    intro ty h; cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOK] at h
      | Mut =>
        simp only [splitPendingArgOK, Bool.and_eq_true, Bool.not_eq_true'] at h
        simp only [splitPendingArgOKDag, Bool.and_eq_true]
        exact ⟨⟨h.1.1, SymTy.hasBorrows_false_imp_nestedMutShapeOk ty' h.1.2⟩, ih ty' h.2⟩
    | _ => simp [splitPendingArgOK] at h
  | borrowShr _ ty_v =>
    intro ty h; cases ty with
    | ref ρ' ty' k => cases k with | Mut => simp [splitPendingArgOK] at h | Shared => simpa [splitPendingArgOK, splitPendingArgOKDag] using h
    | _ => simp [splitPendingArgOK] at h
  | box _ ih =>
    intro ty h; cases ty with
    | box ty' => rw [splitPendingArgOK] at h; rw [splitPendingArgOKDag]; exact ih ty' h
    | _ => simp [splitPendingArgOK] at h
  | tuple vs ih =>
    intro ty h; cases ty with
    | tuple ts =>
      simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h
      simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true]
      exact ⟨h.1, fun ⟨⟨vᵢ, hv⟩, tᵢ⟩ hm => ih vᵢ hv tᵢ (h.2 (⟨vᵢ, hv⟩, tᵢ) hm)⟩
    | _ => simp [splitPendingArgOK] at h
  | array elemTy vs ih =>
    intro ty h; cases ty with
    | array ty' len =>
      simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h
      simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true]
      exact ⟨h.1, fun ⟨vᵢ, hv⟩ hm => ih vᵢ hv ty' (h.2 ⟨vᵢ, hv⟩ hm)⟩
    | _ => simp [splitPendingArgOK] at h
  | slice elemTy vs ih =>
    intro ty h; cases ty with
    | slice ty' =>
      simp only [splitPendingArgOK, List.all_eq_true] at h
      simp only [splitPendingArgOKDag, List.all_eq_true]
      exact fun ⟨vᵢ, hv⟩ hm => ih vᵢ hv ty' (h ⟨vᵢ, hv⟩ hm)
    | _ => simp [splitPendingArgOK] at h
  | _ => intro ty h; simp [splitPendingArgOK] at h

private theorem valListToAbsEntries?_zip_of_ok {α : Type}
    (f : α → SymTy → SymVal × List AbsProjEntry) (l1 : List α) (l2 : List SymTy)
    (hf : ∀ p ∈ l1.zip l2, ∃ es, valToAbsEntries? (f p.1 p.2).1 = some es) :
    ∃ es, valListToAbsEntries? ((l1.zip l2).map fun p => (f p.1 p.2).1) = some es := by
  induction l1 generalizing l2 with
  | nil => simp [valListToAbsEntries?]
  | cons x xs ih =>
    cases l2 with
    | nil => simp [valListToAbsEntries?]
    | cons t ts =>
      rw [List.zip_cons_cons, List.map_cons, valListToAbsEntries?]
      obtain ⟨e1, he1⟩ := hf (x, t) (.head _)
      obtain ⟨e2, he2⟩ := ih ts (fun p hp => hf p (.tail _ hp))
      exact ⟨e1 ++ e2, by simp [he1, he2]⟩

private theorem valListToAbsEntries?_map_of_ok {α : Type}
    (f : α → SymTy → SymVal × List AbsProjEntry) (l1 : List α) (t : SymTy)
    (hf : ∀ p ∈ l1, ∃ es, valToAbsEntries? (f p t).1 = some es) :
    ∃ es, valListToAbsEntries? (l1.map fun p => (f p t).1) = some es := by
  induction l1 with
  | nil => simp [valListToAbsEntries?]
  | cons x xs ih =>
    rw [List.map_cons, valListToAbsEntries?]
    obtain ⟨e1, he1⟩ := hf x (.head _)
    obtain ⟨e2, he2⟩ := ih (fun p hp => hf p (.tail _ hp))
    exact ⟨e1 ++ e2, by simp [he1, he2]⟩

private theorem valToAbsEntries?_splitPendingByTy_isSome {R : List RegionVar} {v : SymVal} {ty : SymTy}
    (h : splitPendingArgOK R v ty = true) :
    ∃ es, valToAbsEntries? (splitPendingByTy R v ty).1 = some es := by
  induction v using SymVal.ind generalizing ty with
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | loanMut _ _ =>
    simp [splitPendingByTy, valToAbsEntries?]
  | borrowMut ℓ w ih =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOK] at h
      | Mut =>
        simp only [splitPendingArgOK, Bool.and_eq_true, Bool.not_eq_true'] at h
        rw [splitPendingByTy]; dsimp only; split
        · exact ih h.2
        · rename_i hne; exact absurd h.1.1 hne
    | _ => simp [splitPendingArgOK] at h
  | borrowShr ℓ ty_v =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingArgOK] at h
      | Shared =>
        simp only [splitPendingArgOK, Bool.and_eq_true] at h
        have hm : ρ' ∈ R := List.contains_iff_mem.mp h.1.1
        rw [splitPendingByTy]; simp [hm, valToAbsEntries?]
    | _ => simp [splitPendingArgOK] at h
  | symB σ ty_s =>
    rw [splitPendingByTy]; split <;> (simp only [valToAbsEntries?]; try split) <;> exact ⟨_, rfl⟩
  | box w ih =>
    cases ty with
    | box ty' =>
      rw [splitPendingByTy]; obtain ⟨es, hes⟩ := ih (by rw [splitPendingArgOK] at h; exact h)
      exact ⟨es, by simpa [valToAbsEntries?] using hes⟩
    | _ => simp [splitPendingArgOK] at h
  | tuple vs ih =>
    cases ty with
    | tuple ts =>
      simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h
      rw [splitPendingByTy]; simp only [valToAbsEntries?, List.map_map, Function.comp_def]
      exact valListToAbsEntries?_zip_of_ok (fun p => splitPendingByTy R p.val) vs.attach ts
        (fun p hp => ih p.1.val p.1.property (h.2 p hp))
    | _ => simp [splitPendingArgOK] at h
  | array elemTy vs ih =>
    cases ty with
    | array ty' len =>
      simp only [splitPendingArgOK, Bool.and_eq_true, List.all_eq_true] at h
      rw [splitPendingByTy]; simp only [valToAbsEntries?, List.map_map, Function.comp_def]
      exact valListToAbsEntries?_map_of_ok (fun p => splitPendingByTy R p.val) vs.attach ty'
        (fun p hp => ih p.val p.property (h.2 p hp))
    | _ => simp [splitPendingArgOK] at h
  | slice elemTy vs ih =>
    cases ty with
    | slice ty' =>
      simp only [splitPendingArgOK, List.all_eq_true] at h
      rw [splitPendingByTy]; simp only [valToAbsEntries?, List.map_map, Function.comp_def]
      exact valListToAbsEntries?_map_of_ok (fun p => splitPendingByTy R p.val) vs.attach ty'
        (fun p hp => ih p.val p.property (h p hp))
    | _ => simp [splitPendingArgOK] at h
  | _ => simp [splitPendingArgOK] at h

private theorem valToAbsEntries?_splitPendingByTyDag_isSome {R : List RegionVar} {v : SymVal} {ty : SymTy}
    (h : splitPendingArgOKDag R v ty = true) :
    ∃ es, valToAbsEntries? (splitPendingByTyDag R v ty).1 = some es := by
  induction v using SymVal.ind generalizing ty with
  | bool _ | int _ _ | char _ | fnDef _ | sym _ _ | loanMut _ _ =>
    simp [splitPendingByTyDag, valToAbsEntries?]
  | borrowMut ℓ w ih =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Shared => simp [splitPendingArgOKDag] at h
      | Mut =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at h
        rw [splitPendingByTyDag]; dsimp only; split
        · exact ih h.2
        · rename_i hne; exact absurd h.1.1 hne
    | _ => simp [splitPendingArgOKDag] at h
  | borrowShr ℓ ty_v =>
    cases ty with
    | ref ρ' ty' k =>
      cases k with
      | Mut => simp [splitPendingArgOKDag] at h
      | Shared =>
        simp only [splitPendingArgOKDag, Bool.and_eq_true] at h
        have hm : ρ' ∈ R := List.contains_iff_mem.mp h.1.1
        rw [splitPendingByTyDag]; simp [hm, valToAbsEntries?]
    | _ => simp [splitPendingArgOKDag] at h
  | symB σ ty_s =>
    rw [splitPendingByTyDag]; split <;> (simp only [valToAbsEntries?]; try split) <;> exact ⟨_, rfl⟩
  | box w ih =>
    cases ty with
    | box ty' =>
      rw [splitPendingByTyDag]; obtain ⟨es, hes⟩ := ih (by rw [splitPendingArgOKDag] at h; exact h)
      exact ⟨es, by simpa [valToAbsEntries?] using hes⟩
    | _ => simp [splitPendingArgOKDag] at h
  | tuple vs ih =>
    cases ty with
    | tuple ts =>
      simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h
      rw [splitPendingByTyDag]; simp only [valToAbsEntries?, List.map_map, Function.comp_def]
      exact valListToAbsEntries?_zip_of_ok (fun p => splitPendingByTyDag R p.val) vs.attach ts
        (fun p hp => ih p.1.val p.1.property (h.2 p hp))
    | _ => simp [splitPendingArgOKDag] at h
  | array elemTy vs ih =>
    cases ty with
    | array ty' len =>
      simp only [splitPendingArgOKDag, Bool.and_eq_true, List.all_eq_true] at h
      rw [splitPendingByTyDag]; simp only [valToAbsEntries?, List.map_map, Function.comp_def]
      exact valListToAbsEntries?_map_of_ok (fun p => splitPendingByTyDag R p.val) vs.attach ty'
        (fun p hp => ih p.val p.property (h.2 p hp))
    | _ => simp [splitPendingArgOKDag] at h
  | slice elemTy vs ih =>
    cases ty with
    | slice ty' =>
      simp only [splitPendingArgOKDag, List.all_eq_true] at h
      rw [splitPendingByTyDag]; simp only [valToAbsEntries?, List.map_map, Function.comp_def]
      exact valListToAbsEntries?_map_of_ok (fun p => splitPendingByTyDag R p.val) vs.attach ty'
        (fun p hp => ih p.val p.property (h p hp))
    | _ => simp [splitPendingArgOKDag] at h
  | _ => simp [splitPendingArgOKDag] at h

mutual
  private theorem reorg_symTraitRef_hasMutBorrow_false_imp_flatMut (tr : SymTraitRef)
      (h : tr.hasMutBorrow = false) : tr.flatMut = true := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.flatMut]
    | parentClause b _ | itemClause b _ _ =>
      subst htr; simpa [SymTraitRef.flatMut] using
        reorg_symTraitRef_hasMutBorrow_false_imp_flatMut b (by simpa [SymTraitRef.hasMutBorrow] using h)
    | traitImpl id rs ts cs trs =>
      subst htr
      simp only [SymTraitRef.hasMutBorrow, Bool.or_eq_false_iff, List.any_eq_false,
        List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTraitRef.flatMut, Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies]
      exact ⟨fun ⟨t, ht⟩ => have := SymTraitRef.mem_traitImpl_types_sizeOf_lt (implId := id) (rs := rs) (cs := cs) (trs := trs) ht;
          reorg_symTy_hasMutBorrow_false_imp_flatMut t (h.1 ⟨t, ht⟩),
        fun ⟨r, hr⟩ => have := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt (implId := id) (rs := rs) (ts := ts) (cs := cs) hr;
          reorg_symTraitRef_hasMutBorrow_false_imp_flatMut r (h.2 ⟨r, hr⟩)⟩
    | builtinOrAuto tid assocTys =>
      subst htr
      simp only [SymTraitRef.hasMutBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTraitRef.flatMut, List.all_eq_true, List.mem_attach, true_implies]
      intro ⟨⟨a, t⟩, hm⟩
      have := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) hm
      exact reorg_symTy_hasMutBorrow_false_imp_flatMut t (h ⟨⟨a, t⟩, hm⟩)
  termination_by sizeOf tr

  private theorem reorg_symTy_hasMutBorrow_false_imp_flatMut (t : SymTy)
      (h : t.hasMutBorrow = false) : t.flatMut = true := by
    cases ht : t with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never => simp [SymTy.flatMut]
    | array e _ | slice e | box e | pattern e _ =>
      subst ht; simpa [SymTy.flatMut] using
        reorg_symTy_hasMutBorrow_false_imp_flatMut e (by simpa [SymTy.hasMutBorrow] using h)
    | ref _ inner k =>
      subst ht; cases k with
      | Mut => simp [SymTy.hasMutBorrow] at h
      | Shared => simpa [SymTy.flatMut] using
          reorg_symTy_hasMutBorrow_false_imp_flatMut inner (by simpa [SymTy.hasMutBorrow] using h)
    | tuple elems =>
      subst ht
      simp only [SymTy.hasMutBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTy.flatMut, List.all_eq_true, List.mem_attach, true_implies]
      intro ⟨e, he⟩; have := SymTy.mem_tuple_sizeOf_lt he
      exact reorg_symTy_hasMutBorrow_false_imp_flatMut e (h ⟨e, he⟩)
    | adt id rs ts cs trs =>
      subst ht
      simp only [SymTy.hasMutBorrow, Bool.or_eq_false_iff, List.any_eq_false, List.mem_attach,
        true_implies, Bool.not_eq_true] at h
      simp only [SymTy.flatMut, Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies]
      exact ⟨fun ⟨e, he⟩ => have := SymTy.mem_adt_types_sizeOf_lt (id := id) (rs := rs) (cs := cs) (trs := trs) he;
          reorg_symTy_hasMutBorrow_false_imp_flatMut e (h.1 ⟨e, he⟩),
        fun ⟨r, hr⟩ => have := SymTy.mem_adt_traitRefs_sizeOf_lt (id := id) (rs := rs) (ts := ts) (cs := cs) hr;
          reorg_symTraitRef_hasMutBorrow_false_imp_flatMut r (h.2 ⟨r, hr⟩)⟩
    | traitType tr _ =>
      subst ht; simpa [SymTy.flatMut] using
        reorg_symTraitRef_hasMutBorrow_false_imp_flatMut tr (by simpa [SymTy.hasMutBorrow] using h)
  termination_by sizeOf t
end

mutual
  private theorem reorg_symTraitRef_hasMutBorrow_substRegion (f : RegionVar → RegionVar) (tr : SymTraitRef) :
      (tr.substRegion f).hasMutBorrow = tr.hasMutBorrow := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.substRegion, SymTraitRef.hasMutBorrow]
    | parentClause b _ | itemClause b _ _ =>
      subst htr; simpa [SymTraitRef.substRegion, SymTraitRef.hasMutBorrow] using
        reorg_symTraitRef_hasMutBorrow_substRegion f b
    | traitImpl id rs ts cs trs =>
      subst htr; apply Bool.eq_iff_iff.mpr
      simp only [SymTraitRef.substRegion, SymTraitRef.hasMutBorrow, Bool.or_eq_true,
        List.any_eq_true, List.mem_attach, true_and, Subtype.exists, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro (⟨_, ⟨t, ht, rfl⟩, hb⟩ | ⟨_, ⟨r, hr, rfl⟩, hb⟩)
        · have := SymTraitRef.mem_traitImpl_types_sizeOf_lt (implId := id) (rs := rs) (cs := cs) (trs := trs) ht
          exact Or.inl ⟨t, ht, (reorg_symTy_hasMutBorrow_substRegion f t) ▸ hb⟩
        · have := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt (implId := id) (rs := rs) (ts := ts) (cs := cs) hr
          exact Or.inr ⟨r, hr, (reorg_symTraitRef_hasMutBorrow_substRegion f r) ▸ hb⟩
      · rintro (⟨t, ht, hb⟩ | ⟨r, hr, hb⟩)
        · have := SymTraitRef.mem_traitImpl_types_sizeOf_lt (implId := id) (rs := rs) (cs := cs) (trs := trs) ht
          exact Or.inl ⟨_, ⟨t, ht, rfl⟩, (reorg_symTy_hasMutBorrow_substRegion f t).trans hb⟩
        · have := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt (implId := id) (rs := rs) (ts := ts) (cs := cs) hr
          exact Or.inr ⟨_, ⟨r, hr, rfl⟩, (reorg_symTraitRef_hasMutBorrow_substRegion f r).trans hb⟩
    | builtinOrAuto tid assocTys =>
      subst htr; apply Bool.eq_iff_iff.mpr
      simp only [SymTraitRef.substRegion, SymTraitRef.hasMutBorrow, List.any_eq_true,
        List.mem_attach, true_and, Subtype.exists, List.mem_map, Prod.exists]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, _, ⟨a₀, t₀, hm, heq⟩, hb⟩; cases heq
        have : sizeOf t₀ < 1 + tid + sizeOf assocTys := by
          have h' := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) hm
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h'; exact h'
        exact ⟨a, t₀, hm, (reorg_symTy_hasMutBorrow_substRegion f t₀) ▸ hb⟩
      · rintro ⟨a, t₀, hm, hb⟩
        have : sizeOf t₀ < 1 + tid + sizeOf assocTys := by
          have h' := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) hm
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h'; exact h'
        exact ⟨a, t₀.substRegion f, ⟨a, t₀, hm, rfl⟩, (reorg_symTy_hasMutBorrow_substRegion f t₀).trans hb⟩
  termination_by sizeOf tr

  private theorem reorg_symTy_hasMutBorrow_substRegion (f : RegionVar → RegionVar) (t : SymTy) :
      (t.substRegion f).hasMutBorrow = t.hasMutBorrow := by
    cases ht : t with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never =>
      simp [SymTy.substRegion, SymTy.hasMutBorrow]
    | array e _ | slice e | box e | pattern e _ =>
      subst ht; simpa [SymTy.substRegion, SymTy.hasMutBorrow] using reorg_symTy_hasMutBorrow_substRegion f e
    | ref _ inner k =>
      subst ht; cases k with
      | Mut => simp [SymTy.substRegion, SymTy.hasMutBorrow]
      | Shared => simpa [SymTy.substRegion, SymTy.hasMutBorrow] using reorg_symTy_hasMutBorrow_substRegion f inner
    | tuple elems =>
      subst ht; apply Bool.eq_iff_iff.mpr
      simp only [SymTy.substRegion, SymTy.hasMutBorrow, List.any_eq_true, List.mem_attach,
        true_and, Subtype.exists, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, ⟨e, he, rfl⟩, hb⟩; have := SymTy.mem_tuple_sizeOf_lt he
        exact ⟨e, he, (reorg_symTy_hasMutBorrow_substRegion f e) ▸ hb⟩
      · rintro ⟨e, he, hb⟩; have := SymTy.mem_tuple_sizeOf_lt he
        exact ⟨_, ⟨e, he, rfl⟩, (reorg_symTy_hasMutBorrow_substRegion f e).trans hb⟩
    | adt id rs ts cs trs =>
      subst ht; apply Bool.eq_iff_iff.mpr
      simp only [SymTy.substRegion, SymTy.hasMutBorrow, Bool.or_eq_true, List.any_eq_true,
        List.mem_attach, true_and, Subtype.exists, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro (⟨_, ⟨e, he, rfl⟩, hb⟩ | ⟨_, ⟨r, hr, rfl⟩, hb⟩)
        · have := SymTy.mem_adt_types_sizeOf_lt (id := id) (rs := rs) (cs := cs) (trs := trs) he
          exact Or.inl ⟨e, he, (reorg_symTy_hasMutBorrow_substRegion f e) ▸ hb⟩
        · have := SymTy.mem_adt_traitRefs_sizeOf_lt (id := id) (rs := rs) (ts := ts) (cs := cs) hr
          exact Or.inr ⟨r, hr, (reorg_symTraitRef_hasMutBorrow_substRegion f r) ▸ hb⟩
      · rintro (⟨e, he, hb⟩ | ⟨r, hr, hb⟩)
        · have := SymTy.mem_adt_types_sizeOf_lt (id := id) (rs := rs) (cs := cs) (trs := trs) he
          exact Or.inl ⟨_, ⟨e, he, rfl⟩, (reorg_symTy_hasMutBorrow_substRegion f e).trans hb⟩
        · have := SymTy.mem_adt_traitRefs_sizeOf_lt (id := id) (rs := rs) (ts := ts) (cs := cs) hr
          exact Or.inr ⟨_, ⟨r, hr, rfl⟩, (reorg_symTraitRef_hasMutBorrow_substRegion f r).trans hb⟩
    | traitType tr _ =>
      subst ht; simpa [SymTy.substRegion, SymTy.hasMutBorrow] using reorg_symTraitRef_hasMutBorrow_substRegion f tr
  termination_by sizeOf t
end

mutual
  private theorem reorg_symTraitRef_hasMutBorrow_substGenerics_false (regArgs : List RegionVar)
      (tyArgs : List SymTy) (trArgs : List SymTraitRef)
      (hty : ∀ t ∈ tyArgs, t.hasMutBorrow = false)
      (htr : ∀ r ∈ trArgs, r.hasMutBorrow = false)
      (tr : SymTraitRef) (hnb : tr.hasMutBorrow = false) :
      (tr.substGenerics regArgs tyArgs trArgs).hasMutBorrow = false := by
    cases htr₀ : tr with
    | clause cid =>
      subst htr₀; simp only [SymTraitRef.substGenerics]
      cases hget : trArgs[cid]? with
      | none => simp [SymTraitRef.hasMutBorrow]
      | some r => exact htr r (List.mem_of_getElem? hget)
    | selfId => simp [SymTraitRef.substGenerics, SymTraitRef.hasMutBorrow]
    | parentClause b _ | itemClause b _ _ =>
      subst htr₀; simpa [SymTraitRef.substGenerics, SymTraitRef.hasMutBorrow] using
        reorg_symTraitRef_hasMutBorrow_substGenerics_false regArgs tyArgs trArgs hty htr b
          (by simpa [SymTraitRef.hasMutBorrow] using hnb)
    | traitImpl id rs ts cs trs =>
      subst htr₀
      simp only [SymTraitRef.hasMutBorrow, Bool.or_eq_false_iff, List.any_eq_false,
        List.mem_attach, true_implies, Bool.not_eq_true] at hnb
      simp only [SymTraitRef.substGenerics, SymTraitRef.hasMutBorrow, Bool.or_eq_false_iff,
        List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      refine ⟨fun ⟨t', ht'⟩ => ?_, fun ⟨r', hr'⟩ => ?_⟩
      · obtain ⟨⟨t, ht⟩, _, rfl⟩ := List.mem_map.mp ht'
        have := SymTraitRef.mem_traitImpl_types_sizeOf_lt (implId := id) (rs := rs) (cs := cs) (trs := trs) ht
        exact reorg_symTy_hasMutBorrow_substGenerics_false regArgs tyArgs trArgs hty htr t (hnb.1 ⟨t, ht⟩)
      · obtain ⟨⟨r, hr⟩, _, rfl⟩ := List.mem_map.mp hr'
        have := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt (implId := id) (rs := rs) (ts := ts) (cs := cs) hr
        exact reorg_symTraitRef_hasMutBorrow_substGenerics_false regArgs tyArgs trArgs hty htr r (hnb.2 ⟨r, hr⟩)
    | builtinOrAuto tid assocTys =>
      subst htr₀
      simp only [SymTraitRef.hasMutBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb
      simp only [SymTraitRef.substGenerics, SymTraitRef.hasMutBorrow, List.any_eq_false,
        List.mem_attach, true_implies, Bool.not_eq_true]
      intro ⟨⟨a, t'⟩, hm'⟩
      obtain ⟨⟨⟨a₀, t⟩, hm⟩, _, heq⟩ := List.mem_map.mp hm'
      cases heq
      have : sizeOf t < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) :=
        SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) hm
      exact reorg_symTy_hasMutBorrow_substGenerics_false regArgs tyArgs trArgs hty htr t (hnb ⟨(a₀, t), hm⟩)
  termination_by sizeOf tr

  private theorem reorg_symTy_hasMutBorrow_substGenerics_false (regArgs : List RegionVar)
      (tyArgs : List SymTy) (trArgs : List SymTraitRef)
      (hty : ∀ t ∈ tyArgs, t.hasMutBorrow = false)
      (htr : ∀ r ∈ trArgs, r.hasMutBorrow = false)
      (t : SymTy) (hnb : t.hasMutBorrow = false) :
      (t.substGenerics regArgs tyArgs trArgs).hasMutBorrow = false := by
    cases ht₀ : t with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | never => simp [SymTy.substGenerics, SymTy.hasMutBorrow]
    | typeVar vid =>
      subst ht₀; simp only [SymTy.substGenerics]
      cases hget : tyArgs[vid]? with
      | none => simp [SymTy.hasMutBorrow]
      | some τ => exact hty τ (List.mem_of_getElem? hget)
    | array e _ | slice e | box e | pattern e _ =>
      subst ht₀; simpa [SymTy.substGenerics, SymTy.hasMutBorrow] using
        reorg_symTy_hasMutBorrow_substGenerics_false regArgs tyArgs trArgs hty htr e
          (by simpa [SymTy.hasMutBorrow] using hnb)
    | ref _ inner k =>
      subst ht₀; cases k with
      | Mut => simp [SymTy.hasMutBorrow] at hnb
      | Shared =>
        simpa [SymTy.substGenerics, SymTy.hasMutBorrow] using
          reorg_symTy_hasMutBorrow_substGenerics_false regArgs tyArgs trArgs hty htr inner
            (by simpa [SymTy.hasMutBorrow] using hnb)
    | tuple elems =>
      subst ht₀
      simp only [SymTy.hasMutBorrow, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at hnb
      simp only [SymTy.substGenerics, SymTy.hasMutBorrow, List.any_eq_false,
        List.mem_attach, true_implies, Bool.not_eq_true]
      intro ⟨e', he'⟩
      obtain ⟨⟨e, he⟩, _, rfl⟩ := List.mem_map.mp he'
      have := SymTy.mem_tuple_sizeOf_lt he
      exact reorg_symTy_hasMutBorrow_substGenerics_false regArgs tyArgs trArgs hty htr e (hnb ⟨e, he⟩)
    | adt id rs ts cs trs =>
      subst ht₀
      simp only [SymTy.hasMutBorrow, Bool.or_eq_false_iff, List.any_eq_false, List.mem_attach,
        true_implies, Bool.not_eq_true] at hnb
      simp only [SymTy.substGenerics, SymTy.hasMutBorrow, Bool.or_eq_false_iff, List.any_eq_false,
        List.mem_attach, true_implies, Bool.not_eq_true]
      refine ⟨fun ⟨e', he'⟩ => ?_, fun ⟨r', hr'⟩ => ?_⟩
      · obtain ⟨⟨e, he⟩, _, rfl⟩ := List.mem_map.mp he'
        have := SymTy.mem_adt_types_sizeOf_lt (id := id) (rs := rs) (cs := cs) (trs := trs) he
        exact reorg_symTy_hasMutBorrow_substGenerics_false regArgs tyArgs trArgs hty htr e (hnb.1 ⟨e, he⟩)
      · obtain ⟨⟨r, hr⟩, _, rfl⟩ := List.mem_map.mp hr'
        have := SymTy.mem_adt_traitRefs_sizeOf_lt (id := id) (rs := rs) (ts := ts) (cs := cs) hr
        exact reorg_symTraitRef_hasMutBorrow_substGenerics_false regArgs tyArgs trArgs hty htr r (hnb.2 ⟨r, hr⟩)
    | traitType tr _ =>
      subst ht₀; simpa [SymTy.substGenerics, SymTy.hasMutBorrow] using
        reorg_symTraitRef_hasMutBorrow_substGenerics_false regArgs tyArgs trArgs hty htr tr
          (by simpa [SymTy.hasMutBorrow] using hnb)
  termination_by sizeOf t
end

private theorem reorg_hasMutBorrow_false_substSymTy (gs : GenSubst) (ntc : Nat)
    (hty : ∀ vid < gs.numTypes, (gs.tySubst vid).hasMutBorrow = false)
    (htr : ∀ cid < ntc, (gs.traitSubst cid).hasMutBorrow = false)
    {t : SymTy} (hnb : t.hasMutBorrow = false) :
    (gs.substSymTy ntc t).hasMutBorrow = false ∧ (gs.substSymTy ntc t).flatMut = true := by
  have h1 : (gs.substSymTy ntc t).hasMutBorrow = false := by
    unfold GenSubst.substSymTy
    refine reorg_symTy_hasMutBorrow_substGenerics_false gs.regArgs gs.tyArgs (gs.trArgs ntc) ?_ ?_ _
      ((reorg_symTy_hasMutBorrow_substRegion gs.substBodyRegion t).trans hnb)
    · intro τ hτ; simp only [GenSubst.tyArgs, List.mem_map, List.mem_range] at hτ
      obtain ⟨vid, hvid, rfl⟩ := hτ; exact hty vid hvid
    · intro r hr; simp only [GenSubst.trArgs, List.mem_map, List.mem_range] at hr
      obtain ⟨cid, hcid, rfl⟩ := hr; exact htr cid hcid
  exact ⟨h1, reorg_symTy_hasMutBorrow_false_imp_flatMut _ h1⟩

end ReorgFanoutHelpers

/-! ## Section 1: `SymLoanTarget` & `ReleaseAbsEntries` Substitution Under `substGSymState` -/

section TargetAndReleaseSubst

/-- Syntactic substitution on `SymLoanTarget`, preserving `aid` and `entryIdx`. -/
def substGSymLoanTarget (gs : GenSubst) (ntc : Nat) : SymLoanTarget → SymLoanTarget
  | .symHole h => .symHole (substGSymHole gs ntc h)
  | .absHole aid idx C => .absHole aid idx (substGSymValCtx gs ntc C)

/-- Exact shifted entry index of entry `idx` of `A` inside `(substGRegionAbsDedup gs ntc tyVarsOfReg A).entries`. -/
def substAbsEntryIdx (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (A : RegionAbs) (idx : Nat) : Nat :=
  ((A.entries.take idx).flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)).length

/-- Resolve the shifted entry index of `(aid, idx)` in `Ω`. -/
def findSubstAbsEntryIdx? (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (aid : AbsId) (idx : Nat) :
    Option Nat :=
  (Ω.findAbs? aid).bind fun A =>
    if idx < A.entries.length then some (substAbsEntryIdx gs ntc tyVarsOfReg A idx) else none

/-- State-aware `SymLoanTarget` substitution accounting for vacuous projector drops in `A.entries`. -/
def substGSymLoanTargetInState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) :
    SymLoanTarget → SymLoanTarget
  | .symHole h => .symHole (substGSymHole gs ntc h)
  | .absHole aid idx C =>
    match Ω.findAbs? aid with
    | some A => .absHole aid (substAbsEntryIdx gs ntc tyVarsOfReg A idx) (substGSymValCtx gs ntc C)
    | none => .absHole aid idx (substGSymValCtx gs ntc C)

@[simp] theorem insideAbs_substGSymLoanTarget (gs : GenSubst) (ntc : Nat) (t : SymLoanTarget) :
    (substGSymLoanTarget gs ntc t).insideAbs = t.insideAbs := by cases t <;> rfl
@[simp] theorem absId?_substGSymLoanTarget (gs : GenSubst) (ntc : Nat) (t : SymLoanTarget) :
    (substGSymLoanTarget gs ntc t).absId? = t.absId? := by cases t <;> rfl
@[simp] theorem insideBorrowMut_substGSymLoanTarget (gs : GenSubst) (ntc : Nat) (t : SymLoanTarget) :
    (substGSymLoanTarget gs ntc t).insideBorrowMut = t.insideBorrowMut := by
  cases t <;> simp [substGSymLoanTarget, SymLoanTarget.insideBorrowMut, SymHole.insideBorrowMut]
@[simp] theorem insideLoanShr_substGSymLoanTarget (gs : GenSubst) (ntc : Nat) (t : SymLoanTarget) :
    (substGSymLoanTarget gs ntc t).insideLoanShr = t.insideLoanShr := by
  cases t <;> simp [substGSymLoanTarget, SymLoanTarget.insideLoanShr, SymHole.insideLoanShr]
@[simp] theorem isNonTopAbsHole_substGSymLoanTarget (gs : GenSubst) (ntc : Nat) (t : SymLoanTarget) :
    (substGSymLoanTarget gs ntc t).isNonTopAbsHole = t.isNonTopAbsHole := by
  cases t with | symHole _ => rfl | absHole _ _ C => cases C <;> rfl

@[simp] theorem insideAbs_substGSymLoanTargetInState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (t : SymLoanTarget) :
    (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t).insideAbs = t.insideAbs := by
  cases t with | symHole _ => rfl | absHole aid _ _ => dsimp only [substGSymLoanTargetInState]; split <;> rfl
@[simp] theorem absId?_substGSymLoanTargetInState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (t : SymLoanTarget) :
    (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t).absId? = t.absId? := by
  cases t with | symHole _ => rfl | absHole aid _ _ => dsimp only [substGSymLoanTargetInState]; split <;> rfl
@[simp] theorem insideBorrowMut_substGSymLoanTargetInState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (t : SymLoanTarget) :
    (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t).insideBorrowMut = t.insideBorrowMut := by
  cases t with
  | symHole _ => simp [substGSymLoanTargetInState, SymLoanTarget.insideBorrowMut, SymHole.insideBorrowMut]
  | absHole aid _ _ => dsimp only [substGSymLoanTargetInState]; split <;> simp [SymLoanTarget.insideBorrowMut]
@[simp] theorem insideLoanShr_substGSymLoanTargetInState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (t : SymLoanTarget) :
    (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t).insideLoanShr = t.insideLoanShr := by
  cases t with
  | symHole _ => simp [substGSymLoanTargetInState, SymLoanTarget.insideLoanShr, SymHole.insideLoanShr]
  | absHole aid _ _ => dsimp only [substGSymLoanTargetInState]; split <;> simp [SymLoanTarget.insideLoanShr]
@[simp] theorem isNonTopAbsHole_substGSymLoanTargetInState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (t : SymLoanTarget) :
    (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t).isNonTopAbsHole = t.isNonTopAbsHole := by
  cases t with
  | symHole _ => rfl
  | absHole aid _ C => dsimp only [substGSymLoanTargetInState]; cases Ω.findAbs? aid <;> cases C <;> rfl
@[simp] theorem notAbsBorrowMutTarget_substGSymLoanTargetInState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (t : SymLoanTarget) :
    (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t).notAbsBorrowMutTarget = t.notAbsBorrowMutTarget := by
  cases t with
  | symHole _ => rfl
  | absHole aid _ C => dsimp only [substGSymLoanTargetInState]; cases Ω.findAbs? aid <;> cases C <;> rfl

theorem substGAbsProjDedup_loanVal? (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {e : AbsProjEntry} {v_root : SymVal}
    (hv : e.loanVal? = some v_root) :
    ∃ e', substGAbsProjDedup gs ntc tyVarsOfReg e = [e'] ∧
      e'.loanVal? = some (substGSymVal gs ntc v_root) ∧ e'.kind = e.kind := by
  cases e with
  | loanMut ℓ ty =>
    simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv; rcases hv with rfl
    exact ⟨.loanMut ℓ (gs.substSymTy ntc ty), rfl, by simp [AbsProjEntry.loanVal?], rfl⟩
  | borrowMut ℓ v =>
    simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv; rcases hv with rfl
    exact ⟨.borrowMut ℓ (substGSymVal gs ntc v), rfl, by simp [AbsProjEntry.loanVal?], rfl⟩
  | loanShr ℓ snap =>
    simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv; rcases hv with rfl
    exact ⟨.loanShr ℓ (substGSymVal gs ntc snap), rfl, by simp [AbsProjEntry.loanVal?], rfl⟩
  | borrowShr ℓ ty =>
    simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv; rcases hv with rfl
    exact ⟨.borrowShr ℓ (gs.substSymTy ntc ty), rfl, by simp [AbsProjEntry.loanVal?], rfl⟩
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => simp [AbsProjEntry.loanVal?] at hv

private theorem list_getElem?_flatMap_singleton {α β : Type} :
    ∀ (xs : List α) (f : α → List β) {idx : Nat} {a : α} {b : β},
      xs[idx]? = some a → f a = [b] →
      (xs.flatMap f)[((xs.take idx).flatMap f).length]? = some b
  | [], _, _, _, _, h, _ => by simp at h
  | x :: xs, f, 0, a, b, h, hf => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [hf]
  | x :: xs, f, idx + 1, a, b, h, hf => by
    simp only [List.getElem?_cons_succ] at h
    have ih := list_getElem?_flatMap_singleton xs f h hf
    simp only [List.flatMap_cons, List.take_succ_cons, List.length_append]
    rw [List.getElem?_append_right (Nat.le_add_right _ _)]
    simpa [Nat.add_sub_cancel_left] using ih

theorem read?_substGSymLoanTargetInState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω : SymState} {t : SymLoanTarget} {v : SymVal}
    (hread : t.read? Ω = some v) :
    (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t).read?
        (substGSymState gs ntc tyVarsOfReg Ω) =
      some (substGSymVal gs ntc v) := by
  cases t with
  | symHole h =>
    simpa [substGSymLoanTargetInState, SymLoanTarget.read?] using
      read?_substGSymHole gs ntc tyVarsOfReg hread
  | absHole aid idx C =>
    simp only [SymLoanTarget.read?] at hread
    cases hfa : Ω.findAbs? aid with
    | none => simp [hfa] at hread
    | some A =>
      simp only [hfa] at hread
      cases hget : A.entries[idx]? with
      | none => simp [hget] at hread
      | some e =>
        simp only [hget, Option.bind_eq_some_iff] at hread
        rcases hread with ⟨v_root, hv_root, hex⟩
        obtain ⟨e', hfe', hv', _⟩ := substGAbsProjDedup_loanVal? gs ntc tyVarsOfReg hv_root
        have hget' : (substGRegionAbsDedup gs ntc tyVarsOfReg A).entries[substAbsEntryIdx gs ntc tyVarsOfReg A idx]? =
            some e' :=
          list_getElem?_flatMap_singleton A.entries (substGAbsProjDedup gs ntc tyVarsOfReg) hget hfe'
        simp only [substGSymLoanTargetInState, hfa, SymLoanTarget.read?,
          findAbs?_substGSymState, Option.map_some, hget', hv', Option.bind_some]
        exact substGSymVal_extract? gs ntc hex

theorem read?_substGSymLoanTarget (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω : SymState} {t : SymLoanTarget} {v : SymVal}
    (hread : t.read? Ω = some v)
    (hidx : ∀ aid idx C A, t = .absHole aid idx C → Ω.findAbs? aid = some A →
      substAbsEntryIdx gs ntc tyVarsOfReg A idx = idx) :
    (substGSymLoanTarget gs ntc t).read? (substGSymState gs ntc tyVarsOfReg Ω) =
      some (substGSymVal gs ntc v) := by
  have heq : substGSymLoanTarget gs ntc t = substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t := by
    cases t with
    | symHole _ => rfl
    | absHole aid idx C =>
      dsimp only [substGSymLoanTarget, substGSymLoanTargetInState]
      cases hfa : Ω.findAbs? aid with
      | none => rfl
      | some A => dsimp only; rw [hidx aid idx C A rfl hfa]
  rw [heq]; exact read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hread

theorem updateAbsEntries_substGSymState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (Ω : SymState) (aid : AbsId)
    (es es' : List AbsProjEntry)
    (hes : es' = es.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg)) :
    substGSymState gs ntc tyVarsOfReg (Ω.updateAbsEntries aid es) =
      (substGSymState gs ntc tyVarsOfReg Ω).updateAbsEntries aid es' := by
  refine SymState.ext rfl rfl rfl ?_
  simp only [substGSymState, SymState.updateAbsEntries, List.map_map, Function.comp_def]
  refine List.map_congr_left fun A _ => ?_
  by_cases hid : (A.id == aid) = true
  · simp [hid, substGRegionAbsDedup, hes]
  · have hbf : (A.id == aid) = false := Bool.eq_false_iff.mpr hid; simp [hbf, substGRegionAbsDedup]

private theorem list_set_append_add {α : Type} :
    ∀ (l₁ l₂ : List α) (k : Nat) (a : α), (l₁ ++ l₂).set (l₁.length + k) a = l₁ ++ l₂.set k a
  | [], l₂, k, a => by simp
  | x :: l₁, l₂, k, a => by
    simp [List.length_cons, Nat.add_right_comm, List.set_cons_succ, list_set_append_add l₁ l₂ k a]

private theorem list_take_append_add {α : Type} :
    ∀ (l₁ l₂ : List α) (k : Nat), (l₁ ++ l₂).take (l₁.length + k) = l₁ ++ l₂.take k
  | [], l₂, k => by simp
  | x :: l₁, l₂, k => by
    simp [List.length_cons, Nat.add_right_comm, List.take_succ_cons, list_take_append_add l₁ l₂ k]

private theorem list_drop_append_add {α : Type} :
    ∀ (l₁ l₂ : List α) (k : Nat), (l₁ ++ l₂).drop (l₁.length + k) = l₂.drop k
  | [], l₂, k => by simp
  | x :: l₁, l₂, k => by
    simp [List.length_cons, Nat.add_right_comm, List.drop_succ_cons, list_drop_append_add l₁ l₂ k]

private theorem list_flatMap_set_singleton {α β : Type} :
    ∀ (xs : List α) (f : α → List β) {idx : Nat} {a a_new : α} {b b_new : β},
      xs[idx]? = some a → f a = [b] → f a_new = [b_new] →
      (xs.flatMap f).set ((xs.take idx).flatMap f).length b_new = (xs.set idx a_new).flatMap f
  | [], _, _, _, _, _, _, h, _, _ => by simp at h
  | x :: xs, f, 0, a, a_new, b, b_new, h, hfa, hfnew => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [hfa, hfnew]
  | x :: xs, f, idx + 1, a, a_new, b, b_new, h, hfa, hfnew => by
    simp only [List.getElem?_cons_succ] at h
    have ih := list_flatMap_set_singleton xs f h hfa hfnew
    simp only [List.flatMap_cons, List.take_succ_cons, List.length_append, List.set_cons_succ]
    rw [list_set_append_add, ih]

private theorem list_flatMap_splice_singleton {α β : Type} :
    ∀ (xs : List α) (f : α → List β) {idx : Nat} {a : α} {b : β} (es : List α),
      xs[idx]? = some a → f a = [b] →
      (xs.flatMap f).take ((xs.take idx).flatMap f).length ++ es.flatMap f ++
          (xs.flatMap f).drop (((xs.take idx).flatMap f).length + 1) =
        (xs.take idx ++ es ++ xs.drop (idx + 1)).flatMap f
  | [], _, _, _, _, _, h, _ => by simp at h
  | x :: xs, f, 0, a, b, es, h, hfa => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [hfa, List.flatMap_append]
  | x :: xs, f, idx + 1, a, b, es, h, hfa => by
    simp only [List.getElem?_cons_succ] at h
    have ih := list_flatMap_splice_singleton xs f es h hfa
    simp only [List.flatMap_cons, List.take_succ_cons, List.drop_succ_cons, List.length_append]
    rw [list_take_append_add, show (f x).length + ((xs.take idx).flatMap f).length + 1 =
        (f x).length + (((xs.take idx).flatMap f).length + 1) from by omega,
      list_drop_append_add]
    simpa [List.append_assoc, List.flatMap_append] using congrArg (f x ++ ·) ih

private def matchPlugAbsEntry (e : AbsProjEntry) (v_plug : SymVal) : Option AbsProjEntry :=
  match e, v_plug with
  | .loanMut _ _, .loanMut ℓ' ty' => some (.loanMut ℓ' ty')
  | .borrowMut _ _, .borrowMut ℓ' val' => some (.borrowMut ℓ' val')
  | .loanShr _ _, .loanShr ℓ' snap' => some (.loanShr ℓ' snap')
  | .borrowShr _ _, .borrowShr ℓ' ty' => some (.borrowShr ℓ' ty')
  | _, _ => none

private theorem substGAbsProjDedup_of_matchPlug (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId)
    {e e_new : AbsProjEntry} {v_root v_plug : SymVal}
    (hv : e.loanVal? = some v_root) (hm : matchPlugAbsEntry e v_plug = some e_new) :
    ∃ e' e_new',
      substGAbsProjDedup gs ntc tyVarsOfReg e = [e'] ∧
      substGAbsProjDedup gs ntc tyVarsOfReg e_new = [e_new'] ∧
      e'.loanVal? = some (substGSymVal gs ntc v_root) ∧
      matchPlugAbsEntry e' (substGSymVal gs ntc v_plug) = some e_new' := by
  cases e with
  | projLoans _ _ _ | projBorrows _ _ _ | symProj _ _ _ _ => simp [AbsProjEntry.loanVal?] at hv
  | loanMut ℓ ty =>
    cases v_plug <;> simp [matchPlugAbsEntry] at hm; subst hm
    simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv; rcases hv with rfl
    exact ⟨_, _, rfl, rfl, by simp [AbsProjEntry.loanVal?], by simp [matchPlugAbsEntry]⟩
  | borrowMut ℓ v =>
    cases v_plug <;> simp [matchPlugAbsEntry] at hm; subst hm
    simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv; rcases hv with rfl
    exact ⟨_, _, rfl, rfl, by simp [AbsProjEntry.loanVal?], by simp [matchPlugAbsEntry]⟩
  | loanShr ℓ s =>
    cases v_plug <;> simp [matchPlugAbsEntry] at hm; subst hm
    simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv; rcases hv with rfl
    exact ⟨_, _, rfl, rfl, by simp [AbsProjEntry.loanVal?], by simp [matchPlugAbsEntry]⟩
  | borrowShr ℓ ty =>
    cases v_plug <;> simp [matchPlugAbsEntry] at hm; subst hm
    simp only [AbsProjEntry.loanVal?, Option.some.injEq] at hv; rcases hv with rfl
    exact ⟨_, _, rfl, rfl, by simp [AbsProjEntry.loanVal?], by simp [matchPlugAbsEntry]⟩

private theorem replaceWithVal?_absHole_nonHole_eq {Ω : SymState} {aid : AbsId} {idx : Nat}
    {C : SymValCtx} {w : SymVal} (hne : C ≠ .hole) :
    (SymLoanTarget.absHole aid idx C).replaceWithVal? Ω w =
      match Ω.findAbs? aid with
      | none => none
      | some A =>
        match A.entries[idx]? with
        | none => none
        | some e =>
          match e.loanVal? with
          | none => none
          | some v_root =>
            if (C.extract? v_root).isSome then
              (matchPlugAbsEntry e (C.plug w)).map fun e' => Ω.updateAbsEntries aid (A.entries.set idx e')
            else none := by
  cases C with
  | hole => exact absurd rfl hne
  | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _
  | box _ | borrowMut _ _ | loanShr _ _ => rfl

theorem replaceWithVal?_substGSymLoanTargetInState_nonTop (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω Ω' : SymState} {t : SymLoanTarget} {w : SymVal}
    (hnonTop : t.isNonTopAbsHole = true)
    (hrep : t.replaceWithVal? Ω w = some Ω') :
    (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t).replaceWithVal?
        (substGSymState gs ntc tyVarsOfReg Ω) (substGSymVal gs ntc w) =
      some (substGSymState gs ntc tyVarsOfReg Ω') := by
  cases t with
  | symHole h =>
    simpa [substGSymLoanTargetInState, SymLoanTarget.replaceWithVal?] using
      write?_substGSymHole gs ntc tyVarsOfReg hrep
  | absHole aid idx C =>
    have hne : C ≠ .hole := fun hc => by subst hc; simp [SymLoanTarget.isNonTopAbsHole] at hnonTop
    have hne' : substGSymValCtx gs ntc C ≠ .hole := by
      cases C with
      | hole => exact absurd rfl hne
      | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _
      | box _ | borrowMut _ _ | loanShr _ _ => intro h; cases h
    rw [replaceWithVal?_absHole_nonHole_eq hne] at hrep
    cases hfa : Ω.findAbs? aid with
    | none => simp [hfa] at hrep
    | some A =>
      simp only [hfa] at hrep
      cases hget : A.entries[idx]? with
      | none => simp [hget] at hrep
      | some e =>
        simp only [hget] at hrep
        cases hv : e.loanVal? with
        | none => simp [hv] at hrep
        | some v_root =>
          simp only [hv] at hrep; split at hrep <;> try contradiction
          rename_i hex; obtain ⟨v_mid, hv_mid⟩ := Option.isSome_iff_exists.mp hex
          have hex' : ((substGSymValCtx gs ntc C).extract? (substGSymVal gs ntc v_root)).isSome = true := by
            simp [substGSymVal_extract? gs ntc hv_mid]
          simp only [Option.map_eq_some_iff] at hrep; rcases hrep with ⟨e_new, he_new, rfl⟩
          obtain ⟨e', e_new', hfe', hfe_new', hv', hm'⟩ :=
            substGAbsProjDedup_of_matchPlug gs ntc tyVarsOfReg hv he_new
          have hget' : (substGRegionAbsDedup gs ntc tyVarsOfReg A).entries[substAbsEntryIdx gs ntc tyVarsOfReg A idx]? =
              some e' :=
            list_getElem?_flatMap_singleton A.entries (substGAbsProjDedup gs ntc tyVarsOfReg) hget hfe'
          simp only [substGSymLoanTargetInState, hfa]
          rw [replaceWithVal?_absHole_nonHole_eq hne']
          simp only [findAbs?_substGSymState, hfa, Option.map_some, hget', hv', hex', ↓reduceIte,
            ← substGSymVal_plug, hm', Option.map_some, Option.some.injEq]
          exact (updateAbsEntries_substGSymState gs ntc tyVarsOfReg Ω aid (A.entries.set idx e_new)
            ((substGRegionAbsDedup gs ntc tyVarsOfReg A).entries.set
              (substAbsEntryIdx gs ntc tyVarsOfReg A idx) e_new')
            (list_flatMap_set_singleton A.entries (substGAbsProjDedup gs ntc tyVarsOfReg)
              hget hfe' hfe_new')).symm

theorem replaceWithVal?_substGSymLoanTargetInState_hole (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω Ω' : SymState} {aid : AbsId} {idx : Nat}
    {w : SymVal} (hrep : (SymLoanTarget.absHole aid idx .hole).replaceWithVal? Ω w = some Ω')
    (hval : ∀ es, valToAbsEntries? w = some es →
      valToAbsEntries? (substGSymVal gs ntc w) =
        some (es.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg))) :
    (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω (.absHole aid idx .hole)).replaceWithVal?
        (substGSymState gs ntc tyVarsOfReg Ω) (substGSymVal gs ntc w) =
      some (substGSymState gs ntc tyVarsOfReg Ω') := by
  simp only [SymLoanTarget.replaceWithVal?] at hrep
  cases hfa : Ω.findAbs? aid with
  | none => simp [hfa] at hrep
  | some A =>
    simp only [hfa] at hrep
    cases hget : A.entries[idx]? with
    | none => simp [hget] at hrep
    | some e =>
      simp only [hget] at hrep
      cases hv : e.loanVal? with
      | none => simp [hv] at hrep
      | some v_root =>
        simp only [hv, SymValCtx.extract?_hole, Option.isSome_some, ↓reduceIte,
          Option.map_eq_some_iff] at hrep
        rcases hrep with ⟨es, hes, rfl⟩
        obtain ⟨e', hfe', hv', _⟩ := substGAbsProjDedup_loanVal? gs ntc tyVarsOfReg hv
        have hget' : (substGRegionAbsDedup gs ntc tyVarsOfReg A).entries[substAbsEntryIdx gs ntc tyVarsOfReg A idx]? =
            some e' :=
          list_getElem?_flatMap_singleton A.entries (substGAbsProjDedup gs ntc tyVarsOfReg) hget hfe'
        simp only [substGSymLoanTargetInState, hfa, substGSymValCtx, SymLoanTarget.replaceWithVal?,
          findAbs?_substGSymState, Option.map_some, hget', hv', SymValCtx.extract?_hole,
          Option.isSome_some, ↓reduceIte, hval es hes, Option.map_some, Option.some.injEq]
        exact (updateAbsEntries_substGSymState gs ntc tyVarsOfReg Ω aid
          (A.entries.take idx ++ es ++ A.entries.drop (idx + 1)) _
          (list_flatMap_splice_singleton A.entries (substGAbsProjDedup gs ntc tyVarsOfReg) es
            hget hfe')).symm

theorem replaceWithVal?_substGSymLoanTarget_nonTop (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω Ω' : SymState} {t : SymLoanTarget} {w : SymVal}
    (hnonTop : t.isNonTopAbsHole = true)
    (hrep : t.replaceWithVal? Ω w = some Ω')
    (hidx : ∀ aid idx C A, t = .absHole aid idx C → Ω.findAbs? aid = some A →
      substAbsEntryIdx gs ntc tyVarsOfReg A idx = idx) :
    (substGSymLoanTarget gs ntc t).replaceWithVal?
        (substGSymState gs ntc tyVarsOfReg Ω) (substGSymVal gs ntc w) =
      some (substGSymState gs ntc tyVarsOfReg Ω') := by
  have heq : substGSymLoanTarget gs ntc t = substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t := by
    cases t with
    | symHole _ => rfl
    | absHole aid idx C =>
      dsimp only [substGSymLoanTarget, substGSymLoanTargetInState]
      cases hfa : Ω.findAbs? aid with | none => rfl | some A => dsimp only; rw [hidx aid idx C A rfl hfa]
  rw [heq]; exact replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg hnonTop hrep

/-! ### `RegionAbs.hasNoLoans`, `canEndNow`, & `ReleaseAbsEntries` Under `substGSymState` -/

theorem RegionAbs.hasNoLoans_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {A : RegionAbs} (h : A.hasNoLoans = true) :
    (substGRegionAbsDedup gs ntc tyVarsOfReg A).hasNoLoans = true := by
  simp only [RegionAbs.hasNoLoans, List.all_eq_true, Bool.not_eq_true'] at h ⊢
  intro e' he'; simp only [substGRegionAbsDedup, List.mem_flatMap] at he'
  obtain ⟨e, he, hm⟩ := he'; have hfalse := h e he
  cases e with
  | projLoans _ _ _ | loanMut _ _ | loanShr _ _ => simp [AbsProjEntry.isActiveLoan] at hfalse
  | symProj _ _ _ il =>
    cases il with
    | true => simp [AbsProjEntry.isActiveLoan] at hfalse
    | false => simp only [substGAbsProjDedup, substGAbsProjDedup?] at hm; split at hm <;> simp at hm; subst hm; rfl
  | projBorrows _ _ _ =>
    simp only [substGAbsProjDedup, substGAbsProjDedup?] at hm; split at hm <;> simp at hm; subst hm; rfl
  | borrowMut _ _ | borrowShr _ _ => simp [substGAbsProjDedup, substGAbsProjDedup?] at hm; subst hm; rfl

theorem RegionAbs.canEndNow_substGRegionAbsDedup (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {A : RegionAbs} (h : A.canEndNow = true) :
    (substGRegionAbsDedup gs ntc tyVarsOfReg A).canEndNow = true := by
  rw [RegionAbs.canEndNow_iff] at h ⊢
  exact ⟨h.1, RegionAbs.hasNoLoans_substGRegionAbsDedup gs ntc tyVarsOfReg h.2.1, h.2.2⟩

private theorem findAbs?_mem_unique {Ω : SymState} {aid : AbsId} {A B : RegionAbs}
    (hfind : Ω.findAbs? aid = some A) (huniq : Ω.UniqueAbsAt aid)
    (hmem : B ∈ Ω.abs) (hid : B.id = aid) : B = A := by
  subst hid; rcases Ω with ⟨_, _, _, abs⟩; simp only [SymState.findAbs?] at hfind
  have hun : abs.countP (fun C => C.id == B.id) ≤ 1 := huniq; clear huniq
  induction abs with
  | nil => cases hmem
  | cons C Cs ihc =>
    simp only [List.find?_cons] at hfind
    rcases List.mem_cons.mp hmem with rfl | htl
    · simp only [beq_self_eq_true] at hfind; cases hfind; rfl
    · by_cases hc : (C.id == B.id) = true
      · simp only [hc, Option.some.injEq] at hfind; subst hfind
        have hcid : C.id = B.id := beq_iff_eq.mp hc
        have hpos : 1 ≤ Cs.countP (fun X => X.id == B.id) :=
          List.countP_pos_iff.mpr ⟨B, htl, beq_self_eq_true _⟩
        simp only [List.countP_cons, hc, ↓reduceIte] at hun; omega
      · have hcf : (C.id == B.id) = false := Bool.eq_false_iff.mpr hc
        simp only [hcf] at hfind
        simp only [List.countP_cons, hcf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hun
        exact ihc htl hfind hun

private theorem updateAbsEntries_substGSymState_eq_self_of_dropped (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω : SymState} {ancId : AbsId} {A_anc : RegionAbs}
    {pre suf : List AbsProjEntry} (hanc : Ω.findAbs? ancId = some A_anc)
    (huniq : Ω.UniqueAbsAt ancId)
    (heq_anc : substGRegionAbsDedup gs ntc tyVarsOfReg A_anc =
      substGRegionAbsDedup gs ntc tyVarsOfReg { A_anc with entries := pre ++ suf }) :
    substGSymState gs ntc tyVarsOfReg (Ω.updateAbsEntries ancId (pre ++ suf)) =
      substGSymState gs ntc tyVarsOfReg Ω := by
  refine SymState.ext rfl rfl rfl ?_
  simp only [substGSymState, SymState.updateAbsEntries, List.map_map, Function.comp_def]
  refine List.map_congr_left fun B hB => ?_
  by_cases hid : B.id = ancId
  · have hba := findAbs?_mem_unique hanc huniq hB hid; subst hba
    have hidb : (B.id == ancId) = true := beq_iff_eq.mpr hid
    simp only [hidb, ↓reduceIte]; exact heq_anc.symm
  · have hne : (B.id == ancId) = false := beq_false_of_ne hid; simp [hne]

/-- Pointwise compatibility predicate for `ReleaseAbsEntries` lowering under `substGSymState`. -/
inductive SubstReleaseEntriesSpec (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) (allowNested : Bool) (releasingAid : AbsId) :
    SymState → List AbsProjEntry → SymState → Prop where
  | nil (Ω : SymState) :
      SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid Ω [] Ω
  | borrowShr {Ω Ω' : SymState} {ℓ : LLBC.Loan} {ty : SymTy} {es : List AbsProjEntry} {u : LLBC.Unnamed}
      (hfresh : Ω.AnonFresh u)
      (hrest : SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid
        (Ω.setAnon u (.borrowShr ℓ ty)) es Ω') :
      SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid Ω (.borrowShr ℓ ty :: es) Ω'
  | borrowMutFlat {Ω Ω' : SymState} {ℓ : LLBC.Loan} {v' : SymVal} {ty : SymTy}
      {es : List AbsProjEntry} {u : LLBC.Unnamed} {σ : SymId}
      (hty : v'.absBorrowMutPointeeTy? = some ty) (hclean : v'.hasLoans = false ∧ v'.hasBorrows = false)
      (hty' : (substGSymVal gs ntc v').absBorrowMutPointeeTy? = some (gs.substSymTy ntc ty))
      (hclean' : (substGSymVal gs ntc v').hasBorrows = false)
      (hnb' : (gs.substSymTy ntc ty).hasBorrows = false)
      (hfreshAnon : Ω.AnonFresh u) (hfreshSym : Ω.SymFresh σ)
      (hrest : SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid
        (Ω.setAnon u (.borrowMut ℓ (.sym σ ty))) es Ω') :
      SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid Ω (.borrowMut ℓ v' :: es) Ω'
  | projBorrowsDrop {Ω Ω' : SymState} {σ : SymId} {ty ty' : SymTy} {R R' : List RegionVar}
      {es : List AbsProjEntry} {ancId : AbsId} {A_anc : RegionAbs} {pre suf : List AbsProjEntry}
      (hanc : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
      (hentries : A_anc.entries = pre ++ [.projLoans σ ty' R'] ++ suf)
      (hdropB : substGAbsProjDedup gs ntc tyVarsOfReg (.projBorrows σ ty R) = [])
      (hdropL : substGAbsProjDedup gs ntc tyVarsOfReg (.projLoans σ ty' R') = [])
      (hrest : SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid
        (Ω.updateAbsEntries ancId (pre ++ suf)) es Ω') :
      SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid Ω (.projBorrows σ ty R :: es) Ω'
  | projBorrowsKeep {Ω Ω' : SymState} {σ : SymId} {ty ty' : SymTy} {R R' : List RegionVar}
      {es : List AbsProjEntry} {ancId : AbsId} {A_anc : RegionAbs} {pre suf : List AbsProjEntry}
      {R_inst R'_inst : List RegionVar}
      (hanc : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
      (hentries : A_anc.entries = pre ++ [.projLoans σ ty' R'] ++ suf)
      (hkeepB : substGAbsProjDedup gs ntc tyVarsOfReg (.projBorrows σ ty R) =
        [.projBorrows σ (gs.substSymTy ntc ty) R_inst])
      (hkeepL : substGAbsProjDedup gs ntc tyVarsOfReg (.projLoans σ ty' R') =
        [.projLoans σ (gs.substSymTy ntc ty') R'_inst])
      (huniqSlot : ∀ e ∈ (pre ++ suf).flatMap (substGAbsProjDedup gs ntc tyVarsOfReg),
        ¬ (e.kind = .projLoans ∧ e.symId? = some σ ∧ e.regions = R'_inst))
      (huniqLender : ∀ B ∈ (substGSymState gs ntc tyVarsOfReg Ω).abs, B.id ≠ ancId →
        ∀ e ∈ B.entries, ¬ (e.kind = .projLoans ∧ e.symId? = some σ ∧ e.regions = R'_inst))
      (hmask : projMaskMatch (gs.substSymTy ntc ty) R_inst (gs.substSymTy ntc ty') R'_inst = true)
      (hrest : SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid
        (Ω.updateAbsEntries ancId (pre ++ suf)) es Ω') :
      SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid Ω (.projBorrows σ ty R :: es) Ω'
  | symProjBorrowDrop {Ω Ω' : SymState} {σ : SymId} {ty ty' : SymTy} {R R' : List RegionVar}
      {es : List AbsProjEntry} {ancId : AbsId} {A_anc : RegionAbs} {pre suf : List AbsProjEntry}
      (hanc : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
      (hentries : A_anc.entries = pre ++ [.symProj σ ty' R' true] ++ suf)
      (hdropB : substGAbsProjDedup gs ntc tyVarsOfReg (.symProj σ ty R false) = [])
      (hdropL : substGAbsProjDedup gs ntc tyVarsOfReg (.symProj σ ty' R' true) = [])
      (hrest : SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid
        (Ω.updateAbsEntries ancId (pre ++ suf)) es Ω') :
      SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid Ω (.symProj σ ty R false :: es) Ω'
  | symProjBorrowKeep {Ω Ω' : SymState} {σ : SymId} {ty ty' : SymTy} {R R' : List RegionVar}
      {es : List AbsProjEntry} {ancId : AbsId} {A_anc : RegionAbs} {pre suf : List AbsProjEntry}
      {R_inst R'_inst : List RegionVar}
      (hanc : Ω.findAbs? ancId = some A_anc) (huniq : Ω.UniqueAbsAt ancId)
      (hentries : A_anc.entries = pre ++ [.symProj σ ty' R' true] ++ suf)
      (hkeepB : substGAbsProjDedup gs ntc tyVarsOfReg (.symProj σ ty R false) =
        [.symProj σ (gs.substSymTy ntc ty) R_inst false])
      (hkeepL : substGAbsProjDedup gs ntc tyVarsOfReg (.symProj σ ty' R' true) =
        [.symProj σ (gs.substSymTy ntc ty') R'_inst true])
      (huniqSlot : ∀ e ∈ (pre ++ suf).flatMap (substGAbsProjDedup gs ntc tyVarsOfReg),
        ¬ (e.kind = .symProj ∧ e.symId? = some σ ∧ e.regions = R'_inst ∧ e.isActiveLoan = true))
      (huniqLender : ∀ B ∈ (substGSymState gs ntc tyVarsOfReg Ω).abs, B.id ≠ ancId →
        ∀ e ∈ B.entries, ¬ (e.kind = .symProj ∧ e.symId? = some σ ∧ e.regions = R'_inst ∧ e.isActiveLoan = true))
      (hmask : projMaskMatch (gs.substSymTy ntc ty) R_inst (gs.substSymTy ntc ty') R'_inst = true)
      (hrest : SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid
        (Ω.updateAbsEntries ancId (pre ++ suf)) es Ω') :
      SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid Ω (.symProj σ ty R false :: es) Ω'

theorem SubstReleaseEntriesSpec.release_substGSymState
    {gs : GenSubst} {ntc : Nat} {tyVarsOfReg : RegionVar → List TypeVarId}
    {allowNested : Bool} {releasingAid : AbsId} {Ω Ω' : SymState} {es : List AbsProjEntry}
    (hspec : SubstReleaseEntriesSpec gs ntc tyVarsOfReg allowNested releasingAid Ω es Ω') :
    ReleaseAbsEntries allowNested releasingAid
      (substGSymState gs ntc tyVarsOfReg Ω)
      (es.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg))
      (substGSymState gs ntc tyVarsOfReg Ω') := by
  induction hspec with
  | nil Ω => exact .nil _
  | @borrowShr Ω Ω' ℓ ty es u hfresh _ ih =>
    simp only [List.flatMap_cons, substGAbsProjDedup, substGAbsProjDedup?, Option.toList_some, List.singleton_append]
    have hfresh' := (anonFresh_substGSymState_iff gs ntc tyVarsOfReg Ω u).mpr hfresh
    rw [setAnon_substGSymState] at ih
    exact .borrowShr hfresh' (by simpa [substGSymVal_borrowShr] using ih)
  | @borrowMutFlat Ω Ω' ℓ v' ty es u σ hty hclean hty' hclean' hnb' hfreshAnon hfreshSym _ ih =>
    simp only [List.flatMap_cons, substGAbsProjDedup, substGAbsProjDedup?, Option.toList_some, List.singleton_append]
    have hfreshAnon' := (anonFresh_substGSymState_iff gs ntc tyVarsOfReg Ω u).mpr hfreshAnon
    have hfreshSym' := symFresh_substGSymState gs ntc tyVarsOfReg hfreshSym
    have hmk : SymVal.mkSym σ (gs.substSymTy ntc ty) = .sym σ (gs.substSymTy ntc ty) := by simp [SymVal.mkSym, hnb']
    have hflat : allowNested = false → (gs.substSymTy ntc ty).hasBorrows = false := fun _ => hnb'
    have hcov : (gs.substSymTy ntc ty).hasBorrows = true →
        childProjLoansCover releasingAid (gs.substSymTy ntc ty) (substGSymState gs ntc tyVarsOfReg Ω).abs = true :=
      fun ht => by rw [hnb'] at ht; cases ht
    rw [setAnon_substGSymState, substGSymVal_borrowMut, substGSymVal_sym, hmk] at ih
    exact .borrowMut hty' ⟨by simpa using hclean.1, hclean'⟩ hflat hfreshAnon' hfreshSym' hcov
      (by simpa [hmk, hnb'] using ih)
  | @projBorrowsDrop Ω Ω' σ ty ty' R R' es ancId A_anc pre suf hanc huniq hentries hdropB hdropL _ ih =>
    simp only [List.flatMap_cons, hdropB, List.nil_append]
    have heq_anc : substGRegionAbsDedup gs ntc tyVarsOfReg A_anc =
        substGRegionAbsDedup gs ntc tyVarsOfReg { A_anc with entries := pre ++ suf } := by
      simp [substGRegionAbsDedup, hentries, List.flatMap_append, List.flatMap_cons, hdropL]
    rw [updateAbsEntries_substGSymState_eq_self_of_dropped gs ntc tyVarsOfReg hanc huniq heq_anc] at ih
    exact ih
  | @projBorrowsKeep Ω Ω' σ ty ty' R R' es ancId A_anc pre suf R_inst R'_inst
      hanc huniq hentries hkeepB hkeepL huniqSlot huniqLender hmask _ ih =>
    simp only [List.flatMap_cons, hkeepB, List.singleton_append]
    have hanc' : (substGSymState gs ntc tyVarsOfReg Ω).findAbs? ancId =
        some (substGRegionAbsDedup gs ntc tyVarsOfReg A_anc) := by simp [findAbs?_substGSymState, hanc]
    have huniq' := (uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg Ω ancId).mpr huniq
    have hentries' : (substGRegionAbsDedup gs ntc tyVarsOfReg A_anc).entries =
        pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) ++
          [.projLoans σ (gs.substSymTy ntc ty') R'_inst] ++
        suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) := by
      simp [substGRegionAbsDedup, hentries, List.flatMap_append, List.flatMap_cons, hkeepL]
    have huniqSlot' : ∀ e ∈ pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) ++
          suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg),
        ¬ (e.kind = .projLoans ∧ e.symId? = some σ ∧ e.regions = R'_inst) := by
      rw [← List.flatMap_append]; exact huniqSlot
    rw [updateAbsEntries_substGSymState gs ntc tyVarsOfReg Ω ancId (pre ++ suf) _ List.flatMap_append.symm] at ih
    exact .projBorrows hanc' huniq' hentries' huniqSlot' huniqLender hmask ih
  | @symProjBorrowDrop Ω Ω' σ ty ty' R R' es ancId A_anc pre suf hanc huniq hentries hdropB hdropL _ ih =>
    simp only [List.flatMap_cons, hdropB, List.nil_append]
    have heq_anc : substGRegionAbsDedup gs ntc tyVarsOfReg A_anc =
        substGRegionAbsDedup gs ntc tyVarsOfReg { A_anc with entries := pre ++ suf } := by
      simp [substGRegionAbsDedup, hentries, List.flatMap_append, List.flatMap_cons, hdropL]
    rw [updateAbsEntries_substGSymState_eq_self_of_dropped gs ntc tyVarsOfReg hanc huniq heq_anc] at ih
    exact ih
  | @symProjBorrowKeep Ω Ω' σ ty ty' R R' es ancId A_anc pre suf R_inst R'_inst
      hanc huniq hentries hkeepB hkeepL huniqSlot huniqLender hmask _ ih =>
    simp only [List.flatMap_cons, hkeepB, List.singleton_append]
    have hanc' : (substGSymState gs ntc tyVarsOfReg Ω).findAbs? ancId =
        some (substGRegionAbsDedup gs ntc tyVarsOfReg A_anc) := by simp [findAbs?_substGSymState, hanc]
    have huniq' := (uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg Ω ancId).mpr huniq
    have hentries' : (substGRegionAbsDedup gs ntc tyVarsOfReg A_anc).entries =
        pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) ++
          [.symProj σ (gs.substSymTy ntc ty') R'_inst true] ++
        suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) := by
      simp [substGRegionAbsDedup, hentries, List.flatMap_append, List.flatMap_cons, hkeepL]
    have huniqSlot' : ∀ e ∈ pre.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg) ++
          suf.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg),
        ¬ (e.kind = .symProj ∧ e.symId? = some σ ∧ e.regions = R'_inst ∧ e.isActiveLoan = true) := by
      rw [← List.flatMap_append]; exact huniqSlot
    rw [updateAbsEntries_substGSymState gs ntc tyVarsOfReg Ω ancId (pre ++ suf) _ List.flatMap_append.symm] at ih
    exact .symProjBorrow hanc' huniq' hentries' huniqSlot' huniqLender hmask ih

end TargetAndReleaseSubst

/-! ## Section 2: Direct `ReorgOne` Preservation & Upgrade Rules Under Multi/Repeated-Lifetime Fan-Out -/

section ReorgOneLowering

private theorem uniqueAbsAt_substGSymLoanTargetInState (gs : GenSubst) (ntc : Nat)
    (tyVarsOfReg : RegionVar → List TypeVarId) {Ω : SymState} {t : SymLoanTarget}
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid) :
    ∀ aid, (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t).absId? = some aid →
      (substGSymState gs ntc tyVarsOfReg Ω).UniqueAbsAt aid := by
  intro aid ha; rw [absId?_substGSymLoanTargetInState] at ha
  exact (uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg Ω aid).mpr (huniq aid ha)

theorem endShrLoan_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω' : SymState} {h_loan : SymLoanTarget} {ℓ : LLBC.Loan} {snap : SymVal}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ snap))
    (hnoBor : ¬ Ω.containsBorrowShrRes ℓ)
    (hnoSelf : snap.containsLoan ℓ = false)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hupd : h_loan.replaceWithVal? Ω snap = some Ω')
    (hval : ∀ aid idx, h_loan = .absHole aid idx .hole →
      ∀ es, valToAbsEntries? snap = some es →
        valToAbsEntries? (substGSymVal gs ntc snap) =
          some (es.flatMap (substGAbsProjDedup gs ntc tyVarsOfReg))) :
    ReorgOne krate opaqueAdts
      (substGSymState gs ntc tyVarsOfReg Ω)
      (substGSymState gs ntc tyVarsOfReg Ω') := by
  have hloan' : (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω h_loan).read?
      (substGSymState gs ntc tyVarsOfReg Ω) =
      some (.loanShr ℓ (substGSymVal gs ntc snap)) := by
    simpa [substGSymVal_loanShr] using read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hloan
  have hnoBor' : ¬ (substGSymState gs ntc tyVarsOfReg Ω).containsBorrowShrRes ℓ := by
    rwa [containsBorrowShrRes_substGSymState_iff]
  have hnoSelf' : (substGSymVal gs ntc snap).containsLoan ℓ = false := by simpa using hnoSelf
  have huniq' := uniqueAbsAt_substGSymLoanTargetInState gs ntc tyVarsOfReg huniqLoan
  have hupd' : (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω h_loan).replaceWithVal?
      (substGSymState gs ntc tyVarsOfReg Ω) (substGSymVal gs ntc snap) =
      some (substGSymState gs ntc tyVarsOfReg Ω') := by
    cases h_loan with
    | symHole h => exact replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg rfl hupd
    | absHole aid idx C =>
      cases C with
      | hole => exact replaceWithVal?_substGSymLoanTargetInState_hole gs ntc tyVarsOfReg hupd (hval aid idx rfl)
      | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _
      | box _ | borrowMut _ _ | loanShr _ _ =>
        exact replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg rfl hupd
  exact .endShrLoan hloan' hnoBor' hnoSelf' huniq' hupd'

theorem endShrBorHole_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω' : SymState} {h_bor : SymHole} {v v_bot : SymVal}
    (hlook : h_bor.read? Ω = some v)
    (hv : (∃ ℓ ty, v = .borrowShr ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Shared)) ∨
          (∃ ℓ ty, v = .borrowRes ℓ ty ∧ Ω.containsLoanShr ℓ ∧ v_bot = .bot (.ref .erased ty .Mut)) ∨
          (∃ ty, v = .borrowFake ty ∧ v_bot = .bot (.ref .erased ty .Shared)))
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hupd : h_bor.write? Ω v_bot = some Ω') :
    ReorgOne krate opaqueAdts
      (substGSymState gs ntc tyVarsOfReg Ω)
      (substGSymState gs ntc tyVarsOfReg Ω') := by
  have hlook' := read?_substGSymHole gs ntc tyVarsOfReg hlook
  have hupd' := write?_substGSymHole gs ntc tyVarsOfReg hupd
  have hnb' : (substGSymHole gs ntc h_bor).insideBorrowMut = false ∧
      (substGSymHole gs ntc h_bor).insideLoanShr = false := by
    simpa [SymHole.insideBorrowMut, SymHole.insideLoanShr] using hnotInBor
  have her : gs.mapRegionSingle .erased = .erased := rfl
  rcases hv with ⟨ℓ, ty, rfl, hls, rfl⟩ | ⟨ℓ, ty, rfl, hls, rfl⟩ | ⟨ty, rfl, rfl⟩
  · refine .endShrBorHole hlook' (Or.inl ⟨ℓ, gs.substSymTy ntc ty, ?_, ?_, ?_⟩) hnb' hupd'
    · simp [substGSymVal_borrowShr]
    · exact (containsLoanShr_substGSymState_iff gs ntc tyVarsOfReg Ω ℓ).mpr hls
    · simp [substGSymVal_bot, her]
  · refine .endShrBorHole hlook' (Or.inr (Or.inl ⟨ℓ, gs.substSymTy ntc ty, ?_, ?_, ?_⟩)) hnb' hupd'
    · simp [substGSymVal_borrowRes]
    · exact (containsLoanShr_substGSymState_iff gs ntc tyVarsOfReg Ω ℓ).mpr hls
    · simp [substGSymVal_bot, her]
  · refine .endShrBorHole hlook' (Or.inr (Or.inr ⟨gs.substSymTy ntc ty, ?_, ?_⟩)) hnb' hupd'
    · simp [substGSymVal_borrowFake]
    · simp [substGSymVal_bot, her]

theorem activateResBor_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω₁ Ω₂ Ω₃ Ω' : SymState} {h_loan h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty : SymTy} {v : SymVal}
    (hloan : h_loan.read? Ω = some (.loanShr ℓ v))
    (hbor : h_bor.read? Ω = some (.borrowRes ℓ ty))
    (hnotInShrLoan : h_loan.insideLoanShr = false)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hvalid : v.canEndMutBor = true)
    (hclear₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (hclear₂ : h_loan.write? Ω₁ v = some Ω₂)
    (hfresh : Ω₂.LoanFresh ℓ)
    (hupd₁ : h_bor.write? Ω (.borrowMut ℓ v) = some Ω₃)
    (hupd₂ : h_loan.write? Ω₃ (.loanMut ℓ ty) = some Ω') :
    ReorgOne krate opaqueAdts
      (substGSymState gs ntc tyVarsOfReg Ω)
      (substGSymState gs ntc tyVarsOfReg Ω') := by
  have hloan' := read?_substGSymHole gs ntc tyVarsOfReg hloan
  have hbor' := read?_substGSymHole gs ntc tyVarsOfReg hbor
  simp only [substGSymVal_loanShr] at hloan'; simp only [substGSymVal_borrowRes] at hbor'
  have hnsl' : (substGSymHole gs ntc h_loan).insideLoanShr = false := by
    simpa [SymHole.insideLoanShr] using hnotInShrLoan
  have hnb' : (substGSymHole gs ntc h_bor).insideBorrowMut = false ∧
      (substGSymHole gs ntc h_bor).insideLoanShr = false := by
    simpa [SymHole.insideBorrowMut, SymHole.insideLoanShr] using hnotInBor
  have hvalid' : (substGSymVal gs ntc v).canEndMutBor = true := by simpa using hvalid
  have hclear₁' := write?_substGSymHole gs ntc tyVarsOfReg hclear₁
  simp only [substGSymVal_bot, reorg_substSymTy_ref, GenSubst.mapRegionSingle] at hclear₁'
  have hclear₂' := write?_substGSymHole gs ntc tyVarsOfReg hclear₂
  have hfresh' := (loanFresh_substGSymState_iff gs ntc tyVarsOfReg Ω₂ ℓ).mpr hfresh
  have hupd₁' := write?_substGSymHole gs ntc tyVarsOfReg hupd₁
  simp only [substGSymVal_borrowMut] at hupd₁'
  have hupd₂' := write?_substGSymHole gs ntc tyVarsOfReg hupd₂
  simp only [substGSymVal_loanMut] at hupd₂'
  exact .activateResBor hloan' hbor' (.inl ⟨rfl, rfl⟩) hnsl' hnb' hvalid' hclear₁' hclear₂' hfresh' hupd₁' hupd₂'

theorem coerceEndedMutVal_substGSymVal (gs : GenSubst) (ntc : Nat)
    {ty : SymTy} {v_in v_out : SymVal}
    (hnoTyVarSlice : ∀ vid et' es, ty = .typeVar vid → v_in ≠ .slice et' es)
    (hcoerce : coerceEndedMutVal ty v_in = some v_out) :
    coerceEndedMutVal (gs.substSymTy ntc ty) (substGSymVal gs ntc v_in) =
      some (substGSymVal gs ntc v_out) := by
  cases ty with
  | array elemTy len =>
    cases v_in with
    | slice elemTy' es =>
      simp only [coerceEndedMutVal] at hcoerce
      split at hcoerce
      · rename_i hlen
        injection hcoerce with hEq; subst hEq
        simp [coerceEndedMutVal, hlen]
      · contradiction
    | sym _ _ | symB _ _ =>
      simp only [coerceEndedMutVal, Option.some.injEq] at hcoerce; subst hcoerce
      simp only [reorg_substSymTy_array, substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
      split <;> rfl
    | _ =>
      simp only [coerceEndedMutVal, Option.some.injEq] at hcoerce; subst hcoerce
      simp [coerceEndedMutVal]
  | typeVar vid =>
    simp only [coerceEndedMutVal, Option.some.injEq] at hcoerce; subst hcoerce
    cases v_in with
    | slice et' es => exact absurd rfl (hnoTyVarSlice vid et' es rfl)
    | sym _ _ | symB _ _ =>
      simp only [substGSymVal_sym, substGSymVal_symB, SymVal.mkSym]
      split <;> cases gs.substSymTy ntc (.typeVar vid) <;> rfl
    | _ =>
      cases gs.substSymTy ntc (.typeVar vid) <;> simp [coerceEndedMutVal]
  | scalar _ | tuple _ | slice _ | adt _ _ _ _ _ | box _ | ref _ _ _
  | rawPtr _ _ | pattern _ _ | fnDef _ _ | fnPtr _ _ | traitType _ _ | never =>
    simp only [coerceEndedMutVal, Option.some.injEq] at hcoerce; subst hcoerce
    simp [coerceEndedMutVal]

theorem endMutLoan_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω₁ Ω' : SymState} {h_loan : SymLoanTarget} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty : SymTy} {v_in v_out : SymVal}
    (hloan : h_loan.read? Ω = some (.loanMut ℓ ty))
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnotInShrLoan : h_loan.insideLoanShr = false)
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hvalid : v_in.canEndMutBor = true)
    (huniqLoan : ∀ aid, h_loan.absId? = some aid → Ω.UniqueAbsAt aid)
    (hplainAbs : h_loan.insideAbs = true → v_in.isPlain = true)
    (hplainAbs' : h_loan.insideAbs = true → (substGSymVal gs ntc v_in).isPlain = true)
    (hcoerce : coerceEndedMutVal ty v_in = some v_out)
    (hnoTyVarSlice : ∀ vid et' es, ty = .typeVar vid → v_in ≠ .slice et' es)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty .Mut)) = some Ω₁)
    (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
    (hupd₂ : h_loan.replaceWithVal? Ω₁ v_out = some Ω') :
    ReorgOne krate opaqueAdts
      (substGSymState gs ntc tyVarsOfReg Ω)
      (substGSymState gs ntc tyVarsOfReg Ω') := by
  have hloan' := read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hloan
  simp only [substGSymVal_loanMut] at hloan'
  have hbor' := read?_substGSymHole gs ntc tyVarsOfReg hbor
  simp only [substGSymVal_borrowMut] at hbor'
  have hnsl' : (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω h_loan).insideLoanShr = false := by
    simpa using hnotInShrLoan
  have hnb' : (substGSymHole gs ntc h_bor).insideBorrowMut = false ∧
      (substGSymHole gs ntc h_bor).insideLoanShr = false := by
    simpa [SymHole.insideBorrowMut, SymHole.insideLoanShr] using hnotInBor
  have hvalid' : (substGSymVal gs ntc v_in).canEndMutBor = true := by simpa using hvalid
  have huniq' := uniqueAbsAt_substGSymLoanTargetInState gs ntc tyVarsOfReg huniqLoan
  have hplain' : (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω h_loan).insideAbs = true →
      (substGSymVal gs ntc v_in).isPlain = true := fun hi => by
    rw [insideAbs_substGSymLoanTargetInState] at hi; exact hplainAbs' hi
  have hcoerce' := coerceEndedMutVal_substGSymVal gs ntc hnoTyVarSlice hcoerce
  have hupd₁' := write?_substGSymHole gs ntc tyVarsOfReg hupd₁
  simp only [substGSymVal_bot, reorg_substSymTy_ref, GenSubst.mapRegionSingle] at hupd₁'
  have huniqBor' : ¬ (substGSymState gs ntc tyVarsOfReg Ω₁).containsBorrowMut ℓ := by
    rwa [containsBorrowMut_substGSymState_iff]
  have hupd₂' : (substGSymLoanTargetInState gs ntc tyVarsOfReg Ω h_loan).replaceWithVal?
      (substGSymState gs ntc tyVarsOfReg Ω₁) (substGSymVal gs ntc v_out) =
      some (substGSymState gs ntc tyVarsOfReg Ω') := by
    have hfa_eq : ∀ aid, Ω₁.findAbs? aid = Ω.findAbs? aid := fun aid => by
      simp [SymState.findAbs?, SymHole.write?_abs_eq hupd₁]
    have ht_eq : substGSymLoanTargetInState gs ntc tyVarsOfReg Ω h_loan =
        substGSymLoanTargetInState gs ntc tyVarsOfReg Ω₁ h_loan := by
      cases h_loan with | symHole _ => rfl | absHole aid _ _ => simp [substGSymLoanTargetInState, hfa_eq aid]
    rw [ht_eq]
    cases h_loan with
    | symHole h => exact replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg rfl hupd₂
    | absHole aid idx C =>
      cases C with
      | hole =>
        refine replaceWithVal?_substGSymLoanTargetInState_hole gs ntc tyVarsOfReg hupd₂ ?_
        have hplain_out : v_out.isPlain = true :=
          (coerceEndedMutVal_isPlain hcoerce).trans (hplainAbs rfl)
        have hplain_out' : (substGSymVal gs ntc v_out).isPlain = true :=
          (coerceEndedMutVal_isPlain hcoerce').trans (hplainAbs' rfl)
        intro es hes; rw [valToAbsEntries?_of_isPlain hplain_out] at hes; cases hes
        exact valToAbsEntries?_of_isPlain hplain_out'
      | tuple _ _ _ | variant _ _ _ _ _ _ | array _ _ _ _ | slice _ _ _ _
      | box _ | borrowMut _ _ | loanShr _ _ =>
        exact replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg rfl hupd₂
  exact .endMutLoan hloan' hbor' hnsl' hnb' hvalid' huniq' hplain' hcoerce' hupd₁' huniqBor' hupd₂'

/-! ### 2.2 Borrow-Bearing `&'0 mut T` `endMutLoan` → `splitPendingMutBorrow{,Multi}` & Stage 3b-1 -/

private theorem read?_absHole_hole_loanMut {Ω : SymState} {outerId : AbsId} {idx : Nat}
    {ℓ : LLBC.Loan} {ty : SymTy}
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty)) :
    ∃ A_out, Ω.findAbs? outerId = some A_out ∧ A_out.entries[idx]? = some (.loanMut ℓ ty) := by
  simp only [SymLoanTarget.read?] at hloan
  cases hfa : Ω.findAbs? outerId with
  | none => simp [hfa] at hloan
  | some A_out =>
    simp only [hfa] at hloan
    cases hget : A_out.entries[idx]? with
    | none => simp [hget] at hloan
    | some e =>
      simp only [hget, Option.bind_eq_some_iff] at hloan
      rcases hloan with ⟨v_root, hv_root, hex⟩
      cases e <;> simp [AbsProjEntry.loanVal?] at hv_root
      · rcases hv_root with rfl
        simp only [SymValCtx.extract?_hole, Option.some.injEq, SymVal.loanMut.injEq] at hex
        rcases hex with ⟨rfl, rfl⟩; exact ⟨A_out, rfl, hget⟩
      all_goals (rcases hv_root with rfl; simp at hex)

private theorem uniqueAbsAt_updateAbsEntries_other (Ω : SymState) (aid₁ : AbsId) {aid₂ : AbsId}
    (es : List AbsProjEntry) (huniq : Ω.UniqueAbsAt aid₂) :
    (Ω.updateAbsEntries aid₁ es).UniqueAbsAt aid₂ := by
  show (Ω.updateAbsEntries aid₁ es).abs.countP (fun A => A.id == aid₂) ≤ 1
  have hcnt : (Ω.updateAbsEntries aid₁ es).abs.countP (fun A => A.id == aid₂) =
      Ω.abs.countP (fun A => A.id == aid₂) := by
    rw [SymState.updateAbsEntries]; dsimp only; clear huniq
    induction Ω.abs with
    | nil => rfl
    | cons B Bs ih =>
      rw [List.map_cons]
      by_cases hb : (B.id == aid₁) = true
      · simp only [hb, ↓reduceIte, List.countP_cons]; exact congrArg (· + _) ih
      · have hbf : (B.id == aid₁) = false := Bool.eq_false_iff.mpr hb
        simp only [hbf, Bool.false_eq_true, ↓reduceIte, List.countP_cons]; exact congrArg (· + _) ih
  rw [hcnt]; exact huniq

/-- Upgrade polymorphic `endMutLoan` on `.loanMut ℓ ty_poly` inside `outerId` to
    `ReorgOne.splitPendingMutBorrow` when `τ_T := gs.substSymTy ntc ty_poly` has
    `τ_T.hasBorrows = true ∧ τ_T.flatMut = true` (e.g. `T = &'2 mut U`, `(&'2 mut U, &'2 mut V)`,
    or Stage 3b-1 `T = &'2 U`), transferring leaves into `pipeId` (`outerId ∈ A_pipe.parents`). -/
theorem endMutLoan_to_splitPendingMutBorrow {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω₁ : SymState} {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_poly : SymTy} {v_in : SymVal}
    {R_reg : List RegionVar} {A_pipe : RegionAbs}
    (hne : outerId ≠ pipeId)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_poly))
    (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hplain : v_in.isPlain = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_poly .Mut)) = some Ω₁)
    (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
    (hflatT : (gs.substSymTy ntc ty_poly).hasBorrows = true ∧
              (gs.substSymTy ntc ty_poly).flatMut = true)
    (hsplitOK : splitPendingArgOK R_reg (substGSymVal gs ntc v_in) (gs.substSymTy ntc ty_poly) = true)
    (hreg : R_reg.Nodup ∧ .erased ∉ R_reg)
    (hpipe : Ω.findAbs? pipeId = some A_pipe)
    (huniqPipe : Ω.UniqueAbsAt pipeId)
    (hparent : outerId ∈ A_pipe.parents)
    (huniqPipeReg' : ∀ r ∈ R_reg,
      ((substGSymState gs ntc tyVarsOfReg Ω).abs.countP fun P => P.parents.contains outerId && P.regions.contains r) == 1) :
    let Ω_inst := substGSymState gs ntc tyVarsOfReg Ω
    let τ_T := gs.substSymTy ntc ty_poly
    let v_inst := substGSymVal gs ntc v_in
    let Ω₁_inst := substGSymState gs ntc tyVarsOfReg Ω₁
    let idx' := match Ω.findAbs? outerId with
      | some A_out => substAbsEntryIdx gs ntc tyVarsOfReg A_out idx
      | none => idx
    let (v_outer, pipeEntries) := splitPendingByTy R_reg v_inst τ_T
    ∃ Ω₂_inst,
      (SymLoanTarget.absHole outerId idx' .hole).replaceWithVal? Ω₁_inst v_outer = some Ω₂_inst ∧
      ReorgOne krate opaqueAdts Ω_inst
        (Ω₂_inst.updateAbsEntries pipeId
          ((substGRegionAbsDedup gs ntc tyVarsOfReg A_pipe).entries ++ pipeEntries)) := by
  intro Ω_inst τ_T v_inst Ω₁_inst idx'
  obtain ⟨A_out, hfa_out, hget_out⟩ := read?_absHole_hole_loanMut hloan
  have hidx'_eq : idx' = substAbsEntryIdx gs ntc tyVarsOfReg A_out idx := by simp [idx', hfa_out]
  have hloan' : (SymLoanTarget.absHole outerId idx' .hole).read? Ω_inst = some (.loanMut ℓ τ_T) := by
    rw [hidx'_eq]; simpa [substGSymLoanTargetInState, hfa_out, substGSymValCtx, substGSymVal_loanMut] using read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hloan
  have huniqOuter' := (uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg Ω outerId).mpr huniqOuter
  have hbor' : (substGSymHole gs ntc h_bor).read? Ω_inst = some (.borrowMut ℓ v_inst) := by
    simpa [substGSymVal_borrowMut] using read?_substGSymHole gs ntc tyVarsOfReg hbor
  have hnb' : (substGSymHole gs ntc h_bor).insideBorrowMut = false ∧ (substGSymHole gs ntc h_bor).insideLoanShr = false := by
    simpa [SymHole.insideBorrowMut, SymHole.insideLoanShr] using hnotInBor
  have hvalid' : v_inst.canSplitPendingMut = true := by
    dsimp only [v_inst]; rw [canSplitPendingMut_substGSymVal]; exact isPlain_imp_canSplitPendingMut hplain
  have hupd₁' : (substGSymHole gs ntc h_bor).write? Ω_inst (.bot (.ref .erased τ_T .Mut)) = some Ω₁_inst := by
    simpa [substGSymVal_bot, reorg_substSymTy_ref, GenSubst.mapRegionSingle] using write?_substGSymHole gs ntc tyVarsOfReg hupd₁
  have huniqBor' : ¬ Ω₁_inst.containsBorrowMut ℓ :=
    fun hc => huniqBor ((containsBorrowMut_substGSymState_iff gs ntc tyVarsOfReg Ω₁ ℓ).mp hc)
  have habs_eq₁ : Ω₁_inst.abs = Ω_inst.abs := by simp [Ω₁_inst, Ω_inst, substGSymState, SymHole.write?_abs_eq hupd₁]
  have hfa_out₀ : Ω_inst.findAbs? outerId = some (substGRegionAbsDedup gs ntc tyVarsOfReg A_out) := by simp [Ω_inst, hfa_out]
  have hfa_out₁ : Ω₁_inst.findAbs? outerId = some (substGRegionAbsDedup gs ntc tyVarsOfReg A_out) := by
    rw [SymState.findAbs?, habs_eq₁, ← SymState.findAbs?]; exact hfa_out₀
  have hget_out' : (substGRegionAbsDedup gs ntc tyVarsOfReg A_out).entries[idx']? = some (.loanMut ℓ τ_T) := by
    rw [hidx'_eq]; exact list_getElem?_flatMap_singleton A_out.entries (substGAbsProjDedup gs ntc tyVarsOfReg) hget_out rfl
  obtain ⟨es_out, hes_out⟩ := valToAbsEntries?_splitPendingByTy_isSome hsplitOK
  let Ω₂_inst := Ω₁_inst.updateAbsEntries outerId
    ((substGRegionAbsDedup gs ntc tyVarsOfReg A_out).entries.take idx' ++ es_out ++
      (substGRegionAbsDedup gs ntc tyVarsOfReg A_out).entries.drop (idx' + 1))
  have hupd₂' : (SymLoanTarget.absHole outerId idx' .hole).replaceWithVal? Ω₁_inst (splitPendingByTy R_reg v_inst τ_T).1 = some Ω₂_inst := by
    simp only [SymLoanTarget.replaceWithVal?, hfa_out₁, hget_out', AbsProjEntry.loanVal?, SymValCtx.extract?_hole, Option.isSome_some, ↓reduceIte]
    dsimp only [v_inst, τ_T]; rw [hes_out]; rfl
  have hpipe₀ : Ω_inst.findAbs? pipeId = some (substGRegionAbsDedup gs ntc tyVarsOfReg A_pipe) := by simp [Ω_inst, hpipe]
  have hpipe_inst : Ω₂_inst.findAbs? pipeId = some (substGRegionAbsDedup gs ntc tyVarsOfReg A_pipe) := by
    rw [SymState.findAbs?_updateAbsEntries_ne Ω₁_inst hne.symm, SymState.findAbs?, habs_eq₁, ← SymState.findAbs?]; exact hpipe₀
  have huniqPipe₁ : Ω₁_inst.UniqueAbsAt pipeId := by
    show Ω₁_inst.abs.countP (fun A => A.id == pipeId) ≤ 1; rw [habs_eq₁]; exact (uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg Ω pipeId).mpr huniqPipe
  have huniqPipe' : Ω₂_inst.UniqueAbsAt pipeId := uniqueAbsAt_updateAbsEntries_other Ω₁_inst outerId _ huniqPipe₁
  have hparent' : outerId ∈ (substGRegionAbsDedup gs ntc tyVarsOfReg A_pipe).parents := by simpa [substGRegionAbsDedup] using hparent
  exact ⟨Ω₂_inst, hupd₂', .splitPendingMutBorrow hne hloan' huniqOuter' hbor' hnb' hflatT hvalid'
    hsplitOK hreg hupd₁' huniqBor' hupd₂' hpipe_inst huniqPipe' hparent' huniqPipeReg'⟩

/-- Stage 3b-1 specialization: when `v_inner` in `Ω_inst` holds a concrete `&'a U` shared borrow
    `.borrowShr ℓ_s ty_v` matching `ValidTyArgFlat` type `τ_T` with `ρ ∈ R_reg`,
    `ReorgOne.splitPendingMutBorrow` linearly transfers `.borrowShr ℓ_s ty_v` into `A_pipe` and
    replaces `.loanMut ℓ τ_T` in `A_outer` with `[]`. -/
theorem splitPendingMutBorrow_stage3b1_transfer {krate : Crate} {opaqueAdts : List TypeDeclId}
    {Ω Ω₁ : SymState} {outerId pipeId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ ℓ_s : LLBC.Loan} {ρ : RegionVar} {ty_v innerTy : SymTy}
    {R_reg : List RegionVar} {A_outer A_pipe : RegionAbs}
    (hne : outerId ≠ pipeId)
    (houter : Ω.findAbs? outerId = some A_outer)
    (hget : A_outer.entries[idx]? = some (.loanMut ℓ (.ref ρ innerTy .Shared)))
    (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ (.borrowShr ℓ_s ty_v)))
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hflat : innerTy.flatMut = true ∧ ty_v.eqUpToRegions innerTy = true)
    (hmemR : ρ ∈ R_reg)
    (hreg : R_reg.Nodup ∧ .erased ∉ R_reg)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased (.ref ρ innerTy .Shared) .Mut)) = some Ω₁)
    (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
    (hpipe : Ω₁.findAbs? pipeId = some A_pipe)
    (huniqPipe : Ω₁.UniqueAbsAt pipeId)
    (hparent : outerId ∈ A_pipe.parents)
    (huniqPipeReg : ∀ r ∈ R_reg,
      (Ω.abs.countP fun P => P.parents.contains outerId && P.regions.contains r) == 1) :
    let Ω₂ := Ω₁.updateAbsEntries outerId
      (A_outer.entries.take idx ++ A_outer.entries.drop (idx + 1))
    ReorgOne krate opaqueAdts Ω
      (Ω₂.updateAbsEntries pipeId (A_pipe.entries ++ [.borrowShr ℓ_s ty_v])) := by
  have hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω =
      some (.loanMut ℓ (.ref ρ innerTy .Shared)) := by
    simp [SymLoanTarget.read?, houter, hget, AbsProjEntry.loanVal?]
  have hsplit : splitPendingByTy R_reg (.borrowShr ℓ_s ty_v) (.ref ρ innerTy .Shared) =
      (.ignored (.ref ρ innerTy .Shared), [.borrowShr ℓ_s ty_v]) := by
    simp [splitPendingByTy, hmemR]
  have hsplitOK : splitPendingArgOK R_reg (.borrowShr ℓ_s ty_v) (.ref ρ innerTy .Shared) = true := by
    simp [splitPendingArgOK, hmemR, hflat.2, hflat.1]
  have houter₁ : Ω₁.findAbs? outerId = some A_outer := by
    simpa [SymState.findAbs?, SymHole.write?_abs_eq hupd₁] using houter
  let Ω₂ := Ω₁.updateAbsEntries outerId
    (A_outer.entries.take idx ++ A_outer.entries.drop (idx + 1))
  have hupd₂ : (SymLoanTarget.absHole outerId idx .hole).replaceWithVal? Ω₁
      (splitPendingByTy R_reg (.borrowShr ℓ_s ty_v) (.ref ρ innerTy .Shared)).1 = some Ω₂ := by
    rw [hsplit]
    simp [SymLoanTarget.replaceWithVal?, houter₁, hget, AbsProjEntry.loanVal?, valToAbsEntries?, Ω₂]
  have hpipe₂ : Ω₂.findAbs? pipeId = some A_pipe := by
    rw [SymState.findAbs?_updateAbsEntries_ne Ω₁ hne.symm]; exact hpipe
  have huniqPipe₂ : Ω₂.UniqueAbsAt pipeId :=
    uniqueAbsAt_updateAbsEntries_other Ω₁ outerId _ huniqPipe
  have hres := ReorgOne.splitPendingMutBorrow (krate := krate) (opaqueAdts := opaqueAdts)
    hne hloan huniqOuter hbor hnotInBor ⟨by simp [SymTy.hasBorrows], by simpa [SymTy.flatMut] using hflat.1⟩
    (by simp [SymVal.canSplitPendingMut]) hsplitOK hreg hupd₁ huniqBor hupd₂ hpipe₂ huniqPipe₂ hparent huniqPipeReg
  simpa [hsplit] using hres

/-- Upgrade polymorphic `endMutLoan` on `.loanMut ℓ ty_poly` inside `outerId` to
    `ReorgOne.splitPendingMutBorrowMulti` when `τ_T := gs.substSymTy ntc ty_poly` has
    `τ_T.hasBorrows = true ∧ τ_T.nestedMutShapeOk = true` (multi-region & nested-2 shapes). -/
theorem endMutLoan_to_splitPendingMutBorrowMulti {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω₁ : SymState} {outerId : AbsId} {idx : Nat} {h_bor : SymHole}
    {ℓ : LLBC.Loan} {ty_poly : SymTy} {v_in : SymVal}
    {targets : List SplitPendingTarget}
    (htargets_ne : targets ≠ [])
    (htargets_nd : (targets.map SplitPendingTarget.pipeId).Nodup)
    (htargets_disj : targets.Pairwise (fun t₁ t₂ => t₁.R_reg.Disjoint t₂.R_reg))
    (htargets_reg : ∀ t ∈ targets, t.R_reg.Nodup ∧ .erased ∉ t.R_reg)
    (hnes : ∀ t ∈ targets, outerId ≠ t.pipeId)
    (hloan : (SymLoanTarget.absHole outerId idx .hole).read? Ω = some (.loanMut ℓ ty_poly))
    (huniqOuter : Ω.UniqueAbsAt outerId)
    (hbor : h_bor.read? Ω = some (.borrowMut ℓ v_in))
    (hnotInBor : h_bor.insideBorrowMut = false ∧ h_bor.insideLoanShr = false)
    (hplain : v_in.isPlain = true)
    (hupd₁ : h_bor.write? Ω (.bot (.ref .erased ty_poly .Mut)) = some Ω₁)
    (huniqBor : ¬ Ω₁.containsBorrowMut ℓ)
    (hnestedT : (gs.substSymTy ntc ty_poly).hasBorrows = true ∧
                (gs.substSymTy ntc ty_poly).nestedMutShapeOk = true)
    (hsplitOK : splitPendingArgOKDag (targets.flatMap SplitPendingTarget.R_reg)
      (substGSymVal gs ntc v_in) (gs.substSymTy ntc ty_poly) = true)
    (htargetNoOverlap : ∀ t ∈ targets,
      splitPendingTargetNoOverlap t.R_reg (substGSymVal gs ntc v_in)
        (gs.substSymTy ntc ty_poly) = true)
    (hpipes : ∀ t ∈ targets, ∃ A_pipe,
      Ω.findAbs? t.pipeId = some A_pipe ∧ Ω.UniqueAbsAt t.pipeId ∧ outerId ∈ A_pipe.parents)
    (huniqPipeReg' : ∀ t ∈ targets, ∀ r ∈ t.R_reg,
      ((substGSymState gs ntc tyVarsOfReg Ω).abs.countP fun P => P.parents.contains outerId && P.regions.contains r) == 1) :
    let Ω_inst := substGSymState gs ntc tyVarsOfReg Ω
    let τ_T := gs.substSymTy ntc ty_poly
    let v_inst := substGSymVal gs ntc v_in
    let Ω₁_inst := substGSymState gs ntc tyVarsOfReg Ω₁
    let idx' := match Ω.findAbs? outerId with
      | some A_out => substAbsEntryIdx gs ntc tyVarsOfReg A_out idx
      | none => idx
    let v_outer := (splitPendingByTyDag (targets.flatMap SplitPendingTarget.R_reg) v_inst τ_T).1
    ∃ Ω₂_inst,
      (SymLoanTarget.absHole outerId idx' .hole).replaceWithVal? Ω₁_inst v_outer = some Ω₂_inst ∧
      ReorgOne krate opaqueAdts Ω_inst (updateAbsListMultiSplit Ω₂_inst targets v_inst τ_T) := by
  intro Ω_inst τ_T v_inst Ω₁_inst idx' v_outer
  obtain ⟨A_out, hfa_out, hget_out⟩ := read?_absHole_hole_loanMut hloan
  have hidx'_eq : idx' = substAbsEntryIdx gs ntc tyVarsOfReg A_out idx := by simp [idx', hfa_out]
  have hloan' : (SymLoanTarget.absHole outerId idx' .hole).read? Ω_inst = some (.loanMut ℓ τ_T) := by
    rw [hidx'_eq]; simpa [substGSymLoanTargetInState, hfa_out, substGSymValCtx, substGSymVal_loanMut] using read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hloan
  have huniqOuter' := (uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg Ω outerId).mpr huniqOuter
  have hbor' : (substGSymHole gs ntc h_bor).read? Ω_inst = some (.borrowMut ℓ v_inst) := by
    simpa [substGSymVal_borrowMut] using read?_substGSymHole gs ntc tyVarsOfReg hbor
  have hnb' : (substGSymHole gs ntc h_bor).insideBorrowMut = false ∧ (substGSymHole gs ntc h_bor).insideLoanShr = false := by
    simpa [SymHole.insideBorrowMut, SymHole.insideLoanShr] using hnotInBor
  have hvalid' : v_inst.canSplitPendingMut = true := by
    dsimp only [v_inst]; rw [canSplitPendingMut_substGSymVal]; exact isPlain_imp_canSplitPendingMut hplain
  have hupd₁' : (substGSymHole gs ntc h_bor).write? Ω_inst (.bot (.ref .erased τ_T .Mut)) = some Ω₁_inst := by
    simpa [substGSymVal_bot, reorg_substSymTy_ref, GenSubst.mapRegionSingle] using write?_substGSymHole gs ntc tyVarsOfReg hupd₁
  have huniqBor' : ¬ Ω₁_inst.containsBorrowMut ℓ :=
    fun hc => huniqBor ((containsBorrowMut_substGSymState_iff gs ntc tyVarsOfReg Ω₁ ℓ).mp hc)
  have habs_eq₁ : Ω₁_inst.abs = Ω_inst.abs := by simp [Ω₁_inst, Ω_inst, substGSymState, SymHole.write?_abs_eq hupd₁]
  have hfa_out₀ : Ω_inst.findAbs? outerId = some (substGRegionAbsDedup gs ntc tyVarsOfReg A_out) := by simp [Ω_inst, hfa_out]
  have hfa_out₁ : Ω₁_inst.findAbs? outerId = some (substGRegionAbsDedup gs ntc tyVarsOfReg A_out) := by
    rw [SymState.findAbs?, habs_eq₁, ← SymState.findAbs?]; exact hfa_out₀
  have hget_out' : (substGRegionAbsDedup gs ntc tyVarsOfReg A_out).entries[idx']? = some (.loanMut ℓ τ_T) := by
    rw [hidx'_eq]; exact list_getElem?_flatMap_singleton A_out.entries (substGAbsProjDedup gs ntc tyVarsOfReg) hget_out rfl
  obtain ⟨es_out, hes_out⟩ := valToAbsEntries?_splitPendingByTyDag_isSome hsplitOK
  let Ω₂_inst := Ω₁_inst.updateAbsEntries outerId
    ((substGRegionAbsDedup gs ntc tyVarsOfReg A_out).entries.take idx' ++ es_out ++
      (substGRegionAbsDedup gs ntc tyVarsOfReg A_out).entries.drop (idx' + 1))
  have hupd₂' : (SymLoanTarget.absHole outerId idx' .hole).replaceWithVal? Ω₁_inst v_outer = some Ω₂_inst := by
    simp only [SymLoanTarget.replaceWithVal?, hfa_out₁, hget_out', AbsProjEntry.loanVal?, SymValCtx.extract?_hole, Option.isSome_some, ↓reduceIte]
    dsimp only [v_outer, v_inst, τ_T]; rw [hes_out]; rfl
  have hpipes' : ∀ t ∈ targets, ∃ A_pipe',
      Ω₂_inst.findAbs? t.pipeId = some A_pipe' ∧ Ω₂_inst.UniqueAbsAt t.pipeId ∧ outerId ∈ A_pipe'.parents := by
    intro t ht; obtain ⟨A_pipe, hfa_p, huniq_p, hpar_p⟩ := hpipes t ht
    have hfa_p₀ : Ω_inst.findAbs? t.pipeId = some (substGRegionAbsDedup gs ntc tyVarsOfReg A_pipe) := by simp [Ω_inst, hfa_p]
    have huniq₁ : Ω₁_inst.UniqueAbsAt t.pipeId := by
      show Ω₁_inst.abs.countP (fun A => A.id == t.pipeId) ≤ 1; rw [habs_eq₁]; exact (uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg Ω t.pipeId).mpr huniq_p
    refine ⟨substGRegionAbsDedup gs ntc tyVarsOfReg A_pipe, ?_, uniqueAbsAt_updateAbsEntries_other Ω₁_inst outerId _ huniq₁, by simpa [substGRegionAbsDedup] using hpar_p⟩
    rw [SymState.findAbs?_updateAbsEntries_ne Ω₁_inst (hnes t ht).symm, SymState.findAbs?, habs_eq₁, ← SymState.findAbs?]; exact hfa_p₀
  exact ⟨Ω₂_inst, hupd₂', .splitPendingMutBorrowMulti htargets_ne htargets_nd htargets_disj htargets_reg hnes
    hloan' huniqOuter' hbor' hnb' hnestedT hvalid' hsplitOK htargetNoOverlap hupd₁' huniqBor' hupd₂' hpipes' huniqPipeReg'⟩

/-! ### 2.3 Symbolic Expansion Upgrades (`expandSym*` → `expandSymB*`, `expandSymRefShr`, `expandSymRefMut`) -/

private theorem substGSymVal_map_mkSym (gs : GenSubst) (ntc : Nat) (σs : List SymId) (ts : List SymTy) :
    ((σs.zip ts).map fun (σ', ty) => SymVal.sym σ' ty).map (substGSymVal gs ntc) =
      (σs.zip (ts.map (gs.substSymTy ntc))).map fun (σ', ty') => SymVal.mkSym σ' ty' := by
  induction σs generalizing ts with
  | nil => simp
  | cons σ σs ih => cases ts with | nil => simp | cons ty ts => simp [substGSymVal_sym, ih ts]

private theorem substGSymVal_map_mkSymB (gs : GenSubst) (ntc : Nat) (σs : List SymId) (ts : List SymTy) :
    ((σs.zip ts).map fun (σ', ty) => SymVal.mkSym σ' ty).map (substGSymVal gs ntc) =
      (σs.zip (ts.map (gs.substSymTy ntc))).map fun (σ', ty') => SymVal.mkSym σ' ty' := by
  induction σs generalizing ts with
  | nil => simp
  | cons σ σs ih => cases ts with | nil => simp | cons ty ts => simp [substGSymVal_mkSym, ih ts]

private theorem map_sym_eq_mkSym_of_noBor (σs : List SymId) (ts : List SymTy)
    (hnb : ∀ ty ∈ ts, ty.hasBorrows = false) :
    (σs.zip ts).map (fun (σ', ty) => SymVal.mkSym σ' ty) =
      (σs.zip ts).map (fun (σ', ty) => SymVal.sym σ' ty) := by
  induction σs generalizing ts with
  | nil => simp
  | cons σ σs ih =>
    cases ts with
    | nil => simp
    | cons ty ts =>
      have h1 := hnb ty (.head _)
      have h2 := ih ts (fun t ht => hnb t (.tail _ ht))
      simp only [List.zip_cons_cons, List.map_cons, SymVal.mkSym, h1, Bool.false_eq_true, ↓reduceIte]
      exact congrArg (SymVal.sym σ ty :: ·) h2

theorem expandSymTuple_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (hlook : t.read? Ω = some (.sym σ (.tuple elemTys)))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hlen : σs.length = elemTys.length)
    (hnodup : σs.Nodup)
    (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (halign' : (gs.substSymTy ntc (.tuple elemTys)).hasBorrows = true →
      ∀ A ∈ (substGSymState gs ntc tyVarsOfReg Ω).abs, ∀ e ∈ A.entries,
        e.symId? = some σ → e.isActiveLoan = true →
        (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple (elemTys.map (gs.substSymTy ntc))).containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω (.tuple ((σs.zip elemTys).map fun (σ', ty) => .sym σ' ty)) = some Ω') :
    let Ω_inst := substGSymState gs ntc tyVarsOfReg Ω
    let elemTys' := elemTys.map (gs.substSymTy ntc)
    let Ω'_inst := substGSymState gs ntc tyVarsOfReg Ω'
    if (gs.substSymTy ntc (.tuple elemTys)).hasBorrows then
      ReorgOne krate opaqueAdts Ω_inst
        { Ω'_inst with abs := Ω'_inst.abs.map fun A =>
          { A with entries := expandSymTupleInEntries σ σs elemTys' A.entries } }
    else
      ReorgOne krate opaqueAdts Ω_inst Ω'_inst := by
  intro Ω_inst elemTys' Ω'_inst
  have hnt : t.isNonTopAbsHole = true := SymLoanTarget.isNonTopAbsHole_iff.mpr hnonHole
  have hlook' := read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hlook
  simp only [substGSymVal_sym, reorg_substSymTy_tuple] at hlook'
  have huniq' := uniqueAbsAt_substGSymLoanTargetInState gs ntc tyVarsOfReg huniq
  have hnonHole' : ∀ aid idx C,
      substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t = .absHole aid idx C → C ≠ .hole :=
    SymLoanTarget.isNonTopAbsHole_iff.mp (by simpa using hnt)
  have hlen' : σs.length = elemTys'.length := by simp [elemTys', hlen]
  have hfresh' : ∀ σ' ∈ σs, Ω_inst.SymFresh σ' := fun σ' hσ =>
    symFresh_substGSymState gs ntc tyVarsOfReg (hfresh σ' hσ)
  have hupd' := replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg hnt hupd
  simp only [substGSymVal_tuple, substGSymVal_map_mkSym] at hupd'
  split
  · rename_i hbor
    have hbor' : (SymTy.tuple elemTys').hasBorrows = true := by simpa [elemTys'] using hbor
    have hmk : SymVal.mkSym σ (.tuple elemTys') = .symB σ (.tuple elemTys') := by
      simp [SymVal.mkSym, hbor']
    dsimp only [elemTys'] at hmk; rw [hmk] at hlook'
    exact .expandSymBTuple hlook' huniq' hnonHole' hlen' hnodup hfresh' (halign' hbor) hupd'
  · rename_i hnb
    have hnb_tup : (SymTy.tuple elemTys').hasBorrows = false := by
      simpa [elemTys'] using Bool.eq_false_iff.mpr hnb
    have hnb' : ∀ ty' ∈ elemTys', ty'.hasBorrows = false := by
      intro ty' hty'; have h' := hnb_tup
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h'
      exact h' ⟨ty', hty'⟩
    have hmk : SymVal.mkSym σ (.tuple elemTys') = .sym σ (.tuple elemTys') := by
      simp [SymVal.mkSym, hnb_tup]
    dsimp only [elemTys'] at hmk; rw [hmk] at hlook'
    have hupd'' := hupd'
    change SymLoanTarget.replaceWithVal? Ω_inst _ (.tuple ((σs.zip elemTys').map fun x => SymVal.mkSym x.1 x.2)) = _ at hupd''
    rw [map_sym_eq_mkSym_of_noBor σs elemTys' hnb'] at hupd''
    exact .expandSymTuple hlook' huniq' hnonHole' hnb' hlen' hnodup hfresh' hupd''

theorem expandSymStruct_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω' : SymState} {t : SymLoanTarget} {σ : SymId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
    {σs : List SymId}
    (hlook : t.read? Ω = some (.sym σ (.adt id rs ts cs trs)))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
      (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in)))
    (hadt' : structAdtFields? krate opaqueAdts id
      (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
      (trs.map (gs.reorgSubstSymTraitRef ntc)) =
      some (var?, fieldTys.map (gs.substSymTy ntc)))
    (hnoBor_fields : (gs.substSymTy ntc (.adt id rs ts cs trs)).hasBorrows = false →
      ∀ ty ∈ fieldTys.map (gs.substSymTy ntc), ty.hasBorrows = false)
    (hlen : σs.length = fieldTys.length)
    (hnodup : σs.Nodup)
    (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hsub' : (gs.substSymTy ntc (.adt id rs ts cs trs)).hasBorrows = true →
      ∀ tᵢ ∈ fieldTys.map (gs.substSymTy ntc), ∀ ρ ∈ tᵢ.allRegions,
        ρ = .erased ∨ (gs.substSymTy ntc (.adt id rs ts cs trs)).containsRegion ρ = true)
    (halign' : (gs.substSymTy ntc (.adt id rs ts cs trs)).hasBorrows = true →
      ∀ A ∈ (substGSymState gs ntc tyVarsOfReg Ω).abs, ∀ e ∈ A.entries,
        e.symId? = some σ → e.isActiveLoan = true →
        (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans) ∧
        (∀ ρ ∈ e.regions, (SymTy.tuple (fieldTys.map (gs.substSymTy ntc))).containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω
      (let fs := (σs.zip fieldTys).map fun (σ', ty) => .sym σ' ty
       match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω') :
    let Ω_inst := substGSymState gs ntc tyVarsOfReg Ω
    let fieldTys' := fieldTys.map (gs.substSymTy ntc)
    let Ω'_inst := substGSymState gs ntc tyVarsOfReg Ω'
    if (gs.substSymTy ntc (.adt id rs ts cs trs)).hasBorrows then
      ReorgOne krate opaqueAdts Ω_inst
        { Ω'_inst with abs := Ω'_inst.abs.map fun A =>
          { A with entries := expandSymStructInEntries σ σs fieldTys' A.entries } }
    else
      ReorgOne krate opaqueAdts Ω_inst Ω'_inst := by
  intro Ω_inst fieldTys' Ω'_inst
  have hnt : t.isNonTopAbsHole = true := SymLoanTarget.isNonTopAbsHole_iff.mpr hnonHole.1
  have hnbm : t.notAbsBorrowMutTarget = true := SymLoanTarget.notAbsBorrowMutTarget_iff.mpr hnonHole.2
  have hlook' := read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hlook
  simp only [substGSymVal_sym, reorg_substSymTy_adt] at hlook'
  have huniq' := uniqueAbsAt_substGSymLoanTargetInState gs ntc tyVarsOfReg huniq
  have hnonHole' :
      (∀ aid idx C, substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t = .absHole aid idx C → C ≠ .hole) ∧
      (∀ aid idx ℓ C_in, substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t ≠ .absHole aid idx (.borrowMut ℓ C_in)) :=
    ⟨SymLoanTarget.isNonTopAbsHole_iff.mp (by simpa using hnt),
     SymLoanTarget.notAbsBorrowMutTarget_iff.mp (by simpa using hnbm)⟩
  have hlen' : σs.length = fieldTys'.length := by simp [fieldTys', hlen]
  have hfresh' : ∀ σ' ∈ σs, Ω_inst.SymFresh σ' := fun σ' hσ =>
    symFresh_substGSymState gs ntc tyVarsOfReg (hfresh σ' hσ)
  have hupd' := replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg hnt hupd
  cases var? with
  | none =>
    simp only [substGSymVal_tuple] at hupd'
    rw [show ((σs.zip fieldTys).map fun (σ', ty) => SymVal.sym σ' ty).map (substGSymVal gs ntc) =
        (σs.zip fieldTys').map fun (σ', ty) => SymVal.mkSym σ' ty from
      by simpa [fieldTys'] using substGSymVal_map_mkSym gs ntc σs fieldTys] at hupd'
    split
    · rename_i hbor
      have hbor' : (SymTy.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
          (trs.map (gs.reorgSubstSymTraitRef ntc))).hasBorrows = true := by simpa using hbor
      have hmk : SymVal.mkSym σ (.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
          (trs.map (gs.reorgSubstSymTraitRef ntc))) =
          .symB σ (.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
          (trs.map (gs.reorgSubstSymTraitRef ntc))) := by simp [SymVal.mkSym, hbor']
      rw [hmk] at hlook'
      exact .expandSymBStruct hlook' huniq' hnonHole' hadt' hlen' hnodup hfresh'
        (fun tᵢ htᵢ ρ hρ => by simpa [reorg_substSymTy_adt] using hsub' hbor tᵢ htᵢ ρ hρ)
        (halign' hbor) hupd'
    · rename_i hnb
      have hnb_adt : (SymTy.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
          (trs.map (gs.reorgSubstSymTraitRef ntc))).hasBorrows = false := by
        simpa using Bool.eq_false_iff.mpr hnb
      have hmk : SymVal.mkSym σ (.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
          (trs.map (gs.reorgSubstSymTraitRef ntc))) =
          .sym σ (.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
          (trs.map (gs.reorgSubstSymTraitRef ntc))) := by simp [SymVal.mkSym, hnb_adt]
      rw [hmk] at hlook'
      have hnb_fs := hnoBor_fields (Bool.eq_false_iff.mpr hnb)
      rw [map_sym_eq_mkSym_of_noBor σs fieldTys' hnb_fs] at hupd'
      exact .expandSymStruct hlook' huniq' hnonHole' hadt' hnb_fs hlen' hnodup hfresh' hupd'
  | some p =>
    simp only [substGSymVal_variant] at hupd'
    rw [show ((σs.zip fieldTys).map fun (σ', ty) => SymVal.sym σ' ty).map (substGSymVal gs ntc) =
        (σs.zip fieldTys').map fun (σ', ty) => SymVal.mkSym σ' ty from
      by simpa [fieldTys'] using substGSymVal_map_mkSym gs ntc σs fieldTys] at hupd'
    split
    · rename_i hbor
      have hbor' : (SymTy.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
          (trs.map (gs.reorgSubstSymTraitRef ntc))).hasBorrows = true := by simpa using hbor
      have hmk : SymVal.mkSym σ (.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
          (trs.map (gs.reorgSubstSymTraitRef ntc))) =
          .symB σ (.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
          (trs.map (gs.reorgSubstSymTraitRef ntc))) := by simp [SymVal.mkSym, hbor']
      rw [hmk] at hlook'
      exact .expandSymBStruct hlook' huniq' hnonHole' hadt' hlen' hnodup hfresh'
        (fun tᵢ htᵢ ρ hρ => by simpa [reorg_substSymTy_adt] using hsub' hbor tᵢ htᵢ ρ hρ)
        (halign' hbor) hupd'
    · rename_i hnb
      have hnb_adt : (SymTy.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
          (trs.map (gs.reorgSubstSymTraitRef ntc))).hasBorrows = false := by
        simpa using Bool.eq_false_iff.mpr hnb
      have hmk : SymVal.mkSym σ (.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
          (trs.map (gs.reorgSubstSymTraitRef ntc))) =
          .sym σ (.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
          (trs.map (gs.reorgSubstSymTraitRef ntc))) := by simp [SymVal.mkSym, hnb_adt]
      rw [hmk] at hlook'
      have hnb_fs := hnoBor_fields (Bool.eq_false_iff.mpr hnb)
      rw [map_sym_eq_mkSym_of_noBor σs fieldTys' hnb_fs] at hupd'
      exact .expandSymStruct hlook' huniq' hnonHole' hadt' hnb_fs hlen' hnodup hfresh' hupd'

theorem expandSymBox_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω' : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
    (hlook : t.read? Ω = some (.sym σ (.box innerTy)))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hfresh : Ω.SymFresh σ')
    (halign' : (gs.substSymTy ntc innerTy).hasBorrows = true →
      ∀ A ∈ (substGSymState gs ntc tyVarsOfReg Ω).abs, ∀ e ∈ A.entries,
        e.symId? = some σ → e.isActiveLoan = true →
        (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans) ∧
        (∀ ρ ∈ e.regions, (gs.substSymTy ntc innerTy).containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω (.box (.sym σ' innerTy)) = some Ω') :
    let Ω_inst := substGSymState gs ntc tyVarsOfReg Ω
    let innerTy' := gs.substSymTy ntc innerTy
    let Ω'_inst := substGSymState gs ntc tyVarsOfReg Ω'
    if innerTy'.hasBorrows then
      ReorgOne krate opaqueAdts Ω_inst
        { Ω'_inst with abs := Ω'_inst.abs.map fun A =>
          { A with entries := expandSymBoxInEntries σ σ' innerTy' A.entries } }
    else
      ReorgOne krate opaqueAdts Ω_inst Ω'_inst := by
  intro Ω_inst innerTy' Ω'_inst
  have hnt : t.isNonTopAbsHole = true := SymLoanTarget.isNonTopAbsHole_iff.mpr hnonHole
  have hlook' := read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hlook
  simp only [substGSymVal_sym, reorg_substSymTy_box] at hlook'
  have huniq' := uniqueAbsAt_substGSymLoanTargetInState gs ntc tyVarsOfReg huniq
  have hnonHole' : ∀ aid idx C,
      substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t = .absHole aid idx C → C ≠ .hole :=
    SymLoanTarget.isNonTopAbsHole_iff.mp (by simpa using hnt)
  have hfresh' : Ω_inst.SymFresh σ' := symFresh_substGSymState gs ntc tyVarsOfReg hfresh
  have hupd' := replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg hnt hupd
  simp only [substGSymVal_box, substGSymVal_sym] at hupd'
  split
  · rename_i hbor
    have hbor_box : (SymTy.box innerTy').hasBorrows = true := by simpa [SymTy.hasBorrows] using hbor
    have hmk : SymVal.mkSym σ (.box innerTy') = .symB σ (.box innerTy') := by simp [SymVal.mkSym, hbor_box]
    dsimp only [innerTy'] at hmk; rw [hmk] at hlook'
    exact .expandSymBBox hlook' huniq' hnonHole' hfresh' (halign' hbor) hupd'
  · rename_i hnb
    have hnb' : innerTy'.hasBorrows = false := Bool.eq_false_iff.mpr hnb
    have hnb_box : (SymTy.box innerTy').hasBorrows = false := by simpa [SymTy.hasBorrows] using hnb'
    have hmk : SymVal.mkSym σ (.box innerTy') = .sym σ (.box innerTy') := by simp [SymVal.mkSym, hnb_box]
    have hmk' : SymVal.mkSym σ' innerTy' = .sym σ' innerTy' := by simp [SymVal.mkSym, hnb']
    dsimp only [innerTy'] at hmk hmk'; rw [hmk] at hlook'; rw [hmk'] at hupd'
    exact .expandSymBox hlook' huniq' hnonHole' hnb' hfresh' hupd'

theorem expandSymBTuple_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId} {elemTys : List SymTy} {σs : List SymId}
    (hlook : t.read? Ω = some (.symB σ (.tuple elemTys)))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hbor : (SymTy.tuple elemTys).hasBorrows = true)
    (hlen : σs.length = elemTys.length)
    (hnodup : σs.Nodup)
    (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (halign' : ∀ A ∈ (substGSymState gs ntc tyVarsOfReg Ω).abs, ∀ e ∈ A.entries,
      e.symId? = some σ → e.isActiveLoan = true →
      (∃ ts', e.ty? = some (.tuple ts') ∧ e.kind = .projLoans) ∧
      (∀ ρ ∈ e.regions, (SymTy.tuple (elemTys.map (gs.substSymTy ntc))).containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω
      (.tuple ((σs.zip elemTys).map fun (σ', ty) => SymVal.mkSym σ' ty)) = some Ω₁) :
    let Ω_inst := substGSymState gs ntc tyVarsOfReg Ω
    let elemTys' := elemTys.map (gs.substSymTy ntc)
    let Ω₁_inst := substGSymState gs ntc tyVarsOfReg Ω₁
    ReorgOne krate opaqueAdts Ω_inst
      { Ω₁_inst with abs := Ω₁_inst.abs.map fun A =>
        { A with entries := expandSymTupleInEntries σ σs elemTys' A.entries } } := by
  intro Ω_inst elemTys' Ω₁_inst
  have hnt : t.isNonTopAbsHole = true := SymLoanTarget.isNonTopAbsHole_iff.mpr hnonHole
  have hlook' := read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hlook
  have hbor' : (gs.substSymTy ntc (.tuple elemTys)).hasBorrows = true := gs.hasBorrows_substSymTy ntc hbor
  simp only [substGSymVal_symB, reorg_substSymTy_tuple] at hlook' hbor'
  have hmk : SymVal.mkSym σ (.tuple elemTys') = .symB σ (.tuple elemTys') := by simp [SymVal.mkSym]; exact hbor'
  dsimp only [elemTys'] at hmk; rw [hmk] at hlook'
  have huniq' := uniqueAbsAt_substGSymLoanTargetInState gs ntc tyVarsOfReg huniq
  have hnonHole' : ∀ aid idx C,
      substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t = .absHole aid idx C → C ≠ .hole :=
    SymLoanTarget.isNonTopAbsHole_iff.mp (by simpa using hnt)
  have hlen' : σs.length = elemTys'.length := by simp [elemTys', hlen]
  have hfresh' : ∀ σ' ∈ σs, Ω_inst.SymFresh σ' := fun σ' hσ =>
    symFresh_substGSymState gs ntc tyVarsOfReg (hfresh σ' hσ)
  have hupd' := replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg hnt hupd
  simp only [substGSymVal_tuple, substGSymVal_map_mkSymB] at hupd'
  exact .expandSymBTuple hlook' huniq' hnonHole' hlen' hnodup hfresh' halign' hupd'

theorem expandSymBStruct_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ : SymId}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
    {trs : List SymTraitRef} {var? : Option (VariantId × Int)} {fieldTys : List SymTy}
    {σs : List SymId}
    (hlook : t.read? Ω = some (.symB σ (.adt id rs ts cs trs)))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : (∀ aid idx C, t = .absHole aid idx C → C ≠ .hole) ∧
      (∀ aid idx ℓ C_in, t ≠ .absHole aid idx (.borrowMut ℓ C_in)))
    (hbor : (SymTy.adt id rs ts cs trs).hasBorrows = true)
    (hadt' : structAdtFields? krate opaqueAdts id
      (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
      (trs.map (gs.reorgSubstSymTraitRef ntc)) =
      some (var?, fieldTys.map (gs.substSymTy ntc)))
    (hlen : σs.length = fieldTys.length)
    (hnodup : σs.Nodup)
    (hfresh : ∀ σ' ∈ σs, Ω.SymFresh σ')
    (hsub' : ∀ tᵢ ∈ fieldTys.map (gs.substSymTy ntc), ∀ ρ ∈ tᵢ.allRegions,
      ρ = .erased ∨ (gs.substSymTy ntc (.adt id rs ts cs trs)).containsRegion ρ = true)
    (halign' : ∀ A ∈ (substGSymState gs ntc tyVarsOfReg Ω).abs, ∀ e ∈ A.entries,
      e.symId? = some σ → e.isActiveLoan = true →
      (∃ id' rs' ts' cs' trs', e.ty? = some (.adt id' rs' ts' cs' trs') ∧ e.kind = .projLoans) ∧
      (∀ ρ ∈ e.regions, (SymTy.tuple (fieldTys.map (gs.substSymTy ntc))).containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω
      (let fs := (σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty
       match var? with | none => .tuple fs | some (vid, disc) => .variant id vid disc fs) = some Ω₁) :
    let Ω_inst := substGSymState gs ntc tyVarsOfReg Ω
    let fieldTys' := fieldTys.map (gs.substSymTy ntc)
    let Ω₁_inst := substGSymState gs ntc tyVarsOfReg Ω₁
    ReorgOne krate opaqueAdts Ω_inst
      { Ω₁_inst with abs := Ω₁_inst.abs.map fun A =>
        { A with entries := expandSymStructInEntries σ σs fieldTys' A.entries } } := by
  intro Ω_inst fieldTys' Ω₁_inst
  have hnt : t.isNonTopAbsHole = true := SymLoanTarget.isNonTopAbsHole_iff.mpr hnonHole.1
  have hnbm : t.notAbsBorrowMutTarget = true := SymLoanTarget.notAbsBorrowMutTarget_iff.mpr hnonHole.2
  have hlook' := read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hlook
  have hbor' := gs.hasBorrows_substSymTy ntc hbor
  simp only [substGSymVal_symB, reorg_substSymTy_adt] at hlook' hbor'
  have hmk : SymVal.mkSym σ (.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
      (trs.map (gs.reorgSubstSymTraitRef ntc))) =
      .symB σ (.adt id (rs.map gs.mapRegionSingle) (ts.map (gs.substSymTy ntc)) cs
      (trs.map (gs.reorgSubstSymTraitRef ntc))) := by simp [SymVal.mkSym]; exact hbor'
  rw [hmk] at hlook'
  have huniq' := uniqueAbsAt_substGSymLoanTargetInState gs ntc tyVarsOfReg huniq
  have hnonHole' :
      (∀ aid idx C, substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t = .absHole aid idx C → C ≠ .hole) ∧
      (∀ aid idx ℓ C_in, substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t ≠ .absHole aid idx (.borrowMut ℓ C_in)) :=
    ⟨SymLoanTarget.isNonTopAbsHole_iff.mp (by simpa using hnt),
     SymLoanTarget.notAbsBorrowMutTarget_iff.mp (by simpa using hnbm)⟩
  have hlen' : σs.length = fieldTys'.length := by simp [fieldTys', hlen]
  have hfresh' : ∀ σ' ∈ σs, Ω_inst.SymFresh σ' := fun σ' hσ =>
    symFresh_substGSymState gs ntc tyVarsOfReg (hfresh σ' hσ)
  have hupd' := replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg hnt hupd
  cases var? with
  | none =>
    simp only [substGSymVal_tuple] at hupd'
    rw [show ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty).map (substGSymVal gs ntc) =
        (σs.zip fieldTys').map fun (σ', ty) => SymVal.mkSym σ' ty from
      by simpa [fieldTys'] using substGSymVal_map_mkSymB gs ntc σs fieldTys] at hupd'
    exact .expandSymBStruct hlook' huniq' hnonHole' hadt' hlen' hnodup hfresh'
      (fun tᵢ htᵢ ρ hρ => by simpa [reorg_substSymTy_adt] using hsub' tᵢ htᵢ ρ hρ)
      halign' hupd'
  | some _ =>
    simp only [substGSymVal_variant] at hupd'
    rw [show ((σs.zip fieldTys).map fun (σ', ty) => SymVal.mkSym σ' ty).map (substGSymVal gs ntc) =
        (σs.zip fieldTys').map fun (σ', ty) => SymVal.mkSym σ' ty from
      by simpa [fieldTys'] using substGSymVal_map_mkSymB gs ntc σs fieldTys] at hupd'
    exact .expandSymBStruct hlook' huniq' hnonHole' hadt' hlen' hnodup hfresh'
      (fun tᵢ htᵢ ρ hρ => by simpa [reorg_substSymTy_adt] using hsub' tᵢ htᵢ ρ hρ)
      halign' hupd'

theorem expandSymBBox_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ' : SymId} {innerTy : SymTy}
    (hlook : t.read? Ω = some (.symB σ (.box innerTy)))
    (huniq : ∀ aid, t.absId? = some aid → Ω.UniqueAbsAt aid)
    (hnonHole : ∀ aid idx C, t = .absHole aid idx C → C ≠ .hole)
    (hbor : innerTy.hasBorrows = true)
    (hfresh : Ω.SymFresh σ')
    (halign' : ∀ A ∈ (substGSymState gs ntc tyVarsOfReg Ω).abs, ∀ e ∈ A.entries,
      e.symId? = some σ → e.isActiveLoan = true →
      (∃ bt, e.ty? = some (.box bt) ∧ e.kind = .projLoans) ∧
      (∀ ρ ∈ e.regions, (gs.substSymTy ntc innerTy).containsRegion ρ = true))
    (hupd : t.replaceWithVal? Ω (.box (SymVal.mkSym σ' innerTy)) = some Ω₁) :
    let Ω_inst := substGSymState gs ntc tyVarsOfReg Ω
    let innerTy' := gs.substSymTy ntc innerTy
    let Ω₁_inst := substGSymState gs ntc tyVarsOfReg Ω₁
    ReorgOne krate opaqueAdts Ω_inst
      { Ω₁_inst with abs := Ω₁_inst.abs.map fun A =>
        { A with entries := expandSymBoxInEntries σ σ' innerTy' A.entries } } := by
  intro Ω_inst innerTy' Ω₁_inst
  have hnt : t.isNonTopAbsHole = true := SymLoanTarget.isNonTopAbsHole_iff.mpr hnonHole
  have hlook' := read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hlook
  have hbor' : innerTy'.hasBorrows = true := gs.hasBorrows_substSymTy ntc hbor
  simp only [substGSymVal_symB, reorg_substSymTy_box] at hlook'
  have hmk : SymVal.mkSym σ (.box innerTy') = .symB σ (.box innerTy') := by
    simp [SymVal.mkSym, SymTy.hasBorrows]; exact hbor'
  dsimp only [innerTy'] at hmk; rw [hmk] at hlook'
  have huniq' := uniqueAbsAt_substGSymLoanTargetInState gs ntc tyVarsOfReg huniq
  have hnonHole' : ∀ aid idx C,
      substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t = .absHole aid idx C → C ≠ .hole :=
    SymLoanTarget.isNonTopAbsHole_iff.mp (by simpa using hnt)
  have hfresh' : Ω_inst.SymFresh σ' := symFresh_substGSymState gs ntc tyVarsOfReg hfresh
  have hupd' := replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg hnt hupd
  simp only [substGSymVal_box, substGSymVal_mkSym] at hupd'
  exact .expandSymBBox hlook' huniq' hnonHole' hfresh' halign' hupd'

theorem expandSymRefShr_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω₁ : SymState} {t : SymLoanTarget} {σ σ_in : SymId}
    {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hlook : t.read? Ω = some (.symB σ (.ref ρ innerTy .Shared)))
    (huniq : ∀ aid₀, t.absId? = some aid₀ → Ω.UniqueAbsAt aid₀)
    (hnonHole : ∀ aid₀ idx C, t = .absHole aid₀ idx C → C ≠ .hole)
    (hnoMut : innerTy.hasMutBorrow = false)
    (hty_noMut : ∀ vid < gs.numTypes, (gs.tySubst vid).hasMutBorrow = false)
    (htr_noMut : ∀ cid < ntc, (gs.traitSubst cid).hasMutBorrow = false)
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased)
    (hρ : ρ ≠ .erased)
    (halign' : ∀ A ∈ (substGSymState gs ntc tyVarsOfReg Ω).abs, ∀ e ∈ A.entries,
      e.symId? = some σ → e.isActiveLoan = true →
      (∀ r ∈ e.regions, r = gs.mapRegionSingle ρ ∨ (gs.substSymTy ntc innerTy).containsRegion r = true) ∧
      (∃ ρ₀ inner₀, e.ty? = some (.ref ρ₀ inner₀ .Shared)))
    (hfreshLoan : Ω.LoanFresh ℓ)
    (hfreshSym : Ω.SymFresh σ_in)
    (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : t.replaceWithVal? Ω (.borrowShr ℓ innerTy) = some Ω₁) :
    let Ω_inst := substGSymState gs ntc tyVarsOfReg Ω
    let ρ' := gs.mapRegionSingle ρ
    let innerTy' := gs.substSymTy ntc innerTy
    let Ω₁_inst := substGSymState gs ntc tyVarsOfReg Ω₁
    ReorgOne krate opaqueAdts Ω_inst
      (SymState.pushAbs
        { Ω₁_inst with abs := Ω₁_inst.abs.map fun (A : RegionAbs) =>
            { A with entries := expandSymRefShrInEntries σ σ_in ρ' innerTy' A.entries } }
        { id := aid
          regions := [ρ']
          parents := []
          entries := [.projBorrows σ (.ref ρ' innerTy' .Shared) [ρ'],
                      .loanShr ℓ (SymVal.mkSym σ_in innerTy')]
          canEnd := true }) := by
  intro Ω_inst ρ' innerTy' Ω₁_inst
  have hnt : t.isNonTopAbsHole = true := SymLoanTarget.isNonTopAbsHole_iff.mpr hnonHole
  have hlook' := read?_substGSymLoanTargetInState gs ntc tyVarsOfReg hlook
  simp only [substGSymVal_symB, reorg_substSymTy_ref] at hlook'
  have hmk : SymVal.mkSym σ (.ref ρ' innerTy' .Shared) = .symB σ (.ref ρ' innerTy' .Shared) := by
    simp [SymVal.mkSym, SymTy.hasBorrows]
  dsimp only [ρ', innerTy'] at hmk; rw [hmk] at hlook'
  have huniq' := uniqueAbsAt_substGSymLoanTargetInState gs ntc tyVarsOfReg huniq
  have hnonHole' : ∀ aid₀ idx C,
      substGSymLoanTargetInState gs ntc tyVarsOfReg Ω t = .absHole aid₀ idx C → C ≠ .hole :=
    SymLoanTarget.isNonTopAbsHole_iff.mp (by simpa using hnt)
  have hnoMut' := reorg_hasMutBorrow_false_substSymTy gs ntc hty_noMut htr_noMut hnoMut
  have hflat' : innerTy'.flatMut = true ∧ innerTy'.hasMutBorrow = false := ⟨hnoMut'.2, hnoMut'.1⟩
  have hρ' : ρ' ≠ .erased := reorg_mapRegionSingle_ne_erased hreg hρ
  have hfreshLoan' := (loanFresh_substGSymState_iff gs ntc tyVarsOfReg Ω ℓ).mpr hfreshLoan
  have hfreshSym' := symFresh_substGSymState gs ntc tyVarsOfReg hfreshSym
  have hfreshAbs' := (absIdFresh_substGSymState_iff gs ntc tyVarsOfReg Ω aid).mpr hfreshAbs
  have hupd' := replaceWithVal?_substGSymLoanTargetInState_nonTop gs ntc tyVarsOfReg hnt hupd
  simp only [substGSymVal_borrowShr] at hupd'
  exact .expandSymRefShr hlook' huniq' hnonHole' hflat' hρ' halign' hfreshLoan' hfreshSym' hfreshAbs' hupd'

theorem expandSymRefMut_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω₁ : SymState} {h : SymHole} {σ σ_in : SymId}
    {ρ : RegionVar} {innerTy : SymTy} {ℓ : LLBC.Loan} {aid : AbsId}
    (hlook : h.read? Ω = some (.symB σ (.ref ρ innerTy .Mut)))
    (hnotInShr : h.insideLoanShr = false)
    (hnoBor' : (gs.substSymTy ntc innerTy).hasBorrows = false)
    (hreg : ∀ rid < gs.numRegions, gs.regSubst rid ≠ .erased)
    (hρ : ρ ≠ .erased)
    (hinnerRegs' : ∀ r ∈ (gs.substSymTy ntc innerTy).allRegions, r = .erased ∨ r = gs.mapRegionSingle ρ)
    (hfreshLoan : Ω.LoanFresh ℓ)
    (hfreshSym : Ω.SymFresh σ_in)
    (hfreshAbs : Ω.AbsIdFresh aid)
    (hupd : h.write? Ω (.borrowMut ℓ (.sym σ_in innerTy)) = some Ω₁) :
    let Ω_inst := substGSymState gs ntc tyVarsOfReg Ω
    let ρ' := gs.mapRegionSingle ρ
    let innerTy' := gs.substSymTy ntc innerTy
    let Ω₁_inst := substGSymState gs ntc tyVarsOfReg Ω₁
    ReorgOne krate opaqueAdts Ω_inst
      (Ω₁_inst.pushAbs
        { id := aid
          regions := [ρ']
          parents := []
          entries := [.projBorrows σ (.ref ρ' innerTy' .Mut) [ρ'], .loanMut ℓ innerTy']
          canEnd := true }) := by
  intro Ω_inst ρ' innerTy' Ω₁_inst
  have hlook' := read?_substGSymHole gs ntc tyVarsOfReg hlook
  simp only [substGSymVal_symB, reorg_substSymTy_ref] at hlook'
  have hmk : SymVal.mkSym σ (.ref ρ' innerTy' .Mut) = .symB σ (.ref ρ' innerTy' .Mut) := by
    simp [SymVal.mkSym, SymTy.hasBorrows]
  dsimp only [ρ', innerTy'] at hmk; rw [hmk] at hlook'
  have hns' : (substGSymHole gs ntc h).insideLoanShr = false := by simpa [SymHole.insideLoanShr] using hnotInShr
  have hρ' : ρ' ≠ .erased := reorg_mapRegionSingle_ne_erased hreg hρ
  have hfreshLoan' := (loanFresh_substGSymState_iff gs ntc tyVarsOfReg Ω ℓ).mpr hfreshLoan
  have hfreshSym' := symFresh_substGSymState gs ntc tyVarsOfReg hfreshSym
  have hfreshAbs' := (absIdFresh_substGSymState_iff gs ntc tyVarsOfReg Ω aid).mpr hfreshAbs
  have hupd' := write?_substGSymHole gs ntc tyVarsOfReg hupd
  simp only [substGSymVal_borrowMut, substGSymVal_sym] at hupd'
  have hmk_in : SymVal.mkSym σ_in innerTy' = .sym σ_in innerTy' := by simp [SymVal.mkSym]; exact hnoBor'
  dsimp only [innerTy'] at hmk_in; rw [hmk_in] at hupd'
  exact .expandSymRefMut hlook' hns' hnoBor' hρ' hinnerRegs' hfreshLoan' hfreshSym' hfreshAbs' hupd'

/-! ### 2.4 Abstraction Ending (`endAbsFlat`, `endAbsFlat → endAbsDag`, & `endAbsDag`) -/

theorem endAbsFlat_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω' : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A)
    (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hnoWaiter : ∀ C ∈ Ω.abs, aid ∉ C.parents)
    (hspec : SubstReleaseEntriesSpec gs ntc tyVarsOfReg false aid (Ω.removeAbs aid) A.entries Ω') :
    ReorgOne krate opaqueAdts
      (substGSymState gs ntc tyVarsOfReg Ω)
      (substGSymState gs ntc tyVarsOfReg Ω') := by
  have hA' : (substGSymState gs ntc tyVarsOfReg Ω).findAbs? aid =
      some (substGRegionAbsDedup gs ntc tyVarsOfReg A) := by simp [findAbs?_substGSymState, hA]
  have huniq' := (uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg Ω aid).mpr huniq
  have hcanEnd' := RegionAbs.canEndNow_substGRegionAbsDedup gs ntc tyVarsOfReg hcanEnd
  have hnoWaiter' : ∀ C' ∈ (substGSymState gs ntc tyVarsOfReg Ω).abs, aid ∉ C'.parents := by
    intro C' hC'; obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
    simpa [substGRegionAbsDedup] using hnoWaiter C hC
  have hrel' := hspec.release_substGSymState
  rw [removeAbs_substGSymState] at hrel'
  exact .endAbsFlat hA' huniq' hcanEnd' hnoWaiter' hrel'

/-- Upgrade `endAbsFlat` to `ReorgOne.endAbsDag` when released `.borrowMut` payloads instantiate to
    borrow-bearing types covered by surviving child abstractions via `childProjLoansCover`. -/
theorem endAbsFlat_to_endAbsDag {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω : SymState} {aid : AbsId} {A : RegionAbs} {Ω_mid : SymState}
    (hA : Ω.findAbs? aid = some A)
    (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hrel : ReleaseAbsEntries true aid
      ((substGSymState gs ntc tyVarsOfReg Ω).removeAbs aid)
      (substGRegionAbsDedup gs ntc tyVarsOfReg A).entries Ω_mid) :
    ReorgOne krate opaqueAdts (substGSymState gs ntc tyVarsOfReg Ω) (Ω_mid.removeParentAll aid) := by
  have hA' : (substGSymState gs ntc tyVarsOfReg Ω).findAbs? aid =
      some (substGRegionAbsDedup gs ntc tyVarsOfReg A) := by simp [findAbs?_substGSymState, hA]
  have huniq' := (uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg Ω aid).mpr huniq
  have hcanEnd' := RegionAbs.canEndNow_substGRegionAbsDedup gs ntc tyVarsOfReg hcanEnd
  exact .endAbsDag hA' huniq' hcanEnd' hrel

theorem endAbsDag_substGSymState {krate : Crate} {opaqueAdts : List TypeDeclId}
    (gs : GenSubst) (ntc : Nat) (tyVarsOfReg : RegionVar → List TypeVarId)
    {Ω Ω_mid : SymState} {aid : AbsId} {A : RegionAbs}
    (hA : Ω.findAbs? aid = some A)
    (huniq : Ω.UniqueAbsAt aid)
    (hcanEnd : A.canEndNow = true)
    (hspec : SubstReleaseEntriesSpec gs ntc tyVarsOfReg true aid (Ω.removeAbs aid) A.entries Ω_mid) :
    ReorgOne krate opaqueAdts
      (substGSymState gs ntc tyVarsOfReg Ω)
      (substGSymState gs ntc tyVarsOfReg (Ω_mid.removeParentAll aid)) := by
  have hA' : (substGSymState gs ntc tyVarsOfReg Ω).findAbs? aid =
      some (substGRegionAbsDedup gs ntc tyVarsOfReg A) := by simp [findAbs?_substGSymState, hA]
  have huniq' := (uniqueAbsAt_substGSymState_iff gs ntc tyVarsOfReg Ω aid).mpr huniq
  have hcanEnd' := RegionAbs.canEndNow_substGRegionAbsDedup gs ntc tyVarsOfReg hcanEnd
  have hrel' := hspec.release_substGSymState
  rw [removeAbs_substGSymState] at hrel'
  rw [removeParentAll_substGSymState]
  exact .endAbsDag hA' huniq' hcanEnd' hrel'

end ReorgOneLowering

/-! ## Section 3: Computable `substGReorgStep?` / `substGReorgTrace?` Lowerer & Soundness + Canaries -/

section ComputableLowerer

/-- Pending split plan for lowering a polymorphic `endMutLoan` on `.loanMut ℓ ty_poly` inside
    `outerId` when `ty_poly` instantiates to a borrow-bearing type `τ_T`. -/
inductive PendingSplitPlan where
  | single (pipeId : AbsId) (R_reg : List RegionVar)
  | multi  (targets : List SplitPendingTarget)
  deriving DecidableEq, Repr, Inhabited

/-- Translate and validate a single polymorphic `ReorgStep` against the current instantiated
    state `Ω_cur` (and optional polymorphic reference state `Ω_poly?` for index-shift lookup),
    returning `(step_inst, Ω_next)`. -/
def substGReorgStep? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (gs : GenSubst) (ntc : Nat := 0) (tyVarsOfReg : RegionVar → List TypeVarId)
    (pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan)
    (Ω_cur : SymState) (step : ReorgStep) (Ω_poly? : Option SymState := none) :
    Option (ReorgStep × SymState) :=
  let mapTarget := fun t =>
    match Ω_poly? with
    | some Ω_poly => substGSymLoanTargetInState gs ntc tyVarsOfReg Ω_poly t
    | none => substGSymLoanTarget gs ntc t
  let step'? : Option ReorgStep :=
    match step with
    | .endMutLoan h_loan h_bor =>
      let h_loan' := mapTarget h_loan
      let h_bor' := substGSymHole gs ntc h_bor
      match h_loan'.read? Ω_cur with
      | some (.loanMut _ ty') =>
        if h_loan'.insideAbs && ty'.hasBorrows then
          match h_loan'.absId? with
          | some outerId =>
            match pipeOfOuter? outerId ty' with
            | some (.single pipeId R_reg) => some (.splitPendingMutBorrow h_loan' h_bor' pipeId R_reg)
            | some (.multi targets) => some (.splitPendingMutBorrowMulti h_loan' h_bor' targets)
            | none => none
          | none => none
        else some (.endMutLoan h_loan' h_bor')
      | _ => some (.endMutLoan h_loan' h_bor')
    | .endShrLoan h_loan => some (.endShrLoan (mapTarget h_loan))
    | .endShrBorHole h_bor => some (.endShrBorHole (substGSymHole gs ntc h_bor))
    | .activateResBor h_loan h_bor =>
      some (.activateResBor (substGSymHole gs ntc h_loan) (substGSymHole gs ntc h_bor))
    | .expandSymTuple t =>
      let t' := mapTarget t
      match t'.read? Ω_cur with | some (.symB _ _) => some (.expandSymBTuple t') | _ => some (.expandSymTuple t')
    | .expandSymBTuple t => some (.expandSymBTuple (mapTarget t))
    | .expandSymStruct t =>
      let t' := mapTarget t
      match t'.read? Ω_cur with | some (.symB _ _) => some (.expandSymBStruct t') | _ => some (.expandSymStruct t')
    | .expandSymBStruct t => some (.expandSymBStruct (mapTarget t))
    | .expandSymBox t =>
      let t' := mapTarget t
      match t'.read? Ω_cur with | some (.symB _ _) => some (.expandSymBBox t') | _ => some (.expandSymBox t')
    | .expandSymBBox t => some (.expandSymBBox (mapTarget t))
    | .expandSymRefMut h => some (.expandSymRefMut (substGSymHole gs ntc h))
    | .expandSymRefShr t => some (.expandSymRefShr (mapTarget t))
    | .splitPendingMutBorrow h_loan h_bor pipeId R_reg =>
      some (.splitPendingMutBorrow (mapTarget h_loan) (substGSymHole gs ntc h_bor) pipeId
        (mapRegionDedup gs tyVarsOfReg R_reg))
    | .splitPendingMutBorrowMulti h_loan h_bor targets =>
      let targets' := targets.map fun tgt =>
        { tgt with R_reg := mapRegionDedup gs tyVarsOfReg tgt.R_reg }
      some (.splitPendingMutBorrowMulti (mapTarget h_loan) (substGSymHole gs ntc h_bor) targets')
    | .endAbsFlat aid =>
      let hasChild := Ω_cur.abs.any fun C => C.parents.contains aid
      let hasBorrowOut := match Ω_cur.findAbs? aid with
        | some A => A.entries.any fun
          | .borrowMut _ v' =>
            match v'.absBorrowMutPointeeTy? with | some ty => ty.hasBorrows | none => false
          | _ => false
        | none => false
      if hasChild || hasBorrowOut then some (.endAbsDag aid) else some (.endAbsFlat aid)
    | .endAbsDag aid => some (.endAbsDag aid)
  step'?.bind fun step' =>
    (applyReorgStep? krate opaqueAdts Ω_cur step').map (step', ·)

/-- Lower and verify a polymorphic `List ReorgStep` against `Ω_inst`, returning both the
    concrete `List ReorgStep` and the final instantiated state `Ω'_inst`. -/
def substGReorgTraceState? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (gs : GenSubst) (ntc : Nat := 0) (tyVarsOfReg : RegionVar → List TypeVarId)
    (pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan)
    (Ω_cur : SymState) (trace : List ReorgStep) (Ω_poly? : Option SymState := none) :
    Option (List ReorgStep × SymState) :=
  match trace with
  | [] => some ([], Ω_cur)
  | step :: rest => do
    let (step', Ω₁) ← substGReorgStep? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_cur step Ω_poly?
    let Ω_poly₁? := Ω_poly?.bind fun Ωp => applyReorgStep? krate opaqueAdts Ωp step
    let (rest', Ω_end) ←
      substGReorgTraceState? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω₁ rest Ω_poly₁?
    return (step' :: rest', Ω_end)

/-- Lower and verify a polymorphic `List ReorgStep` against `Ω_inst`, returning the concrete
    `List ReorgStep` accepted by `runReorgTrace?`. -/
def substGReorgTrace? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (gs : GenSubst) (ntc : Nat := 0) (tyVarsOfReg : RegionVar → List TypeVarId)
    (pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan)
    (Ω_inst : SymState) (trace : List ReorgStep) (Ω_poly? : Option SymState := none) :
    Option (List ReorgStep) :=
  (substGReorgTraceState? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_inst trace Ω_poly?).map
    Prod.fst

theorem substGReorgStep?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {tyVarsOfReg : RegionVar → List TypeVarId}
    {pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan}
    {Ω_cur Ω_next : SymState} {step step' : ReorgStep} {Ω_poly? : Option SymState}
    (h : substGReorgStep? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_cur step Ω_poly? =
      some (step', Ω_next)) :
    applyReorgStep? krate opaqueAdts Ω_cur step' = some Ω_next ∧
    ReorgOne krate opaqueAdts Ω_cur Ω_next := by
  simp only [substGReorgStep?, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
  rcases h with ⟨s, _, Ω₁, happ, rfl, rfl⟩
  exact ⟨happ, applyReorgStep?_sound happ⟩

theorem substGReorgTraceState?_runReorgTrace? {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {tyVarsOfReg : RegionVar → List TypeVarId}
    {pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan}
    {Ω_inst Ω'_inst : SymState} {trace trace' : List ReorgStep} {Ω_poly? : Option SymState}
    (h : substGReorgTraceState? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_inst trace Ω_poly? =
      some (trace', Ω'_inst)) :
    runReorgTrace? krate opaqueAdts Ω_inst trace' = some Ω'_inst := by
  induction trace generalizing Ω_inst trace' Ω_poly? with
  | nil =>
    simp only [substGReorgTraceState?, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | cons step rest ih =>
    simp only [substGReorgTraceState?, bind, Option.bind_eq_some_iff, pure, Option.some.injEq,
      Prod.mk.injEq] at h
    rcases h with ⟨⟨step', Ω₁⟩, hstep, ⟨rest', Ω_end⟩, hrest, rfl, rfl⟩
    have happ := (substGReorgStep?_sound hstep).1
    simp only [runReorgTrace?, happ]; exact ih hrest

theorem substGReorgTraceState?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {tyVarsOfReg : RegionVar → List TypeVarId}
    {pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan}
    {Ω_inst Ω'_inst : SymState} {trace trace' : List ReorgStep} {Ω_poly? : Option SymState}
    (h : substGReorgTraceState? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_inst trace Ω_poly? =
      some (trace', Ω'_inst)) :
    Reorg krate opaqueAdts Ω_inst Ω'_inst :=
  runReorgTrace?_sound (substGReorgTraceState?_runReorgTrace? h)

theorem substGReorgTrace?_sound {krate : Crate} {opaqueAdts : List TypeDeclId}
    {gs : GenSubst} {ntc : Nat} {tyVarsOfReg : RegionVar → List TypeVarId}
    {pipeOfOuter? : AbsId → SymTy → Option PendingSplitPlan}
    {Ω_inst Ω'_inst : SymState} {trace trace' : List ReorgStep} {Ω_poly? : Option SymState}
    (htr : substGReorgTrace? krate opaqueAdts gs ntc tyVarsOfReg pipeOfOuter? Ω_inst trace Ω_poly? =
      some trace')
    (hrun : runReorgTrace? krate opaqueAdts Ω_inst trace' = some Ω'_inst) :
    Reorg krate opaqueAdts Ω_inst Ω'_inst := by
  simp only [substGReorgTrace?, Option.map_eq_some_iff] at htr
  rcases htr with ⟨⟨t', Ω_end⟩, hst, rfl⟩
  have hrun' := substGReorgTraceState?_runReorgTrace? hst
  rw [hrun'] at hrun; cases hrun
  exact substGReorgTraceState?_sound hst

/-! ### Section 3b: Kernel-Checked `private example` Canaries (`by cbv`) -/

section ReorgFanoutCanaries

private abbrev rU32 : SymTy := .scalar (.Integer (.Unsigned .U32))
private abbrev rU64 : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev rr0 : RegionVar := .free 0
private abbrev rr2 : RegionVar := .free 2

private abbrev reorgTestCrate : Crate :=
  { crateName := "subst_reorg_fanout_canary", targets := [], typeDecls := #[],
    funDecls := #[], globalDecls := #[], traitDecls := #[], traitImpls := #[] }

/-- Canary 1: Polymorphic `expandSymTuple` on `(T, u32)` automatically upgrades to
    `expandSymBTuple` at repeated-lifetime `T = (&'2 mut u32, &'2 mut u64)` (expanding to
    `.tuple [.symB 1 T, .sym 2 u32]`) and stays `expandSymTuple` at `T = u64`. -/
private example :
    let polyTy : SymTy := .tuple [.typeVar 0, rU32]
    let Ω_poly : SymState := SymState.empty.setLocal 0 (.live (.sym 0 polyTy))
    let polyTrace : List ReorgStep := [.expandSymTuple (.symHole (.localHole 0 .hole))]
    let noPipe : AbsId → SymTy → Option PendingSplitPlan := fun _ _ => none
    let tv : RegionVar → List TypeVarId := fun _ => [0]
    let tauBorrow : SymTy := .tuple [.ref rr2 rU32 .Mut, .ref rr2 rU64 .Mut]
    let gsBorrow : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => rr0, tySubst := fun _ => tauBorrow }
    let Ω_borrow := substGSymState gsBorrow 0 tv Ω_poly
    let gsPlain : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => rr0, tySubst := fun _ => rU64 }
    let Ω_plain := substGSymState gsPlain 0 tv Ω_poly
    (match substGReorgTrace? reorgTestCrate [] gsBorrow 0 tv noPipe Ω_borrow polyTrace (some Ω_poly) with
     | some trace' =>
       trace' = [.expandSymBTuple (.symHole (.localHole 0 .hole))] ∧
       match runReorgTrace? reorgTestCrate [] Ω_borrow trace' with
       | some Ω_end => Ω_end.getLocal? 0 = some (.live (.tuple [.symB 1 tauBorrow, .sym 2 rU32]))
       | none => False
     | none => False) ∧
    (match substGReorgTrace? reorgTestCrate [] gsPlain 0 tv noPipe Ω_plain polyTrace (some Ω_poly) with
     | some trace' =>
       trace' = [.expandSymTuple (.symHole (.localHole 0 .hole))] ∧
       match runReorgTrace? reorgTestCrate [] Ω_plain trace' with
       | some Ω_end => Ω_end.getLocal? 0 = some (.live (.tuple [.sym 1 rU64, .sym 2 rU32]))
       | none => False
     | none => False) := by cbv

/-- Canary 2 (Stage 3b-1 `&'2 u32` Shared-Borrow Lift):
    `swap<'0, T>(x: &'0 mut T, y: &'0 mut T)` ending `&'0 mut T` at `T = &'2 u32`:
    - 2a: concrete `.borrowShr 7 rU32` transfers linearly into `pipe_{'2}` via `splitPendingMutBorrow`;
    - 2b: symbolic `.symB 1 (&'2 u32)` deposits `.projBorrows 1 (&'2 u32) [r2]` into `pipe_{'2}`. -/
private example :
    let tauShr : SymTy := .ref rr2 rU32 .Shared
    let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => rr0, tySubst := fun _ => tauShr }
    let tv : RegionVar → List TypeVarId := fun _ => [0]
    let pipePlan : AbsId → SymTy → Option PendingSplitPlan := fun aid _ => if aid == 10 then some (.single 11 [rr2]) else none
    let polyTrace : List ReorgStep := [.endMutLoan (.absHole 10 0 .hole) (.localHole 1 .hole), .endAbsFlat 10]
    let Ω_2a : SymState :=
      ((((SymState.empty.setLocal 0 (.live (.loanShr 7 (.int (.Unsigned .U32) 42))))
        |>.setLocal 1 (.live (.borrowMut 5 (.borrowShr 7 rU32))))
        |>.pushAbs { id := 10, regions := [rr0, rr2], parents := [], entries := [.loanMut 5 tauShr], canEnd := true })
        |>.pushAbs { id := 11, regions := [rr2], parents := [10], entries := [], canEnd := true })
    let Ω_poly2b : SymState :=
      ((SymState.empty.setLocal 1 (.live (.borrowMut 5 (.sym 1 (.typeVar 0)))))
        |>.pushAbs { id := 10, regions := [rr0], parents := [], entries := [.loanMut 5 (.typeVar 0)], canEnd := true })
    let Ω_2b := (substGSymState gs 0 tv Ω_poly2b).pushAbs { id := 11, regions := [rr2], parents := [10], entries := [], canEnd := true }
    (match substGReorgTrace? reorgTestCrate [] gs 0 tv pipePlan Ω_2a polyTrace with
     | some trace' =>
       trace' = [.splitPendingMutBorrow (.absHole 10 0 .hole) (.localHole 1 .hole) 11 [rr2], .endAbsDag 10] ∧
       match runReorgTrace? reorgTestCrate [] Ω_2a trace' with
       | some Ω_end => Ω_end.findAbs? 10 = none ∧
         match Ω_end.findAbs? 11 with | some A_pipe => A_pipe.parents = [] ∧ A_pipe.entries = [.borrowShr 7 rU32] | none => False
       | none => False
     | none => False) ∧
    (match substGReorgTrace? reorgTestCrate [] gs 0 tv pipePlan Ω_2b polyTrace (some Ω_poly2b) with
     | some trace' =>
       trace' = [.splitPendingMutBorrow (.absHole 10 0 .hole) (.localHole 1 .hole) 11 [rr2], .endAbsDag 10] ∧
       match runReorgTrace? reorgTestCrate [] Ω_2b trace' with
       | some Ω_end => Ω_end.findAbs? 10 = none ∧
         match Ω_end.findAbs? 11 with | some A_pipe => A_pipe.parents = [] ∧ A_pipe.entries = [.projBorrows 1 tauShr [rr2]] | none => False
       | none => False
     | none => False) := by cbv

/-- Canary 3: Nested `&'0 T` `expandSymRefShr` at `T = &'2 u32` (`&'0 (&'2 u32)`) rewrites
    `.projLoans` via `expandSymRefShrInEntries`, and `substGReorgTrace?` matches `runReorgTrace?`. -/
private example :
    let shrT : SymTy := .ref rr0 (.typeVar 0) .Shared
    let tauShr : SymTy := .ref rr2 rU32 .Shared
    let gs : GenSubst := { numRegions := 1, numTypes := 1, regSubst := fun _ => rr0, tySubst := fun _ => tauShr }
    let tv : RegionVar → List TypeVarId := fun _ => [0]
    let noPipe : AbsId → SymTy → Option PendingSplitPlan := fun _ _ => none
    let Ω_poly : SymState :=
      (((SymState.empty.setLocal 0 (.live (.symB 20 shrT)))
        |>.pushAbs { id := 1, regions := [rr0], parents := [], entries := [.projLoans 20 shrT [rr0]], canEnd := false })
        |>.pushAbs { id := 2, regions := [rr2], parents := [], entries := [.projLoans 20 shrT [rr0]], canEnd := false })
    let Ω_inst := substGSymState gs 0 tv Ω_poly
    let polyTrace : List ReorgStep := [.expandSymRefShr (.symHole (.localHole 0 .hole))]
    (match substGReorgTrace? reorgTestCrate [] gs 0 tv noPipe Ω_inst polyTrace (some Ω_poly) with
     | some trace' =>
       match runReorgTrace? reorgTestCrate [] Ω_inst trace' with
       | some Ω_end => match Ω_end.findAbs? 2 with
         | some A₂ => A₂.entries == [.projLoans 20 (.ref rr0 tauShr .Shared) [rr0], .projLoans 21 tauShr [rr2]]
         | none => false
       | none => false
     | none => false) = true := by cbv

end ReorgFanoutCanaries

end ComputableLowerer

end Gen

end Aeneas.Sym
