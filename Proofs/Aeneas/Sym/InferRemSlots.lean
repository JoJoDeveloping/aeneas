import Proofs.Aeneas.Sym.Syntax

/-!
# Signature-Only Residual Borrow Slot Inference (`Aeneas.Sym.InferRemSlots`)

Ports `[AU-1]` signature-only inference of residual borrow slots (`remSlotTys` for nested inner
`pipe_ρ → main_ρ` edges and `remEdgeSlotTys` for sibling `outlives` edges `'long : 'short`)
directly over `MiniRust.LLBC.FunDecl` and `Aeneas.Sym.SymTy`:

1. **Signature Lowering & Slot Extraction (`SymFunSig`, `collectInMutSlots`, `collectOutMutSlots`)**:
   Lowers `MiniRust.LLBC.FunDecl` signatures via `SymTy.ofLLBCTy?`, normalizes top-level
   signature region variables (`bound 0 id ↦ free id`), filters `'static` / `.erased`
   regions (explicitly out-of-scope for function region abstractions), and extracts
   region-indexed flat and nested mutable borrow slots.
2. **Whole-Slot-First Multiset Subtraction (`subtractSlotTys`, `inferRemSlotTys`)**:
   Attempts exact whole-slot multiset subtraction (`eraseOneExact?`, `eraseAllExact?`) first
   (preserving unsplit tuple slots for generic `T = (&'a mut U, &'a mut V)` lowering),
   falling back to `flattenTupleLeaves` only for sub-tuple reborrows.
3. **Kahn Topological Peeling & Immediate-Hop Selection (`inferRemEdgeSlotTys`)**:
   Peels in-degree-0 regions over `outlivesChildrenFor`, tracks reflexive transitive reachability
   (`outlReachableBfs`) to active mutable sinks, selects unique `immediateActiveShorts` on
   transitively closed Charon `regionsOutlive` chains (e.g. `[('0:'1), ('1:'2), ('0:'2)]`),
   and emits explicit empty overrides `((r_short, r_long), [])` whenever needed to prevent
   `remEdgeSlotTysFor` fallback from duplicating `remSlotTys`.
4. **Bundle & Structural Theorems (`InferredSigSlots`, `inferSigSlots?`)**:
   Packages `(sig, remSlotTys, remEdgeSlotTys, outlivesDagOrder, isDag)` with lookup helpers
   and machine-checked `Nodup`, topological edge-order, and DAG-rank acyclicity lemmas.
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

/-! ## Section 1: `SymFunSig`, Region Normalization, & Slot-Type Erasure -/

namespace RegionVar

/-- Normalize top-level signature regions (`bound 0 id ↦ free id`) so functions parsed with or
    without `--unbind-item-vars` share one canonical `RegionVar` representation. -/
def normalizeSig : RegionVar → RegionVar
  | .bound 0 id => .free id
  | r => r

@[simp] theorem normalizeSig_free (id : Nat) : normalizeSig (.free id) = .free id := rfl
@[simp] theorem normalizeSig_bound_zero (id : Nat) : normalizeSig (.bound 0 id) = .free id := rfl
@[simp] theorem normalizeSig_body (id : Nat) : normalizeSig (.body id) = .body id := rfl
@[simp] theorem normalizeSig_erased : normalizeSig .erased = .erased := rfl

end RegionVar

mutual
  /-- Erase all region annotations inside a `SymTraitRef` to `.erased` and normalize embedded
      types to canonical slot types. -/
  def SymTraitRef.eraseSlotRegions : SymTraitRef → SymTraitRef
    | .clause cid => .clause cid
    | .parentClause b cid => .parentClause b.eraseSlotRegions cid
    | .itemClause b aid cid => .itemClause b.eraseSlotRegions aid cid
    | .traitImpl id rs ts cs trs =>
      .traitImpl id (rs.map fun _ => .erased)
        (ts.attach.map fun ⟨t, ht⟩ =>
          have : sizeOf t < sizeOf ts := list_mem_sizeOf_lt ht
          t.eraseSlotTy) cs
        (trs.attach.map fun ⟨r, hr⟩ =>
          have : sizeOf r < sizeOf trs := list_mem_sizeOf_lt hr
          r.eraseSlotRegions)
    | .builtinOrAuto tid assocTys =>
      .builtinOrAuto tid (assocTys.attach.map fun ⟨⟨aid, t⟩, ht⟩ =>
        have h1 : sizeOf (aid, t) < sizeOf assocTys := list_mem_sizeOf_lt ht
        have h2 : sizeOf t < sizeOf (aid, t) := by simp_wf; omega
        have : sizeOf t < sizeOf assocTys := Nat.lt_trans h2 h1
        (aid, t.eraseSlotTy))
    | .selfId => .selfId
  termination_by tr => sizeOf tr
  decreasing_by
    all_goals simp_wf
    all_goals try omega

  /-- Erase references (`.ref _ inner _ ↦ inner.eraseSlotTy`) and region arguments to `.erased`,
      producing the canonical slot-type key used for multiset comparison. -/
  def SymTy.eraseSlotTy : SymTy → SymTy
    | .scalar s => .scalar s
    | .tuple elems =>
      .tuple (elems.attach.map fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he
        e.eraseSlotTy)
    | .array elem len => .array elem.eraseSlotTy len
    | .slice elem => .slice elem.eraseSlotTy
    | .adt id rs ts cs trs =>
      .adt id (rs.map fun _ => .erased)
        (ts.attach.map fun ⟨e, he⟩ =>
          have : sizeOf e < sizeOf ts := list_mem_sizeOf_lt he
          e.eraseSlotTy) cs
        (trs.attach.map fun ⟨r, hr⟩ =>
          have : sizeOf r < sizeOf trs := list_mem_sizeOf_lt hr
          r.eraseSlotRegions)
    | .box inner => .box inner.eraseSlotTy
    | .ref _ inner _ => inner.eraseSlotTy
    | .rawPtr inner kind => .rawPtr inner.eraseSlotTy kind
    | .pattern base pat => .pattern base.eraseSlotTy pat
    | .fnDef fp rs => .fnDef fp (rs.map fun _ => .erased)
    | .fnPtr inputs output =>
      .fnPtr (inputs.attach.map fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf inputs := list_mem_sizeOf_lt he
        e.eraseSlotTy) output.eraseSlotTy
    | .typeVar vid => .typeVar vid
    | .traitType tr aid => .traitType tr.eraseSlotRegions aid
    | .never => .never
  termination_by t => sizeOf t
  decreasing_by
    all_goals simp_wf
    all_goals try omega
end

@[simp] theorem SymTy.eraseSlotTy_scalar (s : ScalarTy) :
    (SymTy.scalar s).eraseSlotTy = .scalar s := by simp [SymTy.eraseSlotTy]
@[simp] theorem SymTy.eraseSlotTy_ref (ρ : RegionVar) (inner : SymTy) (k : RefKind) :
    (SymTy.ref ρ inner k).eraseSlotTy = inner.eraseSlotTy := by simp [SymTy.eraseSlotTy]
@[simp] theorem SymTy.eraseSlotTy_box (inner : SymTy) :
    (SymTy.box inner).eraseSlotTy = .box inner.eraseSlotTy := by simp [SymTy.eraseSlotTy]
@[simp] theorem SymTy.eraseSlotTy_never :
    SymTy.never.eraseSlotTy = .never := by simp [SymTy.eraseSlotTy]

/-- Region-annotated symbolic function signature extracted from `MiniRust.LLBC.FunDecl`. -/
structure SymFunSig where
  regions  : List RegionVar
  inputs   : List SymTy
  output   : SymTy
  outlives : List (RegionVar × RegionVar) := []
  deriving DecidableEq, Repr, Inhabited

namespace SymFunSig

/-- Lower a `MiniRust.LLBC.FunDecl` signature into `SymFunSig`, normalizing top-level signature
    regions and dropping `'static` / `.erased` outlives endpoints (out-of-scope for function
    region abstractions). -/
def ofFunDecl? (krate : MiniRust.LLBC.Reg.Crate) (aliasFuel : Nat)
    (fd : MiniRust.LLBC.Reg.FunDecl) : Option SymFunSig := do
  let ins ← SymTy.ofLLBCTyList? krate aliasFuel fd.signature.inputs
  let out ← SymTy.ofLLBCTy? krate aliasFuel fd.signature.output
  let norm := SymTy.substRegion RegionVar.normalizeSig
  let regions := (List.range fd.generics.numRegions).map RegionVar.free
  let outlives := fd.generics.regionsOutlive.filterMap fun (rl, rs) =>
    let rl' := (RegionVar.ofLLBCRegion rl).normalizeSig
    let rs' := (RegionVar.ofLLBCRegion rs).normalizeSig
    if rl' != .erased && rs' != .erased then some (rl', rs') else none
  return { regions, inputs := ins.map norm, output := norm out, outlives }

/-- Deduplicated non-erased (non-`'static`) declared regions of `sig`. -/
def activeRegions (sig : SymFunSig) : List RegionVar :=
  sig.regions.eraseDups.filter (· != .erased)

end SymFunSig

/-! ## Section 2: `SymTy` Shape Predicates, Give-Back Types, & Slot Extraction -/

mutual
  /-- Whether a `SymTraitRef` satisfies Stage-1a `flatMut` (no nested borrows). -/
  def SymTraitRef.flatMut : SymTraitRef → Bool
    | .clause _ | .selfId => true
    | .parentClause b _ | .itemClause b _ _ => b.flatMut
    | .traitImpl id rs ts cs trs =>
      (ts.attach.all fun ⟨t, ht⟩ =>
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        t.flatMut) &&
      (trs.attach.all fun ⟨r, hr⟩ =>
        have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        r.flatMut)
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.all fun ⟨⟨_, t⟩, ht⟩ =>
        have : sizeOf t < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        t.flatMut
  termination_by tr => sizeOf tr

  /-- Whether a `SymTy` satisfies Stage-1a `flatMut` (pointees of `&mut` contain no borrows). -/
  def SymTy.flatMut : SymTy → Bool
    | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never => true
    | .tuple elems =>
      elems.attach.all fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        e.flatMut
    | .array elem _ | .slice elem | .box elem | .pattern elem _ => elem.flatMut
    | .ref _ inner .Shared => inner.flatMut
    | .ref _ inner .Mut => !inner.hasBorrows
    | .adt id rs ts cs trs =>
      (ts.attach.all fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        e.flatMut) &&
      (trs.attach.all fun ⟨r, hr⟩ =>
        have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        r.flatMut)
    | .traitType tr _ => tr.flatMut
  termination_by t => sizeOf t
end

/-- Nested-borrow shape predicate on `SymTy`: permits arbitrary `&mut` nesting depth while
    keeping shared-reference pointees and ADT arguments `flatMut`. -/
def SymTy.nestedMutShapeOk : SymTy → Bool
  | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never => true
  | .tuple elems =>
    elems.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      e.nestedMutShapeOk
  | .array elem _ | .slice elem | .box elem | .pattern elem _ => elem.nestedMutShapeOk
  | .ref _ inner .Shared => inner.flatMut
  | .ref _ inner .Mut => inner.nestedMutShapeOk
  | .adt id rs ts cs trs =>
    (ts.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      e.flatMut) &&
    (trs.attach.all fun ⟨r, hr⟩ =>
      have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
      r.flatMut)
  | .traitType tr _ => tr.flatMut
termination_by t => sizeOf t

mutual
  theorem SymTraitRef.hasBorrows_false_imp_flatMut (tr : SymTraitRef)
      (h : tr.hasBorrows = false) : tr.flatMut = true := by
    cases htr : tr with
    | clause _ | selfId => simp [SymTraitRef.flatMut]
    | parentClause b cid =>
      subst htr
      simpa [SymTraitRef.flatMut] using
        SymTraitRef.hasBorrows_false_imp_flatMut b (by simpa [SymTraitRef.hasBorrows] using h)
    | itemClause b aid cid =>
      subst htr
      simpa [SymTraitRef.flatMut] using
        SymTraitRef.hasBorrows_false_imp_flatMut b (by simpa [SymTraitRef.hasBorrows] using h)
    | traitImpl id rs ts cs trs =>
      subst htr
      simp only [SymTraitRef.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false',
        List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTraitRef.flatMut, Bool.and_eq_true, List.all_eq_true, List.mem_attach,
        true_implies]
      refine ⟨fun ⟨t, ht⟩ => ?_, fun ⟨r, hr⟩ => ?_⟩
      · have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        exact SymTy.hasBorrows_false_imp_flatMut t (h.1.2 ⟨t, ht⟩)
      · have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        exact SymTraitRef.hasBorrows_false_imp_flatMut r (h.2 ⟨r, hr⟩)
    | builtinOrAuto tid assocTys =>
      subst htr
      simp only [SymTraitRef.hasBorrows, List.any_eq_false, List.mem_attach, true_implies,
        Bool.not_eq_true] at h
      simp only [SymTraitRef.flatMut, List.all_eq_true, List.mem_attach, true_implies]
      intro ⟨⟨aid, t⟩, ht⟩
      have : sizeOf t < sizeOf (SymTraitRef.builtinOrAuto tid assocTys) :=
        SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      exact SymTy.hasBorrows_false_imp_flatMut t (h ⟨⟨aid, t⟩, ht⟩)
  termination_by sizeOf tr

  theorem SymTy.hasBorrows_false_imp_flatMut (t : SymTy)
      (h : t.hasBorrows = false) : t.flatMut = true := by
    cases ht : t with
    | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never =>
      simp [SymTy.flatMut]
    | tuple elems =>
      subst ht
      simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies,
        Bool.not_eq_true] at h
      simp only [SymTy.flatMut, List.all_eq_true, List.mem_attach, true_implies]
      intro ⟨e, he⟩
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      exact SymTy.hasBorrows_false_imp_flatMut e (h ⟨e, he⟩)
    | array e _ =>
      subst ht
      simpa [SymTy.flatMut] using
        SymTy.hasBorrows_false_imp_flatMut e (by simpa [SymTy.hasBorrows] using h)
    | slice e =>
      subst ht
      simpa [SymTy.flatMut] using
        SymTy.hasBorrows_false_imp_flatMut e (by simpa [SymTy.hasBorrows] using h)
    | box e =>
      subst ht
      simpa [SymTy.flatMut] using
        SymTy.hasBorrows_false_imp_flatMut e (by simpa [SymTy.hasBorrows] using h)
    | pattern e _ =>
      subst ht
      simpa [SymTy.flatMut] using
        SymTy.hasBorrows_false_imp_flatMut e (by simpa [SymTy.hasBorrows] using h)
    | ref _ _ kind =>
      subst ht
      cases kind <;> simp [SymTy.hasBorrows] at h
    | adt id rs ts cs trs =>
      subst ht
      simp only [SymTy.hasBorrows, Bool.or_eq_false_iff, Bool.not_eq_false',
        List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true] at h
      simp only [SymTy.flatMut, Bool.and_eq_true, List.all_eq_true, List.mem_attach, true_implies]
      refine ⟨fun ⟨e, he⟩ => ?_, fun ⟨r, hr⟩ => ?_⟩
      · have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        exact SymTy.hasBorrows_false_imp_flatMut e (h.1.2 ⟨e, he⟩)
      · have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        exact SymTraitRef.hasBorrows_false_imp_flatMut r (h.2 ⟨r, hr⟩)
    | traitType tr _ =>
      subst ht
      simpa [SymTy.flatMut] using
        SymTraitRef.hasBorrows_false_imp_flatMut tr (by simpa [SymTy.hasBorrows] using h)
  termination_by sizeOf t
end

theorem SymTy.hasBorrows_false_imp_nestedMutShapeOk (t : SymTy)
    (h : t.hasBorrows = false) : t.nestedMutShapeOk = true := by
  cases ht : t with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never =>
    simp [SymTy.nestedMutShapeOk]
  | tuple elems =>
    subst ht
    simp only [SymTy.hasBorrows, List.any_eq_false, List.mem_attach, true_implies,
      Bool.not_eq_true] at h
    simp only [SymTy.nestedMutShapeOk, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨e, he⟩
    have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact SymTy.hasBorrows_false_imp_nestedMutShapeOk e (h ⟨e, he⟩)
  | array e _ =>
    subst ht
    simpa [SymTy.nestedMutShapeOk] using
      SymTy.hasBorrows_false_imp_nestedMutShapeOk e (by simpa [SymTy.hasBorrows] using h)
  | slice e =>
    subst ht
    simpa [SymTy.nestedMutShapeOk] using
      SymTy.hasBorrows_false_imp_nestedMutShapeOk e (by simpa [SymTy.hasBorrows] using h)
  | box e =>
    subst ht
    simpa [SymTy.nestedMutShapeOk] using
      SymTy.hasBorrows_false_imp_nestedMutShapeOk e (by simpa [SymTy.hasBorrows] using h)
  | pattern e _ =>
    subst ht
    simpa [SymTy.nestedMutShapeOk] using
      SymTy.hasBorrows_false_imp_nestedMutShapeOk e (by simpa [SymTy.hasBorrows] using h)
  | ref _ _ kind =>
    subst ht
    cases kind <;> simp [SymTy.hasBorrows] at h
  | adt id rs ts cs trs =>
    subst ht
    have hfm := SymTy.hasBorrows_false_imp_flatMut (.adt id rs ts cs trs) h
    simpa [SymTy.nestedMutShapeOk, SymTy.flatMut] using hfm
  | traitType tr _ =>
    subst ht
    simpa [SymTy.nestedMutShapeOk] using
      SymTraitRef.hasBorrows_false_imp_flatMut tr (by simpa [SymTy.hasBorrows] using h)
termination_by sizeOf t

theorem SymTy.flatMut_imp_nestedMutShapeOk (t : SymTy)
    (h : t.flatMut = true) : t.nestedMutShapeOk = true := by
  cases ht : t with
  | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never =>
    simp [SymTy.nestedMutShapeOk]
  | tuple elems =>
    subst ht
    simp only [SymTy.flatMut, List.all_eq_true, List.mem_attach, true_implies] at h
    simp only [SymTy.nestedMutShapeOk, List.all_eq_true, List.mem_attach, true_implies]
    intro ⟨e, he⟩
    have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    exact SymTy.flatMut_imp_nestedMutShapeOk e (h ⟨e, he⟩)
  | array e _ =>
    subst ht
    simpa [SymTy.nestedMutShapeOk] using
      SymTy.flatMut_imp_nestedMutShapeOk e (by simpa [SymTy.flatMut] using h)
  | slice e =>
    subst ht
    simpa [SymTy.nestedMutShapeOk] using
      SymTy.flatMut_imp_nestedMutShapeOk e (by simpa [SymTy.flatMut] using h)
  | box e =>
    subst ht
    simpa [SymTy.nestedMutShapeOk] using
      SymTy.flatMut_imp_nestedMutShapeOk e (by simpa [SymTy.flatMut] using h)
  | pattern e _ =>
    subst ht
    simpa [SymTy.nestedMutShapeOk] using
      SymTy.flatMut_imp_nestedMutShapeOk e (by simpa [SymTy.flatMut] using h)
  | ref _ inner kind =>
    subst ht
    cases kind with
    | Shared => simpa [SymTy.flatMut, SymTy.nestedMutShapeOk] using h
    | Mut =>
      simp only [SymTy.flatMut, Bool.not_eq_true'] at h
      simpa [SymTy.nestedMutShapeOk] using SymTy.hasBorrows_false_imp_nestedMutShapeOk inner h
  | adt _ _ _ _ _ | traitType _ _ =>
    subst ht
    simpa [SymTy.flatMut, SymTy.nestedMutShapeOk] using h
termination_by sizeOf t

/-- Combine projected component slot types for tuple/product give-back. -/
def combineTupleBackTys : List SymTy → Option SymTy
  | [] => none
  | [t] => some t
  | ts => some (.tuple ts)

/-- Compute the optional canonical give-back slot type for `t : SymTy` projected onto `R`. -/
def SymTy.giveBackSlotTy? (R : List RegionVar) : SymTy → Option SymTy
  | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never | .traitType _ _ => none
  | .ref _ _ .Shared => none
  | .ref ρ inner .Mut =>
    if R.contains ρ then some inner.eraseSlotTy else inner.giveBackSlotTy? R
  | .box inner | .pattern inner _ => inner.giveBackSlotTy? R
  | .array elem len => (elem.giveBackSlotTy? R).map (fun t => .array t len)
  | .slice elem => (elem.giveBackSlotTy? R).map .slice
  | .tuple elems =>
    combineTupleBackTys (elems.attach.filterMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf elems := list_mem_sizeOf_lt he
      e.giveBackSlotTy? R)
  | .adt id rs ts cs trs =>
    let ts' := ts.attach.filterMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf ts := list_mem_sizeOf_lt he
      e.giveBackSlotTy? R
    if rs.any (R.contains ·) || !ts'.isEmpty then
      some (.adt id (rs.map fun _ => .erased)
        (ts.attach.map fun ⟨e, _⟩ => e.eraseSlotTy)
        cs
        (trs.attach.map fun ⟨r, _⟩ => r.eraseSlotRegions))
    else
      none
termination_by t => sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals try omega

/-- Collect distinct non-erased outer region variables `ρ'` (`ρ' ≠ ρ`) wrapping inner region
    `ρ` inside any `&^ρ' mut τ_in` where `τ_in.hasBorrows ∧ τ_in.nestedMutShapeOk ∧ τ_in.containsRegion ρ`. -/
def SymTy.collectNestedOuterRegions (ρ : RegionVar) : SymTy → List RegionVar
  | .tuple elems =>
    (elems.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      e.collectNestedOuterRegions ρ).eraseDups
  | .box inner | .pattern inner _ | .ref _ inner .Shared => inner.collectNestedOuterRegions ρ
  | .ref ρ' inner .Mut =>
    let rest := inner.collectNestedOuterRegions ρ
    if ρ' != .erased && ρ' != ρ && inner.hasBorrows && inner.nestedMutShapeOk &&
        inner.containsRegion ρ then
      (ρ' :: rest).eraseDups
    else
      rest
  | _ => []
termination_by t => sizeOf t

/-- Distinct outer regions wrapping inner region `ρ` across `sig.inputs` and `sig.output`. -/
def SymFunSig.outerRegionsOfInner (sig : SymFunSig) (ρ : RegionVar) : List RegionVar :=
  let fromInputs := sig.inputs.flatMap (SymTy.collectNestedOuterRegions ρ)
  (fromInputs ++ sig.output.collectNestedOuterRegions ρ).eraseDups

/-- Whether `ρ` occurs inside an outer `&^ρ' mut τ_in` (`τ_in.nestedMutShapeOk`) in `sig`. -/
def SymFunSig.isNestedInnerRegion (sig : SymFunSig) (ρ : RegionVar) : Bool :=
  ρ != .erased && !(sig.outerRegionsOfInner ρ).isEmpty

/-- All active declared regions of `sig` occurring as nested inner regions. -/
def SymFunSig.nestedInnerRegions (sig : SymFunSig) : List RegionVar :=
  sig.activeRegions.filter sig.isNestedInnerRegion

/-- Flat/moveable direct mutable borrow pointee slot types at non-erased region `r`
    (excluding nested `&^r mut τ_in` layers whose inner borrows live in `pipe`). -/
def SymTy.flatDirectMutSlotsAt (r : RegionVar) : SymTy → List SymTy
  | .tuple elems =>
    elems.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      e.flatDirectMutSlotsAt r
  | .box inner | .pattern inner _ => inner.flatDirectMutSlotsAt r
  | .ref ρ' inner .Mut =>
    if r != .erased && ρ' == r && !(inner.hasBorrows && inner.nestedMutShapeOk) then
      [inner.eraseSlotTy]
    else []
  | _ => []
termination_by t => sizeOf t

/-- Nested inner give-back slot types targeting non-erased inner region `ρ` from enclosing
    `&^ρ' mut τ_in` wrappers (`ρ' ≠ .erased`, `ρ' ≠ ρ`). -/
def SymTy.nestedMutInnerSlotsAt (ρ : RegionVar) : SymTy → List SymTy
  | .tuple elems =>
    elems.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      e.nestedMutInnerSlotsAt ρ
  | .box inner | .pattern inner _ => inner.nestedMutInnerSlotsAt ρ
  | .ref ρ' inner .Mut =>
    if ρ != .erased && ρ' != .erased && ρ' != ρ && inner.hasBorrows && inner.nestedMutShapeOk &&
        inner.containsRegion ρ then
      (inner.giveBackSlotTy? [ρ]).toList
    else []
  | _ => []
termination_by t => sizeOf t

/-- Region-indexed input flat mutable borrow slots `(r, slots)` extracted from `sig.inputs`. -/
def collectInMutSlots (sig : SymFunSig) : List (RegionVar × List SymTy) :=
  sig.activeRegions.map fun r => (r, sig.inputs.flatMap (SymTy.flatDirectMutSlotsAt r))

/-- Region-indexed output flat mutable borrow slots `(r, slots)` extracted from `sig.output`. -/
def collectOutMutSlots (sig : SymFunSig) : List (RegionVar × List SymTy) :=
  sig.activeRegions.map fun r => (r, sig.output.flatDirectMutSlotsAt r)

/-- Region-indexed input nested inner mutable borrow slots `(r, slots)` extracted from `sig.inputs`. -/
def collectInNestedMutSlots (sig : SymFunSig) : List (RegionVar × List SymTy) :=
  sig.nestedInnerRegions.map fun r => (r, sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt r))

/-- Region-indexed output nested inner mutable borrow slots `(r, slots)` extracted from `sig.output`. -/
def collectOutNestedMutSlots (sig : SymFunSig) : List (RegionVar × List SymTy) :=
  sig.nestedInnerRegions.map fun r => (r, sig.output.nestedMutInnerSlotsAt r)

/-- Look up the slot list for region `r` in a region-indexed slot table. -/
def lookupSlotTys (r : RegionVar) (tbl : List (RegionVar × List SymTy)) : List SymTy :=
  match tbl.find? (fun p => p.1 == r) with
  | some (_, tys) => tys
  | none => []

private theorem nodup_append_local {α : Type _} :
    ∀ {xs ys : List α}, xs.Nodup → ys.Nodup → (∀ a ∈ xs, a ∉ ys) → (xs ++ ys).Nodup
  | [], _, _, hy, _ => hy
  | x :: xs, ys, hx, hy, hdisj => by
    rw [List.nodup_cons] at hx
    rw [List.cons_append, List.nodup_cons]
    exact ⟨fun hm => (List.mem_append.mp hm).elim hx.1 (hdisj x List.mem_cons_self),
      nodup_append_local hx.2 hy (fun a ha => hdisj a (List.mem_cons_of_mem _ ha))⟩

private theorem nodup_reverse_local {α : Type _} : ∀ {xs : List α}, xs.Nodup → xs.reverse.Nodup
  | [], _ => .nil
  | x :: xs, h => by
    rw [List.nodup_cons] at h
    rw [List.reverse_cons]
    exact nodup_append_local (nodup_reverse_local h.2) (List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩)
      (fun a ha hax => h.1 (by simp only [List.mem_singleton] at hax; subst hax; simpa using ha))

private theorem nodup_eraseDupsBy_loop_local {α : Type _} [BEq α] (r : α → α → Bool) [LawfulBEq α]
    (h_eq : ∀ x y, r x y = (x == y)) (xs acc : List α) (hacc : acc.Nodup) :
    (List.eraseDupsBy.loop r xs acc).Nodup := by
  induction xs generalizing acc with
  | nil =>
    dsimp only [List.eraseDupsBy.loop]
    exact nodup_reverse_local hacc
  | cons x xs ih =>
    simp only [List.eraseDupsBy.loop]
    split
    · exact ih acc hacc
    · rename_i hnot
      refine ih (x :: acc) (List.nodup_cons.mpr ⟨fun hmem => ?_, hacc⟩)
      have htrue : (acc.any fun y => r x y) = true :=
        List.any_eq_true.mpr ⟨x, hmem, by rw [h_eq]; exact beq_self_eq_true x⟩
      rw [htrue] at hnot
      exact Bool.noConfusion hnot

theorem nodup_eraseDups_local {α : Type _} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup :=
  nodup_eraseDupsBy_loop_local (· == ·) (fun _ _ => rfl) xs [] .nil

theorem SymFunSig.activeRegions_nodup (sig : SymFunSig) : sig.activeRegions.Nodup :=
  (nodup_eraseDups_local sig.regions).filter _

theorem SymFunSig.activeRegions_no_erased (sig : SymFunSig) :
    .erased ∉ sig.activeRegions := by
  intro hm
  have h := (List.mem_filter.mp hm).2
  simp at h

theorem SymFunSig.outerRegionsOfInner_nodup (sig : SymFunSig) (ρ : RegionVar) :
    (sig.outerRegionsOfInner ρ).Nodup :=
  nodup_eraseDups_local _

theorem SymFunSig.nestedInnerRegions_nodup (sig : SymFunSig) :
    sig.nestedInnerRegions.Nodup :=
  sig.activeRegions_nodup.filter _

theorem SymFunSig.nestedInnerRegions_subset (sig : SymFunSig) :
    ∀ ρ ∈ sig.nestedInnerRegions, ρ ∈ sig.activeRegions := fun _ h =>
  (List.mem_filter.mp h).1

/-! ## Section 3: Whole-Slot-First Multiset Subtraction & `inferRemSlotTys` -/

/-- Remove the first exact occurrence of `d` from a slot list, returning `none` if absent. -/
def eraseOneExact? (d : SymTy) : List SymTy → Option (List SymTy)
  | [] => none
  | x :: xs => if x == d then some xs else (eraseOneExact? d xs).map (x :: ·)

/-- Remove every `d ∈ retSlots` left-to-right from `paramSlots` by exact whole-slot match. -/
def eraseAllExact? (paramSlots : List SymTy) : List SymTy → Option (List SymTy)
  | [] => some paramSlots
  | d :: ds => (eraseOneExact? d paramSlots).bind (fun rest => eraseAllExact? rest ds)

/-- Decompose `.tuple` nodes into leaf slot types while keeping `.adt` and all other types atomic. -/
def flattenTupleLeaves : SymTy → List SymTy
  | .tuple elems =>
    elems.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      flattenTupleLeaves e
  | t => [t]
termination_by t => sizeOf t

private def eraseOneFirst (d : SymTy) : List SymTy → List SymTy
  | [] => []
  | x :: xs => if x == d then xs else x :: eraseOneFirst d xs

/-- Whole-slot-first multiset subtraction `paramSlots \ retSlots`, falling back to
    `flattenTupleLeaves` decomposition only when `eraseAllExact? paramSlots retSlots = none`. -/
def subtractSlotTys (paramSlots retSlots : List SymTy) : List SymTy :=
  match eraseAllExact? paramSlots retSlots with
  | some rem => rem
  | none =>
    let paramLeaves := paramSlots.flatMap flattenTupleLeaves
    let retLeaves := retSlots.flatMap flattenTupleLeaves
    retLeaves.foldl (fun acc d => eraseOneFirst d acc) paramLeaves

/-- Infer nested inner `pipe_ρ → main_ρ` residual slot types (`remSlotTys`) purely from `sig`. -/
def inferRemSlotTys (sig : SymFunSig) : List (RegionVar × List SymTy) :=
  sig.nestedInnerRegions.filterMap fun ρ =>
    let paramNest := sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ)
    let retNest := sig.output.nestedMutInnerSlotsAt ρ
    let rem := subtractSlotTys paramNest retNest
    if rem.isEmpty then none else some (ρ, rem)

theorem eraseOneExact?_eq_some_length {d : SymTy} :
    ∀ {xs ys : List SymTy}, eraseOneExact? d xs = some ys → xs.length = ys.length + 1
  | [], _, h => by simp [eraseOneExact?] at h
  | x :: xs, ys, h => by
    simp only [eraseOneExact?] at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp only [Option.map_eq_some_iff] at h
      rcases h with ⟨zs, hzs, rfl⟩
      have ih := eraseOneExact?_eq_some_length hzs
      simp [ih]

theorem eraseAllExact?_eq_some_length :
    ∀ {xs ys zs : List SymTy}, eraseAllExact? xs ys = some zs → xs.length = ys.length + zs.length
  | xs, [], zs, h => by
    simp only [eraseAllExact?, Option.some.injEq] at h
    subst h; simp
  | xs, d :: ds, zs, h => by
    simp only [eraseAllExact?, Option.bind_eq_some_iff] at h
    rcases h with ⟨rest, h1, h2⟩
    have hl1 := eraseOneExact?_eq_some_length h1
    have hl2 := eraseAllExact?_eq_some_length h2
    simp [hl1, hl2]; omega

theorem inferRemSlotTys_keys_nodup (sig : SymFunSig) :
    ((inferRemSlotTys sig).map Prod.fst).Nodup := by
  have hnd := sig.nestedInnerRegions_nodup
  dsimp only [inferRemSlotTys]
  generalize sig.nestedInnerRegions = xs at hnd ⊢
  induction xs with
  | nil => simp
  | cons ρ ρs ih =>
    rw [List.nodup_cons] at hnd
    have iht := ih hnd.2
    simp only [List.filterMap_cons]
    split
    · exact iht
    · rename_i b hb
      simp only [Option.ite_none_left_eq_some, Option.some.injEq] at hb
      rcases hb with ⟨_, rfl⟩
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, iht⟩
      obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
      obtain ⟨ρ', hρ', hif⟩ := List.mem_filterMap.mp hp
      split at hif
      · cases hif
      · simp only [Option.some.injEq] at hif
        subst hif
        exact hnd.1 (hpeq ▸ hρ')

theorem inferRemSlotTys_nonempty (sig : SymFunSig) :
    ∀ p ∈ inferRemSlotTys sig, !p.2.isEmpty = true := by
  intro p hp
  obtain ⟨ρ, _, hif⟩ := List.mem_filterMap.mp hp
  dsimp only at hif
  split at hif
  · cases hif
  · rename_i hne
    simp only [Option.some.injEq] at hif
    subst hif; simp [hne]

/-! ## Section 4: Outlives DAG, Kahn Topological Peeling, & `inferRemEdgeSlotTys` -/

/-- Non-redundant shorter active regions `r_short` waited on by `main_{r_long}` via `sig.outlives`:
    `(r_long, r_short) ∈ sig.outlives`, `r_short ∈ sig.activeRegions`, `r_short ≠ r_long`, and not
    already implied by structural nesting (`r_long ∈ nestedInner ∧ r_short ∈ outerOf r_long`). -/
def outlivesChildrenFor (sig : SymFunSig) (r_long : RegionVar) : List RegionVar :=
  let regs := sig.activeRegions
  let nestedInner := sig.nestedInnerRegions
  let outerOf := sig.outerRegionsOfInner
  (sig.outlives.filterMap fun (rl, rs) =>
    if rl == r_long && regs.contains rs && rs != r_long &&
        !(nestedInner.contains r_long && (outerOf r_long).contains rs) then
      some rs
    else none).eraseDups

theorem outlivesChildrenFor_nodup (sig : SymFunSig) (r_long : RegionVar) :
    (outlivesChildrenFor sig r_long).Nodup := by
  dsimp only [outlivesChildrenFor]
  exact nodup_eraseDups_local _

theorem outlivesChildrenFor_subset (sig : SymFunSig) (r_long : RegionVar) :
    ∀ rs ∈ outlivesChildrenFor sig r_long, rs ∈ sig.activeRegions ∧ rs ≠ r_long := by
  intro rs hrs
  simp only [outlivesChildrenFor, List.mem_eraseDups, List.mem_filterMap] at hrs
  rcases hrs with ⟨⟨rl, rs'⟩, _, hif⟩
  split at hif
  · rename_i hc
    simp only [Option.some.injEq] at hif; subst hif
    simp only [Bool.and_eq_true, bne_iff_ne] at hc
    exact ⟨List.contains_iff_mem.mp hc.1.1.2, hc.1.2⟩
  · cases hif

theorem outlivesChildrenFor_excludes_nested (sig : SymFunSig) (r_long : RegionVar) :
    ∀ rs ∈ outlivesChildrenFor sig r_long,
      !(sig.nestedInnerRegions.contains r_long && (sig.outerRegionsOfInner r_long).contains rs) = true := by
  intro rs hrs
  simp only [outlivesChildrenFor, List.mem_eraseDups, List.mem_filterMap] at hrs
  rcases hrs with ⟨⟨rl, rs'⟩, _, hif⟩
  split at hif
  · rename_i hc
    simp only [Option.some.injEq] at hif; subst hif
    simp only [Bool.and_eq_true] at hc
    exact hc.2
  · cases hif

/-- Frontier- and visited-deduplicated reflexive BFS reachability along `outlChildren`. -/
def outlReachableBfs (outlChildren : RegionVar → List RegionVar) (r_to : RegionVar) :
    Nat → List RegionVar → List RegionVar → Bool
  | 0, frontier, _ => frontier.contains r_to
  | n + 1, frontier, visited =>
    if frontier.contains r_to then true
    else
      let visited' := visited ++ frontier
      let next := (frontier.flatMap outlChildren).eraseDups.filter (!visited'.contains ·)
      if next.isEmpty then false
      else outlReachableBfs outlChildren r_to n next visited'

/-- Reflexive reachability from `r_from` to `r_to` along `outlChildren` within `fuel` hops. -/
def outlReachableAux (outlChildren : RegionVar → List RegionVar) (r_to : RegionVar)
    (fuel : Nat) (r_from : RegionVar) : Bool :=
  outlReachableBfs outlChildren r_to fuel [r_from] []

theorem outlReachableAux_refl (outlChildren : RegionVar → List RegionVar)
    (fuel : Nat) (r : RegionVar) :
    outlReachableAux outlChildren r fuel r = true := by
  cases fuel <;> simp [outlReachableAux, outlReachableBfs]

/-- Immediate active short targets reachable from `r_long`: filters `activeShorts` to nodes
    that can reflexively reach every other `r_s ∈ activeShorts` (uniquely isolating the
    immediate next hop on transitively closed Charon chains while rejecting incomparable forks). -/
def immediateActiveShorts (outlChildren : RegionVar → List RegionVar)
    (reachesLocalMutSink : RegionVar → Bool) (fuel : Nat) (r_long : RegionVar) : List RegionVar :=
  let activeShorts := (outlChildren r_long).filter reachesLocalMutSink
  activeShorts.filter fun r_t =>
    activeShorts.all fun r_s => outlReachableAux outlChildren r_s fuel r_t

private def lookupEdgeSlots (acc : List ((RegionVar × RegionVar) × List SymTy))
    (rs rl : RegionVar) : List SymTy :=
  ((acc.find? (fun p => p.1 == (rs, rl))).map Prod.snd).getD []

private def setEdgeSlots (acc : List ((RegionVar × RegionVar) × List SymTy))
    (rs rl : RegionVar) (slots : List SymTy) : List ((RegionVar × RegionVar) × List SymTy) :=
  if slots.isEmpty then acc else ((rs, rl), slots) :: acc

private def peelOutlOne (outlChildren : RegionVar → List RegionVar)
    (reachesLocalMutSink : RegionVar → Bool) (inputs : List SymTy) (output : SymTy)
    (regs : List RegionVar) (fuel : Nat)
    (acc : List ((RegionVar × RegionVar) × List SymTy)) (r_long : RegionVar) :
    List ((RegionVar × RegionVar) × List SymTy) :=
  match immediateActiveShorts outlChildren reachesLocalMutSink fuel r_long with
  | [r_target] =>
    let ownIn := inputs.flatMap (SymTy.flatDirectMutSlotsAt r_long)
    let relayedIn := regs.flatMap fun r_anc =>
      if (outlChildren r_anc).contains r_long then lookupEdgeSlots acc r_long r_anc else []
    let unretLong := subtractSlotTys (ownIn ++ relayedIn) (output.flatDirectMutSlotsAt r_long)
    setEdgeSlots acc r_target r_long unretLong
  | _ => acc

private def peelOutlEdges (outlChildren : RegionVar → List RegionVar)
    (reachesLocalMutSink : RegionVar → Bool) (inputs : List SymTy) (output : SymTy)
    (regs : List RegionVar) (reachFuel : Nat) :
    Nat → List RegionVar → List ((RegionVar × RegionVar) × List SymTy) →
    List ((RegionVar × RegionVar) × List SymTy)
  | 0, _, acc => acc
  | n + 1, rem, acc =>
    if rem.isEmpty then acc
    else
      let ready := rem.filter fun u => rem.all fun anc => !(outlChildren anc).contains u
      let blocked := rem.filter fun u => rem.any fun anc => (outlChildren anc).contains u
      if ready.isEmpty then acc
      else
        let acc' := ready.foldl
          (peelOutlOne outlChildren reachesLocalMutSink inputs output regs reachFuel) acc
        peelOutlEdges outlChildren reachesLocalMutSink inputs output regs reachFuel n blocked acc'

/-- Infer sibling `outlives` edge residual slot types (`remEdgeSlotTys`) purely from `sig` via
    Kahn in-degree-0 topological peeling. Returns `[]` definitionally when `sig.outlives = []`.
    Keys are `(r_short, r_long)` (matching `remEdgeSlotTysFor r_child r_parent`), and explicit
    empty overrides `((r_short, r_long), [])` are emitted whenever `r_short` has a non-empty
    `remSlotTys` entry so `remEdgeSlotTysFor` fallback can never duplicate slots. -/
def inferRemEdgeSlotTys (sig : SymFunSig) :
    List ((RegionVar × RegionVar) × List SymTy) :=
  if sig.outlives.isEmpty then []
  else
    let regs := sig.activeRegions
    let fuel := regs.length
    let outlChildren := outlivesChildrenFor sig
    let hasLocalMutSink (r : RegionVar) : Bool :=
      !(sig.output.flatDirectMutSlotsAt r).isEmpty ||
      !(sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt r)).isEmpty
    let reachesLocalMutSink (r : RegionVar) : Bool :=
      regs.any fun r' => hasLocalMutSink r' && outlReachableAux outlChildren r' fuel r
    let edgeAcc := peelOutlEdges outlChildren reachesLocalMutSink sig.inputs sig.output regs fuel fuel regs []
    let remSlotsOf := inferRemSlotTys sig
    regs.flatMap fun r_long =>
      (outlChildren r_long).filterMap fun r_short =>
        let slots := lookupEdgeSlots edgeAcc r_short r_long
        if !slots.isEmpty || remSlotsOf.any (fun p => p.1 == r_short) then
          some ((r_short, r_long), slots)
        else
          none

@[simp] theorem inferRemEdgeSlotTys_nil_of_outlives_nil (sig : SymFunSig)
    (h : sig.outlives = []) : inferRemEdgeSlotTys sig = [] := by
  simp [inferRemEdgeSlotTys, h]

theorem inferRemEdgeSlotTys_keys_nodup (sig : SymFunSig) :
    ((inferRemEdgeSlotTys sig).map Prod.fst).Nodup := by
  dsimp only [inferRemEdgeSlotTys]
  split
  · simp
  · have hnd_regs := sig.activeRegions_nodup
    let outlChildren := outlivesChildrenFor sig
    let hasLocalMutSink (r : RegionVar) : Bool :=
      !(sig.output.flatDirectMutSlotsAt r).isEmpty ||
      !(sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt r)).isEmpty
    let reachesLocalMutSink (r : RegionVar) : Bool :=
      sig.activeRegions.any fun r' =>
        hasLocalMutSink r' && outlReachableAux outlChildren r' sig.activeRegions.length r
    let edgeAcc := peelOutlEdges outlChildren reachesLocalMutSink sig.inputs sig.output
      sig.activeRegions sig.activeRegions.length sig.activeRegions.length sig.activeRegions []
    let remSlotsOf := inferRemSlotTys sig
    let perLong : RegionVar → List ((RegionVar × RegionVar) × List SymTy) := fun r_long =>
      (outlChildren r_long).filterMap fun r_short =>
        let slots := lookupEdgeSlots edgeAcc r_short r_long
        if !slots.isEmpty || remSlotsOf.any (fun p => p.1 == r_short) then
          some ((r_short, r_long), slots)
        else
          none
    have hnd_per : ∀ r_long, ((perLong r_long).map Prod.fst).Nodup := by
      intro r_long
      have hnd_c := outlivesChildrenFor_nodup sig r_long
      dsimp only [perLong]
      change (((outlivesChildrenFor sig r_long).filterMap _).map Prod.fst).Nodup
      generalize outlivesChildrenFor sig r_long = cs at hnd_c ⊢
      induction cs with
      | nil => simp
      | cons rs rss ih =>
        rw [List.nodup_cons] at hnd_c
        have iht := ih hnd_c.2
        simp only [List.filterMap_cons]
        split
        · exact iht
        · rename_i b hb
          simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hb
          rcases hb with ⟨_, rfl⟩
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hm => ?_, iht⟩
          obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hm
          obtain ⟨rs', hrs', hif⟩ := List.mem_filterMap.mp hp
          split at hif
          · simp only [Option.some.injEq] at hif; subst hif
            have : rs' = rs := (Prod.ext_iff.mp hpeq).1
            exact hnd_c.1 (this ▸ hrs')
          · cases hif
    have hmain : ∀ rs : List RegionVar, rs.Nodup →
        ((rs.flatMap perLong).map Prod.fst).Nodup := by
      intro rs hrs
      induction rs with
      | nil => simp
      | cons r rs ih =>
        rw [List.nodup_cons] at hrs
        rw [List.flatMap_cons, List.map_append]
        refine nodup_append_local (hnd_per r) (ih hrs.2) fun e he hm => ?_
        obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.mp he
        obtain ⟨p₂, hp₂, hp₂eq⟩ := List.mem_map.mp hm
        obtain ⟨r₂, hr₂, hp₂_in⟩ := List.mem_flatMap.mp hp₂
        have heq1 : p₁.1.2 = r := by
          obtain ⟨_, _, hif⟩ := List.mem_filterMap.mp hp₁
          dsimp only at hif
          split at hif
          · simp only [Option.some.injEq] at hif; subst hif; rfl
          · cases hif
        have heq2 : p₂.1.2 = r₂ := by
          obtain ⟨_, _, hif⟩ := List.mem_filterMap.mp hp₂_in
          dsimp only at hif
          split at hif
          · simp only [Option.some.injEq] at hif; subst hif; rfl
          · cases hif
        rw [← hp₂eq, heq2] at heq1
        exact hrs.1 (heq1 ▸ hr₂)
    exact hmain sig.activeRegions hnd_regs

/-! ### Kahn Peeling Layer Order & Full Region-Level DAG Acyclicity -/

/-- Fuel-bounded Kahn in-degree-0 peeling layers over `outlivesChildrenFor`:
    at each step, peels every `u ∈ rem` having no remaining ancestor `anc ∈ rem` with
    `u ∈ outlChildren anc`, placing longer regions strictly before shorter children. -/
def kahnOutlivesLayers (outlChildren : RegionVar → List RegionVar) :
    Nat → List RegionVar → List (List RegionVar)
  | 0, _ => []
  | n + 1, rem =>
    if rem.isEmpty then []
    else
      let ready := rem.filter fun u => rem.all fun anc => !(outlChildren anc).contains u
      let blocked := rem.filter fun u => rem.any fun anc => (outlChildren anc).contains u
      if ready.isEmpty then []
      else ready :: kahnOutlivesLayers outlChildren n blocked

/-- Flattened Kahn topological order of active regions along `outlivesChildrenFor`
    (`r_long` precedes `r_short`). -/
def outlivesDagOrder (sig : SymFunSig) : List RegionVar :=
  let regs := sig.activeRegions
  (kahnOutlivesLayers (outlivesChildrenFor sig) regs.length regs).flatten

/-- Layer index of `r` within `kahnOutlivesLayers`. -/
def layerIdxReg (r : RegionVar) : List (List RegionVar) → Nat
  | [] => 0
  | l :: ls => if l.contains r then 0 else 1 + layerIdxReg r ls

/-- Layer index of `r` in `sig`'s Kahn outlives peeling. -/
def kahnLayerIdx (sig : SymFunSig) (r : RegionVar) : Nat :=
  let regs := sig.activeRegions
  layerIdxReg r (kahnOutlivesLayers (outlivesChildrenFor sig) regs.length regs)

/-- Whether Kahn peeling covers every active region of `sig`. -/
def isOutlivesDag (sig : SymFunSig) : Bool :=
  let order := outlivesDagOrder sig
  sig.activeRegions.all (order.contains ·)

/-- Node key `(ρ, isPipe)` for the region-level DAG (`(ρ, true)` = `pipe_ρ`, `(ρ, false)` = `main_ρ`). -/
abbrev DagNode := RegionVar × Bool

/-- Enumerate all `(pipe_ρ, main_ρ)` DAG nodes for `sig`'s active regions. -/
def dagNodeList (sig : SymFunSig) : List DagNode :=
  let ni := sig.nestedInnerRegions
  sig.activeRegions.flatMap fun ρ =>
    if ni.contains ρ then [(ρ, true), (ρ, false)] else [(ρ, false)]

/-- Predecessors (`waitsOn` targets) of `nd` in the region-level `(pipe_ρ, main_ρ)` DAG. -/
def dagPredsOfNode (sig : SymFunSig) (nd : DagNode) : List DagNode :=
  let regs := sig.activeRegions
  let ni := sig.nestedInnerRegions
  if nd.2 then
    ((sig.outerRegionsOfInner nd.1).filter (fun ρ' => regs.contains ρ')).map (fun ρ' => (ρ', false))
  else
    let pipePred := if ni.contains nd.1 then [(nd.1, true)] else []
    let outlPreds := (outlivesChildrenFor sig nd.1).map (fun rs => (rs, false))
    pipePred ++ outlPreds

/-- One Kahn step over `DagNode`s. -/
def peelDagStep (preds : DagNode → List DagNode) (rem : List DagNode) :
    List DagNode × List DagNode :=
  (rem.filter (fun u => (preds u).all (fun p => !rem.contains p)),
   rem.filter (fun u => (preds u).any (fun p => rem.contains p)))

/-- Fuel-indexed Kahn layers over `DagNode`s. -/
def peelDagLayers (preds : DagNode → List DagNode) : Nat → List DagNode → List (List DagNode)
  | 0, _ => []
  | n + 1, rem =>
    if rem.isEmpty then []
    else
      let (ready, blocked) := peelDagStep preds rem
      if ready.isEmpty then []
      else ready :: peelDagLayers preds n blocked

/-- Decidable full `(pipe_ρ, main_ρ)` region-DAG acyclicity check. -/
def isRegionDagAcyclic (sig : SymFunSig) : Bool :=
  let nodes := dagNodeList sig
  let preds := dagPredsOfNode sig
  let layers := peelDagLayers preds nodes.length nodes
  nodes.all fun u => layers.any fun l => l.contains u

/-- Decidable combined signature DAG validity predicate (`isOutlivesDag && isRegionDagAcyclic`). -/
def isDagSig (sig : SymFunSig) : Bool :=
  isOutlivesDag sig && isRegionDagAcyclic sig

/-! ## Section 5: `InferredSigSlots`, `inferSigSlots?`, Lookup Helpers, & Structural Theorems -/

/-- Complete signature-inferred residual slot summary for a `SymFunSig` / `MiniRust.LLBC.FunDecl`. -/
structure InferredSigSlots where
  sig              : SymFunSig
  remSlotTys       : List (RegionVar × List SymTy)
  remEdgeSlotTys   : List ((RegionVar × RegionVar) × List SymTy)
  outlivesDagOrder : List RegionVar
  isDag            : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Compute `InferredSigSlots` purely from a `SymFunSig`. -/
def inferSigSlots (sig : SymFunSig) : InferredSigSlots :=
  { sig := sig
    remSlotTys := inferRemSlotTys sig
    remEdgeSlotTys := inferRemEdgeSlotTys sig
    outlivesDagOrder := outlivesDagOrder sig
    isDag := isDagSig sig }

/-- Infer `InferredSigSlots` directly from `fd : MiniRust.LLBC.FunDecl` inside `krate`. -/
def inferSigSlots? (krate : MiniRust.LLBC.Reg.Crate) (aliasFuel : Nat)
    (fd : MiniRust.LLBC.Reg.FunDecl) : Option InferredSigSlots :=
  (SymFunSig.ofFunDecl? krate aliasFuel fd).map inferSigSlots

namespace InferredSigSlots

/-- Look up the inferred nested inner residual slot types (`Rem_ρ`) for region `ρ`. -/
def remSlotTysFor (info : InferredSigSlots) (ρ : RegionVar) : List SymTy :=
  lookupSlotTys ρ info.remSlotTys

/-- Look up the inferred edge residual slot types for `(ρ_child, ρ_parent)` = `(r_short, r_long)`,
    falling back to `info.remSlotTysFor ρ_child` when `ρ_child` has at most one outer parent. -/
def remEdgeSlotTysFor (info : InferredSigSlots) (ρ_child ρ_parent : RegionVar) : List SymTy :=
  match info.remEdgeSlotTys.find? (fun (e, _) => e == (ρ_child, ρ_parent)) with
  | some (_, tys) => tys
  | none =>
    if (info.sig.outerRegionsOfInner ρ_child).length ≤ 1 then info.remSlotTysFor ρ_child
    else []

@[simp] theorem remSlotTysFor_nil (info : InferredSigSlots)
    (h : info.remSlotTys = []) (ρ : RegionVar) :
    info.remSlotTysFor ρ = [] := by
  simp [remSlotTysFor, lookupSlotTys, h]

@[simp] theorem remEdgeSlotTysFor_nil (info : InferredSigSlots)
    (h1 : info.remEdgeSlotTys = []) (h2 : info.remSlotTys = [])
    (ρ_child ρ_parent : RegionVar) :
    info.remEdgeSlotTysFor ρ_child ρ_parent = [] := by
  simp [remEdgeSlotTysFor, h1, h2]

end InferredSigSlots

export InferredSigSlots (remSlotTysFor remEdgeSlotTysFor)

/-! ### Key Structural Lemmas (`outlivesDagOrder_nodup`, Edge-Order, DAG-Rank, & Fallback Safety) -/

private theorem mem_kahnOutlivesLayers_sub {outlChildren : RegionVar → List RegionVar} :
    ∀ (n : Nat) (rem : List RegionVar),
      ∀ l ∈ kahnOutlivesLayers outlChildren n rem, ∀ u ∈ l, u ∈ rem
  | 0, _, _, hl, _, _ => by cases hl
  | n + 1, rem, l, hl, u, hu => by
    dsimp only [kahnOutlivesLayers] at hl
    split at hl
    · cases hl
    · split at hl
      · cases hl
      · rcases List.mem_cons.mp hl with rfl | htl
        · exact (List.mem_filter.mp hu).1
        · exact (List.mem_filter.mp (mem_kahnOutlivesLayers_sub n _ l htl u hu)).1

private theorem kahnOutlivesLayers_nodup_flatten {outlChildren : RegionVar → List RegionVar} :
    ∀ (n : Nat) (rem : List RegionVar),
      rem.Nodup → (kahnOutlivesLayers outlChildren n rem).flatten.Nodup
  | 0, _, _ => .nil
  | n + 1, rem, hrem => by
    dsimp only [kahnOutlivesLayers]
    split
    · exact .nil
    · split
      · exact .nil
      · rename_i hne_rem hne_ready
        simp only [List.flatten_cons]
        let ready := rem.filter fun u => rem.all fun anc => !(outlChildren anc).contains u
        let blocked := rem.filter fun u => rem.any fun anc => (outlChildren anc).contains u
        have hnd_ready : ready.Nodup := hrem.filter _
        have hnd_blocked : blocked.Nodup := hrem.filter _
        have hnd_tail := @kahnOutlivesLayers_nodup_flatten outlChildren n blocked hnd_blocked
        refine nodup_append_local hnd_ready hnd_tail fun u hu hmem => ?_
        obtain ⟨l, hl, hu_l⟩ := List.mem_flatten.mp hmem
        have hu_blk := mem_kahnOutlivesLayers_sub n blocked l hl u hu_l
        have hno := (List.mem_filter.mp hu).2
        have hyes := (List.mem_filter.mp hu_blk).2
        rw [List.all_eq_true] at hno
        rw [List.any_eq_true] at hyes
        rcases hyes with ⟨anc, hanc_rem, hanc_edge⟩
        have hcontr := hno anc hanc_rem
        rw [hanc_edge] at hcontr
        exact Bool.noConfusion hcontr

/-- `outlivesDagOrder sig` never contains duplicate region variables. -/
theorem outlivesDagOrder_nodup (sig : SymFunSig) : (outlivesDagOrder sig).Nodup :=
  kahnOutlivesLayers_nodup_flatten _ _ sig.activeRegions_nodup

theorem inferSigSlots_outlivesDagOrder_nodup (sig : SymFunSig) :
    (inferSigSlots sig).outlivesDagOrder.Nodup :=
  outlivesDagOrder_nodup sig

theorem inferSigSlots?_outlivesDagOrder_nodup {krate : MiniRust.LLBC.Reg.Crate} {aliasFuel : Nat}
    {fd : MiniRust.LLBC.Reg.FunDecl} {info : InferredSigSlots}
    (h : inferSigSlots? krate aliasFuel fd = some info) :
    info.outlivesDagOrder.Nodup := by
  simp only [inferSigSlots?, Option.map_eq_some_iff] at h
  rcases h with ⟨sig, _, rfl⟩
  exact outlivesDagOrder_nodup sig

theorem outlivesDagOrder_subset_activeRegions (sig : SymFunSig) :
    ∀ r ∈ outlivesDagOrder sig, r ∈ sig.activeRegions := by
  intro r hr
  obtain ⟨l, hl, hrl⟩ := List.mem_flatten.mp hr
  exact mem_kahnOutlivesLayers_sub _ _ l hl r hrl

theorem outlivesDagOrder_complete_of_isDag {sig : SymFunSig} (hdag : isDagSig sig = true) :
    ∀ r ∈ sig.activeRegions, r ∈ outlivesDagOrder sig := by
  intro r hr
  simp only [isDagSig, Bool.and_eq_true, isOutlivesDag, List.all_eq_true] at hdag
  exact List.contains_iff_mem.mp (hdag.1 r hr)

private theorem kahnOutlivesLayers_edge_lt {outlChildren : RegionVar → List RegionVar} :
    ∀ (n : Nat) (rem : List RegionVar) {rl rs : RegionVar},
      (∃ l ∈ kahnOutlivesLayers outlChildren n rem, rl ∈ l) →
      rs ∈ outlChildren rl →
      (∃ l ∈ kahnOutlivesLayers outlChildren n rem, rs ∈ l) →
      layerIdxReg rl (kahnOutlivesLayers outlChildren n rem) <
        layerIdxReg rs (kahnOutlivesLayers outlChildren n rem)
  | 0, _, _, _, ⟨_, hl, _⟩, _, _ => by cases hl
  | n + 1, rem, rl, rs, ⟨ll, hll, hrl⟩, hrs_edge, ⟨ls, hls, hrs⟩ => by
    dsimp only [kahnOutlivesLayers] at hll hls ⊢
    split at hll
    · cases hll
    · split at hll
      · cases hll
      · rename_i hne_rem hne_ready
        simp only [hne_rem, hne_ready, Bool.false_eq_true, ↓reduceIte] at hls ⊢
        let ready := rem.filter fun u => rem.all fun anc => !(outlChildren anc).contains u
        let blocked := rem.filter fun u => rem.any fun anc => (outlChildren anc).contains u
        have hrem_rl : rl ∈ rem := by
          rcases List.mem_cons.mp hll with rfl | htl
          · exact (List.mem_filter.mp hrl).1
          · exact (List.mem_filter.mp (mem_kahnOutlivesLayers_sub n blocked ll htl rl hrl)).1
        have hnot_ready_rs : ¬ ready.contains rs = true := by
          intro hcon
          have hwf := (List.mem_filter.mp (List.contains_iff_mem.mp hcon)).2
          rw [List.all_eq_true] at hwf
          have hfalse := hwf rl hrem_rl
          have htrue : (outlChildren rl).contains rs = true := List.contains_iff_mem.mpr hrs_edge
          rw [htrue] at hfalse
          exact Bool.noConfusion hfalse
        have hns : ready.contains rs = false := Bool.eq_false_iff.mpr hnot_ready_rs
        have hrs_tl : ∃ l ∈ kahnOutlivesLayers outlChildren n blocked, rs ∈ l := by
          rcases List.mem_cons.mp hls with rfl | htl
          · exact False.elim (hnot_ready_rs (List.contains_iff_mem.mpr hrs))
          · exact ⟨ls, htl, hrs⟩
        by_cases hrl_ready : ready.contains rl = true
        · dsimp only [layerIdxReg]
          rw [hrl_ready, hns]
          simp only [↓reduceIte, Bool.false_eq_true]
          omega
        · have hnl : ready.contains rl = false := Bool.eq_false_iff.mpr hrl_ready
          have hrl_tl : ∃ l ∈ kahnOutlivesLayers outlChildren n blocked, rl ∈ l := by
            rcases List.mem_cons.mp hll with rfl | htl
            · exact False.elim (hrl_ready (List.contains_iff_mem.mpr hrl))
            · exact ⟨ll, htl, hrl⟩
          dsimp only [layerIdxReg]
          rw [hnl, hns]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Nat.add_lt_add_left (kahnOutlivesLayers_edge_lt n blocked hrl_tl hrs_edge hrs_tl) 1

/-- Topological layer-order theorem for `outlivesDagOrder`: whenever `r_long` outlives `r_short`
    along `outlivesChildrenFor` and both lie in `outlivesDagOrder sig`, `r_long` is peeled in a
    strictly earlier Kahn layer than `r_short`. -/
theorem outlivesDagOrder_layer_lt {sig : SymFunSig} {r_long r_short : RegionVar}
    (hl : r_long ∈ outlivesDagOrder sig) (hs : r_short ∈ outlivesDagOrder sig)
    (hedge : r_short ∈ outlivesChildrenFor sig r_long) :
    kahnLayerIdx sig r_long < kahnLayerIdx sig r_short :=
  kahnOutlivesLayers_edge_lt _ _ (List.mem_flatten.mp hl) hedge (List.mem_flatten.mp hs)

/-- Positional index of `x` in `xs` (returns `xs.length` when absent). -/
def posInList {α : Type _} [BEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x == y then 0 else 1 + posInList x ys

private theorem posInList_lt_length_of_mem {α : Type _} [BEq α] [LawfulBEq α]
    {x : α} : ∀ {xs : List α}, x ∈ xs → posInList x xs < xs.length
  | [], h => by cases h
  | y :: ys, h => by
    dsimp only [posInList]
    by_cases heq : x == y
    · simp [heq]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have hne : x ≠ y := fun h' => heq (beq_iff_eq.mpr h')
      rcases List.mem_cons.mp h with rfl | htl
      · exact absurd rfl hne
      · have := posInList_lt_length_of_mem htl; omega

private theorem posInList_append_left {α : Type _} [BEq α] [LawfulBEq α]
    {x : α} : ∀ {xs ys : List α}, x ∈ xs → posInList x (xs ++ ys) = posInList x xs
  | [], _, h => by cases h
  | z :: zs, ys, h => by
    dsimp only [posInList, List.cons_append]
    by_cases heq : x == z
    · simp [heq]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      have hne : x ≠ z := fun h' => heq (beq_iff_eq.mpr h')
      rcases List.mem_cons.mp h with rfl | htl
      · exact absurd rfl hne
      · exact congrArg (1 + ·) (posInList_append_left htl)

private theorem posInList_append_right {α : Type _} [BEq α] [LawfulBEq α]
    {x : α} : ∀ {xs ys : List α}, x ∉ xs → posInList x (xs ++ ys) = xs.length + posInList x ys
  | [], ys, _ => by simp
  | z :: zs, ys, h => by
    have hne : x ≠ z := fun heq => h (heq ▸ List.mem_cons_self)
    have hbf : (x == z) = false := beq_false_of_ne hne
    simp only [List.cons_append, posInList, hbf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [posInList_append_right (fun hm => h (List.mem_cons_of_mem _ hm))]
    omega

private theorem posInList_flatten_lt_of_layerIdxReg_lt {x y : RegionVar} :
    ∀ {ls : List (List RegionVar)},
      (∃ l ∈ ls, x ∈ l) → (∃ l ∈ ls, y ∈ l) →
      layerIdxReg x ls < layerIdxReg y ls →
      posInList x ls.flatten < posInList y ls.flatten
  | [], ⟨_, hl, _⟩, _, _ => by cases hl
  | l :: ls, ⟨lx, hlx, hxin⟩, ⟨ly, hly, hyin⟩, hlt => by
    dsimp only [layerIdxReg] at hlt
    by_cases hxl : l.contains x = true
    · have hx_mem : x ∈ l := List.contains_iff_mem.mp hxl
      have hyl : l.contains y = false := by
        cases hy : l.contains y
        · rfl
        · rw [hxl, hy] at hlt; simp at hlt
      have hy_nmem : y ∉ l := fun h => by rw [List.contains_iff_mem.mpr h] at hyl; cases hyl
      simp only [List.flatten_cons]
      rw [posInList_append_left hx_mem, posInList_append_right hy_nmem]
      have := posInList_lt_length_of_mem hx_mem
      omega
    · have hxf : l.contains x = false := Bool.eq_false_iff.mpr hxl
      have hyf : l.contains y = false := by
        cases hy : l.contains y
        · rfl
        · rw [hxf, hy] at hlt; simp at hlt
      have hx_nmem : x ∉ l := fun h => hxl (List.contains_iff_mem.mpr h)
      have hy_nmem : y ∉ l := fun h => by rw [List.contains_iff_mem.mpr h] at hyf; cases hyf
      have hx_tl : ∃ l' ∈ ls, x ∈ l' := by
        rcases List.mem_cons.mp hlx with rfl | htl
        · exact absurd hxin hx_nmem
        · exact ⟨lx, htl, hxin⟩
      have hy_tl : ∃ l' ∈ ls, y ∈ l' := by
        rcases List.mem_cons.mp hly with rfl | htl
        · exact absurd hyin hy_nmem
        · exact ⟨ly, htl, hyin⟩
      rw [hxf, hyf] at hlt
      simp only [Bool.false_eq_true, ↓reduceIte] at hlt
      have hlt_tl := Nat.lt_of_add_lt_add_left hlt
      simp only [List.flatten_cons]
      rw [posInList_append_right hx_nmem, posInList_append_right hy_nmem]
      exact Nat.add_lt_add_left (posInList_flatten_lt_of_layerIdxReg_lt hx_tl hy_tl hlt_tl) l.length

/-- Positional topological edge-order theorem: if `r_short ∈ outlivesChildrenFor sig r_long`
    and both lie in `outlivesDagOrder sig`, then `r_long` appears strictly before `r_short`
    in `outlivesDagOrder sig`. -/
theorem outlivesDagOrder_indexOf_lt {sig : SymFunSig} {r_long r_short : RegionVar}
    (hl : r_long ∈ outlivesDagOrder sig) (hs : r_short ∈ outlivesDagOrder sig)
    (hedge : r_short ∈ outlivesChildrenFor sig r_long) :
    posInList r_long (outlivesDagOrder sig) < posInList r_short (outlivesDagOrder sig) :=
  posInList_flatten_lt_of_layerIdxReg_lt (List.mem_flatten.mp hl) (List.mem_flatten.mp hs)
    (outlivesDagOrder_layer_lt hl hs hedge)

private def layerIdxDag (u : DagNode) : List (List DagNode) → Nat
  | [] => 0
  | l :: ls => if l.contains u then 0 else 1 + layerIdxDag u ls

private theorem mem_peelDagLayers_sub {preds : DagNode → List DagNode} :
    ∀ (n : Nat) (rem : List DagNode), ∀ l ∈ peelDagLayers preds n rem, ∀ u ∈ l, u ∈ rem
  | 0, _, _, hl, _, _ => by cases hl
  | n + 1, rem, l, hl, u, hu => by
    dsimp only [peelDagLayers] at hl
    split at hl
    · cases hl
    · split at hl
      · cases hl
      · rcases List.mem_cons.mp hl with rfl | htl
        · exact (List.mem_filter.mp hu).1
        · exact (List.mem_filter.mp (mem_peelDagLayers_sub n _ l htl u hu)).1

private theorem peelDagLayers_edge_lt {preds : DagNode → List DagNode} :
    ∀ (n : Nat) (rem : List DagNode) {u p : DagNode},
      (∃ l ∈ peelDagLayers preds n rem, u ∈ l) →
      p ∈ preds u →
      (∃ l ∈ peelDagLayers preds n rem, p ∈ l) →
      layerIdxDag p (peelDagLayers preds n rem) < layerIdxDag u (peelDagLayers preds n rem)
  | 0, _, _, _, ⟨_, hl, _⟩, _, _ => by cases hl
  | n + 1, rem, u, p, ⟨lu, hlu, hu⟩, hp_pred, ⟨lp, hlp, hp⟩ => by
    dsimp only [peelDagLayers] at hlu hlp ⊢
    split at hlu
    · cases hlu
    · split at hlu
      · cases hlu
      · rename_i hne_rem hne_ready
        simp only [hne_rem, hne_ready, Bool.false_eq_true, ↓reduceIte] at hlp ⊢
        let ready := (peelDagStep preds rem).1
        let blocked := (peelDagStep preds rem).2
        have hrem_p : p ∈ rem := by
          rcases List.mem_cons.mp hlp with rfl | htl
          · exact (List.mem_filter.mp hp).1
          · exact (List.mem_filter.mp (mem_peelDagLayers_sub n blocked lp htl p hp)).1
        have hnot_ready_u : ¬ ready.contains u = true := by
          intro hru
          have hwf := (List.mem_filter.mp (List.contains_iff_mem.mp hru)).2
          rw [List.all_eq_true] at hwf
          have hfalse := hwf p hp_pred
          rw [List.contains_iff_mem.mpr hrem_p] at hfalse
          exact Bool.noConfusion hfalse
        have hnu : ready.contains u = false := Bool.eq_false_iff.mpr hnot_ready_u
        have hu_tl : ∃ l ∈ peelDagLayers preds n blocked, u ∈ l := by
          rcases List.mem_cons.mp hlu with rfl | htl
          · exact False.elim (hnot_ready_u (List.contains_iff_mem.mpr hu))
          · exact ⟨lu, htl, hu⟩
        by_cases hp_ready : ready.contains p = true
        · dsimp only [layerIdxDag]; rw [hp_ready, hnu]; simp; omega
        · have hnp : ready.contains p = false := Bool.eq_false_iff.mpr hp_ready
          have hp_tl : ∃ l ∈ peelDagLayers preds n blocked, p ∈ l := by
            rcases List.mem_cons.mp hlp with rfl | htl
            · exact False.elim (hp_ready (List.contains_iff_mem.mpr hp))
            · exact ⟨lp, htl, hp⟩
          dsimp only [layerIdxDag]; rw [hnp, hnu]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Nat.add_lt_add_left (peelDagLayers_edge_lt n blocked hu_tl hp_pred hp_tl) 1

/-- Full region-DAG acyclicity witness: when `isDagSig sig = true`, there exists a strict
    topological rank `DagNode → Nat` decreasing along every `(pipe ↔ main)` and
    `outlivesChildrenFor` dependency edge. -/
theorem exists_dagRank_of_isDag {sig : SymFunSig} (hdag : isDagSig sig = true) :
    ∃ rank : DagNode → Nat,
      ∀ u ∈ dagNodeList sig, ∀ p ∈ dagPredsOfNode sig u, p ∈ dagNodeList sig →
        rank p < rank u := by
  simp only [isDagSig, Bool.and_eq_true, isRegionDagAcyclic, List.all_eq_true] at hdag
  let nodes := dagNodeList sig
  let preds := dagPredsOfNode sig
  let layers := peelDagLayers preds nodes.length nodes
  refine ⟨fun u => layerIdxDag u layers, fun u hu p hp_pred hp_node => ?_⟩
  have hex : ∀ w ∈ nodes, ∃ l ∈ layers, w ∈ l := fun w hw => by
    obtain ⟨l, hl, hwl⟩ := List.any_eq_true.mp (hdag.2 w hw)
    exact ⟨l, hl, List.contains_iff_mem.mp hwl⟩
  exact peelDagLayers_edge_lt nodes.length nodes (hex u hu) hp_pred (hex p hp_node)

/-- Fallback safety lemma: whenever `r_short ∈ outlivesChildrenFor sig r_long` and the computed
    edge payload is `[]`, `remEdgeSlotTysFor` returns `[]` (either via an explicit `[]` override
    when `r_short` has a `remSlotTys` entry, or because `remSlotTysFor r_short = []`). -/
theorem remEdgeSlotTysFor_empty_of_zero_slot (sig : SymFunSig)
    (hnl : sig.outlives ≠ []) {r_long r_short : RegionVar}
    (hrl : r_long ∈ sig.activeRegions) (hrs : r_short ∈ outlivesChildrenFor sig r_long)
    (hzero :
      let regs := sig.activeRegions
      let fuel := regs.length
      let outlChildren := outlivesChildrenFor sig
      let hasLocalMutSink (r : RegionVar) : Bool :=
        !(sig.output.flatDirectMutSlotsAt r).isEmpty ||
        !(sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt r)).isEmpty
      let reachesLocalMutSink (r : RegionVar) : Bool :=
        regs.any fun r' => hasLocalMutSink r' && outlReachableAux outlChildren r' fuel r
      let edgeAcc := peelOutlEdges outlChildren reachesLocalMutSink sig.inputs sig.output regs fuel fuel regs []
      lookupEdgeSlots edgeAcc r_short r_long = []) :
    (inferSigSlots sig).remEdgeSlotTysFor r_short r_long = [] := by
  dsimp only [inferSigSlots, InferredSigSlots.remEdgeSlotTysFor, InferredSigSlots.remSlotTysFor,
    lookupSlotTys]
  have hne : sig.outlives.isEmpty = false := by
    cases ho : sig.outlives with
    | nil => exact absurd ho hnl
    | cons _ _ => rfl
  by_cases hrem : (inferRemSlotTys sig).any (fun p => p.1 == r_short)
  · have hmem_edge : ((r_short, r_long), []) ∈ inferRemEdgeSlotTys sig := by
      dsimp only [inferRemEdgeSlotTys]
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_filterMap]
      refine ⟨r_long, hrl, r_short, hrs, ?_⟩
      dsimp only at hzero
      rw [hzero]
      simp [hrem]
    have hnd := inferRemEdgeSlotTys_keys_nodup sig
    cases hf : (inferRemEdgeSlotTys sig).find? (fun (e, _) => e == (r_short, r_long)) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf _ hmem_edge
      simp at this
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_eq : p.1 = (r_short, r_long) := by
        have hfs := List.find?_some hf
        simpa using hfs
      have hp_prod : p = ((r_short, r_long), []) := by
        have hinj : ∀ a ∈ inferRemEdgeSlotTys sig, ∀ b ∈ inferRemEdgeSlotTys sig,
            a.1 = b.1 → a = b := by
          clear hf hp_mem hp_eq hmem_edge
          generalize inferRemEdgeSlotTys sig = xs at hnd ⊢
          induction xs with
          | nil => intro a ha; cases ha
          | cons x xs ih =>
            simp only [List.map_cons, List.nodup_cons] at hnd
            intro a ha b hb hab
            rcases List.mem_cons.mp ha with rfl | ha' <;>
            rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · exact False.elim (hnd.1 (hab ▸ List.mem_map_of_mem hb'))
            · exact False.elim (hnd.1 (hab.symm ▸ List.mem_map_of_mem ha'))
            · exact ih hnd.2 a ha' b hb' hab
        exact hinj p hp_mem ((r_short, r_long), []) hmem_edge hp_eq
      subst hp_prod; rfl
  · have hfind_none : (inferRemSlotTys sig).find? (fun p => p.1 == r_short) = none := by
      apply List.find?_eq_none.mpr
      intro p hp
      cases heq : (p.1 == r_short)
      · decide
      · exfalso; apply hrem; exact List.any_eq_true.mpr ⟨p, hp, heq⟩
    cases hf : (inferRemEdgeSlotTys sig).find? (fun (e, _) => e == (r_short, r_long)) with
    | none =>
      rw [hfind_none]
      simp
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hf
      have hp_eq : p.1 = (r_short, r_long) := by
        have hfs := List.find?_some hf
        simpa using hfs
      dsimp only [inferRemEdgeSlotTys] at hp_mem
      rw [hne] at hp_mem
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_filterMap] at hp_mem
      rcases hp_mem with ⟨rl', _, rs', _, hif⟩
      split at hif
      · rename_i hcond
        simp only [Option.some.injEq] at hif
        rw [← hif] at hp_eq
        have heq_rl : rl' = r_long := (Prod.ext_iff.mp hp_eq).2
        have heq_rs : rs' = r_short := (Prod.ext_iff.mp hp_eq).1
        subst heq_rl; subst heq_rs
        dsimp only at hzero
        rw [hzero] at hcond hif
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or] at hcond
        exact absurd hcond hrem
      · cases hif

/-! ## Section 6: Kernel-Reduced (`rfl`) Sanity Examples -/

section SanityChecks

private abbrev symInt : SymTy := .scalar (.Integer (.Signed .I64))
private abbrev symBool : SymTy := .scalar .Bool
private abbrev r0 : RegionVar := .free 0
private abbrev r1 : RegionVar := .free 1
private abbrev r2 : RegionVar := .free 2
private abbrev r3 : RegionVar := .free 3

-- `choose_outlives`: `(Bool, &'0 mut Int, &'1 mut Int) -> &'1 mut Int where '0 : '1`
example :
    let sig : SymFunSig :=
      { regions := [r0, r1]
        inputs := [symBool, .ref r0 symInt .Mut, .ref r1 symInt .Mut]
        output := .ref r1 symInt .Mut
        outlives := [(r0, r1)] }
    let info := inferSigSlots sig
    info.remSlotTys = [] ∧
    info.remEdgeSlotTys = [((r1, r0), [symInt])] ∧
    info.outlivesDagOrder = [r0, r1] ∧
    info.isDag = true := by
  cbv

-- `f_mut2`: `(&'0 mut &'2 mut Int, &'1 mut &'2 mut Int) -> ()`
example :
    let sig : SymFunSig :=
      { regions := [r0, r1, r2]
        inputs := [.ref r0 (.ref r2 symInt .Mut) .Mut, .ref r1 (.ref r2 symInt .Mut) .Mut]
        output := .unit }
    inferRemSlotTys sig = [(r2, [symInt, symInt])] := by cbv

-- `rebor_pair_swap`: `&'1 mut (&'0 mut Int, &'0 mut Int) -> &'1 mut (&'0 mut Int)`
example :
    let sig : SymFunSig :=
      { regions := [r0, r1]
        inputs := [.ref r1 (.tuple [.ref r0 symInt .Mut, .ref r0 symInt .Mut]) .Mut]
        output := .ref r1 (.ref r0 symInt .Mut) .Mut }
    inferRemSlotTys sig = [(r0, [symInt])] := by cbv

-- `choose<'0, (&'2 mut Int, &'2 mut Int)>` preserves whole unsplit tuple slot
example :
    let pairTy : SymTy := .tuple [.ref r2 symInt .Mut, .ref r2 symInt .Mut]
    let sig : SymFunSig :=
      { regions := [r0, r2]
        inputs := [symBool, .ref r0 pairTy .Mut, .ref r0 pairTy .Mut]
        output := .ref r0 pairTy .Mut }
    inferRemSlotTys sig = [(r2, [.tuple [symInt, symInt]])] := by cbv

-- `set_mut3`: `(&'0 mut &'1 mut &'2 mut Int, Int) -> ()`
example :
    let sig : SymFunSig :=
      { regions := [r0, r1, r2]
        inputs := [.ref r0 (.ref r1 (.ref r2 symInt .Mut) .Mut) .Mut, symInt]
        output := .unit }
    inferRemSlotTys sig = [(r1, [symInt]), (r2, [symInt])] := by cbv

-- Transitively closed linear chain `[('0 : '1), ('1 : '2), ('0 : '2)]`
example :
    let sig : SymFunSig :=
      { regions := [r0, r1, r2]
        inputs := [.ref r0 symInt .Mut]
        output := .ref r2 symInt .Mut
        outlives := [(r0, r1), (r1, r2), (r0, r2)] }
    let info := inferSigSlots sig
    info.remEdgeSlotTys = [((r1, r0), [symInt]), ((r2, r1), [symInt])] ∧
    info.remEdgeSlotTysFor r2 r0 = [] ∧
    info.outlivesDagOrder = [r0, r1, r2] ∧
    info.isDag = true := by
  cbv

-- Transitively closed chain with nested inner `'2`: explicit `((r2, r0), [])` override blocks fallback
example :
    let sig : SymFunSig :=
      { regions := [r0, r1, r2, r3]
        inputs := [.ref r0 symInt .Mut, .ref r3 (.ref r2 symInt .Mut) .Mut]
        output := .ref r2 symInt .Mut
        outlives := [(r0, r1), (r1, r2), (r0, r2)] }
    let info := inferSigSlots sig
    info.remSlotTys = [(r2, [symInt])] ∧
    info.remEdgeSlotTys = [((r1, r0), [symInt]), ((r2, r0), []), ((r2, r1), [symInt])] ∧
    info.remEdgeSlotTysFor r2 r0 = [] := by
  cbv

-- `'static` / `.erased` regions are ignored and cycles yield `isDag = false`
example :
    let sigStatic : SymFunSig :=
      { regions := [.erased, r0, r1]
        inputs := [.ref .erased symInt .Mut, .ref r0 symInt .Mut, .ref r1 symInt .Mut]
        output := .ref r1 symInt .Mut
        outlives := [(.erased, r0), (r0, r1)] }
    let sigCycle : SymFunSig :=
      { regions := [r0, r1]
        inputs := [.ref r0 symInt .Mut]
        output := .ref r1 symInt .Mut
        outlives := [(r0, r1), (r1, r0)] }
    (inferSigSlots sigStatic).outlivesDagOrder = [r0, r1] ∧
    (inferSigSlots sigStatic).isDag = true ∧
    (inferSigSlots sigCycle).isDag = false := by
  cbv

end SanityChecks

end Aeneas.Sym
