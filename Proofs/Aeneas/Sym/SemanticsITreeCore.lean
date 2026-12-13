import Proofs.Aeneas.Sym.Reorg
import Proofs.Aeneas.Sym.StateRelAndJoin
import Proofs.Aeneas.Sym.DagAndSig
import Proofs.Aeneas.Std.ScalarOps

/-!
# Declarative `ITree`-Coupled Symbolic Borrow-Checking Semantics (`Aeneas.Sym.SemanticsITree`)

Implements `M21` over `Reorg`, `StateRelAndJoin`, `DagAndSig`, and `ScalarOps`
(`AENEAS_LLBC_PORT_PLAN.md` §4.3 items 1–10, §5.2.3–5.2.5, §5.3, §7.2):

1. **Layer-1 Valuation, `'static` Globals, & Downstream Soundness Guards (Section 1)**:
   - `PolyTyCtx`, `SymValEnv`, `StaticGlobalSig`, and `EvalSymVal` coupling symbolic
     identifiers `σ : SymId` (`τ : SymTy`) to Layer-1 carriers `evalHiCarrier ... τ`.
   - `[G-BoxDerefPtr]` (`noAliasedBoxDerefPtr`): forbids overwriting, moving, mutably/two-phase
     borrowing, dropping, or `StorageDead`-ing any place aliasing a live `.boxDerefPtr`,
     except strictly inside its `.box` deref payload.
   - `[G-PlaceMentionBounds]` (`PlaceBoundsOk`): enforces both `PlaceDerefPrefixInit` and
     `.index` / `.subslice` bounds obligations across `EvalPlace`, `PlaceMention`, and `Drop`.
2. **Place, Operand, & Rvalue Evaluation (`EvalPlace`, `EvalOperand`, `EvalRval`, Section 2)**:
   - All 6 `BorrowKind`s (`.Shared`, `.Mut`, `.UniqueImmutable`, `.TwoPhaseMut`, `.Shallow`, `.Fake`).
   - `CastKind.Other "BoxDerefTransmute"` / `.Transmute` producing `SymVal.boxDerefPtr`,
     `CastKind.Unsize` (`&[T; N] → &[T]`, `&mut [T; N] → &mut [T]`), `OverflowMode` arithmetic
     and `Div`/`Rem` `ITree.ub` (`P1-8`), `Aggregate`, `Discriminant`, `Len`, and `Global`/`RefGlobal`.
3. **Structured Control Flow & Statements (`SymOutcome`, `SymPost`, `SymEvalStmtsCharon`, Section 3)**:
   - 1-to-1 `LAstPost`-aligned `SymOutcome` / `SymPost`, interleaved `Reorg`/`StateRel` subsumption,
     2-statement shallow `Box::drop` on `SymVal.box (.bot T)` (`R3-P1-2`), 3-part `StorageDead`,
     dual-path `Drop`, `Switch` (`Bool`, `Int`, and $N$-variant `Enum` via `ExpandSymEnum`),
     `.tau`-guarded `Aeneas.ITree.loop`, and DAG/trait-clause `Call` (`buildDagAbsList ... true`).
4. **Top-Level Certificates & Litmus Canaries (Section 4)**:
   - `BorrowChecksCharonGen`, `BorrowChecksDropGlue`, structural sequencing/weakening theorems,
     and 3 kernel-checked `private example` canaries (`id_u64`, `[G-BoxDerefPtr]`, shallow `Box::drop`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Sym

open MiniRust.LLBC
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree)
open _root_.MiniRust.Iris (termE)

/-! ## Section 1: Layer-1 Valuation, `'static` Globals, & Downstream Soundness Guards -/

section ValuationAndGuards

/-- Typed packing/unpacking codec between user-defined non-opaque `Struct`/`Enum` Layer-1
    carriers (`carrier (.adt id rs ts cs trs)`) and field tuples (`rightProdType (fieldTys.map carrier)`). -/
structure AdtCodec (carrier : SymTy → Type) : Type where
  packStruct? :
    (id : TypeDeclId) → (rs : List RegionVar) → (ts : List SymTy) → (cs : List Int) →
    (trs : List SymTraitRef) → (fieldTys : List SymTy) →
    rightProdType (fieldTys.map carrier) → Option (carrier (.adt id rs ts cs trs)) :=
    fun _ _ _ _ _ _ _ => none
  unpackStruct? :
    (id : TypeDeclId) → (rs : List RegionVar) → (ts : List SymTy) → (cs : List Int) →
    (trs : List SymTraitRef) → (fieldTys : List SymTy) →
    carrier (.adt id rs ts cs trs) → Option (rightProdType (fieldTys.map carrier)) :=
    fun _ _ _ _ _ _ _ => none
  packVariant? :
    (id : TypeDeclId) → (rs : List RegionVar) → (ts : List SymTy) → (cs : List Int) →
    (trs : List SymTraitRef) → (vid : VariantId) → (fieldTys : List SymTy) →
    rightProdType (fieldTys.map carrier) → Option (carrier (.adt id rs ts cs trs)) :=
    fun _ _ _ _ _ _ _ _ => none
  unpackVariant? :
    (id : TypeDeclId) → (rs : List RegionVar) → (ts : List SymTy) → (cs : List Int) →
    (trs : List SymTraitRef) → carrier (.adt id rs ts cs trs) →
    Option (VariantId × Int × Σ fieldTys : List SymTy, rightProdType (fieldTys.map carrier)) :=
    fun _ _ _ _ _ _ => none
  struct_roundtrip :
    ∀ id rs ts cs trs fieldTys tup a,
      packStruct? id rs ts cs trs fieldTys tup = some a →
      unpackStruct? id rs ts cs trs fieldTys a = some tup := by
    intro _ _ _ _ _ _ _ _ h; cases h
  struct_unpack_pack :
    ∀ id rs ts cs trs fieldTys a tup,
      unpackStruct? id rs ts cs trs fieldTys a = some tup →
      packStruct? id rs ts cs trs fieldTys tup = some a := by
    intro _ _ _ _ _ _ _ _ h; cases h
  variant_roundtrip :
    ∀ id rs ts cs trs vid fieldTys tup a,
      packVariant? id rs ts cs trs vid fieldTys tup = some a →
      ∃ disc, unpackVariant? id rs ts cs trs a = some (vid, disc, ⟨fieldTys, tup⟩) := by
    intro _ _ _ _ _ _ _ _ _ h; cases h
  variant_unpack_pack :
    ∀ id rs ts cs trs a vid disc fieldTys tup,
      unpackVariant? id rs ts cs trs a = some (vid, disc, ⟨fieldTys, tup⟩) →
      packVariant? id rs ts cs trs vid fieldTys tup = some a := by
    intro _ _ _ _ _ _ _ _ _ _ h; cases h

/-- Polymorphic Layer-1 type/layout/trait-dictionary context for evaluating `SymTy` carriers. -/
structure PolyTyCtx (Eff : Effect.{0}) (krate : Crate) (fd : FunDecl) : Type 1 where
  tyCarriers  : Fin fd.generics.numTypes → Type
  constVals   : Fin fd.generics.numConsts → Int
  layouts     : Fin fd.generics.numTypes → RustLayout
  dicts       : TraitDictTuple Eff krate fd tyCarriers constVals layouts
  adtMap      : AdtCarrierMap := fun _ _ _ => none
  carrierFuel : Nat := 64
  aliasFuel   : Nat := 64
  adtCodec    : AdtCodec (evalHiCarrier krate fd tyCarriers constVals dicts · adtMap 64) := {}
  copyOracle  : SymTy → Bool := fun _ => false

namespace PolyTyCtx

/-- Layer-1 Lean carrier type for `τ : SymTy` under `ctx`. -/
@[reducible] def carrier {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (τ : SymTy) : Type :=
  evalHiCarrier krate fd ctx.tyCarriers ctx.constVals ctx.dicts τ ctx.adtMap 64

section CarrierSimp
variable {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
@[simp] theorem carrier_uint (uty : UIntTy) :
    ctx.carrier (.scalar (.Integer (.Unsigned uty))) = UScalar 64 uty := by
  simp only [carrier, evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
@[simp] theorem carrier_int (ity : IntTy) :
    ctx.carrier (.scalar (.Integer (.Signed ity))) = IScalar 64 ity := by
  simp only [carrier, evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
@[simp] theorem carrier_bool : ctx.carrier (.scalar .Bool) = Bool := by
  simp only [carrier, evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
@[simp] theorem carrier_char : ctx.carrier (.scalar .Char) = Char := by
  simp only [carrier, evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
@[simp] theorem carrier_unit : ctx.carrier .unit = Unit := by
  simp only [carrier, evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; rfl
@[simp] theorem carrier_array (elem : SymTy) (len : Nat) :
    ctx.carrier (.array elem len) = List (ctx.carrier elem) := by
  simp only [carrier, evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
@[simp] theorem carrier_slice (elem : SymTy) :
    ctx.carrier (.slice elem) = List (ctx.carrier elem) := by
  simp only [carrier, evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
@[simp] theorem carrier_box (inner : SymTy) :
    ctx.carrier (.box inner) = ctx.carrier inner := by
  simp only [carrier, evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
@[simp] theorem carrier_ref (ρ : RegionVar) (inner : SymTy) (k : RefKind) :
    ctx.carrier (.ref ρ inner k) = ctx.carrier inner := by
  simp only [carrier, evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
@[simp] theorem carrier_rawPtr (inner : SymTy) (k : RefKind) :
    ctx.carrier (.rawPtr inner k) = Usize := by
  simp only [carrier, evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
@[simp] theorem carrier_pattern (base : SymTy) (pat : TypePattern) :
    ctx.carrier (.pattern base pat) = ctx.carrier base := by
  simp only [carrier, evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
@[simp] theorem carrier_fnDef (fp : FnPtr) (rs : List RegionVar) :
    ctx.carrier (.fnDef fp rs) = Unit := by
  simp only [carrier, evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
private theorem map_attach_carrier_eq (elems : List SymTy) :
    (elems.attach.map fun ⟨e, _⟩ => ctx.carrier e) = elems.map ctx.carrier := by
  induction elems with
  | nil => rfl
  | cons e es ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (ctx.carrier e :: ·) ih
@[simp] theorem carrier_tuple (elems : List SymTy) :
    ctx.carrier (.tuple elems) = rightProdType (elems.map ctx.carrier) := by
  simp only [carrier, evalHiCarrier]
  conv => lhs; rw [evalHiCarrierCore.eq_def]
  exact congrArg rightProdType (ctx.map_attach_carrier_eq elems)
end CarrierSimp

end PolyTyCtx

/-- Symbolic valuation environment `Γ` mapping `(σ, τ)` to its Layer-1 carrier `ctx.carrier τ`. -/
abbrev SymValEnv {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) : Type :=
  (σ : SymId) → (τ : SymTy) → Option (ctx.carrier τ)

namespace SymValEnv

/-- Empty symbolic valuation environment. -/
def empty {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) : SymValEnv ctx :=
  fun _ _ => none

/-- Bind `(σ, τ) ↦ a` in `Γ` (matching exact `SymTy` or equal-carrier region-erased keys). -/
def insert {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx)
    (σ : SymId) (τ : SymTy) (a : ctx.carrier τ) : SymValEnv ctx :=
  fun σ' τ' =>
    if h : σ' = σ ∧ τ' = τ then some (cast (congrArg ctx.carrier h.2.symm) a)
    else Γ σ' τ'

/-- Bind a list of `(σ, τ, a)` entries left-to-right into `Γ`. -/
def insertAll {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx) :
    List (Σ τ : SymTy, SymId × ctx.carrier τ) → SymValEnv ctx
  | [] => Γ
  | ⟨τ, σ, a⟩ :: rest => (Γ.insert σ τ a).insertAll rest

@[simp] theorem insert_self {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx)
    (σ : SymId) (τ : SymTy) (a : ctx.carrier τ) :
    (Γ.insert σ τ a) σ τ = some a := by
  simp [insert]

theorem insert_ne {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx)
    {σ σ' : SymId} (τ τ' : SymTy) (a : ctx.carrier τ) (hne : σ' ≠ σ ∨ τ' ≠ τ) :
    (Γ.insert σ τ a) σ' τ' = Γ σ' τ' := by
  have hnot : ¬ (σ' = σ ∧ τ' = τ) := fun ⟨h1, h2⟩ => hne.elim (· h1) (· h2)
  simp [insert, hnot]

end SymValEnv

private theorem map_attach_eq_core {α β : Type _} (xs : List α) (f : α → β) : (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with | nil => rfl | cons x xs ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg (f x :: ·) ih
private theorem map_attach_snd_eq_core {α β γ : Type _} (xs : List (α × β)) (f : β → γ) : (xs.attach.map fun ⟨⟨a, b⟩, _⟩ => (a, f b)) = xs.map fun (a, b) => (a, f b) := by
  induction xs with | nil => rfl | cons p xs ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg ((p.1, f p.2) :: ·) ih
private theorem findSome?_attach_snd_core {α β γ : Type _} (xs : List (α × β)) (f : α → β → Option γ) : (xs.attach.findSome? fun x => f x.1.1 x.1.2) = xs.findSome? fun p => f p.1 p.2 := by
  induction xs with | nil => rfl | cons p xs ih => simp only [List.attach_cons, List.findSome?_cons, List.findSome?_map, Function.comp_def]; cases f p.1 p.2 <;> simp [ih]

mutual
  private theorem eraseSlotRegions_idem (tr : SymTraitRef) : tr.eraseSlotRegions.eraseSlotRegions = tr.eraseSlotRegions := by
    cases tr with
    | clause _ | selfId => simp [SymTraitRef.eraseSlotRegions]
    | parentClause b _ | itemClause b _ _ => simp [SymTraitRef.eraseSlotRegions, eraseSlotRegions_idem b]
    | traitImpl id rs ts cs trs =>
      simp only [SymTraitRef.eraseSlotRegions, map_attach_eq_core, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTraitRef.traitImpl id (rs.map fun _ => .erased) x cs) (List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs ts cs trs t ht; eraseSlotTy_idem t))
        (List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs ts cs trs r hr; eraseSlotRegions_idem r)
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.eraseSlotRegions, map_attach_snd_eq_core, List.map_map, Function.comp_def]; congr 1
      refine List.map_congr_left fun ⟨a, t⟩ ht => ?_; have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
      have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
      exact Prod.ext rfl (eraseSlotTy_idem t)
  termination_by sizeOf tr
  private theorem eraseSlotTy_idem (t : SymTy) : t.eraseSlotTy.eraseSlotTy = t.eraseSlotTy := by
    cases t with
    | scalar _ | fnDef _ _ | typeVar _ | never => simp [SymTy.eraseSlotTy]
    | tuple elems => simp only [SymTy.eraseSlotTy, map_attach_eq_core, List.map_map, Function.comp_def]; congr 1; exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; eraseSlotTy_idem e
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ => simp [SymTy.eraseSlotTy, eraseSlotTy_idem e]
    | fnPtr inputs output =>
      simp only [SymTy.eraseSlotTy, map_attach_eq_core, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he => have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; eraseSlotTy_idem e)) (eraseSlotTy_idem output)
    | adt id rs ts cs trs =>
      simp only [SymTy.eraseSlotTy, map_attach_eq_core, List.map_map, Function.comp_def]
      exact congr (congrArg (fun x => SymTy.adt id (rs.map fun _ => .erased) x cs) (List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs ts cs trs e he; eraseSlotTy_idem e))
        (List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs ts cs trs r hr; eraseSlotRegions_idem r)
    | traitType tr _ => simp [SymTy.eraseSlotTy, eraseSlotRegions_idem tr]
  termination_by sizeOf t
end
mutual
  private theorem eraseSlotRegions_substGenerics (rs : List RegionVar) (ts : List SymTy) (trs : List SymTraitRef) (tr : SymTraitRef) :
      (tr.substGenerics (rs.map fun _ => .erased) (ts.map SymTy.eraseSlotTy) (trs.map SymTraitRef.eraseSlotRegions)).eraseSlotRegions = (tr.substGenerics rs ts trs).eraseSlotRegions := by
    cases tr with
    | clause cid => simp only [SymTraitRef.substGenerics, List.getElem?_map]; cases trs[cid]? <;> simp [SymTraitRef.eraseSlotRegions, eraseSlotRegions_idem]
    | selfId => simp [SymTraitRef.substGenerics, SymTraitRef.eraseSlotRegions]
    | parentClause b _ | itemClause b _ _ => simp [SymTraitRef.substGenerics, SymTraitRef.eraseSlotRegions, eraseSlotRegions_substGenerics rs ts trs b]
    | traitImpl id rs' ts' cs' trs' =>
      simp only [SymTraitRef.substGenerics, SymTraitRef.eraseSlotRegions, map_attach_eq_core, List.map_map, Function.comp_def]; congr 1
      · exact List.map_congr_left fun t ht => have := @SymTraitRef.mem_traitImpl_types_sizeOf_lt id rs' ts' cs' trs' t ht; eraseSlotTy_substGenerics rs ts trs t
      · exact List.map_congr_left fun r hr => have := @SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt id rs' ts' cs' trs' r hr; eraseSlotRegions_substGenerics rs ts trs r
    | builtinOrAuto tid assocTys =>
      simp only [SymTraitRef.substGenerics, SymTraitRef.eraseSlotRegions, map_attach_snd_eq_core, List.map_map, Function.comp_def]; congr 1
      exact List.map_congr_left fun ⟨a, t⟩ ht => have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht; have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
        Prod.ext rfl (eraseSlotTy_substGenerics rs ts trs t)
  termination_by sizeOf tr
  private theorem eraseSlotTy_substGenerics (rs : List RegionVar) (ts : List SymTy) (trs : List SymTraitRef) (t : SymTy) :
      (t.substGenerics (rs.map fun _ => .erased) (ts.map SymTy.eraseSlotTy) (trs.map SymTraitRef.eraseSlotRegions)).eraseSlotTy = (t.substGenerics rs ts trs).eraseSlotTy := by
    cases t with
    | scalar _ | fnDef _ _ | never => simp [SymTy.substGenerics, SymTy.eraseSlotTy]
    | typeVar vid => simp only [SymTy.substGenerics, List.getElem?_map]; cases ts[vid]? <;> simp [SymTy.eraseSlotTy, eraseSlotTy_idem]
    | tuple elems => simp only [SymTy.substGenerics, SymTy.eraseSlotTy, map_attach_eq_core, List.map_map, Function.comp_def]; congr 1; exact List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; eraseSlotTy_substGenerics rs ts trs e
    | array e _ | slice e | box e | ref _ e _ | rawPtr e _ | pattern e _ => simp [SymTy.substGenerics, SymTy.eraseSlotTy, eraseSlotTy_substGenerics rs ts trs e]
    | fnPtr inputs output =>
      simp only [SymTy.substGenerics, SymTy.eraseSlotTy, map_attach_eq_core, List.map_map, Function.comp_def]
      exact congr (congrArg SymTy.fnPtr (List.map_congr_left fun e he => have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; eraseSlotTy_substGenerics rs ts trs e)) (eraseSlotTy_substGenerics rs ts trs output)
    | adt id rs' ts' cs' trs' =>
      simp only [SymTy.substGenerics, SymTy.eraseSlotTy, map_attach_eq_core, List.map_map, Function.comp_def]; congr 1
      · exact List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs' ts' cs' trs' e he; eraseSlotTy_substGenerics rs ts trs e
      · exact List.map_congr_left fun r hr => have := @SymTy.mem_adt_traitRefs_sizeOf_lt id rs' ts' cs' trs' r hr; eraseSlotRegions_substGenerics rs ts trs r
    | traitType tr _ => simp [SymTy.substGenerics, SymTy.eraseSlotTy, eraseSlotRegions_substGenerics rs ts trs tr]
  termination_by sizeOf t
end
private theorem resolveTraitDict?_eraseSlotRegions {Eff : _root_.ITree.Effect.{0}} {krate : Crate} {numTypes numConsts : Nat} {tyCarriers : Fin numTypes → Type} {constVals : Fin numConsts → Int}
    {layouts : Fin numTypes → RustLayout} (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts)) : ∀ tr : SymTraitRef, resolveTraitDict? cd? tr.eraseSlotRegions = resolveTraitDict? cd? tr
  | .clause _ => by simp [SymTraitRef.eraseSlotRegions] | .selfId | .traitImpl .. | .builtinOrAuto .. => by simp [SymTraitRef.eraseSlotRegions, resolveTraitDict?]
  | .parentClause b _ | .itemClause b _ _ => by simp [SymTraitRef.eraseSlotRegions, resolveTraitDict?, resolveTraitDict?_eraseSlotRegions cd? b]
private theorem evalHiCarrierCore_eraseSlotTy {Eff : _root_.ITree.Effect.{0}} (krate : Crate) {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
    (layouts : Fin numTypes → RustLayout) (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts)) (adtMap : AdtCarrierMap) :
    ∀ (fuel : Nat) (t : SymTy), evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap fuel t.eraseSlotTy = evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap fuel t
  | fuel, .scalar _ | fuel, .typeVar _ | fuel, .never => by simp [SymTy.eraseSlotTy]
  | fuel, .fnDef _ _ | fuel, .rawPtr _ _ => by simp only [SymTy.eraseSlotTy]; (conv => lhs; rw [evalHiCarrierCore.eq_def]); (conv => rhs; rw [evalHiCarrierCore.eq_def])
  | fuel, .array e _ | fuel, .slice e | fuel, .box e | fuel, .pattern e _ => by simp only [SymTy.eraseSlotTy]; (conv => lhs; rw [evalHiCarrierCore.eq_def]); (conv => rhs; rw [evalHiCarrierCore.eq_def]); simp [evalHiCarrierCore_eraseSlotTy krate tyCarriers constVals layouts cd? adtMap fuel e]
  | fuel, .ref _ inner _ => by simp only [SymTy.eraseSlotTy]; (conv => rhs; rw [evalHiCarrierCore.eq_def]); exact evalHiCarrierCore_eraseSlotTy krate tyCarriers constVals layouts cd? adtMap fuel inner
  | fuel, .tuple elems => by simp only [SymTy.eraseSlotTy]; (conv => lhs; rw [evalHiCarrierCore.eq_def]); (conv => rhs; rw [evalHiCarrierCore.eq_def]); simp only [map_attach_eq_core, List.map_map, Function.comp_def]; exact congrArg rightProdType (List.map_congr_left fun e he => have := SymTy.mem_tuple_sizeOf_lt he; evalHiCarrierCore_eraseSlotTy krate tyCarriers constVals layouts cd? adtMap fuel e)
  | fuel, .fnPtr inputs output => by
    simp only [SymTy.eraseSlotTy]; (conv => lhs; rw [evalHiCarrierCore.eq_def]); (conv => rhs; rw [evalHiCarrierCore.eq_def]); simp only [map_attach_eq_core, List.map_map, Function.comp_def]
    exact congr (congrArg (· → ·) (congrArg rightProdType (List.map_congr_left fun e he => have := @SymTy.mem_fnPtr_inputs_sizeOf_lt inputs output e he; evalHiCarrierCore_eraseSlotTy krate tyCarriers constVals layouts cd? adtMap fuel e))) (evalHiCarrierCore_eraseSlotTy krate tyCarriers constVals layouts cd? adtMap fuel output)
  | fuel, .adt id rs ts cs trs => by
    simp only [SymTy.eraseSlotTy]; (conv => lhs; rw [evalHiCarrierCore.eq_def]); (conv => rhs; rw [evalHiCarrierCore.eq_def]); simp only [map_attach_eq_core, List.map_map, Function.comp_def]
    have hargs : (ts.map fun x => evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap fuel x.eraseSlotTy) = ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap fuel) :=
      List.map_congr_left fun e he => have := @SymTy.mem_adt_types_sizeOf_lt id rs ts cs trs e he; evalHiCarrierCore_eraseSlotTy krate tyCarriers constVals layouts cd? adtMap fuel e
    rw [hargs]
  | fuel, .traitType tr aid => by
    cases tr with
    | clause _ | selfId => simp only [SymTy.eraseSlotTy, SymTraitRef.eraseSlotRegions]
    | parentClause _ _ | itemClause _ _ _ => simp only [SymTy.eraseSlotTy, SymTraitRef.eraseSlotRegions]; (conv => lhs; rw [evalHiCarrierCore.eq_def]); (conv => rhs; rw [evalHiCarrierCore.eq_def]); simp only [resolveTraitDict?, resolveTraitDict?_eraseSlotRegions]
    | builtinOrAuto tid assocTys =>
      simp only [SymTy.eraseSlotTy, SymTraitRef.eraseSlotRegions, map_attach_snd_eq_core]; (conv => lhs; rw [evalHiCarrierCore.eq_def]); (conv => rhs; rw [evalHiCarrierCore.eq_def]); dsimp only
      rw [findSome?_attach_snd_core (f := fun aid' t => if (aid' == aid) = true then some (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap fuel t) else none),
          findSome?_attach_snd_core (f := fun aid' t => if (aid' == aid) = true then some (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap fuel t) else none)]
      have hfind : ∀ xs : List (AssocTypeId × SymTy), (∀ p ∈ xs, evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap fuel p.2.eraseSlotTy =
          evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap fuel p.2) →
          ((xs.map fun x => (x.1, x.2.eraseSlotTy)).findSome? fun p => if (p.1 == aid) = true then some (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap fuel p.2) else none) =
          (xs.findSome? fun p => if (p.1 == aid) = true then some (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap fuel p.2) else none) := by
        intro xs hxs; induction xs with | nil => rfl | cons p ps ihp =>
          simp only [List.map_cons, List.findSome?_cons]; by_cases heq : p.1 == aid <;> simp only [heq, ↓reduceIte, Bool.false_eq_true]
          · exact congrArg some (hxs p List.mem_cons_self)
          · exact ihp fun q hq => hxs q (List.mem_cons_of_mem _ hq)
      rw [hfind assocTys fun ⟨a, t⟩ ht => have h1 := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht; have : sizeOf t < 1 + tid + sizeOf assocTys := by simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h1; exact h1
        evalHiCarrierCore_eraseSlotTy krate tyCarriers constVals layouts cd? adtMap fuel t]
    | traitImpl implId rs ts cs trs =>
      simp only [SymTy.eraseSlotTy, SymTraitRef.eraseSlotRegions, map_attach_eq_core]; (conv => lhs; rw [evalHiCarrierCore.eq_def]); (conv => rhs; rw [evalHiCarrierCore.eq_def])
      cases fuel with | zero => rfl | succ fuel' =>
        dsimp only
        cases (krate.traitImpls[implId]?).join with | none => rfl | some implDecl =>
          dsimp only; cases implDecl.types.find? (fun p => p.1 == aid) with | none => rfl | some pr =>
            dsimp only; split
            · rename_i symTy _
              have ha := evalHiCarrierCore_eraseSlotTy krate tyCarriers constVals layouts cd? adtMap fuel' (symTy.substGenerics (rs.map fun _ => .erased) (ts.map SymTy.eraseSlotTy) (trs.map SymTraitRef.eraseSlotRegions))
              have hb := evalHiCarrierCore_eraseSlotTy krate tyCarriers constVals layouts cd? adtMap fuel' (symTy.substGenerics rs ts trs)
              rw [← ha, ← hb, eraseSlotTy_substGenerics]
            · rfl
termination_by fuel t => (fuel, sizeOf t)
decreasing_by all_goals (simp_wf; first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; try simp only [SymTy.tuple.sizeOf_spec, SymTy.fnPtr.sizeOf_spec, SymTy.adt.sizeOf_spec] at *; omega))
theorem PolyTyCtx.carrier_eq_of_eraseSlotTy_eq {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) {τ₁ τ₂ : SymTy} (h : τ₁.eraseSlotTy = τ₂.eraseSlotTy) : ctx.carrier τ₁ = ctx.carrier τ₂ := by
  have h1 := evalHiCarrierCore_eraseSlotTy krate ctx.tyCarriers ctx.constVals ctx.layouts (TraitDictTupleAux.get? fd.generics.numTraitClauses ctx.dicts) ctx.adtMap 64 τ₁
  have h2 := evalHiCarrierCore_eraseSlotTy krate ctx.tyCarriers ctx.constVals ctx.layouts (TraitDictTupleAux.get? fd.generics.numTraitClauses ctx.dicts) ctx.adtMap 64 τ₂
  have hc := congrArg ctx.carrier h; simp only [PolyTyCtx.carrier, evalHiCarrier] at h1 h2 hc; exact h1.symm.trans (hc.trans h2)
/-- Key identifying a region-abstraction backward-closure slot (`loan ℓ`, `proj σ ρ`,
    `loanInner ℓ ρ` for nested mutable borrows, or `callWire absId tag idx` for call DAG edges). -/
inductive BackSlotKey where
  | loan (ℓ : LLBC.Loan)
  | proj (σ : SymId) (ρ : RegionVar)
  | loanInner (ℓ : LLBC.Loan) (ρ : RegionVar)
  | callWire (absId : AbsId) (tag : Nat) (idx : Nat)
  deriving DecidableEq, Repr, Inhabited
/-- Key-indexed Layer-1 slot valuation map used to route backward give-back values. -/
abbrev SlotValMap {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) : Type := BackSlotKey → Option (Σ τ : SymTy, ctx.carrier τ)
namespace SlotValMap
section
variable {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
def empty (ctx : PolyTyCtx Eff krate fd) : SlotValMap ctx := fun _ => none
def insert (m : SlotValMap ctx) (k : BackSlotKey) (τ : SymTy) (a : ctx.carrier τ) : SlotValMap ctx := fun k' => if k' == k then some ⟨τ, a⟩ else m k'
def erase (m : SlotValMap ctx) (k : BackSlotKey) : SlotValMap ctx := fun k' => if k' == k then none else m k'
def getTyped? (m : SlotValMap ctx) (k : BackSlotKey) (τ : SymTy) : Option (ctx.carrier τ) :=
  match m k with | none => none | some ⟨τ', a⟩ => if h : τ' = τ then some (cast (congrArg ctx.carrier h) a) else if he : τ'.eraseSlotTy = τ.eraseSlotTy then some (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a) else match τ', τ with
    | .slice e₁, .array e₂ len =>
      if he₂ : e₁.eraseSlotTy = e₂.eraseSlotTy then
        let xs : List (ctx.carrier e₁) := cast (ctx.carrier_slice e₁) a
        if xs.length == len then
          let xs' : List (ctx.carrier e₂) := cast (congrArg List (ctx.carrier_eq_of_eraseSlotTy_eq he₂)) xs
          some (cast (ctx.carrier_array e₂ len).symm xs')
        else none
      else none
    | _, _ => none
def swapLoan (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) : SlotValMap ctx :=
  fun
  | .loan ℓ => if ℓ == ℓ₁ then m (.loan ℓ₂) else if ℓ == ℓ₂ then m (.loan ℓ₁) else m (.loan ℓ)
  | .loanInner ℓ ρ => if ℓ == ℓ₁ then m (.loanInner ℓ₂ ρ) else if ℓ == ℓ₂ then m (.loanInner ℓ₁ ρ) else m (.loanInner ℓ ρ)
  | k => m k
def renameLoan (ℓ_new ℓ_old : LLBC.Loan) (m : SlotValMap ctx) : SlotValMap ctx :=
  if ℓ_new == ℓ_old then m
  else fun
    | .loan ℓ => if ℓ == ℓ_new then m (.loan ℓ_old) else if ℓ == ℓ_old then none else m (.loan ℓ)
    | .loanInner ℓ ρ => if ℓ == ℓ_new then m (.loanInner ℓ_old ρ) else if ℓ == ℓ_old then none else m (.loanInner ℓ ρ)
    | k => m k
def swapSym (σ₁ σ₂ : SymId) (m : SlotValMap ctx) : SlotValMap ctx := fun | .proj σ ρ => if σ == σ₁ then m (.proj σ₂ ρ) else if σ == σ₂ then m (.proj σ₁ ρ) else m (.proj σ ρ) | k => m k
def renameSym (σ_new σ_old : SymId) (m : SlotValMap ctx) : SlotValMap ctx := if σ_new == σ_old then m else fun | .proj σ ρ => if σ == σ_new then m (.proj σ_old ρ) else if σ == σ_old then none else m (.proj σ ρ) | k => m k
end
end SlotValMap
/-- Full runtime symbolic execution environment pairing `vals`, key-indexed `slots`, and `backs`. -/
structure SymExecEnv {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) : Type where
  vals  : SymValEnv ctx
  slots : SlotValMap ctx := fun _ => none
  backs : AbsId → SlotValMap ctx → ITree (termE ⊕ₑ Eff) (SlotValMap ctx) := fun _ m => pure m
namespace SymExecEnv
section
variable {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
def ofVals (Γ : SymValEnv ctx) : SymExecEnv ctx := { vals := Γ }
def empty (ctx : PolyTyCtx Eff krate fd) : SymExecEnv ctx := { vals := SymValEnv.empty ctx }
def withVals (env : SymExecEnv ctx) (f : SymValEnv ctx → SymValEnv ctx) : SymExecEnv ctx := { env with vals := f env.vals }
def insertVal (env : SymExecEnv ctx) (σ : SymId) (τ : SymTy) (a : ctx.carrier τ) : SymExecEnv ctx := { env with vals := env.vals.insert σ τ a }
def insertSlot (env : SymExecEnv ctx) (k : BackSlotKey) (τ : SymTy) (a : ctx.carrier τ) : SymExecEnv ctx := { env with slots := env.slots.insert k τ a }
def insertBack (env : SymExecEnv ctx) (aid : AbsId) (fn : SlotValMap ctx → ITree (termE ⊕ₑ Eff) (SlotValMap ctx)) : SymExecEnv ctx := { env with backs := fun id => if id == aid then fn else env.backs id }
def removeBack (env : SymExecEnv ctx) (aid : AbsId) : SymExecEnv ctx := { env with backs := fun id => if id == aid then (fun m => pure m) else env.backs id }
def composeBacks (env : SymExecEnv ctx) (id₁ id₂ newId : AbsId) : SymExecEnv ctx := let f₁ := env.backs id₁; let f₂ := env.backs id₂; { env with backs := fun id => if id == newId then fun m => do let m₁ ← f₁ m; let m₂ ← f₂ m₁; f₁ m₂ else if id == id₁ || id == id₂ then fun m => pure m else env.backs id }
def renameLoanKey (env : SymExecEnv ctx) (ℓ_new ℓ_old : LLBC.Loan) : SymExecEnv ctx := { env with slots := env.slots.renameLoan ℓ_new ℓ_old, backs := fun id m => do let m' ← env.backs id (m.swapLoan ℓ_new ℓ_old); pure (m'.swapLoan ℓ_new ℓ_old) }
def renameSymBKey (env : SymExecEnv ctx) (σ_new σ_old : SymId) : SymExecEnv ctx := { env with slots := env.slots.renameSym σ_new σ_old, backs := fun id m => do let m' ← env.backs id (m.swapSym σ_new σ_old); pure (m'.swapSym σ_new σ_old) }
end
end SymExecEnv

/-- Resolved `'static` global entry mapping `gid ↦ (ℓ_static, globalSymTy, layer1Val)`. -/
structure StaticGlobalEntry (Eff : Effect.{0}) (krate : Crate) (fd : FunDecl)
    (ctx : PolyTyCtx Eff krate fd) where
  loanId : LLBC.Loan
  symTy  : SymTy
  layer1 : ctx.carrier symTy

/-- Lookup signature for `'static` globals / promoted constants (`PlaceKind.Global`, `RefGlobal`). -/
abbrev StaticGlobalSig (Eff : Effect.{0}) (krate : Crate) (fd : FunDecl)
    (ctx : PolyTyCtx Eff krate fd) : Type :=
  GlobalDeclId → Option (StaticGlobalEntry Eff krate fd ctx)

/-- Well-formedness of `sglob` against `Ω.staticLoans`. -/
def StaticGlobalSigValid {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Ω : SymState)
    (sglob : StaticGlobalSig Eff krate fd ctx) : Prop :=
  ∀ gid entry, sglob gid = some entry →
    Ω.getStaticLoan? entry.loanId = some entry.symTy ∧ entry.symTy.hasBorrows = false

/-- Empty `'static` global signature. -/
def StaticGlobalSig.empty {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) : StaticGlobalSig Eff krate fd ctx :=
  fun _ => none

theorem StaticGlobalSig.empty_valid {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) :
    StaticGlobalSigValid Ω (StaticGlobalSig.empty ctx) := by
  intro _ _ h; cases h

/-! ### Layer-1 Carrier Valuation Judgment (`EvalSymVal`) & Scalar Bridges -/

/-- Convert a `ScalarVal 64` into the Layer-1 carrier of `.scalar s` when types match. -/
def scalarValToCarrier? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (s : ScalarTy) (sv : ScalarVal 64) :
    Option (ctx.carrier (.scalar s)) :=
  match s, sv with
  | .Integer (.Unsigned uty), .unsigned uty' u =>
    if h : uty' = uty then
      some (cast (ctx.carrier_uint uty).symm (h ▸ u))
    else none
  | .Integer (.Signed ity), .signed ity' i =>
    if h : ity' = ity then
      some (cast (ctx.carrier_int ity).symm (h ▸ i))
    else none
  | .Bool, .bool b =>
    some (cast ctx.carrier_bool.symm b)
  | .Char, .char c =>
    some (cast ctx.carrier_char.symm c)
  | _, _ => none

/-- Extract a `ScalarVal 64` from the Layer-1 carrier of `.scalar s`. -/
def carrierToScalarVal? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (s : ScalarTy) (a : ctx.carrier (.scalar s)) :
    Option (ScalarVal 64) :=
  match s with
  | .Integer (.Unsigned uty) =>
    some (.unsigned uty (cast (ctx.carrier_uint uty) a))
  | .Integer (.Signed ity) =>
    some (.signed ity (cast (ctx.carrier_int ity) a))
  | .Bool =>
    some (.bool (cast ctx.carrier_bool a))
  | .Char =>
    some (.char (cast ctx.carrier_char a))
  | .Float _ => none

/-- Extract a `Nat` index from a Layer-1 `Usize` carrier. -/
def usizeCarrierToNat {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd)
    (a : ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))) : Nat :=
  (cast (ctx.carrier_uint .Usize) a).toNat

/-- Convert a `Nat` length to a Layer-1 `Usize` carrier inside `ITree`. -/
def natToUsizeCarrierITree {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (n : Nat) :
    ITree (termE ⊕ₑ Eff) (ctx.carrier (.scalar (.Integer (.Unsigned .Usize)))) :=
  match UScalar.ofNat? 64 .Usize n with
  | some u => pure (cast (ctx.carrier_uint .Usize).symm u)
  | none => Aeneas.ITree.ub "natToUsize overflow"

/-- Convert an `Int` into the Layer-1 carrier of `.scalar (.Integer it)`. -/
def intToIntegerCarrier? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (it : IntegerTy) (n : Int) :
    Option (ctx.carrier (.scalar (.Integer it))) :=
  match it with
  | .Unsigned uty => (UScalar.ofInt? 64 uty n).map fun u => cast (ctx.carrier_uint uty).symm u
  | .Signed ity => (IScalar.ofInt? 64 ity n).map fun i => cast (ctx.carrier_int ity).symm i

/-- Build a `rightProdType` tuple from a heterogeneous list of element carriers. -/
inductive RightProdVal {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    (τs : List SymTy) → ((τ : SymTy) → ctx.carrier τ → Prop) →
    rightProdType (τs.map ctx.carrier) → Prop where
  | nil (R : (τ : SymTy) → ctx.carrier τ → Prop) :
      RightProdVal ctx [] R ()
  | single {τ : SymTy} {R : (τ : SymTy) → ctx.carrier τ → Prop} {a : ctx.carrier τ}
      (ha : R τ a) :
      RightProdVal ctx [τ] R a
  | cons {τ₁ τ₂ : SymTy} {τs : List SymTy}
      {R : (τ : SymTy) → ctx.carrier τ → Prop} {a₁ : ctx.carrier τ₁}
      {rest : rightProdType ((τ₂ :: τs).map ctx.carrier)}
      (ha : R τ₁ a₁) (hrest : RightProdVal ctx (τ₂ :: τs) R rest) :
      RightProdVal ctx (τ₁ :: τ₂ :: τs) R (a₁, rest)

def semIntToConstExpr (n : Int) : ConstExpr :=
  { kind := .Integer { ty := .Unsigned .Usize, value := n }, ty := .Scalar (.Integer (.Unsigned .Usize)) }

def semSubstLLBCConsts (cs : List Int) (ty : Ty) : Ty :=
  if cs.isEmpty then ty
  else substLLBCTy { types := [], constGenerics := cs.map semIntToConstExpr, traitRefs := [], regions := [] } ty

def semIsPackedTypeDecl (td : TypeDecl) : Bool :=
  td.layouts.any (fun (_, lay) =>
    match lay.repr.alignModif with | some (.Pack _) => true | _ => false) ||
  td.monoLayouts.any (fun (_, ls) =>
    ls.any (fun (_, lay) =>
      match lay.repr.alignModif with | some (.Pack _) => true | _ => false))

def semIsOpaqueOrPackedAdt (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "OwnedBox" ||
  td.itemMeta.langItem == some "owned_box" ||
  td.itemMeta.langItem == some "UnsafeCell" ||
  td.itemMeta.langItem == some "unsafe_cell" ||
  td.itemMeta.langItem == some "UnsafePinned" ||
  td.itemMeta.langItem == some "unsafe_pinned" ||
  (!td.itemMeta.isLocal &&
    (td.itemMeta.name == "alloc::boxed::Box" ||
     td.itemMeta.name == "core::cell::UnsafeCell" ||
     td.itemMeta.name == "core::pin::UnsafePinned")) ||
  semIsPackedTypeDecl td

/-- Resolve instantiated field types for variant `vid` (with discriminant `disc?`) of an `.Enum` ADT. -/
def enumAdtVariantFields? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (id : TypeDeclId) (rs : List RegionVar) (ts : List SymTy)
    (cs : List Int) (trs : List SymTraitRef) (vid : VariantId) (disc? : Option Int := none)
    (aliasFuel : Nat := 16) : Option (VariantDecl × List SymTy) := do
  if opaqueAdts.contains id then none
  let td ← (krate.typeDecls[id]?).join
  if semIsOpaqueOrPackedAdt td then none
  if rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
     cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses then
    none
  match td.kind with
  | .Enum variants =>
    let vd ← variants[vid]?
    match disc? with
    | some d => if vd.discriminant.value != d then none
    | none => pure ()
    let rawTys ← SymTy.ofLLBCTyList? krate aliasFuel (vd.fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0
    return (vd, rawTys.map (SymTy.substGenerics rs ts trs))
  | _ => none

/- Declarative Layer-1 valuation judgment `EvalSymVal krate opaqueAdts ctx sglob Ω Γ v τ a`,
   relating symbolic value `v` at `(Ω, Γ)` and type `τ` to Layer-1 value `a : ctx.carrier τ`. -/
mutual
  inductive EvalSymVal {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId := [])
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (Γ : SymValEnv ctx) :
      SymVal → (τ : SymTy) → ctx.carrier τ → Prop where
    | bool (b : Bool) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.bool b) (.scalar .Bool)
          (cast ctx.carrier_bool.symm b)
    | uint (uty : UIntTy) (n : Int) (u : UScalar 64 uty)
        (hu : UScalar.ofInt? 64 uty n = some u) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.int (.Unsigned uty) n) (.scalar (.Integer (.Unsigned uty)))
          (cast (ctx.carrier_uint uty).symm u)
    | sint (ity : IntTy) (n : Int) (i : IScalar 64 ity)
        (hi : IScalar.ofInt? 64 ity n = some i) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.int (.Signed ity) n) (.scalar (.Integer (.Signed ity)))
          (cast (ctx.carrier_int ity).symm i)
    | char (c : Char) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.char c) (.scalar .Char)
          (cast ctx.carrier_char.symm c)
    | fnDef {fp fp' : FnPtr} {rs : List RegionVar}
        (hfp : fp = fp') (heq : ctx.carrier (.fnDef fp' rs) = Unit) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.fnDef fp) (.fnDef fp' rs) (cast heq.symm ())
    | boxDerefPtr {boxPlace : SymPlace} {innerTy innerTy' : SymTy} {rk : RefKind}
        (heqTy : innerTy.eqUpToRegions innerTy' = true)
        (heq : ctx.carrier (.rawPtr innerTy' rk) = Usize) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.boxDerefPtr boxPlace innerTy)
          (.rawPtr innerTy' rk) (cast heq.symm (UScalar.zero (ptrBits := 64) (ty := .Usize)))
    | sym {σ : SymId} {τ' τ : SymTy} {a' : ctx.carrier τ'}
        (hget : Γ σ τ' = some a')
        (heqTy : τ'.eqUpToErasedRegions τ = true)
        (heq : ctx.carrier τ' = ctx.carrier τ) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.sym σ τ') τ (cast heq a')
    | symB {σ : SymId} {τ' τ : SymTy} {a' : ctx.carrier τ'}
        (hget : Γ σ τ' = some a')
        (heqTy : τ'.eqUpToErasedRegions τ = true)
        (heq : ctx.carrier τ' = ctx.carrier τ) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.symB σ τ') τ (cast heq a')
    | box {inner : SymVal} {τ : SymTy} {a : ctx.carrier τ}
        (hinner : EvalSymVal krate opaqueAdts ctx sglob Ω Γ inner τ a) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.box inner) (.box τ)
          (cast (ctx.carrier_box τ).symm a)
    | borrowMut {ℓ : LLBC.Loan} {ρ : RegionVar} {inner : SymVal} {τ : SymTy} {a : ctx.carrier τ}
        (hinner : EvalSymVal krate opaqueAdts ctx sglob Ω Γ inner τ a) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.borrowMut ℓ inner) (.ref ρ τ .Mut)
          (cast (ctx.carrier_ref ρ τ .Mut).symm a)
    | borrowShrLocal {ℓ : LLBC.Loan} {ρ : RegionVar} {ty_b τ : SymTy}
        {t_loan : SymReadTarget} {snap : SymVal} {a : ctx.carrier τ}
        (hfind : findLoanShr? Ω ℓ = some t_loan)
        (ht : t_loan.isHoleTarget = true)
        (hread : t_loan.read? Ω = some (.loanShr ℓ snap))
        (hsnap : EvalSymVal krate opaqueAdts ctx sglob Ω Γ snap τ a) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.borrowShr ℓ ty_b) (.ref ρ τ .Shared)
          (cast (ctx.carrier_ref ρ τ .Shared).symm a)
    | borrowRes {ℓ : LLBC.Loan} {ρ : RegionVar} {ty_b τ : SymTy}
        {t_loan : SymReadTarget} {snap : SymVal} {a : ctx.carrier τ}
        (hfind : findLoanShr? Ω ℓ = some t_loan)
        (ht : t_loan.isHoleTarget = true)
        (hread : t_loan.read? Ω = some (.loanShr ℓ snap))
        (hsnap : EvalSymVal krate opaqueAdts ctx sglob Ω Γ snap τ a) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.borrowRes ℓ ty_b) (.ref ρ τ .Mut)
          (cast (ctx.carrier_ref ρ τ .Mut).symm a)
    | borrowShrStatic {ℓ : LLBC.Loan} {ρ : RegionVar} {ty_b τ : SymTy}
        {gid : GlobalDeclId} {entry : StaticGlobalEntry Eff krate fd ctx}
        (hsglob : sglob gid = some entry) (hloan : entry.loanId = ℓ)
        (heqTy : entry.symTy.eqUpToRegions τ = true)
        (heq : ctx.carrier entry.symTy = ctx.carrier τ) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.borrowShr ℓ ty_b) (.ref ρ τ .Shared)
          (cast ((ctx.carrier_ref ρ τ .Shared).trans heq.symm).symm entry.layer1)
    | loanShr {ℓ : LLBC.Loan} {snap : SymVal} {τ : SymTy} {a : ctx.carrier τ}
        (hsnap : EvalSymVal krate opaqueAdts ctx sglob Ω Γ snap τ a) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.loanShr ℓ snap) τ a
    | array {elemTy elemTy' : SymTy} {es : List SymVal} {len : Nat}
        {elems' : List (ctx.carrier elemTy')}
        (heqTy : elemTy.eqUpToRegions elemTy' = true)
        (hlen : es.length = len)
        (helems : EvalSymValList krate opaqueAdts ctx sglob Ω Γ es elemTy' elems') :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.array elemTy es) (.array elemTy' len)
          (cast (ctx.carrier_array elemTy' len).symm elems')
    | slice {elemTy elemTy' : SymTy} {es : List SymVal}
        {elems' : List (ctx.carrier elemTy')}
        (heqTy : elemTy.eqUpToRegions elemTy' = true)
        (helems : EvalSymValList krate opaqueAdts ctx sglob Ω Γ es elemTy' elems') :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.slice elemTy es) (.slice elemTy')
          (cast (ctx.carrier_slice elemTy').symm elems')
    | arrayAsSlice {elemTy elemTy' : SymTy} {es : List SymVal}
        {elems' : List (ctx.carrier elemTy')}
        (heqTy : elemTy.dagEqUpToErasedRegions elemTy' = true)
        (helems : EvalSymValList krate opaqueAdts ctx sglob Ω Γ es elemTy' elems') :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.array elemTy es) (.slice elemTy')
          (cast (ctx.carrier_slice elemTy').symm elems')
    | sliceAsArray {elemTy elemTy' : SymTy} {es : List SymVal} {len : Nat}
        {elems' : List (ctx.carrier elemTy')}
        (heqTy : elemTy.dagEqUpToErasedRegions elemTy' = true)
        (hlen : es.length = len)
        (helems : EvalSymValList krate opaqueAdts ctx sglob Ω Γ es elemTy' elems') :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.slice elemTy es) (.array elemTy' len)
          (cast (ctx.carrier_array elemTy' len).symm elems')
    | tuple {vs : List SymVal} {τs : List SymTy}
        {tup : rightProdType (τs.map ctx.carrier)}
        {a_tup : ctx.carrier (.tuple τs)}
        (htup : EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ vs τs tup)
        (heq : ctx.carrier (.tuple τs) = rightProdType (τs.map ctx.carrier))
        (ha : a_tup = cast heq.symm tup) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.tuple vs) (.tuple τs) a_tup
    | pattern {v : SymVal} {base : SymTy} {pat : TypePattern} {a : ctx.carrier base}
        (hbase : EvalSymVal krate opaqueAdts ctx sglob Ω Γ v base a)
        (heq : ctx.carrier base = ctx.carrier (.pattern base pat)) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ v (.pattern base pat) (cast heq a)
    | structAdt {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
        {trs : List SymTraitRef} {vs : List SymVal} {fieldTys : List SymTy}
        {tup : rightProdType (fieldTys.map ctx.carrier)}
        {a : ctx.carrier (.adt id rs ts cs trs)}
        (hfields : structAdtFields? krate opaqueAdts id rs ts cs trs ctx.aliasFuel = some (none, fieldTys))
        (htup : EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ vs fieldTys tup)
        (hpack : ctx.adtCodec.packStruct? id rs ts cs trs fieldTys tup = some a) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.tuple vs) (.adt id rs ts cs trs) a
    | enumAdt {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int}
        {trs : List SymTraitRef} {vid : VariantId} {disc : Int} {vs : List SymVal}
        {vd : VariantDecl} {fieldTys : List SymTy}
        {tup : rightProdType (fieldTys.map ctx.carrier)}
        {a : ctx.carrier (.adt id rs ts cs trs)}
        (hfields : enumAdtVariantFields? krate opaqueAdts id rs ts cs trs vid (some disc) ctx.aliasFuel =
          some (vd, fieldTys))
        (htup : EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ vs fieldTys tup)
        (hpack : ctx.adtCodec.packVariant? id rs ts cs trs vid fieldTys tup = some a) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.variant id vid disc vs) (.adt id rs ts cs trs) a

  inductive EvalSymValList {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId := [])
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (Γ : SymValEnv ctx) :
      List SymVal → (elemTy : SymTy) → List (ctx.carrier elemTy) → Prop where
    | nil (elemTy : SymTy) :
        EvalSymValList krate opaqueAdts ctx sglob Ω Γ [] elemTy []
    | cons {v : SymVal} {vs : List SymVal} {elemTy : SymTy}
        {a : ctx.carrier elemTy} {as' : List (ctx.carrier elemTy)}
        (hhd : EvalSymVal krate opaqueAdts ctx sglob Ω Γ v elemTy a)
        (htl : EvalSymValList krate opaqueAdts ctx sglob Ω Γ vs elemTy as') :
        EvalSymValList krate opaqueAdts ctx sglob Ω Γ (v :: vs) elemTy (a :: as')

  inductive EvalSymValTuple {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId := [])
      {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
      (Ω : SymState) (Γ : SymValEnv ctx) :
      List SymVal → (τs : List SymTy) → rightProdType (τs.map ctx.carrier) → Prop where
    | nil :
        EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ [] [] ()
    | single {v : SymVal} {τ : SymTy} {a : ctx.carrier τ}
        (ha : EvalSymVal krate opaqueAdts ctx sglob Ω Γ v τ a) :
        EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ [v] [τ] a
    | cons {v₁ v₂ : SymVal} {vs : List SymVal} {τ₁ τ₂ : SymTy} {τs : List SymTy}
        {a₁ : ctx.carrier τ₁} {tl : rightProdType ((τ₂ :: τs).map ctx.carrier)}
        (hhd : EvalSymVal krate opaqueAdts ctx sglob Ω Γ v₁ τ₁ a₁)
        (htl : EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ (v₂ :: vs) (τ₂ :: τs) tl) :
        EvalSymValTuple krate opaqueAdts ctx sglob Ω Γ (v₁ :: v₂ :: vs) (τ₁ :: τ₂ :: τs) (a₁, tl)
end

/-- Direct deterministic valuation extractor for `.sym σ τ` when type matches `τ`. -/
def symValLookupFn {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (τ : SymTy) :
    SymExecEnv ctx → Option (ctx.carrier τ) :=
  fun env => env.vals σ τ

theorem symValLookupFn_spec {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {σ : SymId} {τ : SymTy}
    (hnoPat : match τ with | .pattern _ _ => False | _ => True := by trivial) :
    ∀ env (a : ctx.carrier τ),
      symValLookupFn ctx σ τ env = some a ↔
      EvalSymVal krate opaqueAdts ctx sglob Ω env.vals (.sym σ τ) τ a := by
  intro env a
  constructor
  · intro h; exact .sym h (by simp [SymTy.eqUpToErasedRegions]) rfl
  · intro h
    cases h with
    | sym hget _ _ => exact hget
    | pattern => cases hnoPat

/-- Direct deterministic valuation extractor for concrete scalar literals. -/
def scalarLiteralValFn? {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (v : SymVal) (τ : SymTy) :
    SymExecEnv ctx → Option (ctx.carrier τ) :=
  fun _ =>
    match v, τ with
    | .bool b, .scalar .Bool => some (cast ctx.carrier_bool.symm b)
    | .int (.Unsigned uty) n, .scalar (.Integer (.Unsigned uty')) =>
      if _h : uty = uty' then
        (UScalar.ofInt? 64 uty' n).map fun u => cast (ctx.carrier_uint uty').symm u
      else none
    | .int (.Signed ity) n, .scalar (.Integer (.Signed ity')) =>
      if _h : ity = ity' then
        (IScalar.ofInt? 64 ity' n).map fun i => cast (ctx.carrier_int ity').symm i
      else none
    | .char c, .scalar .Char => some (cast ctx.carrier_char.symm c)
    | _, _ => none

theorem scalarLiteralValFn?_spec {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω : SymState} {v : SymVal} {τ : SymTy}
    (hscalar : match v, τ with
      | .bool _, .scalar .Bool => True
      | .int (.Unsigned uty) _, .scalar (.Integer (.Unsigned uty')) => uty = uty'
      | .int (.Signed ity) _, .scalar (.Integer (.Signed ity')) => ity = ity'
      | .char _, .scalar .Char => True
      | _, _ => False) :
    ∀ env (a : ctx.carrier τ),
      scalarLiteralValFn? ctx v τ env = some a ↔
      EvalSymVal krate opaqueAdts ctx sglob Ω env.vals v τ a := by
  intro env a
  cases v with
  | bool b =>
    cases τ with
    | scalar s =>
      cases s with
      | Bool =>
        simp [scalarLiteralValFn?]; constructor
        · intro h; subst h; exact .bool b
        · intro h; cases h; rfl
      | _ => simp at hscalar
    | _ => simp at hscalar
  | int it n =>
    cases τ with
    | scalar s =>
      cases s with
      | Integer it' =>
        cases it with
        | Unsigned _ => cases it' with
          | Unsigned _ =>
            dsimp only at hscalar; subst hscalar
            simp only [scalarLiteralValFn?, ↓reduceDIte, Option.map_eq_some_iff]
            constructor
            · rintro ⟨u, hu, rfl⟩; exact .uint _ n u hu
            · intro h; cases h with | uint _ _ u hu => exact ⟨u, hu, rfl⟩
          | Signed _ => simp at hscalar
        | Signed _ => cases it' with
          | Unsigned _ => simp at hscalar
          | Signed _ =>
            dsimp only at hscalar; subst hscalar
            simp only [scalarLiteralValFn?, ↓reduceDIte, Option.map_eq_some_iff]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact .sint _ n i hi
            · intro h; cases h with | sint _ _ i hi => exact ⟨i, hi, rfl⟩
      | _ => simp at hscalar
    | _ => simp at hscalar
  | char c =>
    cases τ with
    | scalar s =>
      cases s with
      | Char =>
        simp [scalarLiteralValFn?]; constructor
        · intro h; subst h; exact .char c
        · intro h; cases h; rfl
      | _ => simp at hscalar
    | _ => simp at hscalar
  | _ => simp at hscalar

/-- Project a list of Layer-1 values into a `rightProdType` tuple (`ParamTuple` / `Tuple`). -/
def rightProdOfList {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    (τs : List SymTy) → ((τ : SymTy) → Option (ctx.carrier τ)) →
    Option (rightProdType (τs.map ctx.carrier))
  | [], _ => some ()
  | [τ], f => f τ
  | τ₁ :: τ₂ :: rest, f => do
    let a₁ ← f τ₁
    let tl ← rightProdOfList ctx (τ₂ :: rest) f
    return (a₁, tl)

/-- Unpack a `rightProdType` tuple into a `SymValEnv` binder list along `τs`. -/
def unpackRightProd {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) :
    (τs : List SymTy) → rightProdType (τs.map ctx.carrier) →
    List (Σ τ : SymTy, ctx.carrier τ)
  | [], _ => []
  | [τ], a => [⟨τ, a⟩]
  | τ₁ :: τ₂ :: rest, (a₁, tl) => ⟨τ₁, a₁⟩ :: unpackRightProd ctx (τ₂ :: rest) tl

/-! ### `[G-BoxDerefPtr]` Anti-Dangling Guard & `[G-PlaceMentionBounds]` Bounds Guard -/

/-- Collect all `boxPlace`s of live `.boxDerefPtr boxPlace _` values inside `v`. -/
def boxDerefPtrPlacesInVal : SymVal → List SymPlace
  | .boxDerefPtr boxPlace _ => [boxPlace]
  | .borrowMut _ inner | .loanShr _ inner | .box inner => boxDerefPtrPlacesInVal inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.flatMap fun ⟨f, hf⟩ =>
      have := list_mem_sizeOf_lt hf
      boxDerefPtrPlacesInVal f
  | _ => []
termination_by v => sizeOf v

/-- All live `.boxDerefPtr` target places anywhere in `Ω.locals` or `Ω.anons`. -/
def SymState.allBoxDerefPtrPlaces (Ω : SymState) : List SymPlace :=
  Ω.locals.toList.flatMap (fun (_, s) =>
    match s with | .dead _ => [] | .live v => boxDerefPtrPlacesInVal v) ++
  Ω.anons.toList.flatMap (fun (_, v) => boxDerefPtrPlacesInVal v)

/-- `[G-BoxDerefPtr]` state invariant (`[P1-6]`): every live `.boxDerefPtr bp _`
    must still resolve to a live `.box inner` in `Ω` (blocks `Reorg`/`StateRel` UAF). -/
def SymState.boxDerefPtrsAlive (Ω : SymState) : Prop :=
  ∀ bp ∈ Ω.allBoxDerefPtrPlaces, ∃ hb inner, ResolvePlace Ω bp hb ∧ hb.read? Ω = some (.box inner)

theorem SymState.boxDerefPtrsAlive_of_nil {Ω : SymState}
    (h : Ω.allBoxDerefPtrPlaces = []) : Ω.boxDerefPtrsAlive := by
  intro bp hmem; rw [h] at hmem; cases hmem

/-- Computable checker for `SymState.boxDerefPtrsAlive`. -/
def SymState.checkBoxDerefPtrsAlive (Ω : SymState) (fuel : Nat := 16) : Bool :=
  Ω.allBoxDerefPtrPlaces.all fun bp =>
    match resolvePlace? Ω bp fuel with
    | some hb => match hb.read? Ω with | some (.box _) => true | _ => false
    | none => false

theorem SymState.checkBoxDerefPtrsAlive_sound {Ω : SymState} {fuel : Nat}
    (h : Ω.checkBoxDerefPtrsAlive fuel = true) : Ω.boxDerefPtrsAlive := by
  intro bp hmem
  have hall := List.all_eq_true.mp h bp hmem
  cases hres : resolvePlace? Ω bp fuel with
  | none => simp [hres] at hall
  | some hb =>
    simp only [hres] at hall
    cases hread : hb.read? Ω with
    | none => simp [hread] at hall
    | some v =>
      cases v with
      | box inner => exact ⟨hb, inner, resolvePlace?_sound hres, hread⟩
      | _ => simp [hread] at hall

/-- Whether `p` accesses strictly inside `boxPlace`'s `.box` deref payload without
    overwriting or moving the `Box` pointer itself. -/
def SymPlace.isStrictBoxDerefPayloadOf (p boxPlace : SymPlace) : Bool :=
  p.root == boxPlace.root &&
  p.proj.length > boxPlace.proj.length &&
  p.proj.take boxPlace.proj.length == boxPlace.proj &&
  p.proj[boxPlace.proj.length]? == some .deref

/-- `[G-BoxDerefPtr]` Anti-Dangling Guard:
    returns `true` iff NO live `.boxDerefPtr boxPlace _` in `Ω.locals` / `Ω.anons` has
    `boxPlace` equal to, a prefix of, or sharing the root local with `p`, EXCEPT when
    `p` goes strictly inside `boxPlace`'s `.box` deref payload. -/
def noAliasedBoxDerefPtr (Ω : SymState) (p : SymPlace) : Bool :=
  Ω.allBoxDerefPtrPlaces.all fun boxPlace =>
    !(p.root == boxPlace.root && !p.isStrictBoxDerefPayloadOf boxPlace)

theorem noAliasedBoxDerefPtr_of_root_ne {Ω : SymState} {p : SymPlace}
    (h : ∀ boxPlace ∈ Ω.allBoxDerefPtrPlaces, p.root ≠ boxPlace.root) :
    noAliasedBoxDerefPtr Ω p = true := by
  simp only [noAliasedBoxDerefPtr, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne]
  intro bp hbp
  exact Or.inl (h bp hbp)

theorem noAliasedBoxDerefPtr_deref_self (boxPlace : SymPlace) :
    (boxPlace.push .deref).isStrictBoxDerefPayloadOf boxPlace = true := by
  simp [SymPlace.isStrictBoxDerefPayloadOf, SymPlace.push]

theorem noAliasedBoxDerefPtr_rejects_alias {Ω : SymState} {p boxPlace : SymPlace}
    (hmem : boxPlace ∈ Ω.allBoxDerefPtrPlaces)
    (hroot : p.root = boxPlace.root)
    (hnopayload : p.isStrictBoxDerefPayloadOf boxPlace = false) :
    noAliasedBoxDerefPtr Ω p = false := by
  simp only [noAliasedBoxDerefPtr, List.all_eq_false]
  exact ⟨boxPlace, hmem, by simp [hroot, hnopayload]⟩

/-- Strip trailing `.field _ 0` projections from `Box<T>` (`b.0` / `b.0.0`) to recover `boxPlace`. -/
def stripBoxInnerField0Proj (p : SymPlace) : SymPlace :=
  let rec stripRev : List SymProjElem → List SymProjElem
    | .field _ 0 :: rest => stripRev rest
    | other => other
  { p with proj := (stripRev p.proj.reverse).reverse }

/-- `[G-PlaceMentionBounds]` Index & Subslice Bounds Obligation along `sp`:
    every `.index` / `.subslice` step along `sp.proj` must resolve within the container's length
    (both before and after the last `.deref`). -/
inductive PlaceProjBoundsOk (Ω : SymState) (spRoot : SymPlace) :
    List SymProjElem → List SymProjElem → Prop where
  | nil (pref : List SymProjElem) :
      PlaceProjBoundsOk Ω spRoot pref []
  | stepNonIndex (pref rest : List SymProjElem) (e : SymProjElem)
      (hnot : (match e with | .index _ _ | .subslice _ _ _ => false | _ => true) = true)
      (hrest : PlaceProjBoundsOk Ω spRoot (pref ++ [e]) rest) :
      PlaceProjBoundsOk Ω spRoot pref (e :: rest)
  | stepIndex (pref rest : List SymProjElem) (idx? : Option Nat) (fromEnd : Bool)
      (t : SymReadTarget) (v : SymVal) (len i : Nat)
      (hread : ResolvePlaceRead Ω { spRoot with proj := pref } t)
      (hval : t.isHoleTarget = true → ∃ v', t.read? Ω = some v' ∧ v'.stripLoans = v)
      (hlen : (match v with | .array _ es | .slice _ es => some es.length | _ => none) = some len)
      (hidx : resolveIndex? idx? fromEnd len = some i)
      (hrest : PlaceProjBoundsOk Ω spRoot (pref ++ [.index idx? fromEnd]) rest) :
      PlaceProjBoundsOk Ω spRoot pref (.index idx? fromEnd :: rest)
  | stepSubslice (pref rest : List SymProjElem) (from? to? : Option Nat) (fromEnd : Bool)
      (t : SymReadTarget) (v : SymVal) (len iFrom iTo : Nat)
      (hread : ResolvePlaceRead Ω { spRoot with proj := pref } t)
      (hval : t.isHoleTarget = true → ∃ v', t.read? Ω = some v' ∧ v'.stripLoans = v)
      (hlen : (match v with | .array _ es | .slice _ es => some es.length | _ => none) = some len)
      (hfrom : from? = some iFrom) (hto : to? = some iTo)
      (hbnd : if fromEnd then iFrom + iTo ≤ len else iFrom ≤ iTo ∧ iTo ≤ len)
      (hrest : PlaceProjBoundsOk Ω spRoot (pref ++ [.subslice from? to? fromEnd]) rest) :
      PlaceProjBoundsOk Ω spRoot pref (.subslice from? to? fromEnd :: rest)

/-- `[G-PlaceMentionBounds]` Combined Guard:
    verifies BOTH deref-prefix initialization (`PlaceDerefPrefixInit Ω sp`) AND
    all `.index` / `.subslice` bounds obligations along `sp.proj`. -/
def PlaceBoundsOk (Ω : SymState) (sp : SymPlace) : Prop :=
  PlaceDerefPrefixInit Ω sp ∧ PlaceProjBoundsOk Ω { sp with proj := [] } [] sp.proj

theorem PlaceBoundsOk.of_no_index {Ω : SymState} {sp : SymPlace}
    (hpref : PlaceDerefPrefixInit Ω sp)
    (hno : ∀ e ∈ sp.proj, (match e with | .index _ _ | .subslice _ _ _ => false | _ => true) = true) :
    PlaceBoundsOk Ω sp := by
  refine ⟨hpref, ?_⟩
  have aux : ∀ pref suff : List SymProjElem,
      (∀ e ∈ suff, (match e with | .index _ _ | .subslice _ _ _ => false | _ => true) = true) →
      PlaceProjBoundsOk Ω { sp with proj := [] } pref suff := by
    intro pref suff hs
    induction suff generalizing pref with
    | nil => exact .nil pref
    | cons e es ih =>
      exact .stepNonIndex pref es e (hs e (.head _)) (ih (pref ++ [e]) (fun x hx => hs x (.tail _ hx)))
  exact aux [] sp.proj hno

end ValuationAndGuards

/-! ## Section 2: `EvalPlace`, `EvalOperand`, & `EvalRval` -/

section PlaceOperandRval

/-- Look up the `SymTy` of a local in `Ω` (from `.dead ty` or `.live v` via `v.ty?`). -/
def SymState.localSymTy? (Ω : SymState) (x : LocalId) : Option SymTy :=
  (Ω.getLocal? x).bind LocalSlot.ty?

/-- Look up the `SymTy` of an LLBC `Place` via `SymTy.ofLLBCTy?` + `RegionVar.normalizeSig`. -/
def placeSymTy? (krate : Crate) (aliasFuel : Nat) (pl : MiniRust.LLBC.Place) : Option SymTy :=
  (SymTy.ofLLBCTy? krate aliasFuel pl.ty).map (·.substRegion RegionVar.normalizeSig)

/-- Check whether `krate.traitImpls` contains a non-negative `Copy` impl for ADT `id`. -/
def hasCopyTraitImpl (krate : Crate) (id : TypeDeclId) : Bool :=
  krate.traitImpls.any fun
    | none => false
    | some implDecl =>
      !implDecl.isNegative &&
      (match (krate.traitDecls[implDecl.traitId]?).join with
       | some trd => trd.itemMeta.langItem == some "copy" || trd.itemMeta.diagnosticItem? == some "Copy"
       | none => false) &&
      (match implDecl.implTypeArgs with
       | .Adt tref :: _ => tref.id == id
       | _ => false)

/-- Check whether `τ` is a `Copy` type in `krate`/`ctx` (used by `Operand.Copy` and `Repeat`). -/
def SymTy.isCopyable {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (τ : SymTy) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match τ with
    | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .never => true
    | .ref _ _ .Shared => true
    | .ref _ _ .Mut | .box _ => false
    | .pattern base _ => base.isCopyable krate opaqueAdts ctx fuel'
    | .array elem _ => elem.isCopyable krate opaqueAdts ctx fuel'
    | .slice _ => false
    | .tuple elems => elems.all (·.isCopyable krate opaqueAdts ctx fuel')
    | .adt id rs ts cs trs =>
      if opaqueAdts.contains id then false
      else match (krate.typeDecls[id]?).join with
        | none => false
        | some td =>
          if semIsOpaqueOrPackedAdt td then false
          else if rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
                  cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses then false
          else if !(hasCopyTraitImpl krate id || ctx.copyOracle (.adt id rs ts cs trs)) then false
          else match td.kind with
            | .Struct fields =>
              match SymTy.ofLLBCTyList? krate ctx.aliasFuel
                  (fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 with
              | some rawTys =>
                (rawTys.map (SymTy.substGenerics rs ts trs)).all (·.isCopyable krate opaqueAdts ctx fuel')
              | none => false
            | .Enum variants =>
              variants.all fun vd =>
                match SymTy.ofLLBCTyList? krate ctx.aliasFuel
                    (vd.fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 with
                | some rawTys =>
                  (rawTys.map (SymTy.substGenerics rs ts trs)).all (·.isCopyable krate opaqueAdts ctx fuel')
                | none => false
            | _ => false
    | .typeVar vid => ctx.copyOracle (.typeVar vid)
    | .traitType tr aid => ctx.copyOracle (.traitType tr aid)

/- Refresh every `.sym σ τ` inside a copyable value `v` with a fresh `.sym σ' τ`, preserving
   `UniqueSym` across `Operand.Copy` and extending `Γ` with `(σ' ↦ Γ σ τ)`. -/
mutual
  inductive RefreshCopyVal {Eff : Effect.{0}} (krate : Crate) {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) :
      SymVal → SymVal → List SymId → (SymValEnv ctx → SymValEnv ctx) → Prop where
    | leafPlain {v : SymVal}
        (hleaf : (match v with
          | .bool _ | .int _ _ | .char _ | .fnDef _ | .boxDerefPtr _ _
          | .borrowShr _ _ | .borrowFake _ => true
          | _ => false) = true) :
        RefreshCopyVal krate ctx Ω v v [] id
    | sym {σ σ_new : SymId} {τ : SymTy}
        (hfresh : Ω.SymFresh σ_new) :
        RefreshCopyVal krate ctx Ω (.sym σ τ) (.sym σ_new τ) [σ_new]
          (fun Γ => match Γ σ τ with | some a => Γ.insert σ_new τ a | none => Γ)
    | tuple {fs fs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
        (hlist : RefreshCopyValList krate ctx Ω fs fs' newSyms upd) :
        RefreshCopyVal krate ctx Ω (.tuple fs) (.tuple fs') newSyms upd
    | variant {tyId : TypeDeclId} {vid : VariantId} {disc : Int}
        {fs fs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
        (hlist : RefreshCopyValList krate ctx Ω fs fs' newSyms upd) :
        RefreshCopyVal krate ctx Ω (.variant tyId vid disc fs) (.variant tyId vid disc fs') newSyms upd
    | array {elemTy : SymTy} {es es' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
        (hlist : RefreshCopyValList krate ctx Ω es es' newSyms upd) :
        RefreshCopyVal krate ctx Ω (.array elemTy es) (.array elemTy es') newSyms upd

  inductive RefreshCopyValList {Eff : Effect.{0}} (krate : Crate) {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) :
      List SymVal → List SymVal → List SymId → (SymValEnv ctx → SymValEnv ctx) → Prop where
    | nil : RefreshCopyValList krate ctx Ω [] [] [] id
    | cons {v v' : SymVal} {vs vs' : List SymVal}
        {ns₁ ns₂ : List SymId} {u₁ u₂ : SymValEnv ctx → SymValEnv ctx}
        (hhd : RefreshCopyVal krate ctx Ω v v' ns₁ u₁)
        (htl : RefreshCopyValList krate ctx Ω vs vs' ns₂ u₂)
        (hdisj : ∀ s ∈ ns₁, s ∉ ns₂) :
        RefreshCopyValList krate ctx Ω (v :: vs) (v' :: vs') (ns₁ ++ ns₂) (u₂ ∘ u₁)
end

/-- Read the symbolic value behind a `SymReadTarget` (handling holes, `'static` loans, and globals). -/
inductive ReadTargetVal {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) : SymReadTarget → SymVal → SymTy → Prop where
  | hole {t : SymReadTarget} {v_raw v : SymVal} {τ : SymTy}
      (ht : t.isHoleTarget = true) (hread : t.read? Ω = some v_raw)
      (hstrip : v_raw.stripLoans = v)
      (hty : valMatchesErasedTy krate opaqueAdts v τ = true) :
      ReadTargetVal krate opaqueAdts ctx sglob Ω t v τ
  | staticLoan {ℓ : LLBC.Loan} {ty : SymTy} {gid : GlobalDeclId}
      {entry : StaticGlobalEntry Eff krate fd ctx} {v : SymVal}
      (hstat : Ω.getStaticLoan? ℓ = some ty)
      (hsglob : sglob gid = some entry)
      (hloan : entry.loanId = ℓ)
      (hty : entry.symTy = ty)
      (hm : valMatchesErasedTy krate opaqueAdts v ty = true)
      (hval : ∀ Γ, EvalSymVal krate opaqueAdts ctx sglob Ω Γ v ty (cast (congrArg ctx.carrier hty) entry.layer1)) :
      ReadTargetVal krate opaqueAdts ctx sglob Ω (.staticLoan ℓ ty []) v ty
  | globalBase {gid : GlobalDeclId} {entry : StaticGlobalEntry Eff krate fd ctx} {v : SymVal}
      (hsglob : sglob gid = some entry)
      (hm : valMatchesErasedTy krate opaqueAdts v entry.symTy = true)
      (hval : ∀ Γ, EvalSymVal krate opaqueAdts ctx sglob Ω Γ v entry.symTy entry.layer1) :
      ReadTargetVal krate opaqueAdts ctx sglob Ω (.global gid []) v entry.symTy

/-- Parameterized `MiniRust.LLBC.Place` expression evaluation given an operand evaluator `evalOp`. -/
inductive EvalPlaceExprWith {Eff : Effect.{0}} (krate : Crate)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (evalOp : SymState → Operand → SymVal → (τ : SymTy) → SymState →
      (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) → Prop) :
    SymState → MiniRust.LLBC.Place → SymPlace → SymState →
    (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop where
  | local (Ω : SymState) (x : LocalId) (ty : Ty) :
      EvalPlaceExprWith krate ctx evalOp Ω
        { kind := .Local x, ty } (.ofLocal x) Ω (fun env => pure env)
  | global (Ω : SymState) (gid : GlobalDeclId) (gs : GenericArgs) (ty : Ty) :
      EvalPlaceExprWith krate ctx evalOp Ω
        { kind := .Global gid gs, ty } (.ofGlobal gid) Ω (fun env => pure env)
  | deref {Ω Ω' : SymState} (base : MiniRust.LLBC.Place) (ty : Ty) (sp : SymPlace)
      (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
      (hbase : EvalPlaceExprWith krate ctx evalOp Ω base sp Ω' it) :
      EvalPlaceExprWith krate ctx evalOp Ω
        { kind := .Projection base .Deref, ty } (sp.push .deref) Ω' it
  | field {Ω Ω' : SymState} (base : MiniRust.LLBC.Place) (vid? : Option VariantId)
      (fid : FieldId) (ty : Ty) (sp : SymPlace)
      (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
      (hbase : EvalPlaceExprWith krate ctx evalOp Ω base sp Ω' it) :
      EvalPlaceExprWith krate ctx evalOp Ω
        { kind := .Projection base (.Field vid? fid), ty } (sp.push (.field vid? fid)) Ω' it
  | index {Ω Ω₁ Ω₂ : SymState} {base : MiniRust.LLBC.Place} {offsetOp : Operand}
      {fromEnd : Bool} {ty : Ty} {sp : SymPlace}
      {it_base : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {v_idx : SymVal} {idx? : Option Nat}
      {it_idx : SymExecEnv ctx → ITree (termE ⊕ₑ Eff)
        (SymExecEnv ctx × ctx.carrier (.scalar (.Integer (.Unsigned .Usize))))}
      (hbase : EvalPlaceExprWith krate ctx evalOp Ω base sp Ω₁ it_base)
      (hidxOp : evalOp Ω₁ offsetOp v_idx (.scalar (.Integer (.Unsigned .Usize))) Ω₂ it_idx)
      (hidxNat : idx? = (match v_idx with | .int _ n => if 0 ≤ n then some n.toNat else none | _ => none)) :
      EvalPlaceExprWith krate ctx evalOp Ω
        { kind := .Projection base (.Index offsetOp fromEnd), ty } (sp.push (.index idx? fromEnd)) Ω₂
        (fun env => do
          let env₁ ← it_base env
          let (env₂, _) ← it_idx env₁
          pure env₂)
  | subslice {Ω Ω₁ Ω₂ Ω₃ : SymState} {base : MiniRust.LLBC.Place} {fromOp toOp : Operand}
      {fromEnd : Bool} {ty : Ty} {sp : SymPlace}
      {it_base : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {v_from v_to : SymVal} {from? to? : Option Nat}
      {it_from : SymExecEnv ctx → ITree (termE ⊕ₑ Eff)
        (SymExecEnv ctx × ctx.carrier (.scalar (.Integer (.Unsigned .Usize))))}
      {it_to : SymExecEnv ctx → ITree (termE ⊕ₑ Eff)
        (SymExecEnv ctx × ctx.carrier (.scalar (.Integer (.Unsigned .Usize))))}
      (hbase : EvalPlaceExprWith krate ctx evalOp Ω base sp Ω₁ it_base)
      (hfrom : evalOp Ω₁ fromOp v_from (.scalar (.Integer (.Unsigned .Usize))) Ω₂ it_from)
      (hto : evalOp Ω₂ toOp v_to (.scalar (.Integer (.Unsigned .Usize))) Ω₃ it_to)
      (hfNat : from? = (match v_from with | .int _ n => if 0 ≤ n then some n.toNat else none | _ => none))
      (htNat : to? = (match v_to with | .int _ n => if 0 ≤ n then some n.toNat else none | _ => none)) :
      EvalPlaceExprWith krate ctx evalOp Ω
        { kind := .Projection base (.Subslice fromOp toOp fromEnd), ty }
        (sp.push (.subslice from? to? fromEnd)) Ω₃
        (fun env => do
          let env₁ ← it_base env
          let (env₂, _) ← it_from env₁
          let (env₃, _) ← it_to env₂
          pure env₃)
  | ptrMetadata {Ω Ω' : SymState} (base : MiniRust.LLBC.Place) (ty : Ty) (sp : SymPlace)
      (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
      (hbase : EvalPlaceExprWith krate ctx evalOp Ω base sp Ω' it) :
      EvalPlaceExprWith krate ctx evalOp Ω
        { kind := .Projection base .PtrMetadata, ty } (sp.push .ptrMetadata) Ω' it

/-- Parameterized `Operand` (`Copy`, `Move`, `Const`) evaluation given a place evaluator `evalPl`. -/
inductive EvalOperandWith {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (evalPl : SymState → MiniRust.LLBC.Place → SymPlace → SymState →
      (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop) :
    SymState → Operand → SymVal → (τ : SymTy) → SymState →
    (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) → Prop where
  | copy {Ω Ω_pl : SymState} {pl : MiniRust.LLBC.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {v v_copy : SymVal} {τ : SymTy} {newSyms : List SymId}
      {upd : SymValEnv ctx → SymValEnv ctx}
      (valOf : SymExecEnv ctx → Option (ctx.carrier τ))
      (hexpr : evalPl Ω pl sp Ω_pl it_pl)
      (hbounds : PlaceBoundsOk Ω_pl sp)
      (hres : ResolvePlaceRead Ω_pl sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω_pl t v τ)
      (htyPl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧ τ.eqUpToRegions ty_pl = true)
      (hnoLoans : v.hasLoans = false)
      (hnoMut : v.hasMutOrResBorrows = false)
      (hnoBot : v.hasNoBot = true)
      (hcopyTy : τ.isCopyable krate opaqueAdts ctx = true)
      (hrefresh : RefreshCopyVal krate ctx Ω_pl v v_copy newSyms upd)
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω_pl env.vals v τ a) :
      EvalOperandWith krate opaqueAdts ctx sglob evalPl Ω (.Copy pl) v_copy τ Ω_pl
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁.withVals upd, a)
          | none => Aeneas.ITree.ub "missing sym val")
  | copyStatic {Ω Ω_pl : SymState} {pl : MiniRust.LLBC.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {gid : GlobalDeclId} {entry : StaticGlobalEntry Eff krate fd ctx}
      {σ_new : SymId}
      (hexpr : evalPl Ω pl sp Ω_pl it_pl)
      (hbounds : PlaceBoundsOk Ω_pl sp)
      (hres : ResolvePlaceRead Ω_pl sp t)
      (ht : (t = .staticLoan entry.loanId entry.symTy [] ∧
              Ω_pl.getStaticLoan? entry.loanId = some entry.symTy) ∨ t = .global gid [])
      (hsglob : sglob gid = some entry)
      (htyPl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧
        entry.symTy.eqUpToRegions ty_pl = true)
      (hcopyTy : entry.symTy.isCopyable krate opaqueAdts ctx = true)
      (hfresh : Ω_pl.SymFresh σ_new) :
      EvalOperandWith krate opaqueAdts ctx sglob evalPl Ω (.Copy pl)
        (.sym σ_new entry.symTy) entry.symTy Ω_pl
        (fun env => do
          let env₁ ← it_pl env
          pure (env₁.insertVal σ_new entry.symTy entry.layer1, entry.layer1))
  | move {Ω Ω_pl Ω' : SymState} {pl : MiniRust.LLBC.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h : SymHole} {v : SymVal} {τ : SymTy}
      (valOf : SymExecEnv ctx → Option (ctx.carrier τ))
      (hexpr : evalPl Ω pl sp Ω_pl it_pl)
      (hbounds : PlaceBoundsOk Ω_pl sp)
      (hres : ResolvePlace Ω_pl sp h)
      (hbox : noAliasedBoxDerefPtr Ω_pl sp = true)
      (hnotInShr : h.insideLoanShr = false)
      (hread : h.read? Ω_pl = some v)
      (hnoLoans : v.hasLoans = false)
      (hnoBot : v.srHasNoBot = true)
      (hnoIgn : v.hasIgnored = false)
      (hty : placeSymTy? krate ctx.aliasFuel pl = some τ)
      (htym : valMatchesErasedTy krate opaqueAdts v τ = true)
      (hwrite : h.write? Ω_pl (.bot τ) = some Ω')
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω_pl env.vals v τ a) :
      EvalOperandWith krate opaqueAdts ctx sglob evalPl Ω (.Move pl) v τ Ω'
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁, a)
          | none => Aeneas.ITree.ub "missing sym val")
  | constBool {Ω : SymState} (b : Bool) (ty : Ty) :
      EvalOperandWith krate opaqueAdts ctx sglob evalPl Ω (.Const ⟨.Bool b, ty⟩)
        (.bool b) (.scalar .Bool) Ω
        (fun env => pure (env, cast ctx.carrier_bool.symm b))
  | constUInt {Ω : SymState} (uty : UIntTy) (n : Int) (ty : Ty) (u : UScalar 64 uty)
      (hu : UScalar.ofInt? 64 uty n = some u) :
      EvalOperandWith krate opaqueAdts ctx sglob evalPl Ω
        (.Const ⟨.Integer { ty := .Unsigned uty, value := n }, ty⟩)
        (.int (.Unsigned uty) n) (.scalar (.Integer (.Unsigned uty))) Ω
        (fun env => pure (env, cast (ctx.carrier_uint uty).symm u))
  | constSInt {Ω : SymState} (ity : IntTy) (n : Int) (ty : Ty) (i : IScalar 64 ity)
      (hi : IScalar.ofInt? 64 ity n = some i) :
      EvalOperandWith krate opaqueAdts ctx sglob evalPl Ω
        (.Const ⟨.Integer { ty := .Signed ity, value := n }, ty⟩)
        (.int (.Signed ity) n) (.scalar (.Integer (.Signed ity))) Ω
        (fun env => pure (env, cast (ctx.carrier_int ity).symm i))
  | constChar {Ω : SymState} (c : Char) (ty : Ty) :
      EvalOperandWith krate opaqueAdts ctx sglob evalPl Ω (.Const ⟨.Char c, ty⟩)
        (.char c) (.scalar .Char) Ω
        (fun env => pure (env, cast ctx.carrier_char.symm c))
  | constFn {Ω : SymState} (fp : FnPtr) (ty : Ty) (rs : List RegionVar)
      (heq : ctx.carrier (.fnDef fp rs) = Unit) :
      EvalOperandWith krate opaqueAdts ctx sglob evalPl Ω (.Const ⟨.FnDef fp, ty⟩)
        (.fnDef fp) (.fnDef fp rs) Ω
        (fun env => pure (env, cast heq.symm ()))
  | constUnit {Ω : SymState} (ty : Ty) :
      EvalOperandWith krate opaqueAdts ctx sglob evalPl Ω (.Const ⟨.Adt none [], ty⟩)
        (.tuple []) .unit Ω
        (fun env => pure (env, cast ctx.carrier_unit.symm ()))
  | constRefGlobal {Ω : SymState} (gid : GlobalDeclId) (gs : GenericArgs) (ty : Ty)
      (entry : StaticGlobalEntry Eff krate fd ctx)
      (hsglob : sglob gid = some entry)
      (hstat : Ω.getStaticLoan? entry.loanId = some entry.symTy) :
      EvalOperandWith krate opaqueAdts ctx sglob evalPl Ω (.Const ⟨.RefGlobal gid gs, ty⟩)
        (.borrowShr entry.loanId entry.symTy) (.ref .erased entry.symTy .Shared) Ω
        (fun env => pure (env, cast (ctx.carrier_ref .erased entry.symTy .Shared).symm entry.layer1))
  | constStr {Ω : SymState} (s : String) (ty : Ty) (ℓ : LLBC.Loan)
      {gid : GlobalDeclId} {entry : StaticGlobalEntry Eff krate fd ctx}
      (hsglob : sglob gid = some entry)
      (hloan : entry.loanId = ℓ)
      (hty : entry.symTy = .slice (.scalar (.Integer (.Unsigned .U8))))
      (hstat : Ω.getStaticLoan? ℓ = some (.slice (.scalar (.Integer (.Unsigned .U8)))))
      (hbytes : (cast (ctx.carrier_slice (.scalar (.Integer (.Unsigned .U8))))
        (cast (congrArg ctx.carrier hty) entry.layer1)).map
        (fun u => (cast (ctx.carrier_uint .U8) u).val.toNat) = s.toUTF8.toList.map UInt8.toNat) :
      EvalOperandWith krate opaqueAdts ctx sglob evalPl Ω (.Const ⟨.Str s, ty⟩)
        (.borrowShr ℓ (.slice (.scalar (.Integer (.Unsigned .U8)))))
        (.ref .erased (.slice (.scalar (.Integer (.Unsigned .U8)))) .Shared) Ω
        (fun env => pure (env,
          cast (ctx.carrier_ref .erased (.slice (.scalar (.Integer (.Unsigned .U8)))) .Shared).symm
            (cast (congrArg ctx.carrier hty) entry.layer1)))

/-- Fuel-indexed `EvalPlaceExpr` / `EvalOperand` step tying the knot without `mutual` kernel checks. -/
def EvalPlaceExprAt {Eff : Effect.{0}} (krate : Crate)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (opaqueAdts : List TypeDeclId) :
    Nat → SymState → MiniRust.LLBC.Place → SymPlace → SymState →
    (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop
  | 0, _, _, _, _, _ => False
  | n + 1, Ω, pl, sp, Ω', it =>
    EvalPlaceExprWith krate ctx
      (fun Ω₁ op v τ Ω₂ it' =>
        EvalOperandWith krate opaqueAdts ctx sglob (EvalPlaceExprAt krate ctx sglob opaqueAdts n)
          Ω₁ op v τ Ω₂ it')
      Ω pl sp Ω' it

/-- Fuel-indexed `Operand` evaluation at `n`. -/
def EvalOperandAt {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (n : Nat) (Ω : SymState) (op : Operand) (v : SymVal) (τ : SymTy) (Ω' : SymState)
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) : Prop :=
  EvalOperandWith krate opaqueAdts ctx sglob (EvalPlaceExprAt krate ctx sglob opaqueAdts n)
    Ω op v τ Ω' it

/-- Fuel-complete `MiniRust.LLBC.Place` evaluation in `(Ω, env)`. -/
def EvalPlaceExpr {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (pl : MiniRust.LLBC.Place) (sp : SymPlace) (Ω' : SymState)
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) : Prop :=
  ∃ n, EvalPlaceExprAt krate ctx sglob opaqueAdts n Ω pl sp Ω' it

/-- Fuel-complete `Operand` evaluation (`Copy`, `Move`, `Const`) in `(Ω, env)`. -/
def EvalOperand {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (op : Operand) (v : SymVal) (τ : SymTy) (Ω' : SymState)
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) : Prop :=
  ∃ n, EvalOperandAt krate opaqueAdts ctx sglob n Ω op v τ Ω' it

theorem EvalPlaceExpr.local {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    (Ω : SymState) (x : LocalId) (ty : Ty) :
    EvalPlaceExpr krate opaqueAdts ctx sglob Ω { kind := .Local x, ty } (.ofLocal x) Ω (fun env => pure env) :=
  ⟨1, .local Ω x ty⟩

theorem EvalPlaceExpr.global {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    (Ω : SymState) (gid : GlobalDeclId) (gs : GenericArgs) (ty : Ty) :
    EvalPlaceExpr krate opaqueAdts ctx sglob Ω { kind := .Global gid gs, ty } (.ofGlobal gid) Ω (fun env => pure env) :=
  ⟨1, .global Ω gid gs ty⟩

theorem EvalOperand.constBool {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    (Ω : SymState) (b : Bool) (ty : Ty) :
    EvalOperand krate opaqueAdts ctx sglob Ω (.Const ⟨.Bool b, ty⟩)
      (.bool b) (.scalar .Bool) Ω (fun env => pure (env, cast ctx.carrier_bool.symm b)) :=
  ⟨0, .constBool b ty⟩

theorem EvalOperand.move {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω_pl Ω' : SymState} {pl : MiniRust.LLBC.Place} {sp : SymPlace}
    {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {h : SymHole} {v : SymVal} {τ : SymTy}
    (valOf : SymExecEnv ctx → Option (ctx.carrier τ))
    (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω_pl it_pl)
    (hbounds : PlaceBoundsOk Ω_pl sp)
    (hres : ResolvePlace Ω_pl sp h)
    (hbox : noAliasedBoxDerefPtr Ω_pl sp = true)
    (hnotInShr : h.insideLoanShr = false)
    (hread : h.read? Ω_pl = some v)
    (hnoLoans : v.hasLoans = false)
    (hnoBot : v.srHasNoBot = true)
    (hnoIgn : v.hasIgnored = false)
    (hty : placeSymTy? krate ctx.aliasFuel pl = some τ)
    (htym : valMatchesErasedTy krate opaqueAdts v τ = true)
    (hwrite : h.write? Ω_pl (.bot τ) = some Ω')
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω_pl env.vals v τ a) :
    EvalOperand krate opaqueAdts ctx sglob Ω (.Move pl) v τ Ω'
      (fun env => do
        let env₁ ← it_pl env
        match valOf env₁ with
        | some a => pure (env₁, a)
        | none => Aeneas.ITree.ub "missing sym val") :=
  let ⟨n, hn⟩ := hexpr
  ⟨n, .move valOf hn hbounds hres hbox hnotInShr hread hnoLoans hnoBot hnoIgn hty htym hwrite hval⟩

/-- Evaluate a list of `Operand`s left-to-right. -/
inductive EvalOperands {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx) :
    SymState → List Operand → List SymVal → (τs : List SymTy) → SymState →
    (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))) → Prop where
  | nil (Ω : SymState) :
      EvalOperands krate opaqueAdts ctx sglob Ω [] [] [] Ω (fun env => pure (env, ()))
  | single {Ω Ω₁ : SymState} {op : Operand} {v : SymVal} {τ : SymTy}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
      (hop : EvalOperand krate opaqueAdts ctx sglob Ω op v τ Ω₁ it) :
      EvalOperands krate opaqueAdts ctx sglob Ω [op] [v] [τ] Ω₁ it
  | cons {Ω Ω₁ Ω₂ : SymState} {op₁ op₂ : Operand} {ops : List Operand}
      {v₁ v₂ : SymVal} {vs : List SymVal} {τ₁ τ₂ : SymTy} {τs : List SymTy}
      {it₁ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ₁)}
      {it₂ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType ((τ₂ :: τs).map ctx.carrier))}
      (hop : EvalOperand krate opaqueAdts ctx sglob Ω op₁ v₁ τ₁ Ω₁ it₁)
      (hrest : EvalOperands krate opaqueAdts ctx sglob Ω₁ (op₂ :: ops) (v₂ :: vs) (τ₂ :: τs) Ω₂ it₂) :
      EvalOperands krate opaqueAdts ctx sglob Ω (op₁ :: op₂ :: ops) (v₁ :: v₂ :: vs) (τ₁ :: τ₂ :: τs) Ω₂
        (fun env => do
          let (env₁, a₁) ← it₁ env
          let (env₂, tl) ← it₂ env₁
          pure (env₂, (a₁, tl)))

def unwrapBoxField0Place : MiniRust.LLBC.Place → MiniRust.LLBC.Place
  | { kind := .Projection base (.Field _ 0), .. } => unwrapBoxField0Place base
  | p => p

def llbcPlaceToBoxSymPlace? : MiniRust.LLBC.Place → Option SymPlace
  | { kind := .Local x, .. } => some (.ofLocal x)
  | { kind := .Global gid _, .. } => some (.ofGlobal gid)
  | { kind := .Projection base .Deref, .. } => (llbcPlaceToBoxSymPlace? base).map (·.push .deref)
  | { kind := .Projection base (.Field v? fid), .. } => (llbcPlaceToBoxSymPlace? base).map (·.push (.field v? fid))
  | _ => none

/-- Extract `Box` `SymPlace` and inner `SymTy` for `Cast("BoxDerefTransmute")`
    (requires `Operand.Copy` and at least one peeled `.Field _ 0` inner-pointer projection). -/
def extractBoxPlaceAndTy? (krate : Crate) (aliasFuel : Nat) (op : Operand) :
    Option (MiniRust.LLBC.Place × SymPlace × SymTy) :=
  match op with
  | .Copy { kind := .Projection base (.Field _ 0), .. } =>
    let boxPl := unwrapBoxField0Place base
    match placeSymTy? krate aliasFuel boxPl with
    | some (.box innerTy) => (llbcPlaceToBoxSymPlace? boxPl).map fun sp => (boxPl, sp, innerTy)
    | _ => none
  | _ => none

def listOfRightProdReplicate {α : Type} : (n : Nat) → rightProdType (List.replicate n α) → List α
  | 0, _ => []
  | 1, a => [a]
  | n + 2, (a, tl) => a :: listOfRightProdReplicate (n + 1) tl

/-- Evaluate `Rvalue` in `(Ω, env)` returning `(v, τ, Ω', it)` (covers all 6 `BorrowKind`s,
    `BoxDerefTransmute`, `Unsize`, `OverflowMode`, `Div/Rem` UB, `Aggregate`, `Discriminant`, `Len`). -/
inductive EvalRval {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx) :
    SymState → Rvalue → SymVal → (τ : SymTy) → SymState →
    (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) → Prop where
  | use {Ω Ω' : SymState} {op : Operand} {wr : Bool} {v : SymVal} {τ : SymTy}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
      (hop : EvalOperand krate opaqueAdts ctx sglob Ω op v τ Ω' it) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Use op wr) v τ Ω' it
  | refSharedAlloc {Ω Ω₁ Ω' : SymState} {pl : MiniRust.LLBC.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h : SymHole} {v : SymVal} {ty : SymTy} {ρ : RegionVar} {ℓ : LLBC.Loan}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h)
      (hphys : h.hasPhysicalPlace = true)
      (hnotInShr : h.insideLoanShr = false)
      (hread : h.read? Ω₁ = some v)
      (htyPl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true)
      (htym : valMatchesErasedTy krate opaqueAdts v ty = true)
      (hnotLoanShr : v.isLoanShr = false)
      (hnoLoans : v.hasLoans = false)
      (hnoBot : v.srHasNoBot = true)
      (hnoRes : v.hasResBorrow = false)
      (hnoIgn : v.hasIgnored = false)
      (hnoSymB : v.hasNoSymB = true)
      (hfresh : Ω₁.LoanFresh ℓ)
      (hwrite : h.write? Ω₁ (.loanShr ℓ v) = some Ω')
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v ty a) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Ref pl .Shared)
        (.borrowShr ℓ ty) (.ref ρ ty .Shared) Ω'
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁, cast (ctx.carrier_ref ρ ty .Shared).symm a)
          | none => Aeneas.ITree.ub "missing sym val")
  | refSharedReuse {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal} {ty : SymTy} {ρ : RegionVar}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (ht : t.isHoleTarget = true)
      (hread : t.read? Ω₁ = some (.loanShr ℓ snap))
      (htyPl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true)
      (htym : valMatchesErasedTy krate opaqueAdts snap ty = true)
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals snap ty a) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Ref pl .Shared)
        (.borrowShr ℓ ty) (.ref ρ ty .Shared) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁, cast (ctx.carrier_ref ρ ty .Shared).symm a)
          | none => Aeneas.ITree.ub "missing sym val")
  | refSharedStatic {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {gid : GlobalDeclId} {entry : StaticGlobalEntry Eff krate fd ctx}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp (.global gid []))
      (hsglob : sglob gid = some entry)
      (hstat : Ω₁.getStaticLoan? entry.loanId = some entry.symTy) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Ref pl .Shared)
        (.borrowShr entry.loanId entry.symTy) (.ref .erased entry.symTy .Shared) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          pure (env₁, cast (ctx.carrier_ref .erased entry.symTy .Shared).symm entry.layer1))
  | refMut {Ω Ω₁ Ω' : SymState} {pl : MiniRust.LLBC.Place} {bk : BorrowKind} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h : SymHole} {v : SymVal} {ty : SymTy} {ρ : RegionVar} {ℓ : LLBC.Loan}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hbk : bk = .Mut ∨ bk = .UniqueImmutable)
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h)
      (hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
      (hphys : h.hasPhysicalPlace = true)
      (hnotInShr : h.insideLoanShr = false)
      (hread : h.read? Ω₁ = some v)
      (htyPl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true)
      (htym : valMatchesErasedTy krate opaqueAdts v ty = true)
      (hnoLoans : v.hasLoans = false)
      (hnoBot : v.srHasNoBot = true)
      (hnoRes : v.hasResBorrow = false)
      (hnoIgn : v.hasIgnored = false)
      (hfresh : Ω₁.LoanFresh ℓ)
      (hwrite : h.write? Ω₁ (.loanMut ℓ ty) = some Ω')
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v ty a) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Ref pl bk)
        (.borrowMut ℓ v) (.ref ρ ty .Mut) Ω'
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁, cast (ctx.carrier_ref ρ ty .Mut).symm a)
          | none => Aeneas.ITree.ub "missing sym val")
  | refTwoPhase {Ω Ω₁ Ω' : SymState} {pl : MiniRust.LLBC.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h : SymHole} {v : SymVal} {ty : SymTy} {ρ : RegionVar} {ℓ : LLBC.Loan}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h)
      (hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
      (hphys : h.hasPhysicalPlace = true)
      (hnotInShr : h.insideLoanShr = false)
      (hread : h.read? Ω₁ = some v)
      (htyPl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true)
      (htym : valMatchesErasedTy krate opaqueAdts v ty = true)
      (hnotLoanShr : v.isLoanShr = false)
      (hnoLoans : v.hasLoans = false)
      (hnoBot : v.srHasNoBot = true)
      (hnoRes : v.hasResBorrow = false)
      (hnoIgn : v.hasIgnored = false)
      (hfresh : Ω₁.LoanFresh ℓ)
      (hwrite : h.write? Ω₁ (.loanShr ℓ v) = some Ω')
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v ty a) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Ref pl .TwoPhaseMut)
        (.borrowRes ℓ ty) (.ref ρ ty .Mut) Ω'
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁, cast (ctx.carrier_ref ρ ty .Mut).symm a)
          | none => Aeneas.ITree.ub "missing sym val")
  | refFake {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Place} {bk : BorrowKind} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {v : SymVal} {ty : SymTy}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hbk : bk = .Shallow ∨ bk = .Fake)
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t v ty)
      (htyPl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true)
      (htym : valMatchesErasedTy krate opaqueAdts v ty = true)
      (hinit : v.srHasNoBot = true)
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v ty a) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Ref pl bk)
        (.borrowFake ty) (.ref .erased ty .Shared) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁, cast (ctx.carrier_ref .erased ty .Shared).symm a)
          | none => Aeneas.ITree.ub "missing sym val")
  | unaryScalar {Ω Ω₁ : SymState} {unop : UnOp} {op : Operand}
      {v : SymVal} {s_in s_out : ScalarTy} {σ_out : SymId}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar s_in))}
      (hop : EvalOperand krate opaqueAdts ctx sglob Ω op v (.scalar s_in) Ω₁ it_op)
      (hunop : unop = .Not ∨ (∃ m, unop = .Neg m) ∨ unop = .Cast (.Scalar s_out))
      (hs_eq : match unop with | .Cast (.Scalar dst) => s_out = dst | _ => s_out = s_in)
      (hfresh : Ω₁.SymFresh σ_out) :
      EvalRval krate opaqueAdts ctx sglob Ω (.UnaryOp unop op)
        (.sym σ_out (.scalar s_out)) (.scalar s_out) Ω₁
        (fun env => do
          let (env₁, a_in) ← it_op env
          match carrierToScalarVal? ctx s_in a_in with
          | none => Aeneas.ITree.ub "unaryScalar input mismatch"
          | some sv_in =>
            let sv_out ← evalIntUnOpITree unop sv_in
            match scalarValToCarrier? ctx s_out sv_out with
            | none => Aeneas.ITree.ub "unaryScalar output mismatch"
            | some a_out => pure (env₁.insertVal σ_out (.scalar s_out) a_out, a_out))
  | boxDerefTransmute {Ω : SymState} {kind : CastKind} {op : Operand}
      {boxPl : MiniRust.LLBC.Place} {boxSp : SymPlace} {innerTy : SymTy} {rk : RefKind}
      {h_box : SymHole} {inner : SymVal}
      (hkind : kind = .Other "BoxDerefTransmute" ∨
        ∃ t, kind = .Transmute t ∧
          (SymTy.ofLLBCTy? krate ctx.aliasFuel t 0).map (·.substRegion RegionVar.normalizeSig) =
            some (.rawPtr innerTy rk))
      (hext : extractBoxPlaceAndTy? krate ctx.aliasFuel op = some (boxPl, boxSp, innerTy))
      (hbounds : PlaceBoundsOk Ω boxSp)
      (hres : ResolvePlace Ω boxSp h_box)
      (hbox : h_box.read? Ω = some (.box inner))
      (heq : ctx.carrier (.rawPtr innerTy rk) = Usize) :
      EvalRval krate opaqueAdts ctx sglob Ω (.UnaryOp (.Cast kind) op)
        (.boxDerefPtr boxSp innerTy) (.rawPtr innerTy rk) Ω
        (fun env => pure (env, cast heq.symm (UScalar.zero (ptrBits := 64) (ty := .Usize))))
  | unsizeArrayShr {Ω Ω₁ : SymState} {target : Ty} {umeta : UnsizingMetadata} {path : List Nat}
      {op : Operand} {ℓ : LLBC.Loan} {ρ : RegionVar} {elemTy : SymTy} {len : Nat}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.ref ρ (.array elemTy len) .Shared))}
      (hop : EvalOperand krate opaqueAdts ctx sglob Ω op
        (.borrowShr ℓ (.array elemTy len)) (.ref ρ (.array elemTy len) .Shared) Ω₁ it_op) :
      EvalRval krate opaqueAdts ctx sglob Ω (.UnaryOp (.Cast (.Unsize target umeta path)) op)
        (.borrowShr ℓ (.slice elemTy)) (.ref ρ (.slice elemTy) .Shared) Ω₁
        (fun env => do
          let (env₁, a) ← it_op env
          have h1 : ctx.carrier (.ref ρ (.array elemTy len) .Shared) = List (ctx.carrier elemTy) := by
            rw [ctx.carrier_ref, ctx.carrier_array]
          have h2 : ctx.carrier (.ref ρ (.slice elemTy) .Shared) = List (ctx.carrier elemTy) := by
            rw [ctx.carrier_ref, ctx.carrier_slice]
          pure (env₁, cast (h1.trans h2.symm) a))
  | unsizeArrayMut {Ω Ω₁ : SymState} {target : Ty} {umeta : UnsizingMetadata} {path : List Nat}
      {op : Operand} {ℓ : LLBC.Loan} {ρ : RegionVar} {elemTy : SymTy} {len : Nat} {es : List SymVal}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.ref ρ (.array elemTy len) .Mut))}
      (hop : EvalOperand krate opaqueAdts ctx sglob Ω op
        (.borrowMut ℓ (.array elemTy es)) (.ref ρ (.array elemTy len) .Mut) Ω₁ it_op) :
      EvalRval krate opaqueAdts ctx sglob Ω (.UnaryOp (.Cast (.Unsize target umeta path)) op)
        (.borrowMut ℓ (.slice elemTy es)) (.ref ρ (.slice elemTy) .Mut) Ω₁
        (fun env => do
          let (env₁, a) ← it_op env
          have h1 : ctx.carrier (.ref ρ (.array elemTy len) .Mut) = List (ctx.carrier elemTy) := by
            rw [ctx.carrier_ref, ctx.carrier_array]
          have h2 : ctx.carrier (.ref ρ (.slice elemTy) .Mut) = List (ctx.carrier elemTy) := by
            rw [ctx.carrier_ref, ctx.carrier_slice]
          pure (env₁, cast (h1.trans h2.symm) a))
  | binaryScalar {Ω Ω₁ Ω₂ : SymState} {binop : BinOp} {lhsOp rhsOp : Operand}
      {v_l v_r : SymVal} {s_l s_r s_out : ScalarTy} {σ_out : SymId}
      {it_l : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar s_l))}
      {it_r : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar s_r))}
      (hlhs : EvalOperand krate opaqueAdts ctx sglob Ω lhsOp v_l (.scalar s_l) Ω₁ it_l)
      (hrhs : EvalOperand krate opaqueAdts ctx sglob Ω₁ rhsOp v_r (.scalar s_r) Ω₂ it_r)
      (hnotChk : binop ≠ .AddChecked ∧ binop ≠ .SubChecked ∧ binop ≠ .MulChecked ∧ binop ≠ .Offset)
      (hfresh : Ω₂.SymFresh σ_out) :
      EvalRval krate opaqueAdts ctx sglob Ω (.BinaryOp binop lhsOp rhsOp)
        (.sym σ_out (.scalar s_out)) (.scalar s_out) Ω₂
        (fun env => do
          let (env₁, a_l) ← it_l env
          let (env₂, a_r) ← it_r env₁
          match carrierToScalarVal? ctx s_l a_l, carrierToScalarVal? ctx s_r a_r with
          | some sv_l, some sv_r =>
            let sv_out ← evalIntBinOpITree binop sv_l sv_r
            match scalarValToCarrier? ctx s_out sv_out with
            | none => Aeneas.ITree.ub "binaryScalar output mismatch"
            | some a_out => pure (env₂.insertVal σ_out (.scalar s_out) a_out, a_out)
          | _, _ => Aeneas.ITree.ub "binaryScalar input mismatch")
  | binaryChecked {Ω Ω₁ Ω₂ : SymState} {binop : BinOp} {lhsOp rhsOp : Operand}
      {v_l v_r : SymVal} {ity : IntegerTy} {σ_v σ_ov : SymId}
      {it_l : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar (.Integer ity)))}
      {it_r : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar (.Integer ity)))}
      (hchk : binop = .AddChecked ∨ binop = .SubChecked ∨ binop = .MulChecked)
      (hlhs : EvalOperand krate opaqueAdts ctx sglob Ω lhsOp v_l (.scalar (.Integer ity)) Ω₁ it_l)
      (hrhs : EvalOperand krate opaqueAdts ctx sglob Ω₁ rhsOp v_r (.scalar (.Integer ity)) Ω₂ it_r)
      (hfresh_v : Ω₂.SymFresh σ_v) (hfresh_ov : Ω₂.SymFresh σ_ov) (hne : σ_v ≠ σ_ov)
      (heqProd : ctx.carrier (.tuple [.scalar (.Integer ity), .scalar .Bool]) =
        (ctx.carrier (.scalar (.Integer ity)) × ctx.carrier (.scalar .Bool))) :
      EvalRval krate opaqueAdts ctx sglob Ω (.BinaryOp binop lhsOp rhsOp)
        (.tuple [.sym σ_v (.scalar (.Integer ity)), .sym σ_ov (.scalar .Bool)])
        (.tuple [.scalar (.Integer ity), .scalar .Bool]) Ω₂
        (fun env => do
          let (env₁, a_l) ← it_l env
          let (env₂, a_r) ← it_r env₁
          match carrierToScalarVal? ctx (.Integer ity) a_l, carrierToScalarVal? ctx (.Integer ity) a_r with
          | some sv_l, some sv_r =>
            let sv_out ← evalIntBinOpITree binop sv_l sv_r
            match sv_out with
            | .intWithOverflow _ity' val ov =>
              match scalarValToCarrier? ctx (.Integer ity) val.toScalarVal with
              | some a_v =>
                let a_ov := cast ctx.carrier_bool.symm ov
                let env₃ := (env₂.insertVal σ_v (.scalar (.Integer ity)) a_v).insertVal σ_ov (.scalar .Bool) a_ov
                pure (env₃, cast heqProd.symm (a_v, a_ov))
              | none => Aeneas.ITree.ub "binaryChecked output mismatch"
            | _ => Aeneas.ITree.ub "binaryChecked kind mismatch"
          | _, _ => Aeneas.ITree.ub "binaryChecked input mismatch")
  | aggregateTuple {Ω Ω' : SymState} {tref : TypeDeclRef} {ops : List Operand}
      {vs : List SymVal} {τs : List SymTy}
      {it_ops : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
      (htup : ∃ ar, tref.builtin = some (.Tuple ar))
      (hops : EvalOperands krate opaqueAdts ctx sglob Ω ops vs τs Ω' it_ops)
      (heq : ctx.carrier (.tuple τs) = rightProdType (τs.map ctx.carrier)) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Aggregate (.Adt tref none none) ops)
        (.tuple vs) (.tuple τs) Ω'
        (fun env => do
          let (env', tup) ← it_ops env
          pure (env', cast heq.symm tup))
  | aggregateStruct {Ω Ω' : SymState} {tref : TypeDeclRef} {ops : List Operand}
      {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {fieldTys : List SymTy} {vs : List SymVal}
      {it_ops : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (fieldTys.map ctx.carrier))}
      (hbuiltin : tref.builtin = none)
      (hnotOp : opaqueAdts.contains tref.id = false)
      (hadtTy : (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) =
        some (.adt tref.id rs ts cs trs))
      (hfields : structAdtFields? krate opaqueAdts tref.id rs ts cs trs ctx.aliasFuel = some (none, fieldTys))
      (hops : EvalOperands krate opaqueAdts ctx sglob Ω ops vs fieldTys Ω' it_ops) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Aggregate (.Adt tref none none) ops)
        (.tuple vs) (.adt tref.id rs ts cs trs) Ω'
        (fun env => do
          let (env', tup) ← it_ops env
          match ctx.adtCodec.packStruct? tref.id rs ts cs trs fieldTys tup with
          | some a => pure (env', a)
          | none => Aeneas.ITree.ub "packStruct failed")
  | aggregateEnum {Ω Ω' : SymState} {tref : TypeDeclRef} {vid : VariantId} {ops : List Operand}
      {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {vd : VariantDecl} {fieldTys : List SymTy} {vs : List SymVal}
      {it_ops : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (fieldTys.map ctx.carrier))}
      (hbuiltin : tref.builtin = none)
      (hnotOp : opaqueAdts.contains tref.id = false)
      (hadtTy : (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) =
        some (.adt tref.id rs ts cs trs))
      (hfields : enumAdtVariantFields? krate opaqueAdts tref.id rs ts cs trs vid none ctx.aliasFuel =
        some (vd, fieldTys))
      (hops : EvalOperands krate opaqueAdts ctx sglob Ω ops vs fieldTys Ω' it_ops) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Aggregate (.Adt tref (some vid) none) ops)
        (.variant tref.id vid vd.discriminant.value vs) (.adt tref.id rs ts cs trs) Ω'
        (fun env => do
          let (env', tup) ← it_ops env
          match ctx.adtCodec.packVariant? tref.id rs ts cs trs vid fieldTys tup with
          | some a => pure (env', a)
          | none => Aeneas.ITree.ub "packVariant failed")
  | aggregateArray {Ω Ω' : SymState} {llbcElem : Ty} {lenConst : ConstExpr}
      {ops : List Operand} {vs : List SymVal} {elemTy : SymTy} {len : Nat}
      {it_ops : SymExecEnv ctx → ITree (termE ⊕ₑ Eff)
        (SymExecEnv ctx × rightProdType ((List.replicate len elemTy).map ctx.carrier))}
      (hlen : ops.length = len)
      (hops : EvalOperands krate opaqueAdts ctx sglob Ω ops vs (List.replicate len elemTy) Ω' it_ops) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Aggregate (.Array llbcElem lenConst) ops)
        (.array elemTy vs) (.array elemTy len) Ω'
        (fun env => do
          let (env', tup) ← it_ops env
          have heq : (List.replicate len elemTy).map ctx.carrier = List.replicate len (ctx.carrier elemTy) :=
            List.map_replicate
          pure (env', cast (ctx.carrier_array elemTy len).symm
            (listOfRightProdReplicate len (cast (congrArg rightProdType heq) tup))))
  | discriminantConcrete {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {tyId : TypeDeclId} {vid : VariantId} {disc : Int} {fs : List SymVal}
      {adtTy : SymTy} {it : IntegerTy} {a_d : ctx.carrier (.scalar (.Integer it))}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t (.variant tyId vid disc fs) adtTy)
      (hval : intToIntegerCarrier? ctx it disc = some a_d) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Discriminant pl)
        (.int it disc) (.scalar (.Integer it)) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          pure (env₁, a_d))
  | discriminantSym {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {v : SymVal} {σ : SymId}
      {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {it : IntegerTy} {σ_d : SymId}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t v (.adt id rs ts cs trs))
      (hsym : v = .sym σ (.adt id rs ts cs trs) ∨ v = .symB σ (.adt id rs ts cs trs))
      (hfresh : Ω₁.SymFresh σ_d) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Discriminant pl)
        (.sym σ_d (.scalar (.Integer it))) (.scalar (.Integer it)) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          match env₁.vals σ (.adt id rs ts cs trs) with
          | none => Aeneas.ITree.ub "missing sym enum"
          | some a_enum =>
            match ctx.adtCodec.unpackVariant? id rs ts cs trs a_enum with
            | none => Aeneas.ITree.ub "invalid enum variant"
            | some (_vid, disc, _) =>
              match intToIntegerCarrier? ctx it disc with
              | none => Aeneas.ITree.ub "invalid discriminant scalar"
              | some a_d =>
                pure (env₁.insertVal σ_d (.scalar (.Integer it)) a_d, a_d))
  | lenArray {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Place} {llbcTy : Ty} {sz? : Option ConstExpr}
      {sp : SymPlace} {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {v : SymVal} {elemTy : SymTy} {len : Nat}
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t v (.array elemTy len)) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Len pl llbcTy sz?)
        (.int (.Unsigned .Usize) len) (.scalar (.Integer (.Unsigned .Usize))) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          let a_len ← natToUsizeCarrierITree ctx len
          pure (env₁, a_len))
  | lenSlice {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Place} {llbcTy : Ty} {sz? : Option ConstExpr}
      {sp : SymPlace} {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {v : SymVal} {elemTy : SymTy} {σ_len : SymId}
      (valOf : SymExecEnv ctx → Option (ctx.carrier (.slice elemTy)))
      (hexpr : EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t v (.slice elemTy))
      (hfresh : Ω₁.SymFresh σ_len)
      (hval : ∀ env (a : ctx.carrier (.slice elemTy)),
        valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v (.slice elemTy) a) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Len pl llbcTy sz?)
        (.sym σ_len (.scalar (.Integer (.Unsigned .Usize)))) (.scalar (.Integer (.Unsigned .Usize))) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | none => Aeneas.ITree.ub "missing sym slice"
          | some a =>
            let xs : List (ctx.carrier elemTy) := cast (ctx.carrier_slice elemTy) a
            let a_len ← natToUsizeCarrierITree ctx xs.length
            pure (env₁.insertVal σ_len (.scalar (.Integer (.Unsigned .Usize))) a_len, a_len))
  | repeatArray {Ω Ω' : SymState} {op : Operand} {llbcElem : Ty} {cnt : ConstExpr}
      {v : SymVal} {elemTy : SymTy} {n : Nat} {vs : List SymVal}
      {upd : SymValEnv ctx → SymValEnv ctx}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier elemTy)}
      (hop : EvalOperand krate opaqueAdts ctx sglob Ω op v elemTy Ω' it_op)
      (hcnt : constNatVal? cnt = some n)
      (hcopy : (n ≤ 1 ∧ vs = List.replicate n v ∧ upd = id) ∨
        (elemTy.isCopyable krate opaqueAdts ctx = true ∧
          ∃ newSyms, RefreshCopyValList krate ctx Ω' (List.replicate n v) vs newSyms upd)) :
      EvalRval krate opaqueAdts ctx sglob Ω (.Repeat op llbcElem cnt)
        (.array elemTy vs) (.array elemTy n) Ω'
        (fun env => do
          let (env', a) ← it_op env
          pure (env'.withVals upd, cast (ctx.carrier_array elemTy n).symm (List.replicate n a)))
  | shallowInitBox {Ω Ω' : SymState} {op : Operand} {llbcTy : Ty} {v : SymVal} {innerTy : SymTy}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier innerTy)}
      (hop : EvalOperand krate opaqueAdts ctx sglob Ω op v innerTy Ω' it_op) :
      EvalRval krate opaqueAdts ctx sglob Ω (.ShallowInitBox op llbcTy)
        (.box v) (.box innerTy) Ω'
        (fun env => do
          let (env', a) ← it_op env
          pure (env', cast (ctx.carrier_box innerTy).symm a))

end PlaceOperandRval

end Aeneas.Sym
