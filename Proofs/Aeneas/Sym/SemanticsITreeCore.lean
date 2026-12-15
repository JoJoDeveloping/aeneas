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
@[simp] theorem carrier_pattern (base : SymTy) (pat : TcbTypePattern) :
    ctx.carrier (.pattern base pat) = ctx.carrier base := by
  simp only [carrier, evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
@[simp] theorem carrier_fnDef (fp : TcbFnPtr) (rs : List RegionVar) :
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

/-- Symbolic valuation environment `Γ` mapping `(σ, τ)` (and dynamic `'static` loans `(ℓ, τ)`)
    to Layer-1 carriers `ctx.carrier τ`. -/
structure SymValEnv {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) : Type where
  sym  : (σ : SymId) → (τ : SymTy) → Option (ctx.carrier τ) := fun _ _ => none
  stat : (ℓ : LLBC.Loan) → (τ : SymTy) → Option (ctx.carrier τ) := fun _ _ => none

instance {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} :
    CoeFun (SymValEnv ctx) (fun _ => (σ : SymId) → (τ : SymTy) → Option (ctx.carrier τ)) :=
  ⟨SymValEnv.sym⟩

namespace SymValEnv

/-- Empty symbolic valuation environment. -/
def empty {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) : SymValEnv ctx :=
  {}

/-- Bind `(σ, τ) ↦ a` in `Γ.sym` (preserving `Γ.stat`). -/
def insert {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx)
    (σ : SymId) (τ : SymTy) (a : ctx.carrier τ) : SymValEnv ctx :=
  { Γ with
    sym := fun σ' τ' =>
      if h : σ' = σ ∧ τ' = τ then some (cast (congrArg ctx.carrier h.2.symm) a)
      else Γ.sym σ' τ' }

/-- Bind dynamic `'static` loan `(ℓ, τ) ↦ a` in `Γ.stat` (preserving `Γ.sym`). -/
def insertStat {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx)
    (ℓ : LLBC.Loan) (τ : SymTy) (a : ctx.carrier τ) : SymValEnv ctx :=
  { Γ with
    stat := fun ℓ' τ' =>
      if h : ℓ' = ℓ ∧ τ' = τ then some (cast (congrArg ctx.carrier h.2.symm) a)
      else Γ.stat ℓ' τ' }

/-- Alias `σ_new ↦ Γ.sym σ` across all `SymTy` (preserving `Γ.stat`). -/
def aliasSym {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx)
    (σ σ_new : SymId) : SymValEnv ctx :=
  { Γ with sym := fun σ' τ₀ => if σ' == σ_new then Γ.sym σ τ₀ else Γ.sym σ' τ₀ }

/-- Alias `σ_new ↦ Γ.sym σ` ONLY at types matching `τ` up to region erasure
    (plus `.array et₀ len` when `τ = .slice et`), leaving all unrelated types untouched. -/
def aliasSymTyped {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx)
    (σ : SymId) (τ : SymTy) (σ_new : SymId) : SymValEnv ctx :=
  { Γ with
    sym := fun σ' τ₀ =>
      if σ' == σ_new then
        if τ.eqUpToErasedRegions τ₀ ||
           (match τ, τ₀ with
            | .slice et, .array et₀ _ => et.eqUpToErasedRegions et₀
            | _, _ => false) then
          Γ.sym σ τ₀
        else Γ.sym σ' τ₀
      else Γ.sym σ' τ₀ }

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
  change (Γ.insert σ τ a).sym σ' τ' = Γ.sym σ' τ'
  simp [insert, hnot]

@[simp] theorem insert_stat {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx)
    (σ : SymId) (τ : SymTy) (a : ctx.carrier τ) :
    (Γ.insert σ τ a).stat = Γ.stat := rfl

@[simp] theorem insertStat_self {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx)
    (ℓ : LLBC.Loan) (τ : SymTy) (a : ctx.carrier τ) :
    (Γ.insertStat ℓ τ a).stat ℓ τ = some a := by
  simp [insertStat]

theorem insertStat_ne {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx)
    {ℓ ℓ' : LLBC.Loan} (τ τ' : SymTy) (a : ctx.carrier τ) (hne : ℓ' ≠ ℓ ∨ τ' ≠ τ) :
    (Γ.insertStat ℓ τ a).stat ℓ' τ' = Γ.stat ℓ' τ' := by
  have hnot : ¬ (ℓ' = ℓ ∧ τ' = τ) := fun ⟨h1, h2⟩ => hne.elim (· h1) (· h2)
  simp [insertStat, hnot]

@[simp] theorem insertStat_sym {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx)
    (ℓ : LLBC.Loan) (τ : SymTy) (a : ctx.carrier τ) :
    (Γ.insertStat ℓ τ a).sym = Γ.sym := rfl

@[simp] theorem empty_sym {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (σ : SymId) (τ : SymTy) :
    (SymValEnv.empty ctx) σ τ = none := rfl

@[simp] theorem empty_stat {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (ℓ : LLBC.Loan) (τ : SymTy) :
    (SymValEnv.empty ctx).stat ℓ τ = none := rfl

@[simp] theorem aliasSym_sym {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx) (σ σ_new σ' : SymId) (τ : SymTy) :
    (Γ.aliasSym σ σ_new) σ' τ = if σ' == σ_new then Γ σ τ else Γ σ' τ := rfl

@[simp] theorem aliasSym_stat {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx) (σ σ_new : SymId) :
    (Γ.aliasSym σ σ_new).stat = Γ.stat := rfl

@[simp] theorem aliasSymTyped_sym {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx) (σ : SymId) (τ : SymTy) (σ_new σ' : SymId) (τ₀ : SymTy) :
    (Γ.aliasSymTyped σ τ σ_new) σ' τ₀ =
      if σ' == σ_new then
        if τ.eqUpToErasedRegions τ₀ ||
           (match τ, τ₀ with
            | .slice et, .array et₀ _ => et.eqUpToErasedRegions et₀
            | _, _ => false) then
          Γ σ τ₀
        else Γ σ' τ₀
      else Γ σ' τ₀ := rfl

@[simp] theorem aliasSymTyped_stat {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (Γ : SymValEnv ctx) (σ : SymId) (τ : SymTy) (σ_new : SymId) :
    (Γ.aliasSymTyped σ τ σ_new).stat = Γ.stat := rfl

/-- Copy all typed bindings `(σ_old, τ)` to `(σ_new, τ)` (preserving `stat`). -/
def copyKey {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}
    (vals : SymValEnv ctx) (σ_new σ_old : SymId) : SymValEnv ctx :=
  { vals with sym := fun s τ => if s == σ_new then vals.sym σ_old τ else vals.sym s τ }

@[simp] theorem copyKey_sym {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (vals : SymValEnv ctx) (σ_new σ_old s : SymId) (τ : SymTy) :
    (vals.copyKey σ_new σ_old) s τ = if s == σ_new then vals σ_old τ else vals s τ := rfl

@[simp] theorem copyKey_stat {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} (vals : SymValEnv ctx) (σ_new σ_old : SymId) :
    (vals.copyKey σ_new σ_old).stat = vals.stat := rfl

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

/-- Cast a carrier value from `ty.stripPatterns` back to `ty`. -/
def PolyTyCtx.castOfStripPatterns {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) : (ty : SymTy) → ctx.carrier ty.stripPatterns → ctx.carrier ty
  | .pattern base pat, a =>
    cast (ctx.carrier_pattern base pat).symm (ctx.castOfStripPatterns base a)
  | .scalar _, a | .tuple _, a | .array _ _, a | .slice _, a | .adt _ _ _ _ _, a
  | .box _, a | .ref _ _ _, a | .rawPtr _ _, a | .fnDef _ _, a | .fnPtr _ _, a
  | .typeVar _, a | .traitType _ _, a | .never, a => a
/-- Key identifying a region-abstraction backward-closure slot (`loan ℓ`, `proj σ ρ`,
    `loanInner ℓ ρ` for nested mutable borrows, `outerToPipe ℓ ρ` for call return outer-to-pipe
    routing, or `edge prodId consId idx` for call DAG edges). -/
inductive BackSlotKey where
  | loan        (ℓ : LLBC.Loan)
  | proj        (σ : SymId) (ρ : RegionVar)
  | loanInner   (ℓ : LLBC.Loan) (ρ : RegionVar)
  | outerToPipe (ℓ : LLBC.Loan) (ρ : RegionVar)
  | edge        (prodId : AbsId) (consId : AbsId) (idx : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Key-indexed Layer-1 slot valuation map used to route backward give-back values. -/
abbrev SlotValMap {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) : Type :=
  BackSlotKey → Option (Σ τ : SymTy, ctx.carrier τ)

namespace SlotValMap
section
variable {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}

def empty (ctx : PolyTyCtx Eff krate fd) : SlotValMap ctx := fun _ => none

def insert (m : SlotValMap ctx) (k : BackSlotKey) (τ : SymTy) (a : ctx.carrier τ) : SlotValMap ctx :=
  fun k' => if k' == k then some ⟨τ, a⟩ else m k'

def erase (m : SlotValMap ctx) (k : BackSlotKey) : SlotValMap ctx :=
  fun k' => if k' == k then none else m k'

/-- Left-biased union of two local slot maps (`m₁` wins on overlap). -/
def union (m₁ m₂ : SlotValMap ctx) : SlotValMap ctx :=
  fun k => match m₁ k with | some v => some v | none => m₂ k

def getTyped? (m : SlotValMap ctx) (k : BackSlotKey) (τ : SymTy) : Option (ctx.carrier τ) :=
  match m k with
  | none => none
  | some ⟨τ', a⟩ =>
    if h : τ' = τ then some (cast (congrArg ctx.carrier h) a)
    else if he : τ'.eraseSlotTy = τ.eraseSlotTy then some (cast (ctx.carrier_eq_of_eraseSlotTy_eq he) a)
    else match h_er1 : τ'.eraseSlotTy, τ with
      | .slice e₁', .array e₂ len =>
        if he₂ : e₁' = e₂.eraseSlotTy then
          have hcar₁ : ctx.carrier τ' = ctx.carrier (.slice e₁') :=
            ctx.carrier_eq_of_eraseSlotTy_eq (by rw [h_er1, SymTy.eraseSlotTy, he₂, eraseSlotTy_idem])
          let xs : List (ctx.carrier e₁') := cast (hcar₁.trans (ctx.carrier_slice e₁')) a
          if xs.length == len then
            have he_el : e₁'.eraseSlotTy = e₂.eraseSlotTy := by rw [he₂, eraseSlotTy_idem]
            let xs' : List (ctx.carrier e₂) := cast (congrArg List (ctx.carrier_eq_of_eraseSlotTy_eq he_el)) xs
            some (cast (ctx.carrier_array e₂ len).symm xs')
          else none
        else none
      | _, _ => none

/-- Swap `ℓ₁ ↔ ℓ₂` across `.loan`, `.loanInner`, and `.outerToPipe`. -/
def swapLoan (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) : SlotValMap ctx :=
  let sw (ℓ : LLBC.Loan) := if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ
  fun
  | .loan ℓ => m (.loan (sw ℓ))
  | .loanInner ℓ ρ => m (.loanInner (sw ℓ) ρ)
  | .outerToPipe ℓ ρ => m (.outerToPipe (sw ℓ) ρ)
  | k => m k

/-- Swap `ℓ₁ ↔ ℓ₂` across `.loan` ONLY (preserving `.loanInner` and `.outerToPipe` when
    `ℓ₁` and `ℓ₂` share the same canonical `innerOrigin`). -/
def swapLoanKeepInner (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) : SlotValMap ctx :=
  let sw (ℓ : LLBC.Loan) := if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ
  fun
  | .loan ℓ => m (.loan (sw ℓ))
  | k => m k

/-- Swap `ℓ₁ ↔ ℓ₂` ONLY on `.loanInner` and `.outerToPipe` (leaving `.loan`, `.proj`, `.edge` untouched). -/
def swapLoanInnerAndOuterPipeOnly (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) : SlotValMap ctx :=
  let sw (ℓ : LLBC.Loan) := if ℓ == ℓ₁ then ℓ₂ else if ℓ == ℓ₂ then ℓ₁ else ℓ
  fun
  | .loanInner ℓ ρ => m (.loanInner (sw ℓ) ρ)
  | .outerToPipe ℓ ρ => m (.outerToPipe (sw ℓ) ρ)
  | k => m k

def renameLoan (ℓ_new ℓ_old : LLBC.Loan) (m : SlotValMap ctx) : SlotValMap ctx :=
  if ℓ_new == ℓ_old then m
  else fun
    | .loan ℓ => if ℓ == ℓ_new then m (.loan ℓ_old) else if ℓ == ℓ_old then none else m (.loan ℓ)
    | .loanInner ℓ ρ => if ℓ == ℓ_new then m (.loanInner ℓ_old ρ) else if ℓ == ℓ_old then none else m (.loanInner ℓ ρ)
    | .outerToPipe ℓ ρ => if ℓ == ℓ_new then m (.outerToPipe ℓ_old ρ) else if ℓ == ℓ_old then none else m (.outerToPipe ℓ ρ)
    | k => m k

def swapSym (σ₁ σ₂ : SymId) (m : SlotValMap ctx) : SlotValMap ctx :=
  fun | .proj σ ρ => if σ == σ₁ then m (.proj σ₂ ρ) else if σ == σ₂ then m (.proj σ₁ ρ) else m (.proj σ ρ) | k => m k

def renameSym (σ_new σ_old : SymId) (m : SlotValMap ctx) : SlotValMap ctx :=
  if σ_new == σ_old then m else fun | .proj σ ρ => if σ == σ_new then m (.proj σ_old ρ) else if σ == σ_old then none else m (.proj σ ρ) | k => m k

private theorem swLoan_involutive (ℓ₁ ℓ₂ ℓ : LLBC.Loan) :
    (let sw := fun x => if x == ℓ₁ then ℓ₂ else if x == ℓ₂ then ℓ₁ else x; sw (sw ℓ)) = ℓ := by
  dsimp only
  by_cases h1 : ℓ == ℓ₁
  · have he1 : ℓ = ℓ₁ := beq_iff_eq.mp h1; subst he1
    simp only [beq_self_eq_true, ↓reduceIte]
    by_cases h21 : ℓ₂ == ℓ
    · simp only [h21, ↓reduceIte]; exact beq_iff_eq.mp h21
    · simp [h21]
  · by_cases h2 : ℓ == ℓ₂
    · have he2 : ℓ = ℓ₂ := beq_iff_eq.mp h2; subst he2
      have hne : (ℓ == ℓ₁) = false := Bool.eq_false_iff.mpr fun h => h1 h
      simp [hne]
    · simp [h1, h2]

@[simp] theorem swapLoan_involutive (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) :
    (m.swapLoan ℓ₁ ℓ₂).swapLoan ℓ₁ ℓ₂ = m := by
  funext k; cases k <;> simp only [swapLoan, swLoan_involutive]

@[simp] theorem swapLoanKeepInner_involutive (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) :
    (m.swapLoanKeepInner ℓ₁ ℓ₂).swapLoanKeepInner ℓ₁ ℓ₂ = m := by
  funext k; cases k <;> simp only [swapLoanKeepInner, swLoan_involutive]

@[simp] theorem swapLoanInnerAndOuterPipeOnly_involutive (ℓ₁ ℓ₂ : LLBC.Loan) (m : SlotValMap ctx) :
    (m.swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂).swapLoanInnerAndOuterPipeOnly ℓ₁ ℓ₂ = m := by
  funext k; cases k <;> simp only [swapLoanInnerAndOuterPipeOnly, swLoan_involutive]

/-- Remap incoming `.edge` keys into `A₁` (`isFirst = true`, even `2*idx`) or `A₂`
    (`isFirst = false`, odd `2*idx + 1`) when `A₁` and `A₂` merge into `newId`. -/
def remapMergedIn (id₁ id₂ newId : AbsId) (isFirst : Bool)
    (m_in : SlotValMap ctx) : SlotValMap ctx :=
  fun
  | .edge p c idx =>
    if isFirst && c == id₁ && p != id₂ then m_in (.edge p newId (2 * idx))
    else if !isFirst && c == id₂ && p != id₁ then m_in (.edge p newId (2 * idx + 1))
    else m_in (.edge p c idx)
  | k => m_in k

/-- Combine output-only maps `m₁` (from `A₁`) and `m₂` (from `A₂`) into `newId`'s output map:
    outgoing `.edge` keys to surviving children `c ∉ {id₁, id₂, newId}` are tagged by parity
    (`2*idx` for `A₁`, `2*idx+1` for `A₂`), internal `A₂ → A₁` edges are dropped, and non-edge
    keys keep only those matching `keepNonEdge` with left-biased union `m₁.union m₂`. -/
def mergeEdgeOut (id₁ id₂ newId : AbsId)
    (m₁ m₂ : SlotValMap ctx) (keepNonEdge : BackSlotKey → Bool := fun _ => true) : SlotValMap ctx :=
  fun
  | .edge p c k =>
    if p == newId && c != id₁ && c != id₂ && c != newId then
      if k % 2 == 0 then m₁ (.edge id₁ c (k / 2))
      else m₂ (.edge id₂ c (k / 2))
    else none
  | k =>
    if keepNonEdge k then
      match m₁ k with | some v => some v | none => m₂ k
    else none

/-- Remap a waiting child `consId`'s input map after parents `id₁`, `id₂` merge into `newId`. -/
def remapChildEdgeIn (id₁ id₂ newId consId : AbsId)
    (m_in : SlotValMap ctx) : SlotValMap ctx :=
  fun
  | .edge p c idx =>
    if c == consId then
      if p == id₁ then m_in (.edge newId consId (2 * idx))
      else if p == id₂ then m_in (.edge newId consId (2 * idx + 1))
      else m_in (.edge p c idx)
    else m_in (.edge p c idx)
  | k => m_in k

/-- Remap a surviving parent `prodId`'s output map after children `id₁`, `id₂` merge into `newId`. -/
def remapParentEdgeOut (prodId id₁ id₂ newId : AbsId)
    (m_out : SlotValMap ctx) : SlotValMap ctx :=
  fun
  | .edge p c k =>
    if p == prodId && c == newId then
      if k % 2 == 0 then m_out (.edge prodId id₁ (k / 2))
      else m_out (.edge prodId id₂ (k / 2))
    else if p == prodId && (c == id₁ || c == id₂) then none
    else m_out (.edge p c k)
  | k => m_out k

@[simp] theorem mergeEdgeOut_even (id₁ id₂ newId c : AbsId) (idx : Nat) (m₁ m₂ : SlotValMap ctx)
    (hc1 : c ≠ id₁) (hc2 : c ≠ id₂) (hcn : c ≠ newId)
    (keepNonEdge : BackSlotKey → Bool := fun _ => true) :
    (mergeEdgeOut id₁ id₂ newId m₁ m₂ keepNonEdge) (.edge newId c (2 * idx)) = m₁ (.edge id₁ c idx) := by
  simp [mergeEdgeOut, hc1, hc2, hcn]

@[simp] theorem mergeEdgeOut_odd (id₁ id₂ newId c : AbsId) (idx : Nat) (m₁ m₂ : SlotValMap ctx)
    (hc1 : c ≠ id₁) (hc2 : c ≠ id₂) (hcn : c ≠ newId)
    (keepNonEdge : BackSlotKey → Bool := fun _ => true) :
    (mergeEdgeOut id₁ id₂ newId m₁ m₂ keepNonEdge) (.edge newId c (2 * idx + 1)) = m₂ (.edge id₂ c idx) := by
  have hd : (2 * idx + 1) / 2 = idx := by omega
  simp [mergeEdgeOut, hc1, hc2, hcn, hd]

@[simp] theorem remapChildEdgeIn_left (id₁ id₂ newId consId : AbsId) (idx : Nat) (m : SlotValMap ctx) :
    (remapChildEdgeIn id₁ id₂ newId consId m) (.edge id₁ consId idx) = m (.edge newId consId (2 * idx)) := by
  simp [remapChildEdgeIn]

@[simp] theorem remapChildEdgeIn_right (id₁ id₂ newId consId : AbsId) (idx : Nat) (m : SlotValMap ctx)
    (hne : id₁ ≠ id₂) :
    (remapChildEdgeIn id₁ id₂ newId consId m) (.edge id₂ consId idx) = m (.edge newId consId (2 * idx + 1)) := by
  simp [remapChildEdgeIn, hne.symm]

@[simp] theorem remapParentEdgeOut_even (prodId id₁ id₂ newId : AbsId) (idx : Nat) (m : SlotValMap ctx) :
    (remapParentEdgeOut prodId id₁ id₂ newId m) (.edge prodId newId (2 * idx)) = m (.edge prodId id₁ idx) := by
  simp [remapParentEdgeOut]

@[simp] theorem remapParentEdgeOut_odd (prodId id₁ id₂ newId : AbsId) (idx : Nat) (m : SlotValMap ctx) :
    (remapParentEdgeOut prodId id₁ id₂ newId m) (.edge prodId newId (2 * idx + 1)) = m (.edge prodId id₂ idx) := by
  have hd : (2 * idx + 1) / 2 = idx := by omega
  simp [remapParentEdgeOut, hd]

@[simp] theorem remapMergedIn_left (id₁ id₂ newId p : AbsId) (idx : Nat) (m : SlotValMap ctx)
    (hp2 : p ≠ id₂) :
    (remapMergedIn id₁ id₂ newId true m) (.edge p id₁ idx) = m (.edge p newId (2 * idx)) := by
  simp [remapMergedIn, hp2]

@[simp] theorem remapMergedIn_right (id₁ id₂ newId p : AbsId) (idx : Nat) (m : SlotValMap ctx)
    (hp1 : p ≠ id₁) :
    (remapMergedIn id₁ id₂ newId false m) (.edge p id₂ idx) = m (.edge p newId (2 * idx + 1)) := by
  simp [remapMergedIn, hp1]

end
end SlotValMap

/-- Single-shot local value-passing backward closure: reads only its abstraction's remaining
    inputs from `m_in` and returns a fresh output-only `SlotValMap`. -/
abbrev LocalBackClosure {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) : Type :=
  SlotValMap ctx → ITree (termE ⊕ₑ Eff) (SlotValMap ctx)

/-- Runtime symbolic execution environment (ZERO global `slots`!). -/
structure SymExecEnv {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) : Type where
  vals        : SymValEnv ctx
  backs       : AbsId → LocalBackClosure ctx := fun _ _ => pure (SlotValMap.empty ctx)
  innerOrigin : LLBC.Loan → LLBC.Loan := id
  usedOrigins : List LLBC.Loan := []

namespace SymExecEnv
section
variable {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd}

def ofVals (Γ : SymValEnv ctx) : SymExecEnv ctx := { vals := Γ }
def empty (ctx : PolyTyCtx Eff krate fd) : SymExecEnv ctx := { vals := SymValEnv.empty ctx }
def withVals (env : SymExecEnv ctx) (f : SymValEnv ctx → SymValEnv ctx) : SymExecEnv ctx :=
  { env with vals := f env.vals }
def insertVal (env : SymExecEnv ctx) (σ : SymId) (τ : SymTy) (a : ctx.carrier τ) : SymExecEnv ctx :=
  { env with vals := env.vals.insert σ τ a }
def copySymBindings (env : SymExecEnv ctx) (σ_new σ_old : SymId) : SymExecEnv ctx :=
  env.withVals (·.copyKey σ_new σ_old)

def insertBack (env : SymExecEnv ctx) (aid : AbsId) (fn : LocalBackClosure ctx) :
    SymExecEnv ctx :=
  { env with backs := fun id => if id == aid then fn else env.backs id }

def removeBack (env : SymExecEnv ctx) (aid : AbsId) : SymExecEnv ctx :=
  env.insertBack aid (fun _ => pure (SlotValMap.empty ctx))

def partialApplyKey (env : SymExecEnv ctx) (aid : AbsId)
    (k : BackSlotKey) (τ : SymTy) (a : ctx.carrier τ) : SymExecEnv ctx :=
  let old := env.backs aid
  env.insertBack aid (fun m => old (m.insert k τ a))

def partialApplyMap (env : SymExecEnv ctx) (aid : AbsId)
    (m_fix : SlotValMap ctx) : SymExecEnv ctx :=
  let old := env.backs aid
  env.insertBack aid (fun m => old (m_fix.union m))

def preMapBack (env : SymExecEnv ctx) (aid : AbsId)
    (f : SlotValMap ctx → SlotValMap ctx) : SymExecEnv ctx :=
  let old := env.backs aid
  env.insertBack aid (fun m => old (f m))

def postMapBack (env : SymExecEnv ctx) (aid : AbsId)
    (g : SlotValMap ctx → SlotValMap ctx) : SymExecEnv ctx :=
  let old := env.backs aid
  env.insertBack aid (fun m => do let m_out ← old m; pure (g m_out))

def aliasInnerLoan (env : SymExecEnv ctx) (ℓ_new ℓ₀ : LLBC.Loan) : SymExecEnv ctx :=
  let o₀ := env.innerOrigin ℓ₀
  { env with
    innerOrigin := fun ℓ => if ℓ == ℓ_new then o₀ else env.innerOrigin ℓ
    usedOrigins := o₀ :: env.usedOrigins }

/-- Isolate a freshly minted loan `ℓ_fresh` so its canonical origin is `ℓ_fresh` itself,
    evacuating any retired/live alias collision at `ℓ_fresh` to a fresh origin `o_new` via
    `SlotValMap.swapLoanInnerAndOuterPipeOnly`. -/
def mintFreshLoan (env : SymExecEnv ctx) (liveLoans : List LLBC.Loan) (ℓ_fresh : LLBC.Loan) :
    SymExecEnv ctx :=
  let collides :=
    env.innerOrigin ℓ_fresh != ℓ_fresh ||
    env.usedOrigins.contains ℓ_fresh ||
    liveLoans.any (fun x => env.innerOrigin x == ℓ_fresh)
  if !collides then
    { env with usedOrigins := ℓ_fresh :: env.usedOrigins }
  else
    let o_new := 1 + (ℓ_fresh :: (liveLoans ++ liveLoans.map env.innerOrigin ++ env.usedOrigins)).foldl max 0
    { env with
      backs := fun id m => do
        let m' ← env.backs id (m.swapLoanInnerAndOuterPipeOnly ℓ_fresh o_new)
        pure (m'.swapLoanInnerAndOuterPipeOnly ℓ_fresh o_new)
      innerOrigin := fun ℓ =>
        if ℓ == ℓ_fresh then ℓ_fresh
        else
          let o := env.innerOrigin ℓ
          if o == ℓ_fresh then o_new else o
      usedOrigins := ℓ_fresh :: o_new :: env.usedOrigins }

/-- One-way composition (`A₂` runs ONCE first, feeds cancelled loans/projs + `A₂ → A₁` edge
    into `A₁`, `A₁` runs ONCE second) + parity remapping of waiting children & surviving parents. -/
def composeBacks (env : SymExecEnv ctx) (id₁ id₂ newId : AbsId)
    (childIds parentIds : List AbsId)
    (keepNonEdge : BackSlotKey → Bool := fun _ => true) : SymExecEnv ctx :=
  let back₁ := env.backs id₁
  let back₂ := env.backs id₂
  let backMerged : LocalBackClosure ctx := fun m_in => do
    let m_out₂ ← back₂ (m_in.remapMergedIn id₁ id₂ newId false)
    let m_out₁ ← back₁ (m_out₂.union (m_in.remapMergedIn id₁ id₂ newId true))
    pure (SlotValMap.mergeEdgeOut id₁ id₂ newId m_out₁ m_out₂ keepNonEdge)
  let env₁ := ((env.removeBack id₁).removeBack id₂).insertBack newId backMerged
  let env₂ := childIds.foldl (fun e cid =>
    e.preMapBack cid (SlotValMap.remapChildEdgeIn id₁ id₂ newId cid)) env₁
  parentIds.foldl (fun e pid =>
    e.postMapBack pid (SlotValMap.remapParentEdgeOut pid id₁ id₂ newId)) env₂

/-- 3-branch loan rename `ℓ_old ↦ ℓ_new` across all `backs`, `innerOrigin`, and `usedOrigins`:
    - `ℓ_new == ℓ_old`: identity.
    - `env.innerOrigin ℓ_old == ℓ_new`: returns home to `ℓ_old`'s origin (`swapLoanKeepInner`),
      resetting `ℓ_new`/`ℓ_old` origins without touching `usedOrigins`.
    - Otherwise: isolates `ℓ_new` via `mintFreshLoan liveLoans ℓ_new` first, then conjugates
      `backs`, `innerOrigin`, and `usedOrigins` by `swapLoan ℓ_new ℓ_old`. -/
def renameLoanKey (env : SymExecEnv ctx) (liveLoans : List LLBC.Loan)
    (ℓ_new ℓ_old : LLBC.Loan) : SymExecEnv ctx :=
  if ℓ_new == ℓ_old then env
  else if env.innerOrigin ℓ_old == ℓ_new then
    { env with
      backs := fun id m => do
        let m' ← env.backs id (m.swapLoanKeepInner ℓ_new ℓ_old)
        pure (m'.swapLoanKeepInner ℓ_new ℓ_old)
      innerOrigin := fun ℓ =>
        if ℓ == ℓ_new then ℓ_new
        else if ℓ == ℓ_old then ℓ_old
        else env.innerOrigin ℓ }
  else
    let env₀ := env.mintFreshLoan liveLoans ℓ_new
    let sw (ℓ : LLBC.Loan) := if ℓ == ℓ_new then ℓ_old else if ℓ == ℓ_old then ℓ_new else ℓ
    { env₀ with
      backs := fun id m => do
        let m' ← env₀.backs id (m.swapLoan ℓ_new ℓ_old)
        pure (m'.swapLoan ℓ_new ℓ_old)
      innerOrigin := fun ℓ => sw (env₀.innerOrigin (sw ℓ))
      usedOrigins := env₀.usedOrigins.map sw }

def renameSymBKey (env : SymExecEnv ctx) (σ_new σ_old : SymId) : SymExecEnv ctx :=
  if σ_new == σ_old then env
  else
    { env with
      backs := fun id m => do
        let m' ← env.backs id (m.swapSym σ_new σ_old)
        pure (m'.swapSym σ_new σ_old) }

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
    | fnDef {fp fp' : TcbFnPtr} {rs : List RegionVar}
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
    | symSliceAsArray {σ : SymId} {elemTy' elemTy : SymTy} {len : Nat}
        {a' : ctx.carrier (.array elemTy' len)}
        (hget : Γ σ (.array elemTy' len) = some a')
        (heqTy : elemTy'.eqUpToErasedRegions elemTy = true)
        (heq : ctx.carrier (.array elemTy' len) = ctx.carrier (.array elemTy len)) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.sym σ (.slice elemTy')) (.array elemTy len) (cast heq a')
    | symBSliceAsArray {σ : SymId} {elemTy' elemTy : SymTy} {len : Nat}
        {a' : ctx.carrier (.array elemTy' len)}
        (hget : Γ σ (.array elemTy' len) = some a')
        (heqTy : elemTy'.eqUpToErasedRegions elemTy = true)
        (heq : ctx.carrier (.array elemTy' len) = ctx.carrier (.array elemTy len)) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.symB σ (.slice elemTy')) (.array elemTy len) (cast heq a')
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
    | borrowShrDynStatic {ℓ : LLBC.Loan} {ρ : RegionVar} {ty_b τ ty_s : SymTy}
        {a' : ctx.carrier ty_s}
        (hstat : Ω.getStaticLoan? ℓ = some ty_s)
        (hnotGlob : ∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ)
        (hget : Γ.stat ℓ ty_s = some a')
        (heqTy : ty_s.eqUpToRegions τ = true)
        (heq : ctx.carrier ty_s = ctx.carrier τ) :
        EvalSymVal krate opaqueAdts ctx sglob Ω Γ (.borrowShr ℓ ty_b) (.ref ρ τ .Shared)
          (cast ((ctx.carrier_ref ρ τ .Shared).trans heq.symm).symm a')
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
    | pattern {v : SymVal} {base : SymTy} {pat : TcbTypePattern} {a : ctx.carrier base}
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

/-- `[G-BoxDerefPtr]` value-level guard: returns `true` iff no `.boxDerefPtr boxPlace _`
    inside `v` has `boxPlace` sharing `p.root` outside `boxPlace`'s strict deref payload. -/
def noAliasedBoxDerefPtrInVal (v : SymVal) (p : SymPlace) : Bool :=
  (boxDerefPtrPlacesInVal v).all fun boxPlace =>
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

/-- Decidable check whether `C₁` is a context prefix of `C₂` (`∃ C_tail, C₂ = C₁.comp C_tail`). -/
def SymValCtx.isPrefixOf : SymValCtx → SymValCtx → Bool
  | .hole, _ => true
  | .tuple pre₁ C₁ post₁, .tuple pre₂ C₂ post₂ =>
    decide (pre₁ = pre₂ ∧ post₁ = post₂) && C₁.isPrefixOf C₂
  | .variant t₁ v₁ d₁ pre₁ C₁ post₁, .variant t₂ v₂ d₂ pre₂ C₂ post₂ =>
    decide (t₁ = t₂ ∧ v₁ = v₂ ∧ d₁ = d₂ ∧ pre₁ = pre₂ ∧ post₁ = post₂) && C₁.isPrefixOf C₂
  | .array e₁ pre₁ C₁ post₁, .array e₂ pre₂ C₂ post₂ =>
    decide (e₁ = e₂ ∧ pre₁ = pre₂ ∧ post₁ = post₂) && C₁.isPrefixOf C₂
  | .slice e₁ pre₁ C₁ post₁, .slice e₂ pre₂ C₂ post₂ =>
    decide (e₁ = e₂ ∧ pre₁ = pre₂ ∧ post₁ = post₂) && C₁.isPrefixOf C₂
  | .box C₁, .box C₂ => C₁.isPrefixOf C₂
  | .borrowMut ℓ₁ C₁, .borrowMut ℓ₂ C₂ => decide (ℓ₁ = ℓ₂) && C₁.isPrefixOf C₂
  | .loanShr ℓ₁ C₁, .loanShr ℓ₂ C₂ => decide (ℓ₁ = ℓ₂) && C₁.isPrefixOf C₂
  | _, _ => false

theorem SymValCtx.isPrefixOf_comp (C₁ C_tail : SymValCtx) :
    C₁.isPrefixOf (C₁.comp C_tail) = true := by
  induction C₁ with
  | hole => rfl
  | tuple _ _ _ ih | variant _ _ _ _ _ _ ih | array _ _ _ _ ih | slice _ _ _ _ ih
  | box _ ih | borrowMut _ _ ih | loanShr _ _ ih =>
    simp [isPrefixOf, comp, ih]

theorem SymValCtx.eq_comp_of_isPrefixOf {C₁ C₂ : SymValCtx}
    (h : C₁.isPrefixOf C₂ = true) : ∃ C_tail, C₂ = C₁.comp C_tail := by
  induction C₁ generalizing C₂ with
  | hole => exact ⟨C₂, rfl⟩
  | tuple pre₁ C₁ post₁ ih =>
    cases C₂ <;> simp only [isPrefixOf, Bool.and_eq_true, decide_eq_true_eq] at h <;> try contradiction
    rcases h with ⟨⟨rfl, rfl⟩, h⟩
    obtain ⟨Ct, rfl⟩ := ih h
    exact ⟨Ct, rfl⟩
  | variant t₁ v₁ d₁ pre₁ C₁ post₁ ih =>
    cases C₂ <;> simp only [isPrefixOf, Bool.and_eq_true, decide_eq_true_eq] at h <;> try contradiction
    rcases h with ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, h⟩
    obtain ⟨Ct, rfl⟩ := ih h
    exact ⟨Ct, rfl⟩
  | array e₁ pre₁ C₁ post₁ ih =>
    cases C₂ <;> simp only [isPrefixOf, Bool.and_eq_true, decide_eq_true_eq] at h <;> try contradiction
    rcases h with ⟨⟨rfl, rfl, rfl⟩, h⟩
    obtain ⟨Ct, rfl⟩ := ih h
    exact ⟨Ct, rfl⟩
  | slice e₁ pre₁ C₁ post₁ ih =>
    cases C₂ <;> simp only [isPrefixOf, Bool.and_eq_true, decide_eq_true_eq] at h <;> try contradiction
    rcases h with ⟨⟨rfl, rfl, rfl⟩, h⟩
    obtain ⟨Ct, rfl⟩ := ih h
    exact ⟨Ct, rfl⟩
  | box C₁ ih =>
    cases C₂ <;> simp only [isPrefixOf] at h <;> try contradiction
    obtain ⟨Ct, rfl⟩ := ih h
    exact ⟨Ct, rfl⟩
  | borrowMut ℓ₁ C₁ ih =>
    cases C₂ <;> simp only [isPrefixOf, Bool.and_eq_true, decide_eq_true_eq] at h <;> try contradiction
    rcases h with ⟨rfl, h⟩
    obtain ⟨Ct, rfl⟩ := ih h
    exact ⟨Ct, rfl⟩
  | loanShr ℓ₁ C₁ ih =>
    cases C₂ <;> simp only [isPrefixOf, Bool.and_eq_true, decide_eq_true_eq] at h <;> try contradiction
    rcases h with ⟨rfl, h⟩
    obtain ⟨Ct, rfl⟩ := ih h
    exact ⟨Ct, rfl⟩

theorem SymValCtx.isPrefixOf_eq_true_iff {C₁ C₂ : SymValCtx} :
    C₁.isPrefixOf C₂ = true ↔ ∃ C_tail, C₂ = C₁.comp C_tail :=
  ⟨eq_comp_of_isPrefixOf, fun ⟨Ct, h⟩ => h ▸ isPrefixOf_comp C₁ Ct⟩

/-- Decidable check whether `h₁` is a hole prefix of `h₂` (`∃ C_tail, h₂ = h₁.comp C_tail`). -/
def SymHole.isPrefixOf : SymHole → SymHole → Bool
  | .localHole x₁ C₁, .localHole x₂ C₂ => decide (x₁ = x₂) && C₁.isPrefixOf C₂
  | .anonHole u₁ C₁, .anonHole u₂ C₂ => decide (u₁ = u₂) && C₁.isPrefixOf C₂
  | _, _ => false

theorem SymHole.isPrefixOf_eq_true_iff {h₁ h₂ : SymHole} :
    h₁.isPrefixOf h₂ = true ↔ ∃ C_tail, h₂ = h₁.comp C_tail := by
  constructor
  · intro h
    cases h₁ <;> cases h₂ <;>
      simp only [isPrefixOf, Bool.and_eq_true, decide_eq_true_eq] at h <;> try contradiction
    · rcases h with ⟨rfl, h⟩
      obtain ⟨Ct, rfl⟩ := SymValCtx.eq_comp_of_isPrefixOf h
      exact ⟨Ct, rfl⟩
    · rcases h with ⟨rfl, h⟩
      obtain ⟨Ct, rfl⟩ := SymValCtx.eq_comp_of_isPrefixOf h
      exact ⟨Ct, rfl⟩
  · rintro ⟨Ct, rfl⟩
    cases h₁ <;> simp [isPrefixOf, SymHole.comp, SymValCtx.isPrefixOf_comp]

theorem SymHole.isPrefixOf_eq_false_iff {h₁ h₂ : SymHole} :
    h₁.isPrefixOf h₂ = false ↔ ∀ C_tail, h₂ ≠ h₁.comp C_tail := by
  rw [Bool.eq_false_iff, ne_eq, SymHole.isPrefixOf_eq_true_iff, not_exists]

/-- `[P0-SPLIT-BOXPTR]` Anti-Dangling Guard for `splitPendingMutBorrow{,Multi}`:
    checks that no `bp ∈ Ω.allBoxDerefPtrPlaces` resolves (`resolvePlace? Ω bp = some hb` with
    `hb.read? Ω = some (.box inner)`) to a sub-hole `hb = h_bor.comp C_tail`. -/
def noBoxDerefIntoMutHole (Ω : SymState) (h_bor : SymHole) : Bool :=
  Ω.allBoxDerefPtrPlaces.all fun bp =>
    match resolvePlace? Ω bp with
    | some hb =>
      match hb.read? Ω with
      | some (.box _) => !h_bor.isPrefixOf hb
      | _ => false
    | none => false

theorem noBoxDerefIntoMutHole_eq_true_iff {Ω : SymState} {h_bor : SymHole} :
    noBoxDerefIntoMutHole Ω h_bor = true ↔
      ∀ bp ∈ Ω.allBoxDerefPtrPlaces,
        ∃ hb inner, resolvePlace? Ω bp = some hb ∧ hb.read? Ω = some (.box inner) ∧
          ∀ C_tail, hb ≠ h_bor.comp C_tail := by
  simp only [noBoxDerefIntoMutHole, List.all_eq_true]
  refine forall₂_congr fun bp _ => ?_
  cases hres : resolvePlace? Ω bp with
  | none => simp
  | some hb =>
    dsimp only
    cases hrd : hb.read? Ω with
    | none => simp [hrd]
    | some v =>
      cases v <;> simp [hrd, SymHole.isPrefixOf_eq_false_iff]

private theorem sitc_list_split_inj {α : Type} {pre₁ pre₂ post₁ post₂ : List α} {x₁ x₂ : α}
    (hlen : pre₁.length = pre₂.length)
    (heq : pre₁ ++ x₁ :: post₁ = pre₂ ++ x₂ :: post₂) :
    pre₁ = pre₂ ∧ x₁ = x₂ ∧ post₁ = post₂ := by
  obtain ⟨rfl, hcons⟩ := List.append_inj heq hlen
  injection hcons with hx hp
  exact ⟨rfl, hx, hp⟩

theorem ResolvePlace.det {Ω : SymState} {p : SymPlace} {h₁ h₂ : SymHole}
    (hres₁ : ResolvePlace Ω p h₁) (hres₂ : ResolvePlace Ω p h₂) : h₁ = h₂ := by
  induction hres₁ generalizing h₂ with
  | @loc x _ _ =>
    have haux : ∀ p₀, p₀ = SymPlace.ofLocal x → ResolvePlace Ω p₀ h₂ → h₂ = .localHole x .hole := by
      intro p₀ heq hr₂
      cases hr₂ with
      | loc _ => simp only [SymPlace.ofLocal, SymPlace.mk.injEq, SymPlaceRoot.loc.injEq] at heq; rw [heq.1]
      | fieldTuple | fieldVariant | indexArray | indexSlice | derefMut | derefBox | derefBoxPtr =>
        simp [SymPlace.push, SymPlace.ofLocal] at heq
    exact (haux _ rfl hres₂).symm
  | @fieldTuple p' h' fid pre₁ post₁ f₁ _ hread₁ hfid₁ ih =>
    have haux : ∀ p₀, p₀ = p'.push (.field none fid) → ResolvePlace Ω p₀ h₂ →
        h'.comp (.tuple pre₁ .hole post₁) = h₂ := by
      intro p₀ heq hr₂
      cases hr₂ with
      | loc => simp [SymPlace.push, SymPlace.ofLocal] at heq
      | fieldTuple hp₂ hread₂ hfid₂ =>
        obtain ⟨rfl, hpe⟩ := SymPlace.push_inj heq.symm
        injection hpe with _ hfidEq; subst hfidEq
        rcases ih hp₂ with rfl
        rw [hread₁] at hread₂; injection hread₂ with hv; injection hv with hl
        obtain ⟨rfl, _, rfl⟩ := sitc_list_split_inj (hfid₁.trans hfid₂.symm) hl
        rfl
      | fieldVariant | indexArray | indexSlice | derefMut | derefBox | derefBoxPtr =>
        obtain ⟨_, hpe⟩ := SymPlace.push_inj heq.symm; cases hpe
    exact haux _ rfl hres₂
  | @fieldVariant p' h' tyId₁ vid disc₁ fid pre₁ post₁ f₁ _ hread₁ hfid₁ ih =>
    have haux : ∀ p₀, p₀ = p'.push (.field (some vid) fid) → ResolvePlace Ω p₀ h₂ →
        h'.comp (.variant tyId₁ vid disc₁ pre₁ .hole post₁) = h₂ := by
      intro p₀ heq hr₂
      cases hr₂ with
      | loc => simp [SymPlace.push, SymPlace.ofLocal] at heq
      | fieldVariant hp₂ hread₂ hfid₂ =>
        obtain ⟨rfl, hpe⟩ := SymPlace.push_inj heq.symm
        injection hpe with hvEq hfidEq; injection hvEq with hvEq'; subst hvEq'; subst hfidEq
        rcases ih hp₂ with rfl
        rw [hread₁] at hread₂; injection hread₂ with hv
        injection hv with ht _ hd hl; subst ht; subst hd
        obtain ⟨rfl, _, rfl⟩ := sitc_list_split_inj (hfid₁.trans hfid₂.symm) hl
        rfl
      | fieldTuple | indexArray | indexSlice | derefMut | derefBox | derefBoxPtr =>
        obtain ⟨_, hpe⟩ := SymPlace.push_inj heq.symm; cases hpe
    exact haux _ rfl hres₂
  | @indexArray p' h' elemTy₁ idx fromEnd pre₁ post₁ e₁ _ hread₁ hidx₁ ih =>
    have haux : ∀ p₀, p₀ = p'.push (.index (some idx) fromEnd) → ResolvePlace Ω p₀ h₂ →
        h'.comp (.array elemTy₁ pre₁ .hole post₁) = h₂ := by
      intro p₀ heq hr₂
      cases hr₂ with
      | loc => simp [SymPlace.push, SymPlace.ofLocal] at heq
      | @indexArray _ _ _ _ _ pre₂ post₂ _ hp₂ hread₂ hidx₂ =>
        obtain ⟨rfl, hpe⟩ := SymPlace.push_inj heq.symm
        injection hpe with hiEq hfEq; injection hiEq with hiEq'; subst hiEq'; subst hfEq
        rcases ih hp₂ with rfl
        rw [hread₁] at hread₂; injection hread₂ with hv; injection hv with he hl; subst he
        have hlenEq : pre₁.length + 1 + post₁.length = pre₂.length + 1 + post₂.length := by
          have := congrArg List.length hl; simp only [List.length_append, List.length_cons] at this; omega
        rw [hlenEq, hidx₂] at hidx₁; injection hidx₁ with hpreLen
        obtain ⟨rfl, _, rfl⟩ := sitc_list_split_inj hpreLen.symm hl
        rfl
      | indexSlice hp₂ hread₂ _ =>
        obtain ⟨rfl, _⟩ := SymPlace.push_inj heq.symm
        rcases ih hp₂ with rfl; rw [hread₁] at hread₂; cases hread₂
      | fieldTuple | fieldVariant | derefMut | derefBox | derefBoxPtr =>
        obtain ⟨_, hpe⟩ := SymPlace.push_inj heq.symm; cases hpe
    exact haux _ rfl hres₂
  | @indexSlice p' h' elemTy₁ idx fromEnd pre₁ post₁ e₁ _ hread₁ hidx₁ ih =>
    have haux : ∀ p₀, p₀ = p'.push (.index (some idx) fromEnd) → ResolvePlace Ω p₀ h₂ →
        h'.comp (.slice elemTy₁ pre₁ .hole post₁) = h₂ := by
      intro p₀ heq hr₂
      cases hr₂ with
      | loc => simp [SymPlace.push, SymPlace.ofLocal] at heq
      | indexArray hp₂ hread₂ _ =>
        obtain ⟨rfl, _⟩ := SymPlace.push_inj heq.symm
        rcases ih hp₂ with rfl; rw [hread₁] at hread₂; cases hread₂
      | @indexSlice _ _ _ _ _ pre₂ post₂ _ hp₂ hread₂ hidx₂ =>
        obtain ⟨rfl, hpe⟩ := SymPlace.push_inj heq.symm
        injection hpe with hiEq hfEq; injection hiEq with hiEq'; subst hiEq'; subst hfEq
        rcases ih hp₂ with rfl
        rw [hread₁] at hread₂; injection hread₂ with hv; injection hv with he hl; subst he
        have hlenEq : pre₁.length + 1 + post₁.length = pre₂.length + 1 + post₂.length := by
          have := congrArg List.length hl; simp only [List.length_append, List.length_cons] at this; omega
        rw [hlenEq, hidx₂] at hidx₁; injection hidx₁ with hpreLen
        obtain ⟨rfl, _, rfl⟩ := sitc_list_split_inj hpreLen.symm hl
        rfl
      | fieldTuple | fieldVariant | derefMut | derefBox | derefBoxPtr =>
        obtain ⟨_, hpe⟩ := SymPlace.push_inj heq.symm; cases hpe
    exact haux _ rfl hres₂
  | @derefMut p' h' ℓ₁ inner₁ _ hread₁ ih =>
    have haux : ∀ p₀, p₀ = p'.push .deref → ResolvePlace Ω p₀ h₂ →
        h'.comp (.borrowMut ℓ₁ .hole) = h₂ := by
      intro p₀ heq hr₂
      cases hr₂ with
      | loc => simp [SymPlace.push, SymPlace.ofLocal] at heq
      | derefMut hp₂ hread₂ =>
        obtain ⟨rfl, _⟩ := SymPlace.push_inj heq.symm
        rcases ih hp₂ with rfl; rw [hread₁] at hread₂
        injection hread₂ with hv; injection hv with hℓ _; subst hℓ; rfl
      | derefBox hp₂ hread₂ | derefBoxPtr hp₂ hread₂ _ _ =>
        obtain ⟨rfl, _⟩ := SymPlace.push_inj heq.symm
        rcases ih hp₂ with rfl; rw [hread₁] at hread₂; cases hread₂
      | fieldTuple | fieldVariant | indexArray | indexSlice =>
        obtain ⟨_, hpe⟩ := SymPlace.push_inj heq.symm; cases hpe
    exact haux _ rfl hres₂
  | @derefBox p' h' inner₁ _ hread₁ ih =>
    have haux : ∀ p₀, p₀ = p'.push .deref → ResolvePlace Ω p₀ h₂ →
        h'.comp (.box .hole) = h₂ := by
      intro p₀ heq hr₂
      cases hr₂ with
      | loc => simp [SymPlace.push, SymPlace.ofLocal] at heq
      | derefBox hp₂ hread₂ =>
        obtain ⟨rfl, _⟩ := SymPlace.push_inj heq.symm
        rcases ih hp₂ with rfl; rfl
      | derefMut hp₂ hread₂ | derefBoxPtr hp₂ hread₂ _ _ =>
        obtain ⟨rfl, _⟩ := SymPlace.push_inj heq.symm
        rcases ih hp₂ with rfl; rw [hread₁] at hread₂; cases hread₂
      | fieldTuple | fieldVariant | indexArray | indexSlice =>
        obtain ⟨_, hpe⟩ := SymPlace.push_inj heq.symm; cases hpe
    exact haux _ rfl hres₂
  | @derefBoxPtr p' boxPlace₁ h' h_box₁ innerTy₁ inner₁ _ hread₁ _ _ ih ihBox =>
    have haux : ∀ p₀, p₀ = p'.push .deref → ResolvePlace Ω p₀ h₂ →
        h_box₁.comp (.box .hole) = h₂ := by
      intro p₀ heq hr₂
      cases hr₂ with
      | loc => simp [SymPlace.push, SymPlace.ofLocal] at heq
      | derefBoxPtr hp₂ hread₂ hbox₂ _ =>
        obtain ⟨rfl, _⟩ := SymPlace.push_inj heq.symm
        rcases ih hp₂ with rfl; rw [hread₁] at hread₂
        injection hread₂ with hv; injection hv with hbp _; subst hbp
        rcases ihBox hbox₂ with rfl; rfl
      | derefMut hp₂ hread₂ | derefBox hp₂ hread₂ =>
        obtain ⟨rfl, _⟩ := SymPlace.push_inj heq.symm
        rcases ih hp₂ with rfl; rw [hread₁] at hread₂; cases hread₂
      | fieldTuple | fieldVariant | indexArray | indexSlice =>
        obtain ⟨_, hpe⟩ := SymPlace.push_inj heq.symm; cases hpe
    exact haux _ rfl hres₂

theorem noBoxDerefIntoMutHole_ne_comp {Ω : SymState} {h_bor hb : SymHole} {bp : SymPlace}
    (hno : noBoxDerefIntoMutHole Ω h_bor = true)
    (hbp : bp ∈ Ω.allBoxDerefPtrPlaces)
    (hres : ResolvePlace Ω bp hb) :
    ∀ C_tail, hb ≠ h_bor.comp C_tail := by
  obtain ⟨hb₀, _, hres₀, _, hne⟩ := noBoxDerefIntoMutHole_eq_true_iff.mp hno bp hbp
  exact ResolvePlace.det hres (resolvePlace?_sound hres₀) ▸ hne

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
def placeSymTy? (krate : Crate) (aliasFuel : Nat) (pl : MiniRust.LLBC.Reg.Place) : Option SymTy :=
  (SymTy.ofLLBCTy? krate aliasFuel pl.ty).map (·.substRegion RegionVar.normalizeSig)

/-- Traverse a 1-hole value context `C : SymValCtx` from static `SymTy` `τ`, returning the
    expected sub-value `SymTy` at `.hole` (unwrapping `.pattern` wrappers before descending,
    using fuel `16` for struct/enum field expansion to match downstream `toAbsCtxSubTy?`). -/
def fdValCtxSubTy? (krate : Crate) : SymValCtx → SymTy → Option SymTy
  | .hole, τ => some τ
  | .loanShr _ C_i, τ => fdValCtxSubTy? krate C_i τ
  | .tuple pre C_i post, τ =>
    match τ.stripPatterns with
    | .tuple τs =>
      if pre.length + 1 + post.length == τs.length then
        τs[pre.length]?.bind (fdValCtxSubTy? krate C_i)
      else none
    | .adt id rs ts cs trs =>
      match (krate.typeDecls[id]?).join with
      | some td =>
        match td.kind with
        | .Struct fields =>
          match SymTy.ofLLBCTyList? krate 16
              (fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 with
          | some rawTys =>
            let fTys := rawTys.map (SymTy.substGenerics rs ts trs)
            if pre.length + 1 + post.length == fTys.length then
              fTys[pre.length]?.bind (fdValCtxSubTy? krate C_i)
            else none
          | none => none
        | _ => none
      | none => none
    | _ => none
  | .variant tid vid disc pre C_i post, τ =>
    match τ.stripPatterns with
    | .adt id rs ts cs trs =>
      if tid == id then
        match (krate.typeDecls[id]?).join with
        | some td =>
          match td.kind with
          | .Enum variants =>
            match variants[vid]? with
            | some vd =>
              if vd.discriminant.value == disc then
                match SymTy.ofLLBCTyList? krate 16
                    (vd.fields.map (semSubstLLBCConsts cs ∘ FieldDecl.ty)) 0 with
                | some rawTys =>
                  let vTys := rawTys.map (SymTy.substGenerics rs ts trs)
                  if pre.length + 1 + post.length == vTys.length then
                    vTys[pre.length]?.bind (fdValCtxSubTy? krate C_i)
                  else none
                | none => none
              else none
            | none => none
          | _ => none
        | none => none
      else none
    | _ => none
  | .array _ pre C_i post, τ =>
    match τ.stripPatterns with
    | .array elemTy len =>
      if pre.length + 1 + post.length == len then fdValCtxSubTy? krate C_i elemTy else none
    | _ => none
  | .slice _ pre C_i post, τ =>
    match τ.stripPatterns with
    | .slice elemTy => fdValCtxSubTy? krate C_i elemTy
    | .array elemTy len =>
      if pre.length + 1 + post.length == len then fdValCtxSubTy? krate C_i elemTy else none
    | _ => none
  | .box C_i, τ =>
    match τ.stripPatterns with
    | .box innerTy => fdValCtxSubTy? krate C_i innerTy
    | _ => none
  | .borrowMut _ C_i, τ =>
    match τ.stripPatterns with
    | .ref _ innerTy .Mut => fdValCtxSubTy? krate C_i innerTy
    | _ => none

/-- Static hole-type coherence check `[P1-3A]` / `[P1-B112-2..3]` verifying that `ty` at
    `h : SymHole` agrees up to erased regions with the static `SymTy` declared in `fd.body`
    (handling `drop_glue` root local `1` of type `*mut innerTy` under `.borrowMut _ C_in`,
    and rejecting `.anonHole _ _`). -/
def fdHoleMatchesStaticTy (krate : Crate) (aliasFuel : Nat) (fd : FunDecl)
    (h : SymHole) (ty : SymTy) : Bool :=
  match fd.body with
  | none => false
  | some body =>
    match h with
    | .localHole x C =>
      match body.locals.find? (·.index == x) with
      | none => false
      | some l =>
        match (SymTy.ofLLBCTy? krate aliasFuel l.ty).map (·.substRegion RegionVar.normalizeSig) with
        | none => false
        | some τ_x =>
          let subTy? :=
            match x == 1, τ_x.stripPatterns, C with
            | true, .rawPtr innerTy .Mut, .borrowMut _ C_in =>
              fdValCtxSubTy? krate C_in innerTy
            | _, _, _ =>
              fdValCtxSubTy? krate C τ_x
          match subTy? with
          | some τ_sub => ty.eqUpToErasedRegions τ_sub
          | none => false
    | .anonHole _ _ => false

/-- Whether `v` contains a `.loanMut ℓ (.array _ len)` sub-value. -/
def SymVal.containsLoanMutArray (ℓ : LLBC.Loan) (len : Nat) : SymVal → Bool
  | .loanMut ℓ' (.array _ len') => ℓ' == ℓ && len' == len
  | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.containsLoanMutArray ℓ len
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, _⟩ => f.containsLoanMutArray ℓ len
  | _ => false
termination_by v => sizeOf v
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := list_mem_sizeOf_lt ‹_›; omega)

/-- Whether `Ω` contains `.loanMut ℓ (.array _ len)` in `locals`, `anons`, or `abs` (`[P0-UNSIZE-GUARDS]`). -/
def SymState.hasLoanMutArray (Ω : SymState) (ℓ : LLBC.Loan) (len : Nat) : Bool :=
  Ω.locals.toList.any (fun (_, s) => match s with
    | .dead _ => false | .live v => v.containsLoanMutArray ℓ len) ||
  Ω.anons.toList.any (fun (_, v) => v.containsLoanMutArray ℓ len) ||
  Ω.abs.any fun A => A.entries.any fun
    | .loanMut ℓ' (.array _ len') => ℓ' == ℓ && len' == len
    | .borrowMut _ v | .loanShr _ v => v.containsLoanMutArray ℓ len
    | _ => false

/-- Whether `Ω` backs shared/two-phase loan `ℓ` with an array of length `len` (`[P0-UNSIZE-GUARDS]`). -/
def SymState.hasLoanShrArray (Ω : SymState) (ℓ : LLBC.Loan) (len : Nat) : Bool :=
  match (findLoanShr? Ω ℓ).bind (·.read? Ω) with
  | some (.loanShr _ (.array _ es)) => es.length == len
  | _ => false

theorem SymState.hasLoanShrArray_imp_findLoanShr_isSome {Ω : SymState} {ℓ : LLBC.Loan} {len : Nat}
    (h : Ω.hasLoanShrArray ℓ len = true) : (findLoanShr? Ω ℓ).isSome = true := by
  unfold SymState.hasLoanShrArray at h
  cases hfind : findLoanShr? Ω ℓ <;> simp [hfind] at h ⊢

/-- Readiness guard `[P0-EXPREFMUT-GUARD]` ensuring `expandSymRefMut` does not expand `.symB σ`
    while a `canEnd = true` DAG pipe abstraction holding `.projLoans σ` still has other active
    loans (or unresolved `parents`). -/
def expandSymRefMutReady (Ω : SymState) (σ : SymId) : Bool :=
  Ω.abs.all fun A =>
    if A.entries.any (fun e => e.isActiveLoan && e.symId? == some σ) then
      !A.canEnd || (A.parents.isEmpty && A.entries.all (fun e => !e.isActiveLoan || e.symId? == some σ))
    else true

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

/-- Whether `τ` is an unsized slice type `.slice _`. -/
def SymTy.isSlice : SymTy → Bool
  | .slice _ => true
  | _ => false

@[simp] theorem SymTy.isSlice_eq_true_iff {τ : SymTy} :
    τ.isSlice = true ↔ ∃ elemTy, τ = .slice elemTy := by
  cases τ <;> simp [SymTy.isSlice]

@[simp] theorem SymTy.isSlice_eq_false_iff {τ : SymTy} :
    τ.isSlice = false ↔ ∀ elemTy, τ ≠ .slice elemTy := by
  cases τ <;> simp [SymTy.isSlice]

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

/- Refresh every `.sym σ τ` inside a copyable value `v` with a fresh `.sym σ' τ`
   strictly within `[s₀, s₁)` (`s₀ ≤ s₁`), preserving `UniqueSym` across multi-operand
   expressions and extending `Γ` via `Γ.aliasSymTyped σ τ σ_new`. -/
mutual
  inductive RefreshCopyValRange {Eff : Effect.{0}} (krate : Crate) {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) :
      SymId → SymId → SymVal → SymVal → List SymId → (SymValEnv ctx → SymValEnv ctx) → Prop where
    | leafPlain {s₀ s₁ : SymId} {v : SymVal}
        (hle : s₀ ≤ s₁)
        (hleaf : (match v with
          | .bool _ | .int _ _ | .char _ | .fnDef _
          | .borrowShr _ _ | .borrowFake _ => true
          | _ => false) = true) :
        RefreshCopyValRange krate ctx Ω s₀ s₁ v v [] id
    | sym {s₀ s₁ : SymId} {σ σ_new : SymId} {τ : SymTy}
        (hfresh : Ω.SymFresh σ_new)
        (hbounds : s₀ ≤ σ_new ∧ σ_new < s₁) :
        RefreshCopyValRange krate ctx Ω s₀ s₁ (.sym σ τ) (.sym σ_new τ) [σ_new]
          (fun Γ => Γ.aliasSymTyped σ τ σ_new)
    | tuple {s₀ s₁ : SymId} {fs fs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
        (hlist : RefreshCopyValListRange krate ctx Ω s₀ s₁ fs fs' newSyms upd) :
        RefreshCopyValRange krate ctx Ω s₀ s₁ (.tuple fs) (.tuple fs') newSyms upd
    | variant {s₀ s₁ : SymId} {tyId : TypeDeclId} {vid : VariantId} {disc : Int}
        {fs fs' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
        (hlist : RefreshCopyValListRange krate ctx Ω s₀ s₁ fs fs' newSyms upd) :
        RefreshCopyValRange krate ctx Ω s₀ s₁ (.variant tyId vid disc fs) (.variant tyId vid disc fs') newSyms upd
    | array {s₀ s₁ : SymId} {elemTy : SymTy} {es es' : List SymVal} {newSyms : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
        (hlist : RefreshCopyValListRange krate ctx Ω s₀ s₁ es es' newSyms upd) :
        RefreshCopyValRange krate ctx Ω s₀ s₁ (.array elemTy es) (.array elemTy es') newSyms upd

  inductive RefreshCopyValListRange {Eff : Effect.{0}} (krate : Crate) {fd : FunDecl}
      (ctx : PolyTyCtx Eff krate fd) (Ω : SymState) :
      SymId → SymId → List SymVal → List SymVal → List SymId → (SymValEnv ctx → SymValEnv ctx) → Prop where
    | nil {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) :
        RefreshCopyValListRange krate ctx Ω s₀ s₁ [] [] [] id
    | cons {s₀ s_mid s₁ : SymId} {v v' : SymVal} {vs vs' : List SymVal}
        {ns₁ ns₂ : List SymId} {u₁ u₂ : SymValEnv ctx → SymValEnv ctx}
        (hhd : RefreshCopyValRange krate ctx Ω s₀ s_mid v v' ns₁ u₁)
        (htl : RefreshCopyValListRange krate ctx Ω s_mid s₁ vs vs' ns₂ u₂) :
        RefreshCopyValListRange krate ctx Ω s₀ s₁ (v :: vs) (v' :: vs') (ns₁ ++ ns₂) (u₂ ∘ u₁)
end

mutual
  theorem RefreshCopyValRange.bounds {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
      {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {s₀ s₁ : SymId}
      {v v' : SymVal} {ns : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValRange krate ctx Ω s₀ s₁ v v' ns upd) :
      s₀ ≤ s₁ ∧ (∀ s ∈ ns, s₀ ≤ s ∧ s < s₁) := by
    cases h with
    | leafPlain hle _ => exact ⟨hle, fun _ hm => by cases hm⟩
    | sym _ hb => exact ⟨Nat.le_trans hb.1 (Nat.le_of_lt hb.2), fun s hm => by
        simp only [List.mem_singleton] at hm; subst hm; exact hb⟩
    | tuple hlist | variant hlist | array hlist => exact RefreshCopyValListRange.bounds hlist

  theorem RefreshCopyValListRange.bounds {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
      {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {s₀ s₁ : SymId}
      {vs vs' : List SymVal} {ns : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
      (h : RefreshCopyValListRange krate ctx Ω s₀ s₁ vs vs' ns upd) :
      s₀ ≤ s₁ ∧ (∀ s ∈ ns, s₀ ≤ s ∧ s < s₁) := by
    cases h with
    | nil hle => exact ⟨hle, fun _ hm => by cases hm⟩
    | cons hhd htl =>
      have b1 := RefreshCopyValRange.bounds hhd
      have b2 := RefreshCopyValListRange.bounds htl
      refine ⟨Nat.le_trans b1.1 b2.1, fun s hm => ?_⟩
      rcases List.mem_append.mp hm with h1 | h2
      · exact ⟨(b1.2 s h1).1, Nat.lt_of_lt_of_le (b1.2 s h1).2 b2.1⟩
      · exact ⟨Nat.le_trans b1.1 (b2.2 s h2).1, (b2.2 s h2).2⟩
end

theorem RefreshCopyValRange.le {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {s₀ s₁ : SymId}
    {v v' : SymVal} {ns : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
    (h : RefreshCopyValRange krate ctx Ω s₀ s₁ v v' ns upd) : s₀ ≤ s₁ :=
  h.bounds.1

theorem RefreshCopyValListRange.le {Eff : Effect.{0}} {krate : Crate} {fd : FunDecl}
    {ctx : PolyTyCtx Eff krate fd} {Ω : SymState} {s₀ s₁ : SymId}
    {vs vs' : List SymVal} {ns : List SymId} {upd : SymValEnv ctx → SymValEnv ctx}
    (h : RefreshCopyValListRange krate ctx Ω s₀ s₁ vs vs' ns upd) : s₀ ≤ s₁ :=
  h.bounds.1

def RefreshCopyVal {Eff : Effect.{0}} (krate : Crate) {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    (v v' : SymVal) (newSyms : List SymId) (upd : SymValEnv ctx → SymValEnv ctx) : Prop :=
  ∃ s₀ s₁, Ω.freshSym ≤ s₀ ∧ RefreshCopyValRange krate ctx Ω s₀ s₁ v v' newSyms upd

def RefreshCopyValList {Eff : Effect.{0}} (krate : Crate) {fd : FunDecl}
    (ctx : PolyTyCtx Eff krate fd) (Ω : SymState)
    (vs vs' : List SymVal) (newSyms : List SymId) (upd : SymValEnv ctx → SymValEnv ctx) : Prop :=
  ∃ s₀ s₁, Ω.freshSym ≤ s₀ ∧ RefreshCopyValListRange krate ctx Ω s₀ s₁ vs vs' newSyms upd

/-- Semantic type-matching extension of `valMatchesErasedTy` allowing post-`endMutLoanLocal`
    unsized array locals `.sym _ (.slice et)` / `.symB _ (.slice et)` to be read/moved/borrowed
    at `.array et' _`. -/
def semValMatchesErasedTy (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (v : SymVal) (ty : SymTy) : Bool :=
  valMatchesErasedTy krate opaqueAdts v ty ||
  match v, ty with
  | .sym _ (.slice et), .array et' _
  | .symB _ (.slice et), .array et' _ => et.eqUpToErasedRegions et'
  | _, _ => false

theorem semValMatchesErasedTy_of_valMatches {krate : Crate} {opaqueAdts : List TypeDeclId}
    {v : SymVal} {ty : SymTy} (h : valMatchesErasedTy krate opaqueAdts v ty = true) :
    semValMatchesErasedTy krate opaqueAdts v ty = true := by
  simp [semValMatchesErasedTy, h]

/-- Read the symbolic value behind a `SymReadTarget` (handling holes, `'static` loans, and globals). -/
inductive ReadTargetVal {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) : SymReadTarget → SymVal → SymTy → Prop where
  | hole {t : SymReadTarget} {v_raw v : SymVal} {τ : SymTy}
      (ht : t.isHoleTarget = true) (hread : t.read? Ω = some v_raw)
      (hstrip : v_raw.stripLoans = v)
      (hty : semValMatchesErasedTy krate opaqueAdts v τ = true) :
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

/-- Parameterized `MiniRust.LLBC.Reg.Place` expression evaluation over monotonic fresh-symbol range `[s₀, s₁)`. -/
inductive EvalPlaceExprWithRange {Eff : Effect.{0}} (krate : Crate)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd)
    (evalOp : SymId → SymId → SymState → Operand → SymVal → (τ : SymTy) → SymState →
      (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) → Prop) :
    SymId → SymId → SymState → MiniRust.LLBC.Reg.Place → SymPlace → SymState →
    (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop where
  | local {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) (Ω : SymState) (x : LocalId) (ty : Ty) :
      EvalPlaceExprWithRange krate ctx evalOp s₀ s₁ Ω
        { kind := .Local x, ty } (.ofLocal x) Ω (fun env => pure env)
  | global {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) (Ω : SymState) (gid : GlobalDeclId) (gs : GenericArgs) (ty : Ty) :
      EvalPlaceExprWithRange krate ctx evalOp s₀ s₁ Ω
        { kind := .Global gid gs, ty } (.ofGlobal gid) Ω (fun env => pure env)
  | deref {s₀ s₁ : SymId} {Ω Ω' : SymState} (base : MiniRust.LLBC.Reg.Place) (ty : Ty) (sp : SymPlace)
      (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
      (hbase : EvalPlaceExprWithRange krate ctx evalOp s₀ s₁ Ω base sp Ω' it) :
      EvalPlaceExprWithRange krate ctx evalOp s₀ s₁ Ω
        { kind := .Projection base .Deref, ty } (sp.push .deref) Ω' it
  | field {s₀ s₁ : SymId} {Ω Ω' : SymState} (base : MiniRust.LLBC.Reg.Place) (vid? : Option VariantId)
      (fid : FieldId) (ty : Ty) (sp : SymPlace)
      (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
      (hbase : EvalPlaceExprWithRange krate ctx evalOp s₀ s₁ Ω base sp Ω' it) :
      EvalPlaceExprWithRange krate ctx evalOp s₀ s₁ Ω
        { kind := .Projection base (.Field vid? fid), ty } (sp.push (.field vid? fid)) Ω' it
  | index {s₀ s_b s₁ : SymId} {Ω Ω₁ Ω₂ : SymState} {base : MiniRust.LLBC.Reg.Place} {offsetOp : Operand}
      {fromEnd : Bool} {ty : Ty} {sp : SymPlace}
      {it_base : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {v_idx : SymVal} {idx? : Option Nat}
      {it_idx : SymExecEnv ctx → ITree (termE ⊕ₑ Eff)
        (SymExecEnv ctx × ctx.carrier (.scalar (.Integer (.Unsigned .Usize))))}
      (hbase : EvalPlaceExprWithRange krate ctx evalOp s₀ s_b Ω base sp Ω₁ it_base)
      (hidxOp : evalOp s_b s₁ Ω₁ offsetOp v_idx (.scalar (.Integer (.Unsigned .Usize))) Ω₂ it_idx)
      (hidxNat : idx? = (match v_idx with | .int _ n => if 0 ≤ n then some n.toNat else none | _ => none)) :
      EvalPlaceExprWithRange krate ctx evalOp s₀ s₁ Ω
        { kind := .Projection base (.Index offsetOp fromEnd), ty } (sp.push (.index idx? fromEnd)) Ω₂
        (fun env => do
          let env₁ ← it_base env
          let (env₂, _) ← it_idx env₁
          pure env₂)
  | subslice {s₀ s_b s_f s₁ : SymId} {Ω Ω₁ Ω₂ Ω₃ : SymState} {base : MiniRust.LLBC.Reg.Place} {fromOp toOp : Operand}
      {fromEnd : Bool} {ty : Ty} {sp : SymPlace}
      {it_base : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {v_from v_to : SymVal} {from? to? : Option Nat}
      {it_from : SymExecEnv ctx → ITree (termE ⊕ₑ Eff)
        (SymExecEnv ctx × ctx.carrier (.scalar (.Integer (.Unsigned .Usize))))}
      {it_to : SymExecEnv ctx → ITree (termE ⊕ₑ Eff)
        (SymExecEnv ctx × ctx.carrier (.scalar (.Integer (.Unsigned .Usize))))}
      (hbase : EvalPlaceExprWithRange krate ctx evalOp s₀ s_b Ω base sp Ω₁ it_base)
      (hfrom : evalOp s_b s_f Ω₁ fromOp v_from (.scalar (.Integer (.Unsigned .Usize))) Ω₂ it_from)
      (hto : evalOp s_f s₁ Ω₂ toOp v_to (.scalar (.Integer (.Unsigned .Usize))) Ω₃ it_to)
      (hfNat : from? = (match v_from with | .int _ n => if 0 ≤ n then some n.toNat else none | _ => none))
      (htNat : to? = (match v_to with | .int _ n => if 0 ≤ n then some n.toNat else none | _ => none)) :
      EvalPlaceExprWithRange krate ctx evalOp s₀ s₁ Ω
        { kind := .Projection base (.Subslice fromOp toOp fromEnd), ty }
        (sp.push (.subslice from? to? fromEnd)) Ω₃
        (fun env => do
          let env₁ ← it_base env
          let (env₂, _) ← it_from env₁
          let (env₃, _) ← it_to env₂
          pure env₃)
  | ptrMetadata {s₀ s₁ : SymId} {Ω Ω' : SymState} (base : MiniRust.LLBC.Reg.Place) (ty : Ty) (sp : SymPlace)
      (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx))
      (hbase : EvalPlaceExprWithRange krate ctx evalOp s₀ s₁ Ω base sp Ω' it) :
      EvalPlaceExprWithRange krate ctx evalOp s₀ s₁ Ω
        { kind := .Projection base .PtrMetadata, ty } (sp.push .ptrMetadata) Ω' it

mutual
  /-- Check whether every projection index/subslice operand inside `pl` is non-moving (`Copy`/`Const`). -/
  def _root_.MiniRust.LLBC.Reg.Place.projOperandsAllNonMoving : MiniRust.LLBC.Reg.Place → Bool
    | ⟨.Local _, _⟩ | ⟨.Global _ _, _⟩ => true
    | ⟨.Projection base (.Index op _), _⟩ =>
      base.projOperandsAllNonMoving && op.isNonMoving
    | ⟨.Projection base (.Subslice fOp tOp _), _⟩ =>
      base.projOperandsAllNonMoving && fOp.isNonMoving && tOp.isNonMoving
    | ⟨.Projection base _, _⟩ => base.projOperandsAllNonMoving
  termination_by pl => sizeOf pl

  /-- Check whether an `Operand` never performs a destructive `.Move` (`Const` or `.Copy` with non-moving index operands). -/
  def _root_.MiniRust.LLBC.Reg.Operand.isNonMoving : MiniRust.LLBC.Reg.Operand → Bool
    | .Const _ => true
    | .Copy pl => pl.projOperandsAllNonMoving
    | .Move _ => false
  termination_by op => sizeOf op
end

/-- Parameterized `Operand` (`Copy`, `Move`, `Const`) evaluation over monotonic fresh-symbol range `[s₀, s₁)`. -/
inductive EvalOperandWithRange {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (evalPl : SymId → SymId → SymState → MiniRust.LLBC.Reg.Place → SymPlace → SymState →
      (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop) :
    SymId → SymId → SymState → Operand → SymVal → (τ : SymTy) → SymState →
    (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) → Prop where
  | copy {s₀ s_pl s₁ : SymId} {Ω Ω_pl : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {v v_copy : SymVal} {τ : SymTy} {newSyms : List SymId}
      {upd : SymValEnv ctx → SymValEnv ctx}
      (valOf : SymExecEnv ctx → Option (ctx.carrier τ))
      (hexpr : evalPl s₀ s_pl Ω pl sp Ω_pl it_pl)
      (hbounds : PlaceBoundsOk Ω_pl sp)
      (hres : ResolvePlaceRead Ω_pl sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω_pl t v τ)
      (htyPl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧ τ.eqUpToRegions ty_pl = true)
      (hnoLoans : v.hasLoans = false)
      (hnoMut : v.hasMutOrResBorrows = false)
      (hnoBot : v.hasNoBot = true)
      (hcopyTy : τ.isCopyable krate opaqueAdts ctx = true)
      (hrefresh : RefreshCopyValRange krate ctx Ω_pl s_pl s₁ v v_copy newSyms upd)
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω_pl env.vals v τ a) :
      EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω (.Copy pl) v_copy τ Ω_pl
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁.withVals upd, a)
          | none => Aeneas.ITree.ub "missing sym val")
  | copyStatic {s₀ s_pl s₁ : SymId} {Ω Ω_pl : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {gid : GlobalDeclId} {entry : StaticGlobalEntry Eff krate fd ctx}
      {σ_new : SymId}
      (hexpr : evalPl s₀ s_pl Ω pl sp Ω_pl it_pl)
      (hbounds : PlaceBoundsOk Ω_pl sp)
      (hres : ResolvePlaceRead Ω_pl sp t)
      (ht : (t = .staticLoan entry.loanId entry.symTy [] ∧
              Ω_pl.getStaticLoan? entry.loanId = some entry.symTy) ∨ t = .global gid [])
      (hsglob : sglob gid = some entry)
      (htyPl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧
        entry.symTy.eqUpToRegions ty_pl = true)
      (hcopyTy : entry.symTy.isCopyable krate opaqueAdts ctx = true)
      (hfresh : Ω_pl.SymFresh σ_new)
      (hbounds_sym : s_pl ≤ σ_new ∧ σ_new < s₁) :
      EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω (.Copy pl)
        (.sym σ_new entry.symTy) entry.symTy Ω_pl
        (fun env => do
          let env₁ ← it_pl env
          pure (env₁.insertVal σ_new entry.symTy entry.layer1, entry.layer1))
  | copyDynStatic {s₀ s_pl s₁ : SymId} {Ω Ω_pl : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {ℓ : LLBC.Loan} {ty : SymTy} {σ_new : SymId}
      (hexpr : evalPl s₀ s_pl Ω pl sp Ω_pl it_pl)
      (hbounds : PlaceBoundsOk Ω_pl sp)
      (hres : ResolvePlaceRead Ω_pl sp (.staticLoan ℓ ty []))
      (hstat : Ω_pl.getStaticLoan? ℓ = some ty)
      (hnotGlob : ∀ gid entry, sglob gid = some entry → entry.loanId ≠ ℓ)
      (htyPl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧
        ty.eqUpToRegions ty_pl = true)
      (hcopyTy : ty.isCopyable krate opaqueAdts ctx = true)
      (hfresh : Ω_pl.SymFresh σ_new)
      (hbounds_sym : s_pl ≤ σ_new ∧ σ_new < s₁) :
      EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω (.Copy pl)
        (.sym σ_new ty) ty Ω_pl
        (fun env => do
          let env₁ ← it_pl env
          match env₁.vals.stat ℓ ty with
          | some a => pure (env₁.insertVal σ_new ty a, a)
          | none => Aeneas.ITree.ub "missing dynStatic loan val")
  | move {s₀ s₁ : SymId} {Ω Ω_pl Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h : SymHole} {v : SymVal} {τ : SymTy}
      (valOf : SymExecEnv ctx → Option (ctx.carrier τ))
      (hexpr : evalPl s₀ s₁ Ω pl sp Ω_pl it_pl)
      (hbounds : PlaceBoundsOk Ω_pl sp)
      (hres : ResolvePlace Ω_pl sp h)
      (hbox : noAliasedBoxDerefPtr Ω_pl sp = true)
      (hnotInShr : h.insideLoanShr = false)
      (hread : h.read? Ω_pl = some v)
      (hnoLoans : v.hasLoans = false)
      (hnoBot : v.srHasNoBot = true)
      (hnoIgn : v.hasIgnored = false)
      (hnoBoxPtr : (boxDerefPtrPlacesInVal v).isEmpty = true)
      (hty : placeSymTy? krate ctx.aliasFuel pl = some τ)
      (htym : semValMatchesErasedTy krate opaqueAdts v τ = true)
      (hwrite : h.write? Ω_pl (.bot τ) = some Ω')
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω_pl env.vals v τ a) :
      EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω (.Move pl) v τ Ω'
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁, a)
          | none => Aeneas.ITree.ub "missing sym val")
  | constBool {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) {Ω : SymState} (b : Bool) (ty : Ty)
      (hty : ty = .Scalar .Bool) :
      EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω (.Const ⟨.Bool b, ty⟩)
        (.bool b) (.scalar .Bool) Ω
        (fun env => pure (env, cast ctx.carrier_bool.symm b))
  | constUInt {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) {Ω : SymState} (uty : UIntTy) (n : Int) (ty : Ty) (u : UScalar 64 uty)
      (hu : UScalar.ofInt? 64 uty n = some u) :
      EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω
        (.Const ⟨.Integer { ty := .Unsigned uty, value := n }, ty⟩)
        (.int (.Unsigned uty) n) (.scalar (.Integer (.Unsigned uty))) Ω
        (fun env => pure (env, cast (ctx.carrier_uint uty).symm u))
  | constSInt {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) {Ω : SymState} (ity : IntTy) (n : Int) (ty : Ty) (i : IScalar 64 ity)
      (hi : IScalar.ofInt? 64 ity n = some i) :
      EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω
        (.Const ⟨.Integer { ty := .Signed ity, value := n }, ty⟩)
        (.int (.Signed ity) n) (.scalar (.Integer (.Signed ity))) Ω
        (fun env => pure (env, cast (ctx.carrier_int ity).symm i))
  | constChar {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) {Ω : SymState} (c : Char) (ty : Ty)
      (hty : ty = .Scalar .Char) :
      EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω (.Const ⟨.Char c, ty⟩)
        (.char c) (.scalar .Char) Ω
        (fun env => pure (env, cast ctx.carrier_char.symm c))
  | constFn {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) {Ω : SymState} (fp : FnPtr) (ty : Ty) (rs : List RegionVar)
      (heq : ctx.carrier (.fnDef fp.erase rs) = Unit) :
      EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω (.Const ⟨.FnDef fp, ty⟩)
        (.fnDef fp.erase) (.fnDef fp.erase rs) Ω
        (fun env => pure (env, cast heq.symm ()))
  | constUnit {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) {Ω : SymState} (ty : Ty) :
      EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω (.Const ⟨.Adt none [], ty⟩)
        (.tuple []) .unit Ω
        (fun env => pure (env, cast ctx.carrier_unit.symm ()))
  | constRefGlobal {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) {Ω : SymState} (gid : GlobalDeclId) (gs : GenericArgs) (ty : Ty)
      (entry : StaticGlobalEntry Eff krate fd ctx)
      (hsglob : sglob gid = some entry)
      (hstat : Ω.getStaticLoan? entry.loanId = some entry.symTy) :
      EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω (.Const ⟨.RefGlobal gid gs, ty⟩)
        (.borrowShr entry.loanId entry.symTy) (.ref .erased entry.symTy .Shared) Ω
        (fun env => pure (env, cast (ctx.carrier_ref .erased entry.symTy .Shared).symm entry.layer1))
  | constStr {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) {Ω : SymState} (s : String) (ty : Ty) (ℓ : LLBC.Loan)
      {gid : GlobalDeclId} {entry : StaticGlobalEntry Eff krate fd ctx}
      (hsglob : sglob gid = some entry)
      (hloan : entry.loanId = ℓ)
      (hty : entry.symTy = .slice (.scalar (.Integer (.Unsigned .U8))))
      (hstat : Ω.getStaticLoan? ℓ = some (.slice (.scalar (.Integer (.Unsigned .U8)))))
      (hbytes : (cast (ctx.carrier_slice (.scalar (.Integer (.Unsigned .U8))))
        (cast (congrArg ctx.carrier hty) entry.layer1)).map
        (fun u => (cast (ctx.carrier_uint .U8) u).val.toNat) = s.toUTF8.toList.map UInt8.toNat) :
      EvalOperandWithRange krate opaqueAdts ctx sglob evalPl s₀ s₁ Ω (.Const ⟨.Str s, ty⟩)
        (.borrowShr ℓ (.slice (.scalar (.Integer (.Unsigned .U8)))))
        (.ref .erased (.slice (.scalar (.Integer (.Unsigned .U8)))) .Shared) Ω
        (fun env => pure (env,
          cast (ctx.carrier_ref .erased (.slice (.scalar (.Integer (.Unsigned .U8)))) .Shared).symm
            (cast (congrArg ctx.carrier hty) entry.layer1)))

/-- Fuel-indexed `EvalPlaceExprRange` / `EvalOperandRange` step tying the knot without `mutual` kernel checks. -/
def EvalPlaceExprAtRange {Eff : Effect.{0}} (krate : Crate)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (opaqueAdts : List TypeDeclId) :
    Nat → SymId → SymId → SymState → MiniRust.LLBC.Reg.Place → SymPlace → SymState →
    (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) → Prop
  | 0, _, _, _, _, _, _, _ => False
  | n + 1, s₀, s₁, Ω, pl, sp, Ω', it =>
    EvalPlaceExprWithRange krate ctx
      (fun a b Ω₁ op v τ Ω₂ it' =>
        EvalOperandWithRange krate opaqueAdts ctx sglob (EvalPlaceExprAtRange krate ctx sglob opaqueAdts n)
          a b Ω₁ op v τ Ω₂ it')
      s₀ s₁ Ω pl sp Ω' it

/-- Fuel-indexed `Operand` evaluation at `n` over `[s₀, s₁)`. -/
def EvalOperandAtRange {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (n : Nat) (s₀ s₁ : SymId) (Ω : SymState) (op : Operand) (v : SymVal) (τ : SymTy) (Ω' : SymState)
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) : Prop :=
  EvalOperandWithRange krate opaqueAdts ctx sglob (EvalPlaceExprAtRange krate ctx sglob opaqueAdts n)
    s₀ s₁ Ω op v τ Ω' it

/-- Fuel-complete `MiniRust.LLBC.Reg.Place` evaluation in `(Ω, env)` over `[s₀, s₁)`. -/
def EvalPlaceExprRange {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (s₀ s₁ : SymId) (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (Ω' : SymState)
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) : Prop :=
  ∃ n, EvalPlaceExprAtRange krate ctx sglob opaqueAdts n s₀ s₁ Ω pl sp Ω' it

/-- Fuel-complete `Operand` evaluation (`Copy`, `Move`, `Const`) in `(Ω, env)` over `[s₀, s₁)`. -/
def EvalOperandRange {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (s₀ s₁ : SymId) (Ω : SymState) (op : Operand) (v : SymVal) (τ : SymTy) (Ω' : SymState)
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) : Prop :=
  ∃ n, EvalOperandAtRange krate opaqueAdts ctx sglob n s₀ s₁ Ω op v τ Ω' it

/-- Fuel-complete `MiniRust.LLBC.Reg.Place` evaluation starting at `Ω.freshSym`. -/
def EvalPlaceExpr {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (pl : MiniRust.LLBC.Reg.Place) (sp : SymPlace) (Ω' : SymState)
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)) : Prop :=
  ∃ s₀ s₁, Ω.freshSym ≤ s₀ ∧ EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω' it

/-- Fuel-complete `Operand` evaluation starting at `Ω.freshSym`. -/
def EvalOperand {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (op : Operand) (v : SymVal) (τ : SymTy) (Ω' : SymState)
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) : Prop :=
  ∃ s₀ s₁, Ω.freshSym ≤ s₀ ∧ EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ Ω' it

theorem EvalPlaceExprAtRange_le {Eff : Effect.{0}} {krate : Crate}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {opaqueAdts : List TypeDeclId} :
    ∀ (n : Nat) {s₀ s₁ : SymId} {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {Ω' : SymState} {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)},
      EvalPlaceExprAtRange krate ctx sglob opaqueAdts n s₀ s₁ Ω pl sp Ω' it → s₀ ≤ s₁
  | 0, _, _, _, _, _, _, _, h => False.elim h
  | n + 1, s₀, s₁, Ω, pl, sp, Ω', it, h => by
    have hOp : ∀ {a b : SymId} {Ω₁ : SymState} {op : Operand} {v : SymVal} {τ : SymTy} {Ω₂ : SymState}
        {it' : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)},
        EvalOperandWithRange krate opaqueAdts ctx sglob
          (EvalPlaceExprAtRange krate ctx sglob opaqueAdts n) a b Ω₁ op v τ Ω₂ it' → a ≤ b := by
      intro a b Ω₁ op v τ Ω₂ it' ho
      cases ho with
      | copy _ hex _ _ _ _ _ _ _ _ href _ =>
        exact Nat.le_trans (EvalPlaceExprAtRange_le n hex) href.le
      | copyStatic hex _ _ _ _ _ _ _ hb =>
        exact Nat.le_trans (EvalPlaceExprAtRange_le n hex) (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))
      | copyDynStatic hex _ _ _ _ _ _ _ hb =>
        exact Nat.le_trans (EvalPlaceExprAtRange_le n hex) (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))
      | move _ hex => exact EvalPlaceExprAtRange_le n hex
      | constBool hle | constUInt hle | constSInt hle | constChar hle
      | constFn hle | constUnit hle | constRefGlobal hle | constStr hle => exact hle
    induction h with
    | «local» hle | global hle => exact hle
    | deref _ _ _ _ _ ih | field _ _ _ _ _ _ _ ih | ptrMetadata _ _ _ _ _ ih => exact ih
    | index hbase hidx _ ih => exact Nat.le_trans ih (hOp hidx)
    | subslice hbase hf ht _ _ ih => exact Nat.le_trans ih (Nat.le_trans (hOp hf) (hOp ht))

theorem EvalOperandAtRange_le {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {n : Nat} {s₀ s₁ : SymId} {Ω : SymState} {op : Operand} {v : SymVal} {τ : SymTy} {Ω' : SymState}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (h : EvalOperandAtRange krate opaqueAdts ctx sglob n s₀ s₁ Ω op v τ Ω' it) : s₀ ≤ s₁ := by
  cases h with
  | copy _ hex _ _ _ _ _ _ _ _ href _ =>
    exact Nat.le_trans (EvalPlaceExprAtRange_le n hex) href.le
  | copyStatic hex _ _ _ _ _ _ _ hb =>
    exact Nat.le_trans (EvalPlaceExprAtRange_le n hex) (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))
  | copyDynStatic hex _ _ _ _ _ _ _ hb =>
    exact Nat.le_trans (EvalPlaceExprAtRange_le n hex) (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))
  | move _ hex => exact EvalPlaceExprAtRange_le n hex
  | constBool hle | constUInt hle | constSInt hle | constChar hle
  | constFn hle | constUnit hle | constRefGlobal hle | constStr hle => exact hle

theorem EvalPlaceExprRange.le {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {Ω' : SymState}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (h : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω' it) : s₀ ≤ s₁ :=
  let ⟨n, hn⟩ := h; EvalPlaceExprAtRange_le n hn

theorem EvalOperandRange.le {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω : SymState} {op : Operand} {v : SymVal} {τ : SymTy} {Ω' : SymState}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (h : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ Ω' it) : s₀ ≤ s₁ :=
  let ⟨_, hn⟩ := h; EvalOperandAtRange_le hn

theorem EvalPlaceExprRange.to_evalPlaceExpr {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace} {Ω' : SymState}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (h : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω' it) :
    EvalPlaceExpr krate opaqueAdts ctx sglob Ω pl sp Ω' it :=
  ⟨s₀, s₁, hs₀, h⟩

theorem EvalOperandRange.to_evalOperand {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω : SymState} {op : Operand} {v : SymVal} {τ : SymTy} {Ω' : SymState}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (h : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ Ω' it) :
    EvalOperand krate opaqueAdts ctx sglob Ω op v τ Ω' it :=
  ⟨s₀, s₁, hs₀, h⟩

theorem EvalPlaceExprRange.local {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    (s : SymId) (Ω : SymState) (x : LocalId) (ty : Ty) :
    EvalPlaceExprRange krate opaqueAdts ctx sglob s s Ω { kind := .Local x, ty } (.ofLocal x) Ω (fun env => pure env) :=
  ⟨1, .local (Nat.le_refl s) Ω x ty⟩

theorem EvalPlaceExpr.local {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    (Ω : SymState) (x : LocalId) (ty : Ty) :
    EvalPlaceExpr krate opaqueAdts ctx sglob Ω { kind := .Local x, ty } (.ofLocal x) Ω (fun env => pure env) :=
  ⟨Ω.freshSym, Ω.freshSym, Nat.le_refl _, EvalPlaceExprRange.local Ω.freshSym Ω x ty⟩

theorem EvalPlaceExpr.global {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    (Ω : SymState) (gid : GlobalDeclId) (gs : GenericArgs) (ty : Ty) :
    EvalPlaceExpr krate opaqueAdts ctx sglob Ω { kind := .Global gid gs, ty } (.ofGlobal gid) Ω (fun env => pure env) :=
  ⟨Ω.freshSym, Ω.freshSym, Nat.le_refl _, 1, .global (Nat.le_refl _) Ω gid gs ty⟩

theorem EvalOperand.constBool {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    (Ω : SymState) (b : Bool) (ty : Ty) (hty : ty = .Scalar .Bool) :
    EvalOperand krate opaqueAdts ctx sglob Ω (.Const ⟨.Bool b, ty⟩)
      (.bool b) (.scalar .Bool) Ω (fun env => pure (env, cast ctx.carrier_bool.symm b)) :=
  ⟨Ω.freshSym, Ω.freshSym, Nat.le_refl _, 0, .constBool (Nat.le_refl _) b ty hty⟩

theorem EvalOperand.constUnit {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    (Ω : SymState) (ty : Ty) :
    EvalOperand krate opaqueAdts ctx sglob Ω (.Const ⟨.Adt none [], ty⟩)
      (.tuple []) .unit Ω (fun env => pure (env, cast ctx.carrier_unit.symm ())) :=
  ⟨Ω.freshSym, Ω.freshSym, Nat.le_refl _, 0, .constUnit (Nat.le_refl _) ty⟩

theorem EvalOperandRange.constUnit {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    (s : SymId) (Ω : SymState) (ty : Ty) :
    EvalOperandRange krate opaqueAdts ctx sglob s s Ω (.Const ⟨.Adt none [], ty⟩)
      (.tuple []) .unit Ω (fun env => pure (env, cast ctx.carrier_unit.symm ())) :=
  ⟨0, .constUnit (Nat.le_refl s) ty⟩

theorem EvalOperandRange.move {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω Ω_pl Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
    {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
    {h : SymHole} {v : SymVal} {τ : SymTy}
    (valOf : SymExecEnv ctx → Option (ctx.carrier τ))
    (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω_pl it_pl)
    (hbounds : PlaceBoundsOk Ω_pl sp)
    (hres : ResolvePlace Ω_pl sp h)
    (hbox : noAliasedBoxDerefPtr Ω_pl sp = true)
    (hnotInShr : h.insideLoanShr = false)
    (hread : h.read? Ω_pl = some v)
    (hnoLoans : v.hasLoans = false)
    (hnoBot : v.srHasNoBot = true)
    (hnoIgn : v.hasIgnored = false)
    (hnoBoxPtr : (boxDerefPtrPlacesInVal v).isEmpty = true)
    (hty : placeSymTy? krate ctx.aliasFuel pl = some τ)
    (htym : valMatchesErasedTy krate opaqueAdts v τ = true)
    (hwrite : h.write? Ω_pl (.bot τ) = some Ω')
    (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω_pl env.vals v τ a) :
    EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Move pl) v τ Ω'
      (fun env => do
        let env₁ ← it_pl env
        match valOf env₁ with
        | some a => pure (env₁, a)
        | none => Aeneas.ITree.ub "missing sym val") :=
  let ⟨n, hn⟩ := hexpr
  ⟨n, .move valOf hn hbounds hres hbox hnotInShr hread hnoLoans hnoBot hnoIgn hnoBoxPtr hty
    (semValMatchesErasedTy_of_valMatches htym) hwrite hval⟩

theorem EvalOperand.move {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω_pl Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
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
    (hnoBoxPtr : (boxDerefPtrPlacesInVal v).isEmpty = true)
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
  let ⟨s₀, s₁, hs₀, hex⟩ := hexpr
  ⟨s₀, s₁, hs₀, EvalOperandRange.move valOf hex hbounds hres hbox hnotInShr hread hnoLoans hnoBot hnoIgn hnoBoxPtr hty htym hwrite hval⟩

/-- Evaluate a list of `Operand`s left-to-right over monotonic fresh-symbol range `[s₀, s₁)`. -/
inductive EvalOperandsRange {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx) :
    SymId → SymId → SymState → List Operand → List SymVal → (τs : List SymTy) → SymState →
    (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))) → Prop where
  | nil {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) (Ω : SymState) :
      EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω [] [] [] Ω (fun env => pure (env, ()))
  | single {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {op : Operand} {v : SymVal} {τ' τ : SymTy}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ')}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ' Ω₁ it)
      (heqR : τ'.eqUpToRegions τ = true := by cbv)
      (heq : ctx.carrier τ' = ctx.carrier τ := by rfl) :
      EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω [op] [v] [τ] Ω₁
        (if h : τ' = τ then h ▸ it else fun env => do let (e, a) ← it env; pure (e, cast heq a))
  | cons {s₀ s₁ s₂ : SymId} {Ω Ω₁ Ω₂ : SymState} {op₁ op₂ : Operand} {ops : List Operand}
      {v₁ v₂ : SymVal} {vs : List SymVal} {τ₁' τ₁ τ₂ : SymTy} {τs : List SymTy}
      {it₁ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ₁')}
      {it₂ : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType ((τ₂ :: τs).map ctx.carrier))}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op₁ v₁ τ₁' Ω₁ it₁)
      (hrest : EvalOperandsRange krate opaqueAdts ctx sglob s₁ s₂ Ω₁ (op₂ :: ops) (v₂ :: vs) (τ₂ :: τs) Ω₂ it₂)
      (heqR : τ₁'.eqUpToRegions τ₁ = true := by cbv)
      (heq : ctx.carrier τ₁' = ctx.carrier τ₁ := by rfl) :
      EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₂ Ω (op₁ :: op₂ :: ops) (v₁ :: v₂ :: vs) (τ₁ :: τ₂ :: τs) Ω₂
        (fun env => do
          let (env₁, a₁) ← (if h : τ₁' = τ₁ then h ▸ it₁ else fun env => do let (e, a) ← it₁ env; pure (e, cast heq a)) env
          let (env₂, tl) ← it₂ env₁
          pure (env₂, (a₁, tl)))

def EvalOperands {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (ops : List Operand) (vs : List SymVal) (τs : List SymTy) (Ω' : SymState)
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))) : Prop :=
  ∃ s₀ s₁, Ω.freshSym ≤ s₀ ∧ EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it

theorem EvalOperandsRange.le {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω : SymState} {ops : List Operand} {vs : List SymVal} {τs : List SymTy} {Ω' : SymState}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
    (h : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it) : s₀ ≤ s₁ := by
  induction h with
  | nil hle => exact hle
  | single hop _ _ => exact hop.le
  | cons hop _ _ _ ih => exact Nat.le_trans hop.le ih

theorem EvalOperandsRange.to_evalOperands {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω : SymState} {ops : List Operand} {vs : List SymVal} {τs : List SymTy} {Ω' : SymState}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
    (hs₀ : Ω.freshSym ≤ s₀)
    (h : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it) :
    EvalOperands krate opaqueAdts ctx sglob Ω ops vs τs Ω' it :=
  ⟨s₀, s₁, hs₀, h⟩

def unwrapBoxField0Place : MiniRust.LLBC.Reg.Place → MiniRust.LLBC.Reg.Place
  | { kind := .Projection base (.Field _ 0), .. } => unwrapBoxField0Place base
  | p => p

def llbcPlaceToBoxSymPlace? : MiniRust.LLBC.Reg.Place → Option SymPlace
  | { kind := .Local x, .. } => some (.ofLocal x)
  | { kind := .Global gid _, .. } => some (.ofGlobal gid)
  | { kind := .Projection base .Deref, .. } => (llbcPlaceToBoxSymPlace? base).map (·.push .deref)
  | { kind := .Projection base (.Field v? fid), .. } => (llbcPlaceToBoxSymPlace? base).map (·.push (.field v? fid))
  | _ => none

/-- Extract `Box` `SymPlace` and inner `SymTy` for `Cast("BoxDerefTransmute")`
    (requires `Operand.Copy` and at least one peeled `.Field _ 0` inner-pointer projection). -/
def extractBoxPlaceAndTy? (krate : Crate) (aliasFuel : Nat) (op : Operand) :
    Option (MiniRust.LLBC.Reg.Place × SymPlace × SymTy) :=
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

/-- Evaluate `Rvalue` in `(Ω, env)` over monotonic fresh-symbol range `[s₀, s₁)` returning
    `(v, τ, Ω', it)` (covers all 6 `BorrowKind`s, `BoxDerefTransmute`, `Unsize`,
    `OverflowMode`, `Div/Rem` UB, `Aggregate`, `Discriminant`, `Len`). -/
inductive EvalRvalRange {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx) :
    SymId → SymId → SymState → Rvalue → SymVal → (τ : SymTy) → SymState →
    (SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) → Prop where
  | use {s₀ s₁ : SymId} {Ω Ω' : SymState} {op : Operand} {wr : Bool} {v : SymVal} {τ : SymTy}
      {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op v τ Ω' it) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Use op wr) v τ Ω' it
  | refSharedAlloc {s₀ s₁ : SymId} {Ω Ω₁ Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h : SymHole} {v : SymVal} {ty : SymTy} {ρ : RegionVar} {ℓ : LLBC.Loan}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h)
      (hphys : h.hasPhysicalPlace = true)
      (hnotInShr : h.insideLoanShr = false)
      (hread : h.read? Ω₁ = some v)
      (htyPl : (∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) ∧
        noAliasedBoxDerefPtr Ω₁ sp = true ∧ (boxDerefPtrPlacesInVal v).isEmpty = true)
      (htym : semValMatchesErasedTy krate opaqueAdts v ty = true)
      (hnotLoanShr : v.isLoanShr = false)
      (hnoLoans : v.hasLoans = false)
      (hnoBot : v.srHasNoBot = true)
      (hnoRes : v.hasResBorrow = false)
      (hnoIgn : v.hasIgnored = false)
      (hnoSymB : v.hasNoSymB = true)
      (hfresh : Ω₁.LoanFresh ℓ)
      (hwrite : h.write? Ω₁ (.loanShr ℓ v) = some Ω')
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v ty a) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Ref pl .Shared)
        (.borrowShr ℓ ty) (.ref ρ ty .Shared) Ω'
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁.mintFreshLoan Ω₁.allLoans ℓ, cast (ctx.carrier_ref ρ ty .Shared).symm a)
          | none => Aeneas.ITree.ub "missing sym val")
  | refSharedReuse {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {ℓ : LLBC.Loan} {snap : SymVal} {ty : SymTy} {ρ : RegionVar}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (ht : t.isHoleTarget = true)
      (hread : t.read? Ω₁ = some (.loanShr ℓ snap))
      (htyPl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true)
      (htym : valMatchesErasedTy krate opaqueAdts snap ty = true)
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals snap ty a) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Ref pl .Shared)
        (.borrowShr ℓ ty) (.ref ρ ty .Shared) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁.mintFreshLoan Ω₁.allLoans ℓ, cast (ctx.carrier_ref ρ ty .Shared).symm a)
          | none => Aeneas.ITree.ub "missing sym val")
  | refSharedStatic {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {gid : GlobalDeclId} {entry : StaticGlobalEntry Eff krate fd ctx}
      (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp (.global gid []))
      (hsglob : sglob gid = some entry)
      (hstat : Ω₁.getStaticLoan? entry.loanId = some entry.symTy) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Ref pl .Shared)
        (.borrowShr entry.loanId entry.symTy) (.ref .erased entry.symTy .Shared) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          pure (env₁, cast (ctx.carrier_ref .erased entry.symTy .Shared).symm entry.layer1))
  | refMut {s₀ s₁ : SymId} {Ω Ω₁ Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {bk : BorrowKind} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h : SymHole} {v : SymVal} {ty : SymTy} {ρ : RegionVar} {ℓ : LLBC.Loan}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hbk : bk = .Mut ∨ bk = .UniqueImmutable)
      (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h)
      (hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
      (hphys : h.hasPhysicalPlace = true)
      (hnotInShr : h.insideLoanShr = false)
      (hread : h.read? Ω₁ = some v)
      (htyPl : (∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) ∧
        (boxDerefPtrPlacesInVal v).isEmpty = true)
      (htym : semValMatchesErasedTy krate opaqueAdts v ty = true)
      (hnoLoans : v.hasLoans = false)
      (hnoBot : v.srHasNoBot = true)
      (hnoRes : v.hasResBorrow = false)
      (hnoIgn : v.hasIgnored = false)
      (hfresh : Ω₁.LoanFresh ℓ)
      (hwrite : h.write? Ω₁ (.loanMut ℓ ty) = some Ω')
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v ty a) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Ref pl bk)
        (.borrowMut ℓ v) (.ref ρ ty .Mut) Ω'
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁.mintFreshLoan Ω₁.allLoans ℓ, cast (ctx.carrier_ref ρ ty .Mut).symm a)
          | none => Aeneas.ITree.ub "missing sym val")
  | refTwoPhase {s₀ s₁ : SymId} {Ω Ω₁ Ω' : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {h : SymHole} {v : SymVal} {ty : SymTy} {ρ : RegionVar} {ℓ : LLBC.Loan}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlace Ω₁ sp h)
      (hbox : noAliasedBoxDerefPtr Ω₁ sp = true)
      (hphys : h.hasPhysicalPlace = true)
      (hnotInShr : h.insideLoanShr = false)
      (hread : h.read? Ω₁ = some v)
      (htyPl : (∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true) ∧
        (boxDerefPtrPlacesInVal v).isEmpty = true)
      (htym : semValMatchesErasedTy krate opaqueAdts v ty = true)
      (hnotLoanShr : v.isLoanShr = false)
      (hnoLoans : v.hasLoans = false)
      (hnoBot : v.srHasNoBot = true)
      (hnoRes : v.hasResBorrow = false)
      (hnoIgn : v.hasIgnored = false)
      (hfresh : Ω₁.LoanFresh ℓ)
      (hwrite : h.write? Ω₁ (.loanShr ℓ v) = some Ω')
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v ty a) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Ref pl .TwoPhaseMut)
        (.borrowRes ℓ ty) (.ref ρ ty .Mut) Ω'
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁.mintFreshLoan Ω₁.allLoans ℓ, cast (ctx.carrier_ref ρ ty .Mut).symm a)
          | none => Aeneas.ITree.ub "missing sym val")
  | refFake {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {bk : BorrowKind} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {v : SymVal} {ty : SymTy}
      (valOf : SymExecEnv ctx → Option (ctx.carrier ty))
      (hbk : bk = .Shallow ∨ bk = .Fake)
      (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t v ty)
      (htyPl : ∃ ty_pl, placeSymTy? krate ctx.aliasFuel pl = some ty_pl ∧ ty.eqUpToRegions ty_pl = true)
      (htym : semValMatchesErasedTy krate opaqueAdts v ty = true)
      (hinit : v.srHasNoBot = true)
      (hval : ∀ env a, valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v ty a) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Ref pl bk)
        (.borrowFake ty) (.ref .erased ty .Shared) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | some a => pure (env₁, cast (ctx.carrier_ref .erased ty .Shared).symm a)
          | none => Aeneas.ITree.ub "missing sym val")
  | unaryScalar {s₀ s_op s₁ : SymId} {Ω Ω₁ : SymState} {unop : UnOp} {op : Operand}
      {v : SymVal} {s_in s_out : ScalarTy} {σ_out : SymId}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar s_in))}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s_op Ω op v (.scalar s_in) Ω₁ it_op)
      (hunop : unop = .Not ∨ (∃ m, unop = .Neg m) ∨ unop = .Cast (.Scalar s_out))
      (hs_eq : match unop with | .Cast (.Scalar dst) => s_out = dst | _ => s_out = s_in)
      (hfresh : Ω₁.SymFresh σ_out)
      (hbounds_sym : s_op ≤ σ_out ∧ σ_out < s₁) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.UnaryOp unop op)
        (.sym σ_out (.scalar s_out)) (.scalar s_out) Ω₁
        (fun env => do
          let (env₁, a_in) ← it_op env
          match carrierToScalarVal? ctx s_in a_in with
          | none => Aeneas.ITree.ub "unaryScalar input mismatch"
          | some sv_in =>
            let sv_out ← evalIntUnOpITree unop.erase sv_in
            match scalarValToCarrier? ctx s_out sv_out with
            | none => Aeneas.ITree.ub "unaryScalar output mismatch"
            | some a_out => pure (env₁.insertVal σ_out (.scalar s_out) a_out, a_out))
  | boxDerefTransmute {s₀ s₁ : SymId} (hle : s₀ ≤ s₁) {Ω : SymState} {kind : CastKind} {op : Operand}
      {boxPl : MiniRust.LLBC.Reg.Place} {boxSp : SymPlace} {innerTy : SymTy} {rk : RefKind}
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
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.UnaryOp (.Cast kind) op)
        (.boxDerefPtr boxSp innerTy) (.rawPtr innerTy rk) Ω
        (fun env => pure (env, cast heq.symm (UScalar.zero (ptrBits := 64) (ty := .Usize))))
  | unsizeArrayShr {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {target : Ty} {umeta : UnsizingMetadata} {path : List Nat}
      {op : Operand} {ℓ : LLBC.Loan} {ρ : RegionVar} {elemTy : SymTy} {len : Nat}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.ref ρ (.array elemTy len) .Shared))}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op
        (.borrowShr ℓ (.array elemTy len)) (.ref ρ (.array elemTy len) .Shared) Ω₁ it_op)
      (hnoBor : elemTy.hasBorrows = false)
      (hshrArr : Ω₁.hasLoanShrArray ℓ len = true) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.UnaryOp (.Cast (.Unsize target umeta path)) op)
        (.borrowShr ℓ (.slice elemTy)) (.ref ρ (.slice elemTy) .Shared) Ω₁
        (fun env => do
          let (env₁, a) ← it_op env
          have h1 : ctx.carrier (.ref ρ (.array elemTy len) .Shared) = List (ctx.carrier elemTy) := by
            rw [ctx.carrier_ref, ctx.carrier_array]
          have h2 : ctx.carrier (.ref ρ (.slice elemTy) .Shared) = List (ctx.carrier elemTy) := by
            rw [ctx.carrier_ref, ctx.carrier_slice]
          pure (env₁, cast (h1.trans h2.symm) a))
  | unsizeArrayMut {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {target : Ty} {umeta : UnsizingMetadata} {path : List Nat}
      {op : Operand} {ℓ : LLBC.Loan} {ρ : RegionVar} {elemTy : SymTy} {len : Nat} {es : List SymVal}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.ref ρ (.array elemTy len) .Mut))}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op
        (.borrowMut ℓ (.array elemTy es)) (.ref ρ (.array elemTy len) .Mut) Ω₁ it_op)
      (hnoBor : elemTy.hasBorrows = false)
      (hloanArr : Ω₁.hasLoanMutArray ℓ len = true) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.UnaryOp (.Cast (.Unsize target umeta path)) op)
        (.borrowMut ℓ (.slice elemTy es)) (.ref ρ (.slice elemTy) .Mut) Ω₁
        (fun env => do
          let (env₁, a) ← it_op env
          have h1 : ctx.carrier (.ref ρ (.array elemTy len) .Mut) = List (ctx.carrier elemTy) := by
            rw [ctx.carrier_ref, ctx.carrier_array]
          have h2 : ctx.carrier (.ref ρ (.slice elemTy) .Mut) = List (ctx.carrier elemTy) := by
            rw [ctx.carrier_ref, ctx.carrier_slice]
          pure (env₁, cast (h1.trans h2.symm) a))
  | unsizeArrayRes {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {target : Ty} {umeta : UnsizingMetadata} {path : List Nat}
      {op : Operand} {ℓ : LLBC.Loan} {ρ : RegionVar} {elemTy : SymTy} {len : Nat}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.ref ρ (.array elemTy len) .Mut))}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s₁ Ω op
        (.borrowRes ℓ (.array elemTy len)) (.ref ρ (.array elemTy len) .Mut) Ω₁ it_op)
      (hnoBor : elemTy.hasBorrows = false)
      (hshrArr : Ω₁.hasLoanShrArray ℓ len = true) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.UnaryOp (.Cast (.Unsize target umeta path)) op)
        (.borrowRes ℓ (.slice elemTy)) (.ref ρ (.slice elemTy) .Mut) Ω₁
        (fun env => do
          let (env₁, a) ← it_op env
          have h1 : ctx.carrier (.ref ρ (.array elemTy len) .Mut) = List (ctx.carrier elemTy) := by
            rw [ctx.carrier_ref, ctx.carrier_array]
          have h2 : ctx.carrier (.ref ρ (.slice elemTy) .Mut) = List (ctx.carrier elemTy) := by
            rw [ctx.carrier_ref, ctx.carrier_slice]
          pure (env₁, cast (h1.trans h2.symm) a))
  | binaryScalar {s₀ s_l s_r s₁ : SymId} {Ω Ω₁ Ω₂ : SymState} {binop : BinOp} {lhsOp rhsOp : Operand}
      {v_l v_r : SymVal} {s_l_ty s_r_ty s_out : ScalarTy} {σ_out : SymId}
      {it_l : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar s_l_ty))}
      {it_r : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar s_r_ty))}
      (hlhs : EvalOperandRange krate opaqueAdts ctx sglob s₀ s_l Ω lhsOp v_l (.scalar s_l_ty) Ω₁ it_l)
      (hrhs : EvalOperandRange krate opaqueAdts ctx sglob s_l s_r Ω₁ rhsOp v_r (.scalar s_r_ty) Ω₂ it_r)
      (hnotChk : binop ≠ .AddChecked ∧ binop ≠ .SubChecked ∧ binop ≠ .MulChecked ∧ binop ≠ .Offset)
      (hfresh : Ω₂.SymFresh σ_out)
      (hbounds_sym : s_r ≤ σ_out ∧ σ_out < s₁) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.BinaryOp binop lhsOp rhsOp)
        (.sym σ_out (.scalar s_out)) (.scalar s_out) Ω₂
        (fun env => do
          let (env₁, a_l) ← it_l env
          let (env₂, a_r) ← it_r env₁
          match carrierToScalarVal? ctx s_l_ty a_l, carrierToScalarVal? ctx s_r_ty a_r with
          | some sv_l, some sv_r =>
            let sv_out ← evalIntBinOpITree binop sv_l sv_r
            match scalarValToCarrier? ctx s_out sv_out with
            | none => Aeneas.ITree.ub "binaryScalar output mismatch"
            | some a_out => pure (env₂.insertVal σ_out (.scalar s_out) a_out, a_out)
          | _, _ => Aeneas.ITree.ub "binaryScalar input mismatch")
  | binaryChecked {s₀ s_l s_r s₁ : SymId} {Ω Ω₁ Ω₂ : SymState} {binop : BinOp} {lhsOp rhsOp : Operand}
      {v_l v_r : SymVal} {ity : IntegerTy} {σ_v σ_ov : SymId}
      {it_l : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar (.Integer ity)))}
      {it_r : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier (.scalar (.Integer ity)))}
      (hchk : binop = .AddChecked ∨ binop = .SubChecked ∨ binop = .MulChecked)
      (hlhs : EvalOperandRange krate opaqueAdts ctx sglob s₀ s_l Ω lhsOp v_l (.scalar (.Integer ity)) Ω₁ it_l)
      (hrhs : EvalOperandRange krate opaqueAdts ctx sglob s_l s_r Ω₁ rhsOp v_r (.scalar (.Integer ity)) Ω₂ it_r)
      (hfresh_v : Ω₂.SymFresh σ_v) (hfresh_ov : Ω₂.SymFresh σ_ov)
      (hbounds_v : s_r ≤ σ_v ∧ σ_v < s₁) (hbounds_ov : s_r ≤ σ_ov ∧ σ_ov < s₁) (hne : σ_v ≠ σ_ov)
      (heqProd : ctx.carrier (.tuple [.scalar (.Integer ity), .scalar .Bool]) =
        (ctx.carrier (.scalar (.Integer ity)) × ctx.carrier (.scalar .Bool))) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.BinaryOp binop lhsOp rhsOp)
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
  | aggregateTuple {s₀ s₁ : SymId} {Ω Ω' : SymState} {tref : TypeDeclRef} {ops : List Operand}
      {vs : List SymVal} {τs : List SymTy}
      {it_ops : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (τs.map ctx.carrier))}
      (htup : ∃ ar, tref.builtin = some (.Tuple ar))
      (hops : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs τs Ω' it_ops)
      (heq : ctx.carrier (.tuple τs) = rightProdType (τs.map ctx.carrier)) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Aggregate (.Adt tref none none) ops)
        (.tuple vs) (.tuple τs) Ω'
        (fun env => do
          let (env', tup) ← it_ops env
          pure (env', cast heq.symm tup))
  | aggregateStruct {s₀ s₁ : SymId} {Ω Ω' : SymState} {tref : TypeDeclRef} {ops : List Operand}
      {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {fieldTys : List SymTy} {vs : List SymVal}
      {it_ops : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (fieldTys.map ctx.carrier))}
      (hbuiltin : tref.builtin = none)
      (hnotOp : opaqueAdts.contains tref.id = false)
      (hadtTy : (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) =
        some (.adt tref.id rs ts cs trs))
      (hfields : structAdtFields? krate opaqueAdts tref.id rs ts cs trs ctx.aliasFuel = some (none, fieldTys))
      (hops : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs fieldTys Ω' it_ops) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Aggregate (.Adt tref none none) ops)
        (.tuple vs) (.adt tref.id rs ts cs trs) Ω'
        (fun env => do
          let (env', tup) ← it_ops env
          match ctx.adtCodec.packStruct? tref.id rs ts cs trs fieldTys tup with
          | some a => pure (env', a)
          | none => Aeneas.ITree.ub "packStruct failed")
  | aggregateEnum {s₀ s₁ : SymId} {Ω Ω' : SymState} {tref : TypeDeclRef} {vid : VariantId} {ops : List Operand}
      {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {vd : VariantDecl} {fieldTys : List SymTy} {vs : List SymVal}
      {it_ops : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × rightProdType (fieldTys.map ctx.carrier))}
      (hbuiltin : tref.builtin = none)
      (hnotOp : opaqueAdts.contains tref.id = false)
      (hadtTy : (SymTy.ofLLBCTy? krate ctx.aliasFuel (.Adt tref) 0).map (·.substRegion RegionVar.normalizeSig) =
        some (.adt tref.id rs ts cs trs))
      (hfields : enumAdtVariantFields? krate opaqueAdts tref.id rs ts cs trs vid none ctx.aliasFuel =
        some (vd, fieldTys))
      (hops : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs fieldTys Ω' it_ops) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Aggregate (.Adt tref (some vid) none) ops)
        (.variant tref.id vid vd.discriminant.value vs) (.adt tref.id rs ts cs trs) Ω'
        (fun env => do
          let (env', tup) ← it_ops env
          match ctx.adtCodec.packVariant? tref.id rs ts cs trs vid fieldTys tup with
          | some a => pure (env', a)
          | none => Aeneas.ITree.ub "packVariant failed")
  | aggregateArray {s₀ s₁ : SymId} {Ω Ω' : SymState} {llbcElem : Ty} {lenConst : ConstExpr}
      {ops : List Operand} {vs : List SymVal} {elemTy : SymTy} {len : Nat}
      {it_ops : SymExecEnv ctx → ITree (termE ⊕ₑ Eff)
        (SymExecEnv ctx × rightProdType ((List.replicate len elemTy).map ctx.carrier))}
      (hlen : ops.length = len)
      (hops : EvalOperandsRange krate opaqueAdts ctx sglob s₀ s₁ Ω ops vs (List.replicate len elemTy) Ω' it_ops) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Aggregate (.Array llbcElem lenConst) ops)
        (.array elemTy vs) (.array elemTy len) Ω'
        (fun env => do
          let (env', tup) ← it_ops env
          have heq : (List.replicate len elemTy).map ctx.carrier = List.replicate len (ctx.carrier elemTy) :=
            List.map_replicate
          pure (env', cast (ctx.carrier_array elemTy len).symm
            (listOfRightProdReplicate len (cast (congrArg rightProdType heq) tup))))
  | discriminantConcrete {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {tyId : TypeDeclId} {vid : VariantId} {disc : Int} {fs : List SymVal}
      {adtTy : SymTy} {it : IntegerTy} {a_d : ctx.carrier (.scalar (.Integer it))}
      (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t (.variant tyId vid disc fs) adtTy)
      (hval : intToIntegerCarrier? ctx it disc = some a_d) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Discriminant pl)
        (.int it disc) (.scalar (.Integer it)) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          pure (env₁, a_d))
  | discriminantSym {s₀ s_pl s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {sp : SymPlace}
      {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {v : SymVal} {σ : SymId}
      {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
      {it : IntegerTy} {σ_d : SymId}
      (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s_pl Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t v (.adt id rs ts cs trs))
      (hsym : v = .sym σ (.adt id rs ts cs trs) ∨ v = .symB σ (.adt id rs ts cs trs))
      (hfresh : Ω₁.SymFresh σ_d)
      (hbounds_sym : s_pl ≤ σ_d ∧ σ_d < s₁) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Discriminant pl)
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
  | lenArray {s₀ s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {llbcTy : Ty} {sz? : Option ConstExpr}
      {sp : SymPlace} {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {v : SymVal} {elemTy : SymTy} {len : Nat}
      (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s₁ Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t v (.array elemTy len))
      (hsz : ∃ c, sz? = some c ∧ constNatVal? c = some len) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Len pl llbcTy sz?)
        (.int (.Unsigned .Usize) len) (.scalar (.Integer (.Unsigned .Usize))) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          let a_len ← natToUsizeCarrierITree ctx len
          pure (env₁, a_len))
  | lenSlice {s₀ s_pl s₁ : SymId} {Ω Ω₁ : SymState} {pl : MiniRust.LLBC.Reg.Place} {llbcTy : Ty} {sz? : Option ConstExpr}
      {sp : SymPlace} {it_pl : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx)}
      {t : SymReadTarget} {v : SymVal} {elemTy : SymTy} {σ_len : SymId}
      (valOf : SymExecEnv ctx → Option (ctx.carrier (.slice elemTy)))
      (hexpr : EvalPlaceExprRange krate opaqueAdts ctx sglob s₀ s_pl Ω pl sp Ω₁ it_pl)
      (hbounds : PlaceBoundsOk Ω₁ sp)
      (hres : ResolvePlaceRead Ω₁ sp t)
      (hread : ReadTargetVal krate opaqueAdts ctx sglob Ω₁ t v (.slice elemTy))
      (hfresh : Ω₁.SymFresh σ_len)
      (hbounds_sym : s_pl ≤ σ_len ∧ σ_len < s₁)
      (hval : ∀ env (a : ctx.carrier (.slice elemTy)),
        valOf env = some a ↔ EvalSymVal krate opaqueAdts ctx sglob Ω₁ env.vals v (.slice elemTy) a)
      (hsz : sz? = none) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Len pl llbcTy sz?)
        (.sym σ_len (.scalar (.Integer (.Unsigned .Usize)))) (.scalar (.Integer (.Unsigned .Usize))) Ω₁
        (fun env => do
          let env₁ ← it_pl env
          match valOf env₁ with
          | none => Aeneas.ITree.ub "missing sym slice"
          | some a =>
            let xs : List (ctx.carrier elemTy) := cast (ctx.carrier_slice elemTy) a
            let a_len ← natToUsizeCarrierITree ctx xs.length
            pure (env₁.insertVal σ_len (.scalar (.Integer (.Unsigned .Usize))) a_len, a_len))
  | repeatArray {s₀ s_op s₁ : SymId} {Ω Ω' : SymState} {op : Operand} {llbcElem : Ty} {cnt : ConstExpr}
      {v : SymVal} {elemTy : SymTy} {n : Nat} {vs : List SymVal}
      {upd : SymValEnv ctx → SymValEnv ctx}
      {it_op : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier elemTy)}
      (hop : EvalOperandRange krate opaqueAdts ctx sglob s₀ s_op Ω op v elemTy Ω' it_op)
      (hcnt : constNatVal? cnt = some n)
      (hcopy : (n = 1 ∧ vs = [v] ∧ upd = id ∧ s_op ≤ s₁) ∨
        (elemTy.isCopyable krate opaqueAdts ctx = true ∧ op.isNonMoving = true ∧
          ∃ newSyms, RefreshCopyValListRange krate ctx Ω' s_op s₁ (List.replicate n v) vs newSyms upd)) :
      EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω (.Repeat op llbcElem cnt)
        (.array elemTy vs) (.array elemTy n) Ω'
        (fun env => do
          let (env', a) ← it_op env
          pure (env'.withVals upd, cast (ctx.carrier_array elemTy n).symm (List.replicate n a)))

def EvalRval {Eff : Effect.{0}} (krate : Crate) (opaqueAdts : List TypeDeclId)
    {fd : FunDecl} (ctx : PolyTyCtx Eff krate fd) (sglob : StaticGlobalSig Eff krate fd ctx)
    (Ω : SymState) (rv : Rvalue) (v : SymVal) (τ : SymTy) (Ω' : SymState)
    (it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)) : Prop :=
  ∃ s₀ s₁, Ω.freshSym ≤ s₀ ∧ EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it

theorem EvalRvalRange.le {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω : SymState} {rv : Rvalue} {v : SymVal} {τ : SymTy} {Ω' : SymState}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (h : EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it) : s₀ ≤ s₁ := by
  cases h with
  | use hop | unsizeArrayShr hop _ _ | unsizeArrayMut hop _ _ | unsizeArrayRes hop _ _ => exact hop.le
  | refSharedAlloc _ hex | refSharedReuse _ hex | refSharedStatic hex | refMut _ _ hex
  | refTwoPhase _ hex | refFake _ _ hex | discriminantConcrete hex | lenArray hex => exact hex.le
  | unaryScalar hop _ _ _ hb => exact Nat.le_trans hop.le (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))
  | boxDerefTransmute hle => exact hle
  | binaryScalar hlhs hrhs _ _ hb =>
    exact Nat.le_trans hlhs.le (Nat.le_trans hrhs.le (Nat.le_trans hb.1 (Nat.le_of_lt hb.2)))
  | binaryChecked _ hlhs hrhs _ _ hbv =>
    exact Nat.le_trans hlhs.le (Nat.le_trans hrhs.le (Nat.le_trans hbv.1 (Nat.le_of_lt hbv.2)))
  | aggregateTuple _ hops | aggregateStruct _ _ _ _ hops | aggregateEnum _ _ _ _ hops | aggregateArray _ hops =>
    exact hops.le
  | discriminantSym hex _ _ _ _ _ hb | lenSlice _ hex _ _ _ _ hb =>
    exact Nat.le_trans hex.le (Nat.le_trans hb.1 (Nat.le_of_lt hb.2))
  | repeatArray hop _ hcopy =>
    rcases hcopy with ⟨_, _, _, hle⟩ | ⟨_, _, _, hrf⟩
    · exact Nat.le_trans hop.le hle
    · exact Nat.le_trans hop.le hrf.le

theorem EvalRvalRange.to_evalRval {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {s₀ s₁ : SymId} {Ω : SymState} {rv : Rvalue} {v : SymVal} {τ : SymTy} {Ω' : SymState}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (hs₀ : Ω.freshSym ≤ s₀)
    (h : EvalRvalRange krate opaqueAdts ctx sglob s₀ s₁ Ω rv v τ Ω' it) :
    EvalRval krate opaqueAdts ctx sglob Ω rv v τ Ω' it :=
  ⟨s₀, s₁, hs₀, h⟩

theorem EvalRval.use {Eff : Effect.{0}} {krate : Crate} {opaqueAdts : List TypeDeclId}
    {fd : FunDecl} {ctx : PolyTyCtx Eff krate fd} {sglob : StaticGlobalSig Eff krate fd ctx}
    {Ω Ω' : SymState} {op : Operand} {wr : Bool} {v : SymVal} {τ : SymTy}
    {it : SymExecEnv ctx → ITree (termE ⊕ₑ Eff) (SymExecEnv ctx × ctx.carrier τ)}
    (hop : EvalOperand krate opaqueAdts ctx sglob Ω op v τ Ω' it) :
    EvalRval krate opaqueAdts ctx sglob Ω (.Use op wr) v τ Ω' it :=
  let ⟨s₀, s₁, hs₀, ho⟩ := hop
  ⟨s₀, s₁, hs₀, .use ho⟩

end PlaceOperandRval

end Aeneas.Sym
