import Proofs.Aeneas.Sym.State
import Proofs.Aeneas.ITree.Effects
import Proofs.Aeneas.Std.ScalarDefs

/-!
# Polymorphic Layer-1 `ITree` Function Models & DAG Entry/Exit Symbolic Judgments (`Aeneas.Sym.DagAndSig`)

Implements `M20` over `Proofs.Aeneas.Sym.State`, `Proofs.Aeneas.ITree.Effects`, and
`Proofs.Aeneas.Std.ScalarDefs` (`'static` region abstractions remain out-of-scope;
`'static` shared loans live in `SymState.staticLoans`):
1. **Layer-1 Carriers & `PolyFnITreeModel`**: `evalHiCarrier`, `TraitDictTuple`, `ParamTuple`,
   `BackClosureTuple`, `ReturnAndBackTuple`, and `PolyFnITreeModel Eff krate fd : Type 1`.
2. **DAG Projection Judgments & Builder**: `ProjOutputDag`, `InitExternDag`, `buildDagAbsList`,
   plus `Nodup` and DAG-rank acyclicity theorems.
3. **Function Entry Judgment (`InitSymDag`) & Computable `mkInitSymState?` / `mkInitSymState?_sound`**.
4. **Function Exit Judgments (`FinalSymDag`, `FinalSymDropGlue`) & Validators**.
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

/-! ## Section 1: Layer-1 Carriers, `TraitDictTuple`, & `PolyFnITreeModel` -/

section Layer1Carriers

/-- Open ADT carrier map `(id, elemCarriers, constArgs) ↦ Option Type`. -/
abbrev AdtCarrierMap := TypeDeclId → List Type → List Int → Option Type

def isRealCoreItem (_krate : Crate) (im : ItemMeta) : Bool :=
  !im.isLocal && im.crateRoot == "core"

def isRealAllocItem (_krate : Crate) (im : ItemMeta) : Bool :=
  !im.isLocal && im.crateRoot == "alloc"

def isRealStdItem (_krate : Crate) (im : ItemMeta) : Bool :=
  !im.isLocal && im.crateRoot == "std"

def isVecTypeDecl (krate : Crate) (td : TypeDecl) : Bool :=
  td.itemMeta.diagnosticItem? == some "Vec" ||
  (isRealAllocItem krate td.itemMeta && td.itemMeta.shortName == "Vec") ||
  td.itemMeta.name == "alloc::vec::Vec"

def isArcTypeDecl (krate : Crate) (td : TypeDecl) : Bool :=
  td.itemMeta.diagnosticItem? == some "Arc" ||
  (isRealAllocItem krate td.itemMeta && td.itemMeta.shortName == "Arc") ||
  td.itemMeta.name == "alloc::sync::Arc"

def isCellTypeDecl (krate : Crate) (td : TypeDecl) : Bool :=
  td.itemMeta.diagnosticItem? == some "Cell" ||
  (isRealCoreItem krate td.itemMeta && td.itemMeta.shortName == "Cell") ||
  td.itemMeta.name == "core::cell::Cell"

def isSpinMutexTypeDecl (_krate : Crate) (td : TypeDecl) : Bool :=
  td.itemMeta.diagnosticItem? == some "SpinMutex" || td.itemMeta.shortName == "SpinMutex"

/-- Layer-1 dictionary witness for a single trait clause (`Type 1`). -/
inductive TraitClauseDict (Eff : _root_.ITree.Effect.{0}) (krate : MiniRust.LLBC.Reg.Crate)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type)
    (constVals : Fin numConsts → Int) (layouts : Fin numTypes → RustLayout) : Type 1 where
  | empty
  | mk (traitDeclId : Option TraitDeclId) (assocTy : AssocTypeId → Type)
      (parentDict : TraitClauseId → TraitClauseDict Eff krate tyCarriers constVals layouts)
      (itemClauseDict : AssocTypeId → TraitClauseId →
        TraitClauseDict Eff krate tyCarriers constVals layouts)
      (methodsTy : Type) (methods : methodsTy)

namespace TraitClauseDict
section Accessors
variable {Eff : _root_.ITree.Effect.{0}} {krate : MiniRust.LLBC.Reg.Crate}
  {numTypes numConsts : Nat} {tyCarriers : Fin numTypes → Type}
  {constVals : Fin numConsts → Int} {layouts : Fin numTypes → RustLayout}
instance : Inhabited (TraitClauseDict Eff krate tyCarriers constVals layouts) := ⟨.empty⟩
def assocTyOf : TraitClauseDict Eff krate tyCarriers constVals layouts → AssocTypeId → Type
  | .empty => fun _ => Unit | .mk _ f _ _ _ _ => f
def parentDictOf : TraitClauseDict Eff krate tyCarriers constVals layouts → TraitClauseId →
    TraitClauseDict Eff krate tyCarriers constVals layouts
  | .empty => fun _ => .empty | .mk _ _ f _ _ _ => f
def itemClauseDictOf : TraitClauseDict Eff krate tyCarriers constVals layouts →
    AssocTypeId → TraitClauseId → TraitClauseDict Eff krate tyCarriers constVals layouts
  | .empty => fun _ _ => .empty | .mk _ _ _ f _ _ => f
def ofAssoc (traitDeclId : Option TraitDeclId := none) (assocTy : AssocTypeId → Type := fun _ => Unit)
    (parentDict : TraitClauseId → TraitClauseDict Eff krate tyCarriers constVals layouts := fun _ => .empty)
    (itemClauseDict : AssocTypeId → TraitClauseId →
      TraitClauseDict Eff krate tyCarriers constVals layouts := fun _ _ => .empty) :
    TraitClauseDict Eff krate tyCarriers constVals layouts :=
  .mk traitDeclId assocTy parentDict itemClauseDict Unit ()
@[simp] theorem assocTyOf_ofAssoc (tid : Option TraitDeclId) (f : AssocTypeId → Type)
    (pd : TraitClauseId → TraitClauseDict Eff krate tyCarriers constVals layouts)
    (icd : AssocTypeId → TraitClauseId → TraitClauseDict Eff krate tyCarriers constVals layouts)
    (aid : AssocTypeId) : (ofAssoc tid f pd icd).assocTyOf aid = f aid := rfl
end Accessors
end TraitClauseDict

@[reducible] def TraitDictTupleAux (Eff : _root_.ITree.Effect.{0}) (krate : MiniRust.LLBC.Reg.Crate)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type)
    (constVals : Fin numConsts → Int) (layouts : Fin numTypes → RustLayout) : Nat → Type 1
  | 0 => PUnit.{2}
  | 1 => TraitClauseDict Eff krate tyCarriers constVals layouts
  | n + 2 => PProd (TraitClauseDict Eff krate tyCarriers constVals layouts)
      (TraitDictTupleAux Eff krate tyCarriers constVals layouts (n + 1))

@[reducible] def TraitDictTuple (Eff : _root_.ITree.Effect.{0}) (krate : MiniRust.LLBC.Reg.Crate)
    (fd : MiniRust.LLBC.Reg.FunDecl) (tyCarriers : Fin fd.generics.numTypes → Type)
    (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout) : Type 1 :=
  TraitDictTupleAux Eff krate tyCarriers constVals layouts fd.generics.numTraitClauses

def TraitDictTupleAux.get? {Eff : _root_.ITree.Effect.{0}} {krate : MiniRust.LLBC.Reg.Crate}
    {numTypes numConsts : Nat} {tyCarriers : Fin numTypes → Type}
    {constVals : Fin numConsts → Int} {layouts : Fin numTypes → RustLayout} :
    ∀ (n : Nat), TraitDictTupleAux Eff krate tyCarriers constVals layouts n →
      TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts)
  | 0, _, _ => none | 1, d, 0 => some d | 1, _, _ + 1 => none
  | _ + 2, ds, 0 => some ds.1 | n + 2, ds, k + 1 => TraitDictTupleAux.get? (n + 1) ds.2 k

def resolveTraitDict? {Eff : _root_.ITree.Effect.{0}} {krate : MiniRust.LLBC.Reg.Crate}
    {numTypes numConsts : Nat} {tyCarriers : Fin numTypes → Type}
    {constVals : Fin numConsts → Int} {layouts : Fin numTypes → RustLayout}
    (clauseDict? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts)) :
    SymTraitRef → Option (TraitClauseDict Eff krate tyCarriers constVals layouts)
  | .clause cid => clauseDict? cid
  | .parentClause base cid => (resolveTraitDict? clauseDict? base).map (·.parentDictOf cid)
  | .itemClause base aid cid => (resolveTraitDict? clauseDict? base).map (·.itemClauseDictOf aid cid)
  | _ => none

@[reducible] def rightProdType : List Type → Type
  | [] => Unit | [α] => α | α :: β :: rest => α × rightProdType (β :: rest)

private def dagIntToConstExpr (n : Int) : ConstExpr :=
  { kind := .Integer { ty := .Unsigned .Usize, value := n }, ty := .Scalar (.Integer (.Unsigned .Usize)) }

private def dagSubstLLBCConsts (cs : List Int) (ty : Ty) : Ty :=
  if cs.isEmpty then ty
  else substLLBCTy { types := [], constGenerics := cs.map dagIntToConstExpr, traitRefs := [], regions := [] } ty

/-- Core Layer-1 carrier interpreter mapping `SymTy` to `Type 0`. -/
def evalHiCarrierCore (Eff : _root_.ITree.Effect.{0}) (krate : MiniRust.LLBC.Reg.Crate)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type)
    (constVals : Fin numConsts → Int) (layouts : Fin numTypes → RustLayout)
    (clauseDict? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (fuel : Nat := 64) (ty : SymTy) : Type :=
  match ty with
  | .scalar (.Integer (.Unsigned uty)) => UScalar 64 uty
  | .scalar (.Integer (.Signed ity)) => IScalar 64 ity
  | .scalar .Bool => Bool | .scalar .Char => Char | .scalar (.Float _) => Float
  | .tuple elems =>
    rightProdType (elems.attach.map fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel e)
  | .array elem _ => List (evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel elem)
  | .slice elem => List (evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel elem)
  | .box inner => evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel inner
  | .ref _ inner _ => evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel inner
  | .rawPtr _ _ => Usize
  | .pattern base _ => evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel base
  | .fnDef _ _ => Unit
  | .fnPtr inputs output =>
    let inTys := inputs.attach.map fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
      evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel e
    rightProdType inTys → evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel output
  | .typeVar vid => if h : vid < numTypes then tyCarriers ⟨vid, h⟩ else Unit
  | .never => Empty
  | .traitType tr aid =>
    match tr with
    | .builtinOrAuto tid assocTys =>
      (assocTys.attach.findSome? fun ⟨⟨aid', t⟩, ht⟩ =>
        if aid' == aid then
          have : sizeOf t < sizeOf (SymTy.traitType (.builtinOrAuto tid assocTys) aid) :=
            Nat.lt_of_lt_of_le (SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht)
              (by simp only [SymTy.traitType.sizeOf_spec]; omega)
          some (evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel t)
        else none).getD Unit
    | .traitImpl implId rs ts cs trs =>
      match fuel with
      | 0 => Unit
      | fuel' + 1 =>
        match (krate.traitImpls[implId]?).join with
        | some implDecl =>
          match implDecl.types.find? (fun p => p.1 == aid) with
          | some (_, llbcTy) =>
            match SymTy.ofLLBCTy? krate fuel' (dagSubstLLBCConsts cs llbcTy) with
            | some symTy =>
              evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel'
                (symTy.substGenerics rs ts trs)
            | none => Unit
          | none => Unit
        | none => Unit
    | .clause _ | .parentClause _ _ | .itemClause _ _ _ =>
      match resolveTraitDict? clauseDict? tr with | some d => d.assocTyOf aid | none => Unit
    | .selfId => Unit
  | .adt id rs ts cs trs =>
    let argCarriers := ts.attach.map fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      evalHiCarrierCore Eff krate tyCarriers constVals layouts clauseDict? adtMap fuel e
    match adtMap id argCarriers cs with
    | some T => T
    | none =>
      match (krate.typeDecls[id]?).join with
      | some td =>
        if isVecTypeDecl krate td then List (argCarriers.headD Unit)
        else if isArcTypeDecl krate td then argCarriers.headD Unit
        else if isCellTypeDecl krate td then CellId
        else if isSpinMutexTypeDecl krate td then MutexId
        else Unit
      | none => Unit
termination_by (fuel, sizeOf ty)
decreasing_by
  all_goals (simp_wf; first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right
       (try simp only [SymTy.tuple.sizeOf_spec, SymTy.fnPtr.sizeOf_spec,
         SymTy.traitType.sizeOf_spec, SymTraitRef.builtinOrAuto.sizeOf_spec, SymTy.adt.sizeOf_spec] at *)
       omega))

def evalHiCarrier {Eff : _root_.ITree.Effect.{0}} (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (ty : SymTy) (adtMap : AdtCarrierMap := fun _ _ _ => none) (fuel : Nat := 64) : Type :=
  evalHiCarrierCore Eff krate tyCarriers constVals layouts
    (TraitDictTupleAux.get? fd.generics.numTraitClauses dicts) adtMap fuel ty

section EvalHiCarrierSimp
variable {Eff : _root_.ITree.Effect.{0}} {krate : MiniRust.LLBC.Reg.Crate} {fd : MiniRust.LLBC.Reg.FunDecl}
  {tyCarriers : Fin fd.generics.numTypes → Type} {constVals : Fin fd.generics.numConsts → Int}
  {layouts : Fin fd.generics.numTypes → RustLayout} {dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts}
@[simp] theorem evalHiCarrier_uint (uty : UIntTy) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.scalar (.Integer (.Unsigned uty))) = UScalar 64 uty := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
@[simp] theorem evalHiCarrier_int (ity : IntTy) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.scalar (.Integer (.Signed ity))) = IScalar 64 ity := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
@[simp] theorem evalHiCarrier_bool : evalHiCarrier krate fd tyCarriers constVals dicts (.scalar .Bool) = Bool := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
@[simp] theorem evalHiCarrier_char : evalHiCarrier krate fd tyCarriers constVals dicts (.scalar .Char) = Char := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
@[simp] theorem evalHiCarrier_unit : evalHiCarrier krate fd tyCarriers constVals dicts .unit = Unit := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; rfl
@[simp] theorem evalHiCarrier_array (elem : SymTy) (len : Nat) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.array elem len) =
      List (evalHiCarrier krate fd tyCarriers constVals dicts elem) := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
@[simp] theorem evalHiCarrier_slice (elem : SymTy) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.slice elem) =
      List (evalHiCarrier krate fd tyCarriers constVals dicts elem) := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
@[simp] theorem evalHiCarrier_box (inner : SymTy) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.box inner) =
      evalHiCarrier krate fd tyCarriers constVals dicts inner := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
@[simp] theorem evalHiCarrier_ref (ρ : RegionVar) (inner : SymTy) (k : RefKind) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.ref ρ inner k) =
      evalHiCarrier krate fd tyCarriers constVals dicts inner := by
  simp only [evalHiCarrier]; conv => lhs; rw [evalHiCarrierCore.eq_def]
@[simp] theorem evalHiCarrier_typeVar {vid : TypeVarId} (h : vid < fd.generics.numTypes) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.typeVar vid) = tyCarriers ⟨vid, h⟩ := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [h]
@[simp] theorem evalHiCarrier_traitType_clause (cid : TraitClauseId) (aid : AssocTypeId)
    {d : TraitClauseDict Eff krate tyCarriers constVals layouts}
    (hd : TraitDictTupleAux.get? fd.generics.numTraitClauses dicts cid = some d) :
    evalHiCarrier krate fd tyCarriers constVals dicts (.traitType (.clause cid) aid) = d.assocTyOf aid := by
  simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]; simp [resolveTraitDict?, hd]
end EvalHiCarrierSimp

/-! ### Slot-Type Extraction & DAG `BackClosureTuple` / `PolyFnITreeModel` -/

def SymTy.directMutSlotTysAt (ρ : RegionVar) : SymTy → List SymTy
  | .tuple elems => elems.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he; e.directMutSlotTysAt ρ
  | .box inner | .pattern inner _ => inner.directMutSlotTysAt ρ
  | .ref ρ' inner .Mut => if ρ' == ρ then [inner.eraseSlotTy] else []
  | _ => []
termination_by t => sizeOf t

def SymTy.projMutSlotTysAt (ρ : RegionVar) : SymTy → List SymTy
  | .tuple elems => elems.attach.flatMap fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he; e.projMutSlotTysAt ρ
  | .box inner | .pattern inner _ => inner.projMutSlotTysAt ρ
  | .adt id rs ts cs trs => ((SymTy.adt id rs ts cs trs).giveBackSlotTy? [ρ]).toList
  | _ => []
termination_by t => sizeOf t

def SymTy.mutBorrowSlotTysAt (ρ : RegionVar) (τ : SymTy) : List SymTy :=
  τ.directMutSlotTysAt ρ ++ τ.projMutSlotTysAt ρ

mutual
  def SymTraitRef.hasMutBorrowIn (R : List RegionVar) : SymTraitRef → Bool
    | .clause _ | .selfId => false | .parentClause b _ | .itemClause b _ _ => b.hasMutBorrowIn R
    | .traitImpl id rs ts cs trs =>
      (ts.attach.any fun ⟨t, ht⟩ =>
        have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_types_sizeOf_lt ht
        t.hasMutBorrowIn R) ||
      (trs.attach.any fun ⟨r, hr⟩ =>
        have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) :=
          SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr
        r.hasMutBorrowIn R)
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.any fun ⟨⟨_, t⟩, ht⟩ =>
        have : sizeOf t < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        t.hasMutBorrowIn R
  termination_by tr => sizeOf tr

  def SymTy.hasMutBorrowIn (R : List RegionVar) : SymTy → Bool
    | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never => false
    | .tuple elems => elems.attach.any fun ⟨e, he⟩ =>
        have := SymTy.mem_tuple_sizeOf_lt he; e.hasMutBorrowIn R
    | .array elem _ | .slice elem | .box elem | .pattern elem _ => elem.hasMutBorrowIn R
    | .ref ρ inner .Mut => R.contains ρ || inner.hasMutBorrowIn R
    | .ref _ inner .Shared => inner.hasMutBorrowIn R
    | .adt id rs ts cs trs =>
      (ts.attach.any fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        e.hasMutBorrowIn R) ||
      (trs.attach.any fun ⟨r, hr⟩ =>
        have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr
        r.hasMutBorrowIn R)
    | .traitType tr _ => tr.hasMutBorrowIn R
  termination_by t => sizeOf t
end

def SymFunSig.hasNonStaticMutSignature (sig : SymFunSig) : Bool :=
  !sig.activeRegions.isEmpty && (sig.inputs.any (SymTy.hasMutBorrowIn sig.activeRegions) || sig.output.hasMutBorrowIn sig.activeRegions)

def SymFunSig.backOutSlotTysAt (sig : SymFunSig) (ρ : RegionVar) : List SymTy :=
  sig.inputs.flatMap (SymTy.directMutSlotTysAt ρ) ++ sig.inputs.flatMap (SymTy.projMutSlotTysAt ρ)

def SymTy.dagOuterEdgeSlotTysFor (ρ_out ρ_in : RegionVar) : SymTy → List SymTy
  | .tuple elems => elems.attach.flatMap fun ⟨e, he⟩ =>
      have := SymTy.mem_tuple_sizeOf_lt he; e.dagOuterEdgeSlotTysFor ρ_out ρ_in
  | .box inner | .pattern inner _ => inner.dagOuterEdgeSlotTysFor ρ_out ρ_in
  | .ref ρ' inner .Mut =>
    if ρ' == ρ_out && ρ' != ρ_in && inner.hasBorrows && inner.nestedMutShapeOk &&
        inner.containsRegion ρ_in then (inner.giveBackSlotTy? [ρ_in]).toList else []
  | _ => []
termination_by t => sizeOf t

def pipeInSlotTysAt (info : InferredSigSlots) (ρ : RegionVar) : List SymTy :=
  info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) ++
  ((info.sig.outerRegionsOfInner ρ).filter (info.sig.activeRegions.contains ·)).flatMap
    (fun ρ' => info.sig.output.dagOuterEdgeSlotTysFor ρ' ρ)

def pipeOutSlotTysAt (info : InferredSigSlots) (ρ : RegionVar) : List SymTy :=
  info.sig.output.nestedMutInnerSlotsAt ρ ++ info.remSlotTysFor ρ

def outlInSlotTysAt (info : InferredSigSlots) (ρ : RegionVar) : List SymTy :=
  (outlivesChildrenFor info.sig ρ).flatMap fun r_short => info.remEdgeSlotTysFor r_short ρ

def outerChildSlotTysAt (info : InferredSigSlots) (ρ_out : RegionVar) : List SymTy :=
  let regs := info.sig.activeRegions; let ni := info.sig.nestedInnerRegions
  let outerOf := info.sig.outerRegionsOfInner; let outlChildren := outlivesChildrenFor info.sig
  (ni.filter (fun ρ_in => (outerOf ρ_in).contains ρ_out)).flatMap (fun ρ_in => info.sig.output.dagOuterEdgeSlotTysFor ρ_out ρ_in) ++
  (regs.filter (fun r_long => (outlChildren r_long).contains ρ_out)).flatMap (fun r_long => info.remEdgeSlotTysFor ρ_out r_long)

def mainInSlotTysAt (info : InferredSigSlots) (ρ : RegionVar) : List SymTy :=
  info.sig.output.mutBorrowSlotTysAt ρ ++
  (if info.sig.nestedInnerRegions.contains ρ then info.sig.output.nestedMutInnerSlotsAt ρ ++ info.remSlotTysFor ρ else []) ++
  outlInSlotTysAt info ρ

def mainOutSlotTysAt (info : InferredSigSlots) (ρ : RegionVar) : List SymTy :=
  info.sig.backOutSlotTysAt ρ ++
  (if info.sig.nestedInnerRegions.contains ρ then info.sig.inputs.flatMap (SymTy.nestedMutInnerSlotsAt ρ) else []) ++
  outerChildSlotTysAt info ρ

@[reducible] def ParamTuple {Eff : _root_.ITree.Effect.{0}} (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout} (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64) : Type :=
  match inferSigSlots? krate aliasFuel fd with
  | some info => rightProdType (info.sig.inputs.map (evalHiCarrier krate fd tyCarriers constVals dicts · adtMap))
  | none => Unit

@[reducible] def BackSlotClosure (Eff : _root_.ITree.Effect.{0}) (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout} (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (inSlots outSlots : List SymTy) (adtMap : AdtCarrierMap := fun _ _ _ => none) : Type :=
  rightProdType (inSlots.map (evalHiCarrier krate fd tyCarriers constVals dicts · adtMap)) →
    _root_.ITree.ITree (MiniRust.Iris.termE ⊕ₑ Eff)
      (rightProdType (outSlots.map (evalHiCarrier krate fd tyCarriers constVals dicts · adtMap)))

@[reducible] def BackRegionClosure (Eff : _root_.ITree.Effect.{0}) (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout} (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (info : InferredSigSlots) (ρ : RegionVar) (adtMap : AdtCarrierMap := fun _ _ _ => none) : Type :=
  if info.sig.nestedInnerRegions.contains ρ then
    BackSlotClosure Eff krate fd tyCarriers constVals dicts (pipeInSlotTysAt info ρ) (pipeOutSlotTysAt info ρ) adtMap ×
    BackSlotClosure Eff krate fd tyCarriers constVals dicts (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) adtMap
  else BackSlotClosure Eff krate fd tyCarriers constVals dicts (mainInSlotTysAt info ρ) (mainOutSlotTysAt info ρ) adtMap

@[reducible] def BackClosureTuple (Eff : _root_.ITree.Effect.{0}) (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout} (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (info : InferredSigSlots) (adtMap : AdtCarrierMap := fun _ _ _ => none) : Type :=
  rightProdType (info.outlivesDagOrder.map (BackRegionClosure Eff krate fd tyCarriers constVals dicts info · adtMap))

@[reducible] def ReturnAndBackTuple (Eff : _root_.ITree.Effect.{0}) (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
    (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout} (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts)
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64) : Type :=
  match inferSigSlots? krate aliasFuel fd with
  | some info =>
    let retTy := evalHiCarrier krate fd tyCarriers constVals dicts info.sig.output adtMap
    if info.sig.hasNonStaticMutSignature then retTy × BackClosureTuple Eff krate fd tyCarriers constVals dicts info adtMap else retTy
  | none => Unit

/-- Polymorphic Layer-1 `ITree` model of `fd` (`AENEAS_LLBC_PORT_PLAN.md` §5.2.3). -/
def PolyFnITreeModel (Eff : _root_.ITree.Effect.{0}) (krate : MiniRust.LLBC.Reg.Crate) (fd : MiniRust.LLBC.Reg.FunDecl)
    (adtMap : AdtCarrierMap := fun _ _ _ => none) (aliasFuel : Nat := 64) : Type 1 :=
  ∀ (tyCarriers : Fin fd.generics.numTypes → Type) (constVals : Fin fd.generics.numConsts → Int)
    (layouts : Fin fd.generics.numTypes → RustLayout) (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts),
    ParamTuple krate fd tyCarriers constVals dicts adtMap aliasFuel →
    _root_.ITree.ITree (MiniRust.Iris.termE ⊕ₑ Eff)
      (ReturnAndBackTuple Eff krate fd tyCarriers constVals dicts adtMap aliasFuel)

end Layer1Carriers

/-! ## Section 2: `SymTy`/`SymVal` Shape Predicates, `ProjOutputDag`, & `InitExternDag` -/

section DagProjJudgments

def SymTy.canUnfoldShared : SymTy → Bool
  | .scalar _ | .never => true
  | .tuple elems => elems.attach.all fun ⟨e, he⟩ => have := SymTy.mem_tuple_sizeOf_lt he; e.canUnfoldShared
  | .box inner | .pattern inner _ | .ref _ inner .Shared => inner.canUnfoldShared
  | _ => false
termination_by t => sizeOf t

def SymTy.hasTopRef : SymTy → Bool
  | .tuple elems => elems.attach.any fun ⟨e, he⟩ => have := SymTy.mem_tuple_sizeOf_lt he; e.hasTopRef
  | .box inner | .pattern inner _ => inner.hasTopRef | .ref _ _ .Shared => true | _ => false
termination_by t => sizeOf t

def SymTy.noRefInRef : SymTy → Bool
  | .tuple elems => elems.attach.all fun ⟨e, he⟩ => have := SymTy.mem_tuple_sizeOf_lt he; e.noRefInRef
  | .ref _ inner .Shared => !inner.hasTopRef && inner.noRefInRef
  | .ref _ inner .Mut | .box inner | .pattern inner _ | .array inner _ | .slice inner => inner.noRefInRef
  | _ => true
termination_by t => sizeOf t

def SymTy.isSymProjHeadDag : SymTy → Bool
  | .adt _ _ _ _ _ | .traitType _ _ => true | _ => false

def SymTy.dagDistinctRegions (τ : SymTy) : List RegionVar := τ.allRegions.eraseDups.filter (· != .erased)

def SymTy.dagNoSelfNestedMut : SymTy → Bool
  | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never | .traitType _ _ => true
  | .tuple elems => elems.attach.all fun ⟨e, he⟩ =>
      have := SymTy.mem_tuple_sizeOf_lt he; e.dagNoSelfNestedMut
  | .array elem _ | .slice elem | .box elem | .pattern elem _ => elem.dagNoSelfNestedMut
  | .ref _ inner .Shared => inner.dagNoSelfNestedMut
  | .ref ρ inner .Mut => !inner.containsRegion ρ && inner.dagNoSelfNestedMut
  | .adt id rs ts cs trs =>
    ts.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      e.dagNoSelfNestedMut
termination_by t => sizeOf t

namespace SymVal
def dagHasSymB : SymVal → Bool
  | .symB _ _ => true | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.dagHasSymB
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.dagHasSymB
  | _ => false
termination_by v => sizeOf v

def hasNoBot : SymVal → Bool
  | .bot _ => false | .borrowMut _ inner | .loanShr _ inner | .box inner => inner.hasNoBot
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.hasNoBot
  | _ => true
termination_by v => sizeOf v

def hasMutOrResBorrows : SymVal → Bool
  | .borrowMut _ _ | .borrowRes _ _ => true | .loanShr _ inner | .box inner => inner.hasMutOrResBorrows
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.any fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.hasMutOrResBorrows
  | _ => false
termination_by v => sizeOf v

def isOwnedReturned : SymVal → Bool
  | .bool _ | .int _ _ | .char _ | .fnDef _ | .borrowShr _ _ | .sym _ _ | .symB _ _ => true
  | .borrowMut _ inner | .box inner => inner.isOwnedReturned
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.all fun ⟨f, hf⟩ => have := list_mem_sizeOf_lt hf; f.isOwnedReturned
  | .boxDerefPtr _ _ | .bot _ | .loanMut _ _ | .loanShr _ _ | .borrowRes _ _ | .borrowFake _ | .ignored _ => false
termination_by v => sizeOf v
end SymVal

def AbsMapDag.containsLoan (A : RegionVar → List AbsProjEntry) (ℓ : LLBC.Loan) : Prop :=
  ∃ ρ, ∃ e ∈ A ρ, e.containsLoan ℓ = true

def AbsMapDag.containsSym (A : RegionVar → List AbsProjEntry) (σ : SymId) : Prop :=
  ∃ ρ, ∃ e ∈ A ρ, e.containsSym σ = true

def DisjProjOutputDagList (v₀ : SymVal) (A₀ P₀ : RegionVar → List AbsProjEntry)
    (vs₁ : List SymVal) (A₁ P₁ : RegionVar → List AbsProjEntry) : Prop :=
  (∀ σ, (v₀.containsSym σ = true ∨ AbsMapDag.containsSym A₀ σ ∨ AbsMapDag.containsSym P₀ σ) →
    (vs₁.any (fun v => v.containsSym σ)) = false ∧ ¬ AbsMapDag.containsSym A₁ σ ∧ ¬ AbsMapDag.containsSym P₁ σ) ∧
  (∀ ℓ, (v₀.containsLoan ℓ = true ∨ AbsMapDag.containsLoan A₀ ℓ ∨ AbsMapDag.containsLoan P₀ ℓ) →
    (vs₁.any (fun v => v.containsLoan ℓ)) = false ∧ ¬ AbsMapDag.containsLoan A₁ ℓ ∧ ¬ AbsMapDag.containsLoan P₁ ℓ)

def DisjAbsDagLoan (A₀ P₀ A₁ P₁ : RegionVar → List AbsProjEntry) : Prop :=
  ∀ ℓ, (AbsMapDag.containsLoan A₀ ℓ ∨ AbsMapDag.containsLoan P₀ ℓ) →
    ¬ AbsMapDag.containsLoan A₁ ℓ ∧ ¬ AbsMapDag.containsLoan P₁ ℓ

def DisjAbsDagSym (A₀ P₀ A₁ P₁ : RegionVar → List AbsProjEntry) : Prop :=
  ∀ σ, (AbsMapDag.containsSym A₀ σ ∨ AbsMapDag.containsSym P₀ σ) →
    ¬ AbsMapDag.containsSym A₁ σ ∧ ¬ AbsMapDag.containsSym P₁ σ

mutual
  inductive ProjOutputDag (Ω : SymState) :
      SymTy → SymVal → (RegionVar → List AbsProjEntry) → (RegionVar → List AbsProjEntry) →
      List (LLBC.Loan × SymTy) → Prop where
    | symbolic {τ : SymTy} {σ : SymId} (hnoBor : τ.hasBorrows = false) (hfresh : Ω.SymFresh σ) :
        ProjOutputDag Ω τ (.sym σ τ) (fun _ => []) (fun _ => []) []
    | tuple {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
        {S : List (LLBC.Loan × SymTy)} (h : ProjOutputDagList Ω τs vs A P S) :
        ProjOutputDag Ω (.tuple τs) (.tuple vs) A P S
    | box {τ : SymTy} {v : SymVal} {A_in P_in : RegionVar → List AbsProjEntry} {S_in : List (LLBC.Loan × SymTy)}
        (hbor : τ.hasBorrows = true) (hinner : ProjOutputDag Ω τ v A_in P_in S_in) :
        ProjOutputDag Ω (.box τ) (.box v) A_in P_in S_in
    | pattern {τ : SymTy} {pat : TcbTypePattern} {v : SymVal} {A_in P_in : RegionVar → List AbsProjEntry}
        {S_in : List (LLBC.Loan × SymTy)} (hbor : τ.hasBorrows = true) (hinner : ProjOutputDag Ω τ v A_in P_in S_in) :
        ProjOutputDag Ω (.pattern τ pat) v A_in P_in S_in
    | sharedStatic {τ : SymTy} {ℓ : LLBC.Loan} (hnoBor : τ.hasBorrows = false) (hfreshLoan : Ω.LoanFresh ℓ) :
        ProjOutputDag Ω (.ref .erased τ .Shared) (.borrowShr ℓ τ) (fun _ => []) (fun _ => []) [(ℓ, τ)]
    | shared {ρ : RegionVar} {τ : SymTy} {σ : SymId} {ℓ : LLBC.Loan} (hne : ρ ≠ .erased)
        (hnoBor : τ.hasBorrows = false) (hfreshSym : Ω.SymFresh σ) (hfreshLoan : Ω.LoanFresh ℓ) :
        ProjOutputDag Ω (.ref ρ τ .Shared) (.borrowShr ℓ τ)
          (fun ρ' => if ρ' == ρ then [.loanShr ℓ (.sym σ τ)] else []) (fun _ => []) []
    | sharedUnfold {ρ : RegionVar} {τ : SymTy} {ℓ : LLBC.Loan} {v_in : SymVal}
        {A_in P_in : RegionVar → List AbsProjEntry} {S_in : List (LLBC.Loan × SymTy)}
        (hne : ρ ≠ .erased) (hbor : τ.hasBorrows = true) (hunf : τ.canUnfoldShared = true)
        (hfreshLoan : Ω.LoanFresh ℓ) (hinner : ProjOutputDag Ω τ v_in A_in P_in S_in)
        (hdisjLoan : v_in.containsLoan ℓ = false ∧ ¬ AbsMapDag.containsLoan A_in ℓ ∧
          ¬ AbsMapDag.containsLoan P_in ℓ ∧ ℓ ∉ S_in.map Prod.fst) :
        ProjOutputDag Ω (.ref ρ τ .Shared) (.borrowShr ℓ τ)
          (fun ρ' => (if ρ' == ρ then [.loanShr ℓ v_in] else []) ++ A_in ρ') P_in S_in
    | «mut» {ρ : RegionVar} {τ : SymTy} {σ : SymId} {ℓ : LLBC.Loan} (hne : ρ ≠ .erased)
        (hnoBor : τ.hasBorrows = false) (hfreshSym : Ω.SymFresh σ) (hfreshLoan : Ω.LoanFresh ℓ) :
        ProjOutputDag Ω (.ref ρ τ .Mut) (.borrowMut ℓ (.sym σ τ))
          (fun ρ' => if ρ' == ρ then [.loanMut ℓ τ] else []) (fun _ => []) []
    | refMutNested {ρ' : RegionVar} {τ_in : SymTy} {ℓ : LLBC.Loan} {σ : SymId}
        (hne : ρ' ≠ .erased) (hbor : τ_in.hasBorrows = true) (hshape : τ_in.nestedMutShapeOk = true)
        (hnoSelf : τ_in.containsRegion ρ' = false) (hnoSelfRec : τ_in.dagNoSelfNestedMut = true)
        (hfreshLoan : Ω.LoanFresh ℓ) (hfreshSym : Ω.SymFresh σ) (hnoRefInRef : τ_in.noRefInRef = true) :
        ProjOutputDag Ω (.ref ρ' τ_in .Mut) (.borrowMut ℓ (.symB σ τ_in))
          (fun ρ => (if ρ == ρ' then [.loanMut ℓ τ_in] else []) ++
                    (if ρ != .erased && τ_in.containsRegion ρ then [.projLoans σ τ_in [ρ]] else [])) (fun _ => []) []
    | symProj {τ : SymTy} {σ : SymId} (hbor : τ.hasBorrows = true) (hflat : τ.flatMut = true)
        (hfresh : Ω.SymFresh σ) (hhead : τ.isSymProjHeadDag = true) (hnoRefInRef : τ.noRefInRef = true) :
        ProjOutputDag Ω τ (.symB σ τ)
          (fun ρ => if ρ != .erased && τ.containsRegion ρ then [.projLoans σ τ [ρ]] else []) (fun _ => []) []

  inductive ProjOutputDagList (Ω : SymState) :
      List SymTy → List SymVal → (RegionVar → List AbsProjEntry) → (RegionVar → List AbsProjEntry) →
      List (LLBC.Loan × SymTy) → Prop where
    | nil : ProjOutputDagList Ω [] [] (fun _ => []) (fun _ => []) []
    | cons {τ : SymTy} {τs : List SymTy} {v : SymVal} {vs : List SymVal}
        {A_head P_head A_tail P_tail : RegionVar → List AbsProjEntry} {S_head S_tail : List (LLBC.Loan × SymTy)}
        (hhead : ProjOutputDag Ω τ v A_head P_head S_head) (htail : ProjOutputDagList Ω τs vs A_tail P_tail S_tail)
        (hdisj : DisjProjOutputDagList v A_head P_head vs A_tail P_tail)
        (hdisjS : ∀ p ∈ S_head, p.1 ∉ S_tail.map Prod.fst) :
        ProjOutputDagList Ω (τ :: τs) (v :: vs)
          (fun ρ => A_head ρ ++ A_tail ρ) (fun ρ => P_head ρ ++ P_tail ρ) (S_head ++ S_tail)
end

mutual
  inductive InitExternDag (Ω : SymState) :
      SymTy → (RegionVar → List AbsProjEntry) → (RegionVar → List AbsProjEntry) → Prop where
    | symbolic {τ : SymTy} (hnoBor : τ.hasBorrows = false) : InitExternDag Ω τ (fun _ => []) (fun _ => [])
    | tuple {τs : List SymTy} {A P : RegionVar → List AbsProjEntry} (h : InitExternDagList Ω τs A P) :
        InitExternDag Ω (.tuple τs) A P
    | box {τ : SymTy} {A_in P_in : RegionVar → List AbsProjEntry} (hbor : τ.hasBorrows = true)
        (hinner : InitExternDag Ω τ A_in P_in) : InitExternDag Ω (.box τ) A_in P_in
    | pattern {τ : SymTy} {pat : TcbTypePattern} {A_in P_in : RegionVar → List AbsProjEntry}
        (hbor : τ.hasBorrows = true) (hinner : InitExternDag Ω τ A_in P_in) : InitExternDag Ω (.pattern τ pat) A_in P_in
    | sharedStatic {τ : SymTy} (hnoBor : τ.hasBorrows = false) :
        InitExternDag Ω (.ref .erased τ .Shared) (fun _ => []) (fun _ => [])
    | shared {ρ : RegionVar} {τ : SymTy} {ℓ : LLBC.Loan} (hne : ρ ≠ .erased)
        (hnoBor : τ.hasBorrows = false) (hfreshLoan : Ω.LoanFresh ℓ) :
        InitExternDag Ω (.ref ρ τ .Shared) (fun ρ' => if ρ' == ρ then [.borrowShr ℓ τ] else []) (fun _ => [])
    | sharedUnfold {ρ : RegionVar} {τ : SymTy} {ℓ : LLBC.Loan} {A_in P_in : RegionVar → List AbsProjEntry}
        (hne : ρ ≠ .erased) (hbor : τ.hasBorrows = true) (hunf : τ.canUnfoldShared = true)
        (hfreshLoan : Ω.LoanFresh ℓ) (hinner : InitExternDag Ω τ A_in P_in)
        (hdisjLoan : ¬ AbsMapDag.containsLoan A_in ℓ ∧ ¬ AbsMapDag.containsLoan P_in ℓ) :
        InitExternDag Ω (.ref ρ τ .Shared) (fun ρ' => (if ρ' == ρ then [.borrowShr ℓ τ] else []) ++ A_in ρ') P_in
    | «mut» {ρ : RegionVar} {τ : SymTy} {ℓ : LLBC.Loan} (hne : ρ ≠ .erased)
        (hnoBor : τ.hasBorrows = false) (hfreshLoan : Ω.LoanFresh ℓ) :
        InitExternDag Ω (.ref ρ τ .Mut) (fun ρ' => if ρ' == ρ then [.borrowMut ℓ (.ignored τ)] else []) (fun _ => [])
    | refMutNested {ρ' : RegionVar} {τ_in : SymTy} {ℓ_ext : LLBC.Loan} {σ_ext : SymId}
        (hne : ρ' ≠ .erased) (hbor : τ_in.hasBorrows = true) (hshape : τ_in.nestedMutShapeOk = true)
        (hnoSelf : τ_in.containsRegion ρ' = false) (hnoSelfRec : τ_in.dagNoSelfNestedMut = true)
        (hfreshLoan : Ω.LoanFresh ℓ_ext) (hfreshSym : Ω.SymFresh σ_ext) (hnoRefInRef : τ_in.noRefInRef = true) :
        InitExternDag Ω (.ref ρ' τ_in .Mut)
          (fun ρ => (if ρ == ρ' then [.borrowMut ℓ_ext (.ignored τ_in)] else []) ++
                    (if ρ != .erased && τ_in.containsRegion ρ then [.projBorrows σ_ext τ_in [ρ]] else []))
          (fun ρ => if ρ != .erased && τ_in.containsRegion ρ then [.symProj σ_ext τ_in [ρ] true] else [])
    | symProj {τ : SymTy} {σ_ext : SymId} (hbor : τ.hasBorrows = true) (hflat : τ.flatMut = true)
        (hfresh : Ω.SymFresh σ_ext) (hhead : τ.isSymProjHeadDag = true) (hnoRefInRef : τ.noRefInRef = true) :
        InitExternDag Ω τ (fun ρ => if ρ != .erased && τ.containsRegion ρ then [.projBorrows σ_ext τ [ρ]] else []) (fun _ => [])

  inductive InitExternDagList (Ω : SymState) :
      List SymTy → (RegionVar → List AbsProjEntry) → (RegionVar → List AbsProjEntry) → Prop where
    | nil : InitExternDagList Ω [] (fun _ => []) (fun _ => [])
    | cons {τ : SymTy} {τs : List SymTy} {A_head P_head A_tail P_tail : RegionVar → List AbsProjEntry}
        (hhead : InitExternDag Ω τ A_head P_head) (htail : InitExternDagList Ω τs A_tail P_tail)
        (hdisjLoan : DisjAbsDagLoan A_head P_head A_tail P_tail)
        (hdisjSym : DisjAbsDagSym A_head P_head A_tail P_tail) :
        InitExternDagList Ω (τ :: τs) (fun ρ => A_head ρ ++ A_tail ρ) (fun ρ => P_head ρ ++ P_tail ρ)
end

theorem ProjOutputDagList.length_eq {Ω : SymState} {τs : List SymTy} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (h : ProjOutputDagList Ω τs vs A P S) : vs.length = τs.length :=
  match h with | .nil => rfl | .cons _ ht _ _ => by simp [ProjOutputDagList.length_eq ht]

mutual
  theorem ProjOutputDag.hasOuterLoan_false {Ω : SymState} {τ : SymTy} {v : SymVal}
      {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
      (h : ProjOutputDag Ω τ v A P S) : v.hasOuterLoan = false :=
    match h with
    | .symbolic _ _ | .sharedStatic _ _ | .shared _ _ _ _ | .sharedUnfold _ _ _ _ _ _
    | .«mut» _ _ _ _ | .refMutNested _ _ _ _ _ _ _ _ | .symProj _ _ _ _ _ | .box _ _ => by simp [SymVal.hasOuterLoan]
    | .tuple hlist => by
      simp only [SymVal.hasOuterLoan, List.any_eq_false, List.mem_attach, true_implies, Bool.not_eq_true]
      intro ⟨v, hv⟩; exact ProjOutputDagList.hasOuterLoan_false hlist v hv
    | .pattern _ hinner => ProjOutputDag.hasOuterLoan_false hinner

  theorem ProjOutputDagList.hasOuterLoan_false {Ω : SymState} {τs : List SymTy} {vs : List SymVal}
      {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
      (h : ProjOutputDagList Ω τs vs A P S) : ∀ v ∈ vs, v.hasOuterLoan = false :=
    match h with
    | .nil => fun _ hv => by cases hv
    | .cons hhead htail _ _ => fun v hv => by
      rcases List.mem_cons.mp hv with rfl | htl
      · exact ProjOutputDag.hasOuterLoan_false hhead
      · exact ProjOutputDagList.hasOuterLoan_false htail v htl
end

end DagProjJudgments

/-! ## Section 3: DAG Region-Abstraction Builder (`buildDagAbsList`) & Acyclicity Lemmas -/

section BuildDagAbsList

def lookupDagAbsId? (pairs : List (RegionVar × AbsId)) (ρ : RegionVar) : Option AbsId :=
  pairs.findSome? fun (r, id) => if r == ρ then some id else none

theorem lookupDagAbsId?_mem {pairs : List (RegionVar × AbsId)} (hnd : (pairs.map Prod.fst).Nodup)
    {ρ : RegionVar} {aid : AbsId} (hmem : (ρ, aid) ∈ pairs) : lookupDagAbsId? pairs ρ = some aid := by
  induction pairs with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨r, id⟩; rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hmem with hhead | htl
    · cases hhead; simp [lookupDagAbsId?]
    · have hne : (r == ρ) = false := beq_false_of_ne fun h => hnd.1 (List.mem_map.mpr ⟨(ρ, aid), htl, h.symm⟩)
      have iht := ih hnd.2 htl; dsimp only [lookupDagAbsId?] at iht ⊢
      rw [List.findSome?_cons]; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact iht

theorem lookupDagAbsId?_some_iff_mem {pairs : List (RegionVar × AbsId)}
    {ρ : RegionVar} {aid : AbsId} (h : lookupDagAbsId? pairs ρ = some aid) : (ρ, aid) ∈ pairs := by
  induction pairs with
  | nil => simp [lookupDagAbsId?] at h
  | cons hd tl ih =>
    rcases hd with ⟨r, id⟩; simp only [lookupDagAbsId?, List.findSome?_cons] at h
    by_cases hreq : r == ρ
    · simp only [hreq, ↓reduceIte, Option.some.injEq] at h
      have heq : r = ρ := beq_iff_eq.mp hreq; subst heq h; exact List.mem_cons_self
    · simp only [hreq, Bool.false_eq_true, ↓reduceIte] at h; exact List.mem_cons_of_mem _ (ih h)

private theorem mem_pairs_fst_inj_of_snd_nodup :
    ∀ {pairs : List (RegionVar × AbsId)}, (pairs.map Prod.snd).Nodup →
      ∀ {ρ₁ ρ₂ aid}, (ρ₁, aid) ∈ pairs → (ρ₂, aid) ∈ pairs → ρ₁ = ρ₂
  | [], _, _, _, _, h1, _ => by cases h1
  | (r, id) :: tl, hnd, ρ₁, ρ₂, aid, h1, h2 => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with h1' | h1' <;> rcases List.mem_cons.mp h2 with h2' | h2'
    · cases h1'; cases h2'; rfl
    · cases h1'; exact False.elim (hnd.1 (List.mem_map.mpr ⟨(ρ₂, id), h2', rfl⟩))
    · cases h2'; exact False.elim (hnd.1 (List.mem_map.mpr ⟨(ρ₁, id), h1', rfl⟩))
    · exact mem_pairs_fst_inj_of_snd_nodup hnd.2 h1' h2'

theorem lookupDagAbsId?_inj {pairs : List (RegionVar × AbsId)} (hndId : (pairs.map Prod.snd).Nodup)
    {ρ₁ ρ₂ : RegionVar} {aid : AbsId} (h₁ : lookupDagAbsId? pairs ρ₁ = some aid)
    (h₂ : lookupDagAbsId? pairs ρ₂ = some aid) : ρ₁ = ρ₂ :=
  mem_pairs_fst_inj_of_snd_nodup hndId (lookupDagAbsId?_some_iff_mem h₁) (lookupDagAbsId?_some_iff_mem h₂)

def buildDagAbsList (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (pipeEntries mainEntries : RegionVar → List AbsProjEntry) (canEnd : Bool := false) : List RegionAbs :=
  let regs := info.sig.activeRegions; let ni := info.sig.nestedInnerRegions
  let outerOf := info.sig.outerRegionsOfInner; let outlChildren := outlivesChildrenFor info.sig
  info.outlivesDagOrder.flatMap fun ρ =>
    let id_main := (lookupDagAbsId? mainPairs ρ).getD 0
    let mainOutlParents := (outlChildren ρ).filterMap (lookupDagAbsId? mainPairs)
    if ni.contains ρ then
      let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0
      let pipeParents := ((outerOf ρ).filter (regs.contains ·)).filterMap (lookupDagAbsId? mainPairs)
      [ { id := id_pipe, regions := [ρ], parents := pipeParents, entries := pipeEntries ρ, canEnd := canEnd },
        { id := id_main, regions := [ρ], parents := id_pipe :: mainOutlParents, entries := mainEntries ρ, canEnd := canEnd } ]
    else [ { id := id_main, regions := [ρ], parents := mainOutlParents, entries := mainEntries ρ, canEnd := canEnd } ]

theorem buildDagAbsList_mem_pipe {info : InferredSigSlots} {mainPairs pipePairs : List (RegionVar × AbsId)}
    {pipeEntries mainEntries : RegionVar → List AbsProjEntry} {canEnd : Bool}
    {ρ : RegionVar} (hρ : ρ ∈ info.outlivesDagOrder) (hni : ρ ∈ info.sig.nestedInnerRegions) :
    { id := (lookupDagAbsId? pipePairs ρ).getD 0, regions := [ρ]
      parents := ((info.sig.outerRegionsOfInner ρ).filter (info.sig.activeRegions.contains ·)).filterMap
        (lookupDagAbsId? mainPairs), entries := pipeEntries ρ, canEnd := canEnd } ∈
    buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries canEnd := by
  dsimp only [buildDagAbsList]; refine List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩
  simp only [List.contains_iff_mem.mpr hni, ↓reduceIte]; exact List.mem_cons_self

theorem buildDagAbsList_mem_main {info : InferredSigSlots} {mainPairs pipePairs : List (RegionVar × AbsId)}
    {pipeEntries mainEntries : RegionVar → List AbsProjEntry} {canEnd : Bool} {ρ : RegionVar} (hρ : ρ ∈ info.outlivesDagOrder) :
    { id := (lookupDagAbsId? mainPairs ρ).getD 0, regions := [ρ]
      parents := let outl := (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? mainPairs)
        if info.sig.nestedInnerRegions.contains ρ then (lookupDagAbsId? pipePairs ρ).getD 0 :: outl else outl
      entries := mainEntries ρ, canEnd := canEnd } ∈
    buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries canEnd := by
  dsimp only [buildDagAbsList]; refine List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩
  by_cases hni : info.sig.nestedInnerRegions.contains ρ = true
  · simp only [hni, ↓reduceIte]; exact List.mem_cons_of_mem _ List.mem_cons_self
  · have hnf : info.sig.nestedInnerRegions.contains ρ = false := Bool.eq_false_iff.mpr hni
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]; exact List.mem_singleton_self _

theorem buildDagAbsList_mem_cases {info : InferredSigSlots} {mainPairs pipePairs : List (RegionVar × AbsId)}
    {pipeEntries mainEntries : RegionVar → List AbsProjEntry} {canEnd : Bool} {A : RegionAbs}
    (hA : A ∈ buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries canEnd) :
    (∃ ρ ∈ info.outlivesDagOrder, ρ ∈ info.sig.nestedInnerRegions ∧
      A = { id := (lookupDagAbsId? pipePairs ρ).getD 0, regions := [ρ]
            parents := ((info.sig.outerRegionsOfInner ρ).filter (info.sig.activeRegions.contains ·)).filterMap
              (lookupDagAbsId? mainPairs), entries := pipeEntries ρ, canEnd := canEnd }) ∨
    (∃ ρ ∈ info.outlivesDagOrder,
      A = { id := (lookupDagAbsId? mainPairs ρ).getD 0, regions := [ρ]
            parents := let outl := (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? mainPairs)
              if info.sig.nestedInnerRegions.contains ρ then (lookupDagAbsId? pipePairs ρ).getD 0 :: outl else outl
            entries := mainEntries ρ, canEnd := canEnd }) := by
  dsimp only [buildDagAbsList] at hA; obtain ⟨ρ, hρ, hmem⟩ := List.mem_flatMap.mp hA
  by_cases hni : info.sig.nestedInnerRegions.contains ρ = true
  · simp only [hni, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact Or.inl ⟨ρ, hρ, List.contains_iff_mem.mp hni, rfl⟩
    · refine Or.inr ⟨ρ, hρ, ?_⟩; simp only [hni, ↓reduceIte]
  · have hnf : info.sig.nestedInnerRegions.contains ρ = false := Bool.eq_false_iff.mpr hni
    simp only [hnf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hmem
    subst hmem; refine Or.inr ⟨ρ, hρ, ?_⟩; simp only [hnf, Bool.false_eq_true, ↓reduceIte]

theorem buildDagAbsList_no_erased {info : InferredSigSlots} {mainPairs pipePairs : List (RegionVar × AbsId)}
    {pipeEntries mainEntries : RegionVar → List AbsProjEntry} {canEnd : Bool}
    (hord : info.outlivesDagOrder = outlivesDagOrder info.sig)
    {A : RegionAbs} (hA : A ∈ buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries canEnd) :
    ∀ r ∈ A.regions, r ≠ .erased := by
  rcases buildDagAbsList_mem_cases hA with ⟨ρ, hρ, _, rfl⟩ | ⟨ρ, hρ, rfl⟩ <;>
  · intro r hr; simp only [List.mem_singleton] at hr; subst hr; rw [hord] at hρ
    exact fun h => SymFunSig.activeRegions_no_erased info.sig (h ▸ outlivesDagOrder_subset_activeRegions info.sig r hρ)

theorem buildDagAbsList_ids_nodup {info : InferredSigSlots} {mainPairs pipePairs : List (RegionVar × AbsId)}
    {pipeEntries mainEntries : RegionVar → List AbsProjEntry} {canEnd : Bool} (hord_nd : info.outlivesDagOrder.Nodup)
    (hmain_keys : ∀ ρ ∈ info.outlivesDagOrder, (lookupDagAbsId? mainPairs ρ).isSome = true)
    (hpipe_keys : ∀ ρ ∈ info.sig.nestedInnerRegions, (lookupDagAbsId? pipePairs ρ).isSome = true)
    (hall_ids_nd : (mainPairs.map Prod.snd ++ pipePairs.map Prod.snd).Nodup) :
    ((buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries canEnd).map RegionAbs.id).Nodup := by
  have hm_id_nd := (List.nodup_append.mp hall_ids_nd).1
  have hp_id_nd := (List.nodup_append.mp hall_ids_nd).2.1
  have hdisj := (List.nodup_append.mp hall_ids_nd).2.2
  have hmem_m : ∀ ρ ∈ info.outlivesDagOrder, (lookupDagAbsId? mainPairs ρ).getD 0 ∈ mainPairs.map Prod.snd := fun ρ hρ => by
    obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp (hmain_keys ρ hρ); rw [ha]; exact List.mem_map_of_mem (lookupDagAbsId?_some_iff_mem ha)
  have hmem_p : ∀ ρ ∈ info.sig.nestedInnerRegions, (lookupDagAbsId? pipePairs ρ).getD 0 ∈ pipePairs.map Prod.snd := fun ρ hρ => by
    obtain ⟨_, ha⟩ := Option.isSome_iff_exists.mp (hpipe_keys ρ hρ); rw [ha]; exact List.mem_map_of_mem (lookupDagAbsId?_some_iff_mem ha)
  have hinj_m : ∀ {ρ₁ ρ₂}, ρ₁ ∈ info.outlivesDagOrder → ρ₂ ∈ info.outlivesDagOrder →
      (lookupDagAbsId? mainPairs ρ₁).getD 0 = (lookupDagAbsId? mainPairs ρ₂).getD 0 → ρ₁ = ρ₂ := fun h1 h2 heq => by
    obtain ⟨_, ha₁⟩ := Option.isSome_iff_exists.mp (hmain_keys _ h1)
    obtain ⟨_, ha₂⟩ := Option.isSome_iff_exists.mp (hmain_keys _ h2)
    rw [ha₁, ha₂] at heq; dsimp only [Option.getD] at heq; subst heq; exact lookupDagAbsId?_inj hm_id_nd ha₁ ha₂
  have hinj_p : ∀ {ρ₁ ρ₂}, ρ₁ ∈ info.sig.nestedInnerRegions → ρ₂ ∈ info.sig.nestedInnerRegions →
      (lookupDagAbsId? pipePairs ρ₁).getD 0 = (lookupDagAbsId? pipePairs ρ₂).getD 0 → ρ₁ = ρ₂ := fun h1 h2 heq => by
    obtain ⟨_, ha₁⟩ := Option.isSome_iff_exists.mp (hpipe_keys _ h1)
    obtain ⟨_, ha₂⟩ := Option.isSome_iff_exists.mp (hpipe_keys _ h2)
    rw [ha₁, ha₂] at heq; dsimp only [Option.getD] at heq; subst heq; exact lookupDagAbsId?_inj hp_id_nd ha₁ ha₂
  let perReg : RegionVar → List AbsId := fun ρ =>
    let id_m := (lookupDagAbsId? mainPairs ρ).getD 0
    if info.sig.nestedInnerRegions.contains ρ then [(lookupDagAbsId? pipePairs ρ).getD 0, id_m] else [id_m]
  have hmap_eq : (buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries canEnd).map RegionAbs.id =
      info.outlivesDagOrder.flatMap perReg := by
    simp only [buildDagAbsList, List.map_flatMap]; congr 1; funext ρ
    dsimp only [perReg]; by_cases hni : ρ ∈ info.sig.nestedInnerRegions <;> simp [hni]
  rw [hmap_eq]
  have aux : ∀ xs : List RegionVar, xs.Nodup → (∀ ρ ∈ xs, ρ ∈ info.outlivesDagOrder) → (xs.flatMap perReg).Nodup := by
    intro xs hxs hsub
    induction xs with
    | nil => simp
    | cons r rs ih =>
      rw [List.nodup_cons] at hxs; rw [List.flatMap_cons, List.nodup_append]
      have hr_ord := hsub r List.mem_cons_self
      refine ⟨?_, ih hxs.2 (fun x hx => hsub x (List.mem_cons_of_mem _ hx)), ?_⟩
      · dsimp only [perReg]
        cases hni : info.sig.nestedInnerRegions.contains r with
        | false => simp
        | true =>
          simp only [↓reduceIte, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
          exact fun heq => hdisj _ (hmem_m r hr_ord) _ (hmem_p r (List.contains_iff_mem.mp hni)) (Eq.symm heq)
      · intro x hx y hy heq; subst heq; obtain ⟨r', hr', hy'⟩ := List.mem_flatMap.mp hy
        have hr'_ord := hsub r' (List.mem_cons_of_mem _ hr'); have hne : r ≠ r' := fun h => hxs.1 (h ▸ hr')
        dsimp only [perReg] at hx hy'
        cases hni1 : info.sig.nestedInnerRegions.contains r <;> cases hni2 : info.sig.nestedInnerRegions.contains r' <;>
        simp only [hni1, hni2, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx hy'
        · exact hne (hinj_m hr_ord hr'_ord (hx.symm.trans hy'))
        · rcases hy' with hyeq | hyeq
          · exact hdisj _ (hmem_m r hr_ord) _ (hmem_p r' (List.contains_iff_mem.mp hni2)) (hx.symm.trans hyeq)
          · exact hne (hinj_m hr_ord hr'_ord (hx.symm.trans hyeq))
        · rcases hx with rfl | rfl
          · exact hdisj _ (hmem_m r' hr'_ord) _ (hmem_p r (List.contains_iff_mem.mp hni1)) hy'.symm
          · exact hne (hinj_m hr_ord hr'_ord hy')
        · rcases hx with rfl | rfl <;> rcases hy' with hyeq | hyeq
          · exact hne (hinj_p (List.contains_iff_mem.mp hni1) (List.contains_iff_mem.mp hni2) hyeq)
          · exact hdisj _ (hmem_m r' hr'_ord) _ (hmem_p r (List.contains_iff_mem.mp hni1)) hyeq.symm
          · exact hdisj _ (hmem_m r hr_ord) _ (hmem_p r' (List.contains_iff_mem.mp hni2)) hyeq
          · exact hne (hinj_m hr_ord hr'_ord hyeq)
  exact aux info.outlivesDagOrder hord_nd (fun _ h => h)

theorem buildDagAbsList_parents_ranked {info : InferredSigSlots} {mainPairs pipePairs : List (RegionVar × AbsId)}
    {pipeEntries mainEntries : RegionVar → List AbsProjEntry} {canEnd : Bool}
    (hdag : isDagSig info.sig = true) (hord : info.outlivesDagOrder = outlivesDagOrder info.sig)
    (hmain_keys : ∀ ρ ∈ info.sig.activeRegions, (lookupDagAbsId? mainPairs ρ).isSome = true)
    (hpipe_keys : ∀ ρ ∈ info.sig.nestedInnerRegions, (lookupDagAbsId? pipePairs ρ).isSome = true)
    (hall_ids_nd : (mainPairs.map Prod.snd ++ pipePairs.map Prod.snd).Nodup) :
    let As := buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries canEnd
    (∀ A ∈ As, ∀ p ∈ A.parents, ∃ B ∈ As, B.id = p) ∧
    (∃ rank : AbsId → Nat, ∀ A ∈ As, ∀ p ∈ A.parents, rank p < rank A.id) := by
  classical
  have hm_id_nd := (List.nodup_append.mp hall_ids_nd).1
  have hp_id_nd := (List.nodup_append.mp hall_ids_nd).2.1
  have hdisj := (List.nodup_append.mp hall_ids_nd).2.2
  have hcomplete : ∀ ρ ∈ info.sig.activeRegions, ρ ∈ info.outlivesDagOrder := fun ρ hρ => by
    rw [hord]; exact outlivesDagOrder_complete_of_isDag hdag ρ hρ
  have hsub_act : ∀ ρ ∈ info.outlivesDagOrder, ρ ∈ info.sig.activeRegions := fun ρ hρ => by
    rw [hord] at hρ; exact outlivesDagOrder_subset_activeRegions info.sig ρ hρ
  obtain ⟨nodeRank, hnodeRank⟩ := exists_dagRank_of_isDag hdag
  let As := buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries canEnd
  have htargets : ∀ A ∈ As, ∀ p ∈ A.parents, ∃ B ∈ As, B.id = p := by
    intro A hA p hp
    rcases buildDagAbsList_mem_cases hA with ⟨ρ, _, _, rfl⟩ | ⟨ρ, hρ, rfl⟩
    · rw [List.mem_filterMap] at hp; obtain ⟨ρ', hρ', hlk⟩ := hp
      refine ⟨_, buildDagAbsList_mem_main (hcomplete ρ' (List.contains_iff_mem.mp (List.mem_filter.mp hρ').2)), ?_⟩
      dsimp only; rw [hlk]; rfl
    · have hfrom_outl : p ∈ (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? mainPairs) →
          ∃ B ∈ As, B.id = p := fun hp_outl => by
        rw [List.mem_filterMap] at hp_outl; obtain ⟨rs, hrs, hlk⟩ := hp_outl
        refine ⟨_, buildDagAbsList_mem_main (hcomplete rs (outlivesChildrenFor_subset info.sig ρ rs hrs).1), ?_⟩
        dsimp only; rw [hlk]; rfl
      by_cases hni : info.sig.nestedInnerRegions.contains ρ = true
      · simp only [hni, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | htl
        · exact ⟨_, buildDagAbsList_mem_pipe hρ (List.contains_iff_mem.mp hni), rfl⟩
        · exact hfrom_outl htl
      · have hnf : info.sig.nestedInnerRegions.contains ρ = false := Bool.eq_false_iff.mpr hni
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hp; exact hfrom_outl hp
  refine ⟨htargets, ?_⟩
  let absRank : AbsId → Nat := fun id =>
    match info.sig.activeRegions.find? (fun ρ => lookupDagAbsId? mainPairs ρ == some id) with
    | some ρ => nodeRank (ρ, false)
    | none => match info.sig.nestedInnerRegions.find? (fun ρ => lookupDagAbsId? pipePairs ρ == some id) with
      | some ρ => nodeRank (ρ, true) | none => 0
  have hrank_main : ∀ ρ ∈ info.sig.activeRegions,
      absRank ((lookupDagAbsId? mainPairs ρ).getD 0) = nodeRank (ρ, false) := fun ρ hρ => by
    obtain ⟨id_m, heq_m⟩ := Option.isSome_iff_exists.mp (hmain_keys ρ hρ)
    have hfind : info.sig.activeRegions.find? (fun r => lookupDagAbsId? mainPairs r == some id_m) = some ρ := by
      cases hf : info.sig.activeRegions.find? (fun r => lookupDagAbsId? mainPairs r == some id_m) with
      | none => exfalso; have := List.find?_eq_none.mp hf ρ hρ; simp [heq_m] at this
      | some ρ₀ =>
        have hpred := List.find?_some (p := fun r => lookupDagAbsId? mainPairs r == some id_m) hf
        have hreq := lookupDagAbsId?_inj hm_id_nd (beq_iff_eq.mp hpred) heq_m; subst hreq; rfl
    dsimp only [absRank]; rw [heq_m]; dsimp only [Option.getD]; rw [hfind]
  have hrank_pipe : ∀ ρ ∈ info.sig.nestedInnerRegions,
      absRank ((lookupDagAbsId? pipePairs ρ).getD 0) = nodeRank (ρ, true) := fun ρ hρ => by
    obtain ⟨id_p, heq_p⟩ := Option.isSome_iff_exists.mp (hpipe_keys ρ hρ)
    have hid_p_mem : id_p ∈ pipePairs.map Prod.snd := List.mem_map_of_mem (lookupDagAbsId?_some_iff_mem heq_p)
    have hnone : info.sig.activeRegions.find? (fun r => lookupDagAbsId? mainPairs r == some id_p) = none := by
      apply List.find?_eq_none.mpr; intro r _; simp only [beq_iff_eq]; intro hcon
      exact hdisj id_p (List.mem_map_of_mem (lookupDagAbsId?_some_iff_mem hcon)) id_p hid_p_mem rfl
    have hfind : info.sig.nestedInnerRegions.find? (fun r => lookupDagAbsId? pipePairs r == some id_p) = some ρ := by
      cases hf : info.sig.nestedInnerRegions.find? (fun r => lookupDagAbsId? pipePairs r == some id_p) with
      | none => exfalso; have := List.find?_eq_none.mp hf ρ hρ; simp [heq_p] at this
      | some ρ₀ =>
        have hpred := List.find?_some (p := fun r => lookupDagAbsId? pipePairs r == some id_p) hf
        have hreq := lookupDagAbsId?_inj hp_id_nd (beq_iff_eq.mp hpred) heq_p; subst hreq; rfl
    dsimp only [absRank]; rw [heq_p]; dsimp only [Option.getD]; rw [hnone, hfind]
  have hmem_dag_main : ∀ ρ ∈ info.sig.activeRegions, (ρ, false) ∈ dagNodeList info.sig := fun ρ hρ => by
    dsimp only [dagNodeList]; refine List.mem_flatMap.mpr ⟨ρ, hρ, ?_⟩; cases info.sig.nestedInnerRegions.contains ρ <;> simp
  have hmem_dag_pipe : ∀ ρ ∈ info.sig.nestedInnerRegions, (ρ, true) ∈ dagNodeList info.sig := fun ρ hρ => by
    dsimp only [dagNodeList]; refine List.mem_flatMap.mpr ⟨ρ, info.sig.nestedInnerRegions_subset ρ hρ, ?_⟩; simp [hρ]
  refine ⟨absRank, fun A hA p hp => ?_⟩
  rcases buildDagAbsList_mem_cases hA with ⟨ρ, hρ, hni, rfl⟩ | ⟨ρ, hρ, rfl⟩
  · rw [List.mem_filterMap] at hp; obtain ⟨ρ', hρ', hlk'⟩ := hp
    have hρ'_act : ρ' ∈ info.sig.activeRegions := List.contains_iff_mem.mp (List.mem_filter.mp hρ').2
    have hpred : (ρ', false) ∈ dagPredsOfNode info.sig (ρ, true) := by
      dsimp only [dagPredsOfNode]; simp only [↓reduceIte, List.mem_map]; exact ⟨ρ', hρ', rfl⟩
    have hlt := hnodeRank (ρ, true) (hmem_dag_pipe ρ hni) (ρ', false) hpred (hmem_dag_main ρ' hρ'_act)
    dsimp only; rw [hrank_pipe ρ hni]; have hrm := hrank_main ρ' hρ'_act; rw [hlk'] at hrm; dsimp only [Option.getD] at hrm; omega
  · have hρ_act := hsub_act ρ hρ
    have hfrom_outl : p ∈ (outlivesChildrenFor info.sig ρ).filterMap (lookupDagAbsId? mainPairs) →
        absRank p < absRank ((lookupDagAbsId? mainPairs ρ).getD 0) := fun hp_outl => by
      rw [List.mem_filterMap] at hp_outl; obtain ⟨rs, hrs, hlk_s⟩ := hp_outl
      have hrs_act : rs ∈ info.sig.activeRegions := (outlivesChildrenFor_subset info.sig ρ rs hrs).1
      have hpred : (rs, false) ∈ dagPredsOfNode info.sig (ρ, false) := by
        dsimp only [dagPredsOfNode]; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_map]
        exact .inr ⟨rs, hrs, rfl⟩
      have hlt := hnodeRank (ρ, false) (hmem_dag_main ρ hρ_act) (rs, false) hpred (hmem_dag_main rs hrs_act)
      rw [hrank_main ρ hρ_act]; have hrm := hrank_main rs hrs_act; rw [hlk_s] at hrm; dsimp only [Option.getD] at hrm; omega
    by_cases hni : info.sig.nestedInnerRegions.contains ρ = true
    · simp only [hni, ↓reduceIte, List.mem_cons] at hp
      rcases hp with rfl | htl
      · have hni_mem := List.contains_iff_mem.mp hni
        have hpred : (ρ, true) ∈ dagPredsOfNode info.sig (ρ, false) := by
          dsimp only [dagPredsOfNode]
          simp only [Bool.false_eq_true, ↓reduceIte, hni, List.mem_append, List.mem_singleton, true_or]
        have hlt := hnodeRank (ρ, false) (hmem_dag_main ρ hρ_act) (ρ, true) hpred (hmem_dag_pipe ρ hni_mem)
        dsimp only; rw [hrank_main ρ hρ_act, hrank_pipe ρ hni_mem]; exact hlt
      · exact hfrom_outl htl
    · have hnf : info.sig.nestedInnerRegions.contains ρ = false := Bool.eq_false_iff.mpr hni
      simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hp; exact hfrom_outl hp

end BuildDagAbsList

/-! ## Section 4: Function Entry Judgment (`InitSymDag`) & Computable `mkInitSymState?` -/

section InitSymDagSection

def extractExtraBodyLocals? (krate : Crate) (aliasFuel : Nat) (fd : FunDecl) (argCount : Nat) :
    Option (List (LocalId × SymTy)) :=
  match fd.body with
  | none => some []
  | some body =>
    if body.argCount != argCount then none
    else
      let extras := body.locals.filter (fun ld => ld.index > argCount)
      let rec go : List LocalDecl → Option (List (LocalId × SymTy))
        | [] => some []
        | ld :: rest =>
          match SymTy.ofLLBCTy? krate aliasFuel ld.ty with
          | none => none
          | some ty => match go rest with
            | none => none | some rest' => some ((ld.index, ty.substRegion RegionVar.normalizeSig) :: rest')
      match go extras with | some pairs => if (pairs.map Prod.fst).Nodup then some pairs else none | none => none

mutual
  def SymTraitRef.dagWellScoped (nt nc : Nat) (regOk : RegionVar → Bool) : SymTraitRef → Bool
    | .clause cid => cid < nc | .selfId => true
    | .parentClause b _ | .itemClause b _ _ => b.dagWellScoped nt nc regOk
    | .traitImpl id rs ts cs trs =>
      rs.all regOk &&
      (ts.attach.all fun ⟨t, ht⟩ => have : sizeOf t < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_types_sizeOf_lt ht; t.dagWellScoped nt nc regOk) &&
      (trs.attach.all fun ⟨r, hr⟩ => have : sizeOf r < sizeOf (SymTraitRef.traitImpl id rs ts cs trs) := SymTraitRef.mem_traitImpl_traitRefs_sizeOf_lt hr; r.dagWellScoped nt nc regOk)
    | .builtinOrAuto tid assocTys =>
      assocTys.attach.all fun ⟨⟨_, t⟩, ht⟩ =>
        have : sizeOf t < 1 + tid + sizeOf assocTys := by
          have h := SymTraitRef.mem_builtinOrAuto_assocTys_sizeOf_lt (tid := tid) ht
          simp only [SymTraitRef.builtinOrAuto.sizeOf_spec] at h; exact h
        t.dagWellScoped nt nc regOk
  termination_by tr => sizeOf tr

  def SymTy.dagWellScoped (nt nc : Nat) (regOk : RegionVar → Bool) : SymTy → Bool
    | .scalar _ | .never => true | .typeVar vid => vid < nt
    | .tuple elems => elems.attach.all fun ⟨e, he⟩ => have := SymTy.mem_tuple_sizeOf_lt he; e.dagWellScoped nt nc regOk
    | .array elem _ | .slice elem | .box elem | .rawPtr elem _ | .pattern elem _ => elem.dagWellScoped nt nc regOk
    | .ref ρ inner _ => regOk ρ && inner.dagWellScoped nt nc regOk | .fnDef _ rs => rs.all regOk
    | .fnPtr inputs output =>
      (inputs.attach.all fun ⟨e, he⟩ => have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he; e.dagWellScoped nt nc regOk) &&
      output.dagWellScoped nt nc regOk
    | .adt id rs ts cs trs =>
      rs.all regOk &&
      (ts.attach.all fun ⟨e, he⟩ => have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he; e.dagWellScoped nt nc regOk) &&
      (trs.attach.all fun ⟨r, hr⟩ => have : sizeOf r < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_traitRefs_sizeOf_lt hr; r.dagWellScoped nt nc regOk)
    | .traitType tr _ => tr.dagWellScoped nt nc regOk
  termination_by t => sizeOf t
end

def SymFunSig.dagWellScopedFor (fd : FunDecl) (sig : SymFunSig) (extraLocalTys : List SymTy := []) : Bool :=
  let nt := fd.generics.numTypes; let nc := fd.generics.numTraitClauses; let nr := fd.generics.numRegions
  let sigRegOk : RegionVar → Bool
    | .erased => true | .free rid => rid < nr && sig.activeRegions.contains (.free rid) | .bound _ _ | .body _ => false
  let localRegOk : RegionVar → Bool
    | .erased | .body _ => true | .free rid => rid < nr | .bound _ _ => false
  sig.activeRegions.all (fun | .free rid => rid < nr | _ => false) &&
  sig.inputs.all (SymTy.dagWellScoped nt nc sigRegOk) && sig.output.dagWellScoped nt nc sigRegOk &&
  extraLocalTys.all (SymTy.dagWellScoped nt nc localRegOk)

def mkInitSymState (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (paramVals : List SymVal) (extraLocals : List (LocalId × SymTy)) (staticLoans : List (LLBC.Loan × SymTy))
    (pipeEntries mainEntries : RegionVar → List AbsProjEntry) : SymState :=
  let locs0 := (∅ : Std.ExtTreeMap LocalId LocalSlot compare).insert 0 (.live (.bot info.sig.output))
  let locs1 := (paramVals.zipIdx 1).foldl (fun m (v, i) => m.insert i (.live v)) locs0
  let locs2 := extraLocals.foldl (fun m (i, ty) => m.insert i (.dead ty)) locs1
  let stats := staticLoans.foldl (fun m (ℓ, ty) => m.insert ℓ ty) (∅ : Std.ExtTreeMap LLBC.Loan SymTy compare)
  { locals := locs2, anons := ∅, staticLoans := stats
    abs := buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries false }

inductive InitSymDag (krate : Crate) (fd : FunDecl) (aliasFuel : Nat := 64) :
    InferredSigSlots → List (RegionVar × AbsId) → List (RegionVar × AbsId) →
    (RegionVar → List AbsProjEntry) → (RegionVar → List AbsProjEntry) → List SymVal → SymState → Prop where
  | mk {info : InferredSigSlots} {mainPairs pipePairs : List (RegionVar × AbsId)}
      {A_ext P_ext A_out P_out : RegionVar → List AbsProjEntry} {paramVals : List SymVal}
      {extraLocals : List (LocalId × SymTy)} {staticLoans : List (LLBC.Loan × SymTy)}
      (hsig : inferSigSlots? krate aliasFuel fd = some info) (hdag : info.isDag = true)
      (hmain_keys : mainPairs.map Prod.fst = info.outlivesDagOrder)
      (hpipe_keys : pipePairs.map Prod.fst = info.sig.nestedInnerRegions)
      (hall_ids_nd : (mainPairs.map Prod.snd ++ pipePairs.map Prod.snd).Nodup)
      (hext : InitExternDagList SymState.empty info.sig.inputs A_ext P_ext)
      (hparams : ProjOutputDagList SymState.empty info.sig.inputs paramVals A_out P_out staticLoans)
      (hdisjLoan : ∀ ℓ, (AbsMapDag.containsLoan A_ext ℓ ∨ AbsMapDag.containsLoan P_ext ℓ) →
        (paramVals.any (fun v => v.containsLoan ℓ)) = false ∧
          ¬ AbsMapDag.containsLoan A_out ℓ ∧ ¬ AbsMapDag.containsLoan P_out ℓ ∧ ℓ ∉ staticLoans.map Prod.fst)
      (hdisjSym : ∀ σ, (AbsMapDag.containsSym A_ext σ ∨ AbsMapDag.containsSym P_ext σ) →
        (paramVals.any (fun v => v.containsSym σ)) = false ∧
          ¬ AbsMapDag.containsSym A_out σ ∧ ¬ AbsMapDag.containsSym P_out σ)
      (hextra : extractExtraBodyLocals? krate aliasFuel fd info.sig.inputs.length = some extraLocals)
      (hscope : info.sig.dagWellScopedFor fd (extraLocals.map Prod.snd) = true)
      (hstatic_nd : (staticLoans.map Prod.fst).Nodup) :
      InitSymDag krate fd aliasFuel info mainPairs pipePairs A_ext P_ext paramVals
        (mkInitSymState info mainPairs pipePairs paramVals extraLocals staticLoans
          (fun ρ => P_ext ρ ++ P_out ρ) (fun ρ => A_ext ρ ++ A_out ρ))

structure InitSymResult where
  info : InferredSigSlots
  mainAbsIds : List (RegionVar × AbsId)
  pipeAbsIds : List (RegionVar × AbsId)
  paramVals : List SymVal
  extEntries : RegionVar → List AbsProjEntry
  extEntriesPipe : RegionVar → List AbsProjEntry
  state : SymState

structure InitGenState where
  nextSym : SymId := 1
  nextLoan : LLBC.Loan := 1
  deriving DecidableEq, Repr, Inhabited

structure InitGenRange (st₀ st₁ : InitGenState) (vs : List SymVal)
    (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy)) : Prop where
  symMono : st₀.nextSym ≤ st₁.nextSym
  loanMono : st₀.nextLoan ≤ st₁.nextLoan
  symBound : ∀ σ, (vs.any (·.containsSym σ) = true ∨ AbsMapDag.containsSym A σ ∨ AbsMapDag.containsSym P σ) →
    st₀.nextSym ≤ σ ∧ σ < st₁.nextSym
  loanBound : ∀ ℓ, (vs.any (·.containsLoan ℓ) = true ∨
      AbsMapDag.containsLoan A ℓ ∨ AbsMapDag.containsLoan P ℓ ∨ ℓ ∈ S.map Prod.fst) →
    st₀.nextLoan ≤ ℓ ∧ ℓ < st₁.nextLoan
  staticNodup : (S.map Prod.fst).Nodup

private theorem empty_symFresh (σ : SymId) : SymState.empty.SymFresh σ := by
  rintro (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | ⟨_, hA, _⟩); simp at hx; simp at hu; cases hA

private theorem empty_loanFresh (ℓ : LLBC.Loan) : SymState.empty.LoanFresh ℓ := by
  rintro (⟨_, _, hx, _⟩ | ⟨_, _, hu, _⟩ | hstat | ⟨_, hA, _⟩); simp at hx; simp at hu; simp at hstat; cases hA

private theorem mem_if_singleton {α : Type _} {c : Bool} {x y : α} (h : y ∈ (if c then [x] else [])) : y = x := by
  split at h
  · simp only [List.mem_singleton] at h; exact h
  · cases h

private theorem InitGenRange.nil (st : InitGenState) : InitGenRange st st [] (fun _ => []) (fun _ => []) [] where
  symMono := Nat.le_refl _; loanMono := Nat.le_refl _
  symBound _ h := by rcases h with h | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩; simp at h; cases hm; cases hm
  loanBound _ h := by rcases h with h | ⟨_, _, hm, _⟩ | ⟨_, _, hm, _⟩ | hm; simp at h; cases hm; cases hm; cases hm
  staticNodup := .nil

private theorem InitGenRange.sym1 {st : InitGenState} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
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

private theorem InitGenRange.loan1 {st : InitGenState} {vs : List SymVal}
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

private theorem InitGenRange.symLoan1 {st : InitGenState} {vs : List SymVal}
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

private theorem InitGenRange.weaken {st₀ st₁ st₀' st₁' : InitGenState} {vs : List SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (h : InitGenRange st₀ st₁ vs A P S) (hs0 : st₀'.nextSym ≤ st₀.nextSym) (hl0 : st₀'.nextLoan ≤ st₀.nextLoan)
    (hs1 : st₁.nextSym ≤ st₁'.nextSym) (hl1 : st₁.nextLoan ≤ st₁'.nextLoan) : InitGenRange st₀' st₁' vs A P S where
  symMono := Nat.le_trans hs0 (Nat.le_trans h.symMono hs1)
  loanMono := Nat.le_trans hl0 (Nat.le_trans h.loanMono hl1)
  symBound σ hσ := let ⟨a, b⟩ := h.symBound σ hσ; ⟨Nat.le_trans hs0 a, Nat.lt_of_lt_of_le b hs1⟩
  loanBound ℓ hℓ := let ⟨a, b⟩ := h.loanBound ℓ hℓ; ⟨Nat.le_trans hl0 a, Nat.lt_of_lt_of_le b hl1⟩
  staticNodup := h.staticNodup

private theorem InitGenRange.disj_of_seq {st₀ st₁ st₂ : InitGenState} {vs₀ vs₁ : List SymVal}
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

private theorem InitGenRange.append {st₀ st₁ st₂ : InitGenState} {vs₁ vs₂ : List SymVal}
    {A₁ P₁ A₂ P₂ : RegionVar → List AbsProjEntry} {S₁ S₂ : List (LLBC.Loan × SymTy)}
    (h₁ : InitGenRange st₀ st₁ vs₁ A₁ P₁ S₁) (h₂ : InitGenRange st₁ st₂ vs₂ A₂ P₂ S₂) :
    InitGenRange st₀ st₂ (vs₁ ++ vs₂) (fun ρ => A₁ ρ ++ A₂ ρ) (fun ρ => P₁ ρ ++ P₂ ρ) (S₁ ++ S₂) := by
  have w₁ := h₁.weaken (Nat.le_refl _) (Nat.le_refl _) h₂.symMono h₂.loanMono
  have w₂ := h₂.weaken h₁.symMono h₁.loanMono (Nat.le_refl _) (Nat.le_refl _)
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

private theorem InitGenRange.wrapBox {st₀ st₁ : InitGenState} {v : SymVal}
    {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
    (h : InitGenRange st₀ st₁ [v] A P S) : InitGenRange st₀ st₁ [.box v] A P S where
  symMono := h.symMono; loanMono := h.loanMono
  symBound σ hσ := by rcases hσ with hs | hA | hP; exact h.symBound σ (Or.inl (by simpa [SymVal.containsSym] using hs)); exact h.symBound σ (Or.inr (Or.inl hA)); exact h.symBound σ (Or.inr (Or.inr hP))
  loanBound ℓ hℓ := by rcases hℓ with hl | hA | hP | hS; exact h.loanBound ℓ (Or.inl (by simpa [SymVal.containsLoan] using hl)); exact h.loanBound ℓ (Or.inr (Or.inl hA)); exact h.loanBound ℓ (Or.inr (Or.inr (Or.inl hP))); exact h.loanBound ℓ (Or.inr (Or.inr (Or.inr hS)))
  staticNodup := h.staticNodup

private theorem InitGenRange.wrapTuple {st₀ st₁ : InitGenState} {vs : List SymVal}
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

private theorem InitGenRange.wrapSharedUnfoldProj {st st₂ : InitGenState} {ρ : RegionVar} {inner : SymTy}
    {v_in : SymVal} {A_in P_in : RegionVar → List AbsProjEntry} {S_in : List (LLBC.Loan × SymTy)}
    (hr : InitGenRange { st with nextLoan := st.nextLoan + 1 } st₂ [v_in] A_in P_in S_in) :
    InitGenRange st st₂ [.borrowShr st.nextLoan inner]
      (fun ρ' => (if ρ' == ρ then [.loanShr st.nextLoan v_in] else []) ++ A_in ρ') P_in S_in where
  symMono := hr.symMono; loanMono := Nat.le_trans (Nat.le_succ _) hr.loanMono
  symBound σ hσ := by
    rcases hσ with hs | ⟨ρ₀, e, he, hcs⟩ | hP
    · simp [SymVal.containsSym] at hs
    · rcases List.mem_append.mp he with he1 | he2
      · obtain rfl := mem_if_singleton he1; exact hr.symBound σ (Or.inl (by simpa [AbsProjEntry.containsSym] using hcs))
      · exact hr.symBound σ (Or.inr (Or.inl ⟨ρ₀, e, he2, hcs⟩))
    · exact hr.symBound σ (Or.inr (Or.inr hP))
  loanBound ℓ hℓ := by
    rcases hℓ with hl | ⟨ρ₀, e, he, hcl⟩ | hP | hS
    · simp only [List.any_cons, List.any_nil, Bool.or_false, SymVal.containsLoan, beq_iff_eq] at hl
      subst hl; exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr.loanMono⟩
    · rcases List.mem_append.mp he with he1 | he2
      · obtain rfl := mem_if_singleton he1; simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcl
        rcases hcl with rfl | hcl
        · exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr.loanMono⟩
        · have hb1 := hr.loanBound ℓ (Or.inl (by simp [hcl])); exact ⟨Nat.le_trans (Nat.le_succ _) hb1.1, hb1.2⟩
      · have hb1 := hr.loanBound ℓ (Or.inr (Or.inl ⟨ρ₀, e, he2, hcl⟩)); exact ⟨Nat.le_trans (Nat.le_succ _) hb1.1, hb1.2⟩
    · have hb1 := hr.loanBound ℓ (Or.inr (Or.inr (Or.inl hP))); exact ⟨Nat.le_trans (Nat.le_succ _) hb1.1, hb1.2⟩
    · have hb1 := hr.loanBound ℓ (Or.inr (Or.inr (Or.inr hS))); exact ⟨Nat.le_trans (Nat.le_succ _) hb1.1, hb1.2⟩
  staticNodup := hr.staticNodup

private theorem InitGenRange.wrapSharedUnfoldExt {st st₂ : InitGenState} {ρ : RegionVar} {inner : SymTy}
    {A_in P_in : RegionVar → List AbsProjEntry}
    (hr : InitGenRange { st with nextLoan := st.nextLoan + 1 } st₂ [] A_in P_in []) :
    InitGenRange st st₂ [] (fun ρ' => (if ρ' == ρ then [.borrowShr st.nextLoan inner] else []) ++ A_in ρ') P_in [] where
  symMono := hr.symMono; loanMono := Nat.le_trans (Nat.le_succ _) hr.loanMono
  symBound σ hσ := by
    rcases hσ with hs | ⟨ρ₀, e, he, hcs⟩ | hP
    · simp at hs
    · rcases List.mem_append.mp he with he1 | he2
      · obtain rfl := mem_if_singleton he1; simp [AbsProjEntry.containsSym] at hcs
      · exact hr.symBound σ (Or.inr (Or.inl ⟨ρ₀, e, he2, hcs⟩))
    · exact hr.symBound σ (Or.inr (Or.inr hP))
  loanBound ℓ hℓ := by
    rcases hℓ with hl | ⟨ρ₀, e, he, hcl⟩ | hP | hm
    · simp at hl
    · rcases List.mem_append.mp he with he1 | he2
      · obtain rfl := mem_if_singleton he1; simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; subst hcl
        exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr.loanMono⟩
      · have hb1 := hr.loanBound ℓ (Or.inr (Or.inl ⟨ρ₀, e, he2, hcl⟩)); exact ⟨Nat.le_trans (Nat.le_succ _) hb1.1, hb1.2⟩
    · have hb1 := hr.loanBound ℓ (Or.inr (Or.inr (Or.inl hP))); exact ⟨Nat.le_trans (Nat.le_succ _) hb1.1, hb1.2⟩
    · cases hm
  staticNodup := .nil

mutual
  def projOutputDagBuild? (τ : SymTy) (st : InitGenState) :
      Option (SymVal × (RegionVar → List AbsProjEntry) × (RegionVar → List AbsProjEntry) ×
        List (LLBC.Loan × SymTy) × InitGenState) :=
    if !τ.hasBorrows then
      let σ := st.nextSym; some (.sym σ τ, (fun _ => []), (fun _ => []), [], { st with nextSym := σ + 1 })
    else
      match τ with
      | .tuple elems => (projOutputDagListBuild? elems st).map fun (vs, A, P, S, st') => (.tuple vs, A, P, S, st')
      | .box inner => (projOutputDagBuild? inner st).map fun (v, A, P, S, st') => (.box v, A, P, S, st')
      | .pattern base _ => projOutputDagBuild? base st
      | .ref ρ inner kind =>
        match kind with
        | .Shared =>
          if ρ == .erased then
            if !inner.hasBorrows then
              let ℓ := st.nextLoan
              some (.borrowShr ℓ inner, (fun _ => []), (fun _ => []), [(ℓ, inner)], { st with nextLoan := ℓ + 1 })
            else none
          else if inner.hasBorrows && inner.canUnfoldShared then
            let ℓ := st.nextLoan
            (projOutputDagBuild? inner { st with nextLoan := ℓ + 1 }).map fun (v_in, A_in, P_in, S_in, st₂) =>
              (.borrowShr ℓ inner, (fun ρ' => (if ρ' == ρ then [.loanShr ℓ v_in] else []) ++ A_in ρ'), P_in, S_in, st₂)
          else if !inner.hasBorrows then
            let σ := st.nextSym; let ℓ := st.nextLoan
            some (.borrowShr ℓ inner, (fun ρ' => if ρ' == ρ then [.loanShr ℓ (.sym σ inner)] else []),
              (fun _ => []), [], { nextSym := σ + 1, nextLoan := ℓ + 1 })
          else none
        | .Mut =>
          if ρ == .erased then none
          else if !inner.hasBorrows then
            let ℓ := st.nextLoan; let σ := st.nextSym
            some (.borrowMut ℓ (.sym σ inner), (fun ρ' => if ρ' == ρ then [.loanMut ℓ inner] else []),
              (fun _ => []), [], { nextSym := σ + 1, nextLoan := ℓ + 1 })
          else if inner.nestedMutShapeOk && !inner.containsRegion ρ && inner.dagNoSelfNestedMut && inner.noRefInRef then
            let ℓ := st.nextLoan; let σ := st.nextSym
            some (.borrowMut ℓ (.symB σ inner),
              (fun ρ' => (if ρ' == ρ then [.loanMut ℓ inner] else []) ++
                (if ρ' != .erased && inner.containsRegion ρ' then [.projLoans σ inner [ρ']] else [])),
              (fun _ => []), [], { nextSym := σ + 1, nextLoan := ℓ + 1 })
          else none
      | .adt _ _ _ _ _ | .traitType _ _ =>
        if τ.flatMut && τ.noRefInRef then
          let σ := st.nextSym
          some (.symB σ τ, (fun ρ => if ρ != .erased && τ.containsRegion ρ then [.projLoans σ τ [ρ]] else []),
            (fun _ => []), [], { st with nextSym := σ + 1 })
        else none
      | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never | .array _ _ | .slice _ => none
  termination_by sizeOf τ
  decreasing_by all_goals simp_wf; all_goals try omega

  def projOutputDagListBuild? (τs : List SymTy) (st : InitGenState) :
      Option (List SymVal × (RegionVar → List AbsProjEntry) × (RegionVar → List AbsProjEntry) ×
        List (LLBC.Loan × SymTy) × InitGenState) :=
    match τs with
    | [] => some ([], (fun _ => []), (fun _ => []), [], st)
    | t :: ts => match projOutputDagBuild? t st with
      | none => none
      | some (v, Ah, Ph, Sh, st₁) => match projOutputDagListBuild? ts st₁ with
        | none => none | some (vs, At, Pt, St, st₂) => some (v :: vs, (fun ρ => Ah ρ ++ At ρ), (fun ρ => Ph ρ ++ Pt ρ), Sh ++ St, st₂)
  termination_by sizeOf τs
end

mutual
  def initExternDagBuild? (τ : SymTy) (st : InitGenState) :
      Option ((RegionVar → List AbsProjEntry) × (RegionVar → List AbsProjEntry) × InitGenState) :=
    if !τ.hasBorrows then some ((fun _ => []), (fun _ => []), st)
    else
      match τ with
      | .tuple elems => initExternDagListBuild? elems st
      | .box inner => initExternDagBuild? inner st
      | .pattern base _ => initExternDagBuild? base st
      | .ref ρ inner kind =>
        match kind with
        | .Shared =>
          if ρ == .erased then if !inner.hasBorrows then some ((fun _ => []), (fun _ => []), st) else none
          else if inner.hasBorrows && inner.canUnfoldShared then
            let ℓ := st.nextLoan
            (initExternDagBuild? inner { st with nextLoan := ℓ + 1 }).map fun (A_in, P_in, st₂) =>
              ((fun ρ' => (if ρ' == ρ then [.borrowShr ℓ inner] else []) ++ A_in ρ'), P_in, st₂)
          else if !inner.hasBorrows then
            let ℓ := st.nextLoan
            some ((fun ρ' => if ρ' == ρ then [.borrowShr ℓ inner] else []), (fun _ => []), { st with nextLoan := ℓ + 1 })
          else none
        | .Mut =>
          if ρ == .erased then none
          else if !inner.hasBorrows then
            let ℓ := st.nextLoan
            some ((fun ρ' => if ρ' == ρ then [.borrowMut ℓ (.ignored inner)] else []), (fun _ => []), { st with nextLoan := ℓ + 1 })
          else if inner.nestedMutShapeOk && !inner.containsRegion ρ && inner.dagNoSelfNestedMut && inner.noRefInRef then
            let ℓ := st.nextLoan; let σ := st.nextSym
            some ((fun ρ' => (if ρ' == ρ then [.borrowMut ℓ (.ignored inner)] else []) ++
                (if ρ' != .erased && inner.containsRegion ρ' then [.projBorrows σ inner [ρ']] else [])),
              (fun ρ' => if ρ' != .erased && inner.containsRegion ρ' then [.symProj σ inner [ρ'] true] else []),
              { nextSym := σ + 1, nextLoan := ℓ + 1 })
          else none
      | .adt _ _ _ _ _ | .traitType _ _ =>
        if τ.flatMut && τ.noRefInRef then
          let σ := st.nextSym
          some ((fun ρ => if ρ != .erased && τ.containsRegion ρ then [.projBorrows σ τ [ρ]] else []),
            (fun _ => []), { st with nextSym := σ + 1 })
        else none
      | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never | .array _ _ | .slice _ => none
  termination_by sizeOf τ
  decreasing_by all_goals simp_wf; all_goals try omega

  def initExternDagListBuild? (τs : List SymTy) (st : InitGenState) :
      Option ((RegionVar → List AbsProjEntry) × (RegionVar → List AbsProjEntry) × InitGenState) :=
    match τs with
    | [] => some ((fun _ => []), (fun _ => []), st)
    | t :: ts => match initExternDagBuild? t st with
      | none => none
      | some (Ah, Ph, st₁) => match initExternDagListBuild? ts st₁ with
        | none => none | some (At, Pt, st₂) => some ((fun ρ => Ah ρ ++ At ρ), (fun ρ => Ph ρ ++ Pt ρ), st₂)
  termination_by sizeOf τs
end

mutual
  private theorem projOutputDagBuild?_sound_core (τ : SymTy) (st st' : InitGenState) (v : SymVal)
      (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
      (h : projOutputDagBuild? τ st = some (v, A, P, S, st')) :
      ProjOutputDag SymState.empty τ v A P S ∧ InitGenRange st st' [v] A P S := by
    rw [projOutputDagBuild?.eq_def] at h
    cases hnb : τ.hasBorrows
    · simp only [hnb, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨.symbolic hnb (empty_symFresh _), InitGenRange.sym1
        (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
        (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
        (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsLoan] at hcl)
        (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)⟩
    · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases τ with
      | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never => simp [SymTy.hasBorrows] at hnb
      | array _ _ | slice _ => simp at h
      | tuple elems =>
        simp only [Option.map_eq_some_iff, Prod.exists] at h
        rcases h with ⟨vs, A', P', S', st₁, hb, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hp, hr⟩ := projOutputDagListBuild?_sound_core elems st st' vs A P S hb; exact ⟨.tuple hp, hr.wrapTuple⟩
      | box inner =>
        have hbi : inner.hasBorrows = true := by simpa [SymTy.hasBorrows] using hnb
        simp only [Option.map_eq_some_iff, Prod.exists] at h
        rcases h with ⟨vi, A', P', S', st₁, hb, rfl, rfl, rfl, rfl, rfl⟩
        obtain ⟨hp, hr⟩ := projOutputDagBuild?_sound_core inner st st' vi A P S hb; exact ⟨.box hbi hp, hr.wrapBox⟩
      | pattern base _ =>
        have hbi : base.hasBorrows = true := by simpa [SymTy.hasBorrows] using hnb
        obtain ⟨hp, hr⟩ := projOutputDagBuild?_sound_core base st st' v A P S h; exact ⟨.pattern hbi hp, hr⟩
      | ref ρ inner kind =>
        cases kind with
        | Shared =>
          dsimp only at h
          cases her : (ρ == .erased) <;> simp only [her, ↓reduceIte, Bool.false_eq_true] at h
          · have hne : ρ ≠ .erased := fun he => by subst he; simp at her
            cases hunf : (inner.hasBorrows && inner.canUnfoldShared) <;> simp only [hunf, Bool.false_eq_true, ↓reduceIte] at h
            · cases hnbi : inner.hasBorrows <;> simp only [hnbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                refine ⟨.shared hne hnbi (empty_symFresh _) (empty_loanFresh _), InitGenRange.symLoan1
                  (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsSym] at hcs)
                  (fun _ _ he _ hcs => by
                    obtain rfl := mem_if_singleton he; simp only [AbsProjEntry.containsSym, SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
                  (fun _ _ hm => by cases hm)
                  (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsLoan, beq_iff_eq] at hcl; exact hcl)
                  (fun _ _ he _ hcl => by
                    obtain rfl := mem_if_singleton he; simp only [AbsProjEntry.containsLoan, Bool.or_eq_true, beq_iff_eq] at hcl
                    rcases hcl with rfl | hcl
                    · rfl
                    · simp [SymVal.containsLoan] at hcl)
                  (fun _ _ hm => by cases hm)⟩
              · cases h
            · simp only [Bool.and_eq_true] at hunf
              simp only [Option.map_eq_some_iff, Prod.exists] at h
              rcases h with ⟨vi, A_in, P_in, S_in, st₂, hb, rfl, rfl, rfl, rfl, rfl⟩
              obtain ⟨hp, hr⟩ := projOutputDagBuild?_sound_core inner { st with nextLoan := st.nextLoan + 1 } st' vi A_in P S hb
              have hdisjℓ : vi.containsLoan st.nextLoan = false ∧ ¬ AbsMapDag.containsLoan A_in st.nextLoan ∧
                  ¬ AbsMapDag.containsLoan P st.nextLoan ∧ st.nextLoan ∉ S.map Prod.fst :=
                ⟨by cases hv : vi.containsLoan st.nextLoan; rfl; exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                      (hr.loanBound st.nextLoan (Or.inl (by simp [hv]))).1) (Nat.lt_irrefl _),
                 fun hm => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hr.loanBound st.nextLoan (Or.inr (Or.inl hm))).1) (Nat.lt_irrefl _),
                 fun hm => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hr.loanBound st.nextLoan (Or.inr (Or.inr (Or.inl hm)))).1) (Nat.lt_irrefl _),
                 fun hm => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hr.loanBound st.nextLoan (Or.inr (Or.inr (Or.inr hm)))).1) (Nat.lt_irrefl _)⟩
              exact ⟨.sharedUnfold hne hunf.1 hunf.2 (empty_loanFresh _) hp hdisjℓ, hr.wrapSharedUnfoldProj⟩
          · have heq : ρ = .erased := beq_iff_eq.mp her; subst heq
            cases hnbi : inner.hasBorrows <;> simp only [hnbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              refine ⟨.sharedStatic hnbi (empty_loanFresh _), InitGenRange.loan1
                (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsSym] at hcs)
                (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
                (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsLoan, beq_iff_eq] at hcl; exact hcl)
                (fun _ _ hm => by cases hm) (fun _ _ hm => by cases hm)
                (fun _ hm => by simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm; exact hm) (by simp)⟩
            · cases h
        | Mut =>
          dsimp only at h
          cases hne_b : (ρ == .erased) <;> simp only [hne_b, ↓reduceIte, Bool.false_eq_true] at h
          · have hne : ρ ≠ .erased := fun he => by subst he; simp at hne_b
            cases hbi : inner.hasBorrows <;> simp only [hbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
              refine ⟨.«mut» hne hbi (empty_symFresh _) (empty_loanFresh _), InitGenRange.symLoan1
                (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
                (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton he; simp [AbsProjEntry.containsSym] at hcs)
                (fun _ _ hm => by cases hm)
                (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; exact hcl)
                (fun _ _ he _ hcl => by obtain rfl := mem_if_singleton he; simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; exact hcl)
                (fun _ _ hm => by cases hm)⟩
            · cases hcond : (inner.nestedMutShapeOk && !inner.containsRegion ρ && inner.dagNoSelfNestedMut && inner.noRefInRef) <;> simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
              · cases h
              · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
                refine ⟨.refMutNested hne hbi hcond.1.1.1 hcond.1.1.2 hcond.1.2 (empty_loanFresh _) (empty_symFresh _) hcond.2, InitGenRange.symLoan1
                  (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
                  (fun _ _ he _ hcs => by
                    rcases List.mem_append.mp he with he1 | he2
                    · obtain rfl := mem_if_singleton he1; simp [AbsProjEntry.containsSym] at hcs
                    · obtain rfl := mem_if_singleton he2; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
                  (fun _ _ hm => by cases hm)
                  (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; exact hcl)
                  (fun _ _ he _ hcl => by
                    rcases List.mem_append.mp he with he1 | he2
                    · obtain rfl := mem_if_singleton he1; simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; exact hcl
                    · obtain rfl := mem_if_singleton he2; simp [AbsProjEntry.containsLoan] at hcl)
                  (fun _ _ hm => by cases hm)⟩
          · cases h
      | adt id rs ts cs trs =>
        dsimp only at h
        cases hc : ((SymTy.adt id rs ts cs trs).flatMut && (SymTy.adt id rs ts cs trs).noRefInRef) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [Bool.and_eq_true] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨.symProj hnb hc.1 (empty_symFresh _) rfl hc.2, InitGenRange.sym1
            (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
            (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton he; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
            (fun _ _ hm => by cases hm)
            (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsLoan] at hcl)
            (fun _ _ he _ hcl => by obtain rfl := mem_if_singleton he; simp [AbsProjEntry.containsLoan] at hcl)
            (fun _ _ hm => by cases hm)⟩
      | traitType tr aid =>
        dsimp only at h
        cases hc : ((SymTy.traitType tr aid).flatMut && (SymTy.traitType tr aid).noRefInRef) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [Bool.and_eq_true] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          refine ⟨.symProj hnb hc.1 (empty_symFresh _) rfl hc.2, InitGenRange.sym1
            (fun _ hv _ hcs => by simp only [List.mem_singleton] at hv; subst hv; simp only [SymVal.containsSym, beq_iff_eq] at hcs; exact hcs)
            (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton he; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
            (fun _ _ hm => by cases hm)
            (fun _ hv _ hcl => by simp only [List.mem_singleton] at hv; subst hv; simp [SymVal.containsLoan] at hcl)
            (fun _ _ he _ hcl => by obtain rfl := mem_if_singleton he; simp [AbsProjEntry.containsLoan] at hcl)
            (fun _ _ hm => by cases hm)⟩
  termination_by sizeOf τ

  private theorem projOutputDagListBuild?_sound_core (τs : List SymTy) (st st' : InitGenState)
      (vs : List SymVal) (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
      (h : projOutputDagListBuild? τs st = some (vs, A, P, S, st')) :
      ProjOutputDagList SymState.empty τs vs A P S ∧ InitGenRange st st' vs A P S := by
    rw [projOutputDagListBuild?.eq_def] at h
    cases τs with
    | nil => simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact ⟨.nil, InitGenRange.nil _⟩
    | cons t ts =>
      cases hb1 : projOutputDagBuild? t st with
      | none => simp [hb1] at h
      | some res1 =>
        rcases res1 with ⟨v, Ah, Ph, Sh, st₁⟩; simp only [hb1] at h
        cases hb2 : projOutputDagListBuild? ts st₁ with
        | none => simp [hb2] at h
        | some res2 =>
          rcases res2 with ⟨vs', At, Pt, St, st₂⟩
          simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          obtain ⟨hp1, hr1⟩ := projOutputDagBuild?_sound_core t st st₁ v Ah Ph Sh hb1
          obtain ⟨hp2, hr2⟩ := projOutputDagListBuild?_sound_core ts st₁ st₂ vs' At Pt St hb2
          have hdisj := InitGenRange.disj_of_seq hr1 hr2
          refine ⟨.cons hp1 hp2 ⟨fun σ hσ => hdisj.1 σ (by rcases hσ with h1 | h1 | h1 <;> simp [h1]),
            fun ℓ hℓ => let d := hdisj.2 ℓ (by rcases hℓ with h1 | h1 | h1 <;> simp [h1]); ⟨d.1, d.2.1, d.2.2.1⟩⟩
            (fun p hp => (hdisj.2 p.1 (Or.inr (Or.inr (Or.inr (List.mem_map_of_mem hp))))).2.2.2), ?_⟩
          simpa [List.singleton_append] using InitGenRange.append hr1 hr2
  termination_by sizeOf τs
end

mutual
  private theorem initExternDagBuild?_sound_core (τ : SymTy) (st st' : InitGenState)
      (A P : RegionVar → List AbsProjEntry) (h : initExternDagBuild? τ st = some (A, P, st')) :
      InitExternDag SymState.empty τ A P ∧ InitGenRange st st' [] A P [] := by
    rw [initExternDagBuild?.eq_def] at h
    cases hnb : τ.hasBorrows
    · simp only [hnb, Bool.not_false, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨.symbolic hnb, InitGenRange.nil _⟩
    · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases τ with
      | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never => simp [SymTy.hasBorrows] at hnb
      | array _ _ | slice _ => simp at h
      | tuple elems => obtain ⟨hp, hr⟩ := initExternDagListBuild?_sound_core elems st st' A P h; exact ⟨.tuple hp, hr⟩
      | box inner =>
        have hbi : inner.hasBorrows = true := by simpa [SymTy.hasBorrows] using hnb
        obtain ⟨hp, hr⟩ := initExternDagBuild?_sound_core inner st st' A P h; exact ⟨.box hbi hp, hr⟩
      | pattern base _ =>
        have hbi : base.hasBorrows = true := by simpa [SymTy.hasBorrows] using hnb
        obtain ⟨hp, hr⟩ := initExternDagBuild?_sound_core base st st' A P h; exact ⟨.pattern hbi hp, hr⟩
      | ref ρ inner kind =>
        cases kind with
        | Shared =>
          dsimp only at h
          cases her : (ρ == .erased) <;> simp only [her, ↓reduceIte, Bool.false_eq_true] at h
          · have hne : ρ ≠ .erased := fun he => by subst he; simp at her
            cases hunf : (inner.hasBorrows && inner.canUnfoldShared) <;> simp only [hunf, Bool.false_eq_true, ↓reduceIte] at h
            · cases hbi : inner.hasBorrows <;> simp only [hbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                refine ⟨.shared hne hbi (empty_loanFresh _), InitGenRange.loan1 (fun _ h _ => by cases h)
                  (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton he; simp [AbsProjEntry.containsSym] at hcs)
                  (fun _ _ hm => by cases hm) (fun _ h _ => by cases h)
                  (fun _ _ he _ hcl => by obtain rfl := mem_if_singleton he; simp only [AbsProjEntry.containsLoan, beq_iff_eq] at hcl; exact hcl)
                  (fun _ _ hm => by cases hm) (fun _ h => by cases h) .nil⟩
              · cases h
            · simp only [Bool.and_eq_true] at hunf
              simp only [Option.map_eq_some_iff, Prod.exists] at h
              rcases h with ⟨A_in, P_in, st₂, hb, rfl, rfl, rfl⟩
              obtain ⟨hp, hr⟩ := initExternDagBuild?_sound_core inner { st with nextLoan := st.nextLoan + 1 } st' A_in P hb
              have hdisjℓ : ¬ AbsMapDag.containsLoan A_in st.nextLoan ∧ ¬ AbsMapDag.containsLoan P st.nextLoan :=
                ⟨fun hm => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hr.loanBound st.nextLoan (Or.inr (Or.inl hm))).1) (Nat.lt_irrefl _),
                 fun hm => absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hr.loanBound st.nextLoan (Or.inr (Or.inr (Or.inl hm)))).1) (Nat.lt_irrefl _)⟩
              exact ⟨.sharedUnfold hne hunf.1 hunf.2 (empty_loanFresh _) hp hdisjℓ, hr.wrapSharedUnfoldExt⟩
          · have heq : ρ = .erased := beq_iff_eq.mp her; subst heq
            cases hnbi : inner.hasBorrows <;> simp only [hnbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨.sharedStatic hnbi, InitGenRange.nil _⟩
            · cases h
        | Mut =>
          dsimp only at h
          cases hne_b : (ρ == .erased) <;> simp only [hne_b, ↓reduceIte, Bool.false_eq_true] at h
          · have hne : ρ ≠ .erased := fun he => by subst he; simp at hne_b
            cases hbi : inner.hasBorrows <;> simp only [hbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
              refine ⟨.«mut» hne hbi (empty_loanFresh _), InitGenRange.loan1 (fun _ h _ => by cases h)
                (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton he; simp [AbsProjEntry.containsSym, SymVal.containsSym] at hcs)
                (fun _ _ hm => by cases hm) (fun _ h _ => by cases h)
                (fun _ _ he _ hcl => by
                  obtain rfl := mem_if_singleton he
                  simp only [AbsProjEntry.containsLoan, SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; exact hcl)
                (fun _ _ hm => by cases hm) (fun _ h => by cases h) .nil⟩
            · cases hcond : (inner.nestedMutShapeOk && !inner.containsRegion ρ && inner.dagNoSelfNestedMut && inner.noRefInRef) <;>
                simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
              · cases h
              · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                refine ⟨.refMutNested hne hbi hcond.1.1.1 hcond.1.1.2 hcond.1.2 (empty_loanFresh _) (empty_symFresh _) hcond.2,
                  InitGenRange.symLoan1 (fun _ h _ => by cases h)
                    (fun _ _ he _ hcs => by
                      rcases List.mem_append.mp he with he1 | he2
                      · obtain rfl := mem_if_singleton he1; simp [AbsProjEntry.containsSym, SymVal.containsSym] at hcs
                      · obtain rfl := mem_if_singleton he2; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
                    (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton he; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
                    (fun _ h _ => by cases h)
                    (fun _ _ he _ hcl => by
                      rcases List.mem_append.mp he with he1 | he2
                      · obtain rfl := mem_if_singleton he1
                        simp only [AbsProjEntry.containsLoan, SymVal.containsLoan, Bool.or_false, beq_iff_eq] at hcl; exact hcl
                      · obtain rfl := mem_if_singleton he2; simp [AbsProjEntry.containsLoan] at hcl)
                    (fun _ _ he _ hcl => by obtain rfl := mem_if_singleton he; simp [AbsProjEntry.containsLoan] at hcl)⟩
          · cases h
      | adt id rs ts cs trs =>
        dsimp only at h
        cases hc : ((SymTy.adt id rs ts cs trs).flatMut && (SymTy.adt id rs ts cs trs).noRefInRef) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [Bool.and_eq_true] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨.symProj hnb hc.1 (empty_symFresh _) rfl hc.2, InitGenRange.sym1 (fun _ h _ => by cases h)
            (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton he; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
            (fun _ _ hm => by cases hm) (fun _ h _ => by cases h)
            (fun _ _ he _ hcl => by obtain rfl := mem_if_singleton he; simp [AbsProjEntry.containsLoan] at hcl)
            (fun _ _ hm => by cases hm)⟩
      | traitType tr aid =>
        dsimp only at h
        cases hc : ((SymTy.traitType tr aid).flatMut && (SymTy.traitType tr aid).noRefInRef) <;>
          simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        · cases h
        · simp only [Bool.and_eq_true] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          refine ⟨.symProj hnb hc.1 (empty_symFresh _) rfl hc.2, InitGenRange.sym1 (fun _ h _ => by cases h)
            (fun _ _ he _ hcs => by obtain rfl := mem_if_singleton he; simp only [AbsProjEntry.containsSym, beq_iff_eq] at hcs; exact hcs)
            (fun _ _ hm => by cases hm) (fun _ h _ => by cases h)
            (fun _ _ he _ hcl => by obtain rfl := mem_if_singleton he; simp [AbsProjEntry.containsLoan] at hcl)
            (fun _ _ hm => by cases hm)⟩
  termination_by sizeOf τ

  private theorem initExternDagListBuild?_sound_core (τs : List SymTy) (st st' : InitGenState)
      (A P : RegionVar → List AbsProjEntry) (h : initExternDagListBuild? τs st = some (A, P, st')) :
      InitExternDagList SymState.empty τs A P ∧ InitGenRange st st' [] A P [] := by
    rw [initExternDagListBuild?.eq_def] at h
    cases τs with
    | nil => simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact ⟨.nil, InitGenRange.nil _⟩
    | cons t ts =>
      cases hb1 : initExternDagBuild? t st with
      | none => simp [hb1] at h
      | some res1 =>
        rcases res1 with ⟨Ah, Ph, st₁⟩; simp only [hb1] at h
        cases hb2 : initExternDagListBuild? ts st₁ with
        | none => simp [hb2] at h
        | some res2 =>
          rcases res2 with ⟨At, Pt, st₂⟩
          simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
          obtain ⟨hp1, hr1⟩ := initExternDagBuild?_sound_core t st st₁ Ah Ph hb1
          obtain ⟨hp2, hr2⟩ := initExternDagListBuild?_sound_core ts st₁ st₂ At Pt hb2
          have hdisj := InitGenRange.disj_of_seq hr1 hr2
          refine ⟨.cons hp1 hp2
            (fun ℓ hℓ => let d := hdisj.2 ℓ (by rcases hℓ with h1 | h1 <;> simp [h1]); ⟨d.2.1, d.2.2.1⟩)
            (fun σ hσ => let d := hdisj.1 σ (by rcases hσ with h1 | h1 <;> simp [h1]); ⟨d.2.1, d.2.2⟩), ?_⟩
          simpa using InitGenRange.append hr1 hr2
  termination_by sizeOf τs
end

def mkInitSymResult? (krate : Crate) (fd : FunDecl) (aliasFuel : Nat := 64) : Option InitSymResult :=
  match inferSigSlots? krate aliasFuel fd with
  | none => none
  | some info =>
    if !info.isDag then none
    else match extractExtraBodyLocals? krate aliasFuel fd info.sig.inputs.length with
      | none => none
      | some extraLocals =>
        if !info.sig.dagWellScopedFor fd (extraLocals.map Prod.snd) then none
        else match initExternDagListBuild? info.sig.inputs { nextSym := 1, nextLoan := 1 } with
        | none => none
        | some (A_ext, P_ext, st₁) => match projOutputDagListBuild? info.sig.inputs st₁ with
          | none => none
          | some (paramVals, A_out, P_out, staticLoans, _) =>
            let mainAbsIds := info.outlivesDagOrder.zipIdx.map fun (ρ, i) => (ρ, i)
            let basePipe := info.outlivesDagOrder.length
            let pipeAbsIds := info.sig.nestedInnerRegions.zipIdx.map fun (ρ, i) => (ρ, basePipe + i)
            let state := mkInitSymState info mainAbsIds pipeAbsIds paramVals extraLocals staticLoans
              (fun ρ => P_ext ρ ++ P_out ρ) (fun ρ => A_ext ρ ++ A_out ρ)
            some { info, mainAbsIds, pipeAbsIds, paramVals, extEntries := A_ext, extEntriesPipe := P_ext, state }

def mkInitSymState? (krate : Crate) (fd : FunDecl) (aliasFuel : Nat := 64) : Option SymState :=
  (mkInitSymResult? krate fd aliasFuel).map (·.state)

private theorem map_fst_zipIdx_fn {α : Type _} (xs : List α) (f : Nat → Nat) :
    (xs.zipIdx.map fun (x, i) => (x, f i)).map Prod.fst = xs := by
  simp only [List.map_map, Function.comp_def]
  have hshift : ∀ (ys : List α) (k : Nat), (ys.zipIdx k).map (fun p => p.1) = ys := fun ys k => by
    induction ys generalizing k with | nil => rfl | cons _ _ ih => simp [List.zipIdx_cons, ih]
  exact hshift xs 0

private theorem nodup_range_add (n b : Nat) : ((List.range n).map (b + ·)).Nodup := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.nodup_append]; refine ⟨ih, by simp, fun x hx y hy heq => ?_⟩
    subst heq; rw [List.mem_map] at hx; simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    obtain ⟨j, hj, _⟩ := hx; rw [List.mem_range] at hj; omega

private theorem nodup_zipIdx_snd {α : Type _} (xs : List α) (base₂ : Nat) (hle : xs.length ≤ base₂) (ys : List α) :
    ((xs.zipIdx.map fun (x, i) => (x, i)).map Prod.snd ++
     (ys.zipIdx.map fun (y, j) => (y, base₂ + j)).map Prod.snd).Nodup := by
  have h1 : ∀ (zs : List α) (b : Nat), ((zs.zipIdx.map fun (z, i) => (z, b + i)).map Prod.snd) =
      (List.range zs.length).map (b + ·) := fun zs b => by
    simp only [List.map_map, Function.comp_def]
    have hzip : ∀ (l : List α) (k : Nat), (l.zipIdx k).map (fun p => b + p.2) =
        (List.range l.length).map (fun j => b + (k + j)) := fun l k => by
      induction l generalizing k with
      | nil => simp
      | cons _ _ ih =>
        simp only [List.zipIdx_cons, List.map_cons, List.length_cons, List.range_succ_eq_map,
          List.map_map, Function.comp_def, Nat.add_zero]
        congr 1; simpa [Nat.add_assoc, Nat.add_comm 1] using ih (k + 1)
    simpa using hzip zs 0
  have h0 : (xs.zipIdx.map fun (x, i) => (x, i)).map Prod.snd = (List.range xs.length).map (0 + ·) := by
    have := h1 xs 0; simpa only [Nat.zero_add] using this
  rw [h0, h1 ys base₂, List.nodup_append]; refine ⟨nodup_range_add xs.length 0, nodup_range_add ys.length base₂, ?_⟩
  intro x hx y hy heq; subst heq; rw [List.mem_map] at hx hy
  obtain ⟨i, hi, _⟩ := hx; obtain ⟨j, hj, _⟩ := hy; rw [List.mem_range] at hi hj; omega

theorem mkInitSymResult?_sound {krate : Crate} {fd : FunDecl} {aliasFuel : Nat} {res : InitSymResult}
    (h : mkInitSymResult? krate fd aliasFuel = some res) :
    InitSymDag krate fd aliasFuel res.info res.mainAbsIds res.pipeAbsIds
      res.extEntries res.extEntriesPipe res.paramVals res.state := by
  dsimp only [mkInitSymResult?] at h
  cases hinf : inferSigSlots? krate aliasFuel fd with
  | none => simp [hinf] at h
  | some info =>
    simp only [hinf] at h
    cases hdag : info.isDag with
    | false => simp [hdag] at h
    | true =>
      simp only [hdag, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hex : extractExtraBodyLocals? krate aliasFuel fd info.sig.inputs.length with
      | none => simp [hex] at h
      | some extraLocals =>
        simp only [hex] at h
        cases hsc : info.sig.dagWellScopedFor fd (extraLocals.map Prod.snd) with
        | false => simp [hsc] at h
        | true =>
          simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hextB : initExternDagListBuild? info.sig.inputs { nextSym := 1, nextLoan := 1 } with
          | none => simp [hextB] at h
          | some extR =>
            rcases extR with ⟨A_ext, P_ext, st₁⟩; simp only [hextB] at h
            cases hparB : projOutputDagListBuild? info.sig.inputs st₁ with
            | none => simp [hparB] at h
            | some parR =>
              rcases parR with ⟨paramVals, A_out, P_out, staticLoans, st₂⟩
              simp only [hparB, Option.some.injEq] at h; subst h
              obtain ⟨hext, hr1⟩ := initExternDagListBuild?_sound_core info.sig.inputs { nextSym := 1, nextLoan := 1 } st₁ A_ext P_ext hextB
              obtain ⟨hpar, hr2⟩ := projOutputDagListBuild?_sound_core info.sig.inputs st₁ st₂ paramVals A_out P_out staticLoans hparB
              have hdisj := InitGenRange.disj_of_seq hr1 hr2
              exact InitSymDag.mk hinf hdag (map_fst_zipIdx_fn info.outlivesDagOrder id)
                (map_fst_zipIdx_fn info.sig.nestedInnerRegions _)
                (nodup_zipIdx_snd info.outlivesDagOrder info.outlivesDagOrder.length (Nat.le_refl _) _)
                hext hpar (fun ℓ hℓ => hdisj.2 ℓ (by rcases hℓ with h1 | h1 <;> simp [h1]))
                (fun σ hσ => hdisj.1 σ (by rcases hσ with h1 | h1 <;> simp [h1])) hex hsc hr2.staticNodup

theorem mkInitSymState?_sound {krate : Crate} {fd : FunDecl} {aliasFuel : Nat} {Ω₀ : SymState}
    (h : mkInitSymState? krate fd aliasFuel = some Ω₀) :
    ∃ info mainIds pipeIds A_ext P_ext paramVals,
      InitSymDag krate fd aliasFuel info mainIds pipeIds A_ext P_ext paramVals Ω₀ := by
  simp only [mkInitSymState?, Option.map_eq_some_iff] at h; rcases h with ⟨res, hres, rfl⟩
  exact ⟨res.info, res.mainAbsIds, res.pipeAbsIds, res.extEntries, res.extEntriesPipe, res.paramVals, mkInitSymResult?_sound hres⟩

end InitSymDagSection

/-! ## Section 5: Function Exit Judgments (`FinalSymDag`, `FinalSymDropGlue`) & Validators -/

section FinalSymDagSection

def hasNonRetOuterEnvLoan (Ω : SymState) : Bool :=
  Ω.locals.toList.any (fun (x, s) =>
    x != 0 && match s with | .live v => v.hasOuterLoan || v.hasLoans || v.dagHasSymB | .dead _ => false) ||
  Ω.anons.toList.any (fun (_, v) => v.hasOuterLoan || v.hasLoans || v.dagHasSymB)

def noLeakedNonRetBorrows (Ω : SymState) : Bool :=
  let shrValid (v : SymVal) : Bool := (shrBorrowsInVal v).all (fun ℓ => Ω.allShrLoans.contains ℓ)
  Ω.locals.toList.all (fun (x, s) =>
    x == 0 || match s with | .live v => !v.hasMutOrResBorrows && shrValid v | .dead _ => true) &&
  Ω.anons.toList.all (fun (_, v) => !v.hasMutOrResBorrows && shrValid v)

def noLeakedDropGlueBorrows (Ω : SymState) : Bool :=
  let shrValid (v : SymVal) : Bool := (shrBorrowsInVal v).all (fun ℓ => Ω.allShrLoans.contains ℓ)
  Ω.locals.toList.all (fun (x, s) =>
    x == 0 || x == 1 || match s with | .live v => !v.hasMutOrResBorrows && shrValid v | .dead _ => true) &&
  Ω.anons.toList.all (fun (_, v) => !v.hasMutOrResBorrows && shrValid v)

inductive InternalLink where
  | mutLoan (ℓ : LLBC.Loan) (τ : SymTy) | symProj (σ : SymId) (τ : SymTy)
  deriving DecidableEq, Repr, Inhabited

namespace InternalLink
def pipeEntries (ρ : RegionVar) : InternalLink → List AbsProjEntry
  | .mutLoan ℓ τ => [.borrowMut ℓ (.ignored τ)] | .symProj σ τ => [.projBorrows σ τ [ρ]]
def mainEntries (ρ : RegionVar) : InternalLink → List AbsProjEntry
  | .mutLoan ℓ τ => [.loanMut ℓ τ] | .symProj σ τ => [.projLoans σ τ [ρ]]
def slotTy (ρ : RegionVar) : InternalLink → Option SymTy
  | .mutLoan _ τ => some τ.eraseSlotTy | .symProj _ τ => τ.giveBackSlotTy? [ρ]
def mutBeforeSymProjDag : List InternalLink → Bool
  | [] => true | .mutLoan _ τ :: rest => (!τ.hasBorrows || τ.nestedMutShapeOk) && mutBeforeSymProjDag rest
  | .symProj _ _ :: rest => rest.all fun | .symProj _ _ => true | _ => false
def ofPipeEntry? (ρ : RegionVar) : AbsProjEntry → Option InternalLink
  | .borrowMut ℓ (.ignored τ) => some (.mutLoan ℓ τ)
  | .projBorrows σ τ rs => if rs == [ρ] then some (.symProj σ τ) else none
  | _ => none
end InternalLink

def SymTy.dagEraseAllRegions (t : SymTy) : SymTy := t.substRegion (fun _ => .erased)
def SymTy.dagEqUpToErasedRegions (t₁ t₂ : SymTy) : Bool := t₁.dagEraseAllRegions == t₂.dagEraseAllRegions

private def dagIsPackedTypeDecl (td : TypeDecl) : Bool :=
  td.layouts.any (fun (_, lay) =>
    match lay.repr.alignModif with | some (.Pack _) => true | _ => false) ||
  td.monoLayouts.any (fun (_, ls) =>
    ls.any (fun (_, lay) =>
      match lay.repr.alignModif with | some (.Pack _) => true | _ => false))

private def dagIsOpaqueOrPackedAdt (td : TypeDecl) : Bool :=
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
  dagIsPackedTypeDecl td

def dagValMatchesErasedTy (krate : Crate) (opaqueAdts : List TypeDeclId := [])
    (fuel : Nat := 32) (v : SymVal) (ty : SymTy) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .pattern base _ =>
      (match v with | .bot t | .loanMut _ t | .sym _ t | .symB _ t | .ignored t => t.dagEqUpToErasedRegions ty | _ => false) ||
      dagValMatchesErasedTy krate opaqueAdts fuel' v base
    | _ =>
      match v, ty with
      | .bool _, .scalar .Bool => true | .int it _, .scalar (.Integer it') => it == it'
      | .char _, .scalar .Char => true | .fnDef fp, .fnDef fp' _ => fp == fp'
      | .tuple fs, .tuple ts => fs.length == ts.length && (fs.zip ts).all fun (f, t) => dagValMatchesErasedTy krate opaqueAdts fuel' f t
      | .tuple fs, .adt tyId rs ts cs trs =>
        if opaqueAdts.contains tyId then false
        else match (krate.typeDecls[tyId]?).join with
          | none => false
          | some td =>
            if dagIsOpaqueOrPackedAdt td then false
            else if rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
                    cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses then false
            else match td.kind with
              | .Struct fields =>
                match SymTy.ofLLBCTyList? krate 16 (fields.map fun f => dagSubstLLBCConsts cs f.ty) 0 with
                | none => false
                | some rawTys =>
                  let fieldTys := rawTys.map (SymTy.substGenerics rs ts trs)
                  fs.length == fieldTys.length && (fs.zip fieldTys).all fun (f, t) => dagValMatchesErasedTy krate opaqueAdts fuel' f t
              | _ => false
      | .array et es, .array et' n => es.length == n && et.dagEqUpToErasedRegions et' && es.all fun e => dagValMatchesErasedTy krate opaqueAdts fuel' e et'
      | .slice et es, .slice et' => et.dagEqUpToErasedRegions et' && es.all fun e => dagValMatchesErasedTy krate opaqueAdts fuel' e et'
      | .box inner, .box innerTy => dagValMatchesErasedTy krate opaqueAdts fuel' inner innerTy
      | .boxDerefPtr _ innerTy, .rawPtr innerTy' _ => innerTy.dagEqUpToErasedRegions innerTy'
      | .bot t, _ | .loanMut _ t, _ | .sym _ t, _ | .symB _ t, _ | .ignored t, _ => t.dagEqUpToErasedRegions ty
      | .borrowShr _ t, .ref _ t' .Shared | .borrowFake t, .ref _ t' .Shared | .borrowRes _ t, .ref _ t' .Mut => t.dagEqUpToErasedRegions t'
      | .borrowMut _ inner, .ref _ innerTy .Mut => dagValMatchesErasedTy krate opaqueAdts fuel' inner innerTy
      | .loanShr _ snap, _ => dagValMatchesErasedTy krate opaqueAdts fuel' snap ty
      | .variant tyId vid disc fs, .adt tyId' rs ts cs trs =>
        if tyId != tyId' || opaqueAdts.contains tyId then false
        else match (krate.typeDecls[tyId]?).join with
          | none => false
          | some td =>
            if dagIsOpaqueOrPackedAdt td then false
            else if rs.length != td.generics.numRegions || ts.length != td.generics.numTypes ||
                    cs.length != td.generics.numConsts || trs.length != td.generics.numTraitClauses then false
            else
              let fields? : Option (List FieldDecl) := match td.kind with
                | .Enum vs =>
                  match vs[vid]? with
                  | some vd => if vd.discriminant.value == disc then some vd.fields else none
                  | none => none
                | _ => none
              match fields? with
              | none => false
              | some fields =>
                match SymTy.ofLLBCTyList? krate 16 (fields.map fun f => dagSubstLLBCConsts cs f.ty) 0 with
                | none => false
                | some rawTys =>
                  let fieldTys := rawTys.map (SymTy.substGenerics rs ts trs)
                  fs.length == fieldTys.length && (fs.zip fieldTys).all fun (f, t) => dagValMatchesErasedTy krate opaqueAdts fuel' f t
      | _, _ => false

def dagAppendDedupLoanShr (xs ys : List AbsProjEntry) : List AbsProjEntry :=
  xs ++ ys.filter fun | .loanShr ℓ snap => !xs.contains (.loanShr ℓ snap) | _ => true

def dagEntriesCompatible (xs ys : List AbsProjEntry) : Bool :=
  let mutsX := xs.flatMap mutLoansInAbsEntry; let mutsY := ys.flatMap mutLoansInAbsEntry
  let projsX := xs.filterMap (fun | .projLoans σ _ _ => some σ | _ => none)
  let projsY := ys.filterMap (fun | .projLoans σ _ _ => some σ | _ => none)
  !mutsX.any (mutsY.contains ·) && !projsX.any (projsY.contains ·) &&
  xs.all fun | .loanShr ℓ s₁ => (ys.all fun | .loanShr ℓ' s₂ => ℓ != ℓ' || s₁ == s₂ | _ => true) | _ => true

def dagAbsEntriesCrossDisj (A₁ A₂ : RegionVar → List AbsProjEntry) : Prop :=
  ∀ ρ₁ ρ₂, ∀ e₁ ∈ A₁ ρ₁, ∀ e₂ ∈ A₂ ρ₂,
    (∀ ℓ, ℓ ∈ mutLoansInAbsEntry e₁ → ℓ ∉ mutLoansInAbsEntry e₂) ∧
    (∀ σ, (∃ t₁ R₁, e₁ = .projLoans σ t₁ R₁) → ∀ t₂ R₂, e₂ ≠ .projLoans σ t₂ R₂) ∧
    (∀ ℓ s₁ s₂, e₁ = .loanShr ℓ s₁ → e₂ = .loanShr ℓ s₂ → ρ₁ = ρ₂ ∧ s₁ = s₂)

def dagAbsMapCompatibleOn (regs₁ regs₂ : List RegionVar) (A₁ A₂ : RegionVar → List AbsProjEntry) : Bool :=
  regs₁.all fun ρ₁ => regs₂.all fun ρ₂ =>
    let xs := A₁ ρ₁; let ys := A₂ ρ₂
    dagEntriesCompatible xs ys && (ρ₁ == ρ₂ || xs.all fun | .loanShr ℓ _ => (ys.all fun | .loanShr ℓ' _ => ℓ != ℓ' | _ => true) | _ => true)

def dagRetEntriesDisjLinks (es : List AbsProjEntry) (ls : List InternalLink) : Bool :=
  let retMuts := es.flatMap mutLoansInAbsEntry; let retProjs := es.filterMap (fun | .projLoans σ _ _ => some σ | _ => none)
  ls.all fun | .mutLoan ℓ _ => !retMuts.contains ℓ | .symProj σ _ => !retProjs.contains σ

private theorem dagAbsMapCompatibleOn_sound {regs₁ regs₂ : List RegionVar} {A₁ A₂ : RegionVar → List AbsProjEntry}
    (hs₁ : ∀ ρ, (A₁ ρ).isEmpty = false → ρ ∈ regs₁) (hs₂ : ∀ ρ, (A₂ ρ).isEmpty = false → ρ ∈ regs₂)
    (hc : dagAbsMapCompatibleOn regs₁ regs₂ A₁ A₂ = true) : dagAbsEntriesCrossDisj A₁ A₂ := by
  intro ρ₁ ρ₂ e₁ he₁ e₂ he₂
  have hρ₁ : ρ₁ ∈ regs₁ := hs₁ ρ₁ (by cases h : A₁ ρ₁ <;> simp_all)
  have hρ₂ : ρ₂ ∈ regs₂ := hs₂ ρ₂ (by cases h : A₂ ρ₂ <;> simp_all)
  have hall := List.all_eq_true.mp (List.all_eq_true.mp hc ρ₁ hρ₁) ρ₂ hρ₂
  simp only [Bool.and_eq_true] at hall; rcases hall with ⟨hcomp, hcross⟩
  simp only [dagEntriesCompatible, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, List.all_eq_true] at hcomp
  refine ⟨fun ℓ h₁ h₂ => by have h := hcomp.1.1 ℓ (List.mem_flatMap.mpr ⟨e₁, he₁, h₁⟩); simp [List.mem_flatMap.mpr ⟨e₂, he₂, h₂⟩] at h,
    fun σ ⟨t₁, R₁, hpe₁⟩ t₂ R₂ hpe₂ => by
      have hp₁ : σ ∈ (A₁ ρ₁).filterMap (fun | .projLoans σ _ _ => some σ | _ => none) := List.mem_filterMap.mpr ⟨e₁, he₁, by subst hpe₁; rfl⟩
      have hp₂ : σ ∈ (A₂ ρ₂).filterMap (fun | .projLoans σ _ _ => some σ | _ => none) := List.mem_filterMap.mpr ⟨e₂, he₂, by subst hpe₂; rfl⟩
      have h := hcomp.1.2 σ hp₁; simp [hp₂] at h,
    fun ℓ s₁ s₂ hs₁e hs₂e => ?_⟩
  subst hs₁e; subst hs₂e
  have hsh := List.all_eq_true.mp (hcomp.2 (.loanShr ℓ s₁) he₁) (.loanShr ℓ s₂) he₂
  simp only [bne_self_eq_false, Bool.false_or, beq_iff_eq] at hsh
  refine ⟨?_, hsh⟩
  simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hcross
  rcases hcross with rfl | hno; · rfl
  · have hbad := List.all_eq_true.mp (hno (.loanShr ℓ s₁) he₁) (.loanShr ℓ s₂) he₂; simp at hbad

mutual
  inductive RetProjDag (krate : Crate) (opaqueAdts : List TypeDeclId := []) (Ω : SymState) :
      SymTy → SymVal → (RegionVar → List AbsProjEntry) → (RegionVar → List AbsProjEntry) →
      List (LLBC.Loan × SymTy) → Prop where
    | plain {τ : SymTy} {v : SymVal} (hnoBor : τ.hasBorrows = false) (hret : v.isOwnedReturned = true)
        (hnoL : v.hasLoans = false) (hnoB : v.hasBorrows = false)
        (htym : dagValMatchesErasedTy krate opaqueAdts 32 v τ = true) :
        RetProjDag krate opaqueAdts Ω τ v (fun _ => []) (fun _ => []) []
    | tuple {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
        {S : List (LLBC.Loan × SymTy)} (h : RetProjDagList krate opaqueAdts Ω τs vs A P S) :
        RetProjDag krate opaqueAdts Ω (.tuple τs) (.tuple vs) A P S
    | box {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry} {S : List (LLBC.Loan × SymTy)}
        (hbor : τ.hasBorrows = true) (hinner : RetProjDag krate opaqueAdts Ω τ v A P S) :
        RetProjDag krate opaqueAdts Ω (.box τ) (.box v) A P S
    | pattern {τ : SymTy} {pat : TcbTypePattern} {v : SymVal} {A P : RegionVar → List AbsProjEntry}
        {S : List (LLBC.Loan × SymTy)} (hbor : τ.hasBorrows = true) (hinner : RetProjDag krate opaqueAdts Ω τ v A P S) :
        RetProjDag krate opaqueAdts Ω (.pattern τ pat) v A P S
    | sharedStatic {τ : SymTy} {ℓ : LLBC.Loan} (hnoBor : τ.hasBorrows = false) (hstat : Ω.getStaticLoan? ℓ = some τ) :
        RetProjDag krate opaqueAdts Ω (.ref .erased τ .Shared) (.borrowShr ℓ τ) (fun _ => []) (fun _ => []) [(ℓ, τ)]
    | shared {ρ : RegionVar} {τ : SymTy} {ℓ : LLBC.Loan} {snap : SymVal}
        (hne : ρ ≠ .erased) (hnoBor : τ.hasBorrows = false) (hret : snap.isOwnedReturned = true)
        (hnoL : snap.hasLoans = false) (hnoB : snap.hasBorrows = false)
        (htym : dagValMatchesErasedTy krate opaqueAdts 32 snap τ = true) :
        RetProjDag krate opaqueAdts Ω (.ref ρ τ .Shared) (.borrowShr ℓ τ)
          (fun ρ' => if ρ' == ρ then [.loanShr ℓ snap] else []) (fun _ => []) []
    | sharedUnfold {ρ : RegionVar} {τ : SymTy} {ℓ : LLBC.Loan} {v_in : SymVal}
        {A_in P_in : RegionVar → List AbsProjEntry} {S_in : List (LLBC.Loan × SymTy)}
        (hne : ρ ≠ .erased) (hbor : τ.hasBorrows = true) (hunf : τ.canUnfoldShared = true)
        (hinner : RetProjDag krate opaqueAdts Ω τ v_in A_in P_in S_in)
        (hcompat : dagAbsEntriesCrossDisj (fun ρ' => if ρ' == ρ then [.loanShr ℓ v_in] else []) A_in) :
        RetProjDag krate opaqueAdts Ω (.ref ρ τ .Shared) (.borrowShr ℓ τ)
          (fun ρ' => dagAppendDedupLoanShr (if ρ' == ρ then [.loanShr ℓ v_in] else []) (A_in ρ')) P_in S_in
    | «mut» {ρ : RegionVar} {τ : SymTy} {ℓ : LLBC.Loan} {v_in : SymVal}
        (hne : ρ ≠ .erased) (hnoBor : τ.hasBorrows = false) (hret : v_in.isOwnedReturned = true)
        (hnoL : v_in.hasLoans = false) (hnoB : v_in.hasBorrows = false)
        (htym : dagValMatchesErasedTy krate opaqueAdts 32 v_in τ = true) :
        RetProjDag krate opaqueAdts Ω (.ref ρ τ .Mut) (.borrowMut ℓ v_in) (fun ρ' => if ρ' == ρ then [.loanMut ℓ τ] else []) (fun _ => []) []
    | refMutNestedSym {ρ' : RegionVar} {τ_in : SymTy} {ℓ : LLBC.Loan} {σ : SymId}
        (hne : ρ' ≠ .erased) (hbor : τ_in.hasBorrows = true) (hshape : τ_in.nestedMutShapeOk = true)
        (hnoSelf : τ_in.containsRegion ρ' = false) (hnoSelfRec : τ_in.dagNoSelfNestedMut = true)
        (hnoRefInRef : τ_in.noRefInRef = true) :
        RetProjDag krate opaqueAdts Ω (.ref ρ' τ_in .Mut) (.borrowMut ℓ (.symB σ τ_in))
          (fun ρ => (if ρ == ρ' then [.loanMut ℓ τ_in] else []) ++
                    (if ρ != .erased && τ_in.containsRegion ρ then [.projLoans σ τ_in [ρ]] else [])) (fun _ => []) []
    | refMutNestedVal {ρ' : RegionVar} {τ_in : SymTy} {ℓ : LLBC.Loan} {v_in : SymVal}
        {A_in P_in : RegionVar → List AbsProjEntry} {S_in : List (LLBC.Loan × SymTy)}
        (hne : ρ' ≠ .erased) (hbor : τ_in.hasBorrows = true) (hshape : τ_in.nestedMutShapeOk = true)
        (hnoSelf : τ_in.containsRegion ρ' = false) (hnoSelfRec : τ_in.dagNoSelfNestedMut = true)
        (hinner : RetProjDag krate opaqueAdts Ω τ_in v_in A_in P_in S_in)
        (hcompat : dagAbsEntriesCrossDisj (fun ρ => if ρ == ρ' then [.loanMut ℓ τ_in] else []) A_in) :
        RetProjDag krate opaqueAdts Ω (.ref ρ' τ_in .Mut) (.borrowMut ℓ v_in)
          (fun ρ => dagAppendDedupLoanShr (if ρ == ρ' then [.loanMut ℓ τ_in] else []) (A_in ρ)) P_in S_in
    | symProj {τ : SymTy} {σ : SymId} (hbor : τ.hasBorrows = true) (hflat : τ.flatMut = true)
        (hhead : τ.isSymProjHeadDag = true) (hnoRefInRef : τ.noRefInRef = true) :
        RetProjDag krate opaqueAdts Ω τ (.symB σ τ) (fun ρ => if ρ != .erased && τ.containsRegion ρ then [.projLoans σ τ [ρ]] else []) (fun _ => []) []

  inductive RetProjDagList (krate : Crate) (opaqueAdts : List TypeDeclId := []) (Ω : SymState) :
      List SymTy → List SymVal → (RegionVar → List AbsProjEntry) → (RegionVar → List AbsProjEntry) →
      List (LLBC.Loan × SymTy) → Prop where
    | nil : RetProjDagList krate opaqueAdts Ω [] [] (fun _ => []) (fun _ => []) []
    | cons {τ : SymTy} {τs : List SymTy} {v : SymVal} {vs : List SymVal}
        {A_head P_head A_tail P_tail : RegionVar → List AbsProjEntry} {S_head S_tail : List (LLBC.Loan × SymTy)}
        (hhead : RetProjDag krate opaqueAdts Ω τ v A_head P_head S_head)
        (htail : RetProjDagList krate opaqueAdts Ω τs vs A_tail P_tail S_tail)
        (hcompat : dagAbsEntriesCrossDisj A_head A_tail) :
        RetProjDagList krate opaqueAdts Ω (τ :: τs) (v :: vs)
          (fun ρ => dagAppendDedupLoanShr (A_head ρ) (A_tail ρ)) (fun ρ => P_head ρ ++ P_tail ρ) (S_head ++ S_tail)
end

private theorem dagAppendDedupLoanShr_mem {xs ys : List AbsProjEntry} {e : AbsProjEntry}
    (h : e ∈ dagAppendDedupLoanShr xs ys) : e ∈ xs ∨ e ∈ ys := by
  dsimp only [dagAppendDedupLoanShr] at h
  rcases List.mem_append.mp h with h1 | h2
  · exact .inl h1
  · exact .inr (List.mem_filter.mp h2).1

mutual
  private theorem RetProjDag.entries_in_allRegions {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω : SymState} {τ : SymTy} {v : SymVal} {A P : RegionVar → List AbsProjEntry}
      {S : List (LLBC.Loan × SymTy)} (h : RetProjDag krate opaqueAdts Ω τ v A P S) :
      (∀ ρ, (A ρ).isEmpty = false → ρ ∈ τ.allRegions) ∧
      (∀ ρ, (P ρ).isEmpty = false → ρ ∈ τ.allRegions) := by
    cases h with
    | plain _ _ _ _ _ | sharedStatic _ _ =>
      exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
    | @shared ρ _ _ _ _ _ _ _ _ _ | @«mut» ρ _ _ _ _ _ _ _ _ _ =>
      refine ⟨fun r hr => ?_, fun _ h => by simp at h⟩
      dsimp only at hr; split at hr <;> simp_all [SymTy.allRegions]
    | tuple hlist =>
      have ih := RetProjDagList.entries_in_allRegions hlist
      have hfm : ∀ (xs : List SymTy), (xs.attach.flatMap fun x => x.1.allRegions) = xs.flatMap SymTy.allRegions := by
        intro xs; induction xs with | nil => rfl | cons x xs ihs => simp [List.attach_cons, List.flatMap_map, ihs]
      simpa only [SymTy.allRegions, hfm] using ih
    | box _ hinner =>
      simpa [SymTy.allRegions] using RetProjDag.entries_in_allRegions hinner
    | pattern _ hinner =>
      simpa [SymTy.allRegions] using RetProjDag.entries_in_allRegions hinner
    | @sharedUnfold ρ _ ℓ v_in A_in _ _ _ _ _ hinner _ =>
      have ih := RetProjDag.entries_in_allRegions hinner
      simp only [SymTy.allRegions]
      refine ⟨fun r hr => ?_, fun r hr => List.mem_cons_of_mem _ (ih.2 r hr)⟩
      cases he : dagAppendDedupLoanShr (if r == ρ then [.loanShr ℓ v_in] else []) (A_in r) with
      | nil => rw [he] at hr; simp at hr
      | cons x xs =>
        rcases dagAppendDedupLoanShr_mem (he ▸ List.mem_cons_self) with h1 | h2
        · split at h1
          · rename_i hreq; rw [beq_iff_eq.mp hreq]; exact List.mem_cons_self
          · cases h1
        · exact List.mem_cons_of_mem _ (ih.1 r (by cases hA : A_in r <;> simp_all))
    | @refMutNestedSym ρ' τ_in _ _ _ _ _ _ _ _ =>
      simp only [SymTy.allRegions]
      refine ⟨fun r hr => ?_, fun _ h => by simp at h⟩
      cases hne : (r == ρ')
      · simp only [hne, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hr
        split at hr
        · rename_i hc; simp only [Bool.and_eq_true] at hc
          exact List.mem_cons_of_mem _ ((SymTy.containsRegion_iff_mem_allRegions r τ_in).mp hc.2)
        · simp at hr
      · rw [beq_iff_eq.mp hne]; exact List.mem_cons_self
    | @refMutNestedVal ρ' τ_in ℓ _ A_in _ _ _ _ _ _ _ hinner _ =>
      have ih := RetProjDag.entries_in_allRegions hinner
      simp only [SymTy.allRegions]
      refine ⟨fun r hr => ?_, fun r hr => List.mem_cons_of_mem _ (ih.2 r hr)⟩
      cases he : dagAppendDedupLoanShr (if r == ρ' then [.loanMut ℓ τ_in] else []) (A_in r) with
      | nil => rw [he] at hr; simp at hr
      | cons x xs =>
        rcases dagAppendDedupLoanShr_mem (he ▸ List.mem_cons_self) with h1 | h2
        · split at h1
          · rename_i hreq; rw [beq_iff_eq.mp hreq]; exact List.mem_cons_self
          · cases h1
        · exact List.mem_cons_of_mem _ (ih.1 r (by cases hA : A_in r <;> simp_all))
    | @symProj τ _ _ _ _ _ =>
      refine ⟨fun r hr => ?_, fun _ h => by simp at h⟩
      dsimp only at hr; split at hr
      · rename_i hc; simp only [Bool.and_eq_true] at hc
        exact (SymTy.containsRegion_iff_mem_allRegions r τ).mp hc.2
      · simp at hr

  private theorem RetProjDagList.entries_in_allRegions {krate : Crate} {opaqueAdts : List TypeDeclId}
      {Ω : SymState} {τs : List SymTy} {vs : List SymVal} {A P : RegionVar → List AbsProjEntry}
      {S : List (LLBC.Loan × SymTy)} (h : RetProjDagList krate opaqueAdts Ω τs vs A P S) :
      (∀ ρ, (A ρ).isEmpty = false → ρ ∈ τs.flatMap SymTy.allRegions) ∧
      (∀ ρ, (P ρ).isEmpty = false → ρ ∈ τs.flatMap SymTy.allRegions) := by
    cases h with
    | nil => exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
    | @cons _ _ _ _ A_head P_head A_tail P_tail _ _ hhead htail _ =>
      have ih1 := RetProjDag.entries_in_allRegions hhead
      have ih2 := RetProjDagList.entries_in_allRegions htail
      refine ⟨fun r hr => ?_, fun r hr => ?_⟩
      · dsimp only at hr
        cases he : dagAppendDedupLoanShr (A_head r) (A_tail r) with
        | nil => rw [he] at hr; simp at hr
        | cons x xs =>
          rcases dagAppendDedupLoanShr_mem (he ▸ List.mem_cons_self) with h1 | h2
          · exact List.mem_append_left _ (ih1.1 r (by cases hA : A_head r <;> simp_all))
          · exact List.mem_append_right _ (ih2.1 r (by cases hA : A_tail r <;> simp_all))
      · dsimp only at hr
        cases he : (P_head r ++ P_tail r) with
        | nil => rw [he] at hr; simp at hr
        | cons x xs =>
          rcases List.mem_append.mp (he ▸ List.mem_cons_self) with h1 | h2
          · exact List.mem_append_left _ (ih1.2 r (by cases hP : P_head r <;> simp_all))
          · exact List.mem_append_right _ (ih2.2 r (by cases hP : P_tail r <;> simp_all))
end

structure BackClosureSpec where
  region : RegionVar
  isPipe : Bool
  absId : AbsId
  inSlotTys : List SymTy
  outSlotTys : List SymTy
  inEntries : List AbsProjEntry
  outEntries : List AbsProjEntry
  deriving DecidableEq, Repr, Inhabited

structure FinalSymContract where
  retVal : SymVal
  info : InferredSigSlots
  backClosures : List BackClosureSpec
  deriving DecidableEq, Repr, Inhabited

def mkFinalSymContract (v_ret : SymVal) (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (pipeEntries mainEntries : RegionVar → List AbsProjEntry) : FinalSymContract :=
  let specs := info.outlivesDagOrder.flatMap fun ρ =>
    let id_main := (lookupDagAbsId? mainPairs ρ).getD 0; let mainEs := mainEntries ρ
    let mainSpec : BackClosureSpec :=
      { region := ρ, isPipe := false, absId := id_main
        inSlotTys := mainInSlotTysAt info ρ, outSlotTys := mainOutSlotTysAt info ρ
        inEntries := mainEs.filter AbsProjEntry.isActiveLoan, outEntries := mainEs.filter (!·.isActiveLoan) }
    if info.sig.nestedInnerRegions.contains ρ then
      let id_pipe := (lookupDagAbsId? pipePairs ρ).getD 0; let pipeEs := pipeEntries ρ
      let pipeSpec : BackClosureSpec :=
        { region := ρ, isPipe := true, absId := id_pipe
          inSlotTys := pipeInSlotTysAt info ρ, outSlotTys := pipeOutSlotTysAt info ρ
          inEntries := pipeEs.filter AbsProjEntry.isActiveLoan, outEntries := pipeEs.filter (!·.isActiveLoan) }
      [pipeSpec, mainSpec]
    else [mainSpec]
  { retVal := v_ret, info := info, backClosures := specs }

def mkFinalSymState (info : InferredSigSlots) (mainPairs pipePairs : List (RegionVar × AbsId))
    (v_ret : SymVal) (staticLoans : Std.ExtTreeMap LLBC.Loan SymTy compare)
    (pipeEntries mainEntries : RegionVar → List AbsProjEntry) : SymState :=
  let locs0 := (∅ : Std.ExtTreeMap LocalId LocalSlot compare).insert 0 (.live v_ret)
  let locs1 := (info.sig.inputs.zipIdx 1).foldl (fun m (ty, i) => m.insert i (.live (.bot ty))) locs0
  { locals := locs1, anons := ∅, staticLoans := staticLoans, abs := buildDagAbsList info mainPairs pipePairs pipeEntries mainEntries false }

@[reducible] def finalPipeEntries (initRes : InitSymResult)
    (P_out_ret : RegionVar → List AbsProjEntry) (pipeLinks : RegionVar → List InternalLink) :
    RegionVar → List AbsProjEntry := fun ρ =>
  P_out_ret ρ ++ initRes.extEntriesPipe ρ ++ (pipeLinks ρ).flatMap (InternalLink.pipeEntries ρ)

@[reducible] def finalMainEntries (initRes : InitSymResult)
    (A_out_ret : RegionVar → List AbsProjEntry) (pipeLinks : RegionVar → List InternalLink)
    (outlLinks : RegionVar × RegionVar → List InternalLink) : RegionVar → List AbsProjEntry := fun ρ =>
  let regs := initRes.info.sig.activeRegions; let outlChildren := outlivesChildrenFor initRes.info.sig
  A_out_ret ρ ++ initRes.extEntries ρ ++ (pipeLinks ρ).flatMap (InternalLink.mainEntries ρ) ++
    (outlChildren ρ).flatMap (fun rs => (outlLinks (rs, ρ)).flatMap (InternalLink.mainEntries rs)) ++
    (regs.filter (fun rl => (outlChildren rl).contains ρ)).flatMap
      (fun rl => (outlLinks (ρ, rl)).flatMap (InternalLink.pipeEntries ρ))

inductive FinalSymDag (krate : Crate) (initRes : InitSymResult) (Ω' : SymState)
    (opaqueAdts : List TypeDeclId := []) : SymState → FinalSymContract → Prop where
  | mk {v_ret : SymVal} {A_out_ret P_out_ret : RegionVar → List AbsProjEntry}
      {S_ret : List (LLBC.Loan × SymTy)} {pipeLinks : RegionVar → List InternalLink}
      {outlLinks : RegionVar × RegionVar → List InternalLink} {Ω_fin : SymState} {contract : FinalSymContract}
      (hdag : initRes.info.isDag = true) (hclean_env : hasNonRetOuterEnvLoan Ω' = false)
      (hclean_bor : noLeakedNonRetBorrows Ω' = true) (hret_loc : Ω'.getLocal? 0 = some (.live v_ret))
      (hret_owned : v_ret.isOwnedReturned = true)
      (hret_proj : RetProjDag krate opaqueAdts Ω' initRes.info.sig.output v_ret A_out_ret P_out_ret S_ret)
      (hret_A_scope : ∀ ρ, (A_out_ret ρ).isEmpty = false → ρ ∈ initRes.info.outlivesDagOrder)
      (hret_P_scope : ∀ ρ, (P_out_ret ρ).isEmpty = false → ρ ∈ initRes.info.sig.nestedInnerRegions)
      (hpipe_tys : ∀ ρ ∈ initRes.info.sig.nestedInnerRegions,
        (pipeLinks ρ).filterMap (InternalLink.slotTy ρ) = initRes.info.remSlotTysFor ρ)
      (hpipe_other : ∀ ρ, ρ ∉ initRes.info.sig.nestedInnerRegions → pipeLinks ρ = [])
      (hpipe_ord : ∀ ρ ∈ initRes.info.sig.nestedInnerRegions, InternalLink.mutBeforeSymProjDag (pipeLinks ρ) = true)
      (houtl_tys : ∀ r_long ∈ initRes.info.sig.activeRegions,
        ∀ r_short ∈ outlivesChildrenFor initRes.info.sig r_long,
          (outlLinks (r_short, r_long)).filterMap (InternalLink.slotTy r_short) = initRes.info.remEdgeSlotTysFor r_short r_long)
      (houtl_other : ∀ r_short r_long,
        ¬ (r_long ∈ initRes.info.sig.activeRegions ∧ r_short ∈ outlivesChildrenFor initRes.info.sig r_long) →
        outlLinks (r_short, r_long) = [])
      (houtl_ord : ∀ r_long ∈ initRes.info.sig.activeRegions,
        ∀ r_short ∈ outlivesChildrenFor initRes.info.sig r_long,
          InternalLink.mutBeforeSymProjDag (outlLinks (r_short, r_long)) = true)
      (hret_disj_pipe : ∀ ρ_ret ρ_p, dagRetEntriesDisjLinks (A_out_ret ρ_ret) (pipeLinks ρ_p) = true)
      (hret_disj_outl : ∀ ρ_ret rs rl, dagRetEntriesDisjLinks (A_out_ret ρ_ret) (outlLinks (rs, rl)) = true)
      (habs_eq : Ω'.abs = buildDagAbsList initRes.info initRes.mainAbsIds initRes.pipeAbsIds
          (finalPipeEntries initRes P_out_ret pipeLinks) (finalMainEntries initRes A_out_ret pipeLinks outlLinks) false)
      (hfin_eq : Ω_fin = mkFinalSymState initRes.info initRes.mainAbsIds initRes.pipeAbsIds v_ret Ω'.staticLoans
          (finalPipeEntries initRes P_out_ret pipeLinks) (finalMainEntries initRes A_out_ret pipeLinks outlLinks))
      (hcontract_eq : contract = mkFinalSymContract v_ret initRes.info initRes.mainAbsIds initRes.pipeAbsIds
          (finalPipeEntries initRes P_out_ret pipeLinks) (finalMainEntries initRes A_out_ret pipeLinks outlLinks)) :
      FinalSymDag krate initRes Ω' opaqueAdts Ω_fin contract

private def findLoanShrInAbs? (Ω : SymState) (aid : AbsId) (ℓ : LLBC.Loan) : Option SymVal :=
  match Ω.findAbs? aid with
  | none => none
  | some A => A.entries.findSome? fun | .loanShr ℓ' snap => if ℓ' == ℓ then some snap else none | _ => none

private def lookupRetShrSnap? (Ω : SymState) (mainPairs : List (RegionVar × AbsId))
    (ρ : RegionVar) (ℓ : LLBC.Loan) : Option SymVal :=
  (lookupDagAbsId? mainPairs ρ).bind (fun aid => findLoanShrInAbs? Ω aid ℓ)

mutual
  def matchRetProjDag? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
      (Ω : SymState) (mainPairs : List (RegionVar × AbsId)) (τ : SymTy) (v : SymVal) :
      Option ((RegionVar → List AbsProjEntry) × (RegionVar → List AbsProjEntry) × List (LLBC.Loan × SymTy)) :=
    if !τ.hasBorrows then
      if v.isOwnedReturned && !v.hasLoans && !v.hasBorrows &&
          dagValMatchesErasedTy krate opaqueAdts 32 v τ then
        some ((fun _ => []), (fun _ => []), [])
      else none
    else
      match τ with
      | .tuple τs => match v with | .tuple vs => matchRetProjDagList? krate opaqueAdts Ω mainPairs τs vs | _ => none
      | .box inner => match v with | .box v_in => matchRetProjDag? krate opaqueAdts Ω mainPairs inner v_in | _ => none
      | .pattern base _ => matchRetProjDag? krate opaqueAdts Ω mainPairs base v
      | .ref ρ inner kind =>
        match kind with
        | .Shared =>
          match v with
          | .borrowShr ℓ τ_b =>
            if ρ == .erased then
              if !inner.hasBorrows && τ_b == inner then
                match Ω.getStaticLoan? ℓ with
                | some ty' => if ty' == inner then some ((fun _ => []), (fun _ => []), [(ℓ, inner)]) else none
                | none => none
              else none
            else if τ_b != inner then none
            else if inner.hasBorrows && inner.canUnfoldShared then
              match lookupRetShrSnap? Ω mainPairs ρ ℓ with
              | some v_in =>
                match matchRetProjDag? krate opaqueAdts Ω mainPairs inner v_in with
                | none => none
                | some (A_in, P_in, S_in) =>
                  let A_outer : RegionVar → List AbsProjEntry := fun ρ' => if ρ' == ρ then [.loanShr ℓ v_in] else []
                  if dagAbsMapCompatibleOn [ρ] inner.allRegions A_outer A_in then
                    some ((fun ρ' => dagAppendDedupLoanShr (A_outer ρ') (A_in ρ')), P_in, S_in)
                  else none
              | none => none
            else if !inner.hasBorrows then
              match lookupRetShrSnap? Ω mainPairs ρ ℓ with
              | some snap =>
                if snap.isOwnedReturned && !snap.hasLoans && !snap.hasBorrows &&
                    dagValMatchesErasedTy krate opaqueAdts 32 snap inner then
                  some ((fun ρ' => if ρ' == ρ then [.loanShr ℓ snap] else []), (fun _ => []), [])
                else none
              | none => none
            else none
          | _ => none
        | .Mut =>
          match v with
          | .borrowMut ℓ v_in =>
            if ρ == .erased then none
            else if !inner.hasBorrows then
              if v_in.isOwnedReturned && !v_in.hasLoans && !v_in.hasBorrows &&
                  dagValMatchesErasedTy krate opaqueAdts 32 v_in inner then
                some ((fun ρ' => if ρ' == ρ then [.loanMut ℓ inner] else []), (fun _ => []), [])
              else none
            else if inner.nestedMutShapeOk && !inner.containsRegion ρ && inner.dagNoSelfNestedMut then
              match v_in with
              | .symB σ τ_sv =>
                if τ_sv == inner && inner.noRefInRef then
                  some ((fun ρ' => (if ρ' == ρ then [.loanMut ℓ inner] else []) ++
                      (if ρ' != .erased && inner.containsRegion ρ' then [.projLoans σ inner [ρ']] else [])), (fun _ => []), [])
                else none
              | _ =>
                match matchRetProjDag? krate opaqueAdts Ω mainPairs inner v_in with
                | none => none
                | some (A_in, P_in, S_in) =>
                  let A_outer : RegionVar → List AbsProjEntry := fun ρ' => if ρ' == ρ then [.loanMut ℓ inner] else []
                  if dagAbsMapCompatibleOn [ρ] inner.allRegions A_outer A_in then
                    some ((fun ρ' => dagAppendDedupLoanShr (A_outer ρ') (A_in ρ')), P_in, S_in)
                  else none
            else none
          | _ => none
      | .adt _ _ _ _ _ | .traitType _ _ =>
        match v with
        | .symB σ τ_sv =>
          if τ_sv == τ && τ.flatMut && τ.noRefInRef then
            some ((fun ρ => if ρ != .erased && τ.containsRegion ρ then [.projLoans σ τ [ρ]] else []), (fun _ => []), [])
          else none
        | _ => none
      | .scalar _ | .rawPtr _ _ | .fnDef _ _ | .fnPtr _ _ | .typeVar _ | .never | .array _ _ | .slice _ => none
  termination_by sizeOf τ

  def matchRetProjDagList? (krate : Crate) (opaqueAdts : List TypeDeclId := [])
      (Ω : SymState) (mainPairs : List (RegionVar × AbsId)) (τs : List SymTy) (vs : List SymVal) :
      Option ((RegionVar → List AbsProjEntry) × (RegionVar → List AbsProjEntry) × List (LLBC.Loan × SymTy)) :=
    match τs, vs with
    | [], [] => some ((fun _ => []), (fun _ => []), [])
    | t :: ts, v :: vs' =>
      match matchRetProjDag? krate opaqueAdts Ω mainPairs t v with
      | none => none
      | some (Ah, Ph, Sh) => match matchRetProjDagList? krate opaqueAdts Ω mainPairs ts vs' with
        | none => none
        | some (At, Pt, St) =>
          if dagAbsMapCompatibleOn t.allRegions (ts.flatMap SymTy.allRegions) Ah At then
            some ((fun ρ => dagAppendDedupLoanShr (Ah ρ) (At ρ)), (fun ρ => Ph ρ ++ Pt ρ), Sh ++ St)
          else none
    | _, _ => none
  termination_by sizeOf τs
end

mutual
  private theorem matchRetProjDag?_sound_core (krate : Crate) (opaqueAdts : List TypeDeclId)
      (Ω : SymState) (mainPairs : List (RegionVar × AbsId))
      (τ : SymTy) (v : SymVal) (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
      (h : matchRetProjDag? krate opaqueAdts Ω mainPairs τ v = some (A, P, S)) :
      RetProjDag krate opaqueAdts Ω τ v A P S := by
    rw [matchRetProjDag?.eq_def] at h
    cases hnb : τ.hasBorrows
    · simp only [hnb, Bool.not_false, ↓reduceIte] at h
      cases hc : (v.isOwnedReturned && !v.hasLoans && !v.hasBorrows &&
          dagValMatchesErasedTy krate opaqueAdts 32 v τ) <;>
        simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      · cases h
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
        exact .plain hnb hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
    · simp only [hnb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases τ with
      | scalar _ | rawPtr _ _ | fnDef _ _ | fnPtr _ _ | typeVar _ | never => simp [SymTy.hasBorrows] at hnb
      | array _ _ | slice _ => simp at h
      | tuple τs => cases v with | tuple vs => exact .tuple (matchRetProjDagList?_sound_core krate opaqueAdts Ω mainPairs τs vs A P S h) | _ => simp at h
      | box inner =>
        have hbi : inner.hasBorrows = true := by simpa [SymTy.hasBorrows] using hnb
        cases v with | box v_in => exact .box hbi (matchRetProjDag?_sound_core krate opaqueAdts Ω mainPairs inner v_in A P S h) | _ => simp at h
      | pattern base _ =>
        have hbi : base.hasBorrows = true := by simpa [SymTy.hasBorrows] using hnb
        exact .pattern hbi (matchRetProjDag?_sound_core krate opaqueAdts Ω mainPairs base v A P S h)
      | ref ρ inner kind =>
        cases kind with
        | Shared =>
          cases v with
          | borrowShr ℓ τ_b =>
            dsimp only at h
            cases her : (ρ == .erased) <;> simp only [her, ↓reduceIte, Bool.false_eq_true] at h
            · have hne : ρ ≠ .erased := fun he => by subst he; simp at her
              cases htb : (τ_b != inner) <;> simp only [htb, Bool.false_eq_true, ↓reduceIte] at h
              · have hteq : τ_b = inner := by simpa [bne_iff_ne] using htb
                subst τ_b
                cases hunf : (inner.hasBorrows && inner.canUnfoldShared) <;> simp only [hunf, Bool.false_eq_true, ↓reduceIte] at h
                · cases hnbi : inner.hasBorrows <;> simp only [hnbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  · cases hf : lookupRetShrSnap? Ω mainPairs ρ ℓ <;> simp only [hf] at h
                    · cases h
                    · rename_i snap
                      cases hsn : (snap.isOwnedReturned && !snap.hasLoans && !snap.hasBorrows &&
                          dagValMatchesErasedTy krate opaqueAdts 32 snap inner) <;>
                        simp only [hsn, Bool.false_eq_true, ↓reduceIte] at h
                      · cases h
                      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsn
                        simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                        exact .shared hne hnbi hsn.1.1.1 hsn.1.1.2 hsn.1.2 hsn.2
                  · cases h
                · simp only [Bool.and_eq_true] at hunf
                  cases hf : lookupRetShrSnap? Ω mainPairs ρ ℓ <;> simp only [hf] at h
                  · cases h
                  · rename_i v_in
                    cases hm : matchRetProjDag? krate opaqueAdts Ω mainPairs inner v_in with
                    | none => simp [hm] at h
                    | some res =>
                      rcases res with ⟨A_in, P_in, S_in⟩; simp only [hm] at h
                      cases hcomp : dagAbsMapCompatibleOn [ρ] inner.allRegions (fun ρ' => if ρ' == ρ then [.loanShr ℓ v_in] else []) A_in <;>
                        simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at h
                      · cases h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                        have hinner := matchRetProjDag?_sound_core krate opaqueAdts Ω mainPairs inner v_in A_in P_in S_in hm
                        have hs1 : ∀ r, (if r == ρ then [AbsProjEntry.loanShr ℓ v_in] else []).isEmpty = false → r ∈ [ρ] := fun r hr => by
                          split at hr; simp [beq_iff_eq.mp ‹_›]; simp at hr
                        exact .sharedUnfold hne hunf.1 hunf.2 hinner
                          (dagAbsMapCompatibleOn_sound hs1 (RetProjDag.entries_in_allRegions hinner).1 hcomp)
              · cases h
            · have heq : ρ = .erased := beq_iff_eq.mp her; subst heq
              cases hc : (!inner.hasBorrows && (τ_b == inner)) <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
              · cases h
              · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc; rcases hc with ⟨hnbi, rfl⟩
                cases hg : Ω.getStaticLoan? ℓ <;> simp only [hg] at h
                · cases h
                · rename_i ty'
                  cases hty : (ty' == τ_b) <;> simp only [hty, Bool.false_eq_true, ↓reduceIte] at h
                  · cases h
                  · have hty' : ty' = τ_b := beq_iff_eq.mp hty; subst ty'
                    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact .sharedStatic hnbi hg
          | _ => simp at h
        | Mut =>
          cases v with
          | borrowMut ℓ v_in =>
            dsimp only at h
            cases hne_b : (ρ == .erased) <;> simp only [hne_b, ↓reduceIte, Bool.false_eq_true] at h
            · have hne : ρ ≠ .erased := fun he => by subst he; simp at hne_b
              cases hbi : inner.hasBorrows <;> simp only [hbi, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              · cases hc : (v_in.isOwnedReturned && !v_in.hasLoans && !v_in.hasBorrows &&
                    dagValMatchesErasedTy krate opaqueAdts 32 v_in inner) <;>
                  simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
                · cases h
                · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
                  simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                  exact .«mut» hne hbi hc.1.1.1 hc.1.1.2 hc.1.2 hc.2
              · cases hcond : (inner.nestedMutShapeOk && !inner.containsRegion ρ && inner.dagNoSelfNestedMut) <;>
                  simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
                · cases h
                · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcond
                  cases v_in with
                  | symB σ τ_sv =>
                    dsimp only at h
                    cases hts : ((τ_sv == inner) && inner.noRefInRef) <;> simp only [hts, Bool.false_eq_true, ↓reduceIte] at h
                    · cases h
                    · simp only [Bool.and_eq_true, beq_iff_eq] at hts
                      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                      rw [hts.1]; exact .refMutNestedSym hne hbi hcond.1.1 hcond.1.2 hcond.2 hts.2
                  | _ =>
                    all_goals
                      dsimp only at h
                      split at h
                      · cases h
                      · rename_i A_in P_in S_in hm
                        split at h
                        · rename_i hcomp
                          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
                          have hinner := matchRetProjDag?_sound_core krate opaqueAdts Ω mainPairs inner _ A_in P_in S_in hm
                          have hs1 : ∀ r, (if r == ρ then [AbsProjEntry.loanMut ℓ inner] else []).isEmpty = false → r ∈ [ρ] := fun r hr => by
                            split at hr; simp [beq_iff_eq.mp ‹_›]; simp at hr
                          exact .refMutNestedVal hne hbi hcond.1.1 hcond.1.2 hcond.2 hinner
                            (dagAbsMapCompatibleOn_sound hs1 (RetProjDag.entries_in_allRegions hinner).1 hcomp)
                        · cases h
            · cases h
          | _ => simp at h
      | adt id rs ts cs trs =>
        cases v with
        | symB σ τ_sv =>
          dsimp only at h
          cases hc : ((τ_sv == SymTy.adt id rs ts cs trs) &&
              (SymTy.adt id rs ts cs trs).flatMut && (SymTy.adt id rs ts cs trs).noRefInRef) <;>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          · cases h
          · simp only [Bool.and_eq_true, beq_iff_eq] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; rw [hc.1.1]; exact .symProj hnb hc.1.2 rfl hc.2
        | _ => simp at h
      | traitType tr aid =>
        cases v with
        | symB σ τ_sv =>
          dsimp only at h
          cases hc : ((τ_sv == SymTy.traitType tr aid) &&
              (SymTy.traitType tr aid).flatMut && (SymTy.traitType tr aid).noRefInRef) <;>
            simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
          · cases h
          · simp only [Bool.and_eq_true, beq_iff_eq] at hc; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩; rw [hc.1.1]; exact .symProj hnb hc.1.2 rfl hc.2
        | _ => simp at h
  termination_by sizeOf τ

  private theorem matchRetProjDagList?_sound_core (krate : Crate) (opaqueAdts : List TypeDeclId)
      (Ω : SymState) (mainPairs : List (RegionVar × AbsId))
      (τs : List SymTy) (vs : List SymVal) (A P : RegionVar → List AbsProjEntry) (S : List (LLBC.Loan × SymTy))
      (h : matchRetProjDagList? krate opaqueAdts Ω mainPairs τs vs = some (A, P, S)) :
      RetProjDagList krate opaqueAdts Ω τs vs A P S := by
    rw [matchRetProjDagList?.eq_def] at h
    cases τs with
    | nil => cases vs with | nil => simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; exact .nil | cons _ _ => simp at h
    | cons t ts =>
      cases vs with
      | nil => simp at h
      | cons v vs' =>
        dsimp only at h
        cases hh : matchRetProjDag? krate opaqueAdts Ω mainPairs t v with
        | none => simp [hh] at h
        | some res1 =>
          rcases res1 with ⟨Ah, Ph, Sh⟩; simp only [hh] at h
          cases ht : matchRetProjDagList? krate opaqueAdts Ω mainPairs ts vs' with
          | none => simp [ht] at h
          | some res2 =>
            rcases res2 with ⟨At, Pt, St⟩; simp only [ht] at h
            cases hcomp : dagAbsMapCompatibleOn t.allRegions (ts.flatMap SymTy.allRegions) Ah At <;>
              simp only [hcomp, Bool.false_eq_true, ↓reduceIte] at h
            · cases h
            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩
              have hh_s := matchRetProjDag?_sound_core krate opaqueAdts Ω mainPairs t v Ah Ph Sh hh
              have ht_s := matchRetProjDagList?_sound_core krate opaqueAdts Ω mainPairs ts vs' At Pt St ht
              exact .cons hh_s ht_s (dagAbsMapCompatibleOn_sound
                (RetProjDag.entries_in_allRegions hh_s).1 (RetProjDagList.entries_in_allRegions ht_s).1 hcomp)
  termination_by sizeOf τs
end

private def mapMOptionDag {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => match f x with | none => none | some y => match mapMOptionDag f xs with | none => none | some ys => some (y :: ys)

private theorem mapMOptionDag_sound {α β : Type} {f : α → Option β} {P : α → β → Prop} (hf : ∀ a b, f a = some b → P a b) :
    ∀ {xs : List α} {ys : List β}, mapMOptionDag f xs = some ys → List.Forall₂ P xs ys
  | [], [], _ => .nil
  | x :: xs, [], h => by
    dsimp only [mapMOptionDag] at h; cases hf1 : f x <;> simp [hf1] at h
    cases hm : mapMOptionDag f xs <;> simp [hm] at h
  | [], _ :: _, h => by simp [mapMOptionDag] at h
  | x :: xs, y :: ys, h => by
    dsimp only [mapMOptionDag] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y' =>
      simp only [hx] at h
      cases hxs : mapMOptionDag f xs with
      | none => simp [hxs] at h
      | some ys' => simp only [hxs, Option.some.injEq, List.cons.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact .cons (hf x y' hx) (mapMOptionDag_sound hf hxs)

private def stripPrefixEntries? : List AbsProjEntry → List AbsProjEntry → Option (List AbsProjEntry)
  | [], es => some es | p :: ps, e :: es => if p == e then stripPrefixEntries? ps es else none | _ :: _, [] => none

private def parsePipeLinks? (ρ : RegionVar) (es : List AbsProjEntry) : Option (List InternalLink) :=
  mapMOptionDag (InternalLink.ofPipeEntry? ρ) es

private def parseOutlLinksFromSuffix (r_short : RegionVar) (outlChildren : RegionVar → List RegionVar)
    (regs : List RegionVar) (info : InferredSigSlots) (rem : List AbsProjEntry) :
    Option (List (RegionVar × List InternalLink)) :=
  let longs := regs.filter (fun rl => (outlChildren rl).contains r_short)
  let rec go : List RegionVar → List AbsProjEntry → Option (List (RegionVar × List InternalLink))
    | [], [] => some [] | [], _ :: _ => none
    | rl :: rls, entries =>
      let n := (info.remEdgeSlotTysFor r_short rl).length
      if entries.length < n then none
      else match parsePipeLinks? r_short (entries.take n) with
        | none => none
        | some links =>
          if links.filterMap (InternalLink.slotTy r_short) != info.remEdgeSlotTysFor r_short rl ||
              !InternalLink.mutBeforeSymProjDag links then none
          else match go rls (entries.drop n) with | none => none | some rest => some ((rl, links) :: rest)
  go longs rem

private def lookupOutlLinks (tbl : List ((RegionVar × RegionVar) × List InternalLink)) (rs rl : RegionVar) :
    List InternalLink := ((tbl.find? (fun p => p.1 == (rs, rl))).map Prod.snd).getD []

private def lookupPipeLinks (tbl : List (RegionVar × List InternalLink)) (ρ : RegionVar) : List InternalLink :=
  ((tbl.find? (fun p => p.1 == ρ)).map Prod.snd).getD []

private def extractPipeLinksEntry? (initRes : InitSymResult) (Ω' : SymState)
    (P_out_ret : RegionVar → List AbsProjEntry) (ρ : RegionVar) : Option (RegionVar × List InternalLink) :=
  match lookupDagAbsId? initRes.pipeAbsIds ρ with
  | none => none
  | some id_p => match Ω'.findAbs? id_p with
    | none => none
    | some A_p => match stripPrefixEntries? (P_out_ret ρ ++ initRes.extEntriesPipe ρ) A_p.entries with
      | none => none
      | some suf => match parsePipeLinks? ρ suf with
        | none => none
        | some links =>
          if links.filterMap (InternalLink.slotTy ρ) != initRes.info.remSlotTysFor ρ ||
              !InternalLink.mutBeforeSymProjDag links then none
          else some (ρ, links)

private def extractOutlLinksTbl? (initRes : InitSymResult) (Ω' : SymState)
    (A_out_ret : RegionVar → List AbsProjEntry) (pipeLinksFn : RegionVar → List InternalLink) :
    List RegionVar → List ((RegionVar × RegionVar) × List InternalLink) →
    Option (List ((RegionVar × RegionVar) × List InternalLink))
  | [], acc => some acc
  | rs :: rest, acc => match lookupDagAbsId? initRes.mainAbsIds rs with
    | none => none
    | some id_m => match Ω'.findAbs? id_m with
      | none => none
      | some A_m =>
        let outlChildren := outlivesChildrenFor initRes.info.sig
        let pre := A_out_ret rs ++ initRes.extEntries rs ++
          (pipeLinksFn rs).flatMap (InternalLink.mainEntries rs) ++
          (outlChildren rs).flatMap (fun rc => (lookupOutlLinks acc rc rs).flatMap (InternalLink.mainEntries rc))
        match stripPrefixEntries? pre A_m.entries with
        | none => none
        | some suf => match parseOutlLinksFromSuffix rs outlChildren initRes.info.sig.activeRegions initRes.info suf with
          | none => none
          | some parsed => extractOutlLinksTbl? initRes Ω' A_out_ret pipeLinksFn rest (acc ++ parsed.map (fun (rl, ls) => ((rs, rl), ls)))

@[reducible] private def mkOutlLinksFn (info : InferredSigSlots)
    (outlTbl : List ((RegionVar × RegionVar) × List InternalLink)) : RegionVar × RegionVar → List InternalLink :=
  fun (rs, rl) => if rl ∈ info.sig.activeRegions && rs ∈ outlivesChildrenFor info.sig rl then lookupOutlLinks outlTbl rs rl else []

def checkFinalSymDag? (krate : Crate) (initRes : InitSymResult) (Ω' : SymState)
    (opaqueAdts : List TypeDeclId := []) : Option (SymState × FinalSymContract) :=
  let info := initRes.info
  if !info.isDag || hasNonRetOuterEnvLoan Ω' || !noLeakedNonRetBorrows Ω' then none
  else match Ω'.getLocal? 0 with
    | some (.live v_ret) =>
      if !v_ret.isOwnedReturned then none
      else match matchRetProjDag? krate opaqueAdts Ω' initRes.mainAbsIds info.sig.output v_ret with
        | none => none
        | some (A_out_ret, P_out_ret, _) =>
          let regs := info.sig.activeRegions; let ni := info.sig.nestedInnerRegions
          let outlChildren := outlivesChildrenFor info.sig
          if !info.sig.output.allRegions.all (fun ρ =>
              ((A_out_ret ρ).isEmpty || info.outlivesDagOrder.contains ρ) &&
              ((P_out_ret ρ).isEmpty || ni.contains ρ)) then none
          else match mapMOptionDag (extractPipeLinksEntry? initRes Ω' P_out_ret) ni with
          | none => none
          | some pipeLinksList =>
            let pipeLinksFn := lookupPipeLinks pipeLinksList
            match extractOutlLinksTbl? initRes Ω' A_out_ret pipeLinksFn info.outlivesDagOrder.reverse [] with
            | none => none
            | some outlTbl =>
              let outlLinksFn := mkOutlLinksFn info outlTbl
              let pipeEntriesFn := finalPipeEntries initRes P_out_ret pipeLinksFn
              let mainEntriesFn := finalMainEntries initRes A_out_ret pipeLinksFn outlLinksFn
              if Ω'.abs != buildDagAbsList info initRes.mainAbsIds initRes.pipeAbsIds pipeEntriesFn mainEntriesFn false then none
              else if !ni.all (fun ρ =>
                  (pipeLinksFn ρ).filterMap (InternalLink.slotTy ρ) == info.remSlotTysFor ρ &&
                  InternalLink.mutBeforeSymProjDag (pipeLinksFn ρ)) then none
              else if !regs.all (fun rl => (outlChildren rl).all (fun rs =>
                  (outlLinksFn (rs, rl)).filterMap (InternalLink.slotTy rs) == info.remEdgeSlotTysFor rs rl &&
                  InternalLink.mutBeforeSymProjDag (outlLinksFn (rs, rl)))) then none
              else if !info.outlivesDagOrder.all (fun ρ_ret =>
                  ni.all (fun ρ_p => dagRetEntriesDisjLinks (A_out_ret ρ_ret) (pipeLinksFn ρ_p)) &&
                  regs.all (fun rl => (outlChildren rl).all (fun rs =>
                    dagRetEntriesDisjLinks (A_out_ret ρ_ret) (outlLinksFn (rs, rl))))) then none
              else some (mkFinalSymState info initRes.mainAbsIds initRes.pipeAbsIds v_ret Ω'.staticLoans pipeEntriesFn mainEntriesFn,
                         mkFinalSymContract v_ret info initRes.mainAbsIds initRes.pipeAbsIds pipeEntriesFn mainEntriesFn)
    | _ => none

private theorem lookupPipeLinks_eq_nil_of_not_mem (ni : List RegionVar)
    (pipeLinksList : List (RegionVar × List InternalLink))
    (hall : List.Forall₂ (fun r p => p.1 = r) ni pipeLinksList)
    {ρ : RegionVar} (hnm : ρ ∉ ni) : lookupPipeLinks pipeLinksList ρ = [] := by
  dsimp only [lookupPipeLinks]
  cases hf : pipeLinksList.find? (fun p => p.1 == ρ) with
  | none => rfl
  | some p =>
    have hpmem := List.mem_of_find?_eq_some hf
    have hpeq : p.1 = ρ := beq_iff_eq.mp (List.find?_some (p := fun (q : RegionVar × List InternalLink) => q.1 == ρ) hf)
    have hmem_fst : ρ ∈ pipeLinksList.map Prod.fst := hpeq ▸ List.mem_map_of_mem hpmem
    exfalso; apply hnm; clear hnm hf hpmem hpeq
    induction hall with
    | nil => simp at hmem_fst
    | @cons a b xs ys hab _ ih =>
      simp only [List.map_cons, List.mem_cons] at hmem_fst
      rcases hmem_fst with rfl | htl
      · rw [← hab]; exact .head _
      · exact .tail _ (ih htl)

private theorem extractPipeLinksEntry?_fst {initRes : InitSymResult} {Ω' : SymState}
    {P_out_ret : RegionVar → List AbsProjEntry} {r : RegionVar} {p : RegionVar × List InternalLink}
    (h : extractPipeLinksEntry? initRes Ω' P_out_ret r = some p) : p.1 = r := by
  dsimp only [extractPipeLinksEntry?] at h
  cases h1 : lookupDagAbsId? initRes.pipeAbsIds r with
  | none => simp only [h1] at h; cases h
  | some id_p =>
    simp only [h1] at h
    cases h2 : Ω'.findAbs? id_p with
    | none => simp only [h2] at h; cases h
    | some A_p =>
      simp only [h2] at h
      cases h3 : stripPrefixEntries? (P_out_ret r ++ initRes.extEntriesPipe r) A_p.entries with
      | none => simp only [h3] at h; cases h
      | some suf =>
        simp only [h3] at h
        cases h4 : parsePipeLinks? r suf with
        | none => simp only [h4] at h; cases h
        | some links =>
          simp only [h4] at h
          cases hif : (links.filterMap (InternalLink.slotTy r) != initRes.info.remSlotTysFor r ||
              !InternalLink.mutBeforeSymProjDag links) with
          | true => simp only [hif, ↓reduceIte] at h; cases h
          | false => simp only [hif, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h; subst h; rfl

theorem checkFinalSymDag?_sound {krate : Crate} {initRes : InitSymResult} {Ω' Ω_fin : SymState}
    {opaqueAdts : List TypeDeclId} {contract : FinalSymContract}
    (h : checkFinalSymDag? krate initRes Ω' opaqueAdts = some (Ω_fin, contract)) :
    FinalSymDag krate initRes Ω' opaqueAdts Ω_fin contract := by
  dsimp only [checkFinalSymDag?] at h
  cases hpre : (!initRes.info.isDag || hasNonRetOuterEnvLoan Ω' || !noLeakedNonRetBorrows Ω') <;>
    simp only [hpre, ↓reduceIte, Bool.false_eq_true] at h
  · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hpre
    rcases hpre with ⟨⟨hdag, hclean_env⟩, hclean_bor⟩
    cases hloc : Ω'.getLocal? 0 with
    | none => simp [hloc] at h
    | some slot =>
      cases slot with
      | dead _ => simp [hloc] at h
      | live v_ret =>
        simp only [hloc] at h
        cases hown : v_ret.isOwnedReturned with
        | false => simp [hown] at h
        | true =>
          simp only [hown, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hret_proj : matchRetProjDag? krate opaqueAdts Ω' initRes.mainAbsIds initRes.info.sig.output v_ret with
          | none => simp [hret_proj] at h
          | some retR =>
            rcases retR with ⟨A_out_ret, P_out_ret, S_ret⟩; simp only [hret_proj] at h
            cases hsc : initRes.info.sig.output.allRegions.all (fun ρ =>
                ((A_out_ret ρ).isEmpty || initRes.info.outlivesDagOrder.contains ρ) &&
                ((P_out_ret ρ).isEmpty || initRes.info.sig.nestedInnerRegions.contains ρ)) with
            | false => simp only [hsc, Bool.not_false, ↓reduceIte] at h; cases h
            | true =>
              simp only [hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              cases hpipe_m : mapMOptionDag (extractPipeLinksEntry? initRes Ω' P_out_ret) initRes.info.sig.nestedInnerRegions with
              | none => simp [hpipe_m] at h
              | some pipeLinksList =>
                simp only [hpipe_m] at h
                cases houtl_m : extractOutlLinksTbl? initRes Ω' A_out_ret
                    (lookupPipeLinks pipeLinksList) initRes.info.outlivesDagOrder.reverse [] with
                | none => simp [houtl_m] at h
                | some outlTbl =>
                  simp only [houtl_m] at h
                  cases habs_b : (Ω'.abs != buildDagAbsList initRes.info initRes.mainAbsIds initRes.pipeAbsIds
                      (finalPipeEntries initRes P_out_ret (lookupPipeLinks pipeLinksList))
                      (finalMainEntries initRes A_out_ret (lookupPipeLinks pipeLinksList) (mkOutlLinksFn initRes.info outlTbl)) false) with
                  | true => simp [habs_b] at h
                  | false =>
                    simp only [habs_b, Bool.false_eq_true, ↓reduceIte] at h
                    cases hpipe_all : (initRes.info.sig.nestedInnerRegions.all fun ρ =>
                        (lookupPipeLinks pipeLinksList ρ).filterMap (InternalLink.slotTy ρ) ==
                          initRes.info.remSlotTysFor ρ &&
                        InternalLink.mutBeforeSymProjDag (lookupPipeLinks pipeLinksList ρ)) with
                    | false => simp [hpipe_all] at h
                    | true =>
                      simp only [hpipe_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                      cases houtl_all : (initRes.info.sig.activeRegions.all fun rl =>
                          (outlivesChildrenFor initRes.info.sig rl).all fun rs =>
                            (mkOutlLinksFn initRes.info outlTbl (rs, rl)).filterMap (InternalLink.slotTy rs) ==
                              initRes.info.remEdgeSlotTysFor rs rl &&
                            InternalLink.mutBeforeSymProjDag (mkOutlLinksFn initRes.info outlTbl (rs, rl))) with
                      | false => simp [houtl_all] at h
                      | true =>
                        simp only [houtl_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                        cases hdisj_all : (initRes.info.outlivesDagOrder.all fun ρ_ret =>
                            initRes.info.sig.nestedInnerRegions.all (fun ρ_p =>
                              dagRetEntriesDisjLinks (A_out_ret ρ_ret) (lookupPipeLinks pipeLinksList ρ_p)) &&
                            initRes.info.sig.activeRegions.all (fun rl => (outlivesChildrenFor initRes.info.sig rl).all (fun rs =>
                              dagRetEntriesDisjLinks (A_out_ret ρ_ret) (mkOutlLinksFn initRes.info outlTbl (rs, rl))))) with
                        | false => simp [hdisj_all] at h
                        | true =>
                          simp only [hdisj_all, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                            Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨rfl, rfl⟩
                          have hret_s := matchRetProjDag?_sound_core krate opaqueAdts Ω' initRes.mainAbsIds _ _ _ _ _ hret_proj
                          have hregs := RetProjDag.entries_in_allRegions hret_s
                          have hA_scope : ∀ ρ, (A_out_ret ρ).isEmpty = false → ρ ∈ initRes.info.outlivesDagOrder := fun ρ hne => by
                            have h1 := List.all_eq_true.mp hsc ρ (hregs.1 ρ hne); simp only [Bool.and_eq_true, Bool.or_eq_true, hne] at h1
                            exact List.contains_iff_mem.mp (h1.1.resolve_left (by decide))
                          have hP_scope : ∀ ρ, (P_out_ret ρ).isEmpty = false → ρ ∈ initRes.info.sig.nestedInnerRegions := fun ρ hne => by
                            have h1 := List.all_eq_true.mp hsc ρ (hregs.2 ρ hne); simp only [Bool.and_eq_true, Bool.or_eq_true, hne] at h1
                            exact List.contains_iff_mem.mp (h1.2.resolve_left (by decide))
                          have hall := mapMOptionDag_sound (f := extractPipeLinksEntry? initRes Ω' P_out_ret)
                            (P := fun r p => p.1 = r) (fun r p hp => extractPipeLinksEntry?_fst hp) hpipe_m
                          have hpipe_nil : ∀ ρ, ρ ∉ initRes.info.sig.nestedInnerRegions → lookupPipeLinks pipeLinksList ρ = [] :=
                            fun ρ hnm => lookupPipeLinks_eq_nil_of_not_mem _ _ hall hnm
                          have hdisj_nil : ∀ ls, dagRetEntriesDisjLinks [] ls = true := fun ls => by
                            simp only [dagRetEntriesDisjLinks, List.flatMap_nil, List.filterMap_nil, List.contains_nil, Bool.not_false, List.all_eq_true]
                            intro lk _; cases lk <;> rfl
                          have hdisj_pipe : ∀ ρ_ret ρ_p, dagRetEntriesDisjLinks (A_out_ret ρ_ret) (lookupPipeLinks pipeLinksList ρ_p) = true := fun ρ_ret ρ_p => by
                            by_cases hr : (A_out_ret ρ_ret).isEmpty = true
                            · rw [List.isEmpty_iff.mp hr]; exact hdisj_nil _
                            · by_cases hp : ρ_p ∈ initRes.info.sig.nestedInnerRegions
                              · have h1 := List.all_eq_true.mp hdisj_all ρ_ret (hA_scope ρ_ret (Bool.eq_false_iff.mpr hr))
                                simp only [Bool.and_eq_true, List.all_eq_true] at h1; exact h1.1 ρ_p hp
                              · simp [dagRetEntriesDisjLinks, hpipe_nil ρ_p hp]
                          have hdisj_outl : ∀ ρ_ret rs rl, dagRetEntriesDisjLinks (A_out_ret ρ_ret) (mkOutlLinksFn initRes.info outlTbl (rs, rl)) = true := fun ρ_ret rs rl => by
                            by_cases hr : (A_out_ret ρ_ret).isEmpty = true
                            · rw [List.isEmpty_iff.mp hr]; exact hdisj_nil _
                            · by_cases ho : rl ∈ initRes.info.sig.activeRegions ∧ rs ∈ outlivesChildrenFor initRes.info.sig rl
                              · have h1 := List.all_eq_true.mp hdisj_all ρ_ret (hA_scope ρ_ret (Bool.eq_false_iff.mpr hr))
                                simp only [Bool.and_eq_true, List.all_eq_true] at h1; exact h1.2 rl ho.1 rs ho.2
                              · simp [dagRetEntriesDisjLinks, mkOutlLinksFn, ho]
                          refine FinalSymDag.mk hdag hclean_env hclean_bor hloc hown hret_s hA_scope hP_scope
                            (fun ρ hρ => by have h1 := List.all_eq_true.mp hpipe_all ρ hρ; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1)
                            hpipe_nil
                            (fun ρ hρ => by have h1 := List.all_eq_true.mp hpipe_all ρ hρ; simp only [Bool.and_eq_true] at h1; exact h1.2)
                            (fun rl hrl rs hrs => by have h1 := List.all_eq_true.mp (List.all_eq_true.mp houtl_all rl hrl) rs hrs; simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1)
                            (fun rs rl hnot => by simp [mkOutlLinksFn, hnot])
                            (fun rl hrl rs hrs => by have h1 := List.all_eq_true.mp (List.all_eq_true.mp houtl_all rl hrl) rs hrs; simp only [Bool.and_eq_true] at h1; exact h1.2)
                            hdisj_pipe hdisj_outl (by simpa [bne_iff_ne] using habs_b) rfl rfl
  · cases h

/-! ### `<Ty as Destruct>::drop_glue(*mut Ty)` Entry & Exit (`InitSymDropGlue`, `FinalSymDropGlue`) -/

structure InitSymDropGlue (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal) (Ω₀ : SymState) : Prop where
  initNonBot : v_init.hasNoBot = true
  retBot     : Ω₀.getLocal? 0 = some (.live (.bot .unit))
  argPtrInit : Ω₀.getLocal? 1 = some (.live (.borrowMut ptrLoan v_init))

structure FinalSymDropGlue (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal) (Ω' : SymState) : Prop where
  cleanEnv        : hasNonRetOuterEnvLoan Ω' = false
  noLeakedBorrows : noLeakedDropGlueBorrows Ω' = true
  retUnit         : ∃ v_ret, Ω'.getLocal? 0 = some (.live v_ret) ∧
                      (v_ret == .tuple [] || match v_ret with | .sym _ t => t == .tuple [] | _ => false) = true ∧
                      v_ret.isOwnedReturned = true ∧ v_ret.hasLoans = false ∧ v_ret.hasBorrows = false
  targetBot       : Ω'.getLocal? 1 = some (.live (.borrowMut ptrLoan (.bot ty)))
  innerLoansEnded : ∀ ℓ ∈ loansInVal v_init, Ω'.getStaticLoan? ℓ = none → ¬ Ω'.containsLoan ℓ
  noPendingAbs    : ∀ A ∈ Ω'.abs, A.hasNoLoans = true

def checkFinalSymDropGlue? (ty : SymTy) (ptrLoan : LLBC.Loan) (v_init : SymVal) (Ω' : SymState) : Bool :=
  !hasNonRetOuterEnvLoan Ω' && noLeakedDropGlueBorrows Ω' &&
  (match Ω'.getLocal? 0 with
   | some (.live v_ret) =>
     (v_ret == .tuple [] || match v_ret with | .sym _ t => t == .tuple [] | _ => false) &&
     v_ret.isOwnedReturned && !v_ret.hasLoans && !v_ret.hasBorrows
   | _ => false) &&
  (Ω'.getLocal? 1 == some (.live (.borrowMut ptrLoan (.bot ty)))) &&
  (loansInVal v_init).all (fun ℓ => (Ω'.getStaticLoan? ℓ).isSome || !Ω'.allLoans.contains ℓ) &&
  Ω'.abs.all RegionAbs.hasNoLoans

theorem checkFinalSymDropGlue?_sound {ty : SymTy} {ptrLoan : LLBC.Loan} {v_init : SymVal}
    {Ω' : SymState} (h : checkFinalSymDropGlue? ty ptrLoan v_init Ω' = true) :
    FinalSymDropGlue ty ptrLoan v_init Ω' := by
  simp only [checkFinalSymDropGlue?, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hclean, hbor⟩, hret⟩, hbot⟩, hloans⟩, habs⟩
  have hret' : ∃ v_ret, Ω'.getLocal? 0 = some (.live v_ret) ∧
      (v_ret == .tuple [] || match v_ret with | .sym _ t => t == .tuple [] | _ => false) = true ∧
      v_ret.isOwnedReturned = true ∧ v_ret.hasLoans = false ∧ v_ret.hasBorrows = false := by
    cases h0 : Ω'.getLocal? 0 with
    | none => simp [h0] at hret
    | some slot => cases slot with
      | dead _ => simp [h0] at hret
      | live v_ret =>
        simp only [h0, Bool.and_eq_true, Bool.not_eq_true'] at hret
        exact ⟨v_ret, rfl, hret.1.1.1, hret.1.1.2, hret.1.2, hret.2⟩
  refine ⟨hclean, hbor, hret', hbot, fun ℓ hℓ hstat hcon => ?_, habs⟩
  have hmem := (mem_allLoans_iff_containsLoan Ω' ℓ).mpr hcon
  have hnot := hloans ℓ hℓ; rw [hstat, List.contains_iff_mem.mpr hmem] at hnot; cases hnot

end FinalSymDagSection

/-! ## Section 6: Kernel-Reduced Sanity Checks -/

section SanityChecks

private abbrev u64Sym : SymTy := .scalar (.Integer (.Unsigned .U64))
private abbrev boolSym : SymTy := .scalar .Bool
private abbrev r0 : RegionVar := .free 0
private abbrev r1 : RegionVar := .free 1
private abbrev u64LLBC : MiniRust.LLBC.Reg.Ty := .Scalar (.Integer (.Unsigned .U64))
private abbrev boolLLBC : MiniRust.LLBC.Reg.Ty := .Scalar .Bool

private def emptyTestCrate : MiniRust.LLBC.Reg.Crate :=
  { crateName := "dag_sig_test", targets := [], typeDecls := #[], funDecls := #[],
    globalDecls := #[], traitDecls := #[], traitImpls := #[] }

private def chooseOutlivesFd : MiniRust.LLBC.Reg.FunDecl :=
  { id := 0, itemMeta := { name := "choose_outlives", shortName := "choose_outlives" }
    generics :=
      { numRegions := 2
        regionsOutlive := [(.Var { depth := 0, id := 0, isFree := true },
                            .Var { depth := 0, id := 1, isFree := true })] }
    signature :=
      { inputs := [boolLLBC, .Ref u64LLBC .Mut (.Var { depth := 0, id := 0, isFree := true }),
                            .Ref u64LLBC .Mut (.Var { depth := 0, id := 1, isFree := true })]
        output := .Ref u64LLBC .Mut (.Var { depth := 0, id := 1, isFree := true }) }
    body := some
      { argCount := 3
        locals := [ { index := 0, ty := .Ref u64LLBC .Mut (.Var { depth := 0, id := 1, isFree := true }) }
                  , { index := 1, ty := boolLLBC }
                  , { index := 2, ty := .Ref u64LLBC .Mut (.Var { depth := 0, id := 0, isFree := true }) }
                  , { index := 3, ty := .Ref u64LLBC .Mut (.Var { depth := 0, id := 1, isFree := true }) }
                  , { index := 4, ty := u64LLBC } ]
        body := { statements := [.Return] } } }

private def assocTypeFd : MiniRust.LLBC.Reg.FunDecl :=
  { id := 1, itemMeta := { name := "assoc_id", shortName := "assoc_id" }
    generics := { numTypes := 1, numTraitClauses := 1 }
    signature :=
      { inputs := [.TraitType ⟨.Clause { depth := 0, id := 0 }, 0, ⟨[], [], [], []⟩⟩ 0 ⟨[], [], [], []⟩]
        output := .TraitType ⟨.Clause { depth := 0, id := 0 }, 0, ⟨[], [], [], []⟩⟩ 0 ⟨[], [], [], []⟩ } }

private example : PolyFnITreeModel EmptyE emptyTestCrate assocTypeFd :=
  fun _ _ _ d x =>
    have h : ParamTuple emptyTestCrate assocTypeFd _ _ d =
        ReturnAndBackTuple EmptyE emptyTestCrate assocTypeFd _ _ d := by cbv
    pure (cast h x)

private example :
    let vecDecl : MiniRust.LLBC.Reg.TypeDecl :=
      { id := 0, itemMeta := { name := "alloc::vec::Vec", shortName := "Vec", diagnosticItem? := some "Vec" }
        generics := {}, kind := .Opaque, layouts := [], monoLayouts := [] }
    let vecCrate : MiniRust.LLBC.Reg.Crate := { emptyTestCrate with typeDecls := #[some vecDecl] }
    let d : TraitClauseDict EmptyE vecCrate (fun _ => Nat) (fun _ => 0) (fun _ => default) :=
      TraitClauseDict.ofAssoc (assocTy := fun _ => String)
    evalHiCarrier vecCrate assocTypeFd (fun _ => Nat) (fun _ => 0) d (.adt 0 [] [u64Sym] [] []) = List U64 ∧
    evalHiCarrier vecCrate assocTypeFd (fun _ => Nat) (fun _ => 0) d (.traitType (.clause 0) 0) = String := by
  intro vecDecl vecCrate d
  refine ⟨?_, ?_⟩
  · simp only [evalHiCarrier]; rw [evalHiCarrierCore.eq_def]
    have htd : (vecCrate.typeDecls[0]?).join = some vecDecl := rfl
    have hvis : isVecTypeDecl vecCrate vecDecl = true := rfl
    simp only [htd, hvis, ↓reduceIte, List.attach_cons, List.attach_nil, List.map_cons, List.map_nil, List.headD_cons]
    rw [evalHiCarrierCore.eq_def]
  · rw [evalHiCarrier_traitType_clause 0 0 (d := d) rfl]; rfl

private example :
    (mkInitSymResult? emptyTestCrate chooseOutlivesFd).isSome = true ∧
    (match mkInitSymResult? emptyTestCrate chooseOutlivesFd with
     | some res =>
       res.info.outlivesDagOrder = [r0, r1] ∧
       res.state.getLocal? 0 = some (.live (.bot (.ref r1 u64Sym .Mut))) ∧
       res.state.getLocal? 4 = some (.dead u64Sym) ∧ res.state.abs.length = 2
     | none => False) := by cbv

private def testChooseFinal : Bool :=
  match mkInitSymResult? emptyTestCrate chooseOutlivesFd with
  | some initRes =>
    let Ω' : SymState :=
      { locals := ((∅ : Std.ExtTreeMap LocalId LocalSlot compare)
          |>.insert 0 (.live (.borrowMut 99 (.sym 99 u64Sym)))
          |>.insert 1 (.live (.bot boolSym))
          |>.insert 2 (.live (.bot (.ref r0 u64Sym .Mut)))
          |>.insert 3 (.live (.bot (.ref r1 u64Sym .Mut)))
          |>.insert 4 (.dead u64Sym))
        anons := ∅, staticLoans := ∅
        abs :=
          [ { id := 0, regions := [r0], parents := [1]
              entries := initRes.extEntries r0 ++ [.loanMut 50 u64Sym], canEnd := false },
            { id := 1, regions := [r1], parents := []
              entries := [.loanMut 99 u64Sym] ++ initRes.extEntries r1 ++ [.borrowMut 50 (.ignored u64Sym)], canEnd := false } ] }
    match checkFinalSymDag? emptyTestCrate initRes Ω' with
    | some (_, contract) =>
      contract.retVal == .borrowMut 99 (.sym 99 u64Sym) && contract.backClosures.length == 2
    | none => false
  | none => false

private example : testChooseFinal = true := by cbv

private def dupShrFd : MiniRust.LLBC.Reg.FunDecl :=
  let r0LLBC : MiniRust.LLBC.Reg.Region := .Var { depth := 0, id := 0, isFree := true }
  let shrU64 : MiniRust.LLBC.Reg.Ty := .Ref u64LLBC .Shared r0LLBC
  { id := 2, itemMeta := { name := "dup_shr", shortName := "dup_shr" }
    generics := { numRegions := 1 }
    signature :=
      { inputs := [shrU64]
        output := .Adt ⟨0, ⟨[shrU64, shrU64], [], [], []⟩, some (.Tuple 2)⟩ } }

private example :
    match mkInitSymResult? emptyTestCrate dupShrFd with
    | some initRes =>
      let ret := SymVal.tuple [.borrowShr 2 u64Sym, .borrowShr 2 u64Sym]
      let Ω' : SymState :=
        { locals := ((∅ : Std.ExtTreeMap LocalId LocalSlot compare)
            |>.insert 0 (.live ret)
            |>.insert 1 (.live (.bot (.ref r0 u64Sym .Shared))))
          anons := ∅, staticLoans := ∅
          abs := [ { id := 0, regions := [r0], parents := []
                     entries := [.loanShr 2 (.sym 1 u64Sym)] ++ initRes.extEntries r0, canEnd := false } ] }
      match checkFinalSymDag? emptyTestCrate initRes Ω' with
      | some (_, contract) => contract.retVal == ret && contract.backClosures.length == 1
      | none => false
    | none => false := by cbv

private example :
    let v_init : SymVal := .tuple [.sym 1 u64Sym, .borrowMut 7 (.sym 2 u64Sym)]
    let Ω' : SymState :=
      { locals := ((∅ : Std.ExtTreeMap LocalId LocalSlot compare)
          |>.insert 0 (.live .unit)
          |>.insert 1 (.live (.borrowMut 3 (.bot (.tuple [u64Sym, .ref r0 u64Sym .Mut])))))
        anons := ∅, staticLoans := ∅, abs := [] }
    checkFinalSymDropGlue? (.tuple [u64Sym, .ref r0 u64Sym .Mut]) 3 v_init Ω' = true := by cbv

end SanityChecks

/-! ## Section 11: Computable `ProjSlotTyCoherent` Post-State Guard -/

/-- Collect all `(σ, τ)` pairs of `.symB σ τ` sub-values inside `v`. -/
def symBPairsInVal : SymVal → List (SymId × SymTy)
  | .symB σ τ => [(σ, τ)]
  | .box inner | .borrowMut _ inner | .loanShr _ inner => symBPairsInVal inner
  | .tuple fs | .variant _ _ _ fs | .array _ fs | .slice _ fs =>
    fs.attach.flatMap fun ⟨f, hf⟩ =>
      have := list_mem_sizeOf_lt hf
      symBPairsInVal f
  | _ => []
termination_by v => sizeOf v

/-- Collect all `(σ, r, τ)` projector-slot triples in `Ω` (from `.projLoans`/`.projBorrows`/`.symProj`
    entries in `Ω.abs` and `.symB σ τ` values in `locals`/`anons`/`abs`). -/
def projTriplesOfState (Ω : SymState) : List (SymId × RegionVar × SymTy) :=
  let fromAbsEntries := Ω.abs.flatMap fun A => A.entries.flatMap fun
    | .projLoans σ τ rs | .projBorrows σ τ rs | .symProj σ τ rs _ => rs.map (σ, ·, τ)
    | .borrowMut _ v | .loanShr _ v =>
      (symBPairsInVal v).flatMap fun (σ, τ) => τ.allRegions.map (σ, ·, τ)
    | _ => []
  let fromLocals := Ω.locals.toList.flatMap fun (_, s) =>
    match s with
    | .dead _ => []
    | .live v => (symBPairsInVal v).flatMap fun (σ, τ) => τ.allRegions.map (σ, ·, τ)
  let fromAnons := Ω.anons.toList.flatMap fun (_, v) =>
    (symBPairsInVal v).flatMap fun (σ, τ) => τ.allRegions.map (σ, ·, τ)
  fromAbsEntries ++ fromLocals ++ fromAnons

/-- Computable post-state `ProjSlotTyCoherent` guard ensuring any two projector/`.symB` occurrences
    of `(σ, r)` in `Ω` with `eqReg τ₁ τ₂ = true` agree on `giveBackSlotTy? [r]`. -/
def checkProjSlotTyCoherentWith (eqReg : SymTy → SymTy → Bool) (Ω : SymState) : Bool :=
  let ts := projTriplesOfState Ω
  ts.all fun (σ₁, r₁, τ₁) =>
    ts.all fun (σ₂, r₂, τ₂) =>
      !(σ₁ == σ₂ && r₁ == r₂ && eqReg τ₁ τ₂) ||
      (τ₁.giveBackSlotTy? [r₁] == τ₂.giveBackSlotTy? [r₂])

end Aeneas.Sym
