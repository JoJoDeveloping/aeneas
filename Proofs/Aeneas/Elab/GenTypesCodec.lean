import Proofs.Aeneas.Elab.GenTypesDecoder
import Proofs.Aeneas.Sym.SemanticsITreeCore

/-!
# ADT Classification & Universal `CrateAdtMap` / `CrateAdtCodec` (`Aeneas.Elab.GenTypesCodec`)

Classifies `MiniRust.LLBC.Crate` `TypeDecl`s into builtin/stdlib opaque containers vs user
transparent `Struct`s, `Enum`s, and `Box`/`Vec`-recursive ADTs, and synthesizes
`mkCrateAdtCarrierMap` + `mkCrateAdtCodec` with **kernel-proved** round-trip laws.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Aeneas.Elab

open MiniRust.LLBC (
  TypeDeclId FunDeclId GlobalDeclId TraitDeclId TraitImplId VariantId FieldId
  LocalId BbId TypeVarId ConstVarId TraitClauseId AssocTypeId AssocConstId MethodId
  IntTy UIntTy IntegerTy IntegerValue ScalarTy TargetInfo RefKind BuiltinTy DbVar
  OverflowMode BinOp BorrowKind BuiltinFunId NullOp DropKind ItemMeta MarkerTraits
  GlobalReloc RawDiscriminator RawReprOptions RuntimeChecks
  RawReprAlgorithm RawAlignmentModifier
)
open MiniRust.LLBC.Reg
open Aeneas.Sym
open Aeneas.Std
open Aeneas.ITree
open _root_.ITree (Effect ITree)

section CrateAdtMapAndCodec

/-- Recognition of `alloc::boxed::Box`. -/
def isBoxTypeDecl (krate : Crate) (td : TypeDecl) : Bool :=
  td.itemMeta.langItem == some "OwnedBox" ||
  td.itemMeta.langItem == some "owned_box" ||
  (isRealAllocItem krate td.itemMeta && td.itemMeta.shortName == "Box") ||
  (!td.itemMeta.isLocal && td.itemMeta.name == "alloc::boxed::Box")

/-- Recognition of packed structs/enums. -/
def isCratePackedTypeDecl (td : TypeDecl) : Bool :=
  td.layouts.any (fun (_, lay) =>
    match lay.repr.alignModif with | some (.Pack _) => true | _ => false) ||
  td.monoLayouts.any (fun (_, ls) =>
    ls.any (fun (_, lay) =>
      match lay.repr.alignModif with | some (.Pack _) => true | _ => false))

/-- Recognition of builtin/stdlib opaque or ZST container `TypeDecl`s. -/
def isCrateOpaqueOrBuiltinAdt (krate : Crate) (td : TypeDecl) : Bool :=
  isVecTypeDecl krate td ||
  isArcTypeDecl krate td ||
  isCellTypeDecl krate td ||
  isSpinMutexTypeDecl krate td ||
  isBoxTypeDecl krate td ||
  td.itemMeta.langItem == some "UnsafeCell" ||
  td.itemMeta.langItem == some "unsafe_cell" ||
  td.itemMeta.langItem == some "UnsafePinned" ||
  td.itemMeta.langItem == some "unsafe_pinned" ||
  td.itemMeta.langItem == some "phantom_data" ||
  td.itemMeta.langItem == some "ManualDrop" ||
  td.itemMeta.langItem == some "manual_drop" ||
  td.itemMeta.langItem == some "MaybeUninit" ||
  td.itemMeta.langItem == some "maybe_uninit" ||
  (!td.itemMeta.isLocal &&
    (td.itemMeta.name == "core::cell::UnsafeCell" ||
     td.itemMeta.name == "core::pin::UnsafePinned" ||
     td.itemMeta.name == "core::marker::PhantomData" ||
     td.itemMeta.name == "core::ptr::non_null::NonNull" ||
     td.itemMeta.name == "core::ptr::unique::Unique" ||
     td.itemMeta.name == "alloc::raw_vec::RawVec" ||
     td.itemMeta.name == "alloc::raw_vec::RawVecInner" ||
     td.itemMeta.name == "alloc::alloc::Global" ||
     td.itemMeta.name == "core::mem::manually_drop::ManuallyDrop" ||
     td.itemMeta.name == "core::mem::maybe_uninit::MaybeUninit")) ||
  isCratePackedTypeDecl td ||
  match td.kind with | .Struct _ | .Enum _ => false | _ => true

/-- Classification of a `TypeDecl` in `MiniRust.LLBC.Crate`. -/
inductive AdtClass where
  | builtinVec
  | builtinArc
  | builtinCell
  | builtinSpinMutex
  | builtinBox
  | builtinOpaque (reason : String)
  | userStruct (fields : List FieldDecl) (isRecursive : Bool)
  | userEnum (variants : List VariantDecl) (isRecursive : Bool)
  deriving Repr

private def collectAdtRefsTy (fuel : Nat) (acc : List TypeDeclId) : MiniRust.LLBC.Reg.Ty → List TypeDeclId
  | t =>
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      match t with
      | .Array e _ | .Slice e | .Ref e _ _ | .RawPtr e _ | .Pattern e _ | .PtrMetadata e =>
        collectAdtRefsTy fuel' acc e
      | .Adt r =>
        let acc' := if acc.contains r.id then acc else r.id :: acc
        r.generics.types.foldl (fun a e => collectAdtRefsTy fuel' a e) acc'
      | _ => acc

private def directAdtRefsOfDecl (td : TypeDecl) : List TypeDeclId :=
  match td.kind with
  | .Struct fields => fields.foldl (fun acc f => collectAdtRefsTy 32 acc f.ty) []
  | .Enum variants =>
    variants.foldl (fun acc vd => vd.fields.foldl (fun a f => collectAdtRefsTy 32 a f.ty) acc) []
  | _ => []

private def adtReaches (krate : Crate) (target : TypeDeclId) :
    Nat → List TypeDeclId → List TypeDeclId → Bool
  | 0, _, _ => false
  | _, [], _ => false
  | fuel + 1, id :: rest, visited =>
    if id == target then true
    else if visited.contains id then adtReaches krate target fuel rest visited
    else
      let next := match (krate.typeDecls[id]?).join with
        | some td => directAdtRefsOfDecl td
        | none => []
      adtReaches krate target fuel (next ++ rest) (id :: visited)

/-- Return `true` iff `TypeDecl` `id` can reach itself through its fields (including `Box`/`Vec`). -/
def isAdtRecursive (krate : Crate) (id : TypeDeclId) : Bool :=
  match (krate.typeDecls[id]?).join with
  | none => false
  | some td => adtReaches krate id (krate.typeDecls.size + 4) (directAdtRefsOfDecl td) []

/-- Classify a `TypeDecl` as builtin/stdlib opaque vs user transparent `Struct`/`Enum`. -/
def classifyAdtTypeDecl (krate : Crate) (td : TypeDecl) : AdtClass :=
  if isVecTypeDecl krate td then .builtinVec
  else if isArcTypeDecl krate td then .builtinArc
  else if isCellTypeDecl krate td then .builtinCell
  else if isSpinMutexTypeDecl krate td then .builtinSpinMutex
  else if isBoxTypeDecl krate td then .builtinBox
  else if isCrateOpaqueOrBuiltinAdt krate td then .builtinOpaque td.itemMeta.name
  else
    match td.kind with
    | .Struct fields => .userStruct fields (isAdtRecursive krate td.id)
    | .Enum variants => .userEnum variants (isAdtRecursive krate td.id)
    | _ => .builtinOpaque td.itemMeta.name

/-- Canonical `Type 0` carrier for non-recursive `Enum`s indexed by `Fin vs.length`. -/
def EnumCarrier (vs : List Type) : Type :=
  Σ i : Fin vs.length, vs[i]

/-- Canonical `Type 0` inductive carrier for recursive `Struct`/`Enum` ADTs (`Box`/`Vec`-recursive). -/
inductive CrateRecCarrier (argCarriers : List Type) : Type where
  | bool (b : Bool)
  | uint (uty : UIntTy) (u : UScalar 64 uty)
  | sint (ity : IntTy) (i : IScalar 64 ity)
  | char (c : Char)
  | usize (u : Usize)
  | float (f : Float)
  | unit
  | never (e : Empty)
  | arg (i : Fin argCarriers.length) (val : argCarriers[i])
  | tuple (fs : List (CrateRecCarrier argCarriers))
  | list (xs : List (CrateRecCarrier argCarriers))
  | structVal (fields : List (CrateRecCarrier argCarriers))
  | enumVal (vid : VariantId) (disc : Int) (fields : List (CrateRecCarrier argCarriers))
  | cellId (c : CellId)
  | mutexId (m : MutexId)

private def gtIntToConstExpr (n : Int) : ConstExpr :=
  { kind := .Integer { ty := .Unsigned .Usize, value := n }, ty := .Scalar (.Integer (.Unsigned .Usize)) }

def gtSubstLLBCConsts (cs : List Int) (ty : MiniRust.LLBC.Reg.Ty) : MiniRust.LLBC.Reg.Ty :=
  if cs.isEmpty then ty
  else substLLBCTy { types := [], constGenerics := cs.map gtIntToConstExpr, traitRefs := [], regions := [] } ty

private def gtMapMOption {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do let y ← f x; let ys ← gtMapMOption f xs; return y :: ys

def gtStructRawFieldTys? (krate : Crate) (aliasFuel : Nat) (id : TypeDeclId) (cs : List Int) :
    Option (List SymTy) := do
  let td ← (krate.typeDecls[id]?).join
  if isCrateOpaqueOrBuiltinAdt krate td then none
  match td.kind with
  | .Struct fields =>
    SymTy.ofLLBCTyList? krate aliasFuel (fields.map fun f => gtSubstLLBCConsts cs f.ty) 0
  | _ => none

def gtEnumAllRawFieldTys? (krate : Crate) (aliasFuel : Nat) (id : TypeDeclId) (cs : List Int) :
    Option (List (List SymTy)) := do
  let td ← (krate.typeDecls[id]?).join
  if isCrateOpaqueOrBuiltinAdt krate td then none
  match td.kind with
  | .Enum variants =>
    gtMapMOption (fun vd =>
      SymTy.ofLLBCTyList? krate aliasFuel (vd.fields.map fun f => gtSubstLLBCConsts cs f.ty) 0) variants
  | _ => none

/-- Combined opacity test consulting `isCrateOpaqueOrBuiltinAdt` and external `extAdtMap`. -/
def isCrateOpaqueWithExt (krate : Crate) (extAdtMap : AdtCarrierMap)
    (id : TypeDeclId) (td : TypeDecl) (argCarriers : List Type) (cs : List Int) : Bool :=
  isCrateOpaqueOrBuiltinAdt krate td || (extAdtMap id argCarriers cs).isSome

private theorem isCrateOpaqueWithExt_eq_false_iff {krate : Crate} {extAdtMap : AdtCarrierMap}
    {id : TypeDeclId} {td : TypeDecl} {argCarriers : List Type} {cs : List Int} :
    isCrateOpaqueWithExt krate extAdtMap id td argCarriers cs = false ↔
      isCrateOpaqueOrBuiltinAdt krate td = false ∧ extAdtMap id argCarriers cs = none := by
  simp [isCrateOpaqueWithExt, Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]

/-- Built-in `AdtCarrierMap` for standard library AoC collections (`VecDeque`, `BinaryHeap`,
    `HashMap`, `BTreeMap`) mapping sequence containers to `List α` and maps to `List (K × V)`. -/
def stdAocExtAdtMap (krate : Crate) : AdtCarrierMap :=
  fun id argCarriers _ =>
    match (krate.typeDecls[id]?).join with
    | none => none
    | some td =>
      if td.itemMeta.isLocal then none
      else if td.itemMeta.name == "alloc::collections::vec_deque::VecDeque" ||
              td.itemMeta.name == "alloc::collections::binary_heap::BinaryHeap" then
        some (List (argCarriers.headD Unit))
      else if td.itemMeta.name == "std::collections::hash::map::HashMap" ||
              td.itemMeta.name == "alloc::collections::btree::map::BTreeMap" then
        some (List (argCarriers.headD Unit × (argCarriers.drop 1).headD Unit))
      else none

mutual
  /-- Fuel-indexed computable carrier map for all transparent user ADTs in `krate` (consulting `extAdtMap`). -/
  def mkCrateAdtCarrierMapAux (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap) :
      Nat → TypeDeclId → List Type → List Int → Option Type
    | 0, _, _, _ => none
    | adtFuel + 1, id, argCarriers, cs =>
      match (krate.typeDecls[id]?).join with
      | none => none
      | some td =>
        if isCrateOpaqueOrBuiltinAdt krate td then none
        else match extAdtMap id argCarriers cs with
        | some T => some T
        | none =>
        if cs.length != td.generics.numConsts then none
        else if isAdtRecursive krate id then
          some (CrateRecCarrier argCarriers)
        else
          match td.kind with
          | .Struct fields =>
            match SymTy.ofLLBCTyList? krate aliasFuel
                (fields.map fun f => gtSubstLLBCConsts cs f.ty) 0 with
            | none => none
            | some rawTys =>
              some (rightProdType (rawTys.attach.map fun ⟨r, hr⟩ =>
                have : sizeOf r < sizeOf rawTys := list_mem_sizeOf_lt hr
                evalSymTyCarrier krate aliasFuel extAdtMap argCarriers adtFuel r))
          | .Enum variants =>
            let vRaw? := gtMapMOption (fun vd =>
              SymTy.ofLLBCTyList? krate aliasFuel
                (vd.fields.map fun f => gtSubstLLBCConsts cs f.ty) 0) variants
            match vRaw? with
            | none => none
            | some vRawTys =>
              some (EnumCarrier (vRawTys.attach.map fun ⟨rawTys, hr1⟩ =>
                have h1 : sizeOf rawTys < sizeOf vRawTys := list_mem_sizeOf_lt hr1
                rightProdType (rawTys.attach.map fun ⟨r, hr2⟩ =>
                  have h2 : sizeOf r < sizeOf rawTys := list_mem_sizeOf_lt hr2
                  have : sizeOf r < sizeOf vRawTys := Nat.lt_trans h2 h1
                  evalSymTyCarrier krate aliasFuel extAdtMap argCarriers adtFuel r)))
          | _ => none
  termination_by f _ _ _ => (f, 0)
  decreasing_by
    all_goals (simp_wf; apply Prod.Lex.left; omega)

  /-- Interpret a `SymTy` into `Type 0` using `(tyArgs, mkCrateAdtCarrierMapAux)`. -/
  def evalSymTyCarrier (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap) (tyArgs : List Type) (adtFuel : Nat) :
      SymTy → Type
    | .scalar (.Integer (.Unsigned uty)) => UScalar 64 uty
    | .scalar (.Integer (.Signed ity)) => IScalar 64 ity
    | .scalar .Bool => Bool
    | .scalar .Char => Char
    | .scalar (.Float _) => Float
    | .tuple elems =>
      rightProdType (elems.attach.map fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
        evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel e)
    | .array elem _ => List (evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel elem)
    | .slice elem => List (evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel elem)
    | .box inner => evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel inner
    | .ref _ inner _ => evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel inner
    | .rawPtr _ _ => Usize
    | .pattern base _ => evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel base
    | .fnDef _ _ => Unit
    | .fnPtr inputs output =>
      let inTys := inputs.attach.map fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
        evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel e
      rightProdType inTys → evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel output
    | .typeVar vid => tyArgs.getD vid Unit
    | .never => Empty
    | .traitType _ _ => Unit
    | .adt id rs ts cs trs =>
      let argCarriers := ts.attach.map fun ⟨e, he⟩ =>
        have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
        evalSymTyCarrier krate aliasFuel extAdtMap tyArgs adtFuel e
      match mkCrateAdtCarrierMapAux krate aliasFuel extAdtMap adtFuel id argCarriers cs with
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
  termination_by ty => (adtFuel, sizeOf ty + 1)
  decreasing_by
    all_goals (simp_wf; first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; decreasing_tactic))
end

/-- Universal `AdtCarrierMap` for all transparent user ADTs in `krate`, extended with `extAdtMap`. -/
def mkCrateAdtCarrierMapWithExt (krate : Crate) (aliasFuel : Nat := 16)
    (extAdtMap : AdtCarrierMap := fun _ _ _ => none) : AdtCarrierMap :=
  fun id argCarriers cs => mkCrateAdtCarrierMapAux krate aliasFuel extAdtMap 64 id argCarriers cs

/-- Universal `AdtCarrierMap` for all transparent user `Struct`/`Enum`/recursive ADTs in `krate`. -/
def mkCrateAdtCarrierMap (krate : Crate) (aliasFuel : Nat := 16) : AdtCarrierMap :=
  mkCrateAdtCarrierMapWithExt krate aliasFuel (fun _ _ _ => none)

private def symTyAllTypeVarsLt (n : Nat) : SymTy → Bool
  | .scalar _ | .fnDef _ _ | .never | .traitType _ _ => true
  | .typeVar vid => vid < n
  | .array e _ | .slice e | .box e | .ref _ e _ | .rawPtr e _ | .pattern e _ => symTyAllTypeVarsLt n e
  | .tuple elems => elems.attach.all fun ⟨e, he⟩ =>
    have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
    symTyAllTypeVarsLt n e
  | .fnPtr inputs output =>
    (inputs.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
      symTyAllTypeVarsLt n e) && symTyAllTypeVarsLt n output
  | .adt id rs ts cs trs =>
    ts.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      symTyAllTypeVarsLt n e
termination_by t => sizeOf t

/-- Decidable check ensuring `evalSymTyCarrier` on `ty` is fuel-independent for all `fuel ≥ n`. -/
def adtFuelOk (krate : Crate) (aliasFuel : Nat) : Nat → SymTy → Bool
  | _, .scalar _ | _, .fnDef _ _ | _, .typeVar _ | _, .never => true
  | _, .traitType _ _ => false
  | n, .array e _ | n, .slice e | n, .box e | n, .ref _ e _ | n, .rawPtr e _ | n, .pattern e _ =>
    adtFuelOk krate aliasFuel n e
  | n, .tuple elems =>
    elems.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he
      adtFuelOk krate aliasFuel n e
  | n, .fnPtr inputs output =>
    (inputs.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.fnPtr inputs output) := SymTy.mem_fnPtr_inputs_sizeOf_lt he
      adtFuelOk krate aliasFuel n e) && adtFuelOk krate aliasFuel n output
  | 0, .adt _ _ _ _ _ => false
  | n + 1, .adt id rs ts cs trs =>
    (ts.attach.all fun ⟨e, he⟩ =>
      have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he
      adtFuelOk krate aliasFuel (n + 1) e) &&
    match (krate.typeDecls[id]?).join with
    | none => true
    | some td =>
      if isCrateOpaqueOrBuiltinAdt krate td then true
      else if cs.length != td.generics.numConsts then true
      else if isAdtRecursive krate id then true
      else match td.kind with
        | .Struct fields =>
          match SymTy.ofLLBCTyList? krate aliasFuel (fields.map fun f => gtSubstLLBCConsts cs f.ty) 0 with
          | none => true
          | some rawTys => rawTys.all (adtFuelOk krate aliasFuel n ·)
        | .Enum variants =>
          match gtMapMOption (fun vd =>
              SymTy.ofLLBCTyList? krate aliasFuel (vd.fields.map fun f => gtSubstLLBCConsts cs f.ty) 0) variants with
          | none => true
          | some vRawTys => vRawTys.all (·.all (adtFuelOk krate aliasFuel n ·))
        | _ => true
termination_by n ty => (n, sizeOf ty)
decreasing_by
  all_goals (simp_wf; first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; (try simp only [SymTy.tuple.sizeOf_spec, SymTy.fnPtr.sizeOf_spec, SymTy.adt.sizeOf_spec] at *); omega))

private theorem gt_map_attach_eq {α β : Type _} (xs : List α) (f : α → β) :
    (xs.attach.map fun ⟨x, _⟩ => f x) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]; exact congrArg (f x :: ·) ih

private theorem gt_map_attach_val_eq {α β : Type _} (xs : List α) (f : α → β) :
    (xs.attach.map fun x => f x.val) = xs.map f :=
  gt_map_attach_eq xs f

private theorem gt_all_attach_eq {α : Type _} (xs : List α) (p : α → Bool) :
    (xs.attach.all fun ⟨x, _⟩ => p x) = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.attach_cons, List.all_cons, List.all_map, Function.comp_def]; exact congrArg (p x && ·) ih

private theorem SymTy.gt_ind_rec {P : SymTy → Prop}
    (scalar : ∀ s, P (.scalar s))
    (tuple : ∀ elems, (∀ e ∈ elems, P e) → P (.tuple elems))
    (array : ∀ e l, P e → P (.array e l))
    (slice : ∀ e, P e → P (.slice e))
    (adt : ∀ id rs ts cs trs, (∀ e ∈ ts, P e) → P (.adt id rs ts cs trs))
    (box : ∀ e, P e → P (.box e))
    (ref : ∀ ρ e k, P e → P (.ref ρ e k))
    (rawPtr : ∀ e k, P e → P (.rawPtr e k))
    (pattern : ∀ e pat, P e → P (.pattern e pat))
    (fnDef : ∀ fp rs, P (.fnDef fp rs))
    (fnPtr : ∀ ins out, (∀ e ∈ ins, P e) → P out → P (.fnPtr ins out))
    (typeVar : ∀ vid, P (.typeVar vid))
    (traitType : ∀ tr aid, P (.traitType tr aid))
    (never : P .never) : ∀ t, P t
  | .scalar s => scalar s
  | .tuple elems => tuple elems (fun e he => have : sizeOf e < sizeOf (SymTy.tuple elems) := SymTy.mem_tuple_sizeOf_lt he; SymTy.gt_ind_rec scalar tuple array slice adt box ref rawPtr pattern fnDef fnPtr typeVar traitType never e)
  | .array e l => array e l (SymTy.gt_ind_rec scalar tuple array slice adt box ref rawPtr pattern fnDef fnPtr typeVar traitType never e)
  | .slice e => slice e (SymTy.gt_ind_rec scalar tuple array slice adt box ref rawPtr pattern fnDef fnPtr typeVar traitType never e)
  | .adt id rs ts cs trs => adt id rs ts cs trs (fun e he => have : sizeOf e < sizeOf (SymTy.adt id rs ts cs trs) := SymTy.mem_adt_types_sizeOf_lt he; SymTy.gt_ind_rec scalar tuple array slice adt box ref rawPtr pattern fnDef fnPtr typeVar traitType never e)
  | .box e => box e (SymTy.gt_ind_rec scalar tuple array slice adt box ref rawPtr pattern fnDef fnPtr typeVar traitType never e)
  | .ref ρ e k => ref ρ e k (SymTy.gt_ind_rec scalar tuple array slice adt box ref rawPtr pattern fnDef fnPtr typeVar traitType never e)
  | .rawPtr e k => rawPtr e k (SymTy.gt_ind_rec scalar tuple array slice adt box ref rawPtr pattern fnDef fnPtr typeVar traitType never e)
  | .pattern e pat => pattern e pat (SymTy.gt_ind_rec scalar tuple array slice adt box ref rawPtr pattern fnDef fnPtr typeVar traitType never e)
  | .fnDef fp rs => fnDef fp rs
  | .fnPtr ins out => fnPtr ins out (fun e he => have : sizeOf e < sizeOf (SymTy.fnPtr ins out) := SymTy.mem_fnPtr_inputs_sizeOf_lt he; SymTy.gt_ind_rec scalar tuple array slice adt box ref rawPtr pattern fnDef fnPtr typeVar traitType never e) (SymTy.gt_ind_rec scalar tuple array slice adt box ref rawPtr pattern fnDef fnPtr typeVar traitType never out)
  | .typeVar vid => typeVar vid
  | .traitType tr aid => traitType tr aid
  | .never => never
termination_by t => sizeOf t

private theorem evalSymTyCarrier_fuel_irrel_aux (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap) :
    ∀ (n : Nat) (tyArgs : List Type) (ty : SymTy),
      adtFuelOk krate aliasFuel n ty = true →
      ∀ f₁ f₂, n ≤ f₁ → n ≤ f₂ →
        evalSymTyCarrier krate aliasFuel extAdtMap tyArgs f₁ ty = evalSymTyCarrier krate aliasFuel extAdtMap tyArgs f₂ ty := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
    intro tyArgs ty hok f₁ f₂ hf₁ hf₂
    induction ty using SymTy.gt_ind_rec with
    | scalar s =>
      cases s with
      | Integer it => cases it <;> (rw [evalSymTyCarrier.eq_def, evalSymTyCarrier.eq_def])
      | Bool | Char | Float _ => rw [evalSymTyCarrier.eq_def, evalSymTyCarrier.eq_def]
    | fnDef _ _ | typeVar _ | never => rw [evalSymTyCarrier.eq_def, evalSymTyCarrier.eq_def]
    | traitType _ _ => simp [adtFuelOk] at hok
    | array e _ ih | slice e ih | box e ih | ref _ e _ ih | pattern e _ ih =>
      have hok' : adtFuelOk krate aliasFuel n e = true := by simpa [adtFuelOk] using hok
      conv => lhs; rw [evalSymTyCarrier.eq_def]
      conv => rhs; rw [evalSymTyCarrier.eq_def]
      simp [ih hok']
    | rawPtr _ _ _ => rw [evalSymTyCarrier.eq_def, evalSymTyCarrier.eq_def]
    | tuple elems ih =>
      simp only [adtFuelOk, gt_all_attach_eq, List.all_eq_true] at hok
      conv => lhs; rw [evalSymTyCarrier.eq_def]
      conv => rhs; rw [evalSymTyCarrier.eq_def]
      simp only [gt_map_attach_eq]
      exact congrArg rightProdType (List.map_congr_left fun e he => ih e he (hok e he))
    | fnPtr inputs output ih_in ih_out =>
      simp only [adtFuelOk, Bool.and_eq_true, gt_all_attach_eq, List.all_eq_true] at hok
      conv => lhs; rw [evalSymTyCarrier.eq_def]
      conv => rhs; rw [evalSymTyCarrier.eq_def]
      simp only [gt_map_attach_eq]
      exact congr (congrArg (· → ·) (congrArg rightProdType (List.map_congr_left fun e he => ih_in e he (hok.1 e he))))
        (ih_out hok.2)
    | adt id rs ts cs trs ih =>
      cases n with
      | zero => simp [adtFuelOk] at hok
      | succ n' =>
        obtain ⟨k₁, rfl⟩ : ∃ k₁, f₁ = k₁ + 1 := ⟨f₁ - 1, by omega⟩
        obtain ⟨k₂, rfl⟩ : ∃ k₂, f₂ = k₂ + 1 := ⟨f₂ - 1, by omega⟩
        simp only [adtFuelOk, Bool.and_eq_true, gt_all_attach_eq, List.all_eq_true] at hok
        have hts : (ts.map (evalSymTyCarrier krate aliasFuel extAdtMap tyArgs (k₁ + 1))) =
            (ts.map (evalSymTyCarrier krate aliasFuel extAdtMap tyArgs (k₂ + 1))) :=
          List.map_congr_left fun e he => ih e he (hok.1 e he)
        conv => lhs; rw [evalSymTyCarrier.eq_def]
        conv => rhs; rw [evalSymTyCarrier.eq_def]
        simp only [gt_map_attach_eq, hts]
        have hmapEq : mkCrateAdtCarrierMapAux krate aliasFuel extAdtMap (k₁ + 1) id (ts.map (evalSymTyCarrier krate aliasFuel extAdtMap tyArgs (k₂ + 1))) cs =
            mkCrateAdtCarrierMapAux krate aliasFuel extAdtMap (k₂ + 1) id (ts.map (evalSymTyCarrier krate aliasFuel extAdtMap tyArgs (k₂ + 1))) cs := by
          let argC := ts.map (evalSymTyCarrier krate aliasFuel extAdtMap tyArgs (k₂ + 1))
          have hsub := hok.2
          rw [mkCrateAdtCarrierMapAux.eq_def, mkCrateAdtCarrierMapAux.eq_def]
          dsimp only
          cases htd : (krate.typeDecls[id]?).join with
          | none => rfl
          | some td =>
            rw [htd] at hsub; dsimp only at hsub
            by_cases hop : isCrateOpaqueOrBuiltinAdt krate td = true
            · simp [hop]
            · have hopF : isCrateOpaqueOrBuiltinAdt krate td = false := Bool.eq_false_iff.mpr hop
              simp only [hopF, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
              cases hext : extAdtMap id argC cs with
              | some _ => rfl
              | none =>
              dsimp only
              by_cases hcs : (cs.length != td.generics.numConsts) = true
              · simp [hcs]
              · have hcsF : (cs.length != td.generics.numConsts) = false := Bool.eq_false_iff.mpr hcs
                simp only [hcsF, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
                by_cases hrec : isAdtRecursive krate id = true
                · simp [hrec]
                · have hrecF : isAdtRecursive krate id = false := Bool.eq_false_iff.mpr hrec
                  simp only [hrecF, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
                  cases hkd : td.kind with
                  | Struct fields =>
                    simp only [hkd] at hsub ⊢
                    cases hraw : SymTy.ofLLBCTyList? krate aliasFuel (fields.map fun f => gtSubstLLBCConsts cs f.ty) 0 with
                    | none => simp
                    | some rawTys =>
                      simp only [hraw, List.all_eq_true] at hsub
                      simp only [gt_map_attach_eq]
                      congr 2
                      exact List.map_congr_left fun r hr =>
                        ih_n n' (Nat.lt_succ_self _) argC r (hsub r hr) k₁ k₂ (by omega) (by omega)
                  | Enum variants =>
                    simp only [hkd] at hsub ⊢
                    cases hvraw : gtMapMOption (fun vd =>
                        SymTy.ofLLBCTyList? krate aliasFuel (vd.fields.map fun f => gtSubstLLBCConsts cs f.ty) 0) variants with
                    | none => simp
                    | some vRawTys =>
                      simp only [hvraw, List.all_eq_true] at hsub
                      simp only
                      congr 2
                      refine List.map_congr_left fun ⟨rawTys, hr1⟩ _ => ?_
                      exact congrArg rightProdType (List.map_congr_left fun ⟨r, hr2⟩ _ =>
                        ih_n n' (Nat.lt_succ_self _) argC r (hsub rawTys hr1 r hr2) k₁ k₂ (by omega) (by omega))
                  | Union _ | Opaque | Alias _ | Error _ => simp
        rw [hmapEq]

private theorem evalSymTyCarrier_eq_evalHiCarrierCore {Eff : Effect.{0}} (krate : Crate)
    (aliasFuel : Nat) (extAdtMap : AdtCarrierMap) {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type)
    (constVals : Fin numConsts → Int) (layouts : Fin numTypes → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    (rs : List RegionVar) (ts : List SymTy) (trs : List SymTraitRef) (rawTy : SymTy)
    (hok : adtFuelOk krate aliasFuel 32 rawTy = true)
    (htv : symTyAllTypeVarsLt ts.length rawTy = true) :
    evalSymTyCarrier krate aliasFuel extAdtMap
        (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64))
        63 rawTy =
      evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
        (rawTy.substGenerics rs ts trs) := by
  let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
  induction rawTy using SymTy.gt_ind_rec with
  | scalar s =>
    cases s with
    | Integer it => cases it <;> (rw [SymTy.substGenerics, evalSymTyCarrier.eq_def, evalHiCarrierCore.eq_def])
    | Bool | Char | Float _ => rw [SymTy.substGenerics, evalSymTyCarrier.eq_def, evalHiCarrierCore.eq_def]
  | fnDef _ _ | never => rw [SymTy.substGenerics, evalSymTyCarrier.eq_def, evalHiCarrierCore.eq_def]
  | traitType _ _ => simp [adtFuelOk] at hok
  | typeVar vid =>
    have hlt : vid < ts.length := by simpa [symTyAllTypeVarsLt] using htv
    rw [evalSymTyCarrier.eq_def, SymTy.substGenerics]
    have hget : (ts.map carrier).getD vid Unit = carrier (ts[vid]'hlt) := by
      simp [List.getD, hlt]
    change (ts.map carrier).getD vid Unit = _
    rw [hget]
    cases hts : ts[vid]? with
    | none => exact absurd hlt (Nat.not_lt.mpr (List.getElem?_eq_none_iff.mp hts))
    | some t =>
      have ht : t = ts[vid]'hlt := by simp [hlt] at hts; exact hts.symm
      subst ht; rfl
  | array e _ ih =>
    have hok' : adtFuelOk krate aliasFuel 32 e = true := by simpa [adtFuelOk] using hok
    have htv' : symTyAllTypeVarsLt ts.length e = true := by simpa [symTyAllTypeVarsLt] using htv
    rw [SymTy.substGenerics]
    conv => lhs; rw [evalSymTyCarrier.eq_def]
    conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact congrArg List (ih hok' htv')
  | slice e ih =>
    have hok' : adtFuelOk krate aliasFuel 32 e = true := by simpa [adtFuelOk] using hok
    have htv' : symTyAllTypeVarsLt ts.length e = true := by simpa [symTyAllTypeVarsLt] using htv
    rw [SymTy.substGenerics]
    conv => lhs; rw [evalSymTyCarrier.eq_def]
    conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact congrArg List (ih hok' htv')
  | box e ih | ref _ e _ ih | pattern e _ ih =>
    have hok' : adtFuelOk krate aliasFuel 32 e = true := by simpa [adtFuelOk] using hok
    have htv' : symTyAllTypeVarsLt ts.length e = true := by simpa [symTyAllTypeVarsLt] using htv
    rw [SymTy.substGenerics]
    conv => lhs; rw [evalSymTyCarrier.eq_def]
    conv => rhs; rw [evalHiCarrierCore.eq_def]
    exact ih hok' htv'
  | rawPtr _ _ _ =>
    rw [SymTy.substGenerics, evalSymTyCarrier.eq_def, evalHiCarrierCore.eq_def]
  | tuple elems ih =>
    simp only [adtFuelOk, gt_all_attach_eq, List.all_eq_true] at hok
    simp only [symTyAllTypeVarsLt, gt_all_attach_eq, List.all_eq_true] at htv
    rw [SymTy.substGenerics]
    conv => lhs; rw [evalSymTyCarrier.eq_def]
    conv => rhs; rw [evalHiCarrierCore.eq_def]
    simp only [gt_map_attach_eq, List.map_map, Function.comp_def]
    exact congrArg rightProdType (List.map_congr_left fun e he => ih e he (hok e he) (htv e he))
  | fnPtr inputs output ih_in ih_out =>
    simp only [adtFuelOk, Bool.and_eq_true, gt_all_attach_eq, List.all_eq_true] at hok
    simp only [symTyAllTypeVarsLt, Bool.and_eq_true, gt_all_attach_eq, List.all_eq_true] at htv
    rw [SymTy.substGenerics]
    conv => lhs; rw [evalSymTyCarrier.eq_def]
    conv => rhs; rw [evalHiCarrierCore.eq_def]
    simp only [gt_map_attach_eq, List.map_map, Function.comp_def]
    exact congr (congrArg (· → ·) (congrArg rightProdType (List.map_congr_left fun e he => ih_in e he (hok.1 e he) (htv.1 e he))))
      (ih_out hok.2 htv.2)
  | adt id' rs' ts' cs' trs' ih =>
    simp only [adtFuelOk, Bool.and_eq_true, gt_all_attach_eq, List.all_eq_true] at hok
    simp only [symTyAllTypeVarsLt, gt_all_attach_eq, List.all_eq_true] at htv
    have hts' : ts'.map (evalSymTyCarrier krate aliasFuel extAdtMap (ts.map carrier) 63) =
        (ts'.map (SymTy.substGenerics rs ts trs)).map carrier := by
      rw [List.map_map]
      exact List.map_congr_left fun e he => ih e he (hok.1 e he) (htv e he)
    rw [SymTy.substGenerics]
    conv => lhs; rw [evalSymTyCarrier.eq_def]
    conv => rhs; rw [evalHiCarrierCore.eq_def]
    simp only [gt_map_attach_eq, List.map_map, Function.comp_def] at hts' ⊢
    rw [hts']
    let argC := (ts'.map (SymTy.substGenerics rs ts trs)).map carrier
    have hmapEq : mkCrateAdtCarrierMapAux krate aliasFuel extAdtMap 63 id' argC cs' =
        mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap id' argC cs' := by
      have hsub := hok.2
      rw [mkCrateAdtCarrierMapWithExt, mkCrateAdtCarrierMapAux.eq_def, mkCrateAdtCarrierMapAux.eq_def]
      dsimp only
      cases htd : (krate.typeDecls[id']?).join with
      | none => rfl
      | some td =>
        rw [htd] at hsub; dsimp only at hsub
        by_cases hop : isCrateOpaqueOrBuiltinAdt krate td = true
        · simp [hop]
        · have hopF : isCrateOpaqueOrBuiltinAdt krate td = false := Bool.eq_false_iff.mpr hop
          simp only [hopF, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
          cases hext : extAdtMap id' argC cs' with
          | some _ => rfl
          | none =>
          dsimp only
          by_cases hcs : (cs'.length != td.generics.numConsts) = true
          · simp [hcs]
          · have hcsF : (cs'.length != td.generics.numConsts) = false := Bool.eq_false_iff.mpr hcs
            simp only [hcsF, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
            by_cases hrec : isAdtRecursive krate id' = true
            · simp [hrec]
            · have hrecF : isAdtRecursive krate id' = false := Bool.eq_false_iff.mpr hrec
              simp only [hrecF, Bool.false_eq_true, ↓reduceIte] at hsub ⊢
              cases hkd : td.kind with
              | Struct fields =>
                simp only [hkd] at hsub ⊢
                cases hraw : SymTy.ofLLBCTyList? krate aliasFuel (fields.map fun f => gtSubstLLBCConsts cs' f.ty) 0 with
                | none => simp
                | some rawTys =>
                  simp only [hraw, List.all_eq_true] at hsub
                  simp only [gt_map_attach_eq]
                  congr 2
                  exact List.map_congr_left fun r hr =>
                    evalSymTyCarrier_fuel_irrel_aux krate aliasFuel extAdtMap 31 argC r (hsub r hr) 62 63 (by omega) (by omega)
              | Enum variants =>
                simp only [hkd] at hsub ⊢
                cases hvraw : gtMapMOption (fun vd =>
                    SymTy.ofLLBCTyList? krate aliasFuel (vd.fields.map fun f => gtSubstLLBCConsts cs' f.ty) 0) variants with
                | none => simp
                | some vRawTys =>
                  simp only [hvraw, List.all_eq_true] at hsub
                  simp only
                  congr 2
                  refine List.map_congr_left fun ⟨rawTys, hr1⟩ _ => ?_
                  exact congrArg rightProdType (List.map_congr_left fun ⟨r, hr2⟩ _ =>
                    evalSymTyCarrier_fuel_irrel_aux krate aliasFuel extAdtMap 31 argC r (hsub rawTys hr1 r hr2) 62 63 (by omega) (by omega))
              | Union _ | Opaque | Alias _ | Error _ => simp
    dsimp only [carrier, argC] at hmapEq ⊢
    simp only [List.map_map, Function.comp_def] at hmapEq
    have hres := congrArg (fun m => match m with
      | some T => T
      | none =>
        match (krate.typeDecls[id']?).join with
        | some td =>
          if isVecTypeDecl krate td then List (argC.headD Unit)
          else if isArcTypeDecl krate td then argC.headD Unit
          else if isCellTypeDecl krate td then CellId
          else if isSpinMutexTypeDecl krate td then MutexId
          else Unit
        | none => Unit) hmapEq
    dsimp only [carrier, argC] at hres
    simp only [List.map_map, Function.comp_def] at hres
    exact hres

private theorem gt_enum_carrier_eq {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
    (layouts : Fin numTypes → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    {id : TypeDeclId} {td : TypeDecl} {variants : List VariantDecl}
    {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {vRawTys : List (List SymTy)}
    (htd : (krate.typeDecls[id]?).join = some td)
    (hnop : isCrateOpaqueWithExt krate extAdtMap id td
      (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs = false)
    (hnrec : isAdtRecursive krate id = false)
    (hkd : td.kind = .Enum variants)
    (hcs : cs.length = td.generics.numConsts)
    (hvraw : gtMapMOption (fun vd =>
      SymTy.ofLLBCTyList? krate aliasFuel (vd.fields.map fun f => gtSubstLLBCConsts cs f.ty) 0) variants = some vRawTys)
    (hok : ∀ rawTys ∈ vRawTys, ∀ r ∈ rawTys, adtFuelOk krate aliasFuel 32 r = true)
    (htv : ∀ rawTys ∈ vRawTys, ∀ r ∈ rawTys, symTyAllTypeVarsLt ts.length r = true) :
    let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
    EnumCarrier (vRawTys.map fun rawTys => rightProdType ((rawTys.map (SymTy.substGenerics rs ts trs)).map carrier)) =
      carrier (.adt id rs ts cs trs) := by
  let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
  obtain ⟨hnop0, hext⟩ := isCrateOpaqueWithExt_eq_false_iff.mp hnop
  have hext' : extAdtMap id (ts.map carrier) cs = none := hext
  have hmap : mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap id (ts.map carrier) cs =
      some (EnumCarrier (vRawTys.map fun rawTys => rightProdType ((rawTys.map (SymTy.substGenerics rs ts trs)).map carrier))) := by
    rw [mkCrateAdtCarrierMapWithExt, mkCrateAdtCarrierMapAux.eq_def]
    have hcsB : (cs.length != td.generics.numConsts) = false := by simp [hcs]
    simp only [htd, hnop0, hext', hcsB, hnrec, hkd, hvraw, Bool.false_eq_true, ↓reduceIte]
    congr 2
    rw [gt_map_attach_val_eq vRawTys (fun rawTys => rightProdType (List.map (fun x_1 => evalSymTyCarrier krate aliasFuel extAdtMap (List.map carrier ts) 63 x_1.val) rawTys.attach))]
    refine List.map_congr_left fun rawTys hr1 => ?_
    refine congrArg rightProdType ?_
    rw [gt_map_attach_val_eq, List.map_map]
    exact List.map_congr_left fun r hr2 =>
      evalSymTyCarrier_eq_evalHiCarrierCore krate aliasFuel extAdtMap tyCarriers constVals layouts cd? rs ts trs r
        (hok rawTys hr1 r hr2) (htv rawTys hr1 r hr2)
  dsimp only; conv => rhs; rw [evalHiCarrierCore.eq_def]
  simp only [gt_map_attach_eq]
  rw [hmap]

private theorem gt_struct_carrier_eq {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
    (layouts : Fin numTypes → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    {id : TypeDeclId} {td : TypeDecl} {fields : List FieldDecl}
    {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {rawTys : List SymTy}
    (htd : (krate.typeDecls[id]?).join = some td)
    (hnop : isCrateOpaqueWithExt krate extAdtMap id td
      (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs = false)
    (hnrec : isAdtRecursive krate id = false)
    (hkd : td.kind = .Struct fields)
    (hcs : cs.length = td.generics.numConsts)
    (hraw : SymTy.ofLLBCTyList? krate aliasFuel (fields.map fun f => gtSubstLLBCConsts cs f.ty) 0 = some rawTys)
    (hok : ∀ r ∈ rawTys, adtFuelOk krate aliasFuel 32 r = true)
    (htv : ∀ r ∈ rawTys, symTyAllTypeVarsLt ts.length r = true) :
    let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
    rightProdType ((rawTys.map (SymTy.substGenerics rs ts trs)).map carrier) =
      carrier (.adt id rs ts cs trs) := by
  let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
  obtain ⟨hnop0, hext⟩ := isCrateOpaqueWithExt_eq_false_iff.mp hnop
  have hext' : extAdtMap id (ts.map carrier) cs = none := hext
  have hmap : mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap id (ts.map carrier) cs =
      some (rightProdType ((rawTys.map (SymTy.substGenerics rs ts trs)).map carrier)) := by
    rw [mkCrateAdtCarrierMapWithExt, mkCrateAdtCarrierMapAux.eq_def]
    have hcsB : (cs.length != td.generics.numConsts) = false := by simp [hcs]
    simp only [htd, hnop0, hext', hcsB, hnrec, hkd, hraw, Bool.false_eq_true, ↓reduceIte, gt_map_attach_eq]
    congr 2
    rw [List.map_map]
    exact List.map_congr_left fun r hr =>
      evalSymTyCarrier_eq_evalHiCarrierCore krate aliasFuel extAdtMap tyCarriers constVals layouts cd? rs ts trs r
        (hok r hr) (htv r hr)
  dsimp only; conv => rhs; rw [evalHiCarrierCore.eq_def]
  simp only [gt_map_attach_eq]
  rw [hmap]

private theorem gt_rec_carrier_eq {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
    (layouts : Fin numTypes → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    {id : TypeDeclId} {td : TypeDecl}
    {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    (htd : (krate.typeDecls[id]?).join = some td)
    (hnop : isCrateOpaqueWithExt krate extAdtMap id td
      (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs = false)
    (hrec : isAdtRecursive krate id = true)
    (hcs : cs.length = td.generics.numConsts) :
    let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
    CrateRecCarrier (ts.map carrier) = carrier (.adt id rs ts cs trs) := by
  let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
  obtain ⟨hnop0, hext⟩ := isCrateOpaqueWithExt_eq_false_iff.mp hnop
  have hext' : extAdtMap id (ts.map carrier) cs = none := hext
  have hmap : mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap id (ts.map carrier) cs =
      some (CrateRecCarrier (ts.map carrier)) := by
    rw [mkCrateAdtCarrierMapWithExt, mkCrateAdtCarrierMapAux.eq_def]
    have hcsB : (cs.length != td.generics.numConsts) = false := by simp [hcs]
    simp [htd, hnop0, hext', hcsB, hrec]
  dsimp only; conv => rhs; rw [evalHiCarrierCore.eq_def]
  simp only [gt_map_attach_eq]
  rw [hmap]

private theorem gt_vec_carrier_eq {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
    (layouts : Fin numTypes → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    {id : TypeDeclId} {td : TypeDecl}
    {rs : List RegionVar} {elem : SymTy} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    (htd : (krate.typeDecls[id]?).join = some td)
    (hvec : isVecTypeDecl krate td = true) :
    let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
    List (carrier elem) = carrier (.adt id rs (elem :: ts) cs trs) := by
  let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
  have hnop : isCrateOpaqueOrBuiltinAdt krate td = true := by simp [isCrateOpaqueOrBuiltinAdt, hvec]
  have hmap : mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap id ((elem :: ts).map carrier) cs = none := by
    rw [mkCrateAdtCarrierMapWithExt, mkCrateAdtCarrierMapAux.eq_def]; simp [htd, hnop]
  dsimp only; conv => rhs; rw [evalHiCarrierCore.eq_def]
  rw [List.map_cons] at hmap
  simp only [gt_map_attach_eq, htd, hvec, ↓reduceIte, List.map_cons, List.headD_cons]
  rw [hmap]

private theorem gt_arc_carrier_eq {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
    (layouts : Fin numTypes → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    {id : TypeDeclId} {td : TypeDecl}
    {rs : List RegionVar} {elem : SymTy} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    (htd : (krate.typeDecls[id]?).join = some td)
    (hnvec : isVecTypeDecl krate td = false)
    (harc : isArcTypeDecl krate td = true) :
    let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
    carrier elem = carrier (.adt id rs (elem :: ts) cs trs) := by
  let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
  have hnop : isCrateOpaqueOrBuiltinAdt krate td = true := by simp [isCrateOpaqueOrBuiltinAdt, harc]
  have hmap : mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap id ((elem :: ts).map carrier) cs = none := by
    rw [mkCrateAdtCarrierMapWithExt, mkCrateAdtCarrierMapAux.eq_def]; simp [htd, hnop]
  dsimp only; conv => rhs; rw [evalHiCarrierCore.eq_def]
  rw [List.map_cons] at hmap
  simp only [gt_map_attach_eq, htd, hnvec, harc, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.headD_cons]
  rw [hmap]

private theorem gt_cell_carrier_eq {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
    (layouts : Fin numTypes → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    {id : TypeDeclId} {td : TypeDecl}
    {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    (htd : (krate.typeDecls[id]?).join = some td)
    (hnvec : isVecTypeDecl krate td = false) (hnarc : isArcTypeDecl krate td = false)
    (hcell : isCellTypeDecl krate td = true) :
    let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
    CellId = carrier (.adt id rs ts cs trs) := by
  let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
  have hnop : isCrateOpaqueOrBuiltinAdt krate td = true := by simp [isCrateOpaqueOrBuiltinAdt, hcell]
  have hmap : mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap id (ts.map carrier) cs = none := by
    rw [mkCrateAdtCarrierMapWithExt, mkCrateAdtCarrierMapAux.eq_def]; simp [htd, hnop]
  dsimp only; conv => rhs; rw [evalHiCarrierCore.eq_def]
  simp only [gt_map_attach_eq, htd, hnvec, hnarc, hcell, Bool.false_eq_true, ↓reduceIte]
  rw [hmap]

private theorem gt_mutex_carrier_eq {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
    (layouts : Fin numTypes → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    {id : TypeDeclId} {td : TypeDecl}
    {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    (htd : (krate.typeDecls[id]?).join = some td)
    (hnvec : isVecTypeDecl krate td = false) (hnarc : isArcTypeDecl krate td = false)
    (hncell : isCellTypeDecl krate td = false) (hmtx : isSpinMutexTypeDecl krate td = true) :
    let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
    MutexId = carrier (.adt id rs ts cs trs) := by
  let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
  have hnop : isCrateOpaqueOrBuiltinAdt krate td = true := by simp [isCrateOpaqueOrBuiltinAdt, hmtx]
  have hmap : mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap id (ts.map carrier) cs = none := by
    rw [mkCrateAdtCarrierMapWithExt, mkCrateAdtCarrierMapAux.eq_def]; simp [htd, hnop]
  dsimp only; conv => rhs; rw [evalHiCarrierCore.eq_def]
  simp only [gt_map_attach_eq, htd, hnvec, hnarc, hncell, hmtx, Bool.false_eq_true, ↓reduceIte]
  rw [hmap]

private def gtListMapMOpt {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, gtListMapMOpt f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

private theorem gtListMapMOpt_roundtrip {α β : Type} {f : α → Option β} {g : β → Option α}
    (hgf : ∀ a b, f a = some b → g b = some a) :
    ∀ {xs : List α} {ys : List β}, gtListMapMOpt f xs = some ys → gtListMapMOpt g ys = some xs
  | [], [], _ => rfl
  | x :: xs, [], h => by
    dsimp only [gtListMapMOpt] at h
    cases hfx : f x <;> cases hxs : gtListMapMOpt f xs <;> simp [hfx, hxs] at h
  | [], _ :: _, h => by simp [gtListMapMOpt] at h
  | x :: xs, y :: ys, h => by
    dsimp only [gtListMapMOpt] at h
    cases hfx : f x <;> cases hxs : gtListMapMOpt f xs <;> simp [hfx, hxs] at h
    rcases h with ⟨h1, h2⟩
    subst h1; subst h2
    simp [gtListMapMOpt, hgf x _ hfx, gtListMapMOpt_roundtrip hgf hxs]

private theorem gt_substGenerics_adt (rs : List RegionVar) (ts : List SymTy) (trs : List SymTraitRef)
    (id' : TypeDeclId) (rs' : List RegionVar) (ts' : List SymTy) (cs' : List Int) (trs' : List SymTraitRef) :
    ∃ rs'' trs'', (SymTy.adt id' rs' ts' cs' trs').substGenerics rs ts trs =
      .adt id' rs'' (ts'.map (SymTy.substGenerics rs ts trs)) cs' trs'' := by
  simp only [SymTy.substGenerics, gt_map_attach_eq]
  exact ⟨_, _, rfl⟩

private theorem gt_carrier_substGenerics_comp {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
    (layouts : Fin numTypes → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    (rs' : List RegionVar) (ts' : List SymTy) (trs' : List SymTraitRef)
    (rs : List RegionVar) (ts : List SymTy) (trs : List SymTraitRef)
    (rs'' : List RegionVar) (trs'' : List SymTraitRef) :
    ∀ (r : SymTy),
      adtFuelOk krate aliasFuel 32 r = true →
      symTyAllTypeVarsLt ts'.length r = true →
      evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          ((r.substGenerics rs' ts' trs').substGenerics rs ts trs) =
        evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          (r.substGenerics rs'' (ts'.map (SymTy.substGenerics rs ts trs)) trs'') := by
  intro r hok htv
  let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
  induction r using SymTy.gt_ind_rec with
  | scalar s =>
    cases s with
    | Integer it => cases it <;> simp only [SymTy.substGenerics]
    | Bool | Char | Float _ => simp only [SymTy.substGenerics]
  | never => simp only [SymTy.substGenerics]
  | fnDef _ _ | rawPtr _ _ _ =>
    simp only [SymTy.substGenerics]
    conv => lhs; rw [evalHiCarrierCore.eq_def]
    conv => rhs; rw [evalHiCarrierCore.eq_def]
  | traitType _ _ => simp [adtFuelOk] at hok
  | typeVar vid =>
    have hlt : vid < ts'.length := by simpa [symTyAllTypeVarsLt] using htv
    simp only [SymTy.substGenerics, List.getElem?_eq_getElem hlt, Option.getD_some,
      List.getElem?_map, Option.map_some]
  | array e _ ih | slice e ih =>
    have hok' : adtFuelOk krate aliasFuel 32 e = true := by simpa [adtFuelOk] using hok
    have htv' : symTyAllTypeVarsLt ts'.length e = true := by simpa [symTyAllTypeVarsLt] using htv
    simp only [SymTy.substGenerics]
    conv => lhs; rw [evalHiCarrierCore.eq_def]
    conv => rhs; rw [evalHiCarrierCore.eq_def]
    dsimp only
    exact congrArg List (ih hok' htv')
  | box e ih | ref _ e _ ih | pattern e _ ih =>
    have hok' : adtFuelOk krate aliasFuel 32 e = true := by simpa [adtFuelOk] using hok
    have htv' : symTyAllTypeVarsLt ts'.length e = true := by simpa [symTyAllTypeVarsLt] using htv
    simp only [SymTy.substGenerics]
    conv => lhs; rw [evalHiCarrierCore.eq_def]
    conv => rhs; rw [evalHiCarrierCore.eq_def]
    dsimp only
    exact ih hok' htv'
  | tuple elems ih =>
    simp only [adtFuelOk, gt_all_attach_eq, List.all_eq_true] at hok
    simp only [symTyAllTypeVarsLt, gt_all_attach_eq, List.all_eq_true] at htv
    simp only [SymTy.substGenerics]
    conv => lhs; rw [evalHiCarrierCore.eq_def]
    conv => rhs; rw [evalHiCarrierCore.eq_def]
    simp only [gt_map_attach_eq, List.map_map, Function.comp_def]
    exact congrArg rightProdType (List.map_congr_left fun e he => ih e he (hok e he) (htv e he))
  | fnPtr inputs output ih_in ih_out =>
    simp only [adtFuelOk, Bool.and_eq_true, gt_all_attach_eq, List.all_eq_true] at hok
    simp only [symTyAllTypeVarsLt, Bool.and_eq_true, gt_all_attach_eq, List.all_eq_true] at htv
    simp only [SymTy.substGenerics]
    conv => lhs; rw [evalHiCarrierCore.eq_def]
    conv => rhs; rw [evalHiCarrierCore.eq_def]
    simp only [gt_map_attach_eq, List.map_map, Function.comp_def]
    exact congr (congrArg (· → ·) (congrArg rightProdType
      (List.map_congr_left fun e he => ih_in e he (hok.1 e he) (htv.1 e he)))) (ih_out hok.2 htv.2)
  | adt id₂ rs₂ ts₂ cs₂ trs₂ ih =>
    simp only [adtFuelOk, Bool.and_eq_true, gt_all_attach_eq, List.all_eq_true] at hok
    simp only [symTyAllTypeVarsLt, gt_all_attach_eq, List.all_eq_true] at htv
    simp only [SymTy.substGenerics]
    conv => lhs; rw [evalHiCarrierCore.eq_def]
    conv => rhs; rw [evalHiCarrierCore.eq_def]
    simp only [gt_map_attach_eq, List.map_map, Function.comp_def]
    have hts₂ : (ts₂.map fun x => carrier ((x.substGenerics rs' ts' trs').substGenerics rs ts trs)) =
        ts₂.map fun x => carrier (x.substGenerics rs'' (ts'.map (SymTy.substGenerics rs ts trs)) trs'') :=
      List.map_congr_left fun e he => ih e he (hok.1 e he) (htv e he)
    dsimp only [carrier] at hts₂
    rw [hts₂]

private theorem gt_nonrec_struct_carrier_subst_eq {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
    (layouts : Fin numTypes → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    {id' : TypeDeclId} {td' : TypeDecl} {fields' : List FieldDecl}
    {rs' : List RegionVar} {ts' : List SymTy} {cs' : List Int} {trs' : List SymTraitRef}
    {rs : List RegionVar} {ts : List SymTy} {trs : List SymTraitRef} {rawTys' : List SymTy}
    (htd : (krate.typeDecls[id']?).join = some td')
    (hnop : isCrateOpaqueWithExt krate extAdtMap id' td' ((ts'.map (SymTy.substGenerics rs ts trs)).map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs' = false)
    (hnrec : isAdtRecursive krate id' = false)
    (hkd : td'.kind = .Struct fields')
    (hcs : cs'.length = td'.generics.numConsts)
    (hraw : SymTy.ofLLBCTyList? krate aliasFuel (fields'.map fun f => gtSubstLLBCConsts cs' f.ty) 0 = some rawTys')
    (hok : rawTys'.all (adtFuelOk krate aliasFuel 32 ·) = true ∧ rawTys'.all (symTyAllTypeVarsLt ts'.length ·) = true) :
    let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
    rightProdType (((rawTys'.map (SymTy.substGenerics rs' ts' trs')).map (SymTy.substGenerics rs ts trs)).map carrier) =
      carrier ((SymTy.adt id' rs' ts' cs' trs').substGenerics rs ts trs) := by
  obtain ⟨rs'', trs'', hEqS⟩ := gt_substGenerics_adt rs ts trs id' rs' ts' cs' trs'
  dsimp only
  rw [hEqS]
  have h1 := gt_struct_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd?
    (rs := rs'') (ts := ts'.map (SymTy.substGenerics rs ts trs)) (trs := trs'')
    htd hnop hnrec hkd hcs hraw
    (fun r hr => List.all_eq_true.mp hok.1 r hr)
    (fun r hr => by simpa [List.length_map] using List.all_eq_true.mp hok.2 r hr)
  refine Eq.trans ?_ h1
  refine congrArg rightProdType ?_
  simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left fun r hr =>
    gt_carrier_substGenerics_comp krate aliasFuel extAdtMap tyCarriers constVals layouts cd?
      rs' ts' trs' rs ts trs rs'' trs'' r
      (List.all_eq_true.mp hok.1 r hr) (List.all_eq_true.mp hok.2 r hr)

private theorem gt_nonrec_enum_carrier_subst_eq {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
    (layouts : Fin numTypes → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
    {id' : TypeDeclId} {td' : TypeDecl} {variants' : List VariantDecl}
    {rs' : List RegionVar} {ts' : List SymTy} {cs' : List Int} {trs' : List SymTraitRef}
    {rs : List RegionVar} {ts : List SymTy} {trs : List SymTraitRef} {vRawTys' : List (List SymTy)}
    (htd : (krate.typeDecls[id']?).join = some td')
    (hnop : isCrateOpaqueWithExt krate extAdtMap id' td' ((ts'.map (SymTy.substGenerics rs ts trs)).map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs' = false)
    (hnrec : isAdtRecursive krate id' = false)
    (hkd : td'.kind = .Enum variants')
    (hcs : cs'.length = td'.generics.numConsts)
    (hvraw : gtMapMOption (fun vd =>
      SymTy.ofLLBCTyList? krate aliasFuel (vd.fields.map fun f => gtSubstLLBCConsts cs' f.ty) 0) variants' = some vRawTys')
    (hok : vRawTys'.all (·.all (adtFuelOk krate aliasFuel 32 ·)) = true ∧
      vRawTys'.all (·.all (symTyAllTypeVarsLt ts'.length ·)) = true) :
    let carrier := evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
    EnumCarrier (vRawTys'.map fun rts =>
        rightProdType (((rts.map (SymTy.substGenerics rs' ts' trs')).map (SymTy.substGenerics rs ts trs)).map carrier)) =
      carrier ((SymTy.adt id' rs' ts' cs' trs').substGenerics rs ts trs) := by
  obtain ⟨rs'', trs'', hEqS⟩ := gt_substGenerics_adt rs ts trs id' rs' ts' cs' trs'
  dsimp only
  rw [hEqS]
  have h1 := gt_enum_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd?
    (rs := rs'') (ts := ts'.map (SymTy.substGenerics rs ts trs)) (trs := trs'')
    htd hnop hnrec hkd hcs hvraw
    (fun rts hr1 r hr2 => List.all_eq_true.mp (List.all_eq_true.mp hok.1 rts hr1) r hr2)
    (fun rts hr1 r hr2 => by simpa [List.length_map] using List.all_eq_true.mp (List.all_eq_true.mp hok.2 rts hr1) r hr2)
  refine Eq.trans ?_ h1
  refine congrArg EnumCarrier (List.map_congr_left fun rts hr1 => congrArg rightProdType ?_)
  simp only [List.map_map, Function.comp_def]
  exact List.map_congr_left fun r hr2 =>
    gt_carrier_substGenerics_comp krate aliasFuel extAdtMap tyCarriers constVals layouts cd?
      rs' ts' trs' rs ts trs rs'' trs'' r
      (List.all_eq_true.mp (List.all_eq_true.mp hok.1 rts hr1) r hr2)
      (List.all_eq_true.mp (List.all_eq_true.mp hok.2 rts hr1) r hr2)

mutual
  private def gtRecPackVal? {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
      {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
      (layouts : Fin numTypes → RustLayout)
      (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
      (recId : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (tdRec : TypeDecl) (htdRec : (krate.typeDecls[recId]?).join = some tdRec)
      (hnopRec : isCrateOpaqueWithExt krate extAdtMap recId tdRec (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs = false)
      (hrecRec : isAdtRecursive krate recId = true)
      (hcsRec : cs.length = tdRec.generics.numConsts) :
      Nat → ∀ (rawTy : SymTy),
        evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          (rawTy.substGenerics rs ts trs) →
        Option (CrateRecCarrier (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)))
    | _, .scalar (.Integer (.Unsigned uty)), a =>
      some (.uint uty (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) a))
    | _, .scalar (.Integer (.Signed ity)), a =>
      some (.sint ity (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) a))
    | _, .scalar .Bool, a =>
      some (.bool (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) a))
    | _, .scalar .Char, a =>
      some (.char (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) a))
    | _, .scalar (.Float _), a =>
      some (.float (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) a))
    | _, .rawPtr _ _, a =>
      some (.usize (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) a))
    | _, .fnDef _ _, _ => some .unit
    | _, .never, a =>
      some (.never (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) a))
    | packFuel, .box inner, a =>
      have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          ((SymTy.box inner).substGenerics rs ts trs) =
          evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
            (inner.substGenerics rs ts trs) := by
        simp only [SymTy.substGenerics]; conv => lhs; rw [evalHiCarrierCore.eq_def]
      gtRecPackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel inner (cast hEq a)
    | packFuel, .ref _ inner _, a =>
      have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          ((SymTy.ref _ inner _).substGenerics rs ts trs) =
          evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
            (inner.substGenerics rs ts trs) := by
        simp only [SymTy.substGenerics]; conv => lhs; rw [evalHiCarrierCore.eq_def]
      gtRecPackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel inner (cast hEq a)
    | packFuel, .pattern inner _, a =>
      have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          ((SymTy.pattern inner _).substGenerics rs ts trs) =
          evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
            (inner.substGenerics rs ts trs) := by
        simp only [SymTy.substGenerics]; conv => lhs; rw [evalHiCarrierCore.eq_def]
      gtRecPackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel inner (cast hEq a)
    | packFuel, .array elem _, a =>
      have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          ((SymTy.array elem _).substGenerics rs ts trs) =
          List (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
            (elem.substGenerics rs ts trs)) := by
        simp only [SymTy.substGenerics]; conv => lhs; rw [evalHiCarrierCore.eq_def]
      (gtListMapMOpt (gtRecPackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem) (cast hEq a)).map .list
    | packFuel, .slice elem, a =>
      have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          ((SymTy.slice elem).substGenerics rs ts trs) =
          List (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
            (elem.substGenerics rs ts trs)) := by
        simp only [SymTy.substGenerics]; conv => lhs; rw [evalHiCarrierCore.eq_def]
      (gtListMapMOpt (gtRecPackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem) (cast hEq a)).map .list
    | packFuel, .tuple elems, a =>
      have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          ((SymTy.tuple elems).substGenerics rs ts trs) =
          rightProdType ((elems.map (SymTy.substGenerics rs ts trs)).map
            (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) := by
        simp only [SymTy.substGenerics]; conv => lhs; rw [evalHiCarrierCore.eq_def]
        simp [List.map_map, Function.comp_def]
      (gtRecPackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elems (cast hEq a)).map .tuple
    | _, .typeVar vid, a =>
      if hlt : vid < ts.length then
        have hSub : (SymTy.typeVar vid).substGenerics rs ts trs = ts[vid] := by
          simp only [SymTy.substGenerics, List.getElem?_eq_getElem hlt, Option.getD_some]
        have hArg : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64 (ts[vid]) =
            (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64))[vid]'(by simp [hlt]) := by
          simp [List.getElem_map]
        some (.arg ⟨vid, by simp [hlt]⟩ (cast (congrArg _ hSub |>.trans hArg) a))
      else none
    | packFuel, .adt id' rs' ts' cs' trs', a =>
      if hid : id' = recId then
        if htsEq : ts'.map (SymTy.substGenerics rs ts trs) = ts then
          if hcsEq : cs' = cs then
            have hC : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                ((SymTy.adt id' rs' ts' cs' trs').substGenerics rs ts trs) =
                CrateRecCarrier (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) := by
              obtain ⟨rs'', trs'', hEqS⟩ := gt_substGenerics_adt rs ts trs id' rs' ts' cs' trs'
              rw [hEqS, hid, htsEq, hcsEq]
              exact (gt_rec_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htdRec hnopRec hrecRec hcsRec).symm
            some (cast hC a)
          else none
        else none
      else match htd : (krate.typeDecls[id']?).join with
        | none => none
        | some td' =>
          if hvec : isVecTypeDecl krate td' = true then
            match ts' with
            | [] => none
            | elem :: rest =>
              have : sizeOf elem < sizeOf (SymTy.adt id' rs' (elem :: rest) cs' trs') :=
                SymTy.mem_adt_types_sizeOf_lt (id := id') (rs := rs') (cs := cs') (trs := trs') List.mem_cons_self
              have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                  ((SymTy.adt id' rs' (elem :: rest) cs' trs').substGenerics rs ts trs) =
                  List (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                    (elem.substGenerics rs ts trs)) := by
                obtain ⟨rs'', trs'', hEqS⟩ := gt_substGenerics_adt rs ts trs id' rs' (elem :: rest) cs' trs'
                rw [hEqS, List.map_cons]
                exact (gt_vec_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd hvec).symm
              (gtListMapMOpt (gtRecPackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem) (cast hEq a)).map .list
          else if harc : isArcTypeDecl krate td' = true then
            match ts' with
            | [] => none
            | elem :: rest =>
              have : sizeOf elem < sizeOf (SymTy.adt id' rs' (elem :: rest) cs' trs') :=
                SymTy.mem_adt_types_sizeOf_lt (id := id') (rs := rs') (cs := cs') (trs := trs') List.mem_cons_self
              have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                  ((SymTy.adt id' rs' (elem :: rest) cs' trs').substGenerics rs ts trs) =
                  evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                    (elem.substGenerics rs ts trs) := by
                obtain ⟨rs'', trs'', hEqS⟩ := gt_substGenerics_adt rs ts trs id' rs' (elem :: rest) cs' trs'
                rw [hEqS, List.map_cons]
                exact (gt_arc_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd (Bool.eq_false_iff.mpr hvec) harc).symm
              gtRecPackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem (cast hEq a)
          else if hcell : isCellTypeDecl krate td' = true then
            have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                ((SymTy.adt id' rs' ts' cs' trs').substGenerics rs ts trs) = CellId := by
              obtain ⟨rs'', trs'', hEqS⟩ := gt_substGenerics_adt rs ts trs id' rs' ts' cs' trs'
              rw [hEqS]
              exact (gt_cell_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd (Bool.eq_false_iff.mpr hvec) (Bool.eq_false_iff.mpr harc) hcell).symm
            some (.cellId (cast hEq a))
          else if hmtx : isSpinMutexTypeDecl krate td' = true then
            have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                ((SymTy.adt id' rs' ts' cs' trs').substGenerics rs ts trs) = MutexId := by
              obtain ⟨rs'', trs'', hEqS⟩ := gt_substGenerics_adt rs ts trs id' rs' ts' cs' trs'
              rw [hEqS]
              exact (gt_mutex_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd (Bool.eq_false_iff.mpr hvec) (Bool.eq_false_iff.mpr harc) (Bool.eq_false_iff.mpr hcell) hmtx).symm
            some (.mutexId (cast hEq a))
          else match packFuel with
            | 0 => none
            | packFuel' + 1 =>
              if hnop' : isCrateOpaqueWithExt krate extAdtMap id' td' ((ts'.map (SymTy.substGenerics rs ts trs)).map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs' = false then
                if hcs' : cs'.length = td'.generics.numConsts then
                  if hnrec' : isAdtRecursive krate id' = false then
                    match hkd' : td'.kind with
                    | .Struct fields' =>
                      match hraw' : SymTy.ofLLBCTyList? krate aliasFuel (fields'.map fun f => gtSubstLLBCConsts cs' f.ty) 0 with
                      | none => none
                      | some rawTys' =>
                        if hok' : rawTys'.all (adtFuelOk krate aliasFuel 32 ·) = true ∧ rawTys'.all (symTyAllTypeVarsLt ts'.length ·) = true then
                          have hEq := gt_nonrec_struct_carrier_subst_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd?
                            htd hnop' hnrec' hkd' hcs' hraw' hok'
                          (gtRecPackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec
                            packFuel' (rawTys'.map (SymTy.substGenerics rs' ts' trs')) (cast hEq.symm a)).map .structVal
                        else none
                    | .Enum variants' =>
                      match hvraw' : gtMapMOption (fun vd =>
                          SymTy.ofLLBCTyList? krate aliasFuel (vd.fields.map fun f => gtSubstLLBCConsts cs' f.ty) 0) variants' with
                      | none => none
                      | some vRawTys' =>
                        if hlen' : vRawTys'.length = variants'.length then
                          if hok' : vRawTys'.all (·.all (adtFuelOk krate aliasFuel 32 ·)) = true ∧
                              vRawTys'.all (·.all (symTyAllTypeVarsLt ts'.length ·)) = true then
                            have hEq := gt_nonrec_enum_carrier_subst_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd?
                              htd hnop' hnrec' hkd' hcs' hvraw' hok'
                            let ⟨⟨vid, hltM⟩, v_raw⟩ := cast hEq.symm a
                            have hlt' : vid < variants'.length := by simp [hlen'] at hltM; exact hltM
                            let vd := variants'[vid]
                            let rawTys' := vRawTys'[vid]'(hlen' ▸ hlt')
                            have hIdx : (vRawTys'.map fun rts => rightProdType
                                (((rts.map (SymTy.substGenerics rs' ts' trs')).map (SymTy.substGenerics rs ts trs)).map
                                  (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)))[vid]'hltM =
                                rightProdType (((rawTys'.map (SymTy.substGenerics rs' ts' trs')).map (SymTy.substGenerics rs ts trs)).map
                                  (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) := by
                              simp [List.getElem_map, rawTys']
                            (gtRecPackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec
                              packFuel' (rawTys'.map (SymTy.substGenerics rs' ts' trs')) (cast hIdx v_raw)).map
                              fun fs => .enumVal vid vd.discriminant.value fs
                          else none
                        else none
                    | _ => none
                  else none
                else none
              else none
    | _, _, _ => none
  termination_by f rawTy _ => (f, sizeOf rawTy)
  decreasing_by
    all_goals (simp_wf; first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; (try simp only [SymTy.adt.sizeOf_spec] at *); omega))

  private def gtRecPackTuple? {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
      {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
      (layouts : Fin numTypes → RustLayout)
      (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
      (recId : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (tdRec : TypeDecl) (htdRec : (krate.typeDecls[recId]?).join = some tdRec)
      (hnopRec : isCrateOpaqueWithExt krate extAdtMap recId tdRec (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs = false)
      (hrecRec : isAdtRecursive krate recId = true)
      (hcsRec : cs.length = tdRec.generics.numConsts) :
      Nat → ∀ (rawTys : List SymTy),
        rightProdType ((rawTys.map (SymTy.substGenerics rs ts trs)).map
          (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) →
        Option (List (CrateRecCarrier (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64))))
    | _, [], _ => some []
    | packFuel, [r], a => (gtRecPackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel r a).map (· :: [])
    | packFuel, r₁ :: r₂ :: rest, (a₁, tl) =>
      match gtRecPackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel r₁ a₁,
            gtRecPackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel (r₂ :: rest) tl with
      | some x₁, some xs => some (x₁ :: xs)
      | _, _ => none
  termination_by f rawTys _ => (f, sizeOf rawTys)
  decreasing_by
    all_goals (simp_wf; apply Prod.Lex.right; (try simp only [SymTy.adt.sizeOf_spec] at *); omega)
end

mutual
  private def gtRecUnpackVal? {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
      {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
      (layouts : Fin numTypes → RustLayout)
      (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
      (recId : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (tdRec : TypeDecl) (htdRec : (krate.typeDecls[recId]?).join = some tdRec)
      (hnopRec : isCrateOpaqueWithExt krate extAdtMap recId tdRec (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs = false)
      (hrecRec : isAdtRecursive krate recId = true)
      (hcsRec : cs.length = tdRec.generics.numConsts) :
      Nat → ∀ (rawTy : SymTy),
        CrateRecCarrier (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) →
        Option (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          (rawTy.substGenerics rs ts trs))
    | _, .scalar (.Integer (.Unsigned uty)), .uint uty' u =>
      if h : uty' = uty then
        some (cast (by subst h; simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) u)
      else none
    | _, .scalar (.Integer (.Signed ity)), .sint ity' i =>
      if h : ity' = ity then
        some (cast (by subst h; simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) i)
      else none
    | _, .scalar .Bool, .bool b =>
      some (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) b)
    | _, .scalar .Char, .char c =>
      some (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) c)
    | _, .scalar (.Float _), .float f =>
      some (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) f)
    | _, .rawPtr _ _, .usize u =>
      some (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) u)
    | _, .fnDef _ _, .unit =>
      some (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) ())
    | _, .never, .never e =>
      some (cast (by simp [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]) e)
    | packFuel, .box inner, rv =>
      have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          (inner.substGenerics rs ts trs) = evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64 ((SymTy.box inner).substGenerics rs ts trs) := by
        simp only [SymTy.substGenerics]; conv => rhs; rw [evalHiCarrierCore.eq_def]
      (gtRecUnpackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel inner rv).map (cast hEq)
    | packFuel, .ref _ inner _, rv =>
      have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          (inner.substGenerics rs ts trs) = evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64 ((SymTy.ref _ inner _).substGenerics rs ts trs) := by
        simp only [SymTy.substGenerics]; conv => rhs; rw [evalHiCarrierCore.eq_def]
      (gtRecUnpackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel inner rv).map (cast hEq)
    | packFuel, .pattern inner _, rv =>
      have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          (inner.substGenerics rs ts trs) = evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64 ((SymTy.pattern inner _).substGenerics rs ts trs) := by
        simp only [SymTy.substGenerics]; conv => rhs; rw [evalHiCarrierCore.eq_def]
      (gtRecUnpackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel inner rv).map (cast hEq)
    | packFuel, .array elem _, .list xs =>
      have hEq : List (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
            (elem.substGenerics rs ts trs)) =
          evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
            ((SymTy.array elem _).substGenerics rs ts trs) := by
        simp only [SymTy.substGenerics]; conv => rhs; rw [evalHiCarrierCore.eq_def]
      (gtListMapMOpt (gtRecUnpackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem) xs).map (cast hEq)
    | packFuel, .slice elem, .list xs =>
      have hEq : List (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
            (elem.substGenerics rs ts trs)) =
          evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
            ((SymTy.slice elem).substGenerics rs ts trs) := by
        simp only [SymTy.substGenerics]; conv => rhs; rw [evalHiCarrierCore.eq_def]
      (gtListMapMOpt (gtRecUnpackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem) xs).map (cast hEq)
    | packFuel, .tuple elems, .tuple fs =>
      have hEq : rightProdType ((elems.map (SymTy.substGenerics rs ts trs)).map
            (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) =
          evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
            ((SymTy.tuple elems).substGenerics rs ts trs) := by
        simp only [SymTy.substGenerics]; conv => rhs; rw [evalHiCarrierCore.eq_def]
        simp [List.map_map, Function.comp_def]
      (gtRecUnpackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elems fs).map (cast hEq)
    | _, .typeVar vid, .arg i val =>
      if hlt : vid < ts.length then
        if heq : i.1 = vid then
          have hSub : ts[vid] = (SymTy.typeVar vid).substGenerics rs ts trs := by
            simp only [SymTy.substGenerics, List.getElem?_eq_getElem hlt, Option.getD_some]
          have hArg : (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64))[i] =
              evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64 (ts[vid]) := by
            simp [List.getElem_map, heq]
          some (cast (hArg.trans (congrArg _ hSub)) val)
        else none
      else none
    | packFuel, .adt id' rs' ts' cs' trs', rv =>
      if hid : id' = recId then
        if htsEq : ts'.map (SymTy.substGenerics rs ts trs) = ts then
          if hcsEq : cs' = cs then
            have hC : CrateRecCarrier (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) =
                evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                  ((SymTy.adt id' rs' ts' cs' trs').substGenerics rs ts trs) := by
              obtain ⟨rs'', trs'', hEqS⟩ := gt_substGenerics_adt rs ts trs id' rs' ts' cs' trs'
              rw [hEqS, hid, htsEq, hcsEq]
              exact gt_rec_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htdRec hnopRec hrecRec hcsRec
            some (cast hC rv)
          else none
        else none
      else match htd : (krate.typeDecls[id']?).join with
        | none => none
        | some td' =>
          if hvec : isVecTypeDecl krate td' = true then
            match ts', rv with
            | elem :: rest, .list xs =>
              have : sizeOf elem < sizeOf (SymTy.adt id' rs' (elem :: rest) cs' trs') :=
                SymTy.mem_adt_types_sizeOf_lt (id := id') (rs := rs') (cs := cs') (trs := trs') List.mem_cons_self
              have hEq : List (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                    (elem.substGenerics rs ts trs)) =
                  evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                    ((SymTy.adt id' rs' (elem :: rest) cs' trs').substGenerics rs ts trs) := by
                obtain ⟨rs'', trs'', hEqS⟩ := gt_substGenerics_adt rs ts trs id' rs' (elem :: rest) cs' trs'
                rw [hEqS, List.map_cons]
                exact gt_vec_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd hvec
              (gtListMapMOpt (gtRecUnpackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem) xs).map (cast hEq)
            | _, _ => none
          else if harc : isArcTypeDecl krate td' = true then
            match ts' with
            | [] => none
            | elem :: rest =>
              have : sizeOf elem < sizeOf (SymTy.adt id' rs' (elem :: rest) cs' trs') :=
                SymTy.mem_adt_types_sizeOf_lt (id := id') (rs := rs') (cs := cs') (trs := trs') List.mem_cons_self
              have hEq : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                    (elem.substGenerics rs ts trs) =
                  evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                    ((SymTy.adt id' rs' (elem :: rest) cs' trs').substGenerics rs ts trs) := by
                obtain ⟨rs'', trs'', hEqS⟩ := gt_substGenerics_adt rs ts trs id' rs' (elem :: rest) cs' trs'
                rw [hEqS, List.map_cons]
                exact gt_arc_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd (Bool.eq_false_iff.mpr hvec) harc
              (gtRecUnpackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem rv).map (cast hEq)
          else if hcell : isCellTypeDecl krate td' = true then
            match rv with
            | .cellId cid =>
              have hEq : CellId = evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                  ((SymTy.adt id' rs' ts' cs' trs').substGenerics rs ts trs) := by
                obtain ⟨rs'', trs'', hEqS⟩ := gt_substGenerics_adt rs ts trs id' rs' ts' cs' trs'
                rw [hEqS]
                exact gt_cell_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd (Bool.eq_false_iff.mpr hvec) (Bool.eq_false_iff.mpr harc) hcell
              some (cast hEq cid)
            | _ => none
          else if hmtx : isSpinMutexTypeDecl krate td' = true then
            match rv with
            | .mutexId mid =>
              have hEq : MutexId = evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
                  ((SymTy.adt id' rs' ts' cs' trs').substGenerics rs ts trs) := by
                obtain ⟨rs'', trs'', hEqS⟩ := gt_substGenerics_adt rs ts trs id' rs' ts' cs' trs'
                rw [hEqS]
                exact gt_mutex_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd (Bool.eq_false_iff.mpr hvec) (Bool.eq_false_iff.mpr harc) (Bool.eq_false_iff.mpr hcell) hmtx
              some (cast hEq mid)
            | _ => none
          else match packFuel with
            | 0 => none
            | packFuel' + 1 =>
              if hnop' : isCrateOpaqueWithExt krate extAdtMap id' td' ((ts'.map (SymTy.substGenerics rs ts trs)).map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs' = false then
                if hcs' : cs'.length = td'.generics.numConsts then
                  if hnrec' : isAdtRecursive krate id' = false then
                    match hkd' : td'.kind with
                    | .Struct fields' =>
                      match rv with
                      | .structVal fs =>
                        match hraw' : SymTy.ofLLBCTyList? krate aliasFuel (fields'.map fun f => gtSubstLLBCConsts cs' f.ty) 0 with
                        | none => none
                        | some rawTys' =>
                          if hok' : rawTys'.all (adtFuelOk krate aliasFuel 32 ·) = true ∧ rawTys'.all (symTyAllTypeVarsLt ts'.length ·) = true then
                            have hEq := gt_nonrec_struct_carrier_subst_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd?
                              htd hnop' hnrec' hkd' hcs' hraw' hok'
                            (gtRecUnpackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec
                              packFuel' (rawTys'.map (SymTy.substGenerics rs' ts' trs')) fs).map (cast hEq)
                          else none
                      | _ => none
                    | .Enum variants' =>
                      match rv with
                      | .enumVal vid disc fs =>
                        match hvraw' : gtMapMOption (fun vd =>
                            SymTy.ofLLBCTyList? krate aliasFuel (vd.fields.map fun f => gtSubstLLBCConsts cs' f.ty) 0) variants' with
                        | none => none
                        | some vRawTys' =>
                          if hlen' : vRawTys'.length = variants'.length then
                            if hok' : vRawTys'.all (·.all (adtFuelOk krate aliasFuel 32 ·)) = true ∧
                                vRawTys'.all (·.all (symTyAllTypeVarsLt ts'.length ·)) = true then
                              if hlt' : vid < variants'.length then
                                let vd := variants'[vid]
                                if disc == vd.discriminant.value then
                                  let rawTys' := vRawTys'[vid]'(hlen' ▸ hlt')
                                  have hEq := gt_nonrec_enum_carrier_subst_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd?
                                    htd hnop' hnrec' hkd' hcs' hvraw' hok'
                                  have hIdx : (vRawTys'.map fun rts => rightProdType
                                      (((rts.map (SymTy.substGenerics rs' ts' trs')).map (SymTy.substGenerics rs ts trs)).map
                                        (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)))[vid]'(by simp [hlt', hlen']) =
                                      rightProdType (((rawTys'.map (SymTy.substGenerics rs' ts' trs')).map (SymTy.substGenerics rs ts trs)).map
                                        (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) := by
                                    simp [List.getElem_map, rawTys']
                                  (gtRecUnpackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec
                                    packFuel' (rawTys'.map (SymTy.substGenerics rs' ts' trs')) fs).map
                                    fun tup => cast hEq (⟨⟨vid, by simp [hlt', hlen']⟩, cast hIdx.symm tup⟩ : EnumCarrier _)
                                else none
                              else none
                            else none
                          else none
                      | _ => none
                    | _ => none
                  else none
                else none
              else none
    | _, _, _ => none
  termination_by f rawTy _ => (f, sizeOf rawTy)
  decreasing_by
    all_goals (simp_wf; first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; (try simp only [SymTy.adt.sizeOf_spec] at *); omega))

  private def gtRecUnpackTuple? {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
      {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
      (layouts : Fin numTypes → RustLayout)
      (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
      (recId : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (tdRec : TypeDecl) (htdRec : (krate.typeDecls[recId]?).join = some tdRec)
      (hnopRec : isCrateOpaqueWithExt krate extAdtMap recId tdRec (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs = false)
      (hrecRec : isAdtRecursive krate recId = true)
      (hcsRec : cs.length = tdRec.generics.numConsts) :
      Nat → ∀ (rawTys : List SymTy),
        List (CrateRecCarrier (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64))) →
        Option (rightProdType ((rawTys.map (SymTy.substGenerics rs ts trs)).map
          (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)))
    | _, [], [] => some ()
    | packFuel, [r], [x] => gtRecUnpackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel r x
    | packFuel, r₁ :: r₂ :: rest, x₁ :: x₂ :: xs =>
      match gtRecUnpackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel r₁ x₁,
            gtRecUnpackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel (r₂ :: rest) (x₂ :: xs) with
      | some a₁, some tl => some (a₁, tl)
      | _, _ => none
    | _, _, _ => none
  termination_by f rawTys _ => (f, sizeOf rawTys)
  decreasing_by
    all_goals (simp_wf; apply Prod.Lex.right; (try simp only [SymTy.adt.sizeOf_spec] at *); omega)
end

private theorem cast_cast_eq_rfl {α β : Type _} (h1 : α = β) (h2 : β = α) (x : α) :
    cast h2 (cast h1 x) = x := by subst h1; rfl

mutual
  private theorem gtRecUnpackVal?_pack {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
      {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
      (layouts : Fin numTypes → RustLayout)
      (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
      (recId : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (tdRec : TypeDecl) (htdRec : (krate.typeDecls[recId]?).join = some tdRec)
      (hnopRec : isCrateOpaqueWithExt krate extAdtMap recId tdRec (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs = false)
      (hrecRec : isAdtRecursive krate recId = true)
      (hcsRec : cs.length = tdRec.generics.numConsts) :
      ∀ (packFuel : Nat) (rawTy : SymTy)
        (a : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          (rawTy.substGenerics rs ts trs))
        (rv : CrateRecCarrier (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64))),
        gtRecPackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel rawTy a = some rv →
        gtRecUnpackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel rawTy rv = some a
    | _, .scalar (.Integer (.Unsigned _)), a, rv, h | _, .scalar (.Integer (.Signed _)), a, rv, h
    | _, .scalar .Bool, a, rv, h | _, .scalar .Char, a, rv, h | _, .scalar (.Float _), a, rv, h
    | _, .rawPtr _ _, a, rv, h => by
      rw [gtRecPackVal?.eq_def] at h; simp only [Option.some.injEq] at h; subst h; rw [gtRecUnpackVal?.eq_def]; simp
    | _, .fnDef fid fargs, a, rv, h => by
      rw [gtRecPackVal?.eq_def] at h; simp only [Option.some.injEq] at h; subst h
      have hunit : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          ((SymTy.fnDef fid fargs).substGenerics rs ts trs) = Unit := by
        simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]
      rw [gtRecUnpackVal?.eq_def]; simp only [Option.some.injEq]
      rw [← cast_cast_eq_rfl hunit hunit.symm a]
    | _, .never, a, _, _ => by
      have hempty : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          ((SymTy.never).substGenerics rs ts trs) = Empty := by
        simp only [SymTy.substGenerics]; rw [evalHiCarrierCore.eq_def]
      exact Empty.elim (cast hempty a)
    | packFuel, .box inner, a, rv, h => by
      rw [gtRecPackVal?.eq_def] at h; dsimp only at h
      have ih := gtRecUnpackVal?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel inner _ rv h
      rw [gtRecUnpackVal?.eq_def]; simp only [ih, Option.map_some, Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
    | packFuel, .ref _ inner _, a, rv, h => by
      rw [gtRecPackVal?.eq_def] at h; dsimp only at h
      have ih := gtRecUnpackVal?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel inner _ rv h
      rw [gtRecUnpackVal?.eq_def]; simp only [ih, Option.map_some, Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
    | packFuel, .pattern inner _, a, rv, h => by
      rw [gtRecPackVal?.eq_def] at h; dsimp only at h
      have ih := gtRecUnpackVal?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel inner _ rv h
      rw [gtRecUnpackVal?.eq_def]; simp only [ih, Option.map_some, Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
    | packFuel, .array elem _, a, rv, h => by
      rw [gtRecPackVal?.eq_def] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
      rcases h with ⟨xs, hxs, rfl⟩
      have hrt := gtListMapMOpt_roundtrip (fun x y hxy =>
        gtRecUnpackVal?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem x y hxy) hxs
      rw [gtRecUnpackVal?.eq_def]; simp only [hrt, Option.map_some, Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
    | packFuel, .slice elem, a, rv, h => by
      rw [gtRecPackVal?.eq_def] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
      rcases h with ⟨xs, hxs, rfl⟩
      have hrt := gtListMapMOpt_roundtrip (fun x y hxy =>
        gtRecUnpackVal?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem x y hxy) hxs
      rw [gtRecUnpackVal?.eq_def]; simp only [hrt, Option.map_some, Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
    | packFuel, .tuple elems, a, rv, h => by
      rw [gtRecPackVal?.eq_def] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
      rcases h with ⟨fs, hfs, rfl⟩
      have hrt := gtRecUnpackTuple?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elems _ fs hfs
      rw [gtRecUnpackVal?.eq_def]; simp only [hrt, Option.map_some, Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
    | _, .typeVar vid, a, rv, h => by
      rw [gtRecPackVal?.eq_def] at h; dsimp only at h
      by_cases hlt : vid < ts.length
      · rw [dite_eq_left hlt] at h; simp only [Option.some.injEq] at h; subst h
        rw [gtRecUnpackVal?.eq_def]; dsimp only
        rw [dite_eq_left hlt]; simp only [↓reduceDIte, Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
      · rw [dite_eq_right hlt] at h; cases h
    | packFuel, .adt id' rs' ts' cs' trs', a, rv, h => by
      rw [gtRecPackVal?.eq_def] at h; dsimp only at h
      by_cases hid : id' = recId
      · rw [dite_eq_left hid] at h
        split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i htsEq hcsEq
        simp only [Option.some.injEq] at h; subst h
        rw [gtRecUnpackVal?.eq_def]; dsimp only
        rw [dite_eq_left hid, dite_eq_left htsEq, dite_eq_left hcsEq]
        simp only [Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
      · rw [dite_eq_right hid] at h
        split at h; · cases h
        rename_i td' htd
        rw [gtRecUnpackVal?.eq_def]; dsimp only; rw [dite_eq_right hid]
        split
        · rename_i htd'; rw [htd] at htd'; cases htd'
        rename_i td'_1 htd'
        have htdEq : td' = td'_1 := by rw [htd] at htd'; injection htd'
        subst htdEq
        by_cases hvec : isVecTypeDecl krate td' = true
        · rw [dite_eq_left hvec] at h ⊢
          cases ts' with
          | nil => cases h
          | cons elem rest =>
            have : sizeOf elem < sizeOf (SymTy.adt id' rs' (elem :: rest) cs' trs') :=
              SymTy.mem_adt_types_sizeOf_lt (id := id') (rs := rs') (cs := cs') (trs := trs') List.mem_cons_self
            dsimp only at h; rw [Option.map_eq_some_iff] at h
            rcases h with ⟨xs, hxs, rfl⟩
            have hrt := gtListMapMOpt_roundtrip (fun x y hxy =>
              gtRecUnpackVal?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem x y hxy) hxs
            simp only [hrt, Option.map_some, Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
        · rw [dite_eq_right hvec] at h ⊢
          by_cases harc : isArcTypeDecl krate td' = true
          · rw [dite_eq_left harc] at h ⊢
            cases ts' with
            | nil => cases h
            | cons elem rest =>
              have : sizeOf elem < sizeOf (SymTy.adt id' rs' (elem :: rest) cs' trs') :=
                SymTy.mem_adt_types_sizeOf_lt (id := id') (rs := rs') (cs := cs') (trs := trs') List.mem_cons_self
              dsimp only at h
              have ih := gtRecUnpackVal?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem _ rv h
              simp only [ih, Option.map_some, Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
          · rw [dite_eq_right harc] at h ⊢
            by_cases hcell : isCellTypeDecl krate td' = true
            · rw [dite_eq_left hcell] at h ⊢
              simp only [Option.some.injEq] at h; subst h
              simp only [Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
            · rw [dite_eq_right hcell] at h ⊢
              by_cases hmtx : isSpinMutexTypeDecl krate td' = true
              · rw [dite_eq_left hmtx] at h ⊢
                simp only [Option.some.injEq] at h; subst h
                simp only [Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
              · rw [dite_eq_right hmtx] at h ⊢
                cases packFuel with
                | zero => cases h
                | succ packFuel' =>
                  dsimp only at h ⊢
                  split at h <;> try contradiction
                  rename_i hnop'
                  split at h <;> try contradiction
                  rename_i hcs'
                  split at h <;> try contradiction
                  rename_i hnrec'
                  rw [dite_eq_left hnop', dite_eq_left hcs', dite_eq_left hnrec']
                  split at h
                  · rename_i fields' hkd'
                    split at h; · cases h
                    rename_i rawTys' hraw'
                    split at h <;> try contradiction
                    rename_i hok'
                    rw [Option.map_eq_some_iff] at h
                    rcases h with ⟨fs, hfs, rfl⟩
                    have ih := gtRecUnpackTuple?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel' (rawTys'.map (SymTy.substGenerics rs' ts' trs')) _ fs hfs
                    simp only [dite_eq_left hok', ih, Option.map_some, Option.some.injEq]
                    exact cast_cast_eq_rfl _ _ a
                  · rename_i variants' hkd'
                    split at h; · cases h
                    rename_i vRawTys' hvraw'
                    split at h <;> try contradiction
                    rename_i hlen'
                    split at h <;> try contradiction
                    rename_i hok'
                    simp only [dite_eq_left hlen', dite_eq_left hok']
                    rcases hca : cast (gt_nonrec_enum_carrier_subst_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd?
                      (rs' := rs') (trs' := trs') (rs := rs) (ts := ts) (trs := trs)
                      htd hnop' hnrec' hkd' hcs' hvraw' hok').symm a with ⟨⟨vid, hltM⟩, v_raw⟩
                    rw [hca] at h; dsimp only at h
                    rw [Option.map_eq_some_iff] at h
                    rcases h with ⟨fs, hfs, rfl⟩
                    have hlt' : vid < variants'.length := by simp [hlen'] at hltM; exact hltM
                    have ih := gtRecUnpackTuple?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel' ((vRawTys'[vid]'(hlen' ▸ hlt')).map (SymTy.substGenerics rs' ts' trs')) _ fs hfs
                    simp only [dite_eq_left hlt', beq_self_eq_true, ↓reduceIte, ih, Option.map_some, Option.some.injEq]
                    have hEq := gt_nonrec_enum_carrier_subst_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd?
                      (rs' := rs') (trs' := trs') (rs := rs) (ts := ts) (trs := trs)
                      htd hnop' hnrec' hkd' hcs' hvraw' hok'
                    rw [cast_cast_eq_rfl _ _ v_raw]
                    have hpair : (⟨⟨vid, hltM⟩, v_raw⟩ : EnumCarrier _) = cast hEq.symm a := hca.symm
                    calc
                      cast hEq ⟨⟨vid, hltM⟩, v_raw⟩ = cast hEq (cast hEq.symm a) := congrArg (cast hEq) hpair
                      _ = a := cast_cast_eq_rfl _ _ a
                  · cases h
    | _, .fnPtr _ _, _, _, h => by rw [gtRecPackVal?.eq_def] at h; cases h
    | _, .traitType _ _, _, _, h => by rw [gtRecPackVal?.eq_def] at h; cases h
  termination_by packFuel rawTy _ _ _ => (packFuel, sizeOf rawTy)
  decreasing_by
    all_goals (subst_vars; simp_wf; first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; decreasing_tactic))

  private theorem gtRecUnpackTuple?_pack {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
      {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
      (layouts : Fin numTypes → RustLayout)
      (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
      (recId : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (tdRec : TypeDecl) (htdRec : (krate.typeDecls[recId]?).join = some tdRec)
      (hnopRec : isCrateOpaqueWithExt krate extAdtMap recId tdRec (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs = false)
      (hrecRec : isAdtRecursive krate recId = true)
      (hcsRec : cs.length = tdRec.generics.numConsts) :
      ∀ (packFuel : Nat) (rawTys : List SymTy)
        (tup : rightProdType ((rawTys.map (SymTy.substGenerics rs ts trs)).map
          (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)))
        (fs : List (CrateRecCarrier (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)))),
        gtRecPackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel rawTys tup = some fs →
        gtRecUnpackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel rawTys fs = some tup
    | _, [], (), fs, h => by
      rw [gtRecPackTuple?.eq_def] at h; simp only [Option.some.injEq] at h; subst h
      rw [gtRecUnpackTuple?.eq_def]
    | packFuel, [r], a, fs, h => by
      rw [gtRecPackTuple?.eq_def] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
      rcases h with ⟨x, hx, rfl⟩
      rw [gtRecUnpackTuple?.eq_def]
      exact gtRecUnpackVal?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel r a x hx
    | packFuel, r₁ :: r₂ :: rest, (a₁, tl), fs, h => by
      rw [gtRecPackTuple?.eq_def] at h; dsimp only at h
      cases hx₁ : gtRecPackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel r₁ a₁ with
      | none => rw [hx₁] at h; cases h
      | some x₁ =>
        rw [hx₁] at h
        cases hxs : gtRecPackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel (r₂ :: rest) tl with
        | none => rw [hxs] at h; cases h
        | some xs =>
          rw [hxs] at h; simp only [Option.some.injEq] at h; subst h
          have h1 := gtRecUnpackVal?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel r₁ a₁ x₁ hx₁
          have h2 := gtRecUnpackTuple?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel (r₂ :: rest) tl xs hxs
          cases xs with
          | nil =>
            cases rest with
            | nil =>
              rw [gtRecPackTuple?.eq_def] at hxs; dsimp only at hxs; rw [Option.map_eq_some_iff] at hxs
              rcases hxs with ⟨_, _, hcon⟩; cases hcon
            | cons r₃ rest' =>
              rcases tl with ⟨a₂, tl'⟩
              rw [gtRecPackTuple?.eq_def] at hxs; dsimp only at hxs; split at hxs <;> cases hxs
          | cons x₂ xs' =>
            rw [gtRecUnpackTuple?.eq_def]; dsimp only; rw [h1, h2]
  termination_by packFuel rawTys _ _ => (packFuel, sizeOf rawTys)
  decreasing_by
    all_goals (simp_wf; apply Prod.Lex.right; try omega)
end

mutual
  private theorem gtRecPackVal?_unpack {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
      {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
      (layouts : Fin numTypes → RustLayout)
      (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
      (recId : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (tdRec : TypeDecl) (htdRec : (krate.typeDecls[recId]?).join = some tdRec)
      (hnopRec : isCrateOpaqueWithExt krate extAdtMap recId tdRec (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs = false)
      (hrecRec : isAdtRecursive krate recId = true)
      (hcsRec : cs.length = tdRec.generics.numConsts) :
      ∀ (packFuel : Nat) (rawTy : SymTy)
        (rv : CrateRecCarrier (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)))
        (a : evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
          (rawTy.substGenerics rs ts trs)),
        gtRecUnpackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel rawTy rv = some a →
        gtRecPackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel rawTy a = some rv
    | _, .scalar (.Integer (.Unsigned _)), rv, a, h => by
      cases rv <;> try (rw [gtRecUnpackVal?.eq_def] at h; cases h; done)
      rename_i uty' u; rw [gtRecUnpackVal?.eq_def] at h; dsimp only at h; split at h <;> try contradiction
      rename_i heq; subst uty'; simp only [Option.some.injEq] at h; subst h; rw [gtRecPackVal?.eq_def]; simp only [Option.some.injEq]; exact congrArg (CrateRecCarrier.uint _) (cast_cast_eq_rfl _ _ u)
    | _, .scalar (.Integer (.Signed _)), rv, a, h => by
      cases rv <;> try (rw [gtRecUnpackVal?.eq_def] at h; cases h; done)
      rename_i ity' i; rw [gtRecUnpackVal?.eq_def] at h; dsimp only at h; split at h <;> try contradiction
      rename_i heq; subst ity'; simp only [Option.some.injEq] at h; subst h; rw [gtRecPackVal?.eq_def]; simp only [Option.some.injEq]; exact congrArg (CrateRecCarrier.sint _) (cast_cast_eq_rfl _ _ i)
    | _, .scalar .Bool, rv, a, h => by
      cases rv <;> try (rw [gtRecUnpackVal?.eq_def] at h; cases h; done)
      rename_i b; rw [gtRecUnpackVal?.eq_def] at h; simp only [Option.some.injEq] at h; subst h; rw [gtRecPackVal?.eq_def]; simp only [Option.some.injEq]; exact congrArg CrateRecCarrier.bool (cast_cast_eq_rfl _ _ b)
    | _, .scalar .Char, rv, a, h => by
      cases rv <;> try (rw [gtRecUnpackVal?.eq_def] at h; cases h; done)
      rename_i c; rw [gtRecUnpackVal?.eq_def] at h; simp only [Option.some.injEq] at h; subst h; rw [gtRecPackVal?.eq_def]; simp only [Option.some.injEq]; exact congrArg CrateRecCarrier.char (cast_cast_eq_rfl _ _ c)
    | _, .scalar (.Float _), rv, a, h => by
      cases rv <;> try (rw [gtRecUnpackVal?.eq_def] at h; cases h; done)
      rename_i f; rw [gtRecUnpackVal?.eq_def] at h; simp only [Option.some.injEq] at h; subst h; rw [gtRecPackVal?.eq_def]; simp only [Option.some.injEq]; exact congrArg CrateRecCarrier.float (cast_cast_eq_rfl _ _ f)
    | _, .rawPtr _ _, rv, a, h => by
      cases rv <;> try (rw [gtRecUnpackVal?.eq_def] at h; cases h; done)
      rename_i u; rw [gtRecUnpackVal?.eq_def] at h; simp only [Option.some.injEq] at h; subst h; rw [gtRecPackVal?.eq_def]; simp only [Option.some.injEq]; exact congrArg CrateRecCarrier.usize (cast_cast_eq_rfl _ _ u)
    | _, .fnDef _ _, rv, a, h => by
      cases rv <;> try (rw [gtRecUnpackVal?.eq_def] at h; cases h; done)
      rw [gtRecPackVal?.eq_def]
    | _, .never, rv, a, h => by cases rv <;> (rw [gtRecUnpackVal?.eq_def] at h; contradiction)
    | packFuel, .box inner, rv, a, h => by
      rw [gtRecUnpackVal?.eq_def] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
      rcases h with ⟨a', ha', rfl⟩
      have ih := gtRecPackVal?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel inner rv a' ha'
      rw [gtRecPackVal?.eq_def]; simp only [cast_cast_eq_rfl, ih]
    | packFuel, .ref _ inner _, rv, a, h => by
      rw [gtRecUnpackVal?.eq_def] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
      rcases h with ⟨a', ha', rfl⟩
      have ih := gtRecPackVal?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel inner rv a' ha'
      rw [gtRecPackVal?.eq_def]; simp only [cast_cast_eq_rfl, ih]
    | packFuel, .pattern inner _, rv, a, h => by
      rw [gtRecUnpackVal?.eq_def] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
      rcases h with ⟨a', ha', rfl⟩
      have ih := gtRecPackVal?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel inner rv a' ha'
      rw [gtRecPackVal?.eq_def]; simp only [cast_cast_eq_rfl, ih]
    | packFuel, .array elem _, rv, a, h => by
      cases rv <;> try (rw [gtRecUnpackVal?.eq_def] at h; cases h; done)
      rename_i xs; rw [gtRecUnpackVal?.eq_def] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
      rcases h with ⟨as', has', rfl⟩
      have hrt := gtListMapMOpt_roundtrip (fun y x hyx =>
        gtRecPackVal?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem y x hyx) has'
      rw [gtRecPackVal?.eq_def]; simp only [cast_cast_eq_rfl, hrt, Option.map_some]
    | packFuel, .slice elem, rv, a, h => by
      cases rv <;> try (rw [gtRecUnpackVal?.eq_def] at h; cases h; done)
      rename_i xs; rw [gtRecUnpackVal?.eq_def] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
      rcases h with ⟨as', has', rfl⟩
      have hrt := gtListMapMOpt_roundtrip (fun y x hyx =>
        gtRecPackVal?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem y x hyx) has'
      rw [gtRecPackVal?.eq_def]; simp only [cast_cast_eq_rfl, hrt, Option.map_some]
    | packFuel, .tuple elems, rv, a, h => by
      cases rv <;> try (rw [gtRecUnpackVal?.eq_def] at h; cases h; done)
      rename_i fs; rw [gtRecUnpackVal?.eq_def] at h; dsimp only at h; rw [Option.map_eq_some_iff] at h
      rcases h with ⟨tup, htup, rfl⟩
      have hrt := gtRecPackTuple?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elems fs tup htup
      rw [gtRecPackVal?.eq_def]; simp only [cast_cast_eq_rfl, hrt, Option.map_some]
    | _, .typeVar vid, rv, a, h => by
      cases rv <;> try (rw [gtRecUnpackVal?.eq_def] at h; cases h; done)
      rename_i i val; rw [gtRecUnpackVal?.eq_def] at h; dsimp only at h
      by_cases hlt : vid < ts.length
      · rw [dite_eq_left hlt] at h
        split at h <;> try contradiction
        rename_i heq; simp only [Option.some.injEq] at h; subst h
        rw [gtRecPackVal?.eq_def]; dsimp only
        rw [dite_eq_left hlt]; simp only [Option.some.injEq]
        have hi : i = ⟨vid, by simp [hlt]⟩ := Fin.ext heq; subst hi
        exact congrArg (CrateRecCarrier.arg ⟨vid, by simp [hlt]⟩) (cast_cast_eq_rfl _ _ val)
      · rw [dite_eq_right hlt] at h; cases h
    | packFuel, .adt id' rs' ts' cs' trs', rv, a, h => by
      rw [gtRecUnpackVal?.eq_def] at h; dsimp only at h
      by_cases hid : id' = recId
      · rw [dite_eq_left hid] at h
        split at h <;> try contradiction
        split at h <;> try contradiction
        rename_i htsEq hcsEq; simp only [Option.some.injEq] at h; subst h
        rw [gtRecPackVal?.eq_def]; dsimp only
        rw [dite_eq_left hid, dite_eq_left htsEq, dite_eq_left hcsEq]
        simp only [Option.some.injEq]; exact cast_cast_eq_rfl _ _ rv
      · rw [dite_eq_right hid] at h
        split at h; · cases h
        rename_i td' htd
        rw [gtRecPackVal?.eq_def]; dsimp only; rw [dite_eq_right hid]
        split
        · rename_i htd'; rw [htd] at htd'; cases htd'
        rename_i td'_1 htd'
        have htdEq : td' = td'_1 := by rw [htd] at htd'; injection htd'
        subst htdEq
        by_cases hvec : isVecTypeDecl krate td' = true
        · rw [dite_eq_left hvec] at h ⊢
          cases ts' with
          | nil => cases rv <;> cases h
          | cons elem rest =>
            have : sizeOf elem < sizeOf (SymTy.adt id' rs' (elem :: rest) cs' trs') :=
              SymTy.mem_adt_types_sizeOf_lt (id := id') (rs := rs') (cs := cs') (trs := trs') List.mem_cons_self
            cases rv <;> try (cases h; done)
            rename_i xs; dsimp only at h; rw [Option.map_eq_some_iff] at h
            rcases h with ⟨as', has', rfl⟩
            have hrt := gtListMapMOpt_roundtrip (fun y x hyx =>
              gtRecPackVal?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem y x hyx) has'
            simp only [cast_cast_eq_rfl, hrt, Option.map_some]
        · rw [dite_eq_right hvec] at h ⊢
          by_cases harc : isArcTypeDecl krate td' = true
          · rw [dite_eq_left harc] at h ⊢
            cases ts' with
            | nil => cases h
            | cons elem rest =>
              have : sizeOf elem < sizeOf (SymTy.adt id' rs' (elem :: rest) cs' trs') :=
                SymTy.mem_adt_types_sizeOf_lt (id := id') (rs := rs') (cs := cs') (trs := trs') List.mem_cons_self
              dsimp only at h; rw [Option.map_eq_some_iff] at h
              rcases h with ⟨a', ha', rfl⟩
              have ih := gtRecPackVal?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel elem rv a' ha'
              simp only [cast_cast_eq_rfl, ih]
          · rw [dite_eq_right harc] at h ⊢
            by_cases hcell : isCellTypeDecl krate td' = true
            · rw [dite_eq_left hcell] at h ⊢
              cases rv <;> try (cases h; done)
              rename_i cid; simp only [Option.some.injEq] at h; subst h
              simp only [Option.some.injEq]
              exact congrArg CrateRecCarrier.cellId (cast_cast_eq_rfl _ _ cid)
            · rw [dite_eq_right hcell] at h ⊢
              by_cases hmtx : isSpinMutexTypeDecl krate td' = true
              · rw [dite_eq_left hmtx] at h ⊢
                cases rv <;> try (cases h; done)
                rename_i mid; simp only [Option.some.injEq] at h; subst h
                simp only [Option.some.injEq]
                exact congrArg CrateRecCarrier.mutexId (cast_cast_eq_rfl _ _ mid)
              · rw [dite_eq_right hmtx] at h ⊢
                cases packFuel with
                | zero => cases h
                | succ packFuel' =>
                  dsimp only at h ⊢
                  split at h <;> try contradiction
                  rename_i hnop'
                  split at h <;> try contradiction
                  rename_i hcs'
                  split at h <;> try contradiction
                  rename_i hnrec'
                  rw [dite_eq_left hnop', dite_eq_left hcs', dite_eq_left hnrec']
                  split at h
                  · rename_i fields' hkd'
                    cases rv <;> try (cases h; done)
                    rename_i fs
                    dsimp only at h
                    split at h; · cases h
                    rename_i rawTys' hraw'
                    split at h <;> try contradiction
                    rename_i hok'
                    rw [Option.map_eq_some_iff] at h
                    rcases h with ⟨tup, htup, rfl⟩
                    have ih := gtRecPackTuple?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel' (rawTys'.map (SymTy.substGenerics rs' ts' trs')) fs tup htup
                    simp only [dite_eq_left hok', cast_cast_eq_rfl, ih, Option.map_some]
                  · rename_i variants' hkd'
                    cases rv <;> try (cases h; done)
                    rename_i vid disc fs
                    dsimp only at h
                    split at h; · cases h
                    rename_i vRawTys' hvraw'
                    split at h <;> try contradiction
                    rename_i hlen'
                    split at h <;> try contradiction
                    rename_i hok'
                    split at h <;> try contradiction
                    rename_i hlt'
                    split at h <;> try contradiction
                    rename_i hdisc
                    rw [Option.map_eq_some_iff] at h
                    rcases h with ⟨tup, htup, ha_eq⟩
                    have ih := gtRecPackTuple?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel' ((vRawTys'[vid]'(hlen' ▸ hlt')).map (SymTy.substGenerics rs' ts' trs')) fs tup htup
                    rw [dite_eq_left hlen', dite_eq_left hok']
                    have hEq := gt_nonrec_enum_carrier_subst_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd?
                      (rs' := rs') (trs' := trs') (rs := rs) (ts := ts) (trs := trs)
                      htd hnop' hnrec' hkd' hcs' hvraw' hok'
                    have hca : cast hEq.symm a =
                        (⟨⟨vid, by simp [hlt', hlen']⟩, cast (by simp [List.getElem_map]) tup⟩ : EnumCarrier _) := by
                      rw [← ha_eq]; exact cast_cast_eq_rfl _ _ _
                    rw [hca]; dsimp only
                    rw [cast_cast_eq_rfl, ih]
                    have hdeq : variants'[vid].discriminant.value = disc := (beq_iff_eq.mp hdisc).symm
                    simp only [Option.map_some, hdeq]
                  · cases h
    | _, .fnPtr _ _, _, _, h => by rw [gtRecUnpackVal?.eq_def] at h; cases h
    | _, .traitType _ _, _, _, h => by rw [gtRecUnpackVal?.eq_def] at h; cases h
  termination_by packFuel rawTy _ _ _ => (packFuel, sizeOf rawTy)
  decreasing_by
    all_goals (subst_vars; simp_wf; first
      | (apply Prod.Lex.left; omega)
      | (apply Prod.Lex.right; decreasing_tactic))

  private theorem gtRecPackTuple?_unpack {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
      {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type) (constVals : Fin numConsts → Int)
      (layouts : Fin numTypes → RustLayout)
      (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts))
      (recId : TypeDeclId) (rs : List RegionVar) (ts : List SymTy) (cs : List Int) (trs : List SymTraitRef)
      (tdRec : TypeDecl) (htdRec : (krate.typeDecls[recId]?).join = some tdRec)
      (hnopRec : isCrateOpaqueWithExt krate extAdtMap recId tdRec (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) cs = false)
      (hrecRec : isAdtRecursive krate recId = true)
      (hcsRec : cs.length = tdRec.generics.numConsts) :
      ∀ (packFuel : Nat) (rawTys : List SymTy)
        (fs : List (CrateRecCarrier (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64))))
        (tup : rightProdType ((rawTys.map (SymTy.substGenerics rs ts trs)).map
          (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64))),
        gtRecUnpackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel rawTys fs = some tup →
        gtRecPackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel rawTys tup = some fs
    | _, [], fs, (), h => by cases fs <;> (rw [gtRecUnpackTuple?.eq_def] at h; try contradiction); rw [gtRecPackTuple?.eq_def]
    | packFuel, [r], fs, a, h => by
      cases fs with
      | nil => rw [gtRecUnpackTuple?.eq_def] at h; cases h
      | cons x xs =>
        cases xs with
        | cons _ _ => rw [gtRecUnpackTuple?.eq_def] at h; cases h
        | nil =>
          rw [gtRecUnpackTuple?.eq_def] at h; dsimp only at h
          have ih := gtRecPackVal?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel r x a h
          rw [gtRecPackTuple?.eq_def]; simp [ih]
    | packFuel, r₁ :: r₂ :: rest, fs, (a₁, tl), h => by
      cases fs with
      | nil => rw [gtRecUnpackTuple?.eq_def] at h; cases h
      | cons x₁ xs =>
        cases xs with
        | nil => rw [gtRecUnpackTuple?.eq_def] at h; cases h
        | cons x₂ xs' =>
          rw [gtRecUnpackTuple?.eq_def] at h; dsimp only at h
          cases ha₁' : gtRecUnpackVal? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel r₁ x₁ with
          | none => rw [ha₁'] at h; cases h
          | some a₁' =>
            rw [ha₁'] at h
            cases htl' : gtRecUnpackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel (r₂ :: rest) (x₂ :: xs') with
            | none => rw [htl'] at h; cases h
            | some tl' =>
              rw [htl'] at h; simp only [Option.some.injEq] at h; cases h
              have h1 := gtRecPackVal?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel r₁ x₁ a₁ ha₁'
              have h2 := gtRecPackTuple?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? recId rs ts cs trs tdRec htdRec hnopRec hrecRec hcsRec packFuel (r₂ :: rest) (x₂ :: xs') tl htl'
              rw [gtRecPackTuple?.eq_def]; dsimp only; rw [h1, h2]
  termination_by packFuel rawTys _ _ => (packFuel, sizeOf rawTys)
  decreasing_by
    all_goals (simp_wf; apply Prod.Lex.right; try omega)
end

private theorem gt_enum_cast_roundtrip {Eff : Effect.{0}} {krate : Crate} {aliasFuel : Nat} {extAdtMap : AdtCarrierMap}
    {numTypes numConsts : Nat} {tyCarriers : Fin numTypes → Type}
    {constVals : Fin numConsts → Int} {layouts : Fin numTypes → RustLayout}
    {cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts)}
    {id : TypeDeclId} {rs : List RegionVar} {ts : List SymTy} {cs : List Int} {trs : List SymTraitRef}
    {variants : List VariantDecl} {vRawTys : List (List SymTy)} {vid : VariantId} {fieldTys : List SymTy}
    (hlt : vid < variants.length) (hlen : vRawTys.length = variants.length)
    (hft : (vRawTys[vid]'(hlen ▸ hlt)).map (SymTy.substGenerics rs ts trs) = fieldTys)
    (hEq1 hEq2 : EnumCarrier (vRawTys.map fun rts => rightProdType ((rts.map (SymTy.substGenerics rs ts trs)).map
        (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64))) =
      evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64
        (.adt id rs ts cs trs))
    (hIdx : (vRawTys.map fun rts => rightProdType ((rts.map (SymTy.substGenerics rs ts trs)).map
        (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)))[vid]'(by simp [hlt, hlen]) =
      rightProdType (fieldTys.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)))
    (tup : rightProdType (fieldTys.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64))) :
    (let ⟨⟨vid', hltM⟩, v_raw⟩ := cast hEq2.symm (cast hEq1 (⟨⟨vid, by simp [hlt, hlen]⟩, cast hIdx.symm tup⟩ : EnumCarrier _))
     have hlt' : vid' < variants.length := by simp [hlen] at hltM; exact hltM
     let vd := variants[vid']
     let rawTys := vRawTys[vid']'(hlen ▸ hlt')
     let fieldTys' := rawTys.map (SymTy.substGenerics rs ts trs)
     have hIdx' : (vRawTys.map fun rts => rightProdType ((rts.map (SymTy.substGenerics rs ts trs)).map
         (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)))[vid']'hltM =
       rightProdType (fieldTys'.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64)) := by
       simp [List.getElem_map, fieldTys', rawTys]
     (some (vid', vd.discriminant.value, ⟨fieldTys', cast hIdx' v_raw⟩) :
       Option (VariantId × Int × (ft : List SymTy) × rightProdType (ft.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64))))) =
    some (vid, variants[vid].discriminant.value, ⟨fieldTys, tup⟩) := by
  have hca : cast hEq2.symm (cast hEq1 (⟨⟨vid, by simp [hlt, hlen]⟩, cast hIdx.symm tup⟩ : EnumCarrier _)) =
      (⟨⟨vid, by simp [hlt, hlen]⟩, cast hIdx.symm tup⟩ : EnumCarrier _) := cast_cast_eq_rfl _ _ _
  rw [hca]; dsimp only
  simp only [Option.some.injEq, Prod.mk.injEq, true_and]
  subst hft; simp

/-- Universal `AdtCodec` for `evalHiCarrier krate fd tyCarriers constVals dicts · (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64`
    with **kernel-proved** `struct_roundtrip`, `struct_unpack_pack`, `variant_roundtrip`, and
    `variant_unpack_pack` for every non-recursive AND recursive user `Struct`/`Enum` in `krate`. -/
private def mkCrateAdtCodecCore {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat) (extAdtMap : AdtCarrierMap)
    {numTypes numConsts : Nat} (tyCarriers : Fin numTypes → Type)
    (constVals : Fin numConsts → Int) (layouts : Fin numTypes → RustLayout)
    (cd? : TraitClauseId → Option (TraitClauseDict Eff krate tyCarriers constVals layouts)) :
    AdtCodec (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64) :=
  let adtMap := mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap
  { packStruct? := fun id rs ts cs trs fieldTys tup =>
      match htd : (krate.typeDecls[id]?).join with
      | none => none
      | some td =>
        if hnop : isCrateOpaqueWithExt krate extAdtMap id td (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap 64)) cs = false then
          if hcs : cs.length = td.generics.numConsts then
            match hkd : td.kind with
            | .Struct fields =>
              match hraw : SymTy.ofLLBCTyList? krate aliasFuel (fields.map fun f => gtSubstLLBCConsts cs f.ty) 0 with
              | none => none
              | some rawTys =>
                if hft : rawTys.map (SymTy.substGenerics rs ts trs) = fieldTys then
                  if hrec : isAdtRecursive krate id = true then
                    match gtRecPackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? id rs ts cs trs td htd hnop hrec hcs 32 rawTys (cast (by rw [hft]) tup) with
                    | none => none
                    | some fs =>
                      some (cast (gt_rec_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd hnop hrec hcs) (.structVal fs))
                  else
                    if hok : rawTys.all (adtFuelOk krate aliasFuel 32 ·) = true ∧ rawTys.all (symTyAllTypeVarsLt ts.length ·) = true then
                      have hEq := gt_struct_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? (rs := rs) (ts := ts) (trs := trs)
                        htd hnop (Bool.eq_false_iff.mpr hrec) hkd hcs hraw (List.all_eq_true.mp hok.1) (List.all_eq_true.mp hok.2)
                      some (cast (by rw [← hft]; exact hEq) tup)
                    else none
                else none
            | _ => none
          else none
        else none
    unpackStruct? := fun id rs ts cs trs fieldTys a =>
      match htd : (krate.typeDecls[id]?).join with
      | none => none
      | some td =>
        if hnop : isCrateOpaqueWithExt krate extAdtMap id td (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap 64)) cs = false then
          if hcs : cs.length = td.generics.numConsts then
            match hkd : td.kind with
            | .Struct fields =>
              match hraw : SymTy.ofLLBCTyList? krate aliasFuel (fields.map fun f => gtSubstLLBCConsts cs f.ty) 0 with
              | none => none
              | some rawTys =>
                if hft : rawTys.map (SymTy.substGenerics rs ts trs) = fieldTys then
                  if hrec : isAdtRecursive krate id = true then
                    match cast (gt_rec_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd hnop hrec hcs).symm a with
                    | .structVal fs =>
                      (gtRecUnpackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? id rs ts cs trs td htd hnop hrec hcs 32 rawTys fs).map
                        (cast (by rw [hft]))
                    | _ => none
                  else
                    if hok : rawTys.all (adtFuelOk krate aliasFuel 32 ·) = true ∧ rawTys.all (symTyAllTypeVarsLt ts.length ·) = true then
                      have hEq := gt_struct_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? (rs := rs) (ts := ts) (trs := trs)
                        htd hnop (Bool.eq_false_iff.mpr hrec) hkd hcs hraw (List.all_eq_true.mp hok.1) (List.all_eq_true.mp hok.2)
                      some (cast (by rw [← hft]; exact hEq.symm) a)
                    else none
                else none
            | _ => none
          else none
        else none
    packVariant? := fun id rs ts cs trs vid fieldTys tup =>
      match htd : (krate.typeDecls[id]?).join with
      | none => none
      | some td =>
        if hnop : isCrateOpaqueWithExt krate extAdtMap id td (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap 64)) cs = false then
          if hcs : cs.length = td.generics.numConsts then
            match hkd : td.kind with
            | .Enum variants =>
              match hvraw : gtMapMOption (fun vd =>
                  SymTy.ofLLBCTyList? krate aliasFuel (vd.fields.map fun f => gtSubstLLBCConsts cs f.ty) 0) variants with
              | none => none
              | some vRawTys =>
                if hlt : vid < variants.length then
                  if hlen : vRawTys.length = variants.length then
                    let vd := variants[vid]
                    let rawTys := vRawTys[vid]'(hlen ▸ hlt)
                    if hft : rawTys.map (SymTy.substGenerics rs ts trs) = fieldTys then
                      if hrec : isAdtRecursive krate id = true then
                        match gtRecPackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? id rs ts cs trs td htd hnop hrec hcs 32 rawTys (cast (by rw [hft]) tup) with
                        | none => none
                        | some fs =>
                          some (cast (gt_rec_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd hnop hrec hcs) (.enumVal vid vd.discriminant.value fs))
                      else
                        if hok : vRawTys.all (·.all (adtFuelOk krate aliasFuel 32 ·)) = true ∧
                            vRawTys.all (·.all (symTyAllTypeVarsLt ts.length ·)) = true then
                          have hEq := gt_enum_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? (rs := rs) (ts := ts) (trs := trs)
                            htd hnop (Bool.eq_false_iff.mpr hrec) hkd hcs hvraw
                            (fun rts hr1 r hr2 => List.all_eq_true.mp (List.all_eq_true.mp hok.1 rts hr1) r hr2)
                            (fun rts hr1 r hr2 => List.all_eq_true.mp (List.all_eq_true.mp hok.2 rts hr1) r hr2)
                          have hIdx : (vRawTys.map fun rts => rightProdType ((rts.map (SymTy.substGenerics rs ts trs)).map
                              (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap 64)))[vid]'(by simp [hlt, hlen]) =
                              rightProdType (fieldTys.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap 64)) := by
                            simp only [List.getElem_map, rawTys] at *; rw [hft]
                          some (cast hEq ⟨⟨vid, by simp [hlt, hlen]⟩, cast hIdx.symm tup⟩)
                        else none
                    else none
                  else none
                else none
            | _ => none
          else none
        else none
    unpackVariant? := fun id rs ts cs trs a =>
      match htd : (krate.typeDecls[id]?).join with
      | none => none
      | some td =>
        if hnop : isCrateOpaqueWithExt krate extAdtMap id td (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap 64)) cs = false then
          if hcs : cs.length = td.generics.numConsts then
            match hkd : td.kind with
            | .Enum variants =>
              match hvraw : gtMapMOption (fun vd =>
                  SymTy.ofLLBCTyList? krate aliasFuel (vd.fields.map fun f => gtSubstLLBCConsts cs f.ty) 0) variants with
              | none => none
              | some vRawTys =>
                if hlen : vRawTys.length = variants.length then
                  if hrec : isAdtRecursive krate id = true then
                    match cast (gt_rec_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd hnop hrec hcs).symm a with
                    | .enumVal vid disc fs =>
                      if hlt : vid < variants.length then
                        let vd := variants[vid]
                        if disc == vd.discriminant.value then
                          let rawTys := vRawTys[vid]'(hlen ▸ hlt)
                          let fieldTys := rawTys.map (SymTy.substGenerics rs ts trs)
                          (gtRecUnpackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? id rs ts cs trs td htd hnop hrec hcs 32 rawTys fs).map
                            fun tup => (vid, vd.discriminant.value, ⟨fieldTys, tup⟩)
                        else none
                      else none
                    | _ => none
                  else
                    if hok : vRawTys.all (·.all (adtFuelOk krate aliasFuel 32 ·)) = true ∧
                        vRawTys.all (·.all (symTyAllTypeVarsLt ts.length ·)) = true then
                      have hEq := gt_enum_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? (rs := rs) (ts := ts) (trs := trs)
                        htd hnop (Bool.eq_false_iff.mpr hrec) hkd hcs hvraw
                        (fun rts hr1 r hr2 => List.all_eq_true.mp (List.all_eq_true.mp hok.1 rts hr1) r hr2)
                        (fun rts hr1 r hr2 => List.all_eq_true.mp (List.all_eq_true.mp hok.2 rts hr1) r hr2)
                      let ⟨⟨vid, hltM⟩, v_raw⟩ := cast hEq.symm a
                      have hlt : vid < variants.length := by simp [hlen] at hltM; exact hltM
                      let vd := variants[vid]
                      let rawTys := vRawTys[vid]'(hlen ▸ hlt)
                      let fieldTys := rawTys.map (SymTy.substGenerics rs ts trs)
                      have hIdx : (vRawTys.map fun rts => rightProdType ((rts.map (SymTy.substGenerics rs ts trs)).map
                          (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap 64)))[vid]'hltM =
                          rightProdType (fieldTys.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap 64)) := by
                        simp [List.getElem_map, fieldTys, rawTys]
                      some (vid, vd.discriminant.value, ⟨fieldTys, cast hIdx v_raw⟩)
                    else none
                else none
            | _ => none
          else none
        else none
    struct_roundtrip := fun id rs ts cs trs fieldTys tup a hp => by
      dsimp only at hp ⊢
      split at hp; · cases hp
      rename_i td htd
      by_cases hnop : isCrateOpaqueWithExt krate extAdtMap id td (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap 64)) cs = false
      · rw [dite_eq_left hnop] at hp ⊢
        by_cases hcs : cs.length = td.generics.numConsts
        · rw [dite_eq_left hcs] at hp ⊢
          split at hp <;> try contradiction
          rename_i fields hkd
          split at hp; · cases hp
          rename_i rawTys hraw
          by_cases hft : rawTys.map (SymTy.substGenerics rs ts trs) = fieldTys
          · rw [dite_eq_left hft] at hp ⊢
            by_cases hrec : isAdtRecursive krate id = true
            · rw [dite_eq_left hrec] at hp ⊢
              cases hpk : gtRecPackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? id rs ts cs trs td htd hnop hrec hcs 32 rawTys (cast (by rw [hft]) tup) with
              | none => rw [hpk] at hp; cases hp
              | some fs =>
                rw [hpk] at hp; simp only [Option.some.injEq] at hp; subst hp
                simp only [cast_cast_eq_rfl]
                have hrt := gtRecUnpackTuple?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? id rs ts cs trs td htd hnop hrec hcs 32 rawTys _ fs hpk
                simp [hrt]
            · rw [dite_eq_right hrec] at hp ⊢
              split at hp <;> try contradiction
              rename_i hok
              rw [dite_eq_left hok]
              simp only [Option.some.injEq] at hp; subst hp
              simp only [Option.some.injEq]; exact cast_cast_eq_rfl _ _ tup
          · rw [dite_eq_right hft] at hp; cases hp
        · rw [dite_eq_right hcs] at hp; cases hp
      · rw [dite_eq_right hnop] at hp; cases hp
    struct_unpack_pack := fun id rs ts cs trs fieldTys a tup hu => by
      dsimp only at hu ⊢
      split at hu; · cases hu
      rename_i td htd
      by_cases hnop : isCrateOpaqueWithExt krate extAdtMap id td (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap 64)) cs = false
      · rw [dite_eq_left hnop] at hu ⊢
        by_cases hcs : cs.length = td.generics.numConsts
        · rw [dite_eq_left hcs] at hu ⊢
          split at hu <;> try contradiction
          rename_i fields hkd
          split at hu; · cases hu
          rename_i rawTys hraw
          by_cases hft : rawTys.map (SymTy.substGenerics rs ts trs) = fieldTys
          · rw [dite_eq_left hft] at hu ⊢
            by_cases hrec : isAdtRecursive krate id = true
            · rw [dite_eq_left hrec] at hu ⊢
              cases hca : cast (gt_rec_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd hnop hrec hcs).symm a with
              | structVal fs =>
                rw [hca] at hu; dsimp only at hu
                rw [Option.map_eq_some_iff] at hu
                rcases hu with ⟨tup₀, htup₀, rfl⟩
                have hrt := gtRecPackTuple?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? id rs ts cs trs td htd hnop hrec hcs 32 rawTys fs tup₀ htup₀
                simp only [cast_cast_eq_rfl, hrt, Option.some.injEq]
                rw [← hca]; exact cast_cast_eq_rfl _ _ a
              | _ => rw [hca] at hu; cases hu
            · rw [dite_eq_right hrec] at hu ⊢
              split at hu <;> try contradiction
              rename_i hok
              rw [dite_eq_left hok]
              simp only [Option.some.injEq] at hu; subst hu
              simp only [Option.some.injEq]; exact cast_cast_eq_rfl _ _ a
          · rw [dite_eq_right hft] at hu; cases hu
        · rw [dite_eq_right hcs] at hu; cases hu
      · rw [dite_eq_right hnop] at hu; cases hu
    variant_roundtrip := fun id rs ts cs trs vid fieldTys tup a hp => by
      dsimp only at hp ⊢
      split at hp; · cases hp
      rename_i td htd
      by_cases hnop : isCrateOpaqueWithExt krate extAdtMap id td (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap 64)) cs = false
      · rw [dite_eq_left hnop] at hp ⊢
        by_cases hcs : cs.length = td.generics.numConsts
        · rw [dite_eq_left hcs] at hp ⊢
          split at hp <;> try contradiction
          rename_i variants hkd
          split at hp; · cases hp
          rename_i vRawTys hvraw
          by_cases hlt : vid < variants.length
          · rw [dite_eq_left hlt] at hp
            by_cases hlen : vRawTys.length = variants.length
            · rw [dite_eq_left hlen] at hp ⊢
              by_cases hft : (vRawTys[vid]'(hlen ▸ hlt)).map (SymTy.substGenerics rs ts trs) = fieldTys
              · rw [dite_eq_left hft] at hp
                by_cases hrec : isAdtRecursive krate id = true
                · rw [dite_eq_left hrec] at hp ⊢
                  cases hpk : gtRecPackTuple? krate aliasFuel extAdtMap tyCarriers constVals layouts cd? id rs ts cs trs td htd hnop hrec hcs 32 (vRawTys[vid]'(hlen ▸ hlt)) (cast (by rw [hft]) tup) with
                  | none => rw [hpk] at hp; cases hp
                  | some fs =>
                    rw [hpk] at hp; simp only [Option.some.injEq] at hp; subst hp
                    refine ⟨variants[vid].discriminant.value, ?_⟩
                    simp only [cast_cast_eq_rfl, dite_eq_left hlt, beq_self_eq_true, ↓reduceIte]
                    have hrt := gtRecUnpackTuple?_pack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? id rs ts cs trs td htd hnop hrec hcs 32 (vRawTys[vid]'(hlen ▸ hlt)) _ fs hpk
                    rw [hrt]; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
                    subst hft; rfl
                · rw [dite_eq_right hrec] at hp ⊢
                  split at hp <;> try contradiction
                  rename_i hok
                  rw [dite_eq_left hok]
                  simp only [Option.some.injEq] at hp; subst hp
                  refine ⟨variants[vid].discriminant.value, ?_⟩
                  dsimp only [adtMap]
                  refine gt_enum_cast_roundtrip hlt hlen hft ?_ ?_ ?_ tup
                  · exact gt_enum_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd?
                      htd hnop (Bool.eq_false_iff.mpr hrec) hkd hcs hvraw
                      (fun rts hr1 r hr2 => List.all_eq_true.mp (List.all_eq_true.mp hok.1 rts hr1) r hr2)
                      (fun rts hr1 r hr2 => List.all_eq_true.mp (List.all_eq_true.mp hok.2 rts hr1) r hr2)
                  · simp only [List.getElem_map, hft]
              · rw [dite_eq_right hft] at hp; cases hp
            · rw [dite_eq_right hlen] at hp; cases hp
          · rw [dite_eq_right hlt] at hp; cases hp
        · rw [dite_eq_right hcs] at hp; cases hp
      · rw [dite_eq_right hnop] at hp; cases hp
    variant_unpack_pack := fun id rs ts cs trs a vid disc fieldTys tup hu => by
      dsimp only at hu ⊢
      split at hu; · cases hu
      rename_i td htd
      by_cases hnop : isCrateOpaqueWithExt krate extAdtMap id td (ts.map (evalHiCarrierCore Eff krate tyCarriers constVals layouts cd? adtMap 64)) cs = false
      · rw [dite_eq_left hnop] at hu ⊢
        by_cases hcs : cs.length = td.generics.numConsts
        · rw [dite_eq_left hcs] at hu ⊢
          split at hu <;> try contradiction
          rename_i variants hkd
          split at hu; · cases hu
          rename_i vRawTys hvraw
          by_cases hlen : vRawTys.length = variants.length
          · rw [dite_eq_left hlen] at hu
            by_cases hrec : isAdtRecursive krate id = true
            · rw [dite_eq_left hrec] at hu
              cases hca : cast (gt_rec_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? htd hnop hrec hcs).symm a with
              | enumVal vid' disc' fs =>
                rw [hca] at hu; dsimp only at hu
                split at hu <;> try contradiction
                rename_i hlt
                split at hu <;> try contradiction
                rename_i hdisc
                rw [Option.map_eq_some_iff] at hu
                rcases hu with ⟨tup₀, htup₀, hEq⟩
                injection hEq with hvid hEq2; injection hEq2 with hdiscEq hSigma
                subst hvid hdiscEq
                have hft : (vRawTys[vid']'(hlen ▸ hlt)).map (SymTy.substGenerics rs ts trs) = fieldTys :=
                  congrArg Sigma.fst hSigma
                have htupEq : tup = cast (by rw [hft]) tup₀ := by
                  subst hft; exact (eq_of_heq (Sigma.ext_iff.mp hSigma).2).symm
                subst htupEq
                have hrt := gtRecPackTuple?_unpack krate aliasFuel extAdtMap tyCarriers constVals layouts cd? id rs ts cs trs td htd hnop hrec hcs 32 (vRawTys[vid']'(hlen ▸ hlt)) fs tup₀ htup₀
                rw [dite_eq_left hlt, dite_eq_left hlen, dite_eq_left hft, dite_eq_left hrec]
                simp only [cast_cast_eq_rfl, hrt, Option.some.injEq]
                have hdiscv : disc' = variants[vid'].discriminant.value := beq_iff_eq.mp hdisc
                rw [← hdiscv, ← hca]; exact cast_cast_eq_rfl _ _ a
              | _ => rw [hca] at hu; cases hu
            · rw [dite_eq_right hrec] at hu
              split at hu <;> try contradiction
              rename_i hok
              have hEq := gt_enum_carrier_eq krate aliasFuel extAdtMap tyCarriers constVals layouts cd? (rs := rs) (ts := ts) (trs := trs)
                htd hnop (Bool.eq_false_iff.mpr hrec) hkd hcs hvraw
                (fun rts hr1 r hr2 => List.all_eq_true.mp (List.all_eq_true.mp hok.1 rts hr1) r hr2)
                (fun rts hr1 r hr2 => List.all_eq_true.mp (List.all_eq_true.mp hok.2 rts hr1) r hr2)
              rcases hca : cast hEq.symm a with ⟨⟨vid', hltM⟩, v_raw⟩
              rw [hca] at hu; dsimp only at hu
              simp only [Option.some.injEq, Prod.mk.injEq] at hu
              rcases hu with ⟨hvid, hdisc, hSigma⟩
              subst hvid
              have hlt : vid' < variants.length := by simp [hlen] at hltM; exact hltM
              have hft : (vRawTys[vid']'(hlen ▸ hlt)).map (SymTy.substGenerics rs ts trs) = fieldTys :=
                congrArg Sigma.fst hSigma
              rw [dite_eq_left hlt, dite_eq_left hlen, dite_eq_left hft, dite_eq_right hrec, dite_eq_left hok]
              subst hft
              have htupEq : tup = cast (by simp [List.getElem_map]) v_raw :=
                (eq_of_heq (Sigma.ext_iff.mp hSigma).2).symm
              subst htupEq
              simp only [cast_cast_eq_rfl, Option.some.injEq]
              have hpair : (⟨⟨vid', hltM⟩, v_raw⟩ : EnumCarrier _) = cast hEq.symm a := hca.symm
              calc
                cast hEq ⟨⟨vid', hltM⟩, v_raw⟩ = cast hEq (cast hEq.symm a) := congrArg (cast hEq) hpair
                _ = a := cast_cast_eq_rfl _ _ a
          · rw [dite_eq_right hlen] at hu; cases hu
        · rw [dite_eq_right hcs] at hu; cases hu
      · rw [dite_eq_right hnop] at hu; cases hu
  }

/-- Universal `AdtCodec` for `evalHiCarrier krate fd tyCarriers constVals dicts · (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64`
    supporting external opaque container carriers `extAdtMap` (e.g. `stdAocExtAdtMap`). -/
def mkCrateAdtCodecWithExt {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat := 16)
    (extAdtMap : AdtCarrierMap := fun _ _ _ => none)
    (fd : FunDecl) (tyCarriers : Fin fd.generics.numTypes → Type)
    (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) :
    AdtCodec (evalHiCarrier krate fd tyCarriers constVals dicts · (mkCrateAdtCarrierMapWithExt krate aliasFuel extAdtMap) 64) :=
  mkCrateAdtCodecCore krate aliasFuel extAdtMap tyCarriers constVals layouts (TraitDictTupleAux.get? fd.generics.numTraitClauses dicts)

/-- Universal `AdtCodec` for `evalHiCarrier krate fd tyCarriers constVals dicts · (mkCrateAdtCarrierMap krate aliasFuel) 64`
    with **kernel-proved** `struct_roundtrip`, `struct_unpack_pack`, `variant_roundtrip`, and
    `variant_unpack_pack` for every non-recursive AND recursive user `Struct`/`Enum` in `krate`. -/
def mkCrateAdtCodec {Eff : Effect.{0}} (krate : Crate) (aliasFuel : Nat := 16)
    (fd : FunDecl) (tyCarriers : Fin fd.generics.numTypes → Type)
    (constVals : Fin fd.generics.numConsts → Int)
    {layouts : Fin fd.generics.numTypes → RustLayout}
    (dicts : TraitDictTuple Eff krate fd tyCarriers constVals layouts) :
    AdtCodec (evalHiCarrier krate fd tyCarriers constVals dicts · (mkCrateAdtCarrierMap krate aliasFuel) 64) :=
  mkCrateAdtCodecWithExt krate aliasFuel (fun _ _ _ => none) fd tyCarriers constVals dicts

end CrateAdtMapAndCodec

end Aeneas.Elab
