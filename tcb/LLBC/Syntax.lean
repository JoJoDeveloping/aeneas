/-!
# Polymorphic Charon LLBC AST

Pure Lean 4 representation of Charon's polymorphic structured LLBC (`CrateData.translated`)
with zero dependencies on `MiniRustSpec` or `PolyMiniRust`.

This representation is layout-independent: ADTs carry Charon's `RawReprOptions` alongside
Charon's optional target-specific `RawLayout` and `monomorphic_layouts`, so downstream
passes (`LLBC.Import.Oracle`, `LLBC.Import.Lower`) can either:
1. Extract Charon's concrete `rustc`-chosen `LayoutOracle` (and check it with `HasRepr`), or
2. Monomorphize against any arbitrary `OracleValid` `LayoutOracle`.
-/

namespace MiniRust.LLBC

abbrev TypeDeclId := Nat
abbrev FunDeclId := Nat
abbrev GlobalDeclId := Nat
abbrev TraitDeclId := Nat
abbrev TraitImplId := Nat
abbrev VariantId := Nat
abbrev FieldId := Nat
abbrev LocalId := Nat
abbrev BbId := Nat
abbrev TypeVarId := Nat
abbrev ConstVarId := Nat
abbrev TraitClauseId := Nat
abbrev AssocTypeId := Nat
abbrev AssocConstId := Nat
abbrev MethodId := Nat

inductive IntTy where
  | Isize | I8 | I16 | I32 | I64 | I128
  deriving Repr, BEq, DecidableEq

inductive UIntTy where
  | Usize | U8 | U16 | U32 | U64 | U128
  deriving Repr, BEq, DecidableEq

inductive IntegerTy where
  | Signed (ty : IntTy)
  | Unsigned (ty : UIntTy)
  deriving Repr, BEq, DecidableEq

def IntegerTy.byteSize (ptrSize : Nat) : IntegerTy → Nat
  | .Signed .Isize | .Unsigned .Usize => ptrSize
  | .Signed .I8 | .Unsigned .U8 => 1
  | .Signed .I16 | .Unsigned .U16 => 2
  | .Signed .I32 | .Unsigned .U32 => 4
  | .Signed .I64 | .Unsigned .U64 => 8
  | .Signed .I128 | .Unsigned .U128 => 16

structure IntegerValue where
  ty : IntegerTy
  value : Int
  deriving Repr, BEq, DecidableEq

inductive ScalarTy where
  | Integer (ty : IntegerTy)
  | Float (name : String)
  | Bool
  | Char
  deriving Repr, BEq, DecidableEq

structure TargetInfo where
  triple : String
  ptrSize : Nat
  isLittleEndian : Bool := true
  panicUnwind : Bool := true
  cEnumSmallestBytes : Nat := 4
  primitiveAlignments : List (ScalarTy × Nat) := []
  deriving Repr, BEq

def TargetInfo.scalarAlign (ti : TargetInfo) (st : ScalarTy) : Nat :=
  match ti.primitiveAlignments.find? (fun p => p.1 == st) with
  | some (_, al) => al
  | none =>
    match st with
    | .Integer it => it.byteSize ti.ptrSize
    | .Bool => 1
    | .Char => 4
    | .Float _ => 4

inductive RefKind where
  | Mut
  | Shared
  deriving Repr, BEq, DecidableEq

inductive BuiltinTy where
  | Tuple (arity : Nat)
  | Box
  | Str
  | Other (name : String)
  deriving Repr, BEq, DecidableEq

structure DbVar where
  depth : Nat
  id : Nat
  isFree : Bool := false
  deriving Repr, BEq, DecidableEq

inductive OverflowMode where
  | Wrap
  | Panic
  | UB
  deriving Repr, BEq, DecidableEq

inductive BinOp where
  | BitXor
  | BitAnd
  | BitOr
  | Eq
  | Lt
  | Le
  | Ne
  | Ge
  | Gt
  | Add (mode : OverflowMode)
  | Sub (mode : OverflowMode)
  | Mul (mode : OverflowMode)
  | Div (mode : OverflowMode)
  | Rem (mode : OverflowMode)
  | AddChecked
  | SubChecked
  | MulChecked
  | Shl (mode : OverflowMode)
  | Shr (mode : OverflowMode)
  | Offset
  | Cmp
  deriving Repr, BEq, DecidableEq

inductive BorrowKind where
  | Shared
  | Mut
  | TwoPhaseMut
  | Shallow
  | UniqueImmutable
  | Fake
  deriving Repr, BEq, DecidableEq

inductive BuiltinFunId where
  | ArrayToSliceShared
  | ArrayToSliceMut
  | ArrayRepeat
  | Index (isArray : Bool) (mutbl : Bool) (fromEnd : Bool)
  | Other (name : String)
  deriving Repr, BEq, DecidableEq

inductive ItemMetaFlag where
  | RustcNoWritable
  deriving Repr, BEq, DecidableEq

structure ItemMeta where
  name : String
  shortName : String
  langItem : Option String := none
  isLocal : Bool := false
  isExtern : Bool := false
  noWritable : Bool := false
  isPromotedConst : Bool := false
  isBuiltinTuple : Bool := false
  rustcAlign? : Option Nat := none
  hasRustcAllocatorAttr : Bool := false
  targetFeatures : List String := []
  diagnosticItem? : Option String := none
  canonicalName : String := ""
  isClosureOrCoroutine : Bool := false
  sysrootCrate? : Option String := none
  isPublic : Bool := true
  deriving Repr, BEq

structure MarkerTraits where
  isSized : Bool
  isSend : Bool
  isSync : Bool
  isFreeze : Bool
  isUnpin : Bool
  deriving Repr, BEq, DecidableEq

structure GlobalReloc where
  offset : Nat
  globalId : GlobalDeclId
  targetOffset : Nat
  deriving Repr, BEq

/-! ## Mutually Recursive Types, Constants, Trait Proofs, and Patterns -/

mutual
  inductive Region where
    | Static
    | Var          (v : DbVar)
    | Body         (id : Nat)
    | Lub          (ty : Ty)
    | Llo          (ty : Ty)
    | Intersection (r₁ r₂ : Region)
    | Erased
    deriving Repr

  structure GenericArgs where
    types : List Ty
    constGenerics : List ConstExpr
    traitRefs : List TraitRef
    regions : List Region := by exact []
    deriving Repr

  structure TypeDeclRef where
    id : TypeDeclId
    generics : GenericArgs
    builtin : Option BuiltinTy := none
    deriving Repr

  structure TraitDeclRef where
    id : TraitDeclId
    generics : GenericArgs
    deriving Repr

  structure TraitImplRef where
    id : TraitImplId
    generics : GenericArgs
    deriving Repr

  inductive TypePattern where
    | NotNull
    | Range (lo : Option ConstExpr) (hi : Option ConstExpr)
    | OrPattern (pats : List TypePattern)
    | Other (tag : String)
    deriving Repr

  inductive Ty where
    | Scalar (s : ScalarTy)
    | Array (elem : Ty) (len : ConstExpr)
    | Slice (elem : Ty)
    | Adt (ref : TypeDeclRef)
    | Ref (pointee : Ty) (kind : RefKind) (region : Region := by exact .Erased)
    | RawPtr (pointee : Ty) (kind : RefKind)
    | FnDef (fnPtr : FnPtr)
    | FnPtr (abi : String := "Rust") (recvTy? : Option Ty) (isVariadic : Bool := false)
        (inputs : List Ty := by exact []) (output? : Option Ty := by exact none)
        (boundRegions : Nat := 0) (regionsOutlive : List (Region × Region) := by exact [])
    | DynTrait (vtableTraitId : Option TraitDeclId)
        (assocTypes : List (TraitDeclId × AssocTypeId × List TraitClauseId × Option Ty))
        (clauseTraitIds : List TraitDeclId := [])
        (assocTraitArgs : List (Option (List Ty × List ConstExpr)))
    | Pattern (base : Ty) (pat : TypePattern)
    | Never
    | TypeVar (v : DbVar)
    | TraitType (traitRef : TraitRef) (assocId : AssocTypeId) (generics : GenericArgs)
    | PtrMetadata (pointee : Ty)
    | Error (msg : String)
    deriving Repr

  inductive TraitRefKind where
    | TraitImpl (ref : TraitImplRef)
    | Clause (v : DbVar)
    | ParentClause (base : TraitRef) (clauseId : TraitClauseId)
    | ItemClause (base : TraitRef) (assocId : AssocTypeId) (clauseId : TraitClauseId)
        (gatArgs : GenericArgs)
    | SelfId
    | BuiltinOrAuto (isNoopDestruct : Bool) (parentTraitRefs : List TraitRef)
        (assocTypes : List (AssocTypeId × Ty)) (isBuiltinClone : Bool := false)
    | Dyn
    | Unknown (msg : String)
    deriving Repr

  structure TraitRef where
    kind : TraitRefKind
    traitDeclId : TraitDeclId
    traitGenerics : GenericArgs
    deriving Repr

  inductive FnId where
    | Fun (id : FunDeclId)
    | Trait (traitRef : TraitRef) (methodId : MethodId)
    | Builtin (id : BuiltinFunId)
    deriving Repr

  structure FnPtr where
    kind : FnId
    generics : GenericArgs
    deriving Repr

  inductive ConstExprKind where
    | Bool (b : Bool)
    | Integer (v : IntegerValue)
    | Char (c : Char)
    | Float (name : String)
    | Str (s : String)
    | ByteStr (bs : List UInt8)
    | FnDef (fnPtr : FnPtr)
    | FnPtr (fnPtr : FnPtr)
    | PtrNoProvenance (addr : Int)
    | Var (v : DbVar)
    | Global (id : GlobalDeclId) (generics : GenericArgs)
    | SizeOf (ty : Ty)
    | AlignOf (ty : Ty)
    | OffsetOf (tref : TypeDeclRef) (variant : Option VariantId) (field : FieldId)
    | Discriminant (tref : TypeDeclRef) (variant : VariantId)
    | RawMemory (bytes : List (Option UInt8)) (relocations : List GlobalReloc := [])
    | RefGlobal (globalId : GlobalDeclId) (generics : GenericArgs)
    | VTableRef (traitRef : TraitRef)
    | Adt (variantId : Option VariantId) (fields : List ConstExpr)
    | Repeat (value : ConstExpr) (count : ConstExpr)
    | Call (fn : FnPtr) (args : List ConstExpr)
    | TraitConst (traitRef : TraitRef) (constId : Nat)
    | Cast (inner : ConstExpr)
    | TypeId (ty : Ty)
    | Opaque (msg : String)
    deriving Repr

  structure ConstExpr where
    kind : ConstExprKind
    ty : Ty
    deriving Repr
end

structure RegionBinder (α : Type) where
  numRegions : Nat := 0
  regionsOutlive : List (Region × Region) := []
  val : α
  deriving Repr

/-! ## Raw Charon Layouts (for `Oracle.lean`) -/

inductive InhabitedPred where
  | True
  | False
  | ConstIsZero (c : ConstExpr)
  | GenericType (ty : Ty)
  | And (ps : List InhabitedPred)
  | Or (ps : List InhabitedPred)
  deriving Repr

inductive RawDiscriminator where
  | Known (variantId : VariantId)
  | Invalid
  | Branch (offset : Option Nat) (intTy : IntegerTy)
      (children : List (IntegerValue × IntegerValue × RawDiscriminator))
      (fallback : RawDiscriminator)
  deriving Repr

structure RawVariantLayout where
  fieldOffsets : List (Option Nat)
  inhabited : InhabitedPred
  tagger : List (Nat × IntegerValue)
  deriving Repr

inductive RawReprAlgorithm where
  | Rust
  | C
  | Simd
  deriving Repr, BEq, DecidableEq

inductive RawAlignmentModifier where
  | Align (n : Nat)
  | Pack (n : Nat)
  deriving Repr, BEq, DecidableEq

structure RawReprOptions where
  reprAlgo : RawReprAlgorithm := .Rust
  alignModif : Option RawAlignmentModifier := none
  transparent : Bool := false
  explicitDiscrType : Option IntegerTy := none
  deriving Repr, BEq

structure RawLayout where
  size : Option Nat
  align : Option Nat
  discriminator : Option RawDiscriminator
  inhabited : InhabitedPred
  variantLayouts : List (Option RawVariantLayout)
  unionChunks : Option (List (Nat × Nat))
  repr : RawReprOptions
  deriving Repr

/-! ## Declarations -/

structure GenericParams where
  numRegions : Nat := 0
  numTypes : Nat := 0
  numConsts : Nat := 0
  numTraitClauses : Nat := 0
  regionsOutlive : List (Region × Region) := []
  typesOutlive : List (Ty × Region) := []
  traitClauseRegionBinders : List (Nat × List (Region × Region)) := []
  regionsOutliveBinders : List Nat := []
  typesOutliveBinders : List Nat := []
  deriving Repr

structure FieldDecl where
  name : String
  ty : Ty
  deriving Repr

structure VariantDecl where
  name : String
  fields : List FieldDecl
  discriminant : IntegerValue
  deriving Repr

inductive TypeDeclKind where
  | Struct (fields : List FieldDecl)
  | Enum (variants : List VariantDecl)
  | Union (fields : List FieldDecl)
  | Opaque
  | Alias (inner : Ty)
  | Error (msg : String)
  deriving Repr

inductive RawPtrMetadata where
  | None
  | Length
  | VTable (vtableDeclId : TypeDeclId)
  | InheritFrom (ty : Ty)
  deriving Repr

structure TypeDecl where
  id : TypeDeclId
  itemMeta : ItemMeta
  generics : GenericParams
  kind : TypeDeclKind
  layouts : List (String × RawLayout)
  monoLayouts : List (GenericArgs × List (String × RawLayout))
  ptrMetadata : RawPtrMetadata := .None
  vtableTraitId : Option TraitDeclId := none
  markerTraits : Option MarkerTraits := none
  vtableFields : List (String × Nat) := []
  isClosure : Bool := false
  isCoroutine : Bool := false
  traitClauseTraitIds : List TraitDeclId := []
  instantiatedGenerics? : Option GenericArgs := none
  traitClauses : List TraitDeclRef := []
  deriving Repr

structure TraitMethodSig where
  inputs : List Ty
  output : Ty
  abi : String := "Rust"
  isVariadic : Bool := false
  rustcAlign? : Option Nat := none
  boundRegions : Nat := 0
  regionsOutlive : List (Region × Region) := []
  regionsOutliveBinders : List Nat := []
  numTypes : Nat := 0
  numConsts : Nat := 0
  numTraitClauses : Nat := 0
  deriving Repr

structure TraitDecl where
  id : TraitDeclId
  itemMeta : ItemMeta
  methods : List String
  vtableMethodSlots : Option (List Nat) := none
  methodSigs : List (Option TraitMethodSig) := []
  vtableMethodMap : List (Nat × Nat) := []
  /-- `(slotIdx, impliedClauseIdx, superTraitId)` for `SuperTrait:*` slots in `vtable`. -/
  superTraitSlots : List (Nat × Nat × TraitDeclId) := []
  dropSlot? : Option Nat := none
  /-- `(impliedClauseIdx, traitDeclId)` for clauses of the form `Self: Trait` (`types == [TypeVar 0 0]`). -/
  impliedSelfClauses : List (Nat × TraitDeclId) := []
  generics : GenericParams := {}
  traitClauses : List TraitDeclRef := []
  traitClauseRegionBinders : List (Nat × List (Region × Region)) := []
  deriving Repr

structure TraitImpl where
  id : TraitImplId
  itemMeta : ItemMeta
  traitId : TraitDeclId
  isBuiltin : Bool := false
  isNegative : Bool := false
  hasRegionOrTypeConstraint : Bool := false
  implTypeArgs : List Ty
  generics : GenericParams
  /-- Unshifted `where`-clause trait bounds on this impl (`depth 0` refers to `generics`). -/
  traitClauses : List TraitDeclRef := []
  impliedTraitRefs : List TraitRef := []
  types : List (AssocTypeId × Ty)
  typeClauses : List (AssocTypeId × List TraitRef) := []
  consts : List (Nat × GlobalDeclId × GenericArgs) := []
  methods : List (MethodId × FnPtr)
  vtableGlobalId : Option GlobalDeclId := none
  implRegions : List Region := []
  methodRegionBinders : List (MethodId × Nat × List (Region × Region)) := []
  traitClauseRegionBinders : List (Nat × List (Region × Region)) := []
  typeRegionBinders : List (AssocTypeId × Nat × List (Region × Region)) := []
  methodOutliveBinders : List (MethodId × List Nat) := []
  typeOutliveBinders : List (AssocTypeId × List Nat) := []
  deriving Repr

inductive VTableSuperTarget where
  | Global (globalId : GlobalDeclId) (generics : GenericArgs)
  | TraitRef (traitRef : TraitRef)
  deriving Repr

structure GlobalDecl where
  id : GlobalDeclId
  itemMeta : ItemMeta
  generics : GenericParams := {}
  ty : Ty
  bytes : Option (List (Option UInt8)) := none
  relocations : List GlobalReloc := []
  align : Option Nat := none
  ptrMetadata : Option ConstExpr := none
  isVTable : Bool := false
  isStatic : Bool := false
  isThreadLocal : Bool := false
  vtableSelfTy : Option Ty := none
  vtableTraitDeclId : Option TraitDeclId := none
  vtableMethods : List (Nat × FnPtr) := []
  vtableSuperTraits : List (Nat × TraitDeclId × VTableSuperTarget) := []
  initFun? : Option FunDeclId := none
  initGenerics? : Option GenericArgs := none
  deriving Repr

/-! ## Structured LLBC Places, Expressions, and Statements -/

inductive UnsizingMetadata where
  | Length (len : ConstExpr)
  | VTable (traitRef : TraitRef) (vtable : ConstExpr)
  | VTableUpcast (path : List Nat)
  | UnsizeClause (traitRef : TraitRef)
  | CoerceUnsizedClause (traitRef : TraitRef)
  | Unknown
  deriving Repr

inductive CastKind where
  | Scalar (target : ScalarTy)
  | RawPtr (target : Ty)
  | FnPtr (target : Ty)
  | Unsize (target : Ty) (metadata : UnsizingMetadata := .Unknown) (path : List Nat := [])
  | Transmute (target : Ty)
  | Concretize (target : Ty) (path : List Nat := [])
  | Other (tag : String)
  deriving Repr

inductive UnOp where
  | Not
  | Neg (mode : OverflowMode)
  | Cast (kind : CastKind)
  | PtrMetadata
  | VTableLookup (tref : TypeDeclRef) (fieldKey : String)
  deriving Repr

inductive NullOp where
  | SizeOf
  | AlignOf
  | OffsetOf (fields : List (Nat × Nat))
  | UbChecks
  | ContractChecks
  | OverflowChecks
  deriving Repr

inductive AggregateKind where
  | Adt (ref : TypeDeclRef) (variant : Option VariantId) (field : Option FieldId)
  | Array (elemTy : Ty) (len : ConstExpr)
  | RawPtr (elemTy : Ty) (mutbl : RefKind)
  deriving Repr

mutual
  inductive ProjectionElem where
    | Deref
    | Field (variant : Option VariantId) (field : FieldId)
    | Index (offset : Operand) (fromEnd : Bool)
    | Subslice (fromIdx : Operand) (toIdx : Operand) (fromEnd : Bool)
    | Offset (bytes : Operand) (inBounds : Bool)
    | PtrMetadata
    deriving Repr

  inductive PlaceKind where
    | Local (id : LocalId)
    | Global (id : GlobalDeclId) (generics : GenericArgs)
    | Projection (base : Place) (elem : ProjectionElem)
    deriving Repr

  structure Place where
    kind : PlaceKind
    ty : Ty
    deriving Repr

  inductive Operand where
    | Copy (place : Place)
    | Move (place : Place)
    | Const (val : ConstExpr)
    deriving Repr
end

inductive Rvalue where
  | Use (op : Operand) (withRetag : Bool := false)
  | Ref (place : Place) (kind : BorrowKind)
  | RawPtr (place : Place) (kind : RefKind)
  | BinaryOp (op : BinOp) (lhs : Operand) (rhs : Operand)
  | UnaryOp (op : UnOp) (operand : Operand)
  | NullaryOp (op : NullOp) (ty : Ty)
  | Discriminant (place : Place)
  | Aggregate (kind : AggregateKind) (ops : List Operand)
  | Len (place : Place) (ty : Ty) (size : Option ConstExpr)
  | Repeat (value : Operand) (elemTy : Ty) (count : ConstExpr)
  | ShallowInitBox (operand : Operand) (ty : Ty)
  | Unsupported (tag : String)
  deriving Repr

inductive FnOperand where
  | Regular (fnPtr : FnPtr)
  | Move (place : Place)
  | Const (c : ConstExpr)
  deriving Repr

structure Call where
  func : FnOperand
  args : List Operand
  deriving Repr

inductive DropKind where
  | Precise
  | Conditional
  deriving Repr, BEq, DecidableEq

structure AssertData where
  cond : Operand
  expected : Bool
  onFailureIsUb : Bool := false
  deriving Repr

structure SwitchData where
  scrutinee : Operand
  branches : List (ConstExpr × Nat)
  fallback : Nat
  deriving Repr

mutual
  structure Block where
    statements : List Statement
    deriving Repr

  inductive Statement where
    | Assign (dest : Place) (rval : Rvalue)
    | SetDiscriminant (dest : Place) (variant : VariantId)
    | StorageLive (loc : LocalId)
    | StorageDead (loc : LocalId)
    | PlaceMention (place : Place)
    | Drop (place : Place) (fnPtr : FnPtr) (kind : DropKind) (onUnwind : Block)
    | Assert (data : AssertData) (onUnwind : Block)
    | Call (call : Call) (dest : Place) (onUnwind : Block)
    | Panic (call : Call) (onUnwind : Block)
    | Switch (data : SwitchData) (branches : List Block)
    | Loop (body : Block)
    | Break (depth : Nat)
    | Continue (depth : Nat)
    | UnwindTerminate (funId : FunDeclId)
    | UnwindResume
    | Return
    | UndefinedBehavior
    | Nop
    | Unsupported (tag : String)
    deriving Repr
end

structure LocalDecl where
  index : LocalId
  name : Option String := none
  ty : Ty
  deriving Repr

structure StructuredBody where
  argCount : Nat
  locals : List LocalDecl
  body : Block
  deriving Repr

structure FunSig where
  isUnsafe : Bool := false
  abi : String := "Rust"
  inputs : List Ty := []
  output : Ty
  isVariadic : Bool := false
  deriving Repr

structure FunDecl where
  id : FunDeclId
  itemMeta : ItemMeta
  generics : GenericParams
  traitClauseIds : List TraitDeclId := []
  signature : FunSig
  body : Option StructuredBody := none
  intrinsicName : Option String := none
  intrinsicFallback? : Option (FunDeclId × GenericArgs) := none
  isGlobalInitializer : Bool := false
  isVTableShim : Bool := false
  isLinkedCustomExtern : Bool := false
  traitImplId? : Option TraitImplId := none
  traitDeclId? : Option TraitDeclId := none
  intrinsicFallbackIsSpec : Bool := false
  deriving Repr

structure RuntimeChecks where
  ubChecks : Bool := true
  overflowChecks : Bool := true
  contractChecks : Bool := false
  deriving Repr, BEq

structure Crate where
  crateName : String
  charonVersion : String := ""
  hasErrors : Bool := false
  runtimeChecks : RuntimeChecks := {}
  targets : List TargetInfo
  typeDecls : Array (Option TypeDecl)
  funDecls : Array (Option FunDecl)
  globalDecls : Array (Option GlobalDecl)
  traitDecls : Array (Option TraitDecl)
  traitImpls : Array (Option TraitImpl)
  /-- Pre-filtered non-builtin `core::marker::Unpin` trait impls for O(1) marker checks. -/
  customUnpinImpls : List TraitImpl := []
  /-- Pre-filtered non-builtin `core::marker::UnsafeUnpin` trait impls for O(1) marker checks. -/
  customUnsafeUnpinImpls : List TraitImpl := []
  /-- Pre-filtered non-builtin `core::marker::Freeze` trait impls for O(1) marker checks. -/
  customFreezeImpls : List TraitImpl := []
  hasEntryPointField : Bool := false
  entryPoint? : Option FunDeclId := none
  hasDefaultSpecialization : Bool := false
  hasSysrootTags? : Option Bool := none
  verifiedCoreRoots? : Option (List String) := none
  verifiedAllocRoots? : Option (List String) := none
  verifiedStdRoots? : Option (List String) := none
  deriving Repr

/-- Extract the leading length-prefixed `[len:payload]` canonical path atom from
    `ItemMeta.canonicalName`, identifying the defining crate `(name, disambiguator)`. -/
def leadingCanonAtom? (s : String) : Option String :=
  match s.toList with
  | '[' :: rest =>
    let digits := rest.takeWhile Char.isDigit
    if digits.isEmpty then none
    else match (String.ofList digits).toNat?, rest.drop digits.length with
      | some n, ':' :: afterColon =>
        if afterColon.length > n && afterColon[n]? == some ']' then
          some (String.ofList (afterColon.take n))
        else none
      | _, _ => none
  | _ => none

def computeCrateHasSysrootTags (krate : Crate) : Bool :=
  krate.typeDecls.any (fun d => (d.map (·.itemMeta.sysrootCrate?.isSome)).getD false) ||
  krate.funDecls.any (fun d => (d.map (·.itemMeta.sysrootCrate?.isSome)).getD false) ||
  krate.globalDecls.any (fun d => (d.map (·.itemMeta.sysrootCrate?.isSome)).getD false) ||
  krate.traitDecls.any (fun d => (d.map (·.itemMeta.sysrootCrate?.isSome)).getD false) ||
  krate.traitImpls.any (fun d => (d.map (·.itemMeta.sysrootCrate?.isSome)).getD false)

def crateHasSysrootTags (krate : Crate) : Bool :=
  match krate.hasSysrootTags? with
  | some b => b
  | none => computeCrateHasSysrootTags krate

/-- Return `true` iff a leading canonical path atom `r` (either Charon's
    `[5:Ident][<len>:<crate>][<len>:<disamb>]` encoding or a synthetic `<crate>` / `<crate>@...`
    root) identifies crate `expectedName`. -/
def canonRootMatchesCrate (r : String) (expectedName : String) : Bool :=
  r == expectedName ||
  r.startsWith (expectedName ++ "@") ||
  r.startsWith s!"[5:Ident][{expectedName.length}:{expectedName}]["

/-- Collect distinct leading canonical crate roots matching `expectedName` (either exact
    `expectedName` or `expectedName@<disambiguator>`) that carry at least one compiler-gated
    marker attribute (`lang_item`, `diagnostic_item`, `rustc_allocator`, `rustc_no_writable`,
    `intrinsicName`, or `isThreadLocal`) among non-local items in `krate`. -/
def computeVerifiedCrateRoots (krate : Crate) (expectedName : String) : List String :=
  let addIf (acc : List String) (im : ItemMeta) (extra : Bool) : List String :=
    if im.isLocal then acc
    else if !(im.langItem.isSome || im.diagnosticItem?.isSome || im.hasRustcAllocatorAttr ||
              im.noWritable || extra) then acc
    else match leadingCanonAtom? im.canonicalName with
      | some r =>
        if canonRootMatchesCrate r expectedName && !acc.contains r then r :: acc
        else acc
      | none => acc
  let acc := krate.typeDecls.foldl (init := []) fun acc d? =>
    match d? with | some d => addIf acc d.itemMeta false | none => acc
  let acc := krate.funDecls.foldl (init := acc) fun acc d? =>
    match d? with | some d => addIf acc d.itemMeta d.intrinsicName.isSome | none => acc
  let acc := krate.globalDecls.foldl (init := acc) fun acc d? =>
    match d? with | some d => addIf acc d.itemMeta d.isThreadLocal | none => acc
  krate.traitDecls.foldl (init := acc) fun acc d? =>
    match d? with | some d => addIf acc d.itemMeta false | none => acc

def verifiedCrateRoots (krate : Crate) (expectedName : String) : List String :=
  match expectedName with
  | "core" => krate.verifiedCoreRoots?.getD (computeVerifiedCrateRoots krate "core")
  | "alloc" => krate.verifiedAllocRoots?.getD (computeVerifiedCrateRoots krate "alloc")
  | "std" => krate.verifiedStdRoots?.getD (computeVerifiedCrateRoots krate "std")
  | _ => computeVerifiedCrateRoots krate expectedName

/-- Return `true` iff `im` is a non-local item originating from the genuine rustc sysroot
    `core` crate, anchored by both `sysrootCrate?` and `verifiedCrateRoots`. -/
def isRealCoreItem (krate : Crate) (im : ItemMeta) : Bool :=
  if im.isLocal then false
  else match leadingCanonAtom? im.canonicalName with
    | none => false
    | some r =>
      if !canonRootMatchesCrate r "core" then false
      else
        let hasTags := crateHasSysrootTags krate
        if hasTags && im.sysrootCrate? != some "core" then false
        else
          let roots := verifiedCrateRoots krate "core"
          if !roots.isEmpty then roots == [r] else hasTags

/-- Return `true` iff `im` is a non-local item originating from the genuine rustc sysroot
    `alloc` crate, anchored by both `sysrootCrate?` and `verifiedCrateRoots`. -/
def isRealAllocItem (krate : Crate) (im : ItemMeta) : Bool :=
  if im.isLocal then false
  else match leadingCanonAtom? im.canonicalName with
    | none => false
    | some r =>
      if !canonRootMatchesCrate r "alloc" then false
      else
        let hasTags := crateHasSysrootTags krate
        if hasTags && im.sysrootCrate? != some "alloc" then false
        else
          let roots := verifiedCrateRoots krate "alloc"
          if !roots.isEmpty then roots == [r] else hasTags

/-- Return `true` iff `im` is a non-local item originating from the genuine rustc sysroot
    `std` crate, anchored by both `sysrootCrate?` and `verifiedCrateRoots`. -/
def isRealStdItem (krate : Crate) (im : ItemMeta) : Bool :=
  if im.isLocal || im.sysrootCrate? != some "std" then false
  else match leadingCanonAtom? im.canonicalName with
    | none => false
    | some r =>
      if !canonRootMatchesCrate r "std" then false
      else
        let roots := verifiedCrateRoots krate "std"
        if !roots.isEmpty then roots == [r] else true

/-! ## Structural Equality & De Bruijn Shifting Helpers on `Ty` / `ConstExpr` / `TraitRef` -/

mutual
  partial def beqGenericArgs (a b : GenericArgs) : Bool :=
    beqTyList a.types b.types &&
    beqConstList a.constGenerics b.constGenerics &&
    beqTraitRefList a.traitRefs b.traitRefs

  partial def beqTyList : List Ty → List Ty → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqTy x y && beqTyList xs ys
    | _, _ => false

  partial def beqConstList : List ConstExpr → List ConstExpr → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqConst x y && beqConstList xs ys
    | _, _ => false

  partial def beqTraitRefList : List TraitRef → List TraitRef → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqTraitRef x y && beqTraitRefList xs ys
    | _, _ => false

  partial def beqAssocTyList : List (AssocTypeId × Ty) → List (AssocTypeId × Ty) → Bool
    | [], [] => true
    | (id1, t1) :: xs, (id2, t2) :: ys => id1 == id2 && beqTy t1 t2 && beqAssocTyList xs ys
    | _, _ => false

  partial def beqPatternList : List TypePattern → List TypePattern → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqPattern x y && beqPatternList xs ys
    | _, _ => false

  partial def beqOptConst : Option ConstExpr → Option ConstExpr → Bool
    | none, none => true
    | some x, some y => beqConst x y
    | _, _ => false

  partial def beqPattern : TypePattern → TypePattern → Bool
    | .NotNull, .NotNull => true
    | .Range l1 h1, .Range l2 h2 => beqOptConst l1 l2 && beqOptConst h1 h2
    | .OrPattern p1, .OrPattern p2 => beqPatternList p1 p2
    | .Other a, .Other b => a == b
    | _, _ => false

  partial def beqAssocTypes :
      List (TraitDeclId × AssocTypeId × List TraitClauseId × Option Ty) →
      List (TraitDeclId × AssocTypeId × List TraitClauseId × Option Ty) → Bool
    | [], [] => true
    | (t1, a1, sp1, y1) :: r1, (t2, a2, sp2, y2) :: r2 =>
      t1 == t2 && a1 == a2 && sp1 == sp2 && beqOptTy y1 y2 && beqAssocTypes r1 r2
    | _, _ => false

  partial def beqOptTy : Option Ty → Option Ty → Bool
    | none, none => true
    | some x, some y => beqTy x y
    | _, _ => false

  partial def beqAssocTraitArgs :
      List (Option (List Ty × List ConstExpr)) →
      List (Option (List Ty × List ConstExpr)) → Bool
    | [], [] => true
    | none :: r1, none :: r2 => beqAssocTraitArgs r1 r2
    | some (ts1, cs1) :: r1, some (ts2, cs2) :: r2 =>
      beqTyList ts1 ts2 && beqConstList cs1 cs2 && beqAssocTraitArgs r1 r2
    | _, _ => false

  partial def beqTy : Ty → Ty → Bool
    | .Scalar a, .Scalar b => a == b
    | .Array e1 l1, .Array e2 l2 => beqTy e1 e2 && beqConst l1 l2
    | .Slice e1, .Slice e2 => beqTy e1 e2
    | .Adt r1, .Adt r2 => r1.id == r2.id && beqGenericArgs r1.generics r2.generics
    | .Ref p1 k1 _, .Ref p2 k2 _ => k1 == k2 && beqTy p1 p2
    | .RawPtr p1 k1, .RawPtr p2 k2 => k1 == k2 && beqTy p1 p2
    | .FnDef f1, .FnDef f2 => beqFnPtr f1 f2
    | .FnPtr a1 r1 v1 in1 out1 br1 _, .FnPtr a2 r2 v2 in2 out2 br2 _ =>
      a1 == a2 && v1 == v2 && br1 == br2 && beqOptTy r1 r2 && beqTyList in1 in2 && beqOptTy out1 out2
    | .DynTrait a as1 cs1 aa1, .DynTrait b as2 cs2 aa2 =>
      a == b && cs1 == cs2 && beqAssocTypes as1 as2 && beqAssocTraitArgs aa1 aa2
    | .Pattern b1 p1, .Pattern b2 p2 => beqTy b1 b2 && beqPattern p1 p2
    | .Never, .Never => true
    | .TypeVar a, .TypeVar b => a == b
    | .TraitType tr1 id1 g1, .TraitType tr2 id2 g2 =>
      id1 == id2 && beqTraitRef tr1 tr2 && beqGenericArgs g1 g2
    | .PtrMetadata p1, .PtrMetadata p2 => beqTy p1 p2
    | .Error a, .Error b => a == b
    | _, _ => false

  partial def beqTraitRefKind : TraitRefKind → TraitRefKind → Bool
    | .TraitImpl r1, .TraitImpl r2 => r1.id == r2.id && beqGenericArgs r1.generics r2.generics
    | .Clause v1, .Clause v2 => v1 == v2
    | .ParentClause b1 c1, .ParentClause b2 c2 => c1 == c2 && beqTraitRef b1 b2
    | .ItemClause b1 a1 c1 g1, .ItemClause b2 a2 c2 g2 =>
      a1 == a2 && c1 == c2 && beqTraitRef b1 b2 && beqGenericArgs g1 g2
    | .SelfId, .SelfId => true
    | .BuiltinOrAuto a ps1 ts1 c1, .BuiltinOrAuto b ps2 ts2 c2 =>
      a == b && c1 == c2 && beqTraitRefList ps1 ps2 && beqAssocTyList ts1 ts2
    | .Dyn, .Dyn => true
    | .Unknown a, .Unknown b => a == b
    | _, _ => false

  partial def beqTraitRef (a b : TraitRef) : Bool :=
    a.traitDeclId == b.traitDeclId && beqTraitRefKind a.kind b.kind &&
      beqGenericArgs a.traitGenerics b.traitGenerics

  partial def beqFnId : FnId → FnId → Bool
    | .Fun a, .Fun b => a == b
    | .Trait tr1 m1, .Trait tr2 m2 => m1 == m2 && beqTraitRef tr1 tr2
    | .Builtin a, .Builtin b => a == b
    | _, _ => false

  partial def beqFnPtr (a b : FnPtr) : Bool :=
    beqFnId a.kind b.kind && beqGenericArgs a.generics b.generics

  partial def beqConstKind : ConstExprKind → ConstExprKind → Bool
    | .Bool a, .Bool b => a == b
    | .Integer a, .Integer b => a == b
    | .Char a, .Char b => a == b
    | .Float a, .Float b => a == b
    | .Str a, .Str b => a == b
    | .ByteStr a, .ByteStr b => a == b
    | .FnDef a, .FnDef b => beqFnPtr a b
    | .FnPtr a, .FnPtr b => beqFnPtr a b
    | .PtrNoProvenance a, .PtrNoProvenance b => a == b
    | .Var a, .Var b => a == b
    | .Global id1 g1, .Global id2 g2 => id1 == id2 && beqGenericArgs g1 g2
    | .SizeOf a, .SizeOf b => beqTy a b
    | .AlignOf a, .AlignOf b => beqTy a b
    | .OffsetOf r1 v1 f1, .OffsetOf r2 v2 f2 =>
      r1.id == r2.id && v1 == v2 && f1 == f2 && beqGenericArgs r1.generics r2.generics
    | .Discriminant r1 v1, .Discriminant r2 v2 =>
      r1.id == r2.id && v1 == v2 && beqGenericArgs r1.generics r2.generics
    | .RawMemory a ra, .RawMemory b rb => a == b && ra == rb
    | .RefGlobal id1 g1, .RefGlobal id2 g2 => id1 == id2 && beqGenericArgs g1 g2
    | .VTableRef t1, .VTableRef t2 => beqTraitRef t1 t2
    | .Adt v1 fs1, .Adt v2 fs2 => v1 == v2 && beqConstList fs1 fs2
    | .Repeat a1 c1, .Repeat a2 c2 => beqConst a1 a2 && beqConst c1 c2
    | .Call f1 a1, .Call f2 a2 => beqFnPtr f1 f2 && beqConstList a1 a2
    | .TraitConst tr1 cid1, .TraitConst tr2 cid2 => cid1 == cid2 && beqTraitRef tr1 tr2
    | .Cast c1, .Cast c2 => beqConst c1 c2
    | .TypeId a, .TypeId b => beqTy a b
    | .Opaque a, .Opaque b => a == b
    | _, _ => false

  partial def beqConst (a b : ConstExpr) : Bool :=
    beqConstKind a.kind b.kind && beqTy a.ty b.ty

  partial def beqRegion : Region → Region → Bool
    | .Static, .Static => true
    | .Var v1, .Var v2 => v1 == v2
    | .Body a, .Body b => a == b
    | .Lub t1, .Lub t2 => beqTy t1 t2
    | .Llo t1, .Llo t2 => beqTy t1 t2
    | .Intersection a1 a2, .Intersection b1 b2 => beqRegion a1 b1 && beqRegion a2 b2
    | .Erased, .Erased => true
    | _, _ => false

  partial def beqRegionList : List Region → List Region → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqRegion x y && beqRegionList xs ys
    | _, _ => false
end

instance : BEq Ty := ⟨beqTy⟩
instance : BEq ConstExpr := ⟨beqConst⟩
instance : BEq TraitRef := ⟨beqTraitRef⟩
instance : BEq GenericArgs := ⟨beqGenericArgs⟩
instance : BEq Region := ⟨beqRegion⟩

def beqRegionPairList : List (Region × Region) → List (Region × Region) → Bool
  | [], [] => true
  | (a1, b1) :: xs, (a2, b2) :: ys =>
    beqRegion a1 a2 && beqRegion b1 b2 && beqRegionPairList xs ys
  | _, _ => false

def beqTyRegionPairList : List (Ty × Region) → List (Ty × Region) → Bool
  | [], [] => true
  | (t1, r1) :: xs, (t2, r2) :: ys =>
    beqTy t1 t2 && beqRegion r1 r2 && beqTyRegionPairList xs ys
  | _, _ => false

def beqRegionBinderPairList :
    List (Nat × List (Region × Region)) → List (Nat × List (Region × Region)) → Bool
  | [], [] => true
  | (n1, ols1) :: xs, (n2, ols2) :: ys =>
    n1 == n2 && beqRegionPairList ols1 ols2 && beqRegionBinderPairList xs ys
  | _, _ => false

def beqGenericParams (a b : GenericParams) : Bool :=
  a.numRegions == b.numRegions && a.numTypes == b.numTypes &&
  a.numConsts == b.numConsts && a.numTraitClauses == b.numTraitClauses &&
  beqRegionPairList a.regionsOutlive b.regionsOutlive &&
  beqTyRegionPairList a.typesOutlive b.typesOutlive &&
  beqRegionBinderPairList a.traitClauseRegionBinders b.traitClauseRegionBinders &&
  a.regionsOutliveBinders == b.regionsOutliveBinders &&
  a.typesOutliveBinders == b.typesOutliveBinders

instance : BEq GenericParams := ⟨beqGenericParams⟩

mutual
  partial def beqInhabitedPredList : List InhabitedPred → List InhabitedPred → Bool
    | [], [] => true
    | x :: xs, y :: ys => beqInhabitedPred x y && beqInhabitedPredList xs ys
    | _, _ => false

  partial def beqInhabitedPred : InhabitedPred → InhabitedPred → Bool
    | .True, .True => true
    | .False, .False => true
    | .ConstIsZero a, .ConstIsZero b => beqConst a b
    | .GenericType a, .GenericType b => beqTy a b
    | .And xs, .And ys => beqInhabitedPredList xs ys
    | .Or xs, .Or ys => beqInhabitedPredList xs ys
    | _, _ => false
end

instance : BEq InhabitedPred := ⟨beqInhabitedPred⟩

mutual
  partial def beqRawDiscChildren :
      List (IntegerValue × IntegerValue × RawDiscriminator) →
      List (IntegerValue × IntegerValue × RawDiscriminator) → Bool
    | [], [] => true
    | (l1, h1, d1) :: xs, (l2, h2, d2) :: ys =>
      l1 == l2 && h1 == h2 && beqRawDiscriminator d1 d2 && beqRawDiscChildren xs ys
    | _, _ => false

  partial def beqRawDiscriminator : RawDiscriminator → RawDiscriminator → Bool
    | .Known a, .Known b => a == b
    | .Invalid, .Invalid => true
    | .Branch o1 t1 cs1 f1, .Branch o2 t2 cs2 f2 =>
      o1 == o2 && t1 == t2 && beqRawDiscChildren cs1 cs2 && beqRawDiscriminator f1 f2
    | _, _ => false
end

instance : BEq RawDiscriminator := ⟨beqRawDiscriminator⟩

def beqRawVariantLayout (a b : RawVariantLayout) : Bool :=
  a.fieldOffsets == b.fieldOffsets && a.inhabited == b.inhabited && a.tagger == b.tagger

instance : BEq RawVariantLayout := ⟨beqRawVariantLayout⟩

def beqRawLayout (a b : RawLayout) : Bool :=
  a.size == b.size && a.align == b.align && a.discriminator == b.discriminator &&
  a.inhabited == b.inhabited && a.variantLayouts == b.variantLayouts &&
  a.unionChunks == b.unionChunks && a.repr == b.repr

instance : BEq RawLayout := ⟨beqRawLayout⟩

/-- Shift De Bruijn depths `> 0` down by 1 (used when unwrapping a `RegionBinder` / `PolyTraitRef`). -/
def DbVar.unshift (v : DbVar) : DbVar :=
  if v.isFree then v else { v with depth := v.depth - 1 }

/-- Shift De Bruijn depths `> cutoff` down by 1 (preserving bound variables at `depth <= cutoff`). -/
def DbVar.unshiftAbove (cutoff : Nat) (v : DbVar) : DbVar :=
  if v.isFree || v.depth <= cutoff then v else { v with depth := v.depth - 1 }

mutual
  partial def unshiftRegion (r : Region) (unshiftReg : Bool := true) (regCutoff : Nat := 0) : Region :=
    match r with
    | .Static => .Static
    | .Var v => .Var (if unshiftReg then v.unshiftAbove regCutoff else v)
    | .Body id => .Body id
    | .Lub ty => .Lub (unshiftTy ty unshiftReg regCutoff)
    | .Llo ty => .Llo (unshiftTy ty unshiftReg regCutoff)
    | .Intersection r1 r2 =>
      .Intersection (unshiftRegion r1 unshiftReg regCutoff) (unshiftRegion r2 unshiftReg regCutoff)
    | .Erased => .Erased

  partial def unshiftGenericArgs (g : GenericArgs) (unshiftReg : Bool := true) (regCutoff : Nat := 0) :
      GenericArgs :=
    { types := g.types.map (unshiftTy · unshiftReg regCutoff)
      constGenerics := g.constGenerics.map (unshiftConst · unshiftReg regCutoff)
      traitRefs := g.traitRefs.map (unshiftTraitRef · unshiftReg regCutoff)
      regions := g.regions.map (unshiftRegion · unshiftReg regCutoff) }

  partial def unshiftTypeDeclRef (r : TypeDeclRef) (unshiftReg : Bool := true) (regCutoff : Nat := 0) :
      TypeDeclRef :=
    { r with generics := unshiftGenericArgs r.generics unshiftReg regCutoff }

  partial def unshiftPattern (p : TypePattern) (unshiftReg : Bool := true) (regCutoff : Nat := 0) :
      TypePattern :=
    match p with
    | .NotNull => .NotNull
    | .Range lo hi =>
      .Range (lo.map (unshiftConst · unshiftReg regCutoff))
        (hi.map (unshiftConst · unshiftReg regCutoff))
    | .OrPattern ps => .OrPattern (ps.map (unshiftPattern · unshiftReg regCutoff))
    | .Other t => .Other t

  partial def unshiftTy (t : Ty) (unshiftReg : Bool := true) (regCutoff : Nat := 0) : Ty :=
    match t with
    | .Scalar s => .Scalar s
    | .Array e l => .Array (unshiftTy e unshiftReg regCutoff) (unshiftConst l unshiftReg regCutoff)
    | .Slice e => .Slice (unshiftTy e unshiftReg regCutoff)
    | .Adt r => .Adt (unshiftTypeDeclRef r unshiftReg regCutoff)
    | .Ref p k r => .Ref (unshiftTy p unshiftReg regCutoff) k (unshiftRegion r unshiftReg regCutoff)
    | .RawPtr p k => .RawPtr (unshiftTy p unshiftReg regCutoff) k
    | .FnDef fp => .FnDef (unshiftFnPtr fp unshiftReg regCutoff)
    | .FnPtr abi r v ins out? br ols =>
      let innerCutoff := if br > 0 then regCutoff + 1 else regCutoff
      .FnPtr abi (r.map (unshiftTy · unshiftReg innerCutoff)) v
        (ins.map (unshiftTy · unshiftReg innerCutoff))
        (out?.map (unshiftTy · unshiftReg innerCutoff))
        br
        (ols.map fun (r1, r2) => (unshiftRegion r1 unshiftReg innerCutoff, unshiftRegion r2 unshiftReg innerCutoff))
    | .DynTrait tid assocs cs aargs =>
      .DynTrait tid
        (assocs.map fun (t, a, sp, y?) => (t, a, sp, y?.map (unshiftTy · unshiftReg regCutoff))) cs
        (aargs.map fun p? => p?.map fun (ts, ks) =>
          (ts.map (unshiftTy · unshiftReg regCutoff), ks.map (unshiftConst · unshiftReg regCutoff)))
    | .Pattern b p => .Pattern (unshiftTy b unshiftReg regCutoff) (unshiftPattern p unshiftReg regCutoff)
    | .Never => .Never
    | .TypeVar v => .TypeVar v.unshift
    | .TraitType tr aid g =>
      .TraitType (unshiftTraitRef tr unshiftReg regCutoff) aid (unshiftGenericArgs g unshiftReg regCutoff)
    | .PtrMetadata p => .PtrMetadata (unshiftTy p unshiftReg regCutoff)
    | .Error m => .Error m

  partial def unshiftTraitRefKind (k : TraitRefKind) (unshiftReg : Bool := true) (regCutoff : Nat := 0) :
      TraitRefKind :=
    match k with
    | .TraitImpl r => .TraitImpl { r with generics := unshiftGenericArgs r.generics unshiftReg regCutoff }
    | .Clause v => .Clause v.unshift
    | .ParentClause b cid => .ParentClause (unshiftTraitRef b unshiftReg regCutoff) cid
    | .ItemClause b aid cid g =>
      .ItemClause (unshiftTraitRef b unshiftReg regCutoff) aid cid (unshiftGenericArgs g unshiftReg regCutoff)
    | .SelfId => .SelfId
    | .BuiltinOrAuto b ps ts c =>
      .BuiltinOrAuto b (ps.map (unshiftTraitRef · unshiftReg regCutoff))
        (ts.map fun (aid, t) => (aid, unshiftTy t unshiftReg regCutoff)) c
    | .Dyn => .Dyn
    | .Unknown m => .Unknown m

  partial def unshiftTraitRef (tr : TraitRef) (unshiftReg : Bool := true) (regCutoff : Nat := 0) : TraitRef :=
    { tr with
      kind := unshiftTraitRefKind tr.kind unshiftReg regCutoff
      traitGenerics := unshiftGenericArgs tr.traitGenerics unshiftReg regCutoff }

  partial def unshiftFnId (id : FnId) (unshiftReg : Bool := true) (regCutoff : Nat := 0) : FnId :=
    match id with
    | .Fun fid => .Fun fid
    | .Trait tr mid => .Trait (unshiftTraitRef tr unshiftReg regCutoff) mid
    | .Builtin b => .Builtin b

  partial def unshiftFnPtr (fp : FnPtr) (unshiftReg : Bool := true) (regCutoff : Nat := 0) : FnPtr :=
    { kind := unshiftFnId fp.kind unshiftReg regCutoff
      generics := unshiftGenericArgs fp.generics unshiftReg regCutoff }

  partial def unshiftConstKind (k : ConstExprKind) (unshiftReg : Bool := true) (regCutoff : Nat := 0) :
      ConstExprKind :=
    match k with
    | .FnDef fp => .FnDef (unshiftFnPtr fp unshiftReg regCutoff)
    | .FnPtr fp => .FnPtr (unshiftFnPtr fp unshiftReg regCutoff)
    | .Var v => .Var v.unshift
    | .Global id g => .Global id (unshiftGenericArgs g unshiftReg regCutoff)
    | .SizeOf t => .SizeOf (unshiftTy t unshiftReg regCutoff)
    | .AlignOf t => .AlignOf (unshiftTy t unshiftReg regCutoff)
    | .OffsetOf r v f => .OffsetOf (unshiftTypeDeclRef r unshiftReg regCutoff) v f
    | .Discriminant r v => .Discriminant (unshiftTypeDeclRef r unshiftReg regCutoff) v
    | .RefGlobal id g => .RefGlobal id (unshiftGenericArgs g unshiftReg regCutoff)
    | .VTableRef tr => .VTableRef (unshiftTraitRef tr unshiftReg regCutoff)
    | .Adt vid fs => .Adt vid (fs.map (unshiftConst · unshiftReg regCutoff))
    | .Repeat v c => .Repeat (unshiftConst v unshiftReg regCutoff) (unshiftConst c unshiftReg regCutoff)
    | .Call fp args => .Call (unshiftFnPtr fp unshiftReg regCutoff) (args.map (unshiftConst · unshiftReg regCutoff))
    | .TraitConst tr cid => .TraitConst (unshiftTraitRef tr unshiftReg regCutoff) cid
    | .Cast c => .Cast (unshiftConst c unshiftReg regCutoff)
    | .TypeId t => .TypeId (unshiftTy t unshiftReg regCutoff)
    | other => other

  partial def unshiftConst (c : ConstExpr) (unshiftReg : Bool := true) (regCutoff : Nat := 0) : ConstExpr :=
    { kind := unshiftConstKind c.kind unshiftReg regCutoff, ty := unshiftTy c.ty unshiftReg regCutoff }
end

/-- Flatten a child binder (e.g. a `TraitImpl` method or GAT `Binder<...>`) into its enclosing
    `TraitImpl` binder of size `(nTy, nConst, nClause)`:
    - inner `Bound(0, j)` is renumbered to `Bound(0, nOuter + j)`
    - outer `Bound(d + 1, i)` is shifted down to `Bound(d, i)` -/
def DbVar.flattenBinder (nOuter : Nat) (v : DbVar) : DbVar :=
  if v.isFree then v
  else if v.depth == 0 then { depth := 0, id := nOuter + v.id }
  else { depth := v.depth - 1, id := v.id }

mutual
  partial def flattenBinderRegion (nTy nConst nClause : Nat) (r : Region)
      (nReg? : Option Nat := none) (regCutoff : Nat := 0) : Region :=
    match r with
    | .Static => .Static
    | .Var v =>
      match nReg? with
      | none => .Var v
      | some nOuter =>
        if nOuter == 0 then .Var (v.unshiftAbove regCutoff)
        else if v.isFree || v.depth < regCutoff then .Var v
        else if v.depth == regCutoff then .Var { depth := v.depth, id := nOuter + v.id }
        else .Var { depth := v.depth - 1, id := v.id }
    | .Body id => .Body id
    | .Lub ty => .Lub (flattenBinderTy nTy nConst nClause ty nReg? regCutoff)
    | .Llo ty => .Llo (flattenBinderTy nTy nConst nClause ty nReg? regCutoff)
    | .Intersection r1 r2 =>
      .Intersection
        (flattenBinderRegion nTy nConst nClause r1 nReg? regCutoff)
        (flattenBinderRegion nTy nConst nClause r2 nReg? regCutoff)
    | .Erased => .Erased

  partial def flattenBinderGenericArgs (nTy nConst nClause : Nat) (g : GenericArgs)
      (nReg? : Option Nat := none) (regCutoff : Nat := 0) : GenericArgs :=
    { types := g.types.map (flattenBinderTy nTy nConst nClause · nReg? regCutoff)
      constGenerics := g.constGenerics.map (flattenBinderConst nTy nConst nClause · nReg? regCutoff)
      traitRefs := g.traitRefs.map (flattenBinderTraitRef nTy nConst nClause · nReg? regCutoff)
      regions := g.regions.map (flattenBinderRegion nTy nConst nClause · nReg? regCutoff) }

  partial def flattenBinderTypeDeclRef (nTy nConst nClause : Nat) (r : TypeDeclRef)
      (nReg? : Option Nat := none) (regCutoff : Nat := 0) : TypeDeclRef :=
    { r with generics := flattenBinderGenericArgs nTy nConst nClause r.generics nReg? regCutoff }

  partial def flattenBinderPattern (nTy nConst nClause : Nat) (p : TypePattern)
      (nReg? : Option Nat := none) (regCutoff : Nat := 0) : TypePattern :=
    match p with
    | .NotNull => .NotNull
    | .Range lo hi =>
      .Range (lo.map (flattenBinderConst nTy nConst nClause · nReg? regCutoff))
        (hi.map (flattenBinderConst nTy nConst nClause · nReg? regCutoff))
    | .OrPattern ps => .OrPattern (ps.map (flattenBinderPattern nTy nConst nClause · nReg? regCutoff))
    | .Other t => .Other t

  partial def flattenBinderTy (nTy nConst nClause : Nat) (t : Ty)
      (nReg? : Option Nat := none) (regCutoff : Nat := 0) : Ty :=
    match t with
    | .Scalar s => .Scalar s
    | .Array e l =>
      .Array (flattenBinderTy nTy nConst nClause e nReg? regCutoff)
        (flattenBinderConst nTy nConst nClause l nReg? regCutoff)
    | .Slice e => .Slice (flattenBinderTy nTy nConst nClause e nReg? regCutoff)
    | .Adt r => .Adt (flattenBinderTypeDeclRef nTy nConst nClause r nReg? regCutoff)
    | .Ref p k r =>
      .Ref (flattenBinderTy nTy nConst nClause p nReg? regCutoff) k
        (flattenBinderRegion nTy nConst nClause r nReg? regCutoff)
    | .RawPtr p k => .RawPtr (flattenBinderTy nTy nConst nClause p nReg? regCutoff) k
    | .FnDef fp => .FnDef (flattenBinderFnPtr nTy nConst nClause fp nReg? regCutoff)
    | .FnPtr abi r v ins out? br ols =>
      let innerCutoff := if br > 0 then regCutoff + 1 else regCutoff
      .FnPtr abi (r.map (flattenBinderTy nTy nConst nClause · nReg? innerCutoff)) v
        (ins.map (flattenBinderTy nTy nConst nClause · nReg? innerCutoff))
        (out?.map (flattenBinderTy nTy nConst nClause · nReg? innerCutoff))
        br
        (ols.map fun (r1, r2) =>
          (flattenBinderRegion nTy nConst nClause r1 nReg? innerCutoff,
           flattenBinderRegion nTy nConst nClause r2 nReg? innerCutoff))
    | .DynTrait tid assocs cs aargs =>
      .DynTrait tid
        (assocs.map fun (t, a, sp, y?) =>
          (t, a, sp, y?.map (flattenBinderTy nTy nConst nClause · nReg? regCutoff))) cs
        (aargs.map fun p? => p?.map fun (ts, ks) =>
          (ts.map (flattenBinderTy nTy nConst nClause · nReg? regCutoff),
           ks.map (flattenBinderConst nTy nConst nClause · nReg? regCutoff)))
    | .Pattern b p =>
      .Pattern (flattenBinderTy nTy nConst nClause b nReg? regCutoff)
        (flattenBinderPattern nTy nConst nClause p nReg? regCutoff)
    | .Never => .Never
    | .TypeVar v => .TypeVar (v.flattenBinder nTy)
    | .TraitType tr aid g =>
      .TraitType (flattenBinderTraitRef nTy nConst nClause tr nReg? regCutoff) aid
        (flattenBinderGenericArgs nTy nConst nClause g nReg? regCutoff)
    | .PtrMetadata p => .PtrMetadata (flattenBinderTy nTy nConst nClause p nReg? regCutoff)
    | .Error m => .Error m

  partial def flattenBinderTraitRefKind (nTy nConst nClause : Nat) (k : TraitRefKind)
      (nReg? : Option Nat := none) (regCutoff : Nat := 0) : TraitRefKind :=
    match k with
    | .TraitImpl r =>
      .TraitImpl { r with generics := flattenBinderGenericArgs nTy nConst nClause r.generics nReg? regCutoff }
    | .Clause v => .Clause (v.flattenBinder nClause)
    | .ParentClause b cid =>
      .ParentClause (flattenBinderTraitRef nTy nConst nClause b nReg? regCutoff) cid
    | .ItemClause b aid cid g =>
      .ItemClause (flattenBinderTraitRef nTy nConst nClause b nReg? regCutoff) aid cid
        (flattenBinderGenericArgs nTy nConst nClause g nReg? regCutoff)
    | .SelfId => .SelfId
    | .BuiltinOrAuto b ps ts c =>
      .BuiltinOrAuto b (ps.map (flattenBinderTraitRef nTy nConst nClause · nReg? regCutoff))
        (ts.map fun (aid, t) => (aid, flattenBinderTy nTy nConst nClause t nReg? regCutoff)) c
    | .Dyn => .Dyn
    | .Unknown m => .Unknown m

  partial def flattenBinderTraitRef (nTy nConst nClause : Nat) (tr : TraitRef)
      (nReg? : Option Nat := none) (regCutoff : Nat := 0) : TraitRef :=
    { tr with
      kind := flattenBinderTraitRefKind nTy nConst nClause tr.kind nReg? regCutoff
      traitGenerics := flattenBinderGenericArgs nTy nConst nClause tr.traitGenerics nReg? regCutoff }

  partial def flattenBinderFnId (nTy nConst nClause : Nat) (id : FnId)
      (nReg? : Option Nat := none) (regCutoff : Nat := 0) : FnId :=
    match id with
    | .Fun fid => .Fun fid
    | .Trait tr mid => .Trait (flattenBinderTraitRef nTy nConst nClause tr nReg? regCutoff) mid
    | .Builtin b => .Builtin b

  partial def flattenBinderFnPtr (nTy nConst nClause : Nat) (fp : FnPtr)
      (nReg? : Option Nat := none) (regCutoff : Nat := 0) : FnPtr :=
    { kind := flattenBinderFnId nTy nConst nClause fp.kind nReg? regCutoff
      generics := flattenBinderGenericArgs nTy nConst nClause fp.generics nReg? regCutoff }

  partial def flattenBinderConstKind (nTy nConst nClause : Nat) (k : ConstExprKind)
      (nReg? : Option Nat := none) (regCutoff : Nat := 0) : ConstExprKind :=
    match k with
    | .FnDef fp => .FnDef (flattenBinderFnPtr nTy nConst nClause fp nReg? regCutoff)
    | .FnPtr fp => .FnPtr (flattenBinderFnPtr nTy nConst nClause fp nReg? regCutoff)
    | .Var v => .Var (v.flattenBinder nConst)
    | .Global id g => .Global id (flattenBinderGenericArgs nTy nConst nClause g nReg? regCutoff)
    | .SizeOf t => .SizeOf (flattenBinderTy nTy nConst nClause t nReg? regCutoff)
    | .AlignOf t => .AlignOf (flattenBinderTy nTy nConst nClause t nReg? regCutoff)
    | .OffsetOf r v f =>
      .OffsetOf (flattenBinderTypeDeclRef nTy nConst nClause r nReg? regCutoff) v f
    | .Discriminant r v =>
      .Discriminant (flattenBinderTypeDeclRef nTy nConst nClause r nReg? regCutoff) v
    | .RefGlobal id g => .RefGlobal id (flattenBinderGenericArgs nTy nConst nClause g nReg? regCutoff)
    | .VTableRef tr => .VTableRef (flattenBinderTraitRef nTy nConst nClause tr nReg? regCutoff)
    | .Adt vid fs => .Adt vid (fs.map (flattenBinderConst nTy nConst nClause · nReg? regCutoff))
    | .Repeat v c =>
      .Repeat (flattenBinderConst nTy nConst nClause v nReg? regCutoff)
        (flattenBinderConst nTy nConst nClause c nReg? regCutoff)
    | .Call fp args =>
      .Call (flattenBinderFnPtr nTy nConst nClause fp nReg? regCutoff)
        (args.map (flattenBinderConst nTy nConst nClause · nReg? regCutoff))
    | .TraitConst tr cid =>
      .TraitConst (flattenBinderTraitRef nTy nConst nClause tr nReg? regCutoff) cid
    | .Cast c => .Cast (flattenBinderConst nTy nConst nClause c nReg? regCutoff)
    | .TypeId t => .TypeId (flattenBinderTy nTy nConst nClause t nReg? regCutoff)
    | other => other

  partial def flattenBinderConst (nTy nConst nClause : Nat) (c : ConstExpr)
      (nReg? : Option Nat := none) (regCutoff : Nat := 0) : ConstExpr :=
    { kind := flattenBinderConstKind nTy nConst nClause c.kind nReg? regCutoff
      ty := flattenBinderTy nTy nConst nClause c.ty nReg? regCutoff }
end

/-- Close an erased `RegionBinder` at De Bruijn depth `cutoff`:
    - `depth < cutoff` (bound by an inner explicit binder such as `Ty.FnPtr` with `boundRegions > 0`): unchanged
    - `depth == cutoff` (bound by the erased binder): replaced with `Region.Erased` (`none`)
    - `depth > cutoff` (from enclosing scopes): unshifted to `depth - 1` -/
def DbVar.closeErasedRegion (cutoff : Nat) (v : DbVar) : Option DbVar :=
  if v.isFree || v.depth < cutoff then some v
  else if v.depth == cutoff then none
  else some { v with depth := v.depth - 1 }

mutual
  partial def closeErasedRegionBinderRegion (r : Region) (cutoff : Nat := 0) : Region :=
    match r with
    | .Static => .Static
    | .Var v =>
      match v.closeErasedRegion cutoff with
      | some v' => .Var v'
      | none => .Erased
    | .Body id => .Body id
    | .Lub ty => .Lub (closeErasedRegionBinderTy ty cutoff)
    | .Llo ty => .Llo (closeErasedRegionBinderTy ty cutoff)
    | .Intersection r1 r2 =>
      .Intersection (closeErasedRegionBinderRegion r1 cutoff) (closeErasedRegionBinderRegion r2 cutoff)
    | .Erased => .Erased

  partial def closeErasedRegionBinderGenericArgs (g : GenericArgs) (cutoff : Nat := 0) : GenericArgs :=
    { types := g.types.map (closeErasedRegionBinderTy · cutoff)
      constGenerics := g.constGenerics.map (closeErasedRegionBinderConst · cutoff)
      traitRefs := g.traitRefs.map (closeErasedRegionBinderTraitRef · cutoff)
      regions := g.regions.map (closeErasedRegionBinderRegion · cutoff) }

  partial def closeErasedRegionBinderTypeDeclRef (r : TypeDeclRef) (cutoff : Nat := 0) : TypeDeclRef :=
    { r with generics := closeErasedRegionBinderGenericArgs r.generics cutoff }

  partial def closeErasedRegionBinderPattern (p : TypePattern) (cutoff : Nat := 0) : TypePattern :=
    match p with
    | .NotNull => .NotNull
    | .Range lo hi =>
      .Range (lo.map (closeErasedRegionBinderConst · cutoff))
        (hi.map (closeErasedRegionBinderConst · cutoff))
    | .OrPattern ps => .OrPattern (ps.map (closeErasedRegionBinderPattern · cutoff))
    | .Other t => .Other t

  partial def closeErasedRegionBinderTy (t : Ty) (cutoff : Nat := 0) : Ty :=
    match t with
    | .Scalar s => .Scalar s
    | .Array e l => .Array (closeErasedRegionBinderTy e cutoff) (closeErasedRegionBinderConst l cutoff)
    | .Slice e => .Slice (closeErasedRegionBinderTy e cutoff)
    | .Adt r => .Adt (closeErasedRegionBinderTypeDeclRef r cutoff)
    | .Ref p k r =>
      .Ref (closeErasedRegionBinderTy p cutoff) k (closeErasedRegionBinderRegion r cutoff)
    | .RawPtr p k => .RawPtr (closeErasedRegionBinderTy p cutoff) k
    | .FnDef fp => .FnDef (closeErasedRegionBinderFnPtr fp cutoff)
    | .FnPtr abi r v ins out? br ols =>
      let innerCutoff := if br > 0 then cutoff + 1 else cutoff
      .FnPtr abi (r.map (closeErasedRegionBinderTy · innerCutoff)) v
        (ins.map (closeErasedRegionBinderTy · innerCutoff))
        (out?.map (closeErasedRegionBinderTy · innerCutoff))
        br
        (ols.map fun (r1, r2) =>
          (closeErasedRegionBinderRegion r1 innerCutoff,
           closeErasedRegionBinderRegion r2 innerCutoff))
    | .DynTrait tid assocs cs aargs =>
      .DynTrait tid
        (assocs.map fun (t, a, sp, y?) => (t, a, sp, y?.map (closeErasedRegionBinderTy · cutoff))) cs
        (aargs.map fun p? => p?.map fun (ts, ks) =>
          (ts.map (closeErasedRegionBinderTy · cutoff), ks.map (closeErasedRegionBinderConst · cutoff)))
    | .Pattern b p =>
      .Pattern (closeErasedRegionBinderTy b cutoff) (closeErasedRegionBinderPattern p cutoff)
    | .Never => .Never
    | .TypeVar v => .TypeVar v
    | .TraitType tr aid g =>
      .TraitType (closeErasedRegionBinderTraitRef tr cutoff) aid
        (closeErasedRegionBinderGenericArgs g cutoff)
    | .PtrMetadata p => .PtrMetadata (closeErasedRegionBinderTy p cutoff)
    | .Error m => .Error m

  partial def closeErasedRegionBinderTraitRefKind (k : TraitRefKind) (cutoff : Nat := 0) :
      TraitRefKind :=
    match k with
    | .TraitImpl r =>
      .TraitImpl { r with generics := closeErasedRegionBinderGenericArgs r.generics cutoff }
    | .Clause v => .Clause v
    | .ParentClause b cid => .ParentClause (closeErasedRegionBinderTraitRef b cutoff) cid
    | .ItemClause b aid cid g =>
      .ItemClause (closeErasedRegionBinderTraitRef b cutoff) aid cid
        (closeErasedRegionBinderGenericArgs g cutoff)
    | .SelfId => .SelfId
    | .BuiltinOrAuto b ps ts c =>
      .BuiltinOrAuto b (ps.map (closeErasedRegionBinderTraitRef · cutoff))
        (ts.map fun (aid, t) => (aid, closeErasedRegionBinderTy t cutoff)) c
    | .Dyn => .Dyn
    | .Unknown m => .Unknown m

  partial def closeErasedRegionBinderTraitRef (tr : TraitRef) (cutoff : Nat := 0) : TraitRef :=
    { tr with
      kind := closeErasedRegionBinderTraitRefKind tr.kind cutoff
      traitGenerics := closeErasedRegionBinderGenericArgs tr.traitGenerics cutoff }

  partial def closeErasedRegionBinderFnId (id : FnId) (cutoff : Nat := 0) : FnId :=
    match id with
    | .Fun fid => .Fun fid
    | .Trait tr mid => .Trait (closeErasedRegionBinderTraitRef tr cutoff) mid
    | .Builtin b => .Builtin b

  partial def closeErasedRegionBinderFnPtr (fp : FnPtr) (cutoff : Nat := 0) : FnPtr :=
    { kind := closeErasedRegionBinderFnId fp.kind cutoff
      generics := closeErasedRegionBinderGenericArgs fp.generics cutoff }

  partial def closeErasedRegionBinderConstKind (k : ConstExprKind) (cutoff : Nat := 0) :
      ConstExprKind :=
    match k with
    | .FnDef fp => .FnDef (closeErasedRegionBinderFnPtr fp cutoff)
    | .FnPtr fp => .FnPtr (closeErasedRegionBinderFnPtr fp cutoff)
    | .Global id g => .Global id (closeErasedRegionBinderGenericArgs g cutoff)
    | .SizeOf t => .SizeOf (closeErasedRegionBinderTy t cutoff)
    | .AlignOf t => .AlignOf (closeErasedRegionBinderTy t cutoff)
    | .OffsetOf r v f => .OffsetOf (closeErasedRegionBinderTypeDeclRef r cutoff) v f
    | .Discriminant r v => .Discriminant (closeErasedRegionBinderTypeDeclRef r cutoff) v
    | .RefGlobal id g => .RefGlobal id (closeErasedRegionBinderGenericArgs g cutoff)
    | .VTableRef tr => .VTableRef (closeErasedRegionBinderTraitRef tr cutoff)
    | .Adt vid fs => .Adt vid (fs.map (closeErasedRegionBinderConst · cutoff))
    | .Repeat v c =>
      .Repeat (closeErasedRegionBinderConst v cutoff) (closeErasedRegionBinderConst c cutoff)
    | .Call fp args =>
      .Call (closeErasedRegionBinderFnPtr fp cutoff)
        (args.map (closeErasedRegionBinderConst · cutoff))
    | .TraitConst tr cid => .TraitConst (closeErasedRegionBinderTraitRef tr cutoff) cid
    | .Cast c => .Cast (closeErasedRegionBinderConst c cutoff)
    | .TypeId t => .TypeId (closeErasedRegionBinderTy t cutoff)
    | other => other

  partial def closeErasedRegionBinderConst (c : ConstExpr) (cutoff : Nat := 0) : ConstExpr :=
    { kind := closeErasedRegionBinderConstKind c.kind cutoff
      ty := closeErasedRegionBinderTy c.ty cutoff }
end

end MiniRust.LLBC
