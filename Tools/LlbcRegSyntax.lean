import LLBC.Syntax

/-!
# Non-TCB Region-Retaining LLBC AST (`MiniRust.LLBC.Reg`)

Non-TCB mirror of `MiniRust.LLBC` (`tcb/LLBC/Syntax.lean`) that retains Charon's
region/lifetime annotations (`Region`, `RegionBinder`, `GenericArgs.regions`,
`Ty.Ref` region, `Ty.FnPtr` `regionsOutlive`, `GenericParams` outlives,
`TraitMethodSig`, `TraitDecl`, `TraitImpl` region binders, and regions inside all
`Place`/`Call`/`Rvalue`/`Statement`/`FunDecl`/`TypeDecl`/`GlobalDecl` AST nodes)
for downstream Aeneas Layer-1 `SymEval`.

All region-free leaf types (`DbVar`, `RefKind`, `ScalarTy`, `ItemMeta`, `BinOp`,
`BorrowKind`, `NullOp`, `DropKind`, `RawDiscriminator`, `RawReprOptions`,
`RuntimeChecks`, etc.) are reused directly from `MiniRust.LLBC`.

Every `.erase` function is 100% total structural recursion (zero `partial`, zero
`WellFounded.fix`, zero `Std.HashMap`), so `(regCrate).erase = tcbCrate` reduces
definitionally by `rfl`.
-/

namespace MiniRust.LLBC.Reg

/-! ## Mutually Recursive Region-Retaining Types, Constants, Trait Proofs, and Patterns -/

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

/-! ## Raw Charon Layouts -/

inductive InhabitedPred where
  | True
  | False
  | ConstIsZero (c : ConstExpr)
  | GenericType (ty : Ty)
  | And (ps : List InhabitedPred)
  | Or (ps : List InhabitedPred)
  deriving Repr

structure RawVariantLayout where
  fieldOffsets : List (Option Nat)
  inhabited : InhabitedPred
  tagger : List (Nat × IntegerValue)
  deriving Repr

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
  superTraitSlots : List (Nat × Nat × TraitDeclId) := []
  dropSlot? : Option Nat := none
  impliedSelfClauses : List (Nat × TraitDeclId) := []
  generics : GenericParams := {}
  traitClauses : List TraitDeclRef := []
  traitClauseRegionBinders : List (Nat × List (Region × Region)) := []
  impliedClauses : List TraitDeclRef := []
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
  implConstArgs : List ConstExpr := []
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
  value? : Option ConstExpr := none
  isCtfeOrRawMem : Bool := false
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
  isRustcStdInternalExtern : Bool := false
  isUnlinkedExtern : Bool := false
  deriving Repr

inductive ConstPlaceRoot where
  | global (id : GlobalDeclId) (generics : GenericArgs)
  | value (val : ConstExpr)
  | fnPtr (fn : FnPtr) (fnTy : Ty)
  deriving Repr

inductive ConstProjElem where
  | field (variant : Option Nat) (fieldId : Nat)
  | index (idx : Int)
  | subslice (fromIdx toIdx : Int) (fromEnd : Bool)
  | offset (count : Int) (elemTy? : Option Ty) (inBounds : Bool)
  deriving Repr

structure SynthConstUnsize where
  inner : ConstExpr
  srcTy : Ty
  dstTy : Ty
  unsizeMeta : UnsizingMetadata
  deriving Repr

structure SynthConstPtr where
  isRawPtr : Bool
  mutability : RefKind
  root : ConstPlaceRoot
  rootTy : Ty
  projs : List (ConstProjElem × Ty)
  unsizeMeta? : Option UnsizingMetadata
  deriving Repr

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
  customUnpinImpls : List TraitImpl := []
  customUnsafeUnpinImpls : List TraitImpl := []
  customFreezeImpls : List TraitImpl := []
  hasEntryPointField : Bool := false
  entryPoint? : Option FunDeclId := none
  hasDefaultSpecialization : Bool := false
  synthConstPtrs : Array SynthConstPtr := #[]
  synthConstUnsizeCasts : Array SynthConstUnsize := #[]
  deriving Repr

/-! ## Total Structural Region Erasure (`Reg.* → MiniRust.LLBC.*`) -/

private abbrev TcbGenericArgs := _root_.MiniRust.LLBC.GenericArgs
private abbrev TcbTypeDeclRef := _root_.MiniRust.LLBC.TypeDeclRef
private abbrev TcbTraitDeclRef := _root_.MiniRust.LLBC.TraitDeclRef
private abbrev TcbTraitImplRef := _root_.MiniRust.LLBC.TraitImplRef
private abbrev TcbTypePattern := _root_.MiniRust.LLBC.TypePattern
private abbrev TcbTy := _root_.MiniRust.LLBC.Ty
private abbrev TcbTraitRefKind := _root_.MiniRust.LLBC.TraitRefKind
private abbrev TcbTraitRef := _root_.MiniRust.LLBC.TraitRef
private abbrev TcbFnId := _root_.MiniRust.LLBC.FnId
private abbrev TcbFnPtr := _root_.MiniRust.LLBC.FnPtr
private abbrev TcbConstExprKind := _root_.MiniRust.LLBC.ConstExprKind
private abbrev TcbConstExpr := _root_.MiniRust.LLBC.ConstExpr
private abbrev TcbInhabitedPred := _root_.MiniRust.LLBC.InhabitedPred
private abbrev TcbRawVariantLayout := _root_.MiniRust.LLBC.RawVariantLayout
private abbrev TcbRawLayout := _root_.MiniRust.LLBC.RawLayout
private abbrev TcbGenericParams := _root_.MiniRust.LLBC.GenericParams
private abbrev TcbFieldDecl := _root_.MiniRust.LLBC.FieldDecl
private abbrev TcbVariantDecl := _root_.MiniRust.LLBC.VariantDecl
private abbrev TcbTypeDeclKind := _root_.MiniRust.LLBC.TypeDeclKind
private abbrev TcbRawPtrMetadata := _root_.MiniRust.LLBC.RawPtrMetadata
private abbrev TcbTypeDecl := _root_.MiniRust.LLBC.TypeDecl
private abbrev TcbTraitMethodSig := _root_.MiniRust.LLBC.TraitMethodSig
private abbrev TcbTraitDecl := _root_.MiniRust.LLBC.TraitDecl
private abbrev TcbTraitImpl := _root_.MiniRust.LLBC.TraitImpl
private abbrev TcbVTableSuperTarget := _root_.MiniRust.LLBC.VTableSuperTarget
private abbrev TcbGlobalDecl := _root_.MiniRust.LLBC.GlobalDecl
private abbrev TcbUnsizingMetadata := _root_.MiniRust.LLBC.UnsizingMetadata
private abbrev TcbCastKind := _root_.MiniRust.LLBC.CastKind
private abbrev TcbUnOp := _root_.MiniRust.LLBC.UnOp
private abbrev TcbAggregateKind := _root_.MiniRust.LLBC.AggregateKind
private abbrev TcbProjectionElem := _root_.MiniRust.LLBC.ProjectionElem
private abbrev TcbPlaceKind := _root_.MiniRust.LLBC.PlaceKind
private abbrev TcbPlace := _root_.MiniRust.LLBC.Place
private abbrev TcbOperand := _root_.MiniRust.LLBC.Operand
private abbrev TcbRvalue := _root_.MiniRust.LLBC.Rvalue
private abbrev TcbFnOperand := _root_.MiniRust.LLBC.FnOperand
private abbrev TcbCall := _root_.MiniRust.LLBC.Call
private abbrev TcbAssertData := _root_.MiniRust.LLBC.AssertData
private abbrev TcbSwitchData := _root_.MiniRust.LLBC.SwitchData
private abbrev TcbBlock := _root_.MiniRust.LLBC.Block
private abbrev TcbStatement := _root_.MiniRust.LLBC.Statement
private abbrev TcbLocalDecl := _root_.MiniRust.LLBC.LocalDecl
private abbrev TcbStructuredBody := _root_.MiniRust.LLBC.StructuredBody
private abbrev TcbFunSig := _root_.MiniRust.LLBC.FunSig
private abbrev TcbFunDecl := _root_.MiniRust.LLBC.FunDecl
private abbrev TcbConstPlaceRoot := _root_.MiniRust.LLBC.ConstPlaceRoot
private abbrev TcbConstProjElem := _root_.MiniRust.LLBC.ConstProjElem
private abbrev TcbSynthConstUnsize := _root_.MiniRust.LLBC.SynthConstUnsize
private abbrev TcbSynthConstPtr := _root_.MiniRust.LLBC.SynthConstPtr
private abbrev TcbCrate := _root_.MiniRust.LLBC.Crate

mutual
  def eraseGenericArgs : GenericArgs → TcbGenericArgs
    | { types, constGenerics, traitRefs, regions := _ } =>
      { types := eraseTyList types
        constGenerics := eraseConstList constGenerics
        traitRefs := eraseTraitRefList traitRefs }

  def eraseTyList : List Ty → List TcbTy
    | [] => []
    | x :: xs => eraseTy x :: eraseTyList xs

  def eraseOptTy : Option Ty → Option TcbTy
    | none => none
    | some x => some (eraseTy x)

  def eraseConstList : List ConstExpr → List TcbConstExpr
    | [] => []
    | x :: xs => eraseConst x :: eraseConstList xs

  def eraseOptConst : Option ConstExpr → Option TcbConstExpr
    | none => none
    | some x => some (eraseConst x)

  def eraseTraitRefList : List TraitRef → List TcbTraitRef
    | [] => []
    | x :: xs => eraseTraitRef x :: eraseTraitRefList xs

  def eraseAssocTyList : List (AssocTypeId × Ty) → List (AssocTypeId × TcbTy)
    | [] => []
    | (id, t) :: xs => (id, eraseTy t) :: eraseAssocTyList xs

  def eraseAssocTypes :
      List (TraitDeclId × AssocTypeId × List TraitClauseId × Option Ty) →
      List (TraitDeclId × AssocTypeId × List TraitClauseId × Option TcbTy)
    | [] => []
    | (tid, aid, cids, y?) :: xs => (tid, aid, cids, eraseOptTy y?) :: eraseAssocTypes xs

  def eraseAssocTraitArgs :
      List (Option (List Ty × List ConstExpr)) →
      List (Option (List TcbTy × List TcbConstExpr))
    | [] => []
    | none :: xs => none :: eraseAssocTraitArgs xs
    | some (ts, cs) :: xs => some (eraseTyList ts, eraseConstList cs) :: eraseAssocTraitArgs xs

  def eraseTypeDeclRef : TypeDeclRef → TcbTypeDeclRef
    | { id, generics, builtin } =>
      { id := id, generics := eraseGenericArgs generics, builtin := builtin }

  def eraseTraitDeclRef : TraitDeclRef → TcbTraitDeclRef
    | { id, generics } =>
      { id := id, generics := eraseGenericArgs generics }

  def eraseTraitImplRef : TraitImplRef → TcbTraitImplRef
    | { id, generics } =>
      { id := id, generics := eraseGenericArgs generics }

  def erasePatternList : List TypePattern → List TcbTypePattern
    | [] => []
    | x :: xs => erasePattern x :: erasePatternList xs

  def erasePattern : TypePattern → TcbTypePattern
    | .NotNull => .NotNull
    | .Range lo hi => .Range (eraseOptConst lo) (eraseOptConst hi)
    | .OrPattern ps => .OrPattern (erasePatternList ps)
    | .Other tag => .Other tag

  def eraseTy : Ty → TcbTy
    | .Scalar s => .Scalar s
    | .Array elem len => .Array (eraseTy elem) (eraseConst len)
    | .Slice elem => .Slice (eraseTy elem)
    | .Adt ref => .Adt (eraseTypeDeclRef ref)
    | .Ref pointee kind _ => .Ref (eraseTy pointee) kind
    | .RawPtr pointee kind => .RawPtr (eraseTy pointee) kind
    | .FnDef fp => .FnDef (eraseFnPtr fp)
    | .FnPtr abi recvTy? isVariadic inputs output? boundRegions _ =>
      .FnPtr abi (eraseOptTy recvTy?) isVariadic (eraseTyList inputs) (eraseOptTy output?) boundRegions
    | .DynTrait vtableTraitId assocTypes clauseTraitIds assocTraitArgs =>
      .DynTrait vtableTraitId (eraseAssocTypes assocTypes) clauseTraitIds (eraseAssocTraitArgs assocTraitArgs)
    | .Pattern base pat => .Pattern (eraseTy base) (erasePattern pat)
    | .Never => .Never
    | .TypeVar v => .TypeVar v
    | .TraitType tr aid g => .TraitType (eraseTraitRef tr) aid (eraseGenericArgs g)
    | .PtrMetadata p => .PtrMetadata (eraseTy p)
    | .Error msg => .Error msg

  def eraseTraitRefKind : TraitRefKind → TcbTraitRefKind
    | .TraitImpl ref => .TraitImpl (eraseTraitImplRef ref)
    | .Clause v => .Clause v
    | .ParentClause base cid => .ParentClause (eraseTraitRef base) cid
    | .ItemClause base aid cid g => .ItemClause (eraseTraitRef base) aid cid (eraseGenericArgs g)
    | .SelfId => .SelfId
    | .BuiltinOrAuto b ps ts c => .BuiltinOrAuto b (eraseTraitRefList ps) (eraseAssocTyList ts) c
    | .Dyn => .Dyn
    | .Unknown msg => .Unknown msg

  def eraseTraitRef : TraitRef → TcbTraitRef
    | { kind, traitDeclId, traitGenerics } =>
      { kind := eraseTraitRefKind kind
        traitDeclId := traitDeclId
        traitGenerics := eraseGenericArgs traitGenerics }

  def eraseFnId : FnId → TcbFnId
    | .Fun id => .Fun id
    | .Trait tr mid => .Trait (eraseTraitRef tr) mid
    | .Builtin id => .Builtin id

  def eraseFnPtr : FnPtr → TcbFnPtr
    | { kind, generics } =>
      { kind := eraseFnId kind, generics := eraseGenericArgs generics }

  def eraseConstKind : ConstExprKind → TcbConstExprKind
    | .Bool b => .Bool b
    | .Integer v => .Integer v
    | .Char c => .Char c
    | .Float s => .Float s
    | .Str s => .Str s
    | .ByteStr bs => .ByteStr bs
    | .FnDef fp => .FnDef (eraseFnPtr fp)
    | .FnPtr fp => .FnPtr (eraseFnPtr fp)
    | .PtrNoProvenance addr => .PtrNoProvenance addr
    | .Var v => .Var v
    | .Global id g => .Global id (eraseGenericArgs g)
    | .SizeOf ty => .SizeOf (eraseTy ty)
    | .AlignOf ty => .AlignOf (eraseTy ty)
    | .OffsetOf tref v f => .OffsetOf (eraseTypeDeclRef tref) v f
    | .Discriminant tref v => .Discriminant (eraseTypeDeclRef tref) v
    | .RawMemory bs rels => .RawMemory bs rels
    | .RefGlobal gid g => .RefGlobal gid (eraseGenericArgs g)
    | .VTableRef tr => .VTableRef (eraseTraitRef tr)
    | .Adt vid fs => .Adt vid (eraseConstList fs)
    | .Repeat v c => .Repeat (eraseConst v) (eraseConst c)
    | .Call fp args => .Call (eraseFnPtr fp) (eraseConstList args)
    | .TraitConst tr cid => .TraitConst (eraseTraitRef tr) cid
    | .Cast inner => .Cast (eraseConst inner)
    | .TypeId ty => .TypeId (eraseTy ty)
    | .Opaque msg => .Opaque msg

  def eraseConst : ConstExpr → TcbConstExpr
    | { kind, ty } =>
      { kind := eraseConstKind kind, ty := eraseTy ty }
end

abbrev GenericArgs.erase := eraseGenericArgs
abbrev TypeDeclRef.erase := eraseTypeDeclRef
abbrev TraitDeclRef.erase := eraseTraitDeclRef
abbrev TraitImplRef.erase := eraseTraitImplRef
abbrev TypePattern.erase := erasePattern
abbrev Ty.erase := eraseTy
abbrev TraitRefKind.erase := eraseTraitRefKind
abbrev TraitRef.erase := eraseTraitRef
abbrev FnId.erase := eraseFnId
abbrev FnPtr.erase := eraseFnPtr
abbrev ConstExprKind.erase := eraseConstKind
abbrev ConstExpr.erase := eraseConst

mutual
  def InhabitedPred.erase : InhabitedPred → TcbInhabitedPred
    | .True => .True
    | .False => .False
    | .ConstIsZero c => .ConstIsZero c.erase
    | .GenericType ty => .GenericType ty.erase
    | .And ps => .And (eraseInhabitedList ps)
    | .Or ps => .Or (eraseInhabitedList ps)

  def eraseInhabitedList : List InhabitedPred → List TcbInhabitedPred
    | [] => []
    | p :: ps => p.erase :: eraseInhabitedList ps
end

def RawVariantLayout.erase (vl : RawVariantLayout) : TcbRawVariantLayout :=
  { fieldOffsets := vl.fieldOffsets
    inhabited := vl.inhabited.erase
    tagger := vl.tagger }

def RawLayout.erase (l : RawLayout) : TcbRawLayout :=
  { size := l.size
    align := l.align
    discriminator := l.discriminator
    inhabited := l.inhabited.erase
    variantLayouts := l.variantLayouts.map (Option.map RawVariantLayout.erase)
    unionChunks := l.unionChunks
    repr := l.repr }

def GenericParams.erase (gp : GenericParams) : TcbGenericParams :=
  { numRegions := gp.numRegions
    numTypes := gp.numTypes
    numConsts := gp.numConsts
    numTraitClauses := gp.numTraitClauses }

def FieldDecl.erase (fd : FieldDecl) : TcbFieldDecl :=
  { name := fd.name, ty := fd.ty.erase }

def VariantDecl.erase (vd : VariantDecl) : TcbVariantDecl :=
  { name := vd.name
    fields := vd.fields.map FieldDecl.erase
    discriminant := vd.discriminant }

def TypeDeclKind.erase : TypeDeclKind → TcbTypeDeclKind
  | .Struct fs => .Struct (fs.map FieldDecl.erase)
  | .Enum vs => .Enum (vs.map VariantDecl.erase)
  | .Union fs => .Union (fs.map FieldDecl.erase)
  | .Opaque => .Opaque
  | .Alias inner => .Alias inner.erase
  | .Error msg => .Error msg

def RawPtrMetadata.erase : RawPtrMetadata → TcbRawPtrMetadata
  | .None => .None
  | .Length => .Length
  | .VTable tid => .VTable tid
  | .InheritFrom ty => .InheritFrom ty.erase

def TypeDecl.erase (td : TypeDecl) : TcbTypeDecl :=
  { id := td.id
    itemMeta := td.itemMeta
    generics := td.generics.erase
    kind := td.kind.erase
    layouts := td.layouts.map fun (k, l) => (k, l.erase)
    monoLayouts := td.monoLayouts.map fun (g, ls) =>
      (g.erase, ls.map fun (k, l) => (k, l.erase))
    ptrMetadata := td.ptrMetadata.erase
    vtableTraitId := td.vtableTraitId
    markerTraits := td.markerTraits
    vtableFields := td.vtableFields
    isClosure := td.isClosure
    isCoroutine := td.isCoroutine
    traitClauseTraitIds := td.traitClauseTraitIds
    instantiatedGenerics? := td.instantiatedGenerics?.map GenericArgs.erase
    traitClauses := td.traitClauses.map TraitDeclRef.erase }

def TraitMethodSig.erase (ms : TraitMethodSig) : TcbTraitMethodSig :=
  { inputs := ms.inputs.map Ty.erase
    output := ms.output.erase
    abi := ms.abi
    isVariadic := ms.isVariadic
    rustcAlign? := ms.rustcAlign?
    numTypes := ms.numTypes
    numConsts := ms.numConsts
    numTraitClauses := ms.numTraitClauses }

def TraitDecl.erase (td : TraitDecl) : TcbTraitDecl :=
  { id := td.id
    itemMeta := td.itemMeta
    methods := td.methods
    vtableMethodSlots := td.vtableMethodSlots
    methodSigs := td.methodSigs.map (Option.map TraitMethodSig.erase)
    vtableMethodMap := td.vtableMethodMap
    superTraitSlots := td.superTraitSlots
    dropSlot? := td.dropSlot?
    impliedSelfClauses := td.impliedSelfClauses
    generics := td.generics.erase
    traitClauses := td.traitClauses.map TraitDeclRef.erase
    impliedClauses := td.impliedClauses.map TraitDeclRef.erase }

def TraitImpl.erase (ti : TraitImpl) : TcbTraitImpl :=
  { id := ti.id
    itemMeta := ti.itemMeta
    traitId := ti.traitId
    isBuiltin := ti.isBuiltin
    isNegative := ti.isNegative
    hasRegionOrTypeConstraint := ti.hasRegionOrTypeConstraint
    implTypeArgs := ti.implTypeArgs.map Ty.erase
    generics := ti.generics.erase
    traitClauses := ti.traitClauses.map TraitDeclRef.erase
    impliedTraitRefs := ti.impliedTraitRefs.map TraitRef.erase
    types := ti.types.map fun (aid, ty) => (aid, ty.erase)
    typeClauses := ti.typeClauses.map fun (aid, trs) => (aid, trs.map TraitRef.erase)
    consts := ti.consts.map fun (cid, gid, g) => (cid, gid, g.erase)
    methods := ti.methods.map fun (mid, fp) => (mid, fp.erase)
    vtableGlobalId := ti.vtableGlobalId
    implConstArgs := ti.implConstArgs.map ConstExpr.erase }

def VTableSuperTarget.erase : VTableSuperTarget → TcbVTableSuperTarget
  | .Global gid g => .Global gid g.erase
  | .TraitRef tr => .TraitRef tr.erase

def GlobalDecl.erase (gd : GlobalDecl) : TcbGlobalDecl :=
  { id := gd.id
    itemMeta := gd.itemMeta
    generics := gd.generics.erase
    ty := gd.ty.erase
    bytes := gd.bytes
    relocations := gd.relocations
    align := gd.align
    ptrMetadata := gd.ptrMetadata.map ConstExpr.erase
    isVTable := gd.isVTable
    isStatic := gd.isStatic
    isThreadLocal := gd.isThreadLocal
    vtableSelfTy := gd.vtableSelfTy.map Ty.erase
    vtableTraitDeclId := gd.vtableTraitDeclId
    vtableMethods := gd.vtableMethods.map fun (idx, fp) => (idx, fp.erase)
    vtableSuperTraits := gd.vtableSuperTraits.map fun (idx, tid, tgt) => (idx, tid, tgt.erase)
    initFun? := gd.initFun?
    initGenerics? := gd.initGenerics?.map GenericArgs.erase
    value? := gd.value?.map ConstExpr.erase
    isCtfeOrRawMem := gd.isCtfeOrRawMem }

def UnsizingMetadata.erase : UnsizingMetadata → TcbUnsizingMetadata
  | .Length len => .Length len.erase
  | .VTable tr vt => .VTable tr.erase vt.erase
  | .VTableUpcast path => .VTableUpcast path
  | .UnsizeClause tr => .UnsizeClause tr.erase
  | .CoerceUnsizedClause tr => .CoerceUnsizedClause tr.erase
  | .Unknown => .Unknown

def CastKind.erase : CastKind → TcbCastKind
  | .Scalar s => .Scalar s
  | .RawPtr t => .RawPtr t.erase
  | .FnPtr t => .FnPtr t.erase
  | .Unsize t m p => .Unsize t.erase m.erase p
  | .Transmute t => .Transmute t.erase
  | .Concretize t p => .Concretize t.erase p
  | .Other tag => .Other tag

def UnOp.erase : UnOp → TcbUnOp
  | .Not => .Not
  | .Neg mode => .Neg mode
  | .Cast kind => .Cast kind.erase
  | .PtrMetadata => .PtrMetadata
  | .VTableLookup tref key => .VTableLookup tref.erase key

def AggregateKind.erase : AggregateKind → TcbAggregateKind
  | .Adt ref v f => .Adt ref.erase v f
  | .Array elem len => .Array elem.erase len.erase
  | .RawPtr elem mutbl => .RawPtr elem.erase mutbl

mutual
  def eraseProjectionElem : ProjectionElem → TcbProjectionElem
    | .Deref => .Deref
    | .Field v f => .Field v f
    | .Index off fe => .Index (eraseOperand off) fe
    | .Subslice fromIdx toIdx fe => .Subslice (eraseOperand fromIdx) (eraseOperand toIdx) fe
    | .Offset bytes ib => .Offset (eraseOperand bytes) ib
    | .PtrMetadata => .PtrMetadata

  def erasePlaceKind : PlaceKind → TcbPlaceKind
    | .Local id => .Local id
    | .Global id g => .Global id g.erase
    | .Projection base elem => .Projection (erasePlace base) (eraseProjectionElem elem)

  def erasePlace : Place → TcbPlace
    | { kind, ty } =>
      { kind := erasePlaceKind kind, ty := eraseTy ty }

  def eraseOperand : Operand → TcbOperand
    | .Copy p => .Copy (erasePlace p)
    | .Move p => .Move (erasePlace p)
    | .Const c => .Const c.erase
end

abbrev ProjectionElem.erase := eraseProjectionElem
abbrev PlaceKind.erase := erasePlaceKind
abbrev Place.erase := erasePlace
abbrev Operand.erase := eraseOperand

def Rvalue.erase : Rvalue → TcbRvalue
  | .Use op withRetag => .Use op.erase withRetag
  | .Ref p kind => .Ref p.erase kind
  | .RawPtr p kind => .RawPtr p.erase kind
  | .BinaryOp op l r => .BinaryOp op l.erase r.erase
  | .UnaryOp op o => .UnaryOp op.erase o.erase
  | .NullaryOp op ty => .NullaryOp op ty.erase
  | .Discriminant p => .Discriminant p.erase
  | .Aggregate kind ops => .Aggregate kind.erase (ops.map Operand.erase)
  | .Len p ty size => .Len p.erase ty.erase (size.map ConstExpr.erase)
  | .Repeat v elemTy cnt => .Repeat v.erase elemTy.erase cnt.erase
  | .ShallowInitBox o ty => .ShallowInitBox o.erase ty.erase
  | .Unsupported tag => .Unsupported tag

def FnOperand.erase : FnOperand → TcbFnOperand
  | .Regular fp => .Regular fp.erase
  | .Move p => .Move p.erase
  | .Const c => .Const c.erase

def Call.erase (c : Call) : TcbCall :=
  { func := c.func.erase, args := c.args.map Operand.erase }

def AssertData.erase (a : AssertData) : TcbAssertData :=
  { cond := a.cond.erase, expected := a.expected, onFailureIsUb := a.onFailureIsUb }

def SwitchData.erase (s : SwitchData) : TcbSwitchData :=
  { scrutinee := s.scrutinee.erase
    branches := s.branches.map fun (c, bid) => (c.erase, bid)
    fallback := s.fallback }

mutual
  def eraseBlock : Block → TcbBlock
    | { statements } =>
      { statements := eraseStatementList statements }

  def eraseStatementList : List Statement → List TcbStatement
    | [] => []
    | s :: ss => eraseStatement s :: eraseStatementList ss

  def eraseBlockList : List Block → List TcbBlock
    | [] => []
    | b :: bs => eraseBlock b :: eraseBlockList bs

  def eraseStatement : Statement → TcbStatement
    | .Assign dest rval => .Assign dest.erase rval.erase
    | .SetDiscriminant dest v => .SetDiscriminant dest.erase v
    | .StorageLive loc => .StorageLive loc
    | .StorageDead loc => .StorageDead loc
    | .PlaceMention p => .PlaceMention p.erase
    | .Drop p fp kind onUnwind => .Drop p.erase fp.erase kind (eraseBlock onUnwind)
    | .Assert data onUnwind => .Assert data.erase (eraseBlock onUnwind)
    | .Call call dest onUnwind => .Call call.erase dest.erase (eraseBlock onUnwind)
    | .Panic call onUnwind => .Panic call.erase (eraseBlock onUnwind)
    | .Switch data branches => .Switch data.erase (eraseBlockList branches)
    | .Loop body => .Loop (eraseBlock body)
    | .Break d => .Break d
    | .Continue d => .Continue d
    | .UnwindTerminate fid => .UnwindTerminate fid
    | .UnwindResume => .UnwindResume
    | .Return => .Return
    | .UndefinedBehavior => .UndefinedBehavior
    | .Nop => .Nop
    | .Unsupported tag => .Unsupported tag
end

abbrev Block.erase := eraseBlock
abbrev Statement.erase := eraseStatement

def LocalDecl.erase (ld : LocalDecl) : TcbLocalDecl :=
  { index := ld.index, name := ld.name, ty := ld.ty.erase }

def StructuredBody.erase (sb : StructuredBody) : TcbStructuredBody :=
  { argCount := sb.argCount
    locals := sb.locals.map LocalDecl.erase
    body := sb.body.erase }

def FunSig.erase (fs : FunSig) : TcbFunSig :=
  { isUnsafe := fs.isUnsafe
    abi := fs.abi
    inputs := fs.inputs.map Ty.erase
    output := fs.output.erase
    isVariadic := fs.isVariadic }

def FunDecl.erase (fd : FunDecl) : TcbFunDecl :=
  { id := fd.id
    itemMeta := fd.itemMeta
    generics := fd.generics.erase
    traitClauseIds := fd.traitClauseIds
    signature := fd.signature.erase
    body := fd.body.map StructuredBody.erase
    intrinsicName := fd.intrinsicName
    intrinsicFallback? := fd.intrinsicFallback?.map fun (fid, g) => (fid, g.erase)
    isGlobalInitializer := fd.isGlobalInitializer
    isVTableShim := fd.isVTableShim
    isLinkedCustomExtern := fd.isLinkedCustomExtern
    traitImplId? := fd.traitImplId?
    traitDeclId? := fd.traitDeclId?
    intrinsicFallbackIsSpec := fd.intrinsicFallbackIsSpec
    isRustcStdInternalExtern := fd.isRustcStdInternalExtern
    isUnlinkedExtern := fd.isUnlinkedExtern }

def ConstPlaceRoot.erase : ConstPlaceRoot → TcbConstPlaceRoot
  | .global id g => .global id g.erase
  | .value v => .value v.erase
  | .fnPtr fp fnTy => .fnPtr fp.erase fnTy.erase

def ConstProjElem.erase : ConstProjElem → TcbConstProjElem
  | .field v f => .field v f
  | .index idx => .index idx
  | .subslice fromIdx toIdx fe => .subslice fromIdx toIdx fe
  | .offset cnt elemTy? ib => .offset cnt (elemTy?.map Ty.erase) ib

def SynthConstUnsize.erase (s : SynthConstUnsize) : TcbSynthConstUnsize :=
  { inner := s.inner.erase
    srcTy := s.srcTy.erase
    dstTy := s.dstTy.erase
    unsizeMeta := s.unsizeMeta.erase }

def SynthConstPtr.erase (s : SynthConstPtr) : TcbSynthConstPtr :=
  { isRawPtr := s.isRawPtr
    mutability := s.mutability
    root := s.root.erase
    rootTy := s.rootTy.erase
    projs := s.projs.map fun (pe, ty) => (pe.erase, ty.erase)
    unsizeMeta? := s.unsizeMeta?.map UnsizingMetadata.erase }

def Crate.erase (k : Crate) : TcbCrate :=
  { crateName := k.crateName
    charonVersion := k.charonVersion
    hasErrors := k.hasErrors
    runtimeChecks := k.runtimeChecks
    targets := k.targets
    typeDecls := ⟨k.typeDecls.toList.map (Option.map TypeDecl.erase)⟩
    funDecls := ⟨k.funDecls.toList.map (Option.map FunDecl.erase)⟩
    globalDecls := ⟨k.globalDecls.toList.map (Option.map GlobalDecl.erase)⟩
    traitDecls := ⟨k.traitDecls.toList.map (Option.map TraitDecl.erase)⟩
    traitImpls := ⟨k.traitImpls.toList.map (Option.map TraitImpl.erase)⟩
    customUnpinImpls := k.customUnpinImpls.map TraitImpl.erase
    customUnsafeUnpinImpls := k.customUnsafeUnpinImpls.map TraitImpl.erase
    customFreezeImpls := k.customFreezeImpls.map TraitImpl.erase
    hasEntryPointField := k.hasEntryPointField
    entryPoint? := k.entryPoint?
    hasDefaultSpecialization := k.hasDefaultSpecialization
    synthConstPtrs := ⟨k.synthConstPtrs.toList.map SynthConstPtr.erase⟩
    synthConstUnsizeCasts := ⟨k.synthConstUnsizeCasts.toList.map SynthConstUnsize.erase⟩ }

/-! ## Structural Equality & De Bruijn Shifting Helpers on `Reg` AST -/

mutual
  partial def beqGenericArgs (a b : GenericArgs) : Bool :=
    beqTyList a.types b.types &&
    beqConstList a.constGenerics b.constGenerics &&
    beqTraitRefList a.traitRefs b.traitRefs &&
    beqRegionList a.regions b.regions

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
    | .Ref p1 k1 r1, .Ref p2 k2 r2 => k1 == k2 && beqTy p1 p2 && beqRegion r1 r2
    | .RawPtr p1 k1, .RawPtr p2 k2 => k1 == k2 && beqTy p1 p2
    | .FnDef f1, .FnDef f2 => beqFnPtr f1 f2
    | .FnPtr a1 r1 v1 in1 out1 br1 ols1, .FnPtr a2 r2 v2 in2 out2 br2 ols2 =>
      a1 == a2 && v1 == v2 && br1 == br2 && beqOptTy r1 r2 && beqTyList in1 in2 &&
      beqOptTy out1 out2 && beqRegionPairList ols1 ols2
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

  partial def beqRegionPairList : List (Region × Region) → List (Region × Region) → Bool
    | [], [] => true
    | (a1, b1) :: xs, (a2, b2) :: ys =>
      beqRegion a1 a2 && beqRegion b1 b2 && beqRegionPairList xs ys
    | _, _ => false
end

instance : BEq Ty := ⟨beqTy⟩
instance : BEq ConstExpr := ⟨beqConst⟩
instance : BEq TraitRef := ⟨beqTraitRef⟩
instance : BEq GenericArgs := ⟨beqGenericArgs⟩
instance : BEq Region := ⟨beqRegion⟩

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

/-- Shift De Bruijn depths `> cutoff` down by 1 (preserving bound variables at `depth <= cutoff`). -/
def DbVar.unshiftAbove (cutoff : Nat) (v : DbVar) : DbVar :=
  if v.isFree || v.depth <= cutoff then v else { v with depth := v.depth - 1 }

mutual
  partial def unshiftRegion (r : Region) (unshiftReg : Bool := true) (regCutoff : Nat := 0)
      (unshiftType : Bool := true) : Region :=
    match r with
    | .Static => .Static
    | .Var v => .Var (if unshiftReg then DbVar.unshiftAbove regCutoff v else v)
    | .Body id => .Body id
    | .Lub ty => .Lub (unshiftTy ty unshiftReg regCutoff unshiftType)
    | .Llo ty => .Llo (unshiftTy ty unshiftReg regCutoff unshiftType)
    | .Intersection r1 r2 =>
      .Intersection (unshiftRegion r1 unshiftReg regCutoff unshiftType)
        (unshiftRegion r2 unshiftReg regCutoff unshiftType)
    | .Erased => .Erased

  partial def unshiftGenericArgs (g : GenericArgs) (unshiftReg : Bool := true) (regCutoff : Nat := 0)
      (unshiftType : Bool := true) : GenericArgs :=
    { types := g.types.map (unshiftTy · unshiftReg regCutoff unshiftType)
      constGenerics := g.constGenerics.map (unshiftConst · unshiftReg regCutoff unshiftType)
      traitRefs := g.traitRefs.map (unshiftTraitRef · unshiftReg regCutoff unshiftType)
      regions := g.regions.map (unshiftRegion · unshiftReg regCutoff unshiftType) }

  partial def unshiftTypeDeclRef (r : TypeDeclRef) (unshiftReg : Bool := true) (regCutoff : Nat := 0)
      (unshiftType : Bool := true) : TypeDeclRef :=
    { r with generics := unshiftGenericArgs r.generics unshiftReg regCutoff unshiftType }

  partial def unshiftPattern (p : TypePattern) (unshiftReg : Bool := true) (regCutoff : Nat := 0)
      (unshiftType : Bool := true) : TypePattern :=
    match p with
    | .NotNull => .NotNull
    | .Range lo hi =>
      .Range (lo.map (unshiftConst · unshiftReg regCutoff unshiftType))
        (hi.map (unshiftConst · unshiftReg regCutoff unshiftType))
    | .OrPattern ps => .OrPattern (ps.map (unshiftPattern · unshiftReg regCutoff unshiftType))
    | .Other t => .Other t

  partial def unshiftTy (t : Ty) (unshiftReg : Bool := true) (regCutoff : Nat := 0)
      (unshiftType : Bool := true) : Ty :=
    match t with
    | .Scalar s => .Scalar s
    | .Array e l => .Array (unshiftTy e unshiftReg regCutoff unshiftType) (unshiftConst l unshiftReg regCutoff unshiftType)
    | .Slice e => .Slice (unshiftTy e unshiftReg regCutoff unshiftType)
    | .Adt r => .Adt (unshiftTypeDeclRef r unshiftReg regCutoff unshiftType)
    | .Ref p k r => .Ref (unshiftTy p unshiftReg regCutoff unshiftType) k (unshiftRegion r unshiftReg regCutoff unshiftType)
    | .RawPtr p k => .RawPtr (unshiftTy p unshiftReg regCutoff unshiftType) k
    | .FnDef fp => .FnDef (unshiftFnPtr fp unshiftReg regCutoff unshiftType)
    | .FnPtr abi r v ins out? br ols =>
      let innerCutoff := if br > 0 then regCutoff + 1 else regCutoff
      .FnPtr abi (r.map (unshiftTy · unshiftReg innerCutoff unshiftType)) v
        (ins.map (unshiftTy · unshiftReg innerCutoff unshiftType))
        (out?.map (unshiftTy · unshiftReg innerCutoff unshiftType))
        br
        (ols.map fun (r1, r2) => (unshiftRegion r1 unshiftReg innerCutoff unshiftType, unshiftRegion r2 unshiftReg innerCutoff unshiftType))
    | .DynTrait tid assocs cs aargs =>
      .DynTrait tid
        (assocs.map fun (t, a, sp, y?) => (t, a, sp, y?.map (unshiftTy · unshiftReg regCutoff unshiftType))) cs
        (aargs.map fun p? => p?.map fun (ts, ks) =>
          (ts.map (unshiftTy · unshiftReg regCutoff unshiftType), ks.map (unshiftConst · unshiftReg regCutoff unshiftType)))
    | .Pattern b p => .Pattern (unshiftTy b unshiftReg regCutoff unshiftType) (unshiftPattern p unshiftReg regCutoff unshiftType)
    | .Never => .Never
    | .TypeVar v => .TypeVar (if unshiftType then v.unshift else v)
    | .TraitType tr aid g =>
      .TraitType (unshiftTraitRef tr unshiftReg regCutoff unshiftType) aid (unshiftGenericArgs g unshiftReg regCutoff unshiftType)
    | .PtrMetadata p => .PtrMetadata (unshiftTy p unshiftReg regCutoff unshiftType)
    | .Error m => .Error m

  partial def unshiftTraitRefKind (k : TraitRefKind) (unshiftReg : Bool := true) (regCutoff : Nat := 0)
      (unshiftType : Bool := true) : TraitRefKind :=
    match k with
    | .TraitImpl r => .TraitImpl { r with generics := unshiftGenericArgs r.generics unshiftReg regCutoff unshiftType }
    | .Clause v => .Clause (if unshiftType then v.unshift else v)
    | .ParentClause b cid => .ParentClause (unshiftTraitRef b unshiftReg regCutoff unshiftType) cid
    | .ItemClause b aid cid g =>
      .ItemClause (unshiftTraitRef b unshiftReg regCutoff unshiftType) aid cid (unshiftGenericArgs g unshiftReg regCutoff unshiftType)
    | .SelfId => .SelfId
    | .BuiltinOrAuto b ps ts c =>
      .BuiltinOrAuto b (ps.map (unshiftTraitRef · unshiftReg regCutoff unshiftType))
        (ts.map fun (aid, t) => (aid, unshiftTy t unshiftReg regCutoff unshiftType)) c
    | .Dyn => .Dyn
    | .Unknown m => .Unknown m

  partial def unshiftTraitRef (tr : TraitRef) (unshiftReg : Bool := true) (regCutoff : Nat := 0)
      (unshiftType : Bool := true) : TraitRef :=
    { tr with
      kind := unshiftTraitRefKind tr.kind unshiftReg regCutoff unshiftType
      traitGenerics := unshiftGenericArgs tr.traitGenerics unshiftReg regCutoff unshiftType }

  partial def unshiftFnId (id : FnId) (unshiftReg : Bool := true) (regCutoff : Nat := 0)
      (unshiftType : Bool := true) : FnId :=
    match id with
    | .Fun fid => .Fun fid
    | .Trait tr mid => .Trait (unshiftTraitRef tr unshiftReg regCutoff unshiftType) mid
    | .Builtin b => .Builtin b

  partial def unshiftFnPtr (fp : FnPtr) (unshiftReg : Bool := true) (regCutoff : Nat := 0)
      (unshiftType : Bool := true) : FnPtr :=
    { kind := unshiftFnId fp.kind unshiftReg regCutoff unshiftType
      generics := unshiftGenericArgs fp.generics unshiftReg regCutoff unshiftType }

  partial def unshiftConstKind (k : ConstExprKind) (unshiftReg : Bool := true) (regCutoff : Nat := 0)
      (unshiftType : Bool := true) : ConstExprKind :=
    match k with
    | .FnDef fp => .FnDef (unshiftFnPtr fp unshiftReg regCutoff unshiftType)
    | .FnPtr fp => .FnPtr (unshiftFnPtr fp unshiftReg regCutoff unshiftType)
    | .Var v => .Var (if unshiftType then v.unshift else v)
    | .Global id g => .Global id (unshiftGenericArgs g unshiftReg regCutoff unshiftType)
    | .SizeOf t => .SizeOf (unshiftTy t unshiftReg regCutoff unshiftType)
    | .AlignOf t => .AlignOf (unshiftTy t unshiftReg regCutoff unshiftType)
    | .OffsetOf r v f => .OffsetOf (unshiftTypeDeclRef r unshiftReg regCutoff unshiftType) v f
    | .Discriminant r v => .Discriminant (unshiftTypeDeclRef r unshiftReg regCutoff unshiftType) v
    | .RefGlobal id g => .RefGlobal id (unshiftGenericArgs g unshiftReg regCutoff unshiftType)
    | .VTableRef tr => .VTableRef (unshiftTraitRef tr unshiftReg regCutoff unshiftType)
    | .Adt vid fs => .Adt vid (fs.map (unshiftConst · unshiftReg regCutoff unshiftType))
    | .Repeat v c => .Repeat (unshiftConst v unshiftReg regCutoff unshiftType) (unshiftConst c unshiftReg regCutoff unshiftType)
    | .Call fp args => .Call (unshiftFnPtr fp unshiftReg regCutoff unshiftType) (args.map (unshiftConst · unshiftReg regCutoff unshiftType))
    | .TraitConst tr cid => .TraitConst (unshiftTraitRef tr unshiftReg regCutoff unshiftType) cid
    | .Cast c => .Cast (unshiftConst c unshiftReg regCutoff unshiftType)
    | .TypeId t => .TypeId (unshiftTy t unshiftReg regCutoff unshiftType)
    | other => other

  partial def unshiftConst (c : ConstExpr) (unshiftReg : Bool := true) (regCutoff : Nat := 0)
      (unshiftType : Bool := true) : ConstExpr :=
    { kind := unshiftConstKind c.kind unshiftReg regCutoff unshiftType
      ty := unshiftTy c.ty unshiftReg regCutoff unshiftType }
end

mutual
  partial def flattenBinderRegion (nTy nConst nClause : Nat) (r : Region)
      (nReg? : Option Nat := none) (regCutoff : Nat := 0) : Region :=
    match r with
    | .Static => .Static
    | .Var v =>
      match nReg? with
      | none => .Var v
      | some nOuter =>
        if nOuter == 0 then .Var (DbVar.unshiftAbove regCutoff v)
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
      match DbVar.closeErasedRegion cutoff v with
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

end MiniRust.LLBC.Reg
