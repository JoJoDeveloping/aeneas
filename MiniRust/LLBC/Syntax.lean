import MiniRustSpec
import MiniRust.Poly.Syntax

/-!
# Polymorphic Charon LLBC AST and Destructured CFG

Direct Lean 4 representation of Charon's polymorphic structured LLBC (`CrateData.translated`)
together with the destructured basic-block CFG (`CfgBody`) produced by `MiniRust.LLBC.Destructure`.

This representation is layout-independent: ADTs carry their `ReprOptions` alongside Charon's
optional target-specific `RawLayout` and `monomorphic_layouts`, so Lean can either:
1. Extract Charon's concrete `rustc`-chosen `LayoutOracle` (and check it with `HasRepr`), or
2. Monomorphize against any arbitrary `OracleValid` `LayoutOracle`.
-/

namespace MiniRust.LLBC

open MiniRust (IntType CallingConvention)
open MiniRust.Poly (ReprAlgorithm AlignmentModifier ReprOptions SafetyKind)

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

def IntegerTy.toMini (ptrSize : Nat) (it : IntegerTy) : IntType :=
  let signed : Specr.Signedness := match it with
    | .Signed _ => .Signed
    | .Unsigned _ => .Unsigned
  { signed, size := ⟨it.byteSize ptrSize⟩ }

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

def RefKind.toMini : RefKind → Specr.Mutability
  | .Mut => .Mutable
  | .Shared => .Immutable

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
  deriving Repr, BEq

structure MarkerTraits where
  isSized : Bool
  isSend : Bool
  isSync : Bool
  isFreeze : Bool
  isUnpin : Bool
  deriving Repr, BEq, DecidableEq

/-! ## Mutually Recursive Types, Constants, Trait Proofs, and Patterns -/

mutual
  structure GenericArgs where
    types : List Ty
    constGenerics : List ConstExpr
    traitRefs : List TraitRef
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
    | Ref (pointee : Ty) (kind : RefKind)
    | RawPtr (pointee : Ty) (kind : RefKind)
    | FnDef (fnPtr : FnPtr)
    | FnPtr (abi : String := "Rust")
    | DynTrait (vtableTraitId : Option TraitDeclId)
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
    | SelfId
    | BuiltinOrAuto (isNoopDestruct : Bool) (parentTraitRefs : List TraitRef)
        (assocTypes : List (AssocTypeId × Ty))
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
    | RawMemory (bytes : List (Option UInt8))
    | RefGlobal (globalId : GlobalDeclId) (generics : GenericArgs)
    | VTableRef (traitRef : TraitRef)
    | Adt (variantId : Option VariantId) (fields : List ConstExpr)
    | Repeat (value : ConstExpr) (count : ConstExpr)
    | Call (fn : FnPtr) (args : List ConstExpr)
    | TraitConst (traitRef : TraitRef) (constId : Nat)
    | Cast (inner : ConstExpr)
    | Opaque (msg : String)
    deriving Repr

  structure ConstExpr where
    kind : ConstExprKind
    ty : Ty
    deriving Repr
end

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

structure RawLayout where
  size : Option Nat
  align : Option Nat
  discriminator : Option RawDiscriminator
  inhabited : InhabitedPred
  variantLayouts : List (Option RawVariantLayout)
  unionChunks : Option (List (Nat × Nat))
  repr : ReprOptions
  deriving Repr

/-! ## Declarations -/

structure GenericParams where
  numRegions : Nat := 0
  numTypes : Nat := 0
  numConsts : Nat := 0
  numTraitClauses : Nat := 0
  deriving Repr, BEq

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
  deriving Repr

structure TraitMethodSig where
  inputs : List Ty
  output : Ty
  abi : String := "Rust"
  deriving Repr

structure TraitDecl where
  id : TraitDeclId
  itemMeta : ItemMeta
  methods : List String
  vtableMethodSlots : Option (List Nat) := none
  methodSigs : List (Option TraitMethodSig) := []
  vtableMethodMap : List (Nat × Nat) := []
  deriving Repr

structure TraitImpl where
  id : TraitImplId
  itemMeta : ItemMeta
  traitId : TraitDeclId
  implTypeArgs : List Ty
  generics : GenericParams
  impliedTraitRefs : List TraitRef := []
  types : List (AssocTypeId × Ty)
  typeClauses : List (AssocTypeId × List TraitRef) := []
  consts : List (Nat × GlobalDeclId × GenericArgs) := []
  methods : List (MethodId × FnPtr)
  vtableGlobalId : Option GlobalDeclId := none
  deriving Repr

structure GlobalReloc where
  offset : Nat
  globalId : GlobalDeclId
  targetOffset : Nat
  deriving Repr, BEq

structure GlobalDecl where
  id : GlobalDeclId
  itemMeta : ItemMeta
  generics : GenericParams := {}
  ty : Ty
  bytes : Option (List (Option UInt8)) := none
  relocations : List GlobalReloc := []
  align : Option Nat := none
  isVTable : Bool := false
  vtableSelfTy : Option Ty := none
  vtableTraitDeclId : Option TraitDeclId := none
  vtableMethods : List (Nat × FnPtr) := []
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
  | Use (op : Operand)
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
  deriving Repr

structure FunDecl where
  id : FunDeclId
  itemMeta : ItemMeta
  generics : GenericParams
  signature : FunSig
  body : Option StructuredBody := none
  intrinsicName : Option String := none
  deriving Repr

structure Crate where
  crateName : String
  targets : List TargetInfo
  typeDecls : Array (Option TypeDecl)
  funDecls : Array (Option FunDecl)
  globalDecls : Array (Option GlobalDecl)
  traitDecls : Array (Option TraitDecl)
  traitImpls : Array (Option TraitImpl)
  deriving Repr

/-! ## Destructured Polymorphic LLBC CFG (Output of `Destructure.lean`) -/

inductive CfgStmt where
  | Assign (dest : Place) (rval : Rvalue)
  | SetDiscriminant (dest : Place) (variant : VariantId)
  | StorageLive (loc : LocalId)
  | StorageDead (loc : LocalId)
  | PlaceMention (place : Place)
  | Unsupported (tag : String)
  deriving Repr

inductive CfgTerminator where
  | Goto (target : BbId)
  | Switch (scrutinee : Operand) (cases : List (ConstExpr × BbId)) (fallback : BbId)
  | Call (call : Call) (dest : Place) (next : BbId) (onUnwind : Option BbId)
  | Panic (call : Call) (onUnwind : Option BbId)
  | Drop (place : Place) (fnPtr : FnPtr) (kind : DropKind) (next : BbId) (onUnwind : Option BbId)
  | Assert (data : AssertData) (next : BbId) (onUnwind : Option BbId)
  | UnwindTerminate (funId : FunDeclId)
  | UnwindResume
  | Return
  | UndefinedBehavior
  deriving Repr

structure CfgBlock where
  stmts : List CfgStmt
  term : CfgTerminator
  isCleanup : Bool := false
  deriving Repr

structure CfgBody where
  argCount : Nat
  locals : List LocalDecl
  blocks : Array CfgBlock
  start : BbId := 0
  deriving Repr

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

  partial def beqTy : Ty → Ty → Bool
    | .Scalar a, .Scalar b => a == b
    | .Array e1 l1, .Array e2 l2 => beqTy e1 e2 && beqConst l1 l2
    | .Slice e1, .Slice e2 => beqTy e1 e2
    | .Adt r1, .Adt r2 => r1.id == r2.id && beqGenericArgs r1.generics r2.generics
    | .Ref p1 k1, .Ref p2 k2 => k1 == k2 && beqTy p1 p2
    | .RawPtr p1 k1, .RawPtr p2 k2 => k1 == k2 && beqTy p1 p2
    | .FnDef f1, .FnDef f2 => beqFnPtr f1 f2
    | .FnPtr a1, .FnPtr a2 => a1 == a2
    | .DynTrait a, .DynTrait b => a == b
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
    | .ItemClause b1 a1 c1, .ItemClause b2 a2 c2 => a1 == a2 && c1 == c2 && beqTraitRef b1 b2
    | .SelfId, .SelfId => true
    | .BuiltinOrAuto a ps1 ts1, .BuiltinOrAuto b ps2 ts2 =>
      a == b && beqTraitRefList ps1 ps2 && beqAssocTyList ts1 ts2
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
    | .RawMemory a, .RawMemory b => a == b
    | .RefGlobal id1 g1, .RefGlobal id2 g2 => id1 == id2 && beqGenericArgs g1 g2
    | .VTableRef t1, .VTableRef t2 => beqTraitRef t1 t2
    | .Adt v1 fs1, .Adt v2 fs2 => v1 == v2 && beqConstList fs1 fs2
    | .Repeat a1 c1, .Repeat a2 c2 => beqConst a1 a2 && beqConst c1 c2
    | .Call f1 a1, .Call f2 a2 => beqFnPtr f1 f2 && beqConstList a1 a2
    | .TraitConst tr1 cid1, .TraitConst tr2 cid2 => cid1 == cid2 && beqTraitRef tr1 tr2
    | .Cast c1, .Cast c2 => beqConst c1 c2
    | .Opaque a, .Opaque b => a == b
    | _, _ => false

  partial def beqConst (a b : ConstExpr) : Bool :=
    beqConstKind a.kind b.kind && beqTy a.ty b.ty
end

instance : BEq Ty := ⟨beqTy⟩
instance : BEq ConstExpr := ⟨beqConst⟩
instance : BEq TraitRef := ⟨beqTraitRef⟩
instance : BEq GenericArgs := ⟨beqGenericArgs⟩

/-- Shift De Bruijn depths `> 0` down by 1 (used when unwrapping a `RegionBinder` / `PolyTraitRef`). -/
def DbVar.unshift (v : DbVar) : DbVar :=
  if v.isFree then v else { v with depth := v.depth - 1 }

mutual
  partial def unshiftGenericArgs (g : GenericArgs) : GenericArgs :=
    { types := g.types.map unshiftTy
      constGenerics := g.constGenerics.map unshiftConst
      traitRefs := g.traitRefs.map unshiftTraitRef }

  partial def unshiftTypeDeclRef (r : TypeDeclRef) : TypeDeclRef :=
    { r with generics := unshiftGenericArgs r.generics }

  partial def unshiftPattern : TypePattern → TypePattern
    | .NotNull => .NotNull
    | .Range lo hi => .Range (lo.map unshiftConst) (hi.map unshiftConst)
    | .OrPattern ps => .OrPattern (ps.map unshiftPattern)
    | .Other t => .Other t

  partial def unshiftTy : Ty → Ty
    | .Scalar s => .Scalar s
    | .Array e l => .Array (unshiftTy e) (unshiftConst l)
    | .Slice e => .Slice (unshiftTy e)
    | .Adt r => .Adt (unshiftTypeDeclRef r)
    | .Ref p k => .Ref (unshiftTy p) k
    | .RawPtr p k => .RawPtr (unshiftTy p) k
    | .FnDef fp => .FnDef (unshiftFnPtr fp)
    | .FnPtr abi => .FnPtr abi
    | .DynTrait tid => .DynTrait tid
    | .Pattern b p => .Pattern (unshiftTy b) (unshiftPattern p)
    | .Never => .Never
    | .TypeVar v => .TypeVar v.unshift
    | .TraitType tr aid g => .TraitType (unshiftTraitRef tr) aid (unshiftGenericArgs g)
    | .PtrMetadata p => .PtrMetadata (unshiftTy p)
    | .Error m => .Error m

  partial def unshiftTraitRefKind : TraitRefKind → TraitRefKind
    | .TraitImpl r => .TraitImpl { r with generics := unshiftGenericArgs r.generics }
    | .Clause v => .Clause v.unshift
    | .ParentClause b cid => .ParentClause (unshiftTraitRef b) cid
    | .ItemClause b aid cid => .ItemClause (unshiftTraitRef b) aid cid
    | .SelfId => .SelfId
    | .BuiltinOrAuto b ps ts =>
      .BuiltinOrAuto b (ps.map unshiftTraitRef) (ts.map fun (aid, t) => (aid, unshiftTy t))
    | .Dyn => .Dyn
    | .Unknown m => .Unknown m

  partial def unshiftTraitRef (tr : TraitRef) : TraitRef :=
    { tr with
      kind := unshiftTraitRefKind tr.kind
      traitGenerics := unshiftGenericArgs tr.traitGenerics }

  partial def unshiftFnId : FnId → FnId
    | .Fun id => .Fun id
    | .Trait tr mid => .Trait (unshiftTraitRef tr) mid
    | .Builtin b => .Builtin b

  partial def unshiftFnPtr (fp : FnPtr) : FnPtr :=
    { kind := unshiftFnId fp.kind, generics := unshiftGenericArgs fp.generics }

  partial def unshiftConstKind : ConstExprKind → ConstExprKind
    | .FnDef fp => .FnDef (unshiftFnPtr fp)
    | .FnPtr fp => .FnPtr (unshiftFnPtr fp)
    | .Var v => .Var v.unshift
    | .Global id g => .Global id (unshiftGenericArgs g)
    | .SizeOf t => .SizeOf (unshiftTy t)
    | .AlignOf t => .AlignOf (unshiftTy t)
    | .OffsetOf r v f => .OffsetOf (unshiftTypeDeclRef r) v f
    | .Discriminant r v => .Discriminant (unshiftTypeDeclRef r) v
    | .RefGlobal id g => .RefGlobal id (unshiftGenericArgs g)
    | .VTableRef tr => .VTableRef (unshiftTraitRef tr)
    | .Adt vid fs => .Adt vid (fs.map unshiftConst)
    | .Repeat v c => .Repeat (unshiftConst v) (unshiftConst c)
    | .Call fp args => .Call (unshiftFnPtr fp) (args.map unshiftConst)
    | .TraitConst tr cid => .TraitConst (unshiftTraitRef tr) cid
    | .Cast c => .Cast (unshiftConst c)
    | other => other

  partial def unshiftConst (c : ConstExpr) : ConstExpr :=
    { kind := unshiftConstKind c.kind, ty := unshiftTy c.ty }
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
  partial def flattenBinderGenericArgs (nTy nConst nClause : Nat) (g : GenericArgs) : GenericArgs :=
    { types := g.types.map (flattenBinderTy nTy nConst nClause)
      constGenerics := g.constGenerics.map (flattenBinderConst nTy nConst nClause)
      traitRefs := g.traitRefs.map (flattenBinderTraitRef nTy nConst nClause) }

  partial def flattenBinderTypeDeclRef (nTy nConst nClause : Nat) (r : TypeDeclRef) : TypeDeclRef :=
    { r with generics := flattenBinderGenericArgs nTy nConst nClause r.generics }

  partial def flattenBinderPattern (nTy nConst nClause : Nat) : TypePattern → TypePattern
    | .NotNull => .NotNull
    | .Range lo hi =>
      .Range (lo.map (flattenBinderConst nTy nConst nClause))
        (hi.map (flattenBinderConst nTy nConst nClause))
    | .OrPattern ps => .OrPattern (ps.map (flattenBinderPattern nTy nConst nClause))
    | .Other t => .Other t

  partial def flattenBinderTy (nTy nConst nClause : Nat) : Ty → Ty
    | .Scalar s => .Scalar s
    | .Array e l =>
      .Array (flattenBinderTy nTy nConst nClause e) (flattenBinderConst nTy nConst nClause l)
    | .Slice e => .Slice (flattenBinderTy nTy nConst nClause e)
    | .Adt r => .Adt (flattenBinderTypeDeclRef nTy nConst nClause r)
    | .Ref p k => .Ref (flattenBinderTy nTy nConst nClause p) k
    | .RawPtr p k => .RawPtr (flattenBinderTy nTy nConst nClause p) k
    | .FnDef fp => .FnDef (flattenBinderFnPtr nTy nConst nClause fp)
    | .FnPtr abi => .FnPtr abi
    | .DynTrait tid => .DynTrait tid
    | .Pattern b p =>
      .Pattern (flattenBinderTy nTy nConst nClause b) (flattenBinderPattern nTy nConst nClause p)
    | .Never => .Never
    | .TypeVar v => .TypeVar (v.flattenBinder nTy)
    | .TraitType tr aid g =>
      .TraitType (flattenBinderTraitRef nTy nConst nClause tr) aid
        (flattenBinderGenericArgs nTy nConst nClause g)
    | .PtrMetadata p => .PtrMetadata (flattenBinderTy nTy nConst nClause p)
    | .Error m => .Error m

  partial def flattenBinderTraitRefKind (nTy nConst nClause : Nat) : TraitRefKind → TraitRefKind
    | .TraitImpl r =>
      .TraitImpl { r with generics := flattenBinderGenericArgs nTy nConst nClause r.generics }
    | .Clause v => .Clause (v.flattenBinder nClause)
    | .ParentClause b cid => .ParentClause (flattenBinderTraitRef nTy nConst nClause b) cid
    | .ItemClause b aid cid => .ItemClause (flattenBinderTraitRef nTy nConst nClause b) aid cid
    | .SelfId => .SelfId
    | .BuiltinOrAuto b ps ts =>
      .BuiltinOrAuto b (ps.map (flattenBinderTraitRef nTy nConst nClause))
        (ts.map fun (aid, t) => (aid, flattenBinderTy nTy nConst nClause t))
    | .Dyn => .Dyn
    | .Unknown m => .Unknown m

  partial def flattenBinderTraitRef (nTy nConst nClause : Nat) (tr : TraitRef) : TraitRef :=
    { tr with
      kind := flattenBinderTraitRefKind nTy nConst nClause tr.kind
      traitGenerics := flattenBinderGenericArgs nTy nConst nClause tr.traitGenerics }

  partial def flattenBinderFnId (nTy nConst nClause : Nat) : FnId → FnId
    | .Fun id => .Fun id
    | .Trait tr mid => .Trait (flattenBinderTraitRef nTy nConst nClause tr) mid
    | .Builtin b => .Builtin b

  partial def flattenBinderFnPtr (nTy nConst nClause : Nat) (fp : FnPtr) : FnPtr :=
    { kind := flattenBinderFnId nTy nConst nClause fp.kind
      generics := flattenBinderGenericArgs nTy nConst nClause fp.generics }

  partial def flattenBinderConstKind (nTy nConst nClause : Nat) : ConstExprKind → ConstExprKind
    | .FnDef fp => .FnDef (flattenBinderFnPtr nTy nConst nClause fp)
    | .FnPtr fp => .FnPtr (flattenBinderFnPtr nTy nConst nClause fp)
    | .Var v => .Var (v.flattenBinder nConst)
    | .Global id g => .Global id (flattenBinderGenericArgs nTy nConst nClause g)
    | .SizeOf t => .SizeOf (flattenBinderTy nTy nConst nClause t)
    | .AlignOf t => .AlignOf (flattenBinderTy nTy nConst nClause t)
    | .OffsetOf r v f => .OffsetOf (flattenBinderTypeDeclRef nTy nConst nClause r) v f
    | .Discriminant r v => .Discriminant (flattenBinderTypeDeclRef nTy nConst nClause r) v
    | .RefGlobal id g => .RefGlobal id (flattenBinderGenericArgs nTy nConst nClause g)
    | .VTableRef tr => .VTableRef (flattenBinderTraitRef nTy nConst nClause tr)
    | .Adt vid fs => .Adt vid (fs.map (flattenBinderConst nTy nConst nClause))
    | .Repeat v c => .Repeat (flattenBinderConst nTy nConst nClause v) (flattenBinderConst nTy nConst nClause c)
    | .Call fp args =>
      .Call (flattenBinderFnPtr nTy nConst nClause fp) (args.map (flattenBinderConst nTy nConst nClause))
    | .TraitConst tr cid => .TraitConst (flattenBinderTraitRef nTy nConst nClause tr) cid
    | .Cast c => .Cast (flattenBinderConst nTy nConst nClause c)
    | other => other

  partial def flattenBinderConst (nTy nConst nClause : Nat) (c : ConstExpr) : ConstExpr :=
    { kind := flattenBinderConstKind nTy nConst nClause c.kind
      ty := flattenBinderTy nTy nConst nClause c.ty }
end

end MiniRust.LLBC
