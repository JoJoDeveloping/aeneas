import MiniRustSpec

namespace MiniRust.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy
  UnsafeCellStrategy PointeeInfo PtrType PrimPattern Discriminator Variant
  Ty CallingConvention BbKind IntUnOp IntBinOp IntBinOpWithOverflow RelOp
  FnName GlobalName TraitName TraitMethodName LocalName BbName Offset)

abbrev PolyTyId := Nat
abbrev MonoTyId := Nat
abbrev TraitRefId := Nat

instance : Hashable PrimPattern where
  hash
    | .PatternedInt niches => mixHash 1 (hash niches)
    | .PatternedPtrNonNull => 2

inductive PolyConst where
  | Bool (b : Bool)
  | Int (value : Int) (intTy : IntType)
  | Var (depth : Nat) (id : Nat)
  | SizeOf (ty : PolyTyId)
  | AlignOf (ty : PolyTyId)
  | FnPtr (funId : Nat) (typeArgs : List PolyTyId) (constArgs : List PolyConst) (traitRefs : List TraitRefId)
  | TraitFnPtr (traitRef : TraitRefId) (methodId : Nat)
      (typeArgs : List PolyTyId) (constArgs : List PolyConst) (traitRefs : List TraitRefId)
      (selfTy? : Option PolyTyId := none)
  | PtrNoProvenance (addr : Int)
  | GlobalRef (declId : Nat) (typeArgs : List PolyTyId) (constArgs : List PolyConst)
  | VTablePtr (globalId : Nat) (traitId : Nat)
      (typeArgs : List PolyTyId) (constArgs : List PolyConst) (traitRefs : List TraitRefId)
  | TraitVTablePtr (traitRef : TraitRefId) (traitId : Nat)
  | TraitConst (traitRef : TraitRefId) (constId : Nat)
  | TypeId (ty : PolyTyId)
  | OffsetOf (adtTy : PolyTyId) (variantIdx? : Option Nat) (fieldIdx : Nat)
  | Unsupported (msg : String)
  deriving Repr, BEq

mutual
  private def hashPolyConst : PolyConst → UInt64
    | .Bool b => mixHash 1 (hash b)
    | .Int v t => mixHash 2 (mixHash (hash v) (hash t))
    | .Var d i => mixHash 3 (mixHash (hash d) (hash i))
    | .SizeOf t => mixHash 4 (hash t)
    | .AlignOf t => mixHash 5 (hash t)
    | .FnPtr fid ts cs trs =>
      mixHash 6 (mixHash (hash fid) (mixHash (hash ts) (mixHash (hashPolyConstList cs) (hash trs))))
    | .TraitFnPtr tr mid ts cs trs st? =>
      mixHash 7 (mixHash (hash tr) (mixHash (hash mid) (mixHash (hash ts) (mixHash (hashPolyConstList cs) (mixHash (hash trs) (hash st?))))))
    | .PtrNoProvenance a => mixHash 8 (hash a)
    | .GlobalRef did ts cs =>
      mixHash 9 (mixHash (hash did) (mixHash (hash ts) (hashPolyConstList cs)))
    | .VTablePtr gid tid ts cs trs =>
      mixHash 10 (mixHash (hash gid) (mixHash (hash tid) (mixHash (hash ts) (mixHash (hashPolyConstList cs) (hash trs)))))
    | .TraitVTablePtr tr tid => mixHash 11 (mixHash (hash tr) (hash tid))
    | .TraitConst tr cid => mixHash 14 (mixHash (hash tr) (hash cid))
    | .TypeId t => mixHash 15 (hash t)
    | .OffsetOf t v f => mixHash 16 (mixHash (hash t) (mixHash (hash v) (hash f)))
    | .Unsupported msg => mixHash 12 (hash msg)

  private def hashPolyConstList : List PolyConst → UInt64
    | [] => 13
    | c :: rest => mixHash (hashPolyConst c) (hashPolyConstList rest)
end

instance : Hashable PolyConst where
  hash := hashPolyConst

structure PolyFunRef where
  funId : Nat
  typeArgs : List PolyTyId
  constArgs : List PolyConst
  traitRefs : List TraitRefId
  deriving Repr, BEq, Hashable

structure PolyGlobalRef where
  declId : Nat
  typeArgs : List PolyTyId
  constArgs : List PolyConst
  traitRefs : List TraitRefId := []
  deriving Repr, BEq, Hashable

inductive PolyTyDef where
  | Int (intTy : IntType)
  | Bool
  | Char
  | RawByte
  | Ref (mutbl : Mutability) (pointee : PolyTyId)
  | Box (pointee : PolyTyId) (alloc : Option PolyTyId := none)
  | RawPtr (pointee : PolyTyId)
  | FnDef
  | FnPtr
  | Never
  | Array (elem : PolyTyId) (count : PolyConst)
  | Slice (elem : PolyTyId)
  | Adt (declId : Nat) (typeArgs : List PolyTyId) (constArgs : List PolyConst)
      (traitRefs : List TraitRefId := [])
  | DynTrait (traitId : Nat) (assocTypes : List (Nat × Nat × List Nat × Option PolyTyId) := [])
      (isFreeze : Bool := false) (isUnpin : Bool := false)
      (assocTraitArgs : List (Option (List PolyTyId × List PolyConst)) := [])
  | PtrMetadata (pointee : PolyTyId)
  | DynMetadata (pointee : PolyTyId)
  | VTablePtr (traitId : Nat)
  | Pattern (base : PolyTyId) (pat : Option PrimPattern := none)
  | TypeVar (depth : Nat) (id : Nat)
  | TraitType (traitRef : TraitRefId) (assocId : Nat) (typeArgs : List PolyTyId)
      (constArgs : List PolyConst := []) (traitRefs : List TraitRefId := [])
  | Unsupported (msg : String)
  deriving Repr, BEq, Hashable

inductive PolyTraitRefDef where
  | TraitImpl (implId : Nat) (traitId : Nat)
      (typeArgs : List PolyTyId) (constArgs : List PolyConst) (traitRefs : List TraitRefId)
  | Clause (depth : Nat) (clauseId : Nat) (traitId : Nat)
  | ParentClause (base : TraitRefId) (clauseId : Nat) (traitId : Nat)
      (typeArgs : List PolyTyId := []) (constArgs : List PolyConst := [])
  | SelfId (traitId : Nat)
  | BuiltinOrAuto (traitId : Nat) (isNoopDestruct : Bool)
      (parentTraitRefs : List TraitRefId := []) (assocTypes : List (Nat × PolyTyId) := [])
      (pointeeSelfTy? : Option PolyTyId := none)
      (isBuiltinCopyClone : Bool := false)
  | ItemClause (base : TraitRefId) (assocId : Nat) (clauseId : Nat) (traitId : Nat)
      (typeArgs : List PolyTyId := []) (constArgs : List PolyConst := []) (traitRefs : List TraitRefId := [])
      (traitTypeArgs : List PolyTyId := []) (traitConstArgs : List PolyConst := [])
  | Dyn (traitId : Nat) (typeArgs : List PolyTyId := []) (constArgs : List PolyConst := [])
  | Unsupported (msg : String)
  deriving Repr, BEq, Hashable

inductive PolyCallee where
  | Fun (funRef : PolyFunRef)
  | Trait (traitRef : TraitRefId) (methodId : Nat)
      (typeArgs : List PolyTyId) (constArgs : List PolyConst) (traitRefs : List TraitRefId)
      (selfTy? : Option PolyTyId := none)
  | TraitConstInit (traitRef : TraitRefId) (constId : Nat)
  | StaticInitAddr (globalId : Nat)
  deriving Repr, BEq

inductive PolyAdtKind where
  | Struct (fields : List PolyTyId)
  | Union (fields : List PolyTyId)
  | Enum (variants : List (String × Int × List PolyTyId))
  | Opaque
  | Alias (inner : PolyTyId)
  deriving Repr, BEq

inductive ReprAlgorithm where
  | Rust
  | C
  | Simd
  deriving Repr, BEq, DecidableEq

inductive AlignmentModifier where
  | Align (bytes : Nat)
  | Pack (bytes : Nat)
  deriving Repr, BEq, DecidableEq

structure ReprOptions where
  reprAlgo : ReprAlgorithm := .Rust
  alignModif : Option AlignmentModifier := none
  transparent : Bool := false
  explicitDiscrType : Option IntType := none
  deriving Repr, BEq, DecidableEq

inductive PolyPtrMetadata where
  | None
  | Length
  | VTable (traitId : Nat)
  | InheritFrom (ty : PolyTyId)
  deriving Repr, BEq

inductive PolyUnpinRule where
  | Structural
  | Always (unpin : Bool)
  | IfTypeVars (unpinVars : List Nat) (sizedVars : List Nat) (isNegative : Bool := false)
  | Unknown
  deriving Repr, BEq

structure PolyAdtDecl where
  id : Nat
  name : String
  numTypeVars : Nat
  numConstVars : Nat
  numTraitClauses : Nat
  isUnsafeCell : Bool
  isBox : Bool
  isGlobalAlloc : Bool := false
  isTuple : Bool := false
  isPhantomPinned : Bool := false
  isUnsafePinned : Bool := false
  isPhantomData : Bool := false
  isCoroutine : Bool := false
  unpinRule : PolyUnpinRule := .Structural
  unsafeUnpinRule : PolyUnpinRule := .Structural
  freezeRule : PolyUnpinRule := .Structural
  ptrMetadata : Option PolyPtrMetadata := none
  repr : ReprOptions := {}
  enumDiscrTy : Option IntType := none
  /-- `true` when this enum's `DiscriminantKind::Discriminant` is pointer-sized (`isize`/`usize`)
      rather than fixed-width (`i64`/`u64` on 64-bit, `i32`/`u32` on 32-bit, `R43-C1-1`). -/
  enumDiscrIsPtrSized : Bool := false
  /-- Per-type-parameter by-value usage flags precomputed from LLBC (`llbcAdtUsesTypeVarByValue`)
      so `LLBC/Oracle.lean`, `Poly/Monomorphize.lean`, and `Poly/LayoutCompute.lean` always agree
      identically (`R22-H2`). `none` falls back to `PolyTyDef` traversal. -/
  paramByVal? : Option (List Bool) := none
  /-- Per-trait-clause mask recording which positional trait clauses of this ADT are
      `core::marker::Destruct` clauses (`R37C-M2`). `none` falls back to rejecting
      `NoopDestruct`/`UnknownDestruct` on clauses projected via `.TraitType`/`.TraitConst`. -/
  destructClauseMask : Option (List Bool) := none
  vtableTraitId? : Option Nat := none
  kind : PolyAdtKind
  traitClauseSpecs : List (Nat × List PolyTyId × List PolyConst) := []
  deriving Repr, BEq

structure PolyTraitMethodSig where
  inputs : List PolyTyId
  output : PolyTyId
  abi : CallingConvention := .Rust
  deriving Repr, BEq

inductive PolyVTableSuperTarget where
  | Global (globalId : Nat) (typeArgs : List PolyTyId) (constArgs : List PolyConst) (traitRefs : List TraitRefId)
  | TraitRef (traitRef : TraitRefId)
  deriving Repr, BEq

structure PolyVTableSuperSlot where
  slotIdx : Nat
  superTraitId : Nat
  target : PolyVTableSuperTarget
  deriving Repr, BEq

structure PolyTraitDecl where
  id : Nat
  name : String
  methods : List String
  vtableMethodSlots : Option (List Nat) := none
  methodSigs : List (Option PolyTraitMethodSig) := []
  vtableMethodMap : List (Nat × Nat) := []
  superTraitSlots : List (Nat × Nat × Nat) := []
  dropSlot? : Option Nat := none
  selfDestructClauseIdx? : Option Nat := none
  impliedSelfClauseIds : Option (List Nat) := none
  impliedFreeze : Bool := false
  impliedUnpin : Bool := false
  isLocal : Bool := false
  langItem : Option String := none
  isSysrootCore : Bool := false
  deriving Repr, BEq

/-- Nominal tag identifying concrete 0-arg `TraitImpl` self types that match `Pointee::Metadata`
    (`()` or `usize`), recorded before `usize`/`u64` and `()`/unit-struct erasure (`R18-H4`). -/
inductive PointeeSelfKind where
  | unit
  | usize
  deriving Repr, BEq

/-- Nominal tag distinguishing pointer-sized (`isize`/`usize`) from fixed-width integer
    0-arg `TraitImpl`s before width erasure (`R43-C1-1`). -/
inductive DiscSelfKind where
  | isize
  | usize
  | fixed
  deriving Repr, BEq

structure PolyTraitImpl where
  id : Nat
  name : String
  traitId : Nat
  numTypeVars : Nat
  numConstVars : Nat
  numTraitClauses : Nat
  implTypeArgs : List PolyTyId
  /-- Per-`where`-clause target type arguments (`depth 0` bound to this impl's params, `R43-C3-1`). -/
  clauseTypeArgs : List (List PolyTyId) := []
  impliedTraitRefs : List TraitRefId := []
  types : List (Nat × PolyTyId) := []
  typeClauses : List (Nat × List TraitRefId) := []
  consts : List (Nat × PolyGlobalRef) := []
  methods : List (Nat × PolyFunRef)
  vtableGlobalId : Option Nat := none
  isNegative : Bool := false
  pointeeSelfKind? : Option PointeeSelfKind := none
  discSelfKind? : Option DiscSelfKind := none
  deriving Repr, BEq

structure PolyVTableDecl where
  id : Nat
  name : String
  traitId : Nat
  numTypeVars : Nat
  numConstVars : Nat
  numTraitClauses : Nat
  selfTy : PolyTyId
  methods : List (Nat × PolyFunRef)
  superSlots : List PolyVTableSuperSlot := []
  deriving Repr, BEq

structure PolyGlobalReloc where
  offset : Nat
  globalId : Nat
  targetOffset : Nat
  deriving Repr, BEq

structure PolyGlobalDecl where
  id : Nat
  name : String
  ty : PolyTyId
  bytes : Option (List (Option UInt8))
  relocations : List PolyGlobalReloc
  align : Align
  rustcTy : Option Ty := none
  bytesFromRustc : Bool := false
  isStatic : Bool := false
  isThreadLocal : Bool := false
  ptrMetadata? : Option PolyConst := none
  initFun? : Option Nat := none
  initTypeArgs : List PolyTyId := []
  initConstArgs : List PolyConst := []
  initTraitRefs : List TraitRefId := []
  isLocal : Bool := false
  isStdSizedTypeProp : Bool := false
  deriving Repr, BEq

inductive SafetyKind where
  | Safe
  | Unsafe
  | Unknown
  deriving Repr, BEq, DecidableEq

inductive PolyCastOp where
  | IntToInt (intTy : IntType)
  | Transmute (ty : PolyTyId)
  | RawPtrCast (srcPointee : PolyTyId) (destTy : PolyTyId)
  deriving Repr, BEq

inductive PolyUnOp where
  | Int (op : IntUnOp)
  | BoolNot
  | Cast (op : PolyCastOp)
  | GetThinPointer
  | GetMetadata
  | GetUserMetadata (destTy : PolyTyId)
  | VTableMethodLookup (methodId : Nat)
  | ComputeSize (ty : PolyTyId)
  | ComputeAlign (ty : PolyTyId)
  deriving Repr, BEq

inductive PolyBinOp where
  | Int (op : IntBinOp)
  | IntWithOverflow (op : IntBinOpWithOverflow)
  | BoolXor
  | BoolBitAnd
  | BoolBitOr
  | Rel (op : RelOp)
  | PtrOffset (inbounds : Bool)
  | PtrOffsetFrom (inbounds : Bool) (nonneg : Bool)
  | ConstructWidePointer (ptrTy : PolyTyId) (fromUserMeta : Bool := false)
  deriving Repr, BEq

mutual
  inductive PolyPlaceExpr where
    | Local (id : Nat)
    | Global (declId : Nat) (typeArgs : List PolyTyId) (constArgs : List PolyConst)
    | Deref (operand : PolyValueExpr) (ty : PolyTyId)
    | Field (root : PolyPlaceExpr) (field : Nat)
    | Index (root : PolyPlaceExpr) (index : PolyValueExpr)
    | Downcast (root : PolyPlaceExpr) (adtId : Nat) (variantIdx : Nat)
    deriving Repr

  inductive PolyValueExpr where
    | Constant (c : PolyConst) (ty : PolyTyId)
    | Tuple (elems : List PolyValueExpr) (ty : PolyTyId)
    | Repeat (val : PolyValueExpr) (count : PolyConst) (ty : PolyTyId)
    | Union (field : Nat) (expr : PolyValueExpr) (unionTy : PolyTyId)
    | Variant (adtId : Nat) (variantIdx : Nat) (data : PolyValueExpr) (enumTy : PolyTyId)
    | GetDiscriminant (place : PolyPlaceExpr) (placeTy? : Option PolyTyId := none)
    | Load (place : PolyPlaceExpr)
    | AddrOf (target : PolyPlaceExpr) (ptrTy : PolyTyId)
    | UnOp (op : PolyUnOp) (operand : PolyValueExpr)
    | BinOp (op : PolyBinOp) (left : PolyValueExpr) (right : PolyValueExpr)
    | SizeOf (ty : PolyTyId)
    | AlignOf (ty : PolyTyId)
    deriving Repr
end

inductive PolyStatement where
  | Assign (destination : PolyPlaceExpr) (source : PolyValueExpr)
  | PlaceMention (place : PolyPlaceExpr)
  | SetDiscriminant (destination : PolyPlaceExpr) (adtId : Nat) (variantIdx : Nat)
  | Validate (place : PolyPlaceExpr) (fnEntry : Bool)
  | Deinit (place : PolyPlaceExpr)
  | StorageLive (loc : Nat)
  | StorageDead (loc : Nat)
  deriving Repr

inductive PolyArgumentExpr where
  | ByValue (val : PolyValueExpr)
  | InPlace (place : PolyPlaceExpr)
  deriving Repr

inductive PolyIntrinsicOp where
  | Abort
  | Assume
  | Exit
  | PrintStdout
  | PrintStderr
  | Allocate
  | Deallocate
  | Spawn
  | Join
  | RawEq
  | AtomicStore
  | AtomicLoad
  | AtomicCompareExchange
  | AtomicFetchAndOp (op : IntBinOp)
  | PointerExposeProvenance
  | PointerWithExposedProvenance
  deriving Repr, BEq

def PolyIntrinsicOp.toMini : PolyIntrinsicOp → MiniRust.IntrinsicOp
  | .Abort => .Abort
  | .Assume => .Assume
  | .Exit => .Exit
  | .PrintStdout => .PrintStdout
  | .PrintStderr => .PrintStderr
  | .Allocate => .Allocate
  | .Deallocate => .Deallocate
  | .Spawn => .Spawn
  | .Join => .Join
  | .RawEq => .RawEq
  | .AtomicStore => .AtomicStore
  | .AtomicLoad => .AtomicLoad
  | .AtomicCompareExchange => .AtomicCompareExchange
  | .AtomicFetchAndOp op => .AtomicFetchAndOp op
  | .PointerExposeProvenance => .PointerExposeProvenance
  | .PointerWithExposedProvenance => .PointerWithExposedProvenance

inductive PolyTerminator where
  | Goto (target : Nat)
  | Switch (value : PolyValueExpr) (cases : List (Int × Nat)) (fallback : Nat)
  | Unreachable
  | Intrinsic (intrinsic : PolyIntrinsicOp) (arguments : List PolyValueExpr)
      (ret : PolyPlaceExpr) (nextBlock : Option Nat)
  | Call (callee : PolyCallee) (callingConvention : CallingConvention)
      (arguments : List PolyArgumentExpr) (ret : PolyPlaceExpr)
      (nextBlock : Option Nat) (unwindBlock : Option Nat)
  | CallIndirect (fnVal : PolyValueExpr) (callingConvention : CallingConvention)
      (arguments : List PolyArgumentExpr) (ret : PolyPlaceExpr)
      (nextBlock : Option Nat) (unwindBlock : Option Nat)
  /-- Precise drop terminator lowered at monomorphization time so polymorphic no-op drops
      (`!destructRefNeedsDrop?`) elide to `PlaceMention` + `Goto` without invoking `drop_glue`
      or staging packed-field loads/deinits (`OPEN-2`, `OPEN-3`, `OPEN-4`). -/
  | Drop (place : PolyPlaceExpr) (ty : PolyTyId) (callee : PolyCallee)
      (nextBlock : Nat) (unwindBlock : Option Nat)
      (packAlign? : Option Nat := none)
      (packedSub? : Option (PolyPlaceExpr × Nat × Nat) := none)
      (placeDeads : List Nat := [])
  | Return
  | StartUnwind (unwindPayload : PolyValueExpr) (unwindBlock : Nat)
  | StopUnwind (nextBlock : Nat)
  | ResumeUnwind
  deriving Repr

structure PolyBasicBlock where
  statements : List PolyStatement
  terminator : PolyTerminator
  kind : BbKind
  deriving Repr

inductive ConstInitKind where
  | None
  | StaticInit
  | ConstOrPromoted
  deriving Repr, BEq

structure PolyFunction where
  id : Nat
  name : String
  safety : SafetyKind
  numTypeVars : Nat
  numConstVars : Nat
  numTraitClauses : Nat
  locals : List (Nat × PolyTyId)
  args : List Nat
  ret : Nat
  callingConvention : CallingConvention
  implicitWrites : Bool
  blocks : List (Nat × PolyBasicBlock)
  start : Nat
  constInitKind : ConstInitKind := .None
  promotedLocals : List (Nat × PolyTyId) := []
  specialOp? : Option String := none
  targetFeatures : List String := []
  synthWarning? : Option String := none
  deriving Repr

/-- Structural tree tracking `pointeeOnly` placeholder positions through zero-length arrays,
    structs, tuples, unions, and enums (`R16-H1`). Self-collapses to `.plain` whenever no
    `pointeeOnly` leaf occurs anywhere inside. -/
inductive PointeeOnlyTree where
  | plain
  | pointeeOnly
  | array (elem : PointeeOnlyTree)
  | fields (fs : List PointeeOnlyTree)
  | variants (vs : List (Int × List PointeeOnlyTree))
  deriving Repr

mutual
  def PointeeOnlyTree.beq : PointeeOnlyTree → PointeeOnlyTree → Bool
    | .plain, .plain => true
    | .pointeeOnly, .pointeeOnly => true
    | .array a, .array b => PointeeOnlyTree.beq a b
    | .fields a, .fields b => PointeeOnlyTree.beqList a b
    | .variants a, .variants b => PointeeOnlyTree.beqVarList a b
    | _, _ => false

  def PointeeOnlyTree.beqList : List PointeeOnlyTree → List PointeeOnlyTree → Bool
    | [], [] => true
    | a :: as, b :: bs => PointeeOnlyTree.beq a b && PointeeOnlyTree.beqList as bs
    | _, _ => false

  def PointeeOnlyTree.beqVarList : List (Int × List PointeeOnlyTree) → List (Int × List PointeeOnlyTree) → Bool
    | [], [] => true
    | (d1, fs1) :: as, (d2, fs2) :: bs =>
      d1 == d2 && PointeeOnlyTree.beqList fs1 fs2 && PointeeOnlyTree.beqVarList as bs
    | _, _ => false
end

instance : BEq PointeeOnlyTree := ⟨PointeeOnlyTree.beq⟩
instance : Inhabited PointeeOnlyTree := ⟨.plain⟩

def PointeeOnlyTree.mkArray : PointeeOnlyTree → PointeeOnlyTree
  | .plain => .plain
  | t => .array t

def PointeeOnlyTree.mkFields (fs : List PointeeOnlyTree) : PointeeOnlyTree :=
  if fs.all (· == .plain) then .plain else .fields fs

def PointeeOnlyTree.mkVariants (vs : List (Int × List PointeeOnlyTree)) : PointeeOnlyTree :=
  if vs.all (fun (_, fs) => fs.all (· == .plain)) then .plain else .variants vs

/-- Structural tree recording `#[repr(C)]` enum `WrappingRange` overrides wherever an
    uninhabited variant makes `#[repr(C)]`'s `rustc` scalar `WrappingRange` differ from the
    inhabited-only `MiniRust.Ty` (`R16-H2`, `R16-H3`). Self-collapses to `.none` on all types
    containing no such `#[repr(C)]` enum (zero overhead on ordinary Rust types). -/
inductive ReprCNicheTree where
  | none
  | enumTag (tagOff : Int) (tagBytes : Int) (ivs : List (Int × Int))
  | array (elem : ReprCNicheTree)
  | fields (fs : List (Int × Int × ReprCNicheTree))
  | singlePayload (inner : ReprCNicheTree)
  | nicheEnum (tagOff : Int) (tagBytes : Int) (ivs : List (Int × Int))
  deriving Repr

mutual
  def ReprCNicheTree.beq : ReprCNicheTree → ReprCNicheTree → Bool
    | .none, .none => true
    | .enumTag o1 s1 i1, .enumTag o2 s2 i2 => o1 == o2 && s1 == s2 && i1 == i2
    | .array a, .array b => ReprCNicheTree.beq a b
    | .fields a, .fields b => ReprCNicheTree.beqFieldList a b
    | .singlePayload a, .singlePayload b => ReprCNicheTree.beq a b
    | .nicheEnum o1 s1 i1, .nicheEnum o2 s2 i2 => o1 == o2 && s1 == s2 && i1 == i2
    | _, _ => false

  def ReprCNicheTree.beqFieldList :
      List (Int × Int × ReprCNicheTree) → List (Int × Int × ReprCNicheTree) → Bool
    | [], [] => true
    | (o1, s1, t1) :: as, (o2, s2, t2) :: bs =>
      o1 == o2 && s1 == s2 && ReprCNicheTree.beq t1 t2 && ReprCNicheTree.beqFieldList as bs
    | _, _ => false
end

instance : BEq ReprCNicheTree := ⟨ReprCNicheTree.beq⟩
instance : Inhabited ReprCNicheTree := ⟨.none⟩

def ReprCNicheTree.mkArray : ReprCNicheTree → ReprCNicheTree
  | .none => .none
  | t => .array t

def ReprCNicheTree.mkFields (fs : List (Int × Int × ReprCNicheTree)) : ReprCNicheTree :=
  if fs.all (fun (_, _, t) => t == .none) then .none else .fields fs

def ReprCNicheTree.mkSinglePayload : ReprCNicheTree → ReprCNicheTree
  | .none => .none
  | t => .singlePayload t

def normNicheTrees (ts : List ReprCNicheTree) : List ReprCNicheTree :=
  if ts.all (· == .none) then [] else ts

/-- Pure byte-size helper for `MiniRust.Ty` parameterized only by pointer width in bytes
    (shared by `LLBC/Oracle.lean` and `Poly/Monomorphize.lean`). -/
def tySizeBytes? (ptrBytes : Int) : Ty → Option Int
  | .Int it => some it.size.bytes
  | .Bool => some 1
  | .Ptr pt => some (if pt.metaKind == .None then ptrBytes else 2 * ptrBytes)
  | .PatternedPrim inner _ => tySizeBytes? ptrBytes inner
  | .Tuple _ head none => some head.«end».bytes
  | .Array elem cnt => (tySizeBytes? ptrBytes elem).map (· * cnt)
  | .Union _ _ sz _ => some sz.bytes
  | .Enum _ _ _ sz _ => some sz.bytes
  | _ => none

def evalDiscZero (d : Discriminator) (fuel : Nat := 64) : Option Int :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match d with
    | .Known v => some v
    | .Invalid => none
    | .Branch _ _ fallback children =>
      match children.entries.find? (fun ((lo, hi), _) => lo ≤ 0 && 0 < hi) with
      | some (_, child) => evalDiscZero child fuel'
      | none => evalDiscZero fallback fuel'

/-- Fuel-distinguishing variant of `evalDiscZero`: returns `none` iff fuel is exhausted,
    `some none` on `.Invalid`, and `some (some d)` on `.Known d`. -/
def evalDiscZeroFuel? (d : Discriminator) (fuel : Nat := 64) : Option (Option Int) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match d with
    | .Known v => some (some v)
    | .Invalid => some none
    | .Branch _ _ fallback children =>
      match children.entries.find? (fun ((lo, hi), _) => lo ≤ 0 && 0 < hi) with
      | some (_, child) => evalDiscZeroFuel? child fuel'
      | none => evalDiscZeroFuel? fallback fuel'

/-- Normalize a signed half-open integer interval `[lo, hi)` into unsigned half-open
    intervals in `[0, modVal)`. -/
def normSignedRange (modVal lo hi : Int) : List (Int × Int) :=
  if hi ≤ lo then []
  else if hi - lo ≥ modVal then [(0, modVal)]
  else if lo ≥ 0 && hi ≤ modVal then [(lo, hi)]
  else if lo < 0 && hi ≤ 0 then [(lo + modVal, hi + modVal)]
  else if lo < 0 && hi > 0 then [(0, min hi modVal), (lo + modVal, modVal)]
  else [(lo, modVal), (0, min (hi - modVal) modVal)]

private def insertIntervalSorted (iv : Int × Int) : List (Int × Int) → List (Int × Int)
  | [] => [iv]
  | x :: xs =>
    if iv.1 < x.1 || (iv.1 == x.1 && iv.2 ≤ x.2) then iv :: x :: xs
    else x :: insertIntervalSorted iv xs

def mergeIntervals (ivs : List (Int × Int)) : List (Int × Int) :=
  let valid := ivs.filter fun (lo, hi) => lo < hi
  let sorted := valid.foldr insertIntervalSorted []
  let rev := sorted.foldl (fun acc (lo, hi) =>
    match acc with
    | (l1, h1) :: rest =>
      if lo ≤ h1 then (l1, max h1 hi) :: rest
      else (lo, hi) :: (l1, h1) :: rest
    | [] => [(lo, hi)]) []
  rev.reverse

def subtractInterval (ivs : List (Int × Int)) (cutLo cutHi : Int) : List (Int × Int) :=
  if cutHi ≤ cutLo then ivs
  else ivs.foldl (fun acc (lo, hi) =>
    if hi ≤ cutLo || cutHi ≤ lo then acc ++ [(lo, hi)]
    else
      let acc1 := if lo < cutLo then acc ++ [(lo, cutLo)] else acc
      if cutHi < hi then acc1 ++ [(cutHi, hi)] else acc1) []

/-- Non-recursive pattern-only inhabitedness step matching `MiniRust.Ty.isInhabited`
    on `.PatternedPrim inner pat` without invoking `WellFounded.fix`. -/
def patternedPrimStepInhabited (inner : Ty) (pat : PrimPattern) : Bool :=
  match inner, pat with
  | .Int int_ty, .PatternedInt niches =>
    let rem := niches.foldl (fun acc (lo, hi) => subtractInterval acc lo hi) [MiniRust.intTypeBounds int_ty]
    !(mergeIntervals rem).isEmpty
  | .Ptr _, .PatternedPtrNonNull => true
  | .PatternedPrim _ _, _ => true
  | _, _ => false

def tyLayoutInhabited (ty : Ty) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match ty with
    | .Int _ | .Bool | .Ptr _ | .Union _ _ _ _ => true
    | .PatternedPrim inner pat =>
      tyLayoutInhabited inner fuel' &&
      match inner, pat with
      | .Int int_ty, .PatternedInt niches =>
        let rem := niches.foldl (fun acc (lo, hi) => subtractInterval acc lo hi) [MiniRust.intTypeBounds int_ty]
        !(mergeIntervals rem).isEmpty
      | .Ptr _, .PatternedPtrNonNull => true
      | _, _ => true
    | .Array elem cnt => cnt == 0 || tyLayoutInhabited elem fuel'
    | .Tuple flds _ unsized =>
      unsized.isNone && flds.all fun (_, fty) => tyLayoutInhabited fty fuel'
    | .Enum variants _ _ _ _ =>
      variants.entries.any fun (_, v) => tyLayoutInhabited v.ty fuel'
    | .Slice _ | .TraitObject _ => false

/-- Fuel-checked companion to `tyLayoutInhabited`: returns `none` on fuel exhaustion
    instead of silently defaulting to `true`. -/
def tyLayoutInhabited? (ty : Ty) (fuel : Nat := 64) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match ty with
    | .Int _ | .Bool | .Ptr _ | .Union _ _ _ _ => some true
    | .PatternedPrim inner pat =>
      match tyLayoutInhabited? inner fuel' with
      | none => none
      | some false => some false
      | some true =>
        some (match inner, pat with
          | .Int int_ty, .PatternedInt niches =>
            let rem := niches.foldl (fun acc (lo, hi) => subtractInterval acc lo hi) [MiniRust.intTypeBounds int_ty]
            !(mergeIntervals rem).isEmpty
          | .Ptr _, .PatternedPtrNonNull => true
          | _, _ => true)
    | .Array elem cnt =>
      if cnt == 0 then some true else tyLayoutInhabited? elem fuel'
    | .Tuple flds _ unsized =>
      if unsized.isSome then some false
      else
        flds.foldl (fun acc (_, fty) =>
          match acc with
          | some false => some false
          | none =>
            match tyLayoutInhabited? fty fuel' with
            | some false => some false
            | _ => none
          | some true => tyLayoutInhabited? fty fuel') (some true)
    | .Enum variants _ _ _ _ =>
      variants.entries.foldl (fun acc (_, v) =>
        match acc with
        | some true => some true
        | none =>
          match tyLayoutInhabited? v.ty fuel' with
          | some true => some true
          | _ => none
        | some false => tyLayoutInhabited? v.ty fuel') (some false)
    | .Slice _ | .TraitObject _ => some false

/-- Compute `rustc`'s shortest covering `WrappingRange` (as 1 or 2 normalized unsigned
    half-open intervals in `[0, modVal)`) for a union of unsigned intervals `ivs`.
    Ties in gap length break in favor of the non-wrapping range `[firstLo, lastHi)`
    (`zeroGap ≥ bestInteriorGap`, matching `rustc_abi::WrappingRange`, `R14-H1`, `R15-M2`). -/
def wrappingRangeIntervals (modVal : Int) (ivs : List (Int × Int)) : List (Int × Int) :=
  let merged := mergeIntervals ivs
  match merged with
  | [] => []
  | first :: _ =>
    let last := merged.getLast!
    let zeroGap : Int := (modVal - last.2) + first.1
    let rec bestGap : List (Int × Int) → Int × Int × Int
      | a :: b :: rest =>
        let g := b.1 - a.2
        let (rg, rl, rr) := bestGap (b :: rest)
        if g > rg then (g, a.2, b.1) else (rg, rl, rr)
      | _ => (0, 0, 0)
    let (otherMax, gapL, gapR) := bestGap merged
    if zeroGap ≥ otherMax then
      [(first.1, last.2)]
    else
      mergeIntervals [(0, gapL), (gapR, modVal)]

def wrappingRangeIntervalsPermitsZero (tagIntTy : IntType) (ivs : List (Int × Int)) : Bool :=
  let bits := 8 * tagIntTy.size.bytes.toNat
  if bits == 0 || bits > 128 then true
  else
    let modVal : Int := (2 : Int) ^ bits
    (wrappingRangeIntervals modVal ivs).any fun (lo, hi) => lo == 0 && 0 < hi

def discTargetInhabited (variants : SpecMap Int Variant) (d : Discriminator)
    (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match d with
    | .Invalid => false
    | .Known disc =>
      match variants.get disc with
      | some v => tyLayoutInhabited v.ty fuel'
      | none => false
    | .Branch _ _ fb children =>
      discTargetInhabited variants fb fuel' ||
      children.entries.any fun (_, c) => discTargetInhabited variants c fuel'

/-- Fuel-checked companion to `discTargetInhabited`: returns `none` on fuel exhaustion
    instead of silently defaulting to `true`. -/
def discTargetInhabited? (variants : SpecMap Int Variant) (d : Discriminator)
    (fuel : Nat := 32) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match d with
    | .Invalid => some false
    | .Known disc =>
      match variants.get disc with
      | some v => tyLayoutInhabited? v.ty fuel'
      | none => some false
    | .Branch _ _ fb children =>
      let init := discTargetInhabited? variants fb fuel'
      children.entries.foldl (fun acc (_, c) =>
        match acc with
        | some true => some true
        | none =>
          match discTargetInhabited? variants c fuel' with
          | some true => some true
          | _ => none
        | some false => discTargetInhabited? variants c fuel') init

/-- Compute `rustc`'s `Scalar` `WrappingRange` (as normalized unsigned `[lo, hi)` intervals
    in `[0, 2^(8*size))`) for the scalar occupying byte range `[off, off + size)` inside `ty`,
    honoring any `ReprCNicheTree` overrides from `#[repr(C)]` / niche enums with uninhabited variants
    (`R15-M2`, `R16-H2`, `C2-3`). -/
def scalarRangeAtOffsetWithTree? (ptrBytes : Int) (ty : Ty) (tree : ReprCNicheTree)
    (off size : Int) (fuel : Nat := 64) : Option (List (Int × Int)) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if size ≤ 0 || size > 16 then none
    else
      let bits : Nat := (8 * size).toNat
      let modVal : Int := (2 : Int) ^ bits
      match tree with
      | .enumTag tOff tSz ivs | .nicheEnum tOff tSz ivs =>
        if tOff == off && tSz == size then some ivs
        else scalarRangeAtOffsetWithTree? ptrBytes ty .none off size fuel'
      | _ =>
        match ty with
        | .Int it =>
          if off == 0 && it.size.bytes == size then some [(0, modVal)] else none
        | .Bool =>
          if off == 0 && size == 1 then some [(0, 2)] else none
        | .Ptr pt =>
          if off == 0 && size == ptrBytes then
            match pt with
            | .Raw .None | .Raw .ElementCount | .Raw (.VTablePointer _) => some [(0, modVal)]
            | .Ref _ _ | .Box _ | .FnPtr | .VTablePtr _ => some [(1, modVal)]
          else if off == ptrBytes && size == ptrBytes then
            match pt with
            | .Raw (.VTablePointer _)
            | .Ref _ { layout := .TraitObject _, .. }
            | .Box { layout := .TraitObject _, .. } => some [(1, modVal)]
            | .Raw .ElementCount | .Ref _ _ | .Box _ => some [(0, modVal)]
            | _ => none
          else none
        | .PatternedPrim inner pat =>
          match scalarRangeAtOffsetWithTree? ptrBytes inner tree off size fuel' with
          | none => none
          | some baseIvs =>
            let after := match pat with
              | .PatternedPtrNonNull =>
                if off == 0 && size == ptrBytes then subtractInterval baseIvs 0 1 else baseIvs
              | .PatternedInt niches =>
                niches.foldl (fun acc (lo, hi) =>
                  (normSignedRange modVal lo hi).foldl (fun a (nlo, nhi) => subtractInterval a nlo nhi) acc) baseIvs
            some (wrappingRangeIntervals modVal after)
        | .Union _ _ sz _ =>
          if 0 ≤ off && off + size ≤ sz.bytes then some [(0, modVal)] else none
        | .Tuple flds _ none =>
          let fieldTrees? : Option (List (Int × Int × ReprCNicheTree)) := match tree with
            | .fields fs => if fs.length == flds.length then some fs else none
            | _ => none
          (flds.zipIdx).findSome? fun ((foff, fty), idx) =>
            match tySizeBytes? ptrBytes fty with
            | some fsz =>
              if foff.bytes ≤ off && off + size ≤ foff.bytes + fsz then
                let fTree := match fieldTrees? with
                  | some fs => (fs[idx]?).map (·.2.2) |>.getD .none
                  | none => .none
                scalarRangeAtOffsetWithTree? ptrBytes fty fTree (off - foff.bytes) size fuel'
              else none
            | none => none
        | .Array elem cnt =>
          match tySizeBytes? ptrBytes elem with
          | some esz =>
            if cnt > 0 && esz > 0 then
              let idx := off / esz
              let rem := off % esz
              if 0 ≤ off && idx < cnt && rem + size ≤ esz then
                let eTree := match tree with | .array et => et | _ => .none
                scalarRangeAtOffsetWithTree? ptrBytes elem eTree rem size fuel'
              else none
            else none
          | none => none
        | .Enum vmap _ disc _ _ =>
          let inhabVars? := vmap.entries.foldr (fun entry acc =>
            match acc, tyLayoutInhabited? entry.2.ty fuel' with
            | some rest, some true => some (entry :: rest)
            | some rest, some false => some rest
            | _, _ => none) (some [])
          match inhabVars? with
          | none => none
          | some inhabVars =>
            if inhabVars.isEmpty then
              match disc with
              | .Branch dOff dTy .Invalid _ =>
                if dOff.bytes == off && dTy.size.bytes == size then some [(0, 1)] else some []
              | _ => some []
            else if inhabVars.length == 1 && (disc matches .Known _) then
              match inhabVars with
              | [(_, v)] =>
                if v.tagger.entries.isEmpty then
                  let innerTree := match tree with | .singlePayload it => it | _ => .none
                  scalarRangeAtOffsetWithTree? ptrBytes v.ty innerTree off size fuel'
                else
                  match v.tagger.entries.find? fun (toff, (ity, _)) => toff.bytes == off && ity.size.bytes == size with
                  | some (_, (_, tv)) =>
                    let u := ((tv % modVal) + modVal) % modVal
                    some [(u, u + 1)]
                  | none => scalarRangeAtOffsetWithTree? ptrBytes v.ty .none off size fuel'
              | _ => none
            else
              match inhabVars, disc with
              | [(_, v)], _ =>
                if !v.tagger.entries.isEmpty then
                  match v.tagger.entries.find? fun (toff, (ity, _)) => toff.bytes == off && ity.size.bytes == size with
                  | some (_, (_, tv)) =>
                    let u := ((tv % modVal) + modVal) % modVal
                    some [(u, u + 1)]
                  | none => scalarRangeAtOffsetWithTree? ptrBytes v.ty .none off size fuel'
                else
                  match disc with
                  | .Branch dOff dTy fb children =>
                    if dOff.bytes == off && dTy.size.bytes == size then
                      let childIvs? := children.entries.foldlM (fun acc ((lo, hi), child) =>
                        match discTargetInhabited? vmap child fuel' with
                        | some true => some (acc ++ normSignedRange modVal lo hi)
                        | some false => some acc
                        | none => none) []
                      match childIvs? with
                      | none => none
                      | some childIvs =>
                        match fb with
                        | .Invalid => some (wrappingRangeIntervals modVal childIvs)
                        | .Known ud =>
                          match vmap.get ud with
                          | some uvar =>
                            match tyLayoutInhabited? uvar.ty fuel' with
                            | none => none
                            | some false => some (wrappingRangeIntervals modVal childIvs)
                            | some true =>
                              match scalarRangeAtOffsetWithTree? ptrBytes uvar.ty .none off size fuel' with
                              | some uIvs => some (wrappingRangeIntervals modVal (uIvs ++ childIvs))
                              | none => none
                          | none => some (wrappingRangeIntervals modVal childIvs)
                        | _ => none
                    else none
                  | _ => none
              | _, .Branch dOff dTy fb children =>
                if dOff.bytes == off && dTy.size.bytes == size then
                  let childIvs? := children.entries.foldlM (fun acc ((lo, hi), child) =>
                    match discTargetInhabited? vmap child fuel' with
                    | some true => some (acc ++ normSignedRange modVal lo hi)
                    | some false => some acc
                    | none => none) []
                  match childIvs? with
                  | none => none
                  | some childIvs =>
                    match fb with
                    | .Invalid => some (wrappingRangeIntervals modVal childIvs)
                    | .Known ud =>
                      match vmap.get ud with
                      | some uvar =>
                        match tyLayoutInhabited? uvar.ty fuel' with
                        | none => none
                        | some false => some (wrappingRangeIntervals modVal childIvs)
                        | some true =>
                          match scalarRangeAtOffsetWithTree? ptrBytes uvar.ty .none off size fuel' with
                          | some uIvs => some (wrappingRangeIntervals modVal (uIvs ++ childIvs))
                          | none => none
                      | none => some (wrappingRangeIntervals modVal childIvs)
                    | _ => none
                else none
              | _, _ => none
        | _ => none

/-- Compute the `ReprCNicheTree` for a `#[repr(C)]` enum from its `MiniRust.Ty` and ALL
    declared discriminants (including uninhabited variants). Collapses to `.none` when the
    declared-discriminant `WrappingRange` matches the inhabited-only `MiniRust.Ty` range. -/
def computeReprCEnumNicheTree (ptrBytes : Int) (monoTy : Ty)
    (declaredDiscs : List Int) (fallbackTagTy? : Option IntType) : ReprCNicheTree :=
  if !tyLayoutInhabited monoTy then .none
  else match monoTy with
  | .Enum vmap discTy disc _ _ =>
    let tagInfo? : Option (Int × IntType) := match disc with
      | .Branch tOff it _ _ => some (tOff.bytes, it)
      | _ =>
        let inhabVars := vmap.entries.filter fun (_, v) => tyLayoutInhabited v.ty
        match inhabVars with
        | [(_, v)] =>
          match v.tagger.entries with
          | (tOff, (it, _)) :: _ => some (tOff.bytes, it)
          | [] => (fallbackTagTy? <|> some discTy).map fun it => (0, it)
        | _ => (fallbackTagTy? <|> some discTy).map fun it => (0, it)
    match tagInfo? with
    | none => .none
    | some (tagOff, tagIntTy) =>
      let tagBytes := tagIntTy.size.bytes
      let bits := 8 * tagBytes.toNat
      if bits == 0 || bits > 128 then .none
      else
        let modVal : Int := (2 : Int) ^ bits
        let declIvs := declaredDiscs.map fun tv =>
          let u := ((tv % modVal) + modVal) % modVal
          (u, u + 1)
        let cIvs := wrappingRangeIntervals modVal declIvs
        let mIvs := scalarRangeAtOffsetWithTree? ptrBytes monoTy .none tagOff tagBytes
        if some cIvs == mIvs then .none
        else .enumTag tagOff tagBytes cIvs
  | _ => .none

/-- Compute the `ReprCNicheTree` for a multi-variant niche-encoded enum whose untagged variant's
    payload has `untaggedPayloadTree != .none`. Collapses to `.none` when the resulting
    `WrappingRange` at `tagOff` agrees with `MiniRust.Ty` alone. -/
def computeMultiNicheEnumTree (ptrBytes : Int) (monoTy : Ty)
    (untaggedPayloadTree : ReprCNicheTree) : ReprCNicheTree :=
  if untaggedPayloadTree == .none then .none
  else match monoTy with
  | .Enum vmap _ (.Branch tagOff tagIntTy (.Known untaggedDisc) children) _ _ =>
    let tagBytes := tagIntTy.size.bytes
    let bits := 8 * tagBytes.toNat
    if bits == 0 || bits > 128 then .none
    else
      match vmap.get untaggedDisc with
      | none => .none
      | some uvar =>
        if !tyLayoutInhabited uvar.ty then .none
        else
          let modVal : Int := (2 : Int) ^ bits
          let childIvs := children.entries.foldl (fun acc ((lo, hi), child) =>
            if discTargetInhabited vmap child then
              acc ++ normSignedRange modVal lo hi
            else acc) []
          match scalarRangeAtOffsetWithTree? ptrBytes uvar.ty untaggedPayloadTree tagOff.bytes tagBytes with
          | none => .none
          | some uWith =>
            let combWith := wrappingRangeIntervals modVal (uWith ++ childIvs)
            let combPlain? := (scalarRangeAtOffsetWithTree? ptrBytes uvar.ty .none tagOff.bytes tagBytes).map
              fun uPlain => wrappingRangeIntervals modVal (uPlain ++ childIvs)
            if some combWith == combPlain? then .none
            else .nicheEnum tagOff.bytes tagBytes combWith
  | _ => .none

/-- Model of `rustc`'s `check_validity_requirement(ValidityRequirement::Zero)` /
    `TyAndLayout::might_permit_raw_init(InitKind::Zero)` (`R13-H3`, `R14-H1`, `R15-M2`, `R16-H2`),
    using `ReprCNicheTree` for exact `#[repr(C)]` uninhabited-variant `WrappingRange` semantics
    across arbitrary struct/array/tuple/single-enum/nested-niche-enum compositions. -/
def tyMightPermitZeroInitWithTree (ptrBytes : Int) (ty : Ty) (tree : ReprCNicheTree)
    (fuel : Nat := 64) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match tyLayoutInhabited? ty fuel with
    | none => none
    | some false => some false
    | some true =>
      match tree with
      | .enumTag _ _ ivs | .nicheEnum _ _ ivs =>
        some (ivs.any fun (lo, hi) => lo == 0 && 0 < hi)
      | _ =>
        match ty with
        | .Int _ | .Bool | .Union _ _ _ _ => some true
        | .Ptr pt =>
          match pt with
          | .Raw .None | .Raw .ElementCount => some true
          | .Raw (.VTablePointer _) | .Ref _ _ | .Box _ | .FnPtr | .VTablePtr _ => some false
        | .PatternedPrim inner pat =>
          match tyMightPermitZeroInitWithTree ptrBytes inner tree fuel' with
          | some false => some false
          | none => none
          | some true =>
            match pat with
            | .PatternedPtrNonNull => some false
            | .PatternedInt niches => some (!(niches.any fun (lo, hi) => lo ≤ 0 && 0 < hi))
        | .Array _ _ => some true
        | .Tuple fields _ unsized =>
          if unsized.isSome then none
          else
            let fieldTrees? : Option (List (Int × Int × ReprCNicheTree)) := match tree with
              | .fields fs => if fs.length == fields.length then some fs else none
              | _ => none
            (fields.zipIdx).foldl (fun acc ((_, fty), idx) =>
              match acc with
              | some false => some false
              | none => none
              | some true =>
                let fTree := match fieldTrees? with
                  | some fs => (fs[idx]?).map (·.2.2) |>.getD .none
                  | none => .none
                tyMightPermitZeroInitWithTree ptrBytes fty fTree fuel') (some true)
        | .Enum variants _ disc _ _ =>
          let inhabVars? := variants.entries.foldr (fun entry acc =>
            match acc, tyLayoutInhabited? entry.2.ty fuel' with
            | some rest, some true => some (entry :: rest)
            | some rest, some false => some rest
            | _, _ => none) (some [])
          match inhabVars? with
          | none => none
          | some inhabVars =>
            if inhabVars.isEmpty then
              some false
            else if inhabVars.length == 1 && (disc matches .Known _) then
              match inhabVars with
              | [(_, v)] =>
                if v.tagger.entries.isEmpty then
                  let innerTree := match tree with | .singlePayload it => it | _ => .none
                  tyMightPermitZeroInitWithTree ptrBytes v.ty innerTree fuel'
                else
                  some (v.tagger.entries.all fun (_, (_, tv)) => tv == 0)
              | _ => some false
            else
              let evalBranch (tagOff : Offset) (tagIntTy : IntType) (fb : Discriminator)
                  (children : SpecMap (Int × Int) Discriminator) : Option Bool :=
                let explicitZeroInhab? : Option Bool :=
                  match children.entries.find? (fun ((lo, hi), _) => lo ≤ 0 && 0 < hi) with
                  | some (_, child) =>
                    match evalDiscZeroFuel? child fuel' with
                    | none => none
                    | some none => some false
                    | some (some d) =>
                      match variants.get d with
                      | some v => tyLayoutInhabited? v.ty fuel'
                      | none => some false
                  | none => some false
                match explicitZeroInhab? with
                | none => none
                | some true => some true
                | some false =>
                  let bits := 8 * tagIntTy.size.bytes.toNat
                  if bits == 0 || bits > 128 then some true
                  else
                    let modVal : Int := (2 : Int) ^ bits
                    let childIvs? := children.entries.foldlM (fun acc ((lo, hi), child) =>
                      match discTargetInhabited? variants child fuel' with
                      | some true => some (acc ++ normSignedRange modVal lo hi)
                      | some false => some acc
                      | none => none) []
                    match childIvs? with
                    | none => none
                    | some childIvs =>
                      match fb with
                      | .Invalid => some (wrappingRangeIntervalsPermitsZero tagIntTy childIvs)
                      | .Known untaggedDisc =>
                        match variants.get untaggedDisc with
                        | some uvar =>
                          match tyLayoutInhabited? uvar.ty fuel' with
                          | none => none
                          | some false => some (wrappingRangeIntervalsPermitsZero tagIntTy childIvs)
                          | some true =>
                            match scalarRangeAtOffsetWithTree? ptrBytes uvar.ty .none tagOff.bytes tagIntTy.size.bytes fuel' with
                            | some uIvs => some (wrappingRangeIntervalsPermitsZero tagIntTy (uIvs ++ childIvs))
                            | none => some true
                        | none => some (wrappingRangeIntervalsPermitsZero tagIntTy childIvs)
                      | _ => some true
              let evalZeroDisc : Option Bool :=
                match evalDiscZeroFuel? disc fuel' with
                | none => none
                | some none => some false
                | some (some d) =>
                  match variants.get d with
                  | some v => tyLayoutInhabited? v.ty fuel'
                  | none => some false
              match inhabVars, disc with
              | [(_, v)], _ =>
                if !v.tagger.entries.isEmpty then
                  some (v.tagger.entries.all fun (_, (_, tv)) => tv == 0)
                else
                  match disc with
                  | .Branch tagOff tagIntTy fb children => evalBranch tagOff tagIntTy fb children
                  | _ => evalZeroDisc
              | _, .Branch tagOff tagIntTy fb children => evalBranch tagOff tagIntTy fb children
              | _, _ => evalZeroDisc
        | .Slice _ | .TraitObject _ => none

/-- Statically certified `core::marker::Destruct` witness for an associated type binding
    `Trait::Assoc = ConcreteTy` inside a `dyn Trait<Assoc = ConcreteTy>` trait object. -/
inductive AssocDestructInfo where
  | noop
  | concreteImpl (implId : Nat)
  | unknown
  deriving Repr, Inhabited, BEq

/-- Nominal type key shared identically between `LLBC/Oracle.lean` and `Poly/Monomorphize.lean`
    to disambiguate diamond `dyn` generic supertraits (`Base<u8>` vs `Base<u64>`, `Base<Tag1>`
    vs `Base<Tag2>`, `R25-H3`). Erased/untracked constructs (`FnDef`, `FnPtr`, `RawPtr`,
    `DynTrait`, floats, unresolved projections) map to `.unknown`. -/
inductive NominalTyKey where
  | int (it : IntType)
  | bool
  | char
  | rawByte
  | never
  | ref (mutbl : Mutability) (pointee : NominalTyKey)
  | box (pointee : NominalTyKey) (alloc : Option NominalTyKey)
  | nonNull (pointee : NominalTyKey)
  | dynMetadata (pointee : NominalTyKey)
  | array (elem : NominalTyKey) (len : Int)
  | slice (elem : NominalTyKey)
  | pattern (base : NominalTyKey) (pat : Option PrimPattern)
  | ptrMetadata (pointee : NominalTyKey)
  | adt (declId : Nat) (tyArgs : List NominalTyKey) (constArgs : List Int)
  | unknown
  deriving Repr, Inhabited

mutual
  def NominalTyKey.beq : NominalTyKey → NominalTyKey → Bool
    | .int a, .int b => a == b
    | .bool, .bool => true
    | .char, .char => true
    | .rawByte, .rawByte => true
    | .never, .never => true
    | .ref m1 p1, .ref m2 p2 => m1 == m2 && NominalTyKey.beq p1 p2
    | .box p1 a1, .box p2 a2 => NominalTyKey.beq p1 p2 && NominalTyKey.beqOpt a1 a2
    | .nonNull p1, .nonNull p2 => NominalTyKey.beq p1 p2
    | .dynMetadata p1, .dynMetadata p2 => NominalTyKey.beq p1 p2
    | .array e1 l1, .array e2 l2 => l1 == l2 && NominalTyKey.beq e1 e2
    | .slice e1, .slice e2 => NominalTyKey.beq e1 e2
    | .pattern b1 p1, .pattern b2 p2 => p1 == p2 && NominalTyKey.beq b1 b2
    | .ptrMetadata p1, .ptrMetadata p2 => NominalTyKey.beq p1 p2
    | .adt d1 ts1 cs1, .adt d2 ts2 cs2 =>
      d1 == d2 && cs1 == cs2 && NominalTyKey.beqList ts1 ts2
    | .unknown, .unknown => true
    | _, _ => false

  def NominalTyKey.beqOpt : Option NominalTyKey → Option NominalTyKey → Bool
    | none, none => true
    | some a, some b => NominalTyKey.beq a b
    | _, _ => false

  def NominalTyKey.beqList : List NominalTyKey → List NominalTyKey → Bool
    | [], [] => true
    | a :: as, b :: bs => NominalTyKey.beq a b && NominalTyKey.beqList as bs
    | _, _ => false
end

instance : BEq NominalTyKey := ⟨NominalTyKey.beq⟩

mutual
  def NominalTyKey.isConcrete : NominalTyKey → Bool
    | .unknown => false
    | .int _ | .bool | .char | .rawByte | .never => true
    | .ref _ p | .nonNull p | .dynMetadata p | .array p _ | .slice p
    | .pattern p _ | .ptrMetadata p => p.isConcrete
    | .box p a? => p.isConcrete && match a? with | some a => a.isConcrete | none => true
    | .adt _ ts _ => NominalTyKey.allConcrete ts

  def NominalTyKey.allConcrete : List NominalTyKey → Bool
    | [] => true
    | t :: rest => t.isConcrete && NominalTyKey.allConcrete rest
end

abbrev DynTraitArgKey := List NominalTyKey × List Int

def normDynAssocArgKeys (xs : List (Option DynTraitArgKey)) : List (Option DynTraitArgKey) :=
  if xs.all Option.isNone then [] else xs

def normDynAssocValKeys (xs : List NominalTyKey) : List NominalTyKey :=
  if xs.all (· == .unknown) then [] else xs

def normDynAssocArgKeysList (xs : List (List (Option DynTraitArgKey))) :
    List (List (Option DynTraitArgKey)) :=
  if xs.all (fun ys => ys.all Option.isNone) then [] else xs

def normDynAssocValKeysList (xs : List (List NominalTyKey)) :
    List (List NominalTyKey) :=
  if xs.all (fun ys => ys.all (· == .unknown)) then [] else xs

private def dynAssocArgKeysMatch (a b : List (Option DynTraitArgKey)) : Bool :=
  normDynAssocArgKeys a == normDynAssocArgKeys b

private def dynAssocValKeysMatch (a b : List NominalTyKey) : Bool :=
  normDynAssocValKeys a == normDynAssocValKeys b

/-- Recursive associated-type binding value carried inside `ResolvedTy.dynAssocs` whenever
    `ty` is `.TraitObject _` (`R20-H2`, `R25-H3`). Enables arbitrarily nested
    `dyn Wrap<Inner = dyn Base<Val = T>>` without erasing inner `dyn` bindings or colliding
    `OracleEntry` / `MonoKey` keys. -/
inductive DynAssocVal where
  | val
      (ty : Ty)
      (pointee : PointeeInfo)
      (isPointeeOnly : Bool)
      (nicheTree : ReprCNicheTree)
      (poTree : PointeeOnlyTree)
      (dynAssocs : List (Nat × Nat × List Nat × Option DynAssocVal))
      (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
      (dynAssocArgKeys : List (Option DynTraitArgKey) := [])
      (dynAssocValKeys : List NominalTyKey := [])
      (nominalKey : NominalTyKey := .unknown)
      (rawUnpin? : Option Bool := none)
      (rawUnsafeUnpin? : Option Bool := none)
  deriving Repr

mutual
  def DynAssocVal.beq : DynAssocVal → DynAssocVal → Bool
    | .val t1 p1 po1 nt1 _ da1 _ ak1 vk1 nk1 ru1 ruu1, .val t2 p2 po2 nt2 _ da2 _ ak2 vk2 nk2 ru2 ruu2 =>
      t1 == t2 && p1 == p2 && po1 == po2 && nt1 == nt2 &&
      DynAssocVal.beqList da1 da2 && dynAssocArgKeysMatch ak1 ak2 &&
      dynAssocValKeysMatch vk1 vk2 && nk1 == nk2 &&
      ru1.getD p1.unpin == ru2.getD p2.unpin && ruu1.getD p1.unpin == ruu2.getD p2.unpin

  def DynAssocVal.beqOpt : Option DynAssocVal → Option DynAssocVal → Bool
    | none, none => true
    | some a, some b => DynAssocVal.beq a b
    | _, _ => false

  def DynAssocVal.beqList :
      List (Nat × Nat × List Nat × Option DynAssocVal) →
      List (Nat × Nat × List Nat × Option DynAssocVal) → Bool
    | [], [] => true
    | (a1, b1, sp1, v1) :: r1, (a2, b2, sp2, v2) :: r2 =>
      a1 == a2 && b1 == b2 && sp1 == sp2 && DynAssocVal.beqOpt v1 v2 && DynAssocVal.beqList r1 r2
    | _, _ => false
end

instance : BEq DynAssocVal := ⟨DynAssocVal.beq⟩

mutual
  def DynAssocVal.beqExact : DynAssocVal → DynAssocVal → Bool
    | .val t1 p1 po1 nt1 pt1 da1 dd1 ak1 vk1 nk1 ru1 ruu1, .val t2 p2 po2 nt2 pt2 da2 dd2 ak2 vk2 nk2 ru2 ruu2 =>
      t1 == t2 && p1 == p2 && po1 == po2 && nt1 == nt2 && pt1 == pt2 &&
      DynAssocVal.beqListExact da1 da2 && dd1 == dd2 &&
      dynAssocArgKeysMatch ak1 ak2 && dynAssocValKeysMatch vk1 vk2 && nk1 == nk2 &&
      ru1.getD p1.unpin == ru2.getD p2.unpin && ruu1.getD p1.unpin == ruu2.getD p2.unpin

  def DynAssocVal.beqOptExact : Option DynAssocVal → Option DynAssocVal → Bool
    | none, none => true
    | some a, some b => DynAssocVal.beqExact a b
    | _, _ => false

  def DynAssocVal.beqListExact :
      List (Nat × Nat × List Nat × Option DynAssocVal) →
      List (Nat × Nat × List Nat × Option DynAssocVal) → Bool
    | [], [] => true
    | (a1, b1, sp1, v1) :: r1, (a2, b2, sp2, v2) :: r2 =>
      a1 == a2 && b1 == b2 && sp1 == sp2 && DynAssocVal.beqOptExact v1 v2 && DynAssocVal.beqListExact r1 r2
    | _, _ => false
end

structure ResolvedTy where
  ty : Ty
  pointee : PointeeInfo
  isPointeeOnly : Bool := false
  /-- Structural `#[repr(C)]` uninhabited-variant `WrappingRange` tree (`R16-H2`, `R16-H3`).
      Included in both `BEq ResolvedTy` and `OracleEntry.typeArgNicheTrees` so `#[repr(C)]`
      and `#[repr(int)]` enums with identical `MiniRust.Ty` never collide in `LayoutOracle`,
      `MonoKey`, vtables, or const caches. -/
  nicheTree : ReprCNicheTree := .none
  /-- True ONLY for temporary Pass-1 cycle stubs inserted by `LayoutCompute.lean` (never for real
      `pointeeOnly` oracle entries, `R15-H1`). -/
  isCycleStub : Bool := false
  /-- Structural `pointeeOnly` placeholder tree through zero-length arrays/structs/unions/enums
      (`R16-H1`). Included in `ResolvedTy.beqExact` for monomorphization keys/caches. -/
  poTree : PointeeOnlyTree := .plain
  /-- Associated-type bindings of a `.TraitObject _` (`dyn Trait<Assoc = T>`, `R20-H2`), empty for
      all non-`dyn` types. Included in both `BEq ResolvedTy` and `ResolvedTy.beqExact`. -/
  dynAssocs : List (Nat × Nat × List Nat × Option DynAssocVal) := []
  /-- Statically certified `Destruct` witnesses for `.TraitObject _` associated types (`R20-H2`).
      Ignored in `BEq ResolvedTy` (matching `ResolvedTraitRef.Dyn`) and included in `beqExact`. -/
  dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo) := []
  /-- Non-Self trait generic argument keys parallel to `dynAssocs` for disambiguating diamond
      generic supertraits (`Base<u8>` vs `Base<u64>`, `R25-H3`). Empty means all `none`. -/
  dynAssocArgKeys : List (Option DynTraitArgKey) := []
  /-- Nominal type keys of the bound values parallel to `dynAssocs` (`R25-H3`). Empty means all `.unknown`. -/
  dynAssocValKeys : List NominalTyKey := []
  /-- Nominal type key of this resolved type for preserving type identity across `TypeVar`
      instantiations inside generic `dyn` supertrait args (`R25-H3`, `R26-H3`). Included in
      both `BEq ResolvedTy` and `ResolvedTy.beqExact`. -/
  nominalKey : NominalTyKey := .unknown
  /-- Raw `core::marker::Unpin` status when distinct from `pointee.unpin` (RFC 3467 `R28-H1`). -/
  rawUnpin? : Option Bool := none
  /-- Raw `core::marker::UnsafeUnpin` status when distinct from `pointee.unpin` (RFC 3467 `R28-H1`). -/
  rawUnsafeUnpin? : Option Bool := none
  deriving Repr

def ResolvedTy.isRawUnpin (r : ResolvedTy) : Bool :=
  r.rawUnpin?.getD r.pointee.unpin

def ResolvedTy.isRawUnsafeUnpin (r : ResolvedTy) : Bool :=
  r.rawUnsafeUnpin?.getD r.pointee.unpin

def ResolvedTy.rawMarkersOpt (r : ResolvedTy) : Option (Bool × Bool) :=
  let u := r.isRawUnpin
  let uu := r.isRawUnsafeUnpin
  if u == r.pointee.unpin && uu == r.pointee.unpin then none else some (u, uu)

def ResolvedTy.toDynAssocVal (r : ResolvedTy) : DynAssocVal :=
  .val r.ty r.pointee r.isPointeeOnly r.nicheTree r.poTree r.dynAssocs r.dynAssocDestructs
    r.dynAssocArgKeys r.dynAssocValKeys r.nominalKey r.rawUnpin? r.rawUnsafeUnpin?

def DynAssocVal.toResolvedTy : DynAssocVal → ResolvedTy
  | .val ty pointee isPointeeOnly nicheTree poTree dynAssocs dynAssocDestructs dynAssocArgKeys dynAssocValKeys nominalKey rawUnpin? rawUnsafeUnpin? =>
    { ty, pointee, isPointeeOnly, nicheTree, poTree, dynAssocs, dynAssocDestructs,
      dynAssocArgKeys, dynAssocValKeys, nominalKey, rawUnpin?, rawUnsafeUnpin? }

def normDynAssocs (xs : List (List (Nat × Nat × List Nat × Option DynAssocVal))) :
    List (List (Nat × Nat × List Nat × Option DynAssocVal)) :=
  if xs.all List.isEmpty then [] else xs

instance : BEq ResolvedTy where
  beq a b :=
    a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
    a.nicheTree == b.nicheTree && DynAssocVal.beqList a.dynAssocs b.dynAssocs &&
    dynAssocArgKeysMatch a.dynAssocArgKeys b.dynAssocArgKeys &&
    dynAssocValKeysMatch a.dynAssocValKeys b.dynAssocValKeys &&
    a.nominalKey == b.nominalKey &&
    a.isRawUnpin == b.isRawUnpin && a.isRawUnsafeUnpin == b.isRawUnsafeUnpin

def ResolvedTy.beqExact (a b : ResolvedTy) : Bool :=
  a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
  a.nicheTree == b.nicheTree && a.poTree == b.poTree &&
  DynAssocVal.beqListExact a.dynAssocs b.dynAssocs && a.dynAssocDestructs == b.dynAssocDestructs &&
  dynAssocArgKeysMatch a.dynAssocArgKeys b.dynAssocArgKeys &&
  dynAssocValKeysMatch a.dynAssocValKeys b.dynAssocValKeys &&
  a.nominalKey == b.nominalKey &&
  a.isRawUnpin == b.isRawUnpin && a.isRawUnsafeUnpin == b.isRawUnsafeUnpin

private def resolvedTyListBeqExactAux : List ResolvedTy → List ResolvedTy → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beqExact b && resolvedTyListBeqExactAux as bs
  | _, _ => false

private def assocListBeqExactAux : List (Nat × ResolvedTy) → List (Nat × ResolvedTy) → Bool
  | [], [] => true
  | (k1, v1) :: as, (k2, v2) :: bs => k1 == k2 && v1.beqExact v2 && assocListBeqExactAux as bs
  | _, _ => false

private def optResolvedTyBeqExact : Option ResolvedTy → Option ResolvedTy → Bool
  | none, none => true
  | some a, some b => a.beqExact b
  | _, _ => false

private def dynAssocListBeqExactAux :
    List (Nat × Nat × List Nat × Option ResolvedTy) → List (Nat × Nat × List Nat × Option ResolvedTy) → Bool
  | [], [] => true
  | (a1, b1, sp1, v1) :: as, (a2, b2, sp2, v2) :: bs =>
    a1 == a2 && b1 == b2 && sp1 == sp2 && optResolvedTyBeqExact v1 v2 && dynAssocListBeqExactAux as bs
  | _, _ => false

inductive ResolvedTraitRef where
  | Impl (implId : Nat) (tyArgs : List ResolvedTy) (constArgs : List Int)
      (traitArgs : List ResolvedTraitRef)
  | NoopDestruct
  /-- Concrete `core::marker::Destruct` clause projected out of an associated type of a `dyn Trait`
      whose drop glue cannot be statically certified (e.g., generic/opaque/boxed/unwitnessed ADT).
      Compatible with any `Destruct` witness in `LayoutOracle` fallback matching (`destructCompat`),
      and fails closed if ever dropped or queried by `needs_drop`. -/
  | UnknownDestruct
  /-- Non-marker, non-`Destruct` trait bound on a concrete associated type of a `dyn Trait`
      (`trait HasMagic { type Item: Magic; }` with `dyn HasMagic<Item = ConcreteTy>`, `R20-M1`).
      Charon's `DynPredicate` omits concrete `TraitImpl` witnesses for such bounds, so any method
      call, associated-type/const projection, or vtable lookup on it fails closed with an explicit
      `out-of-scope: dyn-assoc-trait-bound:` diagnostic. -/
  | UnsupportedDynAssocBound (traitId : Nat)
  | Builtin (traitId : Nat) (assocTypes : List (Nat × ResolvedTy) := []) (isCopyClone : Bool := false)
  | Dyn (traitId : Nat) (typeArgs : List ResolvedTy := []) (constArgs : List Int := [])
      (assocTypes : List (Nat × Nat × List Nat × Option ResolvedTy) := [])
      (assocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo) := [])
      (superPath : List Nat := [])
      (assocArgKeys : List (Option DynTraitArgKey) := [])
      (assocValKeys : List NominalTyKey := [])
      (nonSelfArgKey? : Option DynTraitArgKey := none)
  deriving Repr

/-- Look up `(traitId, assocId)` in a `dyn` binding list whose entries carry `Option α`
    (`none` = tombstone for a binding that failed parsing/lowering/resolution, `R19-H1`).
    1. If exact `(tid, aid, superPath)` entries exist, resolve strictly from them (a `none`
       tombstone or conflict fails closed immediately without falling back to a sibling supertrait).
    2. Otherwise (diamond inheritance fallback), require EVERY `(tid, aid)` sibling entry to be
       `some v` (if any sibling is `none`, fail closed) and all agree under `eq`. -/
def lookupDynAssoc? {α : Type} (eq : α → α → Bool) (entries : List (Nat × Nat × List Nat × Option α))
    (tid aid : Nat) (superPath : List Nat) : Option α :=
  let resolveGroup (grp : List (Nat × Nat × List Nat × Option α)) : Option α :=
    match grp with
    | [(_, _, _, v?)] => v?
    | (_, _, _, some v) :: rest =>
      if rest.all (fun p => match p.2.2.2 with | some w => eq w v | none => false) then some v else none
    | _ => none
  let exact := entries.filter (fun p => p.1 == tid && p.2.1 == aid && p.2.2.1 == superPath)
  if !exact.isEmpty then
    resolveGroup exact
  else
    resolveGroup (entries.filter (fun p => p.1 == tid && p.2.1 == aid))

/-- Disambiguated `dyn` associated-type lookup shared by `LLBC/Oracle.lean` and
    `Poly/Monomorphize.lean` (`R19-H1`, `R25-H3`):
    1. Exact `(tid, aid, superPath)` entries take precedence (tombstones/conflicts fail closed).
    2. If `queryArgs? = some qk` and NO `(tid, aid)` entry has an unknown (`none`) arg key,
       match strictly by `entryArgKey == some qk` (never falling back to unrelated `Base<P2>`).
    3. Otherwise (unknown query args or unknown sibling arg key), require EVERY `(tid, aid)`
       entry to be `some v` with concrete agreeing `NominalTyKey` AND `eq`. -/
def lookupDynAssocWithArgsKey? {α : Type} (eq : α → α → Bool)
    (entries : List (Nat × Nat × List Nat × Option α))
    (argKeys : List (Option DynTraitArgKey))
    (valKeys : List NominalTyKey)
    (tid aid : Nat) (superPath : List Nat) (queryArgs? : Option DynTraitArgKey) :
    Option (α × NominalTyKey) :=
  let indexed := entries.zipIdx
  let getArgKey (i : Nat) : Option DynTraitArgKey := argKeys.getD i none
  let getValKey (i : Nat) : NominalTyKey := valKeys.getD i .unknown
  let resolveGroup (requireConcreteNominal : Bool)
      (grp : List ((Nat × Nat × List Nat × Option α) × Nat)) : Option (α × NominalTyKey) :=
    match grp with
    | [((_, _, _, some v), i0)] => some (v, getValKey i0)
    | ((_, _, _, some v), i0) :: rest =>
      let k0 := getValKey i0
      let nomOk (i : Nat) : Bool :=
        !requireConcreteNominal || (k0.isConcrete && getValKey i == k0)
      if rest.all (fun ((_, _, _, w?), i) =>
        match w? with | some w => eq w v && nomOk i | none => false) then
        some (v, k0)
      else none
    | _ => none
  let exact := indexed.filter fun ((t, a, sp, _), _) => t == tid && a == aid && sp == superPath
  if !exact.isEmpty then
    resolveGroup false exact
  else
    let sameTrait := indexed.filter fun ((t, a, _, _), _) => t == tid && a == aid
    match queryArgs? with
    | some qk =>
      if !sameTrait.any (fun (_, i) => (getArgKey i).isNone) then
        let argMatched := sameTrait.filter fun (_, i) => getArgKey i == some qk
        resolveGroup true argMatched
      else
        resolveGroup true sameTrait
    | none =>
      resolveGroup true sameTrait

def lookupDynAssocWithArgs? {α : Type} (eq : α → α → Bool)
    (entries : List (Nat × Nat × List Nat × Option α))
    (argKeys : List (Option DynTraitArgKey))
    (valKeys : List NominalTyKey)
    (tid aid : Nat) (superPath : List Nat) (queryArgs? : Option DynTraitArgKey) : Option α :=
  (lookupDynAssocWithArgsKey? eq entries argKeys valKeys tid aid superPath queryArgs?).map Prod.fst

/-- Look up `(traitId, assocId)` in a `dyn` `AssocDestructInfo` list, treating `.unknown` as a
    tombstone (`none`) so an uncertified sibling supertrait binding never silently falls back to
    another sibling's `.noop` or `.concreteImpl` (`R19-H1`). -/
def lookupDynAssocDestruct? (entries : List (Nat × Nat × List Nat × AssocDestructInfo))
    (tid aid : Nat) (superPath : List Nat) : Option AssocDestructInfo :=
  lookupDynAssoc? (· == ·)
    (entries.map fun (a, b, sp, info) => (a, b, sp, match info with | .unknown => none | _ => some info))
    tid aid superPath

def lookupDynAssocDestructWithArgs? (entries : List (Nat × Nat × List Nat × AssocDestructInfo))
    (argKeys : List (Option DynTraitArgKey))
    (valKeys : List NominalTyKey)
    (tid aid : Nat) (superPath : List Nat) (queryArgs? : Option DynTraitArgKey) :
    Option AssocDestructInfo :=
  lookupDynAssocWithArgs? (· == ·)
    (entries.map fun (a, b, sp, info) => (a, b, sp, match info with | .unknown => none | _ => some info))
    argKeys valKeys tid aid superPath queryArgs?

def AssocDestructInfo.toResolvedTraitRef : AssocDestructInfo → ResolvedTraitRef
  | .noop => .NoopDestruct
  | .concreteImpl id => .Impl id [] [] []
  | .unknown => .UnknownDestruct

mutual
  /-- Structural (kernel-transparent) equality on `ResolvedTraitRef`. -/
  def ResolvedTraitRef.beq : ResolvedTraitRef → ResolvedTraitRef → Bool
    | .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2 =>
      id1 == id2 && ts1 == ts2 && cs1 == cs2 && ResolvedTraitRef.beqList trs1 trs2
    | .NoopDestruct, .NoopDestruct => true
    | .UnknownDestruct, .UnknownDestruct => true
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2 => t1 == t2
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2 =>
      tid1 == tid2 && as1 == as2 && cc1 == cc2
    | .Dyn tid1 ts1 cs1 as1 _ sp1 ak1 vk1 nsk1, .Dyn tid2 ts2 cs2 as2 _ sp2 ak2 vk2 nsk2 =>
      tid1 == tid2 && ts1 == ts2 && cs1 == cs2 && as1 == as2 && sp1 == sp2 &&
      dynAssocArgKeysMatch ak1 ak2 && dynAssocValKeysMatch vk1 vk2 && nsk1 == nsk2
    | _, _ => false

  def ResolvedTraitRef.beqList : List ResolvedTraitRef → List ResolvedTraitRef → Bool
    | [], [] => true
    | a :: as, b :: bs => ResolvedTraitRef.beq a b && ResolvedTraitRef.beqList as bs
    | _, _ => false
end

mutual
  /-- Exact equality on `ResolvedTraitRef` including `ResolvedTy.nicheTree`, `poTree`,
      `Dyn.assocDestructs`, `Dyn.superPath`, and `Dyn.assocArgKeys`/`assocValKeys`
      (`R15-H2`, `R16-H1`, `R16-H3`, `R18-H1`, `R18-H3`, `R25-H3`),
      used for monomorphization keys, vtable caches, drop shims, and const-init caches. -/
  def ResolvedTraitRef.beqExact : ResolvedTraitRef → ResolvedTraitRef → Bool
    | .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2 =>
      id1 == id2 && resolvedTyListBeqExactAux ts1 ts2 && cs1 == cs2 && ResolvedTraitRef.beqListExact trs1 trs2
    | .NoopDestruct, .NoopDestruct => true
    | .UnknownDestruct, .UnknownDestruct => true
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2 => t1 == t2
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2 =>
      tid1 == tid2 && assocListBeqExactAux as1 as2 && cc1 == cc2
    | .Dyn tid1 ts1 cs1 as1 ad1 sp1 ak1 vk1 nsk1, .Dyn tid2 ts2 cs2 as2 ad2 sp2 ak2 vk2 nsk2 =>
      tid1 == tid2 && resolvedTyListBeqExactAux ts1 ts2 && cs1 == cs2 &&
      dynAssocListBeqExactAux as1 as2 && ad1 == ad2 && sp1 == sp2 &&
      dynAssocArgKeysMatch ak1 ak2 && dynAssocValKeysMatch vk1 vk2 && nsk1 == nsk2
    | _, _ => false

  def ResolvedTraitRef.beqListExact : List ResolvedTraitRef → List ResolvedTraitRef → Bool
    | [], [] => true
    | a :: as, b :: bs => ResolvedTraitRef.beqExact a b && ResolvedTraitRef.beqListExact as bs
    | _, _ => false
end

mutual
  def ResolvedTraitRef.sameWitnessSkeleton : ResolvedTraitRef → ResolvedTraitRef → Bool
    | .Impl id1 _ _ trs1, .Impl id2 _ _ trs2 =>
      id1 == id2 && ResolvedTraitRef.sameWitnessSkeletonList trs1 trs2
    | .Builtin tid1 _ _, .Builtin tid2 _ _ => tid1 == tid2
    | .Dyn tid1 _ _ _ _ _ _ _ _, .Dyn tid2 _ _ _ _ _ _ _ _ => tid1 == tid2
    | .NoopDestruct, .NoopDestruct => true
    | .UnknownDestruct, .UnknownDestruct => true
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2 => t1 == t2
    | _, _ => false

  def ResolvedTraitRef.sameWitnessSkeletonList : List ResolvedTraitRef → List ResolvedTraitRef → Bool
    | [], [] => true
    | a :: as, b :: bs => a.sameWitnessSkeleton b && ResolvedTraitRef.sameWitnessSkeletonList as bs
    | _, _ => false
end

instance : BEq ResolvedTraitRef := ⟨ResolvedTraitRef.beq⟩

/-- Recursive witness tree preserving `BuiltinOrAuto.parentTraitRefs` across `TraitImpl`
    arguments, `.Clause`, `.ParentClause`, `.ItemClause`, and `OracleEntry` boundaries
    without altering `ResolvedTraitRef` constructor arities (`R44-C3-1`, `R44C2-3`). -/
inductive TraitParentWitness where
  | empty
  | mk (builtinParents : List (ResolvedTraitRef × TraitParentWitness))
       (implArgs : List TraitParentWitness)
  deriving Repr

namespace TraitParentWitness

mutual
  def isEmpty : TraitParentWitness → Bool
    | .empty => true
    | .mk bp ia => bp.isEmpty && listIsEmpty ia

  def listIsEmpty : List TraitParentWitness → Bool
    | [] => true
    | w :: ws => isEmpty w && listIsEmpty ws
end

def builtinParentsList : TraitParentWitness → List (ResolvedTraitRef × TraitParentWitness)
  | .empty => []
  | .mk bp _ => bp

def implArgsList : TraitParentWitness → List TraitParentWitness
  | .empty => []
  | .mk _ ia => ia

def normList (ws : List TraitParentWitness) : List TraitParentWitness :=
  if listIsEmpty ws then [] else ws

def ofBuiltin (bp : List (ResolvedTraitRef × TraitParentWitness)) : TraitParentWitness :=
  if bp.isEmpty then .empty else .mk bp []

def ofImpl (ia : List TraitParentWitness) : TraitParentWitness :=
  let ia' := normList ia
  if ia'.isEmpty then .empty else .mk [] ia'

mutual
  def beqExact : TraitParentWitness → TraitParentWitness → Bool
    | .empty, w2 => isEmpty w2
    | .mk bp1 ia1, .empty => bp1.isEmpty && listIsEmpty ia1
    | .mk bp1 ia1, .mk bp2 ia2 =>
      beqBuiltinList bp1 bp2 && beqListExact ia1 ia2

  def beqBuiltinList :
      List (ResolvedTraitRef × TraitParentWitness) →
      List (ResolvedTraitRef × TraitParentWitness) → Bool
    | [], [] => true
    | (r1, w1) :: rest1, (r2, w2) :: rest2 =>
      r1.beqExact r2 && beqExact w1 w2 && beqBuiltinList rest1 rest2
    | _, _ => false

  def beqListExact : List TraitParentWitness → List TraitParentWitness → Bool
    | [], ys => listIsEmpty ys
    | xs, [] => listIsEmpty xs
    | x :: xs, y :: ys => beqExact x y && beqListExact xs ys
end

end TraitParentWitness

instance : BEq TraitParentWitness := ⟨TraitParentWitness.beqExact⟩
instance : Inhabited TraitParentWitness := ⟨.empty⟩

structure OracleEntry where
  declId : Nat
  name : String
  typeArgs : List Ty
  typeArgPointees : List PointeeInfo := []
  typeArgPointeeOnly : List Bool := []
  /-- Per-type-arg `ReprCNicheTree` descriptors distinguishing `#[repr(C)]` vs `#[repr(int)]`
      enums with uninhabited variants that share identical `MiniRust.Ty` (`R16-H3`). Empty means
      all `.none`. -/
  typeArgNicheTrees : List ReprCNicheTree := []
  /-- Per-type-arg nested `dyn` associated-type bindings distinguishing `dyn Trait<Assoc = T1>`
      vs `dyn Trait<Assoc = T2>` in `OracleEntry` keys (`R20-H2`). Empty means all `[]`. -/
  typeArgDynAssocs : List (List (Nat × Nat × List Nat × Option DynAssocVal)) := []
  /-- Per-type-arg `dyn` non-Self trait generic arg keys distinguishing `dyn Sub<u8, u64>` vs
      `dyn Sub<u64, u8>` (`R25-H3`). Empty means all `[]` / `none`. -/
  typeArgDynAssocArgKeys : List (List (Option DynTraitArgKey)) := []
  /-- Per-type-arg `dyn` nominal value keys parallel to `typeArgDynAssocs` for `HasRepr` (`R25-H3`). -/
  typeArgDynAssocValKeys : List (List NominalTyKey) := []
  /-- Per-type-arg nominal keys for `HasRepr`'s `buildEntryEnv?` and `matchesKey` (`R25-H3`, `R26-H3`). -/
  typeArgNominalKeys : List NominalTyKey := []
  /-- Per-type-arg `(rawUnpin, rawUnsafeUnpin)` markers when distinct (RFC 3467 `R28-H1`). Empty means all `none`. -/
  typeArgRawMarkers : List (Option (Bool × Bool)) := []
  constArgs : List Int
  traitRefs : List TraitRefId := []
  resolvedTraitArgs : List ResolvedTraitRef := []
  resolvedTraitArgWitnesses : List TraitParentWitness := []
  monoTy : Ty
  pointeeInfo : Option PointeeInfo
  /-- Raw `core::marker::Unpin` status when distinct from `pointeeInfo.unpin` (RFC 3467 `R28-H1`). -/
  rawUnpin? : Option Bool := none
  /-- Raw `core::marker::UnsafeUnpin` status when distinct from `pointeeInfo.unpin` (RFC 3467 `R28-H1`). -/
  rawUnsafeUnpin? : Option Bool := none
  freezeExact? : Option Bool := none
  unpinExact? : Option Bool := none
  unsafeUnpinExact? : Option Bool := none
  markerTraitsExact : Bool
  pointeeOnly : Bool := false
  /-- Concrete `rustc` field byte offsets for `pointeeOnly` structs (populated from
      `RawLayout.variantLayouts[0].fieldOffsets` so `HasRepr` can validate exact/bounded
      `unsafe_cells` on `#[repr(Rust)]`/`#[repr(simd)]` `pointeeOnly` structs, `R39C-H2`). -/
  pointeeFieldOffsets? : Option (List Nat) := none
  /-- True ONLY for temporary Pass-1 cycle stubs inserted by `LayoutCompute.lean` (`R15-H1`). -/
  isCycleStub : Bool := false
  /-- True ONLY for Pass-1 cycle-tainted scratch entries in `LayoutCompute.lean`, so Pass 2/3 can
      discard cycle-stub-tainted entries while preserving genuinely acyclic field dependencies
      (such as `#[repr(C)]` enum fields needed to compute cyclic `nicheTree` keys, `R22-H1`). -/
  isCycleScratch : Bool := false
  deriving Repr

def OracleEntry.isFreezeExact (e : OracleEntry) : Bool := e.freezeExact?.getD e.markerTraitsExact
def OracleEntry.isUnpinExact (e : OracleEntry) : Bool := e.unpinExact?.getD e.markerTraitsExact
def OracleEntry.isUnsafeUnpinExact (e : OracleEntry) : Bool := e.unsafeUnpinExact?.getD e.markerTraitsExact

mutual
  /-- Structural compatibility allowing `rustc`'s concrete `NoopDestruct` simplification to match
      a polymorphic `core::marker::Destruct` glue `TraitImpl` at the same positional clause index.
      (A `NoopDestruct` witness only ever inhabits a `core::marker::Destruct` clause, which carries
      no associated types.) -/
  def ResolvedTraitRef.destructCompat : ResolvedTraitRef → ResolvedTraitRef → Bool
    | .NoopDestruct, .NoopDestruct => true
    | .NoopDestruct, .Impl _ _ _ _ => true
    | .Impl _ _ _ _, .NoopDestruct => true
    | .NoopDestruct, .Builtin _ [] _ => true
    | .Builtin _ [] _, .NoopDestruct => true
    | .UnknownDestruct, .UnknownDestruct => true
    | .UnknownDestruct, .NoopDestruct => true
    | .NoopDestruct, .UnknownDestruct => true
    | .UnknownDestruct, .Impl _ _ _ _ => true
    | .Impl _ _ _ _, .UnknownDestruct => true
    | .UnknownDestruct, .Builtin _ [] _ => true
    | .Builtin _ [] _, .UnknownDestruct => true
    | .Builtin tid1 as1 _, .Builtin tid2 as2 _ => tid1 == tid2 && as1 == as2
    | .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2 =>
      id1 == id2 && ts1 == ts2 && cs1 == cs2 &&
      ResolvedTraitRef.destructCompatList trs1 trs2
    | a, b => a == b

  def ResolvedTraitRef.destructCompatList : List ResolvedTraitRef → List ResolvedTraitRef → Bool
    | [], [] => true
    | a :: as, b :: bs => a.destructCompat b && ResolvedTraitRef.destructCompatList as bs
    | _, _ => false
end

private def pointeeOnlyFlagsMatch (a b : List Bool) : Bool :=
  if a.isEmpty then b.all (!·)
  else if b.isEmpty then a.all (!·)
  else a == b

private def nicheTreesMatch (a b : List ReprCNicheTree) : Bool :=
  if a.isEmpty then b.all (· == .none)
  else if b.isEmpty then a.all (· == .none)
  else a == b

private def dynAssocsListsEq :
    List (List (Nat × Nat × List Nat × Option DynAssocVal)) →
    List (List (Nat × Nat × List Nat × Option DynAssocVal)) → Bool
  | [], [] => true
  | x :: xs, y :: ys => DynAssocVal.beqList x y && dynAssocsListsEq xs ys
  | _, _ => false

private def dynAssocsListsMatch (a b : List (List (Nat × Nat × List Nat × Option DynAssocVal))) : Bool :=
  if a.isEmpty then b.all List.isEmpty
  else if b.isEmpty then a.all List.isEmpty
  else dynAssocsListsEq a b

private def dynAssocArgKeysListsEq :
    List (List (Option DynTraitArgKey)) → List (List (Option DynTraitArgKey)) → Bool
  | [], [] => true
  | x :: xs, y :: ys => dynAssocArgKeysMatch x y && dynAssocArgKeysListsEq xs ys
  | _, _ => false

private def dynAssocArgKeysListsMatch (a b : List (List (Option DynTraitArgKey))) : Bool :=
  if a.isEmpty then b.all (fun ys => ys.all Option.isNone)
  else if b.isEmpty then a.all (fun ys => ys.all Option.isNone)
  else dynAssocArgKeysListsEq a b

private def dynAssocValKeysListsEq :
    List (List NominalTyKey) → List (List NominalTyKey) → Bool
  | [], [] => true
  | x :: xs, y :: ys => dynAssocValKeysMatch x y && dynAssocValKeysListsEq xs ys
  | _, _ => false

private def dynAssocValKeysListsMatch (a b : List (List NominalTyKey)) : Bool :=
  if a.isEmpty then b.all (fun ys => ys.all (· == .unknown))
  else if b.isEmpty then a.all (fun ys => ys.all (· == .unknown))
  else dynAssocValKeysListsEq a b

def normRawMarkers (xs : List (Option (Bool × Bool))) : List (Option (Bool × Bool)) :=
  if xs.all Option.isNone then [] else xs

private def rawMarkersMatch (a b : List (Option (Bool × Bool))) : Bool :=
  normRawMarkers a == normRawMarkers b

/-- Exact key match for an `OracleEntry` against `(declId, typeArgs, constArgs,
    typeArgPointees, resolvedTraitArgs, typeArgPointeeOnly, typeArgNicheTrees, typeArgDynAssocs,
    typeArgDynAssocArgKeys, typeArgDynAssocValKeys, typeArgNominalKeys, typeArgRawMarkers)`.
    Normalized canonical-empty lists: `[]` for `typeArgPointeeOnly` means all `false`, `[]` for
    `typeArgNicheTrees` means all `.none`, `[]` for `typeArgDynAssocs` / `typeArgDynAssocArgKeys` /
    `typeArgDynAssocValKeys` means all empty/unknown, and `[]` for `typeArgRawMarkers` means all
    `none`. `typeArgPointees`, `resolvedTraitArgs`, and `typeArgNominalKeys` match strictly. -/
def OracleEntry.matchesKey (e : OracleEntry) (declId : Nat)
    (typeArgs : List Ty) (constArgs : List Int)
    (typeArgPointees : List PointeeInfo := [])
    (traitArgs : List ResolvedTraitRef := [])
    (typeArgPointeeOnly : List Bool := [])
    (typeArgNicheTrees : List ReprCNicheTree := [])
    (typeArgDynAssocs : List (List (Nat × Nat × List Nat × Option DynAssocVal)) := [])
    (typeArgDynAssocArgKeys : List (List (Option DynTraitArgKey)) := [])
    (typeArgDynAssocValKeys : List (List NominalTyKey) := [])
    (typeArgNominalKeys : List NominalTyKey := [])
    (typeArgRawMarkers : List (Option (Bool × Bool)) := []) : Bool :=
  e.declId == declId &&
  e.typeArgs == typeArgs &&
  e.constArgs == constArgs &&
  e.typeArgPointees == typeArgPointees &&
  e.resolvedTraitArgs == traitArgs &&
  pointeeOnlyFlagsMatch e.typeArgPointeeOnly typeArgPointeeOnly &&
  nicheTreesMatch e.typeArgNicheTrees typeArgNicheTrees &&
  dynAssocsListsMatch e.typeArgDynAssocs typeArgDynAssocs &&
  dynAssocArgKeysListsMatch e.typeArgDynAssocArgKeys typeArgDynAssocArgKeys &&
  dynAssocValKeysListsMatch e.typeArgDynAssocValKeys typeArgDynAssocValKeys &&
  e.typeArgNominalKeys == typeArgNominalKeys &&
  rawMarkersMatch e.typeArgRawMarkers typeArgRawMarkers

/-- Secondary key match permitting `NoopDestruct` ↔ `Destruct` glue `TraitImpl` equivalence. -/
def OracleEntry.matchesKeyDestructCompat (e : OracleEntry) (declId : Nat)
    (typeArgs : List Ty) (constArgs : List Int)
    (typeArgPointees : List PointeeInfo := [])
    (traitArgs : List ResolvedTraitRef := [])
    (typeArgPointeeOnly : List Bool := [])
    (typeArgNicheTrees : List ReprCNicheTree := [])
    (typeArgDynAssocs : List (List (Nat × Nat × List Nat × Option DynAssocVal)) := [])
    (typeArgDynAssocArgKeys : List (List (Option DynTraitArgKey)) := [])
    (typeArgDynAssocValKeys : List (List NominalTyKey) := [])
    (typeArgNominalKeys : List NominalTyKey := [])
    (typeArgRawMarkers : List (Option (Bool × Bool)) := []) : Bool :=
  e.declId == declId &&
  e.typeArgs == typeArgs &&
  e.constArgs == constArgs &&
  e.typeArgPointees == typeArgPointees &&
  (e.resolvedTraitArgs.length == traitArgs.length &&
    (e.resolvedTraitArgs.zip traitArgs).all (fun (a, b) => a.destructCompat b)) &&
  pointeeOnlyFlagsMatch e.typeArgPointeeOnly typeArgPointeeOnly &&
  nicheTreesMatch e.typeArgNicheTrees typeArgNicheTrees &&
  dynAssocsListsMatch e.typeArgDynAssocs typeArgDynAssocs &&
  dynAssocArgKeysListsMatch e.typeArgDynAssocArgKeys typeArgDynAssocArgKeys &&
  dynAssocValKeysListsMatch e.typeArgDynAssocValKeys typeArgDynAssocValKeys &&
  e.typeArgNominalKeys == typeArgNominalKeys &&
  rawMarkersMatch e.typeArgRawMarkers typeArgRawMarkers

structure LayoutOracle where
  entries : List OracleEntry
  deriving Repr

def LayoutOracle.lookup? (oracle : LayoutOracle) (declId : Nat)
    (typeArgs : List Ty) (constArgs : List Int)
    (typeArgPointees : List PointeeInfo := [])
    (traitArgs : List ResolvedTraitRef := [])
    (typeArgPointeeOnly : List Bool := [])
    (typeArgNicheTrees : List ReprCNicheTree := [])
    (typeArgDynAssocs : List (List (Nat × Nat × List Nat × Option DynAssocVal)) := [])
    (typeArgDynAssocArgKeys : List (List (Option DynTraitArgKey)) := [])
    (typeArgDynAssocValKeys : List (List NominalTyKey) := [])
    (typeArgNominalKeys : List NominalTyKey := [])
    (typeArgRawMarkers : List (Option (Bool × Bool)) := []) : Option OracleEntry :=
  match oracle.entries.find? (fun e => e.matchesKey declId typeArgs constArgs typeArgPointees traitArgs typeArgPointeeOnly typeArgNicheTrees typeArgDynAssocs typeArgDynAssocArgKeys typeArgDynAssocValKeys typeArgNominalKeys typeArgRawMarkers) with
  | some e => some e
  | none =>
    let compat := oracle.entries.filter fun e =>
      e.matchesKeyDestructCompat declId typeArgs constArgs typeArgPointees traitArgs typeArgPointeeOnly typeArgNicheTrees typeArgDynAssocs typeArgDynAssocArgKeys typeArgDynAssocValKeys typeArgNominalKeys typeArgRawMarkers
    match compat with
    | e :: rest =>
      if rest.all (fun o => o.monoTy == e.monoTy && o.pointeeInfo == e.pointeeInfo &&
          o.pointeeOnly == e.pointeeOnly && o.markerTraitsExact == e.markerTraitsExact &&
          o.isFreezeExact == e.isFreezeExact && o.isUnpinExact == e.isUnpinExact &&
          o.isUnsafeUnpinExact == e.isUnsafeUnpinExact &&
          (match e.pointeeInfo with
           | some pi => o.rawUnpin?.getD pi.unpin == e.rawUnpin?.getD pi.unpin &&
               o.rawUnsafeUnpin?.getD pi.unpin == e.rawUnsafeUnpin?.getD pi.unpin
           | none => o.rawUnpin? == e.rawUnpin? && o.rawUnsafeUnpin? == e.rawUnsafeUnpin?)) then some e
      else none
    | [] => none

structure PolyBundle where
  crateName : String
  targetTriple : String
  targetPtrBytes : Nat
  cEnumMinBytes : Nat := 4
  polyTypes : Array PolyTyDef
  monoTypes : Array Ty
  traitRefs : Array PolyTraitRefDef
  oracle : LayoutOracle
  adts : Array PolyAdtDecl
  traits : Array PolyTraitDecl
  traitImpls : Array PolyTraitImpl
  globals : Array PolyGlobalDecl
  vtables : Array PolyVTableDecl := #[]
  functions : Array PolyFunction
  skippedFns : Array (Nat × String × Bool × String) := #[]
  startFn : Option Nat
  hasReprCEnum : Bool := false
  /-- ADT IDs that are `#[repr(C)]` enums or transitively contain one by value (used as an O(1)
      fast-path filter for `ResolvedTy.nicheTree`). -/
  reprCEnumClosure : Array Nat := #[]
  hasPointeeOnly : Bool := false
  /-- ADT IDs that have a `pointeeOnly` oracle entry or transitively mention one in a field
      (used as an O(1) fast-path filter for `ResolvedTy.poTree`, `R16-H1`). -/
  pointeeOnlyClosure : Array Nat := #[]
  /-- Concrete 0-arg ADT IDs for which `rustc`/Charon emitted a positive `NoopDestruct` witness. -/
  noopDestructAdtIds : Array Nat := #[]
  /-- Per-`DynTrait` `(polyTyId, rawUnpin, rawUnsafeUnpin)` extra marker overrides (RFC 3467 `R28-H1`). -/
  dynExtraMarkers : List (PolyTyId × Bool × Bool) := []
  deriving Repr

private def polyTyMentionsAdtInSet (polyTypes : Array PolyTyDef) (targets : Array Nat)
    (id : PolyTyId) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match polyTypes[id]? with
    | none => false
    | some d =>
      match d with
      | .Array e _ | .Slice e | .Pattern e _ => polyTyMentionsAdtInSet polyTypes targets e fuel'
      | .Adt declId tArgs _ _ =>
        targets.contains declId || tArgs.any fun t => polyTyMentionsAdtInSet polyTypes targets t fuel'
      | .TraitType .. => true
      | _ => false

/-- Compute all ADT IDs that are `#[repr(C)]` enums or transitively contain one by value. -/
def computeReprCEnumClosure (polyTypes : Array PolyTyDef) (adts : Array PolyAdtDecl) : Array Nat := Id.run do
  let mut ids : Array Nat := #[]
  for a in adts do
    if let .Enum vs := a.kind then
      if a.repr.reprAlgo == .C || a.repr.explicitDiscrType.isSome || vs.length ≥ 2 then
        ids := ids.push a.id
  if ids.isEmpty then return #[]
  let mut changed := true
  for _ in [:adts.size + 1] do
    if changed then
      changed := false
      for a in adts do
        if !ids.contains a.id then
          let touches := match a.kind with
            | .Struct fs => fs.any fun f => polyTyMentionsAdtInSet polyTypes ids f
            | .Enum vs => vs.any fun (_, _, fs) => fs.any fun f => polyTyMentionsAdtInSet polyTypes ids f
            | .Alias inner => polyTyMentionsAdtInSet polyTypes ids inner
            | _ => false
          if touches then
            ids := ids.push a.id
            changed := true
  return ids

/-- Compute all ADT IDs that have a real `pointeeOnly` oracle entry or transitively contain
    one inside a struct, union, enum, or alias field (`R16-H1`). -/
def computePointeeOnlyClosure (polyTypes : Array PolyTyDef) (adts : Array PolyAdtDecl)
    (oracle : LayoutOracle) : Array Nat := Id.run do
  let mut ids : Array Nat := #[]
  for e in oracle.entries do
    if e.pointeeOnly && !e.isCycleStub && !ids.contains e.declId then
      ids := ids.push e.declId
  if ids.isEmpty then return #[]
  let mut changed := true
  for _ in [:adts.size + 1] do
    if changed then
      changed := false
      for a in adts do
        if !ids.contains a.id then
          let touches := match a.kind with
            | .Struct fs | .Union fs => fs.any fun f => polyTyMentionsAdtInSet polyTypes ids f
            | .Enum vs => vs.any fun (_, _, fs) => fs.any fun f => polyTyMentionsAdtInSet polyTypes ids f
            | .Alias inner => polyTyMentionsAdtInSet polyTypes ids inner
            | _ => false
          if touches then
            ids := ids.push a.id
            changed := true
  return ids

def PolyBundle.withFreshClosures (bundle : PolyBundle) : PolyBundle :=
  let poClosure := computePointeeOnlyClosure bundle.polyTypes bundle.adts bundle.oracle
  let rcClosure := computeReprCEnumClosure bundle.polyTypes bundle.adts
  { bundle with
    hasPointeeOnly := !poClosure.isEmpty
    pointeeOnlyClosure := poClosure
    hasReprCEnum := !rcClosure.isEmpty
    reprCEnumClosure := rcClosure }

def PolyBundle.formatSkippedFun (name : String) (isBodyless : Bool) (reason : String) : String :=
  if reason.startsWith "out-of-scope: " then s!"{reason} (callee {name})"
  else if isBodyless then s!"bodyless callee {name}: {reason}"
  else s!"callee lowering failed in {name}: {reason}"

def PolyBundle.formatMissingFunError (bundle : PolyBundle) (id : Nat) : String :=
  match bundle.skippedFns.find? (·.1 == id) with
  | some (_, name, isBodyless, reason) => PolyBundle.formatSkippedFun name isBodyless reason
  | none => s!"missing PolyFunction {id}"

mutual
  /-- Returns `true` if `TypeVar 0 vid` appears anywhere syntactically inside `PolyTyId`
      (including inside pointers, `Box`, `DynTrait` assocs, `Adt` args, and `TraitRef` args). -/
  private def polyTyMentionsTypeVar (bundle : PolyBundle) (vid : Nat) (id : PolyTyId)
      (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      if h : id < bundle.polyTypes.size then
        match bundle.polyTypes[id] with
        | .TypeVar d v => d == 0 && v == vid
        | .Int _ | .Bool | .Char | .RawByte | .FnDef | .FnPtr | .Never | .VTablePtr _ | .Unsupported _ => false
        | .Ref _ pt | .RawPtr pt | .Array pt _ | .Slice pt | .Pattern pt _
        | .PtrMetadata pt | .DynMetadata pt =>
          polyTyMentionsTypeVar bundle vid pt fuel'
        | .Box pt alloc? =>
          polyTyMentionsTypeVar bundle vid pt fuel' ||
          match alloc? with
          | some a => polyTyMentionsTypeVar bundle vid a fuel'
          | none => false
        | .DynTrait _ assocs _ _ aargs =>
          polyDynAssocsMentionTypeVar bundle vid assocs fuel' ||
          polyDynAssocTraitArgsMentionTypeVar bundle vid aargs fuel'
        | .Adt _ tArgs _ trArgs =>
          polyTyListMentionsTypeVar bundle vid tArgs fuel' ||
          polyTraitRefListMentionsTypeVar bundle vid trArgs fuel'
        | .TraitType trId _ extraTys _ extraTrs =>
          polyTraitRefMentionsTypeVar bundle vid trId fuel' ||
          polyTyListMentionsTypeVar bundle vid extraTys fuel' ||
          polyTraitRefListMentionsTypeVar bundle vid extraTrs fuel'
      else true
  termination_by structural fuel

  private def polyTyListMentionsTypeVar (bundle : PolyBundle) (vid : Nat)
      (ids : List PolyTyId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ids with
      | [] => false
      | i :: rest =>
        polyTyMentionsTypeVar bundle vid i fuel' ||
        polyTyListMentionsTypeVar bundle vid rest fuel'
  termination_by structural fuel

  private def polyDynAssocsMentionTypeVar (bundle : PolyBundle) (vid : Nat)
      (assocs : List (Nat × Nat × List Nat × Option PolyTyId)) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match assocs with
      | [] => false
      | (_, _, _, pty?) :: rest =>
        (match pty? with
         | some pty => polyTyMentionsTypeVar bundle vid pty fuel'
         | none => false) ||
        polyDynAssocsMentionTypeVar bundle vid rest fuel'
  termination_by structural fuel

  private def polyDynAssocTraitArgsMentionTypeVar (bundle : PolyBundle) (vid : Nat)
      (aargs : List (Option (List PolyTyId × List PolyConst))) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match aargs with
      | [] => false
      | none :: rest => polyDynAssocTraitArgsMentionTypeVar bundle vid rest fuel'
      | some (ts, _) :: rest =>
        polyTyListMentionsTypeVar bundle vid ts fuel' ||
        polyDynAssocTraitArgsMentionTypeVar bundle vid rest fuel'
  termination_by structural fuel

  private def polyAssocPairsMentionTypeVar (bundle : PolyBundle) (vid : Nat)
      (assocs : List (Nat × PolyTyId)) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match assocs with
      | [] => false
      | (_, pty) :: rest =>
        polyTyMentionsTypeVar bundle vid pty fuel' ||
        polyAssocPairsMentionTypeVar bundle vid rest fuel'
  termination_by structural fuel

  private def polyTraitRefMentionsTypeVar (bundle : PolyBundle) (vid : Nat)
      (id : TraitRefId) (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      if h : id < bundle.traitRefs.size then
        match bundle.traitRefs[id] with
        | .TraitImpl _ _ tArgs _ trArgs =>
          polyTyListMentionsTypeVar bundle vid tArgs fuel' ||
          polyTraitRefListMentionsTypeVar bundle vid trArgs fuel'
        | .Clause _ _ _ | .SelfId _ | .Unsupported _ => true
        | .ParentClause base _ _ pTys _ =>
          polyTraitRefMentionsTypeVar bundle vid base fuel' ||
          polyTyListMentionsTypeVar bundle vid pTys fuel'
        | .BuiltinOrAuto _ _ parents assocs pointeeSelf? _ =>
          polyTraitRefListMentionsTypeVar bundle vid parents fuel' ||
          polyAssocPairsMentionTypeVar bundle vid assocs fuel' ||
          match pointeeSelf? with
          | some pt => polyTyMentionsTypeVar bundle vid pt fuel'
          | none => false
        | .ItemClause base _ _ _ extraTys _ extraTrs traitTys _ =>
          polyTraitRefMentionsTypeVar bundle vid base fuel' ||
          polyTyListMentionsTypeVar bundle vid extraTys fuel' ||
          polyTraitRefListMentionsTypeVar bundle vid extraTrs fuel' ||
          polyTyListMentionsTypeVar bundle vid traitTys fuel'
        | .Dyn _ tArgs _ =>
          polyTyListMentionsTypeVar bundle vid tArgs fuel'
      else true
  termination_by structural fuel

  private def polyTraitRefListMentionsTypeVar (bundle : PolyBundle) (vid : Nat)
      (ids : List TraitRefId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ids with
      | [] => false
      | i :: rest =>
        polyTraitRefMentionsTypeVar bundle vid i fuel' ||
        polyTraitRefListMentionsTypeVar bundle vid rest fuel'
  termination_by structural fuel
end

mutual
  /-- Returns `true` if `PolyTyId` may transitively project an associated type (`.TraitType`)
      or non-`UnsafeCell` opaque ADT in a by-value position (`R21-H1`). Pointer-indirected
      wrappers without `.TraitType` (e.g., `Box`, `NonNull`, `PhantomData`, `Option`) return
      `false` so pointer-mediated recursive cycles still break cleanly. -/
  private def tyMayProjectTypeArgs (bundle : PolyBundle) (id : PolyTyId)
      (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      if h : id < bundle.polyTypes.size then
        match bundle.polyTypes[id] with
        | .TypeVar _ _ | .Int _ | .Bool | .Char | .RawByte | .Ref _ _ | .RawPtr _
        | .FnDef | .FnPtr | .Never | .DynTrait _ _ _ _ _ | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _ => false
        | .Box _ alloc? =>
          match alloc? with
          | some a => tyMayProjectTypeArgs bundle a fuel'
          | none => false
        | .Array e _ | .Slice e | .Pattern e _ =>
          tyMayProjectTypeArgs bundle e fuel'
        | .TraitType .. => true
        | .Unsupported msg => !msg.startsWith "unsupported float"
        | .Adt declId tArgs _ _ =>
          match bundle.adts.find? (·.id == declId) with
          | none => true
          | some adt =>
            adtMayProjectTypeArgs bundle adt fuel' ||
            tyArgListMayProject bundle adt tArgs 0 fuel'
      else true
  termination_by structural fuel

  private def tyArgListMayProject (bundle : PolyBundle) (adt : PolyAdtDecl)
      (tArgs : List PolyTyId) (argIdx : Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match tArgs with
      | [] => false
      | t :: rest =>
        (adtUsesTypeVarByValue bundle adt argIdx fuel' && tyMayProjectTypeArgs bundle t fuel') ||
        tyArgListMayProject bundle adt rest (argIdx + 1) fuel'
  termination_by structural fuel

  private def tyListMayProject (bundle : PolyBundle) (ids : List PolyTyId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ids with
      | [] => false
      | i :: rest =>
        tyMayProjectTypeArgs bundle i fuel' ||
        tyListMayProject bundle rest fuel'
  termination_by structural fuel

  private def variantListMayProject (bundle : PolyBundle)
      (vs : List (String × Int × List PolyTyId)) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match vs with
      | [] => false
      | (_, _, fs) :: rest =>
        tyListMayProject bundle fs fuel' ||
        variantListMayProject bundle rest fuel'
  termination_by structural fuel

  private def adtMayProjectTypeArgs (bundle : PolyBundle) (adt : PolyAdtDecl)
      (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      if adt.isBox || adt.isUnsafeCell || adt.isUnsafePinned then false
      else match adt.kind with
      | .Struct fs | .Union fs => tyListMayProject bundle fs fuel'
      | .Enum vs => variantListMayProject bundle vs fuel'
      | .Alias inner => tyMayProjectTypeArgs bundle inner fuel'
      | .Opaque => true
  termination_by structural fuel

  /-- Returns `true` if `PolyTyId` may contain `TypeVar 0 vid` by value (not solely behind
      `&`, `Box`, `*const`/`*mut`, or `PtrMetadata`, unless passed into a `.TraitType`-projecting
      ADT that can project `TypeVar 0 vid` back out by value, `R21-H1`). Conservative (`true`)
      on `TraitType`, non-`UnsafeCell` opaque ADTs, or fuel exhaustion so infinite-size by-value
      cycles are never accepted. -/
  def tyUsesTypeVarByValue (bundle : PolyBundle) (vid : Nat) (id : PolyTyId)
      (fuel : Nat := 64) (includeZeroArray : Bool := false) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      if h : id < bundle.polyTypes.size then
        match bundle.polyTypes[id] with
        | .TypeVar d v => d == 0 && v == vid
        | .Int _ | .Bool | .Char | .RawByte | .Ref _ _ | .RawPtr _
        | .FnDef | .FnPtr | .Never | .DynTrait _ _ _ _ _ | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _ | .Unsupported _ => false
        | .Box _ alloc? =>
          match alloc? with
          | some a => tyUsesTypeVarByValue bundle vid a fuel' includeZeroArray
          | none => false
        | .Array e count =>
          (includeZeroArray || match count with | .Int 0 _ => false | _ => true) &&
            tyUsesTypeVarByValue bundle vid e fuel' includeZeroArray
        | .Slice e | .Pattern e _ =>
          tyUsesTypeVarByValue bundle vid e fuel' includeZeroArray
        | .TraitType _ _ _ _ _ => true
        | .Adt declId tArgs _ trArgs =>
          match bundle.adts.find? (·.id == declId) with
          | none => true
          | some adt =>
            tyArgListUsesByValue bundle adt vid tArgs 0 fuel' includeZeroArray ||
            (adtMayProjectTypeArgs bundle adt fuel' &&
              (polyTyListMentionsTypeVar bundle vid tArgs fuel' ||
               polyTraitRefListMentionsTypeVar bundle vid trArgs fuel'))
      else true
  termination_by structural fuel

  def tyArgListUsesByValue (bundle : PolyBundle) (adt : PolyAdtDecl) (vid : Nat)
      (tArgs : List PolyTyId) (argIdx : Nat) (fuel : Nat) (includeZeroArray : Bool := false) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match tArgs with
      | [] => false
      | t :: rest =>
        (adtUsesTypeVarByValue bundle adt argIdx fuel' includeZeroArray &&
          tyUsesTypeVarByValue bundle vid t fuel' includeZeroArray) ||
        tyArgListUsesByValue bundle adt vid rest (argIdx + 1) fuel' includeZeroArray
  termination_by structural fuel

  def tyListUsesTypeVarByValue (bundle : PolyBundle) (vid : Nat)
      (ids : List PolyTyId) (fuel : Nat) (includeZeroArray : Bool := false) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ids with
      | [] => false
      | i :: rest =>
        tyUsesTypeVarByValue bundle vid i fuel' includeZeroArray ||
        tyListUsesTypeVarByValue bundle vid rest fuel' includeZeroArray
  termination_by structural fuel

  def variantListUsesTypeVarByValue (bundle : PolyBundle) (vid : Nat)
      (vs : List (String × Int × List PolyTyId)) (fuel : Nat) (includeZeroArray : Bool := false) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match vs with
      | [] => false
      | (_, _, fs) :: rest =>
        tyListUsesTypeVarByValue bundle vid fs fuel' includeZeroArray ||
        variantListUsesTypeVarByValue bundle vid rest fuel' includeZeroArray
  termination_by structural fuel

/-- Returns `true` if `adt` may contain its own type parameter `paramIdx` by value. -/
  def adtUsesTypeVarByValue (bundle : PolyBundle) (adt : PolyAdtDecl) (paramIdx : Nat)
      (fuel : Nat := 64) (includeZeroArray : Bool := false) : Bool :=
    match includeZeroArray, adt.paramByVal? with
    | false, some flags => flags.getD paramIdx true
    | _, _ =>
      match fuel with
      | 0 => true
      | fuel' + 1 =>
        if adt.isBox then paramIdx == 1
        else if adt.isUnsafeCell || adt.isUnsafePinned then paramIdx == 0
        else match adt.kind with
        | .Struct fs | .Union fs => tyListUsesTypeVarByValue bundle paramIdx fs fuel' includeZeroArray
        | .Enum vs => variantListUsesTypeVarByValue bundle paramIdx vs fuel' includeZeroArray
        | .Alias inner => tyUsesTypeVarByValue bundle paramIdx inner fuel' includeZeroArray
        | .Opaque => true
  termination_by structural fuel
end

mutual
  /-- Returns `true` ONLY if `PolyTyId` directly contains `TypeVar 0 vid` by value (NOT solely
      through a `.TraitType` projection whose instantiated result may be a pointer, `R26-H5`). -/
  def tyUsesTypeVarDirectlyByValue (bundle : PolyBundle) (vid : Nat) (id : PolyTyId)
      (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      if h : id < bundle.polyTypes.size then
        match bundle.polyTypes[id] with
        | .TypeVar d v => d == 0 && v == vid
        | .Box _ (some a) => tyUsesTypeVarDirectlyByValue bundle vid a fuel'
        | .Array e count =>
          (match count with | .Int 0 _ => false | _ => true) &&
            tyUsesTypeVarDirectlyByValue bundle vid e fuel'
        | .Slice e | .Pattern e _ => tyUsesTypeVarDirectlyByValue bundle vid e fuel'
        | .Adt declId tArgs _ _ =>
          match bundle.adts.find? (·.id == declId) with
          | none => false
          | some adt => tyArgListUsesDirectlyByValue bundle adt vid tArgs 0 fuel'
        | _ => false
      else false
  termination_by structural fuel

  def tyArgListUsesDirectlyByValue (bundle : PolyBundle) (adt : PolyAdtDecl) (vid : Nat)
      (tArgs : List PolyTyId) (argIdx : Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match tArgs with
      | [] => false
      | t :: rest =>
        (adtUsesTypeVarDirectlyByValue bundle adt argIdx fuel' &&
          tyUsesTypeVarDirectlyByValue bundle vid t fuel') ||
        tyArgListUsesDirectlyByValue bundle adt vid rest (argIdx + 1) fuel'
  termination_by structural fuel

  def tyListUsesTypeVarDirectlyByValue (bundle : PolyBundle) (vid : Nat)
      (ids : List PolyTyId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match ids with
      | [] => false
      | i :: rest =>
        tyUsesTypeVarDirectlyByValue bundle vid i fuel' ||
        tyListUsesTypeVarDirectlyByValue bundle vid rest fuel'
  termination_by structural fuel

  def variantListUsesTypeVarDirectlyByValue (bundle : PolyBundle) (vid : Nat)
      (vs : List (String × Int × List PolyTyId)) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match vs with
      | [] => false
      | (_, _, fs) :: rest =>
        tyListUsesTypeVarDirectlyByValue bundle vid fs fuel' ||
        variantListUsesTypeVarDirectlyByValue bundle vid rest fuel'
  termination_by structural fuel

  def adtUsesTypeVarDirectlyByValue (bundle : PolyBundle) (adt : PolyAdtDecl) (paramIdx : Nat)
      (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      if adt.isBox then paramIdx == 1
      else if adt.isUnsafeCell || adt.isUnsafePinned then paramIdx == 0
      else match adt.kind with
      | .Struct fs | .Union fs => tyListUsesTypeVarDirectlyByValue bundle paramIdx fs fuel'
      | .Enum vs => variantListUsesTypeVarDirectlyByValue bundle paramIdx vs fuel'
      | .Alias inner => tyUsesTypeVarDirectlyByValue bundle paramIdx inner fuel'
      | .Opaque => false
  termination_by structural fuel
end

/-- True iff `ty` contains any by-value `.Enum` node (non-empty arrays, tuples, patterned prims).
    Any `MiniRust.Ty` with `tyHasEnum ty = false` is guaranteed to have `ReprCNicheTree.none`,
    breaking `nicheTree` recursion at pointer wrappers (`NonNull`, `&Option`, `Box<Option>`, `R22-H1`). -/
def tyHasEnum (ty : Ty) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match ty with
    | .Enum .. => true
    | .Tuple fs _ uf => fs.any (fun p => tyHasEnum p.2 fuel') || (uf.map (tyHasEnum · fuel') |>.getD false)
    | .Array e n => n != 0 && tyHasEnum e fuel'
    | .PatternedPrim b _ => tyHasEnum b fuel'
    | _ => false

/-- Minimal well-formed `PointeeInfo` for a pointer-cutoff stub (`&T` / `Box<T>`),
    carrying exact `(metaKind, inhabited)` plus marker flags. -/
def cutoffStubPointeeInfo (mk : PointerMetaKind) (inhabited : Bool)
    (freeze : Bool := true) (unpin : Bool := true) : PointeeInfo :=
  match mk with
  | .None =>
    { layout := .Sized Size.ZERO Align.ONE, inhabited, unsafe_cells := .Sized [], freeze, unpin }
  | .ElementCount =>
    { layout := .Slice Size.ZERO Align.ONE, inhabited, unsafe_cells := .Slice [], freeze, unpin }
  | .VTablePointer tn =>
    { layout := .TraitObject tn, inhabited, unsafe_cells := .TraitObject, freeze, unpin }

private def opaqueWitnessTyAux (inhabited : Bool) : LayoutStrategy → Ty
  | .Sized sz al =>
    let emptyNever : Ty := .Enum SpecMap.empty { signed := .Unsigned, size := ⟨1⟩ } .Invalid Size.ZERO Align.ONE
    let zstFields : List (Offset × Ty) := if inhabited then [] else [(Size.ZERO, emptyNever)]
    .Tuple zstFields { «end» := sz, align := al, packed_align := none } none
  | .Slice esz eal =>
    .Slice (.Tuple [] { «end» := esz, align := eal, packed_align := none } none)
  | .TraitObject tn =>
    .TraitObject tn
  | .Tuple head tailLay =>
    let emptyNever : Ty := .Enum SpecMap.empty { signed := .Unsigned, size := ⟨1⟩ } .Invalid Size.ZERO Align.ONE
    let zstFields : List (Offset × Ty) := if inhabited then [] else [(Size.ZERO, emptyNever)]
    .Tuple zstFields head (some (opaqueWitnessTyAux true tailLay))

/-- Well-formed witness `Ty` for a genuinely `.Opaque` external type (or pointer-cutoff stub)
    with known `PointeeInfo`. Preserves `layout? T == some pi.layout` and (when sized)
    `isInhabited == pi.inhabited`. -/
def opaqueWitnessTy (pi : PointeeInfo) : Ty :=
  opaqueWitnessTyAux pi.inhabited pi.layout

end MiniRust.Poly
