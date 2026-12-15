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

def u8IntTy : IntType :=
  { signed := .Unsigned, size := Specr.Size.fromBytesConst 1 }

def rawByteTy : Ty :=
  .Union [] [(Size.ZERO, Size.fromBytesConst 1)] (Size.fromBytesConst 1) Align.ONE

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
  deriving Repr

mutual
  def PolyConst.beq : PolyConst → PolyConst → _root_.Bool
    | .Bool b1, .Bool b2 => b1 == b2
    | .Int v1 t1, .Int v2 t2 => v1 == v2 && t1 == t2
    | .Var d1 i1, .Var d2 i2 => d1 == d2 && i1 == i2
    | .SizeOf t1, .SizeOf t2 => t1 == t2
    | .AlignOf t1, .AlignOf t2 => t1 == t2
    | .FnPtr f1 ts1 cs1 trs1, .FnPtr f2 ts2 cs2 trs2 =>
      f1 == f2 && ts1 == ts2 && PolyConst.beqList cs1 cs2 && trs1 == trs2
    | .TraitFnPtr tr1 m1 ts1 cs1 trs1 s1, .TraitFnPtr tr2 m2 ts2 cs2 trs2 s2 =>
      tr1 == tr2 && m1 == m2 && ts1 == ts2 && PolyConst.beqList cs1 cs2 && trs1 == trs2 && s1 == s2
    | .PtrNoProvenance a1, .PtrNoProvenance a2 => a1 == a2
    | .GlobalRef d1 ts1 cs1, .GlobalRef d2 ts2 cs2 =>
      d1 == d2 && ts1 == ts2 && PolyConst.beqList cs1 cs2
    | .VTablePtr g1 t1 ts1 cs1 trs1, .VTablePtr g2 t2 ts2 cs2 trs2 =>
      g1 == g2 && t1 == t2 && ts1 == ts2 && PolyConst.beqList cs1 cs2 && trs1 == trs2
    | .TraitVTablePtr tr1 t1, .TraitVTablePtr tr2 t2 => tr1 == tr2 && t1 == t2
    | .TraitConst tr1 c1, .TraitConst tr2 c2 => tr1 == tr2 && c1 == c2
    | .TypeId t1, .TypeId t2 => t1 == t2
    | .OffsetOf a1 v1 f1, .OffsetOf a2 v2 f2 => a1 == a2 && v1 == v2 && f1 == f2
    | .Unsupported m1, .Unsupported m2 => m1 == m2
    | _, _ => false

  def PolyConst.beqList : List PolyConst → List PolyConst → _root_.Bool
    | [], [] => true
    | a :: as, b :: bs => PolyConst.beq a b && PolyConst.beqList as bs
    | _, _ => false
end

instance : BEq PolyConst := ⟨PolyConst.beq⟩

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

inductive PolyCallee where
  | Fun (funRef : PolyFunRef)
  | Trait (traitRef : TraitRefId) (methodId : Nat)
      (typeArgs : List PolyTyId) (constArgs : List PolyConst) (traitRefs : List TraitRefId)
      (selfTy? : Option PolyTyId := none)
  | TraitConstInit (traitRef : TraitRefId) (constId : Nat)
  | StaticInitAddr (globalId : Nat)
  deriving Repr, BEq, Hashable

inductive PolyTyDef where
  | Int (intTy : IntType) (isPtrSized : Bool := false)
  | Bool
  | Char
  | RawByte
  | Str
  | Ref (mutbl : Mutability) (pointee : PolyTyId)
  | Box (pointee : PolyTyId) (alloc : Option PolyTyId := none)
  | RawPtr (mutbl : Mutability := .Immutable) (pointee : PolyTyId)
  | FnDef (callee? : Option PolyCallee := none)
  | FnPtr (abi : String := "Rust") (inputs : List PolyTyId := [])
      (output? : Option PolyTyId := none) (boundRegions : Nat := 0)
  | Never
  | Array (elem : PolyTyId) (count : PolyConst)
  | Slice (elem : PolyTyId)
  | Adt (declId : Nat) (typeArgs : List PolyTyId) (constArgs : List PolyConst)
      (traitRefs : List TraitRefId := [])
  | DynTrait (traitId : Nat) (assocTypes : List (Nat × Nat × List Nat × Option PolyTyId) := [])
      (isFreeze : Bool := false) (isUnpin : Bool := false)
      (assocTraitArgs : List (Option (List PolyTyId × List PolyConst)) := [])
      (rawUnpin : Bool := false) (rawUnsafeUnpin : Bool := false) (autoTraitIds : List Nat := [])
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
  parentClauseSpecs : List (Nat × List PolyTyId × List PolyConst) := []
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
  /-- Const generic arguments of the implemented trait (`R70-C2-F1e`). -/
  implConstArgs : List PolyConst := []
  /-- Per-`where`-clause `(traitDeclId, typeArgs, constArgs)` specifications (`R70-C2-F1a`). -/
  clauseSpecs : List (Nat × List PolyTyId × List PolyConst) := []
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
  isTypeErasedRawMem : Bool := false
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

/-- Statically certified `core::marker::Destruct` witness for an associated type binding
    `Trait::Assoc = ConcreteTy` inside a `dyn Trait<Assoc = ConcreteTy>` trait object. -/
inductive AssocDestructInfo where
  | noop
  | concreteImpl (implId : Nat)
  | unknown
  deriving Repr, Inhabited, BEq

mutual
  inductive FnDefKey where
    | fun (funId : Nat) (tyArgs : List NominalTyKey) (constArgs : List Int)
    | trait (traitId : Nat) (methodId : Nat) (selfKey : Option NominalTyKey)
            (tyArgs : List NominalTyKey) (constArgs : List Int)
    | builtin (tag : String) (tyArgs : List NominalTyKey) (constArgs : List Int)
    | generic
    deriving Repr

  /-- Complete collision-free nominal type key shared between `LLBC/Oracle.lean` and
      `Poly/Monomorphize.lean` (`Phase 2`). -/
  inductive NominalTyKey where
    | int (it : IntType) (isPtrSized : Bool := false)
    | bool
    | char
    | rawByte
    | never
    | str
    | ref (mutbl : Mutability) (pointee : NominalTyKey)
    | rawPtr (mutbl : Mutability) (pointee : NominalTyKey)
    | box (pointee : NominalTyKey) (alloc : Option NominalTyKey)
    | nonNull (pointee : NominalTyKey)
    | dynMetadata (pointee : NominalTyKey)
    | vtablePtr (traitId : Nat)
    | fnDef (key : FnDefKey)
    | fnPtr (abi : String) (inputs : List NominalTyKey) (output? : Option NominalTyKey)
            (boundRegions : Nat := 0)
    | array (elem : NominalTyKey) (len : Int)
    | slice (elem : NominalTyKey)
    | pattern (base : NominalTyKey) (pat : Option PrimPattern)
    | ptrMetadata (pointee : NominalTyKey)
    | dynTrait (traitId : Nat)
               (isFreeze : Bool) (isUnpin : Bool)
               (rawUnpin : Bool) (rawUnsafeUnpin : Bool)
               (autoTraitIds : List Nat)
               (assocs : List (Nat × Nat × List Nat × Option NominalTyKey))
               (assocTraitArgs : List (Option (List NominalTyKey × List Int)))
    | adt (declId : Nat) (tyArgs : List NominalTyKey) (constArgs : List Int)
    | float (name : String)
    | unsupported (msg : String)
    | unknown
    deriving Repr
end

instance : Inhabited FnDefKey := ⟨.generic⟩
instance : Inhabited NominalTyKey := ⟨.unknown⟩

mutual
  def FnDefKey.beq : FnDefKey → FnDefKey → Bool
    | .fun f1 ts1 cs1, .fun f2 ts2 cs2 =>
      f1 == f2 && cs1 == cs2 && NominalTyKey.beqList ts1 ts2
    | .trait t1 m1 s1 ts1 cs1, .trait t2 m2 s2 ts2 cs2 =>
      t1 == t2 && m1 == m2 && NominalTyKey.beqOpt s1 s2 && cs1 == cs2 && NominalTyKey.beqList ts1 ts2
    | .builtin g1 ts1 cs1, .builtin g2 ts2 cs2 =>
      g1 == g2 && cs1 == cs2 && NominalTyKey.beqList ts1 ts2
    | .generic, .generic => true
    | _, _ => false

  def NominalTyKey.beq : NominalTyKey → NominalTyKey → Bool
    | .int a pa, .int b pb => a == b && pa == pb
    | .bool, .bool => true
    | .char, .char => true
    | .rawByte, .rawByte => true
    | .never, .never => true
    | .str, .str => true
    | .ref m1 p1, .ref m2 p2 => m1 == m2 && NominalTyKey.beq p1 p2
    | .rawPtr m1 p1, .rawPtr m2 p2 => m1 == m2 && NominalTyKey.beq p1 p2
    | .box p1 a1, .box p2 a2 => NominalTyKey.beq p1 p2 && NominalTyKey.beqOpt a1 a2
    | .nonNull p1, .nonNull p2 => NominalTyKey.beq p1 p2
    | .dynMetadata p1, .dynMetadata p2 => NominalTyKey.beq p1 p2
    | .vtablePtr t1, .vtablePtr t2 => t1 == t2
    | .fnDef k1, .fnDef k2 => FnDefKey.beq k1 k2
    | .fnPtr a1 i1 o1 b1, .fnPtr a2 i2 o2 b2 =>
      a1 == a2 && b1 == b2 && NominalTyKey.beqList i1 i2 && NominalTyKey.beqOpt o1 o2
    | .array e1 l1, .array e2 l2 => l1 == l2 && NominalTyKey.beq e1 e2
    | .slice e1, .slice e2 => NominalTyKey.beq e1 e2
    | .pattern b1 p1, .pattern b2 p2 => p1 == p2 && NominalTyKey.beq b1 b2
    | .ptrMetadata p1, .ptrMetadata p2 => NominalTyKey.beq p1 p2
    | .dynTrait t1 f1 u1 ru1 ruu1 at1 as1 ata1, .dynTrait t2 f2 u2 ru2 ruu2 at2 as2 ata2 =>
      t1 == t2 && f1 == f2 && u1 == u2 && ru1 == ru2 && ruu1 == ruu2 && at1 == at2 &&
      NominalTyKey.beqAssocList as1 as2 && NominalTyKey.beqAssocTraitArgs ata1 ata2
    | .adt d1 ts1 cs1, .adt d2 ts2 cs2 =>
      d1 == d2 && cs1 == cs2 && NominalTyKey.beqList ts1 ts2
    | .float n1, .float n2 => n1 == n2
    | .unsupported m1, .unsupported m2 => m1 == m2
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

  def NominalTyKey.beqAssocList :
      List (Nat × Nat × List Nat × Option NominalTyKey) →
      List (Nat × Nat × List Nat × Option NominalTyKey) → Bool
    | [], [] => true
    | (t1, a1, sp1, v1) :: r1, (t2, a2, sp2, v2) :: r2 =>
      t1 == t2 && a1 == a2 && sp1 == sp2 && NominalTyKey.beqOpt v1 v2 && NominalTyKey.beqAssocList r1 r2
    | _, _ => false

  def NominalTyKey.beqAssocTraitArgs :
      List (Option (List NominalTyKey × List Int)) →
      List (Option (List NominalTyKey × List Int)) → Bool
    | [], [] => true
    | none :: r1, none :: r2 => NominalTyKey.beqAssocTraitArgs r1 r2
    | some (ts1, cs1) :: r1, some (ts2, cs2) :: r2 =>
      cs1 == cs2 && NominalTyKey.beqList ts1 ts2 && NominalTyKey.beqAssocTraitArgs r1 r2
    | _, _ => false
end

instance : BEq FnDefKey := ⟨FnDefKey.beq⟩
instance : BEq NominalTyKey := ⟨NominalTyKey.beq⟩

mutual
  def FnDefKey.hash : FnDefKey → UInt64
    | .fun fid ts cs => mixHash 1 (mixHash (hash fid) (mixHash (NominalTyKey.hashList ts) (hash cs)))
    | .trait tid mid sk ts cs =>
      mixHash 2 (mixHash (hash tid) (mixHash (hash mid) (mixHash (NominalTyKey.hashOpt sk) (mixHash (NominalTyKey.hashList ts) (hash cs)))))
    | .builtin tag ts cs => mixHash 3 (mixHash (hash tag) (mixHash (NominalTyKey.hashList ts) (hash cs)))
    | .generic => 4

  def NominalTyKey.hash : NominalTyKey → UInt64
    | .int it ps => mixHash 1 (mixHash (hash it) (hash ps))
    | .bool => 2
    | .char => 3
    | .rawByte => 4
    | .never => 5
    | .str => 6
    | .ref m p => mixHash 7 (mixHash (hash m) (NominalTyKey.hash p))
    | .rawPtr m p => mixHash 8 (mixHash (hash m) (NominalTyKey.hash p))
    | .box p a => mixHash 9 (mixHash (NominalTyKey.hash p) (NominalTyKey.hashOpt a))
    | .nonNull p => mixHash 10 (NominalTyKey.hash p)
    | .dynMetadata p => mixHash 11 (NominalTyKey.hash p)
    | .vtablePtr tid => mixHash 12 (hash tid)
    | .fnDef k => mixHash 13 (FnDefKey.hash k)
    | .fnPtr abi ins out br =>
      mixHash 14 (mixHash (hash abi) (mixHash (NominalTyKey.hashList ins) (mixHash (NominalTyKey.hashOpt out) (hash br))))
    | .array e l => mixHash 15 (mixHash (NominalTyKey.hash e) (hash l))
    | .slice e => mixHash 16 (NominalTyKey.hash e)
    | .pattern b p => mixHash 17 (mixHash (NominalTyKey.hash b) (hash p))
    | .ptrMetadata p => mixHash 18 (NominalTyKey.hash p)
    | .dynTrait tid f u ru ruu ats as ata =>
      mixHash 19 (mixHash (hash tid) (mixHash (hash f) (mixHash (hash u) (mixHash (hash ru) (mixHash (hash ruu)
        (mixHash (hash ats) (mixHash (NominalTyKey.hashAssocList as) (NominalTyKey.hashAssocTraitArgs ata))))))))
    | .adt did ts cs => mixHash 20 (mixHash (hash did) (mixHash (NominalTyKey.hashList ts) (hash cs)))
    | .float n => mixHash 21 (hash n)
    | .unsupported m => mixHash 22 (hash m)
    | .unknown => 23

  def NominalTyKey.hashOpt : Option NominalTyKey → UInt64
    | none => 0
    | some k => mixHash 1 (NominalTyKey.hash k)

  def NominalTyKey.hashList : List NominalTyKey → UInt64
    | [] => 0
    | k :: ks => mixHash (NominalTyKey.hash k) (NominalTyKey.hashList ks)

  def NominalTyKey.hashAssocList : List (Nat × Nat × List Nat × Option NominalTyKey) → UInt64
    | [] => 0
    | (t, a, sp, v) :: rest =>
      mixHash (mixHash (hash t) (mixHash (hash a) (mixHash (hash sp) (NominalTyKey.hashOpt v))))
        (NominalTyKey.hashAssocList rest)

  def NominalTyKey.hashAssocTraitArgs : List (Option (List NominalTyKey × List Int)) → UInt64
    | [] => 0
    | none :: rest => mixHash 1 (NominalTyKey.hashAssocTraitArgs rest)
    | some (ts, cs) :: rest =>
      mixHash (mixHash 2 (mixHash (NominalTyKey.hashList ts) (hash cs))) (NominalTyKey.hashAssocTraitArgs rest)
end

instance : Hashable FnDefKey := ⟨FnDefKey.hash⟩
instance : Hashable NominalTyKey := ⟨NominalTyKey.hash⟩

mutual
  def FnDefKey.isConcrete : FnDefKey → Bool
    | .generic => false
    | .fun _ ts _ | .builtin _ ts _ => NominalTyKey.allConcrete ts
    | .trait _ _ sk ts _ =>
      (match sk with | some s => s.isConcrete | none => true) && NominalTyKey.allConcrete ts

  def NominalTyKey.isConcrete : NominalTyKey → Bool
    | .unknown | .unsupported _ => false
    | .int _ _ | .bool | .char | .rawByte | .never | .str | .vtablePtr _ | .float _ => true
    | .ref _ p | .rawPtr _ p | .nonNull p | .dynMetadata p | .array p _ | .slice p
    | .pattern p _ | .ptrMetadata p => p.isConcrete
    | .box p a? => p.isConcrete && match a? with | some a => a.isConcrete | none => true
    | .fnDef k => k.isConcrete
    | .fnPtr _ ins out? _ =>
      NominalTyKey.allConcrete ins && match out? with | some o => o.isConcrete | none => true
    | .dynTrait _ _ _ _ _ _ as ata =>
      NominalTyKey.allAssocConcrete as && NominalTyKey.allAssocTraitArgsConcrete ata
    | .adt _ ts _ => NominalTyKey.allConcrete ts

  def NominalTyKey.allConcrete : List NominalTyKey → Bool
    | [] => true
    | t :: rest => t.isConcrete && NominalTyKey.allConcrete rest

  def NominalTyKey.allAssocConcrete :
      List (Nat × Nat × List Nat × Option NominalTyKey) → Bool
    | [] => true
    | (_, _, _, v?) :: rest =>
      (match v? with | some v => v.isConcrete | none => false) &&
      NominalTyKey.allAssocConcrete rest

  def NominalTyKey.allAssocTraitArgsConcrete :
      List (Option (List NominalTyKey × List Int)) → Bool
    | [] => true
    | none :: rest => NominalTyKey.allAssocTraitArgsConcrete rest
    | some (ts, _) :: rest =>
      NominalTyKey.allConcrete ts && NominalTyKey.allAssocTraitArgsConcrete rest
end

inductive TraitArgKey where
  | impl (implId : Nat) (tyArgs : List NominalTyKey) (constArgs : List Int)
         (traitArgs : List (Option TraitArgKey))
  | builtin (traitId : Nat) (assocs : List (Nat × NominalTyKey))
  | dyn (traitId : Nat) (superPath : List Nat) (nonSelfArgs? : Option (List NominalTyKey × List Int))
  deriving Repr

instance : Inhabited TraitArgKey := ⟨.builtin 0 []⟩

mutual
  def TraitArgKey.beq : TraitArgKey → TraitArgKey → Bool
    | .impl i1 ts1 cs1 trs1, .impl i2 ts2 cs2 trs2 =>
      i1 == i2 && ts1 == ts2 && cs1 == cs2 && TraitArgKey.beqOptList trs1 trs2
    | .builtin t1 as1, .builtin t2 as2 => t1 == t2 && as1 == as2
    | .dyn t1 sp1 nsa1, .dyn t2 sp2 nsa2 => t1 == t2 && sp1 == sp2 && nsa1 == nsa2
    | _, _ => false

  def TraitArgKey.beqOpt : Option TraitArgKey → Option TraitArgKey → Bool
    | none, none => true
    | some a, some b => TraitArgKey.beq a b
    | _, _ => false

  def TraitArgKey.beqOptList : List (Option TraitArgKey) → List (Option TraitArgKey) → Bool
    | [], [] => true
    | a :: as, b :: bs => TraitArgKey.beqOpt a b && TraitArgKey.beqOptList as bs
    | _, _ => false
end

instance : BEq TraitArgKey := ⟨TraitArgKey.beq⟩

mutual
  def TraitArgKey.hash : TraitArgKey → UInt64
    | .impl iid ts cs trs =>
      mixHash 1 (mixHash (Hashable.hash iid) (mixHash (Hashable.hash ts) (mixHash (Hashable.hash cs) (TraitArgKey.hashOptList trs))))
    | .builtin tid as => mixHash 2 (mixHash (Hashable.hash tid) (Hashable.hash as))
    | .dyn tid sp nsa => mixHash 3 (mixHash (Hashable.hash tid) (mixHash (Hashable.hash sp) (Hashable.hash nsa)))

  def TraitArgKey.hashOpt : Option TraitArgKey → UInt64
    | none => 0
    | some k => mixHash 1 (TraitArgKey.hash k)

  def TraitArgKey.hashOptList : List (Option TraitArgKey) → UInt64
    | [] => 0
    | k :: ks => mixHash (TraitArgKey.hashOpt k) (TraitArgKey.hashOptList ks)
end

instance : Hashable TraitArgKey := ⟨TraitArgKey.hash⟩

/-- Strip trailing `none`s so entries with 0 clauses and entries whose clauses are all
    ignored marker/destruct traits normalize identically to `[]`. -/
def normTraitArgKeys (xs : List (Option TraitArgKey)) : List (Option TraitArgKey) :=
  (xs.reverse.dropWhile Option.isNone).reverse

abbrev DynTraitArgKey := List NominalTyKey × List Int

def normDynAssocArgKeys (xs : List (Option DynTraitArgKey)) : List (Option DynTraitArgKey) :=
  if xs.all Option.isNone then [] else xs

private def dynAssocArgKeysMatch (a b : List (Option DynTraitArgKey)) : Bool :=
  normDynAssocArgKeys a == normDynAssocArgKeys b

structure ResolvedTy where
  ty : Ty
  pointee : PointeeInfo
  isPointeeOnly : Bool := false
  /-- True ONLY for temporary Pass-1 cycle stubs inserted by `LayoutCompute.lean` (never for real
      `pointeeOnly` oracle entries, `R15-H1`). -/
  isCycleStub : Bool := false
  /-- Associated-type bindings of a `.TraitObject _` (`dyn Trait<Assoc = T>`, `R20-H2`), empty for
      all non-`dyn` types. Included in both `BEq ResolvedTy` and `ResolvedTy.beqExact`. -/
  dynAssocs : List (Nat × Nat × List Nat × Option NominalTyKey) := []
  /-- Statically certified `Destruct` witnesses for `.TraitObject _` associated types (`R20-H2`).
      Ignored in `BEq ResolvedTy` (matching `ResolvedTraitRef.Dyn`) and included in `beqExact`. -/
  dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo) := []
  /-- Non-Self trait generic argument keys parallel to `dynAssocs` for disambiguating diamond
      generic supertraits (`Base<u8>` vs `Base<u64>`, `R25-H3`). Empty means all `none`. -/
  dynAssocTraitArgs : List (Option DynTraitArgKey) := []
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

instance : BEq ResolvedTy where
  beq a b :=
    a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
    a.dynAssocs == b.dynAssocs &&
    dynAssocArgKeysMatch a.dynAssocTraitArgs b.dynAssocTraitArgs &&
    a.nominalKey == b.nominalKey &&
    a.isRawUnpin == b.isRawUnpin && a.isRawUnsafeUnpin == b.isRawUnsafeUnpin

def ResolvedTy.beqExact (a b : ResolvedTy) : Bool :=
  a.ty == b.ty && a.pointee == b.pointee && a.isPointeeOnly == b.isPointeeOnly &&
  a.dynAssocs == b.dynAssocs && a.dynAssocDestructs == b.dynAssocDestructs &&
  dynAssocArgKeysMatch a.dynAssocTraitArgs b.dynAssocTraitArgs &&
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

inductive ResolvedTraitRef where
  | Impl (implId : Nat) (tyArgs : List ResolvedTy) (constArgs : List Int)
      (traitArgs : List ResolvedTraitRef)
  | NoopDestruct
  /-- Concrete `core::marker::Destruct` clause projected out of an associated type of a `dyn Trait`
      whose drop glue cannot be statically certified (e.g., generic/opaque/boxed/unwitnessed ADT).
      Fails closed if ever dropped or queried by `needs_drop`. -/
  | UnknownDestruct
  /-- Non-marker, non-`Destruct` trait bound on a concrete associated type of a `dyn Trait`
      (`trait HasMagic { type Item: Magic; }` with `dyn HasMagic<Item = ConcreteTy>`, `R20-M1`).
      Charon's `DynPredicate` omits concrete `TraitImpl` witnesses for such bounds, so any method
      call, associated-type/const projection, or vtable lookup on it fails closed with an explicit
      `out-of-scope: dyn-assoc-trait-bound:` diagnostic. -/
  | UnsupportedDynAssocBound (traitId : Nat)
  | Builtin (traitId : Nat) (assocTypes : List (Nat × ResolvedTy) := []) (isCopyClone : Bool := false)
  | Dyn (traitId : Nat) (typeArgs : List ResolvedTy := []) (constArgs : List Int := [])
      (assocTypes : List (Nat × Nat × List Nat × Option NominalTyKey) := [])
      (assocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo) := [])
      (superPath : List Nat := [])
      (assocTraitArgs : List (Option DynTraitArgKey) := [])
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

def lookupDynAssocKey?
    (entries : List (Nat × Nat × List Nat × Option NominalTyKey))
    (argKeys : List (Option DynTraitArgKey))
    (tid aid : Nat) (superPath : List Nat) (queryArgs? : Option DynTraitArgKey) :
    Option NominalTyKey :=
  let valKeys := entries.map fun (_, _, _, nk?) => nk?.getD .unknown
  lookupDynAssocWithArgs? (· == ·) entries argKeys valKeys tid aid superPath queryArgs?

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
    | .Dyn tid1 ts1 cs1 as1 _ sp1 ak1 nsk1, .Dyn tid2 ts2 cs2 as2 _ sp2 ak2 nsk2 =>
      tid1 == tid2 && ts1 == ts2 && cs1 == cs2 && as1 == as2 && sp1 == sp2 &&
      dynAssocArgKeysMatch ak1 ak2 && nsk1 == nsk2
    | _, _ => false

  def ResolvedTraitRef.beqList : List ResolvedTraitRef → List ResolvedTraitRef → Bool
    | [], [] => true
    | a :: as, b :: bs => ResolvedTraitRef.beq a b && ResolvedTraitRef.beqList as bs
    | _, _ => false
end

mutual
  /-- Exact equality on `ResolvedTraitRef` including `Dyn.assocDestructs`, `Dyn.superPath`,
      and `Dyn.assocTraitArgs`, used for monomorphization keys, vtable caches, drop shims, and
      const-init caches. -/
  def ResolvedTraitRef.beqExact : ResolvedTraitRef → ResolvedTraitRef → Bool
    | .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2 =>
      id1 == id2 && resolvedTyListBeqExactAux ts1 ts2 && cs1 == cs2 && ResolvedTraitRef.beqListExact trs1 trs2
    | .NoopDestruct, .NoopDestruct => true
    | .UnknownDestruct, .UnknownDestruct => true
    | .UnsupportedDynAssocBound t1, .UnsupportedDynAssocBound t2 => t1 == t2
    | .Builtin tid1 as1 cc1, .Builtin tid2 as2 cc2 =>
      tid1 == tid2 && assocListBeqExactAux as1 as2 && cc1 == cc2
    | .Dyn tid1 ts1 cs1 as1 ad1 sp1 ak1 nsk1, .Dyn tid2 ts2 cs2 as2 ad2 sp2 ak2 nsk2 =>
      tid1 == tid2 && resolvedTyListBeqExactAux ts1 ts2 && cs1 == cs2 &&
      as1 == as2 && ad1 == ad2 && sp1 == sp2 &&
      dynAssocArgKeysMatch ak1 ak2 && nsk1 == nsk2
    | _, _ => false

  def ResolvedTraitRef.beqListExact : List ResolvedTraitRef → List ResolvedTraitRef → Bool
    | [], [] => true
    | a :: as, b :: bs => ResolvedTraitRef.beqExact a b && ResolvedTraitRef.beqListExact as bs
    | _, _ => false
end

instance : BEq ResolvedTraitRef := ⟨ResolvedTraitRef.beq⟩

structure OracleEntry where
  -- 4-field canonical lookup key:
  declId : Nat
  typeArgKeys : List NominalTyKey
  constArgs : List Int
  traitArgKeys : List (Option TraitArgKey) := []
  -- Non-key metadata / payload:
  name : String
  traitRefs : List TraitRefId := []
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
  /-- True ONLY for Pass-1 cycle-tainted scratch entries in `LayoutCompute.lean`. -/
  isCycleScratch : Bool := false
  deriving Repr

def OracleEntry.isFreezeExact (e : OracleEntry) : Bool := e.freezeExact?.getD e.markerTraitsExact
def OracleEntry.isUnpinExact (e : OracleEntry) : Bool := e.unpinExact?.getD e.markerTraitsExact
def OracleEntry.isUnsafeUnpinExact (e : OracleEntry) : Bool := e.unsafeUnpinExact?.getD e.markerTraitsExact

/-- Exact 4-field canonical key match for an `OracleEntry`. -/
def OracleEntry.matchesKey (e : OracleEntry) (declId : Nat)
    (typeArgKeys : List NominalTyKey) (constArgs : List Int)
    (traitArgKeys : List (Option TraitArgKey) := []) : Bool :=
  e.declId == declId &&
  e.typeArgKeys == typeArgKeys &&
  e.constArgs == constArgs &&
  normTraitArgKeys e.traitArgKeys == normTraitArgKeys traitArgKeys

structure LayoutOracle where
  entries : List OracleEntry
  deriving Repr

def LayoutOracle.lookup? (oracle : LayoutOracle) (declId : Nat)
    (typeArgKeys : List NominalTyKey) (constArgs : List Int)
    (traitArgKeys : List (Option TraitArgKey) := []) : Option OracleEntry :=
  oracle.entries.find? (·.matchesKey declId typeArgKeys constArgs traitArgKeys)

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
  hasPointeeOnly : Bool := false
  /-- Concrete 0-arg ADT IDs for which `rustc`/Charon emitted a positive `NoopDestruct` witness. -/
  noopDestructAdtIds : Array Nat := #[]
  /-- Full non-cycle `OracleEntry` records (including `pointeeOnly == true`) from `krate`'s
      `rustcOracle`, used by `checkRustcLayoutsCompat?` to verify layout and `PointeeInfo`
      compatibility of both concrete and `pointeeOnly` ADTs when type-erased `RawMemory` or
      CTFE-evaluated globals are materialized (`R74`). -/
  rustcOracleEntries : List OracleEntry := []
  deriving Repr

/-- Shared trait-clause classification: returns `true` iff `traitId` is one of the 11
    layout-irrelevant marker/destruct traits (`Destruct`, `Sized`, `MetaSized`, `PointeeSized`,
    `Copy`, `Freeze`, `Unpin`, `UnsafeUnpin`, `Send`, `Sync`, `Tuple`) that normalize to `none`
    in `OracleEntry.traitArgKeys`. -/
def PolyBundle.isIgnoredClauseTrait (bundle : PolyBundle) (traitId : Nat) : Bool :=
  match bundle.traits.find? (·.id == traitId) with
  | some td =>
    match td.langItem with
    | some "Destruct" | some "Sized" | some "MetaSized" | some "PointeeSized"
    | some "Copy" | some "Freeze" | some "Unpin" | some "UnsafeUnpin"
    | some "Send" | some "Sync" | some "Tuple" => true
    | _ => false
  | none => false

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
        | .Int _ _ | .Bool | .Char | .RawByte | .Str | .FnPtr _ _ _ _ | .Never | .VTablePtr _ | .Unsupported _ => false
        | .FnDef callee? =>
          match callee? with
          | none => false
          | some (.Fun fref) =>
            polyTyListMentionsTypeVar bundle vid fref.typeArgs fuel' ||
            polyTraitRefListMentionsTypeVar bundle vid fref.traitRefs fuel'
          | some (.Trait trId _ tArgs _ trArgs selfTy?) =>
            polyTraitRefMentionsTypeVar bundle vid trId fuel' ||
            polyTyListMentionsTypeVar bundle vid tArgs fuel' ||
            polyTraitRefListMentionsTypeVar bundle vid trArgs fuel' ||
            (match selfTy? with | some st => polyTyMentionsTypeVar bundle vid st fuel' | none => false)
          | some (.TraitConstInit trId _) => polyTraitRefMentionsTypeVar bundle vid trId fuel'
          | some (.StaticInitAddr _) => false
        | .Ref _ pt | .RawPtr _ pt | .Array pt _ | .Slice pt | .Pattern pt _
        | .PtrMetadata pt | .DynMetadata pt =>
          polyTyMentionsTypeVar bundle vid pt fuel'
        | .Box pt alloc? =>
          polyTyMentionsTypeVar bundle vid pt fuel' ||
          match alloc? with
          | some a => polyTyMentionsTypeVar bundle vid a fuel'
          | none => false
        | .DynTrait _ assocs _ _ aargs _ _ _ =>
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
        | .TypeVar _ _ | .Int _ _ | .Bool | .Char | .RawByte | .Str | .Ref _ _ | .RawPtr _ _
        | .FnDef _ | .FnPtr _ _ _ _ | .Never | .DynTrait .. | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _ => false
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
        | .Int _ _ | .Bool | .Char | .RawByte | .Str | .Ref _ _ | .RawPtr _ _
        | .FnDef _ | .FnPtr _ _ _ _ | .Never | .DynTrait .. | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _ | .Unsupported _ => false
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

/-- Apply a `PrimPattern` to a lowered base `Ty` without ever nesting `.PatternedPrim`
    inside `.PatternedPrim` (e.g. `NonZero<char>` merges excluded integer ranges with
    `IntType.charType`'s base `.Int IntType.U32`). -/
def applyPrimPattern (baseTy : MiniRust.Ty) (pp : PrimPattern) : MiniRust.Ty :=
  match baseTy, pp with
  | .PatternedPrim innerBase (.PatternedInt bNiches), .PatternedInt pNiches =>
    .PatternedPrim innerBase (.PatternedInt (mergeIntervals (bNiches ++ pNiches)))
  | _, _ => .PatternedPrim baseTy pp

end MiniRust.Poly
