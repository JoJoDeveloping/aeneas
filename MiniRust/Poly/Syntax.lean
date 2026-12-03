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
  | PtrNoProvenance (addr : Int)
  | GlobalRef (declId : Nat) (typeArgs : List PolyTyId) (constArgs : List PolyConst)
  | VTablePtr (globalId : Nat) (traitId : Nat)
      (typeArgs : List PolyTyId) (constArgs : List PolyConst) (traitRefs : List TraitRefId)
  | TraitVTablePtr (traitRef : TraitRefId) (traitId : Nat)
  | TraitConst (traitRef : TraitRefId) (constId : Nat)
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
    | .TraitFnPtr tr mid ts cs trs =>
      mixHash 7 (mixHash (hash tr) (mixHash (hash mid) (mixHash (hash ts) (mixHash (hashPolyConstList cs) (hash trs)))))
    | .PtrNoProvenance a => mixHash 8 (hash a)
    | .GlobalRef did ts cs =>
      mixHash 9 (mixHash (hash did) (mixHash (hash ts) (hashPolyConstList cs)))
    | .VTablePtr gid tid ts cs trs =>
      mixHash 10 (mixHash (hash gid) (mixHash (hash tid) (mixHash (hash ts) (mixHash (hashPolyConstList cs) (hash trs)))))
    | .TraitVTablePtr tr tid => mixHash 11 (mixHash (hash tr) (hash tid))
    | .TraitConst tr cid => mixHash 14 (mixHash (hash tr) (hash cid))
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
  | DynTrait (traitId : Nat)
  | PtrMetadata (pointee : PolyTyId)
  | Pattern (base : PolyTyId) (pat : Option PrimPattern := none)
  | TypeVar (depth : Nat) (id : Nat)
  | TraitType (traitRef : TraitRefId) (assocId : Nat) (typeArgs : List PolyTyId)
  | Unsupported (msg : String)
  deriving Repr, BEq, Hashable

inductive PolyTraitRefDef where
  | TraitImpl (implId : Nat) (traitId : Nat)
      (typeArgs : List PolyTyId) (constArgs : List PolyConst) (traitRefs : List TraitRefId)
  | Clause (depth : Nat) (clauseId : Nat) (traitId : Nat)
  | ParentClause (base : TraitRefId) (clauseId : Nat) (traitId : Nat)
  | SelfId (traitId : Nat)
  | BuiltinOrAuto (traitId : Nat) (isNoopDestruct : Bool)
      (parentTraitRefs : List TraitRefId := []) (assocTypes : List (Nat × PolyTyId) := [])
      (pointeeSelfTy? : Option PolyTyId := none)
  | ItemClause (base : TraitRefId) (assocId : Nat) (clauseId : Nat) (traitId : Nat)
  | Dyn (traitId : Nat) (typeArgs : List PolyTyId := []) (constArgs : List PolyConst := [])
  | Unsupported (msg : String)
  deriving Repr, BEq, Hashable

inductive PolyCallee where
  | Fun (funRef : PolyFunRef)
  | Trait (traitRef : TraitRefId) (methodId : Nat)
      (typeArgs : List PolyTyId) (constArgs : List PolyConst) (traitRefs : List TraitRefId)
  | TraitConstInit (traitRef : TraitRefId) (constId : Nat)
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

structure PolyAdtDecl where
  id : Nat
  name : String
  numTypeVars : Nat
  numConstVars : Nat
  numTraitClauses : Nat
  isUnsafeCell : Bool
  isBox : Bool
  isPhantomPinned : Bool := false
  ptrMetadata : Option PolyPtrMetadata := none
  repr : ReprOptions := {}
  enumDiscrTy : Option IntType := none
  kind : PolyAdtKind
  deriving Repr, BEq

structure PolyTraitMethodSig where
  inputs : List PolyTyId
  output : PolyTyId
  abi : CallingConvention := .Rust
  deriving Repr, BEq

structure PolyTraitDecl where
  id : Nat
  name : String
  methods : List String
  vtableMethodSlots : Option (List Nat) := none
  methodSigs : List (Option PolyTraitMethodSig) := []
  vtableMethodMap : List (Nat × Nat) := []
  deriving Repr, BEq

structure PolyTraitImpl where
  id : Nat
  name : String
  traitId : Nat
  numTypeVars : Nat
  numConstVars : Nat
  numTraitClauses : Nat
  implTypeArgs : List PolyTyId
  impliedTraitRefs : List TraitRefId := []
  types : List (Nat × PolyTyId) := []
  typeClauses : List (Nat × List TraitRefId) := []
  consts : List (Nat × PolyGlobalRef) := []
  methods : List (Nat × PolyFunRef)
  vtableGlobalId : Option Nat := none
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
  initFun? : Option Nat := none
  initTypeArgs : List PolyTyId := []
  initConstArgs : List PolyConst := []
  initTraitRefs : List TraitRefId := []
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
  | ConstructWidePointer (ptrTy : PolyTyId)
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
    | GetDiscriminant (place : PolyPlaceExpr)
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
  promotedLocal? : Option (Nat × PolyTyId) := none
  deriving Repr

structure ResolvedTy where
  ty : Ty
  pointee : PointeeInfo
  isPointeeOnly : Bool := false
  deriving Repr, BEq

inductive ResolvedTraitRef where
  | Impl (implId : Nat) (tyArgs : List ResolvedTy) (constArgs : List Int)
      (traitArgs : List ResolvedTraitRef)
  | NoopDestruct
  | Builtin (traitId : Nat) (assocTypes : List (Nat × ResolvedTy) := [])
  | Dyn (traitId : Nat) (typeArgs : List ResolvedTy := []) (constArgs : List Int := [])
  deriving Repr, BEq

structure OracleEntry where
  declId : Nat
  name : String
  typeArgs : List Ty
  typeArgPointees : List PointeeInfo := []
  typeArgPointeeOnly : List Bool := []
  constArgs : List Int
  traitRefs : List TraitRefId := []
  resolvedTraitArgs : List ResolvedTraitRef := []
  monoTy : Ty
  pointeeInfo : Option PointeeInfo
  markerTraitsExact : Bool
  pointeeOnly : Bool := false
  deriving Repr

mutual
  /-- Structural compatibility allowing `rustc`'s concrete `NoopDestruct` simplification to match
      a polymorphic `core::marker::Destruct` glue `TraitImpl` at the same positional clause index.
      (A `NoopDestruct` witness only ever inhabits a `core::marker::Destruct` clause, which carries
      no associated types.) -/
  def ResolvedTraitRef.destructCompat : ResolvedTraitRef → ResolvedTraitRef → Bool
    | .NoopDestruct, .NoopDestruct => true
    | .NoopDestruct, .Impl _ _ _ _ => true
    | .Impl _ _ _ _, .NoopDestruct => true
    | .NoopDestruct, .Builtin _ => true
    | .Builtin _, .NoopDestruct => true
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

/-- Exact key match for an `OracleEntry` against `(declId, typeArgs, constArgs,
    typeArgPointees, resolvedTraitArgs, typeArgPointeeOnly)`. Empty `typeArgPointees` /
    `resolvedTraitArgs` on either side act as wildcards only for legacy `.poly.json` bundles
    that omit them; an omitted `typeArgPointeeOnly` means "all args are full by-value types"
    (never matching a `true` pointee-only placeholder argument). -/
def OracleEntry.matchesKey (e : OracleEntry) (declId : Nat)
    (typeArgs : List Ty) (constArgs : List Int)
    (typeArgPointees : List PointeeInfo := [])
    (traitArgs : List ResolvedTraitRef := [])
    (typeArgPointeeOnly : List Bool := []) : Bool :=
  e.declId == declId &&
  e.typeArgs == typeArgs &&
  e.constArgs == constArgs &&
  (e.typeArgPointees.isEmpty || typeArgPointees.isEmpty || e.typeArgPointees == typeArgPointees) &&
  (e.resolvedTraitArgs.isEmpty || traitArgs.isEmpty || e.resolvedTraitArgs == traitArgs) &&
  pointeeOnlyFlagsMatch e.typeArgPointeeOnly typeArgPointeeOnly

/-- Secondary key match permitting `NoopDestruct` ↔ `Destruct` glue `TraitImpl` equivalence. -/
def OracleEntry.matchesKeyDestructCompat (e : OracleEntry) (declId : Nat)
    (typeArgs : List Ty) (constArgs : List Int)
    (typeArgPointees : List PointeeInfo := [])
    (traitArgs : List ResolvedTraitRef := [])
    (typeArgPointeeOnly : List Bool := []) : Bool :=
  e.declId == declId &&
  e.typeArgs == typeArgs &&
  e.constArgs == constArgs &&
  (e.typeArgPointees.isEmpty || typeArgPointees.isEmpty || e.typeArgPointees == typeArgPointees) &&
  (e.resolvedTraitArgs.isEmpty || traitArgs.isEmpty ||
    (e.resolvedTraitArgs.length == traitArgs.length &&
      (e.resolvedTraitArgs.zip traitArgs).all (fun (a, b) => a.destructCompat b))) &&
  pointeeOnlyFlagsMatch e.typeArgPointeeOnly typeArgPointeeOnly

structure LayoutOracle where
  entries : List OracleEntry
  deriving Repr

def LayoutOracle.lookup? (oracle : LayoutOracle) (declId : Nat)
    (typeArgs : List Ty) (constArgs : List Int)
    (typeArgPointees : List PointeeInfo := [])
    (traitArgs : List ResolvedTraitRef := [])
    (typeArgPointeeOnly : List Bool := []) : Option OracleEntry :=
  match oracle.entries.find? (fun e => e.matchesKey declId typeArgs constArgs typeArgPointees traitArgs typeArgPointeeOnly) with
  | some e => some e
  | none =>
    let compat := oracle.entries.filter fun e =>
      e.matchesKeyDestructCompat declId typeArgs constArgs typeArgPointees traitArgs typeArgPointeeOnly
    match compat with
    | e :: rest =>
      if rest.all (fun o => o.monoTy == e.monoTy && o.pointeeInfo == e.pointeeInfo) then some e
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
  startFn : Option Nat
  deriving Repr

mutual
  /-- Returns `true` if `PolyTyId` may contain `TypeVar 0 vid` by value (not solely behind
      `&`, `Box`, `*const`/`*mut`, or `PtrMetadata`). Conservative (`true`) on `TraitType`,
      non-`UnsafeCell` opaque ADTs, or fuel exhaustion so infinite-size by-value cycles are
      never accepted. -/
  def tyUsesTypeVarByValue (bundle : PolyBundle) (vid : Nat) (id : PolyTyId)
      (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      if h : id < bundle.polyTypes.size then
        match bundle.polyTypes[id] with
        | .TypeVar d v => d == 0 && v == vid
        | .Int _ | .Bool | .Char | .RawByte | .Ref _ _ | .Box _ _ | .RawPtr _
        | .FnDef | .FnPtr | .Never | .DynTrait _ | .PtrMetadata _ | .Unsupported _ => false
        | .Array e _ | .Slice e | .Pattern e _ =>
          tyUsesTypeVarByValue bundle vid e fuel'
        | .TraitType _ _ _ => true
        | .Adt declId tArgs _ _ =>
          match bundle.adts.find? (·.id == declId) with
          | none => true
          | some adt => tyArgListUsesByValue bundle adt vid tArgs 0 fuel'
      else true
  termination_by structural fuel

  def tyArgListUsesByValue (bundle : PolyBundle) (adt : PolyAdtDecl) (vid : Nat)
      (tArgs : List PolyTyId) (argIdx : Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match tArgs with
      | [] => false
      | t :: rest =>
        (adtUsesTypeVarByValue bundle adt argIdx fuel' && tyUsesTypeVarByValue bundle vid t fuel') ||
        tyArgListUsesByValue bundle adt vid rest (argIdx + 1) fuel'
  termination_by structural fuel

  def tyListUsesTypeVarByValue (bundle : PolyBundle) (vid : Nat)
      (ids : List PolyTyId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ids with
      | [] => false
      | i :: rest =>
        tyUsesTypeVarByValue bundle vid i fuel' ||
        tyListUsesTypeVarByValue bundle vid rest fuel'
  termination_by structural fuel

  def variantListUsesTypeVarByValue (bundle : PolyBundle) (vid : Nat)
      (vs : List (String × Int × List PolyTyId)) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match vs with
      | [] => false
      | (_, _, fs) :: rest =>
        tyListUsesTypeVarByValue bundle vid fs fuel' ||
        variantListUsesTypeVarByValue bundle vid rest fuel'
  termination_by structural fuel

  /-- Returns `true` if `adt` may contain its own type parameter `paramIdx` by value. -/
  def adtUsesTypeVarByValue (bundle : PolyBundle) (adt : PolyAdtDecl) (paramIdx : Nat)
      (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      if adt.isBox then false
      else if adt.isUnsafeCell then paramIdx == 0
      else match adt.kind with
      | .Struct fs | .Union fs => tyListUsesTypeVarByValue bundle paramIdx fs fuel'
      | .Enum vs => variantListUsesTypeVarByValue bundle paramIdx vs fuel'
      | .Alias inner => tyUsesTypeVarByValue bundle paramIdx inner fuel'
      | .Opaque => true
  termination_by structural fuel
end

end MiniRust.Poly
