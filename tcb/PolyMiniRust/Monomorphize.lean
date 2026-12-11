import PolyMiniRust.Syntax

namespace MiniRust.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty CallingConvention BbKind
  IntUnOp IntBinOp IntBinOpWithOverflow RelOp UnOp BinOp CastOp Constant
  PlaceExpr ValueExpr ArgumentExpr Statement Terminator BasicBlock Function
  Global Relocation VTable Program FnName GlobalName TraitName TraitMethodName
  LocalName BbName Offset Target)

structure MonoEnv where
  tyArgs : List ResolvedTy
  constArgs : List Int
  traitArgs : List ResolvedTraitRef
  selfTraitRef? : Option ResolvedTraitRef := none
  /-- Per-`traitArgs` recursive `BuiltinOrAuto` supertrait witness trees (`R43-C3-1`, `R43C2-1`,
      `R44-C3-1`, `R44C2-3`), preserving `rustc`/Charon's exact supertrait witnesses across
      `.TraitImpl`, `.Clause`, `.ParentClause`, and `.ItemClause` boundaries. -/
  traitArgParents : List TraitParentWitness := []
  deriving Repr

def normTraitArgParents (ps : List TraitParentWitness) : List TraitParentWitness :=
  TraitParentWitness.normList ps

def appendTraitArgParents (n1 : Nat) (p1 : List TraitParentWitness)
    (n2 : Nat) (p2 : List TraitParentWitness) : List TraitParentWitness :=
  if p1.isEmpty && p2.isEmpty then []
  else normTraitArgParents (((List.range n1).map (p1.getD · .empty)) ++ ((List.range n2).map (p2.getD · .empty)))

private def resolvedTyListBeqExact : List ResolvedTy → List ResolvedTy → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beqExact b && resolvedTyListBeqExact as bs
  | _, _ => false

private def optResolvedTraitRefBeqExact : Option ResolvedTraitRef → Option ResolvedTraitRef → Bool
  | none, none => true
  | some a, some b => a.beqExact b
  | _, _ => false

/-- Exact equality on `MonoEnv` including `ResolvedTy.nicheTree`, `poTree`, and
    `traitArgParents` (`R15-H2`, `R16-H1`, `R16-H3`, `R43-C3-1`, `R44-C3-1`), preventing cache collisions
    across `MonoKey`, `VTableMonoKey`, `synthVTables`, `constInitCaches`, and static dependency graphs. -/
instance : BEq MonoEnv where
  beq a b :=
    resolvedTyListBeqExact a.tyArgs b.tyArgs &&
    a.constArgs == b.constArgs &&
    ResolvedTraitRef.beqListExact a.traitArgs b.traitArgs &&
    optResolvedTraitRefBeqExact a.selfTraitRef? b.selfTraitRef? &&
    TraitParentWitness.beqListExact a.traitArgParents b.traitArgParents

def mkName (n : Nat) : Specr.Name := ⟨UInt32.ofNat n⟩

def unitTy : Ty :=
  .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none

def neverTy : Ty :=
  .Enum SpecMap.empty { signed := .Unsigned, size := Size.fromBytesConst 1 }
    .Invalid Size.ZERO Align.ONE

def rawByteTy : Ty :=
  .Union [] [(Size.ZERO, Size.fromBytesConst 1)] (Size.fromBytesConst 1) Align.ONE

def getPolyTy? (bundle : PolyBundle) (id : PolyTyId) : Except String PolyTyDef :=
  if h : id < bundle.polyTypes.size then return bundle.polyTypes[id]
  else throw s!"invalid PolyTyId {id}"

def getTraitRefDef? (bundle : PolyBundle) (id : TraitRefId) : Except String PolyTraitRefDef :=
  if h : id < bundle.traitRefs.size then return bundle.traitRefs[id]
  else throw s!"invalid TraitRefId {id}"

def findAdt? (bundle : PolyBundle) (id : Nat) : Except String PolyAdtDecl :=
  match bundle.adts.find? (·.id == id) with
  | some a => return a
  | none => throw s!"missing PolyAdtDecl {id}"

def findFun? (bundle : PolyBundle) (id : Nat) : Except String PolyFunction :=
  match bundle.functions.find? (·.id == id) with
  | some f => return f
  | none => throw (bundle.formatMissingFunError id)

def findTraitImpl? (bundle : PolyBundle) (id : Nat) : Except String PolyTraitImpl :=
  match bundle.traitImpls.find? (·.id == id) with
  | some ti => return ti
  | none => throw s!"missing PolyTraitImpl {id}"

def insertMonoCellInterval (c : Offset × Size) : List (Offset × Size) → List (Offset × Size)
  | [] => [c]
  | x :: xs =>
    if c.1.raw < x.1.raw || (c.1.raw == x.1.raw && c.2.raw ≤ x.2.raw) then
      c :: x :: xs
    else
      x :: insertMonoCellInterval c xs

def coalesceMonoCellIntervals : List (Offset × Size) → List (Offset × Size)
  | [] => []
  | [c] => [c]
  | c1 :: c2 :: rest =>
    if c2.1.raw ≤ c1.1.raw + c1.2.raw then
      let merged : Offset × Size :=
        (⟨c1.1.raw⟩, ⟨max (c1.1.raw + c1.2.raw) (c2.1.raw + c2.2.raw) - c1.1.raw⟩)
      coalesceMonoCellIntervals (merged :: rest)
    else
      c1 :: coalesceMonoCellIntervals (c2 :: rest)
termination_by l => l.length

def arrayUnsafeCells (elemSize : Size) (count : Nat)
    (elemCells : List (Offset × Size)) : List (Offset × Size) :=
  Id.run do
    let mut out : List (Offset × Size) := []
    for i in [0:count] do
      let base : Size := ⟨i * elemSize.raw⟩
      for (co, cs) in elemCells do
        if cs.raw != 0 then
          out := out ++ [(base + co, cs)]
    return coalesceMonoCellIntervals (out.foldr insertMonoCellInterval [])

private def scalarResolved? (T : Type) [Target T] (ty : Ty) (inhabited : Bool := true) :
    Except String ResolvedTy := do
  let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
  return {
    ty
    pointee := {
      layout
      inhabited
      unsafe_cells := .Sized []
      freeze := true
      unpin := true
    }
  }

private def decodeTargetInt? (T : Type) [Target T] (bytes : List (Option UInt8)) (ty : Ty) :
    Except String Int := do
  let mut bs : List UInt8 := []
  for ob in bytes do
    match ob with
    | some b => bs := bs ++ [b]
    | none => throw "TraitConst global contains uninit bytes"
  let rawNat : Nat := match Target.endianness T with
    | .LittleEndian => bs.foldr (fun b acc => b.toNat + 256 * acc) 0
    | .BigEndian => bs.foldl (fun acc b => 256 * acc + b.toNat) 0
  let decodeInt (it : IntType) : Except String Int := do
    if bs.length != it.size.bytes.toNat then
      throw s!"TraitConst byte length {bs.length} != expected {it.size.bytes.toNat} for {repr it}"
    let bits := 8 * it.size.bytes.toNat
    if it.signed == .Signed && bits > 0 then
      let half := 1 <<< (bits - 1)
      let twoPow := 1 <<< bits
      if rawNat ≥ half then return Int.ofNat rawNat - Int.ofNat twoPow
      else return Int.ofNat rawNat
    else
      return Int.ofNat rawNat
  match ty with
  | .Int it => decodeInt it
  | .PatternedPrim (.Int it) (.PatternedInt niches) =>
    let v ← decodeInt it
    if let some (lo, hi) := niches.find? (fun (lo, hi) => lo ≤ v && v < hi) then
      throw s!"TraitConst decoded value {v} falls in forbidden niche [{lo}, {hi}) for {repr ty}"
    return v
  | .Bool =>
    if bs.length != 1 then
      throw s!"TraitConst byte length {bs.length} != expected 1 for Bool"
    if rawNat > 1 then
      throw s!"TraitConst invalid Bool byte value {rawNat}"
    return Int.ofNat rawNat
  | _ => throw s!"non-integer TraitConst target type {repr ty}"

def evalSizedTypePropInt? (T : Type) [Target T] (name : String)
    (implTys : List ResolvedTy) (expectedTy : Ty) : Option Int :=
  match implTys with
  | rSelf :: _ =>
    match rSelf.pointee.layout with
    | .Sized sz al =>
      let isUsize : Bool := match expectedTy with
        | .Int it => it.signed == .Unsigned && it.size == Target.ptrSize T
        | _ => false
      match name with
      | "core::mem::SizedTypeProperties::SIZE" => if isUsize then some sz.bytes else none
      | "core::mem::SizedTypeProperties::ALIGN" => if isUsize then some al.bytes else none
      | "core::mem::SizedTypeProperties::IS_ZST" =>
        if expectedTy == .Bool then some (if sz.bytes == 0 then 1 else 0) else none
      | "core::mem::SizedTypeProperties::MAX_SLICE_LEN" =>
        if isUsize then
          let bits := (Target.ptrSize T).bytes.toNat * 8
          let isizeMax : Int := Int.ofNat ((1 <<< (bits - 1)) - 1)
          let usizeMax : Int := Int.ofNat ((1 <<< bits) - 1)
          some (if sz.bytes == 0 then usizeMax else isizeMax / sz.bytes)
        else none
      | _ => none
    | _ => none
  | [] => none

/-- Non-`Destruct` builtin/auto marker traits with no associated types or vtable methods.
    When projected out of a `.Dyn` trait reference via `ParentClause` / `ItemClause` (e.g.
    `PollLike : MetaSized` inside `fn rc_val(self: Rc<Self>)`), they resolve to `.Builtin tid []`
    matching `TraitRefKind::BuiltinOrAuto` in `rustc`'s layout oracle. -/
private def isDynBuiltinMarkerTrait (bundle : PolyBundle) (tid : Nat) : Bool :=
  match bundle.traits.find? (·.id == tid) with
  | some td =>
    match td.langItem with
    | some "Sized" | some "MetaSized" | some "PointeeSized"
    | some "Copy" | some "Unpin" | some "UnsafeUnpin"
    | some "Freeze" | some "Send" | some "Sync" => true
    | _ => false
  | none => false

private def isDestructTraitDecl (bundle : PolyBundle) (tid : Nat) : Bool :=
  match bundle.traits.find? (·.id == tid) with
  | some td => td.langItem == some "Destruct"
  | none => false

private def isCopyTraitDecl (bundle : PolyBundle) (tid : Nat) : Bool :=
  match bundle.traits.find? (·.id == tid) with
  | some td => td.langItem == some "Copy"
  | none => false

/-- Unwrap 0-arg `PolyAdtKind.Alias` chains to the underlying `PolyTyId`. -/
private def unwrapPolyAlias0 (bundle : PolyBundle) (id : PolyTyId) (fuel : Nat := 16) : PolyTyId :=
  match fuel with
  | 0 => id
  | fuel' + 1 =>
    match getPolyTy? bundle id with
    | .ok (.Adt declId [] [] _) =>
      match findAdt? bundle declId with
      | .ok adt =>
        match adt.kind with
        | .Alias inner =>
          if adt.numTypeVars == 0 && adt.numConstVars == 0 then unwrapPolyAlias0 bundle inner fuel'
          else id
        | _ => id
      | .error _ => id
    | _ => id

/-- True iff a resolved `MiniRust.Ty` is guaranteed by the Rust language itself to have no `Drop`
    implementation (strictly primitives, non-`Box` pointers, fn/vtable pointers, or arrays thereof /
    zero-length arrays; never structs, enums, unions, tuples, `Box`, or `TraitObject`). -/
private def isPrimNoDropTy : Ty → Bool
  | .Int _ | .Bool | .Ptr (.Ref _ _) | .Ptr (.Raw _) | .Ptr .FnPtr | .Ptr (.VTablePtr _) => true
  | .PatternedPrim inner _ => isPrimNoDropTy inner
  | .Array e n => n == 0 || isPrimNoDropTy e
  | _ => false

/-- True iff a `PolyTyId` (whose free `TypeVar`s are checked separately via `tArgs`) may
    syntactically contain a `PolyAdtDecl` with `isCoroutine == true` by value (`R41D-C1`,
    including `Copy` coroutines or structs/enums wrapping them under `#![feature(coroutine_clone)]`). -/
private def polyTyMayContainCoroutine (bundle : PolyBundle) (id : PolyTyId) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match getPolyTy? bundle id with
    | .ok (.Int _) | .ok .Bool | .ok .Char | .ok .RawByte | .ok (.Ref _ _) | .ok (.RawPtr _)
    | .ok .FnDef | .ok .FnPtr | .ok .Never | .ok (.PtrMetadata _)
    | .ok (.DynMetadata _) | .ok (.VTablePtr _) | .ok (.TypeVar _ _) => false
    | .ok (.Pattern base _) | .ok (.Slice base) => polyTyMayContainCoroutine bundle base fuel'
    | .ok (.Array elem count) =>
      match count with
      | .Int 0 _ => false
      | _ => polyTyMayContainCoroutine bundle elem fuel'
    | .ok (.Adt declId tArgs _ _) =>
      match findAdt? bundle declId with
      | .ok adt =>
        if adt.isCoroutine then true
        else if adt.isPhantomData then false
        else
          tArgs.any (fun t => polyTyMayContainCoroutine bundle t fuel') ||
          match adt.kind with
          | .Alias inner => polyTyMayContainCoroutine bundle inner fuel'
          | .Struct fs => fs.any (fun f => polyTyMayContainCoroutine bundle f fuel')
          | .Enum vs => vs.any (fun (_, _, fs) => fs.any (fun f => polyTyMayContainCoroutine bundle f fuel'))
          | .Union _ | .Opaque => false
      | .error _ => true
    | _ => true

private def adtMayContainCoroutine (bundle : PolyBundle) (declId : Nat) : Bool :=
  match findAdt? bundle declId with
  | .ok adt =>
    if adt.isCoroutine then true
    else if adt.isPhantomData then false
    else
      match adt.kind with
      | .Alias inner => polyTyMayContainCoroutine bundle inner
      | .Struct fs => fs.any (fun f => polyTyMayContainCoroutine bundle f)
      | .Enum vs => vs.any (fun (_, _, fs) => fs.any (fun f => polyTyMayContainCoroutine bundle f))
      | .Union _ | .Opaque => false
  | .error _ => true

/-- Look up a statically certified `core::marker::Destruct` witness for a 0-arg ADT by nominal
    `declId` (never by structural `ResolvedTy`): concrete 0-arg `Destruct` `TraitImpl`, rustc-emitted
    `NoopDestruct` witness (`bundle.noopDestructAdtIds`), or positive 0-arg `Copy` impl (excluding
    coroutines / coroutine-containing ADTs, which unconditionally require drop in `rustc` even when
    `Copy`, `R41D-C1`).
    Returns `.unknown` (fail-closed if dropped/queried) whenever no positive witness exists. -/
private def resolveConcreteAdt0Destruct (bundle : PolyBundle) (declId : Nat) : AssocDestructInfo :=
  let matchesDecl (cand : PolyTraitImpl) : Bool :=
    !cand.isNegative && cand.numTypeVars == 0 && cand.numConstVars == 0 && cand.numTraitClauses == 0 &&
    match cand.implTypeArgs[0]? with
    | some p =>
      match getPolyTy? bundle (unwrapPolyAlias0 bundle p) with
      | .ok (.Adt cid [] [] _) => cid == declId
      | _ => false
    | none => false
  match bundle.traitImpls.find? (fun c => isDestructTraitDecl bundle c.traitId && matchesDecl c) with
  | some cand => .concreteImpl cand.id
  | none =>
    if bundle.noopDestructAdtIds.contains declId then .noop
    else if !adtMayContainCoroutine bundle declId &&
        bundle.traitImpls.any (fun c => isCopyTraitDecl bundle c.traitId && matchesDecl c) then .noop
    else .unknown

def normRawMarker? (unpin : Bool) : Option Bool → Option Bool
  | some b => if b == unpin then none else some b
  | none => none

private def normBoxAllocKey? (bundle : PolyBundle) (allocKey : NominalTyKey) : Option NominalTyKey :=
  match allocKey with
  | .adt declId [] [] =>
    match bundle.adts.find? (·.id == declId) with
    | some adt => if adt.isGlobalAlloc then none else some allocKey
    | none => some allocKey
  | _ => some allocKey

mutual
  private inductive SyntacticTyClosure where
    | mk (tyArgs : List SyntacticTyClosure) (trArgs : List SyntacticTrClosure) (pid : PolyTyId)
    | resolved (r : ResolvedTy)

  private inductive SyntacticTrClosure where
    | mk (tyArgs : List SyntacticTyClosure) (trArgs : List SyntacticTrClosure) (trId : TraitRefId)
    | resolved (r : ResolvedTraitRef)
end

mutual
  private def lookupSynDynAssoc (bundle : PolyBundle) :
      Nat → SyntacticTyClosure → Option Nat → Nat → Option SyntacticTyClosure
    | 0, _, _, _ => none
    | _, .resolved r, wantTid?, assocId =>
      let exact? := match wantTid? with
        | some wantTid => r.dynAssocs.find? (fun (trTid, aid, _, _) => trTid == wantTid && aid == assocId)
        | none => none
      let found? := exact? <|> r.dynAssocs.find? (fun (_, aid, _, _) => aid == assocId)
      match found? with
      | some (_, _, _, some dv) => some (.resolved dv.toResolvedTy)
      | _ => none
    | fuel + 1, .mk tyArgs trArgs pid, wantTid?, assocId =>
      match bundle.polyTypes[pid]? with
      | some (.TypeVar 0 idx) =>
        match tyArgs[idx]? with
        | some c => lookupSynDynAssoc bundle fuel c wantTid? assocId
        | none => none
      | some (.TraitType trId projAssocId gatTyIds _ gatTrIds) =>
        let gatTys := gatTyIds.map (.mk tyArgs trArgs)
        let gatTrs := gatTrIds.map (.mk tyArgs trArgs)
        match resolveSynTraitType bundle fuel (.mk tyArgs trArgs trId) projAssocId gatTys gatTrs none with
        | some c => lookupSynDynAssoc bundle fuel c wantTid? assocId
        | none => none
      | some (.Adt declId argIds _ trArgIds) =>
        match bundle.adts.find? (·.id == declId) with
        | some adt =>
          match adt.kind with
          | .Alias inner =>
            lookupSynDynAssoc bundle fuel
              (.mk (argIds.map (.mk tyArgs trArgs)) (trArgIds.map (.mk tyArgs trArgs)) inner)
              wantTid? assocId
          | _ => none
        | none => none
      | some (.DynTrait _ polyAssocs _ _ _) =>
        let exact? := match wantTid? with
          | some wantTid =>
            polyAssocs.find? (fun (trTid, aid, _, v?) => trTid == wantTid && aid == assocId && v?.isSome)
          | none => none
        let found? := exact? <|> polyAssocs.find? (fun (_, aid, _, v?) => aid == assocId && v?.isSome)
        match found? with
        | some (_, _, _, some assocPid) => some (.mk tyArgs trArgs assocPid)
        | _ => none
      | _ => none

  private def resolveSynTraitType (bundle : PolyBundle) :
      Nat → SyntacticTrClosure → Nat → List SyntacticTyClosure → List SyntacticTrClosure → Option Nat → Option SyntacticTyClosure
    | 0, _, _, _, _, _ => none
    | _ + 1, .resolved rTr, assocId, gatTys, gatTrs, wantTid? =>
      match rTr with
      | .Impl implId implTys _ implTrs =>
        match bundle.traitImpls.find? (·.id == implId) with
        | some timpl =>
          match timpl.types.find? (fun p => p.1 == assocId) with
          | some (_, assocPid) =>
            some (.mk (implTys.map .resolved ++ gatTys) (implTrs.map .resolved ++ gatTrs) assocPid)
          | none => none
        | none => none
      | .Builtin _ assocTypes _ =>
        (assocTypes.find? (fun p => p.1 == assocId)).map (fun p => .resolved p.2)
      | .Dyn tid _ _ dynAssocs .. =>
        let effTid := wantTid?.getD tid
        let found? :=
          dynAssocs.find? (fun (trTid, aid, _, _) => trTid == effTid && aid == assocId) <|>
          dynAssocs.find? (fun (_, aid, _, _) => aid == assocId)
        match found? with
        | some (_, _, _, some r) => some (.resolved r)
        | _ => none
      | _ => none
    | fuel + 1, .mk tyArgs trArgs trId, assocId, gatTys, gatTrs, wantTid? =>
      match bundle.traitRefs[trId]? with
      | none => none
      | some (.Clause 0 idx _) =>
        match trArgs[idx]? with
        | some c => resolveSynTraitType bundle fuel c assocId gatTys gatTrs wantTid?
        | none => none
      | some (.TraitImpl implId _ implTyIds _ implTrIds) =>
        match bundle.traitImpls.find? (·.id == implId) with
        | some timpl =>
          match timpl.types.find? (fun p => p.1 == assocId) with
          | some (_, assocPid) =>
            some (.mk (implTyIds.map (.mk tyArgs trArgs) ++ gatTys)
                      (implTrIds.map (.mk tyArgs trArgs) ++ gatTrs) assocPid)
          | none => none
        | none => none
      | some (.ParentClause baseId cid wantTid _ _) =>
        match resolveSynParentClause bundle fuel (.mk tyArgs trArgs baseId) cid with
        | some parentTr => resolveSynTraitType bundle fuel parentTr assocId gatTys gatTrs (wantTid? <|> some wantTid)
        | none => none
      | some (.ItemClause baseId itemAssocId cid _ extraTys _ extraTrs _ _) =>
        match resolveSynItemClause bundle fuel (.mk tyArgs trArgs baseId) itemAssocId cid
            (extraTys.map (.mk tyArgs trArgs)) (extraTrs.map (.mk tyArgs trArgs)) with
        | some itemTr => resolveSynTraitType bundle fuel itemTr assocId gatTys gatTrs wantTid?
        | none => none
      | some (.BuiltinOrAuto _ _ _ assocTypes _ _) =>
        (assocTypes.find? (fun p => p.1 == assocId)).map (fun p => .mk tyArgs trArgs p.2)
      | some (.Dyn tid dynTypeArgs _) =>
        match dynTypeArgs[0]? with
        | some selfPid => lookupSynDynAssoc bundle fuel (.mk tyArgs trArgs selfPid) (wantTid? <|> some tid) assocId
        | none => none
      | _ => none

  private def resolveSynParentClause (bundle : PolyBundle) :
      Nat → SyntacticTrClosure → Nat → Option SyntacticTrClosure
    | 0, _, _ => none
    | _ + 1, .resolved rTr, cid =>
      match rTr with
      | .Impl implId implTys _ implTrs =>
        match bundle.traitImpls.find? (·.id == implId) with
        | some timpl =>
          (timpl.impliedTraitRefs[cid]?).map (.mk (implTys.map .resolved) (implTrs.map .resolved))
        | none => none
      | rTr@(.Dyn ..) => some (.resolved rTr)
      | _ => none
    | fuel + 1, .mk tyArgs trArgs trId, cid =>
      match bundle.traitRefs[trId]? with
      | some (.Clause 0 idx _) =>
        match trArgs[idx]? with
        | some c => resolveSynParentClause bundle fuel c cid
        | none => none
      | some (.TraitImpl implId _ implTyIds _ implTrIds) =>
        match bundle.traitImpls.find? (·.id == implId) with
        | some timpl =>
          (timpl.impliedTraitRefs[cid]?).map
            (.mk (implTyIds.map (.mk tyArgs trArgs)) (implTrIds.map (.mk tyArgs trArgs)))
        | none => none
      | some (.ParentClause baseId parentCid _ _ _) =>
        match resolveSynParentClause bundle fuel (.mk tyArgs trArgs baseId) parentCid with
        | some p => resolveSynParentClause bundle fuel p cid
        | none => none
      | some (.ItemClause baseId itemAssocId itemCid _ extraTys _ extraTrs _ _) =>
        match resolveSynItemClause bundle fuel (.mk tyArgs trArgs baseId) itemAssocId itemCid
            (extraTys.map (.mk tyArgs trArgs)) (extraTrs.map (.mk tyArgs trArgs)) with
        | some p => resolveSynParentClause bundle fuel p cid
        | none => none
      | some (.BuiltinOrAuto _ _ parentTrs _ _ _) =>
        (parentTrs[cid]?).map (.mk tyArgs trArgs)
      | some (.Dyn ..) => some (.mk tyArgs trArgs trId)
      | _ => none

  private def resolveSynItemClause (bundle : PolyBundle) :
      Nat → SyntacticTrClosure → Nat → Nat → List SyntacticTyClosure → List SyntacticTrClosure → Option SyntacticTrClosure
    | 0, _, _, _, _, _ => none
    | _ + 1, .resolved rTr, itemAssocId, cid, extraTys, extraTrs =>
      match rTr with
      | .Impl implId implTys _ implTrs =>
        match bundle.traitImpls.find? (·.id == implId) with
        | some timpl =>
          match timpl.typeClauses.find? (fun p => p.1 == itemAssocId) with
          | some (_, clauses) =>
            (clauses[cid]?).map (.mk (implTys.map .resolved ++ extraTys) (implTrs.map .resolved ++ extraTrs))
          | none => none
        | none => none
      | _ => none
    | fuel + 1, .mk tyArgs trArgs trId, itemAssocId, cid, extraTys, extraTrs =>
      match bundle.traitRefs[trId]? with
      | some (.Clause 0 idx _) =>
        match trArgs[idx]? with
        | some c => resolveSynItemClause bundle fuel c itemAssocId cid extraTys extraTrs
        | none => none
      | some (.TraitImpl implId _ implTyIds _ implTrIds) =>
        match bundle.traitImpls.find? (·.id == implId) with
        | some timpl =>
          match timpl.typeClauses.find? (fun p => p.1 == itemAssocId) with
          | some (_, clauses) =>
            (clauses[cid]?).map
              (.mk (implTyIds.map (.mk tyArgs trArgs) ++ extraTys)
                   (implTrIds.map (.mk tyArgs trArgs) ++ extraTrs))
          | none => none
        | none => none
      | some (.ParentClause baseId parentCid _ _ _) =>
        match resolveSynParentClause bundle fuel (.mk tyArgs trArgs baseId) parentCid with
        | some p => resolveSynItemClause bundle fuel p itemAssocId cid extraTys extraTrs
        | none => none
      | some (.ItemClause baseId baseAssocId baseCid _ baseExtraTys _ baseExtraTrs _ _) =>
        match resolveSynItemClause bundle fuel (.mk tyArgs trArgs baseId) baseAssocId baseCid
            (baseExtraTys.map (.mk tyArgs trArgs)) (baseExtraTrs.map (.mk tyArgs trArgs)) with
        | some p => resolveSynItemClause bundle fuel p itemAssocId cid extraTys extraTrs
        | none => none
      | _ => none
end

/-- Inspect the syntactic expansion of an ADT application (including `.TraitType` / GAT projections,
    `.ItemClause`, and `env` bindings, without requiring oracle entries for its type arguments) to
    surface `out-of-scope: custom-box-allocator:` when Tier 2/3 oracle rollback discarded an
    otherwise-valid custom allocator type argument (`R31-L1`, `R32-L1`, `R33-L1`). -/
private def findCustomBoxAllocInClosureGo (bundle : PolyBundle) (ancestors : List Nat) :
    Nat → SyntacticTyClosure → StateM Nat (Option String)
  | 0, _ => return none
  | _, .resolved _ => return none
  | fuel + 1, .mk tyArgs trArgs pid => do
    let rem ← get
    if rem == 0 then return none
    set (rem - 1)
    match bundle.polyTypes[pid]? with
    | none => return none
    | some (.TypeVar 0 idx) =>
      match tyArgs[idx]? with
      | some c => findCustomBoxAllocInClosureGo bundle ancestors fuel c
      | none => return none
    | some (.TraitType trId assocId gatTyIds _ gatTrIds) =>
      let gatTys := gatTyIds.map (.mk tyArgs trArgs)
      let gatTrs := gatTrIds.map (.mk tyArgs trArgs)
      if let some c := resolveSynTraitType bundle fuel (.mk tyArgs trArgs trId) assocId gatTys gatTrs none then
        if let some err ← findCustomBoxAllocInClosureGo bundle ancestors fuel c then
          return some err
      for gt in gatTys do
        if let some err ← findCustomBoxAllocInClosureGo bundle ancestors fuel gt then
          return some err
      return none
    | some (.Ref _ p) | some (.RawPtr p) | some (.Array p _) | some (.Slice p)
    | some (.Pattern p _) | some (.PtrMetadata p) | some (.DynMetadata p) =>
      findCustomBoxAllocInClosureGo bundle ancestors fuel (.mk tyArgs trArgs p)
    | some (.DynTrait _ polyAssocs _ _ _) =>
      for (_, _, _, pty?) in polyAssocs do
        if let some p := pty? then
          if let some err ← findCustomBoxAllocInClosureGo bundle ancestors fuel (.mk tyArgs trArgs p) then
            return some err
      return none
    | some (.Box pt alloc?) =>
      if let some aid := alloc? then
        if let some err := checkAllocClosure fuel (.mk tyArgs trArgs aid) then
          return some err
      findCustomBoxAllocInClosureGo bundle ancestors fuel (.mk tyArgs trArgs pt)
    | some (.Adt declId argIds _ trArgIds) =>
      if ancestors.contains declId then return none
      let subArgs := argIds.map (.mk tyArgs trArgs)
      let subTrs := trArgIds.map (.mk tyArgs trArgs)
      let nextAnc := declId :: ancestors
      if let some adt := bundle.adts.find? (·.id == declId) then
        let fieldIds : List PolyTyId := match adt.kind with
          | .Struct fs | .Union fs => fs
          | .Enum vs => vs.foldl (fun acc (_, _, fs) => acc ++ fs) []
          | .Alias inner => [inner]
          | .Opaque => []
        for fid in fieldIds do
          if let some err ← findCustomBoxAllocInClosureGo bundle nextAnc fuel (.mk subArgs subTrs fid) then
            return some err
      for sa in subArgs do
        if let some err ← findCustomBoxAllocInClosureGo bundle nextAnc fuel sa then
          return some err
      return none
    | _ => return none
where
  checkAllocClosure : Nat → SyntacticTyClosure → Option String
    | 0, _ => none
    | _, .resolved r =>
      match normBoxAllocKey? bundle r.nominalKey with
      | none => none
      | some k => some s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got {repr k})"
    | fuel + 1, .mk tyArgs trArgs pid =>
      match bundle.polyTypes[pid]? with
      | some (.TypeVar 0 idx) =>
        match tyArgs[idx]? with
        | some c => checkAllocClosure fuel c
        | none => none
      | some (.TraitType trId assocId gatTyIds _ gatTrIds) =>
        let gatTys := gatTyIds.map (.mk tyArgs trArgs)
        let gatTrs := gatTrIds.map (.mk tyArgs trArgs)
        match resolveSynTraitType bundle fuel (.mk tyArgs trArgs trId) assocId gatTys gatTrs none with
        | some c => checkAllocClosure fuel c
        | none => none
      | some (.Adt declId argIds cArgs trArgIds) =>
        match bundle.adts.find? (·.id == declId) with
        | some aAdt =>
          match aAdt.kind with
          | .Alias inner =>
            checkAllocClosure fuel (.mk (argIds.map (.mk tyArgs trArgs)) (trArgIds.map (.mk tyArgs trArgs)) inner)
          | _ =>
            if aAdt.isGlobalAlloc && argIds.isEmpty && cArgs.isEmpty then none
            else some s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got `{aAdt.name}`)"
        | none => none
      | some (.Ref _ _) | some (.RawPtr _) | some (.Int _) | some (.Bool) | some (.Char)
      | some (.RawByte) | some (.Never) | some (.FnDef) | some (.FnPtr) | some (.Array _ _)
      | some (.Slice _) | some (.DynTrait ..) =>
        some "out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A>"
      | _ => none

private def findCustomBoxAllocInClosure (bundle : PolyBundle) (fuel : Nat)
    (cl : SyntacticTyClosure) : Option String :=
  (findCustomBoxAllocInClosureGo bundle [] fuel cl).run' 256

private def polyUnitTupleDeclId? (bundle : PolyBundle) : Option Nat :=
  (bundle.adts.find? fun a =>
    a.isTuple && (match a.kind with | .Struct [] => true | _ => false)).map (·.id)

private def ptrMetadataNominalKey (bundle : PolyBundle) (mk : PointerMetaKind)
    (fallbackPointeeKey : NominalTyKey) : NominalTyKey :=
  match mk with
  | .None =>
    match polyUnitTupleDeclId? bundle with
    | some uid => .adt uid [] []
    | none => .ptrMetadata fallbackPointeeKey
  | .ElementCount => .int { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }
  | .VTablePointer _ => .dynMetadata .unknown

mutual
  inductive NicheEnv where
    | mk (tys : List NicheTyVal) (consts : List NicheConstVal) (trs : List NicheTrVal)
        (selfTr? : Option NicheTrVal)
  inductive NicheTyVal where
    | resolved (r : ResolvedTy)
    | closure (id : PolyTyId) (env : NicheEnv)
  inductive NicheConstVal where
    | resolved (n : Int)
    | closure (c : PolyConst) (env : NicheEnv)
  inductive NicheTrVal where
    | resolved (r : ResolvedTraitRef)
    | closure (id : TraitRefId) (env : NicheEnv)
end

inductive NicheTraitRef where
  | polyImpl (implId : Nat) (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId) (env : NicheEnv)
  | polyBuiltin (assocs : List (Nat × PolyTyId)) (parents : List TraitRefId) (pointeeSelfTy? : Option PolyTyId) (env : NicheEnv)
  | nicheDyn (tid : Nat) (assocs : List (Nat × Nat × List Nat × Option NicheTyVal)) (superPath : List Nat)
      (assocArgKeys : List (Option DynTraitArgKey))
      (assocValKeys : List NominalTyKey)
      (nonSelfArgKey? : Option DynTraitArgKey)
  | resolved (r : ResolvedTraitRef)

def nicheEnvOfMono (env : MonoEnv) : NicheEnv :=
  .mk (env.tyArgs.map .resolved) (env.constArgs.map .resolved) (env.traitArgs.map .resolved)
    (env.selfTraitRef?.map .resolved)

def nicheEnvFromPoly (tArgs : List PolyTyId) (cArgs : List PolyConst) (trArgs : List TraitRefId)
    (parent : NicheEnv) : NicheEnv :=
  .mk (tArgs.map (.closure · parent)) (cArgs.map (.closure · parent)) (trArgs.map (.closure · parent)) none

private def lookupNicheDynAssocCandidatesWithArgsKey?
    (assocs : List (Nat × Nat × List Nat × Option NicheTyVal))
    (argKeys : List (Option DynTraitArgKey))
    (valKeys : List NominalTyKey)
    (tid aid : Nat) (superPath : List Nat) (queryArgs? : Option DynTraitArgKey) :
    Option (List NicheTyVal × NominalTyKey) :=
  let indexed := assocs.zipIdx
  let getArgKey (i : Nat) : Option DynTraitArgKey := argKeys.getD i none
  let getValKey (i : Nat) : NominalTyKey := valKeys.getD i .unknown
  let collectGroup (requireConcreteNominal : Bool)
      (grp : List ((Nat × Nat × List Nat × Option NicheTyVal) × Nat)) :
      Option (List NicheTyVal × NominalTyKey) :=
    match grp with
    | [] => none
    | [((_, _, _, some v), i0)] => some ([v], getValKey i0)
    | ((_, _, _, some _), i0) :: rest =>
      let k0 := getValKey i0
      let nomOk (i : Nat) : Bool :=
        !requireConcreteNominal || (k0.isConcrete && getValKey i == k0)
      if rest.all (fun ((_, _, _, w?), i) => w?.isSome && nomOk i) then
        let vs? : Option (List NicheTyVal) := grp.mapM fun ((_, _, _, v?), _) => v?
        vs?.map fun vs => (vs, k0)
      else none
    | _ => none
  let exact := indexed.filter fun ((t, a, sp, _), _) => t == tid && a == aid && sp == superPath
  if !exact.isEmpty then
    collectGroup false exact
  else
    let sameTrait := indexed.filter fun ((t, a, _, _), _) => t == tid && a == aid
    match queryArgs? with
    | some qk =>
      if !sameTrait.any (fun (_, i) => (getArgKey i).isNone) then
        let argMatched := sameTrait.filter fun (_, i) => getArgKey i == some qk
        collectGroup true argMatched
      else
        collectGroup true sameTrait
    | none =>
      collectGroup true sameTrait

private def lookupNicheDynAssocCandidatesWithArgs?
    (assocs : List (Nat × Nat × List Nat × Option NicheTyVal))
    (argKeys : List (Option DynTraitArgKey))
    (valKeys : List NominalTyKey)
    (tid aid : Nat) (superPath : List Nat) (queryArgs? : Option DynTraitArgKey) :
    Option (List NicheTyVal) :=
  (lookupNicheDynAssocCandidatesWithArgsKey? assocs argKeys valKeys tid aid superPath queryArgs?).map Prod.fst

private def padOptArgKeys (n : Nat) (aks : List (Option DynTraitArgKey)) : List (Option DynTraitArgKey) :=
  (List.range n).map fun i => aks.getD i none

private def padNominalKeys (n : Nat) (vks : List NominalTyKey) : List NominalTyKey :=
  (List.range n).map fun i => vks.getD i .unknown

private def mergeNicheDynAssocs?
    (lists : List (List (Nat × Nat × List Nat × Option NicheTyVal) × List (Option DynTraitArgKey) × List NominalTyKey)) :
    Option (List (Nat × Nat × List Nat × Option NicheTyVal) × List (Option DynTraitArgKey) × List NominalTyKey) :=
  match lists with
  | [] => none
  | [xs] => some xs
  | first :: rest =>
    let firstEntries := (first.1.zipIdx).map fun (e, i) => (e.1, e.2.1, e.2.2.1, first.2.1.getD i none)
    let keysMatch := rest.all fun triple =>
      let entries := (triple.1.zipIdx).map fun (e, i) => (e.1, e.2.1, e.2.2.1, triple.2.1.getD i none)
      entries.all (fun x => firstEntries.any (· == x)) &&
      firstEntries.all (fun y => entries.any (· == y))
    if keysMatch then
      let allAssocs := lists.foldl (fun acc t => acc ++ t.1) []
      let allArgKeys := normDynAssocArgKeys <| lists.foldl (fun acc t => acc ++ padOptArgKeys t.1.length t.2.1) []
      let allValKeys := normDynAssocValKeys <| lists.foldl (fun acc t => acc ++ padNominalKeys t.1.length t.2.2) []
      some (allAssocs, allArgKeys, allValKeys)
    else none

/-- True iff `ty` is a 1-ZST (`size == 0 && align == 1`), used to determine `rustc_abi`'s
    `absent` enum variants (`!inhabited && all fields are 1-ZSTs`, `C2-3`). -/
private def is1ZstMiniTy (ptrBytes : Int) (ty : Ty) (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Int _ | .Bool | .Ptr _ | .Slice _ | .TraitObject _ => false
    | .PatternedPrim inner _ => is1ZstMiniTy ptrBytes inner fuel'
    | .Tuple _ head none => head.«end».bytes == 0 && head.align.bytes == 1
    | .Tuple _ _ (some _) => false
    | .Union _ _ sz al => sz.bytes == 0 && al.bytes == 1
    | .Enum _ _ _ sz al => sz.bytes == 0 && al.bytes == 1
    | .Array elem cnt =>
      let rec elemAlign1 (e : Ty) (af : Nat) : Bool :=
        match af with
        | 0 => false
        | af' + 1 =>
          match e with
          | .Bool => true
          | .Int it => it.size.bytes == 1
          | .Ptr _ => ptrBytes == 1
          | .PatternedPrim b _ => elemAlign1 b af'
          | .Tuple _ h none => h.align.bytes == 1
          | .Union _ _ _ al | .Enum _ _ _ _ al => al.bytes == 1
          | .Array inner _ => elemAlign1 inner af'
          | _ => false
      if cnt == 0 then elemAlign1 elem fuel'
      else is1ZstMiniTy ptrBytes elem fuel'

private def isAbsentVariantMiniTy (ptrBytes : Int) (vty : Ty) : Bool :=
  !tyLayoutInhabited vty &&
  match vty with
  | .Tuple flds _ none => flds.all fun (_, fty) => is1ZstMiniTy ptrBytes fty
  | _ => false

/-- Exact `rustc_abi::Niche::reserve` (`rustc_abi/src/lib.rs:2129-2195`) + `enum_layout.rs:604-615`
    computation of `tag.valid_range` for a niche-encoded enum, including `!absent` uninhabited
    niche variants (`C2-3`) as well as nested `untaggedPayloadTree` overrides, mirroring
    `LLBC/Import/Oracle.lean:computeNicheEnumTreeWithUninhab` bit-for-bit. -/
private def computeNicheEnumTreeWithUninhab (ptrBytes : Int) (monoTy : Ty)
    (orderedDiscs : List Int) (untaggedDisc : Int) (untaggedPayloadTree : ReprCNicheTree) :
    ReprCNicheTree :=
  if !tyLayoutInhabited monoTy then .none
  else match monoTy with
  | .Enum vmap _ (.Branch tagOff tagIntTy _ _) _ _ =>
    let tagBytes := tagIntTy.size.bytes
    let bits := 8 * tagBytes.toNat
    if bits == 0 || bits > 128 then .none
    else
      match vmap.get untaggedDisc with
      | none => .none
      | some uvar =>
        let modVal : Int := (2 : Int) ^ bits
        let maxVal : Int := modVal - 1
        match scalarRangeAtOffsetWithTree? ptrBytes uvar.ty untaggedPayloadTree tagOff.bytes tagBytes with
        | none => .none
        | some uWith =>
          let bounds? : Option (Int × Int) := match uWith with
            | [(lo, hi)] =>
              if 0 ≤ lo && lo < hi && hi ≤ modVal then some (lo, hi - 1) else none
            | [(0, end1), (start2, hi2)] =>
              if hi2 == modVal && 0 < end1 && end1 < start2 && start2 < modVal then
                some (start2, end1 - 1)
              else none
            | _ => none
          match bounds? with
          | none => .none
          | some (vStart, vEnd) =>
            let uIdx? := (orderedDiscs.zipIdx).findSome? fun (d, i) =>
              if d == untaggedDisc then some i else none
            match uIdx? with
            | none => .none
            | some uIdx =>
              let nicheIdxs := (orderedDiscs.zipIdx).filterMap fun (d, i) =>
                if i == uIdx then none
                else match vmap.get d with
                  | some var => if isAbsentVariantMiniTy ptrBytes var.ty then none else some i
                  | none => none
              match nicheIdxs.head?, nicheIdxs.getLast? with
              | some firstIdx, some lastIdx =>
                let count : Int := Int.ofNat (lastIdx - firstIdx + 1)
                let available : Int := (((vStart - vEnd - 1) % modVal) + modVal) % modVal
                if count ≤ 0 || count > available then .none
                else
                  let moveStart : Int × Int := ((((vStart - count) % modVal) + modVal) % modVal, vEnd)
                  let moveEnd : Int × Int := (vStart, (vEnd + count) % modVal)
                  let halfMod : Int := modVal / 2
                  let signedAbs (u : Int) : Int :=
                    let u' := ((u % modVal) + modVal) % modVal
                    if u' ≥ halfMod then modVal - u' else u'
                  let (newStart, newEnd) :=
                    if count == 1 && !(vStart == 0 && vEnd == 1) then
                      let nextUp := signedAbs (vEnd + 1)
                      let nextDown := signedAbs (vStart - 1)
                      if nextDown ≤ nextUp then moveStart else moveEnd
                    else if vStart > vEnd then
                      moveEnd
                    else if vStart ≤ maxVal - vEnd then
                      if count ≤ vStart then moveStart else moveEnd
                    else
                      let end' := (vEnd + count) % modVal
                      if 1 ≤ end' && end' ≤ vEnd then moveStart else moveEnd
                  let combWith : List (Int × Int) :=
                    if newStart ≤ newEnd then [(newStart, newEnd + 1)]
                    else mergeIntervals [(0, newEnd + 1), (newStart, modVal)]
                  let mIvs := scalarRangeAtOffsetWithTree? ptrBytes monoTy .none tagOff.bytes tagBytes
                  if some combWith == mIvs then .none
                  else .nicheEnum tagOff.bytes tagBytes combWith
              | _, _ => .none
  | _ => .none

mutual
  /-- Evaluate a `PolyConst` integer value under `NicheEnv` with zero oracle lookups (`R25-H3`). -/
  private def evalNicheConstInt? (bundle : PolyBundle) (ne : NicheEnv) (c : PolyConst)
      (fuel : Nat) : Option Int :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match c with
      | .Bool b => some (if b then 1 else 0)
      | .Int v _ => some v
      | .Var 0 vid =>
        match ne with
        | .mk _ cVals _ _ =>
          match cVals[vid]? with
          | some (.resolved n) => some n
          | some (.closure inner pEnv) => evalNicheConstInt? bundle pEnv inner fuel'
          | none => none
      | _ => none
  termination_by structural fuel

  private def evalNicheMetaKind? (bundle : PolyBundle) (ne : NicheEnv) (ptyId : PolyTyId)
      (fuel : Nat) : Option PointerMetaKind :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match bundle.polyTypes[ptyId]? with
      | none => none
      | some d =>
        match d with
        | .Slice _ => some .ElementCount
        | .DynTrait tid _ _ _ _ => some (.VTablePointer ⟨mkName tid⟩)
        | .Pattern base _ => evalNicheMetaKind? bundle ne base fuel'
        | .TypeVar 0 vid =>
          match ne with
          | .mk tyVals _ _ _ =>
            match tyVals[vid]? with
            | some (.resolved r) => some r.ty.metaKind
            | some (.closure pid pEnv) => evalNicheMetaKind? bundle pEnv pid fuel'
            | none => none
        | .Adt declId tArgs cArgs trArgs =>
          match bundle.adts.find? (·.id == declId) with
          | none => none
          | some adt =>
            match adt.kind with
            | .Alias inner =>
              evalNicheMetaKind? bundle (nicheEnvFromPoly tArgs cArgs trArgs ne) inner fuel'
            | _ =>
              match adt.ptrMetadata with
              | some .None => some .None
              | some .Length => some .ElementCount
              | some (.VTable tid) => some (.VTablePointer ⟨mkName tid⟩)
              | some (.InheritFrom inner) =>
                evalNicheMetaKind? bundle (nicheEnvFromPoly tArgs cArgs trArgs ne) inner fuel'
              | none =>
                match adt.kind with
                | .Struct fs =>
                  match fs.getLast? with
                  | some last => evalNicheMetaKind? bundle (nicheEnvFromPoly tArgs cArgs trArgs ne) last fuel'
                  | none => some .None
                | _ => some .None
        | .Int _ | .Bool | .Char | .RawByte | .Ref _ _ | .Box _ _ | .RawPtr _ | .FnDef | .FnPtr
        | .Never | .Array _ _ | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _ => some .None
        | _ => none
  termination_by structural fuel

  /-- Compute `NominalTyKey` under `NicheEnv` with zero oracle lookups (`R25-H3`), matching
      `LLBC/Oracle.lean:llbcNominalTyKey` bit-for-bit. -/
  def evalNicheNominalTyKey (bundle : PolyBundle) (ne : NicheEnv) (ptyId : PolyTyId)
      (fuel : Nat) : NominalTyKey :=
    match fuel with
    | 0 => .unknown
    | fuel' + 1 =>
      match bundle.polyTypes[ptyId]? with
      | none => .unknown
      | some d =>
        match d with
        | .Int it => .int it
        | .Bool => .bool
        | .Char => .char
        | .RawByte => .rawByte
        | .Never => .never
        | .Ref mutbl pointee => .ref mutbl (evalNicheNominalTyKey bundle ne pointee fuel')
        | .Box pointee alloc? =>
          let allocKey? := alloc?.bind fun a => normBoxAllocKey? bundle (evalNicheNominalTyKey bundle ne a fuel')
          .box (evalNicheNominalTyKey bundle ne pointee fuel') allocKey?
        | .DynMetadata pointee => .dynMetadata (evalNicheNominalTyKey bundle ne pointee fuel')
        | .Array elem count =>
          match evalNicheConstInt? bundle ne count fuel' with
          | some n => .array (evalNicheNominalTyKey bundle ne elem fuel') n
          | none => .unknown
        | .Slice elem => .slice (evalNicheNominalTyKey bundle ne elem fuel')
        | .Pattern base patOpt =>
          match patOpt with
          | some .PatternedPtrNonNull =>
            match bundle.polyTypes[base]? with
            | some (.RawPtr pt) => .nonNull (evalNicheNominalTyKey bundle ne pt fuel')
            | _ => .pattern (evalNicheNominalTyKey bundle ne base fuel') patOpt
          | _ => .pattern (evalNicheNominalTyKey bundle ne base fuel') patOpt
        | .PtrMetadata pointee =>
          match evalNicheMetaKind? bundle ne pointee fuel' with
          | some mk => ptrMetadataNominalKey bundle mk (evalNicheNominalTyKey bundle ne pointee fuel')
          | none => .ptrMetadata (evalNicheNominalTyKey bundle ne pointee fuel')
        | .TypeVar depth vid =>
          if depth != 0 then .unknown
          else match ne with
          | .mk tyVals _ _ _ =>
            match tyVals[vid]? with
            | some (.resolved r) => r.nominalKey
            | some (.closure pid pEnv) => evalNicheNominalTyKey bundle pEnv pid fuel'
            | none => .unknown
        | .Adt declId tArgs cArgs trArgs =>
          let aliasInner? : Option PolyTyId :=
            match bundle.adts.find? (·.id == declId) with
            | some adt =>
              match adt.kind with
              | .Alias inner => some inner
              | _ => none
            | none => none
          match aliasInner? with
          | some inner =>
            evalNicheNominalTyKey bundle (nicheEnvFromPoly tArgs cArgs trArgs ne) inner fuel'
          | none =>
            match cArgs.mapM (evalNicheConstInt? bundle ne · fuel') with
            | some cs => .adt declId (tArgs.map (evalNicheNominalTyKey bundle ne · fuel')) cs
            | none => .unknown
        | .TraitType trId assocId extraTys extraConsts extraTrs =>
          match resolveNicheTraitRef bundle ne trId fuel' with
          | some (.polyImpl implId tArgs cArgs trArgs pEnv) =>
            match bundle.traitImpls.find? (·.id == implId) with
            | some timpl =>
              match timpl.types.find? (fun p => p.1 == assocId) with
              | some (_, assocPolyTy) =>
                let subEnv : NicheEnv := .mk
                  (tArgs.map (.closure · pEnv) ++ extraTys.map (.closure · ne))
                  (cArgs.map (.closure · pEnv) ++ extraConsts.map (.closure · ne))
                  (trArgs.map (.closure · pEnv) ++ extraTrs.map (.closure · ne))
                  none
                evalNicheNominalTyKey bundle subEnv assocPolyTy fuel'
              | none => .unknown
            | none => .unknown
          | some (.polyBuiltin assocs _ pointeeSelfTy? pEnv) =>
            match assocs.find? (fun p => p.1 == assocId) with
            | some (_, assocPolyTy) => evalNicheNominalTyKey bundle pEnv assocPolyTy fuel'
            | none =>
              if assocId == 0 then
                match pointeeSelfTy? with
                | some selfPolyTy =>
                  match evalNicheMetaKind? bundle pEnv selfPolyTy fuel' with
                  | some mk => ptrMetadataNominalKey bundle mk (evalNicheNominalTyKey bundle pEnv selfPolyTy fuel')
                  | none => .ptrMetadata (evalNicheNominalTyKey bundle pEnv selfPolyTy fuel')
                | none => .unknown
              else .unknown
          | some (.nicheDyn tid assocs superPath argKeys valKeys nonSelfArgKey?) =>
            match lookupNicheDynAssocCandidatesWithArgsKey? assocs argKeys valKeys tid assocId superPath nonSelfArgKey? with
            | some (_, vk) => vk
            | none => .unknown
          | some (.resolved (.Impl implId implTys implConsts implTrs)) =>
            match bundle.traitImpls.find? (·.id == implId) with
            | some timpl =>
              match timpl.types.find? (fun p => p.1 == assocId) with
              | some (_, assocPolyTy) =>
                let subEnv : NicheEnv := .mk
                  (implTys.map .resolved ++ extraTys.map (.closure · ne))
                  (implConsts.map .resolved ++ extraConsts.map (.closure · ne))
                  (implTrs.map .resolved ++ extraTrs.map (.closure · ne))
                  none
                evalNicheNominalTyKey bundle subEnv assocPolyTy fuel'
              | none => .unknown
            | none => .unknown
          | some (.resolved (.Builtin _ assocTypes _)) =>
            match assocTypes.find? (fun p => p.1 == assocId) with
            | some (_, r) => r.nominalKey
            | none => .unknown
          | some (.resolved (.Dyn tid _ _ assocTypes _ superPath argKeys valKeys nonSelfArgKey?)) =>
            match lookupDynAssocWithArgsKey? ResolvedTy.beqExact assocTypes argKeys valKeys tid assocId superPath nonSelfArgKey? with
            | some (r, vk) => if vk != .unknown then vk else r.nominalKey
            | none => .unknown
          | _ => .unknown
        | _ => .unknown
  termination_by structural fuel

  /-- Compute non-Self `DynTraitArgKey` under `NicheEnv` with zero oracle lookups (`R25-H3`). -/
  private def evalNicheTraitArgKey? (bundle : PolyBundle) (ne : NicheEnv)
      (tys : List PolyTyId) (cs : List PolyConst) (fuel : Nat) : Option DynTraitArgKey :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let tks := tys.map (evalNicheNominalTyKey bundle ne · fuel')
      if tks.all NominalTyKey.isConcrete then
        (cs.mapM (evalNicheConstInt? bundle ne · fuel')).map fun cks => (tks, cks)
      else none
  termination_by structural fuel

  /-- Evaluate a `PolyTyId` under `NicheEnv` solely to extract `dynAssocs`, `dynAssocArgKeys`,
      and `dynAssocValKeys` of a `.TraitObject` (supporting both resolved `ResolvedTy` and
      syntactic `PolyTyDef.DynTrait`, `R20-H2` + `R23-H1` + `R25-H3`), with zero oracle lookups. -/
  private def evalNicheDynAssocs? (bundle : PolyBundle) (ne : NicheEnv) (ptyId : PolyTyId)
      (fuel : Nat) :
      Option (List (Nat × Nat × List Nat × Option NicheTyVal) × List (Option DynTraitArgKey) × List NominalTyKey) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match bundle.polyTypes[ptyId]? with
      | some (.DynTrait _ polyAssocs _ _ assocTraitArgs) =>
        let assocs := polyAssocs.map fun (trTid, aid, dsp, pty?) => (trTid, aid, dsp, pty?.map (.closure · ne))
        let argKeys := normDynAssocArgKeys <| (List.range polyAssocs.length).map fun i =>
          (assocTraitArgs.getD i none).bind fun (ts, cs) => evalNicheTraitArgKey? bundle ne ts cs fuel'
        let valKeys := normDynAssocValKeys <| polyAssocs.map fun (_, _, _, pty?) =>
          match pty? with
          | some pty => evalNicheNominalTyKey bundle ne pty fuel'
          | none => .unknown
        some (assocs, argKeys, valKeys)
      | some (.TypeVar 0 vid) =>
        match ne with
        | .mk tyVals _ _ _ =>
          match tyVals[vid]? with
          | some (.resolved r) =>
            match r.ty with
            | .TraitObject _ =>
              some (r.dynAssocs.map (fun (trTid, aid, dsp, v?) =>
                  (trTid, aid, dsp, v?.map fun d => .resolved d.toResolvedTy)),
                r.dynAssocArgKeys, r.dynAssocValKeys)
            | _ => none
          | some (.closure pid pEnv) => evalNicheDynAssocs? bundle pEnv pid fuel'
          | none => none
      | some (.Adt declId tArgs cArgs trArgs) =>
        match bundle.adts.find? (·.id == declId) with
        | some adt =>
          match adt.kind with
          | .Alias inner => evalNicheDynAssocs? bundle (nicheEnvFromPoly tArgs cArgs trArgs ne) inner fuel'
          | _ => none
        | none => none
      | some (.TraitType trId assocId extraTys extraConsts extraTrs) =>
        match resolveNicheTraitRef bundle ne trId fuel' with
        | some (.polyImpl implId tArgs cArgs trArgs pEnv) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.types.find? (fun p => p.1 == assocId) with
            | some (_, assocPolyTy) =>
              let subEnv : NicheEnv := .mk
                (tArgs.map (.closure · pEnv) ++ extraTys.map (.closure · ne))
                (cArgs.map (.closure · pEnv) ++ extraConsts.map (.closure · ne))
                (trArgs.map (.closure · pEnv) ++ extraTrs.map (.closure · ne))
                none
              evalNicheDynAssocs? bundle subEnv assocPolyTy fuel'
            | none => none
          | none => none
        | some (.polyBuiltin assocs _ _ pEnv) =>
          match assocs.find? (fun p => p.1 == assocId) with
          | some (_, assocPolyTy) => evalNicheDynAssocs? bundle pEnv assocPolyTy fuel'
          | none => none
        | some (.nicheDyn tid assocs superPath argKeys valKeys nonSelfArgKey?) =>
          match lookupNicheDynAssocCandidatesWithArgs? assocs argKeys valKeys tid assocId superPath nonSelfArgKey? with
          | some cands =>
            let evalCand : NicheTyVal →
                Option (List (Nat × Nat × List Nat × Option NicheTyVal) × List (Option DynTraitArgKey) × List NominalTyKey)
              | .resolved r =>
                match r.ty with
                | .TraitObject _ =>
                  some (r.dynAssocs.map (fun (trTid, aid, dsp, v?) =>
                      (trTid, aid, dsp, v?.map fun d => .resolved d.toResolvedTy)),
                    r.dynAssocArgKeys, r.dynAssocValKeys)
                | _ => none
              | .closure pid pEnv => evalNicheDynAssocs? bundle pEnv pid fuel'
            (cands.mapM evalCand).bind mergeNicheDynAssocs?
          | none => none
        | some (.resolved (.Impl implId implTys implConsts implTrs)) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.types.find? (fun p => p.1 == assocId) with
            | some (_, assocPolyTy) =>
              let subEnv : NicheEnv := .mk
                (implTys.map .resolved ++ extraTys.map (.closure · ne))
                (implConsts.map .resolved ++ extraConsts.map (.closure · ne))
                (implTrs.map .resolved ++ extraTrs.map (.closure · ne))
                none
              evalNicheDynAssocs? bundle subEnv assocPolyTy fuel'
            | none => none
          | none => none
        | some (.resolved (.Builtin _ assocTypes _)) =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) =>
            match r.ty with
            | .TraitObject _ =>
              some (r.dynAssocs.map (fun (trTid, aid, dsp, v?) =>
                  (trTid, aid, dsp, v?.map fun d => .resolved d.toResolvedTy)),
                r.dynAssocArgKeys, r.dynAssocValKeys)
            | _ => none
          | none => none
        | some (.resolved (.Dyn tid _ _ assocTypes _ superPath argKeys valKeys nonSelfArgKey?)) =>
          match lookupDynAssocWithArgs? ResolvedTy.beqExact assocTypes argKeys valKeys tid assocId superPath nonSelfArgKey? with
          | some r =>
            match r.ty with
            | .TraitObject _ =>
              some (r.dynAssocs.map (fun (trTid, aid, dsp, v?) =>
                  (trTid, aid, dsp, v?.map fun d => .resolved d.toResolvedTy)),
                r.dynAssocArgKeys, r.dynAssocValKeys)
            | _ => none
          | none => none
        | _ => none
      | _ => none
  termination_by structural fuel

  private def evalNicheDiscriminantIntTy? (bundle : PolyBundle) (ne : NicheEnv) (ptyId : PolyTyId)
      (fuel : Nat) : Option IntType :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let u8It : IntType := { signed := .Unsigned, size := ⟨1⟩ }
      let isizeIt : IntType := { signed := .Signed, size := ⟨bundle.targetPtrBytes⟩ }
      match bundle.polyTypes[unwrapPolyAlias0 bundle ptyId]? with
      | none => none
      | some d =>
        match d with
        | .Never => some u8It
        | .Int _ | .Bool | .Char | .RawByte | .Ref _ _ | .Box _ _ | .RawPtr _ | .FnDef | .FnPtr
        | .Array _ _ | .Slice _ | .DynTrait .. | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _ =>
          some u8It
        | .Pattern base _ => evalNicheDiscriminantIntTy? bundle ne base fuel'
        | .TypeVar 0 vid =>
          match ne with
          | .mk tyVals _ _ _ =>
            match tyVals[vid]? with
            | some (.resolved rSelf) =>
              if rSelf.nominalKey == .never then some u8It
              else if !rSelf.isPointeeOnly then
                match rSelf.ty with
                | .Enum _ discTy _ _ _ => some discTy
                | _ => some u8It
              else
                match rSelf.nominalKey with
                | .adt dId _ _ =>
                  match bundle.adts.find? (·.id == dId) with
                  | some adt =>
                    match adt.kind with
                    | .Enum vs => some (if vs.isEmpty then isizeIt else adt.enumDiscrTy.getD isizeIt)
                    | _ => some u8It
                  | none => some u8It
                | _ => some u8It
            | some (.closure pid pEnv) => evalNicheDiscriminantIntTy? bundle pEnv pid fuel'
            | none => none
        | .Adt declId tArgs cArgs trArgs =>
          match bundle.adts.find? (·.id == declId) with
          | some adt =>
            match adt.kind with
            | .Alias inner =>
              evalNicheDiscriminantIntTy? bundle (nicheEnvFromPoly tArgs cArgs trArgs ne) inner fuel'
            | .Enum vs => some (if vs.isEmpty then isizeIt else adt.enumDiscrTy.getD isizeIt)
            | _ => some u8It
          | none => none
        | .TraitType trId assocId extraTys extraConsts extraTrs =>
          match resolveNicheTraitRef bundle ne trId fuel' with
          | some (.polyImpl implId tArgs cArgs trArgs pEnv) =>
            match bundle.traitImpls.find? (·.id == implId) with
            | some timpl =>
              match timpl.types.find? (fun p => p.1 == assocId) with
              | some (_, assocPolyTy) =>
                let subEnv : NicheEnv := .mk
                  (tArgs.map (.closure · pEnv) ++ extraTys.map (.closure · ne))
                  (cArgs.map (.closure · pEnv) ++ extraConsts.map (.closure · ne))
                  (trArgs.map (.closure · pEnv) ++ extraTrs.map (.closure · ne))
                  none
                evalNicheDiscriminantIntTy? bundle subEnv assocPolyTy fuel'
              | none => none
            | none => none
          | some (.polyBuiltin assocs _ pointeeSelfTy? pEnv) =>
            match assocs.find? (fun p => p.1 == assocId) with
            | some (_, assocPolyTy) => evalNicheDiscriminantIntTy? bundle pEnv assocPolyTy fuel'
            | none =>
              if assocId == 0 && pointeeSelfTy?.isSome then some u8It else none
          | some (.nicheDyn tid assocs superPath argKeys valKeys nonSelfArgKey?) =>
            match lookupNicheDynAssocCandidatesWithArgs? assocs argKeys valKeys tid assocId superPath nonSelfArgKey? with
            | some (first :: rest) =>
              let evalVal : NicheTyVal → Option IntType
                | .resolved r =>
                  if r.nominalKey == .never then some u8It
                  else if !r.isPointeeOnly then
                    match r.ty with
                    | .Enum _ discTy _ _ _ => some discTy
                    | _ => some u8It
                  else
                    match r.nominalKey with
                    | .adt dId _ _ =>
                      match bundle.adts.find? (·.id == dId) with
                      | some adt =>
                        match adt.kind with
                        | .Enum vs => some (if vs.isEmpty then isizeIt else adt.enumDiscrTy.getD isizeIt)
                        | _ => some u8It
                      | none => some u8It
                    | _ => some u8It
                | .closure pid pEnv => evalNicheDiscriminantIntTy? bundle pEnv pid fuel'
              match evalVal first with
              | some it0 => if rest.all (fun v => evalVal v == some it0) then some it0 else none
              | none => none
            | _ => none
          | some (.resolved (.Impl implId implTys implConsts implTrs)) =>
            match bundle.traitImpls.find? (·.id == implId) with
            | some timpl =>
              match timpl.types.find? (fun p => p.1 == assocId) with
              | some (_, assocPolyTy) =>
                let subEnv : NicheEnv := .mk
                  (implTys.map .resolved ++ extraTys.map (.closure · ne))
                  (implConsts.map .resolved ++ extraConsts.map (.closure · ne))
                  (implTrs.map .resolved ++ extraTrs.map (.closure · ne))
                  none
                evalNicheDiscriminantIntTy? bundle subEnv assocPolyTy fuel'
              | none => none
            | none => none
          | some (.resolved (.Builtin _ assocTypes _)) =>
            match assocTypes.find? (fun p => p.1 == assocId) with
            | some (_, r) =>
              if r.nominalKey == .never then some u8It
              else match r.ty with
                | .Enum _ discTy _ _ _ => some discTy
                | _ => some u8It
            | none => none
          | some (.resolved (.Dyn tid _ _ assocTypes _ superPath argKeys valKeys nonSelfArgKey?)) =>
            match lookupDynAssocWithArgs? ResolvedTy.beqExact assocTypes argKeys valKeys tid assocId superPath nonSelfArgKey? with
            | some r =>
              if r.nominalKey == .never then some u8It
              else match r.ty with
                | .Enum _ discTy _ _ _ => some discTy
                | _ => some u8It
            | none => none
          | _ => none
        | _ => none
  termination_by structural fuel

  /-- Lazily reduce a `TraitRefId` under `NicheEnv` without touching `LayoutOracle` (`R23-H1`). -/
  def resolveNicheTraitRef (bundle : PolyBundle) (ne : NicheEnv) (trId : TraitRefId)
      (fuel : Nat) : Option NicheTraitRef :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match bundle.traitRefs[trId]? with
      | some (.Clause 0 cid _) =>
        match ne with
        | .mk _ _ trVals _ =>
          match trVals[cid]? with
          | some (.resolved r) => some (.resolved r)
          | some (.closure tid pEnv) => resolveNicheTraitRef bundle pEnv tid fuel'
          | none => none
      | some (.TraitImpl implId _ tArgs cArgs trArgs) =>
        some (.polyImpl implId tArgs cArgs trArgs ne)
      | some (.BuiltinOrAuto tid isNoop parents assocs pointeeSelfTy? isCopyClone) =>
        if isNoop then
          some (.resolved .NoopDestruct)
        else if ((bundle.traits.find? (·.id == tid)).bind (·.langItem)) == some "DiscriminantKind" then
          if assocs.any (·.1 == 0) then
            some (.polyBuiltin assocs parents none ne)
          else
            match pointeeSelfTy? with
            | some selfPolyTy =>
              match evalNicheDiscriminantIntTy? bundle ne selfPolyTy fuel' with
              | some discIt =>
                let al := (Align.fromBytes discIt.size.bytes.toNat).getD Align.ONE
                let rDisc : ResolvedTy := {
                  ty := .Int discIt
                  pointee := {
                    layout := .Sized discIt.size al
                    inhabited := true
                    unsafe_cells := .Sized []
                    freeze := true
                    unpin := true
                  }
                  nominalKey := .int discIt
                }
                some (.resolved (.Builtin tid [(0, rDisc)] isCopyClone))
              | none => none
            | none => some (.polyBuiltin assocs parents none ne)
        else
          some (.polyBuiltin assocs parents pointeeSelfTy? ne)
      | some (.SelfId tid) =>
        match ne with
        | .mk _ _ trVals selfTr? =>
          let matchSelf : NicheTrVal → Option NicheTraitRef
            | .resolved tr@(.Dyn dynTid ..) => if dynTid == tid then some (.resolved tr) else none
            | .resolved tr@(.Impl implId _ _ _) =>
              match bundle.traitImpls.find? (·.id == implId) with
              | some timpl => if timpl.traitId == tid then some (.resolved tr) else none
              | none => none
            | .resolved tr@(.Builtin bTid _ _) => if bTid == tid then some (.resolved tr) else none
            | .closure cid pEnv =>
              match resolveNicheTraitRef bundle pEnv cid fuel' with
              | some r@(.nicheDyn dynTid _ _ _ _ _) =>
                if dynTid == tid then some r else none
              | some r@(.polyImpl implId _ _ _ _) =>
                match bundle.traitImpls.find? (·.id == implId) with
                | some timpl => if timpl.traitId == tid then some r else none
                | none => none
              | some r@(.resolved (.Dyn dynTid ..)) =>
                if dynTid == tid then some r else none
              | some r@(.resolved (.Impl implId _ _ _)) =>
                match bundle.traitImpls.find? (·.id == implId) with
                | some timpl => if timpl.traitId == tid then some r else none
                | none => none
              | some r@(.resolved (.Builtin bTid _ _)) => if bTid == tid then some r else none
              | _ => none
            | _ => none
          match selfTr? with
          | some selfTr => matchSelf selfTr
          | none => trVals.findSome? matchSelf
      | some (.Dyn tid tArgs cArgs) =>
        let nonSelfArgKey? := evalNicheTraitArgKey? bundle ne (tArgs.drop 1) cArgs fuel'
        match tArgs[0]? with
        | some sp =>
          (evalNicheDynAssocs? bundle ne sp fuel').map fun (assocs, argKeys, valKeys) =>
            .nicheDyn tid assocs [] argKeys valKeys nonSelfArgKey?
        | none => some (.nicheDyn tid [] [] [] [] nonSelfArgKey?)
      | some (.ParentClause baseId cid tid pTypeArgs pConstArgs) =>
        let nonSelfArgKey? := evalNicheTraitArgKey? bundle ne (pTypeArgs.drop 1) pConstArgs fuel'
        let parentSelfSuper (baseTid : Nat) : Bool :=
          match bundle.traits.find? (·.id == baseTid) with
          | some td =>
            match td.impliedSelfClauseIds with
            | some ids => ids.contains cid
            | none =>
              match pTypeArgs[0]? with
              | some sp => !(match bundle.polyTypes[unwrapPolyAlias0 bundle sp]? with | some (.TraitType ..) => true | _ => false)
              | none => true
          | none =>
            match pTypeArgs[0]? with
            | some sp => !(match bundle.polyTypes[unwrapPolyAlias0 bundle sp]? with | some (.TraitType ..) => true | _ => false)
            | none => true
        match resolveNicheTraitRef bundle ne baseId fuel' with
        | some (.polyImpl implId tArgs cArgs trArgs pEnv) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.impliedTraitRefs[cid]? with
            | some parentId => resolveNicheTraitRef bundle (nicheEnvFromPoly tArgs cArgs trArgs pEnv) parentId fuel'
            | none => none
          | none => none
        | some (.polyBuiltin _ parents _ pEnv) =>
          match parents[cid]? with
          | some parentId => resolveNicheTraitRef bundle pEnv parentId fuel'
          | none => none
        | some (.nicheDyn baseTid assocs superPath argKeys valKeys _) =>
          if parentSelfSuper baseTid == true then
            some (.nicheDyn tid assocs (superPath ++ [cid]) argKeys valKeys nonSelfArgKey?)
          else
            match pTypeArgs[0]? with
            | some sp =>
              (evalNicheDynAssocs? bundle ne sp fuel').map fun (innerAssocs, innerArgKeys, innerValKeys) =>
                .nicheDyn tid innerAssocs [] innerArgKeys innerValKeys nonSelfArgKey?
            | none => none
        | some (.resolved (.Impl implId implTys implConsts implTrs)) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.impliedTraitRefs[cid]? with
            | some parentId =>
              resolveNicheTraitRef bundle
                (.mk (implTys.map .resolved) (implConsts.map .resolved) (implTrs.map .resolved) none)
                parentId fuel'
            | none => none
          | none => none
        | some (.resolved (.Dyn baseTid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath dynArgKeys dynValKeys _)) =>
          if parentSelfSuper baseTid == true then
            some (.resolved (.Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs (dynSuperPath ++ [cid])
              dynArgKeys dynValKeys nonSelfArgKey?))
          else
            match pTypeArgs[0]? with
            | some sp =>
              (evalNicheDynAssocs? bundle ne sp fuel').map fun (innerAssocs, innerArgKeys, innerValKeys) =>
                .nicheDyn tid innerAssocs [] innerArgKeys innerValKeys nonSelfArgKey?
            | none => none
        | some (.resolved (.Builtin _ _ _)) =>
          match bundle.traitRefs[baseId]? with
          | some (.BuiltinOrAuto _ _ parents _ _ _) =>
            match parents[cid]? with
            | some parentId => resolveNicheTraitRef bundle ne parentId fuel'
            | none => none
          | _ => none
        | _ => none
      | some (.ItemClause baseId assocId clauseIdx tid extraTys extraConsts extraTrs traitTypeArgs traitConstArgs) =>
        let nonSelfArgKey? := evalNicheTraitArgKey? bundle ne (traitTypeArgs.drop 1) traitConstArgs fuel'
        match resolveNicheTraitRef bundle ne baseId fuel' with
        | some (.polyImpl implId tArgs cArgs trArgs pEnv) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.typeClauses.find? (fun p => p.1 == assocId) with
            | some (_, clauses) =>
              match clauses[clauseIdx]? with
              | some subId =>
                let subEnv : NicheEnv := .mk
                  (tArgs.map (.closure · pEnv) ++ extraTys.map (.closure · ne))
                  (cArgs.map (.closure · pEnv) ++ extraConsts.map (.closure · ne))
                  (trArgs.map (.closure · pEnv) ++ extraTrs.map (.closure · ne))
                  none
                resolveNicheTraitRef bundle subEnv subId fuel'
              | none => none
            | none => none
          | none => none
        | some (.nicheDyn baseTid assocs superPath argKeys valKeys baseNonSelfArgKey?) =>
          match lookupNicheDynAssocCandidatesWithArgs? assocs argKeys valKeys baseTid assocId superPath baseNonSelfArgKey? with
          | some cands =>
            let evalCand : NicheTyVal →
                Option (List (Nat × Nat × List Nat × Option NicheTyVal) × List (Option DynTraitArgKey) × List NominalTyKey)
              | .resolved rSelf =>
                match rSelf.ty with
                | .TraitObject _ =>
                  some (rSelf.dynAssocs.map (fun (trTid, aid, dsp, v?) =>
                      (trTid, aid, dsp, v?.map fun d => .resolved d.toResolvedTy)),
                    rSelf.dynAssocArgKeys, rSelf.dynAssocValKeys)
                | _ => none
              | .closure pid pEnv => evalNicheDynAssocs? bundle pEnv pid fuel'
            ((cands.mapM evalCand).bind mergeNicheDynAssocs?).map fun (innerAssocs, innerArgKeys, innerValKeys) =>
              .nicheDyn tid innerAssocs [] innerArgKeys innerValKeys nonSelfArgKey?
          | none => none
        | some (.resolved (.Impl implId implTys implConsts implTrs)) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.typeClauses.find? (fun p => p.1 == assocId) with
            | some (_, clauses) =>
              match clauses[clauseIdx]? with
              | some subId =>
                let subEnv : NicheEnv := .mk
                  (implTys.map .resolved ++ extraTys.map (.closure · ne))
                  (implConsts.map .resolved ++ extraConsts.map (.closure · ne))
                  (implTrs.map .resolved ++ extraTrs.map (.closure · ne))
                  none
                resolveNicheTraitRef bundle subEnv subId fuel'
              | none => none
            | none => none
          | none => none
        | some (.resolved (.Dyn baseTid _ _ dynAssocs _ dynSuperPath dynArgKeys dynValKeys baseNonSelfArgKey?)) =>
          match lookupDynAssocWithArgs? ResolvedTy.beqExact dynAssocs dynArgKeys dynValKeys baseTid assocId dynSuperPath baseNonSelfArgKey? with
          | some rSelf =>
            match rSelf.ty with
            | .TraitObject _ =>
              let innerAssocs := rSelf.dynAssocs.map fun (trTid, aid, dsp, v?) =>
                (trTid, aid, dsp, v?.map fun d => .resolved d.toResolvedTy)
              some (.nicheDyn tid innerAssocs [] rSelf.dynAssocArgKeys rSelf.dynAssocValKeys nonSelfArgKey?)
            | _ => none
          | none => none
        | _ => none
      | _ => none
  termination_by structural fuel

  /-- Compute `ReprCNicheTree` directly from `(PolyAdtDecl, NicheEnv, MiniRust.Ty)` without
      querying `LayoutOracle` (`R23-H1`), mirroring `LLBC/Oracle.lean:monoReprCNicheTree` bit-for-bit.
      Eliminates both mutual-cycle Pass-2/3 oracle misses (`Node -> Inner -> MyPtr<Node>`) and
      self-generic cycle fuel exhaustion (`Node { inner: Inner<Node> }`). -/
  private def polyReprCNicheTreeAdt (ptrBytes : Int) (bundle : PolyBundle) (subEnv : NicheEnv)
      (adt : PolyAdtDecl) (monoTy : Ty) (fuel : Nat) : ReprCNicheTree :=
    match fuel with
    | 0 => .none
    | fuel' + 1 =>
      if !tyHasEnum monoTy || adt.isBox || adt.isPhantomPinned then .none
      else if (adt.isUnsafeCell || adt.isUnsafePinned) && adt.kind == .Opaque then
        match monoTy, subEnv with
        | .Tuple [(foff, fty)] _ none, .mk (innerVal :: _) _ _ _ =>
          let nt :=
            if !tyHasEnum fty then .none
            else match innerVal with
              | .resolved rIn => rIn.nicheTree
              | .closure pid pEnv => polyReprCNicheTree ptrBytes bundle pEnv pid fty fuel'
          ReprCNicheTree.mkFields [(foff.bytes, (tySizeBytes? ptrBytes fty).getD 0, nt)]
        | _, _ => .none
      else match adt.kind with
      | .Alias inner => polyReprCNicheTree ptrBytes bundle subEnv inner monoTy fuel'
      | .Struct fs =>
        match monoTy with
        | .Tuple tFields _ none =>
          if tFields.length != fs.length then .none
          else
            let fts := (tFields.zip fs).map fun ((foff, fty), f) =>
              (foff.bytes, (tySizeBytes? ptrBytes fty).getD 0,
                if !tyHasEnum fty then .none
                else polyReprCNicheTree ptrBytes bundle subEnv f fty fuel')
            ReprCNicheTree.mkFields fts
        | _ => .none
      | .Enum vs =>
        let orderedDiscs := vs.map fun (_, d, _) => d
        if adt.repr.reprAlgo == .C then
          computeReprCEnumNicheTree ptrBytes monoTy orderedDiscs
            (adt.repr.explicitDiscrType <|> adt.enumDiscrTy)
        else match monoTy with
        | .Enum vmap _ disc _ _ =>
          let inhabVars := vmap.entries.filter fun (_, v) => tyLayoutInhabited v.ty fuel'
          if inhabVars.length == 1 && (disc matches .Known _) then
            match inhabVars with
            | [(liveDisc, liveVar)] =>
              if liveVar.tagger.entries.isEmpty then
                match vs.find? (fun (_, d, _) => d == liveDisc), liveVar.ty with
                | some (_, _, vFields), .Tuple tFields _ none =>
                  if tFields.length != vFields.length then .none
                  else
                    let fts := (tFields.zip vFields).map fun ((foff, fty), f) =>
                      (foff.bytes, (tySizeBytes? ptrBytes fty).getD 0,
                        if !tyHasEnum fty then .none
                        else polyReprCNicheTree ptrBytes bundle subEnv f fty fuel')
                    ReprCNicheTree.mkSinglePayload (ReprCNicheTree.mkFields fts)
                | _, _ => .none
              else .none
            | _ => .none
          else
            match disc with
            | .Branch tagOff tagIntTy fb children =>
              let tagBytes := tagIntTy.size.bytes
              let bits := 8 * tagBytes.toNat
              let modVal : Int := (2 : Int) ^ bits
              let untaggedDisc? : Option Int := match fb with
                | .Known ud => some ud
                | .Invalid =>
                  if bits == 0 || bits > 128 || !(children.entries.any fun (_, c) => c == .Invalid) then none
                  else
                    let cands : List (Int × Int) := orderedDiscs.filterMap fun d =>
                      match vmap.get d with
                      | some var =>
                        if var.tagger.entries.isEmpty && !isAbsentVariantMiniTy ptrBytes var.ty then
                          match scalarRangeAtOffsetWithTree? ptrBytes var.ty .none tagOff.bytes tagBytes with
                          | some ivs =>
                            let validCnt := ivs.foldl (fun acc (lo, hi) => acc + (hi - lo)) (0 : Int)
                            if !ivs.isEmpty && ivs != [(0, modVal)] && 0 < validCnt && validCnt < modVal then
                              some (d, validCnt)
                            else none
                          | none => none
                        else none
                      | none => none
                    match cands with
                    | [] => none
                    | first :: rest =>
                      some ((rest.foldl (fun (bestD, bestCnt) (d, cnt) =>
                        if cnt < bestCnt then (d, cnt) else (bestD, bestCnt)) first).1)
                | _ => none
              match untaggedDisc? with
              | none => .none
              | some untaggedDisc =>
                match vmap.get untaggedDisc, vs.find? (fun (_, d, _) => d == untaggedDisc) with
                | some uvar, some (_, _, vFields) =>
                  match uvar.ty with
                  | .Tuple tFields _ none =>
                    if tFields.length != vFields.length then .none
                    else
                      let fts := (tFields.zip vFields).map fun ((foff, fty), f) =>
                        (foff.bytes, (tySizeBytes? ptrBytes fty).getD 0,
                          if !tyHasEnum fty then .none
                          else polyReprCNicheTree ptrBytes bundle subEnv f fty fuel')
                      computeNicheEnumTreeWithUninhab ptrBytes monoTy orderedDiscs untaggedDisc (ReprCNicheTree.mkFields fts)
                  | _ => .none
                | _, _ => .none
            | _ => .none
        | _ => .none
      | .Union _ | .Opaque => .none
  termination_by structural fuel

  /-- Compute `ReprCNicheTree` for `(PolyTyId, NicheEnv, MiniRust.Ty)` with zero oracle lookups. -/
  private def polyReprCNicheTree (ptrBytes : Int) (bundle : PolyBundle) (ne : NicheEnv)
      (ptyId : PolyTyId) (monoTy : Ty) (fuel : Nat := 64) : ReprCNicheTree :=
    match fuel with
    | 0 => .none
    | fuel' + 1 =>
      if !bundle.hasReprCEnum || !tyHasEnum monoTy then .none
      else match bundle.polyTypes[ptyId]? with
      | some (.Array elem _) =>
        match monoTy with
        | .Array mElem cnt =>
          if cnt == 0 then .none
          else ReprCNicheTree.mkArray (polyReprCNicheTree ptrBytes bundle ne elem mElem fuel')
        | _ => .none
      | some (.Pattern base _) =>
        match monoTy with
        | .PatternedPrim mBase _ => polyReprCNicheTree ptrBytes bundle ne base mBase fuel'
        | _ => .none
      | some (.TypeVar 0 vid) =>
        match ne with
        | .mk tyVals _ _ _ =>
          match tyVals[vid]? with
          | some (.resolved r) => r.nicheTree
          | some (.closure pid pEnv) => polyReprCNicheTree ptrBytes bundle pEnv pid monoTy fuel'
          | none => .none
      | some (.Adt declId tArgs cArgs trArgs) =>
        match bundle.adts.find? (·.id == declId) with
        | some adt =>
          polyReprCNicheTreeAdt ptrBytes bundle (nicheEnvFromPoly tArgs cArgs trArgs ne) adt monoTy fuel'
        | none => .none
      | some (.TraitType trId assocId extraTys extraConsts extraTrs) =>
        match resolveNicheTraitRef bundle ne trId fuel' with
        | some (.polyImpl implId tArgs cArgs trArgs pEnv) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.types.find? (fun p => p.1 == assocId) with
            | some (_, assocPolyTy) =>
              let subEnv : NicheEnv := .mk
                (tArgs.map (.closure · pEnv) ++ extraTys.map (.closure · ne))
                (cArgs.map (.closure · pEnv) ++ extraConsts.map (.closure · ne))
                (trArgs.map (.closure · pEnv) ++ extraTrs.map (.closure · ne))
                none
              polyReprCNicheTree ptrBytes bundle subEnv assocPolyTy monoTy fuel'
            | none => .none
          | none => .none
        | some (.polyBuiltin assocs _ _ pEnv) =>
          match assocs.find? (fun p => p.1 == assocId) with
          | some (_, assocPolyTy) => polyReprCNicheTree ptrBytes bundle pEnv assocPolyTy monoTy fuel'
          | none => .none
        | some (.nicheDyn tid assocs superPath argKeys valKeys nonSelfArgKey?) =>
          match lookupNicheDynAssocCandidatesWithArgs? assocs argKeys valKeys tid assocId superPath nonSelfArgKey? with
          | some (first :: rest) =>
            let evalVal : NicheTyVal → ReprCNicheTree
              | .resolved r => r.nicheTree
              | .closure pid pEnv => polyReprCNicheTree ptrBytes bundle pEnv pid monoTy fuel'
            let t0 := evalVal first
            if rest.all (fun v => evalVal v == t0) then t0 else .none
          | _ => .none
        | some (.resolved (.Impl implId implTys implConsts implTrs)) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.types.find? (fun p => p.1 == assocId) with
            | some (_, assocPolyTy) =>
              let subEnv : NicheEnv := .mk
                (implTys.map .resolved ++ extraTys.map (.closure · ne))
                (implConsts.map .resolved ++ extraConsts.map (.closure · ne))
                (implTrs.map .resolved ++ extraTrs.map (.closure · ne))
                none
              polyReprCNicheTree ptrBytes bundle subEnv assocPolyTy monoTy fuel'
            | none => .none
          | none => .none
        | some (.resolved (.Builtin _ assocTypes _)) =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) => r.nicheTree
          | none => .none
        | some (.resolved (.Dyn tid _ _ assocTypes _ superPath argKeys valKeys nonSelfArgKey?)) =>
          match lookupDynAssocWithArgs? ResolvedTy.beqExact assocTypes argKeys valKeys tid assocId superPath nonSelfArgKey? with
          | some r => r.nicheTree
          | none => .none
        | _ => .none
      | _ => .none
  termination_by structural fuel
end

private def typeVarIsCycleStub (bundle : PolyBundle) (env : MonoEnv) (id : PolyTyId) : Bool :=
  match bundle.polyTypes[id]? with
  | some (.TypeVar 0 vid) => (env.tyArgs[vid]?.map (·.isCycleStub)).getD false
  | _ => false

private def nominalStubResolvedTy (nominalKey : NominalTyKey) : ResolvedTy := {
  ty := unitTy
  pointee := {
    layout := .Sized Size.ZERO Align.ONE
    inhabited := true
    unsafe_cells := .Sized []
    freeze := true
    unpin := true
  }
  isPointeeOnly := true
  nominalKey
}

private def nominalKeyMayContainCoroutine (bundle : PolyBundle) : NominalTyKey → Nat → Bool
  | _, 0 => true
  | nk, fuel' + 1 =>
    match nk with
    | .int _ | .bool | .char | .rawByte | .never
    | .ref _ _ | .nonNull _ | .dynMetadata _ | .ptrMetadata _ => false
    | .box p a? =>
      nominalKeyMayContainCoroutine bundle p fuel' ||
      (a?.map (nominalKeyMayContainCoroutine bundle · fuel') |>.getD false)
    | .array e len => len != 0 && nominalKeyMayContainCoroutine bundle e fuel'
    | .slice e | .pattern e _ => nominalKeyMayContainCoroutine bundle e fuel'
    | .adt dId subNoms _ =>
      adtMayContainCoroutine bundle dId ||
      subNoms.any (nominalKeyMayContainCoroutine bundle · fuel')
    | .unknown => true

mutual
  private def isProvablyBitwiseClonePair (bundle : PolyBundle) (nk : NominalTyKey) (ty : Ty)
      (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match ty with
      | .Ptr (.Box _) | .Ptr (.Ref .Mutable _) | .Slice _ | .TraitObject _ => false
      | _ =>
        match nk with
        | .int _ | .bool | .char | .rawByte | .never
        | .ref .Immutable _ | .nonNull _ | .dynMetadata _ | .ptrMetadata _ => true
        | .ref .Mutable _ | .box _ _ | .slice _ => false
        | .pattern base _ =>
          let innerTy := match ty with | .PatternedPrim inner _ => inner | t => t
          isProvablyBitwiseClonePair bundle base innerTy fuel'
        | .array elem len =>
          len == 0 || match ty with
            | .Array elemTy _ => isProvablyBitwiseClonePair bundle elem elemTy fuel'
            | _ => false
        | .adt dId subNoms _ =>
          match bundle.adts.find? (·.id == dId) with
          | none => false
          | some adt =>
            if adt.isBox || adt.isCoroutine then false
            else if adt.isPhantomData then true
            else if adt.isTuple then
              match ty with
              | .Tuple fields _ none =>
                fields.length == subNoms.length &&
                isProvablyBitwiseCloneTupleFields bundle subNoms fields fuel'
              | _ => false
            else if adt.name.endsWith "::Closure" then
              let hasCloneImpl := bundle.traitImpls.any fun c =>
                !c.isNegative &&
                ((bundle.traits.find? (·.id == c.traitId)).bind (·.langItem)) == some "Clone" &&
                match c.implTypeArgs[0]? with
                | some p =>
                  match getPolyTy? bundle (unwrapPolyAlias0 bundle p) with
                  | .ok (.Adt cid _ _ _) => cid == dId
                  | _ => false
                | none => false
              if hasCloneImpl then false
              else
                match adt.kind, ty with
                | .Struct fs, .Tuple fields _ none =>
                  fs.length == fields.length &&
                  isProvablyBitwiseCloneClosureFields bundle subNoms fs fields fuel'
                | _, _ => false
            else false
        | .unknown =>
          isProvablyBitwiseCloneUnknownTy ty fuel'
  termination_by structural fuel

  private def isProvablyBitwiseCloneTupleFields (bundle : PolyBundle)
      (subNoms : List NominalTyKey) (fields : List (Offset × Ty)) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match subNoms, fields with
      | [], [] => true
      | sn :: sns, (_, fty) :: fs =>
        isProvablyBitwiseClonePair bundle sn fty fuel' &&
        isProvablyBitwiseCloneTupleFields bundle sns fs fuel'
      | _, _ => false
  termination_by structural fuel

  private def isProvablyBitwiseCloneClosureFields (bundle : PolyBundle)
      (argNoms : List NominalTyKey) (fPolys : List PolyTyId) (fields : List (Offset × Ty))
      (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match fPolys, fields with
      | [], [] => true
      | fp :: fps, (_, fty) :: fs =>
        let fNom? : Option NominalTyKey :=
          match getPolyTy? bundle (unwrapPolyAlias0 bundle fp) with
          | .ok (.TypeVar 0 vid) => argNoms[vid]?
          | .ok (.Int it) => some (.int it)
          | .ok .Bool => some .bool
          | .ok .Char => some .char
          | .ok .RawByte => some .rawByte
          | .ok .Never => some .never
          | .ok (.Ref mutbl _) => some (.ref mutbl .unknown)
          | .ok (.RawPtr _) | .ok .FnDef | .ok .FnPtr | .ok (.VTablePtr _) => some .unknown
          | .ok (.PtrMetadata _) => some (.ptrMetadata .unknown)
          | .ok (.DynMetadata _) => some (.dynMetadata .unknown)
          | _ => none
        (match fNom? with
         | some fnk => isProvablyBitwiseClonePair bundle fnk fty fuel'
         | none => false) &&
        isProvablyBitwiseCloneClosureFields bundle argNoms fps fs fuel'
      | _, _ => false
  termination_by structural fuel

  private def isProvablyBitwiseCloneUnknownTy (ty : Ty) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match ty with
      | .Int _ | .Bool => true
      | .Ptr (.Ref .Immutable _) | .Ptr (.Raw _) | .Ptr .FnPtr | .Ptr (.VTablePtr _) => true
      | .PatternedPrim inner _ => isProvablyBitwiseCloneUnknownTy inner fuel'
      | .Array elem cnt => cnt == 0 || isProvablyBitwiseCloneUnknownTy elem fuel'
      | _ => ty == unitTy
  termination_by structural fuel
end

/-- True iff `r` is structurally guaranteed to use compiler-builtin bitwise `Clone`
    (primitives, shared refs, raw/fn/vtable pointers, `FnDef`s, `PhantomData`/`NonNull`/`DynMetadata`,
    arrays thereof, or tuples/closures whose elements are all recursively bitwise-`Clone`),
    NEVER a user struct/enum/union/`Box`/`&mut` that could define custom `Clone` (`R43-C3-1`, `R43C2-1`). -/
def isProvablyBitwiseCloneResolvedTy (bundle : PolyBundle) (r : ResolvedTy) (fuel : Nat := 16) : Bool :=
  !r.isPointeeOnly && isProvablyBitwiseClonePair bundle r.nominalKey r.ty fuel

mutual
  private def isClosedPolyConst (bundle : PolyBundle) (c : PolyConst) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match c with
      | .Bool _ | .Int _ _ | .PtrNoProvenance _ => true
      | .Var _ _ | .Unsupported _ => false
      | .SizeOf t | .AlignOf t | .TypeId t | .OffsetOf t _ _ => isClosedPolyTy bundle t fuel'
      | .FnPtr _ ts cs trs | .VTablePtr _ _ ts cs trs =>
        isClosedPolyTyList bundle ts fuel' &&
        isClosedPolyConstList bundle cs fuel' &&
        isClosedPolyTraitRefList bundle trs fuel'
      | .TraitFnPtr tr _ ts cs trs st? =>
        isClosedPolyTraitRef bundle tr fuel' &&
        isClosedPolyTyList bundle ts fuel' &&
        isClosedPolyConstList bundle cs fuel' &&
        isClosedPolyTraitRefList bundle trs fuel' &&
        match st? with | some st => isClosedPolyTy bundle st fuel' | none => true
      | .GlobalRef _ ts cs =>
        isClosedPolyTyList bundle ts fuel' && isClosedPolyConstList bundle cs fuel'
      | .TraitVTablePtr tr _ | .TraitConst tr _ => isClosedPolyTraitRef bundle tr fuel'
  termination_by structural fuel

  private def isClosedPolyConstList (bundle : PolyBundle) (cs : List PolyConst) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match cs with
      | [] => true
      | c :: rest => isClosedPolyConst bundle c fuel' && isClosedPolyConstList bundle rest fuel'
  termination_by structural fuel

  private def isClosedPolyTy (bundle : PolyBundle) (id : PolyTyId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match bundle.polyTypes[id]? with
      | none => false
      | some d =>
        match d with
        | .Int _ | .Bool | .Char | .RawByte | .FnDef | .FnPtr | .Never | .VTablePtr _ => true
        | .TypeVar _ _ | .Unsupported _ => false
        | .Ref _ p | .RawPtr p | .Slice p | .PtrMetadata p | .DynMetadata p | .Pattern p _ =>
          isClosedPolyTy bundle p fuel'
        | .Box p a? =>
          isClosedPolyTy bundle p fuel' &&
          match a? with | some a => isClosedPolyTy bundle a fuel' | none => true
        | .Array e cnt => isClosedPolyTy bundle e fuel' && isClosedPolyConst bundle cnt fuel'
        | .Adt _ ts cs trs =>
          isClosedPolyTyList bundle ts fuel' &&
          isClosedPolyConstList bundle cs fuel' &&
          isClosedPolyTraitRefList bundle trs fuel'
        | .DynTrait _ assocs _ _ aargs =>
          assocs.all (fun (_, _, _, p?) => match p? with | some p => isClosedPolyTy bundle p fuel' | none => true) &&
          aargs.all (fun a? => match a? with
            | some (ts, cs) => isClosedPolyTyList bundle ts fuel' && isClosedPolyConstList bundle cs fuel'
            | none => true)
        | .TraitType tr _ ts cs trs =>
          isClosedPolyTraitRef bundle tr fuel' &&
          isClosedPolyTyList bundle ts fuel' &&
          isClosedPolyConstList bundle cs fuel' &&
          isClosedPolyTraitRefList bundle trs fuel'
  termination_by structural fuel

  private def isClosedPolyTyList (bundle : PolyBundle) (ids : List PolyTyId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match ids with
      | [] => true
      | i :: rest => isClosedPolyTy bundle i fuel' && isClosedPolyTyList bundle rest fuel'
  termination_by structural fuel

  private def isClosedPolyTraitRef (bundle : PolyBundle) (id : TraitRefId) (fuel : Nat := 32) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match bundle.traitRefs[id]? with
      | none => false
      | some d =>
        match d with
        | .Clause _ _ _ | .SelfId _ | .Unsupported _ => false
        | .TraitImpl _ _ ts cs trs =>
          isClosedPolyTyList bundle ts fuel' &&
          isClosedPolyConstList bundle cs fuel' &&
          isClosedPolyTraitRefList bundle trs fuel'
        | .ParentClause base _ _ ts cs =>
          isClosedPolyTraitRef bundle base fuel' &&
          isClosedPolyTyList bundle ts fuel' &&
          isClosedPolyConstList bundle cs fuel'
        | .BuiltinOrAuto _ _ parents assocs self? _ =>
          isClosedPolyTraitRefList bundle parents fuel' &&
          assocs.all (fun (_, p) => isClosedPolyTy bundle p fuel') &&
          match self? with | some s => isClosedPolyTy bundle s fuel' | none => true
        | .ItemClause base _ _ _ ts cs trs tts tcs =>
          isClosedPolyTraitRef bundle base fuel' &&
          isClosedPolyTyList bundle ts fuel' &&
          isClosedPolyConstList bundle cs fuel' &&
          isClosedPolyTraitRefList bundle trs fuel' &&
          isClosedPolyTyList bundle tts fuel' &&
          isClosedPolyConstList bundle tcs fuel'
        | .Dyn _ ts cs =>
          isClosedPolyTyList bundle ts fuel' && isClosedPolyConstList bundle cs fuel'
  termination_by structural fuel

  private def isClosedPolyTraitRefList (bundle : PolyBundle) (ids : List TraitRefId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match ids with
      | [] => true
      | i :: rest => isClosedPolyTraitRef bundle i fuel' && isClosedPolyTraitRefList bundle rest fuel'
  termination_by structural fuel
end

mutual
  private def extractClauseVisitTr (bundle : PolyBundle) (trId : TraitRefId) (f : Nat)
      (arr : Array (Option Nat)) : Array (Option Nat) :=
    match f with
    | 0 => arr
    | f' + 1 =>
      match bundle.traitRefs[trId]? with
      | some (.Clause 0 cid cTid) =>
        if cid < arr.size && arr[cid]!.isNone then arr.set! cid (some cTid) else arr
      | some (.TraitImpl _ _ ts _ trs) =>
        let arr1 := ts.foldl (fun a t => extractClauseVisitTy bundle t f' a) arr
        trs.foldl (fun a tr => extractClauseVisitTr bundle tr f' a) arr1
      | some (.ParentClause base _ _ ts _) =>
        let arr1 := extractClauseVisitTr bundle base f' arr
        ts.foldl (fun a t => extractClauseVisitTy bundle t f' a) arr1
      | some (.BuiltinOrAuto _ _ ps as_ self? _) =>
        let arr1 := ps.foldl (fun a tr => extractClauseVisitTr bundle tr f' a) arr
        let arr2 := as_.foldl (fun a (_, t) => extractClauseVisitTy bundle t f' a) arr1
        match self? with | some s => extractClauseVisitTy bundle s f' arr2 | none => arr2
      | some (.ItemClause base _ _ _ ts _ trs tts _) =>
        let arr1 := extractClauseVisitTr bundle base f' arr
        let arr2 := ts.foldl (fun a t => extractClauseVisitTy bundle t f' a) arr1
        let arr3 := trs.foldl (fun a tr => extractClauseVisitTr bundle tr f' a) arr2
        tts.foldl (fun a t => extractClauseVisitTy bundle t f' a) arr3
      | some (.Dyn _ ts _) =>
        ts.foldl (fun a t => extractClauseVisitTy bundle t f' a) arr
      | _ => arr
  termination_by structural f

  private def extractClauseVisitTy (bundle : PolyBundle) (tyId : PolyTyId) (f : Nat)
      (arr : Array (Option Nat)) : Array (Option Nat) :=
    match f with
    | 0 => arr
    | f' + 1 =>
      match bundle.polyTypes[tyId]? with
      | some (.Ref _ p) | some (.RawPtr p) | some (.Slice p) | some (.Array p _)
      | some (.PtrMetadata p) | some (.DynMetadata p) | some (.Pattern p _) =>
        extractClauseVisitTy bundle p f' arr
      | some (.Box p a?) =>
        let arr1 := extractClauseVisitTy bundle p f' arr
        match a? with | some a => extractClauseVisitTy bundle a f' arr1 | none => arr1
      | some (.Adt _ ts _ trs) =>
        let arr1 := ts.foldl (fun a t => extractClauseVisitTy bundle t f' a) arr
        trs.foldl (fun a tr => extractClauseVisitTr bundle tr f' a) arr1
      | some (.TraitType tr _ ts _ trs) =>
        let arr1 := extractClauseVisitTr bundle tr f' arr
        let arr2 := ts.foldl (fun a t => extractClauseVisitTy bundle t f' a) arr1
        trs.foldl (fun a tr => extractClauseVisitTr bundle tr f' a) arr2
      | _ => arr
  termination_by structural f
end

/-- Extract positional clause `traitId`s (`0 .. cand.numTraitClauses - 1`) for a generic
    `PolyTraitImpl` from `Clause 0 cid cTid` occurrences across its methods, `implTypeArgs`,
    `impliedTraitRefs`, `types`, and `typeClauses`. -/
private def extractImplClauseTraitIds (bundle : PolyBundle) (cand : PolyTraitImpl) :
    Array (Option Nat) := Id.run do
  let mut out : Array (Option Nat) := Array.replicate cand.numTraitClauses none
  for (_, mf) in cand.methods do
    for tr in mf.traitRefs do
      out := extractClauseVisitTr bundle tr 16 out
  for t in cand.implTypeArgs do
    out := extractClauseVisitTy bundle t 16 out
  for tr in cand.impliedTraitRefs do
    out := extractClauseVisitTr bundle tr 16 out
  for (_, t) in cand.types do
    out := extractClauseVisitTy bundle t 16 out
  for (_, trs) in cand.typeClauses do
    for tr in trs do
      out := extractClauseVisitTr bundle tr 16 out
  return out

/-- Lightweight `Program` stub whose `traits` map witnesses every `TraitName` appearing in
    `bundle.polyTypes` (`.DynTrait` / `.VTablePtr`) or `bundle.adts` (`.VTable`). Depends
    strictly on `bundle.polyTypes` and `bundle.adts` so `withFreshClosures` preserves it
    definitionally. -/
def bundleWitnessedProg (bundle : PolyBundle) : Program :=
  Id.run do
    let mut traitsMap : SpecMap TraitName (SpecSet TraitMethodName) := SpecMap.empty
    for pty in bundle.polyTypes do
      match pty with
      | .DynTrait tid .. | .VTablePtr tid =>
        traitsMap := (traitsMap.insert ⟨mkName tid⟩ SpecSet.empty).2
      | _ => pure ()
    for adt in bundle.adts do
      match adt.ptrMetadata with
      | some (.VTable tid) =>
        traitsMap := (traitsMap.insert ⟨mkName tid⟩ SpecSet.empty).2
      | _ => pure ()
    return {
      functions := SpecMap.empty
      start := ⟨mkName 0⟩
      globals := SpecMap.empty
      traits := traitsMap
      vtables := SpecMap.empty
    }

private def checkMonoTyIsInhabited? : Nat → Ty → Option Bool
  | 0, _ => none
  | fuel + 1, ty =>
    match ty with
    | .Bool | .Int _ | .Union _ _ _ _ => some true
    | .Ptr p =>
      some (match p.safePointee with | some pi => pi.inhabited | none => true)
    | .PatternedPrim inner pat =>
      match checkMonoTyIsInhabited? fuel inner with
      | none => none
      | some false => some false
      | some true =>
        some (match inner, pat with
          | .Int int_ty, .PatternedInt niches =>
            !(MiniRust.subtractIvs [MiniRust.intTypeBounds int_ty] niches).isEmpty
          | .Ptr _, .PatternedPtrNonNull => true
          | .PatternedPrim _ _, _ => true
          | _, _ => false)
    | .Tuple flds _ unsized =>
      if unsized.isNone then
        flds.foldr (fun (_, t) acc =>
          match checkMonoTyIsInhabited? fuel t with
          | none => none
          | some false => some false
          | some true => acc) (some true)
      else some false
    | .Array elem cnt =>
      if cnt == 0 then some true else checkMonoTyIsInhabited? fuel elem
    | .Enum ⟨entries⟩ _ _ _ _ =>
      entries.foldr (fun (_, ⟨vty, _⟩) acc =>
        match checkMonoTyIsInhabited? fuel vty with
        | none => none
        | some true => some true
        | some false => acc) (some false)
    | .Slice _ | .TraitObject _ => some false

private def checkMonoTyUsedBytes? (T : Type) [Target T] : Nat → Ty → Option (List (Offset × Size))
  | 0, _ => none
  | fuel + 1, ty =>
    match ty with
    | .Bool => some [(Size.ZERO, Size.fromBytesConst 1)]
    | .Int ity => some (if 0 < ity.size.raw then [(Size.ZERO, ity.size)] else [])
    | .Ptr ptr_type =>
      let psz := Target.ptrSize T
      some (if 0 < psz.raw then
        if ptr_type.metaKind == .None then [(Size.ZERO, psz)]
        else [(Size.ZERO, psz), (psz, psz)]
      else [])
    | .PatternedPrim inner _ => checkMonoTyUsedBytes? T fuel inner
    | .Tuple flds _ unsized =>
      if unsized.isNone then
        flds.foldr (fun (off, fty) acc =>
          match checkMonoTyUsedBytes? T fuel fty, acc with
          | some fb, some rb => some (MiniRust.shiftUsedBytes off fb ++ rb)
          | _, _ => none) (some [])
      else some []
    | .Array elem count =>
      match checkMonoTyUsedBytes? T fuel elem with
      | none => none
      | some ebytes =>
        some (if ebytes.isEmpty || count ≤ 0 then []
          else match elem.layout? T with
            | some (.Sized esz _) =>
              (List.range count.toNat).flatMap (fun i => MiniRust.shiftUsedBytes ⟨i * esz.raw⟩ ebytes)
            | _ => [])
    | .Union _ chunks _ _ => some (chunks.filter (fun (_, csz) => 0 < csz.raw))
    | .Enum ⟨entries⟩ _ _ _ _ =>
      entries.foldr (fun (_, ⟨vty, vtagger⟩) acc =>
        match checkMonoTyIsInhabited? fuel vty with
        | none => none
        | some false => acc
        | some true =>
          match checkMonoTyUsedBytes? T fuel vty, acc with
          | some vb, some rb =>
            some ((vb ++
              (vtagger.entries.filter (fun (_, (ity, _)) => 0 < ity.size.raw)).map
                (fun (off, (ity, _)) => (off, ity.size))) ++ rb)
          | _, _ => none) (some [])
    | .Slice _ | .TraitObject _ => some []

private def checkMonoTyValidScalars? (T : Type) [Target T] : Nat → Ty → Option MiniRust.ScalarEnv
  | 0, _ => none
  | fuel + 1, ty =>
    match ty with
    | .Bool => some [((Size.ZERO, Size.fromBytesConst 1), [(0, 2)])]
    | .Int ity =>
      some (if 0 < ity.size.raw then [((Size.ZERO, ity.size), [(0, MiniRust.intMod ity.size)])] else [])
    | .Ptr ptr_type =>
      let psz := Target.ptrSize T
      some (if 0 < psz.raw then
        let thinIvs :=
          if ptr_type.safePointee.isSome || ptr_type == .FnPtr then [(1, MiniRust.intMod psz)]
          else [(0, MiniRust.intMod psz)]
        if ptr_type.metaKind == .None then [((Size.ZERO, psz), thinIvs)]
        else [((Size.ZERO, psz), thinIvs), ((psz, psz), [(0, MiniRust.intMod psz)])]
      else [])
    | .PatternedPrim inner pat =>
      match inner, pat with
      | .Int ity, .PatternedInt niches =>
        some (if 0 < ity.size.raw then
          [((Size.ZERO, ity.size),
            MiniRust.toUnsignedIvs ity (MiniRust.subtractIvs [MiniRust.intTypeBounds ity] niches))]
        else [])
      | .Ptr a, .PatternedPtrNonNull =>
        let psz := Target.ptrSize T
        if 0 < psz.raw then
          match checkMonoTyValidScalars? T fuel (.Ptr a) with
          | none => none
          | some ptrScalars =>
            some (((Size.ZERO, psz), [(1, MiniRust.intMod psz)]) ::
              ptrScalars.filter (fun (k, _) => k != (Size.ZERO, psz)))
        else some []
      | inner', _ => checkMonoTyValidScalars? T fuel inner'
    | .Tuple flds _ unsized =>
      if unsized.isNone then
        flds.foldr (fun (off, fty) acc =>
          match checkMonoTyValidScalars? T fuel fty, acc with
          | some fs1, some fs2 => some (MiniRust.shiftScalars off fs1 ++ fs2)
          | _, _ => none) (some [])
      else some []
    | .Array elem count =>
      match checkMonoTyValidScalars? T fuel elem with
      | none => none
      | some escalars =>
        some (if escalars.isEmpty || count ≤ 0 then []
          else match elem.layout? T with
            | some (.Sized esz _) =>
              (List.range count.toNat).flatMap (fun i => MiniRust.shiftScalars ⟨i * esz.raw⟩ escalars)
            | _ => [])
    | .Union _ _ _ _ | .Slice _ | .TraitObject _ => some []
    | .Enum ⟨entries⟩ _ _ _ _ =>
      let envs? := entries.foldr (fun (_, ⟨vty, vtagger⟩) acc =>
        match checkMonoTyIsInhabited? fuel vty with
        | none => none
        | some false => acc
        | some true =>
          match checkMonoTyValidScalars? T fuel vty, acc with
          | some vs1, some rest => some (MiniRust.variantValidScalars vs1 vtagger :: rest)
          | _, _ => none) (some [])
      envs?.map MiniRust.mergeScalarEnvList

private def checkMonoDiscrComplete : Nat → Int → MiniRust.ScalarEnv → Discriminator → Bool
  | 0, _, _, _ => false
  | fuel + 1, expected, env, disc =>
    match disc with
    | .Known val => val == expected
    | .Invalid => false
    | .Branch off vty fb ⟨entries⟩ =>
      match MiniRust.lookupScalar env (off, vty.size) with
      | none => false
      | some uivs =>
        (entries.all fun ((s, e), child) =>
          let brUivs := MiniRust.interIvs uivs (MiniRust.toUnsignedIvs vty [(s, e)])
          if !brUivs.isEmpty then checkMonoDiscrComplete fuel expected (MiniRust.setScalar env (off, vty.size) brUivs) child
          else true) &&
        let fbUivs := MiniRust.subtractIvs uivs (MiniRust.toUnsignedIvs vty (entries.map Prod.fst))
        if !fbUivs.isEmpty then
          checkMonoDiscrComplete fuel expected (MiniRust.setScalar env (off, vty.size) fbUivs) fb
        else true
termination_by fuel => fuel

private def checkMonoDiscrTagsLeDefined : Nat → SpecMap Int Variant → MiniRust.ScalarEnv → Discriminator → Bool
  | 0, _, _, _ => false
  | fuel + 1, variants, env, disc =>
    match disc with
    | .Known val =>
      match variants.get val with
      | none => false
      | some var =>
        var.tagger.entries.all fun (off, (ity, v)) =>
          match MiniRust.lookupScalar env (off, ity.size) with
          | none => false
          | some uivs => MiniRust.ivsSubset uivs (MiniRust.toUnsignedIvs ity [(v, v + 1)])
    | .Invalid => true
    | .Branch off vty fb ⟨entries⟩ =>
      let uivs := (MiniRust.lookupScalar env (off, vty.size)).getD (MiniRust.fullUnsignedIvs vty.size)
      (entries.all fun ((s, e), child) =>
        let brUivs := MiniRust.interIvs uivs (MiniRust.toUnsignedIvs vty [(s, e)])
        if !brUivs.isEmpty then checkMonoDiscrTagsLeDefined fuel variants (MiniRust.setScalar env (off, vty.size) brUivs) child
        else true) &&
      let fbUivs := MiniRust.subtractIvs uivs (MiniRust.toUnsignedIvs vty (entries.map Prod.fst))
      if !fbUivs.isEmpty then
        checkMonoDiscrTagsLeDefined fuel variants (MiniRust.setScalar env (off, vty.size) fbUivs) fb
      else true
termination_by fuel => fuel

private def checkMonoEnumVariantsLocalGaloisWf (T : Type) [Target T] (fuel : Nat) (disc : Discriminator) :
    List (Int × Variant) → Bool
  | [] => true
  | (d, ⟨vty, vtagger⟩) :: rest =>
    match checkMonoTyUsedBytes? T fuel vty, checkMonoTyIsInhabited? fuel vty with
    | some ubytes, some inh =>
      (MiniRust.checkTaggerDisjointAux vtagger.entries ubytes).isOk &&
      (if inh then
        match checkMonoTyValidScalars? T fuel vty with
        | none => false
        | some vscalars =>
          checkMonoDiscrComplete fuel d (MiniRust.variantValidScalars vscalars vtagger) disc
      else true) &&
      checkMonoEnumVariantsLocalGaloisWf T fuel disc rest
    | _, _ => false

private def checkMonoDiscrWfFuel (size : Size) (variants : SpecMap Int Variant)
    (d : Discriminator) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match d with
    | .Known disc => (variants.get disc).isSome
    | .Invalid => true
    | .Branch offset vty fallback children =>
      vty.checkWf.isOk &&
      decide (offset + vty.size ≤ size) &&
      checkMonoDiscrWfFuel size variants fallback fuel' &&
      let entries := children.entries
      (entries.zipIdx).all fun (((start, «end»), sub), idx) =>
        vty.canRepresent start &&
        vty.canRepresent («end» - 1) &&
        decide (start < «end») &&
        ((entries.zipIdx).all fun (((os, oe), _), oidx) =>
          decide (oe ≤ start) || decide (os ≥ «end») || idx == oidx) &&
        checkMonoDiscrWfFuel size variants sub fuel'
termination_by structural fuel

@[nospecialize] private def checkMonoTyLayoutWfBool (T : Type) [Target T] (prog : Program) (ty : Ty) : Bool :=
  match ty.layout? T with
  | none => false
  | some lay =>
    (lay.checkWf T prog).isOk &&
    lay.checkAligned.isOk &&
    lay.metaKind == ty.metaKind

/-- Fuel-bounded structural `Ty.checkWf` mirror (`0` non-`Nat` `WellFounded.fix`), returning
    `false` on fuel exhaustion. -/
@[nospecialize] def checkMonoTyWfFuel (T : Type) [Target T] (prog : Program)
    (ty : Ty) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if !checkMonoTyLayoutWfBool T prog ty then false
    else match ty with
    | .Int it => it.checkWf.isOk
    | .Bool => true
    | .Ptr pt => (pt.checkWf T prog).isOk
    | .PatternedPrim bt pat =>
      if !checkMonoTyWfFuel T prog bt fuel' then false
      else match bt, pat with
        | .Int it, .PatternedInt niches =>
          niches.all fun (s, e) => decide (s < e) && it.canRepresent s && it.canRepresent (e - 1)
        | .Ptr (.Raw _), .PatternedPtrNonNull => true
        | _, _ => false
    | .Tuple sfs head uf? =>
      let withSz := sfs.map fun (off, fty) =>
        let sz := match fty.layout? T with | some (.Sized sz _) => sz | _ => Size.ZERO
        (off, fty, sz)
      let sorted := SpecList.sortByKey withSz fun (off, _, sz) => (off, sz)
      let headOk : Bool := Id.run do
        let mut lastEnd := Size.ZERO
        for (off, fty, _) in sorted do
          if !checkMonoTyWfFuel T prog fty fuel' then return false
          if off < lastEnd then return false
          match fty.layout? T with
          | some (.Sized sz _) => lastEnd := off + sz
          | _ => return false
        return decide (head.«end» ≥ lastEnd)
      let tailOk := match uf? with
        | none => true
        | some u =>
          checkMonoTyWfFuel T prog u fuel' &&
          match u.layout? T with | some ulay => !ulay.isSized | none => false
      headOk && tailOk && (head.checkWf T).isOk &&
      (head.packed_align.isNone || uf?.isSome)
    | .Array elem cnt =>
      decide (cnt ≥ 0) && checkMonoTyWfFuel T prog elem fuel' &&
      (match elem.layout? T with | some (.Sized _ _) => true | _ => false)
    | .Slice elem =>
      checkMonoTyWfFuel T prog elem fuel' &&
      (match elem.layout? T with | some (.Sized _ _) => true | _ => false)
    | .Union fs chunks sz _ =>
      let fsOk := fs.all fun (off, fty) =>
        checkMonoTyWfFuel T prog fty fuel' &&
        match fty.layout? T with
        | some (.Sized fsz _) => decide (sz ≥ off + fsz)
        | _ => false
      let chunksOk : Bool := Id.run do
        let mut lastEnd := Size.ZERO
        for (off, csz) in chunks do
          if off < lastEnd then return false
          lastEnd := off + csz
        return decide (sz ≥ lastEnd)
      fsOk && chunksOk
    | .Enum ⟨variants⟩ dty discr sz al =>
      dty.checkWf.isOk &&
      variants.all (fun (d, v) =>
        dty.canRepresent d &&
        checkMonoTyWfFuel T prog v.ty fuel' &&
        (match v.ty.layout? T with
         | some (.Sized vsz val) => vsz == sz && decide (val ≤ al)
         | _ => false) &&
        v.tagger.entries.all (fun (off, (vt, val)) =>
          vt.checkWf.isOk && vt.canRepresent val && decide (off + vt.size ≤ sz))) &&
      checkMonoDiscrWfFuel sz ⟨variants⟩ discr fuel' &&
      checkMonoEnumVariantsLocalGaloisWf T fuel' discr variants &&
      checkMonoDiscrTagsLeDefined fuel' ⟨variants⟩ [] discr
    | .TraitObject tname => prog.traits.containsKey tname
termination_by structural fuel

private def reconstructOracleSubTy (T : Type) [Target T] (bundle : PolyBundle)
    (oe : OracleEntry) (i : Nat) : Option ResolvedTy := do
  if oe.typeArgPointeeOnly.getD i false || !(oe.typeArgDynAssocs.getD i []).isEmpty then none
  else
    let tySub ← oe.typeArgs[i]?
    let piSub ← oe.typeArgPointees[i]?
    let wProg := bundleWitnessedProg bundle
    if !checkMonoTyWfFuel T wProg tySub 64 ||
       tySub.layout? T != some piSub.layout ||
       !(piSub.checkWf T wProg).isOk then none
    else
      let (ru?, ruu?) := match oe.typeArgRawMarkers.getD i none with
        | some (ru, ruu) => (normRawMarker? piSub.unpin (some ru), normRawMarker? piSub.unpin (some ruu))
        | none => (none, none)
      return {
        ty := tySub
        pointee := piSub
        isPointeeOnly := oe.typeArgPointeeOnly.getD i false
        nicheTree := oe.typeArgNicheTrees.getD i .none
        dynAssocs := oe.typeArgDynAssocs.getD i []
        dynAssocArgKeys := normDynAssocArgKeys (oe.typeArgDynAssocArgKeys.getD i [])
        dynAssocValKeys := normDynAssocValKeys (oe.typeArgDynAssocValKeys.getD i [])
        nominalKey := oe.typeArgNominalKeys.getD i .unknown
        rawUnpin? := ru?
        rawUnsafeUnpin? := ruu?
      }

mutual
  /-- Compute the nominal type key of a `PolyTyId` under `MonoEnv` (`R25-H3`), matching
      `LLBC/Oracle.lean:llbcNominalTyKey` bit-for-bit. -/
  def evalPolyNominalTyKey (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (id : PolyTyId) (fuel : Nat := 64) : NominalTyKey :=
    match fuel with
    | 0 => .unknown
    | fuel' + 1 =>
      match bundle.polyTypes[id]? with
      | none => .unknown
      | some d =>
        match d with
        | .Int it => .int it
        | .Bool => .bool
        | .Char => .char
        | .RawByte => .rawByte
        | .Never => .never
        | .Ref mutbl pointee => .ref mutbl (evalPolyNominalTyKey T bundle env pointee fuel')
        | .Box pointee alloc? =>
          let allocKey? := alloc?.bind fun a =>
            normBoxAllocKey? bundle (evalPolyNominalTyKey T bundle env a fuel')
          .box (evalPolyNominalTyKey T bundle env pointee fuel') allocKey?
        | .DynMetadata pointee => .dynMetadata (evalPolyNominalTyKey T bundle env pointee fuel')
        | .Array elem count =>
          match resolveConstInt? T bundle env count fuel' with
          | .ok n => .array (evalPolyNominalTyKey T bundle env elem fuel') n
          | .error _ => .unknown
        | .Slice elem => .slice (evalPolyNominalTyKey T bundle env elem fuel')
        | .Pattern base patOpt =>
          match patOpt with
          | some .PatternedPtrNonNull =>
            match bundle.polyTypes[base]? with
            | some (.RawPtr pt) => .nonNull (evalPolyNominalTyKey T bundle env pt fuel')
            | _ => .pattern (evalPolyNominalTyKey T bundle env base fuel') patOpt
          | _ => .pattern (evalPolyNominalTyKey T bundle env base fuel') patOpt
        | .PtrMetadata pointee =>
          match resolveMetaKind? T bundle env pointee fuel' with
          | .ok mk => ptrMetadataNominalKey bundle mk (evalPolyNominalTyKey T bundle env pointee fuel')
          | .error _ => .ptrMetadata (evalPolyNominalTyKey T bundle env pointee fuel')
        | .TypeVar depth vid =>
          if depth != 0 then .unknown
          else (env.tyArgs[vid]?.map (·.nominalKey)).getD .unknown
        | .Adt declId tArgs cArgs trArgs =>
          let aliasInner? : Option PolyTyId :=
            match bundle.adts.find? (·.id == declId) with
            | some adt =>
              match adt.kind with
              | .Alias inner => some inner
              | _ => none
            | none => none
          match aliasInner? with
          | some inner =>
            match cArgs.mapM (fun c => (resolveConstInt? T bundle env c fuel').toOption) with
            | some mConsts =>
              let rTys := tArgs.map fun t =>
                match resolvePoly? T bundle env t true fuel' false false with
                | .ok r => r
                | .error _ => nominalStubResolvedTy (evalPolyNominalTyKey T bundle env t fuel')
              let rTrPairs := trArgs.map fun tr =>
                match resolveTraitRefWithParents? T bundle env tr fuel' with
                | .ok p => p
                | .error _ => (.Builtin 0, .empty)
              let rTrs := rTrPairs.map Prod.fst
              let rTrParents := normTraitArgParents (rTrPairs.map Prod.snd)
              evalPolyNominalTyKey T bundle
                { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs, traitArgParents := rTrParents }
                inner fuel'
            | none => evalNicheNominalTyKey bundle (nicheEnvOfMono env) id fuel'
          | none =>
            match cArgs.mapM (fun c => (resolveConstInt? T bundle env c fuel').toOption) with
            | some cs => .adt declId (tArgs.map (evalPolyNominalTyKey T bundle env · fuel')) cs
            | none => .unknown
        | .TraitType trId assocId extraTys extraConsts extraTrs =>
          match resolveTraitRef? T bundle env trId fuel' with
          | .ok (.Impl implId implTys implConsts implTrs) =>
            match bundle.traitImpls.find? (·.id == implId) with
            | some timpl =>
              match timpl.types.find? (fun p => p.1 == assocId) with
              | some (_, assocPolyTy) =>
                match extraConsts.mapM (fun c => (resolveConstInt? T bundle env c fuel').toOption) with
                | some mExtraConsts =>
                  let rExtra := extraTys.map fun t =>
                    match resolvePoly? T bundle env t true fuel' false false with
                    | .ok r => r
                    | .error _ => nominalStubResolvedTy (evalPolyNominalTyKey T bundle env t fuel')
                  let rExtraPairs := extraTrs.map fun tr =>
                    match resolveTraitRefWithParents? T bundle env tr fuel' with
                    | .ok p => p
                    | .error _ => (.Builtin 0, .empty)
                  let rExtraTrs := rExtraPairs.map Prod.fst
                  let implTrParents := extractDirectImplTrParents T bundle env trId implId implTrs fuel'
                  let implEnv : MonoEnv := {
                    tyArgs := implTys ++ rExtra
                    constArgs := implConsts ++ mExtraConsts
                    traitArgs := implTrs ++ rExtraTrs
                    traitArgParents := appendTraitArgParents implTrs.length implTrParents
                      rExtraTrs.length (rExtraPairs.map Prod.snd)
                  }
                  evalPolyNominalTyKey T bundle implEnv assocPolyTy fuel'
                | none => .unknown
              | none => .unknown
            | none => .unknown
          | .ok (.Builtin bTid assocTypes _) =>
            match assocTypes.find? (fun p => p.1 == assocId) with
            | some (_, r) => r.nominalKey
            | none =>
              if assocId == 0 then
                match bundle.traitRefs[trId]? with
                | some (.BuiltinOrAuto _ _ _ _ (some selfPolyTy) _) =>
                  if ((bundle.traits.find? (·.id == bTid)).bind (·.langItem)) == some "DiscriminantKind" then
                    match resolveDiscriminantIntTy? T bundle env selfPolyTy fuel' with
                    | .ok discIt => .int discIt
                    | .error _ => .unknown
                  else
                    match resolveMetaKind? T bundle env selfPolyTy fuel' with
                    | .ok mk => ptrMetadataNominalKey bundle mk (evalPolyNominalTyKey T bundle env selfPolyTy fuel')
                    | .error _ => .ptrMetadata (evalPolyNominalTyKey T bundle env selfPolyTy fuel')
                | _ => .unknown
              else .unknown
          | .ok (.Dyn tid _ _ assocTypes _ superPath assocArgKeys assocValKeys nonSelfArgKey?) =>
            match lookupDynAssocWithArgsKey? ResolvedTy.beqExact assocTypes assocArgKeys assocValKeys tid assocId superPath nonSelfArgKey? with
            | some (r, vk) => if vk != .unknown then vk else r.nominalKey
            | none => .unknown
          | .error _ =>
            evalNicheNominalTyKey bundle (nicheEnvOfMono env) id fuel'
          | _ => .unknown
        | _ => .unknown
  termination_by structural fuel

  /-- Compute the non-Self `DynTraitArgKey` for a trait reference's generic arguments (`R25-H3`). -/
  def evalPolyTraitArgKey? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (tys : List PolyTyId) (cs : List PolyConst) (fuel : Nat := 64) : Option DynTraitArgKey :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let tks := tys.map (evalPolyNominalTyKey T bundle env · fuel')
      if tks.all NominalTyKey.isConcrete then
        (cs.mapM fun c => (resolveConstInt? T bundle env c fuel').toOption).map fun cks => (tks, cks)
      else none
  termination_by structural fuel

  def resolveConstInt? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (c : PolyConst) (fuel : Nat := 64) : Except String Int :=
    match fuel with
    | 0 => throw "resolveConstInt? fuel exhausted"
    | fuel' + 1 =>
      match c with
      | .Bool b => return (if b then 1 else 0)
      | .Int v _ => return v
      | .Var depth id =>
        if depth != 0 then throw s!"unsupported non-zero DeBruijn depth {depth} for ConstVar"
        else match env.constArgs[id]? with
        | some n => return n
        | none => throw s!"missing ConstVar {id} in env"
      | .SizeOf pty => do
        let r ← resolvePoly? T bundle env pty false fuel'
        let .Sized sz _ := r.pointee.layout | throw "SizeOf: unsized type"
        return sz.bytes
      | .AlignOf pty => do
        let r ← resolvePoly? T bundle env pty false fuel'
        let .Sized _ al := r.pointee.layout | throw "AlignOf: unsized type"
        return al.bytes
      | .OffsetOf adtTy variantIdx? fieldIdx => do
        let r ← resolvePoly? T bundle env adtTy false fuel'
        match r.ty with
        | .Tuple fields _ _ =>
          match fields[fieldIdx]? with
          | some (off, _) => return off.bytes
          | none => throw s!"OffsetOf: field {fieldIdx} out of bounds on {repr r.ty}"
        | .Union fields _ _ _ =>
          match fields[fieldIdx]? with
          | some (off, _) => return off.bytes
          | none => throw s!"OffsetOf: field {fieldIdx} out of bounds on {repr r.ty}"
        | .Enum variants _ _ _ _ =>
          let some vIdx := variantIdx? | throw "OffsetOf: enum missing variant index"
          let adtId ← match ← getPolyTy? bundle adtTy with
            | .Adt id _ _ _ => pure id
            | other => throw s!"OffsetOf: expected Adt PolyTy for enum, got {repr other}"
          let adt ← findAdt? bundle adtId
          let disc ← match adt.kind with
            | .Enum vs =>
              match vs[vIdx]? with
              | some (_, d, _) => pure d
              | none => throw s!"OffsetOf: invalid variant index {vIdx}"
            | _ => throw "OffsetOf: expected enum ADT"
          match variants.get disc with
          | some var =>
            match var.ty with
            | .Tuple fields _ _ =>
              match fields[fieldIdx]? with
              | some (off, _) => return off.bytes
              | none => throw s!"OffsetOf: field {fieldIdx} out of bounds on enum variant"
            | _ => throw "OffsetOf: expected Tuple variant layout"
          | none => throw s!"OffsetOf: invalid discriminant {disc}"
        | _ => throw s!"OffsetOf: non-aggregate type {repr r.ty}"
      | .TraitConst trId cid => do
        match ← resolveTraitRef? T bundle env trId fuel' with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          let some (_, gref) := timpl.consts.find? (fun p => p.1 == cid)
            | throw s!"TraitImpl {timpl.name} missing associated const {cid}"
          let some g := bundle.globals.find? (·.id == gref.declId)
            | throw s!"missing TraitConst global {gref.declId}"
          let implTrParents := extractDirectImplTrParents T bundle env trId implId implTrs fuel'
          let implEnv : MonoEnv := {
            tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs,
            traitArgParents := implTrParents
          }
          let mut gTys : List ResolvedTy := []
          for t in gref.typeArgs do
            gTys := gTys ++ [← resolvePoly? T bundle implEnv t true fuel']
          let mut gConsts : List Int := []
          for c in gref.constArgs do
            gConsts := gConsts ++ [← resolveConstInt? T bundle implEnv c fuel']
          let mut gTrs : List ResolvedTraitRef := []
          let mut gTrParents : List TraitParentWitness := []
          for tr in gref.traitRefs do
            let (rtr, rps) ← resolveTraitRefWithParents? T bundle implEnv tr fuel'
            gTrs := gTrs ++ [rtr]
            gTrParents := gTrParents ++ [rps]
          let gEnv : MonoEnv := {
            tyArgs := gTys, constArgs := gConsts, traitArgs := gTrs,
            traitArgParents := normTraitArgParents gTrParents
          }
          match g.bytes with
          | some bytes =>
            if !g.relocations.isEmpty then
              throw s!"TraitConst global `{g.name}` (#{g.id}) has pointer relocations"
            let gRes ← resolvePoly? T bundle gEnv g.ty false fuel'
            decodeTargetInt? T bytes gRes.ty
          | none =>
            if g.isLocal || !g.isStdSizedTypeProp then
              throw s!"TraitConst global `{g.name}` (#{g.id}) has no static bytes"
            else
              let gRes ← resolvePoly? T bundle gEnv g.ty false fuel'
              match evalSizedTypePropInt? T g.name implTys gRes.ty with
              | some n => return n
              | none => throw s!"TraitConst global `{g.name}` (#{g.id}) has no static bytes"
        | .UnsupportedDynAssocBound tid =>
          throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
        | other => throw s!"cannot resolve TraitConst for non-concrete TraitRef {repr other}"
      | other => throw s!"non-integer PolyConst {repr other}"
  termination_by structural fuel

  def resolveDiscriminantIntTyAndKind? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (selfPolyTy : PolyTyId) (fuel : Nat := 64) : Except String (IntType × DiscSelfKind) :=
    match fuel with
    | 0 => throw "resolveDiscriminantIntTyAndKind? fuel exhausted"
    | fuel' + 1 => do
      let u8It : IntType := { signed := .Unsigned, size := ⟨1⟩ }
      let isizeIt : IntType := { signed := .Signed, size := Target.ptrSize T }
      match ← getPolyTy? bundle (unwrapPolyAlias0 bundle selfPolyTy) with
      | .Never => return (u8It, .fixed)
      | _ =>
        let rSelf ← resolvePoly? T bundle env selfPolyTy true fuel'
        if rSelf.nominalKey == .never then
          return (u8It, .fixed)
        else
          match rSelf.nominalKey with
          | .adt dId _ _ =>
            match findAdt? bundle dId with
            | .ok adt =>
              match adt.kind with
              | .Enum vs =>
                let discIt : IntType :=
                  if !rSelf.isPointeeOnly then
                    match rSelf.ty with
                    | .Enum _ dt _ _ _ => dt
                    | _ => if vs.isEmpty then isizeIt else adt.enumDiscrTy.getD isizeIt
                  else
                    if vs.isEmpty then isizeIt else adt.enumDiscrTy.getD isizeIt
                let dsk : DiscSelfKind :=
                  if adt.enumDiscrIsPtrSized || vs.isEmpty then
                    if discIt.signed == .Signed then .isize else .usize
                  else .fixed
                return (discIt, dsk)
              | _ => return (u8It, .fixed)
            | .error _ => return (u8It, .fixed)
          | _ =>
            if !rSelf.isPointeeOnly then
              match rSelf.ty with
              | .Enum _ discTy _ _ _ =>
                let dsk : DiscSelfKind :=
                  if discTy.size == Target.ptrSize T then
                    if discTy.signed == .Signed then .isize else .usize
                  else .fixed
                return (discTy, dsk)
              | _ => return (u8It, .fixed)
            else
              return (u8It, .fixed)
  termination_by structural fuel

  def resolveDiscriminantIntTy? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (selfPolyTy : PolyTyId) (fuel : Nat := 64) : Except String IntType :=
    match fuel with
    | 0 => throw "resolveDiscriminantIntTy? fuel exhausted"
    | fuel' + 1 => (·.1) <$> resolveDiscriminantIntTyAndKind? T bundle env selfPolyTy fuel'
  termination_by structural fuel

  /-- Reconstruct a concrete `ResolvedTy` from a concrete `NominalTyKey` (`C2-1`), used to bind
      element type variables of generic `TraitImpl`s (such as `impl<A, B> Clone for (A, B)`). -/
  def resolveNominalTyKey? (T : Type) [Target T] (bundle : PolyBundle)
      (nk : NominalTyKey) (fuel : Nat) : Option ResolvedTy :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match nk with
      | .int it =>
        if Target.validSize T it.size then
          (scalarResolved? T (.Int it)).toOption.map fun r => { r with nominalKey := .int it }
        else none
      | .bool =>
        (scalarResolved? T .Bool).toOption.map fun r => { r with nominalKey := .bool }
      | .char =>
        (scalarResolved? T IntType.charType).toOption.map fun r => { r with nominalKey := .char }
      | .rawByte =>
        (scalarResolved? T rawByteTy).toOption.map fun r => { r with nominalKey := .rawByte }
      | .never =>
        (scalarResolved? T neverTy (inhabited := false)).toOption.map fun r => { r with nominalKey := .never }
      | .ref mutbl pKey => do
        let rPt ← resolveNominalTyKey? T bundle pKey fuel'
        let r ← (scalarResolved? T (.Ptr (.Ref mutbl rPt.pointee)) (inhabited := rPt.pointee.inhabited)).toOption
        return { r with nominalKey := .ref mutbl rPt.nominalKey }
      | .box pKey allocKey? => do
        if allocKey?.isSome then none
        else
          let rPt ← resolveNominalTyKey? T bundle pKey fuel'
          let r ← (scalarResolved? T (.Ptr (.Box rPt.pointee)) (inhabited := rPt.pointee.inhabited)).toOption
          return { r with nominalKey := .box rPt.nominalKey none }
      | .nonNull pKey => do
        let rPt ← resolveNominalTyKey? T bundle pKey fuel'
        let mk := rPt.pointee.layout.metaKind
        let r ← (scalarResolved? T (.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull)).toOption
        return { r with nominalKey := .nonNull rPt.nominalKey }
      | .dynMetadata pKey =>
        (scalarResolved? T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)).toOption.map
          fun r => { r with nominalKey := .dynMetadata pKey }
      | .ptrMetadata pKey => do
        let rPt ← resolveNominalTyKey? T bundle pKey fuel'
        let mk := rPt.pointee.layout.metaKind
        let ty : Ty := match mk with
          | .None => unitTy
          | .ElementCount => .Int (IntType.usizeTy T)
          | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
        let sizeOk : Bool := match ty with
          | .Int it => Target.validSize T it.size
          | _ => true
        if !sizeOk then none
        else
          let r ← (scalarResolved? T ty).toOption
          return { r with nominalKey := ptrMetadataNominalKey bundle mk pKey }
      | .array elemKey mCount => do
        if mCount < 0 then none
        else
          let rElem ← resolveNominalTyKey? T bundle elemKey fuel'
          if rElem.isPointeeOnly && mCount != 0 then none
          else
            let ty := Ty.Array rElem.ty mCount
            let layout ← ty.layout? T
            let .Sized arrSz _ := layout | none
            if !Target.validSize T arrSz then none
            else
              let .Sized esz _ := rElem.pointee.layout | none
              let .Sized ecells := rElem.pointee.unsafe_cells | none
              let poTree := if mCount == 0 then PointeeOnlyTree.mkArray rElem.poTree else rElem.poTree
              let nicheTree := if mCount == 0 then .none else ReprCNicheTree.mkArray rElem.nicheTree
              return {
                ty
                pointee := {
                  layout
                  inhabited := rElem.pointee.inhabited || mCount == 0
                  unsafe_cells := .Sized (arrayUnsafeCells esz mCount.toNat ecells)
                  freeze := rElem.pointee.freeze
                  unpin := rElem.pointee.unpin
                }
                isPointeeOnly := false
                isCycleStub := false
                nicheTree
                poTree
                nominalKey := .array rElem.nominalKey mCount
                rawUnpin? := rElem.rawUnpin?
                rawUnsafeUnpin? := rElem.rawUnsafeUnpin?
              }
      | .slice elemKey => do
        let rElem ← resolveNominalTyKey? T bundle elemKey fuel'
        if rElem.isPointeeOnly then none
        else
          let ty := Ty.Slice rElem.ty
          let layout ← ty.layout? T
          let .Sized ecells := rElem.pointee.unsafe_cells | none
          return {
            ty
            pointee := {
              layout
              inhabited := true
              unsafe_cells := .Slice ecells
              freeze := rElem.pointee.freeze
              unpin := rElem.pointee.unpin
            }
            poTree := PointeeOnlyTree.mkArray rElem.poTree
            nominalKey := .slice rElem.nominalKey
            rawUnpin? := rElem.rawUnpin?
            rawUnsafeUnpin? := rElem.rawUnsafeUnpin?
          }
      | .pattern baseKey patOpt => do
        let rBase ← resolveNominalTyKey? T bundle baseKey fuel'
        match patOpt with
        | none => return { rBase with nominalKey := .pattern rBase.nominalKey none }
        | some pat =>
          let patCompat : Bool := match rBase.ty, pat with
            | .Int int_ty, .PatternedInt niches =>
              niches.all fun (start, «end») =>
                decide (start < «end») && int_ty.canRepresent start && int_ty.canRepresent («end» - 1)
            | .Ptr (.Raw _), .PatternedPtrNonNull => true
            | _, _ => false
          if !patCompat then none
          else
            let pty := Ty.PatternedPrim rBase.ty pat
            return { rBase with
              ty := pty
              pointee := { rBase.pointee with inhabited := rBase.pointee.inhabited && patternedPrimStepInhabited rBase.ty pat }
              nominalKey := .pattern rBase.nominalKey (some pat) }
      | .adt declId subNoms subConsts => do
        let adt ← (findAdt? bundle declId).toOption
        let mut rTys : List ResolvedTy := []
        for sn in subNoms do
          let sr ← resolveNominalTyKey? T bundle sn fuel'
          rTys := rTys ++ [sr]
        let mTys := rTys.map (·.ty)
        let mPts := rTys.map (·.pointee)
        let mPo := rTys.map (·.isPointeeOnly)
        let mNt := normNicheTrees (rTys.map (·.nicheTree))
        let mRawMarkers := normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)
        let matchesAdt (e : OracleEntry) : Bool :=
          !e.isCycleStub && !e.isCycleScratch &&
          e.declId == declId &&
          e.typeArgs == mTys &&
          e.constArgs == subConsts &&
          e.typeArgPointees == mPts &&
          (if e.typeArgPointeeOnly.isEmpty then mPo.all (!·) else e.typeArgPointeeOnly == mPo) &&
          (if e.typeArgNicheTrees.isEmpty then mNt.isEmpty else e.typeArgNicheTrees == mNt) &&
          e.typeArgDynAssocs.all List.isEmpty &&
          e.typeArgNominalKeys == subNoms &&
          normRawMarkers e.typeArgRawMarkers == mRawMarkers
        match bundle.oracle.entries.filter matchesAdt with
        | [] => none
        | entry :: rest =>
          let some pi := entry.pointeeInfo | none
          let agrees := rest.all fun o =>
            o.monoTy == entry.monoTy && o.pointeeInfo == entry.pointeeInfo &&
            o.pointeeOnly == entry.pointeeOnly &&
            o.rawUnpin?.getD pi.unpin == entry.rawUnpin?.getD pi.unpin &&
            o.rawUnsafeUnpin?.getD pi.unpin == entry.rawUnsafeUnpin?.getD pi.unpin
          if !agrees then none
          else
            let nicheTree : ReprCNicheTree :=
              if entry.pointeeOnly || !bundle.hasReprCEnum || !tyHasEnum entry.monoTy ||
                  !(bundle.reprCEnumClosure.contains declId || rTys.any (·.nicheTree != .none)) then
                .none
              else
                polyReprCNicheTreeAdt (Target.ptrSize T).bytes bundle
                  (.mk (rTys.map .resolved) (subConsts.map .resolved) (entry.resolvedTraitArgs.map .resolved) none)
                  adt entry.monoTy 64
            let poTree : PointeeOnlyTree := if entry.pointeeOnly then .pointeeOnly else .plain
            return {
              ty := entry.monoTy
              pointee := pi
              isPointeeOnly := entry.pointeeOnly
              nicheTree
              isCycleStub := false
              poTree
              nominalKey := .adt declId subNoms subConsts
              rawUnpin? := normRawMarker? pi.unpin entry.rawUnpin?
              rawUnsafeUnpin? := normRawMarker? pi.unpin entry.rawUnsafeUnpin?
            }
      | .unknown => none
  termination_by structural fuel

  /-- Structurally match a `PolyTraitImpl`'s `implTypeArgs` pattern `patId` against a concrete
      `ResolvedTy` `rArg`, binding `TypeVar 0 vid` and `PolyConst.Var 0 cid` (`C2-1`). -/
  def unifyImplPolyPattern? (T : Type) [Target T] (bundle : PolyBundle)
      (patId : PolyTyId) (rArg : ResolvedTy)
      (tyBinds : Array (Option ResolvedTy)) (constBinds : Array (Option Int))
      (fuel : Nat) : Option (Array (Option ResolvedTy) × Array (Option Int)) :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let bindConst (cb : Array (Option Int)) (cPat : PolyConst) (val : Int) :
          Option (Array (Option Int)) :=
        match cPat with
        | .Var 0 cid =>
          if cid < cb.size then
            match cb[cid]! with
            | none => some (cb.set! cid (some val))
            | some prev => if prev == val then some cb else none
          else none
        | .Int n _ => if n == val then some cb else none
        | .Bool b => if (if b then 1 else 0) == val then some cb else none
        | _ => none
      let patId' := unwrapPolyAlias0 bundle patId
      match getPolyTy? bundle patId' with
      | .error _ => none
      | .ok d =>
        match d with
        | .TypeVar 0 vid =>
          if vid < tyBinds.size then
            match tyBinds[vid]! with
            | none => some (tyBinds.set! vid (some rArg), constBinds)
            | some prev => if prev == rArg then some (tyBinds, constBinds) else none
          else none
        | .Int it =>
          if rArg.nominalKey == .int it && rArg.ty == .Int it then some (tyBinds, constBinds) else none
        | .Bool =>
          if rArg.nominalKey == .bool && rArg.ty == .Bool then some (tyBinds, constBinds) else none
        | .Char =>
          if rArg.nominalKey == .char && rArg.ty == IntType.charType then some (tyBinds, constBinds) else none
        | .RawByte =>
          if rArg.nominalKey == .rawByte && rArg.ty == rawByteTy then some (tyBinds, constBinds) else none
        | .Never =>
          if rArg.nominalKey == .never then some (tyBinds, constBinds) else none
        | .Ref mutbl ptPat =>
          match rArg.nominalKey with
          | .ref m2 ptNom =>
            if mutbl != m2 then none
            else
              match resolveNominalTyKey? T bundle ptNom fuel' with
              | some rPt => unifyImplPolyPattern? T bundle ptPat rPt tyBinds constBinds fuel'
              | none => none
          | _ => none
        | .Array elemPat countPat =>
          match rArg.nominalKey with
          | .array elemNom len =>
            let hintElemTy? : Option Ty :=
              if rArg.isPointeeOnly then none
              else match rArg.ty with
              | .Array ety _ => some ety
              | _ => none
            match bindConst constBinds countPat len,
                recoverSubResolvedTy? T bundle elemNom hintElemTy? fuel' with
            | some cb', some rElem => unifyImplPolyPattern? T bundle elemPat rElem tyBinds cb' fuel'
            | _, _ => none
          | _ => none
        | .Slice elemPat =>
          match rArg.nominalKey with
          | .slice elemNom =>
            match resolveNominalTyKey? T bundle elemNom fuel' with
            | some rElem => unifyImplPolyPattern? T bundle elemPat rElem tyBinds constBinds fuel'
            | none => none
          | _ => none
        | .Pattern basePat patOpt =>
          match rArg.nominalKey with
          | .nonNull ptNom =>
            if patOpt != some .PatternedPtrNonNull then none
            else
              match getPolyTy? bundle basePat, resolveNominalTyKey? T bundle ptNom fuel' with
              | .ok (.RawPtr ptPat), some rPt =>
                unifyImplPolyPattern? T bundle ptPat rPt tyBinds constBinds fuel'
              | _, _ => none
          | .pattern baseNom patOpt2 =>
            if patOpt != patOpt2 then none
            else
              match resolveNominalTyKey? T bundle baseNom fuel' with
              | some rBase => unifyImplPolyPattern? T bundle basePat rBase tyBinds constBinds fuel'
              | none => none
          | _ => none
        | .Adt declId patTys patConsts _ =>
          match rArg.nominalKey with
          | .adt d2 subNoms subConsts =>
            if declId != d2 || patTys.length != subNoms.length || patConsts.length != subConsts.length then
              none
            else do
              let mut cb := constBinds
              for (cPat, cVal) in patConsts.zip subConsts do
                cb ← bindConst cb cPat cVal
              let matchingOes := bundle.oracle.entries.filter fun oe =>
                !oe.isCycleStub && !oe.isCycleScratch && !oe.pointeeOnly &&
                oe.declId == declId &&
                oe.constArgs == subConsts &&
                oe.monoTy == rArg.ty &&
                oe.pointeeInfo == some rArg.pointee &&
                (if subNoms.isEmpty then oe.typeArgNominalKeys.isEmpty else oe.typeArgNominalKeys == subNoms)
              let adt? := (findAdt? bundle declId).toOption
              let isTupleAdt := (adt?.map (·.isTuple)).getD false
              let mut tb := tyBinds
              for ((tPat, sNom), i) in (patTys.zip subNoms).zipIdx do
                let fromOracle? : Option ResolvedTy :=
                  match matchingOes with
                  | oe0 :: restOes =>
                    match reconstructOracleSubTy T bundle oe0 i with
                    | some r0 =>
                      if restOes.all (fun o => reconstructOracleSubTy T bundle o i == some r0) then some r0
                      else none
                    | none => none
                  | [] => none
                let hintFieldTy? : Option Ty :=
                  if isTupleAdt && !rArg.isPointeeOnly then
                    match rArg.ty with
                    | .Tuple fields _ none =>
                      if fields.length == subNoms.length then (fields[i]?).map Prod.snd else none
                    | _ => none
                  else none
                let rSub ←
                  resolveNominalTyKey? T bundle sNom fuel' <|>
                  fromOracle? <|>
                  recoverSubResolvedTy? T bundle sNom hintFieldTy? fuel'
                let (tb', cb') ← unifyImplPolyPattern? T bundle tPat rSub tb cb fuel'
                tb := tb'; cb := cb'
              return (tb, cb)
          | _ => none
        | _ => none
  termination_by structural fuel

  /-- Recover a concrete `ResolvedTy` when `NominalTyKey` contains `.unknown` (`R43-C3-1`, `R43C2-1`),
      using `bundle.oracle.entries` or an exact scalar/tuple/array `hintTy?` from an enclosing type. -/
  def recoverSubResolvedTy? (T : Type) [Target T] (bundle : PolyBundle)
      (nk : NominalTyKey) (hintTy? : Option Ty) (fuel : Nat) : Option ResolvedTy :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match resolveNominalTyKey? T bundle nk fuel' with
      | some r => some r
      | none =>
        match hintTy? with
        | none => none
        | some hty =>
          let wProg := bundleWitnessedProg bundle
          if !checkMonoTyWfFuel T wProg hty 64 then none
          else
            match nk with
            | .unknown =>
              match hty with
              | .Ptr (.Raw _) | .Ptr .FnPtr | .Ptr (.VTablePtr _) =>
                (scalarResolved? T hty).toOption
              | _ =>
                if hty == unitTy then (scalarResolved? T unitTy).toOption else none
            | .array elemKey mCount => do
              if mCount < 0 then none
              else
                let .Array elemTy cnt := hty | none
                if cnt != mCount then none
                else
                  let rElem ← recoverSubResolvedTy? T bundle elemKey (some elemTy) fuel'
                  if rElem.isPointeeOnly && mCount != 0 then none
                  else
                    let layout ← hty.layout? T
                    let .Sized arrSz _ := layout | none
                    if !Target.validSize T arrSz then none
                    else
                      let .Sized esz _ := rElem.pointee.layout | none
                      let .Sized ecells := rElem.pointee.unsafe_cells | none
                      let piArr : PointeeInfo := {
                        layout
                        inhabited := rElem.pointee.inhabited || mCount == 0
                        unsafe_cells := .Sized (arrayUnsafeCells esz mCount.toNat ecells)
                        freeze := rElem.pointee.freeze
                        unpin := rElem.pointee.unpin
                      }
                      if !(piArr.checkWf T wProg).isOk then none
                      else
                        let poTree := if mCount == 0 then PointeeOnlyTree.mkArray rElem.poTree else rElem.poTree
                        let nicheTree := if mCount == 0 then .none else ReprCNicheTree.mkArray rElem.nicheTree
                        return {
                          ty := hty
                          pointee := piArr
                          nicheTree
                          poTree
                          nominalKey := .array rElem.nominalKey mCount
                          rawUnpin? := rElem.rawUnpin?
                          rawUnsafeUnpin? := rElem.rawUnsafeUnpin?
                        }
            | .adt dId subNoms subConsts =>
              let matchingOes := bundle.oracle.entries.filter fun oe =>
                !oe.isCycleStub && !oe.isCycleScratch && !oe.pointeeOnly &&
                oe.declId == dId &&
                oe.constArgs == subConsts &&
                oe.monoTy == hty &&
                (if subNoms.isEmpty then oe.typeArgNominalKeys.isEmpty else oe.typeArgNominalKeys == subNoms)
              match matchingOes with
              | entry :: rest =>
                match entry.pointeeInfo with
                | some pi =>
                  let agrees := rest.all fun o =>
                    o.pointeeInfo == entry.pointeeInfo &&
                    o.rawUnpin?.getD pi.unpin == entry.rawUnpin?.getD pi.unpin &&
                    o.rawUnsafeUnpin?.getD pi.unpin == entry.rawUnsafeUnpin?.getD pi.unpin
                  if agrees && (pi.checkWf T wProg).isOk && entry.monoTy.layout? T == some pi.layout then
                    some {
                      ty := entry.monoTy
                      pointee := pi
                      isPointeeOnly := false
                      nominalKey := nk
                      rawUnpin? := normRawMarker? pi.unpin entry.rawUnpin?
                      rawUnsafeUnpin? := normRawMarker? pi.unpin entry.rawUnsafeUnpin?
                    }
                  else none
                | none => none
              | [] => do
                let adt ← (findAdt? bundle dId).toOption
                if !adt.isTuple || !subConsts.isEmpty then none
                else
                  let .Tuple tFields _ none := hty | none
                  if tFields.length != subNoms.length then none
                  else
                    let mut rSubs : List ResolvedTy := []
                    for (sn, (_, fty)) in subNoms.zip tFields do
                      let rSub ← recoverSubResolvedTy? T bundle sn (some fty) fuel'
                      rSubs := rSubs ++ [rSub]
                    if !rSubs.all (·.pointee.freeze) then none
                    else
                      let layout ← hty.layout? T
                      let piTup : PointeeInfo := {
                        layout
                        inhabited := rSubs.all (·.pointee.inhabited)
                        unsafe_cells := .Sized []
                        freeze := true
                        unpin := rSubs.all (·.pointee.unpin)
                      }
                      if !(piTup.checkWf T wProg).isOk then none
                      else
                        return {
                          ty := hty
                          pointee := piTup
                          nicheTree := ReprCNicheTree.mkFields <|
                            (tFields.zip rSubs).map fun ((foff, fty), rs) =>
                              (foff.bytes, (tySizeBytes? (Target.ptrSize T).bytes fty).getD 0, rs.nicheTree)
                          poTree := PointeeOnlyTree.mkFields (rSubs.map (·.poTree))
                          nominalKey := nk
                        }
            | _ => none
  termination_by structural fuel

  /-- Synthesize the concrete supertrait `ResolvedTraitRef` witness for `ParentClause` over a
      `.Builtin` trait reference when `fromParents?` and `baseParents[cid]?` are `none`
      (`C2-1`, `C1-1`, `C3-M2`, `R43-C1-1`, `R43-C3-1`, `R43C2-1`). -/
  def resolveBuiltinParentForTys? (T : Type) [Target T] (bundle : PolyBundle)
      (baseTid : Nat) (cid? : Option Nat) (tid : Nat)
      (rTargetTys : List ResolvedTy) (mTargetConsts : List Int)
      (wantPointeeKind? : Option PointeeSelfKind) (fuel : Nat)
      (wantDiscKind? : Option DiscSelfKind := none)
      (isDirectBaseSelf : Bool := true) : Option ResolvedTraitRef :=
    match fuel with
    | 0 => none
    | fuel' + 1 => Id.run do
      if rTargetTys.isEmpty then return none
      let baseLang? := (bundle.traits.find? (·.id == baseTid)).bind (·.langItem)
      let wantLang? := (bundle.traits.find? (·.id == tid)).bind (·.langItem)
      -- 1. Builtin / auto marker traits without `TraitImpl` witnesses on concrete types.
      if (isDynBuiltinMarkerTrait bundle tid && !isCopyTraitDecl bundle tid) ||
          wantLang? == some "Tuple" || wantLang? == some "StructuralPeq" then
        return some (.Builtin tid [] false)
      -- 2. `core::marker::Destruct` witness synthesis.
      if isDestructTraitDecl bundle tid then
        if let [rSelf] := rTargetTys then
          let isPrimScalarOrPtr : Bool :=
            (match rSelf.nominalKey with
              | .int _ | .bool | .char | .rawByte | .never | .ref _ _ | .nonNull _
              | .dynMetadata _ | .ptrMetadata _ => true
              | _ => false) ||
            (match rSelf.ty with
              | .Ptr (.Raw _) | .Ptr .FnPtr | .Ptr (.VTablePtr _) => true
              | _ => rSelf.ty == unitTy && rSelf.nominalKey == .unknown)
          if isPrimScalarOrPtr then return some .NoopDestruct
          match rSelf.nominalKey with
          | .array elemKey len =>
            if len == 0 then return some .NoopDestruct
            let hintElemTy? := match rSelf.ty with | .Array ety _ => some ety | _ => none
            if let some rElem := recoverSubResolvedTy? T bundle elemKey hintElemTy? fuel' then
              if resolveBuiltinParentForTys? T bundle baseTid none tid [rElem] [] none fuel' none false == some .NoopDestruct then
                return some .NoopDestruct
          | .pattern baseKey _ =>
            if let some rBase := resolveNominalTyKey? T bundle baseKey fuel' then
              if let some res := resolveBuiltinParentForTys? T bundle baseTid none tid [rBase] [] none fuel' none false then
                return some res
          | .adt dId subNoms subConsts =>
            if bundle.noopDestructAdtIds.contains dId then
              return some .NoopDestruct
            if subNoms.isEmpty && subConsts.isEmpty then
              let matchesDecl0 (c : PolyTraitImpl) : Bool :=
                !c.isNegative && c.numTypeVars == 0 && c.numConstVars == 0 && c.numTraitClauses == 0 &&
                match c.implTypeArgs[0]? with
                | some p =>
                  match getPolyTy? bundle (unwrapPolyAlias0 bundle p) with
                  | .ok (.Adt cid [] [] _) => cid == dId
                  | _ => false
                | none => false
              if let some cand := bundle.traitImpls.find? (fun c => c.traitId == tid && matchesDecl0 c) then
                return some (.Impl cand.id [] [] [])
              let hasCopy0 := (isDirectBaseSelf && isCopyTraitDecl bundle baseTid) ||
                bundle.traitImpls.any (fun c => isCopyTraitDecl bundle c.traitId && matchesDecl0 c)
              if !adtMayContainCoroutine bundle dId && hasCopy0 then
                return some .NoopDestruct
            else if isDirectBaseSelf && isCopyTraitDecl bundle baseTid &&
                !nominalKeyMayContainCoroutine bundle rSelf.nominalKey 16 then
              return some .NoopDestruct
          | _ => pure ()
      let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
      -- 3. Tier 1: Exact closed `BuiltinOrAuto(baseTid, parents)` witness in `bundle.traitRefs`.
      if let some cid := cid? then
        let mut closedMatches : List ResolvedTraitRef := []
        for trDef in bundle.traitRefs do
          if let .BuiltinOrAuto bTid false parents _ _ _ := trDef then
            if bTid == baseTid then
              if let some pTrId := parents[cid]? then
                if isClosedPolyTraitRef bundle pTrId 24 then
                  if let .ok candRef := resolveTraitRef? T bundle emptyEnv pTrId fuel' then
                    match candRef with
                    | .Impl implId iTys iConsts iTrs =>
                      if let .ok timpl := findTraitImpl? bundle implId then
                        let kindOk := match wantPointeeKind? with
                          | some wk => timpl.pointeeSelfKind? == some wk
                          | none => true
                        let discKindOk := match wantDiscKind? with
                          | some wd => timpl.discSelfKind? == some wd
                          | none => true
                        if !timpl.isNegative && timpl.traitId == tid && kindOk && discKindOk &&
                            timpl.implTypeArgs.length == rTargetTys.length && mTargetConsts.isEmpty then
                          let iEnv : MonoEnv := { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }
                          let mut resolvedArgs : List ResolvedTy := []
                          let mut okArgs := true
                          for pArg in timpl.implTypeArgs do
                            match resolvePoly? T bundle iEnv pArg true fuel' with
                            | .ok rA => resolvedArgs := resolvedArgs ++ [rA]
                            | .error _ => okArgs := false
                          if okArgs && resolvedArgs == rTargetTys then
                            if !closedMatches.any (· == candRef) then
                              closedMatches := closedMatches ++ [candRef]
                    | _ => pure ()
        if let [only] := closedMatches then
          return some only
      -- 4. Tier 2A: Concrete 0-parameter `PolyTraitImpl` in `bundle.traitImpls`.
      if mTargetConsts.isEmpty then
        let mut zeroCands : List PolyTraitImpl := []
        for cand in bundle.traitImpls do
          if !cand.isNegative && cand.traitId == tid &&
              cand.numTypeVars == 0 && cand.numConstVars == 0 && cand.numTraitClauses == 0 &&
              cand.implTypeArgs.length == rTargetTys.length then
            match if wantDiscKind?.isSome then none else wantPointeeKind? with
            | some wk =>
              if cand.pointeeSelfKind? == some wk then
                zeroCands := zeroCands ++ [cand]
            | none =>
              let mut resolvedArgs : List ResolvedTy := []
              let mut okArgs := true
              for pArg in cand.implTypeArgs do
                match resolvePoly? T bundle emptyEnv pArg true fuel' with
                | .ok rA => resolvedArgs := resolvedArgs ++ [rA]
                | .error _ => okArgs := false
              if okArgs && resolvedArgs == rTargetTys then
                zeroCands := zeroCands ++ [cand]
        let refUsed (c : PolyTraitImpl) : Bool :=
          bundle.traitRefs.any fun td => match td with | .TraitImpl id _ _ _ _ => id == c.id | _ => false
        match wantDiscKind? with
        | some wantDsk =>
          let exactDisc := zeroCands.filter (fun c => c.discSelfKind? == some wantDsk)
          match exactDisc with
          | [only] => return some (.Impl only.id [] [] [])
          | first :: _ =>
            let pref := (exactDisc.filter refUsed).head?.getD first
            return some (.Impl pref.id [] [] [])
          | [] =>
            let compatDisc := zeroCands.filter (fun c => c.discSelfKind?.isNone)
            match compatDisc with
            | [only] => return some (.Impl only.id [] [] [])
            | _ :: _ =>
              let pref? :=
                if wantDsk == .usize && rTargetTys.length == 1 then
                  (compatDisc.filter (·.pointeeSelfKind? == some .usize)).head? <|>
                  (compatDisc.filter refUsed).head? <|>
                  compatDisc.head?
                else
                  (compatDisc.filter refUsed).head? <|>
                  (compatDisc.filter (·.pointeeSelfKind?.isNone)).head? <|>
                  compatDisc.head?
              if let some pref := pref? then
                return some (.Impl pref.id [] [] [])
            | [] => pure ()
        | none =>
          match zeroCands with
          | [only] => return some (.Impl only.id [] [] [])
          | _ :: _ =>
            let usedCands := zeroCands.filter refUsed
            if let [onlyUsed] := usedCands then
              return some (.Impl onlyUsed.id [] [] [])
            let nonPointee := zeroCands.filter (·.pointeeSelfKind?.isNone)
            if let some pref := nonPointee.head? <|> zeroCands.head? then
              return some (.Impl pref.id [] [] [])
          | [] => pure ()
      -- 5. Tier 2B: Generic `PolyTraitImpl` in `bundle.traitImpls` (tuples, `&T`, `[T; N]`, ADTs).
      if mTargetConsts.isEmpty then
        for cand in bundle.traitImpls do
          if !cand.isNegative && cand.traitId == tid &&
              (cand.numTypeVars > 0 || cand.numConstVars > 0) &&
              cand.implTypeArgs.length == rTargetTys.length then
            let isBlanketVar := cand.implTypeArgs.all fun p =>
              match getPolyTy? bundle (unwrapPolyAlias0 bundle p) with
              | .ok (.TypeVar 0 _) => true
              | _ => false
            if !isBlanketVar then
              let mut tb : Array (Option ResolvedTy) := Array.replicate cand.numTypeVars none
              let mut cb : Array (Option Int) := Array.replicate cand.numConstVars none
              let mut unifyOk := true
              for (pPat, rArg) in cand.implTypeArgs.zip rTargetTys do
                if unifyOk then
                  match unifyImplPolyPattern? T bundle pPat rArg tb cb fuel' with
                  | some (tb', cb') => tb := tb'; cb := cb'
                  | none => unifyOk := false
              if unifyOk && tb.toList.all Option.isSome && cb.toList.all Option.isSome then
                let elemRTys : List ResolvedTy := tb.toList.filterMap id
                let elemConsts : List Int := cb.toList.filterMap id
                let clauseTids := extractImplClauseTraitIds bundle cand
                let mut clauseTrs : List ResolvedTraitRef := []
                let mut clausesOk := true
                for ci in [0:cand.numTraitClauses] do
                  if clausesOk then
                    match clauseTids[ci]?.join with
                    | none => clausesOk := false
                    | some cTid =>
                      let cTargetTys? : Option (List ResolvedTy) :=
                        match cand.clauseTypeArgs[ci]? with
                        | some cPolyTys =>
                          let partEnv : MonoEnv := { tyArgs := elemRTys, constArgs := elemConsts, traitArgs := clauseTrs }
                          cPolyTys.mapM fun pt => (resolvePoly? T bundle partEnv pt true fuel').toOption
                        | none =>
                          if cand.clauseTypeArgs.isEmpty && cand.numTypeVars == 1 then
                            elemRTys[0]?.map (fun r0 => [r0])
                          else
                            none
                      match cTargetTys? with
                      | some cTargetTys =>
                        if cTargetTys.isEmpty then
                          clausesOk := false
                        else
                          match resolveBuiltinParentForTys? T bundle baseTid none cTid cTargetTys [] none fuel' none false with
                          | some ctr => clauseTrs := clauseTrs ++ [ctr]
                          | none => clausesOk := false
                      | none => clausesOk := false
                if clausesOk then
                  let candEnv : MonoEnv := { tyArgs := elemRTys, constArgs := elemConsts, traitArgs := clauseTrs }
                  let mut checkArgs : List ResolvedTy := []
                  let mut checkOk := true
                  for pArg in cand.implTypeArgs do
                    match resolvePoly? T bundle candEnv pArg true fuel' with
                    | .ok rA => checkArgs := checkArgs ++ [rA]
                    | .error _ => checkOk := false
                  if checkOk && checkArgs == rTargetTys then
                    return some (.Impl cand.id elemRTys elemConsts clauseTrs)
      -- 6. Tier 2C: Strict bitwise-`Clone` / `Copy` fallback (`R43-C3-1`, `R43C2-1`, `R44-C3-1`).
      if isDirectBaseSelf && wantLang? == some "Clone" &&
          (isCopyTraitDecl bundle baseTid || baseLang? == some "PointeeTrait" ||
           baseLang? == some "DiscriminantKind" || baseLang? == some "FnPtr") then
        if rTargetTys.all (isProvablyBitwiseCloneResolvedTy bundle ·) then
          return some (.Builtin tid [] true)
        else
          return none
      if isDirectBaseSelf && isCopyTraitDecl bundle tid &&
          (isCopyTraitDecl bundle baseTid || baseLang? == some "PointeeTrait" ||
           baseLang? == some "DiscriminantKind" || baseLang? == some "FnPtr") then
        return some (.Builtin tid [] false)
      return none
  termination_by structural fuel

  def extractDirectImplTrParents (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (trId : TraitRefId) (implId : Nat) (implTrs : List ResolvedTraitRef) (fuel : Nat) :
      List TraitParentWitness :=
    match fuel with
    | 0 => []
    | fuel' + 1 =>
      match resolveTraitRefWithParents? T bundle env trId fuel' with
      | .ok (.Impl id' _ _ trs', w) =>
        if id' == implId && ResolvedTraitRef.sameWitnessSkeletonList trs' implTrs then
          normTraitArgParents w.implArgsList
        else []
      | _ => []
  termination_by structural fuel

  def resolveTraitRef? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (id : TraitRefId) (fuel : Nat := 64) : Except String ResolvedTraitRef :=
    match fuel with
    | 0 => throw s!"resolveTraitRef? fuel exhausted on TraitRefId #{id}"
    | fuel' + 1 => do
      match ← getTraitRefDef? bundle id with
      | .TraitImpl implId _ tArgs cArgs trArgs =>
        let mut rTys : List ResolvedTy := []
        for t in tArgs do
          rTys := rTys ++ [← resolvePoly? T bundle env t true fuel']
        let mut mConsts : List Int := []
        for c in cArgs do
          mConsts := mConsts ++ [← resolveConstInt? T bundle env c fuel']
        let mut mTrs : List ResolvedTraitRef := []
        for tr in trArgs do
          mTrs := mTrs ++ [← resolveTraitRef? T bundle env tr fuel']
        return .Impl implId rTys mConsts mTrs
      | .Clause depth cid _ =>
        if depth != 0 then throw s!"unsupported non-zero DeBruijn depth {depth} for TraitClause"
        else match env.traitArgs[cid]? with
        | some tr => return tr
        | none => throw s!"missing TraitClause {cid} in env"
      | .BuiltinOrAuto tid isNoop _ assocTypes pointeeSelfTy? isCopyClone =>
        if isNoop then return .NoopDestruct
        else
          let mut resolvedAssoc := assocTypes.filterMap fun (aid, pty) =>
            match resolvePoly? T bundle env pty false fuel' with
            | .ok r => some (aid, r)
            | .error _ =>
              match resolvePoly? T bundle env pty true fuel' with
              | .ok r => some (aid, r)
              | .error _ => none
          if let some selfPolyTy := pointeeSelfTy? then
            if !(resolvedAssoc.any (·.1 == 0)) then
              if ((bundle.traits.find? (·.id == tid)).bind (·.langItem)) == some "DiscriminantKind" then
                if let .ok discIt := resolveDiscriminantIntTy? T bundle env selfPolyTy fuel' then
                  if Target.validSize T discIt.size then
                    if let .ok r := scalarResolved? T (.Int discIt) then
                      resolvedAssoc := (0, { r with nominalKey := .int discIt }) :: resolvedAssoc
              else
                match resolveMetaKind? T bundle env selfPolyTy fuel' with
                | .ok mk =>
                  let metaTy : Ty := match mk with
                    | .None => unitTy
                    | .ElementCount => .Int (IntType.usizeTy T)
                    | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
                  if let .ok r := scalarResolved? T metaTy then
                    let nk := ptrMetadataNominalKey bundle mk (evalPolyNominalTyKey T bundle env selfPolyTy fuel')
                    resolvedAssoc := (0, { r with nominalKey := nk }) :: resolvedAssoc
                | .error _ => pure ()
          return .Builtin tid resolvedAssoc isCopyClone
      | .SelfId tid =>
        let matchSelf : ResolvedTraitRef → Option ResolvedTraitRef
          | tr@(.Dyn dynTid ..) => if dynTid == tid then some tr else none
          | tr@(.Impl implId _ _ _) =>
            match findTraitImpl? bundle implId with
            | .ok timpl => if timpl.traitId == tid then some tr else none
            | .error _ => none
          | tr@(.Builtin bTid _ _) => if bTid == tid then some tr else none
          | _ => none
        match env.selfTraitRef? with
        | some selfTr =>
          match matchSelf selfTr with
          | some tr => return tr
          | none => return .Builtin tid
        | none =>
          match env.traitArgs.findSome? matchSelf with
          | some tr => return tr
          | none => return .Builtin tid
      | .Dyn tid tArgs cArgs =>
        let mut rTys : List ResolvedTy := []
        for t in tArgs do
          let r ← resolvePoly? T bundle env t true fuel'
          rTys := rTys ++ [r]
        let mut mConsts : List Int := []
        for c in cArgs do
          let n ← resolveConstInt? T bundle env c fuel'
          mConsts := mConsts ++ [n]
        -- Extract `dynAssocs` / `dynAssocDestructs` / arg+val keys strictly from `rTys[0]?` (`Self`, `R19-H2`, `R20-H2`, `R25-H3`),
        -- handling 0-arg aliases, generic aliases, `TypeVar`, `TraitType`, and arbitrary nesting.
        let (dynAssocs, dynAssocDestructs, dynAssocArgKeys, dynAssocValKeys) := match rTys[0]? with
          | some r0 =>
            (r0.dynAssocs.map fun (trTid, aid, sp, v?) => (trTid, aid, sp, v?.map DynAssocVal.toResolvedTy),
             r0.dynAssocDestructs, r0.dynAssocArgKeys, r0.dynAssocValKeys)
          | none => ([], [], [], [])
        let nonSelfArgKey? := evalPolyTraitArgKey? T bundle env (tArgs.drop 1) cArgs fuel'
        return .Dyn tid rTys mConsts dynAssocs dynAssocDestructs [] dynAssocArgKeys dynAssocValKeys nonSelfArgKey?
      | .ItemClause baseId assocId cid tid extraTys extraConsts extraTrs traitTypeArgs traitConstArgs =>
        let selfTy? := traitTypeArgs[0]?
        let (baseTr, baseW) ← resolveTraitRefWithParents? T bundle env baseId fuel'
        match baseTr with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          let mut rExtra : List ResolvedTy := []
          for t in extraTys do
            rExtra := rExtra ++ [← resolvePoly? T bundle env t true fuel']
          let mut mExtraConsts : List Int := []
          for c in extraConsts do
            mExtraConsts := mExtraConsts ++ [← resolveConstInt? T bundle env c fuel']
          let mut rExtraTrs : List ResolvedTraitRef := []
          let mut rExtraParents : List TraitParentWitness := []
          for tr in extraTrs do
            let (rtr, rps) ← resolveTraitRefWithParents? T bundle env tr fuel'
            rExtraTrs := rExtraTrs ++ [rtr]
            rExtraParents := rExtraParents ++ [rps]
          let implTrParents := normTraitArgParents baseW.implArgsList
          match timpl.typeClauses.find? (fun p => p.1 == assocId) with
          | some (_, clauses) =>
            match clauses[cid]? with
            | some clauseId =>
              resolveTraitRef? T bundle
                { tyArgs := implTys ++ rExtra, constArgs := implConsts ++ mExtraConsts,
                  traitArgs := implTrs ++ rExtraTrs,
                  traitArgParents := appendTraitArgParents implTrs.length implTrParents rExtraTrs.length rExtraParents }
                clauseId fuel'
            | none =>
              throw s!"TraitImpl {timpl.name} assoc #{assocId} missing type_clause {cid}"
          | none =>
            throw s!"TraitImpl {timpl.name} missing type_clauses for assoc #{assocId}"
        | .Builtin _ _ _ => return .Builtin tid
        | .Dyn baseTid _ _ dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys baseNonSelfArgKey? =>
          let nonSelfArgKey? := evalPolyTraitArgKey? T bundle env (traitTypeArgs.drop 1) traitConstArgs fuel'
          if isDynBuiltinMarkerTrait bundle tid then return .Builtin tid
          else if isDestructTraitDecl bundle tid then
            match selfTy? with
            | some sp =>
              match resolvePoly? T bundle env sp true fuel' with
              | .ok rSelf =>
                match rSelf.ty with
                | .TraitObject _ => return .Dyn tid [rSelf] [] [] [] [] [] [] none
                | _ => return (resolvePolyTyAssocDestruct T bundle env sp (some rSelf) fuel').toResolvedTraitRef
              | .error _ =>
                return (resolvePolyTyAssocDestruct T bundle env sp none fuel').toResolvedTraitRef
            | none =>
              match lookupDynAssocDestructWithArgs? dynAssocDestructs dynAssocArgKeys dynAssocValKeys baseTid assocId dynSuperPath baseNonSelfArgKey? with
              | some info => return info.toResolvedTraitRef
              | none =>
                match lookupDynAssocWithArgs? ResolvedTy.beqExact dynAssocs dynAssocArgKeys dynAssocValKeys baseTid assocId dynSuperPath baseNonSelfArgKey? with
                | some r =>
                  match r.ty with
                  | .TraitObject _ => return .Dyn tid [r] [] [] [] [] [] [] none
                  | _ => return .UnknownDestruct
                | none => return .UnknownDestruct
          else
            -- Non-marker, non-Destruct ItemClause (`W::Out: Helper<Args>`): NEVER reuse outer `dynTys`/`dynAssocs`
            -- (`R17-H2`), preserve the item bound's own `traitTypeArgs`/`traitConstArgs` and extract inner
            -- `dyn` bindings directly from resolved `rSelf` (`R19-M2`, `R20-H2`, `R25-H3`). Concrete associated-type
            -- bounds fail closed via `.UnsupportedDynAssocBound` (`R20-M1`).
            match selfTy? with
            | some sp =>
              match resolvePoly? T bundle env sp true fuel' with
              | .ok rSelf =>
                match rSelf.ty with
                | .TraitObject _ =>
                  let mut supTys : List ResolvedTy := [rSelf]
                  for t in traitTypeArgs.drop 1 do
                    supTys := supTys ++ [← resolvePoly? T bundle env t true fuel']
                  let mut supConsts : List Int := []
                  for c in traitConstArgs do
                    supConsts := supConsts ++ [← resolveConstInt? T bundle env c fuel']
                  let innerAssocs := rSelf.dynAssocs.map fun (trTid, aid, dsp, v?) =>
                    (trTid, aid, dsp, v?.map DynAssocVal.toResolvedTy)
                  return .Dyn tid supTys supConsts innerAssocs rSelf.dynAssocDestructs []
                    rSelf.dynAssocArgKeys rSelf.dynAssocValKeys nonSelfArgKey?
                | _ => return .UnsupportedDynAssocBound tid
              | .error _ => return .UnsupportedDynAssocBound tid
            | none =>
              match lookupDynAssocWithArgs? ResolvedTy.beqExact dynAssocs dynAssocArgKeys dynAssocValKeys baseTid assocId dynSuperPath baseNonSelfArgKey? with
              | some r =>
                match r.ty with
                | .TraitObject _ =>
                  let mut supTys : List ResolvedTy := [r]
                  for t in traitTypeArgs.drop 1 do
                    supTys := supTys ++ [← resolvePoly? T bundle env t true fuel']
                  let mut supConsts : List Int := []
                  for c in traitConstArgs do
                    supConsts := supConsts ++ [← resolveConstInt? T bundle env c fuel']
                  let innerAssocs := r.dynAssocs.map fun (trTid, aid, dsp, v?) =>
                    (trTid, aid, dsp, v?.map DynAssocVal.toResolvedTy)
                  return .Dyn tid supTys supConsts innerAssocs r.dynAssocDestructs []
                    r.dynAssocArgKeys r.dynAssocValKeys nonSelfArgKey?
                | _ => return .UnsupportedDynAssocBound tid
              | none => return .UnsupportedDynAssocBound tid
        | .UnsupportedDynAssocBound _ =>
          if isDynBuiltinMarkerTrait bundle tid then return .Builtin tid
          else if isDestructTraitDecl bundle tid then return .UnknownDestruct
          else return .UnsupportedDynAssocBound tid
        | .NoopDestruct | .UnknownDestruct => return .Builtin tid
      | .ParentClause baseId cid tid pTypeArgs pConstArgs =>
        let selfTy? := pTypeArgs[0]?
        let (baseTr, baseW) ← resolveTraitRefWithParents? T bundle env baseId fuel'
        match baseTr with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          let implTrParents := normTraitArgParents baseW.implArgsList
          match timpl.impliedTraitRefs[cid]? with
          | some parentId =>
            resolveTraitRef? T bundle
              { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs,
                traitArgParents := implTrParents }
              parentId fuel'
          | none =>
            throw s!"TraitImpl {timpl.name} missing implied_trait_ref {cid}"
        | .Builtin baseTid assocTypes _ =>
          let fromParents? ← match ← getTraitRefDef? bundle baseId with
            | .BuiltinOrAuto _ _ parents _ _ _ => pure parents[cid]?
            | _ => pure none
          match fromParents? with
          | some parentId => resolveTraitRef? T bundle env parentId fuel'
          | none =>
            match baseW.builtinParentsList[cid]? with
            | some (p, _) => return p
            | none =>
              let baseLang? := (bundle.traits.find? (·.id == baseTid)).bind (·.langItem)
              let isPointee := baseLang? == some "PointeeTrait"
              let isDiscKind := baseLang? == some "DiscriminantKind"
              let mut rTargetTys : List ResolvedTy := []
              let mut tysOk := true
              for pt in pTypeArgs do
                match resolvePoly? T bundle env pt true fuel' with
                | .ok rt => rTargetTys := rTargetTys ++ [rt]
                | .error _ => tysOk := false
              let mut mTargetConsts : List Int := []
              let mut constsOk := true
              for pc in pConstArgs do
                match resolveConstInt? T bundle env pc fuel' with
                | .ok mc => mTargetConsts := mTargetConsts ++ [mc]
                | .error _ => constsOk := false
              if (!tysOk || rTargetTys.isEmpty) && (isPointee || isDiscKind) then
                if let some (_, rAssoc) := assocTypes.find? (fun p => p.1 == 0) then
                  rTargetTys := [rAssoc]
                  tysOk := true
              let discSelfPolyTy? : Option PolyTyId :=
                let fromBase? : Option PolyTyId :=
                  if isDiscKind then
                    match bundle.traitRefs[baseId]? with
                    | some (.BuiltinOrAuto _ _ _ _ (some sp) _) => some sp
                    | _ => none
                  else none
                match fromBase? with
                | some sp => some sp
                | none =>
                  match selfTy? with
                  | some pt =>
                    match bundle.polyTypes[unwrapPolyAlias0 bundle pt]? with
                    | some (.TraitType subTr 0 [] [] []) =>
                      match bundle.traitRefs[subTr]? with
                      | some (.BuiltinOrAuto subTid false _ _ (some sp) _) =>
                        if ((bundle.traits.find? (·.id == subTid)).bind (·.langItem)) == some "DiscriminantKind" then
                          some sp
                        else none
                      | _ => none
                    | _ => none
                  | none => none
              let wantDiscKind? : Option DiscSelfKind :=
                match discSelfPolyTy? with
                | some sp =>
                  match resolveDiscriminantIntTyAndKind? T bundle env sp fuel' with
                  | .ok (_, dsk) => some dsk
                  | .error _ => none
                | none => none
              let wantPointeeKind? : Option PointeeSelfKind :=
                if isPointee then
                  match assocTypes.find? (fun p => p.1 == 0) with
                  | some (_, rMeta) =>
                    if rMeta.ty == unitTy then some .unit
                    else if rMeta.ty == .Int (IntType.usizeTy T) then some .usize
                    else none
                  | none => none
                else if wantDiscKind? == some .usize && rTargetTys.length == 1 then
                  some .usize
                else none
              let resolved? : Option ResolvedTraitRef :=
                if tysOk && constsOk && !rTargetTys.isEmpty then
                  resolveBuiltinParentForTys? T bundle baseTid (some cid) tid
                    rTargetTys mTargetConsts wantPointeeKind? fuel' wantDiscKind?
                else none
              match resolved? with
              | some r => return r
              | none => return .Builtin tid
        | .Dyn baseTid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys _ =>
          let nextPath := dynSuperPath ++ [cid]
          let nonSelfArgKey? := evalPolyTraitArgKey? T bundle env (pTypeArgs.drop 1) pConstArgs fuel'
          -- Determine whether `cid` is a supertrait clause of `baseTid`'s own `Self` (using
          -- `TraitDecl.impliedSelfClauseIds`, `R19-M2`), rather than an associated-type bound
          -- (`type Inner: Sub`) or non-`Self` parameter bound (`where U: Sub`).
          let isSelfSuperClause : Bool :=
            match bundle.traits.find? (·.id == baseTid) with
            | some td =>
              match td.impliedSelfClauseIds with
              | some ids => ids.contains cid
              | none =>
                match selfTy? with
                | some sp =>
                  match getPolyTy? bundle (unwrapPolyAlias0 bundle sp) with
                  | .ok (.TraitType ..) => false
                  | _ => true
                | none => true
            | none =>
              match selfTy? with
              | some sp =>
                match getPolyTy? bundle (unwrapPolyAlias0 bundle sp) with
                | .ok (.TraitType ..) => false
                | _ => true
              | none => true
          if isDynBuiltinMarkerTrait bundle tid then return .Builtin tid
          else if isDestructTraitDecl bundle tid then
            match selfTy? with
            | some sp =>
              match resolvePoly? T bundle env sp true fuel' with
              | .ok rSelf =>
                match rSelf.ty with
                | .TraitObject _ =>
                  if isSelfSuperClause && dynTys[0]?.map (·.ty) == some rSelf.ty then
                    let selfEntry := dynTys[0]?.getD rSelf
                    return .Dyn tid [selfEntry] [] dynAssocs dynAssocDestructs nextPath dynAssocArgKeys dynAssocValKeys none
                  else
                    return .Dyn tid [rSelf] [] [] [] [] [] [] none
                | _ => return (resolvePolyTyAssocDestruct T bundle env sp (some rSelf) fuel').toResolvedTraitRef
              | .error _ =>
                match getPolyTy? bundle (unwrapPolyAlias0 bundle sp) with
                | .ok (.DynTrait dtid _ _ _ _) =>
                  let tn : TraitName := ⟨mkName dtid⟩
                  if isSelfSuperClause && dynTys[0]?.map (·.ty) == some (.TraitObject tn) then
                    return .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs nextPath dynAssocArgKeys dynAssocValKeys none
                  else return .UnknownDestruct
                | _ => return (resolvePolyTyAssocDestruct T bundle env sp none fuel').toResolvedTraitRef
            | none => return .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs nextPath dynAssocArgKeys dynAssocValKeys none
          else
            -- Non-marker, non-Destruct ParentClause on `.Dyn`:
            -- (1) Compute `supTys`/`supConsts` from `pTypeArgs`/`pConstArgs` (`R18-H2`, `R19-M2`).
            -- (2) Reuse `dynAssocs`/`dynAssocDestructs`/`dynAssocArgKeys`/`dynAssocValKeys` and extend `nextPath`
            --     iff `cid` is a supertrait of `base`'s own `Self` (`isSelfSuperClause && dynTys[0] == rSelf`,
            --     preserving `dynTys[0]` so its `dynAssocs` survives even under `HasRepr`).
            -- (3) Otherwise start a fresh `.Dyn` root for `rSelf` using `rSelf.dynAssocs` (`R20-H2`, `R25-H3`),
            --     or return `.UnsupportedDynAssocBound` for concrete associated/param types (`R20-M1`).
            match selfTy? with
            | some sp =>
              match resolvePoly? T bundle env sp true fuel' with
              | .ok rSelf =>
                match rSelf.ty with
                | .TraitObject _ =>
                  let isSelf := isSelfSuperClause && dynTys[0]?.map (·.ty) == some rSelf.ty
                  let selfEntry := if isSelf then dynTys[0]?.getD rSelf else rSelf
                  let mut supTys : List ResolvedTy := [selfEntry]
                  for t in pTypeArgs.drop 1 do
                    supTys := supTys ++ [← resolvePoly? T bundle env t true fuel']
                  let mut supConsts : List Int := []
                  for c in pConstArgs do
                    supConsts := supConsts ++ [← resolveConstInt? T bundle env c fuel']
                  if isSelf then
                    return .Dyn tid supTys supConsts dynAssocs dynAssocDestructs nextPath
                      dynAssocArgKeys dynAssocValKeys nonSelfArgKey?
                  else
                    let innerAssocs := rSelf.dynAssocs.map fun (trTid, aid, dsp, v?) =>
                      (trTid, aid, dsp, v?.map DynAssocVal.toResolvedTy)
                    return .Dyn tid supTys supConsts innerAssocs rSelf.dynAssocDestructs []
                      rSelf.dynAssocArgKeys rSelf.dynAssocValKeys nonSelfArgKey?
                | _ => return .UnsupportedDynAssocBound tid
              | .error _ =>
                match getPolyTy? bundle (unwrapPolyAlias0 bundle sp) with
                | .ok (.DynTrait dtid _ _ _ _) =>
                  let tn : TraitName := ⟨mkName dtid⟩
                  if isSelfSuperClause && dynTys[0]?.map (·.ty) == some (.TraitObject tn) then
                    return .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs nextPath
                      dynAssocArgKeys dynAssocValKeys nonSelfArgKey?
                  else return .UnsupportedDynAssocBound tid
                | _ => return .UnsupportedDynAssocBound tid
            | none =>
              return .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs nextPath
                dynAssocArgKeys dynAssocValKeys nonSelfArgKey?
        | .UnsupportedDynAssocBound _ =>
          if isDynBuiltinMarkerTrait bundle tid then return .Builtin tid
          else if isDestructTraitDecl bundle tid then return .UnknownDestruct
          else return .UnsupportedDynAssocBound tid
        | .NoopDestruct | .UnknownDestruct => return .Builtin tid
      | .Unsupported msg => throw s!"unsupported TraitRef: {msg}"
  termination_by structural fuel

  /-- Resolve a `TraitRefId` together with its recursive `TraitParentWitness` tree
      (`R43-C3-1`, `R43C2-1`, `R44-C3-1`, `R44C2-3`), preserving `rustc`/Charon's exact
      supertrait witnesses across `.TraitImpl`, `.Clause`, `.ParentClause`, and `.ItemClause`. -/
  def resolveTraitRefWithParents? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (id : TraitRefId) (fuel : Nat := 64) :
      Except String (ResolvedTraitRef × TraitParentWitness) :=
    match fuel with
    | 0 => throw s!"resolveTraitRefWithParents? fuel exhausted on TraitRefId #{id}"
    | fuel' + 1 => do
      match ← getTraitRefDef? bundle id with
      | .Clause depth cid _ =>
        if depth != 0 then throw s!"unsupported non-zero DeBruijn depth {depth} for TraitClause"
        else match env.traitArgs[cid]? with
        | some tr => return (tr, env.traitArgParents.getD cid .empty)
        | none => throw s!"missing TraitClause {cid} in env"
      | .BuiltinOrAuto tid isNoop parents assocTypes pointeeSelfTy? isCopyClone =>
        if isNoop then return (.NoopDestruct, .empty)
        else
          let mut resolvedAssoc := assocTypes.filterMap fun (aid, pty) =>
            match resolvePoly? T bundle env pty false fuel' with
            | .ok r => some (aid, r)
            | .error _ =>
              match resolvePoly? T bundle env pty true fuel' with
              | .ok r => some (aid, r)
              | .error _ => none
          if let some selfPolyTy := pointeeSelfTy? then
            if !(resolvedAssoc.any (·.1 == 0)) then
              if ((bundle.traits.find? (·.id == tid)).bind (·.langItem)) == some "DiscriminantKind" then
                if let .ok discIt := resolveDiscriminantIntTy? T bundle env selfPolyTy fuel' then
                  if Target.validSize T discIt.size then
                    if let .ok r := scalarResolved? T (.Int discIt) then
                      resolvedAssoc := (0, { r with nominalKey := .int discIt }) :: resolvedAssoc
              else
                match resolveMetaKind? T bundle env selfPolyTy fuel' with
                | .ok mk =>
                  let metaTy : Ty := match mk with
                    | .None => unitTy
                    | .ElementCount => .Int (IntType.usizeTy T)
                    | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
                  if let .ok r := scalarResolved? T metaTy then
                    let nk := ptrMetadataNominalKey bundle mk (evalPolyNominalTyKey T bundle env selfPolyTy fuel')
                    resolvedAssoc := (0, { r with nominalKey := nk }) :: resolvedAssoc
                | .error _ => pure ()
          let rParents : List (ResolvedTraitRef × TraitParentWitness) :=
            match parents.mapM (resolveTraitRefWithParents? T bundle env · fuel') with
            | .ok ps => ps
            | .error _ => []
          return (.Builtin tid resolvedAssoc isCopyClone, TraitParentWitness.ofBuiltin rParents)
      | .ParentClause baseId cid _ _ _ =>
        let (baseTr, baseW) ← resolveTraitRefWithParents? T bundle env baseId fuel'
        match baseTr with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          let implTrParents := normTraitArgParents baseW.implArgsList
          match timpl.impliedTraitRefs[cid]? with
          | some parentId =>
            resolveTraitRefWithParents? T bundle
              { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs,
                traitArgParents := implTrParents }
              parentId fuel'
          | none =>
            throw s!"TraitImpl {timpl.name} missing implied_trait_ref {cid}"
        | .Builtin _ _ _ =>
          let fromParents? ← match ← getTraitRefDef? bundle baseId with
            | .BuiltinOrAuto _ _ parents _ _ _ => pure parents[cid]?
            | _ => pure none
          match fromParents? with
          | some parentId => resolveTraitRefWithParents? T bundle env parentId fuel'
          | none =>
            match baseW.builtinParentsList[cid]? with
            | some pw => return pw
            | none => return (← resolveTraitRef? T bundle env id fuel', .empty)
        | _ =>
          return (← resolveTraitRef? T bundle env id fuel', .empty)
      | .ItemClause baseId assocId cid _ extraTys extraConsts extraTrs _ _ =>
        let (baseTr, baseW) ← resolveTraitRefWithParents? T bundle env baseId fuel'
        match baseTr with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          let mut rExtra : List ResolvedTy := []
          for t in extraTys do
            rExtra := rExtra ++ [← resolvePoly? T bundle env t true fuel']
          let mut mExtraConsts : List Int := []
          for c in extraConsts do
            mExtraConsts := mExtraConsts ++ [← resolveConstInt? T bundle env c fuel']
          let mut rExtraTrs : List ResolvedTraitRef := []
          let mut rExtraParents : List TraitParentWitness := []
          for tr in extraTrs do
            let (rtr, rps) ← resolveTraitRefWithParents? T bundle env tr fuel'
            rExtraTrs := rExtraTrs ++ [rtr]
            rExtraParents := rExtraParents ++ [rps]
          let implTrParents := normTraitArgParents baseW.implArgsList
          match timpl.typeClauses.find? (fun p => p.1 == assocId) with
          | some (_, clauses) =>
            match clauses[cid]? with
            | some clauseId =>
              resolveTraitRefWithParents? T bundle
                { tyArgs := implTys ++ rExtra, constArgs := implConsts ++ mExtraConsts,
                  traitArgs := implTrs ++ rExtraTrs,
                  traitArgParents := appendTraitArgParents implTrs.length implTrParents rExtraTrs.length rExtraParents }
                clauseId fuel'
            | none =>
              throw s!"TraitImpl {timpl.name} assoc #{assocId} missing type_clause {cid}"
          | none =>
            throw s!"TraitImpl {timpl.name} missing type_clauses for assoc #{assocId}"
        | _ =>
          return (← resolveTraitRef? T bundle env id fuel', .empty)
      | .TraitImpl implId _ tArgs cArgs trArgs =>
        let mut rTys : List ResolvedTy := []
        for t in tArgs do
          rTys := rTys ++ [← resolvePoly? T bundle env t true fuel']
        let mut mConsts : List Int := []
        for c in cArgs do
          mConsts := mConsts ++ [← resolveConstInt? T bundle env c fuel']
        let mut mTrs : List ResolvedTraitRef := []
        let mut mTrWitnesses : List TraitParentWitness := []
        for tr in trArgs do
          let (rtr, rw) ← resolveTraitRefWithParents? T bundle env tr fuel'
          mTrs := mTrs ++ [rtr]
          mTrWitnesses := mTrWitnesses ++ [rw]
        return (.Impl implId rTys mConsts mTrs, TraitParentWitness.ofImpl mTrWitnesses)
      | .Unsupported msg => throw s!"unsupported TraitRef: {msg}"
      | _ =>
        return (← resolveTraitRef? T bundle env id fuel', .empty)
  termination_by structural fuel

  def resolvePolyTyAssocDestruct (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (pty : PolyTyId) (rSelf? : Option ResolvedTy := none) (fuel : Nat := 32) : AssocDestructInfo :=
    match fuel with
    | 0 => .unknown
    | fuel' + 1 =>
      let pty' := unwrapPolyAlias0 bundle pty
      match getPolyTy? bundle pty' with
      | .ok (.Int _) | .ok .Bool | .ok .Char | .ok .RawByte | .ok (.Ref _ _) | .ok (.RawPtr _)
      | .ok .FnDef | .ok .FnPtr | .ok .Never | .ok (.PtrMetadata _)
      | .ok (.DynMetadata _) | .ok (.VTablePtr _) => .noop
      | .ok (.Pattern base _) =>
        if resolvePolyTyAssocDestruct T bundle env base none fuel' == .noop then .noop
        else .unknown
      | .ok (.Array elem count) =>
        match resolveConstInt? T bundle env count fuel' with
        | .ok 0 => .noop
        | .ok _ =>
          -- Only `.noop` lifts from element `T` to `[T; N]` (`R17-H1`): a concrete `T::drop_glue`
          -- would only drop element 0 and leak elements `1..N-1`!
          if resolvePolyTyAssocDestruct T bundle env elem none fuel' == .noop then .noop
          else .unknown
        | .error _ => .unknown
      | .ok (.Adt declId tArgs cArgs _) =>
        match findAdt? bundle declId with
        | .ok adt =>
          if adt.isTuple then
            if tArgs.all (fun t => resolvePolyTyAssocDestruct T bundle env t none fuel' == .noop) then .noop
            else .unknown
          else if adt.isPhantomData then
            .noop
          else if tArgs.isEmpty && cArgs.isEmpty && adt.numTypeVars == 0 && adt.numConstVars == 0 then
            resolveConcreteAdt0Destruct bundle declId
          else .unknown
        | .error _ => .unknown
      | .ok (.TraitType ttTrId ttAid [] [] []) =>
        match resolveTraitRefWithParents? T bundle env ttTrId fuel' with
        | .ok (.Dyn dtid _ _ _ dDestructs dSuperPath dArgKeys dValKeys dNonSelfArgKey?, _) =>
          match lookupDynAssocDestructWithArgs? dDestructs dArgKeys dValKeys dtid ttAid dSuperPath dNonSelfArgKey? with
          | some info => info
          | none => .unknown
        | .ok (.Impl implId implTys implConsts implTrs, ttW) =>
          match findTraitImpl? bundle implId with
          | .ok timpl =>
            match timpl.types.find? (fun p => p.1 == ttAid) with
            | some (_, assocPolyTy) =>
              resolvePolyTyAssocDestruct T bundle
                { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs,
                  traitArgParents := normTraitArgParents ttW.implArgsList }
                assocPolyTy none fuel'
            | none => .unknown
          | .error _ => .unknown
        | _ => .unknown
      | .ok (.TypeVar _ _) =>
        match rSelf? with
        | some r => if isPrimNoDropTy r.ty then .noop else .unknown
        | none =>
          match resolvePoly? T bundle env pty' true fuel' with
          | .ok r => if isPrimNoDropTy r.ty then .noop else .unknown
          | .error _ => .unknown
      | _ => .unknown
  termination_by structural fuel

  def resolveMetaKind? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (id : PolyTyId) (fuel : Nat := 64) : Except String PointerMetaKind :=
    match fuel with
    | 0 => throw s!"resolveMetaKind? fuel exhausted on PolyTyId #{id}"
    | fuel' + 1 => do
      let resolveUnderArgs (_adt : PolyAdtDecl) (tArgs : List PolyTyId) (cArgs : List PolyConst)
          (trArgs : List TraitRefId) (inner : PolyTyId) : Except String PointerMetaKind := do
        match ← getPolyTy? bundle inner with
        | .TypeVar 0 vid =>
          match tArgs[vid]? with
          | some argId => resolveMetaKind? T bundle env argId fuel'
          | none => throw s!"missing type arg {vid} while resolving pointer metadata"
        | .Slice _ => return .ElementCount
        | .DynTrait tid _ _ _ _ => return .VTablePointer ⟨mkName tid⟩
        | _ =>
          let mut rTys : List ResolvedTy := []
          for t in tArgs do
            match resolvePoly? T bundle env t true fuel' with
            | .ok r => rTys := rTys ++ [r]
            | .error _ =>
              -- If an arg is an active cyclic ADT (or slice of one) reached through a raw pointer
              -- before any oracle stub exists, its `PointerMetaKind` still suffices for metadata
              -- inheritance; `isPointeeOnly := true` keeps `.TraitType` resolution fail-closed.
              let mk ← resolveMetaKind? T bundle env t fuel'
              let lay : LayoutStrategy := match mk with
                | .None => .Sized Size.ZERO Align.ONE
                | .ElementCount => .Slice Size.ZERO Align.ONE
                | .VTablePointer tn => .TraitObject tn
              let cells : UnsafeCellStrategy := match mk with
                | .None => .Sized []
                | .ElementCount => .Slice []
                | .VTablePointer _ => .TraitObject
              rTys := rTys ++ [{
                ty := unitTy
                pointee := {
                  layout := lay
                  inhabited := true
                  unsafe_cells := cells
                  freeze := true
                  unpin := true
                }
                isPointeeOnly := true
              }]
          let mut mConsts : List Int := []
          for c in cArgs do
            mConsts := mConsts ++ [← resolveConstInt? T bundle env c fuel']
          let mut rTraits : List ResolvedTraitRef := []
          let mut rTrParents : List TraitParentWitness := []
          for tr in trArgs do
            let (rtr, rps) ← resolveTraitRefWithParents? T bundle env tr fuel'
            rTraits := rTraits ++ [rtr]
            rTrParents := rTrParents ++ [rps]
          resolveMetaKind? T bundle
            { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits,
              traitArgParents := normTraitArgParents rTrParents }
            inner fuel'
      match ← getPolyTy? bundle id with
      | .Slice _ => return .ElementCount
      | .DynTrait tid _ _ _ _ => return .VTablePointer ⟨mkName tid⟩
      | .Pattern base _ => resolveMetaKind? T bundle env base fuel'
      | .TypeVar depth vid =>
        if depth != 0 then throw s!"unsupported non-zero DeBruijn depth {depth} for TypeVar"
        else match env.tyArgs[vid]? with
        | some r => return r.pointee.layout.metaKind
        | none => throw s!"missing TypeVar {vid} in env"
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        match ← resolveTraitRef? T bundle env trId fuel' with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          let some (_, assocPolyTy) := timpl.types.find? (fun p => p.1 == assocId)
            | throw s!"TraitImpl {timpl.name} missing associated type {assocId}"
          let mut rExtra : List ResolvedTy := []
          for t in extraTys do
            rExtra := rExtra ++ [← resolvePoly? T bundle env t true fuel']
          let mut mExtraConsts : List Int := []
          for c in extraConsts do
            mExtraConsts := mExtraConsts ++ [← resolveConstInt? T bundle env c fuel']
          let mut rExtraTrs : List ResolvedTraitRef := []
          let mut rExtraParents : List TraitParentWitness := []
          for tr in extraTrs do
            let (rtr, rps) ← resolveTraitRefWithParents? T bundle env tr fuel'
            rExtraTrs := rExtraTrs ++ [rtr]
            rExtraParents := rExtraParents ++ [rps]
          let implTrParents := extractDirectImplTrParents T bundle env trId implId implTrs fuel'
          let implEnv : MonoEnv := {
            tyArgs := implTys ++ rExtra
            constArgs := implConsts ++ mExtraConsts
            traitArgs := implTrs ++ rExtraTrs
            traitArgParents := appendTraitArgParents implTrs.length implTrParents rExtraTrs.length rExtraParents
          }
          resolveMetaKind? T bundle implEnv assocPolyTy fuel'
        | .Builtin tid assocTypes _ =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) => return r.pointee.layout.metaKind
          | none =>
            throw s!"cannot resolve pointer metadata for TraitType (assoc #{assocId}) on Builtin TraitRef {tid}"
        | .Dyn tid _ _ assocTypes _ superPath assocArgKeys assocValKeys nonSelfArgKey? =>
          match lookupDynAssocWithArgs? ResolvedTy.beqExact assocTypes assocArgKeys assocValKeys tid assocId superPath nonSelfArgKey? with
          | some r => return r.pointee.layout.metaKind
          | none =>
            throw s!"cannot resolve pointer metadata for TraitType (assoc #{assocId}) on Dyn TraitRef {tid}"
        | .UnsupportedDynAssocBound tid =>
          throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
        | other => throw s!"cannot resolve pointer metadata for TraitType on non-concrete TraitRef {repr other}"
      | .Adt declId tArgs cArgs trArgs =>
        let adt ← findAdt? bundle declId
        match adt.ptrMetadata with
        | some .None => return .None
        | some .Length => return .ElementCount
        | some (.VTable tid) => return .VTablePointer ⟨mkName tid⟩
        | some (.InheritFrom inner) => resolveUnderArgs adt tArgs cArgs trArgs inner
        | none =>
          match adt.kind with
          | .Alias inner => resolveUnderArgs adt tArgs cArgs trArgs inner
          | .Struct fields =>
            match fields.getLast? with
            | none => return .None
            | some last => resolveUnderArgs adt tArgs cArgs trArgs last
          | .Union _ | .Enum _ => return .None
          | .Opaque =>
            if adt.isUnsafeCell || adt.isUnsafePinned then
              match tArgs.head? with
              | some inner => resolveMetaKind? T bundle env inner fuel'
              | none => throw s!"UnsafeCell/UnsafePinned (#{declId}) missing type arg for pointer metadata"
            else
              throw s!"cannot determine pointer metadata for opaque Adt {adt.name} (#{declId})"
      | .Int _ | .Bool | .Char | .RawByte | .Ref _ _ | .Box _ _ | .RawPtr _ | .FnDef | .FnPtr
      | .Never | .Array _ _ | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _ => return .None
      | .Unsupported msg => throw s!"cannot determine pointer metadata for unsupported PolyTy: {msg}"
  termination_by structural fuel

  def resolvePoly? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (id : PolyTyId) (allowPointeeOnly : Bool := false) (fuel : Nat := 64)
      (needSelfTrees : Bool := true) (needNicheTree : Bool := needSelfTrees) :
      Except String ResolvedTy :=
    match fuel with
    | 0 => throw s!"resolvePoly? fuel exhausted on PolyTyId #{id}"
    | fuel' + 1 => do
      match ← getPolyTy? bundle id with
      | .Int it =>
        let r ← scalarResolved? T (.Int it)
        return { r with nominalKey := .int it }
      | .Bool =>
        let r ← scalarResolved? T .Bool
        return { r with nominalKey := .bool }
      | .Char =>
        let r ← scalarResolved? T IntType.charType
        return { r with nominalKey := .char }
      | .RawByte =>
        let r ← scalarResolved? T rawByteTy
        return { r with nominalKey := .rawByte }
      | .Ref mutbl pointee =>
        let rPt ← resolvePoly? T bundle env pointee true fuel' false false
        let r ← scalarResolved? T (.Ptr (.Ref mutbl rPt.pointee)) (inhabited := rPt.pointee.inhabited)
        return { r with isCycleStub := rPt.isCycleStub, nominalKey := .ref mutbl rPt.nominalKey }
      | .Box pointee alloc? =>
        let mut allocCyc := false
        let mut allocInhab := true
        let mut allocKey? : Option NominalTyKey := none
        if let some allocId := alloc? then
          -- In Rust / Miri (`-Zmiri-tree-borrows`), `Box<T, A>` only receives unique retagging
          -- and a Tree Borrows protector for `A = alloc::alloc::Global` (`R29-M1`). Reject all
          -- custom allocators unconditionally; check non-alias ADTs before `resolvePoly?` so
          -- cyclic custom allocators (e.g. `CycZst`) fail immediately prior to cycle stubs.
          if let .ok (.Adt adtId tArgs cArgs _) := getPolyTy? bundle allocId then
            if let .ok aAdt := findAdt? bundle adtId then
              if !(aAdt.kind matches .Alias _) &&
                  !(aAdt.isGlobalAlloc && tArgs.isEmpty && cArgs.isEmpty) then
                throw s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got `{aAdt.name}`)"
          let rAlloc ← match resolvePoly? T bundle env allocId allowPointeeOnly fuel' false false with
            | .ok r => pure r
            | .error err =>
              if err.startsWith "LayoutOracle missing entry" then
                throw s!"out-of-scope: custom-box-allocator: Box allocator unavailable ({err})"
              else
                throw err
          let isGlobal : Bool := match rAlloc.nominalKey with
            | .adt allocDeclId [] [] =>
              match findAdt? bundle allocDeclId with
              | .ok aAdt => aAdt.isGlobalAlloc
              | .error _ => false
            | _ => false
          if !isGlobal then
            throw s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got {repr rAlloc.nominalKey})"
          allocCyc := rAlloc.isCycleStub
          allocInhab := rAlloc.pointee.inhabited
          allocKey? := normBoxAllocKey? bundle rAlloc.nominalKey
          -- Belt-and-suspenders layout/marker check for non-cycle-stub allocators (`R15-H1`).
          if !rAlloc.isCycleStub then
            if rAlloc.pointee.layout != .Sized Size.ZERO Align.ONE ||
               !rAlloc.pointee.inhabited || !rAlloc.pointee.freeze || !rAlloc.pointee.unpin ||
               rAlloc.pointee.unsafe_cells != .Sized [] then
              throw s!"out-of-scope: custom-box-allocator: Box allocator must be an inhabited Freeze+Unpin+UnsafeUnpin 1-ZST (got layout={repr rAlloc.pointee.layout}, inhabited={rAlloc.pointee.inhabited}, freeze={rAlloc.pointee.freeze}, unpin={rAlloc.pointee.unpin})"
        let rPt ← resolvePoly? T bundle env pointee true fuel' false false
        let r ← scalarResolved? T (.Ptr (.Box rPt.pointee)) (inhabited := rPt.pointee.inhabited && allocInhab)
        return { r with isCycleStub := allocCyc || rPt.isCycleStub, nominalKey := .box rPt.nominalKey allocKey? }
      | .RawPtr pointee =>
        let mk ← resolveMetaKind? T bundle env pointee fuel'
        let r ← scalarResolved? T (.Ptr (.Raw mk))
        return { r with isCycleStub := typeVarIsCycleStub bundle env pointee }
      | .FnDef => scalarResolved? T unitTy
      | .FnPtr => scalarResolved? T (.Ptr .FnPtr)
      | .Never =>
        let r ← scalarResolved? T neverTy (inhabited := false)
        return { r with nominalKey := .never }
      | .Array elem count =>
        let mCount ← resolveConstInt? T bundle env count fuel'
        if mCount < 0 then throw "negative array count"
        -- `[T; 0]` holds zero elements (`Value.Tuple []`), so its by-value representation depends
        -- only on `T`'s exact layout/align/freeze/unpin (available on `pointeeOnly` oracle entries).
        let rElem ← resolvePoly? T bundle env elem (allowPointeeOnly || mCount == 0) fuel' needSelfTrees needNicheTree
        let ty := Ty.Array rElem.ty mCount
        let some layout := ty.layout? T | throw s!"cannot compute layout for array {repr ty}"
        let .Sized arrSz _ := layout | throw s!"unsized array layout for {repr ty}"
        if !Target.validSize T arrSz then
          throw s!"array size {arrSz.bytes} exceeds target ptr max"
        let .Sized esz _ := rElem.pointee.layout | throw "unsized array elem"
        let .Sized ecells := rElem.pointee.unsafe_cells | throw "unsized array elem cells"
        let isPo := rElem.isPointeeOnly && mCount != 0
        let poTree :=
          if !needSelfTrees then .plain
          else if isPo then .pointeeOnly
          else PointeeOnlyTree.mkArray rElem.poTree
        let nicheTree :=
          if !needNicheTree || mCount == 0 then .none
          else ReprCNicheTree.mkArray rElem.nicheTree
        return {
          ty
          pointee := {
            layout
            inhabited := rElem.pointee.inhabited || mCount == 0
            unsafe_cells := .Sized (arrayUnsafeCells esz mCount.toNat ecells)
            freeze := rElem.pointee.freeze
            unpin := rElem.pointee.unpin
          }
          isPointeeOnly := isPo
          isCycleStub := rElem.isCycleStub
          nicheTree
          poTree
          nominalKey := .array rElem.nominalKey mCount
          rawUnpin? := rElem.rawUnpin?
          rawUnsafeUnpin? := rElem.rawUnsafeUnpin?
        }
      | .Slice elem =>
        let rElem ← resolvePoly? T bundle env elem allowPointeeOnly fuel' needSelfTrees false
        let ty := Ty.Slice rElem.ty
        let some layout := ty.layout? T | throw s!"cannot compute layout for slice {repr ty}"
        let .Sized ecells := rElem.pointee.unsafe_cells | throw "unsized slice elem cells"
        let poTree :=
          if !needSelfTrees then .plain
          else if rElem.isPointeeOnly then .pointeeOnly
          else PointeeOnlyTree.mkArray rElem.poTree
        return {
          ty
          pointee := {
            layout
            inhabited := true
            unsafe_cells := .Slice ecells
            freeze := rElem.pointee.freeze
            unpin := rElem.pointee.unpin
          }
          isPointeeOnly := rElem.isPointeeOnly
          isCycleStub := rElem.isCycleStub
          poTree
          nominalKey := .slice rElem.nominalKey
          rawUnpin? := rElem.rawUnpin?
          rawUnsafeUnpin? := rElem.rawUnsafeUnpin?
        }
      | .Adt declId tArgs cArgs trArgs =>
        let adt ← findAdt? bundle declId
        let mut rTys : List ResolvedTy := []
        for (t, idx) in tArgs.zipIdx do
          let byVal := adtUsesTypeVarByValue bundle adt idx
          let argPo := allowPointeeOnly || !byVal
          let needArgPoTree := needSelfTrees && bundle.hasPointeeOnly &&
            adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)
          -- Always compute `nicheTree` for non-pointeeOnly type arguments (even `!byVal` ones
          -- like `RefOpt<'a, T> { r: &'a Option<T> }` or `BoxOpt<T>`, `R22-H1`) and propagate
          -- `poTree` whenever `adt` uses `idx` in any non-pointer field including `[T; 0]`
          -- (`ZeroWrap<HasFloat>`, `ZeroWrap<([HasFloat; 0], u8)>`, `ZeroUnion<HasFloat>`,
          -- `R26-H1`) without recursing through cyclic pointer wrappers (`MyPtr<Tree>`).
          let rArg ← match resolvePoly? T bundle env t argPo fuel' needArgPoTree true with
            | .ok r => pure r
            | .error err =>
              if err.startsWith "LayoutOracle missing entry" ||
                  err.startsWith "LayoutOracle entry for Adt " then
                let cl : SyntacticTyClosure := .mk (env.tyArgs.map .resolved) (env.traitArgs.map .resolved) id
                if let some boxErr := findCustomBoxAllocInClosure bundle 24 cl then
                  throw boxErr
              throw err
          rTys := rTys ++ [rArg]
        let mut mConsts : List Int := []
        for c in cArgs do
          mConsts := mConsts ++ [← resolveConstInt? T bundle env c fuel']
        let mut rTraits : List ResolvedTraitRef := []
        let mut rTrParents : List TraitParentWitness := []
        for tr in trArgs do
          let (rtr, rps) ← resolveTraitRefWithParents? T bundle env tr fuel'
          rTraits := rTraits ++ [rtr]
          rTrParents := rTrParents ++ [rps]
        let trArgParents := normTraitArgParents rTrParents
        match adt.kind with
        | .Alias inner =>
          resolvePoly? T bundle
            { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := trArgParents }
            inner allowPointeeOnly fuel' needSelfTrees needNicheTree
        | _ =>
          if !adt.isPhantomPinned && !adt.isUnsafePinned &&
              (adt.unpinRule == .Unknown || adt.unsafeUnpinRule == .Unknown ||
               (!(adt.kind matches .Opaque | .Alias _) && adt.freezeRule == .Unknown)) then
            throw s!"out-of-scope: complex-unpin-impl: Adt `{adt.name}` (#{declId}) has complex/region-constrained/specialized manual Unpin/UnsafeUnpin/Freeze impl"
          let mTys := rTys.map (·.ty)
          let mPts := rTys.map (·.pointee)
          let mPo := rTys.map (·.isPointeeOnly)
          let mNt := normNicheTrees (rTys.map (·.nicheTree))
          let mDa := normDynAssocs (rTys.map (·.dynAssocs))
          let mDaArgKeys := normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys))
          let mDaValKeys := rTys.map (·.dynAssocValKeys)
          let mNomKeys := rTys.map (·.nominalKey)
          let mRawMarkers := normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)
          match bundle.oracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers with
          | some entry =>
            if entry.pointeeOnly && !allowPointeeOnly then
              throw s!"LayoutOracle entry for Adt {adt.name} (#{declId}) is pointee-only (cannot use by value)"
            match entry.pointeeInfo with
            | some pi =>
              let effParents := if !trArgParents.isEmpty then trArgParents else entry.resolvedTraitArgWitnesses
              let subEnv : MonoEnv := {
                tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits,
                traitArgParents := effParents
              }
              let poTree : PointeeOnlyTree ←
                if !needSelfTrees then pure .plain
                else if entry.pointeeOnly then pure .pointeeOnly
                else if (bundle.hasPointeeOnly && bundle.pointeeOnlyClosure.contains declId) ||
                    (rTys.zipIdx).any (fun (r, idx) =>
                      adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true) &&
                      (r.isPointeeOnly || r.poTree != .plain)) then
                  if (adt.isUnsafeCell || adt.isUnsafePinned) && adt.kind == .Opaque then
                    match rTys.head? with
                    | some rIn => pure (PointeeOnlyTree.mkFields [rIn.poTree])
                    | none => pure .plain
                  else match adt.kind with
                  | .Struct fs | .Union fs =>
                    let mut fTrees : List PointeeOnlyTree := []
                    for f in fs do
                      let ft := match resolvePoly? T bundle subEnv f false fuel' true false with
                        | .ok rf => rf.poTree
                        | .error _ => .pointeeOnly
                      fTrees := fTrees ++ [ft]
                    pure (PointeeOnlyTree.mkFields fTrees)
                  | .Enum vs =>
                    let mut vTrees : List (Int × List PointeeOnlyTree) := []
                    for (_, disc, vfs) in vs do
                      let mut fTrees : List PointeeOnlyTree := []
                      for f in vfs do
                        let ft := match resolvePoly? T bundle subEnv f false fuel' true false with
                          | .ok rf => rf.poTree
                          | .error _ => .pointeeOnly
                        fTrees := fTrees ++ [ft]
                      vTrees := vTrees ++ [(disc, fTrees)]
                    pure (PointeeOnlyTree.mkVariants vTrees)
                  | _ => pure .plain
                else pure .plain
              let nicheTree : ReprCNicheTree :=
                if !needNicheTree || entry.pointeeOnly || !bundle.hasReprCEnum ||
                    !tyHasEnum entry.monoTy ||
                    !(bundle.reprCEnumClosure.contains declId || rTys.any (·.nicheTree != .none)) then
                  .none
                else
                  polyReprCNicheTreeAdt (Target.ptrSize T).bytes bundle (nicheEnvOfMono subEnv) adt entry.monoTy 64
              return { ty := entry.monoTy, pointee := pi, isPointeeOnly := entry.pointeeOnly,
                       nicheTree, isCycleStub := entry.isCycleStub || entry.isCycleScratch || rTys.any (·.isCycleStub),
                       poTree, nominalKey := .adt declId (rTys.map (·.nominalKey)) mConsts,
                       rawUnpin? := normRawMarker? pi.unpin entry.rawUnpin?, rawUnsafeUnpin? := normRawMarker? pi.unpin entry.rawUnsafeUnpin? }
            | none =>
              throw s!"LayoutOracle missing pointee_info for Adt {adt.name} (#{declId})"
          | none =>
            if !adt.isPhantomPinned && !adt.isUnsafePinned &&
                (adt.unpinRule == .Unknown || adt.unsafeUnpinRule == .Unknown ||
                 (!(adt.kind matches .Opaque | .Alias _) && adt.freezeRule == .Unknown)) then
              throw s!"out-of-scope: complex-unpin-impl: Adt `{adt.name}` (#{declId}) has complex/region-constrained/specialized manual Unpin/UnsafeUnpin/Freeze impl"
            for tr in rTraits do
              if let .UnsupportedDynAssocBound tid := tr then
                throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
            let fieldIds : List PolyTyId := match adt.kind with
              | .Struct fs | .Union fs => fs
              | .Enum vs => vs.foldl (fun acc (_, _, fs) => acc ++ fs) []
              | .Opaque | .Alias _ => []
            let fieldEnv : MonoEnv := {
              tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits,
              traitArgParents := trArgParents
            }
            if fuel' >= 61 then
              for fid in fieldIds do
                if let .error err := resolvePoly? T bundle fieldEnv fid false fuel' false false then
                  if err.startsWith "out-of-scope: dyn-assoc-trait-bound:" ||
                      err.startsWith "out-of-scope: custom-box-allocator:" then
                    throw err
            let cl : SyntacticTyClosure := .mk (env.tyArgs.map .resolved) (env.traitArgs.map .resolved) id
            if let some boxErr := findCustomBoxAllocInClosure bundle 24 cl then
              throw boxErr
            throw s!"LayoutOracle missing entry for Adt {adt.name} (#{declId}) with {mTys.length} type args"
      | .DynTrait tid polyAssocs isFreeze isUnpin assocTraitArgs =>
        let tn : TraitName := ⟨mkName tid⟩
        let mut dynAssocs : List (Nat × Nat × List Nat × Option DynAssocVal) := []
        let mut dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo) := []
        let mut rawValKeys : List NominalTyKey := []
        let mut assocCyc := false
        for (trTid, aid, sp, pty?) in polyAssocs do
          match pty? with
          | some pty =>
            let rOpt : Option ResolvedTy :=
              match resolvePoly? T bundle env pty false fuel' with
              | .ok r => some r
              | .error _ =>
                match resolvePoly? T bundle env pty true fuel' with
                | .ok r => some r
                | .error _ => none
            if let some r := rOpt then
              if r.isCycleStub then assocCyc := true
            dynAssocs := dynAssocs ++ [(trTid, aid, sp, rOpt.map ResolvedTy.toDynAssocVal)]
            let ad := resolvePolyTyAssocDestruct T bundle env pty rOpt fuel'
            dynAssocDestructs := dynAssocDestructs ++ [(trTid, aid, sp, ad)]
            rawValKeys := rawValKeys ++ [evalPolyNominalTyKey T bundle env pty fuel']
          | none =>
            dynAssocs := dynAssocs ++ [(trTid, aid, sp, none)]
            dynAssocDestructs := dynAssocDestructs ++ [(trTid, aid, sp, .unknown)]
            rawValKeys := rawValKeys ++ [.unknown]
        let rawArgKeys : List (Option DynTraitArgKey) :=
          (List.range polyAssocs.length).map fun i =>
            (assocTraitArgs.getD i none).bind fun (ts, cs) =>
              evalPolyTraitArgKey? T bundle env ts cs fuel'
        let dynAssocArgKeys := normDynAssocArgKeys rawArgKeys
        let dynAssocValKeys := normDynAssocValKeys rawValKeys
        let (rawUnpin?, rawUnsafeUnpin?) :=
          match bundle.dynExtraMarkers.find? (·.1 == id) with
          | some (_, ru, ruu) => (normRawMarker? isUnpin (some ru), normRawMarker? isUnpin (some ruu))
          | none => (none, none)
        return {
          ty := .TraitObject tn
          pointee := {
            layout := .TraitObject tn
            inhabited := true
            unsafe_cells := .TraitObject
            freeze := isFreeze
            unpin := isUnpin
          }
          isCycleStub := assocCyc
          dynAssocs
          dynAssocDestructs
          dynAssocArgKeys
          dynAssocValKeys
          rawUnpin?
          rawUnsafeUnpin?
        }
      | .PtrMetadata pointee =>
        let mk ← resolveMetaKind? T bundle env pointee fuel'
        let ty := match mk with
          | .None => unitTy
          | .ElementCount => .Int (IntType.usizeTy T)
          | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
        let r ← scalarResolved? T ty
        let nk := ptrMetadataNominalKey bundle mk (evalPolyNominalTyKey T bundle env pointee fuel')
        return { r with
          isCycleStub := typeVarIsCycleStub bundle env pointee
          nominalKey := nk }
      | .DynMetadata pointee =>
        let r ← scalarResolved? T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)
        return { r with
          isCycleStub := typeVarIsCycleStub bundle env pointee
          nominalKey := .dynMetadata (evalPolyNominalTyKey T bundle env pointee fuel') }
      | .VTablePtr tid =>
        scalarResolved? T (.Ptr (.VTablePtr ⟨mkName tid⟩))
      | .Pattern base patOpt =>
        let r ← resolvePoly? T bundle env base allowPointeeOnly fuel' needSelfTrees needNicheTree
        let nomKey : NominalTyKey := match patOpt with
          | some .PatternedPtrNonNull =>
            match bundle.polyTypes[base]? with
            | some (.RawPtr pt) => .nonNull (evalPolyNominalTyKey T bundle env pt fuel')
            | _ => .pattern r.nominalKey (some .PatternedPtrNonNull)
          | _ => .pattern r.nominalKey patOpt
        match patOpt with
        | none => return { r with nominalKey := nomKey }
        | some pat =>
          let pty := Ty.PatternedPrim r.ty pat
          return { r with
            ty := pty
            pointee := { r.pointee with inhabited := r.pointee.inhabited && patternedPrimStepInhabited r.ty pat }
            nominalKey := nomKey }
      | .TypeVar depth vid =>
        if depth != 0 then throw s!"unsupported non-zero DeBruijn depth {depth} for TypeVar"
        else match env.tyArgs[vid]? with
        | some r =>
          if r.isPointeeOnly && !allowPointeeOnly then
            throw s!"type variable {vid} bound to pointee-only placeholder cannot be used by value"
          return { r with
            nicheTree := if needNicheTree then r.nicheTree else .none
            poTree := if needSelfTrees then r.poTree else .plain }
        | none => throw s!"missing TypeVar {vid} in env"
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        let resolvedRef ← resolveTraitRef? T bundle env trId fuel'
        match resolvedRef with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          let some (_, assocPolyTy) := timpl.types.find? (fun p => p.1 == assocId)
            | throw s!"TraitImpl {timpl.name} missing associated type {assocId}"
          let mut rExtra : List ResolvedTy := []
          for t in extraTys do
            rExtra := rExtra ++ [← resolvePoly? T bundle env t true fuel']
          let mut mExtraConsts : List Int := []
          for c in extraConsts do
            mExtraConsts := mExtraConsts ++ [← resolveConstInt? T bundle env c fuel']
          let mut rExtraTrs : List ResolvedTraitRef := []
          let mut rExtraParents : List TraitParentWitness := []
          for tr in extraTrs do
            let (rtr, rps) ← resolveTraitRefWithParents? T bundle env tr fuel'
            rExtraTrs := rExtraTrs ++ [rtr]
            rExtraParents := rExtraParents ++ [rps]
          let implTrParents := extractDirectImplTrParents T bundle env trId implId implTrs fuel'
          let implEnv : MonoEnv := {
            tyArgs := implTys ++ rExtra
            constArgs := implConsts ++ mExtraConsts
            traitArgs := implTrs ++ rExtraTrs
            traitArgParents := appendTraitArgParents implTrs.length implTrParents rExtraTrs.length rExtraParents
          }
          resolvePoly? T bundle implEnv assocPolyTy allowPointeeOnly fuel' needSelfTrees needNicheTree
        | .Builtin tid assocTypes _ =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) =>
            if r.isPointeeOnly && !allowPointeeOnly then
              throw s!"pointee-only associated type {assocId} on Builtin TraitRef {tid} cannot be used by value"
            return { r with
              nicheTree := if needNicheTree then r.nicheTree else .none
              poTree := if needSelfTrees then r.poTree else .plain }
          | none =>
            throw s!"cannot resolve TraitType (assoc #{assocId}) on Builtin TraitRef {tid}"
        | .Dyn tid _ _ assocTypes _ superPath assocArgKeys assocValKeys nonSelfArgKey? =>
          match lookupDynAssocWithArgsKey? ResolvedTy.beqExact assocTypes assocArgKeys assocValKeys tid assocId superPath nonSelfArgKey? with
          | some (r, valKey) =>
            if r.isPointeeOnly && !allowPointeeOnly then
              throw s!"pointee-only associated type {assocId} on Dyn TraitRef {tid} cannot be used by value"
            return { r with
              nicheTree := if needNicheTree then r.nicheTree else .none
              poTree := if needSelfTrees then r.poTree else .plain
              nominalKey := if valKey != .unknown then valKey else r.nominalKey }
          | none =>
            throw s!"cannot resolve TraitType (assoc #{assocId}) on non-concrete TraitRef {repr resolvedRef}"
        | .UnsupportedDynAssocBound tid =>
          throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
        | other => throw s!"cannot resolve TraitType on non-concrete TraitRef {repr other}"
      | .Unsupported msg => throw s!"unsupported PolyTy: {msg}"
  termination_by structural fuel
end

def resolveTraitRefsWithParents? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (ids : List TraitRefId) (fuel : Nat := 64) :
    Except String (List ResolvedTraitRef × List TraitParentWitness) := do
  let pairs ← ids.mapM (resolveTraitRefWithParents? T bundle env · fuel)
  return (pairs.map Prod.fst, normTraitArgParents (pairs.map Prod.snd))

def resolveBuiltinParentForSelf? (T : Type) [Target T] (bundle : PolyBundle)
    (baseTid : Nat) (rSelf : ResolvedTy) (tid : Nat) (fuel : Nat := 64) :
    Option ResolvedTraitRef :=
  resolveBuiltinParentForTys? T bundle baseTid none tid [rSelf] [] none fuel

def resolvePointee? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) (fuel : Nat := 64) : Except String PointeeInfo :=
  match fuel with
  | 0 => throw s!"resolvePointee? fuel exhausted on PolyTyId #{id}"
  | fuel' + 1 => do
    let r ← resolvePoly? T bundle env id true fuel' false false
    return r.pointee

def resolvePolyTy? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) : Except String Ty :=
  (·.ty) <$> resolvePoly? T bundle env id

def resolvePointeeInfo? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) : Except String PointeeInfo :=
  (·.pointee) <$> resolvePoly? T bundle env id

structure MonoKey where
  funId : Nat
  env : MonoEnv
  inStaticInit : Bool := false
  /-- Unwritten cyclic-SCC static gids during cyclic static initialization (empty for all
      acyclic statics, `const`s, and `const fn`s). -/
  cyclicGids : List Nat := []
  /-- Argument indices (0-based into `pfun.args`) carrying pointers to unwritten cyclic statics. -/
  cyclicNoRetagArgs : List Nat := []

instance : BEq MonoKey where
  beq a b :=
    a.funId == b.funId &&
    a.env == b.env &&
    a.inStaticInit == b.inStaticInit &&
    a.cyclicGids == b.cyclicGids &&
    a.cyclicNoRetagArgs == b.cyclicNoRetagArgs

structure VTableMonoKey where
  globalId : Nat
  env : MonoEnv
  deriving BEq

structure MonoState where
  worklist : List (MonoKey × FnName)
  assigned : List (MonoKey × FnName)
  assignedByFun : Std.HashMap Nat (List (MonoKey × FnName)) := {}
  functions : SpecMap FnName Function
  nextFnId : Nat
  usedGlobals : List Nat := []
  vtableAssigned : List (VTableMonoKey × VTableName) := []
  synthVTables : List ((Nat × MonoEnv) × VTableName) := []
  builtinSizedVTables : List ((Nat × PointeeInfo × Option ResolvedTraitRef) × VTableName) := []
  dropShims : List ((Nat × Ty × ResolvedTraitRef) × FnName) := []
  vtableMethodShims : List ((Nat × FnName × Ty × CallingConvention × Bool) × FnName) := []
  superGetters : List ((VTableName × Nat) × FnName) := []
  vtables : SpecMap VTableName VTable := SpecMap.empty
  nextVTableId : Nat := 0
  dynTrampolines : List ((Nat × Nat × Nat × List (Nat × Nat) × List Ty × Ty) × FnName) := []
  builtinCopyClones : List ((Bool × ResolvedTy) × FnName) := []
  staticGlobalGetters : List ((Nat × Ty) × FnName) := []
  staticInitLockGlobal? : Option GlobalName := none
  staticInitData : List (Nat × GlobalName × GlobalName) := []
  staticInitAddrs : List ((Nat × Bool) × FnName) := []
  constInitCaches : List ((Nat × MonoEnv) × GlobalName × GlobalName) := []
  promotedGlobals : List (GlobalName × Global) := []
  nextPromotedGlobalId : Nat := 1000000
  warnings : List String := []

def ensureStaticInitLock (st : MonoState) : GlobalName × MonoState :=
  match st.staticInitLockGlobal? with
  | some nm => (nm, st)
  | none =>
    let lockId := st.nextPromotedGlobalId
    let lockName : GlobalName := ⟨mkName lockId⟩
    let lockGlobal : Global := { bytes := [some 0], relocations := [], align := Align.ONE }
    (lockName, { st with
      staticInitLockGlobal? := some lockName
      nextPromotedGlobalId := lockId + 1
      promotedGlobals := (lockName, lockGlobal) :: st.promotedGlobals
    })

def addWarning (st : MonoState) (msg : String) : MonoState :=
  if st.warnings.contains msg then st
  else { st with warnings := msg :: st.warnings }

def markGlobalUsed (st : MonoState) (gid : Nat) : MonoState :=
  if st.usedGlobals.contains gid then st
  else { st with usedGlobals := gid :: st.usedGlobals }

def internInst (st : MonoState) (key : MonoKey) : FnName × MonoState :=
  let bucket := st.assignedByFun.getD key.funId []
  match bucket.find? (fun p => p.1 == key) with
  | some (_, nm) => (nm, st)
  | none =>
    match (if st.assignedByFun.isEmpty then st.assigned.find? (fun p => p.1 == key) else none) with
    | some (_, nm) => (nm, st)
    | none =>
      let nm : FnName := ⟨mkName st.nextFnId⟩
      (nm, { st with
        worklist := st.worklist ++ [(key, nm)]
        assigned := (key, nm) :: st.assigned
        assignedByFun := st.assignedByFun.insert key.funId ((key, nm) :: bucket)
        nextFnId := st.nextFnId + 1 })

inductive ResolvedCallee where
  | noopDestruct
  | mono (key : MonoKey)
  | dynDispatch (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int)
      (methodId : Nat) (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
      (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy) := [])
      (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo) := [])
      (dynSuperPath : List Nat := [])
      (dynAssocArgKeys : List (Option DynTraitArgKey) := [])
      (dynAssocValKeys : List NominalTyKey := [])
      (dynNonSelfArgKey? : Option DynTraitArgKey := none)
  | builtinCopyClone (isCloneFrom : Bool) (rSelf : ResolvedTy)
  | staticGlobalGetter (globalId : Nat) (ty : Ty)
  | staticInitAddr (globalId : Nat)

def resolveCalleeFull? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) : Except String ResolvedCallee := do
  match callee with
  | .Fun fref =>
    let rTys ← fref.typeArgs.mapM (resolvePoly? T bundle env · true)
    let mConsts ← fref.constArgs.mapM (resolveConstInt? T bundle env)
    let (mTrs, mTrParents) ← resolveTraitRefsWithParents? T bundle env fref.traitRefs
    return .mono {
      funId := fref.funId
      env := { tyArgs := rTys, constArgs := mConsts, traitArgs := mTrs, traitArgParents := mTrParents }
    }
  | .Trait traitRef methodId mTysPoly mConstsPoly mTrsPoly selfTy? =>
    let resolvedRef ← resolveTraitRef? T bundle env traitRef
    match resolvedRef with
    | .NoopDestruct => return .noopDestruct
    | .UnknownDestruct =>
      throw "out-of-scope: unmodelled-drop: cannot resolve Drop/Destruct for dyn associated type"
    | .UnsupportedDynAssocBound tid =>
      throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findTraitImpl? bundle implId
      let some (_, methodFun) := timpl.methods.find? (fun p => p.1 == methodId)
        | throw s!"TraitImpl {timpl.name} missing method {methodId}"
      let rCallTys ← mTysPoly.mapM (resolvePoly? T bundle env · true)
      let mCallConsts ← mConstsPoly.mapM (resolveConstInt? T bundle env)
      let (mCallTrs, mCallTrParents) ← resolveTraitRefsWithParents? T bundle env mTrsPoly
      let implTrParents := extractDirectImplTrParents T bundle env traitRef implId implTrs 64
      let combinedEnv : MonoEnv := {
        tyArgs := implTys ++ rCallTys
        constArgs := implConsts ++ mCallConsts
        traitArgs := implTrs ++ mCallTrs
        traitArgParents := appendTraitArgParents implTrs.length implTrParents mCallTrs.length mCallTrParents
      }
      let fTys ← methodFun.typeArgs.mapM (resolvePoly? T bundle combinedEnv · true)
      let fConsts ← methodFun.constArgs.mapM (resolveConstInt? T bundle combinedEnv)
      let (fTrs, fTrParents) ← resolveTraitRefsWithParents? T bundle combinedEnv methodFun.traitRefs
      return .mono {
        funId := methodFun.funId
        env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs, traitArgParents := fTrParents }
      }
    | .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
      let rCallTys ← mTysPoly.mapM (resolvePoly? T bundle env · true)
      let mCallConsts ← mConstsPoly.mapM (resolveConstInt? T bundle env)
      let mCallTrs ← mTrsPoly.mapM (resolveTraitRef? T bundle env)
      return .dynDispatch tid dynTys dynConsts methodId rCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
    | .Builtin tid _ isCopyClone =>
      if isCopyClone then
        let some td := bundle.traits.find? (·.id == tid)
          | throw s!"missing PolyTraitDecl {tid} for Builtin Clone"
        if td.langItem != some "Clone" then
          throw s!"cannot monomorphize non-Clone Builtin TraitRef `{td.name}`"
        let some methodName := td.methods[methodId]?
          | throw s!"Builtin Clone trait `{td.name}` missing method #{methodId}"
        if methodName != "clone" && methodName != "clone_from" then
          throw s!"unsupported Builtin Clone method `{methodName}`"
        if !mTysPoly.isEmpty || !mConstsPoly.isEmpty then
          throw s!"unexpected generic args on Builtin Clone::{methodName}"
        let _ ← mTrsPoly.mapM (resolveTraitRef? T bundle env)
        let some selfPoly := selfTy?
          | throw s!"Builtin Clone::{methodName} missing Self type"
        let rSelf ← resolvePoly? T bundle env selfPoly false
        if rSelf.isPointeeOnly || rSelf.ty.metaKind != .None || !rSelf.pointee.freeze then
          throw s!"Builtin Clone::{methodName} on non-Copy/unsized/!Freeze type {repr rSelf.ty}"
        if methodName == "clone_from" then
          if let .Array _ _ := rSelf.ty then
            throw "out-of-scope: builtin-clone-from-array: bare array BuiltinOrAuto Clone::clone_from overrides default clone semantics"
        return .builtinCopyClone (methodName == "clone_from") rSelf
      else
        throw s!"cannot monomorphize non-concrete TraitRef {repr resolvedRef}"
  | .TraitConstInit trId cid =>
    let resolvedRef ← resolveTraitRef? T bundle env trId
    match resolvedRef with
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findTraitImpl? bundle implId
      let some (_, gref) := timpl.consts.find? (fun p => p.1 == cid)
        | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing associated const {cid}"
      let some g := bundle.globals.find? (·.id == gref.declId)
        | throw s!"missing TraitConst global {gref.declId}"
      let implTrParents := extractDirectImplTrParents T bundle env trId implId implTrs 64
      let implEnv : MonoEnv := {
        tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs,
        traitArgParents := implTrParents
      }
      let gTys ← gref.typeArgs.mapM (resolvePoly? T bundle implEnv · true)
      let gConsts ← gref.constArgs.mapM (resolveConstInt? T bundle implEnv)
      let (gTrs, gTrParents) ← resolveTraitRefsWithParents? T bundle implEnv gref.traitRefs
      let gEnv : MonoEnv := {
        tyArgs := gTys, constArgs := gConsts, traitArgs := gTrs, traitArgParents := gTrParents
      }
      match g.initFun? with
      | some initFid =>
        let initEnv ←
          if g.initTypeArgs.isEmpty && g.initConstArgs.isEmpty && g.initTraitRefs.isEmpty then
            pure gEnv
          else
            let iTys ← g.initTypeArgs.mapM (resolvePoly? T bundle gEnv · true)
            let iConsts ← g.initConstArgs.mapM (resolveConstInt? T bundle gEnv)
            let (iTrs, iTrParents) ← resolveTraitRefsWithParents? T bundle gEnv g.initTraitRefs
            pure { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs, traitArgParents := iTrParents }
        return .mono { funId := initFid, env := initEnv }
      | none =>
        if g.bytes.isSome then
          let gTy ← resolvePolyTy? T bundle gEnv g.ty
          if gTy.metaKind != .None then
            throw s!"TraitConstInit global `{g.name}` (#{g.id}) has unsized type {repr gTy}"
          return .staticGlobalGetter g.id gTy
        else
          throw s!"TraitConstInit global `{g.name}` (#{g.id}) has neither static bytes nor initFun"
    | .UnsupportedDynAssocBound tid =>
      throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
    | _ => throw s!"cannot monomorphize non-concrete TraitConstInit ref {repr resolvedRef}"
  | .StaticInitAddr gid =>
    return .staticInitAddr gid

/-- Single shared callee resolver used by `completeBundleOracle?`.
    Assumes `TraitImpl.methods` have already flattened their child binder so impl vars occupy
    `0 .. nImpl - 1` and method vars occupy `nImpl .. nImpl + nMethod - 1`.
    Returns `none` for `NoopDestruct`, runtime `Dyn` vtable dispatch, and static global getters. -/
def resolveCalleeTarget? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) : Except String (Option MonoKey) := do
  match ← resolveCalleeFull? T bundle env callee with
  | .mono key => return some key
  | .staticInitAddr gid =>
    let some g := bundle.globals.find? (·.id == gid)
      | throw s!"missing static global #{gid}"
    if g.isThreadLocal then
      throw s!"out-of-scope: thread-local: static `{g.name}` (#{g.id})"
    match g.initFun? with
    | some initFid =>
      let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
      let iTys ← g.initTypeArgs.mapM (resolvePoly? T bundle emptyEnv · true)
      let iConsts ← g.initConstArgs.mapM (resolveConstInt? T bundle emptyEnv)
      let (iTrs, iTrParents) ← resolveTraitRefsWithParents? T bundle emptyEnv g.initTraitRefs
      return some {
        funId := initFid
        env := { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs, traitArgParents := iTrParents }
      }
    | none => return none
  | .noopDestruct | .dynDispatch .. | .builtinCopyClone .. | .staticGlobalGetter .. => return none

private def traitRefDeclId? (bundle : PolyBundle) : ResolvedTraitRef → Option Nat
  | .Impl implId _ _ _ => (bundle.traitImpls.find? (·.id == implId)).map (·.traitId)
  | .Builtin tid _ _ => some tid
  | .Dyn tid _ _ _ _ _ _ _ _ => some tid
  | .UnsupportedDynAssocBound tid => some tid
  | .NoopDestruct | .UnknownDestruct => none

/-- Recognize a direct `PolyCallee.Fun fref` targeting a `Destruct::drop_glue` method on a
    `PolyTraitImpl` in `bundle.traitImpls`, mapping `fref`'s generic arguments under `env` to
    `some (.Impl timpl.id implTys implConsts implTrs)`. Returns `none` if `fref.funId` is not a
    `Destruct` impl method (e.g., user `Drop::drop`, `dealloc`, or normal function). Fails closed
    with `Except.error` if `fref.funId` belongs to a `Destruct` impl whose method generics are not
    the standard identity forwarding of the impl's parameters. -/
private def resolveDestructFunAsRef? (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (fref : PolyFunRef) : Except String (Option ResolvedTraitRef) := do
  let some timpl := bundle.traitImpls.find? fun ti =>
      isDestructTraitDecl bundle ti.traitId && ti.methods.any (fun (_, mf) => mf.funId == fref.funId)
    | return none
  let some (_, mf) := timpl.methods.find? (fun (_, mf) => mf.funId == fref.funId)
    | return none
  let idTysOk :=
    mf.typeArgs.length == timpl.numTypeVars &&
    fref.typeArgs.length == timpl.numTypeVars &&
    (mf.typeArgs.zipIdx).all fun (tid, i) =>
      bundle.polyTypes[tid]? == some (.TypeVar 0 i)
  let idConstsOk :=
    mf.constArgs.length == timpl.numConstVars &&
    fref.constArgs.length == timpl.numConstVars &&
    (mf.constArgs.zipIdx).all fun (c, i) =>
      c == .Var 0 i
  let idTrsOk :=
    mf.traitRefs.length == timpl.numTraitClauses &&
    fref.traitRefs.length == timpl.numTraitClauses &&
    (mf.traitRefs.zipIdx).all fun (trid, i) =>
      match bundle.traitRefs[trid]? with
      | some (.Clause 0 cid _) => cid == i
      | _ => false
  if !idTysOk || !idConstsOk || !idTrsOk then
    throw s!"out-of-scope: unmodelled-intrinsic: non-identity Destruct::drop_glue method generics on `{timpl.name}`"
  let fTys ← fref.typeArgs.mapM (resolvePoly? T bundle env · true)
  let fConsts ← fref.constArgs.mapM (resolveConstInt? T bundle env)
  let fTrs ← fref.traitRefs.mapM (resolveTraitRef? T bundle env)
  return some (.Impl timpl.id fTys fConsts fTrs)

def destructRefNeedsDrop? (T : Type) [Target T] (bundle : PolyBundle)
    (dRef : ResolvedTraitRef) (fuel : Nat := 32) : Except String Bool :=
  match fuel with
  | 0 =>
    throw "out-of-scope: unmodelled-intrinsic: core::mem::needs_drop fuel exhausted"
  | fuel' + 1 => do
    match dRef with
    | .NoopDestruct => return false
    | .UnknownDestruct =>
      throw "out-of-scope: unmodelled-intrinsic: core::mem::needs_drop on unknown Destruct ref for dyn associated type"
    | .UnsupportedDynAssocBound tid =>
      throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
    | .Dyn _ _ _ _ _ _ _ _ _ => return true
    | .Builtin tid _ _ =>
      throw s!"out-of-scope: unmodelled-intrinsic: core::mem::needs_drop on untracked Destruct ref (trait #{tid})"
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findTraitImpl? bundle implId
      let implEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
      let destructClauses := implTrs.filter fun tr =>
        match tr with
        | .NoopDestruct | .UnknownDestruct => true
        | _ => traitRefDeclId? bundle tr == some timpl.traitId
      -- Check Array/Slice first so zero-length arrays (`[Box<u32>; 0]`) always return `false`.
      if let some selfPolyId := timpl.implTypeArgs[0]? then
        match ← getPolyTy? bundle (unwrapPolyAlias0 bundle selfPolyId) with
        | .Array _ countPoly =>
          let n ← resolveConstInt? T bundle implEnv countPoly
          if n == 0 then return false
          if destructClauses.isEmpty then
            throw s!"out-of-scope: unmodelled-intrinsic: needs_drop array impl `{timpl.name}` missing Destruct clause"
          for c in destructClauses do
            if ← destructRefNeedsDrop? T bundle c fuel' then
              return true
          return false
        | .Slice _ =>
          if destructClauses.isEmpty then
            throw s!"out-of-scope: unmodelled-intrinsic: needs_drop slice impl `{timpl.name}` missing Destruct clause"
          for c in destructClauses do
            if ← destructRefNeedsDrop? T bundle c fuel' then
              return true
          return false
        | .Adt declId _ _ _ =>
          let adt ← findAdt? bundle declId
          -- In `rustc`'s `NeedsDropTypes`, every `ty::Coroutine` unconditionally has `needs_drop == true`,
          -- and a 0-variant enum with a `Destruct` `.Impl` (`impl Drop`) has `needs_drop == true` even
          -- though `build_drop_shim` short-circuits to `Unreachable` without calling `Drop::drop` (`R41D-C1`).
          if adt.isCoroutine || adt.kind == .Enum [] then
            return true
        | _ => pure ()
      match timpl.methods.head? with
      | some (_, methodFun) =>
        match findFun? bundle methodFun.funId with
        | .ok dropFun =>
          if dropFun.specialOp?.isSome then
            return true
          let fTys ← methodFun.typeArgs.mapM (resolvePoly? T bundle implEnv · true)
          let fConsts ← methodFun.constArgs.mapM (resolveConstInt? T bundle implEnv)
          let (fTrs, fTrParents) ← resolveTraitRefsWithParents? T bundle implEnv methodFun.traitRefs
          let fEnv : MonoEnv := {
            tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs, traitArgParents := fTrParents
          }
          let mut subDestructs : List ResolvedTraitRef := []
          for (_, blk) in dropFun.blocks do
            match blk.terminator with
            | .Call callee _ _ _ _ _ | .Drop _ _ callee _ _ _ _ _ =>
              match callee with
              | .Trait trId _ _ _ _ _ =>
                let subRef ← resolveTraitRef? T bundle fEnv trId
                let isSubDestruct := match subRef with
                  | .NoopDestruct | .UnknownDestruct => true
                  | _ =>
                    match traitRefDeclId? bundle subRef with
                    | some stid => stid == timpl.traitId || isDestructTraitDecl bundle stid
                    | none => false
                if isSubDestruct then
                  subDestructs := subDestructs ++ [subRef]
                else
                  return true
              | .Fun fref =>
                match ← resolveDestructFunAsRef? T bundle fEnv fref with
                | some subRef => subDestructs := subDestructs ++ [subRef]
                | none => return true
              | _ => return true
            | .CallIndirect .. | .Intrinsic .. | .StartUnwind .. => return true
            | _ => pure ()
          for subRef in subDestructs do
            if ← destructRefNeedsDrop? T bundle subRef fuel' then
              return true
          return false
        | .error _ =>
          -- Bodyless Tuple drop glue in Charon (`translate_drops.rs`): verify every field's `Destruct` clause.
          if let some selfPolyId := timpl.implTypeArgs[0]? then
            if let .ok (.Adt declId _ _ _) := getPolyTy? bundle selfPolyId then
              if let .ok adt := findAdt? bundle declId then
                let isParamTuple := match adt.kind with
                  | .Struct fs => fs.length == adt.numTypeVars
                  | _ => false
                if adt.isTuple && isParamTuple && adt.numTypeVars == timpl.numTypeVars && destructClauses.length == timpl.numTypeVars then
                  for c in destructClauses do
                    if ← destructRefNeedsDrop? T bundle c fuel' then
                      return true
                  return false
          throw s!"out-of-scope: unmodelled-intrinsic: needs_drop missing drop_glue body for `{timpl.name}`"
      | none =>
        throw s!"out-of-scope: unmodelled-intrinsic: needs_drop Destruct impl `{timpl.name}` has no drop_glue method"
termination_by structural fuel

def dropCalleeNeedsDrop? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) (resolvedCallee : ResolvedCallee) : Except String Bool := do
  match resolvedCallee with
  | .noopDestruct => return false
  | _ =>
    match callee with
    | .Trait trId _ _ _ _ _ =>
      let dRef ← resolveTraitRef? T bundle env trId
      match destructRefNeedsDrop? T bundle dRef with
      | .ok b => return b
      | .error _ => return true
    | .Fun fref =>
      match resolveDestructFunAsRef? T bundle env fref with
      | .ok (some dRef) =>
        match destructRefNeedsDrop? T bundle dRef with
        | .ok b => return b
        | .error _ => return true
      | .ok none => return true
      | .error _ => return true
    | _ => return true

def findTraitDecl? (bundle : PolyBundle) (id : Nat) : Except String PolyTraitDecl :=
  match bundle.traits.find? (·.id == id) with
  | some td => return td
  | none => throw s!"missing PolyTraitDecl {id}"

def findVTableDecl? (bundle : PolyBundle) (id : Nat) : Except String PolyVTableDecl :=
  match bundle.vtables.find? (·.id == id) with
  | some vt => return vt
  | none => throw s!"missing PolyVTableDecl {id}"

/-- Resolve a supertrait vtable slot path along an explicit `ParentClause` clause-index chain
    `cids` (`R18-H1`), matching each hop's `impIdx == cid` exactly. -/
def resolveSuperTraitSlotPathByCids? (bundle : PolyBundle) (srcTraitId : Nat)
    (cids : List Nat) (dstTraitId : Nat) : Option (List (Nat × Nat)) := Id.run do
  let mut curTid := srcTraitId
  let mut out : List (Nat × Nat) := []
  for cid in cids do
    let some ctd := bundle.traits.find? (·.id == curTid) | return none
    match ctd.superTraitSlots.find? (fun (_, impIdx, _) => impIdx == cid) with
    | some (slotIdx, _, nextTid) =>
      out := out ++ [(slotIdx, nextTid)]
      curTid := nextTid
    | none => return none
  if curTid == dstTraitId then some out else none

/-- Fallback BFS supertrait slot path lookup when no explicit `ParentClause` path is known:
    fails closed (`none`) if multiple distinct slot paths connect `srcTraitId` to `dstTraitId` (`R18-H1`). -/
def findSuperTraitSlotPath? (bundle : PolyBundle) (srcTraitId dstTraitId : Nat) :
    Option (List (Nat × Nat)) := Id.run do
  if srcTraitId == dstTraitId then
    return some []
  let mut queue : List (Nat × List (Nat × Nat) × List Nat) := [(srcTraitId, [], [srcTraitId])]
  let mut found : List (List (Nat × Nat)) := []
  let maxExpansions := max 64 (bundle.traits.size * 8)
  for _ in [0:maxExpansions] do
    let (curTid, path, seen) :: rest := queue | break
    queue := rest
    if let some ctd := bundle.traits.find? (·.id == curTid) then
      for (slotIdx, _, nextTid) in ctd.superTraitSlots do
        let nextPath := path ++ [(slotIdx, nextTid)]
        if nextTid == dstTraitId then
          if !found.contains nextPath then
            found := nextPath :: found
            if found.length >= 2 then return none
        else if !seen.contains nextTid then
          queue := queue ++ [(nextTid, nextPath, nextTid :: seen)]
  match found with
  | [only] => some only
  | _ => none

private def upcastLayoutStrategy? (targetTn : TraitName) : LayoutStrategy → Option LayoutStrategy
  | .TraitObject _ => some (.TraitObject targetTn)
  | .Tuple head tail => (upcastLayoutStrategy? targetTn tail).map (.Tuple head)
  | _ => none

private def upcastPtrType? (targetTn : TraitName) : PtrType → Option PtrType
  | .Ref mutbl pi =>
    (upcastLayoutStrategy? targetTn pi.layout).map fun l => .Ref mutbl { pi with layout := l }
  | .Box pi =>
    (upcastLayoutStrategy? targetTn pi.layout).map fun l => .Box { pi with layout := l }
  | .Raw (.VTablePointer _) => some (.Raw (.VTablePointer targetTn))
  | _ => none

mutual
  private def findMonoDynLeafPathsInFields (expectedMk : PointerMetaKind) (idx : Nat) :
      List (Offset × Ty) → List (List Nat × Ty)
    | [] => []
    | (_, fty) :: rest =>
      let tail := findMonoDynLeafPathsInFields expectedMk (idx + 1) rest
      match findMonoDynLeafPath? expectedMk fty with
      | some (subPath, leafTy) => (idx :: subPath, leafTy) :: tail
      | none => tail

  /-- Locate a unique leaf wide pointer carrying `expectedMk` inside `ty` (directly or nested inside
      sized `Ty.Tuple` smart-pointer wrappers like `Pin<&mut T>`, `Pin<Box<T>>`, `Rc<T>`, `Arc<T>`,
      or custom `DispatchFromDyn` structs, `R11-M3`). -/
  def findMonoDynLeafPath? (expectedMk : PointerMetaKind) (ty : Ty) :
      Option (List Nat × Ty) :=
    match ty with
    | .Ptr pt =>
      if pt.metaKind == expectedMk then some ([], ty) else none
    | .PatternedPrim (.Ptr pt) _ =>
      if pt.metaKind == expectedMk then some ([], ty) else none
    | .Tuple fields _ none =>
      match findMonoDynLeafPathsInFields expectedMk 0 fields with
      | [only] => some only
      | _ => none
    | _ => none
end

def upcastLeafDynTy? (targetTn : TraitName) : Ty → Option Ty
  | .Ptr pt => (upcastPtrType? targetTn pt).map Ty.Ptr
  | .PatternedPrim (.Ptr pt) pat =>
    (upcastPtrType? targetTn pt).map fun upt => .PatternedPrim (.Ptr upt) pat
  | _ => none

def rebuildMonoSmartPtrExpr (curPlace : PlaceExpr) (curTy : Ty)
    (path : List Nat) (upcastLeaf : ValueExpr) (upcastLeafTy : Ty) :
    Except String (ValueExpr × Ty) := do
  match path with
  | [] => return (upcastLeaf, upcastLeafTy)
  | fIdx :: rest =>
    match curTy with
    | .Tuple fields head none =>
      let mut exprs : List ValueExpr := []
      let mut newFields : List (Offset × Ty) := []
      let mut found := false
      for ((off, fty), i) in fields.zipIdx do
        if i == fIdx then
          found := true
          let (subExpr, subTy) ← rebuildMonoSmartPtrExpr (.Field curPlace (Int.ofNat i)) fty rest upcastLeaf upcastLeafTy
          exprs := exprs ++ [subExpr]
          newFields := newFields ++ [(off, subTy)]
        else
          exprs := exprs ++ [.Load (.Field curPlace (Int.ofNat i))]
          newFields := newFields ++ [(off, fty)]
      if !found then
        throw s!"dyn supertrait smart-pointer field index {fIdx} out of bounds"
      let newTupleTy : Ty := .Tuple newFields head none
      return (.Tuple exprs newTupleTy, newTupleTy)
    | other =>
      throw s!"dyn supertrait smart-pointer expected sized Tuple, got {repr other}"

def internDynDispatchTrampoline? (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (dynAssocs : List (Nat × Nat × List Nat × Option ResolvedTy))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo) := [])
    (dynSuperPath : List Nat := [])
    (dynAssocArgKeys : List (Option DynTraitArgKey) := [])
    (dynAssocValKeys : List NominalTyKey := [])
    (dynNonSelfArgKey? : Option DynTraitArgKey := none)
    (st : MonoState) : Except String (FnName × Option PtrType × MonoState) := do
  let td ← findTraitDecl? bundle tid
  let (vtableTraitId, slotIdx, superSlotPath) ←
    if td.langItem == some "Destruct" && methodId == 0 then
      let some dyn0 := dynTys[0]?
        | throw s!"dyn dispatch on `{td.name}` missing dyn self type"
      match dyn0.pointee.layout with
      | .TraitObject tn =>
        let some vtd := bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn)
          | throw s!"dyn Destruct dispatch missing TraitDecl for {repr tn}"
        let some dSlot := vtd.dropSlot?
          | throw s!"TraitDecl `{vtd.name}` (#{vtd.id}) missing dropSlot? for dyn Destruct"
        match vtd.vtableMethodSlots with
        | some slots =>
          if !slots.contains dSlot then
            throw s!"TraitDecl `{vtd.name}` (#{vtd.id}) vtableMethodSlots missing drop slot {dSlot} for dyn Destruct"
        | none =>
          if !(List.range vtd.methods.length).contains dSlot then
            throw s!"TraitDecl `{vtd.name}` (#{vtd.id}) missing vtable layout for dyn Destruct slot {dSlot}"
        pure (vtd.id, dSlot, ([] : List (Nat × Nat)))
      | other =>
        throw s!"dyn Destruct dispatch expected TraitObject pointee layout, got {repr other}"
    else
      let some (_, slotIdx) := td.vtableMethodMap.find? (fun p => p.1 == methodId)
        | throw s!"TraitDecl `{td.name}` (#{tid}) missing vtable slot for method {methodId}"
      match dynTys[0]? with
      | some dyn0 =>
        match dyn0.pointee.layout with
        | .TraitObject tn =>
          if tn == ⟨mkName tid⟩ && dynSuperPath.isEmpty then
            pure (tid, slotIdx, [])
          else
            let some vtd := bundle.traits.find? (fun t => (⟨mkName t.id⟩ : TraitName) == tn)
              | throw s!"dyn dispatch on `{td.name}` missing TraitDecl for {repr tn}"
            let spathOpt :=
              if !dynSuperPath.isEmpty then
                resolveSuperTraitSlotPathByCids? bundle vtd.id dynSuperPath tid
              else
                findSuperTraitSlotPath? bundle vtd.id tid
            let some spath := spathOpt
              | throw s!"dyn dispatch receiver on `{td.name}` method {methodId} has wrong or ambiguous supertrait path {repr dynSuperPath} from {repr dyn0.pointee.layout}"
            pure (vtd.id, slotIdx, spath)
        | _ => pure (tid, slotIdx, [])
      | none => pure (tid, slotIdx, [])
  let some (some msig) := td.methodSigs[methodId]?
    | throw s!"TraitDecl `{td.name}` (#{tid}) missing signature for method {methodId}"
  let dynSelfTys ←
    if dynTys.isEmpty then
      let tn : TraitName := ⟨mkName tid⟩
      pure [{
        ty := .TraitObject tn
        pointee := {
          layout := .TraitObject tn
          inhabited := true
          unsafe_cells := .TraitObject
          freeze := td.impliedFreeze
          unpin := td.impliedUnpin
        }
      }]
    else
      pure dynTys
  let dynSelfTr : ResolvedTraitRef :=
    .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath
      dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey?
  let dynEnv : MonoEnv := {
    tyArgs := dynSelfTys ++ mCallTys
    constArgs := dynConsts ++ mCallConsts
    traitArgs := mCallTrs
    selfTraitRef? := some dynSelfTr
  }
  let argTys ← msig.inputs.mapM (resolvePolyTy? T bundle dynEnv)
  let retTy ← resolvePolyTy? T bundle dynEnv msig.output
  let some rawRecvTy := argTys[0]?
    | throw s!"dyn dispatch on `{td.name}` method {methodId} has no receiver argument"
  let expectedMk := PointerMetaKind.VTablePointer ⟨mkName vtableTraitId⟩
  let (byValRawRecvTy?, effArgTys, recvTy, leafPath, leafTy) ←
    match rawRecvTy with
    | .TraitObject _ =>
      -- By-value unsized `self: Self` dyn methods (e.g. `FnOnce::call_once` via `Box<dyn FnOnce>`)
      -- use `*mut dyn Trait` as the vtable shim ABI receiver; caller passes `&raw mut *self`.
      let rawPt : PtrType := .Raw expectedMk
      let ptrRecvTy : Ty := .Ptr rawPt
      pure (some rawPt, ptrRecvTy :: argTys.drop 1, ptrRecvTy, ([] : List Nat), ptrRecvTy)
    | _ =>
      let some (lp, lt) := findMonoDynLeafPath? expectedMk rawRecvTy
        | throw s!"dyn dispatch receiver on `{td.name}` method {methodId} does not contain a unique wide pointer with metadata {repr expectedMk}: {repr rawRecvTy}"
      pure (none, argTys, rawRecvTy, lp, lt)
  let cacheKey := (vtableTraitId, tid, slotIdx, superSlotPath, effArgTys, retTy)
  match st.dynTrampolines.find? (fun p => p.1 == cacheKey) with
  | some (_, nm) => return (nm, byValRawRecvTy?, st)
  | none =>
    let fnName : FnName := ⟨mkName st.nextFnId⟩
    let mut localsMap : SpecMap LocalName Ty := SpecMap.empty
    localsMap := (localsMap.insert ⟨mkName 0⟩ retTy).2
    let mut argLocs : List LocalName := []
    for (aty, idx) in effArgTys.zipIdx do
      let loc : LocalName := ⟨mkName (idx + 1)⟩
      localsMap := (localsMap.insert loc aty).2
      argLocs := argLocs ++ [loc]
    let leafPlace : PlaceExpr :=
      leafPath.foldl (fun acc idx => PlaceExpr.Field acc (Int.ofNat idx)) (PlaceExpr.Local ⟨mkName 1⟩)
    let leafLoad : ValueExpr := .Load leafPlace
    let leafPtrVal : ValueExpr := match leafTy with
      | .Ptr _ => leafLoad
      | .PatternedPrim (.Ptr pt) _ => .UnOp (.Cast (.Transmute (.Ptr (.Raw pt.metaKind)))) leafLoad
      | _ => leafLoad
    let recvMeta := ValueExpr.UnOp .GetMetadata leafPtrVal
    let mut blocksMap : SpecMap BbName BasicBlock := SpecMap.empty
    let mut curVtExpr := recvMeta
    let mut vtTempLocs : List LocalName := []
    for ((stepSlot, nextTraitId), i) in superSlotPath.zipIdx do
      let vtLoc : LocalName := ⟨mkName (effArgTys.length + 1 + i)⟩
      let vtLocTy : Ty := .Ptr (.VTablePtr ⟨mkName nextTraitId⟩)
      localsMap := (localsMap.insert vtLoc vtLocTy).2
      vtTempLocs := vtTempLocs ++ [vtLoc]
      let stepStmts : List Statement :=
        (if i == 0 then argLocs.map fun l => .Validate (.Local l) true else []) ++
        [.StorageLive vtLoc]
      let stepBb : BasicBlock := {
        statements := stepStmts
        terminator := .Call (.UnOp (.VTableMethodLookup ⟨mkName stepSlot⟩) curVtExpr) .Rust []
          (.Local vtLoc) (some ⟨mkName (i + 1)⟩) none
        kind := .Regular
      }
      blocksMap := (blocksMap.insert ⟨mkName i⟩ stepBb).2
      curVtExpr := .Load (.Local vtLoc)
    let callArgs ←
      if superSlotPath.isEmpty then
        pure (argLocs.map fun l => ArgumentExpr.ByValue (.Load (.Local l)))
      else
        let some upcastLeafTy := upcastLeafDynTy? ⟨mkName tid⟩ leafTy
          | throw s!"dyn supertrait dispatch on `{td.name}` method {methodId}: cannot upcast receiver leaf {repr leafTy}"
        let upcastLeafExpr : ValueExpr ← match upcastLeafTy with
          | .Ptr upt =>
            pure (.BinOp (.ConstructWidePointer upt) (.UnOp .GetThinPointer leafPtrVal) curVtExpr)
          | .PatternedPrim (.Ptr upt) _ =>
            pure (.UnOp (.Cast (.Transmute upcastLeafTy))
              (.BinOp (.ConstructWidePointer (.Raw upt.metaKind)) (.UnOp .GetThinPointer leafPtrVal) curVtExpr))
          | _ =>
            throw s!"dyn supertrait dispatch on `{td.name}` method {methodId}: unexpected upcast leaf {repr upcastLeafTy}"
        let (upcastRecvExpr, _) ←
          rebuildMonoSmartPtrExpr (.Local ⟨mkName 1⟩) recvTy leafPath upcastLeafExpr upcastLeafTy
        pure (ArgumentExpr.ByValue upcastRecvExpr ::
          (argLocs.drop 1).map fun l => ArgumentExpr.ByValue (.Load (.Local l)))
    let callBbIdx := superSlotPath.length
    let retBbIdx := callBbIdx + 1
    let fnPtrExpr := ValueExpr.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩) curVtExpr
    let callBb : BasicBlock := {
      statements := if superSlotPath.isEmpty then argLocs.map fun l => .Validate (.Local l) true else []
      terminator := .Call fnPtrExpr msig.abi callArgs (.Local ⟨mkName 0⟩) (some ⟨mkName retBbIdx⟩) none
      kind := .Regular
    }
    let retBb : BasicBlock := {
      statements := vtTempLocs.map fun l => .StorageDead l
      terminator := .Return
      kind := .Regular
    }
    blocksMap := ((blocksMap.insert ⟨mkName callBbIdx⟩ callBb).2.insert ⟨mkName retBbIdx⟩ retBb).2
    let fn : Function := {
      locals := localsMap
      args := argLocs
      ret := ⟨mkName 0⟩
      calling_convention := msig.abi
      blocks := blocksMap
      start := ⟨mkName 0⟩
      implicit_writes := false
    }
    return (fnName, byValRawRecvTy?, { st with
      functions := (st.functions.insert fnName fn).2
      nextFnId := st.nextFnId + 1
      dynTrampolines := (cacheKey, fnName) :: st.dynTrampolines
    })

def internBuiltinCopyClone? (isCloneFrom : Bool) (rSelf : ResolvedTy) (st : MonoState) :
    FnName × MonoState :=
  let cacheKey := (isCloneFrom, rSelf)
  match st.builtinCopyClones.find? (fun p => p.1.1 == isCloneFrom && p.1.2.beqExact rSelf) with
  | some (_, nm) => (nm, st)
  | none =>
    let fnName : FnName := ⟨mkName st.nextFnId⟩
    let loc0 : LocalName := ⟨mkName 0⟩
    let loc1 : LocalName := ⟨mkName 1⟩
    let loc2 : LocalName := ⟨mkName 2⟩
    let bb0 : BbName := ⟨mkName 0⟩
    let refImmTy : Ty := .Ptr (.Ref .Immutable rSelf.pointee)
    let fn : Function :=
      if isCloneFrom then
        -- Mirror `core/src/clone.rs:249` (`*self = source.clone()`): stage `*source` into a
        -- temporary and run `.Validate (.Local loc3) false` BEFORE storing `*self` so inner
        -- references inside tuples, closures, and nested arrays are reborrowed first (`R32-H1`).
        let loc3 : LocalName := ⟨mkName 3⟩
        let refMutTy : Ty := .Ptr (.Ref .Mutable rSelf.pointee)
        let localsMap := ((((SpecMap.empty.insert loc0 unitTy).2.insert loc1 refMutTy).2.insert loc2 refImmTy).2.insert loc3 rSelf.ty).2
        let b0 : BasicBlock := {
          statements := [
            .Validate (.Local loc1) true,
            .Validate (.Local loc2) true,
            .StorageLive loc3,
            .Assign (.Local loc3) (.Load (.Deref (.Load (.Local loc2)) rSelf.ty)),
            .Validate (.Local loc3) false,
            .Assign (.Deref (.Load (.Local loc1)) rSelf.ty) (.Load (.Local loc3)),
            .StorageDead loc3,
            .Assign (.Local loc0) (.Tuple [] unitTy)
          ]
          terminator := .Return
          kind := .Regular
        }
        { locals := localsMap, args := [loc1, loc2], ret := loc0,
          calling_convention := .Rust, blocks := (SpecMap.empty.insert bb0 b0).2,
          start := bb0, implicit_writes := true }
      else
        let localsMap := ((SpecMap.empty.insert loc0 rSelf.ty).2.insert loc1 refImmTy).2
        let b0 : BasicBlock := {
          statements := [
            .Validate (.Local loc1) true,
            .Assign (.Local loc0) (.Load (.Deref (.Load (.Local loc1)) rSelf.ty)),
            .Validate (.Local loc0) false
          ]
          terminator := .Return
          kind := .Regular
        }
        { locals := localsMap, args := [loc1], ret := loc0,
          calling_convention := .Rust, blocks := (SpecMap.empty.insert bb0 b0).2,
          start := bb0, implicit_writes := true }
    (fnName, { st with
      functions := (st.functions.insert fnName fn).2
      nextFnId := st.nextFnId + 1
      builtinCopyClones := (cacheKey, fnName) :: st.builtinCopyClones
    })

def internStaticGlobalGetter? (gid : Nat) (ty : Ty) (st : MonoState) :
    FnName × MonoState :=
  let cacheKey := (gid, ty)
  match st.staticGlobalGetters.find? (fun p => p.1 == cacheKey) with
  | some (_, nm) => (nm, st)
  | none =>
    let fnName : FnName := ⟨mkName st.nextFnId⟩
    let localsMap : SpecMap LocalName Ty := (SpecMap.empty.insert ⟨mkName 0⟩ ty).2
    let ptrTy : PtrType := .Raw ty.metaKind
    let ptrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := ⟨mkName gid⟩, offset := Size.ZERO }) (.Ptr ptrTy)
    let bb0 : BasicBlock := {
      statements := [.Assign (.Local ⟨mkName 0⟩) (.Load (.Deref ptrExpr ty))]
      terminator := .Return
      kind := .Regular
    }
    let blocksMap := (SpecMap.empty.insert ⟨mkName 0⟩ bb0).2
    let fn : Function := {
      locals := localsMap
      args := []
      ret := ⟨mkName 0⟩
      calling_convention := .Rust
      blocks := blocksMap
      start := ⟨mkName 0⟩
      implicit_writes := true
    }
    let st1 := markGlobalUsed st gid
    (fnName, { st1 with
      functions := (st1.functions.insert fnName fn).2
      nextFnId := st1.nextFnId + 1
      staticGlobalGetters := (cacheKey, fnName) :: st1.staticGlobalGetters
    })

/-! ## Topological Static & Const Initializer Dependency Analysis (`R7-H7`, `R8-H2`, `R8-H3`, `R8-H4`) -/

private def monoPlaceRootLocal? : PolyPlaceExpr → Option Nat
  | .Local id => some id
  | .Field base _ | .Index base _ | .Downcast base _ _ => monoPlaceRootLocal? base
  | .Deref _ _ | .Global _ _ _ => none

private def derefOperandLocal? : PolyValueExpr → Option Nat
  | .Load (.Local id) => some id
  | .UnOp (.Cast _) inner => derefOperandLocal? inner
  | _ => none

/-- If `p` is a 1-deref projection of a pointer local `(*ptrLoc).field...`, return `some ptrLoc`. -/
private def monoPlaceDerefRootLocal? : PolyPlaceExpr → Option Nat
  | .Deref v _ => derefOperandLocal? v
  | .Field base _ | .Index base _ | .Downcast base _ _ => monoPlaceDerefRootLocal? base
  | .Local _ | .Global _ _ _ => none

mutual
  private def polyPlaceMentionsAny (tainted : Std.HashSet Nat) : PolyPlaceExpr → Bool
    | .Local id => tainted.contains id
    | .Global _ _ _ => false
    | .Deref v _ => polyValueMentionsAny tainted v
    | .Field b _ | .Downcast b _ _ => polyPlaceMentionsAny tainted b
    | .Index b i => polyPlaceMentionsAny tainted b || polyValueMentionsAny tainted i

  private def polyValueListMentionsAny (tainted : Std.HashSet Nat) : List PolyValueExpr → Bool
    | [] => false
    | v :: rest => polyValueMentionsAny tainted v || polyValueListMentionsAny tainted rest

  private def polyValueMentionsAny (tainted : Std.HashSet Nat) : PolyValueExpr → Bool
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => false
    | .Tuple es _ => polyValueListMentionsAny tainted es
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v => polyValueMentionsAny tainted v
    | .GetDiscriminant p _ | .Load p | .AddrOf p _ => polyPlaceMentionsAny tainted p
    | .BinOp _ l r => polyValueMentionsAny tainted l || polyValueMentionsAny tainted r
end

private def polyArgMentionsAny (tainted : Std.HashSet Nat) : PolyArgumentExpr → Bool
  | .ByValue v => polyValueMentionsAny tainted v
  | .InPlace p => polyPlaceMentionsAny tainted p

private def listUnionNat (a b : List Nat) : List Nat :=
  b.foldl (fun acc x => if acc.contains x then acc else x :: acc) a

private def sortNatsAsc (xs : List Nat) : List Nat :=
  xs.foldl (fun acc x =>
    let rec ins : List Nat → List Nat
      | [] => [x]
      | y :: ys => if x < y then x :: y :: ys else if x == y then y :: ys else y :: ins ys
    ins acc) []

mutual
  private def polyPlaceLocalIds : PolyPlaceExpr → List Nat
    | .Local id => [id]
    | .Global _ _ _ => []
    | .Deref v _ => polyValueLocalIds v
    | .Field b _ | .Downcast b _ _ => polyPlaceLocalIds b
    | .Index b i => listUnionNat (polyPlaceLocalIds b) (polyValueLocalIds i)

  private def polyValueListLocalIds : List PolyValueExpr → List Nat
    | [] => []
    | v :: rest => listUnionNat (polyValueLocalIds v) (polyValueListLocalIds rest)

  private def polyValueLocalIds : PolyValueExpr → List Nat
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => []
    | .Tuple es _ => polyValueListLocalIds es
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v => polyValueLocalIds v
    | .GetDiscriminant p _ | .Load p | .AddrOf p _ => polyPlaceLocalIds p
    | .BinOp _ l r => listUnionNat (polyValueLocalIds l) (polyValueLocalIds r)
end

private def polyArgLocalIds : PolyArgumentExpr → List Nat
  | .ByValue v => polyValueLocalIds v
  | .InPlace p => polyPlaceLocalIds p

/-- Pure intra-procedural local out-pointer target map for `noRetagLocals` propagation (`R41D`, `C3-M1`):
    maps each pointer local `ptrLoc` (`_tmp = &mut s`, reborrow `&mut *ptrLoc`, or copy/cast) to
    candidate stack locals `s` whose contents may be written through `*ptrLoc`. -/
private def computeLocalOutPtrTargets (pfun : PolyFunction) : Std.HashMap Nat (List Nat) := Id.run do
  let mut targets : Std.HashMap Nat (List Nat) := {}
  let addTargets (m : Std.HashMap Nat (List Nat)) (dst : Nat) (ts : List Nat) :
      Std.HashMap Nat (List Nat) :=
    if ts.isEmpty then m else m.insert dst (listUnionNat (m.getD dst []) ts)
  let rec rhsTargets (m : Std.HashMap Nat (List Nat)) : PolyValueExpr → List Nat
    | .AddrOf p _ =>
      match monoPlaceRootLocal? p with
      | some rootLoc => [rootLoc]
      | none =>
        match monoPlaceDerefRootLocal? p with
        | some basePtr => m.getD basePtr []
        | none => []
    | .Load (.Local src) => m.getD src []
    | .UnOp _ inner => rhsTargets m inner
    | _ => []
  let maxIter := pfun.locals.length + 4
  for _ in [0:maxIter] do
    let prevSum := targets.fold (fun acc _ ts => acc + ts.length) 0
    for (_, blk) in pfun.blocks do
      for s in blk.statements do
        if let .Assign (.Local dst) src := s then
          targets := addTargets targets dst (rhsTargets targets src)
    let curSum := targets.fold (fun acc _ ts => acc + ts.length) 0
    if curSum == prevSum then break
  return targets

/-- Monotone points-to summary for a local pointer variable inside `analyzeStaticDepGraph?`:
    `locs` = stack locals in the current function, `params` = parameter indices `0 .. args.length - 1`
    whose pointees `*param_k` are aliased, `unknown = true` if the pointer may alias anything else
    (globals, heap, call return values, aggregate-escaped pointers), in which case writes fail closed. -/
private structure LocalPtsSet where
  locs : List Nat := []
  params : List Nat := []
  unknown : Bool := false
  deriving BEq, Inhabited

private def LocalPtsSet.union (a b : LocalPtsSet) : LocalPtsSet :=
  { locs := sortNatsAsc (listUnionNat a.locs b.locs)
    params := sortNatsAsc (listUnionNat a.params b.params)
    unknown := a.unknown || b.unknown }

private def evalValuePts (pts : Std.HashMap Nat LocalPtsSet) : PolyValueExpr → LocalPtsSet
  | .AddrOf p _ =>
    match monoPlaceRootLocal? p with
    | some dloc => { locs := [dloc] }
    | none =>
      match monoPlaceDerefRootLocal? p with
      | some basePtr => pts.getD basePtr { unknown := true }
      | none => { unknown := true }
  | .Load (.Local src) => pts.getD src { unknown := true }
  | .UnOp (.Cast _) inner => evalValuePts pts inner
  | _ => { unknown := true }

private def evalArgPts (pts : Std.HashMap Nat LocalPtsSet) : PolyArgumentExpr → LocalPtsSet
  | .ByValue v => evalValuePts pts v
  | .InPlace p => evalValuePts pts (.Load p)

mutual
  private def collectPlaceEscapedAddrLocs : PolyPlaceExpr → List Nat
    | .Local _ | .Global _ _ _ => []
    | .Deref v _ => collectNestedEscapedAddrLocs v
    | .Field b _ | .Downcast b _ _ => collectPlaceEscapedAddrLocs b
    | .Index b i => listUnionNat (collectPlaceEscapedAddrLocs b) (collectNestedEscapedAddrLocs i)

  private def collectValueListEscapedAddrLocs : List PolyValueExpr → List Nat
    | [] => []
    | v :: rest => listUnionNat (collectNestedEscapedAddrLocs v) (collectValueListEscapedAddrLocs rest)

  /-- Collect stack locals whose `&loc` appears nested inside aggregates / binary ops rather than as
      a top-level scalar pointer value, poisoning them as `.unknown` for out-pointer tracking. -/
  private def collectNestedEscapedAddrLocs : PolyValueExpr → List Nat
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => []
    | .AddrOf p _ =>
      let sub := collectPlaceEscapedAddrLocs p
      match monoPlaceRootLocal? p with
      | some dloc => listUnionNat [dloc] sub
      | none => sub
    | .Tuple es _ => collectValueListEscapedAddrLocs es
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v => collectNestedEscapedAddrLocs v
    | .GetDiscriminant p _ | .Load p => collectPlaceEscapedAddrLocs p
    | .BinOp _ l r => listUnionNat (collectNestedEscapedAddrLocs l) (collectNestedEscapedAddrLocs r)
end

private def collectTopValueEscapedAddrLocs : PolyValueExpr → List Nat
  | .AddrOf p _ => collectPlaceEscapedAddrLocs p
  | .UnOp (.Cast _) inner => collectTopValueEscapedAddrLocs inner
  | other => collectNestedEscapedAddrLocs other

private def computeFnLocalPts (pf : PolyFunction) : Std.HashMap Nat LocalPtsSet := Id.run do
  let mut pts : Std.HashMap Nat LocalPtsSet := {}
  for (argLoc, idx) in pf.args.zipIdx do
    pts := pts.insert argLoc { params := [idx] }
  let poisonLoc (m : Std.HashMap Nat LocalPtsSet) (l : Nat) : Std.HashMap Nat LocalPtsSet :=
    m.insert l ((m.getD l {}).union { unknown := true })
  let mut addrTaken : List Nat := []
  for (_, blk) in pf.blocks do
    for st in blk.statements do
      match st with
      | .Assign _ src =>
        for el in collectTopValueEscapedAddrLocs src do
          pts := poisonLoc pts el
        if let .AddrOf p _ := src then
          if let some dloc := monoPlaceRootLocal? p then
            addrTaken := listUnionNat addrTaken [dloc]
      | _ => pure ()
    match blk.terminator with
    | .Call _ _ args _ _ _ | .CallIndirect _ _ args _ _ _ =>
      for a in args do
        match a with
        | .ByValue v =>
          for el in collectTopValueEscapedAddrLocs v do
            pts := poisonLoc pts el
          if let .AddrOf p _ := v then
            if let some dloc := monoPlaceRootLocal? p then
              addrTaken := listUnionNat addrTaken [dloc]
        | .InPlace p =>
          for el in collectPlaceEscapedAddrLocs p do
            pts := poisonLoc pts el
          if let some dloc := monoPlaceRootLocal? p then
            addrTaken := listUnionNat addrTaken [dloc]
    | .Intrinsic _ args _ _ =>
      for v in args do
        for el in collectNestedEscapedAddrLocs v do
          pts := poisonLoc pts el
    | .Switch v _ _ | .StartUnwind v _ =>
      for el in collectNestedEscapedAddrLocs v do
        pts := poisonLoc pts el
    | _ => pure ()
  let maxIter := 2 * (pf.locals.length + pf.args.length) + 6
  let mut conv := false
  for _ in [0:maxIter] do
    let prev := pts
    for (_, blk) in pf.blocks do
      for st in blk.statements do
        match st with
        | .Assign dest src =>
          match dest with
          | .Local l =>
            let sp := evalValuePts pts src
            pts := pts.insert l ((pts.getD l {}).union sp)
          | _ =>
            match monoPlaceRootLocal? dest with
            | some l => pts := poisonLoc pts l
            | none =>
              match monoPlaceDerefRootLocal? dest with
              | some ptrLoc =>
                let p := pts.getD ptrLoc { unknown := true }
                if p.unknown then
                  for al in addrTaken do pts := poisonLoc pts al
                else
                  for tl in p.locs do pts := poisonLoc pts tl
              | none =>
                for al in addrTaken do pts := poisonLoc pts al
        | _ => pure ()
      match blk.terminator with
      | .Call _ _ args ret _ _ | .CallIndirect _ _ args ret _ _ =>
        match monoPlaceRootLocal? ret with
        | some rloc => pts := poisonLoc pts rloc
        | none =>
          for al in addrTaken do pts := poisonLoc pts al
        for a in args do
          let ap := evalArgPts pts a
          for tl in ap.locs do pts := poisonLoc pts tl
      | .Intrinsic _ _ ret _ =>
        match monoPlaceRootLocal? ret with
        | some rloc => pts := poisonLoc pts rloc
        | none =>
          for al in addrTaken do pts := poisonLoc pts al
      | .Drop place _ _ _ _ _ packedSub? _ =>
        if let some l := monoPlaceRootLocal? place then pts := poisonLoc pts l
        if let some (subBase, _, _) := packedSub? then
          if let some l := monoPlaceRootLocal? subBase then pts := poisonLoc pts l
      | _ => pure ()
    let same :=
      pts.size == prev.size &&
      pts.fold (fun ok k v => ok && prev.get? k == some v) true
    if same then
      conv := true
      break
  if !conv then return {}
  return pts

/-- 2-level interprocedural parameter summary (`R8-H2`, `C3-M1`):
    - `d1`: function may directly dereference arg (1 hop, reading `*arg`).
    - `dDeep`: function may dereference a value loaded through `arg` (≥2 hops, e.g. `arg.next.val`).
    - `retDir`: `arg` (or an address-only projection of `arg`) may flow directly to return local.
    - `retLoad`: a value loaded through ≥1 deref of `arg` may flow to return local.
    - `outDir`: parameter indices `k` into whose `*arg_k` this `arg` may be stored without deref.
    - `outLoad`: parameter indices `k` into whose `*arg_k` a value loaded through `arg` may be stored. -/
private structure ArgDerefSummary where
  d1 : Bool := false
  dDeep : Bool := false
  retDir : Bool := false
  retLoad : Bool := false
  outDir : List Nat := []
  outLoad : List Nat := []
  deriving BEq, Inhabited

/-- Result of evaluating a place/value under taint sets `(t0, t1, tInd)` (`C3-M1`):
    - `has0`: carries `arg` directly (depth 1).
    - `has1`: carries a value loaded by dereferencing `arg` (≥1 deref).
    - `hasInd`: carries the address of a stack local that holds `arg` (`&r`, depth 2). -/
private structure TaintEval2 where
  has0 : Bool := false
  has1 : Bool := false
  hasInd : Bool := false
  d1 : Bool := false
  dDeep : Bool := false

private def TaintEval2.or (a b : TaintEval2) : TaintEval2 :=
  { has0 := a.has0 || b.has0
    has1 := a.has1 || b.has1
    hasInd := a.hasInd || b.hasInd
    d1 := a.d1 || b.d1
    dDeep := a.dDeep || b.dDeep }

mutual
  private def evalPlaceTaint2 (pts : Std.HashMap Nat LocalPtsSet)
      (t0 t1 tInd pOut0 pOut1 : Std.HashSet Nat) : PolyPlaceExpr → TaintEval2
    | .Local id => { has0 := t0.contains id, has1 := t1.contains id, hasInd := tInd.contains id }
    | .Global _ _ _ => {}
    | .Deref v _ =>
      let vr := evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 v
      let (extra0, extra1) : Bool × Bool :=
        match derefOperandLocal? v with
        | some ptrLoc =>
          let ps := pts.getD ptrLoc { unknown := true }
          (ps.locs.any t0.contains || ps.params.any pOut0.contains,
           ps.locs.any t1.contains || ps.params.any pOut1.contains)
        | none => (false, false)
      { has0 := vr.hasInd || extra0
        has1 := vr.has0 || vr.has1 || extra1
        hasInd := false
        d1 := vr.d1 || vr.has0
        dDeep := vr.dDeep || vr.has1 }
    | .Field b _ | .Downcast b _ _ => evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 b
    | .Index b i =>
      let br := evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 b
      let ir := evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 i
      { has0 := br.has0, has1 := br.has1, hasInd := br.hasInd,
        d1 := br.d1 || ir.d1, dDeep := br.dDeep || ir.dDeep }

  /-- Evaluate `target` in `AddrOf target _`:
      - If `target` is a direct stack local projection (`&r`, no `.Deref`), shift `has0` up to
        `hasInd` (depth 2) without dereferencing `r` (`C3-M1`).
      - If `target` is a reborrow (`&*v` / `&(*v).field`), strip the outermost `.Deref` without
        counting it as a memory read. -/
  private def evalAddrTargetTaint2 (pts : Std.HashMap Nat LocalPtsSet)
      (t0 t1 tInd pOut0 pOut1 : Std.HashSet Nat) (p : PolyPlaceExpr) : TaintEval2 :=
    if (monoPlaceRootLocal? p).isSome then
      let pr := evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 p
      { has0 := false, has1 := pr.has1, hasInd := pr.has0 || pr.hasInd, d1 := pr.d1, dDeep := pr.dDeep }
    else
      evalReborrowTargetTaint2 pts t0 t1 tInd pOut0 pOut1 p

  private def evalReborrowTargetTaint2 (pts : Std.HashMap Nat LocalPtsSet)
      (t0 t1 tInd pOut0 pOut1 : Std.HashSet Nat) : PolyPlaceExpr → TaintEval2
    | .Local id => { has0 := t0.contains id, has1 := t1.contains id, hasInd := tInd.contains id }
    | .Global _ _ _ => {}
    | .Deref v _ => evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 v
    | .Field b _ | .Downcast b _ _ => evalReborrowTargetTaint2 pts t0 t1 tInd pOut0 pOut1 b
    | .Index b i =>
      let br := evalReborrowTargetTaint2 pts t0 t1 tInd pOut0 pOut1 b
      let ir := evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 i
      { has0 := br.has0, has1 := br.has1, hasInd := br.hasInd,
        d1 := br.d1 || ir.d1, dDeep := br.dDeep || ir.dDeep }

  private def evalValueListTaint2 (pts : Std.HashMap Nat LocalPtsSet)
      (t0 t1 tInd pOut0 pOut1 : Std.HashSet Nat) : List PolyValueExpr → TaintEval2
    | [] => {}
    | v :: rest =>
      (evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 v).or
        (evalValueListTaint2 pts t0 t1 tInd pOut0 pOut1 rest)

  private def evalValueTaint2 (pts : Std.HashMap Nat LocalPtsSet)
      (t0 t1 tInd pOut0 pOut1 : Std.HashSet Nat) : PolyValueExpr → TaintEval2
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => {}
    | .Tuple es _ => evalValueListTaint2 pts t0 t1 tInd pOut0 pOut1 es
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v =>
      evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 v
    | .GetDiscriminant p _ | .Load p => evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 p
    | .AddrOf p _ => evalAddrTargetTaint2 pts t0 t1 tInd pOut0 pOut1 p
    | .BinOp _ l r =>
      (evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 l).or
        (evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 r)
end

private def evalArgTaint2 (pts : Std.HashMap Nat LocalPtsSet)
  (t0 t1 tInd pOut0 pOut1 : Std.HashSet Nat) : PolyArgumentExpr → TaintEval2
  | .ByValue v => evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 v
  | .InPlace p => evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 p

/-- Static GID evaluation result with 2-level local indirection tracking (`C3-M1`):
    - `d1`: static GIDs whose address is carried directly at depth 1 (`&B`).
    - `d2`: static GIDs behind one extra stack-local address-of (`&r` where `r` holds `&B`).
    - `read`: static GIDs actually dereferenced / value-read. -/
private structure GidEval2 where
  d1 : List Nat := []
  d2 : List Nat := []
  read : List Nat := []

private def GidEval2.union (a b : GidEval2) : GidEval2 :=
  { d1 := listUnionNat a.d1 b.d1
    d2 := listUnionNat a.d2 b.d2
    read := listUnionNat a.read b.read }

mutual
  private def evalPlaceGids2 (pts : Std.HashMap Nat LocalPtsSet)
      (locTaint locIndirectTaint paramOutTaint : Std.HashMap Nat (List Nat))
      (storedOf : Nat → List Nat) : PolyPlaceExpr → GidEval2
    | .Local id =>
      { d1 := locTaint.getD id [], d2 := locIndirectTaint.getD id [], read := [] }
    | .Global _ _ _ => {}
    | .Deref v _ =>
      let vr := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf v
      let readGids := listUnionNat vr.read vr.d1
      let loadedFromStatic := vr.d1.foldl (fun acc g => listUnionNat acc (storedOf g)) []
      let extraFromAlias : List Nat :=
        match derefOperandLocal? v with
        | some ptrLoc =>
          let ps := pts.getD ptrLoc { unknown := true }
          let fromLocs := ps.locs.foldl (fun acc l => listUnionNat acc (locTaint.getD l [])) []
          ps.params.foldl (fun acc pi => listUnionNat acc (paramOutTaint.getD pi [])) fromLocs
        | none => []
      { d1 := listUnionNat (listUnionNat loadedFromStatic vr.d2) extraFromAlias
        d2 := []
        read := readGids }
    | .Field b _ | .Downcast b _ _ =>
      evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf b
    | .Index b i =>
      let br := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf b
      let ir := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf i
      { d1 := br.d1, d2 := br.d2, read := listUnionNat br.read ir.read }

  private def evalAddrTargetGids2 (pts : Std.HashMap Nat LocalPtsSet)
      (locTaint locIndirectTaint paramOutTaint : Std.HashMap Nat (List Nat))
      (storedOf : Nat → List Nat) (p : PolyPlaceExpr) : GidEval2 :=
    if (monoPlaceRootLocal? p).isSome then
      let pr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf p
      { d1 := [], d2 := listUnionNat pr.d1 pr.d2, read := pr.read }
    else
      evalReborrowTargetGids2 pts locTaint locIndirectTaint paramOutTaint storedOf p

  private def evalReborrowTargetGids2 (pts : Std.HashMap Nat LocalPtsSet)
      (locTaint locIndirectTaint paramOutTaint : Std.HashMap Nat (List Nat))
      (storedOf : Nat → List Nat) : PolyPlaceExpr → GidEval2
    | .Local id =>
      { d1 := locTaint.getD id [], d2 := locIndirectTaint.getD id [], read := [] }
    | .Global _ _ _ => {}
    | .Deref v _ => evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf v
    | .Field b _ | .Downcast b _ _ =>
      evalReborrowTargetGids2 pts locTaint locIndirectTaint paramOutTaint storedOf b
    | .Index b i =>
      let br := evalReborrowTargetGids2 pts locTaint locIndirectTaint paramOutTaint storedOf b
      let ir := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf i
      { d1 := br.d1, d2 := br.d2, read := listUnionNat br.read ir.read }

  private def evalValueListGids2 (pts : Std.HashMap Nat LocalPtsSet)
      (locTaint locIndirectTaint paramOutTaint : Std.HashMap Nat (List Nat))
      (storedOf : Nat → List Nat) : List PolyValueExpr → GidEval2
    | [] => {}
    | v :: rest =>
      (evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf v).union
        (evalValueListGids2 pts locTaint locIndirectTaint paramOutTaint storedOf rest)

  private def evalValueGids2 (pts : Std.HashMap Nat LocalPtsSet)
      (locTaint locIndirectTaint paramOutTaint : Std.HashMap Nat (List Nat))
      (storedOf : Nat → List Nat) : PolyValueExpr → GidEval2
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => {}
    | .Tuple es _ => evalValueListGids2 pts locTaint locIndirectTaint paramOutTaint storedOf es
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v =>
      evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf v
    | .GetDiscriminant p _ | .Load p =>
      evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf p
    | .AddrOf p _ =>
      evalAddrTargetGids2 pts locTaint locIndirectTaint paramOutTaint storedOf p
    | .BinOp _ l r =>
      (evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf l).union
        (evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf r)
end

private def evalArgGids2 (pts : Std.HashMap Nat LocalPtsSet)
    (locTaint locIndirectTaint paramOutTaint : Std.HashMap Nat (List Nat))
    (storedOf : Nat → List Nat) : PolyArgumentExpr → GidEval2
  | .ByValue v => evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf v
  | .InPlace p => evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf p

structure StaticDepGraph where
  fns : Array (Nat × MonoEnv × PolyFunction)
  staticInitFn : List (Nat × Nat)
  fnAddrStatics : Array (List Nat)
  fnReadStatics : Array (List Nat)
  fnRetStatics : Array (List Nat)

private def resolveStaticInitFun? (T : Type) [Target T] (bundle : PolyBundle) (gid : Nat) :
    Except String (Nat × MonoEnv × PolyFunction) := do
  let some g := bundle.globals.find? (·.id == gid)
    | throw s!"missing static global #{gid}"
  if !g.isStatic then
    throw s!"StaticInitAddr target `{g.name}` (#{g.id}) is not a static"
  if g.isThreadLocal then
    throw s!"out-of-scope: thread-local: static `{g.name}` (#{g.id})"
  let some initFid := g.initFun?
    | throw s!"missing bytes for global `{g.name}` (#{g.id})"
  let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
  let initPf ← findFun? bundle initFid
  if !initPf.args.isEmpty then
    throw s!"static `{g.name}` (#{g.id}) initializer `{initPf.name}` expects {initPf.args.length} arguments"
  let iTys ← g.initTypeArgs.mapM (resolvePoly? T bundle emptyEnv · true)
  let iConsts ← g.initConstArgs.mapM (resolveConstInt? T bundle emptyEnv)
  let (iTrs, iTrParents) ← resolveTraitRefsWithParents? T bundle emptyEnv g.initTraitRefs
  let initEnv : MonoEnv := {
    tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs, traitArgParents := iTrParents
  }
  return (initFid, initEnv, initPf)

/-- Discover all lazy statics and concrete `inStaticInit` functions reachable from
    `rootFns` and `rootStaticGids`, compute a conservative 2-level interprocedural parameter-deref
    summary (`ArgDerefSummary`), and derive per-function `(addrStatics, readStatics, retStatics)`
    summaries including indirect derefs through pointers stored inside other statics (`R8-H2`).
    Fails closed if any fixed-point loop fails to converge (`R8-H3`). -/
private def analyzeStaticDepGraph? (T : Type) [Target T] (bundle : PolyBundle)
    (rootFns : List (Nat × MonoEnv)) (rootStaticGids : List Nat) :
    Except String StaticDepGraph := do
  let mut fns : Array (Nat × MonoEnv × PolyFunction) := #[]
  let mut staticInitFn : List (Nat × Nat) := []
  let mut fnQueue : List Nat := []
  let mut gidQueue : List Nat := rootStaticGids
  let mut seenGids : List Nat := []

  let findOrAddFn (fnsArr : Array (Nat × MonoEnv × PolyFunction)) (q : List Nat)
      (fid : Nat) (env : MonoEnv) : Except String (Nat × Array (Nat × MonoEnv × PolyFunction) × List Nat) := do
    match fnsArr.findIdx? (fun (f, e, _) => f == fid && e == env) with
    | some idx => return (idx, fnsArr, q)
    | none =>
      let pf ← findFun? bundle fid
      let idx := fnsArr.size
      return (idx, fnsArr.push (fid, env, pf), q ++ [idx])

  for (fid, env) in rootFns do
    let (_, fns', q') ← findOrAddFn fns fnQueue fid env
    fns := fns'; fnQueue := q'

  -- Discover reachable call graph & lazy statics (bounded).
  let maxDiscover := 512
  for _ in [0:maxDiscover] do
    if let gid :: restG := gidQueue then
      gidQueue := restG
      if !seenGids.contains gid then
        seenGids := gid :: seenGids
        let (initFid, initEnv, _) ← resolveStaticInitFun? T bundle gid
        let (fnIdx, fns', q') ← findOrAddFn fns fnQueue initFid initEnv
        fns := fns'; fnQueue := q'
        staticInitFn := (gid, fnIdx) :: staticInitFn
    else if let fnIdx :: restF := fnQueue then
      fnQueue := restF
      let some (_, env, pf) := fns[fnIdx]? | continue
      for (_, blk) in pf.blocks do
        match blk.terminator with
        | .Call callee _ _ _ _ _ =>
          match resolveCalleeFull? T bundle env callee with
          | .ok (.staticInitAddr gid) =>
            if !seenGids.contains gid then gidQueue := gid :: gidQueue
          | .ok (.mono ck) =>
            if !(fns.any (fun (f, e, _) => f == ck.funId && e == ck.env)) && fns.size >= maxDiscover then
              throw "static initializer dependency graph exceeded analysis limit"
            let (_, fns', q') ← findOrAddFn fns fnQueue ck.funId ck.env
            fns := fns'; fnQueue := q'
          | _ => pure ()
        | .Drop _ _ callee _ _ _ _ _ =>
          match resolveCalleeFull? T bundle env callee with
          | .ok rc =>
            if (dropCalleeNeedsDrop? T bundle env callee rc).toOption.getD true then
              match rc with
              | .staticInitAddr gid =>
                if !seenGids.contains gid then gidQueue := gid :: gidQueue
              | .mono ck =>
                if !(fns.any (fun (f, e, _) => f == ck.funId && e == ck.env)) && fns.size >= maxDiscover then
                  throw "static initializer dependency graph exceeded analysis limit"
                let (_, fns', q') ← findOrAddFn fns fnQueue ck.funId ck.env
                fns := fns'; fnQueue := q'
              | _ => pure ()
          | .error _ => pure ()
        | _ => pure ()
    else
      break

  if !gidQueue.isEmpty || !fnQueue.isEmpty then
    throw "static initializer dependency graph exceeded analysis limit"

  -- Precompute intra-procedural points-to summaries for out-pointer tracking (`C3-M1`).
  let fnPts : Array (Std.HashMap Nat LocalPtsSet) :=
    fns.map fun (_, _, pf) => computeFnLocalPts pf

  -- Pass 1: 2-level interprocedural fixed point for `argSum[(fnIdx, argIdx)]` (`R8-H2`, `C3-M1`).
  let nFns := fns.size
  let totalArgs : Nat := fns.foldl (fun acc (_, _, pf) => acc + pf.args.length) 0
  let maxParams : Nat := fns.foldl (fun acc (_, _, pf) => max acc pf.args.length) 0
  let maxArgOuter := (2 * maxParams + 4) * totalArgs + 4
  let mut argSum : Std.HashMap (Nat × Nat) ArgDerefSummary := {}
  let mut pass1Conv := false
  for _ in [0:maxArgOuter] do
    let mut changed := false
    for fnIdx in [0:nFns] do
      let some (_, env, pf) := fns[fnIdx]? | continue
      let pts := fnPts[fnIdx]!
      for (argLoc, argIdx) in pf.args.zipIdx do
        let prevSum := argSum.getD (fnIdx, argIdx) {}
        let newSum : ArgDerefSummary ←
          if pf.specialOp?.isSome then
            pure { d1 := true, dDeep := true, retDir := true, retLoad := true }
          else do
            let mut t0 : Std.HashSet Nat := ({} : Std.HashSet Nat).insert argLoc
            let mut t1 : Std.HashSet Nat := {}
            let mut tInd : Std.HashSet Nat := {}
            let mut pOut0 : Std.HashSet Nat := {}
            let mut pOut1 : Std.HashSet Nat := {}
            for op in prevSum.outDir do pOut0 := pOut0.insert op
            for op in prevSum.outLoad do pOut1 := pOut1.insert op
            let mut d1 := prevSum.d1
            let mut dDeep := prevSum.dDeep
            let maxLocalIter := 3 * (pf.locals.length + pf.args.length) + 8
            let mut innerConv := false
            for _ in [0:maxLocalIter] do
              let prevKey := (t0.size, t1.size, tInd.size, pOut0.size, pOut1.size, d1, dDeep)
              for (_, blk) in pf.blocks do
                for st in blk.statements do
                  match st with
                  | .Assign dest src =>
                    let sr := evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 src
                    let dr := evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 dest
                    if sr.d1 || dr.d1 then d1 := true
                    if sr.dDeep || dr.dDeep then dDeep := true
                    if sr.has0 || sr.has1 || sr.hasInd then
                      match monoPlaceRootLocal? dest with
                      | some dloc =>
                        if sr.has0 then t0 := t0.insert dloc
                        if sr.has1 then t1 := t1.insert dloc
                        if sr.hasInd then tInd := tInd.insert dloc
                      | none =>
                        match monoPlaceDerefRootLocal? dest with
                        | some ptrLoc =>
                          let ps := pts.getD ptrLoc { unknown := true }
                          if !ps.unknown && (!ps.locs.isEmpty || !ps.params.isEmpty) && !sr.hasInd then
                            for tl in ps.locs do
                              if sr.has0 then t0 := t0.insert tl
                              if sr.has1 then t1 := t1.insert tl
                            for pi in ps.params do
                              if sr.has0 then pOut0 := pOut0.insert pi
                              if sr.has1 then pOut1 := pOut1.insert pi
                          else
                            if sr.has0 || sr.hasInd then d1 := true; dDeep := true
                            if sr.has1 then dDeep := true
                        | none =>
                          if sr.has0 || sr.hasInd then d1 := true; dDeep := true
                          if sr.has1 then dDeep := true
                  | .PlaceMention p | .SetDiscriminant p _ _ | .Deinit p | .Validate p _ =>
                    let pr := evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 p
                    if pr.d1 then d1 := true
                    if pr.dDeep then dDeep := true
                  | .StorageLive _ | .StorageDead _ => pure ()
                match blk.terminator with
                | .Switch v _ _ | .StartUnwind v _ =>
                  let vr := evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 v
                  if vr.d1 then d1 := true
                  if vr.dDeep then dDeep := true
                | .Intrinsic _ args ret _ =>
                  let rr := evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 ret
                  if rr.d1 then d1 := true
                  if rr.dDeep then dDeep := true
                  for a in args do
                    let ar := evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 a
                    if ar.d1 || ar.has0 || ar.hasInd then d1 := true
                    if ar.dDeep || ar.has0 || ar.has1 || ar.hasInd then dDeep := true
                | .Call callee _ args ret _ _ =>
                  let rr := evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 ret
                  if rr.d1 then d1 := true
                  if rr.dDeep then dDeep := true
                  let mut ret0 := false
                  let mut ret1 := false
                  let mut retInd := false
                  let mut pendingOut0 : List Nat := []
                  let mut pendingOut1 : List Nat := []
                  for (a, ci) in args.zipIdx do
                    let ar := evalArgTaint2 pts t0 t1 tInd pOut0 pOut1 a
                    if ar.d1 then d1 := true
                    if ar.dDeep then dDeep := true
                    if ar.has0 || ar.has1 || ar.hasInd then
                      match resolveCalleeFull? T bundle env callee with
                      | .ok (.mono ck) =>
                        match fns.findIdx? (fun (f, e, _) => f == ck.funId && e == ck.env) with
                        | some cIdx =>
                          let cs := argSum.getD (cIdx, ci) {}
                          if ar.has0 then
                            if cs.d1 then d1 := true
                            if cs.dDeep then dDeep := true
                            if cs.retDir then ret0 := true
                            if cs.retLoad then ret1 := true
                            pendingOut0 := listUnionNat pendingOut0 cs.outDir
                            pendingOut1 := listUnionNat pendingOut1 cs.outLoad
                          if ar.has1 then
                            if cs.d1 || cs.dDeep then dDeep := true
                            if cs.retDir || cs.retLoad then ret1 := true
                            pendingOut1 := listUnionNat pendingOut1 (listUnionNat cs.outDir cs.outLoad)
                          if ar.hasInd then
                            if cs.dDeep then d1 := true; dDeep := true
                            if cs.retDir then retInd := true
                            if cs.retLoad then ret0 := true
                            if !cs.outDir.isEmpty then d1 := true; dDeep := true
                            pendingOut0 := listUnionNat pendingOut0 cs.outLoad
                        | none =>
                          if ar.has0 || ar.hasInd then d1 := true
                          dDeep := true; ret1 := true
                      | .ok .noopDestruct => pure ()
                      | _ =>
                        if ar.has0 || ar.hasInd then d1 := true
                        dDeep := true; ret1 := true
                  for outIdx in pendingOut0 do
                    match args[outIdx]? with
                    | some outArg =>
                      let outPts := evalArgPts pts outArg
                      let outT := evalArgTaint2 pts t0 t1 tInd pOut0 pOut1 outArg
                      if !outPts.unknown && (!outPts.locs.isEmpty || !outPts.params.isEmpty) &&
                          !outT.has0 && !outT.has1 then
                        for tl in outPts.locs do t0 := t0.insert tl
                        for pi in outPts.params do pOut0 := pOut0.insert pi
                      else
                        d1 := true; dDeep := true
                    | none =>
                      d1 := true; dDeep := true
                  for outIdx in pendingOut1 do
                    match args[outIdx]? with
                    | some outArg =>
                      let outPts := evalArgPts pts outArg
                      let outT := evalArgTaint2 pts t0 t1 tInd pOut0 pOut1 outArg
                      if !outPts.unknown && (!outPts.locs.isEmpty || !outPts.params.isEmpty) &&
                          !outT.has0 && !outT.has1 then
                        for tl in outPts.locs do t1 := t1.insert tl
                        for pi in outPts.params do pOut1 := pOut1.insert pi
                      else
                        dDeep := true
                    | none =>
                      dDeep := true
                  if ret0 || ret1 || retInd then
                    match monoPlaceRootLocal? ret with
                    | some rloc =>
                      if ret0 then t0 := t0.insert rloc
                      if ret1 then t1 := t1.insert rloc
                      if retInd then tInd := tInd.insert rloc
                    | none =>
                      match monoPlaceDerefRootLocal? ret with
                      | some ptrLoc =>
                        let ps := pts.getD ptrLoc { unknown := true }
                        if !ps.unknown && (!ps.locs.isEmpty || !ps.params.isEmpty) && !retInd then
                          for tl in ps.locs do
                            if ret0 then t0 := t0.insert tl
                            if ret1 then t1 := t1.insert tl
                          for pi in ps.params do
                            if ret0 then pOut0 := pOut0.insert pi
                            if ret1 then pOut1 := pOut1.insert pi
                        else
                          if ret0 || retInd then d1 := true
                          dDeep := true
                      | none =>
                        if ret0 || retInd then d1 := true
                        dDeep := true
                | .CallIndirect fnVal _ args ret _ _ =>
                  let fr := evalValueTaint2 pts t0 t1 tInd pOut0 pOut1 fnVal
                  let rr := evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 ret
                  if fr.d1 || rr.d1 || fr.has0 || fr.hasInd then d1 := true
                  if fr.dDeep || rr.dDeep || fr.has0 || fr.has1 || fr.hasInd then dDeep := true
                  for a in args do
                    let ar := evalArgTaint2 pts t0 t1 tInd pOut0 pOut1 a
                    if ar.d1 || ar.has0 || ar.hasInd then d1 := true
                    if ar.dDeep || ar.has0 || ar.has1 || ar.hasInd then dDeep := true
                | .Drop place _ callee _ _ _ packedSub? _ =>
                  let pr := evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 place
                  if pr.d1 then d1 := true
                  if pr.dDeep then dDeep := true
                  if let some (subBase, _, _) := packedSub? then
                    let sr := evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 subBase
                    if sr.d1 then d1 := true
                    if sr.dDeep then dDeep := true
                  match resolveCalleeFull? T bundle env callee with
                  | .ok .noopDestruct => pure ()
                  | .ok rc =>
                    if (dropCalleeNeedsDrop? T bundle env callee rc).toOption.getD true then
                      let ar := match packedSub? with
                        | some (subBase, _, _) =>
                          (evalAddrTargetTaint2 pts t0 t1 tInd pOut0 pOut1 place).or
                            (evalPlaceTaint2 pts t0 t1 tInd pOut0 pOut1 subBase)
                        | none => evalAddrTargetTaint2 pts t0 t1 tInd pOut0 pOut1 place
                      if ar.d1 then d1 := true
                      if ar.dDeep then dDeep := true
                      if ar.has0 || ar.has1 || ar.hasInd then
                        match rc with
                        | .mono ck =>
                          match fns.findIdx? (fun (f, e, _) => f == ck.funId && e == ck.env) with
                          | some cIdx =>
                            let cs := argSum.getD (cIdx, 0) {}
                            if ar.has0 then
                              if cs.d1 then d1 := true
                              if cs.dDeep then dDeep := true
                            if ar.has1 then
                              if cs.d1 || cs.dDeep then dDeep := true
                            if ar.hasInd then
                              if cs.dDeep then d1 := true; dDeep := true
                          | none =>
                            if ar.has0 || ar.hasInd then d1 := true
                            dDeep := true
                        | _ =>
                          if ar.has0 || ar.hasInd then d1 := true
                          dDeep := true
                  | .error _ =>
                    let ar := evalAddrTargetTaint2 pts t0 t1 tInd pOut0 pOut1 place
                    if ar.d1 then d1 := true
                    if ar.dDeep then dDeep := true
                    if ar.has0 || ar.has1 || ar.hasInd then
                      if ar.has0 || ar.hasInd then d1 := true
                      dDeep := true
                | _ => pure ()
              if (t0.size, t1.size, tInd.size, pOut0.size, pOut1.size, d1, dDeep) == prevKey then
                innerConv := true
                break
            if !innerConv then
              throw s!"static initializer mayDeref inner analysis failed to converge in `{pf.name}`"
            let outDir := sortNatsAsc (pOut0.fold (fun acc k => k :: acc) [])
            let outLoad := sortNatsAsc (pOut1.fold (fun acc k => k :: acc) [])
            pure { d1, dDeep, retDir := t0.contains pf.ret, retLoad := t1.contains pf.ret || tInd.contains pf.ret, outDir, outLoad }
        if newSum != prevSum then
          argSum := argSum.insert (fnIdx, argIdx) newSum
          changed := true
    if !changed then
      pass1Conv := true
      break
  if !pass1Conv then
    throw "static initializer mayDeref analysis failed to converge"

  -- Pass 2: Interprocedural fixed point for `(addrStatics, readStatics, retStatics)` with
  -- indirect-deref propagation through pointers stored in other statics (`R8-H2`) and
  -- precise 2-level local `&r` / out-pointer `*out = ...` tracking (`C3-M1`).
  let nStatics := max 1 staticInitFn.length
  let maxOuter2 := min 20000 ((3 * nFns + totalArgs) * nStatics + 4)
  let mut fnAddrStatics : Array (List Nat) := Array.replicate nFns []
  let mut fnReadStatics : Array (List Nat) := Array.replicate nFns []
  let mut fnRetStatics : Array (List Nat) := Array.replicate nFns []
  let mut fnOutStatics : Array (List (Nat × List Nat)) := Array.replicate nFns []
  let mut pass2Conv := false
  for _ in [0:maxOuter2] do
    let mut changed := false
    let storedOf (gid : Nat) : List Nat :=
      match staticInitFn.find? (·.1 == gid) with
      | some (_, idx) => fnAddrStatics[idx]!
      | none => []
    let storedClosureOf (seeds : List Nat) : List Nat := Id.run do
      let mut closure : List Nat := []
      let mut frontier : List Nat := seeds
      for _ in [0:nStatics + 1] do
        let mut next : List Nat := []
        for g in frontier do
          for h in storedOf g do
            if !closure.contains h then
              closure := h :: closure
              next := h :: next
        if next.isEmpty then break
        frontier := next
      return closure
    for fnIdx in [0:nFns] do
      let some (_, env, pf) := fns[fnIdx]? | continue
      let pts := fnPts[fnIdx]!
      let mut addrS := fnAddrStatics[fnIdx]!
      let mut readS := fnReadStatics[fnIdx]!
      let mut locTaint : Std.HashMap Nat (List Nat) := {}
      let mut locIndirectTaint : Std.HashMap Nat (List Nat) := {}
      let mut paramOutTaint : Std.HashMap Nat (List Nat) := {}
      let addLocTaint (m : Std.HashMap Nat (List Nat)) (loc : Nat) (gs : List Nat) :
          Std.HashMap Nat (List Nat) :=
        if gs.isEmpty then m else m.insert loc (listUnionNat (m.getD loc []) gs)
      for (pi, gs) in fnOutStatics[fnIdx]! do
        paramOutTaint := addLocTaint paramOutTaint pi gs

      let maxIter := 2 * (pf.locals.length + pf.args.length + 2) * nStatics + 6
      let mut innerConv := false
      for _ in [0:maxIter] do
        let prevAddrLen := addrS.length
        let prevReadLen := readS.length
        let prevTaintSum :=
          locTaint.fold (fun acc _ (gs : List Nat) => acc + gs.length) 0 +
          locIndirectTaint.fold (fun acc _ (gs : List Nat) => acc + gs.length) 0 +
          paramOutTaint.fold (fun acc _ (gs : List Nat) => acc + gs.length) 0
        for (_, blk) in pf.blocks do
          for st in blk.statements do
            match st with
            | .Assign dest src =>
              let sr := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf src
              let dr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf dest
              let sAll := listUnionNat sr.d1 sr.d2
              readS := listUnionNat readS (listUnionNat sr.read dr.read)
              addrS := listUnionNat addrS sAll
              match monoPlaceRootLocal? dest with
              | some dloc =>
                locTaint := addLocTaint locTaint dloc sr.d1
                locIndirectTaint := addLocTaint locIndirectTaint dloc sr.d2
              | none =>
                match monoPlaceDerefRootLocal? dest with
                | some ptrLoc =>
                  let ps := pts.getD ptrLoc { unknown := true }
                  if !ps.unknown && (!ps.locs.isEmpty || !ps.params.isEmpty) && sr.d2.isEmpty then
                    for tl in ps.locs do
                      locTaint := addLocTaint locTaint tl sr.d1
                    for pi in ps.params do
                      paramOutTaint := addLocTaint paramOutTaint pi sr.d1
                  else
                    let esc := listUnionNat sAll (storedClosureOf sAll)
                    readS := listUnionNat readS esc
                    addrS := listUnionNat addrS esc
                | none =>
                  let esc := listUnionNat sAll (storedClosureOf sAll)
                  readS := listUnionNat readS esc
                  addrS := listUnionNat addrS esc
            | .PlaceMention p | .SetDiscriminant p _ _ | .Deinit p | .Validate p _ =>
              let pr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf p
              readS := listUnionNat readS pr.read
            | .StorageLive _ | .StorageDead _ => pure ()
          match blk.terminator with
          | .Switch v _ _ | .StartUnwind v _ =>
            let vr := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf v
            readS := listUnionNat readS vr.read
          | .Intrinsic _ args ret _ =>
            let rr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf ret
            readS := listUnionNat readS rr.read
            for a in args do
              let ar := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf a
              let aAll := listUnionNat ar.d1 ar.d2
              let deep := listUnionNat aAll (storedClosureOf aAll)
              readS := listUnionNat readS (listUnionNat ar.read deep)
              addrS := listUnionNat addrS deep
          | .Call callee _ args ret _ _ =>
            let rr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf ret
            readS := listUnionNat readS rr.read
            match resolveCalleeFull? T bundle env callee with
            | .ok (.staticInitAddr gid) =>
              addrS := listUnionNat addrS [gid]
              match monoPlaceRootLocal? ret with
              | some rloc => locTaint := addLocTaint locTaint rloc [gid]
              | none =>
                match monoPlaceDerefRootLocal? ret with
                | some ptrLoc =>
                  let ps := pts.getD ptrLoc { unknown := true }
                  if !ps.unknown && (!ps.locs.isEmpty || !ps.params.isEmpty) then
                    for tl in ps.locs do locTaint := addLocTaint locTaint tl [gid]
                    for pi in ps.params do paramOutTaint := addLocTaint paramOutTaint pi [gid]
                  else
                    readS := listUnionNat readS [gid]
                | none => readS := listUnionNat readS [gid]
            | .ok (.mono ck) =>
              match fns.findIdx? (fun (f, e, _) => f == ck.funId && e == ck.env) with
              | some cIdx =>
                addrS := listUnionNat addrS fnAddrStatics[cIdx]!
                readS := listUnionNat readS fnReadStatics[cIdx]!
                let mut retAddD1 := fnRetStatics[cIdx]!
                let mut retAddD2 : List Nat := []
                let mut outWrites : List (Nat × List Nat) := fnOutStatics[cIdx]!
                let recordOutWrite (ows : List (Nat × List Nat)) (idx : Nat) (gs : List Nat) :
                    List (Nat × List Nat) :=
                  if gs.isEmpty then ows else (idx, gs) :: ows
                for (a, ci) in args.zipIdx do
                  let ar := evalArgGids2 pts locTaint locIndirectTaint paramOutTaint storedOf a
                  readS := listUnionNat readS ar.read
                  let cs := argSum.getD (cIdx, ci) {}
                  if !ar.d1.isEmpty then
                    if cs.d1 then
                      readS := listUnionNat readS ar.d1
                    if cs.dDeep then
                      let deep := storedClosureOf ar.d1
                      readS := listUnionNat readS deep
                      addrS := listUnionNat addrS deep
                    if cs.retDir then
                      retAddD1 := listUnionNat retAddD1 ar.d1
                    if cs.retLoad then
                      retAddD1 := listUnionNat retAddD1 (storedClosureOf ar.d1)
                    for outIdx in cs.outDir do
                      outWrites := recordOutWrite outWrites outIdx ar.d1
                    if !cs.outLoad.isEmpty then
                      let loaded := storedClosureOf ar.d1
                      for outIdx in cs.outLoad do
                        outWrites := recordOutWrite outWrites outIdx loaded
                  if !ar.d2.isEmpty then
                    let loadedD2 := if cs.dDeep then listUnionNat ar.d2 (storedClosureOf ar.d2) else ar.d2
                    if cs.dDeep then
                      readS := listUnionNat readS loadedD2
                      addrS := listUnionNat addrS loadedD2
                    if cs.retDir then
                      retAddD2 := listUnionNat retAddD2 ar.d2
                    if cs.retLoad then
                      retAddD1 := listUnionNat retAddD1 loadedD2
                    for outIdx in cs.outLoad do
                      outWrites := recordOutWrite outWrites outIdx loadedD2
                    if !cs.outDir.isEmpty then
                      let esc := listUnionNat ar.d2 (storedClosureOf ar.d2)
                      readS := listUnionNat readS esc
                      addrS := listUnionNat addrS esc
                for (outIdx, ogs) in outWrites do
                  addrS := listUnionNat addrS ogs
                  match args[outIdx]? with
                  | some outArg =>
                    let outPts := evalArgPts pts outArg
                    let outEval := evalArgGids2 pts locTaint locIndirectTaint paramOutTaint storedOf outArg
                    if !outPts.unknown && (!outPts.locs.isEmpty || !outPts.params.isEmpty) &&
                        outEval.d1.isEmpty then
                      for tl in outPts.locs do
                        locTaint := addLocTaint locTaint tl ogs
                      for pi in outPts.params do
                        paramOutTaint := addLocTaint paramOutTaint pi ogs
                    else
                      let esc := listUnionNat ogs (storedClosureOf ogs)
                      readS := listUnionNat readS esc
                      addrS := listUnionNat addrS esc
                  | none =>
                    let esc := listUnionNat ogs (storedClosureOf ogs)
                    readS := listUnionNat readS esc
                    addrS := listUnionNat addrS esc
                match monoPlaceRootLocal? ret with
                | some rloc =>
                  locTaint := addLocTaint locTaint rloc retAddD1
                  locIndirectTaint := addLocTaint locIndirectTaint rloc retAddD2
                | none =>
                  match monoPlaceDerefRootLocal? ret with
                  | some ptrLoc =>
                    let ps := pts.getD ptrLoc { unknown := true }
                    if !ps.unknown && (!ps.locs.isEmpty || !ps.params.isEmpty) && retAddD2.isEmpty then
                      for tl in ps.locs do locTaint := addLocTaint locTaint tl retAddD1
                      for pi in ps.params do paramOutTaint := addLocTaint paramOutTaint pi retAddD1
                    else
                      let rAll := listUnionNat retAddD1 retAddD2
                      let esc := listUnionNat rAll (storedClosureOf rAll)
                      readS := listUnionNat readS esc
                      addrS := listUnionNat addrS esc
                  | none =>
                    let rAll := listUnionNat retAddD1 retAddD2
                    let esc := listUnionNat rAll (storedClosureOf rAll)
                    readS := listUnionNat readS esc
                    addrS := listUnionNat addrS esc
              | none =>
                for a in args do
                  let ar := evalArgGids2 pts locTaint locIndirectTaint paramOutTaint storedOf a
                  let aAll := listUnionNat ar.d1 ar.d2
                  let deep := listUnionNat aAll (storedClosureOf aAll)
                  readS := listUnionNat readS (listUnionNat ar.read deep)
                  addrS := listUnionNat addrS deep
            | .ok .noopDestruct => pure ()
            | _ =>
              for a in args do
                let ar := evalArgGids2 pts locTaint locIndirectTaint paramOutTaint storedOf a
                let aAll := listUnionNat ar.d1 ar.d2
                let deep := listUnionNat aAll (storedClosureOf aAll)
                readS := listUnionNat readS (listUnionNat ar.read deep)
                addrS := listUnionNat addrS deep
          | .CallIndirect fnVal _ args ret _ _ =>
            let fr := evalValueGids2 pts locTaint locIndirectTaint paramOutTaint storedOf fnVal
            let rr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf ret
            let fAll := listUnionNat fr.d1 fr.d2
            readS := listUnionNat readS (listUnionNat fr.read (listUnionNat rr.read (listUnionNat fAll (storedClosureOf fAll))))
            for a in args do
              let ar := evalArgGids2 pts locTaint locIndirectTaint paramOutTaint storedOf a
              let aAll := listUnionNat ar.d1 ar.d2
              let deep := listUnionNat aAll (storedClosureOf aAll)
              readS := listUnionNat readS (listUnionNat ar.read deep)
              addrS := listUnionNat addrS deep
          | .Drop place _ callee _ _ _ packedSub? _ =>
            let pr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf place
            readS := listUnionNat readS pr.read
            if let some (subBase, _, _) := packedSub? then
              let sr := evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf subBase
              readS := listUnionNat readS sr.read
            match resolveCalleeFull? T bundle env callee with
            | .ok .noopDestruct => pure ()
            | .ok rc =>
              if (dropCalleeNeedsDrop? T bundle env callee rc).toOption.getD true then
                let ar0 := evalAddrTargetGids2 pts locTaint locIndirectTaint paramOutTaint storedOf place
                let ar := match packedSub? with
                  | some (subBase, _, _) =>
                    ar0.union (evalPlaceGids2 pts locTaint locIndirectTaint paramOutTaint storedOf subBase)
                  | none => ar0
                readS := listUnionNat readS ar.read
                match rc with
                | .staticInitAddr gid =>
                  addrS := listUnionNat addrS [gid]
                | .mono ck =>
                  match fns.findIdx? (fun (f, e, _) => f == ck.funId && e == ck.env) with
                  | some cIdx =>
                    addrS := listUnionNat addrS fnAddrStatics[cIdx]!
                    readS := listUnionNat readS fnReadStatics[cIdx]!
                    let cs := argSum.getD (cIdx, 0) {}
                    if cs.d1 then
                      readS := listUnionNat readS ar.d1
                    if cs.dDeep then
                      let deep1 := storedClosureOf ar.d1
                      let deep2 := listUnionNat ar.d2 (storedClosureOf ar.d2)
                      let deep := listUnionNat deep1 deep2
                      readS := listUnionNat readS deep
                      addrS := listUnionNat addrS deep
                  | none =>
                    let aAll := listUnionNat ar.d1 ar.d2
                    let deep := listUnionNat aAll (storedClosureOf aAll)
                    readS := listUnionNat readS deep
                    addrS := listUnionNat addrS deep
                | _ =>
                  let aAll := listUnionNat ar.d1 ar.d2
                  let deep := listUnionNat aAll (storedClosureOf aAll)
                  readS := listUnionNat readS deep
                  addrS := listUnionNat addrS deep
            | .error _ =>
              let ar := evalAddrTargetGids2 pts locTaint locIndirectTaint paramOutTaint storedOf place
              let aAll := listUnionNat ar.d1 ar.d2
              let deep := listUnionNat aAll (storedClosureOf aAll)
              readS := listUnionNat readS (listUnionNat ar.read deep)
              addrS := listUnionNat addrS deep
          | _ => pure ()
        let curTaintSum :=
          locTaint.fold (fun acc _ (gs : List Nat) => acc + gs.length) 0 +
          locIndirectTaint.fold (fun acc _ (gs : List Nat) => acc + gs.length) 0 +
          paramOutTaint.fold (fun acc _ (gs : List Nat) => acc + gs.length) 0
        if addrS.length == prevAddrLen && readS.length == prevReadLen && curTaintSum == prevTaintSum then
          innerConv := true
          break
      if !innerConv then
        throw s!"static initializer dependency inner analysis failed to converge in `{pf.name}`"
      let retS := listUnionNat (locTaint.getD pf.ret []) (locIndirectTaint.getD pf.ret [])
      let outS : List (Nat × List Nat) :=
        (List.range pf.args.length).filterMap fun pi =>
          let gs := paramOutTaint.getD pi []
          if gs.isEmpty then none else some (pi, gs)
      let prevOutSum := fnOutStatics[fnIdx]!.foldl (fun acc (_, gs) => acc + gs.length) 0
      let curOutSum := outS.foldl (fun acc (_, gs) => acc + gs.length) 0
      if addrS.length != fnAddrStatics[fnIdx]!.length ||
          readS.length != fnReadStatics[fnIdx]!.length ||
          retS.length != fnRetStatics[fnIdx]!.length ||
          curOutSum != prevOutSum then
        fnAddrStatics := fnAddrStatics.set! fnIdx addrS
        fnReadStatics := fnReadStatics.set! fnIdx readS
        fnRetStatics := fnRetStatics.set! fnIdx retS
        fnOutStatics := fnOutStatics.set! fnIdx outS
        changed := true
    if !changed then
      pass2Conv := true
      break
  if !pass2Conv then
    throw "static initializer dependency analysis failed to converge"

  return { fns, staticInitFn, fnAddrStatics, fnReadStatics, fnRetStatics }

/-- Topologically sort lazy statics `gids`:
    - Hard constraint: if static `v` reads static `u`, then `u` MUST precede `v` (cycles fail closed).
    - Soft tie-breaker (`R8-H4`): among statics whose read deps are satisfied, prefer those whose
      address deps (`&u`) are already placed, so all acyclic static reference chains (`A -> &B`)
      initialize `B` before `A` and keep full Tree Borrows `Frozen` tags. -/
private def topoSortStatics? (graph : StaticDepGraph) (gids : List Nat) :
    Except String (List Nat) := do
  let uniq := sortNatsAsc (listUnionNat [] gids)
  let readDepsOf (gid : Nat) : List Nat :=
    match graph.staticInitFn.find? (·.1 == gid) with
    | some (_, fnIdx) => (graph.fnReadStatics[fnIdx]!).filter (uniq.contains ·)
    | none => []
  let addrDepsOf (gid : Nat) : List Nat :=
    match graph.staticInitFn.find? (·.1 == gid) with
    | some (_, fnIdx) => (graph.fnAddrStatics[fnIdx]!).filter (fun u => u != gid && uniq.contains u)
    | none => []
  for v in uniq do
    if (readDepsOf v).contains v then
      throw s!"cyclic lazy static value-read dependency on global #{v}"
  let mut remaining := uniq
  let mut ordered : List Nat := []
  for _ in [0:uniq.length + 1] do
    if remaining.isEmpty then break
    let ready := remaining.filter fun v => (readDepsOf v).all (ordered.contains ·)
    if ready.isEmpty then
      throw s!"cyclic lazy static value-read dependency among globals {repr remaining}"
    let readyAddrSat := ready.filter fun v => (addrDepsOf v).all (ordered.contains ·)
    let chosen :=
      if !readyAddrSat.isEmpty then
        readyAddrSat
      else
        -- Break an `addrDeps` cycle one node at a time (fewest unplaced addrDeps, then smallest gid).
        let pendingCount (v : Nat) : Nat :=
          ((addrDepsOf v).filter fun u => !ordered.contains u).length
        match ready with
        | [] => []
        | first :: rest =>
          let best := rest.foldl (fun b x => if pendingCount x < pendingCount b then x else b) first
          [best]
    ordered := ordered ++ chosen
    remaining := remaining.filter fun v => !chosen.contains v
  if !remaining.isEmpty then
    throw s!"cyclic lazy static value-read dependency among globals {repr remaining}"
  return ordered

structure StaticInitEntry where
  gid : Nat
  bufName : GlobalName
  flagName : GlobalName
  initFnName : FnName
  initCc : CallingConvention
  gTy : Ty

private def ensureStaticInitBuf? (T : Type) [Target T] (bundle : PolyBundle) (gid : Nat)
    (st : MonoState) : Except String (GlobalName × GlobalName × Nat × MonoEnv × PolyFunction × Ty × MonoState) := do
  let some g := bundle.globals.find? (·.id == gid)
    | throw s!"missing static global #{gid}"
  if !g.isStatic then
    throw s!"StaticInitAddr target `{g.name}` (#{g.id}) is not a static"
  if g.isThreadLocal then
    throw s!"out-of-scope: thread-local: static `{g.name}` (#{g.id})"
  let some initFid := g.initFun?
    | throw s!"missing bytes for global `{g.name}` (#{g.id})"
  let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
  let gTy ← resolvePolyTy? T bundle emptyEnv g.ty
  let some (.Sized sz al) := gTy.layout? T
    | throw s!"static global `{g.name}` (#{g.id}) is not sized: {repr gTy}"
  let initPf ← findFun? bundle initFid
  if !initPf.args.isEmpty then
    throw s!"static `{g.name}` (#{g.id}) initializer `{initPf.name}` expects {initPf.args.length} arguments"
  let iTys ← g.initTypeArgs.mapM (resolvePoly? T bundle emptyEnv · true)
  let iConsts ← g.initConstArgs.mapM (resolveConstInt? T bundle emptyEnv)
  let (iTrs, iTrParents) ← resolveTraitRefsWithParents? T bundle emptyEnv g.initTraitRefs
  let initEnv : MonoEnv := {
    tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs, traitArgParents := iTrParents
  }
  let initRetPoly ← match initPf.locals.find? (fun p => p.1 == initPf.ret) with
    | some (_, pty) => pure pty
    | none => throw s!"static initializer `{initPf.name}` missing return local #{initPf.ret}"
  let initRetTy ← resolvePolyTy? T bundle initEnv initRetPoly
  if initRetTy != gTy then
    throw s!"static `{g.name}` (#{g.id}) type {repr gTy} disagrees with initializer return type {repr initRetTy}"
  let (bufName, flagName, stData) := match st.staticInitData.find? (fun p => p.1 == gid) with
    | some (_, bn, fn) => (bn, fn, st)
    | none =>
      let bufId := st.nextPromotedGlobalId
      let flagId := bufId + 1
      let bn : GlobalName := ⟨mkName bufId⟩
      let fn : GlobalName := ⟨mkName flagId⟩
      let bufAlign := if g.align.bytes > al.bytes then g.align else al
      let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := bufAlign }
      let flagGlobal : Global := { bytes := [some 0], relocations := [], align := Align.ONE }
      (bn, fn, { st with
        nextPromotedGlobalId := flagId + 1
        staticInitData := (gid, bn, fn) :: st.staticInitData
        promotedGlobals := (bn, bufGlobal) :: (fn, flagGlobal) :: st.promotedGlobals
      })
  return (bufName, flagName, initFid, initEnv, initPf, gTy, stData)

private def ensureStaticInitEntry? (T : Type) [Target T] (bundle : PolyBundle) (gid : Nat)
    (st : MonoState) (cyclicGids : List Nat := []) : Except String (StaticInitEntry × MonoState) := do
  let (bufName, flagName, initFid, initEnv, initPf, gTy, stData) ← ensureStaticInitBuf? T bundle gid st
  let initKey : MonoKey := {
    funId := initFid, env := initEnv, inStaticInit := true,
    cyclicGids := sortNatsAsc cyclicGids, cyclicNoRetagArgs := []
  }
  let (initFnName, st1) := internInst stData initKey
  return ({ gid, bufName, flagName, initFnName, initCc := initPf.callingConvention, gTy }, st1)

/-- Emit basic blocks that initialize each entry in `entries` (skipping entries whose `flag != 0`)
    starting at `entryBb` and branching to `afterBb`. Assumes `flagTmpLoc` is `StorageLive` and
    caller holds `STATIC_INIT_LOCK`. -/
def appendStaticInitChain (entries : List StaticInitEntry) (flagTmpLoc : LocalName)
    (nextBbId : Nat) (afterBb : BbName) :
    (BbName × List (BbName × BasicBlock) × Nat) :=
  match entries with
  | [] => (afterBb, [], nextBbId)
  | _ => Id.run do
    let rawPtrTy : Ty := .Ptr (.Raw .None)
    let firstBb : BbName := ⟨mkName nextBbId⟩
    let mut curBbId := nextBbId
    let mut out : List (BbName × BasicBlock) := []
    let n := entries.length
    for (e, idx) in entries.zipIdx do
      let chkBb : BbName := ⟨mkName curBbId⟩
      let swBb : BbName := ⟨mkName (curBbId + 1)⟩
      let callBb : BbName := ⟨mkName (curBbId + 2)⟩
      curBbId := curBbId + 3
      let contBb : BbName := if idx + 1 < n then ⟨mkName curBbId⟩ else afterBb
      let flagPtrExpr : ValueExpr :=
        .Constant (.GlobalPointer { name := e.flagName, offset := Size.ZERO }) rawPtrTy
      let bufPtrExpr : ValueExpr :=
        .Constant (.GlobalPointer { name := e.bufName, offset := Size.ZERO }) rawPtrTy
      out := out ++ [
        (chkBb, {
          statements := []
          terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some swBb)
          kind := .Regular
        }),
        (swBb, {
          statements := []
          terminator := .Switch (.Load (.Local flagTmpLoc))
            ((SpecMap.empty.insert 0 callBb).2) contBb
          kind := .Regular
        }),
        (callBb, {
          statements := []
          terminator := .Call (.Constant (.FnPointer e.initFnName) (.Ptr .FnPtr))
            e.initCc [] (.Deref bufPtrExpr e.gTy) (some contBb) none
          kind := .Regular
        })
      ]
    return (firstBb, out, curBbId)

/-- Emit basic blocks that release `flagTmpLoc`, allocate `unitTmpLoc`, store `2` to every flag in
    `flagsToPublish`, store `0` to `lockName`, and jump to `afterUnlockBb`. -/
def appendPublishAndUnlock (flagsToPublish : List GlobalName) (lockName : GlobalName)
    (flagTmpLoc unitTmpLoc : LocalName) (nextBbId : Nat) (afterUnlockBb : BbName) :
    (BbName × List (BbName × BasicBlock) × Nat) := Id.run do
  let rawPtrTy : Ty := .Ptr (.Raw .None)
  let u8Ty : IntType := { signed := .Unsigned, size := ⟨1⟩ }
  let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8Ty)
  let lockPtrExpr : ValueExpr :=
    .Constant (.GlobalPointer { name := lockName, offset := Size.ZERO }) rawPtrTy
  let firstBb : BbName := ⟨mkName nextBbId⟩
  let mut curBbId := nextBbId
  let mut out : List (BbName × BasicBlock) := []
  let mut first := true
  for fName in flagsToPublish do
    let bb : BbName := ⟨mkName curBbId⟩
    curBbId := curBbId + 1
    let nxt : BbName := ⟨mkName curBbId⟩
    let fPtr : ValueExpr :=
      .Constant (.GlobalPointer { name := fName, offset := Size.ZERO }) rawPtrTy
    let stmts : List Statement := if first then [.StorageDead flagTmpLoc, .StorageLive unitTmpLoc] else []
    first := false
    out := out ++ [(bb, {
      statements := stmts
      terminator := .Intrinsic .AtomicStore [fPtr, constU8 2] (.Local unitTmpLoc) (some nxt)
      kind := .Regular
    })]
  let unlockBb : BbName := ⟨mkName curBbId⟩
  curBbId := curBbId + 1
  let unlockStmts : List Statement := if first then [.StorageDead flagTmpLoc, .StorageLive unitTmpLoc] else []
  out := out ++ [(unlockBb, {
    statements := unlockStmts
    terminator := .Intrinsic .AtomicStore [lockPtrExpr, constU8 0] (.Local unitTmpLoc) (some afterUnlockBb)
    kind := .Regular
  })]
  return (firstBb, out, curBbId)

def internStaticInitAddr? (T : Type) [Target T] (bundle : PolyBundle) (gid : Nat)
    (inStaticInit : Bool) (st : MonoState) : Except String (FnName × MonoState) := do
  match st.staticInitAddrs.find? (fun p => p.1 == (gid, inStaticInit)) with
  | some (_, nm) => return (nm, st)
  | none =>
    let rawPtrTy : Ty := .Ptr (.Raw .None)
    let u8Ty : IntType := { signed := .Unsigned, size := ⟨1⟩ }
    let retLoc : LocalName := ⟨mkName 0⟩
    if inStaticInit then
      -- Inner call: caller already holds `STATIC_INIT_LOCK` and initializes reachable statics
      -- in topological read-dependency order; return `buf_gid` directly without recursing.
      let (bufName, _, _, _, _, _, st1) ← ensureStaticInitBuf? T bundle gid st
      let fnName : FnName := ⟨mkName st1.nextFnId⟩
      let bufPtrExpr : ValueExpr :=
        .Constant (.GlobalPointer { name := bufName, offset := Size.ZERO }) rawPtrTy
      let bb0 : BasicBlock := {
        statements := [.Assign (.Local retLoc) bufPtrExpr]
        terminator := .Return
        kind := .Regular
      }
      let fn : Function := {
        locals := (SpecMap.empty.insert retLoc rawPtrTy).2
        args := []
        ret := retLoc
        calling_convention := .Rust
        blocks := (SpecMap.empty.insert ⟨mkName 0⟩ bb0).2
        start := ⟨mkName 0⟩
        implicit_writes := true
      }
      return (fnName, { st1 with
        nextFnId := st1.nextFnId + 1
        staticInitAddrs := ((gid, true), fnName) :: st1.staticInitAddrs
        functions := (st1.functions.insert fnName fn).2
      })
    else
      -- Outer runtime call: lock-free fast path on `done == 2`; slow path acquires
      -- `STATIC_INIT_LOCK`, initializes all reachable lazy statics in topological value-read
      -- order (failing closed on cyclic read deps), publishes `done = 2` on all of them, and
      -- releases `STATIC_INIT_LOCK`.
      let graph ← analyzeStaticDepGraph? T bundle [] [gid]
      let allReachGids := graph.staticInitFn.map Prod.fst
      let orderedGids ← topoSortStatics? graph allReachGids
      let (lockName, stLock) := ensureStaticInitLock st
      let mut curSt := stLock
      let mut entries : List StaticInitEntry := []
      for (sgid, idx) in orderedGids.zipIdx do
        let sAddr := match graph.staticInitFn.find? (·.1 == sgid) with
          | some (_, fnIdx) => graph.fnAddrStatics[fnIdx]!
          | none => []
        let unwrittenGids := (orderedGids.drop idx).filter (sAddr.contains ·)
        let (e, curSt') ← ensureStaticInitEntry? T bundle sgid curSt unwrittenGids
        entries := entries ++ [e]
        curSt := curSt'
      let some targetEntry := entries.find? (·.gid == gid)
        | throw s!"internal error: target static #{gid} missing from topological order"
      let fnName : FnName := ⟨mkName curSt.nextFnId⟩
      let stReserved : MonoState := {
        curSt with
          nextFnId := curSt.nextFnId + 1
          staticInitAddrs := ((gid, false), fnName) :: curSt.staticInitAddrs
      }
      let flagTmpLoc : LocalName := ⟨mkName 1⟩
      let unitTmpLoc : LocalName := ⟨mkName 2⟩
      let localsMap : SpecMap LocalName Ty :=
        (((SpecMap.empty.insert retLoc rawPtrTy).2.insert flagTmpLoc (.Int u8Ty)).2.insert unitTmpLoc unitTy).2
      let bufPtrExpr : ValueExpr :=
        .Constant (.GlobalPointer { name := targetEntry.bufName, offset := Size.ZERO }) rawPtrTy
      let flagPtrExpr : ValueExpr :=
        .Constant (.GlobalPointer { name := targetEntry.flagName, offset := Size.ZERO }) rawPtrTy
      let lockPtrExpr : ValueExpr :=
        .Constant (.GlobalPointer { name := lockName, offset := Size.ZERO }) rawPtrTy
      let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8Ty)
      let fastRetBb : BbName := ⟨mkName 4⟩
      let slowRetBb : BbName := ⟨mkName 5⟩
      let (pubStartBb, pubBlks, nextId1) :=
        appendPublishAndUnlock (entries.map (·.flagName)) lockName flagTmpLoc unitTmpLoc 6 slowRetBb
      let (initStartBb, initBlks, _) :=
        appendStaticInitChain entries flagTmpLoc nextId1 pubStartBb
      let headerBlks : List (BbName × BasicBlock) := [
        (⟨mkName 0⟩, {
          statements := [.StorageLive flagTmpLoc]
          terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some ⟨mkName 1⟩)
          kind := .Regular
        }),
        (⟨mkName 1⟩, {
          statements := []
          terminator := .Switch (.Load (.Local flagTmpLoc))
            ((SpecMap.empty.insert 2 fastRetBb).2) ⟨mkName 2⟩
          kind := .Regular
        }),
        (⟨mkName 2⟩, {
          statements := []
          terminator := .Intrinsic .AtomicCompareExchange [lockPtrExpr, constU8 0, constU8 1]
            (.Local flagTmpLoc) (some ⟨mkName 3⟩)
          kind := .Regular
        }),
        (⟨mkName 3⟩, {
          statements := []
          terminator := .Switch (.Load (.Local flagTmpLoc))
            ((SpecMap.empty.insert 0 initStartBb).2) ⟨mkName 2⟩
          kind := .Regular
        }),
        (fastRetBb, {
          statements := [.StorageDead flagTmpLoc, .Assign (.Local retLoc) bufPtrExpr]
          terminator := .Return
          kind := .Regular
        }),
        (slowRetBb, {
          statements := [.StorageDead unitTmpLoc, .Assign (.Local retLoc) bufPtrExpr]
          terminator := .Return
          kind := .Regular
        })
      ]
      let blocksMap := (headerBlks ++ initBlks ++ pubBlks).foldl
        (fun acc (k, v) => (acc.insert k v).2) SpecMap.empty
      let fn : Function := {
        locals := localsMap
        args := []
        ret := retLoc
        calling_convention := .Rust
        blocks := blocksMap
        start := ⟨mkName 0⟩
        implicit_writes := true
      }
      return (fnName, { stReserved with functions := (stReserved.functions.insert fnName fn).2 })

def resolveCallee? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) (st : MonoState) : Except String (FnName × MonoState) := do
  match ← resolveCalleeFull? T bundle env callee with
  | .mono key => return internInst st key
  | .dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
    let (fnName, byValRawRecvTy?, st') ←
      internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st
    if byValRawRecvTy?.isSome then
      throw "cannot form function pointer to unsized by-value Self dyn method"
    return (fnName, st')
  | .builtinCopyClone isCloneFrom rSelf => return internBuiltinCopyClone? isCloneFrom rSelf st
  | .staticGlobalGetter gid gTy => return internStaticGlobalGetter? gid gTy st
  | .staticInitAddr gid => internStaticInitAddr? T bundle gid false st
  | .noopDestruct => throw "cannot form function pointer to NoopDestruct callee"

def internSuperVTableGetter? (superVtName : VTableName) (superTraitId : Nat)
    (st : MonoState) : FnName × MonoState :=
  let cacheKey := (superVtName, superTraitId)
  match st.superGetters.find? (fun p => p.1 == cacheKey) with
  | some (_, nm) => (nm, st)
  | none =>
    let fnName : FnName := ⟨mkName st.nextFnId⟩
    let retTy : Ty := .Ptr (.VTablePtr ⟨mkName superTraitId⟩)
    let loc0 : LocalName := ⟨mkName 0⟩
    let bb0 : BbName := ⟨mkName 0⟩
    let b0 : BasicBlock := {
      statements := [.Assign (.Local loc0) (.Constant (.VTablePointer superVtName) retTy)]
      terminator := .Return
      kind := .Regular
    }
    let fn : Function := {
      locals := (SpecMap.empty.insert loc0 retTy).2
      args := []
      ret := loc0
      calling_convention := .Rust
      blocks := (SpecMap.empty.insert bb0 b0).2
      start := bb0
      implicit_writes := true
    }
    (fnName, { st with
      functions := (st.functions.insert fnName fn).2
      nextFnId := st.nextFnId + 1
      superGetters := (cacheKey, fnName) :: st.superGetters
    })

def internDropShimForDestruct? (T : Type) [Target T] (bundle : PolyBundle)
    (traitId : Nat) (rSelf : ResolvedTy) (destructRef : ResolvedTraitRef) (st : MonoState) :
    Except String (FnName × MonoState) := do
  let cacheKey := (traitId, rSelf.ty, destructRef)
  match st.dropShims.find? (fun p => p.1.1 == traitId && p.1.2.1 == rSelf.ty && p.1.2.2.beqExact destructRef) with
  | some (_, nm) => return (nm, st)
  | none =>
    -- Use raw pointers (`*mut dyn Trait` / `*mut Self`) matching Rust's `drop_in_place(*mut T)`
    -- so we do not introduce spurious `&mut` Tree Borrows retags or protectors on drop.
    let dynRawPtrTy : Ty := .Ptr (.Raw (.VTablePointer ⟨mkName traitId⟩))
    let loc0 : LocalName := ⟨mkName 0⟩
    let loc1 : LocalName := ⟨mkName 1⟩
    let bb0 : BbName := ⟨mkName 0⟩
    let mkFn (lmap : SpecMap LocalName Ty) (blks : SpecMap BbName BasicBlock) : Function := {
      locals := lmap
      args := [loc1]
      ret := loc0
      calling_convention := .Rust
      blocks := blks
      start := bb0
      implicit_writes := true
    }
    match destructRef with
    | .NoopDestruct =>
      let fnName : FnName := ⟨mkName st.nextFnId⟩
      let lmap := ((SpecMap.empty.insert loc0 unitTy).2.insert loc1 dynRawPtrTy).2
      let b0 : BasicBlock := {
        statements := [.Validate (.Local loc1) true, .Assign (.Local loc0) (.Tuple [] unitTy)]
        terminator := .Return
        kind := .Regular
      }
      let fn := mkFn lmap (SpecMap.empty.insert bb0 b0).2
      return (fnName, { st with
        functions := (st.functions.insert fnName fn).2
        nextFnId := st.nextFnId + 1
        dropShims := (cacheKey, fnName) :: st.dropShims
      })
    | .Impl destructImplId dTys dConsts dTrs =>
      let destructImpl ← findTraitImpl? bundle destructImplId
      let some (_, methodFun) := destructImpl.methods.find? (fun p => p.1 == 0)
        | throw s!"Destruct TraitImpl `{destructImpl.name}` (#{destructImplId}) missing drop_glue method 0"
      let dEnv : MonoEnv := { tyArgs := dTys, constArgs := dConsts, traitArgs := dTrs }
      let fTys ← methodFun.typeArgs.mapM (resolvePoly? T bundle dEnv · true)
      let fConsts ← methodFun.constArgs.mapM (resolveConstInt? T bundle dEnv)
      let (fTrs, fTrParents) ← resolveTraitRefsWithParents? T bundle dEnv methodFun.traitRefs
      let (dropGlueFn, curSt) := internInst st {
        funId := methodFun.funId
        env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs, traitArgParents := fTrParents }
      }
      let fnName : FnName := ⟨mkName curSt.nextFnId⟩
      let selfRawPtrTy : Ty := .Ptr (.Raw .None)
      let loc2 : LocalName := ⟨mkName 2⟩
      let bb1 : BbName := ⟨mkName 1⟩
      let lmap := (((SpecMap.empty.insert loc0 unitTy).2.insert loc1 dynRawPtrTy).2.insert loc2 selfRawPtrTy).2
      let b0 : BasicBlock := {
        statements := [
          .Validate (.Local loc1) true,
          .StorageLive loc2,
          .Assign (.Local loc2) (.UnOp .GetThinPointer (.Load (.Local loc1)))
        ]
        terminator := .Call (.Constant (.FnPointer dropGlueFn) (.Ptr .FnPtr)) .Rust
          [.ByValue (.Load (.Local loc2))] (.Local loc0) (some bb1) none
        kind := .Regular
      }
      let b1 : BasicBlock := {
        statements := [.StorageDead loc2]
        terminator := .Return
        kind := .Regular
      }
      let blks := ((SpecMap.empty.insert bb0 b0).2.insert bb1 b1).2
      let fn := mkFn lmap blks
      return (fnName, { curSt with
        functions := (curSt.functions.insert fnName fn).2
        nextFnId := curSt.nextFnId + 1
        dropShims := (cacheKey, fnName) :: curSt.dropShims
      })
    | other =>
      throw s!"cannot synthesize drop shim for trait #{traitId} with non-concrete Destruct ref {repr other}"

def internVTableMethodShim? (T : Type) [Target T] (bundle : PolyBundle)
    (td : PolyTraitDecl) (methodId : Nat) (vtEnv : MonoEnv)
    (methodFun : PolyFunRef) (st : MonoState) : Except String (FnName × MonoState) := do
  let some (some msig) := td.methodSigs[methodId]?
    | throw s!"synthesized vtable shim for `{td.name}` (#{td.id}) missing signature for method {methodId}"
  let .mono concreteKey ← resolveCalleeFull? T bundle vtEnv (.Fun methodFun)
    | throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-mono callee"
  let (concreteFn, st1) := internInst st concreteKey
  let pf ← findFun? bundle concreteKey.funId
  let localTyOf (lid : Nat) : Except String PolyTyId :=
    match pf.locals.find? (fun p => p.1 == lid) with
    | some (_, pty) => .ok pty
    | none => .error s!"function `{pf.name}` missing local #{lid}"
  let concreteArgTys ← pf.args.mapM fun lid => do
    resolvePolyTy? T bundle concreteKey.env (← localTyOf lid)
  let concreteRetTy ← resolvePolyTy? T bundle concreteKey.env (← localTyOf pf.ret)
  if msig.inputs.length != concreteArgTys.length then
    throw s!"synthesized vtable shim for `{td.name}` method {methodId}: arity mismatch ({msig.inputs.length} vs {concreteArgTys.length})"
  let some msigRecvId := msig.inputs[0]?
    | throw s!"synthesized vtable shim for `{td.name}` method {methodId}: trait signature has no receiver"
  let some concreteRecvTy := concreteArgTys[0]?
    | throw s!"synthesized vtable shim for `{td.name}` method {methodId}: method `{pf.name}` has no receiver argument"
  let msigRecvDef ← getPolyTy? bundle msigRecvId
  let isSelfTypeVar (id : PolyTyId) : Bool :=
    match getPolyTy? bundle id with
    | .ok (.TypeVar 0 0) => true
    | _ => false
  let dynPi : PointeeInfo := {
    layout := .TraitObject ⟨mkName td.id⟩
    inhabited := true
    unsafe_cells := .TraitObject
    freeze := td.impliedFreeze
    unpin := td.impliedUnpin
  }
  let (dynRecvTy, isByValueSelf) : Ty × Bool ← match msigRecvDef with
    | .Ref rk selfId =>
      if !isSelfTypeVar selfId then
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-Self ref receiver {repr msigRecvDef}"
      match concreteRecvTy with
      | .Ptr (.Ref rk' pi) =>
        if rk' != rk || pi.layout.metaKind != .None then
          throw s!"synthesized vtable shim for `{td.name}` method {methodId}: mismatched concrete ref receiver {repr concreteRecvTy}"
        pure (.Ptr (.Ref rk dynPi), false)
      | other =>
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: expected ref receiver, got {repr other}"
    | .Box selfId _ =>
      if !isSelfTypeVar selfId then
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-Self Box receiver {repr msigRecvDef}"
      match concreteRecvTy with
      | .Ptr (.Box pi) =>
        if pi.layout.metaKind != .None then
          throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-thin concrete Box receiver {repr concreteRecvTy}"
        pure (.Ptr (.Box dynPi), false)
      | other =>
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: expected Box receiver, got {repr other}"
    | .RawPtr selfId =>
      if !isSelfTypeVar selfId then
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: non-Self raw ptr receiver {repr msigRecvDef}"
      match concreteRecvTy with
      | .Ptr (.Raw .None) =>
        pure (.Ptr (.Raw (.VTablePointer ⟨mkName td.id⟩)), false)
      | other =>
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: expected thin raw ptr receiver, got {repr other}"
    | .TypeVar 0 0 =>
      if concreteRecvTy.metaKind != .None then
        throw s!"synthesized vtable shim for `{td.name}` method {methodId}: unsized by-value Self receiver {repr concreteRecvTy}"
      -- By-value `self: Self` dyn methods (e.g. `FnOnce::call_once`) receive `*mut dyn Trait`
      -- in the vtable ABI and move out of `*(target_self as *mut Self)`.
      pure (.Ptr (.Raw (.VTablePointer ⟨mkName td.id⟩)), true)
    | other =>
      throw s!"synthesized vtable shim for `{td.name}` method {methodId}: unsupported trait receiver shape {repr other}"
  let shimAbi := msig.abi
  let cacheKey := (td.id, concreteFn, dynRecvTy, shimAbi, isByValueSelf)
  match st1.vtableMethodShims.find? (fun p => p.1 == cacheKey) with
  | some (_, nm) => return (nm, st1)
  | none =>
    let fnName : FnName := ⟨mkName st1.nextFnId⟩
    let shimArgTys : List Ty := dynRecvTy :: concreteArgTys.drop 1
    let mut localsMap : SpecMap LocalName Ty := SpecMap.empty
    localsMap := (localsMap.insert ⟨mkName 0⟩ concreteRetTy).2
    let mut argLocs : List LocalName := []
    for (aty, idx) in shimArgTys.zipIdx do
      let loc : LocalName := ⟨mkName (idx + 1)⟩
      localsMap := (localsMap.insert loc aty).2
      argLocs := argLocs ++ [loc]
    let recvArg : ArgumentExpr :=
      if isByValueSelf then
        ArgumentExpr.InPlace (.Deref (.UnOp .GetThinPointer (.Load (.Local ⟨mkName 1⟩))) concreteRecvTy)
      else
        ArgumentExpr.ByValue (.UnOp (.Cast (.Transmute concreteRecvTy))
          (.UnOp .GetThinPointer (.Load (.Local ⟨mkName 1⟩))))
    let callArgs : List ArgumentExpr :=
      recvArg :: (argLocs.drop 1).map fun l => ArgumentExpr.InPlace (.Local l)
    let bb0 : BasicBlock := {
      statements := argLocs.map fun l => .Validate (.Local l) true
      terminator := .Call (.Constant (.FnPointer concreteFn) (.Ptr .FnPtr))
        pf.callingConvention callArgs (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
      kind := .Regular
    }
    let bb1 : BasicBlock := {
      statements := []
      terminator := .Return
      kind := .Regular
    }
    let blocksMap := ((SpecMap.empty.insert ⟨mkName 0⟩ bb0).2.insert ⟨mkName 1⟩ bb1).2
    let fn : Function := {
      locals := localsMap
      args := argLocs
      ret := ⟨mkName 0⟩
      calling_convention := shimAbi
      blocks := blocksMap
      start := ⟨mkName 0⟩
      implicit_writes := pf.implicitWrites
    }
    return (fnName, { st1 with
      functions := (st1.functions.insert fnName fn).2
      nextFnId := st1.nextFnId + 1
      vtableMethodShims := (cacheKey, fnName) :: st1.vtableMethodShims
    })

def internBuiltinSizedVTable? (T : Type) [Target T] (bundle : PolyBundle) (traitId : Nat)
    (rSelf : ResolvedTy) (selfDestructRef? : Option ResolvedTraitRef := none) (st : MonoState) :
    Except String (VTableName × MonoState) := do
  let pi := rSelf.pointee
  let key := (traitId, pi, selfDestructRef?)
  let optTrBeqExact : Option ResolvedTraitRef → Option ResolvedTraitRef → Bool
    | some a, some b => a.beqExact b
    | none, none => true
    | _, _ => false
  match st.builtinSizedVTables.find? (fun p => p.1.1 == traitId && p.1.2.1 == pi && optTrBeqExact p.1.2.2 selfDestructRef?) with
  | some (_, nm) => return (nm, st)
  | none =>
    let (.Sized sz al) := pi.layout
      | throw s!"builtin VTable for trait #{traitId} self type is not sized"
    let (.Sized cells) := pi.unsafe_cells
      | throw s!"builtin VTable for trait #{traitId} self type has non-sized UnsafeCell strategy"
    let td ← findTraitDecl? bundle traitId
    let vtName : VTableName := ⟨mkName st.nextVTableId⟩
    let mut curSt : MonoState := {
      st with
        builtinSizedVTables := (key, vtName) :: st.builtinSizedVTables
        nextVTableId := st.nextVTableId + 1
    }
    let slots := td.vtableMethodSlots.getD (List.range td.methods.length)
    let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
    for slotIdx in slots do
      if td.dropSlot? == some slotIdx then
        let some dRef := selfDestructRef?
          | throw s!"builtin VTable `{td.name}` (#{traitId}) missing Self: Destruct proof for slot {slotIdx}"
        let (fnName, nxtSt) ← internDropShimForDestruct? T bundle traitId rSelf dRef curSt
        curSt := nxtSt
        methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
      else
        throw s!"builtin VTable `{td.name}` (#{traitId}) cannot synthesize slot {slotIdx}"
    let vtable : VTable := {
      trait_name := ⟨mkName traitId⟩
      size := sz
      align := al
      cells
      methods := methodsMap
    }
    return (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })

mutual
  def internVTable? (T : Type) [Target T] (bundle : PolyBundle)
      (globalId : Nat) (vtEnv : MonoEnv) (st : MonoState) (fuel : Nat := 32) :
      Except String (VTableName × MonoState) := do
    match fuel with
    | 0 => throw s!"internVTable? fuel exhausted on global #{globalId}"
    | fuel' + 1 =>
      let key : VTableMonoKey := { globalId, env := vtEnv }
      match st.vtableAssigned.find? (fun p => p.1 == key) with
      | some (_, nm) => return (nm, st)
      | none =>
        let vt ← findVTableDecl? bundle globalId
        let rSelf ← resolvePoly? T bundle vtEnv vt.selfTy true
        let (.Sized sz al) := rSelf.pointee.layout
          | throw s!"VTable `{vt.name}` (#{vt.id}) self type is not sized"
        let (.Sized cells) := rSelf.pointee.unsafe_cells
          | throw s!"VTable `{vt.name}` (#{vt.id}) self type has non-sized UnsafeCell strategy"
        let selfDestructRef? ← do
          let timpl? := bundle.traitImpls.find? fun ti =>
            ti.vtableGlobalId == some globalId &&
            ti.numTypeVars == vt.numTypeVars &&
            ti.numConstVars == vt.numConstVars &&
            ti.numTraitClauses == vt.numTraitClauses
          match timpl? with
          | some timpl =>
            let td ← findTraitDecl? bundle vt.traitId
            match td.selfDestructClauseIdx? with
            | some dIdx =>
              match timpl.impliedTraitRefs[dIdx]? with
              | some dTrId => pure (some (← resolveTraitRef? T bundle vtEnv dTrId))
              | none => pure none
            | none => pure none
          | none => pure none
        let vtName : VTableName := ⟨mkName st.nextVTableId⟩
        let mut curSt : MonoState := {
          st with
            vtableAssigned := (key, vtName) :: st.vtableAssigned
            nextVTableId := st.nextVTableId + 1
        }
        let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
        for (slotIdx, mFun) in vt.methods do
          let (fnName, nxtSt) ← resolveCallee? T bundle vtEnv (.Fun mFun) curSt
          curSt := nxtSt
          methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
        for ss in vt.superSlots do
          let (superVtName, nxtSt) ← match ss.target with
            | .Global gid tArgs cArgs trArgs =>
              let sTys ← tArgs.mapM (resolvePoly? T bundle vtEnv · true)
              let sConsts ← cArgs.mapM (resolveConstInt? T bundle vtEnv)
              let (sTrs, sTrParents) ← resolveTraitRefsWithParents? T bundle vtEnv trArgs
              let subEnv : MonoEnv := {
                tyArgs := sTys, constArgs := sConsts, traitArgs := sTrs, traitArgParents := sTrParents
              }
              internVTable? T bundle gid subEnv curSt fuel'
            | .TraitRef trId =>
              match ← resolveTraitRef? T bundle vtEnv trId with
              | .Impl sImplId sImplTys sImplConsts sImplTrs =>
                let sTimpl ← findTraitImpl? bundle sImplId
                let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
                match sTimpl.vtableGlobalId with
                | some sVtGid => internVTable? T bundle sVtGid sEnv curSt fuel'
                | none => internSynthesizedVTable? T bundle sImplId sEnv curSt fuel'
              | .Builtin sTid _ _ =>
                internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? curSt
              | other =>
                throw s!"supertrait slot {ss.slotIdx} of VTable `{vt.name}` resolved to {repr other}"
          curSt := nxtSt
          let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName ss.superTraitId curSt
          curSt := nxtSt2
          methodsMap := (methodsMap.insert ⟨mkName ss.slotIdx⟩ getterFn).2
        let vtable : VTable := {
          trait_name := ⟨mkName vt.traitId⟩
          size := sz
          align := al
          cells
          methods := methodsMap
        }
        return (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })

  def internSynthesizedVTable? (T : Type) [Target T] (bundle : PolyBundle)
      (implId : Nat) (vtEnv : MonoEnv) (st : MonoState) (fuel : Nat := 32) :
      Except String (VTableName × MonoState) := do
    match fuel with
    | 0 => throw s!"internSynthesizedVTable? fuel exhausted on TraitImpl #{implId}"
    | fuel' + 1 =>
      let key := (implId, vtEnv)
      match st.synthVTables.find? (fun p => p.1 == key) with
      | some (_, nm) => return (nm, st)
      | none =>
        let timpl ← findTraitImpl? bundle implId
        let td ← findTraitDecl? bundle timpl.traitId
        let some selfPolyTy := timpl.implTypeArgs[0]?
          | throw s!"TraitImpl `{timpl.name}` (#{implId}) has no self type for synthesized vtable"
        let rSelf ← resolvePoly? T bundle vtEnv selfPolyTy true
        let (.Sized sz al) := rSelf.pointee.layout
          | throw s!"TraitImpl `{timpl.name}` (#{implId}) self type is not sized for synthesized vtable"
        let (.Sized cells) := rSelf.pointee.unsafe_cells
          | throw s!"TraitImpl `{timpl.name}` (#{implId}) self type has non-sized UnsafeCell strategy"
        let selfDestructRef? ← match td.selfDestructClauseIdx? with
          | some dIdx =>
            match timpl.impliedTraitRefs[dIdx]? with
            | some dTrId => pure (some (← resolveTraitRef? T bundle vtEnv dTrId))
            | none =>
              throw s!"TraitImpl `{timpl.name}` (#{implId}) missing implied trait ref {dIdx} for Self: Destruct"
          | none => pure none
        let vtName : VTableName := ⟨mkName st.nextVTableId⟩
        let mut curSt : MonoState := {
          st with
            synthVTables := (key, vtName) :: st.synthVTables
            nextVTableId := st.nextVTableId + 1
        }
        let slots := td.vtableMethodSlots.getD (List.range td.methods.length)
        let mut methodsMap : SpecMap TraitMethodName FnName := SpecMap.empty
        for slotIdx in slots do
          let fnName ←
            match td.vtableMethodMap.find? (fun p => p.2 == slotIdx) with
            | some (methodId, _) =>
              let some (_, methodFun) := timpl.methods.find? (fun p => p.1 == methodId)
                | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method {methodId} for vtable slot {slotIdx}"
              let (nm, nxtSt) ← internVTableMethodShim? T bundle td methodId vtEnv methodFun curSt
              curSt := nxtSt
              pure nm
            | none =>
              if td.vtableMethodSlots.isNone then
                let some (_, methodFun) := timpl.methods.find? (fun p => p.1 == slotIdx)
                  | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method {slotIdx} for synthesized vtable"
                let (nm, nxtSt) ← internVTableMethodShim? T bundle td slotIdx vtEnv methodFun curSt
                curSt := nxtSt
                pure nm
              else if td.dropSlot? == some slotIdx then
                let some dRef := selfDestructRef?
                  | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing Self: Destruct proof for vtable slot {slotIdx}"
                let (nm, nxtSt) ← internDropShimForDestruct? T bundle td.id rSelf dRef curSt
                curSt := nxtSt
                pure nm
              else if let some (_, impIdx, superTraitId) := td.superTraitSlots.find? (fun p => p.1 == slotIdx) then
                let some superTrId := timpl.impliedTraitRefs[impIdx]?
                  | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing implied trait ref {impIdx} for supertrait slot {slotIdx}"
                let (superVtName, nxtSt) ← match ← resolveTraitRef? T bundle vtEnv superTrId with
                  | .Impl sImplId sImplTys sImplConsts sImplTrs =>
                    let sTimpl ← findTraitImpl? bundle sImplId
                    let sEnv : MonoEnv := { tyArgs := sImplTys, constArgs := sImplConsts, traitArgs := sImplTrs }
                    match sTimpl.vtableGlobalId with
                    | some sVtGid => internVTable? T bundle sVtGid sEnv curSt fuel'
                    | none => internSynthesizedVTable? T bundle sImplId sEnv curSt fuel'
                  | .Builtin sTid _ _ =>
                    internBuiltinSizedVTable? T bundle sTid rSelf selfDestructRef? curSt
                  | other =>
                    throw s!"TraitImpl `{timpl.name}` (#{implId}) supertrait slot {slotIdx} resolved to {repr other}"
                curSt := nxtSt
                let (getterFn, nxtSt2) := internSuperVTableGetter? superVtName superTraitId curSt
                curSt := nxtSt2
                pure getterFn
              else
                throw s!"TraitImpl `{timpl.name}` (#{implId}) missing method for vtable slot {slotIdx}"
          methodsMap := (methodsMap.insert ⟨mkName slotIdx⟩ fnName).2
        let vtable : VTable := {
          trait_name := ⟨mkName td.id⟩
          size := sz
          align := al
          cells
          methods := methodsMap
        }
        return (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })
end

def variantDiscriminant? (bundle : PolyBundle) (adtId variantIdx : Nat) :
    Except String Int := do
  let adt ← findAdt? bundle adtId
  match adt.kind with
  | .Enum variants =>
    match variants[variantIdx]? with
    | some (_, disc, _) => return disc
    | none => throw s!"invalid variant index {variantIdx} for enum {adt.name}"
  | _ => throw s!"expected enum ADT {adt.name} (#{adtId})"

def u8IntTy : IntType :=
  { signed := .Unsigned, size := Specr.Size.fromBytesConst 1 }

def lowerUnOpExpr? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (op : PolyUnOp) (mOperand : ValueExpr) : Except String ValueExpr := do
  match op with
  | .Int iop => return .UnOp (.Int iop) mOperand
  | .BoolNot => return .BinOp (.Rel .Eq) mOperand (.Constant (.Bool false) .Bool)
  | .Cast (.IntToInt it) => return .UnOp (.Cast (.IntToInt it)) mOperand
  | .Cast (.Transmute pty) =>
    return .UnOp (.Cast (.Transmute (← resolvePolyTy? T bundle env pty))) mOperand
  | .Cast (.RawPtrCast srcPointee destPty) =>
    let srcMk ← resolveMetaKind? T bundle env srcPointee
    let destTy ← resolvePolyTy? T bundle env destPty
    if srcMk != .None && destTy == .Ptr (.Raw .None) then
      return .UnOp .GetThinPointer mOperand
    else
      return .UnOp (.Cast (.Transmute destTy)) mOperand
  | .GetThinPointer => return .UnOp .GetThinPointer mOperand
  | .GetMetadata => return .UnOp .GetMetadata mOperand
  | .GetUserMetadata destPty =>
    let destTy ← resolvePolyTy? T bundle env destPty
    if destTy == .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull then
      return .UnOp (.Cast (.Transmute destTy)) (.UnOp .GetMetadata mOperand)
    else
      return .UnOp .GetMetadata mOperand
  | .VTableMethodLookup methodId => return .UnOp (.VTableMethodLookup ⟨mkName methodId⟩) mOperand
  | .ComputeSize pty => return .UnOp (.ComputeSize (← resolvePolyTy? T bundle env pty)) mOperand
  | .ComputeAlign pty => return .UnOp (.ComputeAlign (← resolvePolyTy? T bundle env pty)) mOperand

def lowerBinOpExpr? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (op : PolyBinOp) (mLeft mRight : ValueExpr) : Except String ValueExpr := do
  match op with
  | .Int iop => return .BinOp (.Int iop) mLeft mRight
  | .IntWithOverflow iop => return .BinOp (.IntWithOverflow iop) mLeft mRight
  | .BoolXor => return .BinOp (.Rel .Ne) mLeft mRight
  | .BoolBitAnd =>
    let lU8 : ValueExpr := .UnOp (.Cast (.Transmute (.Int u8IntTy))) mLeft
    let rU8 : ValueExpr := .UnOp (.Cast (.Transmute (.Int u8IntTy))) mRight
    return .UnOp (.Cast (.Transmute .Bool)) (.BinOp (.Int .BitAnd) lU8 rU8)
  | .BoolBitOr =>
    let lU8 : ValueExpr := .UnOp (.Cast (.Transmute (.Int u8IntTy))) mLeft
    let rU8 : ValueExpr := .UnOp (.Cast (.Transmute (.Int u8IntTy))) mRight
    return .UnOp (.Cast (.Transmute .Bool)) (.BinOp (.Int .BitOr) lU8 rU8)
  | .Rel rop => return .BinOp (.Rel rop) mLeft mRight
  | .PtrOffset inbounds => return .BinOp (.PtrOffset inbounds) mLeft mRight
  | .PtrOffsetFrom inbounds nonneg => return .BinOp (.PtrOffsetFrom inbounds nonneg) mLeft mRight
  | .ConstructWidePointer pty fromUserMeta =>
    match ← resolvePolyTy? T bundle env pty with
    | .Ptr pt =>
      let rightExpr :=
        if fromUserMeta then
          match pt.metaKind with
          | .VTablePointer tid => .UnOp (.Cast (.Transmute (.Ptr (.VTablePtr tid)))) mRight
          | _ => mRight
        else mRight
      return .BinOp (.ConstructWidePointer pt) mLeft rightExpr
    | other => throw s!"ConstructWidePointer expected PtrType, got {repr other}"

def lowerConst? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (c : PolyConst) (expectedTy : Ty) (st : MonoState) :
    Except String (ValueExpr × MonoState) := do
  match c with
  | .Bool b => return (.Constant (.Bool b) .Bool, st)
  | .Int v _ =>
    match expectedTy with
    | .PatternedPrim _ _ =>
      let innerTy : IntType := match expectedTy with
        | .PatternedPrim (.Int it) _ => it
        | _ => { signed := .Unsigned, size := Specr.Size.fromBytesConst 4 }
      let innerExpr : ValueExpr := .Constant (.Int v) (.Int innerTy)
      return (.UnOp (.Cast (.Transmute expectedTy)) innerExpr, st)
    | _ => return (.Constant (.Int v) expectedTy, st)
  | .Var depth vid =>
    if depth != 0 then throw s!"non-zero depth {depth} for ConstVar"
    match env.constArgs[vid]? with
    | some n =>
      match expectedTy with
      | .Bool => return (.Constant (.Bool (n != 0)) .Bool, st)
      | .PatternedPrim _ _ =>
        let innerTy : IntType := match expectedTy with
          | .PatternedPrim (.Int it) _ => it
          | _ => { signed := .Unsigned, size := Specr.Size.fromBytesConst 4 }
        return (.UnOp (.Cast (.Transmute expectedTy)) (.Constant (.Int n) (.Int innerTy)), st)
      | _ => return (.Constant (.Int n) expectedTy, st)
    | none => throw s!"missing ConstVar {vid}"
  | .SizeOf pty =>
    let sz ← resolveConstInt? T bundle env (.SizeOf pty)
    return (.Constant (.Int sz) expectedTy, st)
  | .AlignOf pty =>
    let al ← resolveConstInt? T bundle env (.AlignOf pty)
    return (.Constant (.Int al) expectedTy, st)
  | .OffsetOf adtTy variantIdx? fieldIdx =>
    let off ← resolveConstInt? T bundle env (.OffsetOf adtTy variantIdx? fieldIdx)
    return (.Constant (.Int off) expectedTy, st)
  | .TypeId _ =>
    throw "out-of-scope: type-id: unsupported Const::TypeId (non-injective after type erasure)"
  | .FnPtr funId tArgs cArgs trArgs =>
    let (fnName, st') ← resolveCallee? T bundle env (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) st
    return (.Constant (.FnPointer fnName) expectedTy, st')
  | .TraitFnPtr tr mid tArgs cArgs trArgs selfTy? =>
    let (fnName, st') ← resolveCallee? T bundle env (.Trait tr mid tArgs cArgs trArgs selfTy?) st
    return (.Constant (.FnPointer fnName) expectedTy, st')
  | .PtrNoProvenance addr =>
    return (.Constant (.PointerWithoutProvenance addr) expectedTy, st)
  | .GlobalRef declId _ _ =>
    if let some g := bundle.globals.find? (·.id == declId) then
      if g.isThreadLocal then
        throw s!"out-of-scope: thread-local: static `{g.name}` (#{g.id})"
    if expectedTy.metaKind != .None then
      throw s!"cannot load unsized GlobalRef #{declId} at type {repr expectedTy}"
    let ptrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := ⟨mkName declId⟩, offset := Size.ZERO }) (.Ptr (.Raw .None))
    return (.Load (.Deref ptrExpr expectedTy), markGlobalUsed st declId)
  | .VTablePtr globalId _ tArgs cArgs trArgs =>
    let rTys ← tArgs.mapM (resolvePoly? T bundle env · true)
    let mConsts ← cArgs.mapM (resolveConstInt? T bundle env)
    let (rTrs, rTrParents) ← resolveTraitRefsWithParents? T bundle env trArgs
    let vtEnv : MonoEnv := {
      tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs, traitArgParents := rTrParents
    }
    let (vtName, st') ← internVTable? T bundle globalId vtEnv st
    return (.Constant (.VTablePointer vtName) expectedTy, st')
  | .TraitVTablePtr trId _ =>
    let resolvedRef ← resolveTraitRef? T bundle env trId
    match resolvedRef with
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findTraitImpl? bundle implId
      let vtEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
      let (vtName, st') ←
        match timpl.vtableGlobalId with
        | some vtGid => internVTable? T bundle vtGid vtEnv st
        | none => internSynthesizedVTable? T bundle implId vtEnv st
      return (.Constant (.VTablePointer vtName) expectedTy, st')
    | .UnsupportedDynAssocBound tid =>
      throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
    | other => throw s!"cannot resolve TraitVTablePtr for non-concrete TraitRef {repr other}"
  | .TraitConst trId cid =>
    let resolvedRef ← resolveTraitRef? T bundle env trId
    match resolvedRef with
    | .Impl implId implTys _ _ =>
      let timpl ← findTraitImpl? bundle implId
      let some (_, gref) := timpl.consts.find? (fun p => p.1 == cid)
        | throw s!"TraitImpl `{timpl.name}` (#{implId}) missing associated const {cid}"
      let some g := bundle.globals.find? (·.id == gref.declId)
        | throw s!"missing TraitConst global {gref.declId}"
      if g.bytes.isNone then
        match if g.isLocal || !g.isStdSizedTypeProp then none else evalSizedTypePropInt? T g.name implTys expectedTy with
        | some n =>
          if expectedTy == .Bool then
            return (.Constant (.Bool (n != 0)) .Bool, st)
          else
            return (.Constant (.Int n) expectedTy, st)
        | none => throw s!"TraitConst global `{g.name}` (#{g.id}) has no static bytes"
      if expectedTy.metaKind != .None then
        throw s!"cannot load unsized TraitConst global `{g.name}` (#{g.id}) at type {repr expectedTy}"
      let ptrExpr : ValueExpr := .Constant (.GlobalPointer { name := ⟨mkName gref.declId⟩, offset := Size.ZERO }) (.Ptr (.Raw .None))
      return (.Load (.Deref ptrExpr expectedTy), markGlobalUsed st gref.declId)
    | .UnsupportedDynAssocBound tid =>
      throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
    | other => throw s!"cannot resolve TraitConst for non-concrete TraitRef {repr other}"
  | .Unsupported msg => throw s!"unsupported PolyConst: {msg}"

mutual
  /-- Lower a `PolyPlaceExpr`, tracking its `PointeeOnlyTree` (`R15-H3`, `R16-H1`). Only `AddrOf`
      passes `allowPointeeOnly := true` (allowing reborrowing / taking a raw pointer to `*self` or
      `&s[i]` without ever loading/storing/mentioning the placeholder value); projecting `.Field`
      or `.Downcast` through a `pointeeOnly` place (including after `.Index` on `[PointeeOnly; 0]`
      nested inside structs, tuples, unions, aliases, or enums) is always rejected because
      placeholder types do not preserve field offsets or enum layout. -/
  def lowerPlaceCore? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (p : PolyPlaceExpr) (st : MonoState)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (allowPointeeOnly : Bool := false)
      (localTrees : List (Nat × PointeeOnlyTree) := []) :
      Except String (PlaceExpr × PointeeOnlyTree × MonoState) := do
    match p with
    | .Local id =>
      let tree := (localTrees.find? (·.1 == id)).map Prod.snd |>.getD .plain
      match promotedSubs.find? (·.1 == id) with
      | some (_, bufName, pointeeTy) =>
        let ptrExpr : ValueExpr := .Constant (.GlobalPointer { name := bufName, offset := Size.ZERO }) (.Ptr (.Raw .None))
        return (.Deref ptrExpr pointeeTy, tree, st)
      | none => return (.Local ⟨mkName id⟩, tree, st)
    | .Global declId _ _ =>
      let some g := bundle.globals.find? (·.id == declId)
        | throw s!"missing global {declId}"
      if g.isThreadLocal then
        throw s!"out-of-scope: thread-local: static `{g.name}` (#{g.id})"
      let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
      let gRes ← resolvePoly? T bundle emptyEnv g.ty false
      let gty := gRes.ty
      let thinPtrExpr : ValueExpr :=
        .Constant (.GlobalPointer { name := ⟨mkName declId⟩, offset := Size.ZERO }) (.Ptr (.Raw .None))
      match gty.metaKind with
      | .None =>
        return (.Deref thinPtrExpr gty, gRes.poTree, markGlobalUsed st declId)
      | mk =>
        let some pm := g.ptrMetadata?
          | throw s!"unsized global `{g.name}` (#{declId}) missing ptr_metadata for {repr mk}"
        let metaTy := mk.ty T
        let (metaVal, st1) ← lowerConst? T bundle emptyEnv pm metaTy st
        let widePtr : ValueExpr :=
          .BinOp (.ConstructWidePointer (.Raw mk)) thinPtrExpr metaVal
        return (.Deref widePtr gty, gRes.poTree, markGlobalUsed st1 declId)
    | .Deref operand ty =>
      let (opExpr, st') ← lowerValue? T bundle env operand st promotedSubs noRetagLocals localTrees
      let r ← resolvePoly? T bundle env ty allowPointeeOnly
      return (.Deref opExpr r.ty, r.poTree, st')
    | .Field root field =>
      let (mRoot, rootTree, st') ← lowerPlaceCore? T bundle env root st promotedSubs noRetagLocals allowPointeeOnly localTrees
      let nextTree ← match rootTree with
        | .plain => pure .plain
        | .fields fs => pure (fs[field]?.getD .plain)
        | .variants [(_, fs)] => pure (fs[field]?.getD .plain)
        | _ => throw "cannot project field of pointee-only placeholder"
      if nextTree == .pointeeOnly && !allowPointeeOnly then
        throw "cannot access pointee-only placeholder field by value"
      return (.Field mRoot (Int.ofNat field), nextTree, st')
    | .Index root index =>
      let (mRoot, rootTree, st1) ← lowerPlaceCore? T bundle env root st promotedSubs noRetagLocals allowPointeeOnly localTrees
      let (mIdx, st2) ← lowerValue? T bundle env index st1 promotedSubs noRetagLocals localTrees
      let nextTree : PointeeOnlyTree := match rootTree with
        | .plain => .plain
        | .pointeeOnly => .pointeeOnly
        | .array elem => elem
        | _ => .pointeeOnly
      if nextTree == .pointeeOnly && !allowPointeeOnly then
        throw "cannot index into array/slice of pointee-only placeholder by value"
      return (.Index mRoot mIdx, nextTree, st2)
    | .Downcast root adtId variantIdx =>
      let (mRoot, rootTree, st') ← lowerPlaceCore? T bundle env root st promotedSubs noRetagLocals allowPointeeOnly localTrees
      let disc ← variantDiscriminant? bundle adtId variantIdx
      let nextTree ← match rootTree with
        | .plain => pure .plain
        | .variants vs =>
          match vs.find? (·.1 == disc) with
          | some (_, fs) => pure (PointeeOnlyTree.mkFields fs)
          | none => pure .plain
        | _ => throw "cannot downcast pointee-only placeholder"
      return (.Downcast mRoot disc, nextTree, st')
  termination_by structural p

  def lowerValueList? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (vs : List PolyValueExpr) (st : MonoState)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (localTrees : List (Nat × PointeeOnlyTree) := []) :
      Except String (List ValueExpr × MonoState) := do
    match vs with
    | [] => return ([], st)
    | v :: rest => do
      let (mv, st1) ← lowerValue? T bundle env v st promotedSubs noRetagLocals localTrees
      let (mRest, st2) ← lowerValueList? T bundle env rest st1 promotedSubs noRetagLocals localTrees
      return (mv :: mRest, st2)
  termination_by structural vs

  def lowerValue? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (v : PolyValueExpr) (st : MonoState)
      (promotedSubs : List (Nat × GlobalName × Ty) := [])
      (noRetagLocals : Std.HashSet Nat := {})
      (localTrees : List (Nat × PointeeOnlyTree) := []) :
      Except String (ValueExpr × MonoState) := do
    match v with
    | .Constant c pty =>
      let mTy ← resolvePolyTy? T bundle env pty
      match mTy, c with
      | .Enum variants _ _ _ _, .Int disc _ =>
        match variants.get disc with
        | some var => return (.Variant disc (.Tuple [] var.ty) mTy, st)
        | none => throw s!"invalid enum constant discriminant {disc} in {repr mTy}"
      | .Enum variants _ _ _ _, .Var depth vid =>
        if depth != 0 then throw s!"non-zero depth {depth} for ConstVar"
        match env.constArgs[vid]? with
        | some disc =>
          match variants.get disc with
          | some var => return (.Variant disc (.Tuple [] var.ty) mTy, st)
          | none => throw s!"invalid enum constant discriminant {disc} in {repr mTy}"
        | none => throw s!"missing ConstVar {vid}"
      | .Tuple [] _ _, .Int _ _ | .Tuple [] _ _, .Var _ _ =>
        return (.Tuple [] mTy, st)
      | _, _ => lowerConst? T bundle env c mTy st
    | .Tuple elems pty =>
      let mTy ← resolvePolyTy? T bundle env pty
      let (mElems, st') ← lowerValueList? T bundle env elems st promotedSubs noRetagLocals localTrees
      return (.Tuple mElems mTy, st')
    | .Repeat val count pty =>
      let mTy ← resolvePolyTy? T bundle env pty
      let n ← resolveConstInt? T bundle env count
      if n < 0 then throw s!"negative Repeat count {n}"
      let (mVal, st') ← lowerValue? T bundle env val st promotedSubs noRetagLocals localTrees
      return (.Tuple (List.replicate n.toNat mVal) mTy, st')
    | .Union field expr unionTy =>
      let mTy ← resolvePolyTy? T bundle env unionTy
      let (mExpr, st') ← lowerValue? T bundle env expr st promotedSubs noRetagLocals localTrees
      return (.Union (Int.ofNat field) mExpr mTy, st')
    | .Variant adtId variantIdx data enumTy =>
      let mEnumTy ← resolvePolyTy? T bundle env enumTy
      let disc ← variantDiscriminant? bundle adtId variantIdx
      let variantTy ← match mEnumTy with
        | .Enum variants _ _ _ _ =>
          match variants.get disc with
          | some var => pure var.ty
          | none => throw s!"missing variant discriminant {disc} in lowered enum"
        | _ => throw s!"expected Enum type for Variant, got {repr mEnumTy}"
      let (mData, st') ← match data with
        | .Tuple elems _ =>
          let (mElems, st1) ← lowerValueList? T bundle env elems st promotedSubs noRetagLocals localTrees
          pure (.Tuple mElems variantTy, st1)
        | other => lowerValue? T bundle env other st promotedSubs noRetagLocals localTrees
      return (.Variant disc mData mEnumTy, st')
    | .GetDiscriminant place placeTy? =>
      let (mPlace, _, st') ← lowerPlaceCore? T bundle env place st promotedSubs noRetagLocals false localTrees
      let isEnum : Bool ← match placeTy? with
        | some ptId =>
          let mPt ← resolvePolyTy? T bundle env ptId
          pure (match mPt with | .Enum .. => true | _ => false)
        | none => pure true
      if isEnum then
        return (.GetDiscriminant mPlace, st')
      else
        -- Rust MIR `Rvalue::Discriminant` on any non-enum `Sized` type yields `0u8` (`R18-H5`).
        return (.Constant (.Int 0) (.Int { signed := .Unsigned, size := ⟨1⟩ }), st')
    | .Load place =>
      let (mPlace, _, st') ← lowerPlaceCore? T bundle env place st promotedSubs noRetagLocals false localTrees
      return (.Load mPlace, st')
    | .AddrOf target ptrTy =>
      let (mTarget, _, st') ← lowerPlaceCore? T bundle env target st promotedSubs noRetagLocals true localTrees
      let mPtrTy ← resolvePolyTy? T bundle env ptrTy
      match mPtrTy with
      | .Ptr pt =>
        if pt.safePointee.isSome && !noRetagLocals.isEmpty && polyPlaceMentionsAny noRetagLocals target then
          return (.UnOp (.Cast (.Transmute (.Ptr pt))) (.AddrOf mTarget (.Raw pt.metaKind)), st')
        else
          return (.AddrOf mTarget pt, st')
      | _ => throw s!"AddrOf expected PtrType, got {repr mPtrTy}"
    | .UnOp op operand =>
      let (mOperand, st') ← lowerValue? T bundle env operand st promotedSubs noRetagLocals localTrees
      let res ← lowerUnOpExpr? T bundle env op mOperand
      return (res, st')
    | .BinOp op left right =>
      let (mLeft, st1) ← lowerValue? T bundle env left st promotedSubs noRetagLocals localTrees
      let (mRight, st2) ← lowerValue? T bundle env right st1 promotedSubs noRetagLocals localTrees
      let res ← lowerBinOpExpr? T bundle env op mLeft mRight
      return (res, st2)
    | .SizeOf pty =>
      let sz ← resolveConstInt? T bundle env (.SizeOf pty)
      return (.Constant (.Int sz) (.Int (IntType.usizeTy T)), st)
    | .AlignOf pty =>
      let al ← resolveConstInt? T bundle env (.AlignOf pty)
      return (.Constant (.Int al) (.Int (IntType.usizeTy T)), st)
  termination_by structural v
end

def lowerPlace? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (p : PolyPlaceExpr) (st : MonoState)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := []) :
    Except String (PlaceExpr × MonoState) := do
  let (mp, _, st') ← lowerPlaceCore? T bundle env p st promotedSubs noRetagLocals false localTrees
  return (mp, st')

def lowerStmt? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (stmt : PolyStatement) (st : MonoState)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := []) :
    Except String (Statement × MonoState) := do
  match stmt with
  | .Assign dest src =>
    let (mDest, st1) ← lowerPlace? T bundle env dest st promotedSubs noRetagLocals localTrees
    let (mSrc, st2) ← lowerValue? T bundle env src st1 promotedSubs noRetagLocals localTrees
    return (.Assign mDest mSrc, st2)
  | .PlaceMention p =>
    let (mP, st') ← lowerPlace? T bundle env p st promotedSubs noRetagLocals localTrees
    return (.PlaceMention mP, st')
  | .SetDiscriminant dest adtId variantIdx =>
    let (mDest, st') ← lowerPlace? T bundle env dest st promotedSubs noRetagLocals localTrees
    let disc ← variantDiscriminant? bundle adtId variantIdx
    return (.SetDiscriminant mDest disc, st')
  | .Validate p fnEntry =>
    let (mP, st') ← lowerPlace? T bundle env p st promotedSubs noRetagLocals localTrees
    return (.Validate mP fnEntry, st')
  | .Deinit p =>
    let (mP, st') ← lowerPlace? T bundle env p st promotedSubs noRetagLocals localTrees
    return (.Deinit mP, st')
  | .StorageLive loc => return (.StorageLive ⟨mkName loc⟩, st)
  | .StorageDead loc => return (.StorageDead ⟨mkName loc⟩, st)

def lowerArg? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (arg : PolyArgumentExpr) (st : MonoState)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := []) :
    Except String (ArgumentExpr × MonoState) := do
  match arg with
  | .ByValue v =>
    let (mv, st') ← lowerValue? T bundle env v st promotedSubs noRetagLocals localTrees
    return (.ByValue mv, st')
  | .InPlace p =>
    let (mp, st') ← lowerPlace? T bundle env p st promotedSubs noRetagLocals localTrees
    return (.InPlace mp, st')

def lowerArgsAndRet? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (args : List PolyArgumentExpr) (ret : PolyPlaceExpr) (st : MonoState)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (noRetagLocals : Std.HashSet Nat := {})
    (localTrees : List (Nat × PointeeOnlyTree) := []) :
    Except String (List ArgumentExpr × PlaceExpr × MonoState) := do
  let mut cur := st
  let mut mArgs : List ArgumentExpr := []
  for a in args do
    let (ma, st') ← lowerArg? T bundle env a cur promotedSubs noRetagLocals localTrees
    mArgs := mArgs ++ [ma]
    cur := st'
  let (mRet, st') ← lowerPlace? T bundle env ret cur promotedSubs noRetagLocals localTrees
  return (mArgs, mRet, st')

private def placeExprTy? (locals : SpecMap LocalName Ty) : PlaceExpr → Option Ty
  | .Local name => locals.get name
  | .Deref _ ty => some ty
  | .Field root field =>
    match placeExprTy? locals root with
    | some (.Tuple sizedFields _ unsizedField) =>
      if field ≥ 0 then
        let idx := field.toNat
        if idx < sizedFields.length then
          (sizedFields[idx]?).map Prod.snd
        else if idx == sizedFields.length then
          unsizedField
        else none
      else none
    | some (.Union fields _ _ _) =>
      if field ≥ 0 then
        (fields[field.toNat]?).map Prod.snd
      else none
    | _ => none
  | .Index root _ =>
    match placeExprTy? locals root with
    | some (.Array elem _) | some (.Slice elem) => some elem
    | _ => none
  | .Downcast root disc =>
    match placeExprTy? locals root with
    | some (.Enum variants _ _ _ _) => (variants.get disc).map (·.ty)
    | _ => none

mutual
  private def collectPlaceNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
      PolyPlaceExpr → Except String (List PolyPlaceExpr)
    | .Local _ | .Global _ _ _ => return []
    | .Deref operand _ => collectValueNonEnumDiscPlaces? T bundle env operand
    | .Field root _ | .Downcast root _ _ => collectPlaceNonEnumDiscPlaces? T bundle env root
    | .Index root index => do
      let ps1 ← collectPlaceNonEnumDiscPlaces? T bundle env root
      let ps2 ← collectValueNonEnumDiscPlaces? T bundle env index
      return ps1 ++ ps2

  private def collectValueListNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
      List PolyValueExpr → Except String (List PolyPlaceExpr)
    | [] => return []
    | v :: rest => do
      let ps1 ← collectValueNonEnumDiscPlaces? T bundle env v
      let ps2 ← collectValueListNonEnumDiscPlaces? T bundle env rest
      return ps1 ++ ps2

  private def collectValueNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
      PolyValueExpr → Except String (List PolyPlaceExpr)
    | .Constant _ _ | .SizeOf _ | .AlignOf _ => return []
    | .Tuple elems _ => collectValueListNonEnumDiscPlaces? T bundle env elems
    | .Repeat v _ _ | .Union _ v _ | .Variant _ _ v _ | .UnOp _ v =>
      collectValueNonEnumDiscPlaces? T bundle env v
    | .GetDiscriminant place placeTy? => do
      let inner ← collectPlaceNonEnumDiscPlaces? T bundle env place
      match placeTy? with
      | some ptId =>
        let mPt ← resolvePolyTy? T bundle env ptId
        match mPt with
        | .Enum .. => return inner
        | _ => return inner ++ [place]
      | none => return inner
    | .Load place | .AddrOf place _ => collectPlaceNonEnumDiscPlaces? T bundle env place
    | .BinOp _ l r => do
      let ps1 ← collectValueNonEnumDiscPlaces? T bundle env l
      let ps2 ← collectValueNonEnumDiscPlaces? T bundle env r
      return ps1 ++ ps2
end

private def collectStmtNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    PolyStatement → Except String (List PolyPlaceExpr)
  | .Assign dest src => do
    let ps1 ← collectPlaceNonEnumDiscPlaces? T bundle env dest
    let ps2 ← collectValueNonEnumDiscPlaces? T bundle env src
    return ps1 ++ ps2
  | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
    collectPlaceNonEnumDiscPlaces? T bundle env p
  | .StorageLive _ | .StorageDead _ => return []

private def collectArgNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    PolyArgumentExpr → Except String (List PolyPlaceExpr)
  | .ByValue v => collectValueNonEnumDiscPlaces? T bundle env v
  | .InPlace p => collectPlaceNonEnumDiscPlaces? T bundle env p

private def collectTermNonEnumDiscPlaces? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv) :
    PolyTerminator → Except String (List PolyPlaceExpr)
  | .Goto _ | .Unreachable | .Return | .StopUnwind _ | .ResumeUnwind => return []
  | .Switch val _ _ | .StartUnwind val _ => collectValueNonEnumDiscPlaces? T bundle env val
  | .Intrinsic _ args ret _ => do
    let ps1 ← collectValueListNonEnumDiscPlaces? T bundle env args
    let ps2 ← collectPlaceNonEnumDiscPlaces? T bundle env ret
    return ps1 ++ ps2
  | .Call _ _ args ret _ _ => do
    let mut ps : List PolyPlaceExpr := []
    for a in args do
      ps := ps ++ (← collectArgNonEnumDiscPlaces? T bundle env a)
    let pr ← collectPlaceNonEnumDiscPlaces? T bundle env ret
    return ps ++ pr
  | .CallIndirect fnVal _ args ret _ _ => do
    let mut ps ← collectValueNonEnumDiscPlaces? T bundle env fnVal
    for a in args do
      ps := ps ++ (← collectArgNonEnumDiscPlaces? T bundle env a)
    let pr ← collectPlaceNonEnumDiscPlaces? T bundle env ret
    return ps ++ pr
  | .Drop place _ _ _ _ _ packedSub? _ => do
    let ps1 ← collectPlaceNonEnumDiscPlaces? T bundle env place
    match packedSub? with
    | some (base, _, _) =>
      let ps2 ← collectPlaceNonEnumDiscPlaces? T bundle env base
      return ps1 ++ ps2
    | none => return ps1

def lowerResolvedCall? (T : Type) [Target T] (bundle : PolyBundle)
    (resolvedCallee : ResolvedCallee) (cc : CallingConvention)
    (mArgs0 : List ArgumentExpr) (mRet : PlaceExpr)
    (nextOpt : Option BbName) (unwindOpt : Option BbName)
    (st : MonoState)
    (inStaticInit : Bool := false)
    (calleeCyclicArgs : List Nat := [])
    (cyclicGids : List Nat := [])
    (cyclicGraph? : Option StaticDepGraph := none) :
    Except String (Terminator × MonoState) := do
  match resolvedCallee with
  | .noopDestruct =>
    match nextOpt with
    | some nb => return (.Goto nb, st)
    | none => return (.Unreachable, st)
  | .mono key =>
    let calleeCyclicGids : List Nat :=
      if cyclicGids.isEmpty then []
      else match cyclicGraph? with
        | some gr =>
          match gr.fns.findIdx? (fun (f, e, _) => f == key.funId && e == key.env) with
          | some cIdx => sortNatsAsc (gr.fnAddrStatics[cIdx]!.filter (cyclicGids.contains ·))
          | none => cyclicGids
        | none => cyclicGids
    let effKey : MonoKey :=
      if inStaticInit then
        { key with
          inStaticInit := true
          cyclicGids := calleeCyclicGids
          cyclicNoRetagArgs := calleeCyclicArgs }
      else key
    let (calleeName, st1) := internInst st effKey
    return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs0 mRet nextOpt unwindOpt, st1)
  | .dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? =>
    let (calleeName, byValRawRecvTy?, st1) ← internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
      mCallTys mCallConsts mCallTrs dynAssocs dynAssocDestructs dynSuperPath dynAssocArgKeys dynAssocValKeys dynNonSelfArgKey? st
    let mArgs ← match byValRawRecvTy? with
      | none => pure mArgs0
      | some rawRecvTy =>
        match mArgs0 with
        | .InPlace recvPlace :: rest =>
          pure (.ByValue (.AddrOf recvPlace rawRecvTy) :: rest)
        | other =>
          throw s!"by-value dyn dispatch expected InPlace receiver argument, got {repr other}"
    return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs mRet nextOpt unwindOpt, st1)
  | .builtinCopyClone isCloneFrom rSelf =>
    let (calleeName, st1) := internBuiltinCopyClone? isCloneFrom rSelf st
    return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs0 mRet nextOpt unwindOpt, st1)
  | .staticGlobalGetter gid gTy =>
    let (calleeName, st1) := internStaticGlobalGetter? gid gTy st
    return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs0 mRet nextOpt unwindOpt, st1)
  | .staticInitAddr gid =>
    let (calleeName, st1) ← internStaticInitAddr? T bundle gid inStaticInit st
    return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs0 mRet nextOpt unwindOpt, st1)

def lowerTerm? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (term : PolyTerminator) (st : MonoState)
    (promotedSubs : List (Nat × GlobalName × Ty) := [])
    (inStaticInit : Bool := false)
    (noRetagLocals : Std.HashSet Nat := {})
    (cyclicGids : List Nat := [])
    (cyclicGraph? : Option StaticDepGraph := none)
    (localTrees : List (Nat × PointeeOnlyTree) := []) :
    Except String (Terminator × MonoState) := do
  match term with
  | .Goto bid => return (.Goto ⟨mkName bid⟩, st)
  | .Switch val cases fb =>
    let (mVal, st') ← lowerValue? T bundle env val st promotedSubs noRetagLocals localTrees
    let mut cmap : SpecMap Int BbName := SpecMap.empty
    for (k, bid) in cases do
      cmap := (cmap.insert k ⟨mkName bid⟩).2
    return (.Switch mVal cmap ⟨mkName fb⟩, st')
  | .Unreachable => return (.Unreachable, st)
  | .Intrinsic intr args ret nextOpt =>
    let (mArgs, st1) ← lowerValueList? T bundle env args st promotedSubs noRetagLocals localTrees
    let (mRet, st2) ← lowerPlace? T bundle env ret st1 promotedSubs noRetagLocals localTrees
    return (.Intrinsic intr.toMini mArgs mRet (nextOpt.map (fun b => ⟨mkName b⟩)), st2)
  | .Call callee cc args ret nextOpt unwindOpt =>
    match ← resolveCalleeFull? T bundle env callee with
    | .noopDestruct =>
      match nextOpt with
      | some nb => return (.Goto ⟨mkName nb⟩, st)
      | none => return (.Unreachable, st)
    | resolvedCallee =>
      let calleeCyclicArgs : List Nat :=
        if noRetagLocals.isEmpty then []
        else args.zipIdx.filterMap fun (a, ci) =>
          if polyArgMentionsAny noRetagLocals a then some ci else none
      let (mArgs0, mRet, st1) ← lowerArgsAndRet? T bundle env args ret st promotedSubs noRetagLocals localTrees
      lowerResolvedCall? T bundle resolvedCallee cc mArgs0 mRet
        (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩))
        st1 inStaticInit calleeCyclicArgs cyclicGids cyclicGraph?
  | .CallIndirect fnVal cc args ret nextOpt unwindOpt =>
    let (mFnVal, st1) ← lowerValue? T bundle env fnVal st promotedSubs noRetagLocals localTrees
    let (mArgs, mRet, st2) ← lowerArgsAndRet? T bundle env args ret st1 promotedSubs noRetagLocals localTrees
    return (.Call mFnVal cc mArgs mRet
      (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩)), st2)
  | .Drop .. =>
    throw "internal error: PolyTerminator.Drop must be lowered in instantiatePolyFunction?"
  | .Return => return (.Return, st)
  | .StartUnwind payload ub =>
    let (mPay, st') ← lowerValue? T bundle env payload st promotedSubs noRetagLocals localTrees
    return (.StartUnwind mPay ⟨mkName ub⟩, st')
  | .StopUnwind nb => return (.StopUnwind ⟨mkName nb⟩, st)
  | .ResumeUnwind => return (.ResumeUnwind, st)

def isKnownNoDropTy : Ty → Bool
  | .Bool | .Int _ => true
  | .Ptr (.Ref _ _) | .Ptr (.Raw _) | .Ptr .FnPtr | .Ptr (.VTablePtr _) => true
  | .PatternedPrim base _ => isKnownNoDropTy base
  | .Array elem _ => isKnownNoDropTy elem
  | _ => false

def isAtomicScalarOrThinPtrTy : Ty → Bool
  | .Bool | .Int _ => true
  | .Ptr pty => pty.metaKind == .None
  | .PatternedPrim base _ => isAtomicScalarOrThinPtrTy base
  | _ => false

def checkAtomicSize? (T : Type) [Target T] (ty : Ty) (opName : String) : Except String Unit := do
  let some (.Sized sz _) := ty.layout? T
    | throw s!"out-of-scope: atomic-unsupported: unsized atomic type in {opName}"
  let bytes := sz.bytes.toNat
  if !(bytes == 1 || bytes == 2 || bytes == 4 || bytes == 8) then
    throw s!"out-of-scope: atomic-unsupported: unsupported atomic size {bytes} in {opName}"

mutual
  def tyHasSafePtr : Ty → Bool
    | .Ptr (.Ref _ _) | .Ptr (.Box _) => true
    | .PatternedPrim inner _ => tyHasSafePtr inner
    | .Tuple fs _ uf => tyFieldListHasSafePtr fs || (match uf with | some u => tyHasSafePtr u | none => false)
    | .Array e _ | .Slice e => tyHasSafePtr e
    | .Enum ⟨entries⟩ _ _ _ _ => tyVariantListHasSafePtr entries
    | _ => false
  termination_by t => sizeOf t

  def tyFieldListHasSafePtr : List (Offset × Ty) → Bool
    | [] => false
    | (_, t) :: rest => tyHasSafePtr t || tyFieldListHasSafePtr rest
  termination_by fs => sizeOf fs

  def tyVariantListHasSafePtr : List (Int × Variant) → Bool
    | [] => false
    | (_, ⟨vty, _⟩) :: rest => tyHasSafePtr vty || tyVariantListHasSafePtr rest
  termination_by vs => sizeOf vs
end

mutual
  def tyNeedsValidate : Ty → Bool
    | .Bool => true
    | .PatternedPrim _ _ => true
    | .Ptr (.Ref _ _) | .Ptr (.Box _) | .Ptr .FnPtr | .Ptr (.VTablePtr _) => true
    | .Enum _ _ _ _ _ => true
    | .Tuple fs _ uf => tyFieldListNeedsValidate fs || (match uf with | some u => tyNeedsValidate u | none => false)
    | .Array e c => c > 0 && tyNeedsValidate e
    | .Slice e => tyNeedsValidate e
    | .Int _ | .Ptr (.Raw _) | .Union _ _ _ _ | .TraitObject _ => false
  termination_by t => sizeOf t

  def tyFieldListNeedsValidate : List (Offset × Ty) → Bool
    | [] => false
    | (_, t) :: rest => tyNeedsValidate t || tyFieldListNeedsValidate rest
  termination_by fs => sizeOf fs
end

private def checkUnsupportedSpecialOp? (pfun : PolyFunction) (sop : String) : Except String Unit := do
  if sop == "global-allocator:unsupported" then
    throw s!"out-of-scope: global-allocator: crate defines custom #[global_allocator]; MiniRust built-in allocator shims cannot model `{pfun.name}`"
  if sop == "const-heap:unsupported" then
    throw s!"out-of-scope: const-heap: CTFE-overridden intrinsic `{pfun.name}` is not modeled"
  if sop == "alloc-error-handler:unsupported" then
    throw s!"out-of-scope: alloc-error-handler: custom #[alloc_error_handler] is not modeled"
  if sop == "c-variadic:unsupported" then
    throw s!"out-of-scope: c-variadic: C-variadic function `{pfun.name}` is not modeled"
  if sop.startsWith "abi:unsupported:" then
    throw s!"out-of-scope: abi: unsupported calling convention `{sop.drop 16}` on `{pfun.name}`"

def instantiateSpecialOp? (T : Type) [Target T] (bundle : PolyBundle) (pfun : PolyFunction)
    (key : MonoKey) (localsMap : SpecMap LocalName Ty) (sop : String) (st : MonoState) :
    Except String (Function × MonoState) := do
  checkUnsupportedSpecialOp? pfun sop
  let argLocs := pfun.args.map (fun l => ⟨mkName l⟩)
  let argTys ← argLocs.mapM fun loc =>
    match localsMap.get loc with
    | some ty => pure ty
    | none => throw s!"missing arg local in specialOp {sop}"
  let retLoc : LocalName := ⟨mkName pfun.ret⟩
  let some retTy := localsMap.get retLoc
    | throw s!"missing ret local in specialOp {sop}"
  let valStmts := argLocs.zipIdx.filterMap fun (l, idx) =>
    if key.cyclicNoRetagArgs.contains idx then none else some (Statement.Validate (.Local l) true)
  let bb0 : BbName := ⟨mkName 0⟩
  let bb1 : BbName := ⟨mkName 1⟩
  let mkFn := fun (lmap : SpecMap LocalName Ty) (blks : SpecMap BbName BasicBlock) => ({
    locals := lmap
    args := argLocs
    ret := retLoc
    calling_convention := pfun.callingConvention
    blocks := blks
    start := bb0
    implicit_writes := pfun.implicitWrites
  } : Function)
  if sop == "is_val_statically_known" then
    let curSt := addWarning st "core::intrinsics::is_val_statically_known lowered deterministically to false (may miss UB on the true branch)"
    let blks := (SpecMap.empty.insert bb0 {
      statements := valStmts ++ [.Assign (.Local retLoc) (.Constant (.Bool false) .Bool)]
      terminator := .Return
      kind := .Regular
    }).2
    return (mkFn localsMap blks, curSt)
  if sop == "needs_drop" || sop.startsWith "needs_drop:" then
    let some tyArg := key.env.tyArgs.head?
      | throw "out-of-scope: unmodelled-intrinsic: core::mem::needs_drop missing type arg"
    let destructIdx? : Option Nat :=
      if sop.startsWith "needs_drop:" then (sop.drop 11).toNat? else none
    let needsDropVal ← match destructIdx?.bind (key.env.traitArgs[·]?) with
      | some dRef =>
        match destructRefNeedsDrop? T bundle dRef with
        | .ok b => pure b
        | .error err =>
          match dRef with
          | .Builtin _ _ _ =>
            if !tyArg.isPointeeOnly && isKnownNoDropTy tyArg.ty then pure false
            else throw err
          | _ => throw err
      | none =>
        if !tyArg.isPointeeOnly && isKnownNoDropTy tyArg.ty then pure false
        else throw s!"out-of-scope: unmodelled-intrinsic: core::mem::needs_drop on non-primitive type {repr tyArg.ty}"
    let b0 : BasicBlock := {
      statements := valStmts ++ [.Assign (.Local retLoc) (.Constant (.Bool needsDropVal) .Bool)]
      terminator := .Return
      kind := .Regular
    }
    return (mkFn localsMap (SpecMap.empty.insert bb0 b0).2, st)
  match sop with
  | "assert_zero_valid" =>
    let some tyArg := key.env.tyArgs.head?
      | throw "out-of-scope: unmodelled-intrinsic: core::intrinsics::assert_zero_valid missing type arg"
    if tyArg.isPointeeOnly then
      throw "out-of-scope: unmodelled-intrinsic: core::intrinsics::assert_zero_valid on pointee-only type"
    let some zeroValid := tyMightPermitZeroInitWithTree (Target.ptrSize T).bytes tyArg.ty tyArg.nicheTree
      | throw s!"out-of-scope: unmodelled-intrinsic: core::intrinsics::assert_zero_valid on unsupported type {repr tyArg.ty}"
    let b0 : BasicBlock :=
      if zeroValid then
        { statements := valStmts ++ [.Assign (.Local retLoc) (.Tuple [] retTy)]
          terminator := .Return
          kind := .Regular }
      else
        { statements := valStmts
          terminator := .Intrinsic .Abort [] (.Local retLoc) none
          kind := .Regular }
    return (mkFn localsMap (SpecMap.empty.insert bb0 b0).2, st)
  | "assert_inhabited" =>
    let some tyArg := key.env.tyArgs.head?
      | throw "out-of-scope: unmodelled-intrinsic: core::intrinsics::assert_inhabited missing type arg"
    if tyArg.isPointeeOnly then
      throw "out-of-scope: unmodelled-intrinsic: core::intrinsics::assert_inhabited on pointee-only type"
    -- Follow rustc / minimize (`check_validity_requirement(Inhabited, ty)`):
    -- use layout-level `tyLayoutInhabited tyArg.ty` (no-op on `&Void`, `Struct(&Void)`,
    -- and `Box<Void>` so subsequent UB is preserved, while `!`, `(u32, !)`, and empty
    -- `PatternedPrim` abort, `R26-H4`).
    let inhabited := tyLayoutInhabited tyArg.ty
    let b0 : BasicBlock :=
      if inhabited then
        { statements := valStmts ++ [.Assign (.Local retLoc) (.Tuple [] retTy)]
          terminator := .Return
          kind := .Regular }
      else
        { statements := valStmts
          terminator := .Intrinsic .Abort [] (.Local retLoc) none
          kind := .Regular }
    return (mkFn localsMap (SpecMap.empty.insert bb0 b0).2, st)
  | "atomic:fence" =>
    match key.env.constArgs with
    | [] => pure ()
    | [ord] =>
      if !(ord == 1 || ord == 2 || ord == 3 || ord == 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid atomic_fence ordering {ord}"
    | _ => throw "out-of-scope: atomic-unsupported: unexpected const args in atomic_fence"
    let curSt := addWarning st "atomic_fence lowered to no-op (SC-DRF model)"
    let b0 : BasicBlock := {
      statements := valStmts ++ [.Assign (.Local retLoc) (.Tuple [] retTy)]
      terminator := .Return
      kind := .Regular
    }
    return (mkFn localsMap (SpecMap.empty.insert bb0 b0).2, curSt)
  | "atomic:load" =>
    let [ptrLoc] := argLocs | throw "expected 1 arg for atomic_load"
    let mut isWeakOrd := false
    match key.env.constArgs with
    | [] => pure ()
    | [ord] =>
      if !(ord == 0 || ord == 2 || ord == 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid atomic_load ordering {ord}"
      if ord != 4 then isWeakOrd := true
    | [ord, vol] =>
      if !(ord == 0 || ord == 2 || ord == 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid atomic_load ordering {ord}"
      if vol != 0 then
        throw "out-of-scope: volatile: volatile atomic_load"
      if ord != 4 then isWeakOrd := true
    | _ => throw "out-of-scope: atomic-unsupported: unexpected const args in atomic_load"
    if !isAtomicScalarOrThinPtrTy retTy then
      throw s!"out-of-scope: atomic-unsupported: unsupported atomic_load type {repr retTy}"
    checkAtomicSize? T retTy "atomic_load"
    let curSt := if isWeakOrd then
      addWarning st "weak atomic ordering lowered to SeqCst (SC-DRF model)"
    else st
    let blks := ((SpecMap.empty.insert bb0 {
      statements := valStmts
      terminator := .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local retLoc) (some bb1)
      kind := .Regular
    }).2.insert bb1 { statements := [], terminator := .Return, kind := .Regular }).2
    return (mkFn localsMap blks, curSt)
  | "atomic:store" =>
    let [ptrLoc, valLoc] := argLocs | throw "expected 2 args for atomic_store"
    let [_, valTy] := argTys | throw "expected 2 arg types for atomic_store"
    let mut isWeakOrd := false
    match key.env.constArgs with
    | [] => pure ()
    | [ord] =>
      if !(ord == 0 || ord == 1 || ord == 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid atomic_store ordering {ord}"
      if ord != 4 then isWeakOrd := true
    | [ord, vol] =>
      if !(ord == 0 || ord == 1 || ord == 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid atomic_store ordering {ord}"
      if vol != 0 then
        throw "out-of-scope: volatile: volatile atomic_store"
      if ord != 4 then isWeakOrd := true
    | _ => throw "out-of-scope: atomic-unsupported: unexpected const args in atomic_store"
    if !isAtomicScalarOrThinPtrTy valTy then
      throw s!"out-of-scope: atomic-unsupported: unsupported atomic_store type {repr valTy}"
    checkAtomicSize? T valTy "atomic_store"
    let curSt := if isWeakOrd then
      addWarning st "weak atomic ordering lowered to SeqCst (SC-DRF model)"
    else st
    let blks := ((SpecMap.empty.insert bb0 {
      statements := valStmts
      terminator := .Intrinsic .AtomicStore [.Load (.Local ptrLoc), .Load (.Local valLoc)] (.Local retLoc) (some bb1)
      kind := .Regular
    }).2.insert bb1 { statements := [], terminator := .Return, kind := .Regular }).2
    return (mkFn localsMap blks, curSt)
  -- `R29-H2`: Route `atomic:xadd` / `atomic:xsub` through the SC-DRF CAS loop below instead of
  -- emitting `.Intrinsic (.AtomicFetchAndOp _)`, because unmodified upstream
  -- `tcb/MiniRustSpec/Lang/LangStep.lean:779-782` omits `int_ty.bringInBounds` and triggers an
  -- internal spec panic on wrapping overflow/underflow.
  | "atomic:xadd" | "atomic:xsub" | "atomic:xchg" | "atomic:or" | "atomic:and" | "atomic:xor" =>
    let [ptrLoc, valLoc] := argLocs | throw s!"expected 2 args for {sop}"
    let [_, valTy] := argTys | throw s!"expected 2 arg types for {sop}"
    let mut isWeakOrd := false
    match key.env.constArgs with
    | [] => pure ()
    | [ord] =>
      if !(0 ≤ ord && ord ≤ 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid ordering {ord} in {sop}"
      if ord != 4 then isWeakOrd := true
    | _ => throw s!"out-of-scope: atomic-unsupported: unexpected const args in {sop}"
    match retTy with
    | .Ptr _ => throw s!"out-of-scope: atomic-ptr: pointer type in {sop}"
    | _ => pure ()
    match valTy with
    | .Int _ => checkAtomicSize? T valTy sop
    | .Ptr _ => throw s!"out-of-scope: atomic-ptr: pointer type in {sop}"
    | _ => throw s!"out-of-scope: atomic-unsupported: non-integer type {repr valTy} in {sop}"
    if retTy != valTy then
      throw s!"out-of-scope: atomic-unsupported: mismatched return type {repr retTy} vs {repr valTy} in {sop}"
    let mut curSt := st
    if isWeakOrd then
      curSt := addWarning curSt "weak atomic ordering lowered to SeqCst (SC-DRF model)"
    curSt := addWarning curSt s!"{sop} lowered to CAS loop (linearizable under SC-DRF; no lock-free progress guarantee)"
    let maxLid := pfun.locals.foldl (fun m p => max m p.1) 0
    let curLoc : LocalName := ⟨mkName (maxLid + 1)⟩
    let prevLoc : LocalName := ⟨mkName (maxLid + 2)⟩
    let nextLoc : LocalName := ⟨mkName (maxLid + 3)⟩
    let lmap := (((localsMap.insert curLoc valTy).2.insert prevLoc valTy).2.insert nextLoc valTy).2
    let bb2 : BbName := ⟨mkName 2⟩
    let bb3 : BbName := ⟨mkName 3⟩
    let bb4 : BbName := ⟨mkName 4⟩
    let nextVal : ValueExpr := match sop with
      | "atomic:xadd" => .BinOp (.Int .Add) (.Load (.Local curLoc)) (.Load (.Local valLoc))
      | "atomic:xsub" => .BinOp (.Int .Sub) (.Load (.Local curLoc)) (.Load (.Local valLoc))
      | "atomic:xchg" => .Load (.Local valLoc)
      | "atomic:or" => .BinOp (.Int .BitOr) (.Load (.Local curLoc)) (.Load (.Local valLoc))
      | "atomic:and" => .BinOp (.Int .BitAnd) (.Load (.Local curLoc)) (.Load (.Local valLoc))
      | _ => .BinOp (.Int .BitXor) (.Load (.Local curLoc)) (.Load (.Local valLoc))
    let eqU8 : ValueExpr := .UnOp (.Cast (.Transmute (.Int u8IntTy)))
      (.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local curLoc)))
    let blks := (((((SpecMap.empty.insert bb0 {
      statements := valStmts ++ [.StorageLive curLoc, .StorageLive prevLoc, .StorageLive nextLoc]
      terminator := .Intrinsic .AtomicLoad [.Load (.Local ptrLoc)] (.Local curLoc) (some bb1)
      kind := .Regular
    }).2.insert bb1 {
      statements := [.Assign (.Local nextLoc) nextVal]
      terminator := .Intrinsic .AtomicCompareExchange
        [.Load (.Local ptrLoc), .Load (.Local curLoc), .Load (.Local nextLoc)]
        (.Local prevLoc) (some bb2)
      kind := .Regular
    }).2.insert bb2 {
      statements := []
      terminator := .Switch eqU8 ((SpecMap.empty.insert 1 bb4).2) bb3
      kind := .Regular
    }).2.insert bb3 {
      statements := [.Assign (.Local curLoc) (.Load (.Local prevLoc))]
      terminator := .Goto bb1
      kind := .Regular
    }).2.insert bb4 {
      statements := [
        .Assign (.Local retLoc) (.Load (.Local prevLoc)),
        .StorageDead curLoc, .StorageDead prevLoc, .StorageDead nextLoc
      ]
      terminator := .Return
      kind := .Regular
    }).2
    return (mkFn lmap blks, curSt)
  | "atomic:cxchg" | "atomic:cxchgweak" =>
    let [ptrLoc, oldLoc, newLoc] := argLocs | throw s!"expected 3 args for {sop}"
    let [_, valTy, _] := argTys | throw s!"expected 3 arg types for {sop}"
    let mut isWeakOrd := false
    match key.env.constArgs with
    | [] => pure ()
    | [succ, fail] =>
      if !(0 ≤ succ && succ ≤ 4) || !(fail == 0 || fail == 2 || fail == 4) then
        throw s!"out-of-scope: atomic-unsupported: invalid ordering ({succ}, {fail}) in {sop}"
      if succ != 4 || fail != 4 then isWeakOrd := true
    | _ => throw s!"out-of-scope: atomic-unsupported: unexpected const args in {sop}"
    let mut curSt := st
    if isWeakOrd then
      curSt := addWarning curSt "weak atomic ordering lowered to SeqCst (SC-DRF model)"
    if sop == "atomic:cxchgweak" then
      curSt := addWarning curSt "atomic_cxchgweak lowered to strong CAS (no spurious failure)"
    match valTy with
    | .Int _ => checkAtomicSize? T valTy sop
    | .Ptr _ => throw s!"out-of-scope: atomic-ptr: pointer type in {sop}"
    | _ => throw s!"out-of-scope: atomic-unsupported: non-integer type {repr valTy} in {sop}"
    let maxLid := pfun.locals.foldl (fun m p => max m p.1) 0
    let prevLoc : LocalName := ⟨mkName (maxLid + 1)⟩
    let lmap := (localsMap.insert prevLoc valTy).2
    let okExpr := ValueExpr.BinOp (.Rel .Eq) (.Load (.Local prevLoc)) (.Load (.Local oldLoc))
    let tupElems := match retTy with
      | .Tuple [(_, .Bool), _] _ none => [okExpr, .Load (.Local prevLoc)]
      | _ => [.Load (.Local prevLoc), okExpr]
    let blks := ((SpecMap.empty.insert bb0 {
      statements := valStmts ++ [.StorageLive prevLoc]
      terminator := .Intrinsic .AtomicCompareExchange
        [.Load (.Local ptrLoc), .Load (.Local oldLoc), .Load (.Local newLoc)]
        (.Local prevLoc) (some bb1)
      kind := .Regular
    }).2.insert bb1 {
      statements := [
        .Assign (.Local retLoc) (.Tuple tupElems retTy),
        .StorageDead prevLoc
      ]
      terminator := .Return
      kind := .Regular
    }).2
    return (mkFn lmap blks, curSt)
  | _ => throw s!"out-of-scope: unmodelled-intrinsic: unsupported specialOp `{sop}`"

private def warnInexactOpaquesInPolyTy (bundle : PolyBundle) (id : PolyTyId)
    (st : MonoState) (fuel : Nat := 8) : MonoState :=
  match fuel with
  | 0 => st
  | fuel' + 1 =>
    match getPolyTy? bundle id with
    | .error _ => st
    | .ok d =>
      match d with
      | .Ref _ pt | .RawPtr pt | .Array pt _ | .Slice pt | .PtrMetadata pt | .DynMetadata pt | .Pattern pt _ =>
        warnInexactOpaquesInPolyTy bundle pt st fuel'
      | .Box pt alloc? =>
        let st1 := warnInexactOpaquesInPolyTy bundle pt st fuel'
        match alloc? with
        | some a => warnInexactOpaquesInPolyTy bundle a st1 fuel'
        | none => st1
      | .Adt declId tArgs _ _ =>
        let st1 := match findAdt? bundle declId with
          | .ok adt =>
            if adt.kind == .Opaque && !adt.isUnsafeCell && !adt.isUnsafePinned &&
                bundle.oracle.entries.any (fun e => e.declId == declId && !e.markerTraitsExact) then
              addWarning st s!"opaque type `{adt.name}` has unknown Freeze/Unpin marker traits: assuming !Freeze, !Unpin, all-UnsafeCell"
            else st
          | .error _ => st
        tArgs.foldl (fun acc t => warnInexactOpaquesInPolyTy bundle t acc fuel') st1
      | _ => st

def ensureConstInitCache? (T : Type) [Target T] (pfun : PolyFunction) (key : MonoKey)
    (retTy : Ty) (st : MonoState) : Except String (GlobalName × GlobalName × GlobalName × MonoState) := do
  if !pfun.args.isEmpty then
    throw s!"const/promoted initializer `{pfun.name}` expects {pfun.args.length} arguments"
  let some (.Sized sz al) := retTy.layout? T
    | throw s!"const/promoted initializer `{pfun.name}` return type is not sized: {repr retTy}"
  match retTy with
  | .Ptr (.Ref .Mutable pi) =>
    match pi.layout with
    | .Sized psz _ =>
      if psz.bytes != 0 then
        throw s!"const/promoted initializer `{pfun.name}` returns non-ZST `&mut` reference (size {psz.bytes})"
    | _ => pure ()
  | _ => pure ()
  let (lockName, stLock) := ensureStaticInitLock st
  let cacheKey := (key.funId, key.env)
  match stLock.constInitCaches.find? (fun p => p.1 == cacheKey) with
  | some (_, retBufName, flagName) => return (retBufName, flagName, lockName, stLock)
  | none =>
    let retBufId := stLock.nextPromotedGlobalId
    let flagId := retBufId + 1
    let retBufName : GlobalName := ⟨mkName retBufId⟩
    let flagName : GlobalName := ⟨mkName flagId⟩
    let retBufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
    let flagGlobal : Global := { bytes := [some 0], relocations := [], align := Align.ONE }
    return (retBufName, flagName, lockName, { stLock with
      nextPromotedGlobalId := flagId + 1
      constInitCaches := (cacheKey, retBufName, flagName) :: stLock.constInitCaches
      promotedGlobals := (retBufName, retBufGlobal) :: (flagName, flagGlobal) :: stLock.promotedGlobals
    })

def instantiatePolyFunction? (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (key : MonoKey) (st : MonoState) : Except String (Function × MonoState) := do
  -- `R33-H2` / `R35D-M1`: Reject reachable functions requiring `#[target_feature]` outside the
  -- verified target baseline (failing closed to `[]` on empty or unknown target triples) so
  -- calling unavailable CPU features never silently misses UB while dead/uncalled fast paths stay benign.
  if !pfun.targetFeatures.isEmpty then
    let baselineFeats : List String :=
      match bundle.targetTriple with
      | "x86_64-unknown-linux-gnu" | "x86_64-unknown-linux-musl" | "x86_64-unknown-linux-gnux32"
      | "x86_64-apple-darwin" | "x86_64-pc-windows-msvc" | "x86_64-pc-windows-gnu"
      | "x86_64-unknown-freebsd" | "x86_64-unknown-netbsd" | "x86_64-unknown-openbsd"
      | "x86_64-unknown-dragonfly" | "x86_64-unknown-illumos" | "x86_64-linux-android" =>
        ["fxsr", "sse", "sse2", "x87"]
      | "x86_64-unknown-trusty" =>
        ["sse", "sse2", "x87"]
      | "x86_64-unknown-none" | "x86_64-unknown-uefi" =>
        ["fxsr", "x87"]
      | "aarch64-unknown-linux-gnu" | "aarch64-unknown-linux-musl" | "aarch64-apple-darwin"
      | "aarch64-pc-windows-msvc" | "aarch64-pc-windows-gnullvm" | "aarch64-linux-android"
      | "aarch64-unknown-freebsd" | "aarch64-unknown-netbsd" | "aarch64-unknown-openbsd" =>
        ["neon"]
      | _ => []
    let unsupportedFeats := pfun.targetFeatures.filter fun f => !baselineFeats.contains f
    if !unsupportedFeats.isEmpty then
      throw s!"out-of-scope: target-feature: function `{pfun.name}` requires unavailable target feature(s): {String.intercalate ", " unsupportedFeats}"
  if let some sop := pfun.specialOp? then
    checkUnsupportedSpecialOp? pfun sop
  let mut localsMap : SpecMap LocalName Ty := SpecMap.empty
  let mut localTrees : List (Nat × PointeeOnlyTree) := []
  let mut cur := st
  for (lid, pty) in pfun.locals do
    let r ← resolvePoly? T bundle key.env pty
    localsMap := (localsMap.insert ⟨mkName lid⟩ r.ty).2
    if r.poTree != .plain then
      localTrees := (lid, r.poTree) :: localTrees
    cur := warnInexactOpaquesInPolyTy bundle pty cur
  if let some sop := pfun.specialOp? then
    return (← instantiateSpecialOp? T bundle pfun key localsMap sop cur)

  -- Outer runtime entry for `ConstOrPromoted` initializers: lock-free fast path on `done == 2`;
  -- slow path acquires `STATIC_INIT_LOCK`, initializes any statics read by `C` in topological
  -- order, runs `C<true>` if `done_C == 0`, initializes any remaining statics referenced by `C`
  -- in topological order, publishes `done = 2` on all of them + `C`, and releases the lock.
  if pfun.constInitKind == .ConstOrPromoted && !key.inStaticInit then
    let retLocal : LocalName := ⟨mkName pfun.ret⟩
    let some retTy := localsMap.get retLocal
      | throw s!"const/promoted initializer `{pfun.name}` missing return local #{pfun.ret}"
    let (retBufName, flagName, lockName, cur1) ← ensureConstInitCache? T pfun key retTy cur
    let graph ← analyzeStaticDepGraph? T bundle [(key.funId, key.env)] []
    let allReachGids := graph.staticInitFn.map Prod.fst
    let orderedAll ← topoSortStatics? graph allReachGids
    -- `preGids`: statics read by `C` (transitively) plus acyclic statics that do NOT depend on `C`
    -- (so `B` is written before `C` takes `&B`, preserving full Tree Borrows `Frozen` tags).
    -- `postGids`: statics that transitively call `C` (and statics depending on them), which run
    -- AFTER `C<true>` so `C <-> static` cycles observe `C`'s initialized `retBuf`.
    let rootReadGids := if 0 < graph.fnReadStatics.size then graph.fnReadStatics[0]! else []
    let rootAddrGids := if 0 < graph.fnAddrStatics.size then graph.fnAddrStatics[0]! else []
    let preReadSet : List Nat := Id.run do
      let mut closure := rootReadGids
      for _ in [0:orderedAll.length + 1] do
        let prevLen := closure.length
        for gid in closure do
          if let some (_, fnIdx) := graph.staticInitFn.find? (·.1 == gid) then
            closure := listUnionNat closure graph.fnReadStatics[fnIdx]!
        if closure.length == prevLen then break
      return closure
    -- Determine which functions in `graph.fns` transitively call `fnIdx == 0` (this `ConstOrPromoted`).
    let fnCallsRoot : Std.HashSet Nat := Id.run do
      let mut revAdj : Array (List Nat) := Array.replicate graph.fns.size []
      for fnIdx in [0:graph.fns.size] do
        if let some (_, fEnv, fPf) := graph.fns[fnIdx]? then
          for (_, blk) in fPf.blocks do
            let calleeOpt : Option PolyCallee := match blk.terminator with
              | .Call callee _ _ _ _ _ => some callee
              | .Drop _ _ callee _ _ _ _ _ => some callee
              | _ => none
            if let some callee := calleeOpt then
              if let .ok rc := resolveCalleeFull? T bundle fEnv callee then
                let keep := match blk.terminator with
                  | .Drop .. => (dropCalleeNeedsDrop? T bundle fEnv callee rc).toOption.getD true
                  | _ => true
                if keep then
                  if let .mono ck := rc then
                    if let some cIdx := graph.fns.findIdx? (fun (f, e, _) => f == ck.funId && e == ck.env) then
                      revAdj := revAdj.set! cIdx (fnIdx :: revAdj[cIdx]!)
      let mut seen : Std.HashSet Nat := {}
      let mut q : List Nat := if graph.fns.size > 0 then revAdj[0]! else []
      for c in q do seen := seen.insert c
      for _ in [0:graph.fns.size + 1] do
        let cur :: rest := q | break
        q := rest
        for parent in revAdj[cur]! do
          if !seen.contains parent then
            seen := seen.insert parent
            q := parent :: q
      return seen
    let postSet : List Nat := Id.run do
      let mut ps : List Nat := orderedAll.filter fun gid =>
        if preReadSet.contains gid then false
        else match graph.staticInitFn.find? (·.1 == gid) with
          | some (_, fnIdx) => fnCallsRoot.contains fnIdx
          | none => false
      for _ in [0:orderedAll.length + 1] do
        let prevLen := ps.length
        for gid in orderedAll do
          if !ps.contains gid && !preReadSet.contains gid then
            if let some (_, fnIdx) := graph.staticInitFn.find? (·.1 == gid) then
              if graph.fnReadStatics[fnIdx]!.any (ps.contains ·) then
                ps := gid :: ps
        if ps.length == prevLen then break
      return ps
    let preGids := orderedAll.filter fun g => !postSet.contains g
    let postGids := orderedAll.filter (postSet.contains ·)
    let addrOfGid (gid : Nat) : List Nat :=
      match graph.staticInitFn.find? (·.1 == gid) with
      | some (_, fnIdx) => graph.fnAddrStatics[fnIdx]!
      | none => []
    let mut curSt := cur1
    let mut preEntries : List StaticInitEntry := []
    for (sgid, idx) in preGids.zipIdx do
      let rem := preGids.drop idx ++ postGids
      let unwritten := rem.filter (addrOfGid sgid |>.contains ·)
      let (e, curSt') ← ensureStaticInitEntry? T bundle sgid curSt unwritten
      preEntries := preEntries ++ [e]
      curSt := curSt'
    let mut postEntries : List StaticInitEntry := []
    for (sgid, idx) in postGids.zipIdx do
      let rem := postGids.drop idx
      let unwritten := rem.filter (addrOfGid sgid |>.contains ·)
      let (e, curSt') ← ensureStaticInitEntry? T bundle sgid curSt unwritten
      postEntries := postEntries ++ [e]
      curSt := curSt'
    let innerCyclicGids := sortNatsAsc (postGids.filter (rootAddrGids.contains ·))
    let innerKey : MonoKey := {
      key with
        inStaticInit := true
        cyclicGids := innerCyclicGids
        cyclicNoRetagArgs := []
    }
    let (innerFnName, cur2) := internInst curSt innerKey
    let rawPtrTy : Ty := .Ptr (.Raw .None)
    let flagTmpLoc : LocalName := ⟨mkName (pfun.ret + 1)⟩
    let unitTmpLoc : LocalName := ⟨mkName (pfun.ret + 2)⟩
    let wrapLocals : SpecMap LocalName Ty :=
      (((SpecMap.empty.insert retLocal retTy).2.insert flagTmpLoc (.Int u8IntTy)).2.insert unitTmpLoc unitTy).2
    let retBufPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) rawPtrTy
    let flagPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := flagName, offset := Size.ZERO }) rawPtrTy
    let lockPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := lockName, offset := Size.ZERO }) rawPtrTy
    let retBufLoad : ValueExpr := .Load (.Deref retBufPtrExpr retTy)
    let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8IntTy)
    let fastRetBb : BbName := ⟨mkName 4⟩
    let slowRetBb : BbName := ⟨mkName 5⟩
    let constChkBb : BbName := ⟨mkName 6⟩
    let constSwBb : BbName := ⟨mkName 7⟩
    let constCallBb : BbName := ⟨mkName 8⟩
    let allFlags := (preEntries ++ postEntries).map (·.flagName) ++ [flagName]
    let (pubStartBb, pubBlks, nextId1) :=
      appendPublishAndUnlock allFlags lockName flagTmpLoc unitTmpLoc 9 slowRetBb
    let (postStartBb, postBlks, nextId2) :=
      appendStaticInitChain postEntries flagTmpLoc nextId1 pubStartBb
    let (preStartBb, preBlks, _) :=
      appendStaticInitChain preEntries flagTmpLoc nextId2 constChkBb
    let headerBlks : List (BbName × BasicBlock) := [
      (⟨mkName 0⟩, {
        statements := [.StorageLive flagTmpLoc]
        terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some ⟨mkName 1⟩)
        kind := .Regular
      }),
      (⟨mkName 1⟩, {
        statements := []
        terminator := .Switch (.Load (.Local flagTmpLoc))
          ((SpecMap.empty.insert 2 fastRetBb).2) ⟨mkName 2⟩
        kind := .Regular
      }),
      (⟨mkName 2⟩, {
        statements := []
        terminator := .Intrinsic .AtomicCompareExchange [lockPtrExpr, constU8 0, constU8 1]
          (.Local flagTmpLoc) (some ⟨mkName 3⟩)
        kind := .Regular
      }),
      (⟨mkName 3⟩, {
        statements := []
        terminator := .Switch (.Load (.Local flagTmpLoc))
          ((SpecMap.empty.insert 0 preStartBb).2) ⟨mkName 2⟩
        kind := .Regular
      }),
      (fastRetBb, {
        statements := [.StorageDead flagTmpLoc, .Assign (.Local retLocal) retBufLoad]
        terminator := .Return
        kind := .Regular
      }),
      (slowRetBb, {
        statements := [.StorageDead unitTmpLoc, .Assign (.Local retLocal) retBufLoad]
        terminator := .Return
        kind := .Regular
      }),
      (constChkBb, {
        statements := []
        terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some constSwBb)
        kind := .Regular
      }),
      (constSwBb, {
        statements := []
        terminator := .Switch (.Load (.Local flagTmpLoc))
          ((SpecMap.empty.insert 0 constCallBb).2) postStartBb
        kind := .Regular
      }),
      (constCallBb, {
        statements := []
        terminator := .Call (.Constant (.FnPointer innerFnName) (.Ptr .FnPtr))
          pfun.callingConvention [] (.Local retLocal) (some postStartBb) none
        kind := .Regular
      })
    ]
    let wrapBlocks := (headerBlks ++ preBlks ++ postBlks ++ pubBlks).foldl
      (fun acc (k, v) => (acc.insert k v).2) SpecMap.empty
    return ({
      locals := wrapLocals
      args := []
      ret := retLocal
      calling_convention := pfun.callingConvention
      blocks := wrapBlocks
      start := ⟨mkName 0⟩
      implicit_writes := pfun.implicitWrites
    }, cur2)

  let effInStaticInit := key.inStaticInit || pfun.constInitKind != .None
  let mut promotedSubs : List (Nat × GlobalName × Ty) := []
  if pfun.constInitKind != .None then
    for (targetLoc, ptPolyId) in pfun.promotedLocals do
      let rPt ← resolvePoly? T bundle key.env ptPolyId
      let some (.Sized sz al) := rPt.ty.layout? T
        | throw s!"promoted local #{targetLoc} in `{pfun.name}` is not sized: {repr rPt.ty}"
      let bufId := cur.nextPromotedGlobalId
      let bufName : GlobalName := ⟨mkName bufId⟩
      let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
      cur := {
        cur with
          nextPromotedGlobalId := bufId + 1
          promotedGlobals := (bufName, bufGlobal) :: cur.promotedGlobals
      }
      promotedSubs := (targetLoc, bufName, rPt.ty) :: promotedSubs

  -- `R8-H4`: Preserve ALL Tree Borrows `Validate` & safe `AddrOf` retags across `const fn`s,
  -- `ConstOrPromoted`, and acyclic statics. ONLY when this instantiation participates in a genuine
  -- cyclic static-reference SCC (`cyclicGids` or `cyclicNoRetagArgs` non-empty), compute the exact
  -- set of locals tainted by pointers to unwritten cyclic static buffers and suppress retags only
  -- on those locals (emitting an explicit audit warning).
  let cyclicGraph? : Option StaticDepGraph ←
    if !key.cyclicGids.isEmpty then
      some <$> analyzeStaticDepGraph? T bundle [(key.funId, key.env)] []
    else
      pure none
  let mut noRetagLocals : Std.HashSet Nat := {}
  if !key.cyclicGids.isEmpty || !key.cyclicNoRetagArgs.isEmpty then
    let outPtrTargets := computeLocalOutPtrTargets pfun
    for (argLoc, idx) in pfun.args.zipIdx do
      if key.cyclicNoRetagArgs.contains idx then
        noRetagLocals := noRetagLocals.insert argLoc
    let maxLocIter := pfun.locals.length + 4
    let mut locConv := false
    for _ in [0:maxLocIter] do
      let prevSz := noRetagLocals.size
      for (_, blk) in pfun.blocks do
        for s in blk.statements do
          if let .Assign dest src := s then
            if polyValueMentionsAny noRetagLocals src then
              if let some dloc := monoPlaceRootLocal? dest then
                noRetagLocals := noRetagLocals.insert dloc
              else if let some ptrLoc := monoPlaceDerefRootLocal? dest then
                noRetagLocals := (outPtrTargets.getD ptrLoc []).foldl (·.insert ·) noRetagLocals
        if let .Call callee _ args ret _ _ := blk.terminator then
          match resolveCalleeFull? T bundle key.env callee with
          | .ok (.staticInitAddr gid) =>
            if key.cyclicGids.contains gid then
              if let some rloc := monoPlaceRootLocal? ret then
                noRetagLocals := noRetagLocals.insert rloc
          | .ok (.mono ck) =>
            let argTainted := args.any (polyArgMentionsAny noRetagLocals)
            let cIdx? := cyclicGraph?.bind fun gr =>
              gr.fns.findIdx? (fun (f, e, _) => f == ck.funId && e == ck.env)
            let retFromCyclicGid := match cyclicGraph?, cIdx? with
              | some gr, some cIdx => gr.fnRetStatics[cIdx]!.any (key.cyclicGids.contains ·)
              | _, _ => false
            let addrFromCyclicGid := match cyclicGraph?, cIdx? with
              | some gr, some cIdx => gr.fnAddrStatics[cIdx]!.any (key.cyclicGids.contains ·)
              | _, _ => false
            if argTainted || retFromCyclicGid then
              if let some rloc := monoPlaceRootLocal? ret then
                noRetagLocals := noRetagLocals.insert rloc
            if argTainted || addrFromCyclicGid then
              noRetagLocals := args.foldl (fun acc a =>
                let acc1 := match a with
                  | .ByValue (.AddrOf p _) | .InPlace p =>
                    match monoPlaceRootLocal? p with
                    | some tloc => acc.insert tloc
                    | none => acc
                  | _ => acc
                (polyArgLocalIds a).foldl (fun acc2 lid =>
                  (outPtrTargets.getD lid []).foldl (·.insert ·) acc2) acc1) noRetagLocals
          | _ => pure ()
      if noRetagLocals.size == prevSz then
        locConv := true
        break
    if !locConv then
      throw s!"cyclic static retag taint analysis failed to converge in `{pfun.name}`"
    if !noRetagLocals.isEmpty then
      cur := addWarning cur s!"cyclic static reference initializer `{pfun.name}` skips Tree Borrows retag on unwritten cyclic-static back-edge pointer"

  let maxArgRet := pfun.args.foldl max pfun.ret
  let mut nextLid := 1 + pfun.locals.foldl (fun m p => max m p.1) maxArgRet
  let mut nextBid := 1 + pfun.blocks.foldl (fun m p => max m p.1) pfun.start
  let mut blocksMap : SpecMap BbName BasicBlock := SpecMap.empty
  for (bid, blk) in pfun.blocks do
    let mut mStmts : List Statement := []
    for s in blk.statements do
      let skipStmt := match s with
        | .StorageLive loc | .StorageDead loc => promotedSubs.any (·.1 == loc)
        | .Validate p fnEntry =>
          (!noRetagLocals.isEmpty && polyPlaceMentionsAny noRetagLocals p) ||
          (!fnEntry && match p with
            | .Local lid =>
              match localsMap.get ⟨mkName lid⟩ with
              | some lty => !tyNeedsValidate lty
              | none => false
            | _ => false)
        | _ => false
      if !skipStmt then
        let discPlaces ← collectStmtNonEnumDiscPlaces? T bundle key.env s
        for dp in discPlaces do
          let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees
          mStmts := mStmts ++ [.PlaceMention mDp]
          cur := stD
        let (ms, st') ← match s with
          | .Assign dest (.GetDiscriminant place (some ptId)) => do
            let mPt ← resolvePolyTy? T bundle key.env ptId
            match mPt with
            | .Enum _ enumDiscTy _ _ _ =>
              let (mDest, st1) ← lowerPlace? T bundle key.env dest cur promotedSubs noRetagLocals localTrees
              match placeExprTy? localsMap mDest with
              | some (.Int destIt) =>
                if destIt != enumDiscTy then
                  let (mPlace, st2) ← lowerPlace? T bundle key.env place st1 promotedSubs noRetagLocals localTrees
                  pure (.Assign mDest (.UnOp (.Cast (.IntToInt destIt)) (.GetDiscriminant mPlace)), st2)
                else
                  lowerStmt? T bundle key.env s cur promotedSubs noRetagLocals localTrees
              | _ =>
                lowerStmt? T bundle key.env s cur promotedSubs noRetagLocals localTrees
            | _ =>
              let (mDest, st1) ← lowerPlace? T bundle key.env dest cur promotedSubs noRetagLocals localTrees
              if placeExprTy? localsMap mDest == some unitTy then
                pure (.Assign mDest (.Tuple [] unitTy), st1)
              else
                let destIntTy := match placeExprTy? localsMap mDest with
                  | some (.Int it) => it
                  | _ => u8IntTy
                pure (.Assign mDest (.Constant (.Int 0) (.Int destIntTy)), st1)
          | _ => lowerStmt? T bundle key.env s cur promotedSubs noRetagLocals localTrees
        mStmts := mStmts ++ [ms]
        cur := st'
    let mTerm : Terminator ← match blk.terminator with
      | .Drop place ty callee nextBlock unwindBlock packAlign? packedSub? placeDeads => do
        let resolvedCallee ← resolveCalleeFull? T bundle key.env callee
        let needsDrop ← dropCalleeNeedsDrop? T bundle key.env callee resolvedCallee
        let placeDeadStmts : List Statement :=
          (placeDeads.filter fun l => !promotedSubs.any (·.1 == l)).map fun l => .StorageDead ⟨mkName l⟩
        if !needsDrop then
          let discPlaces ← collectPlaceNonEnumDiscPlaces? T bundle key.env place
          for dp in discPlaces do
            let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees
            mStmts := mStmts ++ [.PlaceMention mDp]
            cur := stD
          let (mPlace, _, st1) ← lowerPlaceCore? T bundle key.env place cur promotedSubs noRetagLocals true localTrees
          cur := st1
          mStmts := mStmts ++ (.PlaceMention mPlace :: placeDeadStmts)
          pure (.Goto ⟨mkName nextBlock⟩)
        else
          let needStage : Bool ← match packAlign? with
            | some packN =>
              let r ← resolvePoly? T bundle key.env ty true
              match r.pointee.layout with
              | .Sized _ al => pure (al.bytes.toNat > packN)
              | _ => throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
            | none => pure false
          let retLocId := nextLid
          nextLid := nextLid + 1
          let retLoc : LocalName := ⟨mkName retLocId⟩
          localsMap := (localsMap.insert retLoc unitTy).2
          let afterBbId := nextBid
          nextBid := nextBid + 1
          let afterBb : BbName := ⟨mkName afterBbId⟩
          let dropMentionsCyclic : Bool :=
            !noRetagLocals.isEmpty &&
            (polyPlaceMentionsAny noRetagLocals place ||
              match packedSub? with
              | some (base, _, _) => polyPlaceMentionsAny noRetagLocals base
              | none => false)
          let calleeCyclicArgs : List Nat := if dropMentionsCyclic then [0] else []
          if needStage then
            let mTy ← resolvePolyTy? T bundle key.env ty
            let some (.Sized _ _) := mTy.layout? T
              | throw "out-of-scope: packed-unsized-drop: dropping unsized field of #[repr(packed)] struct"
            let rawPtrTy : PtrType := .Raw (match mTy.layout? T with | some lay => lay.metaKind | none => mTy.metaKind)
            let tmpLocId := nextLid
            nextLid := nextLid + 1
            let tmpLoc : LocalName := ⟨mkName tmpLocId⟩
            localsMap := (localsMap.insert tmpLoc mTy).2
            let stageLoadExpr : ValueExpr ← match packedSub? with
              | some (base, fromIdx, count) =>
                let discPlaces ← collectPlaceNonEnumDiscPlaces? T bundle key.env base
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees
                  mStmts := mStmts ++ [.PlaceMention mDp]
                  cur := stD
                let (mBase, st1) ← lowerPlace? T bundle key.env base cur promotedSubs noRetagLocals localTrees
                cur := st1
                let usizeTy : Ty := .Int (IntType.usizeTy T)
                let elemLoads := (List.range count).map fun i =>
                  ValueExpr.Load (.Index mBase (.Constant (.Int (Int.ofNat (fromIdx + i))) usizeTy))
                pure (ValueExpr.Tuple elemLoads mTy)
              | none =>
                let discPlaces ← collectPlaceNonEnumDiscPlaces? T bundle key.env place
                for dp in discPlaces do
                  let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees
                  mStmts := mStmts ++ [.PlaceMention mDp]
                  cur := stD
                let (mPlace, st1) ← lowerPlace? T bundle key.env place cur promotedSubs noRetagLocals localTrees
                cur := st1
                pure (ValueExpr.Load mPlace)
            let doValidate := tyNeedsValidate mTy && !dropMentionsCyclic
            mStmts := mStmts ++
              [.StorageLive tmpLoc, .Assign (.Local tmpLoc) stageLoadExpr] ++
              (if doValidate then [.Validate (.Local tmpLoc) false] else []) ++
              [.StorageLive retLoc]
            let deadStmts : List Statement := .StorageDead tmpLoc :: .StorageDead retLoc :: placeDeadStmts
            blocksMap := (blocksMap.insert afterBb {
              statements := deadStmts
              terminator := .Goto ⟨mkName nextBlock⟩
              kind := blk.kind
            }).2
            let uwBb? ← match unwindBlock with
              | none => pure none
              | some u =>
                let uwBbId := nextBid
                nextBid := nextBid + 1
                let uwBb : BbName := ⟨mkName uwBbId⟩
                let uwKind : BbKind :=
                  match pfun.blocks.find? (·.1 == u) with
                  | some (_, ublk) => ublk.kind
                  | none => match blk.kind with | .Regular => .Cleanup | _ => .Terminate
                blocksMap := (blocksMap.insert uwBb {
                  statements := deadStmts
                  terminator := .Goto ⟨mkName u⟩
                  kind := uwKind
                }).2
                pure (some uwBb)
            let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
              [.ByValue (.AddrOf (.Local tmpLoc) rawPtrTy)] (.Local retLoc)
              (some afterBb) uwBb? cur effInStaticInit calleeCyclicArgs key.cyclicGids cyclicGraph?
            cur := st2
            pure dropTerm
          else
            let discPlaces ← collectPlaceNonEnumDiscPlaces? T bundle key.env place
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees
              mStmts := mStmts ++ [.PlaceMention mDp]
              cur := stD
            let mk ← resolveMetaKind? T bundle key.env ty
            let rawPtrTy : PtrType := .Raw mk
            let (mPlace, _, st1) ← lowerPlaceCore? T bundle key.env place cur promotedSubs noRetagLocals true localTrees
            cur := st1
            mStmts := mStmts ++ [.StorageLive retLoc]
            let deadStmts : List Statement := .StorageDead retLoc :: placeDeadStmts
            blocksMap := (blocksMap.insert afterBb {
              statements := deadStmts
              terminator := .Goto ⟨mkName nextBlock⟩
              kind := blk.kind
            }).2
            let uwBb? ← match unwindBlock with
              | none => pure none
              | some u =>
                let uwBbId := nextBid
                nextBid := nextBid + 1
                let uwBb : BbName := ⟨mkName uwBbId⟩
                let uwKind : BbKind :=
                  match pfun.blocks.find? (·.1 == u) with
                  | some (_, ublk) => ublk.kind
                  | none => match blk.kind with | .Regular => .Cleanup | _ => .Terminate
                blocksMap := (blocksMap.insert uwBb {
                  statements := deadStmts
                  terminator := .Goto ⟨mkName u⟩
                  kind := uwKind
                }).2
                pure (some uwBb)
            let (dropTerm, st2) ← lowerResolvedCall? T bundle resolvedCallee .Rust
              [.ByValue (.AddrOf mPlace rawPtrTy)] (.Local retLoc)
              (some afterBb) uwBb? cur effInStaticInit calleeCyclicArgs key.cyclicGids cyclicGraph?
            cur := st2
            pure dropTerm
      | .Call callee _ args ret nextOpt _ => do
        let rc ← resolveCalleeFull? T bundle key.env callee
        match rc with
        | .noopDestruct =>
          match args with
          | [.ByValue (.AddrOf p _)] =>
            let discPlaces ← collectPlaceNonEnumDiscPlaces? T bundle key.env p
            for dp in discPlaces do
              let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees
              mStmts := mStmts ++ [.PlaceMention mDp]
              cur := stD
            let (mP, _, st1) ← lowerPlaceCore? T bundle key.env p cur promotedSubs noRetagLocals true localTrees
            cur := st1
            mStmts := mStmts ++ [.PlaceMention mP]
          | _ => pure ()
          let retDiscPlaces ← collectPlaceNonEnumDiscPlaces? T bundle key.env ret
          for dp in retDiscPlaces do
            let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees
            mStmts := mStmts ++ [.PlaceMention mDp]
            cur := stD
          let (mRet, stR) ← lowerPlace? T bundle key.env ret cur promotedSubs noRetagLocals localTrees
          cur := stR
          if placeExprTy? localsMap mRet == some unitTy then
            mStmts := mStmts ++ [.Assign mRet (.Tuple [] unitTy)]
          pure (match nextOpt with | some nb => .Goto ⟨mkName nb⟩ | none => .Unreachable)
        | _ =>
          let discPlaces ← collectTermNonEnumDiscPlaces? T bundle key.env blk.terminator
          for dp in discPlaces do
            let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees
            mStmts := mStmts ++ [.PlaceMention mDp]
            cur := stD
          let (mt, st'') ← lowerTerm? T bundle key.env blk.terminator cur promotedSubs
            effInStaticInit noRetagLocals key.cyclicGids cyclicGraph? localTrees
          cur := st''
          pure mt
      | _ => do
        let discPlaces ← collectTermNonEnumDiscPlaces? T bundle key.env blk.terminator
        for dp in discPlaces do
          let (mDp, stD) ← lowerPlace? T bundle key.env dp cur promotedSubs noRetagLocals localTrees
          mStmts := mStmts ++ [.PlaceMention mDp]
          cur := stD
        let (mt, st'') ← lowerTerm? T bundle key.env blk.terminator cur promotedSubs
          effInStaticInit noRetagLocals key.cyclicGids cyclicGraph? localTrees
        cur := st''
        pure mt
    blocksMap := (blocksMap.insert ⟨mkName bid⟩ {
      statements := mStmts
      terminator := mTerm
      kind := blk.kind
    }).2
  let mut startBb : BbName := ⟨mkName pfun.start⟩

  -- Inner execution for `ConstOrPromoted`: caller already holds `STATIC_INIT_LOCK`.
  -- If `done == 0`, execute body, store `Local ret` into `retBuf`, and ONLY THEN mark `done = 1`
  -- so `done != 0` strictly implies `retBuf` has been initialized.
  if pfun.constInitKind == .ConstOrPromoted then
    let retLocal : LocalName := ⟨mkName pfun.ret⟩
    let some retTy := localsMap.get retLocal
      | throw s!"const/promoted initializer `{pfun.name}` missing return local #{pfun.ret}"
    let (retBufName, flagName, _, cur1) ← ensureConstInitCache? T pfun key retTy cur
    cur := cur1
    let flagTmpLoc : LocalName := ⟨mkName nextLid⟩
    let unitTmpLoc : LocalName := ⟨mkName (nextLid + 1)⟩
    nextLid := nextLid + 2
    let entryBb : BbName := ⟨mkName nextBid⟩
    let checkBb : BbName := ⟨mkName (nextBid + 1)⟩
    let goBb : BbName := ⟨mkName (nextBid + 2)⟩
    let storeRetBb : BbName := ⟨mkName (nextBid + 3)⟩
    let doneRetBb : BbName := ⟨mkName (nextBid + 4)⟩
    let cachedBb : BbName := ⟨mkName (nextBid + 5)⟩
    nextBid := nextBid + 6
    localsMap := ((localsMap.insert flagTmpLoc (.Int u8IntTy)).2.insert unitTmpLoc unitTy).2
    let rawPtrTy : Ty := .Ptr (.Raw .None)
    let retBufPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := retBufName, offset := Size.ZERO }) rawPtrTy
    let flagPtrExpr : ValueExpr :=
      .Constant (.GlobalPointer { name := flagName, offset := Size.ZERO }) rawPtrTy
    let retBufPlace : PlaceExpr := .Deref retBufPtrExpr retTy
    let constU8 := fun (v : Int) => ValueExpr.Constant (.Int v) (.Int u8IntTy)
    let blocksRewritten := blocksMap.entries.foldl (fun acc (bn, b) =>
      let b' := match b.terminator with
        | .Return => if b.kind == .Regular then { b with terminator := .Goto storeRetBb } else b
        | _ => b
      (acc.insert bn b').2) SpecMap.empty
    let extraBlks : List (BbName × BasicBlock) := [
      (entryBb, {
        statements := [.StorageLive flagTmpLoc]
        terminator := .Intrinsic .AtomicLoad [flagPtrExpr] (.Local flagTmpLoc) (some checkBb)
        kind := .Regular
      }),
      (checkBb, {
        statements := []
        terminator := .Switch (.Load (.Local flagTmpLoc))
          ((SpecMap.empty.insert 0 goBb).2) cachedBb
        kind := .Regular
      }),
      (goBb, {
        statements := [.StorageDead flagTmpLoc]
        terminator := .Goto ⟨mkName pfun.start⟩
        kind := .Regular
      }),
      (storeRetBb, {
        statements := [.Assign retBufPlace (.Load (.Local retLocal)), .StorageLive unitTmpLoc]
        terminator := .Intrinsic .AtomicStore [flagPtrExpr, constU8 1] (.Local unitTmpLoc) (some doneRetBb)
        kind := .Regular
      }),
      (doneRetBb, {
        statements := [.StorageDead unitTmpLoc]
        terminator := .Return
        kind := .Regular
      }),
      (cachedBb, {
        statements := [.StorageDead flagTmpLoc, .Assign (.Local retLocal) (.Load retBufPlace)]
        terminator := .Return
        kind := .Regular
      })
    ]
    blocksMap := extraBlks.foldl (fun acc (bn, b) => (acc.insert bn b).2) blocksRewritten
    startBb := entryBb
  return ({
    locals := localsMap
    args := pfun.args.map (fun l => ⟨mkName l⟩)
    ret := ⟨mkName pfun.ret⟩
    calling_convention := pfun.callingConvention
    blocks := blocksMap
    start := startBb
    implicit_writes := pfun.implicitWrites
  }, cur)

def instantiateFunction? (T : Type) [Target T] (bundle : PolyBundle)
    (key : MonoKey) (st : MonoState) : Except String (Function × MonoState) := do
  let pfun ← findFun? bundle key.funId
  instantiatePolyFunction? T bundle pfun key st

def makeStartFunction (mainName : FnName) : Function :=
  let retLocal : LocalName := ⟨mkName 0⟩
  let locals := (SpecMap.empty.insert retLocal unitTy).2
  let bb0 : BbName := ⟨mkName 0⟩
  let bb1 : BbName := ⟨mkName 1⟩
  let b0 : BasicBlock := {
    statements := []
    terminator := .Call (.Constant (.FnPointer mainName) (.Ptr .FnPtr)) .Rust []
      (.Local retLocal) (some bb1) none
    kind := .Regular
  }
  let b1 : BasicBlock := {
    statements := []
    terminator := .Intrinsic .Exit [] (.Local retLocal) none
    kind := .Regular
  }
  let blocks := ((SpecMap.empty.insert bb0 b0).2.insert bb1 b1).2
  {
    locals
    args := []
    ret := retLocal
    calling_convention := .C
    blocks
    start := bb0
    implicit_writes := true
  }

mutual
  def sameByteLayout (t1 t2 : Ty) : Bool :=
    match t1, t2 with
    | .Bool, .Bool => true
    | .Int a, .Int b => a == b
    | .Ptr p1, .Ptr p2 =>
      match p1, p2 with
      | .FnPtr, .FnPtr => true
      | .VTablePtr u1, .VTablePtr u2 => u1 == u2
      | _, _ => p1.metaKind == p2.metaKind
    | .PatternedPrim a pa, .PatternedPrim b pb => pa == pb && sameByteLayout a b
    | .Array a na, .Array b nb => na == nb && sameByteLayout a b
    | .Slice a, .Slice b => sameByteLayout a b
    | .TraitObject u1, .TraitObject u2 => u1 == u2
    | .Tuple fs1 h1 u1, .Tuple fs2 h2 u2 =>
      h1 == h2 &&
      sameByteLayoutFields fs1 fs2 &&
      match u1, u2 with
      | none, none => true
      | some x, some y => sameByteLayout x y
      | _, _ => false
    | .Union fs1 cs1 s1 a1, .Union fs2 cs2 s2 a2 =>
      cs1 == cs2 && s1 == s2 && a1 == a2 &&
      sameByteLayoutFields fs1 fs2
    | .Enum ⟨entries1⟩ dt1 d1 s1 a1, .Enum ⟨entries2⟩ dt2 d2 s2 a2 =>
      dt1 == dt2 && d1 == d2 && s1 == s2 && a1 == a2 &&
      sameByteLayoutVariants entries1 entries2
    | _, _ => false
  termination_by structural t1

  def sameByteLayoutFields (fs1 fs2 : List (Offset × Ty)) : Bool :=
    match fs1, fs2 with
    | [], [] => true
    | (o1, t1) :: r1, (o2, t2) :: r2 =>
      o1 == o2 && sameByteLayout t1 t2 && sameByteLayoutFields r1 r2
    | _, _ => false
  termination_by structural fs1

  def sameByteLayoutVariants (vs1 vs2 : List (Int × Variant)) : Bool :=
    match vs1, vs2 with
    | [], [] => true
    | (k1, ⟨v1ty, v1tag⟩) :: r1, (k2, ⟨v2ty, v2tag⟩) :: r2 =>
      k1 == k2 && v1tag == v2tag && sameByteLayout v1ty v2ty &&
        sameByteLayoutVariants r1 r2
    | _, _ => false
  termination_by structural vs1
end

def buildTraitsMap (bundle : PolyBundle) : SpecMap TraitName (SpecSet TraitMethodName) :=
  Id.run do
    let mut traitsMap : SpecMap TraitName (SpecSet TraitMethodName) := SpecMap.empty
    for td in bundle.traits do
      let mut mset : SpecSet TraitMethodName := SpecSet.empty
      let slots := (td.vtableMethodSlots.getD (List.range td.methods.length)) ++
        (td.vtableMethodMap.map Prod.snd) ++ (td.superTraitSlots.map (·.1))
      for i in slots do
        mset := mset.insert ⟨mkName i⟩
      traitsMap := (traitsMap.insert ⟨mkName td.id⟩ mset).2
    return traitsMap

def materializeGlobal? (T : Type) [Target T] (bundle : PolyBundle)
    (g : PolyGlobalDecl) (checkLayout : Bool) : Except String (Option Global) := do
  if g.isThreadLocal then
    throw s!"out-of-scope: thread-local: static `{g.name}` (#{g.id})"
  let some bytes := g.bytes | return none
  let mut gAlign := g.align
  if checkLayout then
    let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
    let effTy ← resolvePolyTy? T bundle emptyEnv g.ty
    if g.bytesFromRustc then
      let some rTy := g.rustcTy
        | throw s!"global `{g.name}` (#{g.id}) has rustc-baked bytes with unknown rustc layout"
      if !sameByteLayout rTy effTy then
        throw s!"global `{g.name}` (#{g.id}) has rustc-baked bytes whose layout differs from effective oracle"
    match effTy.layout? T with
    | some (.Sized sz al) =>
      if bytes.length != sz.bytes.toNat then
        throw s!"global `{g.name}` (#{g.id}) byte length {bytes.length} != type size {sz.bytes}"
      if al.bytes > gAlign.bytes then gAlign := al
    | some (.Slice elemSz al) =>
      if elemSz.bytes.toNat != 0 && bytes.length % elemSz.bytes.toNat != 0 then
        throw s!"global `{g.name}` (#{g.id}) byte length {bytes.length} is not a multiple of slice element size {elemSz.bytes}"
      if al.bytes > gAlign.bytes then gAlign := al
    | some (.Tuple head _) =>
      if bytes.length < head.«end».bytes.toNat then
        throw s!"global `{g.name}` (#{g.id}) byte length {bytes.length} < unsized tuple head size {head.«end».bytes}"
      if head.align.bytes > gAlign.bytes then gAlign := head.align
    | _ => pure ()
  let relocs : List (Offset × Relocation) :=
    g.relocations.map fun r => (⟨r.offset⟩, { name := ⟨mkName r.globalId⟩, offset := ⟨r.targetOffset⟩ })
  return some {
    bytes
    relocations := relocs
    align := gAlign
  }

def isPolyUnitTy (bundle : PolyBundle) (tid : PolyTyId) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match getPolyTy? bundle tid with
    | .ok (.Adt declId [] [] []) =>
      match findAdt? bundle declId with
      | .ok adt =>
        match adt.kind with
        | .Alias inner =>
          if adt.numTypeVars == 0 && adt.numConstVars == 0 && adt.numTraitClauses == 0 then
            isPolyUnitTy bundle inner fuel'
          else
            false
        | .Struct [] => adt.isTuple
        | _ => false
      | .error _ => false
    | _ => false

/-- Computable monomorphization of a `PolyBundle` using its `LayoutOracle`, returning both the
    monomorphized `Program` and accumulated audit warnings. -/
def monomorphizeWithWarnings? (T : Type) [Target T] (bundle : PolyBundle) (fuel : Nat := 1000) :
    Except String (Program × List String) := do
  let bundle := bundle.withFreshClosures
  let some mainId := bundle.startFn
    | throw "PolyBundle has no `startFn` (`main`) entry point"
  let mainPfun ← findFun? bundle mainId
  if mainPfun.numTypeVars != 0 || mainPfun.numConstVars != 0 || mainPfun.numTraitClauses != 0 then
    throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` cannot be generic"
  if !mainPfun.args.isEmpty then
    throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` must take 0 arguments, got {mainPfun.args.length}"
  if mainPfun.callingConvention != .Rust then
    throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` must use Rust calling convention"
  let some (_, mainRetPolyTy) := mainPfun.locals.find? (·.1 == mainPfun.ret)
    | throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` missing return local #{mainPfun.ret}"
  if !isPolyUnitTy bundle mainRetPolyTy then
    throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` must return `()`"
  let mainKey : MonoKey := { funId := mainId, env := { tyArgs := [], constArgs := [], traitArgs := [] } }
  let mainName : FnName := ⟨mkName 0⟩
  let mut st : MonoState := {
    worklist := [(mainKey, mainName)]
    assigned := [(mainKey, mainName)]
    assignedByFun := ({} : Std.HashMap Nat (List (MonoKey × FnName))).insert mainKey.funId [(mainKey, mainName)]
    functions := SpecMap.empty
    nextFnId := 1
    nextPromotedGlobalId := 1 + bundle.globals.foldl (fun m g => max m g.id) 0
  }
  for _ in [0:fuel] do
    match st.worklist with
    | [] => break
    | (key, fname) :: rest =>
      st := { st with worklist := rest }
      let (fn, st') ← instantiateFunction? T bundle key st
      st := { st' with functions := (st'.functions.insert fname fn).2 }
  if !st.worklist.isEmpty then
    throw s!"monomorphize? exceeded fuel {fuel}"
  let some mainFn := st.functions.get mainName
    | throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` was not instantiated"
  if !mainFn.args.isEmpty || mainFn.locals.get mainFn.ret != some unitTy then
    throw s!"out-of-scope: non-unit-main: entry point `{mainPfun.name}` must take 0 arguments and return `()`"

  let startName : FnName := ⟨mkName st.nextFnId⟩
  let startFn := makeStartFunction mainName
  let functions := (st.functions.insert startName startFn).2

  -- Transitive closure of globals reachable from monomorphized functions via relocations.
  let mut globalMap : Std.HashMap Nat PolyGlobalDecl := {}
  for g in bundle.globals do
    globalMap := globalMap.insert g.id g

  let mut reachSet : Std.HashSet Nat := {}
  let mut reachGlobals : List Nat := []
  let mut gQueue : List Nat := []
  for gid in st.usedGlobals do
    if !reachSet.contains gid then
      reachSet := reachSet.insert gid
      reachGlobals := gid :: reachGlobals
      gQueue := gid :: gQueue

  for _ in [0:bundle.globals.size + st.usedGlobals.length + 1] do
    match gQueue with
    | [] => break
    | gid :: rest =>
      gQueue := rest
      if let some g := globalMap.get? gid then
        for r in g.relocations do
          if !reachSet.contains r.globalId then
            reachSet := reachSet.insert r.globalId
            reachGlobals := r.globalId :: reachGlobals
            gQueue := r.globalId :: gQueue

  let mut globalsMap : SpecMap GlobalName Global := SpecMap.empty
  for gid in reachGlobals do
    let some g := globalMap.get? gid
      | throw s!"missing global #{gid}"
    match ← materializeGlobal? T bundle g true with
    | some mg =>
      globalsMap := (globalsMap.insert ⟨mkName g.id⟩ mg).2
    | none =>
      throw s!"missing bytes for global `{g.name}` (#{g.id})"
  for (gname, mg) in st.promotedGlobals do
    globalsMap := (globalsMap.insert gname mg).2

  for (key, _) in st.assigned.reverse do
    if let .ok pfun := findFun? bundle key.funId then
      if let some w := pfun.synthWarning? then
        st := addWarning st w

  return ({
    functions
    start := startName
    globals := globalsMap
    traits := buildTraitsMap bundle
    vtables := st.vtables
  }, st.warnings)

/-- Computable monomorphization of a `PolyBundle` using its `LayoutOracle`. -/
def monomorphize? (T : Type) [Target T] (bundle : PolyBundle) (fuel : Nat := 1000) :
    Except String Program := do
  return (← monomorphizeWithWarnings? T bundle fuel).1

/-- Monomorphize `bundle` against an explicit caller-supplied `LayoutOracle`. -/
def monomorphizeWithOracle? (T : Type) [Target T] (bundle : PolyBundle) (oracle : LayoutOracle) :
    Except String Program :=
  monomorphize? T { bundle with oracle }

/-- Relational monomorphization specification: `mono` is a sound monomorphization of `bundle`
    under its `LayoutOracle` whenever `monomorphize?` produces `mono` (and `mono` is well-formed). -/
def MonoInst (T : Type) [Target T] (bundle : PolyBundle) (mono : Program) : Prop :=
  monomorphize? T bundle = .ok mono ∧ mono.Wf T

end MiniRust.Poly
