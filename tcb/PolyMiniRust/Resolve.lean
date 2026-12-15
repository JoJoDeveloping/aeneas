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
  deriving Repr

private def resolvedTyListBeqExact : List ResolvedTy → List ResolvedTy → Bool
  | [], [] => true
  | a :: as, b :: bs => a.beqExact b && resolvedTyListBeqExact as bs
  | _, _ => false

private def optResolvedTraitRefBeqExact : Option ResolvedTraitRef → Option ResolvedTraitRef → Bool
  | none, none => true
  | some a, some b => a.beqExact b
  | _, _ => false

/-- Exact equality on `MonoEnv` preventing cache collisions across `MonoKey`, `VTableMonoKey`,
    `synthVTables`, `constInitCaches`, and static dependency graphs. -/
instance : BEq MonoEnv where
  beq a b :=
    resolvedTyListBeqExact a.tyArgs b.tyArgs &&
    a.constArgs == b.constArgs &&
    ResolvedTraitRef.beqListExact a.traitArgs b.traitArgs &&
    optResolvedTraitRefBeqExact a.selfTraitRef? b.selfTraitRef?

def mkName (n : Nat) : Specr.Name := ⟨UInt32.ofNat n⟩

def unitTy : Ty :=
  .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none

def neverTy : Ty :=
  .Enum SpecMap.empty { signed := .Unsigned, size := Size.fromBytesConst 1 }
    .Invalid Size.ZERO Align.ONE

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

private def coalesceMonoCellIntervalsAux (c1 : Offset × Size) : List (Offset × Size) → List (Offset × Size)
  | [] => [c1]
  | c2 :: rest =>
    if c2.1.raw ≤ c1.1.raw + c1.2.raw then
      let merged : Offset × Size :=
        (⟨c1.1.raw⟩, ⟨max (c1.1.raw + c1.2.raw) (c2.1.raw + c2.2.raw) - c1.1.raw⟩)
      coalesceMonoCellIntervalsAux merged rest
    else
      c1 :: coalesceMonoCellIntervalsAux c2 rest

def coalesceMonoCellIntervals : List (Offset × Size) → List (Offset × Size)
  | [] => []
  | c :: rest => coalesceMonoCellIntervalsAux c rest

def arrayUnsafeCells (elemSize : Size) (count : Nat)
    (elemCells : List (Offset × Size)) : List (Offset × Size) :=
  Id.run do
    let mut out : List (Offset × Size) := []
    for i in List.range count do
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
      let usizeIt := IntType.usizeTy T
      let isUsize : Bool := match expectedTy with
        | .Int it => it.signed == .Unsigned && it.size == Target.ptrSize T
        | _ => false
      match name with
      | "core::mem::SizedTypeProperties::SIZE" =>
        if isUsize && usizeIt.canRepresent sz.bytes then some sz.bytes else none
      | "core::mem::SizedTypeProperties::ALIGN" =>
        if isUsize && usizeIt.canRepresent al.bytes then some al.bytes else none
      | "core::mem::SizedTypeProperties::IS_ZST" =>
        if expectedTy == .Bool then some (if sz.bytes == 0 then 1 else 0) else none
      | "core::mem::SizedTypeProperties::MAX_SLICE_LEN" =>
        if isUsize then
          let bits := (Target.ptrSize T).bytes.toNat * 8
          let isizeMax : Int := Int.ofNat ((1 <<< (bits - 1)) - 1)
          let usizeMax : Int := Int.ofNat ((1 <<< bits) - 1)
          let res := if sz.bytes == 0 then usizeMax else isizeMax / sz.bytes
          if usizeIt.canRepresent res then some res else none
        else none
      | _ => none
    | _ => none
  | [] => none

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
    | .ok (.Int _ _) | .ok .Bool | .ok .Char | .ok .RawByte | .ok .Str | .ok (.Ref _ _) | .ok (.RawPtr _ _)
    | .ok (.FnDef _) | .ok (.FnPtr _ _ _ _) | .ok .Never | .ok (.PtrMetadata _)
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

private def polyUnitTupleDeclId? (bundle : PolyBundle) : Option Nat :=
  (bundle.adts.find? fun a =>
    a.isTuple && (match a.kind with | .Struct [] => true | _ => false)).map (·.id)

private def typeVarIsCycleStub (bundle : PolyBundle) (env : MonoEnv) (id : PolyTyId) : Bool :=
  match bundle.polyTypes[id]? with
  | some (.TypeVar 0 vid) => (env.tyArgs[vid]?.map (·.isCycleStub)).getD false
  | _ => false

private def nominalKeyMayContainCoroutine (bundle : PolyBundle) : NominalTyKey → Nat → Bool
  | _, 0 => true
  | nk, fuel' + 1 =>
    match nk with
    | .int _ _ | .bool | .char | .rawByte | .never | .str
    | .ref _ _ | .rawPtr _ _ | .nonNull _ | .dynMetadata _ | .vtablePtr _
    | .fnDef _ | .fnPtr _ _ _ _ | .ptrMetadata _ | .dynTrait .. | .float _ => false
    | .box p a? =>
      nominalKeyMayContainCoroutine bundle p fuel' ||
      (a?.map (nominalKeyMayContainCoroutine bundle · fuel') |>.getD false)
    | .array e len => len != 0 && nominalKeyMayContainCoroutine bundle e fuel'
    | .slice e | .pattern e _ => nominalKeyMayContainCoroutine bundle e fuel'
    | .adt dId subNoms _ =>
      adtMayContainCoroutine bundle dId ||
      subNoms.any (nominalKeyMayContainCoroutine bundle · fuel')
    | .unsupported _ | .unknown => true

private def isSysrootCoreTraitDecl (bundle : PolyBundle) (td : PolyTraitDecl) : Bool :=
  td.isSysrootCore || (!bundle.traits.any (·.isSysrootCore) && td.langItem.isSome)

private def listStartsWithChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, p :: ps => c == p && listStartsWithChars cs ps

private def listContainsChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, pat => listStartsWithChars (c :: cs) pat || listContainsChars cs pat

private def strContainsSubstr (s sub : String) : Bool :=
  listContainsChars s.toList sub.toList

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
        | .int _ _ | .bool | .char | .rawByte | .never | .str
        | .ref .Immutable _ | .rawPtr _ _ | .nonNull _ | .dynMetadata _
        | .vtablePtr _ | .fnDef _ | .fnPtr _ _ _ _ | .ptrMetadata _ => true
        | .ref .Mutable _ | .box _ _ | .slice _ | .dynTrait .. | .float _
        | .unsupported _ => false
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
            else if adt.name.endsWith "::Closure" &&
                (strContainsSubstr adt.name "{{closure}}" || strContainsSubstr adt.name "{closure" ||
                 bundle.traitImpls.any fun c =>
                   !c.isNegative &&
                   ((bundle.traits.find? (·.id == c.traitId)).map
                     (fun td => isSysrootCoreTraitDecl bundle td && td.langItem == some "FnOnce")) == some true &&
                   match c.implTypeArgs[0]? with
                   | some p =>
                     match getPolyTy? bundle (unwrapPolyAlias0 bundle p) with
                     | .ok (.Adt cid _ _ _) => cid == dId
                     | _ => false
                   | none => false) then
              let hasCloneImpl := bundle.traitImpls.any fun c =>
                !c.isNegative &&
                ((bundle.traits.find? (·.id == c.traitId)).map
                  (fun td => isSysrootCoreTraitDecl bundle td && td.langItem == some "Clone")) == some true &&
                match c.implTypeArgs[0]? with
                | some p =>
                  match getPolyTy? bundle (unwrapPolyAlias0 bundle p) with
                  | .ok (.Adt cid _ _ _) =>
                    cid == dId ||
                    ((bundle.adts.find? (·.id == cid)).map (fun ca => ca.kind matches .Alias _) == some true)
                  | .ok (.TypeVar _ _) => true
                  | _ => false
                | none => true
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
          | .ok (.Int it _) => some (.int it)
          | .ok .Bool => some .bool
          | .ok .Char => some .char
          | .ok .RawByte => some .rawByte
          | .ok .Str => some .str
          | .ok .Never => some .never
          | .ok (.Ref mutbl _) => some (.ref mutbl .unknown)
          | .ok (.RawPtr mutbl _) => some (.rawPtr mutbl .unknown)
          | .ok (.FnDef _) | .ok (.FnPtr _ _ _ _) | .ok (.VTablePtr _) => some .unknown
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
        | .Int _ _ | .Bool | .Char | .RawByte | .Str | .FnPtr _ _ _ _ | .Never | .VTablePtr _ => true
        | .FnDef callee? =>
          match callee? with
          | none => true
          | some (.Fun fref) =>
            isClosedPolyTyList bundle fref.typeArgs fuel' &&
            isClosedPolyConstList bundle fref.constArgs fuel' &&
            isClosedPolyTraitRefList bundle fref.traitRefs fuel'
          | some (.Trait trId _ ts cs trs st?) =>
            isClosedPolyTraitRef bundle trId fuel' &&
            isClosedPolyTyList bundle ts fuel' &&
            isClosedPolyConstList bundle cs fuel' &&
            isClosedPolyTraitRefList bundle trs fuel' &&
            (match st? with | some st => isClosedPolyTy bundle st fuel' | none => true)
          | some (.TraitConstInit trId _) => isClosedPolyTraitRef bundle trId fuel'
          | some (.StaticInitAddr _) => true
        | .TypeVar _ _ | .Unsupported _ => false
        | .Ref _ p | .RawPtr _ p | .Slice p | .PtrMetadata p | .DynMetadata p | .Pattern p _ =>
          isClosedPolyTy bundle p fuel'
        | .Box p a? =>
          isClosedPolyTy bundle p fuel' &&
          match a? with | some a => isClosedPolyTy bundle a fuel' | none => true
        | .Array e cnt => isClosedPolyTy bundle e fuel' && isClosedPolyConst bundle cnt fuel'
        | .Adt _ ts cs trs =>
          isClosedPolyTyList bundle ts fuel' &&
          isClosedPolyConstList bundle cs fuel' &&
          isClosedPolyTraitRefList bundle trs fuel'
        | .DynTrait _ assocs _ _ aargs _ _ _ =>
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
      | some (.Ref _ p) | some (.RawPtr _ p) | some (.Slice p) | some (.Array p _)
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

mutual
  def sameByteLayout (t1 t2 : Ty) : Bool :=
    match t1, t2 with
    | .Bool, .Bool => true
    | .Int a, .Int b => a == b
    | .Ptr p1, .Ptr p2 => p1 == p2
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

/-- Well-formedness check for `Ty.PatternedPrim` matching `MiniRust.Ty.wellFormed`. -/
def isWellFormedPatternedPrim (T : Type) [Target T] : Ty → Bool
  | .PatternedPrim (.Int int_ty) (.PatternedInt niches) =>
    Target.validSize T int_ty.size &&
    niches.all fun (start, «end») =>
      decide (start < «end») && int_ty.canRepresent start && int_ty.canRepresent («end» - 1)
  | .PatternedPrim (.Ptr (.Raw _)) .PatternedPtrNonNull => true
  | _ => false

private def resolveNominalKeyAssocDestruct (bundle : PolyBundle) (nk : NominalTyKey)
    (fuel : Nat := 16) : AssocDestructInfo :=
  match fuel with
  | 0 => .unknown
  | fuel' + 1 =>
    match nk with
    | .int _ _ | .bool | .char | .rawByte | .never | .str
    | .ref _ _ | .rawPtr _ _ | .nonNull _ | .dynMetadata _
    | .vtablePtr _ | .fnDef _ | .fnPtr _ _ _ _ | .ptrMetadata _ => .noop
    | .pattern b _ => resolveNominalKeyAssocDestruct bundle b fuel'
    | .array e len =>
      if len == 0 then .noop
      else if resolveNominalKeyAssocDestruct bundle e fuel' == .noop then .noop
      else .unknown
    | .adt declId subNoms subConsts =>
      match findAdt? bundle declId with
      | .ok adt =>
        if adt.isTuple then
          if subNoms.all (fun s => resolveNominalKeyAssocDestruct bundle s fuel' == .noop) then .noop
          else .unknown
        else if adt.isPhantomData then .noop
        else if subNoms.isEmpty && subConsts.isEmpty && adt.numTypeVars == 0 && adt.numConstVars == 0 then
          resolveConcreteAdt0Destruct bundle declId
        else .unknown
      | .error _ => .unknown
    | _ => .unknown

private def hasCustomBoxAllocInKey? (nk : NominalTyKey) (fuel : Nat := 32) : Option String :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match nk with
    | .box _ (some ak) =>
      some s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got {repr ak})"
    | .box p none => hasCustomBoxAllocInKey? p fuel'
    | .ref _ p | .rawPtr _ p | .nonNull p | .dynMetadata p
    | .array p _ | .slice p | .pattern p _ | .ptrMetadata p => hasCustomBoxAllocInKey? p fuel'
    | .fnDef (.fun _ ts _) | .fnDef (.builtin _ ts _) =>
      ts.findSome? (hasCustomBoxAllocInKey? · fuel')
    | .fnDef (.trait _ _ sk ts _) =>
      (sk.bind (hasCustomBoxAllocInKey? · fuel')) <|> ts.findSome? (hasCustomBoxAllocInKey? · fuel')
    | .fnPtr _ ins out? _ =>
      ins.findSome? (hasCustomBoxAllocInKey? · fuel') <|> (out?.bind (hasCustomBoxAllocInKey? · fuel'))
    | .dynTrait _ _ _ _ _ _ assocs _ =>
      assocs.findSome? fun (_, _, _, nk?) => nk?.bind (hasCustomBoxAllocInKey? · fuel')
    | .adt _ ts _ => ts.findSome? (hasCustomBoxAllocInKey? · fuel')
    | _ => none
termination_by structural fuel

mutual
  private def substPolyNominalKey (bundle : PolyBundle) (subNoms : List NominalTyKey)
      (subConsts : List Int) (id : PolyTyId) (fuel : Nat) : NominalTyKey :=
    match fuel with
    | 0 => .unknown
    | fuel' + 1 =>
      match bundle.polyTypes[id]? with
      | none => .unknown
      | some (d : PolyTyDef) =>
        match d with
        | .Int it ps => .int it ps
        | .Bool => .bool
        | .Char => .char
        | .RawByte => .rawByte
        | .Str => .str
        | .Never => .never
        | .TypeVar 0 vid => subNoms.getD vid .unknown
        | .Pattern b pat => .pattern (substPolyNominalKey bundle subNoms subConsts b fuel') pat
        | .DynTrait tid assocTypes isFreeze isUnpin assocTraitArgs rawUnpin rawUnsafeUnpin autoTraitIds =>
          let nomAssocs := assocTypes.map fun (trTid, aid, sp, pty?) =>
            (trTid, aid, sp, pty?.map (substPolyNominalKey bundle subNoms subConsts · fuel'))
          let nomTraitArgs := normDynAssocArgKeys <| (List.range assocTypes.length).map fun i =>
            (assocTraitArgs.getD i none).bind fun (ts, cs) =>
              let tks := ts.map (substPolyNominalKey bundle subNoms subConsts · fuel')
              if tks.all NominalTyKey.isConcrete then
                (cs.mapM fun (c : PolyConst) => match c with
                  | .Int v _ => some v
                  | .Bool b => some (if b then 1 else 0)
                  | .Var 0 cv => subConsts[cv]?
                  | _ => none).map (tks, ·)
              else none
          let effRu := rawUnpin || isUnpin
          let effRuu := rawUnsafeUnpin || isUnpin
          .dynTrait tid isFreeze isUnpin effRu effRuu autoTraitIds nomAssocs nomTraitArgs
        | .Adt did tArgs cArgs _ =>
          let nextNoms := tArgs.map (substPolyNominalKey bundle subNoms subConsts · fuel')
          let nextConsts? := cArgs.mapM fun (c : PolyConst) => match c with
            | .Int v _ => some v
            | .Bool b => some (if b then 1 else 0)
            | .Var 0 cv => subConsts[cv]?
            | _ => none
          match nextConsts? with
          | some ncs => .adt did nextNoms ncs
          | none => .unknown
        | _ => .unknown
  termination_by structural fuel

  /-- Follow `Adt.ptrMetadata = .InheritFrom inner` / DST struct tails down to the tail
      `.dynTrait` key (falling back to `.dynTrait fallbackTid ...` for bare vtable traits). -/
  def tailDynTraitKey (bundle : PolyBundle) (nk : NominalTyKey) (fallbackTid : Nat)
      (fuel : Nat := 32) : NominalTyKey :=
    match fuel with
    | 0 => .dynTrait fallbackTid false false false false [] [] []
    | fuel' + 1 =>
      match nk with
      | .dynTrait .. => nk
      | .pattern b _ => tailDynTraitKey bundle b fallbackTid fuel'
      | .adt declId subNoms subConsts =>
        match bundle.adts.find? (·.id == declId) with
        | some adt =>
          match adt.ptrMetadata with
          | some (.VTable tid) => .dynTrait tid false false false false [] [] []
          | some .None | some .Length => .dynTrait fallbackTid false false false false [] [] []
          | some (.InheritFrom inner) =>
            let innerNk := substPolyNominalKey bundle subNoms subConsts inner fuel'
            tailDynTraitKey bundle innerNk fallbackTid fuel'
          | none =>
            match adt.kind with
            | .Alias inner =>
              let innerNk := substPolyNominalKey bundle subNoms subConsts inner fuel'
              tailDynTraitKey bundle innerNk fallbackTid fuel'
            | .Struct fields =>
              match fields.getLast? with
              | some last =>
                let lastNk := substPolyNominalKey bundle subNoms subConsts last fuel'
                tailDynTraitKey bundle lastNk fallbackTid fuel'
              | none => .dynTrait fallbackTid false false false false [] [] []
            | .Opaque =>
              if adt.isUnsafeCell || adt.isUnsafePinned then
                match subNoms[0]? with
                | some innerNk => tailDynTraitKey bundle innerNk fallbackTid fuel'
                | none => .dynTrait fallbackTid false false false false [] [] []
              else .dynTrait fallbackTid false false false false [] [] []
            | _ => .dynTrait fallbackTid false false false false [] [] []
        | none => .dynTrait fallbackTid false false false false [] [] []
      | _ => .dynTrait fallbackTid false false false false [] [] []
  termination_by structural fuel
end

private def ptrMetadataNominalKey (bundle : PolyBundle) (mk : PointerMetaKind)
    (pointeeKey : NominalTyKey) : NominalTyKey :=
  match mk with
  | .None =>
    match polyUnitTupleDeclId? bundle with
    | some uid => .adt uid [] []
    | none => .ptrMetadata pointeeKey
  | .ElementCount =>
    .int { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ } true
  | .VTablePointer tn =>
    .dynMetadata (tailDynTraitKey bundle pointeeKey tn.1.raw.toNat)

def metaKindOfNominalKey? (T : Type) [Target T] (bundle : PolyBundle)
    (nk : NominalTyKey) (fuel : Nat := 32) : Option PointerMetaKind :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match nk with
    | .int _ _ | .bool | .char | .rawByte | .never
    | .ref _ _ | .rawPtr _ _ | .box _ _ | .nonNull _ | .dynMetadata _
    | .vtablePtr _ | .fnDef _ | .fnPtr _ _ _ _ | .array _ _ | .ptrMetadata _
    | .float _ => some .None
    | .str | .slice _ => some .ElementCount
    | .dynTrait tid .. => some (.VTablePointer ⟨mkName tid⟩)
    | .pattern b _ => metaKindOfNominalKey? T bundle b fuel'
    | .adt declId subNoms subConsts =>
      match bundle.oracle.entries.find? (fun e =>
          !e.isCycleStub && !e.isCycleScratch &&
          e.declId == declId && e.typeArgKeys == subNoms && e.constArgs == subConsts &&
          e.pointeeInfo.isSome) with
      | some e => e.pointeeInfo.map (·.layout.metaKind)
      | none =>
        match bundle.adts.find? (·.id == declId) with
        | none => none
        | some adt =>
          match adt.ptrMetadata with
          | some .None => some .None
          | some .Length => some .ElementCount
          | some (.VTable tid) => some (.VTablePointer ⟨mkName tid⟩)
          | some (.InheritFrom inner) =>
            metaKindOfNominalKey? T bundle (substPolyNominalKey bundle subNoms subConsts inner fuel') fuel'
          | none =>
            match adt.kind with
            | .Alias inner =>
              metaKindOfNominalKey? T bundle (substPolyNominalKey bundle subNoms subConsts inner fuel') fuel'
            | .Struct fields =>
              match fields.getLast? with
              | none => some .None
              | some last =>
                metaKindOfNominalKey? T bundle (substPolyNominalKey bundle subNoms subConsts last fuel') fuel'
            | .Union _ | .Enum _ => some .None
            | .Opaque =>
              if adt.isUnsafeCell || adt.isUnsafePinned then
                subNoms.head?.bind (metaKindOfNominalKey? T bundle · fuel')
              else if adt.isPhantomData || adt.isPhantomPinned || adt.isGlobalAlloc then some .None
              else none
    | .unsupported _ | .unknown => none
termination_by structural fuel

structure KeyEnv where
  tyKeys : List NominalTyKey := []
  consts : List Int := []
  trKeys : List (Option (TraitArgKey × Option NominalTyKey)) := []
  selfTrKey? : Option (Option (TraitArgKey × Option NominalTyKey)) := none

private def traitArgWithSelfOfResolved (bundle : PolyBundle) :
    ResolvedTraitRef → Option (TraitArgKey × Option NominalTyKey)
  | .Impl implId rTys cs rTrs =>
    let ignored := match bundle.traitImpls.find? (·.id == implId) with
      | some timpl => bundle.isIgnoredClauseTrait timpl.traitId
      | none => false
    if ignored then none
    else
      let trKeys := normTraitArgKeys (rTrs.map fun r => (traitArgWithSelfOfResolved bundle r).map Prod.fst)
      some (.impl implId (rTys.map (·.nominalKey)) cs trKeys, none)
  | .Builtin tid assocTypes _ =>
    if bundle.isIgnoredClauseTrait tid then none
    else some (.builtin tid (assocTypes.map fun (aid, r) => (aid, r.nominalKey)), none)
  | .Dyn tid rTys _ _ _ superPath _ nonSelfArgKey? =>
    if bundle.isIgnoredClauseTrait tid then none
    else some (.dyn tid superPath nonSelfArgKey?, rTys[0]?.map (·.nominalKey))
  | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => none

private def KeyEnv.ofMonoEnv (bundle : PolyBundle) (env : MonoEnv) : KeyEnv :=
  { tyKeys := env.tyArgs.map (·.nominalKey)
    consts := env.constArgs
    trKeys := env.traitArgs.map (traitArgWithSelfOfResolved bundle)
    selfTrKey? := env.selfTraitRef?.map (traitArgWithSelfOfResolved bundle) }

mutual
  private def evalKeyConstInt? (T : Type) [Target T] (bundle : PolyBundle) (kenv : KeyEnv)
      (monoEnv? : Option MonoEnv) (c : PolyConst) (fuel : Nat) : Except String Int :=
    match fuel with
    | 0 => throw "evalKeyConstInt? fuel exhausted"
    | fuel' + 1 =>
      match c with
      | .Bool b => return (if b then 1 else 0)
      | .Int v _ => return v
      | .Var depth id =>
        if depth != 0 then throw s!"unsupported non-zero DeBruijn depth {depth} for ConstVar"
        else match kenv.consts[id]? with
        | some n => return n
        | none => throw s!"missing ConstVar {id} in env"
      | _ =>
        match monoEnv? with
        | some env => resolveConstInt? T bundle env c fuel'
        | none =>
          match kenv.tyKeys.mapM (resolveNominalTyKey? T bundle · fuel' true) with
          | some rTys =>
            let rec reconstructTrKey (rf : Nat) : Option TraitArgKey → Option ResolvedTraitRef
              | none => some .NoopDestruct
              | some (.builtin tid assocs) =>
                match rf with
                | 0 => none
                | rf' + 1 => do
                  let rAssocs ← assocs.mapM fun (aid, nk) =>
                    (resolveNominalTyKey? T bundle nk rf' true).map (aid, ·)
                  pure (.Builtin tid rAssocs false)
              | some (.impl iid tks cs trks) =>
                match rf with
                | 0 => none
                | rf' + 1 => do
                  let rTs ← tks.mapM (resolveNominalTyKey? T bundle · rf' true)
                  let rTrs ← trks.mapM (reconstructTrKey rf')
                  pure (.Impl iid rTs cs rTrs)
              | some (.dyn tid sp nsa) =>
                match rf with
                | 0 => none
                | rf' + 1 =>
                  let _ := rf'
                  pure (.Dyn tid [] [] [] [] sp [] nsa)
            let reconstructTr : Option (TraitArgKey × Option NominalTyKey) → Option ResolvedTraitRef
              | none => some .NoopDestruct
              | some (.dyn tid sp nsa, selfKey?) =>
                let rSelf? := selfKey?.bind (resolveNominalTyKey? T bundle · fuel' true)
                let (assocs, ata) := match selfKey? with
                  | some (.dynTrait _ _ _ _ _ _ as ata) => (as, ata)
                  | _ => ([], [])
                pure (.Dyn tid rSelf?.toList [] assocs [] sp ata nsa)
              | some (k, _) => reconstructTrKey fuel' (some k)
            match kenv.trKeys.mapM reconstructTr with
            | some rTrs =>
              resolveConstInt? T bundle { tyArgs := rTys, constArgs := kenv.consts, traitArgs := rTrs } c fuel'
            | none => throw s!"cannot evaluate non-trivial PolyConst {repr c} in KeyEnv"
          | none => throw s!"cannot evaluate non-trivial PolyConst {repr c} in KeyEnv"
  termination_by structural fuel

  private def evalKeyMetaKind? (T : Type) [Target T] (bundle : PolyBundle) (kenv : KeyEnv)
      (monoEnv? : Option MonoEnv) (id : PolyTyId) (fuel : Nat) : Except String PointerMetaKind :=
    match fuel with
    | 0 => throw s!"evalKeyMetaKind? fuel exhausted on PolyTyId #{id}"
    | fuel' + 1 =>
      match monoEnv? with
      | some env => resolveMetaKind? T bundle env id fuel'
      | none => do
        match ← getPolyTy? bundle id with
        | .Slice _ | .Str => return .ElementCount
        | .DynTrait tid .. => return .VTablePointer ⟨mkName tid⟩
        | .Pattern base _ => evalKeyMetaKind? T bundle kenv none base fuel'
        | .TypeVar depth vid =>
          if depth != 0 then throw s!"unsupported non-zero DeBruijn depth {depth} for TypeVar"
          else match kenv.tyKeys[vid]? with
          | some nk =>
            match metaKindOfNominalKey? T bundle nk fuel' with
            | some mk => return mk
            | none => throw s!"cannot determine pointer metadata for TypeVar #{vid}"
          | none => throw s!"missing TypeVar {vid} in env"
        | .Adt declId tArgs cArgs trArgs =>
          let adt ← findAdt? bundle declId
          let subEnv (inner : PolyTyId) : Except String PointerMetaKind := do
            let tKeys ← tArgs.mapM (evalNominalTyKeyWithEnv? T bundle kenv none · fuel')
            let cVals ← cArgs.mapM (evalKeyConstInt? T bundle kenv none · fuel')
            let trVals ← trArgs.mapM (evalTraitArgWithSelfWithEnv? T bundle kenv none · fuel')
            evalKeyMetaKind? T bundle { tyKeys := tKeys, consts := cVals, trKeys := trVals } none inner fuel'
          match adt.ptrMetadata with
          | some .None => return .None
          | some .Length => return .ElementCount
          | some (.VTable tid) => return .VTablePointer ⟨mkName tid⟩
          | some (.InheritFrom inner) => subEnv inner
          | none =>
            match adt.kind with
            | .Alias inner => subEnv inner
            | .Struct fields =>
              match fields.getLast? with
              | none => return .None
              | some last => subEnv last
            | .Union _ | .Enum _ => return .None
            | .Opaque =>
              if adt.isUnsafeCell || adt.isUnsafePinned then
                match tArgs.head? with
                | some inner => evalKeyMetaKind? T bundle kenv none inner fuel'
                | none => throw s!"UnsafeCell/UnsafePinned (#{declId}) missing type arg for pointer metadata"
              else
                let tKeys ← tArgs.mapM (evalNominalTyKeyWithEnv? T bundle kenv none · fuel')
                let cVals ← cArgs.mapM (evalKeyConstInt? T bundle kenv none · fuel')
                let trKeys ← trArgs.mapM (evalTraitArgKeyWithEnv? T bundle kenv none · fuel')
                match bundle.oracle.lookup? declId tKeys cVals trKeys with
                | some e =>
                  match e.pointeeInfo with
                  | some pi => return pi.layout.metaKind
                  | none => throw s!"cannot determine pointer metadata for opaque Adt {adt.name} (#{declId})"
                | none => throw s!"cannot determine pointer metadata for opaque Adt {adt.name} (#{declId})"
        | .TraitType trId assocId extraTys extraConsts extraTrs =>
          match ← evalTraitArgWithSelfWithEnv? T bundle kenv none trId fuel' with
          | some (.impl implId implTyKeys implConsts implTrKeys, _) =>
            let timpl ← findTraitImpl? bundle implId
            let some (_, assocPolyTy) := timpl.types.find? (fun p => p.1 == assocId)
              | throw s!"TraitImpl {timpl.name} missing associated type {assocId}"
            let exTys ← extraTys.mapM (evalNominalTyKeyWithEnv? T bundle kenv none · fuel')
            let exCs ← extraConsts.mapM (evalKeyConstInt? T bundle kenv none · fuel')
            let exTrs ← extraTrs.mapM (evalTraitArgWithSelfWithEnv? T bundle kenv none · fuel')
            let implEnv : KeyEnv := {
              tyKeys := implTyKeys ++ exTys
              consts := implConsts ++ exCs
              trKeys := implTrKeys.map (·.map (·, none)) ++ exTrs
            }
            evalKeyMetaKind? T bundle implEnv none assocPolyTy fuel'
          | some (.builtin tid assocKeys, _) =>
            match assocKeys.find? (·.1 == assocId) with
            | some (_, nk) =>
              match metaKindOfNominalKey? T bundle nk fuel' with
              | some mk => return mk
              | none => throw s!"cannot resolve pointer metadata for TraitType (assoc #{assocId}) on Builtin TraitRef {tid}"
            | none => throw s!"cannot resolve pointer metadata for TraitType (assoc #{assocId}) on Builtin TraitRef {tid}"
          | some (.dyn tid superPath nonSelfArgKey?, some (.dynTrait _ _ _ _ _ _ assocs assocTraitArgs)) =>
            match lookupDynAssocKey? assocs assocTraitArgs tid assocId superPath nonSelfArgKey? with
            | some nk =>
              match metaKindOfNominalKey? T bundle nk fuel' with
              | some mk => return mk
              | none => throw s!"cannot resolve pointer metadata for TraitType (assoc #{assocId}) on Dyn TraitRef {tid}"
            | none => throw s!"cannot resolve pointer metadata for TraitType (assoc #{assocId}) on Dyn TraitRef {tid}"
          | _ => throw s!"cannot resolve pointer metadata for TraitType (assoc #{assocId})"
        | .Int _ _ | .Bool | .Char | .RawByte | .Ref _ _ | .Box _ _ | .RawPtr _ _
        | .FnDef _ | .FnPtr _ _ _ _ | .Never | .Array _ _ | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _ =>
          return .None
        | .Unsupported msg => throw s!"cannot determine pointer metadata for unsupported PolyTy: {msg}"
  termination_by structural fuel

  private def evalKeyDiscriminantIntTyAndKind? (T : Type) [Target T] (bundle : PolyBundle)
      (kenv : KeyEnv) (monoEnv? : Option MonoEnv) (selfPolyTy : PolyTyId) (fuel : Nat) :
      Except String (IntType × DiscSelfKind) :=
    match fuel with
    | 0 => throw "evalKeyDiscriminantIntTyAndKind? fuel exhausted"
    | fuel' + 1 =>
      match monoEnv? with
      | some env => resolveDiscriminantIntTyAndKind? T bundle env selfPolyTy fuel'
      | none => do
        let u8It : IntType := { signed := .Unsigned, size := ⟨1⟩ }
        let isizeIt : IntType := { signed := .Signed, size := Target.ptrSize T }
        let nk ← evalNominalTyKeyWithEnv? T bundle kenv none selfPolyTy fuel'
        if nk == .never then return (u8It, .fixed)
        else match nk with
        | .adt dId _ _ =>
          match findAdt? bundle dId with
          | .ok adt =>
            match adt.kind with
            | .Enum vs =>
              let discIt := if vs.isEmpty then isizeIt else adt.enumDiscrTy.getD isizeIt
              let dsk : DiscSelfKind :=
                if adt.enumDiscrIsPtrSized || vs.isEmpty then
                  if discIt.signed == .Signed then .isize else .usize
                else .fixed
              return (discIt, dsk)
            | _ => return (u8It, .fixed)
          | .error _ => return (u8It, .fixed)
        | _ => return (u8It, .fixed)
  termination_by structural fuel

  private def evalFnDefKeyWithEnv? (T : Type) [Target T] (bundle : PolyBundle) (kenv : KeyEnv)
      (monoEnv? : Option MonoEnv) (callee : PolyCallee) (fuel : Nat) : Except String FnDefKey :=
    match fuel with
    | 0 => throw "evalFnDefKeyWithEnv? fuel exhausted"
    | fuel' + 1 => do
      match callee with
      | .Fun fref =>
        let tks ← fref.typeArgs.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · fuel')
        let cs ← fref.constArgs.mapM (evalKeyConstInt? T bundle kenv monoEnv? · fuel')
        return .fun fref.funId tks cs
      | .Trait trId methodId tArgs cArgs _ selfTy? =>
        let trDef ← getTraitRefDef? bundle trId
        let tidOpt : Option Nat := match trDef with
          | .TraitImpl _ tid .. | .Clause _ _ tid | .ParentClause _ _ tid ..
          | .SelfId tid | .BuiltinOrAuto tid .. | .ItemClause _ _ _ tid .. | .Dyn tid .. => some tid
          | .Unsupported _ => none
        let some tid := tidOpt | return .generic
        let selfKey? ← match selfTy? with
          | some sp => some <$> evalNominalTyKeyWithEnv? T bundle kenv monoEnv? sp fuel'
          | none =>
            match ← evalTraitArgWithSelfWithEnv? T bundle kenv monoEnv? trId fuel' with
            | some (.impl implId implTys _ _, _) =>
              match bundle.traitImpls.find? (·.id == implId) with
              | some timpl =>
                match timpl.implTypeArgs[0]? with
                | some sp =>
                  some <$> evalNominalTyKeyWithEnv? T bundle { tyKeys := implTys } none sp fuel'
                | none => pure none
              | none => pure none
            | some (.dyn _ _ _, sk?) => pure sk?
            | _ =>
              match trDef with
              | .BuiltinOrAuto _ _ _ _ (some sp) _ =>
                some <$> evalNominalTyKeyWithEnv? T bundle kenv monoEnv? sp fuel'
              | _ => pure none
        let tks ← tArgs.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · fuel')
        let cs ← cArgs.mapM (evalKeyConstInt? T bundle kenv monoEnv? · fuel')
        return .trait tid methodId selfKey? tks cs
      | .TraitConstInit _ _ | .StaticInitAddr _ => return .generic
  termination_by structural fuel

  private def evalDynTraitArgKeyWithEnv? (T : Type) [Target T] (bundle : PolyBundle) (kenv : KeyEnv)
      (monoEnv? : Option MonoEnv) (tys : List PolyTyId) (cs : List PolyConst) (fuel : Nat) :
      Except String (Option DynTraitArgKey) :=
    match fuel with
    | 0 => throw "evalDynTraitArgKeyWithEnv? fuel exhausted"
    | fuel' + 1 => do
      let tks ← tys.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · fuel')
      if tks.all NominalTyKey.isConcrete then
        match cs.mapM (fun c => (evalKeyConstInt? T bundle kenv monoEnv? c fuel').toOption) with
        | some cks => return some (tks, cks)
        | none => return none
      else return none
  termination_by structural fuel

  def evalNominalTyKeyWithEnv? (T : Type) [Target T] (bundle : PolyBundle) (kenv : KeyEnv)
      (monoEnv? : Option MonoEnv) (id : PolyTyId) (fuel : Nat) : Except String NominalTyKey :=
    match fuel with
    | 0 => throw s!"evalNominalTyKey? fuel exhausted on PolyTyId #{id}"
    | fuel' + 1 => do
      match ← getPolyTy? bundle id with
      | .Int it ps => return .int it ps
      | .Bool => return .bool
      | .Char => return .char
      | .RawByte => return .rawByte
      | .Str => return .str
      | .Never => return .never
      | .Ref mutbl pointee =>
        return .ref mutbl (← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? pointee fuel')
      | .RawPtr mutbl pointee =>
        return .rawPtr mutbl (← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? pointee fuel')
      | .Box pointee alloc? =>
        let pKey ← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? pointee fuel'
        let allocKey? ← match alloc? with
          | none => pure none
          | some a =>
            let ak ← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? a fuel'
            pure (normBoxAllocKey? bundle ak)
        return .box pKey allocKey?
      | .DynMetadata pointee =>
        return .dynMetadata (← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? pointee fuel')
      | .VTablePtr tid => return .vtablePtr tid
      | .FnDef none => return .fnDef .generic
      | .FnDef (some callee) =>
        return .fnDef (← evalFnDefKeyWithEnv? T bundle kenv monoEnv? callee fuel')
      | .FnPtr abi inputs output? boundRegions =>
        let inKeys ← inputs.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · fuel')
        let outKey? ← match output? with
          | none => pure none
          | some o => some <$> evalNominalTyKeyWithEnv? T bundle kenv monoEnv? o fuel'
        return .fnPtr abi inKeys outKey? boundRegions
      | .Array elem count =>
        let n ← evalKeyConstInt? T bundle kenv monoEnv? count fuel'
        let eKey ← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? elem fuel'
        return .array eKey n
      | .Slice elem =>
        return .slice (← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? elem fuel')
      | .Pattern base patOpt =>
        match patOpt with
        | some .PatternedPtrNonNull =>
          match bundle.polyTypes[base]? with
          | some (.RawPtr _ pt) =>
            return .nonNull (← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? pt fuel')
          | _ =>
            return .pattern (← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? base fuel') patOpt
        | _ =>
          return .pattern (← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? base fuel') patOpt
      | .PtrMetadata pointee =>
        let pKey ← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? pointee fuel'
        match evalKeyMetaKind? T bundle kenv monoEnv? pointee fuel' with
        | .ok mk => return ptrMetadataNominalKey bundle mk pKey
        | .error _ => return .ptrMetadata pKey
      | .DynTrait tid assocTypes isFreeze isUnpin assocTraitArgs rawUnpin rawUnsafeUnpin autoTraitIds =>
        let mut nomAssocs : List (Nat × Nat × List Nat × Option NominalTyKey) := []
        for (trTid, aid, sp, pty?) in assocTypes do
          let nk? ← match pty? with
            | some pty => some <$> evalNominalTyKeyWithEnv? T bundle kenv monoEnv? pty fuel'
            | none => pure none
          nomAssocs := nomAssocs ++ [(trTid, aid, sp, nk?)]
        let mut nomTraitArgs : List (Option DynTraitArgKey) := []
        for i in List.range assocTypes.length do
          match assocTraitArgs.getD i none with
          | none => nomTraitArgs := nomTraitArgs ++ [none]
          | some (ts, cs) =>
            let ak? ← evalDynTraitArgKeyWithEnv? T bundle kenv monoEnv? ts cs fuel'
            nomTraitArgs := nomTraitArgs ++ [ak?]
        let effRu := rawUnpin || isUnpin
        let effRuu := rawUnsafeUnpin || isUnpin
        return .dynTrait tid isFreeze isUnpin effRu effRuu autoTraitIds
          nomAssocs (normDynAssocArgKeys nomTraitArgs)
      | .TypeVar depth vid =>
        if depth != 0 then throw s!"unsupported non-zero DeBruijn depth {depth} for TypeVar"
        else match kenv.tyKeys[vid]? with
        | some nk => return nk
        | none => throw s!"missing TypeVar {vid} in env"
      | .Adt declId tArgs cArgs trArgs =>
        let adt ← findAdt? bundle declId
        let tKeys ← tArgs.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · fuel')
        let cs ← cArgs.mapM (evalKeyConstInt? T bundle kenv monoEnv? · fuel')
        match adt.kind with
        | .Alias inner =>
          let trVals ← trArgs.mapM (evalTraitArgWithSelfWithEnv? T bundle kenv monoEnv? · fuel')
          evalNominalTyKeyWithEnv? T bundle { tyKeys := tKeys, consts := cs, trKeys := trVals } none inner fuel'
        | _ => return .adt declId tKeys cs
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        match ← evalTraitArgWithSelfWithEnv? T bundle kenv monoEnv? trId fuel' with
        | some (.impl implId implTyKeys implConsts implTrKeys, _) =>
          let timpl ← findTraitImpl? bundle implId
          if timpl.isNegative then
            throw s!"cannot use negative TraitImpl `{timpl.name}` (#{implId}) as a positive trait witness"
          let some (_, assocPolyTy) := timpl.types.find? (fun p => p.1 == assocId)
            | throw s!"TraitImpl {timpl.name} missing associated type {assocId}"
          let exTys ← extraTys.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · fuel')
          let exCs ← extraConsts.mapM (evalKeyConstInt? T bundle kenv monoEnv? · fuel')
          let exTrs ← extraTrs.mapM (evalTraitArgWithSelfWithEnv? T bundle kenv monoEnv? · fuel')
          let implEnv : KeyEnv := {
            tyKeys := implTyKeys ++ exTys
            consts := implConsts ++ exCs
            trKeys := implTrKeys.map (·.map (·, none)) ++ exTrs
          }
          evalNominalTyKeyWithEnv? T bundle implEnv none assocPolyTy fuel'
        | some (.builtin bTid assocKeys, _) =>
          match assocKeys.find? (fun p => p.1 == assocId) with
          | some (_, nk) => return nk
          | none =>
            if assocId == 0 then
              match bundle.traitRefs[trId]? with
              | some (.BuiltinOrAuto _ _ _ _ (some selfPolyTy) _) =>
                if ((bundle.traits.find? (·.id == bTid)).bind (·.langItem)) == some "DiscriminantKind" then
                  let (discIt, dsk) ← evalKeyDiscriminantIntTyAndKind? T bundle kenv monoEnv? selfPolyTy fuel'
                  return .int discIt (dsk != .fixed)
                else
                  let pKey ← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? selfPolyTy fuel'
                  let mk ← evalKeyMetaKind? T bundle kenv monoEnv? selfPolyTy fuel'
                  return ptrMetadataNominalKey bundle mk pKey
              | _ => return .unknown
            else return .unknown
        | some (.dyn tid superPath nonSelfArgKey?, some (.dynTrait _ _ _ _ _ _ assocs assocTraitArgs)) =>
          match lookupDynAssocKey? assocs assocTraitArgs tid assocId superPath nonSelfArgKey? with
          | some nk => return nk
          | none => return .unknown
        | _ => return .unknown
      | .Unsupported msg => return .unsupported msg
  termination_by structural fuel

  private def evalTraitArgWithSelfWithEnv? (T : Type) [Target T] (bundle : PolyBundle) (kenv : KeyEnv)
      (monoEnv? : Option MonoEnv) (id : TraitRefId) (fuel : Nat) :
      Except String (Option (TraitArgKey × Option NominalTyKey)) :=
    match fuel with
    | 0 => throw s!"evalTraitArgKey? fuel exhausted on TraitRefId #{id}"
    | fuel' + 1 => do
      match ← getTraitRefDef? bundle id with
      | .TraitImpl implId traitId tArgs cArgs trArgs =>
        let timpl ← findTraitImpl? bundle implId
        if timpl.isNegative then
          throw s!"cannot use negative TraitImpl `{timpl.name}` (#{implId}) as a positive trait witness"
        if bundle.isIgnoredClauseTrait traitId then return none
        let tyKeys ← tArgs.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · fuel')
        let consts ← cArgs.mapM (evalKeyConstInt? T bundle kenv monoEnv? · fuel')
        let trKeys ← trArgs.mapM (evalTraitArgKeyWithEnv? T bundle kenv monoEnv? · fuel')
        return some (.impl implId tyKeys consts (normTraitArgKeys trKeys), none)
      | .Clause depth cid traitId =>
        if depth != 0 then throw s!"unsupported non-zero DeBruijn depth {depth} for TraitClause"
        else if bundle.isIgnoredClauseTrait traitId then return none
        else match kenv.trKeys[cid]? with
        | some v => return v
        | none => throw s!"missing TraitClause {cid} in env"
      | .BuiltinOrAuto tid isNoop _ assocTypes pointeeSelfTy? _ =>
        if isNoop || bundle.isIgnoredClauseTrait tid then return none
        let mut assocKeys : List (Nat × NominalTyKey) := []
        for (aid, pty) in assocTypes do
          let nk ← evalNominalTyKeyWithEnv? T bundle kenv monoEnv? pty fuel'
          assocKeys := assocKeys ++ [(aid, nk)]
        if let some selfPolyTy := pointeeSelfTy? then
          if !(assocKeys.any (·.1 == 0)) then
            if ((bundle.traits.find? (·.id == tid)).bind (·.langItem)) == some "DiscriminantKind" then
              if let .ok (discIt, dsk) := evalKeyDiscriminantIntTyAndKind? T bundle kenv monoEnv? selfPolyTy fuel' then
                if Target.validSize T discIt.size then
                  assocKeys := (0, .int discIt (dsk != .fixed)) :: assocKeys
            else
              if let .ok mk := evalKeyMetaKind? T bundle kenv monoEnv? selfPolyTy fuel' then
                if let .ok pKey := evalNominalTyKeyWithEnv? T bundle kenv monoEnv? selfPolyTy fuel' then
                  assocKeys := (0, ptrMetadataNominalKey bundle mk pKey) :: assocKeys
        return some (.builtin tid assocKeys, none)
      | .SelfId tid =>
        if bundle.isIgnoredClauseTrait tid then return none
        let matchSelf : Option (TraitArgKey × Option NominalTyKey) → Option (TraitArgKey × Option NominalTyKey)
          | some p@(.dyn dynTid .., _) => if dynTid == tid then some p else none
          | some p@(.impl implId .., _) =>
            match findTraitImpl? bundle implId with
            | .ok timpl => if timpl.traitId == tid then some p else none
            | .error _ => none
          | some p@(.builtin bTid _, _) => if bTid == tid then some p else none
          | none => none
        match kenv.selfTrKey? with
        | some selfTr =>
          match matchSelf selfTr with
          | some p => return some p
          | none => return some (.builtin tid [], none)
        | none =>
          match kenv.trKeys.findSome? matchSelf with
          | some p => return some p
          | none => return some (.builtin tid [], none)
      | .Dyn tid tArgs cArgs =>
        if bundle.isIgnoredClauseTrait tid then return none
        let nonSelfArgKey? ← evalDynTraitArgKeyWithEnv? T bundle kenv monoEnv? (tArgs.drop 1) cArgs fuel'
        let selfKey? ← match tArgs[0]? with
          | some sp => some <$> evalNominalTyKeyWithEnv? T bundle kenv monoEnv? sp fuel'
          | none => pure none
        return some (.dyn tid [] nonSelfArgKey?, selfKey?)
      | .ItemClause baseId assocId cid tid extraTys extraConsts extraTrs traitTypeArgs traitConstArgs =>
        if bundle.isIgnoredClauseTrait tid then return none
        let base? ← evalTraitArgWithSelfWithEnv? T bundle kenv monoEnv? baseId fuel'
        match base? with
        | some (.impl implId implTyKeys implConsts implTrKeys, _) =>
          let timpl ← findTraitImpl? bundle implId
          let exTys ← extraTys.mapM (evalNominalTyKeyWithEnv? T bundle kenv monoEnv? · fuel')
          let exCs ← extraConsts.mapM (evalKeyConstInt? T bundle kenv monoEnv? · fuel')
          let exTrs ← extraTrs.mapM (evalTraitArgWithSelfWithEnv? T bundle kenv monoEnv? · fuel')
          match timpl.typeClauses.find? (fun p => p.1 == assocId) with
          | some (_, clauses) =>
            match clauses[cid]? with
            | some clauseId =>
              evalTraitArgWithSelfWithEnv? T bundle
                { tyKeys := implTyKeys ++ exTys
                  consts := implConsts ++ exCs
                  trKeys := implTrKeys.map (·.map (·, none)) ++ exTrs }
                none clauseId fuel'
            | none => throw s!"TraitImpl {timpl.name} assoc #{assocId} missing type_clause {cid}"
          | none => throw s!"TraitImpl {timpl.name} missing type_clauses for assoc #{assocId}"
        | some (.builtin _ _, _) => return some (.builtin tid [], none)
        | some (.dyn baseTid superPath baseNonSelfArgKey?, selfKey?) =>
          let nonSelfArgKey? ← evalDynTraitArgKeyWithEnv? T bundle kenv monoEnv? (traitTypeArgs.drop 1) traitConstArgs fuel'
          let itemSelfKey? ← match traitTypeArgs[0]? with
            | some sp => some <$> evalNominalTyKeyWithEnv? T bundle kenv monoEnv? sp fuel'
            | none =>
              match selfKey? with
              | some (.dynTrait _ _ _ _ _ _ assocs assocTraitArgs) =>
                pure (lookupDynAssocKey? assocs assocTraitArgs baseTid assocId superPath baseNonSelfArgKey?)
              | _ => pure none
          match itemSelfKey? with
          | some sk@(.dynTrait ..) => return some (.dyn tid [] nonSelfArgKey?, some sk)
          | _ => return none
        | none => return none
      | .ParentClause baseId cid tid pTypeArgs pConstArgs =>
        if bundle.isIgnoredClauseTrait tid then return none
        let base? ← evalTraitArgWithSelfWithEnv? T bundle kenv monoEnv? baseId fuel'
        match base? with
        | some (.impl implId implTyKeys implConsts implTrKeys, _) =>
          let timpl ← findTraitImpl? bundle implId
          match timpl.impliedTraitRefs[cid]? with
          | some parentId =>
            evalTraitArgWithSelfWithEnv? T bundle
              { tyKeys := implTyKeys
                consts := implConsts
                trKeys := implTrKeys.map (·.map (·, none)) }
              none parentId fuel'
          | none => throw s!"TraitImpl {timpl.name} missing implied_trait_ref {cid}"
        | some (.builtin _ _, _) =>
          let fromParents? ← match ← getTraitRefDef? bundle baseId with
            | .BuiltinOrAuto _ _ parents _ _ _ => pure parents[cid]?
            | _ => pure none
          match fromParents? with
          | some parentId => evalTraitArgWithSelfWithEnv? T bundle kenv monoEnv? parentId fuel'
          | none =>
            match monoEnv? with
            | some env =>
              let r ← resolveTraitRef? T bundle env id fuel'
              return traitArgWithSelfOfResolved bundle r
            | none => return some (.builtin tid [], none)
        | some (.dyn baseTid superPath _, selfKey?) =>
          let nonSelfArgKey? ← evalDynTraitArgKeyWithEnv? T bundle kenv monoEnv? (pTypeArgs.drop 1) pConstArgs fuel'
          let isSelfSuperClause : Bool :=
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
          if isSelfSuperClause == true then
            return some (.dyn tid (superPath ++ [cid]) nonSelfArgKey?, selfKey?)
          else
            let nextSelfKey? ← match pTypeArgs[0]? with
              | some sp => some <$> evalNominalTyKeyWithEnv? T bundle kenv monoEnv? sp fuel'
              | none => pure selfKey?
            match nextSelfKey? with
            | some sk@(.dynTrait ..) => return some (.dyn tid [] nonSelfArgKey?, some sk)
            | _ => return none
        | none => return none
      | .Unsupported msg => throw s!"unsupported TraitRef: {msg}"
  termination_by structural fuel

  private def evalTraitArgKeyWithEnv? (T : Type) [Target T] (bundle : PolyBundle) (kenv : KeyEnv)
      (monoEnv? : Option MonoEnv) (id : TraitRefId) (fuel : Nat) : Except String (Option TraitArgKey) :=
    match fuel with
    | 0 => throw s!"evalTraitArgKey? fuel exhausted on TraitRefId #{id}"
    | fuel' + 1 =>
      (·.map Prod.fst) <$> evalTraitArgWithSelfWithEnv? T bundle kenv monoEnv? id fuel'
  termination_by structural fuel

  /-- Compute the canonical `NominalTyKey` of a `PolyTyId` under `MonoEnv` (`Phase 2`),
      never touching `LayoutOracle` for ADT arguments or breaking pointer cycles. -/
  def evalNominalTyKey? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (id : PolyTyId) (fuel : Nat := 64) : Except String NominalTyKey :=
    match fuel with
    | 0 => throw s!"evalNominalTyKey? fuel exhausted on PolyTyId #{id}"
    | fuel' + 1 => evalNominalTyKeyWithEnv? T bundle (KeyEnv.ofMonoEnv bundle env) (some env) id fuel'
  termination_by structural fuel

  /-- Compute the canonical `Option TraitArgKey` of a `TraitRefId` under `MonoEnv`, normalizing
      all `bundle.isIgnoredClauseTrait` clauses to `none`. -/
  def evalTraitArgKey? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (id : TraitRefId) (fuel : Nat := 64) : Except String (Option TraitArgKey) :=
    match fuel with
    | 0 => throw s!"evalTraitArgKey? fuel exhausted on TraitRefId #{id}"
    | fuel' + 1 => evalTraitArgKeyWithEnv? T bundle (KeyEnv.ofMonoEnv bundle env) (some env) id fuel'
  termination_by structural fuel

  def evalDynTraitArgKey? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (tys : List PolyTyId) (cs : List PolyConst) (fuel : Nat := 64) : Except String (Option DynTraitArgKey) :=
    match fuel with
    | 0 => throw "evalDynTraitArgKey? fuel exhausted"
    | fuel' + 1 => evalDynTraitArgKeyWithEnv? T bundle (KeyEnv.ofMonoEnv bundle env) (some env) tys cs fuel'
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
          let implEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
          let mut gTys : List ResolvedTy := []
          for t in gref.typeArgs do
            gTys := gTys ++ [← resolvePoly? T bundle implEnv t true fuel']
          let mut gConsts : List Int := []
          for c in gref.constArgs do
            gConsts := gConsts ++ [← resolveConstInt? T bundle implEnv c fuel']
          let mut gTrs : List ResolvedTraitRef := []
          for tr in gref.traitRefs do
            gTrs := gTrs ++ [← resolveTraitRef? T bundle implEnv tr fuel']
          let gEnv : MonoEnv := { tyArgs := gTys, constArgs := gConsts, traitArgs := gTrs }
          match g.bytes with
          | some bytes =>
            if !g.relocations.isEmpty then
              throw s!"TraitConst global `{g.name}` (#{g.id}) has pointer relocations"
            if g.isTypeErasedRawMem then
              checkRustcLayoutsCompat? T bundle s!"CTFE-evaluated trait const `{g.name}` (#{g.id})"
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
                  if vs.isEmpty then isizeIt
                  else if !rSelf.isPointeeOnly then
                    match rSelf.ty with
                    | .Enum _ dt _ _ _ => dt
                    | _ => adt.enumDiscrTy.getD isizeIt
                  else
                    adt.enumDiscrTy.getD isizeIt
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

  /-- Reconstruct a concrete `ResolvedTy` from a `NominalTyKey` (`Phase 2`), used by
      `HasRepr.buildEntryEnv?`, `.TraitType` on `.Dyn`, and `unifyImplPolyPattern?`. -/
  def resolveNominalTyKey? (T : Type) [Target T] (bundle : PolyBundle)
      (nk : NominalTyKey) (fuel : Nat := 64) (allowPointeeOnly : Bool := false) :
      Option ResolvedTy :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match nk with
      | .int it _ =>
        if Target.validSize T it.size then
          (scalarResolved? T (.Int it)).toOption.map fun r => { r with nominalKey := nk }
        else none
      | .bool =>
        (scalarResolved? T .Bool).toOption.map fun r => { r with nominalKey := .bool }
      | .char =>
        (scalarResolved? T IntType.charType).toOption.map fun r => { r with nominalKey := .char }
      | .rawByte =>
        (scalarResolved? T rawByteTy).toOption.map fun r => { r with nominalKey := .rawByte }
      | .never =>
        (scalarResolved? T neverTy (inhabited := false)).toOption.map fun r => { r with nominalKey := .never }
      | .str => do
        let ty := Ty.Slice (.Int u8IntTy)
        let layout ← ty.layout? T
        return {
          ty
          pointee := { layout, inhabited := true, unsafe_cells := .Slice [], freeze := true, unpin := true }
          nominalKey := .str
        }
      | .ref mutbl pKey => do
        let rPt ← resolveNominalTyKey? T bundle pKey fuel' true
        let r ← (scalarResolved? T (.Ptr (.Ref mutbl rPt.pointee)) (inhabited := rPt.pointee.inhabited)).toOption
        return { r with nominalKey := .ref mutbl rPt.nominalKey }
      | .rawPtr mutbl pKey => do
        let mk ← (resolveNominalTyKey? T bundle pKey fuel' true).map (·.pointee.layout.metaKind) <|>
          metaKindOfNominalKey? T bundle pKey fuel'
        let r ← (scalarResolved? T (.Ptr (.Raw mk))).toOption
        return { r with nominalKey := .rawPtr mutbl pKey }
      | .box pKey allocKey? => do
        if allocKey?.isSome then none
        else
          let rPt ← resolveNominalTyKey? T bundle pKey fuel' true
          let r ← (scalarResolved? T (.Ptr (.Box rPt.pointee)) (inhabited := rPt.pointee.inhabited)).toOption
          return { r with nominalKey := .box rPt.nominalKey none }
      | .nonNull pKey => do
        let mk ← (resolveNominalTyKey? T bundle pKey fuel' true).map (·.pointee.layout.metaKind) <|>
          metaKindOfNominalKey? T bundle pKey fuel'
        let r ← (scalarResolved? T (.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull)).toOption
        return { r with nominalKey := .nonNull pKey }
      | .dynMetadata pKey =>
        (scalarResolved? T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)).toOption.map
          fun r => { r with nominalKey := .dynMetadata pKey }
      | .vtablePtr tid =>
        (scalarResolved? T (.Ptr (.VTablePtr ⟨mkName tid⟩))).toOption.map
          fun r => { r with nominalKey := .vtablePtr tid }
      | .fnDef k =>
        (scalarResolved? T unitTy).toOption.map fun r => { r with nominalKey := .fnDef k }
      | .fnPtr abi ins out? br =>
        (scalarResolved? T (.Ptr .FnPtr)).toOption.map fun r => { r with nominalKey := .fnPtr abi ins out? br }
      | .ptrMetadata pKey => do
        let mk ← (resolveNominalTyKey? T bundle pKey fuel' true).map (·.pointee.layout.metaKind) <|>
          metaKindOfNominalKey? T bundle pKey fuel'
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
          let rElem ← resolveNominalTyKey? T bundle elemKey fuel' (allowPointeeOnly || mCount == 0)
          let isPo := rElem.isPointeeOnly && mCount != 0
          if isPo && !allowPointeeOnly then none
          else
            let ty := Ty.Array rElem.ty mCount
            let layout ← ty.layout? T
            let .Sized arrSz _ := layout | none
            if !Target.validSize T arrSz then none
            else
              let .Sized esz _ := rElem.pointee.layout | none
              let .Sized ecells := rElem.pointee.unsafe_cells | none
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
                isCycleStub := false
                nominalKey := .array rElem.nominalKey mCount
                rawUnpin? := rElem.rawUnpin?
                rawUnsafeUnpin? := rElem.rawUnsafeUnpin?
              }
      | .slice elemKey => do
        let rElem ← resolveNominalTyKey? T bundle elemKey fuel' allowPointeeOnly
        if rElem.isPointeeOnly && !allowPointeeOnly then none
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
            isPointeeOnly := rElem.isPointeeOnly
            nominalKey := .slice rElem.nominalKey
            rawUnpin? := rElem.rawUnpin?
            rawUnsafeUnpin? := rElem.rawUnsafeUnpin?
          }
      | .pattern baseKey patOpt => do
        let rBase ← resolveNominalTyKey? T bundle baseKey fuel' allowPointeeOnly
        match patOpt with
        | none => return { rBase with nominalKey := .pattern rBase.nominalKey none }
        | some pat =>
          if rBase.isPointeeOnly then none
          else
            let pty := applyPrimPattern rBase.ty pat
            if !isWellFormedPatternedPrim T pty then none
            else
              let inh := match pty with
                | .PatternedPrim innerBase mergedPat =>
                  rBase.pointee.inhabited && patternedPrimStepInhabited innerBase mergedPat
                | _ => rBase.pointee.inhabited
              return { rBase with
                ty := pty
                pointee := { rBase.pointee with inhabited := inh }
                nominalKey := .pattern rBase.nominalKey (some pat) }
      | .dynTrait tid isFreeze isUnpin rawUnpin rawUnsafeUnpin _ assocs assocTraitArgs =>
        let tn : TraitName := ⟨mkName tid⟩
        let effRu := rawUnpin || isUnpin
        let effRuu := rawUnsafeUnpin || isUnpin
        let dynAssocDestructs := assocs.map fun (trTid, aid, sp, nk?) =>
          (trTid, aid, sp, match nk? with | some k => resolveNominalKeyAssocDestruct bundle k | none => .unknown)
        some {
          ty := .TraitObject tn
          pointee := {
            layout := .TraitObject tn
            inhabited := true
            unsafe_cells := .TraitObject
            freeze := isFreeze
            unpin := isUnpin
          }
          dynAssocs := assocs
          dynAssocDestructs
          dynAssocTraitArgs := normDynAssocArgKeys assocTraitArgs
          nominalKey := nk
          rawUnpin? := normRawMarker? isUnpin (some effRu)
          rawUnsafeUnpin? := normRawMarker? isUnpin (some effRuu)
        }
      | .adt declId subNoms subConsts => do
        let _ ← (findAdt? bundle declId).toOption
        let matching := bundle.oracle.entries.filter fun e =>
          !e.isCycleStub && !e.isCycleScratch &&
          e.declId == declId &&
          e.typeArgKeys == subNoms &&
          e.constArgs == subConsts
        match matching with
        | [] => none
        | entry :: rest =>
          if entry.pointeeOnly && !allowPointeeOnly then none
          else
            let some pi := entry.pointeeInfo | none
            let agrees := rest.all fun o =>
              o.monoTy == entry.monoTy && o.pointeeInfo == entry.pointeeInfo &&
              o.pointeeOnly == entry.pointeeOnly &&
              o.rawUnpin?.getD pi.unpin == entry.rawUnpin?.getD pi.unpin &&
              o.rawUnsafeUnpin?.getD pi.unpin == entry.rawUnsafeUnpin?.getD pi.unpin
            if !agrees then none
            else
              return {
                ty := entry.monoTy
                pointee := pi
                isPointeeOnly := entry.pointeeOnly
                isCycleStub := false
                nominalKey := .adt declId subNoms subConsts
                rawUnpin? := normRawMarker? pi.unpin entry.rawUnpin?
                rawUnsafeUnpin? := normRawMarker? pi.unpin entry.rawUnsafeUnpin?
              }
      | .float _ | .unsupported _ | .unknown => none
  termination_by structural fuel

  private def isGuaranteedNpoOptionEntry (T : Type) [Target T] (bundle : PolyBundle)
      (adt : PolyAdtDecl) (ee : OracleEntry) : Bool :=
    if adt.name != "core::option::Option" || adt.repr.transparent ||
        adt.repr.reprAlgo != .Rust || adt.repr.alignModif.isSome ||
        adt.repr.explicitDiscrType.isSome then
      false
    else
      match adt.kind, ee.typeArgKeys with
      | .Enum [(_, 0, []), (_, 1, [_])], [payloadKey] =>
        match resolveNominalTyKey? T bundle payloadKey 32 true with
        | none => false
        | some rPayload =>
          let payloadTy := rPayload.ty
          let isNonNullPtr : Bool := match payloadTy with
            | .Ptr (.Ref _ pi) | .Ptr (.Box pi) => pi.inhabited
            | .Ptr .FnPtr | .Ptr (.VTablePtr _) => true
            | .PatternedPrim (.Ptr (.Raw _)) .PatternedPtrNonNull => true
            | _ => false
          if !isNonNullPtr then false
          else
            match payloadTy.layout? T, ee.pointeeInfo, ee.monoTy with
            | some (.Sized pSz pAl), some ePi,
              .Enum vmap _ (.Branch off bTy (.Known 1) cMap) eSz eAl =>
              ePi.layout == .Sized pSz pAl &&
              eSz == pSz && eAl == pAl && off == Size.ZERO &&
              bTy.size == Target.PTR_SIZE T &&
              cMap.entries == [((0, 1), .Known 0)] &&
              (match vmap.get 0, vmap.get 1 with
               | some v0, some v1 =>
                 v0.ty == .Tuple [] { «end» := pSz, align := pAl, packed_align := none } none &&
                 v0.tagger.entries == [(Size.ZERO, (bTy, 0))] &&
                 v1.tagger.entries.isEmpty &&
                 (match v1.ty with
                  | .Tuple [(fOff, fTy)] head none =>
                    let ptrMatch : Bool := match fTy, payloadTy with
                      | .Ptr (.Ref m1 pi1), .Ptr (.Ref m2 pi2) =>
                        m1 == m2 && pi1.layout.metaKind == pi2.layout.metaKind && pi1.inhabited == pi2.inhabited
                      | .Ptr (.Box pi1), .Ptr (.Box pi2) =>
                        pi1.layout.metaKind == pi2.layout.metaKind && pi1.inhabited == pi2.inhabited
                      | a, b => a == b
                    fOff == Size.ZERO &&
                    head == { «end» := pSz, align := pAl, packed_align := none } &&
                    ptrMatch
                  | _ => false)
               | _, _ => false)
            | _, _, _ => false
      | _, _ => false

  private def isNonDetAdtEntry (T : Type) [Target T] (bundle : PolyBundle) (ee : OracleEntry) : Bool :=
    match bundle.adts.find? (·.id == ee.declId) with
    | none => false
    | some adt =>
      let isBuiltInFixed :=
        adt.isBox || adt.isPhantomData || adt.isPhantomPinned ||
        adt.isGlobalAlloc || adt.isUnsafeCell || adt.isUnsafePinned ||
        (adt.isTuple && adt.numTypeVars == 0) ||
        isGuaranteedNpoOptionEntry T bundle adt ee
      let isZeroSizedConcrete :=
        !ee.pointeeOnly &&
        (ee.pointeeInfo.map (fun pi => pi.layout == .Sized Size.ZERO Align.ONE)).getD false
      let isDetTransparent :=
        adt.repr.transparent &&
        match adt.kind with
        | .Union _ => true
        | .Struct fs => fs.length <= 1 || isZeroSizedConcrete
        | .Enum [(_, _, fs)] => fs.length <= 1 || isZeroSizedConcrete
        | _ => false
      if isBuiltInFixed || isDetTransparent then false
      else if ee.pointeeOnly then true
      else
        match adt.kind with
        | .Opaque => true
        | _ => adt.repr.reprAlgo == .Rust || adt.repr.reprAlgo == .Simd

  /-- Verify Mode 2 (`--drop-rustc-layouts` / `--alt-repr-rust`) oracle compatibility against
      `bundle.rustcOracleEntries` for CTFE `RawMemory` globals using the 4-field canonical key. -/
  def checkRustcLayoutsCompat? (T : Type) [Target T] (bundle : PolyBundle) (desc : String) :
      Except String Unit := do
    for ee in bundle.oracle.entries do
      if !ee.isCycleStub && !ee.isCycleScratch then
        let isNonDetLayout := isNonDetAdtEntry T bundle ee
        let cands := bundle.rustcOracleEntries.filter fun re =>
          re.matchesKey ee.declId ee.typeArgKeys ee.constArgs ee.traitArgKeys
        if !cands.isEmpty then
          for re in cands do
            if re.pointeeInfo != ee.pointeeInfo then
              throw s!"{desc} is incompatible with changed pointee info of `{ee.name}` (#{ee.declId})"
            if re.pointeeOnly && ee.pointeeOnly && isNonDetLayout &&
                re.pointeeFieldOffsets? != ee.pointeeFieldOffsets? then
              throw s!"{desc} is incompatible with changed field offsets of `{ee.name}` (#{ee.declId})"
            if !re.pointeeOnly && !ee.pointeeOnly && !sameByteLayout re.monoTy ee.monoTy then
              throw s!"{desc} is incompatible with changed layout of `{ee.name}` (#{ee.declId})"
          if !ee.pointeeOnly && cands.all (·.pointeeOnly) && isNonDetLayout then
            throw s!"{desc} cannot verify concrete layout of `{ee.name}` (#{ee.declId}) from pointee-only rustc layout"
        else if isNonDetLayout then
          throw s!"{desc} cannot verify non-deterministic layout of `{ee.name}` (#{ee.declId}) without rustc layout"

  /-- Structurally match a `PolyTraitImpl`'s `implTypeArgs` pattern `patId` against a concrete
      `ResolvedTy` `rArg`, binding `TypeVar 0 vid` and `PolyConst.Var 0 cid` (`C2-1`). -/
  def unifyImplPolyPattern? (T : Type) [Target T] (bundle : PolyBundle)
      (patId : PolyTyId) (rArg : ResolvedTy)
      (tyBinds : Array (Option ResolvedTy)) (constBinds : Array (Option Int))
      (fuel : Nat) (argHint? : Option (PolyTyId × MonoEnv) := none) :
      Option (Array (Option ResolvedTy) × Array (Option Int)) :=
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
        | .Int it ps =>
          if rArg.nominalKey == .int it ps && rArg.ty == .Int it then some (tyBinds, constBinds) else none
        | .Bool =>
          if rArg.nominalKey == .bool && rArg.ty == .Bool then some (tyBinds, constBinds) else none
        | .Char =>
          if rArg.nominalKey == .char && rArg.ty == IntType.charType then some (tyBinds, constBinds) else none
        | .RawByte =>
          if rArg.nominalKey == .rawByte && rArg.ty == rawByteTy then some (tyBinds, constBinds) else none
        | .Str =>
          if rArg.nominalKey == .str then some (tyBinds, constBinds) else none
        | .Never =>
          if rArg.nominalKey == .never then some (tyBinds, constBinds) else none
        | .Ref mutbl ptPat =>
          match rArg.nominalKey with
          | .ref m2 ptNom =>
            if mutbl != m2 then none
            else
              let hintRes? : Option (ResolvedTy × Option (PolyTyId × MonoEnv)) :=
                match argHint? with
                | some (hPid, hEnv) =>
                  match bundle.polyTypes[unwrapPolyAlias0 bundle hPid]? with
                  | some (.Ref hm hPt) =>
                    if hm == mutbl then
                      (resolvePoly? T bundle hEnv hPt true fuel').toOption.map (·, some (hPt, hEnv))
                    else none
                  | _ => none
                | none => none
              let rPtPair? := hintRes? <|>
                (resolveNominalTyKey? T bundle ptNom fuel' true).map (·, none)
              match rPtPair? with
              | some (rPt, subHint?) =>
                unifyImplPolyPattern? T bundle ptPat rPt tyBinds constBinds fuel' subHint?
              | none => none
          | _ => none
        | .RawPtr mutbl ptPat =>
          match rArg.nominalKey with
          | .rawPtr m2 ptNom =>
            if mutbl != m2 then none
            else
              let hintRes? : Option (ResolvedTy × Option (PolyTyId × MonoEnv)) :=
                match argHint? with
                | some (hPid, hEnv) =>
                  match bundle.polyTypes[unwrapPolyAlias0 bundle hPid]? with
                  | some (.RawPtr hm hPt) =>
                    if hm == mutbl then
                      (resolvePoly? T bundle hEnv hPt true fuel').toOption.map (·, some (hPt, hEnv))
                    else none
                  | _ => none
                | none => none
              let fallback? : Option ResolvedTy :=
                (metaKindOfNominalKey? T bundle ptNom fuel').map fun mk =>
                  let pi := cutoffStubPointeeInfo mk true
                  { ty := opaqueWitnessTy pi, pointee := pi, isPointeeOnly := true, nominalKey := ptNom }
              let rPtPair? := hintRes? <|>
                ((resolveNominalTyKey? T bundle ptNom fuel' true <|> fallback?).map (·, none))
              match rPtPair? with
              | some (rPt, subHint?) =>
                unifyImplPolyPattern? T bundle ptPat rPt tyBinds constBinds fuel' subHint?
              | none => none
          | _ => none
        | .Array elemPat countPat =>
          match rArg.nominalKey with
          | .array elemNom len =>
            let allowElemPo := rArg.isPointeeOnly || len == 0
            let hintRes? : Option (ResolvedTy × Option (PolyTyId × MonoEnv)) :=
              match argHint? with
              | some (hPid, hEnv) =>
                match bundle.polyTypes[unwrapPolyAlias0 bundle hPid]? with
                | some (.Array hElem _) =>
                  (resolvePoly? T bundle hEnv hElem allowElemPo fuel').toOption.map (·, some (hElem, hEnv))
                | _ => none
              | none => none
            let rElemPair? := hintRes? <|>
              (resolveNominalTyKey? T bundle elemNom fuel' allowElemPo).map (·, none)
            match bindConst constBinds countPat len, rElemPair? with
            | some cb', some (rElem, subHint?) =>
              unifyImplPolyPattern? T bundle elemPat rElem tyBinds cb' fuel' subHint?
            | _, _ => none
          | _ => none
        | .Slice elemPat =>
          match rArg.nominalKey with
          | .slice elemNom =>
            let hintRes? : Option (ResolvedTy × Option (PolyTyId × MonoEnv)) :=
              match argHint? with
              | some (hPid, hEnv) =>
                match bundle.polyTypes[unwrapPolyAlias0 bundle hPid]? with
                | some (.Slice hElem) =>
                  (resolvePoly? T bundle hEnv hElem rArg.isPointeeOnly fuel').toOption.map (·, some (hElem, hEnv))
                | _ => none
              | none => none
            let rElemPair? := hintRes? <|>
              (resolveNominalTyKey? T bundle elemNom fuel' rArg.isPointeeOnly).map (·, none)
            match rElemPair? with
            | some (rElem, subHint?) =>
              unifyImplPolyPattern? T bundle elemPat rElem tyBinds constBinds fuel' subHint?
            | none => none
          | _ => none
        | .Pattern basePat patOpt =>
          match rArg.nominalKey with
          | .nonNull ptNom =>
            if patOpt != some .PatternedPtrNonNull then none
            else
              match getPolyTy? bundle basePat with
              | .ok (.RawPtr _ ptPat) =>
                let hintRes? : Option (ResolvedTy × Option (PolyTyId × MonoEnv)) :=
                  match argHint? with
                  | some (hPid, hEnv) =>
                    match bundle.polyTypes[unwrapPolyAlias0 bundle hPid]? with
                    | some (.Pattern hRaw (some .PatternedPtrNonNull)) =>
                      match bundle.polyTypes[unwrapPolyAlias0 bundle hRaw]? with
                      | some (.RawPtr _ hPt) =>
                        (resolvePoly? T bundle hEnv hPt true fuel').toOption.map (·, some (hPt, hEnv))
                      | _ => none
                    | _ => none
                  | none => none
                let rPtPair? := hintRes? <|>
                  (resolveNominalTyKey? T bundle ptNom fuel' true).map (·, none)
                match rPtPair? with
                | some (rPt, subHint?) =>
                  unifyImplPolyPattern? T bundle ptPat rPt tyBinds constBinds fuel' subHint?
                | none => none
              | _ => none
          | .pattern baseNom patOpt2 =>
            if patOpt != patOpt2 then none
            else
              let hintRes? : Option (ResolvedTy × Option (PolyTyId × MonoEnv)) :=
                match argHint? with
                | some (hPid, hEnv) =>
                  match bundle.polyTypes[unwrapPolyAlias0 bundle hPid]? with
                  | some (.Pattern hBase hPat) =>
                    if hPat == patOpt then
                      (resolvePoly? T bundle hEnv hBase rArg.isPointeeOnly fuel').toOption.map (·, some (hBase, hEnv))
                    else none
                  | _ => none
                | none => none
              let rBasePair? := hintRes? <|>
                (resolveNominalTyKey? T bundle baseNom fuel' rArg.isPointeeOnly).map (·, none)
              match rBasePair? with
              | some (rBase, subHint?) =>
                unifyImplPolyPattern? T bundle basePat rBase tyBinds constBinds fuel' subHint?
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
              let hintSubTys? : Option (List PolyTyId × MonoEnv) :=
                match argHint? with
                | some (hPid, hEnv) =>
                  match bundle.polyTypes[unwrapPolyAlias0 bundle hPid]? with
                  | some (.Adt hDecl hTys _ _) =>
                    if hDecl == declId && hTys.length == subNoms.length then
                      some (hTys, hEnv)
                    else none
                  | _ => none
                | none => none
              let mut tb := tyBinds
              for ((tPat, sNom), i) in (patTys.zip subNoms).zipIdx do
                let subHint? : Option (PolyTyId × MonoEnv) :=
                  hintSubTys?.bind fun (hTys, hEnv) => hTys[i]?.map (·, hEnv)
                let fallback? : Option ResolvedTy :=
                  (metaKindOfNominalKey? T bundle sNom fuel').map fun mk =>
                    let pi := cutoffStubPointeeInfo mk true
                    { ty := opaqueWitnessTy pi, pointee := pi, isPointeeOnly := true, nominalKey := sNom }
                let rSub ←
                  resolveNominalTyKey? T bundle sNom fuel' true <|>
                  (subHint?.bind fun (ht, he) => (resolvePoly? T bundle he ht true fuel').toOption) <|>
                  fallback?
                let (tb', cb') ← unifyImplPolyPattern? T bundle tPat rSub tb cb fuel' subHint?
                tb := tb'; cb := cb'
              return (tb, cb)
          | _ => none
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
      (isDirectBaseSelf : Bool := true)
      (targetHints : List (Option (PolyTyId × MonoEnv)) := []) : Option ResolvedTraitRef :=
    match fuel with
    | 0 => none
    | fuel' + 1 => Id.run do
      if rTargetTys.isEmpty then return none
      let baseLang? := (bundle.traits.find? (·.id == baseTid)).bind (·.langItem)
      let wantLang? := (bundle.traits.find? (·.id == tid)).bind (·.langItem)
      let markerGuardOk : Bool :=
        match wantLang? with
        | some "Sized" => rTargetTys.all (·.pointee.layout.isSized)
        | some "Freeze" => isDirectBaseSelf || rTargetTys.all (·.pointee.freeze)
        | some "Unpin" => isDirectBaseSelf || rTargetTys.all (·.isRawUnpin)
        | some "UnsafeUnpin" => isDirectBaseSelf || rTargetTys.all (·.isRawUnsafeUnpin)
        | _ => true
      -- 1. Builtin / auto marker traits without `TraitImpl` witnesses on concrete types.
      if markerGuardOk &&
          ((bundle.isIgnoredClauseTrait tid && !isDestructTraitDecl bundle tid && !isCopyTraitDecl bundle tid) ||
           wantLang? == some "StructuralPeq") then
        return some (.Builtin tid [] false)
      -- 2. `core::marker::Destruct` witness synthesis.
      if isDestructTraitDecl bundle tid then
        if let [rSelf] := rTargetTys then
          let isPrimScalarOrPtr : Bool :=
            (match rSelf.nominalKey with
              | .int _ _ | .bool | .char | .rawByte | .never | .str
              | .ref _ _ | .rawPtr _ _ | .nonNull _ | .dynMetadata _
              | .vtablePtr _ | .fnDef _ | .fnPtr _ _ _ _ | .ptrMetadata _ => true
              | _ => false) ||
            (match rSelf.ty with
              | .Ptr (.Raw _) | .Ptr .FnPtr | .Ptr (.VTablePtr _) => true
              | _ => rSelf.ty == unitTy && rSelf.nominalKey == .unknown)
          if isPrimScalarOrPtr then return some .NoopDestruct
          match rSelf.nominalKey with
          | .array elemKey len =>
            if len == 0 then return some .NoopDestruct
            if let some rElem := resolveNominalTyKey? T bundle elemKey fuel' true then
              if resolveBuiltinParentForTys? T bundle baseTid none tid [rElem] [] none fuel' none false == some .NoopDestruct then
                return some .NoopDestruct
          | .pattern baseKey _ =>
            if let some rBase := resolveNominalTyKey? T bundle baseKey fuel' true then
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
                            timpl.implTypeArgs.length == rTargetTys.length &&
                            timpl.implConstArgs.length == mTargetConsts.length then
                          let iEnv : MonoEnv := { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }
                          let mut resolvedArgs : List ResolvedTy := []
                          let mut resolvedConsts : List Int := []
                          let mut okArgs := true
                          for pArg in timpl.implTypeArgs do
                            match resolvePoly? T bundle iEnv pArg true fuel' with
                            | .ok rA => resolvedArgs := resolvedArgs ++ [rA]
                            | .error _ => okArgs := false
                          for cArg in timpl.implConstArgs do
                            match resolveConstInt? T bundle iEnv cArg fuel' with
                            | .ok v => resolvedConsts := resolvedConsts ++ [v]
                            | .error _ => okArgs := false
                          if okArgs && resolvedArgs == rTargetTys && resolvedConsts == mTargetConsts then
                            if !closedMatches.any (· == candRef) then
                              closedMatches := closedMatches ++ [candRef]
                    | _ => pure ()
        if let [only] := closedMatches then
          return some only
      -- 4. Tier 2A: Concrete 0-parameter `PolyTraitImpl` in `bundle.traitImpls`.
      do
        let mut zeroCands : List PolyTraitImpl := []
        for cand in bundle.traitImpls do
          if !cand.isNegative && cand.traitId == tid &&
              cand.numTypeVars == 0 && cand.numConstVars == 0 && cand.numTraitClauses == 0 &&
              cand.implTypeArgs.length == rTargetTys.length &&
              cand.implConstArgs.length == mTargetConsts.length then
            let mut resolvedConsts : List Int := []
            let mut okConsts := true
            for cArg in cand.implConstArgs do
              match resolveConstInt? T bundle emptyEnv cArg fuel' with
              | .ok v => resolvedConsts := resolvedConsts ++ [v]
              | .error _ => okConsts := false
            if okConsts && resolvedConsts == mTargetConsts then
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
            if let [onlyNonPo] := nonPointee then
              return some (.Impl onlyNonPo.id [] [] [])
          | [] => pure ()
      -- 5. Tier 2B: Generic `PolyTraitImpl` in `bundle.traitImpls` (tuples, `&T`, `[T; N]`, ADTs).
      do
        let unifyImplConst (cPat : PolyConst) (mConst : Int) (cb : Array (Option Int)) : Option (Array (Option Int)) :=
          match cPat with
          | .Int v _ => if v == mConst then some cb else none
          | .Bool b => if (if b then (1 : Int) else 0) == mConst then some cb else none
          | .Var 0 cvid =>
            match cb[cvid]? with
            | some none => some (cb.set! cvid (some mConst))
            | some (some prev) => if prev == mConst then some cb else none
            | none => none
          | _ => none
        for cand in bundle.traitImpls do
          if !cand.isNegative && cand.traitId == tid &&
              (cand.numTypeVars > 0 || cand.numConstVars > 0) &&
              cand.implTypeArgs.length == rTargetTys.length &&
              cand.implConstArgs.length == mTargetConsts.length then
            let isBlanketVar := cand.implTypeArgs.all fun p =>
              match getPolyTy? bundle (unwrapPolyAlias0 bundle p) with
              | .ok (.TypeVar 0 _) => true
              | _ => false
            if !isBlanketVar then
              let mut tb : Array (Option ResolvedTy) := Array.replicate cand.numTypeVars none
              let mut cb : Array (Option Int) := Array.replicate cand.numConstVars none
              let mut unifyOk := true
              for ((pPat, rArg), idx) in (cand.implTypeArgs.zip rTargetTys).zipIdx do
                if unifyOk then
                  match unifyImplPolyPattern? T bundle pPat rArg tb cb fuel' (targetHints.getD idx none) with
                  | some (tb', cb') => tb := tb'; cb := cb'
                  | none => unifyOk := false
              for (cPat, mConst) in cand.implConstArgs.zip mTargetConsts do
                if unifyOk then
                  match unifyImplConst cPat mConst cb with
                  | some cb' => cb := cb'
                  | none => unifyOk := false
              if unifyOk && tb.toList.all Option.isSome && cb.toList.all Option.isSome then
                let elemRTys : List ResolvedTy := tb.toList.filterMap id
                let elemConsts : List Int := cb.toList.filterMap id
                let clauseTids := extractImplClauseTraitIds bundle cand
                let mut clauseTrs : List ResolvedTraitRef := []
                let mut clausesOk := true
                for ci in List.range cand.numTraitClauses do
                  if clausesOk then
                    match clauseTids[ci]?.join with
                    | none => clausesOk := false
                    | some cTid =>
                      let partEnv : MonoEnv := { tyArgs := elemRTys, constArgs := elemConsts, traitArgs := clauseTrs }
                      let cTarget? : Option (List ResolvedTy × List Int × List (Option (PolyTyId × MonoEnv))) :=
                        match cand.clauseSpecs[ci]? with
                        | some (specTid, specPolyTys, specPolyConsts) =>
                          if specTid != cTid then none
                          else
                            match specPolyTys.mapM (fun pt => (resolvePoly? T bundle partEnv pt true fuel').toOption),
                                  specPolyConsts.mapM (fun pc => (resolveConstInt? T bundle partEnv pc fuel').toOption) with
                            | some ts, some cs =>
                              some (ts, cs, specPolyTys.map (fun pt => some (pt, partEnv)))
                            | _, _ => none
                        | none =>
                          if !cand.clauseSpecs.isEmpty then none
                          else
                            match cand.clauseTypeArgs[ci]? with
                            | some cPolyTys =>
                              (cPolyTys.mapM fun pt => (resolvePoly? T bundle partEnv pt true fuel').toOption).map fun ts =>
                                (ts, [], cPolyTys.map (fun pt => some (pt, partEnv)))
                            | none =>
                              if cand.clauseTypeArgs.isEmpty && cand.numTypeVars == 1 then
                                elemRTys[0]?.map (fun r0 => ([r0], [], []))
                              else
                                none
                      match cTarget? with
                      | some (cTargetTys, cTargetConsts, cHints) =>
                        if cTargetTys.isEmpty then
                          clausesOk := false
                        else
                          match resolveBuiltinParentForTys? T bundle baseTid none cTid cTargetTys cTargetConsts none fuel' none false cHints with
                          | some ctr => clauseTrs := clauseTrs ++ [ctr]
                          | none => clausesOk := false
                      | none => clausesOk := false
                if clausesOk then
                  let candEnv : MonoEnv := { tyArgs := elemRTys, constArgs := elemConsts, traitArgs := clauseTrs }
                  let mut checkArgs : List ResolvedTy := []
                  let mut checkConsts : List Int := []
                  let mut checkOk := true
                  for pArg in cand.implTypeArgs do
                    match resolvePoly? T bundle candEnv pArg true fuel' with
                    | .ok rA => checkArgs := checkArgs ++ [rA]
                    | .error _ => checkOk := false
                  for cArg in cand.implConstArgs do
                    match resolveConstInt? T bundle candEnv cArg fuel' with
                    | .ok v => checkConsts := checkConsts ++ [v]
                    | .error _ => checkOk := false
                  if checkOk && checkArgs == rTargetTys && checkConsts == mTargetConsts then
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

  def resolveTraitRef? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (id : TraitRefId) (fuel : Nat := 64) : Except String ResolvedTraitRef :=
    match fuel with
    | 0 => throw s!"resolveTraitRef? fuel exhausted on TraitRefId #{id}"
    | fuel' + 1 => do
      match ← getTraitRefDef? bundle id with
      | .TraitImpl implId _ tArgs cArgs trArgs =>
        let timpl ← findTraitImpl? bundle implId
        if timpl.isNegative then
          throw s!"cannot use negative TraitImpl `{timpl.name}` (#{implId}) as a positive trait witness"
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
                if let .ok (discIt, dsk) := resolveDiscriminantIntTyAndKind? T bundle env selfPolyTy fuel' then
                  if Target.validSize T discIt.size then
                    if let .ok r := scalarResolved? T (.Int discIt) then
                      resolvedAssoc := (0, { r with nominalKey := .int discIt (dsk != .fixed) }) :: resolvedAssoc
              else
                match resolveMetaKind? T bundle env selfPolyTy fuel' with
                | .ok mk =>
                  let metaTy : Ty := match mk with
                    | .None => unitTy
                    | .ElementCount => .Int (IntType.usizeTy T)
                    | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
                  if let .ok r := scalarResolved? T metaTy then
                    let pKey := (evalNominalTyKey? T bundle env selfPolyTy fuel').toOption.getD .unknown
                    let nk := ptrMetadataNominalKey bundle mk pKey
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
        let (dynAssocs, dynAssocDestructs, dynAssocTraitArgs) := match rTys[0]? with
          | some r0 => (r0.dynAssocs, r0.dynAssocDestructs, r0.dynAssocTraitArgs)
          | none => ([], [], [])
        let nonSelfArgKey? ← evalDynTraitArgKey? T bundle env (tArgs.drop 1) cArgs fuel'
        return .Dyn tid rTys mConsts dynAssocs dynAssocDestructs [] dynAssocTraitArgs nonSelfArgKey?
      | .ItemClause baseId assocId cid tid extraTys extraConsts extraTrs traitTypeArgs traitConstArgs =>
        let selfTy? := traitTypeArgs[0]?
        let baseTr ← resolveTraitRef? T bundle env baseId fuel'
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
          for tr in extraTrs do
            rExtraTrs := rExtraTrs ++ [← resolveTraitRef? T bundle env tr fuel']
          match timpl.typeClauses.find? (fun p => p.1 == assocId) with
          | some (_, clauses) =>
            match clauses[cid]? with
            | some clauseId =>
              resolveTraitRef? T bundle
                { tyArgs := implTys ++ rExtra, constArgs := implConsts ++ mExtraConsts,
                  traitArgs := implTrs ++ rExtraTrs }
                clauseId fuel'
            | none =>
              throw s!"TraitImpl {timpl.name} assoc #{assocId} missing type_clause {cid}"
          | none =>
            throw s!"TraitImpl {timpl.name} missing type_clauses for assoc #{assocId}"
        | .Builtin _ _ _ => return .Builtin tid
        | .Dyn baseTid _ _ dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs baseNonSelfArgKey? =>
          let nonSelfArgKey? := (evalDynTraitArgKey? T bundle env (traitTypeArgs.drop 1) traitConstArgs fuel').toOption.join
          if isDestructTraitDecl bundle tid then
            match selfTy? with
            | some sp =>
              match resolvePoly? T bundle env sp true fuel' with
              | .ok rSelf =>
                match rSelf.ty with
                | .TraitObject _ => return .Dyn tid [rSelf] [] [] [] [] [] none
                | _ => return (resolvePolyTyAssocDestruct T bundle env sp (some rSelf) fuel').toResolvedTraitRef
              | .error _ =>
                return (resolvePolyTyAssocDestruct T bundle env sp none fuel').toResolvedTraitRef
            | none =>
              let valKeys := dynAssocs.map fun (_, _, _, nk?) => nk?.getD .unknown
              match lookupDynAssocDestructWithArgs? dynAssocDestructs dynAssocTraitArgs valKeys baseTid assocId dynSuperPath baseNonSelfArgKey? with
              | some info => return info.toResolvedTraitRef
              | none =>
                match lookupDynAssocKey? dynAssocs dynAssocTraitArgs baseTid assocId dynSuperPath baseNonSelfArgKey? with
                | some nk =>
                  match resolveNominalTyKey? T bundle nk fuel' true with
                  | some r =>
                    match r.ty with
                    | .TraitObject _ => return .Dyn tid [r] [] [] [] [] [] none
                    | _ => return .UnknownDestruct
                  | none => return .UnknownDestruct
                | none => return .UnknownDestruct
          else if bundle.isIgnoredClauseTrait tid then return .Builtin tid
          else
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
                  return .Dyn tid supTys supConsts rSelf.dynAssocs rSelf.dynAssocDestructs []
                    rSelf.dynAssocTraitArgs nonSelfArgKey?
                | _ => return .UnsupportedDynAssocBound tid
              | .error _ => return .UnsupportedDynAssocBound tid
            | none =>
              match lookupDynAssocKey? dynAssocs dynAssocTraitArgs baseTid assocId dynSuperPath baseNonSelfArgKey? with
              | some nk =>
                match resolveNominalTyKey? T bundle nk fuel' true with
                | some r =>
                  match r.ty with
                  | .TraitObject _ =>
                    let mut supTys : List ResolvedTy := [r]
                    for t in traitTypeArgs.drop 1 do
                      supTys := supTys ++ [← resolvePoly? T bundle env t true fuel']
                    let mut supConsts : List Int := []
                    for c in traitConstArgs do
                      supConsts := supConsts ++ [← resolveConstInt? T bundle env c fuel']
                    return .Dyn tid supTys supConsts r.dynAssocs r.dynAssocDestructs []
                      r.dynAssocTraitArgs nonSelfArgKey?
                  | _ => return .UnsupportedDynAssocBound tid
                | none => return .UnsupportedDynAssocBound tid
              | none => return .UnsupportedDynAssocBound tid
        | .UnsupportedDynAssocBound _ =>
          if isDestructTraitDecl bundle tid then return .UnknownDestruct
          else if bundle.isIgnoredClauseTrait tid then return .Builtin tid
          else return .UnsupportedDynAssocBound tid
        | .NoopDestruct | .UnknownDestruct => return .Builtin tid
      | .ParentClause baseId cid tid pTypeArgs pConstArgs =>
        let selfTy? := pTypeArgs[0]?
        let baseTr ← resolveTraitRef? T bundle env baseId fuel'
        match baseTr with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          match timpl.impliedTraitRefs[cid]? with
          | some parentId =>
            resolveTraitRef? T bundle
              { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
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
            let targetHints := pTypeArgs.map fun pt => some (pt, env)
            let resolved? : Option ResolvedTraitRef :=
              if tysOk && constsOk && !rTargetTys.isEmpty then
                resolveBuiltinParentForTys? T bundle baseTid (some cid) tid
                  rTargetTys mTargetConsts wantPointeeKind? fuel' wantDiscKind? true targetHints
              else none
            match resolved? with
            | some r => return r
            | none => return .Builtin tid
        | .Dyn baseTid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs _ =>
          let nextPath := dynSuperPath ++ [cid]
          let nonSelfArgKey? := (evalDynTraitArgKey? T bundle env (pTypeArgs.drop 1) pConstArgs fuel').toOption.join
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
          if isDestructTraitDecl bundle tid then
            match selfTy? with
            | some sp =>
              match resolvePoly? T bundle env sp true fuel' with
              | .ok rSelf =>
                match rSelf.ty with
                | .TraitObject _ =>
                  if isSelfSuperClause && dynTys[0]?.map (·.ty) == some rSelf.ty then
                    let selfEntry := dynTys[0]?.getD rSelf
                    return .Dyn tid [selfEntry] [] dynAssocs dynAssocDestructs nextPath dynAssocTraitArgs none
                  else
                    return .Dyn tid [rSelf] [] [] [] [] [] none
                | _ => return (resolvePolyTyAssocDestruct T bundle env sp (some rSelf) fuel').toResolvedTraitRef
              | .error _ =>
                match getPolyTy? bundle (unwrapPolyAlias0 bundle sp) with
                | .ok (.DynTrait dtid ..) =>
                  let tn : TraitName := ⟨mkName dtid⟩
                  if isSelfSuperClause && dynTys[0]?.map (·.ty) == some (.TraitObject tn) then
                    return .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs nextPath dynAssocTraitArgs none
                  else return .UnknownDestruct
                | _ => return (resolvePolyTyAssocDestruct T bundle env sp none fuel').toResolvedTraitRef
            | none => return .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs nextPath dynAssocTraitArgs none
          else if bundle.isIgnoredClauseTrait tid then return .Builtin tid
          else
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
                      dynAssocTraitArgs nonSelfArgKey?
                  else
                    return .Dyn tid supTys supConsts rSelf.dynAssocs rSelf.dynAssocDestructs []
                      rSelf.dynAssocTraitArgs nonSelfArgKey?
                | _ => return .UnsupportedDynAssocBound tid
              | .error _ =>
                match getPolyTy? bundle (unwrapPolyAlias0 bundle sp) with
                | .ok (.DynTrait dtid ..) =>
                  let tn : TraitName := ⟨mkName dtid⟩
                  if isSelfSuperClause && dynTys[0]?.map (·.ty) == some (.TraitObject tn) then
                    return .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs nextPath
                      dynAssocTraitArgs nonSelfArgKey?
                  else return .UnsupportedDynAssocBound tid
                | _ => return .UnsupportedDynAssocBound tid
            | none =>
              return .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs nextPath
                dynAssocTraitArgs nonSelfArgKey?
        | .UnsupportedDynAssocBound _ =>
          if isDestructTraitDecl bundle tid then return .UnknownDestruct
          else if bundle.isIgnoredClauseTrait tid then return .Builtin tid
          else return .UnsupportedDynAssocBound tid
        | .NoopDestruct | .UnknownDestruct => return .Builtin tid
      | .Unsupported msg => throw s!"unsupported TraitRef: {msg}"
  termination_by structural fuel

  def resolvePolyTyAssocDestruct (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (pty : PolyTyId) (rSelf? : Option ResolvedTy := none) (fuel : Nat := 32) : AssocDestructInfo :=
    match fuel with
    | 0 => .unknown
    | fuel' + 1 =>
      let pty' := unwrapPolyAlias0 bundle pty
      match getPolyTy? bundle pty' with
      | .ok (.Int _ _) | .ok .Bool | .ok .Char | .ok .RawByte | .ok .Str | .ok (.Ref _ _) | .ok (.RawPtr _ _)
      | .ok (.FnDef _) | .ok (.FnPtr _ _ _ _) | .ok .Never | .ok (.PtrMetadata _)
      | .ok (.DynMetadata _) | .ok (.VTablePtr _) => .noop
      | .ok (.Pattern base _) =>
        if resolvePolyTyAssocDestruct T bundle env base none fuel' == .noop then .noop
        else .unknown
      | .ok (.Array elem count) =>
        match resolveConstInt? T bundle env count fuel' with
        | .ok 0 => .noop
        | .ok _ =>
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
        match resolveTraitRef? T bundle env ttTrId fuel' with
        | .ok (.Dyn dtid _ _ dynAssocs dDestructs dSuperPath dTraitArgs dNonSelfArgKey?) =>
          let dValKeys := dynAssocs.map fun (_, _, _, nk?) => nk?.getD .unknown
          match lookupDynAssocDestructWithArgs? dDestructs dTraitArgs dValKeys dtid ttAid dSuperPath dNonSelfArgKey? with
          | some info => info
          | none => .unknown
        | .ok (.Impl implId implTys implConsts implTrs) =>
          match findTraitImpl? bundle implId with
          | .ok timpl =>
            match timpl.types.find? (fun p => p.1 == ttAid) with
            | some (_, assocPolyTy) =>
              resolvePolyTyAssocDestruct T bundle
                { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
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
        | .Slice _ | .Str => return .ElementCount
        | .DynTrait tid .. => return .VTablePointer ⟨mkName tid⟩
        | _ =>
          let mut rTys : List ResolvedTy := []
          for t in tArgs do
            match resolvePoly? T bundle env t true fuel' with
            | .ok r => rTys := rTys ++ [r]
            | .error _ =>
              let mk ← resolveMetaKind? T bundle env t fuel'
              let pi := cutoffStubPointeeInfo mk true
              rTys := rTys ++ [{ ty := unitTy, pointee := pi, isPointeeOnly := true }]
          let mut mConsts : List Int := []
          for c in cArgs do
            mConsts := mConsts ++ [← resolveConstInt? T bundle env c fuel']
          let mut rTraits : List ResolvedTraitRef := []
          for tr in trArgs do
            rTraits := rTraits ++ [← resolveTraitRef? T bundle env tr fuel']
          resolveMetaKind? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner fuel'
      match ← getPolyTy? bundle id with
      | .Slice _ | .Str => return .ElementCount
      | .DynTrait tid .. => return .VTablePointer ⟨mkName tid⟩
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
          for tr in extraTrs do
            rExtraTrs := rExtraTrs ++ [← resolveTraitRef? T bundle env tr fuel']
          let implEnv : MonoEnv := {
            tyArgs := implTys ++ rExtra
            constArgs := implConsts ++ mExtraConsts
            traitArgs := implTrs ++ rExtraTrs
          }
          resolveMetaKind? T bundle implEnv assocPolyTy fuel'
        | .Builtin tid assocTypes _ =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) => return r.pointee.layout.metaKind
          | none =>
            throw s!"cannot resolve pointer metadata for TraitType (assoc #{assocId}) on Builtin TraitRef {tid}"
        | .Dyn tid _ _ assocTypes _ superPath assocTraitArgs nonSelfArgKey? =>
          match lookupDynAssocKey? assocTypes assocTraitArgs tid assocId superPath nonSelfArgKey? with
          | some nk =>
            match metaKindOfNominalKey? T bundle nk fuel' with
            | some mk => return mk
            | none =>
              match resolveNominalTyKey? T bundle nk fuel' true with
              | some r => return r.pointee.layout.metaKind
              | none => throw s!"cannot resolve pointer metadata for TraitType (assoc #{assocId}) on Dyn TraitRef {tid}"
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
      | .Int _ _ | .Bool | .Char | .RawByte | .Ref _ _ | .Box _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr _ _ _ _
      | .Never | .Array _ _ | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _ => return .None
      | .Unsupported msg => throw s!"cannot determine pointer metadata for unsupported PolyTy: {msg}"
  termination_by structural fuel

  def resolvePoly? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (id : PolyTyId) (allowPointeeOnly : Bool := false) (fuel : Nat := 64) :
      Except String ResolvedTy :=
    match fuel with
    | 0 => throw s!"resolvePoly? fuel exhausted on PolyTyId #{id}"
    | fuel' + 1 => do
      match ← getPolyTy? bundle id with
      | .Int it ps =>
        let r ← scalarResolved? T (.Int it)
        return { r with nominalKey := .int it ps }
      | .Bool =>
        let r ← scalarResolved? T .Bool
        return { r with nominalKey := .bool }
      | .Char =>
        let r ← scalarResolved? T IntType.charType
        return { r with nominalKey := .char }
      | .RawByte =>
        let r ← scalarResolved? T rawByteTy
        return { r with nominalKey := .rawByte }
      | .Str =>
        let ty := Ty.Slice (.Int u8IntTy)
        let some layout := ty.layout? T | throw "cannot compute layout for str"
        return {
          ty
          pointee := {
            layout
            inhabited := true
            unsafe_cells := .Slice []
            freeze := true
            unpin := true
          }
          nominalKey := .str
        }
      | .Ref mutbl pointee =>
        let rPt ← resolvePoly? T bundle env pointee true fuel'
        let r ← scalarResolved? T (.Ptr (.Ref mutbl rPt.pointee)) (inhabited := rPt.pointee.inhabited)
        return { r with isCycleStub := rPt.isCycleStub, nominalKey := .ref mutbl rPt.nominalKey }
      | .Box pointee alloc? =>
        let mut allocCyc := false
        let mut allocInhab := true
        let mut allocKey? : Option NominalTyKey := none
        if let some allocId := alloc? then
          if let .ok (.Adt adtId tArgs cArgs _) := getPolyTy? bundle allocId then
            if let .ok aAdt := findAdt? bundle adtId then
              if !(aAdt.kind matches .Alias _) &&
                  !(aAdt.isGlobalAlloc && tArgs.isEmpty && cArgs.isEmpty) then
                throw s!"out-of-scope: custom-box-allocator: only alloc::alloc::Global is supported for Box<T, A> (got `{aAdt.name}`)"
          let rAlloc ← match resolvePoly? T bundle env allocId allowPointeeOnly fuel' with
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
          if !rAlloc.isCycleStub then
            if rAlloc.pointee.layout != .Sized Size.ZERO Align.ONE ||
               !rAlloc.pointee.inhabited || !rAlloc.pointee.freeze || !rAlloc.pointee.unpin ||
               rAlloc.pointee.unsafe_cells != .Sized [] then
              throw s!"out-of-scope: custom-box-allocator: Box allocator must be an inhabited Freeze+Unpin+UnsafeUnpin 1-ZST (got layout={repr rAlloc.pointee.layout}, inhabited={rAlloc.pointee.inhabited}, freeze={rAlloc.pointee.freeze}, unpin={rAlloc.pointee.unpin})"
        let rPt ← resolvePoly? T bundle env pointee true fuel'
        let r ← scalarResolved? T (.Ptr (.Box rPt.pointee)) (inhabited := rPt.pointee.inhabited && allocInhab)
        return { r with isCycleStub := allocCyc || rPt.isCycleStub, nominalKey := .box rPt.nominalKey allocKey? }
      | .RawPtr mutbl pointee =>
        let mk ← resolveMetaKind? T bundle env pointee fuel'
        let r ← scalarResolved? T (.Ptr (.Raw mk))
        let pKey ← evalNominalTyKey? T bundle env pointee fuel'
        return { r with isCycleStub := typeVarIsCycleStub bundle env pointee, nominalKey := .rawPtr mutbl pKey }
      | .FnDef callee? =>
        let r ← scalarResolved? T unitTy
        let fk ← match callee? with
          | none => pure .generic
          | some c => evalFnDefKeyWithEnv? T bundle (KeyEnv.ofMonoEnv bundle env) (some env) c fuel'
        return { r with nominalKey := .fnDef fk }
      | .FnPtr abi inputs output? boundRegions =>
        let r ← scalarResolved? T (.Ptr .FnPtr)
        let inKeys ← inputs.mapM (evalNominalTyKey? T bundle env · fuel')
        let outKey? ← match output? with
          | none => pure none
          | some o => some <$> evalNominalTyKey? T bundle env o fuel'
        return { r with nominalKey := .fnPtr abi inKeys outKey? boundRegions }
      | .Never =>
        let r ← scalarResolved? T neverTy (inhabited := false)
        return { r with nominalKey := .never }
      | .Array elem count =>
        let mCount ← resolveConstInt? T bundle env count fuel'
        if mCount < 0 then throw "negative array count"
        let rElem ← resolvePoly? T bundle env elem (allowPointeeOnly || mCount == 0) fuel'
        let ty := Ty.Array rElem.ty mCount
        let some layout := ty.layout? T | throw s!"cannot compute layout for array {repr ty}"
        let .Sized arrSz _ := layout | throw s!"unsized array layout for {repr ty}"
        if !Target.validSize T arrSz then
          throw s!"array size {arrSz.bytes} exceeds target ptr max"
        let .Sized esz _ := rElem.pointee.layout | throw "unsized array elem"
        let .Sized ecells := rElem.pointee.unsafe_cells | throw "unsized array elem cells"
        let isPo := rElem.isPointeeOnly && mCount != 0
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
          nominalKey := .array rElem.nominalKey mCount
          rawUnpin? := rElem.rawUnpin?
          rawUnsafeUnpin? := rElem.rawUnsafeUnpin?
        }
      | .Slice elem =>
        let rElem ← resolvePoly? T bundle env elem allowPointeeOnly fuel'
        let ty := Ty.Slice rElem.ty
        let some layout := ty.layout? T | throw s!"cannot compute layout for slice {repr ty}"
        let .Sized ecells := rElem.pointee.unsafe_cells | throw "unsized slice elem cells"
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
          nominalKey := .slice rElem.nominalKey
          rawUnpin? := rElem.rawUnpin?
          rawUnsafeUnpin? := rElem.rawUnsafeUnpin?
        }
      | .Adt declId tArgs cArgs trArgs =>
        let adt ← findAdt? bundle declId
        match adt.kind with
        | .Alias inner =>
          let mut rTys : List ResolvedTy := []
          for (t, idx) in tArgs.zipIdx do
            let byVal := adtUsesTypeVarByValue bundle adt idx
            let argPo := allowPointeeOnly || !byVal
            rTys := rTys ++ [← resolvePoly? T bundle env t argPo fuel']
          let mConsts ← cArgs.mapM (resolveConstInt? T bundle env · fuel')
          let rTraits ← trArgs.mapM (resolveTraitRef? T bundle env · fuel')
          resolvePoly? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner allowPointeeOnly fuel'
        | _ =>
          if !adt.isPhantomPinned && !adt.isUnsafePinned &&
              (adt.unpinRule == .Unknown ||
               (!(adt.kind matches .Opaque | .Alias _) &&
                (adt.unsafeUnpinRule == .Unknown || adt.freezeRule == .Unknown))) then
            throw s!"out-of-scope: complex-unpin-impl: Adt `{adt.name}` (#{declId}) has complex/region-constrained/specialized manual Unpin/UnsafeUnpin/Freeze impl"
          let typeArgKeys ← tArgs.mapM (evalNominalTyKey? T bundle env · fuel')
          let mConsts ← cArgs.mapM (resolveConstInt? T bundle env · fuel')
          let traitArgKeys ← trArgs.mapM (evalTraitArgKey? T bundle env · fuel')
          match bundle.oracle.lookup? declId typeArgKeys mConsts traitArgKeys with
          | some entry =>
            if entry.pointeeOnly && !allowPointeeOnly then
              throw s!"LayoutOracle entry for Adt {adt.name} (#{declId}) is pointee-only (cannot use by value)"
            match entry.pointeeInfo with
            | some pi =>
              return {
                ty := entry.monoTy
                pointee := pi
                isPointeeOnly := entry.pointeeOnly
                isCycleStub := entry.isCycleStub || entry.isCycleScratch
                nominalKey := .adt declId typeArgKeys mConsts
                rawUnpin? := normRawMarker? pi.unpin entry.rawUnpin?
                rawUnsafeUnpin? := normRawMarker? pi.unpin entry.rawUnsafeUnpin?
              }
            | none =>
              throw s!"LayoutOracle missing pointee_info for Adt {adt.name} (#{declId})"
          | none =>
            if let some boxErr := typeArgKeys.findSome? (hasCustomBoxAllocInKey? ·) then
              throw boxErr
            for tr in trArgs do
              if let .ok (.UnsupportedDynAssocBound tid) := resolveTraitRef? T bundle env tr fuel' then
                throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
            let fieldIds : List PolyTyId := match adt.kind with
              | .Struct fs | .Union fs => fs
              | .Enum vs => vs.foldl (fun acc (_, _, fs) => acc ++ fs) []
              | .Opaque | .Alias _ => []
            if fuel' >= 61 then
              let mut rTys : List ResolvedTy := []
              for (t, nk) in tArgs.zip typeArgKeys do
                match resolvePoly? T bundle env t true fuel' with
                | .ok r => rTys := rTys ++ [r]
                | .error err =>
                  if err.startsWith "out-of-scope: dyn-assoc-trait-bound:" ||
                      err.startsWith "out-of-scope: custom-box-allocator:" then
                    throw err
                  let pi := cutoffStubPointeeInfo ((metaKindOfNominalKey? T bundle nk fuel').getD .None) true
                  rTys := rTys ++ [{ ty := opaqueWitnessTy pi, pointee := pi, isPointeeOnly := true, nominalKey := nk }]
              let rTraits ← trArgs.mapM (fun tr =>
                match resolveTraitRef? T bundle env tr fuel' with
                | .ok r => pure r
                | .error _ => pure .NoopDestruct)
              let fieldEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
              for fid in fieldIds do
                if let .error err := resolvePoly? T bundle fieldEnv fid false fuel' then
                  if err.startsWith "out-of-scope: dyn-assoc-trait-bound:" ||
                      err.startsWith "out-of-scope: custom-box-allocator:" then
                    throw err
            throw s!"LayoutOracle missing entry for Adt {adt.name} (#{declId}) with {tArgs.length} type args"
      | .DynTrait tid polyAssocs isFreeze isUnpin assocTraitArgs rawUnpin rawUnsafeUnpin autoTraitIds =>
        let tn : TraitName := ⟨mkName tid⟩
        let mut dynAssocs : List (Nat × Nat × List Nat × Option NominalTyKey) := []
        let mut dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo) := []
        for (trTid, aid, sp, pty?) in polyAssocs do
          match pty? with
          | some pty =>
            let nk ← evalNominalTyKey? T bundle env pty fuel'
            let rOpt? : Option ResolvedTy :=
              (resolvePoly? T bundle env pty false fuel').toOption <|>
              (resolvePoly? T bundle env pty true fuel').toOption
            let ad := resolvePolyTyAssocDestruct T bundle env pty rOpt? fuel'
            dynAssocs := dynAssocs ++ [(trTid, aid, sp, some nk)]
            dynAssocDestructs := dynAssocDestructs ++ [(trTid, aid, sp, ad)]
          | none =>
            dynAssocs := dynAssocs ++ [(trTid, aid, sp, none)]
            dynAssocDestructs := dynAssocDestructs ++ [(trTid, aid, sp, .unknown)]
        let rawArgKeys : List (Option DynTraitArgKey) :=
          (List.range polyAssocs.length).map fun i =>
            (assocTraitArgs.getD i none).bind fun (ts, cs) =>
              (evalDynTraitArgKey? T bundle env ts cs fuel').toOption.join
        let dynAssocTraitArgs := normDynAssocArgKeys rawArgKeys
        let effRu := rawUnpin || isUnpin
        let effRuu := rawUnsafeUnpin || isUnpin
        let nomKey : NominalTyKey :=
          .dynTrait tid isFreeze isUnpin effRu effRuu autoTraitIds dynAssocs dynAssocTraitArgs
        return {
          ty := .TraitObject tn
          pointee := {
            layout := .TraitObject tn
            inhabited := true
            unsafe_cells := .TraitObject
            freeze := isFreeze
            unpin := isUnpin
          }
          dynAssocs
          dynAssocDestructs
          dynAssocTraitArgs
          nominalKey := nomKey
          rawUnpin? := normRawMarker? isUnpin (some effRu)
          rawUnsafeUnpin? := normRawMarker? isUnpin (some effRuu)
        }
      | .PtrMetadata pointee =>
        let mk ← resolveMetaKind? T bundle env pointee fuel'
        let ty := match mk with
          | .None => unitTy
          | .ElementCount => .Int (IntType.usizeTy T)
          | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
        let r ← scalarResolved? T ty
        let pKey ← evalNominalTyKey? T bundle env pointee fuel'
        let nk := ptrMetadataNominalKey bundle mk pKey
        return { r with
          isCycleStub := typeVarIsCycleStub bundle env pointee
          nominalKey := nk }
      | .DynMetadata pointee =>
        let r ← scalarResolved? T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)
        let pKey ← evalNominalTyKey? T bundle env pointee fuel'
        return { r with
          isCycleStub := typeVarIsCycleStub bundle env pointee
          nominalKey := .dynMetadata pKey }
      | .VTablePtr tid =>
        let r ← scalarResolved? T (.Ptr (.VTablePtr ⟨mkName tid⟩))
        return { r with nominalKey := .vtablePtr tid }
      | .Pattern base patOpt =>
        let r ← resolvePoly? T bundle env base allowPointeeOnly fuel'
        let nomKey : NominalTyKey := match patOpt with
          | some .PatternedPtrNonNull =>
            match bundle.polyTypes[base]? with
            | some (.RawPtr _ pt) =>
              .nonNull ((evalNominalTyKey? T bundle env pt fuel').toOption.getD .unknown)
            | _ => .pattern r.nominalKey (some .PatternedPtrNonNull)
          | _ => .pattern r.nominalKey patOpt
        match patOpt with
        | none => return { r with nominalKey := nomKey }
        | some pat =>
          let pty := applyPrimPattern r.ty pat
          if !isWellFormedPatternedPrim T pty then
            throw s!"ill-formed PatternedPrim type {repr pty}"
          let inh := match pty with
            | .PatternedPrim innerBase mergedPat =>
              r.pointee.inhabited && patternedPrimStepInhabited innerBase mergedPat
            | _ => r.pointee.inhabited
          return { r with
            ty := pty
            pointee := { r.pointee with inhabited := inh }
            nominalKey := nomKey }
      | .TypeVar depth vid =>
        if depth != 0 then throw s!"unsupported non-zero DeBruijn depth {depth} for TypeVar"
        else match env.tyArgs[vid]? with
        | some r =>
          if r.isPointeeOnly && !allowPointeeOnly then
            throw s!"type variable {vid} bound to pointee-only placeholder cannot be used by value"
          return r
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
          for tr in extraTrs do
            rExtraTrs := rExtraTrs ++ [← resolveTraitRef? T bundle env tr fuel']
          let implEnv : MonoEnv := {
            tyArgs := implTys ++ rExtra
            constArgs := implConsts ++ mExtraConsts
            traitArgs := implTrs ++ rExtraTrs
          }
          resolvePoly? T bundle implEnv assocPolyTy allowPointeeOnly fuel'
        | .Builtin tid assocTypes _ =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) =>
            if r.isPointeeOnly && !allowPointeeOnly then
              throw s!"pointee-only associated type {assocId} on Builtin TraitRef {tid} cannot be used by value"
            return r
          | none =>
            throw s!"cannot resolve TraitType (assoc #{assocId}) on Builtin TraitRef {tid}"
        | .Dyn tid dynTys _ assocTypes _ superPath assocTraitArgs nonSelfArgKey? =>
          let (effAssocs, effTraitArgs) := match dynTys[0]?.map (·.nominalKey) with
            | some (.dynTrait _ _ _ _ _ _ nAssocs nTArgs) =>
              (if assocTypes.isEmpty then nAssocs else assocTypes,
               if assocTraitArgs.isEmpty then nTArgs else assocTraitArgs)
            | _ => (assocTypes, assocTraitArgs)
          match lookupDynAssocKey? effAssocs effTraitArgs tid assocId superPath nonSelfArgKey? with
          | some valKey =>
            match resolveNominalTyKey? T bundle valKey fuel' true with
            | some r =>
              if r.isPointeeOnly && !allowPointeeOnly then
                throw s!"pointee-only associated type {assocId} on Dyn TraitRef {tid} cannot be used by value"
              return r
            | none =>
              throw s!"cannot resolve TraitType (assoc #{assocId}) on Dyn TraitRef {tid} (key={repr valKey})"
          | none =>
            throw s!"cannot resolve TraitType (assoc #{assocId}) on non-concrete TraitRef {repr resolvedRef}"
        | .UnsupportedDynAssocBound tid =>
          throw s!"out-of-scope: dyn-assoc-trait-bound: Charon DynPredicate omits concrete TraitImpl witness for trait #{tid} on concrete associated type"
        | other => throw s!"cannot resolve TraitType on non-concrete TraitRef {repr other}"
      | .Unsupported msg => throw s!"unsupported PolyTy: {msg}"
  termination_by structural fuel
end

def resolveBuiltinParentForSelf? (T : Type) [Target T] (bundle : PolyBundle)
    (baseTid : Nat) (rSelf : ResolvedTy) (tid : Nat) (fuel : Nat := 64) :
    Option ResolvedTraitRef :=
  resolveBuiltinParentForTys? T bundle baseTid none tid [rSelf] [] none fuel

def resolvePointee? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) (fuel : Nat := 64) : Except String PointeeInfo :=
  match fuel with
  | 0 => throw s!"resolvePointee? fuel exhausted on PolyTyId #{id}"
  | fuel' + 1 => do
    let r ← resolvePoly? T bundle env id true fuel'
    return r.pointee

def resolvePolyTy? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) : Except String Ty :=
  (·.ty) <$> resolvePoly? T bundle env id

def resolvePointeeInfo? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) : Except String PointeeInfo :=
  (·.pointee) <$> resolvePoly? T bundle env id

/-- Field-sensitive, indirect-pointer-aware cyclic-static taint lattice (`R92-H1`):
    - `.clean`: neither this value nor any deref of it reaches an unwritten cyclic static buffer.
    - `.leaf`: this value (or an unknown sub-part) may directly hold a pointer into an unwritten cyclic static buffer.
    - `.indPtr p`: this value is a pointer to a non-cyclic allocation (e.g. stack local `&pair`), so
      validating/retagging this pointer itself is safe, while dereferencing it yields taint `p`.
    - `.fields fs`: sparse strictly-ascending `(fieldIdx, subTree)` list (`subTree != .clean`).
    - `.variants vs`: sparse strictly-ascending `(variantIdx, subTree)` list (`subTree != .clean`). -/

inductive CyclicTaintTree where
  | clean
  | leaf
  | indPtr (pointee : CyclicTaintTree)
  | fields (fs : List (Nat × CyclicTaintTree))
  | variants (vs : List (Int × CyclicTaintTree))
  deriving Repr, Inhabited

mutual
  def CyclicTaintTree.beq : CyclicTaintTree → CyclicTaintTree → Bool
    | .clean, .clean => true
    | .leaf, .leaf => true
    | .indPtr a, .indPtr b => CyclicTaintTree.beq a b
    | .fields xs, .fields ys => cyclicTaintFieldsBeq xs ys
    | .variants xs, .variants ys => cyclicTaintVariantsBeq xs ys
    | _, _ => false

  def cyclicTaintFieldsBeq : List (Nat × CyclicTaintTree) → List (Nat × CyclicTaintTree) → Bool
    | [], [] => true
    | (k1, v1) :: r1, (k2, v2) :: r2 =>
      k1 == k2 && CyclicTaintTree.beq v1 v2 && cyclicTaintFieldsBeq r1 r2
    | _, _ => false

  def cyclicTaintVariantsBeq : List (Int × CyclicTaintTree) → List (Int × CyclicTaintTree) → Bool
    | [], [] => true
    | (k1, v1) :: r1, (k2, v2) :: r2 =>
      k1 == k2 && CyclicTaintTree.beq v1 v2 && cyclicTaintVariantsBeq r1 r2
    | _, _ => false
end

instance : BEq CyclicTaintTree := ⟨CyclicTaintTree.beq⟩

structure MonoKey where
  funId : Nat
  env : MonoEnv
  inStaticInit : Bool := false
  /-- Unwritten cyclic-SCC static gids during cyclic static initialization (empty for all
      acyclic statics, `const`s, and `const fn`s). -/
  cyclicGids : List Nat := []
  /-- Argument indices (0-based into `pfun.args`) carrying pointers to unwritten cyclic statics. -/
  cyclicNoRetagArgs : List Nat := []
  /-- Field-sensitive / indirect-pointer-aware taint trees per cyclic argument index (`R92-H1`). -/
  cyclicNoRetagArgTrees : List (Nat × CyclicTaintTree) := []
  deriving Repr

instance : BEq MonoKey where
  beq a b :=
    a.funId == b.funId &&
    a.env == b.env &&
    a.inStaticInit == b.inStaticInit &&
    a.cyclicGids == b.cyclicGids &&
    a.cyclicNoRetagArgs == b.cyclicNoRetagArgs &&
    a.cyclicNoRetagArgTrees == b.cyclicNoRetagArgTrees

structure VTableMonoKey where
  globalId : Nat
  env : MonoEnv
  deriving BEq, Repr


inductive ResolvedCallee where
  | noopDestruct
  | mono (key : MonoKey)
  | dynDispatch (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int)
      (methodId : Nat) (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
      (dynAssocs : List (Nat × Nat × List Nat × Option NominalTyKey) := [])
      (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo) := [])
      (dynSuperPath : List Nat := [])
      (dynAssocTraitArgs : List (Option DynTraitArgKey) := [])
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
    let mTrs ← fref.traitRefs.mapM (resolveTraitRef? T bundle env)
    return .mono {
      funId := fref.funId
      env := { tyArgs := rTys, constArgs := mConsts, traitArgs := mTrs }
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
      let mCallTrs ← mTrsPoly.mapM (resolveTraitRef? T bundle env)
      let combinedEnv : MonoEnv := {
        tyArgs := implTys ++ rCallTys
        constArgs := implConsts ++ mCallConsts
        traitArgs := implTrs ++ mCallTrs
      }
      let fTys ← methodFun.typeArgs.mapM (resolvePoly? T bundle combinedEnv · true)
      let fConsts ← methodFun.constArgs.mapM (resolveConstInt? T bundle combinedEnv)
      let fTrs ← methodFun.traitRefs.mapM (resolveTraitRef? T bundle combinedEnv)
      return .mono {
        funId := methodFun.funId
        env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs }
      }
    | .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey? =>
      let rCallTys ← mTysPoly.mapM (resolvePoly? T bundle env · true)
      let mCallConsts ← mConstsPoly.mapM (resolveConstInt? T bundle env)
      let mCallTrs ← mTrsPoly.mapM (resolveTraitRef? T bundle env)
      return .dynDispatch tid dynTys dynConsts methodId rCallTys mCallConsts mCallTrs
        dynAssocs dynAssocDestructs dynSuperPath dynAssocTraitArgs dynNonSelfArgKey?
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
      let implEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
      let gTys ← gref.typeArgs.mapM (resolvePoly? T bundle implEnv · true)
      let gConsts ← gref.constArgs.mapM (resolveConstInt? T bundle implEnv)
      let gTrs ← gref.traitRefs.mapM (resolveTraitRef? T bundle implEnv)
      let gEnv : MonoEnv := { tyArgs := gTys, constArgs := gConsts, traitArgs := gTrs }
      match g.initFun? with
      | some initFid =>
        let initEnv ←
          if g.initTypeArgs.isEmpty && g.initConstArgs.isEmpty && g.initTraitRefs.isEmpty then
            pure gEnv
          else
            let iTys ← g.initTypeArgs.mapM (resolvePoly? T bundle gEnv · true)
            let iConsts ← g.initConstArgs.mapM (resolveConstInt? T bundle gEnv)
            let iTrs ← g.initTraitRefs.mapM (resolveTraitRef? T bundle gEnv)
            pure { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }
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
      let iTrs ← g.initTraitRefs.mapM (resolveTraitRef? T bundle emptyEnv)
      return some {
        funId := initFid
        env := { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }
      }
    | none => return none
  | .noopDestruct | .dynDispatch .. | .builtinCopyClone .. | .staticGlobalGetter .. => return none

private def traitRefDeclId? (bundle : PolyBundle) : ResolvedTraitRef → Option Nat
  | .Impl implId _ _ _ => (bundle.traitImpls.find? (·.id == implId)).map (·.traitId)
  | .Builtin tid _ _ => some tid
  | .Dyn tid _ _ _ _ _ _ _ => some tid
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
    | .Dyn _ _ _ _ _ _ _ _ => return true
    | .Builtin tid _ _ =>
      throw s!"out-of-scope: unmodelled-intrinsic: core::mem::needs_drop on untracked Destruct ref (trait #{tid})"
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findTraitImpl? bundle implId
      let implEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
      let destructClauses : List ResolvedTraitRef :=
        implTrs.filter fun tr =>
          match tr with
          | .NoopDestruct | .UnknownDestruct => true
          | _ => traitRefDeclId? bundle tr == some timpl.traitId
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
          let fTrs ← methodFun.traitRefs.mapM (resolveTraitRef? T bundle implEnv)
          let fEnv : MonoEnv := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs }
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
      match destructRefNeedsDrop? T bundle dRef 32 with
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

private def findSuperTraitPathsAux (bundle : PolyBundle) (dstTraitId : Nat)
    (queue : List (Nat × List (Nat × Nat) × List Nat × List Nat))
    (found : List (List (Nat × Nat) × List Nat)) : Nat →
    Option (List (Nat × Nat) × List Nat)
  | 0 => match found with | [only] => some only | _ => none
  | fuel + 1 =>
    match queue with
    | [] => match found with | [only] => some only | _ => none
    | (curTid, path, cids, seen) :: rest =>
      let (nextQueue, nextFound, ambig) :=
        match bundle.traits.find? (·.id == curTid) with
        | none => (rest, found, false)
        | some ctd =>
          ctd.superTraitSlots.foldl (fun (q, f, amb) (slotIdx, cid, nextTid) =>
            if amb then (q, f, true)
            else
              let nextPath := path ++ [(slotIdx, nextTid)]
              let nextCids := cids ++ [cid]
              if nextTid == dstTraitId then
                if !f.any (fun p => p.1 == nextPath) then
                  let f' := (nextPath, nextCids) :: f
                  if f'.length >= 2 then (q, f', true) else (q, f', false)
                else (q, f, false)
              else if !seen.contains nextTid then
                (q ++ [(nextTid, nextPath, nextCids, nextTid :: seen)], f, false)
              else (q, f, false)) (rest, found, false)
      if ambig then none else findSuperTraitPathsAux bundle dstTraitId nextQueue nextFound fuel

def findSuperTraitPaths? (bundle : PolyBundle) (srcTraitId dstTraitId : Nat) :
    Option (List (Nat × Nat) × List Nat) :=
  if srcTraitId == dstTraitId then some ([], [])
  else findSuperTraitPathsAux bundle dstTraitId [(srcTraitId, [], [], [srcTraitId])] [] (max 64 (bundle.traits.size * 8))

/-- Fallback BFS supertrait slot path lookup when no explicit `ParentClause` path is known:
    fails closed (`none`) if multiple distinct slot paths connect `srcTraitId` to `dstTraitId` (`R18-H1`). -/
def findSuperTraitSlotPath? (bundle : PolyBundle) (srcTraitId dstTraitId : Nat) :
    Option (List (Nat × Nat)) :=
  (findSuperTraitPaths? bundle srcTraitId dstTraitId).map Prod.fst

/-- Rebase a supertrait's `MonoEnv` and `dynAssocs`/`dynAssocDestructs`/`dynAssocTraitArgs`
    along `cidPath` (stripping derived-only entries and preserving marker flags from `dynTys[0]?`)
    so both `internDynDispatchTrampoline?` and `ensureCalleeResolved?` look up the exact
    supertrait smart-pointer oracle entry (`[S3-131-5]`). -/
def buildSuperDynEnvForMethod? (tid : Nat) (cidPath : List Nat)
    (td : PolyTraitDecl) (dynTys : List ResolvedTy) (dynConsts : List Int)
    (dynAssocs : List (Nat × Nat × List Nat × Option NominalTyKey))
    (dynAssocDestructs : List (Nat × Nat × List Nat × AssocDestructInfo))
    (dynAssocTraitArgs : List (Option DynTraitArgKey))
    (dynNonSelfArgKey? : Option DynTraitArgKey)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef) : MonoEnv :=
  let keepIdx : List Nat :=
    (dynAssocs.zipIdx).filterMap fun ((_, _, sp, _), idx) =>
      if sp.take cidPath.length == cidPath then some idx else none
  let superAssocs := keepIdx.filterMap fun idx =>
    dynAssocs[idx]?.map fun (trTid, aid, sp, v?) => (trTid, aid, sp.drop cidPath.length, v?)
  let superDestructs := keepIdx.filterMap fun idx =>
    dynAssocDestructs[idx]?.map fun (trTid, aid, sp, ad) => (trTid, aid, sp.drop cidPath.length, ad)
  let superArgKeys := normDynAssocArgKeys (keepIdx.map fun idx => dynAssocTraitArgs.getD idx none)
  let superTn : TraitName := ⟨mkName tid⟩
  let dyn0? := dynTys[0]?
  let effFreeze := (dyn0?.map (·.pointee.freeze)).getD td.impliedFreeze || td.impliedFreeze
  let effUnpin := (dyn0?.map (·.pointee.unpin)).getD td.impliedUnpin || td.impliedUnpin
  let effRawUnpin? := dyn0?.bind (·.rawUnpin?)
  let effRawUnsafeUnpin? := dyn0?.bind (·.rawUnsafeUnpin?)
  let effRu := effRawUnpin?.getD effUnpin
  let effRuu := effRawUnsafeUnpin?.getD effUnpin
  let superAutoTraits := match dyn0? with
    | some (r0 : ResolvedTy) =>
      match r0.nominalKey with
      | .dynTrait _ _ _ _ _ ats _ _ => ats
      | _ => []
    | _ => []
  let superDyn0 : ResolvedTy := {
    ty := .TraitObject superTn
    pointee := {
      layout := .TraitObject superTn
      inhabited := true
      unsafe_cells := .TraitObject
      freeze := effFreeze
      unpin := effUnpin
    }
    dynAssocs := superAssocs
    dynAssocDestructs := superDestructs
    dynAssocTraitArgs := superArgKeys
    nominalKey := .dynTrait tid effFreeze effUnpin effRu effRuu superAutoTraits superAssocs superArgKeys
    rawUnpin? := effRawUnpin?
    rawUnsafeUnpin? := effRawUnsafeUnpin?
  }
  let superSelfTys : List ResolvedTy := match dynTys with
    | [] => [superDyn0]
    | _ :: rest => superDyn0 :: rest
  let superDynTr : ResolvedTraitRef :=
    .Dyn tid superSelfTys dynConsts superAssocs superDestructs [] superArgKeys dynNonSelfArgKey?
  {
    tyArgs := superSelfTys ++ mCallTys
    constArgs := dynConsts ++ mCallConsts
    traitArgs := mCallTrs
    selfTraitRef? := some superDynTr
  }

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

def rebuildMonoSmartPtrExpr (curPlace : PlaceExpr) (curTy targetTy : Ty)
    (path : List Nat) (upcastLeaf : ValueExpr) (upcastLeafTy : Ty) :
    Except String (ValueExpr × Ty) := do
  match path with
  | [] =>
    let ptrMetaKind? : Ty → Option PointerMetaKind
      | .Ptr pt | .PatternedPrim (.Ptr pt) _ => some pt.metaKind
      | _ => none
    match ptrMetaKind? upcastLeafTy, ptrMetaKind? targetTy with
    | some mk1, some mk2 =>
      if mk1 != mk2 then
        throw s!"dyn supertrait smart-pointer leaf metaKind mismatch ({repr mk1} vs {repr mk2})"
    | _, _ =>
      throw s!"dyn supertrait smart-pointer leaf is not a pointer ({repr upcastLeafTy} vs {repr targetTy})"
    return (upcastLeaf, upcastLeafTy)
  | fIdx :: rest =>
    match curTy, targetTy with
    | .Tuple fields _ none, .Tuple tFields tHead none =>
      if fields.length != tFields.length then
        throw s!"dyn supertrait smart-pointer field count mismatch ({fields.length} vs {tFields.length})"
      let mut exprs : List ValueExpr := []
      let mut newFields : List (Offset × Ty) := []
      let mut found := false
      for (((_, fty), (tOff, tFty)), i) in (fields.zip tFields).zipIdx do
        if i == fIdx then
          found := true
          let (subExpr, subTy) ← rebuildMonoSmartPtrExpr (.Field curPlace (Int.ofNat i)) fty tFty rest upcastLeaf upcastLeafTy
          exprs := exprs ++ [subExpr]
          newFields := newFields ++ [(tOff, subTy)]
        else
          if fty != tFty then
            throw s!"dyn supertrait smart-pointer sibling field type mismatch ({repr fty} vs {repr tFty})"
          exprs := exprs ++ [.Load (.Field curPlace (Int.ofNat i))]
          newFields := newFields ++ [(tOff, tFty)]
      if !found then
        throw s!"dyn supertrait smart-pointer field index {fIdx} out of bounds"
      let newTupleTy : Ty := .Tuple newFields tHead none
      return (.Tuple exprs newTupleTy, newTupleTy)
    | other, _ =>
      throw s!"dyn supertrait smart-pointer expected sized Tuple, got {repr other}"


def variantDiscriminant? (bundle : PolyBundle) (adtId variantIdx : Nat) :
    Except String Int := do
  let adt ← findAdt? bundle adtId
  match adt.kind with
  | .Enum variants =>
    match variants[variantIdx]? with
    | some (_, disc, _) => return disc
    | none => throw s!"invalid variant index {variantIdx} for enum {adt.name}"
  | _ => throw s!"expected enum ADT {adt.name} (#{adtId})"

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


def isPointeeOnlyNominalKey (bundle : PolyBundle) (nk : NominalTyKey)
    (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match nk with
    | .pattern base _ => isPointeeOnlyNominalKey bundle base fuel'
    | .slice elem => isPointeeOnlyNominalKey bundle elem fuel'
    | .array elem len => len != 0 && isPointeeOnlyNominalKey bundle elem fuel'
    | .adt dId subNoms subConsts =>
      let cands := bundle.oracle.entries.filter fun oe =>
        !oe.isCycleStub && !oe.isCycleScratch &&
        oe.declId == dId && oe.typeArgKeys == subNoms && oe.constArgs == subConsts
      if !cands.isEmpty then cands.all (·.pointeeOnly)
      else match bundle.adts.find? (·.id == dId) with
        | some adt =>
          adt.kind == .Opaque && !adt.isBox && !adt.isUnsafeCell && !adt.isUnsafePinned &&
            !adt.isPhantomData && !adt.isPhantomPinned && !adt.isGlobalAlloc
        | none => false
    | _ => false

def adtFieldNominalKey? (T : Type) [Target T] (bundle : PolyBundle)
    (declId : Nat) (subNoms : List NominalTyKey) (subConsts : List Int)
    (variantIdx? : Option Nat) (field : Nat) : Option NominalTyKey := do
  let adt ← bundle.adts.find? (·.id == declId)
  if (adt.isUnsafeCell || adt.isUnsafePinned) && adt.kind == .Opaque then
    if field == 0 then subNoms[0]? else none
  else
    let fieldPoly? : Option PolyTyId := match adt.kind, variantIdx? with
      | .Struct fs, none | .Union fs, none => fs[field]?
      | .Enum [(_, _, fs)], none => fs[field]?
      | .Enum vs, some vIdx => (vs[vIdx]?).bind fun (_, _, fs) => fs[field]?
      | _, _ => none
    let fPid ← fieldPoly?
    let trKeys := match bundle.oracle.entries.find? (fun e =>
        !e.isCycleStub && !e.isCycleScratch &&
        e.declId == declId && e.typeArgKeys == subNoms && e.constArgs == subConsts) with
      | some e => e.traitArgKeys.map (·.map (·, none))
      | none => []
    (evalNominalTyKeyWithEnv? T bundle { tyKeys := subNoms, consts := subConsts, trKeys } none fPid 32).toOption

def placeNominalKey? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (localPolyTys : List (Nat × PolyTyId)) (p : PolyPlaceExpr) (fuel : Nat := 32) :
    Option NominalTyKey :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match p with
    | .Local id =>
      (localPolyTys.find? (·.1 == id)).bind fun (_, pty) =>
        (evalNominalTyKey? T bundle env pty fuel').toOption
    | .Global declId _ _ =>
      (bundle.globals.find? (·.id == declId)).bind fun g =>
        (evalNominalTyKey? T bundle { tyArgs := [], constArgs := [], traitArgs := [] } g.ty fuel').toOption
    | .Deref _ pty =>
      (evalNominalTyKey? T bundle env pty fuel').toOption
    | .Field root field =>
      match root with
      | .Downcast innerRoot adtId variantIdx =>
        match placeNominalKey? T bundle env localPolyTys innerRoot fuel' with
        | some (.adt dId subNoms subConsts) =>
          if dId == adtId then adtFieldNominalKey? T bundle dId subNoms subConsts (some variantIdx) field
          else none
        | _ => none
      | _ =>
        match placeNominalKey? T bundle env localPolyTys root fuel' with
        | some (.adt dId subNoms subConsts) =>
          adtFieldNominalKey? T bundle dId subNoms subConsts none field
        | _ => none
    | .Index root _ =>
      match placeNominalKey? T bundle env localPolyTys root fuel' with
      | some (.array elem _) | some (.slice elem) => some elem
      | some .str => some (.int u8IntTy false)
      | _ => none
    | .Downcast root _ _ =>
      placeNominalKey? T bundle env localPolyTys root fuel'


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
  def tyHasSafePtr (ty : Ty) (fuel : Nat := 256) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ty with
      | .Ptr (.Ref _ _) | .Ptr (.Box _) => true
      | .PatternedPrim inner _ => tyHasSafePtr inner fuel'
      | .Tuple fs _ uf =>
        tyFieldListHasSafePtr fs fuel' || (match uf with | some u => tyHasSafePtr u fuel' | none => false)
      | .Array e _ | .Slice e => tyHasSafePtr e fuel'
      | .Enum ⟨entries⟩ _ _ _ _ => tyVariantListHasSafePtr entries fuel'
      | _ => false
  termination_by structural fuel

  def tyFieldListHasSafePtr (fs : List (Offset × Ty)) (fuel : Nat := 256) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match fs with
      | [] => false
      | (_, t) :: rest => tyHasSafePtr t fuel' || tyFieldListHasSafePtr rest fuel'
  termination_by structural fuel

  def tyVariantListHasSafePtr (vs : List (Int × Variant)) (fuel : Nat := 256) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match vs with
      | [] => false
      | (_, ⟨vty, _⟩) :: rest => tyHasSafePtr vty fuel' || tyVariantListHasSafePtr rest fuel'
  termination_by structural fuel
end

mutual
  def tyNeedsValidate (ty : Ty) (fuel : Nat := 256) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match ty with
      | .Bool => true
      | .PatternedPrim _ _ => true
      | .Ptr (.Ref _ _) | .Ptr (.Box _) | .Ptr .FnPtr | .Ptr (.VTablePtr _) => true
      | .Enum _ _ _ _ _ => true
      | .Tuple fs _ uf =>
        tyFieldListNeedsValidate fs fuel' || (match uf with | some u => tyNeedsValidate u fuel' | none => false)
      | .Array e c => c > 0 && tyNeedsValidate e fuel'
      | .Slice e => tyNeedsValidate e fuel'
      | .Int _ | .Ptr (.Raw _) | .Union _ _ _ _ | .TraitObject _ => false
  termination_by structural fuel

  def tyFieldListNeedsValidate (fs : List (Offset × Ty)) (fuel : Nat := 256) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match fs with
      | [] => false
      | (_, t) :: rest => tyNeedsValidate t fuel' || tyFieldListNeedsValidate rest fuel'
  termination_by structural fuel
end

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

def buildTraitsMap (bundle : PolyBundle) : SpecMap TraitName (SpecSet TraitMethodName) :=
  Id.run do
    let mut traitsMap : SpecMap TraitName (SpecSet TraitMethodName) := SpecMap.empty
    for td in bundle.traits.toList do
      let mut mset : SpecSet TraitMethodName := SpecSet.empty
      let slots := (td.vtableMethodSlots.getD (List.range td.methods.length)) ++
        (td.vtableMethodMap.map Prod.snd) ++ (td.superTraitSlots.map (·.1))
      for i in slots do
        mset := mset.insert ⟨mkName i⟩
      traitsMap := (traitsMap.insert ⟨mkName td.id⟩ mset).2
    return traitsMap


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


end MiniRust.Poly
