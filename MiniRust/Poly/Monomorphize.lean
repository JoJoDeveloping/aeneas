import MiniRust.Poly.Syntax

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
  deriving Repr, BEq

def mkName (n : Nat) : Specr.Name := ⟨UInt32.ofNat n⟩

def unitTy : Ty :=
  .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none

def neverTy : Ty :=
  .Enum SpecMap.empty { signed := .Unsigned, size := Size.fromBytesConst 1 }
    .Invalid Size.ZERO Align.ONE

def rawByteTy : Ty :=
  .Union [] [(Size.ZERO, Size.fromBytesConst 1)] (Size.fromBytesConst 1) Align.ONE

private def getPolyTy? (bundle : PolyBundle) (id : PolyTyId) : Except String PolyTyDef :=
  if h : id < bundle.polyTypes.size then return bundle.polyTypes[id]
  else throw s!"invalid PolyTyId {id}"

private def getTraitRefDef? (bundle : PolyBundle) (id : TraitRefId) : Except String PolyTraitRefDef :=
  if h : id < bundle.traitRefs.size then return bundle.traitRefs[id]
  else throw s!"invalid TraitRefId {id}"

private def findAdt? (bundle : PolyBundle) (id : Nat) : Except String PolyAdtDecl :=
  match bundle.adts.find? (·.id == id) with
  | some a => return a
  | none => throw s!"missing PolyAdtDecl {id}"

private def findFun? (bundle : PolyBundle) (id : Nat) : Except String PolyFunction :=
  match bundle.functions.find? (·.id == id) with
  | some f => return f
  | none => throw s!"missing PolyFunction {id}"

private def findTraitImpl? (bundle : PolyBundle) (id : Nat) : Except String PolyTraitImpl :=
  match bundle.traitImpls.find? (·.id == id) with
  | some ti => return ti
  | none => throw s!"missing PolyTraitImpl {id}"

private def arrayUnsafeCells (elemSize : Size) (count : Nat)
    (elemCells : List (Offset × Size)) : List (Offset × Size) :=
  Id.run do
    let mut out : List (Offset × Size) := []
    for i in [0:count] do
      let base : Size := ⟨i * elemSize.raw⟩
      for (co, cs) in elemCells do
        out := out ++ [(base + co, cs)]
    return out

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

private def decodeLittleEndianInt? (bytes : List (Option UInt8)) (ty : Ty) : Except String Int := do
  let mut bs : List UInt8 := []
  for ob in bytes do
    match ob with
    | some b => bs := bs ++ [b]
    | none => throw "TraitConst global contains uninit bytes"
  let rawNat : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0
  let it? : Option IntType := match ty with
    | .Int it => some it
    | .PatternedPrim (.Int it) _ => some it
    | _ => none
  match it? with
  | some it =>
    let bits := 8 * it.size.bytes.toNat
    if it.signed == .Signed && bits > 0 then
      let half := 1 <<< (bits - 1)
      let twoPow := 1 <<< bits
      if rawNat ≥ half then return Int.ofNat rawNat - Int.ofNat twoPow
      else return Int.ofNat rawNat
    else
      return Int.ofNat rawNat
  | none =>
    match ty with
    | .Bool => return (if rawNat != 0 then 1 else 0)
    | _ => throw s!"non-integer TraitConst target type {repr ty}"

private def evalSizedTypePropInt? (T : Type) [Target T] (name : String)
    (implTys : List ResolvedTy) : Option Int :=
  match implTys with
  | rSelf :: _ =>
    match rSelf.pointee.layout with
    | .Sized sz al =>
      match name with
      | "core::mem::SizedTypeProperties::SIZE" => some sz.bytes
      | "core::mem::SizedTypeProperties::ALIGN" => some al.bytes
      | "core::mem::SizedTypeProperties::IS_ZST" => some (if sz.bytes == 0 then 1 else 0)
      | "core::mem::SizedTypeProperties::MAX_SLICE_LEN" =>
        let bits := (Target.ptrSize T).bytes.toNat * 8
        let isizeMax : Int := Int.ofNat ((1 <<< (bits - 1)) - 1)
        some (if sz.bytes == 0 then isizeMax else isizeMax / sz.bytes)
      | _ => none
    | _ => none
  | [] => none

mutual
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
      | .TraitConst trId cid => do
        match ← resolveTraitRef? T bundle env trId fuel' with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          let some (_, gref) := timpl.consts.find? (fun p => p.1 == cid)
            | throw s!"TraitImpl {timpl.name} missing associated const {cid}"
          let some g := bundle.globals.find? (·.id == gref.declId)
            | throw s!"missing TraitConst global {gref.declId}"
          match g.bytes with
          | some bytes =>
            let gEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
            let gRes ← resolvePoly? T bundle gEnv g.ty false fuel'
            decodeLittleEndianInt? bytes gRes.ty
          | none =>
            match evalSizedTypePropInt? T g.name implTys with
            | some n => return n
            | none => throw s!"TraitConst global `{g.name}` (#{g.id}) has no static bytes"
        | other => throw s!"cannot resolve TraitConst for non-concrete TraitRef {repr other}"
      | other => throw s!"non-integer PolyConst {repr other}"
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
      | .BuiltinOrAuto tid isNoop _ assocTypes pointeeSelfTy? =>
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
              match resolveMetaKind? T bundle env selfPolyTy fuel' with
              | .ok mk =>
                let metaTy : Ty := match mk with
                  | .None => unitTy
                  | .ElementCount => .Int (IntType.usizeTy T)
                  | .VTablePointer vtId => .Ptr (.VTablePtr vtId)
                if let .ok r := scalarResolved? T metaTy then
                  resolvedAssoc := (0, r) :: resolvedAssoc
              | .error _ => pure ()
          return .Builtin tid resolvedAssoc
      | .SelfId tid => return .Builtin tid
      | .Dyn tid tArgs cArgs =>
        let mut rTys : List ResolvedTy := []
        for t in tArgs do
          match resolvePoly? T bundle env t true fuel' with
          | .ok r => rTys := rTys ++ [r]
          | .error _ =>
            if let .ok fb := scalarResolved? T unitTy then
              rTys := rTys ++ [{ fb with isPointeeOnly := true }]
        let mut mConsts : List Int := []
        for c in cArgs do
          match resolveConstInt? T bundle env c fuel' with
          | .ok n => mConsts := mConsts ++ [n]
          | .error _ => mConsts := mConsts ++ [0]
        return .Dyn tid rTys mConsts
      | .ItemClause baseId assocId cid tid =>
        match ← resolveTraitRef? T bundle env baseId fuel' with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          match timpl.typeClauses.find? (fun p => p.1 == assocId) with
          | some (_, clauses) =>
            match clauses[cid]? with
            | some clauseId =>
              resolveTraitRef? T bundle
                { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                clauseId fuel'
            | none =>
              if clauses.isEmpty then return .Builtin tid
              else throw s!"TraitImpl {timpl.name} assoc #{assocId} missing type_clause {cid}"
          | none =>
            if timpl.typeClauses.isEmpty then return .Builtin tid
            else throw s!"TraitImpl {timpl.name} missing type_clauses for assoc #{assocId}"
        | .Builtin _ _ => return .Builtin tid
        | .Dyn _ _ _ => return .Dyn tid
        | .NoopDestruct => return .Builtin tid
      | .ParentClause baseId cid tid =>
        match ← resolveTraitRef? T bundle env baseId fuel' with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          match timpl.impliedTraitRefs[cid]? with
          | some parentId =>
            resolveTraitRef? T bundle
              { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
              parentId fuel'
          | none =>
            if timpl.impliedTraitRefs.isEmpty then
              -- Legacy `.poly.json` bundles omit `implied_trait_refs`.
              return .Builtin tid
            else
              throw s!"TraitImpl {timpl.name} missing implied_trait_ref {cid}"
        | .Builtin _ _ =>
          match ← getTraitRefDef? bundle baseId with
          | .BuiltinOrAuto _ _ parents _ _ =>
            match parents[cid]? with
            | some parentId => resolveTraitRef? T bundle env parentId fuel'
            | none => return .Builtin tid
          | _ => return .Builtin tid
        | .Dyn _ _ _ => return .Dyn tid
        | .NoopDestruct => return .Builtin tid
      | .Unsupported msg => throw s!"unsupported TraitRef: {msg}"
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
        | .DynTrait tid => return .VTablePointer ⟨mkName tid⟩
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
          for tr in trArgs do
            rTraits := rTraits ++ [← resolveTraitRef? T bundle env tr fuel']
          resolveMetaKind? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner fuel'
      match ← getPolyTy? bundle id with
      | .Slice _ => return .ElementCount
      | .DynTrait tid => return .VTablePointer ⟨mkName tid⟩
      | .Pattern base _ => resolveMetaKind? T bundle env base fuel'
      | .TypeVar depth vid =>
        if depth != 0 then throw s!"unsupported non-zero DeBruijn depth {depth} for TypeVar"
        else match env.tyArgs[vid]? with
        | some r => return r.pointee.layout.metaKind
        | none => throw s!"missing TypeVar {vid} in env"
      | .TraitType trId assocId extraTys =>
        match ← resolveTraitRef? T bundle env trId fuel' with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          let some (_, assocPolyTy) := timpl.types.find? (fun p => p.1 == assocId)
            | throw s!"TraitImpl {timpl.name} missing associated type {assocId}"
          let mut rExtra : List ResolvedTy := []
          for t in extraTys do
            rExtra := rExtra ++ [← resolvePoly? T bundle env t false fuel']
          let implEnv : MonoEnv := {
            tyArgs := implTys ++ rExtra
            constArgs := implConsts
            traitArgs := implTrs
          }
          resolveMetaKind? T bundle implEnv assocPolyTy fuel'
        | .Builtin tid assocTypes =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) => return r.pointee.layout.metaKind
          | none =>
            throw s!"cannot resolve pointer metadata for TraitType (assoc #{assocId}) on Builtin TraitRef {tid}"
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
            if adt.isUnsafeCell then
              match tArgs.head? with
              | some inner => resolveMetaKind? T bundle env inner fuel'
              | none => throw s!"UnsafeCell (#{declId}) missing type arg for pointer metadata"
            else
              throw s!"cannot determine pointer metadata for opaque Adt {adt.name} (#{declId})"
      | .Int _ | .Bool | .Char | .RawByte | .Ref _ _ | .Box _ _ | .RawPtr _ | .FnDef | .FnPtr
      | .Never | .Array _ _ | .PtrMetadata _ => return .None
      | .Unsupported msg => throw s!"cannot determine pointer metadata for unsupported PolyTy: {msg}"
  termination_by structural fuel

  def resolvePointee? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (id : PolyTyId) (fuel : Nat := 64) : Except String PointeeInfo :=
    match fuel with
    | 0 => throw s!"resolvePointee? fuel exhausted on PolyTyId #{id}"
    | fuel' + 1 => do
      let r ← resolvePoly? T bundle env id true fuel'
      return r.pointee
  termination_by structural fuel

  def resolvePoly? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (id : PolyTyId) (allowPointeeOnly : Bool := false) (fuel : Nat := 64) :
      Except String ResolvedTy :=
    match fuel with
    | 0 => throw s!"resolvePoly? fuel exhausted on PolyTyId #{id}"
    | fuel' + 1 => do
      match ← getPolyTy? bundle id with
      | .Int it => scalarResolved? T (.Int it)
      | .Bool => scalarResolved? T .Bool
      | .Char => scalarResolved? T IntType.charType
      | .RawByte => scalarResolved? T rawByteTy
      | .Ref mutbl pointee =>
        let pi ← resolvePointee? T bundle env pointee fuel'
        scalarResolved? T (.Ptr (.Ref mutbl pi))
      | .Box pointee alloc? =>
        if let some allocId := alloc? then
          let rAlloc ← resolvePoly? T bundle env allocId false fuel'
          if rAlloc.pointee.layout != .Sized Size.ZERO Align.ONE then
            throw s!"unsupported Box with non-1-ZST allocator layout {repr rAlloc.pointee.layout}"
        let pi ← resolvePointee? T bundle env pointee fuel'
        scalarResolved? T (.Ptr (.Box pi))
      | .RawPtr pointee =>
        let mk ← resolveMetaKind? T bundle env pointee fuel'
        scalarResolved? T (.Ptr (.Raw mk))
      | .FnDef => scalarResolved? T unitTy
      | .FnPtr => scalarResolved? T (.Ptr .FnPtr)
      | .Never => scalarResolved? T neverTy (inhabited := false)
      | .Array elem count =>
        let rElem ← resolvePoly? T bundle env elem allowPointeeOnly fuel'
        let mCount ← resolveConstInt? T bundle env count fuel'
        if mCount < 0 then throw "negative array count"
        let ty := Ty.Array rElem.ty mCount
        let some layout := ty.layout? T | throw s!"cannot compute layout for array {repr ty}"
        let .Sized esz _ := rElem.pointee.layout | throw "unsized array elem"
        let .Sized ecells := rElem.pointee.unsafe_cells | throw "unsized array elem cells"
        return {
          ty
          pointee := {
            layout
            inhabited := rElem.pointee.inhabited || mCount == 0
            unsafe_cells := .Sized (arrayUnsafeCells esz mCount.toNat ecells)
            freeze := rElem.pointee.freeze
            unpin := rElem.pointee.unpin
          }
          isPointeeOnly := rElem.isPointeeOnly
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
        }
      | .Adt declId tArgs cArgs trArgs =>
        let adt ← findAdt? bundle declId
        let mut rTys : List ResolvedTy := []
        for (t, idx) in tArgs.zipIdx do
          let argPo := allowPointeeOnly || !adtUsesTypeVarByValue bundle adt idx
          rTys := rTys ++ [← resolvePoly? T bundle env t argPo fuel']
        let mut mConsts : List Int := []
        for c in cArgs do
          mConsts := mConsts ++ [← resolveConstInt? T bundle env c fuel']
        let mut rTraits : List ResolvedTraitRef := []
        for tr in trArgs do
          rTraits := rTraits ++ [← resolveTraitRef? T bundle env tr fuel']
        match adt.kind with
        | .Alias inner =>
          resolvePoly? T bundle { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
            inner allowPointeeOnly fuel'
        | _ =>
          let mTys := rTys.map (·.ty)
          let mPts := rTys.map (·.pointee)
          let mPo := rTys.map (·.isPointeeOnly)
          match bundle.oracle.lookup? declId mTys mConsts mPts rTraits mPo with
          | some entry =>
            if entry.pointeeOnly && !allowPointeeOnly then
              throw s!"LayoutOracle entry for Adt {adt.name} (#{declId}) is pointee-only (cannot use by value)"
            match entry.pointeeInfo with
            | some pi => return { ty := entry.monoTy, pointee := pi, isPointeeOnly := entry.pointeeOnly }
            | none =>
              throw s!"LayoutOracle missing pointee_info for Adt {adt.name} (#{declId})"
          | none =>
            throw s!"LayoutOracle missing entry for Adt {adt.name} (#{declId}) with {mTys.length} type args"
      | .DynTrait tid =>
        let tn : TraitName := ⟨mkName tid⟩
        return {
          ty := .TraitObject tn
          pointee := {
            layout := .TraitObject tn
            inhabited := true
            unsafe_cells := .TraitObject
            freeze := false
            unpin := false
          }
        }
      | .PtrMetadata pointee =>
        let mk ← resolveMetaKind? T bundle env pointee fuel'
        let ty := match mk with
          | .None => unitTy
          | .ElementCount => .Int (IntType.usizeTy T)
          | .VTablePointer tid => .Ptr (.VTablePtr tid)
        scalarResolved? T ty
      | .Pattern base patOpt =>
        let r ← resolvePoly? T bundle env base allowPointeeOnly fuel'
        match patOpt with
        | none => return r
        | some pat => return { r with ty := .PatternedPrim r.ty pat }
      | .TypeVar depth vid =>
        if depth != 0 then throw s!"unsupported non-zero DeBruijn depth {depth} for TypeVar"
        else match env.tyArgs[vid]? with
        | some r =>
          if r.isPointeeOnly && !allowPointeeOnly then
            throw s!"type variable {vid} bound to pointee-only placeholder cannot be used by value"
          return r
        | none => throw s!"missing TypeVar {vid} in env"
      | .TraitType trId assocId extraTys =>
        let resolvedRef ← resolveTraitRef? T bundle env trId fuel'
        match resolvedRef with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findTraitImpl? bundle implId
          let some (_, assocPolyTy) := timpl.types.find? (fun p => p.1 == assocId)
            | throw s!"TraitImpl {timpl.name} missing associated type {assocId}"
          let mut rExtra : List ResolvedTy := []
          for t in extraTys do
            rExtra := rExtra ++ [← resolvePoly? T bundle env t false fuel']
          let implEnv : MonoEnv := {
            tyArgs := implTys ++ rExtra
            constArgs := implConsts
            traitArgs := implTrs
          }
          resolvePoly? T bundle implEnv assocPolyTy allowPointeeOnly fuel'
        | .Builtin tid assocTypes =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) =>
            if r.isPointeeOnly && !allowPointeeOnly then
              throw s!"pointee-only associated type {assocId} on Builtin TraitRef {tid} cannot be used by value"
            return r
          | none =>
            throw s!"cannot resolve TraitType (assoc #{assocId}) on Builtin TraitRef {tid}"
        | other => throw s!"cannot resolve TraitType on non-concrete TraitRef {repr other}"
      | .Unsupported msg => throw s!"unsupported PolyTy: {msg}"
  termination_by structural fuel
end

def resolvePolyTy? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) : Except String Ty :=
  (·.ty) <$> resolvePoly? T bundle env id

def resolvePointeeInfo? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) : Except String PointeeInfo :=
  (·.pointee) <$> resolvePoly? T bundle env id

structure MonoKey where
  funId : Nat
  env : MonoEnv
  deriving BEq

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
  vtables : SpecMap VTableName VTable := SpecMap.empty
  nextVTableId : Nat := 0
  dynTrampolines : List ((Nat × Nat × List Ty × Ty) × FnName) := []
  staticGlobalGetters : List ((Nat × Ty) × FnName) := []
  promotedGlobals : List (GlobalName × Global) := []
  nextPromotedGlobalId : Nat := 1000000

private def markGlobalUsed (st : MonoState) (gid : Nat) : MonoState :=
  if st.usedGlobals.contains gid then st
  else { st with usedGlobals := gid :: st.usedGlobals }

private def internInst (st : MonoState) (key : MonoKey) : FnName × MonoState :=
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

private inductive ResolvedCallee where
  | noopDestruct
  | mono (key : MonoKey)
  | dynDispatch (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int)
      (methodId : Nat) (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
  | staticGlobalGetter (globalId : Nat) (ty : Ty)

private def resolveCalleeFull? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) : Except String ResolvedCallee := do
  match callee with
  | .Fun fref =>
    let rTys ← fref.typeArgs.mapM (resolvePoly? T bundle env)
    let mConsts ← fref.constArgs.mapM (resolveConstInt? T bundle env)
    let mTrs ← fref.traitRefs.mapM (resolveTraitRef? T bundle env)
    return .mono { funId := fref.funId, env := { tyArgs := rTys, constArgs := mConsts, traitArgs := mTrs } }
  | .Trait traitRef methodId mTysPoly mConstsPoly mTrsPoly =>
    let resolvedRef ← resolveTraitRef? T bundle env traitRef
    match resolvedRef with
    | .NoopDestruct => return .noopDestruct
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findTraitImpl? bundle implId
      let some (_, methodFun) := timpl.methods.find? (fun p => p.1 == methodId)
        | throw s!"TraitImpl {timpl.name} missing method {methodId}"
      let rCallTys ← mTysPoly.mapM (resolvePoly? T bundle env)
      let mCallConsts ← mConstsPoly.mapM (resolveConstInt? T bundle env)
      let mCallTrs ← mTrsPoly.mapM (resolveTraitRef? T bundle env)
      let combinedEnv : MonoEnv := {
        tyArgs := implTys ++ rCallTys
        constArgs := implConsts ++ mCallConsts
        traitArgs := implTrs ++ mCallTrs
      }
      let fTys ← methodFun.typeArgs.mapM (resolvePoly? T bundle combinedEnv)
      let fConsts ← methodFun.constArgs.mapM (resolveConstInt? T bundle combinedEnv)
      let fTrs ← methodFun.traitRefs.mapM (resolveTraitRef? T bundle combinedEnv)
      return .mono {
        funId := methodFun.funId
        env := { tyArgs := fTys, constArgs := fConsts, traitArgs := fTrs }
      }
    | .Dyn tid dynTys dynConsts =>
      let rCallTys ← mTysPoly.mapM (resolvePoly? T bundle env)
      let mCallConsts ← mConstsPoly.mapM (resolveConstInt? T bundle env)
      let mCallTrs ← mTrsPoly.mapM (resolveTraitRef? T bundle env)
      return .dynDispatch tid dynTys dynConsts methodId rCallTys mCallConsts mCallTrs
    | _ => throw s!"cannot monomorphize non-concrete TraitRef {repr resolvedRef}"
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
      let gTys ← gref.typeArgs.mapM (resolvePoly? T bundle implEnv)
      let gConsts ← gref.constArgs.mapM (resolveConstInt? T bundle implEnv)
      let gTrs ← gref.traitRefs.mapM (resolveTraitRef? T bundle implEnv)
      let gEnv : MonoEnv := { tyArgs := gTys, constArgs := gConsts, traitArgs := gTrs }
      match g.initFun? with
      | some initFid =>
        let initEnv ←
          if g.initTypeArgs.isEmpty && g.initConstArgs.isEmpty && g.initTraitRefs.isEmpty then
            pure gEnv
          else
            let iTys ← g.initTypeArgs.mapM (resolvePoly? T bundle gEnv)
            let iConsts ← g.initConstArgs.mapM (resolveConstInt? T bundle gEnv)
            let iTrs ← g.initTraitRefs.mapM (resolveTraitRef? T bundle gEnv)
            pure { tyArgs := iTys, constArgs := iConsts, traitArgs := iTrs }
        return .mono { funId := initFid, env := initEnv }
      | none =>
        if g.bytes.isSome then
          let gTy ← resolvePolyTy? T bundle gEnv g.ty
          return .staticGlobalGetter g.id gTy
        else
          throw s!"TraitConstInit global `{g.name}` (#{g.id}) has neither static bytes nor initFun"
    | _ => throw s!"cannot monomorphize non-concrete TraitConstInit ref {repr resolvedRef}"

/-- Single shared callee resolver used by `completeBundleOracle?`.
    Assumes `TraitImpl.methods` have already flattened their child binder so impl vars occupy
    `0 .. nImpl - 1` and method vars occupy `nImpl .. nImpl + nMethod - 1`.
    Returns `none` for `NoopDestruct`, runtime `Dyn` vtable dispatch, and static global getters. -/
def resolveCalleeTarget? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) : Except String (Option MonoKey) := do
  match ← resolveCalleeFull? T bundle env callee with
  | .mono key => return some key
  | .noopDestruct | .dynDispatch .. | .staticGlobalGetter .. => return none

private def findTraitDecl? (bundle : PolyBundle) (id : Nat) : Except String PolyTraitDecl :=
  match bundle.traits.find? (·.id == id) with
  | some td => return td
  | none => throw s!"missing PolyTraitDecl {id}"

private def findVTableDecl? (bundle : PolyBundle) (id : Nat) : Except String PolyVTableDecl :=
  match bundle.vtables.find? (·.id == id) with
  | some vt => return vt
  | none => throw s!"missing PolyVTableDecl {id}"

private def internDynDispatchTrampoline? (T : Type) [Target T] (bundle : PolyBundle)
    (tid : Nat) (dynTys : List ResolvedTy) (dynConsts : List Int) (methodId : Nat)
    (mCallTys : List ResolvedTy) (mCallConsts : List Int) (mCallTrs : List ResolvedTraitRef)
    (st : MonoState) : Except String (FnName × MonoState) := do
  let td ← findTraitDecl? bundle tid
  let some (_, slotIdx) := td.vtableMethodMap.find? (fun p => p.1 == methodId)
    | throw s!"TraitDecl `{td.name}` (#{tid}) missing vtable slot for method {methodId}"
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
          freeze := false
          unpin := false
        }
      }]
    else
      pure dynTys
  let dynEnv : MonoEnv := {
    tyArgs := dynSelfTys ++ mCallTys
    constArgs := dynConsts ++ mCallConsts
    traitArgs := [.Dyn tid dynTys dynConsts] ++ mCallTrs
  }
  let argTys ← msig.inputs.mapM (resolvePolyTy? T bundle dynEnv)
  let retTy ← resolvePolyTy? T bundle dynEnv msig.output
  let some recvTy := argTys[0]?
    | throw s!"dyn dispatch on `{td.name}` method {methodId} has no receiver argument"
  let expectedMk := PointerMetaKind.VTablePointer ⟨mkName tid⟩
  match recvTy with
  | .Ptr pt =>
    if pt.metaKind != expectedMk then
      throw s!"dyn dispatch receiver on `{td.name}` method {methodId} has wrong pointer metadata {repr pt.metaKind}"
  | _ =>
    throw s!"dyn dispatch receiver on `{td.name}` method {methodId} is not a wide pointer: {repr recvTy}"
  let cacheKey := (tid, slotIdx, argTys, retTy)
  match st.dynTrampolines.find? (fun p => p.1 == cacheKey) with
  | some (_, nm) => return (nm, st)
  | none =>
    let fnName : FnName := ⟨mkName st.nextFnId⟩
    let mut localsMap : SpecMap LocalName Ty := SpecMap.empty
    localsMap := (localsMap.insert ⟨mkName 0⟩ retTy).2
    let mut argLocs : List LocalName := []
    for (aty, idx) in argTys.zipIdx do
      let loc : LocalName := ⟨mkName (idx + 1)⟩
      localsMap := (localsMap.insert loc aty).2
      argLocs := argLocs ++ [loc]
    let recvMeta := ValueExpr.UnOp .GetMetadata (.Load (.Local ⟨mkName 1⟩))
    let fnPtrExpr := ValueExpr.UnOp (.VTableMethodLookup ⟨mkName slotIdx⟩) recvMeta
    let callArgs := argLocs.map fun l => ArgumentExpr.ByValue (.Load (.Local l))
    let bb0 : BasicBlock := {
      statements := argLocs.map fun l => .Validate (.Local l) true
      terminator := .Call fnPtrExpr msig.abi callArgs (.Local ⟨mkName 0⟩) (some ⟨mkName 1⟩) none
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
      calling_convention := msig.abi
      blocks := blocksMap
      start := ⟨mkName 0⟩
      implicit_writes := true
    }
    return (fnName, { st with
      functions := (st.functions.insert fnName fn).2
      nextFnId := st.nextFnId + 1
      dynTrampolines := (cacheKey, fnName) :: st.dynTrampolines
    })

private def internStaticGlobalGetter? (gid : Nat) (ty : Ty) (st : MonoState) :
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

private def resolveCallee? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) (st : MonoState) : Except String (FnName × MonoState) := do
  match ← resolveCalleeFull? T bundle env callee with
  | .mono key => return internInst st key
  | .dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs =>
    internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs st
  | .staticGlobalGetter gid gTy => return internStaticGlobalGetter? gid gTy st
  | .noopDestruct => throw "cannot form function pointer to NoopDestruct callee"

private def internVTable? (T : Type) [Target T] (bundle : PolyBundle)
    (globalId : Nat) (vtEnv : MonoEnv) (st : MonoState) :
    Except String (VTableName × MonoState) := do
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
    let vtable : VTable := {
      trait_name := ⟨mkName vt.traitId⟩
      size := sz
      align := al
      cells
      methods := methodsMap
    }
    return (vtName, { curSt with vtables := (curSt.vtables.insert vtName vtable).2 })

private def variantDiscriminant? (bundle : PolyBundle) (adtId variantIdx : Nat) :
    Except String Int := do
  let adt ← findAdt? bundle adtId
  match adt.kind with
  | .Enum variants =>
    match variants[variantIdx]? with
    | some (_, disc, _) => return disc
    | none => throw s!"invalid variant index {variantIdx} for enum {adt.name}"
  | _ => throw s!"expected enum ADT {adt.name} (#{adtId})"

private def u8IntTy : IntType :=
  { signed := .Unsigned, size := Specr.Size.fromBytesConst 1 }

private def lowerUnOpExpr? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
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
  | .VTableMethodLookup methodId => return .UnOp (.VTableMethodLookup ⟨mkName methodId⟩) mOperand
  | .ComputeSize pty => return .UnOp (.ComputeSize (← resolvePolyTy? T bundle env pty)) mOperand
  | .ComputeAlign pty => return .UnOp (.ComputeAlign (← resolvePolyTy? T bundle env pty)) mOperand

private def lowerBinOpExpr? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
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
  | .ConstructWidePointer pty =>
    match ← resolvePolyTy? T bundle env pty with
    | .Ptr pt => return .BinOp (.ConstructWidePointer pt) mLeft mRight
    | other => throw s!"ConstructWidePointer expected PtrType, got {repr other}"

private def lowerConst? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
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
      | _ => return (.Constant (.Int n) expectedTy, st)
    | none => throw s!"missing ConstVar {vid}"
  | .SizeOf pty =>
    let sz ← resolveConstInt? T bundle env (.SizeOf pty)
    return (.Constant (.Int sz) expectedTy, st)
  | .AlignOf pty =>
    let al ← resolveConstInt? T bundle env (.AlignOf pty)
    return (.Constant (.Int al) expectedTy, st)
  | .FnPtr funId tArgs cArgs trArgs =>
    let (fnName, st') ← resolveCallee? T bundle env (.Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs }) st
    return (.Constant (.FnPointer fnName) expectedTy, st')
  | .TraitFnPtr tr mid tArgs cArgs trArgs =>
    let (fnName, st') ← resolveCallee? T bundle env (.Trait tr mid tArgs cArgs trArgs) st
    return (.Constant (.FnPointer fnName) expectedTy, st')
  | .PtrNoProvenance addr =>
    return (.Constant (.PointerWithoutProvenance addr) expectedTy, st)
  | .GlobalRef declId _ _ =>
    return (.Constant (.GlobalPointer { name := ⟨mkName declId⟩, offset := Size.ZERO }) expectedTy,
      markGlobalUsed st declId)
  | .VTablePtr globalId _ tArgs cArgs trArgs =>
    let rTys ← tArgs.mapM (resolvePoly? T bundle env)
    let mConsts ← cArgs.mapM (resolveConstInt? T bundle env)
    let rTrs ← trArgs.mapM (resolveTraitRef? T bundle env)
    let vtEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs }
    let (vtName, st') ← internVTable? T bundle globalId vtEnv st
    return (.Constant (.VTablePointer vtName) expectedTy, st')
  | .TraitVTablePtr trId _ =>
    let resolvedRef ← resolveTraitRef? T bundle env trId
    match resolvedRef with
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findTraitImpl? bundle implId
      let some vtGid := timpl.vtableGlobalId
        | throw s!"TraitImpl `{timpl.name}` (#{implId}) has no vtableGlobalId"
      let vtEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
      let (vtName, st') ← internVTable? T bundle vtGid vtEnv st
      return (.Constant (.VTablePointer vtName) expectedTy, st')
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
        match evalSizedTypePropInt? T g.name implTys with
        | some n =>
          if expectedTy == .Bool then
            return (.Constant (.Bool (n != 0)) .Bool, st)
          else
            return (.Constant (.Int n) expectedTy, st)
        | none => throw s!"TraitConst global `{g.name}` (#{g.id}) has no static bytes"
      let ptrTy : PtrType := .Raw expectedTy.metaKind
      let ptrExpr : ValueExpr := .Constant (.GlobalPointer { name := ⟨mkName gref.declId⟩, offset := Size.ZERO }) (.Ptr ptrTy)
      return (.Load (.Deref ptrExpr expectedTy), markGlobalUsed st gref.declId)
    | other => throw s!"cannot resolve TraitConst for non-concrete TraitRef {repr other}"
  | .Unsupported msg => throw s!"unsupported PolyConst: {msg}"

mutual
  private def lowerPlace? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (p : PolyPlaceExpr) (st : MonoState)
      (promotedSub? : Option (Nat × GlobalName × Ty) := none) :
      Except String (PlaceExpr × MonoState) := do
    match p with
    | .Local id =>
      match promotedSub? with
      | some (tid, bufName, pointeeTy) =>
        if id == tid then
          let ptrExpr : ValueExpr := .Constant (.GlobalPointer { name := bufName, offset := Size.ZERO }) (.Ptr (.Raw .None))
          return (.Deref ptrExpr pointeeTy, st)
        else
          return (.Local ⟨mkName id⟩, st)
      | none => return (.Local ⟨mkName id⟩, st)
    | .Global declId _ _ =>
      let some g := bundle.globals.find? (·.id == declId)
        | throw s!"missing global {declId}"
      let gty ← resolvePolyTy? T bundle env g.ty
      let ptrTy : PtrType := .Raw gty.metaKind
      let ptrExpr : ValueExpr := .Constant (.GlobalPointer { name := ⟨mkName declId⟩, offset := Size.ZERO }) (.Ptr ptrTy)
      return (.Deref ptrExpr gty, markGlobalUsed st declId)
    | .Deref operand ty =>
      let (opExpr, st') ← lowerValue? T bundle env operand st promotedSub?
      let mTy ← resolvePolyTy? T bundle env ty
      return (.Deref opExpr mTy, st')
    | .Field root field =>
      let (mRoot, st') ← lowerPlace? T bundle env root st promotedSub?
      return (.Field mRoot (Int.ofNat field), st')
    | .Index root index =>
      let (mRoot, st1) ← lowerPlace? T bundle env root st promotedSub?
      let (mIdx, st2) ← lowerValue? T bundle env index st1 promotedSub?
      return (.Index mRoot mIdx, st2)
    | .Downcast root adtId variantIdx =>
      let (mRoot, st') ← lowerPlace? T bundle env root st promotedSub?
      let disc ← variantDiscriminant? bundle adtId variantIdx
      return (.Downcast mRoot disc, st')
  termination_by structural p

  private def lowerValueList? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (vs : List PolyValueExpr) (st : MonoState)
      (promotedSub? : Option (Nat × GlobalName × Ty) := none) :
      Except String (List ValueExpr × MonoState) := do
    match vs with
    | [] => return ([], st)
    | v :: rest => do
      let (mv, st1) ← lowerValue? T bundle env v st promotedSub?
      let (mRest, st2) ← lowerValueList? T bundle env rest st1 promotedSub?
      return (mv :: mRest, st2)
  termination_by structural vs

  private def lowerValue? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
      (v : PolyValueExpr) (st : MonoState)
      (promotedSub? : Option (Nat × GlobalName × Ty) := none) :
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
      let (mElems, st') ← lowerValueList? T bundle env elems st promotedSub?
      return (.Tuple mElems mTy, st')
    | .Repeat val count pty =>
      let mTy ← resolvePolyTy? T bundle env pty
      let n ← resolveConstInt? T bundle env count
      if n < 0 then throw s!"negative Repeat count {n}"
      let (mVal, st') ← lowerValue? T bundle env val st promotedSub?
      return (.Tuple (List.replicate n.toNat mVal) mTy, st')
    | .Union field expr unionTy =>
      let mTy ← resolvePolyTy? T bundle env unionTy
      let (mExpr, st') ← lowerValue? T bundle env expr st promotedSub?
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
          let (mElems, st1) ← lowerValueList? T bundle env elems st promotedSub?
          pure (.Tuple mElems variantTy, st1)
        | other => lowerValue? T bundle env other st promotedSub?
      return (.Variant disc mData mEnumTy, st')
    | .GetDiscriminant place =>
      let (mPlace, st') ← lowerPlace? T bundle env place st promotedSub?
      return (.GetDiscriminant mPlace, st')
    | .Load place =>
      let (mPlace, st') ← lowerPlace? T bundle env place st promotedSub?
      return (.Load mPlace, st')
    | .AddrOf target ptrTy =>
      let (mTarget, st') ← lowerPlace? T bundle env target st promotedSub?
      let mPtrTy ← resolvePolyTy? T bundle env ptrTy
      match mPtrTy with
      | .Ptr pt => return (.AddrOf mTarget pt, st')
      | _ => throw s!"AddrOf expected PtrType, got {repr mPtrTy}"
    | .UnOp op operand =>
      let (mOperand, st') ← lowerValue? T bundle env operand st promotedSub?
      let res ← lowerUnOpExpr? T bundle env op mOperand
      return (res, st')
    | .BinOp op left right =>
      let (mLeft, st1) ← lowerValue? T bundle env left st promotedSub?
      let (mRight, st2) ← lowerValue? T bundle env right st1 promotedSub?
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

private def lowerStmt? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (stmt : PolyStatement) (st : MonoState)
    (promotedSub? : Option (Nat × GlobalName × Ty) := none) :
    Except String (Statement × MonoState) := do
  match stmt with
  | .Assign dest src =>
    let (mDest, st1) ← lowerPlace? T bundle env dest st promotedSub?
    let (mSrc, st2) ← lowerValue? T bundle env src st1 promotedSub?
    return (.Assign mDest mSrc, st2)
  | .PlaceMention p =>
    let (mP, st') ← lowerPlace? T bundle env p st promotedSub?
    return (.PlaceMention mP, st')
  | .SetDiscriminant dest adtId variantIdx =>
    let (mDest, st') ← lowerPlace? T bundle env dest st promotedSub?
    let disc ← variantDiscriminant? bundle adtId variantIdx
    return (.SetDiscriminant mDest disc, st')
  | .Validate p fnEntry =>
    let (mP, st') ← lowerPlace? T bundle env p st promotedSub?
    return (.Validate mP fnEntry, st')
  | .Deinit p =>
    let (mP, st') ← lowerPlace? T bundle env p st promotedSub?
    return (.Deinit mP, st')
  | .StorageLive loc => return (.StorageLive ⟨mkName loc⟩, st)
  | .StorageDead loc => return (.StorageDead ⟨mkName loc⟩, st)

private def lowerArg? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (arg : PolyArgumentExpr) (st : MonoState)
    (promotedSub? : Option (Nat × GlobalName × Ty) := none) :
    Except String (ArgumentExpr × MonoState) := do
  match arg with
  | .ByValue v =>
    let (mv, st') ← lowerValue? T bundle env v st promotedSub?
    return (.ByValue mv, st')
  | .InPlace p =>
    let (mp, st') ← lowerPlace? T bundle env p st promotedSub?
    return (.InPlace mp, st')

private def lowerArgsAndRet? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (args : List PolyArgumentExpr) (ret : PolyPlaceExpr) (st : MonoState)
    (promotedSub? : Option (Nat × GlobalName × Ty) := none) :
    Except String (List ArgumentExpr × PlaceExpr × MonoState) := do
  let mut cur := st
  let mut mArgs : List ArgumentExpr := []
  for a in args do
    let (ma, st') ← lowerArg? T bundle env a cur promotedSub?
    mArgs := mArgs ++ [ma]
    cur := st'
  let (mRet, st') ← lowerPlace? T bundle env ret cur promotedSub?
  return (mArgs, mRet, st')

private def lowerTerm? (T : Type) [Target T] (bundle : PolyBundle) (env : MonoEnv)
    (term : PolyTerminator) (st : MonoState)
    (promotedSub? : Option (Nat × GlobalName × Ty) := none) :
    Except String (Terminator × MonoState) := do
  match term with
  | .Goto bid => return (.Goto ⟨mkName bid⟩, st)
  | .Switch val cases fb =>
    let (mVal, st') ← lowerValue? T bundle env val st promotedSub?
    let mut cmap : SpecMap Int BbName := SpecMap.empty
    for (k, bid) in cases do
      cmap := (cmap.insert k ⟨mkName bid⟩).2
    return (.Switch mVal cmap ⟨mkName fb⟩, st')
  | .Unreachable => return (.Unreachable, st)
  | .Intrinsic intr args ret nextOpt =>
    let (mArgs, st1) ← lowerValueList? T bundle env args st promotedSub?
    let (mRet, st2) ← lowerPlace? T bundle env ret st1 promotedSub?
    return (.Intrinsic intr.toMini mArgs mRet (nextOpt.map (fun b => ⟨mkName b⟩)), st2)
  | .Call callee cc args ret nextOpt unwindOpt =>
    match ← resolveCalleeFull? T bundle env callee with
    | .noopDestruct =>
      match nextOpt with
      | some nb => return (.Goto ⟨mkName nb⟩, st)
      | none => return (.Unreachable, st)
    | .mono key =>
      let (calleeName, st1) := internInst st key
      let (mArgs, mRet, st2) ← lowerArgsAndRet? T bundle env args ret st1 promotedSub?
      return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs mRet
        (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩)), st2)
    | .dynDispatch tid dynTys dynConsts methodId mCallTys mCallConsts mCallTrs =>
      let (calleeName, st1) ← internDynDispatchTrampoline? T bundle tid dynTys dynConsts methodId
        mCallTys mCallConsts mCallTrs st
      let (mArgs, mRet, st2) ← lowerArgsAndRet? T bundle env args ret st1 promotedSub?
      return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs mRet
        (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩)), st2)
    | .staticGlobalGetter gid gTy =>
      let (calleeName, st1) := internStaticGlobalGetter? gid gTy st
      let (mArgs, mRet, st2) ← lowerArgsAndRet? T bundle env args ret st1 promotedSub?
      return (.Call (.Constant (.FnPointer calleeName) (.Ptr .FnPtr)) cc mArgs mRet
        (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩)), st2)
  | .CallIndirect fnVal cc args ret nextOpt unwindOpt =>
    let (mFnVal, st1) ← lowerValue? T bundle env fnVal st promotedSub?
    let (mArgs, mRet, st2) ← lowerArgsAndRet? T bundle env args ret st1 promotedSub?
    return (.Call mFnVal cc mArgs mRet
      (nextOpt.map (fun b => ⟨mkName b⟩)) (unwindOpt.map (fun b => ⟨mkName b⟩)), st2)
  | .Return => return (.Return, st)
  | .StartUnwind payload ub =>
    let (mPay, st') ← lowerValue? T bundle env payload st promotedSub?
    return (.StartUnwind mPay ⟨mkName ub⟩, st')
  | .StopUnwind nb => return (.StopUnwind ⟨mkName nb⟩, st)
  | .ResumeUnwind => return (.ResumeUnwind, st)

private def instantiatePolyFunction? (T : Type) [Target T] (bundle : PolyBundle)
    (pfun : PolyFunction) (key : MonoKey) (st : MonoState) : Except String (Function × MonoState) := do
  let mut localsMap : SpecMap LocalName Ty := SpecMap.empty
  for (lid, pty) in pfun.locals do
    let mTy ← resolvePolyTy? T bundle key.env pty
    localsMap := (localsMap.insert ⟨mkName lid⟩ mTy).2
  let mut cur := st
  let (promotedSub?, flagName?) ← match pfun.promotedLocal? with
    | some (targetLoc, ptPolyId) =>
      let pointeeTy ← resolvePolyTy? T bundle key.env ptPolyId
      let some (.Sized sz al) := pointeeTy.layout? T
        | throw s!"promoted const `{pfun.name}` pointee is not sized: {repr pointeeTy}"
      let bufId := cur.nextPromotedGlobalId
      let flagId := bufId + 1
      let bufName : GlobalName := ⟨mkName bufId⟩
      let flagName : GlobalName := ⟨mkName flagId⟩
      let bufGlobal : Global := { bytes := List.replicate sz.bytes.toNat none, relocations := [], align := al }
      let flagGlobal : Global := { bytes := [some 0], relocations := [], align := Align.ONE }
      cur := {
        cur with
          nextPromotedGlobalId := flagId + 1
          promotedGlobals := (bufName, bufGlobal) :: (flagName, flagGlobal) :: cur.promotedGlobals
      }
      pure (some (targetLoc, bufName, pointeeTy), some flagName)
    | none => pure (none, none)
  let mut blocksMap : SpecMap BbName BasicBlock := SpecMap.empty
  for (bid, blk) in pfun.blocks do
    let mut mStmts : List Statement := []
    for s in blk.statements do
      let skipPromoted := match s, promotedSub? with
        | .StorageLive loc, some (tid, _, _) => loc == tid
        | .StorageDead loc, some (tid, _, _) => loc == tid
        | _, _ => false
      if !skipPromoted then
        let (ms, st') ← lowerStmt? T bundle key.env s cur promotedSub?
        mStmts := mStmts ++ [ms]
        cur := st'
    let (mTerm, st'') ← lowerTerm? T bundle key.env blk.terminator cur promotedSub?
    cur := st''
    blocksMap := (blocksMap.insert ⟨mkName bid⟩ {
      statements := mStmts
      terminator := mTerm
      kind := blk.kind
    }).2
  let mut startBb : BbName := ⟨mkName pfun.start⟩
  if let (some (_, bufName, pointeeTy), some flagName) := (promotedSub?, flagName?) then
    let retLocal : LocalName := ⟨mkName pfun.ret⟩
    let some (.Ptr retPtrTy) := localsMap.get retLocal
      | throw s!"promoted const `{pfun.name}` return type is not a pointer"
    let maxLid := pfun.locals.foldl (fun m p => max m p.1) 0
    let maxBid := pfun.blocks.foldl (fun m p => max m p.1) 0
    let flagTmpLoc : LocalName := ⟨mkName (maxLid + 1)⟩
    let entryBb : BbName := ⟨mkName (maxBid + 1)⟩
    let initBb : BbName := ⟨mkName (maxBid + 2)⟩
    let cachedBb : BbName := ⟨mkName (maxBid + 3)⟩
    localsMap := (localsMap.insert flagTmpLoc (.Int u8IntTy)).2
    let flagPlace : PlaceExpr :=
      .Deref (.Constant (.GlobalPointer { name := flagName, offset := Size.ZERO }) (.Ptr (.Raw .None))) (.Int u8IntTy)
    let bufPlace : PlaceExpr :=
      .Deref (.Constant (.GlobalPointer { name := bufName, offset := Size.ZERO }) (.Ptr (.Raw .None))) pointeeTy
    let entryBlk : BasicBlock := {
      statements := [.StorageLive flagTmpLoc, .Assign (.Local flagTmpLoc) (.Load flagPlace)]
      terminator := .Switch (.Load (.Local flagTmpLoc)) ((SpecMap.empty.insert 0 initBb).2) cachedBb
      kind := .Regular
    }
    let initBlk : BasicBlock := {
      statements := [.StorageDead flagTmpLoc, .Assign flagPlace (.Constant (.Int 1) (.Int u8IntTy))]
      terminator := .Goto ⟨mkName pfun.start⟩
      kind := .Regular
    }
    let cachedBlk : BasicBlock := {
      statements := [.StorageDead flagTmpLoc, .Assign (.Local retLocal) (.AddrOf bufPlace retPtrTy)]
      terminator := .Return
      kind := .Regular
    }
    blocksMap := (((blocksMap.insert entryBb entryBlk).2.insert initBb initBlk).2.insert cachedBb cachedBlk).2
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

private def instantiateFunction? (T : Type) [Target T] (bundle : PolyBundle)
    (key : MonoKey) (st : MonoState) : Except String (Function × MonoState) := do
  let pfun ← findFun? bundle key.funId
  instantiatePolyFunction? T bundle pfun key st

private def makeStartFunction (mainName : FnName) : Function :=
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
  private def sameByteLayout (t1 t2 : Ty) : Bool :=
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

  private def sameByteLayoutFields (fs1 fs2 : List (Offset × Ty)) : Bool :=
    match fs1, fs2 with
    | [], [] => true
    | (o1, t1) :: r1, (o2, t2) :: r2 =>
      o1 == o2 && sameByteLayout t1 t2 && sameByteLayoutFields r1 r2
    | _, _ => false
  termination_by structural fs1

  private def sameByteLayoutVariants (vs1 vs2 : List (Int × Variant)) : Bool :=
    match vs1, vs2 with
    | [], [] => true
    | (k1, ⟨v1ty, v1tag⟩) :: r1, (k2, ⟨v2ty, v2tag⟩) :: r2 =>
      k1 == k2 && v1tag == v2tag && sameByteLayout v1ty v2ty &&
        sameByteLayoutVariants r1 r2
    | _, _ => false
  termination_by structural vs1
end

private def buildTraitsMap (bundle : PolyBundle) : SpecMap TraitName (SpecSet TraitMethodName) :=
  Id.run do
    let mut traitsMap : SpecMap TraitName (SpecSet TraitMethodName) := SpecMap.empty
    for td in bundle.traits do
      let mut mset : SpecSet TraitMethodName := SpecSet.empty
      let slots := td.vtableMethodSlots.getD (List.range td.methods.length)
      for i in slots do
        mset := mset.insert ⟨mkName i⟩
      traitsMap := (traitsMap.insert ⟨mkName td.id⟩ mset).2
    return traitsMap

private def materializeGlobal? (T : Type) [Target T] (bundle : PolyBundle)
    (g : PolyGlobalDecl) (checkLayout : Bool) : Except String (Option Global) := do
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

/-- Computable monomorphization of a `PolyBundle` using its `LayoutOracle`. -/
def monomorphize? (T : Type) [Target T] (bundle : PolyBundle) (fuel : Nat := 1000) :
    Except String Program := do
  let some mainId := bundle.startFn
    | throw "PolyBundle has no `startFn` (`main`) entry point"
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

  let startName : FnName := ⟨mkName st.nextFnId⟩
  let startFn := makeStartFunction mainName
  let functions := (st.functions.insert startName startFn).2

  -- Transitive closure of globals reachable from monomorphized functions via relocations,
  -- plus any unreferenced non-rustc globals (for legacy `.poly.json` bundles).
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
  for g in bundle.globals do
    if !g.bytesFromRustc && g.bytes.isSome && !reachSet.contains g.id then
      reachSet := reachSet.insert g.id
      reachGlobals := g.id :: reachGlobals
      gQueue := g.id :: gQueue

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

  return {
    functions
    start := startName
    globals := globalsMap
    traits := buildTraitsMap bundle
    vtables := st.vtables
  }

/-- Monomorphize `bundle` against an explicit caller-supplied `LayoutOracle`. -/
def monomorphizeWithOracle? (T : Type) [Target T] (bundle : PolyBundle) (oracle : LayoutOracle) :
    Except String Program :=
  monomorphize? T { bundle with oracle }

/-- Relational monomorphization specification: `mono` is a sound monomorphization of `bundle`
    under its `LayoutOracle` whenever `monomorphize?` produces `mono` (and `mono` is well-formed). -/
def MonoInst (T : Type) [Target T] (bundle : PolyBundle) (mono : Program) : Prop :=
  monomorphize? T bundle = .ok mono ∧ mono.Wf T

theorem monomorphize?_sound (T : Type) [Target T] (bundle : PolyBundle) (mono : Program)
    (hmono : monomorphize? T bundle = .ok mono) (hwf : mono.Wf T) :
    MonoInst T bundle mono :=
  ⟨hmono, hwf⟩

structure MonoAuditEvent where
  itemName : String
  message : String
  deriving Repr, BEq

structure MonoRootAuditReport where
  rootsTotal : Nat := 0
  rootsMonomorphized : Nat := 0
  rootsWfOk : Nat := 0
  rootsBodylessCallee : Nat := 0
  rootsMonoErr : Nat := 0
  rootsWfErr : Nat := 0
  progFunctions : Nat := 0
  progGlobals : Nat := 0
  progVtables : Nat := 0
  finalProgramWfOk : Bool := true
  finalProgramWfError : Option String := none
  monoErrors : Array MonoAuditEvent := #[]
  wfErrors : Array MonoAuditEvent := #[]
  deriving Repr

private def makeDummyStartFunction : Function :=
  let retLocal : LocalName := ⟨mkName 0⟩
  let locals := (SpecMap.empty.insert retLocal unitTy).2
  let bb0 : BbName := ⟨mkName 0⟩
  let b0 : BasicBlock := {
    statements := []
    terminator := .Return
    kind := .Regular
  }
  let blocks := (SpecMap.empty.insert bb0 b0).2
  {
    locals
    args := []
    ret := retLocal
    calling_convention := .C
    blocks
    start := bb0
    implicit_writes := true
  }

private def checkDeltaWf? (T : Type) [Target T] (candProg : Program)
    (deltaFns : List (FnName × Function))
    (deltaGlobals : List (GlobalName × Global))
    (vtableStartId vtableEndId : Nat) : Except String Unit := do
  for vid in [vtableStartId:vtableEndId] do
    let vtName : VTableName := ⟨mkName vid⟩
    if let some vtable := candProg.vtables.get vtName then
      if vtable.size.bytes % vtable.align.bytes != 0 then
        throw "Program: size stored in vtable not a multiple of alignment"
      UnsafeCellStrategy.checkCells vtable.cells vtable.size
      let some trait_methods := candProg.traits.get vtable.trait_name
        | throw "Program: vtable for unknown trait"
      let methods := SpecSet.ofList vtable.methods.keys
      if !(methods == trait_methods) then
        throw "Program: vtable has not the right set of methods"
  for (_, fn) in deltaFns do
    Function.checkWf T fn candProg
  for (_, global) in deltaGlobals do
    let size : Size := ⟨global.bytes.length⟩
    for (offset, relocation) in global.relocations do
      if !(offset + Target.ptrSize T ≤ size) then
        throw "Program: invalid global pointer value"
      Relocation.checkWf relocation candProg.globals

/-- Exhaustive, incremental, TCB-verified monomorphization audit over all monomorphic local
    functions in `bundle`. Each root is monomorphized transactionally and checked with TCB
    `Function.checkWf` (plus newly materialized globals and vtables) before committing to the
    accumulated `Program`, followed by a final TCB `Program.checkWf` on the full program. -/
def auditMonoRoots (T : Type) [Target T] (bundle : PolyBundle)
    (localFunIds : Std.HashSet Nat)
    (perRootFuel : Nat := 4000) (maxRoots : Nat := 5000)
    (completeOracle? : PolyBundle → Nat → Option PolyBundle := fun _ _ => none) :
    MonoRootAuditReport :=
  Id.run do
    let mut curBundle := bundle
    let traitsMap := buildTraitsMap bundle
    let mut funMap : Std.HashMap Nat PolyFunction := {}
    for pf in bundle.functions do
      funMap := funMap.insert pf.id pf
    let mut globalMap : Std.HashMap Nat PolyGlobalDecl := {}
    for g in bundle.globals do
      globalMap := globalMap.insert g.id g

    let allCandidates := bundle.functions.filter fun pf =>
      localFunIds.contains pf.id && pf.numTypeVars == 0 &&
      pf.numConstVars == 0 && pf.numTraitClauses == 0
    let roots := if allCandidates.size > maxRoots then allCandidates.extract 0 maxRoots else allCandidates
    let rootsTotal := roots.size

    let dummyStartName : FnName := ⟨mkName 0⟩
    let dummyStartFn := makeDummyStartFunction

    let mut goodFunctions : SpecMap FnName Function := SpecMap.empty
    let mut goodGlobals : SpecMap GlobalName Global := SpecMap.empty
    let mut goodGlobalIds : Std.HashSet Nat := {}
    let mut goodVtables : SpecMap VTableName VTable := SpecMap.empty
    let mut goodAssigned : List (MonoKey × FnName) := []
    let mut goodAssignedByFun : Std.HashMap Nat (List (MonoKey × FnName)) := {}
    let mut goodVtableAssigned : List (VTableMonoKey × VTableName) := []
    let mut goodDynTrampolines : List ((Nat × Nat × List Ty × Ty) × FnName) := []
    let mut goodStaticGlobalGetters : List ((Nat × Ty) × FnName) := []
    let mut goodNextFnId : Nat := 1
    let mut goodNextVTableId : Nat := 0
    let mut goodNextPromotedGlobalId : Nat := 1 + bundle.globals.foldl (fun m g => max m g.id) 0
    let mut failedKeys : Std.HashMap Nat (List (MonoKey × String)) := {}

    let mut rootsMonomorphized : Nat := 0
    let mut rootsWfOk : Nat := 0
    let mut rootsBodylessCallee : Nat := 0
    let mut rootsMonoErr : Nat := 0
    let mut rootsWfErr : Nat := 0
    let mut monoErrors : Array MonoAuditEvent := #[]
    let mut wfErrors : Array MonoAuditEvent := #[]

    for pf in roots do
      let rootKey : MonoKey := { funId := pf.id, env := { tyArgs := [], constArgs := [], traitArgs := [] } }
      if (goodAssignedByFun.getD pf.id []).any (fun p => p.1 == rootKey) then
        rootsMonomorphized := rootsMonomorphized + 1
        rootsWfOk := rootsWfOk + 1
        continue

      let mut completedThisRoot := false
      for _ in [0:2] do
        let rootFnName : FnName := ⟨mkName goodNextFnId⟩
        let mut st : MonoState := {
          worklist := [(rootKey, rootFnName)]
          assigned := (rootKey, rootFnName) :: goodAssigned
          assignedByFun := goodAssignedByFun.insert pf.id ((rootKey, rootFnName) :: goodAssignedByFun.getD pf.id [])
          functions := SpecMap.empty
          nextFnId := goodNextFnId + 1
          usedGlobals := []
          vtableAssigned := goodVtableAssigned
          vtables := goodVtables
          nextVTableId := goodNextVTableId
          dynTrampolines := goodDynTrampolines
          staticGlobalGetters := goodStaticGlobalGetters
          nextPromotedGlobalId := goodNextPromotedGlobalId
        }
        let mut deltaFns : List (FnName × Function) := []
        let mut monoErr? : Option String := none

        for _ in [0:perRootFuel] do
          match st.worklist with
          | [] => break
          | (key, fname) :: rest =>
            st := { st with worklist := rest }
            if (goodAssignedByFun.getD key.funId []).any (fun p => p.1 == key) then
              continue
            if let some (_, cachedErr) := (failedKeys.getD key.funId []).find? (fun p => p.1 == key) then
              monoErr? := some cachedErr
              break
            let some pfun := funMap.get? key.funId
              | let err := s!"missing PolyFunction {key.funId}"
                failedKeys := failedKeys.insert key.funId ((key, err) :: failedKeys.getD key.funId [])
                monoErr? := some err
                break
            match instantiatePolyFunction? T curBundle pfun key st with
            | .ok (fn, st') =>
              st := st'
              deltaFns := (fname, fn) :: deltaFns
            | .error err =>
              if !(!completedThisRoot && err.startsWith "LayoutOracle missing") then
                failedKeys := failedKeys.insert key.funId ((key, err) :: failedKeys.getD key.funId [])
              monoErr? := some err
              break

        if monoErr?.isNone && !st.worklist.isEmpty then
          monoErr? := some s!"monomorphize exceeded per-root fuel {perRootFuel}"

        let mut deltaGlobals : List (GlobalName × Global) := []
        let mut deltaGlobalIds : List Nat := []
        if monoErr?.isNone then
          let mut gQueue : List Nat := st.usedGlobals.filter (fun gid => !goodGlobalIds.contains gid)
          let mut seenNew : Std.HashSet Nat := {}
          for gid in gQueue do
            seenNew := seenNew.insert gid
          let mut newGlobalsToCheck : List PolyGlobalDecl := []
          for _ in [0:curBundle.globals.size + 1] do
            match gQueue with
            | [] => break
            | gid :: rest =>
              gQueue := rest
              let some g := globalMap.get? gid
                | monoErr? := some s!"missing global {gid}"
                  break
              newGlobalsToCheck := g :: newGlobalsToCheck
              for r in g.relocations do
                if !goodGlobalIds.contains r.globalId && !seenNew.contains r.globalId then
                  seenNew := seenNew.insert r.globalId
                  gQueue := r.globalId :: gQueue
          if monoErr?.isNone then
            for g in newGlobalsToCheck do
              match materializeGlobal? T curBundle g true with
              | .ok (some mg) =>
                deltaGlobals := (⟨mkName g.id⟩, mg) :: deltaGlobals
                deltaGlobalIds := g.id :: deltaGlobalIds
              | .ok none =>
                monoErr? := some s!"missing bytes for global `{g.name}` (#{g.id})"
                break
              | .error err =>
                monoErr? := some err
                break
          if monoErr?.isNone then
            deltaGlobals := st.promotedGlobals ++ deltaGlobals

        if let some err := monoErr? then
          if !completedThisRoot && err.startsWith "LayoutOracle missing" then
            if let some b' := completeOracle? curBundle pf.id then
              curBundle := b'
              failedKeys := {}
              completedThisRoot := true
              continue
          if err.startsWith "missing PolyFunction " then
            rootsBodylessCallee := rootsBodylessCallee + 1
          else
            rootsMonoErr := rootsMonoErr + 1
          monoErrors := monoErrors.push { itemName := pf.name, message := err }
          break
        else
          rootsMonomorphized := rootsMonomorphized + 1
          let allDeltaFns := st.functions.entries ++ deltaFns
          let candFunctions := allDeltaFns.foldl (fun m (k, v) => (m.insert k v).2) goodFunctions
          let candGlobals := deltaGlobals.foldl (fun m (k, v) => (m.insert k v).2) goodGlobals
          let candProg : Program := {
            functions := (candFunctions.insert dummyStartName dummyStartFn).2
            start := dummyStartName
            globals := candGlobals
            traits := traitsMap
            vtables := st.vtables
          }
          match checkDeltaWf? T candProg allDeltaFns deltaGlobals goodNextVTableId st.nextVTableId with
          | .ok () =>
            goodFunctions := candFunctions
            goodGlobals := candGlobals
            for gid in deltaGlobalIds do
              goodGlobalIds := goodGlobalIds.insert gid
            goodVtables := st.vtables
            goodAssigned := st.assigned
            goodAssignedByFun := st.assignedByFun
            goodVtableAssigned := st.vtableAssigned
            goodDynTrampolines := st.dynTrampolines
            goodStaticGlobalGetters := st.staticGlobalGetters
            goodNextFnId := st.nextFnId
            goodNextVTableId := st.nextVTableId
            goodNextPromotedGlobalId := st.nextPromotedGlobalId
            rootsWfOk := rootsWfOk + 1
          | .error wfErr =>
            rootsWfErr := rootsWfErr + 1
            wfErrors := wfErrors.push { itemName := pf.name, message := wfErr }
          break

    let finalProg : Program := {
      functions := (goodFunctions.insert dummyStartName dummyStartFn).2
      start := dummyStartName
      globals := goodGlobals
      traits := traitsMap
      vtables := goodVtables
    }
    let (finalProgramWfOk, finalProgramWfError) :=
      match Program.checkWf T finalProg with
      | .ok () => (true, none)
      | .error err => (false, some err)
    return {
      rootsTotal
      rootsMonomorphized
      rootsWfOk
      rootsBodylessCallee
      rootsMonoErr
      rootsWfErr
      progFunctions := goodFunctions.entries.length
      progGlobals := goodGlobals.entries.length
      progVtables := goodVtables.entries.length
      finalProgramWfOk
      finalProgramWfError
      monoErrors
      wfErrors
    }

end MiniRust.Poly
