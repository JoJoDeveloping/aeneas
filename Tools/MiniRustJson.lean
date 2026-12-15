import Lean.Data.Json
import MiniRustSpec

/-!
# MiniRust JSON Codecs (Non-TCB Tooling)

`FromJson` / `ToJson` instances for `Specr` and `MiniRust` AST types, used only by
standalone JSON tools (`parse-json-test` and `minirun-lean`). Keeping these outside
`tcb/` keeps serialization codecs out of the verified MiniRust kernel TCB.
-/

namespace Specr

open Lean

/-- Serialize/deserialize `UInt8` as JSON integer `0..255` (absent from Lean 4.35 stdlib). -/
instance : ToJson UInt8 where
  toJson b := toJson b.toNat

instance : FromJson UInt8 where
  fromJson? j := do
    let n ← fromJson? (α := Nat) j
    if n < 256 then
      return UInt8.ofNat n
    else
      throw s!"UInt8 out of range: {n}"

/-- Serialize/deserialize `UInt32` as JSON integer `0..2^32-1` (absent from Lean 4.35 stdlib). -/
instance : ToJson UInt32 where
  toJson x := toJson x.toNat

instance : FromJson UInt32 where
  fromJson? j := do
    let n ← fromJson? (α := Nat) j
    if n < 2^32 then
      return UInt32.ofNat n
    else
      throw s!"UInt32 out of range: {n}"

deriving instance FromJson, ToJson for Signedness
deriving instance FromJson, ToJson for Mutability
deriving instance FromJson, ToJson for Endianness

/-- `Name` serializes transparently as a bare `UInt32` JSON number (`libspecr::serde::newtypes`). -/
instance : ToJson Name where
  toJson n := toJson n.raw

instance : FromJson Name where
  fromJson? j := do
    let raw ← fromJson? (α := UInt32) j
    return ⟨raw⟩

/-- `Size` serializes as a non-negative JSON number representing bytes. -/
instance : ToJson Size where
  toJson s := toJson s.bytes

instance : FromJson Size where
  fromJson? j := do
    let i ← fromJson? (α := Int) j
    match Size.fromBytes i with
    | some s => return s
    | none => throw s!"invalid Size: {i}"

/-- `Align` serializes as a JSON power-of-two number representing bytes. -/
instance : ToJson Align where
  toJson a := toJson a.bytes

instance : FromJson Align where
  fromJson? j := do
    let i ← fromJson? (α := Int) j
    match Align.fromBytes i with
    | some a => return a
    | none => throw s!"invalid Align: {i}"

/-- `SpecSet` serializes transparently as a JSON array of elements. -/
instance {K : Type} [ToJson K] : ToJson (SpecSet K) where
  toJson s := toJson s.elements

instance {K : Type} [Ord K] [FromJson K] : FromJson (SpecSet K) where
  fromJson? j := do
    let xs ← fromJson? (α := List K) j
    return SpecSet.ofList xs

/-- `SpecMap` serializes as a JSON array of `[key, value]` pairs (`libspecr::serde::essentials`),
canonicalizing entries on deserialization and rejecting duplicate keys. -/
instance {K V : Type} [ToJson K] [ToJson V] : ToJson (SpecMap K V) where
  toJson m := toJson m.entries

instance {K V : Type} [Ord K] [FromJson K] [FromJson V] : FromJson (SpecMap K V) where
  fromJson? j := do
    let pairs ← fromJson? (α := List (K × V)) j
    match SpecMap.fromListChecked? pairs with
    | some m => return m
    | none => throw "duplicate key in SpecMap JSON"

end Specr

namespace MiniRust

open Specr
open Lean (Json ToJson FromJson toJson fromJson?)

/-! ## `MiniRustSpec.Mem.Pointer` -/

deriving instance FromJson, ToJson for ThinPointer
deriving instance FromJson, ToJson for PointerMeta
deriving instance FromJson, ToJson for Pointer

instance : ToJson TraitName where
  toJson x := toJson x.raw

instance : FromJson TraitName where
  fromJson? j := TraitName.mk <$> fromJson? j

deriving instance FromJson, ToJson for TupleHeadLayout
deriving instance FromJson, ToJson for LayoutStrategy
deriving instance FromJson, ToJson for UnsafeCellStrategy
deriving instance FromJson, ToJson for PointeeInfo
deriving instance FromJson, ToJson for PointerMetaKind
deriving instance FromJson, ToJson for PtrType
deriving instance FromJson, ToJson for ProvenanceFrag
deriving instance FromJson, ToJson for AbstractByte
deriving instance FromJson, ToJson for AllocationKind

/-! ## `MiniRustSpec.Lang.Types` -/

deriving instance FromJson, ToJson for IntType
deriving instance FromJson, ToJson for PrimPattern
deriving instance FromJson, ToJson for Discriminator
deriving instance FromJson, ToJson for Ty, Variant

/-! ## `MiniRustSpec.Lang.Values` -/

deriving instance FromJson, ToJson for Value
deriving instance FromJson, ToJson for Place

/-! ## `MiniRustSpec.Lang.Syntax` -/

instance : ToJson FnName where toJson x := toJson x.raw
instance : FromJson FnName where fromJson? j := FnName.mk <$> fromJson? j

instance : ToJson GlobalName where toJson x := toJson x.raw
instance : FromJson GlobalName where fromJson? j := GlobalName.mk <$> fromJson? j

instance : ToJson VTableName where toJson x := toJson x.raw
instance : FromJson VTableName where fromJson? j := VTableName.mk <$> fromJson? j

instance : ToJson TraitMethodName where toJson x := toJson x.raw
instance : FromJson TraitMethodName where fromJson? j := TraitMethodName.mk <$> fromJson? j

instance : ToJson LocalName where toJson x := toJson x.raw
instance : FromJson LocalName where fromJson? j := LocalName.mk <$> fromJson? j

instance : ToJson BbName where toJson x := toJson x.raw
instance : FromJson BbName where fromJson? j := BbName.mk <$> fromJson? j

deriving instance FromJson, ToJson for Relocation
deriving instance FromJson, ToJson for Constant
deriving instance FromJson, ToJson for IntUnOp
deriving instance FromJson, ToJson for CastOp
deriving instance FromJson, ToJson for UnOp
deriving instance FromJson, ToJson for IntBinOp
deriving instance FromJson, ToJson for IntBinOpWithOverflow
deriving instance FromJson, ToJson for RelOp
deriving instance FromJson, ToJson for BinOp

section ExprJson
/- Explicit mutual JSON instances for `ValueExpr` and `PlaceExpr` matching serde_json
because Lean 4.35's mutual `deriving FromJson, ToJson` handler has a field-index bug across mutual inductives. -/

private def parseTaggedObj (j : Json) : Except String (String × Json) := do
  let obj ← j.getObj?
  match obj.toList with
  | [(tag, payload)] => return (tag, payload)
  | _ => throw s!"expected single-key tagged JSON object, got {j.compress}"

mutual
  private partial def valueExprToJson : ValueExpr → Json
    | .Constant c ty => Json.mkObj [("Constant", Json.arr #[toJson c, toJson ty])]
    | .Tuple es ty => Json.mkObj [("Tuple", Json.arr #[Json.arr (es.map valueExprToJson).toArray, toJson ty])]
    | .Union field expr union_ty =>
      Json.mkObj [("Union", Json.mkObj [("field", toJson field), ("expr", valueExprToJson expr), ("union_ty", toJson union_ty)])]
    | .Variant discriminant data enum_ty =>
      Json.mkObj [("Variant", Json.mkObj [("discriminant", toJson discriminant), ("data", valueExprToJson data), ("enum_ty", toJson enum_ty)])]
    | .GetDiscriminant place =>
      Json.mkObj [("GetDiscriminant", Json.mkObj [("place", placeExprToJson place)])]
    | .Load source =>
      Json.mkObj [("Load", Json.mkObj [("source", placeExprToJson source)])]
    | .AddrOf target ptr_ty =>
      Json.mkObj [("AddrOf", Json.mkObj [("target", placeExprToJson target), ("ptr_ty", toJson ptr_ty)])]
    | .UnOp op operand =>
      Json.mkObj [("UnOp", Json.mkObj [("operator", toJson op), ("operand", valueExprToJson operand)])]
    | .BinOp op left right =>
      Json.mkObj [("BinOp", Json.mkObj [("operator", toJson op), ("left", valueExprToJson left), ("right", valueExprToJson right)])]

  private partial def placeExprToJson : PlaceExpr → Json
    | .Local name => Json.mkObj [("Local", toJson name)]
    | .Deref operand ty =>
      Json.mkObj [("Deref", Json.mkObj [("operand", valueExprToJson operand), ("ty", toJson ty)])]
    | .Field root field =>
      Json.mkObj [("Field", Json.mkObj [("root", placeExprToJson root), ("field", toJson field)])]
    | .Index root index =>
      Json.mkObj [("Index", Json.mkObj [("root", placeExprToJson root), ("index", valueExprToJson index)])]
    | .Downcast root discriminant =>
      Json.mkObj [("Downcast", Json.mkObj [("root", placeExprToJson root), ("discriminant", toJson discriminant)])]
end

mutual
  private partial def valueExprFromJson? (j : Json) : Except String ValueExpr := do
    let (tag, p) ← parseTaggedObj j
    match tag with
    | "Constant" => do
      let arr ← p.getArr?
      if arr.size != 2 then throw "ValueExpr.Constant: expected 2-element array"
      return .Constant (← fromJson? arr[0]!) (← fromJson? arr[1]!)
    | "Tuple" => do
      let arr ← p.getArr?
      if arr.size != 2 then throw "ValueExpr.Tuple: expected 2-element array"
      let elemsJson ← arr[0]!.getArr?
      let elems ← elemsJson.toList.mapM valueExprFromJson?
      let ty ← fromJson? arr[1]!
      return .Tuple elems ty
    | "Union" => do
      let field ← p.getObjValAs? Int "field"
      let expr ← valueExprFromJson? (← p.getObjVal? "expr")
      let union_ty ← p.getObjValAs? Ty "union_ty"
      return .Union field expr union_ty
    | "Variant" => do
      let disc ← p.getObjValAs? Int "discriminant"
      let data ← valueExprFromJson? (← p.getObjVal? "data")
      let enum_ty ← p.getObjValAs? Ty "enum_ty"
      return .Variant disc data enum_ty
    | "GetDiscriminant" => do
      let place ← placeExprFromJson? (← p.getObjVal? "place")
      return .GetDiscriminant place
    | "Load" => do
      let source ← placeExprFromJson? (← p.getObjVal? "source")
      return .Load source
    | "AddrOf" => do
      let target ← placeExprFromJson? (← p.getObjVal? "target")
      let ptr_ty ← p.getObjValAs? PtrType "ptr_ty"
      return .AddrOf target ptr_ty
    | "UnOp" => do
      let op ← p.getObjValAs? UnOp "operator"
      let operand ← valueExprFromJson? (← p.getObjVal? "operand")
      return .UnOp op operand
    | "BinOp" => do
      let op ← p.getObjValAs? BinOp "operator"
      let left ← valueExprFromJson? (← p.getObjVal? "left")
      let right ← valueExprFromJson? (← p.getObjVal? "right")
      return .BinOp op left right
    | _ => throw s!"unknown ValueExpr tag: {tag}"

  private partial def placeExprFromJson? (j : Json) : Except String PlaceExpr := do
    let (tag, p) ← parseTaggedObj j
    match tag with
    | "Local" => return .Local (← fromJson? p)
    | "Deref" => do
      let operand ← valueExprFromJson? (← p.getObjVal? "operand")
      let ty ← p.getObjValAs? Ty "ty"
      return .Deref operand ty
    | "Field" => do
      let root ← placeExprFromJson? (← p.getObjVal? "root")
      let field ← p.getObjValAs? Int "field"
      return .Field root field
    | "Index" => do
      let root ← placeExprFromJson? (← p.getObjVal? "root")
      let index ← valueExprFromJson? (← p.getObjVal? "index")
      return .Index root index
    | "Downcast" => do
      let root ← placeExprFromJson? (← p.getObjVal? "root")
      let disc ← p.getObjValAs? Int "discriminant"
      return .Downcast root disc
    | _ => throw s!"unknown PlaceExpr tag: {tag}"
end

instance : ToJson ValueExpr := ⟨valueExprToJson⟩
instance : FromJson ValueExpr := ⟨valueExprFromJson?⟩
instance : ToJson PlaceExpr := ⟨placeExprToJson⟩
instance : FromJson PlaceExpr := ⟨placeExprFromJson?⟩

end ExprJson

deriving instance FromJson, ToJson for ArgumentExpr
deriving instance FromJson, ToJson for CallingConvention
deriving instance FromJson, ToJson for IntrinsicLockOp
deriving instance FromJson, ToJson for IntrinsicOp
deriving instance FromJson, ToJson for Statement
deriving instance FromJson, ToJson for Terminator
deriving instance FromJson, ToJson for BbKind
deriving instance FromJson, ToJson for BasicBlock
deriving instance FromJson, ToJson for Function
deriving instance FromJson, ToJson for Global
deriving instance FromJson, ToJson for VTable
deriving instance FromJson, ToJson for Program

end MiniRust
