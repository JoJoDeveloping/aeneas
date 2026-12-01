import MiniRustSpec.Lang.Values

namespace MiniRust

open Specr
open Lean (Json ToJson FromJson toJson fromJson?)

/-- Transparent wrapper types for MiniRust AST identifiers (`spec/lang/syntax.md`). -/
structure FnName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

instance : ToJson FnName where toJson x := toJson x.raw
instance : FromJson FnName where fromJson? j := FnName.mk <$> fromJson? j

structure GlobalName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

instance : ToJson GlobalName where toJson x := toJson x.raw
instance : FromJson GlobalName where fromJson? j := GlobalName.mk <$> fromJson? j

structure VTableName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

instance : ToJson VTableName where toJson x := toJson x.raw
instance : FromJson VTableName where fromJson? j := VTableName.mk <$> fromJson? j

structure TraitMethodName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

instance : ToJson TraitMethodName where toJson x := toJson x.raw
instance : FromJson TraitMethodName where fromJson? j := TraitMethodName.mk <$> fromJson? j

structure LocalName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

instance : ToJson LocalName where toJson x := toJson x.raw
instance : FromJson LocalName where fromJson? j := LocalName.mk <$> fromJson? j

structure BbName where
  raw : Name
  deriving Repr, BEq, DecidableEq, Ord, Hashable, Inhabited

instance : ToJson BbName where toJson x := toJson x.raw
instance : FromJson BbName where fromJson? j := BbName.mk <$> fromJson? j

/-- A pointer into a global allocation (`Relocation`). -/
structure Relocation where
  name : GlobalName
  offset : Offset
  deriving Repr, BEq, DecidableEq, Ord, FromJson, ToJson

/-- Compile-time constant values (`Constant`). -/
inductive Constant where
  | Int : Int → Constant
  | Bool : Bool → Constant
  | GlobalPointer : Relocation → Constant
  | FnPointer : FnName → Constant
  | VTablePointer : VTableName → Constant
  | PointerWithoutProvenance : Address → Constant
  deriving Repr, BEq, Ord, FromJson, ToJson

inductive IntUnOp where
  | Neg
  | BitNot
  | CountOnes
  deriving Repr, BEq, DecidableEq, Ord, FromJson, ToJson

inductive CastOp where
  | IntToInt : IntType → CastOp
  | Transmute : Ty → CastOp
  deriving Repr, BEq, FromJson, ToJson

inductive UnOp where
  | Int : IntUnOp → UnOp
  | Cast : CastOp → UnOp
  | GetThinPointer
  | GetMetadata
  | ComputeSize : Ty → UnOp
  | ComputeAlign : Ty → UnOp
  | VTableMethodLookup : TraitMethodName → UnOp
  deriving Repr, BEq, FromJson, ToJson

inductive IntBinOp where
  | Add
  | AddUnchecked
  | Sub
  | SubUnchecked
  | Mul
  | MulUnchecked
  | Div
  | DivExact
  | Rem
  | Shl
  | ShlUnchecked
  | Shr
  | ShrUnchecked
  | BitAnd
  | BitOr
  | BitXor
  deriving Repr, BEq, DecidableEq, Ord, FromJson, ToJson

inductive IntBinOpWithOverflow where
  | Add
  | Sub
  | Mul
  deriving Repr, BEq, DecidableEq, Ord, FromJson, ToJson

inductive RelOp where
  | Lt
  | Gt
  | Le
  | Ge
  | Eq
  | Ne
  | Cmp
  deriving Repr, BEq, DecidableEq, Ord, FromJson, ToJson

inductive BinOp where
  | Int : IntBinOp → BinOp
  | IntWithOverflow : IntBinOpWithOverflow → BinOp
  | Rel : RelOp → BinOp
  | PtrOffset (inbounds : Bool)
  | PtrOffsetFrom (inbounds : Bool) (nonneg : Bool)
  | ConstructWidePointer : PtrType → BinOp
  deriving Repr, BEq, FromJson, ToJson

mutual
  /-- Value expressions evaluating to `Value` (`spec/lang/syntax.md`). -/
  inductive ValueExpr where
    | Constant : Constant → Ty → ValueExpr
    | Tuple : List ValueExpr → Ty → ValueExpr
    | Union (field : Int) (expr : ValueExpr) (union_ty : Ty)
    | Variant (discriminant : Int) (data : ValueExpr) (enum_ty : Ty)
    | GetDiscriminant (place : PlaceExpr)
    | Load (source : PlaceExpr)
    | AddrOf (target : PlaceExpr) (ptr_ty : PtrType)
    | UnOp (operator : UnOp) (operand : ValueExpr)
    | BinOp (operator : BinOp) (left : ValueExpr) (right : ValueExpr)
    deriving Repr

  /-- Place expressions evaluating to `Place` (`spec/lang/syntax.md`). -/
  inductive PlaceExpr where
    | Local : LocalName → PlaceExpr
    | Deref (operand : ValueExpr) (ty : Ty)
    | Field (root : PlaceExpr) (field : Int)
    | Index (root : PlaceExpr) (index : ValueExpr)
    | Downcast (root : PlaceExpr) (discriminant : Int)
    deriving Repr
end

mutual
  def ValueExpr.beq : ValueExpr → ValueExpr → Bool
    | .Constant c1 t1, .Constant c2 t2 => c1 == c2 && t1 == t2
    | .Tuple e1 t1, .Tuple e2 t2 => ValueExpr.beqList e1 e2 && t1 == t2
    | .Union f1 e1 t1, .Union f2 e2 t2 => f1 == f2 && ValueExpr.beq e1 e2 && t1 == t2
    | .Variant d1 e1 t1, .Variant d2 e2 t2 => d1 == d2 && ValueExpr.beq e1 e2 && t1 == t2
    | .GetDiscriminant p1, .GetDiscriminant p2 => PlaceExpr.beq p1 p2
    | .Load p1, .Load p2 => PlaceExpr.beq p1 p2
    | .AddrOf p1 t1, .AddrOf p2 t2 => PlaceExpr.beq p1 p2 && t1 == t2
    | .UnOp o1 e1, .UnOp o2 e2 => o1 == o2 && ValueExpr.beq e1 e2
    | .BinOp o1 l1 r1, .BinOp o2 l2 r2 => o1 == o2 && ValueExpr.beq l1 l2 && ValueExpr.beq r1 r2
    | _, _ => false

  def PlaceExpr.beq : PlaceExpr → PlaceExpr → Bool
    | .Local n1, .Local n2 => n1 == n2
    | .Deref e1 t1, .Deref e2 t2 => ValueExpr.beq e1 e2 && t1 == t2
    | .Field r1 f1, .Field r2 f2 => PlaceExpr.beq r1 r2 && f1 == f2
    | .Index r1 i1, .Index r2 i2 => PlaceExpr.beq r1 r2 && ValueExpr.beq i1 i2
    | .Downcast r1 d1, .Downcast r2 d2 => PlaceExpr.beq r1 r2 && d1 == d2
    | _, _ => false

  def ValueExpr.beqList : List ValueExpr → List ValueExpr → Bool
    | [], [] => true
    | x :: xs, y :: ys => ValueExpr.beq x y && ValueExpr.beqList xs ys
    | _, _ => false
end

instance : BEq ValueExpr := ⟨ValueExpr.beq⟩
instance : BEq PlaceExpr := ⟨PlaceExpr.beq⟩

instance : Inhabited ValueExpr := ⟨.Constant (.Bool false) .Bool⟩
instance : Inhabited PlaceExpr := ⟨.Local default⟩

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

inductive ArgumentExpr where
  | ByValue : ValueExpr → ArgumentExpr
  | InPlace : PlaceExpr → ArgumentExpr
  deriving Repr, BEq, FromJson, ToJson

inductive CallingConvention where
  | Rust
  | C
  deriving Repr, BEq, DecidableEq, Ord, FromJson, ToJson

inductive IntrinsicLockOp where
  | Acquire
  | Release
  | Create
  deriving Repr, BEq, DecidableEq, Ord, FromJson, ToJson

inductive IntrinsicOp where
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
  | AtomicFetchAndOp : IntBinOp → IntrinsicOp
  | Lock : IntrinsicLockOp → IntrinsicOp
  | PointerExposeProvenance
  | PointerWithExposedProvenance
  | GetUnwindPayload
  deriving Repr, BEq, DecidableEq, Ord, FromJson, ToJson

inductive Statement where
  | Assign (destination : PlaceExpr) (source : ValueExpr)
  | PlaceMention : PlaceExpr → Statement
  | SetDiscriminant (destination : PlaceExpr) (value : Int)
  | Validate (place : PlaceExpr) (fn_entry : Bool)
  | Deinit (place : PlaceExpr)
  | StorageLive : LocalName → Statement
  | StorageDead : LocalName → Statement
  deriving Repr, BEq, FromJson, ToJson

inductive Terminator where
  | Goto : BbName → Terminator
  | Switch (value : ValueExpr) (cases : SpecMap Int BbName) (fallback : BbName)
  | Unreachable
  | Intrinsic (intrinsic : IntrinsicOp) (arguments : SpecList ValueExpr) (ret : PlaceExpr)
      (next_block : Option BbName)
  | Call (callee : ValueExpr) (calling_convention : CallingConvention)
      (arguments : SpecList ArgumentExpr) (ret : PlaceExpr)
      (next_block : Option BbName) (unwind_block : Option BbName)
  | Return
  | StartUnwind (unwind_payload : ValueExpr) (unwind_block : BbName)
  | StopUnwind : BbName → Terminator
  | ResumeUnwind
  deriving Repr, BEq, FromJson, ToJson

inductive BbKind where
  | Regular
  | Cleanup
  | Catch
  | Terminate
  deriving Repr, BEq, DecidableEq, Ord, FromJson, ToJson

structure BasicBlock where
  statements : SpecList Statement
  terminator : Terminator
  kind : BbKind
  deriving Repr, BEq, FromJson, ToJson

structure Function where
  locals : SpecMap LocalName Ty
  args : SpecList LocalName
  ret : LocalName
  calling_convention : CallingConvention
  blocks : SpecMap BbName BasicBlock
  start : BbName
  implicit_writes : Bool
  deriving Repr, BEq, FromJson, ToJson

structure Global where
  bytes : SpecList (Option UInt8)
  relocations : SpecList (Offset × Relocation)
  align : Align
  deriving Repr, BEq, FromJson, ToJson

structure VTable where
  trait_name : TraitName
  size : Size
  align : Align
  cells : SpecList (Offset × Size)
  methods : SpecMap TraitMethodName FnName
  deriving Repr, BEq, Inhabited, FromJson, ToJson

structure Program where
  functions : SpecMap FnName Function
  start : FnName
  globals : SpecMap GlobalName Global
  traits : SpecMap TraitName (SpecSet TraitMethodName)
  vtables : SpecMap VTableName VTable
  deriving Repr, BEq, FromJson, ToJson

namespace LayoutStrategy

/-- Compute dynamic size and alignment given pointer metadata and a vtable lookup oracle (`spec/lang/types.md`). -/
def computeSizeAndAlign {Prov : Type}
    (self : LayoutStrategy)
    (metaOpt : Option (PointerMeta Prov))
    (vtables : ThinPointer Prov → PanicM VTable) : PanicM (Size × Align) := do
  match self, metaOpt with
  | .Sized size align, none => return (size, align)
  | .Slice elemSize align, some (.ElementCount count) => do
    let total ← elemSize.mulM count
    return (total, align)
  | .TraitObject _, some (.VTablePointer vtablePtr) => do
    let vtable ← vtables vtablePtr
    return (vtable.size, vtable.align)
  | .Tuple head tail, some metaVal => do
    let (tailSize, tailAlign) ← tail.computeSizeAndAlign (some metaVal) vtables
    return head.fullSizeAndAlign tailSize tailAlign
  | _, _ => specPanic "pointer meta data does not match type"

end LayoutStrategy

end MiniRust
