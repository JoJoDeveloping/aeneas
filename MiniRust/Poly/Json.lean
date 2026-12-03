import MiniRust.Poly.Syntax

namespace MiniRust.Poly.Json

open Specr MiniRust MiniRust.Poly
open Lean (Json FromJson fromJson?)

private def getObjVal? (j : Json) (key : String) : Except String Json :=
  j.getObjVal? key

private def parseIntStr (j : Json) : Except String Int := do
  let s ← fromJson? (α := String) j
  if let some rest := s.dropPrefix? "0x" then
    let mut acc : Nat := 0
    for c in rest.toString.toList do
      let d ←
        if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
        else if 'a' ≤ c && c ≤ 'f' then pure (10 + c.toNat - 'a'.toNat)
        else if 'A' ≤ c && c ≤ 'F' then pure (10 + c.toNat - 'A'.toNat)
        else throw s!"invalid hex integer string: {s}"
      acc := acc * 16 + d
    return Int.ofNat acc
  match s.toInt? with
  | some n => return n
  | none => throw s!"invalid integer string: {s}"

private def parseTuple2 {α β : Type} [FromJson α] [FromJson β] (j : Json) :
    Except String (α × β) := do
  let arr ← j.getArr?
  if arr.size != 2 then
    throw s!"expected 2-element array, got {arr.size}"
  let a ← fromJson? arr[0]!
  let b ← fromJson? arr[1]!
  return (a, b)

private def parseTuple3 {α β γ : Type} [FromJson α] [FromJson β] [FromJson γ] (j : Json) :
    Except String (α × β × γ) := do
  let arr ← j.getArr?
  if arr.size != 3 then
    throw s!"expected 3-element array, got {arr.size}"
  let a ← fromJson? arr[0]!
  let b ← fromJson? arr[1]!
  let c ← fromJson? arr[2]!
  return (a, b, c)

private def asSingleKeyObj (j : Json) : Except String (String × Json) := do
  match j with
  | .obj kvs =>
    match kvs.toList with
    | [(k, v)] => return (k, v)
    | _ => throw s!"expected single-key object, got {kvs.size} keys"
  | _ => throw s!"expected JSON object, got {j}"

instance : FromJson Signedness where
  fromJson? j := do
    match (← j.getStr?) with
    | "Signed" => return .Signed
    | "Unsigned" => return .Unsigned
    | s => throw s!"unknown Signedness: {s}"

instance : FromJson Mutability where
  fromJson? j := do
    match (← j.getStr?) with
    | "Mutable" => return .Mutable
    | "Immutable" => return .Immutable
    | s => throw s!"unknown Mutability: {s}"

instance : FromJson IntType where
  fromJson? j := do
    let signed ← fromJson? (← getObjVal? j "signed")
    let sizeBytes ← fromJson? (α := Nat) (← getObjVal? j "size")
    return { signed, size := ⟨sizeBytes⟩ }

instance : FromJson CallingConvention where
  fromJson? j := do
    match (← j.getStr?) with
    | "Rust" => return .Rust
    | "C" => return .C
    | s => throw s!"unknown CallingConvention: {s}"

instance : FromJson BbKind where
  fromJson? j := do
    match (← j.getStr?) with
    | "Regular" => return .Regular
    | "Cleanup" => return .Cleanup
    | "Catch" => return .Catch
    | "Terminate" => return .Terminate
    | s => throw s!"unknown BbKind: {s}"

instance : FromJson SafetyKind where
  fromJson? j := do
    match (← j.getStr?) with
    | "Safe" => return .Safe
    | "Unsafe" => return .Unsafe
    | "Unknown" => return .Unknown
    | s => throw s!"unknown SafetyKind: {s}"

private def parsePolyConst (j : Json) (fuel : Nat := 128) : Except String PolyConst :=
  match fuel with
  | 0 => throw "parsePolyConst recursion limit exceeded"
  | fuel' + 1 => do
    let (k, v) ← asSingleKeyObj j
    match k with
    | "Bool" => return .Bool (← fromJson? v)
    | "Int" =>
      let val ← parseIntStr (← getObjVal? v "value")
      let intTy ← fromJson? (← getObjVal? v "int_ty")
      return .Int val intTy
    | "Var" =>
      let depth ← fromJson? (← getObjVal? v "depth")
      let id ← fromJson? (← getObjVal? v "id")
      return .Var depth id
    | "SizeOf" => return .SizeOf (← fromJson? v)
    | "AlignOf" => return .AlignOf (← fromJson? v)
    | "FnPtr" =>
      let calleeJ ← getObjVal? v "callee"
      let (ck, cv) ← asSingleKeyObj calleeJ
      match ck with
      | "Fun" =>
        let funId ← fromJson? (← getObjVal? cv "fun_id")
        let typeArgs ← fromJson? (← getObjVal? cv "type_args")
        let caArr ← (← getObjVal? cv "const_args").getArr?
        let mut constArgs : List PolyConst := []
        for c in caArr do constArgs := constArgs ++ [← parsePolyConst c fuel']
        let traitRefs ← fromJson? (← getObjVal? cv "trait_refs")
        return .FnPtr funId typeArgs constArgs traitRefs
      | "Trait" =>
        let traitRef ← fromJson? (← getObjVal? cv "trait_ref")
        let methodId ← fromJson? (← getObjVal? cv "method_id")
        let typeArgs ← fromJson? (← getObjVal? cv "type_args")
        let caArr ← (← getObjVal? cv "const_args").getArr?
        let mut constArgs : List PolyConst := []
        for c in caArr do constArgs := constArgs ++ [← parsePolyConst c fuel']
        let traitRefs ← fromJson? (← getObjVal? cv "trait_refs")
        return .TraitFnPtr traitRef methodId typeArgs constArgs traitRefs
      | _ => throw s!"unknown PolyCallee: {ck}"
    | "PtrNoProvenance" => return .PtrNoProvenance (← parseIntStr v)
    | "GlobalRef" =>
      let declId ← fromJson? (← getObjVal? v "decl_id")
      let typeArgs ← fromJson? (← getObjVal? v "type_args")
      let caArr ← (← getObjVal? v "const_args").getArr?
      let mut constArgs : List PolyConst := []
      for c in caArr do constArgs := constArgs ++ [← parsePolyConst c fuel']
      return .GlobalRef declId typeArgs constArgs
    | "VTablePtr" =>
      let globalId ← fromJson? (← getObjVal? v "global_id")
      let traitId ← fromJson? (← getObjVal? v "trait_id")
      let typeArgs ← fromJson? (← getObjVal? v "type_args")
      let caArr ← (← getObjVal? v "const_args").getArr?
      let mut constArgs : List PolyConst := []
      for c in caArr do constArgs := constArgs ++ [← parsePolyConst c fuel']
      let traitRefs ← fromJson? (← getObjVal? v "trait_refs")
      return .VTablePtr globalId traitId typeArgs constArgs traitRefs
    | "TraitVTablePtr" =>
      return .TraitVTablePtr (← fromJson? (← getObjVal? v "trait_ref"))
        (← fromJson? (← getObjVal? v "trait_id"))
    | "TraitConst" =>
      return .TraitConst (← fromJson? (← getObjVal? v "trait_ref"))
        (← fromJson? (← getObjVal? v "const_id"))
    | "Unsupported" => return .Unsupported (← fromJson? v)
    | _ => throw s!"unknown PolyConst: {k}"
termination_by structural fuel

instance : FromJson PolyConst := ⟨fun j => parsePolyConst j⟩

instance : FromJson PolyFunRef where
  fromJson? j := do
    let funId ← fromJson? (← getObjVal? j "fun_id")
    let typeArgs ← fromJson? (← getObjVal? j "type_args")
    let constArgs ← fromJson? (← getObjVal? j "const_args")
    let traitRefs ← fromJson? (← getObjVal? j "trait_refs")
    return { funId, typeArgs, constArgs, traitRefs }

instance : FromJson PolyGlobalRef where
  fromJson? j := do
    let declId ← fromJson? (← getObjVal? j "decl_id")
    let typeArgs ← fromJson? (← getObjVal? j "type_args")
    let constArgs ← fromJson? (← getObjVal? j "const_args")
    let traitRefs ← match j.getObjVal? "trait_refs" with
      | .ok trJ => fromJson? trJ
      | .error _ => pure []
    return { declId, typeArgs, constArgs, traitRefs }

instance : FromJson PolyCallee where
  fromJson? j := do
    let (k, v) ← asSingleKeyObj j
    match k with
    | "Fun" => return .Fun (← fromJson? v)
    | "Trait" =>
      let traitRef ← fromJson? (← getObjVal? v "trait_ref")
      let methodId ← fromJson? (← getObjVal? v "method_id")
      let typeArgs ← fromJson? (← getObjVal? v "type_args")
      let constArgs ← fromJson? (← getObjVal? v "const_args")
      let traitRefs ← fromJson? (← getObjVal? v "trait_refs")
      return .Trait traitRef methodId typeArgs constArgs traitRefs
    | "TraitConstInit" =>
      let traitRef ← fromJson? (← getObjVal? v "trait_ref")
      let constId ← fromJson? (← getObjVal? v "const_id")
      return .TraitConstInit traitRef constId
    | _ => throw s!"unknown PolyCallee: {k}"

private def parsePrimPattern (patJ : Json) : Except String PrimPattern := do
  match patJ with
  | .str "PatternedPtrNonNull" => return .PatternedPtrNonNull
  | .obj _ =>
    let (pk, pv) ← asSingleKeyObj patJ
    match pk with
    | "PatternedInt" =>
      let arr ← pv.getArr?
      let mut ranges : List (Int × Int) := []
      for r in arr do
        let rarr ← r.getArr?
        if rarr.size != 2 then throw "invalid niche range"
        let s ← parseIntStr rarr[0]!
        let e ← parseIntStr rarr[1]!
        ranges := ranges ++ [(s, e)]
      return .PatternedInt ranges
    | "PatternedPtrNonNull" => return .PatternedPtrNonNull
    | _ => throw s!"unknown MonoPrimPattern: {pk}"
  | _ => throw s!"invalid MonoPrimPattern: {patJ}"

instance : FromJson PolyTyDef where
  fromJson? j := do
    match j with
    | .str "Bool" => return .Bool
    | .str "Char" => return .Char
    | .str "RawByte" => return .RawByte
    | .str "FnDef" => return .FnDef
    | .str "FnPtr" => return .FnPtr
    | .str "Never" => return .Never
    | .obj _ =>
      let (k, v) ← asSingleKeyObj j
      match k with
      | "Int" => return .Int (← fromJson? v)
      | "Ref" =>
        return .Ref (← fromJson? (← getObjVal? v "mutbl")) (← fromJson? (← getObjVal? v "pointee"))
      | "Box" => return .Box (← fromJson? (← getObjVal? v "pointee"))
      | "RawPtr" => return .RawPtr (← fromJson? (← getObjVal? v "pointee"))
      | "Array" =>
        return .Array (← fromJson? (← getObjVal? v "elem")) (← fromJson? (← getObjVal? v "count"))
      | "Slice" => return .Slice (← fromJson? (← getObjVal? v "elem"))
      | "Adt" =>
        let declId ← fromJson? (← getObjVal? v "decl_id")
        let typeArgs ← fromJson? (← getObjVal? v "type_args")
        let constArgs ← fromJson? (← getObjVal? v "const_args")
        return .Adt declId typeArgs constArgs
      | "DynTrait" => return .DynTrait (← fromJson? (← getObjVal? v "trait_id"))
      | "PtrMetadata" => return .PtrMetadata (← fromJson? (← getObjVal? v "pointee"))
      | "Pattern" =>
        let base ← fromJson? (← getObjVal? v "base")
        let pat ← match v.getObjVal? "pat" with
          | .ok .null | .error _ => pure none
          | .ok pj => pure (some (← parsePrimPattern pj))
        return .Pattern base pat
      | "TypeVar" =>
        return .TypeVar (← fromJson? (← getObjVal? v "depth")) (← fromJson? (← getObjVal? v "id"))
      | "TraitType" =>
        return .TraitType (← fromJson? (← getObjVal? v "trait_ref"))
          (← fromJson? (← getObjVal? v "assoc_id")) (← fromJson? (← getObjVal? v "type_args"))
      | "Unsupported" => return .Unsupported (← fromJson? v)
      | _ => throw s!"unknown PolyTyDef: {k}"
    | _ => throw s!"invalid PolyTyDef JSON: {j}"

instance : FromJson PolyTraitRefDef where
  fromJson? j := do
    let (k, v) ← asSingleKeyObj j
    match k with
    | "TraitImpl" =>
      return .TraitImpl (← fromJson? (← getObjVal? v "impl_id"))
        (← fromJson? (← getObjVal? v "trait_id"))
        (← fromJson? (← getObjVal? v "type_args"))
        (← fromJson? (← getObjVal? v "const_args"))
        (← fromJson? (← getObjVal? v "trait_refs"))
    | "Clause" =>
      return .Clause (← fromJson? (← getObjVal? v "depth"))
        (← fromJson? (← getObjVal? v "clause_id")) (← fromJson? (← getObjVal? v "trait_id"))
    | "ParentClause" =>
      return .ParentClause (← fromJson? (← getObjVal? v "base"))
        (← fromJson? (← getObjVal? v "clause_id")) (← fromJson? (← getObjVal? v "trait_id"))
    | "SelfId" => return .SelfId (← fromJson? (← getObjVal? v "trait_id"))
    | "BuiltinOrAuto" =>
      let parents ← match v.getObjVal? "parent_trait_refs" with
        | .ok pj => fromJson? pj
        | .error _ => pure []
      let assocTypes ← match v.getObjVal? "assoc_types" with
        | .ok aj => (← aj.getArr?).toList.mapM parseTuple2
        | .error _ => pure []
      let pointeeSelfTy? ← match v.getObjVal? "pointee_self_ty" with
        | .ok sj => if sj.isNull then pure none else some <$> fromJson? sj
        | .error _ => pure none
      return .BuiltinOrAuto (← fromJson? (← getObjVal? v "trait_id"))
        (← fromJson? (← getObjVal? v "is_noop_destruct")) parents assocTypes pointeeSelfTy?
    | "ItemClause" =>
      return .ItemClause (← fromJson? (← getObjVal? v "base"))
        (← fromJson? (← getObjVal? v "assoc_id"))
        (← fromJson? (← getObjVal? v "clause_id"))
        (← fromJson? (← getObjVal? v "trait_id"))
    | "Dyn" =>
      let tArgs ← match v.getObjVal? "type_args" with
        | .ok tj => fromJson? tj
        | .error _ => pure []
      let cArgs ← match v.getObjVal? "const_args" with
        | .ok cj => fromJson? cj
        | .error _ => pure []
      return .Dyn (← fromJson? (← getObjVal? v "trait_id")) tArgs cArgs
    | "Unsupported" => return .Unsupported (← fromJson? v)
    | _ => throw s!"unknown PolyTraitRefDef: {k}"

private def parsePointerMetaKind (j : Json) : Except String PointerMetaKind := do
  match j with
  | .str "None" => return .None
  | .str "ElementCount" => return .ElementCount
  | .obj _ =>
    let (k, v) ← asSingleKeyObj j
    match k with
    | "VTablePointer" => return .VTablePointer ⟨⟨← fromJson? v⟩⟩
    | _ => throw s!"unknown MonoPointerMetaKind: {k}"
  | _ => throw s!"invalid MonoPointerMetaKind: {j}"

private def parseLayoutStrategy (j : Json) (fuel : Nat := 128) : Except String LayoutStrategy :=
  match fuel with
  | 0 => throw "parseLayoutStrategy recursion limit exceeded"
  | fuel' + 1 => do
    let (k, v) ← asSingleKeyObj j
    match k with
    | "Sized" =>
      let sz : Nat ← fromJson? (← getObjVal? v "size")
      let al : Nat ← fromJson? (← getObjVal? v "align")
      let some align := Align.fromBytes al | throw s!"invalid align {al}"
      return .Sized ⟨sz⟩ align
    | "Slice" =>
      let sz : Nat ← fromJson? (← getObjVal? v "size")
      let al : Nat ← fromJson? (← getObjVal? v "align")
      let some align := Align.fromBytes al | throw s!"invalid align {al}"
      return .Slice ⟨sz⟩ align
    | "TraitObject" => return .TraitObject ⟨⟨← fromJson? v⟩⟩
    | "Tuple" =>
      let headEnd : Nat ← fromJson? (← getObjVal? v "head_end")
      let headAl : Nat ← fromJson? (← getObjVal? v "head_align")
      let headPackedOpt : Option Nat ← fromJson? (← getObjVal? v "head_packed_align")
      let some headAlign := Align.fromBytes headAl | throw s!"invalid align {headAl}"
      let headPacked ← match headPackedOpt with
        | none => pure none
        | some pa =>
          match Align.fromBytes pa with
          | some a => pure (some a)
          | none => throw s!"invalid packed align {pa}"
      let tail ← parseLayoutStrategy (← getObjVal? v "tail") fuel'
      return .Tuple { «end» := ⟨headEnd⟩, align := headAlign, packed_align := headPacked } tail
    | _ => throw s!"unknown MonoLayoutStrategy: {k}"
termination_by structural fuel

private def parseCells (j : Json) : Except String (SpecList (Offset × Size)) := do
  let arr ← j.getArr?
  let mut out : List (Offset × Size) := []
  for item in arr do
    let (o, s) ← parseTuple2 (α := Nat) (β := Nat) item
    out := out ++ [(⟨o⟩, ⟨s⟩)]
  return out

private def parseUnsafeCellStrategy (j : Json) (fuel : Nat := 128) :
    Except String UnsafeCellStrategy :=
  match fuel with
  | 0 => throw "parseUnsafeCellStrategy recursion limit exceeded"
  | fuel' + 1 => do
    match j with
    | .str "TraitObject" => return .TraitObject
    | .obj _ =>
      let (k, v) ← asSingleKeyObj j
      match k with
      | "Sized" => return .Sized (← parseCells (← getObjVal? v "cells"))
      | "Slice" => return .Slice (← parseCells (← getObjVal? v "element_cells"))
      | "Tuple" =>
        let headCells ← parseCells (← getObjVal? v "head_cells")
        let tailCells ← parseUnsafeCellStrategy (← getObjVal? v "tail_cells") fuel'
        return .Tuple headCells tailCells
      | _ => throw s!"unknown MonoUnsafeCellStrategy: {k}"
    | _ => throw s!"invalid MonoUnsafeCellStrategy: {j}"
termination_by structural fuel

private def parsePointeeInfo (j : Json) : Except String PointeeInfo := do
  let layout ← parseLayoutStrategy (← getObjVal? j "layout")
  let inhabited ← fromJson? (← getObjVal? j "inhabited")
  let unsafe_cells ← parseUnsafeCellStrategy (← getObjVal? j "unsafe_cells")
  let freeze ← fromJson? (← getObjVal? j "freeze")
  let unpin ← fromJson? (← getObjVal? j "unpin")
  return { layout, inhabited, unsafe_cells, freeze, unpin }

private def parsePtrType (j : Json) : Except String PtrType := do
  match j with
  | .str "FnPtr" => return .FnPtr
  | .obj _ =>
    let (k, v) ← asSingleKeyObj j
    match k with
    | "Ref" =>
      return .Ref (← fromJson? (← getObjVal? v "mutbl")) (← parsePointeeInfo (← getObjVal? v "pointee"))
    | "Box" =>
      return .Box (← parsePointeeInfo (← getObjVal? v "pointee"))
    | "Raw" =>
      return .Raw (← parsePointerMetaKind (← getObjVal? v "meta_kind"))
    | "VTablePtr" => return .VTablePtr ⟨⟨← fromJson? v⟩⟩
    | _ => throw s!"unknown MonoPtrType: {k}"
  | _ => throw s!"invalid MonoPtrType: {j}"

private def parseDiscriminator (j : Json) (fuel : Nat := 128) : Except String Discriminator :=
  match fuel with
  | 0 => throw "parseDiscriminator recursion limit exceeded"
  | fuel' + 1 => do
    match j with
    | .str "Invalid" => return .Invalid
    | .obj _ =>
      let (k, v) ← asSingleKeyObj j
      match k with
      | "Known" => return .Known (← parseIntStr v)
      | "Branch" =>
        let off : Nat ← fromJson? (← getObjVal? v "offset")
        let valueType ← fromJson? (← getObjVal? v "value_type")
        let fallback ← parseDiscriminator (← getObjVal? v "fallback") fuel'
        let childrenArr ← (← getObjVal? v "children").getArr?
        let mut childrenMap : SpecMap (Int × Int) Discriminator := SpecMap.empty
        for entry in childrenArr do
          let arr ← entry.getArr?
          if arr.size != 2 then throw "invalid discriminator child"
          let rangeArr ← arr[0]!.getArr?
          if rangeArr.size != 2 then throw "invalid discriminator range"
          let s ← parseIntStr rangeArr[0]!
          let e ← parseIntStr rangeArr[1]!
          let d ← parseDiscriminator arr[1]! fuel'
          childrenMap := (childrenMap.insert (s, e) d).2
        return .Branch ⟨off⟩ valueType fallback childrenMap
      | _ => throw s!"unknown MonoDiscriminator: {k}"
    | _ => throw s!"invalid MonoDiscriminator: {j}"
termination_by structural fuel

private def lookupMonoTy (resolved : Array Ty) (idx : Nat) : Except String Ty :=
  if h : idx < resolved.size then
    return resolved[idx]
  else
    throw s!"out-of-order MonoTyId {idx} (resolved {resolved.size})"

private def resolveMonoTypes (jArr : Array Json) : Except String (Array Ty) := do
  let mut resolved : Array Ty := Array.mkEmpty jArr.size
  for j in jArr do
    let ty : Ty ← match j with
      | .str "Bool" => pure .Bool
      | .obj _ =>
        let (k, v) ← asSingleKeyObj j
        match k with
        | "Int" => pure (.Int (← fromJson? v))
        | "Ptr" => pure (.Ptr (← parsePtrType v))
        | "PatternedPrim" =>
          let inner ← lookupMonoTy resolved (← fromJson? (← getObjVal? v "ty"))
          let pat ← parsePrimPattern (← getObjVal? v "pat")
          pure (.PatternedPrim inner pat)
        | "Tuple" =>
          let sfArr ← (← getObjVal? v "sized_fields").getArr?
          let mut sizedFields : List (Offset × Ty) := []
          for f in sfArr do
            let (off, tid) ← parseTuple2 (α := Nat) (β := Nat) f
            sizedFields := sizedFields ++ [(⟨off⟩, ← lookupMonoTy resolved tid)]
          let headEnd : Nat ← fromJson? (← getObjVal? v "head_end")
          let headAl : Nat ← fromJson? (← getObjVal? v "head_align")
          let some headAlign := Align.fromBytes headAl | throw s!"invalid tuple align {headAl}"
          let headPackedOpt : Option Nat ← fromJson? (← getObjVal? v "head_packed_align")
          let headPacked ← match headPackedOpt with
            | none => pure none
            | some pa =>
              match Align.fromBytes pa with
              | some a => pure (some a)
              | none => throw s!"invalid tuple packed align {pa}"
          let unsizedOpt : Option Nat ← fromJson? (← getObjVal? v "unsized_field")
          let unsized ← unsizedOpt.mapM (lookupMonoTy resolved)
          pure (.Tuple sizedFields { «end» := ⟨headEnd⟩, align := headAlign, packed_align := headPacked } unsized)
        | "Array" =>
          let elem ← lookupMonoTy resolved (← fromJson? (α := Nat) (← getObjVal? v "elem"))
          let count ← parseIntStr (← getObjVal? v "count")
          pure (.Array elem count)
        | "Slice" =>
          let elem ← lookupMonoTy resolved (← fromJson? (α := Nat) (← getObjVal? v "elem"))
          pure (.Slice elem)
        | "Union" =>
          let fArr ← (← getObjVal? v "fields").getArr?
          let mut fields : List (Offset × Ty) := []
          for f in fArr do
            let (off, tid) ← parseTuple2 (α := Nat) (β := Nat) f
            fields := fields ++ [(⟨off⟩, ← lookupMonoTy resolved tid)]
          let chunks ← parseCells (← getObjVal? v "chunks")
          let sz : Nat ← fromJson? (← getObjVal? v "size")
          let al : Nat ← fromJson? (← getObjVal? v "align")
          let some align := Align.fromBytes al | throw s!"invalid union align {al}"
          pure (.Union fields chunks ⟨sz⟩ align)
        | "Enum" =>
          let vArr ← (← getObjVal? v "variants").getArr?
          let mut variants : SpecMap Int Variant := SpecMap.empty
          for vj in vArr do
            let disc ← parseIntStr (← getObjVal? vj "discriminant")
            let vty ← lookupMonoTy resolved (← fromJson? (← getObjVal? vj "ty"))
            let tagArr ← (← getObjVal? vj "tagger").getArr?
            let mut tagger : SpecMap Offset (IntType × Int) := SpecMap.empty
            for tj in tagArr do
              let arr ← tj.getArr?
              if arr.size != 2 then throw "invalid tagger entry"
              let off : Nat ← fromJson? arr[0]!
              let pairArr ← arr[1]!.getArr?
              if pairArr.size != 2 then throw "invalid tagger pair"
              let ity : IntType ← fromJson? pairArr[0]!
              let val ← parseIntStr pairArr[1]!
              tagger := (tagger.insert ⟨off⟩ (ity, val)).2
            variants := (variants.insert disc { ty := vty, tagger }).2
          let discTy ← fromJson? (← getObjVal? v "discriminant_ty")
          let discr ← parseDiscriminator (← getObjVal? v "discriminator")
          let sz : Nat ← fromJson? (← getObjVal? v "size")
          let al : Nat ← fromJson? (← getObjVal? v "align")
          let some align := Align.fromBytes al | throw s!"invalid enum align {al}"
          pure (.Enum variants discTy discr ⟨sz⟩ align)
        | "TraitObject" => pure (.TraitObject ⟨⟨← fromJson? v⟩⟩)
        | _ => throw s!"unknown MonoTyDef: {k}"
      | _ => throw s!"invalid MonoTyDef: {j}"
    resolved := resolved.push ty
  return resolved

instance : FromJson IntUnOp where
  fromJson? j := do
    match (← j.getStr?) with
    | "Neg" => return .Neg
    | "BitNot" => return .BitNot
    | "CountOnes" => return .CountOnes
    | s => throw s!"unknown IntUnOp: {s}"

instance : FromJson IntBinOp where
  fromJson? j := do
    match (← j.getStr?) with
    | "Add" => return .Add
    | "Sub" => return .Sub
    | "Mul" => return .Mul
    | "Div" => return .Div
    | "Rem" => return .Rem
    | "AddUnchecked" => return .AddUnchecked
    | "SubUnchecked" => return .SubUnchecked
    | "MulUnchecked" => return .MulUnchecked
    | "Shl" => return .Shl
    | "Shr" => return .Shr
    | "ShlUnchecked" => return .ShlUnchecked
    | "ShrUnchecked" => return .ShrUnchecked
    | "BitAnd" => return .BitAnd
    | "BitOr" => return .BitOr
    | "BitXor" => return .BitXor
    | s => throw s!"unknown IntBinOp: {s}"

instance : FromJson IntBinOpWithOverflow where
  fromJson? j := do
    match (← j.getStr?) with
    | "Add" => return .Add
    | "Sub" => return .Sub
    | "Mul" => return .Mul
    | s => throw s!"unknown IntBinOpWithOverflow: {s}"

instance : FromJson RelOp where
  fromJson? j := do
    match (← j.getStr?) with
    | "Lt" => return .Lt
    | "Le" => return .Le
    | "Gt" => return .Gt
    | "Ge" => return .Ge
    | "Eq" => return .Eq
    | "Ne" => return .Ne
    | "Cmp" => return .Cmp
    | s => throw s!"unknown RelOp: {s}"

instance : FromJson PolyCastOp where
  fromJson? j := do
    let (k, v) ← asSingleKeyObj j
    match k with
    | "IntToInt" => return .IntToInt (← fromJson? v)
    | "Transmute" => return .Transmute (← fromJson? v)
    | _ => throw s!"unknown PolyCastOp: {k}"

instance : FromJson PolyUnOp where
  fromJson? j := do
    match j with
    | .str "BoolNot" => return .BoolNot
    | .str "GetThinPointer" => return .GetThinPointer
    | .str "GetMetadata" => return .GetMetadata
    | .obj _ =>
      let (k, v) ← asSingleKeyObj j
      match k with
      | "Int" => return .Int (← fromJson? v)
      | "Cast" => return .Cast (← fromJson? v)
      | "ComputeSize" => return .ComputeSize (← fromJson? v)
      | "ComputeAlign" => return .ComputeAlign (← fromJson? v)
      | _ => throw s!"unknown PolyUnOp: {k}"
    | _ => throw s!"invalid PolyUnOp: {j}"

instance : FromJson PolyBinOp where
  fromJson? j := do
    match j with
    | .str "BoolXor" => return .BoolXor
    | .str "BoolBitAnd" => return .BoolBitAnd
    | .str "BoolBitOr" => return .BoolBitOr
    | .obj _ =>
      let (k, v) ← asSingleKeyObj j
      match k with
      | "Int" => return .Int (← fromJson? v)
      | "IntWithOverflow" => return .IntWithOverflow (← fromJson? v)
      | "Rel" => return .Rel (← fromJson? v)
      | "PtrOffset" => return .PtrOffset (← fromJson? (← getObjVal? v "inbounds"))
      | "PtrOffsetFrom" =>
        return .PtrOffsetFrom (← fromJson? (← getObjVal? v "inbounds"))
          (← fromJson? (← getObjVal? v "nonneg"))
      | "ConstructWidePointer" => return .ConstructWidePointer (← fromJson? v)
      | _ => throw s!"unknown PolyBinOp: {k}"
    | _ => throw s!"invalid PolyBinOp: {j}"

mutual
  def polyPlaceFromJson? (j : Json) (fuel : Nat := 128) : Except String PolyPlaceExpr :=
    match fuel with
    | 0 => throw "polyPlaceFromJson? recursion limit exceeded"
    | fuel' + 1 => do
      let (k, v) ← asSingleKeyObj j
      match k with
      | "Local" => return .Local (← fromJson? v)
      | "Global" =>
        return .Global (← fromJson? (← getObjVal? v "decl_id"))
          (← fromJson? (← getObjVal? v "type_args"))
          (← fromJson? (← getObjVal? v "const_args"))
      | "Deref" =>
        return .Deref (← polyValueFromJson? (← getObjVal? v "operand") fuel')
          (← fromJson? (← getObjVal? v "ty"))
      | "Field" =>
        return .Field (← polyPlaceFromJson? (← getObjVal? v "root") fuel')
          (← fromJson? (← getObjVal? v "field"))
      | "Index" =>
        return .Index (← polyPlaceFromJson? (← getObjVal? v "root") fuel')
          (← polyValueFromJson? (← getObjVal? v "index") fuel')
      | "Downcast" =>
        return .Downcast (← polyPlaceFromJson? (← getObjVal? v "root") fuel')
          (← fromJson? (← getObjVal? v "adt_id"))
          (← fromJson? (← getObjVal? v "variant_idx"))
      | _ => throw s!"unknown PolyPlaceExpr: {k}"
  termination_by structural fuel

  def polyValueFromJson? (j : Json) (fuel : Nat := 128) : Except String PolyValueExpr :=
    match fuel with
    | 0 => throw "polyValueFromJson? recursion limit exceeded"
    | fuel' + 1 => do
      let (k, v) ← asSingleKeyObj j
      match k with
      | "Constant" =>
        let arr ← v.getArr?
        if arr.size != 2 then throw "invalid Constant"
        return .Constant (← fromJson? arr[0]!) (← fromJson? arr[1]!)
      | "Tuple" =>
        let arr ← v.getArr?
        if arr.size != 2 then throw "invalid Tuple"
        let earr ← arr[0]!.getArr?
        let mut elems : List PolyValueExpr := []
        for e in earr do elems := elems ++ [← polyValueFromJson? e fuel']
        return .Tuple elems (← fromJson? arr[1]!)
      | "Repeat" =>
        return .Repeat (← polyValueFromJson? (← getObjVal? v "val") fuel')
          (← parsePolyConst (← getObjVal? v "count"))
          (← fromJson? (← getObjVal? v "ty"))
      | "Union" =>
        return .Union (← fromJson? (← getObjVal? v "field"))
          (← polyValueFromJson? (← getObjVal? v "expr") fuel')
          (← fromJson? (← getObjVal? v "union_ty"))
      | "Variant" =>
        return .Variant (← fromJson? (← getObjVal? v "adt_id"))
          (← fromJson? (← getObjVal? v "variant_idx"))
          (← polyValueFromJson? (← getObjVal? v "data") fuel')
          (← fromJson? (← getObjVal? v "enum_ty"))
      | "GetDiscriminant" => return .GetDiscriminant (← polyPlaceFromJson? v fuel')
      | "Load" => return .Load (← polyPlaceFromJson? v fuel')
      | "AddrOf" =>
        return .AddrOf (← polyPlaceFromJson? (← getObjVal? v "target") fuel')
          (← fromJson? (← getObjVal? v "ptr_ty"))
      | "UnOp" =>
        return .UnOp (← fromJson? (← getObjVal? v "op"))
          (← polyValueFromJson? (← getObjVal? v "operand") fuel')
      | "BinOp" =>
        return .BinOp (← fromJson? (← getObjVal? v "op"))
          (← polyValueFromJson? (← getObjVal? v "left") fuel')
          (← polyValueFromJson? (← getObjVal? v "right") fuel')
      | "SizeOf" => return .SizeOf (← fromJson? v)
      | "AlignOf" => return .AlignOf (← fromJson? v)
      | _ => throw s!"unknown PolyValueExpr: {k}"
  termination_by structural fuel
end

instance : FromJson PolyPlaceExpr := ⟨fun j => polyPlaceFromJson? j⟩
instance : FromJson PolyValueExpr := ⟨fun j => polyValueFromJson? j⟩

instance : FromJson PolyStatement where
  fromJson? j := do
    let (k, v) ← asSingleKeyObj j
    match k with
    | "Assign" =>
      return .Assign (← fromJson? (← getObjVal? v "destination")) (← fromJson? (← getObjVal? v "source"))
    | "PlaceMention" => return .PlaceMention (← fromJson? v)
    | "SetDiscriminant" =>
      return .SetDiscriminant (← fromJson? (← getObjVal? v "destination"))
        (← fromJson? (← getObjVal? v "adt_id")) (← fromJson? (← getObjVal? v "variant_idx"))
    | "Validate" =>
      return .Validate (← fromJson? (← getObjVal? v "place")) (← fromJson? (← getObjVal? v "fn_entry"))
    | "Deinit" => return .Deinit (← fromJson? v)
    | "StorageLive" => return .StorageLive (← fromJson? v)
    | "StorageDead" => return .StorageDead (← fromJson? v)
    | _ => throw s!"unknown PolyStatement: {k}"

instance : FromJson PolyArgumentExpr where
  fromJson? j := do
    let (k, v) ← asSingleKeyObj j
    match k with
    | "ByValue" => return .ByValue (← fromJson? v)
    | "InPlace" => return .InPlace (← fromJson? v)
    | _ => throw s!"unknown PolyArgumentExpr: {k}"

instance : FromJson PolyIntrinsicOp where
  fromJson? j := do
    match (← j.getStr?) with
    | "Abort" => return .Abort
    | "Assume" => return .Assume
    | "Exit" => return .Exit
    | "PrintStdout" => return .PrintStdout
    | "PrintStderr" => return .PrintStderr
    | "Allocate" => return .Allocate
    | "Deallocate" => return .Deallocate
    | "Spawn" => return .Spawn
    | "Join" => return .Join
    | "RawEq" => return .RawEq
    | "AtomicStore" => return .AtomicStore
    | "AtomicLoad" => return .AtomicLoad
    | "AtomicCompareExchange" => return .AtomicCompareExchange
    | "PointerExposeProvenance" => return .PointerExposeProvenance
    | "PointerWithExposedProvenance" => return .PointerWithExposedProvenance
    | s => throw s!"unknown PolyIntrinsicOp: {s}"

instance : FromJson PolyTerminator where
  fromJson? j := do
    match j with
    | .str "Unreachable" => return .Unreachable
    | .str "Return" => return .Return
    | .str "ResumeUnwind" => return .ResumeUnwind
    | .obj _ =>
      let (k, v) ← asSingleKeyObj j
      match k with
      | "Goto" => return .Goto (← fromJson? v)
      | "Switch" =>
        let val ← fromJson? (← getObjVal? v "value")
        let casesArr ← (← getObjVal? v "cases").getArr?
        let mut cases : List (Int × Nat) := []
        for c in casesArr do
          let arr ← c.getArr?
          if arr.size != 2 then throw "invalid switch case"
          cases := cases ++ [(← parseIntStr arr[0]!, ← fromJson? arr[1]!)]
        let fb ← fromJson? (← getObjVal? v "fallback")
        return .Switch val cases fb
      | "Intrinsic" =>
        return .Intrinsic (← fromJson? (← getObjVal? v "intrinsic"))
          (← fromJson? (← getObjVal? v "arguments"))
          (← fromJson? (← getObjVal? v "ret"))
          (← fromJson? (← getObjVal? v "next_block"))
      | "Call" =>
        return .Call (← fromJson? (← getObjVal? v "callee"))
          (← fromJson? (← getObjVal? v "calling_convention"))
          (← fromJson? (← getObjVal? v "arguments"))
          (← fromJson? (← getObjVal? v "ret"))
          (← fromJson? (← getObjVal? v "next_block"))
          (← fromJson? (← getObjVal? v "unwind_block"))
      | "StartUnwind" =>
        return .StartUnwind (← fromJson? (← getObjVal? v "unwind_payload"))
          (← fromJson? (← getObjVal? v "unwind_block"))
      | "StopUnwind" => return .StopUnwind (← fromJson? v)
      | _ => throw s!"unknown PolyTerminator: {k}"
    | _ => throw s!"invalid PolyTerminator: {j}"

instance : FromJson PolyBasicBlock where
  fromJson? j := do
    return {
      statements := ← fromJson? (← getObjVal? j "statements")
      terminator := ← fromJson? (← getObjVal? j "terminator")
      kind := ← fromJson? (← getObjVal? j "kind")
    }

instance : FromJson PolyFunction where
  fromJson? j := do
    let locsArr ← (← getObjVal? j "locals").getArr?
    let locals ← locsArr.toList.mapM parseTuple2
    let blksArr ← (← getObjVal? j "blocks").getArr?
    let blocks ← blksArr.toList.mapM parseTuple2
    return {
      id := ← fromJson? (← getObjVal? j "id")
      name := ← fromJson? (← getObjVal? j "name")
      safety := ← fromJson? (← getObjVal? j "safety")
      numTypeVars := ← fromJson? (← getObjVal? j "num_type_vars")
      numConstVars := ← fromJson? (← getObjVal? j "num_const_vars")
      numTraitClauses := ← fromJson? (← getObjVal? j "num_trait_clauses")
      locals
      args := ← fromJson? (← getObjVal? j "args")
      ret := ← fromJson? (← getObjVal? j "ret")
      callingConvention := ← fromJson? (← getObjVal? j "calling_convention")
      implicitWrites := ← fromJson? (← getObjVal? j "implicit_writes")
      blocks
      start := ← fromJson? (← getObjVal? j "start")
    }

instance : FromJson PolyAdtKind where
  fromJson? j := do
    match j with
    | .str "Opaque" => return .Opaque
    | .obj _ =>
      let (k, v) ← asSingleKeyObj j
      match k with
      | "Struct" => return .Struct (← fromJson? (← getObjVal? v "fields"))
      | "Union" => return .Union (← fromJson? (← getObjVal? v "fields"))
      | "Enum" =>
        let vArr ← (← getObjVal? v "variants").getArr?
        let mut variants := []
        for vj in vArr do
          let name ← fromJson? (← getObjVal? vj "name")
          let disc ← parseIntStr (← getObjVal? vj "discriminant")
          let fields ← fromJson? (← getObjVal? vj "fields")
          variants := variants ++ [(name, disc, fields)]
        return .Enum variants
      | "Alias" => return .Alias (← fromJson? v)
      | _ => throw s!"unknown PolyAdtKind: {k}"
    | _ => throw s!"invalid PolyAdtKind: {j}"

instance : FromJson ReprAlgorithm where
  fromJson? j := do
    match (← j.getStr?) with
    | "Rust" => return .Rust
    | "C" => return .C
    | "Simd" => return .Simd
    | s => throw s!"unknown ReprAlgorithm: {s}"

instance : FromJson AlignmentModifier where
  fromJson? j := do
    let (k, v) ← asSingleKeyObj j
    match k with
    | "Align" => return .Align (← fromJson? v)
    | "Pack" => return .Pack (← fromJson? v)
    | _ => throw s!"unknown AlignmentModifier: {k}"

instance : FromJson ReprOptions where
  fromJson? j := do
    let alignModif ← match j.getObjVal? "align_modif" with
      | .ok .null | .error _ => pure none
      | .ok aj => pure (some (← fromJson? aj))
    let explicitDiscrType ← match j.getObjVal? "explicit_discr_type" with
      | .ok .null | .error _ => pure none
      | .ok dj => pure (some (← fromJson? dj))
    return {
      reprAlgo := ← fromJson? (← getObjVal? j "repr_algo")
      alignModif
      transparent := ← fromJson? (← getObjVal? j "transparent")
      explicitDiscrType
    }

instance : FromJson PolyAdtDecl where
  fromJson? j := do
    let repr ← match j.getObjVal? "repr" with
      | .ok rj => fromJson? rj
      | .error _ => pure {}
    return {
      id := ← fromJson? (← getObjVal? j "id")
      name := ← fromJson? (← getObjVal? j "name")
      numTypeVars := ← fromJson? (← getObjVal? j "num_type_vars")
      numConstVars := ← fromJson? (← getObjVal? j "num_const_vars")
      numTraitClauses := ← fromJson? (← getObjVal? j "num_trait_clauses")
      isUnsafeCell := ← fromJson? (← getObjVal? j "is_unsafe_cell")
      isBox := ← fromJson? (← getObjVal? j "is_box")
      repr
      kind := ← fromJson? (← getObjVal? j "kind")
    }

instance : FromJson PolyTraitMethodSig where
  fromJson? j := do
    let abi ← match j.getObjVal? "abi" with
      | .ok aj => fromJson? aj
      | .error _ => pure .Rust
    return {
      inputs := ← fromJson? (← getObjVal? j "inputs")
      output := ← fromJson? (← getObjVal? j "output")
      abi
    }

instance : FromJson PolyTraitDecl where
  fromJson? j := do
    let vtableMethodSlots ← match j.getObjVal? "vtable_method_slots" with
      | .ok vj => if vj.isNull then pure none else some <$> fromJson? vj
      | .error _ => pure none
    let methodSigs ← match j.getObjVal? "method_sigs" with
      | .ok mj => fromJson? mj
      | .error _ => pure []
    let vtableMethodMap ← match j.getObjVal? "vtable_method_map" with
      | .ok vmj => (← vmj.getArr?).toList.mapM parseTuple2
      | .error _ => pure []
    return {
      id := ← fromJson? (← getObjVal? j "id")
      name := ← fromJson? (← getObjVal? j "name")
      methods := ← fromJson? (← getObjVal? j "methods")
      vtableMethodSlots
      methodSigs
      vtableMethodMap
    }

instance : FromJson PolyTraitImpl where
  fromJson? j := do
    let types ← match j.getObjVal? "types" with
      | .ok tj => (← tj.getArr?).toList.mapM parseTuple2
      | .error _ => pure []
    let typeClauses ← match j.getObjVal? "type_clauses" with
      | .ok tcj => (← tcj.getArr?).toList.mapM parseTuple2
      | .error _ => pure []
    let consts ← match j.getObjVal? "consts" with
      | .ok cj => (← cj.getArr?).toList.mapM parseTuple2
      | .error _ => pure []
    let mArr ← (← getObjVal? j "methods").getArr?
    let methods ← mArr.toList.mapM parseTuple2
    return {
      id := ← fromJson? (← getObjVal? j "id")
      name := ← fromJson? (← getObjVal? j "name")
      traitId := ← fromJson? (← getObjVal? j "trait_id")
      numTypeVars := ← fromJson? (← getObjVal? j "num_type_vars")
      numConstVars := ← fromJson? (← getObjVal? j "num_const_vars")
      numTraitClauses := ← fromJson? (← getObjVal? j "num_trait_clauses")
      implTypeArgs := ← fromJson? (← getObjVal? j "impl_type_args")
      types
      typeClauses
      consts
      methods
    }

instance : FromJson PolyGlobalReloc where
  fromJson? j := do
    return {
      offset := ← fromJson? (← getObjVal? j "offset")
      globalId := ← fromJson? (← getObjVal? j "global_id")
      targetOffset := ← fromJson? (← getObjVal? j "target_offset")
    }

instance : FromJson PolyGlobalDecl where
  fromJson? j := do
    let al : Nat ← fromJson? (← getObjVal? j "align")
    let some align := Align.fromBytes al | throw s!"invalid global align {al}"
    let initFun? ← match j.getObjVal? "init_fun" with
      | .ok v => fromJson? v
      | .error _ => pure none
    let initTypeArgs ← match j.getObjVal? "init_type_args" with
      | .ok v => fromJson? v
      | .error _ => pure []
    let initConstArgs ← match j.getObjVal? "init_const_args" with
      | .ok v => fromJson? v
      | .error _ => pure []
    let initTraitRefs ← match j.getObjVal? "init_trait_refs" with
      | .ok v => fromJson? v
      | .error _ => pure []
    return {
      id := ← fromJson? (← getObjVal? j "id")
      name := ← fromJson? (← getObjVal? j "name")
      ty := ← fromJson? (← getObjVal? j "ty")
      bytes := ← fromJson? (← getObjVal? j "bytes")
      relocations := ← fromJson? (← getObjVal? j "relocations")
      align
      initFun?
      initTypeArgs
      initConstArgs
      initTraitRefs
    }

def polyBundleFromJson? (j : Json) : Except String PolyBundle := do
  let monoArr ← (← getObjVal? j "mono_types").getArr?
  let monoTypes ← resolveMonoTypes monoArr
  let lookupMono (id : Nat) : Except String Ty :=
    if h : id < monoTypes.size then return monoTypes[id]
    else throw s!"invalid MonoTyId {id}"
  let oracleArr ← (← getObjVal? j "oracle").getArr?
  let mut entries : List OracleEntry := []
  for oj in oracleArr do
    let taIds : List Nat ← fromJson? (← getObjVal? oj "type_args")
    let typeArgs ← taIds.mapM lookupMono
    let typeArgPointees ← match oj.getObjVal? "type_arg_pointees" with
      | .ok arrJ => (← arrJ.getArr?).toList.mapM parsePointeeInfo
      | .error _ => pure []
    let typeArgPointeeOnly : List Bool ← match oj.getObjVal? "type_arg_pointee_only" with
      | .ok arrJ => fromJson? arrJ
      | .error _ => pure []
    let caStrs ← (← getObjVal? oj "const_args").getArr?
    let constArgs ← caStrs.toList.mapM parseIntStr
    let traitRefs : List TraitRefId ← match oj.getObjVal? "trait_refs" with
      | .ok trJ => fromJson? trJ
      | .error _ => pure []
    let monoTy ← lookupMono (← fromJson? (← getObjVal? oj "mono_ty"))
    let pinfoJ ← getObjVal? oj "pointee_info"
    let pointeeInfo ← match pinfoJ with
      | .null => pure none
      | _ => pure (some (← parsePointeeInfo pinfoJ))
    entries := entries ++ [{
      declId := ← fromJson? (← getObjVal? oj "decl_id")
      name := ← fromJson? (← getObjVal? oj "name")
      typeArgs
      typeArgPointees
      typeArgPointeeOnly
      constArgs
      traitRefs
      monoTy
      pointeeInfo
      markerTraitsExact := ← fromJson? (← getObjVal? oj "marker_traits_exact")
    }]
  return {
    crateName := ← fromJson? (← getObjVal? j "crate_name")
    targetTriple := ← fromJson? (← getObjVal? j "target_triple")
    targetPtrBytes := ← fromJson? (← getObjVal? j "target_ptr_bytes")
    polyTypes := ← fromJson? (← getObjVal? j "poly_types")
    monoTypes
    traitRefs := ← fromJson? (← getObjVal? j "trait_refs")
    oracle := { entries }
    adts := ← fromJson? (← getObjVal? j "adts")
    traits := ← fromJson? (← getObjVal? j "traits")
    traitImpls := ← fromJson? (← getObjVal? j "trait_impls")
    globals := ← fromJson? (← getObjVal? j "globals")
    functions := ← fromJson? (← getObjVal? j "functions")
    startFn := ← fromJson? (← getObjVal? j "start_fn")
  }

instance : FromJson PolyBundle := ⟨polyBundleFromJson?⟩

end MiniRust.Poly.Json
