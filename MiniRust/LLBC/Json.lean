import Lean.Data.Json
import MiniRust.LLBC.Syntax

/-!
# Direct Charon `.llbc` JSON Loader

Parses Charon's standard `.llbc` JSON (`CrateData`) directly into `MiniRust.LLBC.Crate`
without any external Rust adapter binary.

Handles Charon's per-type `SerDedup` interning (`Untagged`, `Value [id, inner]`,
`Deduplicated id`) across all five deduplicated semantic AST types:
`Ty`, `ConstantExpr`, `TraitRef`, `InhabitedPredicate`, and `SizeExpr`.
Because `Lean.Json.obj` stores object keys in sorted order rather than insertion order,
this parser accesses struct fields explicitly in Rust's `SerializeState` field order so
every `Value` entry is registered before any subsequent `Deduplicated` reference.
-/

namespace MiniRust.LLBC

open Lean (Json)
open MiniRust (IntType)
open MiniRust.Poly (ReprAlgorithm AlignmentModifier ReprOptions)

private structure ParseState where
  tys : Std.HashMap Nat Ty := {}
  consts : Std.HashMap Nat ConstExpr := {}
  constJsons : Std.HashMap Nat Json := {}
  traitRefs : Std.HashMap Nat TraitRef := {}
  inhabited : Std.HashMap Nat InhabitedPred := {}
  sizeExprs : Std.HashMap Nat (Option Nat) := {}

private abbrev ParseM := StateT ParseState (Except String)

/-! ## Low-Level JSON Helpers -/

private def getField? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok v => some v
  | .error _ => none

private def getField (j : Json) (k : String) : ParseM Json :=
  match j.getObjVal? k with
  | .ok v => return v
  | .error e => throw s!"missing JSON field `{k}`: {e}"

private def asStr (j : Json) : ParseM String :=
  match j.getStr? with
  | .ok s => return s
  | .error e => throw s!"expected JSON string: {e}"

private def asBool (j : Json) : ParseM Bool :=
  match j.getBool? with
  | .ok b => return b
  | .error e => throw s!"expected JSON bool: {e}"

private def asNat (j : Json) : ParseM Nat :=
  match j.getNat? with
  | .ok n => return n
  | .error _ =>
    match j.getStr? with
    | .ok s =>
      match s.toNat? with
      | some n => return n
      | none => throw s!"expected Nat, got string `{s}`"
    | .error e => throw s!"expected Nat: {e}"

private def asInt (j : Json) : ParseM Int :=
  match j.getInt? with
  | .ok n => return n
  | .error _ =>
    match j.getStr? with
    | .ok s =>
      match s.toInt? with
      | some n => return n
      | none => throw s!"expected Int, got string `{s}`"
    | .error e => throw s!"expected Int: {e}"

private def asArr (j : Json) : ParseM (Array Json) :=
  match j.getArr? with
  | .ok a => return a
  | .error e => throw s!"expected JSON array: {e}"

private def asOpt {α : Type} (p : Json → ParseM α) (j : Json) : ParseM (Option α) :=
  if j.isNull then return none else return some (← p j)

private def isDedupWrapper (j : Json) : Bool :=
  match j with
  | .obj m =>
    m.size == 1 && (m.contains "Untagged" || m.contains "Value" || m.contains "Deduplicated")
  | _ => false

private def parseTaggedVariant (j : Json) : ParseM (String × Option Json) :=
  match j with
  | .str s => return (s, none)
  | .obj m =>
    match m.toList with
    | [(k, v)] => return (k, some v)
    | _ => throw s!"expected single-key tagged enum object, got {j.compress.take 120}"
  | _ => throw s!"expected enum tag string or object, got {j.compress.take 120}"

private def parseDedup {α : Type}
    (getTbl : ParseState → Std.HashMap Nat α)
    (setTbl : ParseState → Std.HashMap Nat α → ParseState)
    (label : String)
    (p : Json → ParseM α)
    (j : Json) : ParseM α := do
  if let some inner := getField? j "Untagged" then
    p inner
  else if let some pair := getField? j "Value" then
    let arr ← asArr pair
    if h : arr.size = 2 then
      let id ← asNat arr[0]
      let v ← p arr[1]
      modify fun st => setTbl st ((getTbl st).insert id v)
      return v
    else
      throw s!"malformed SerDedup::Value for {label}"
  else if let some idJson := getField? j "Deduplicated" then
    let id ← asNat idJson
    match (getTbl (← get))[id]? with
    | some v => return v
    | none => throw s!"missing deduplicated {label} #{id}"
  else
    p j

/-! ## Primitives, Scalars, and Metadata -/

private def parseIntTy (j : Json) : ParseM IntTy := do
  match ← asStr j with
  | "Isize" => return .Isize
  | "I8" => return .I8
  | "I16" => return .I16
  | "I32" => return .I32
  | "I64" => return .I64
  | "I128" => return .I128
  | s => throw s!"unknown IntTy `{s}`"

private def parseUIntTy (j : Json) : ParseM UIntTy := do
  match ← asStr j with
  | "Usize" => return .Usize
  | "U8" => return .U8
  | "U16" => return .U16
  | "U32" => return .U32
  | "U64" => return .U64
  | "U128" => return .U128
  | s => throw s!"unknown UIntTy `{s}`"

private def parseIntegerTy (j : Json) : ParseM IntegerTy := do
  let (tag, payload) ← parseTaggedVariant j
  let some v := payload | throw s!"expected payload for IntegerTy `{tag}`"
  match tag with
  | "Signed" => return .Signed (← parseIntTy v)
  | "Unsigned" => return .Unsigned (← parseUIntTy v)
  | _ => throw s!"unknown IntegerTy `{tag}`"

private def parseIntegerValue (j : Json) : ParseM IntegerValue := do
  let (tag, payload) ← parseTaggedVariant j
  let some v := payload | throw s!"expected payload for IntegerValue `{tag}`"
  let arr ← asArr v
  if h : arr.size = 2 then
    match tag with
    | "Signed" => return { ty := .Signed (← parseIntTy arr[0]), value := ← asInt arr[1] }
    | "Unsigned" => return { ty := .Unsigned (← parseUIntTy arr[0]), value := ← asInt arr[1] }
    | _ => throw s!"unknown IntegerValue `{tag}`"
  else
    throw s!"expected 2-element array for IntegerValue `{tag}`"

private def parseScalarTy (j : Json) : ParseM ScalarTy := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "Integer", some v => return .Integer (← parseIntegerTy v)
  | "Float", some v => return .Float (v.getStr?.toOption.getD v.compress)
  | "Bool", _ => return .Bool
  | "Char", _ => return .Char
  | _, _ => throw s!"unknown ScalarTy `{tag}`"

private def parseRefKind (j : Json) : ParseM RefKind := do
  match ← asStr j with
  | "Mut" => return .Mut
  | "Shared" => return .Shared
  | s => throw s!"unknown RefKind `{s}`"

private def parseDbVar (j : Json) : ParseM DbVar := do
  let (tag, payload) ← parseTaggedVariant j
  let some v := payload | throw s!"expected payload for DeBruijnVar `{tag}`"
  match tag with
  | "Bound" =>
    let arr ← asArr v
    if h : arr.size = 2 then
      return { depth := ← asNat arr[0], id := ← asNat arr[1] }
    else throw "expected 2-element array for DeBruijnVar::Bound"
  | "Free" => return { depth := 0, id := ← asNat v, isFree := true }
  | _ => throw s!"unknown DeBruijnVar `{tag}`"

private def parseBuiltinTy (j : Json) : ParseM BuiltinTy := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "Tuple", some v => return .Tuple (← asNat v)
  | "Box", _ => return .Box
  | "Str", _ => return .Str
  | _, _ => return .Other tag

private def parseOverflowMode (j : Json) : ParseM OverflowMode := do
  match ← asStr j with
  | "Wrap" => return .Wrap
  | "Panic" => return .Panic
  | "UB" => return .UB
  | s => throw s!"unknown OverflowMode `{s}`"

private def parseBinOp (j : Json) : ParseM BinOp := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "BitXor", _ => return .BitXor
  | "BitAnd", _ => return .BitAnd
  | "BitOr", _ => return .BitOr
  | "Eq", _ => return .Eq
  | "Lt", _ => return .Lt
  | "Le", _ => return .Le
  | "Ne", _ => return .Ne
  | "Ge", _ => return .Ge
  | "Gt", _ => return .Gt
  | "Add", some v => return .Add (← parseOverflowMode v)
  | "Sub", some v => return .Sub (← parseOverflowMode v)
  | "Mul", some v => return .Mul (← parseOverflowMode v)
  | "Div", some v => return .Div (← parseOverflowMode v)
  | "Rem", some v => return .Rem (← parseOverflowMode v)
  | "AddChecked", _ => return .AddChecked
  | "SubChecked", _ => return .SubChecked
  | "MulChecked", _ => return .MulChecked
  | "Shl", some v => return .Shl (← parseOverflowMode v)
  | "Shr", some v => return .Shr (← parseOverflowMode v)
  | "Offset", _ => return .Offset
  | "Cmp", _ => return .Cmp
  | _, _ => throw s!"unknown BinOp `{tag}`"

private def parseBorrowKind (j : Json) : ParseM BorrowKind := do
  let (tag, _) ← parseTaggedVariant j
  match tag with
  | "Shared" => return .Shared
  | "Mut" => return .Mut
  | "TwoPhaseMut" => return .TwoPhaseMut
  | "Shallow" => return .Shallow
  | "UniqueImmutable" => return .UniqueImmutable
  | "Fake" => return .Fake
  | _ => throw s!"unknown BorrowKind `{tag}`"

private def parseBuiltinFunId (j : Json) : ParseM BuiltinFunId := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "ArrayToSliceShared", _ => return .ArrayToSliceShared
  | "ArrayToSliceMut", _ => return .ArrayToSliceMut
  | "ArrayRepeat", _ => return .ArrayRepeat
  | "Index", some v =>
    let isArray ← asBool (← getField v "is_array")
    let mutbl ← asBool (← getField v "mutability")
    let fromEnd ← asBool (← getField v "from_end")
    return .Index isArray mutbl fromEnd
  | _, _ => return .Other tag

private def parseReprOptions (ptrSize : Nat) (j : Json) : ParseM ReprOptions := do
  let algoStr ← asStr (← getField j "repr_algo")
  let reprAlgo : ReprAlgorithm := match algoStr with
    | "C" => .C
    | "Simd" => .Simd
    | _ => .Rust
  let alignModif ← asOpt (fun am => do
    let (tag, payload) ← parseTaggedVariant am
    let some v := payload | throw s!"expected payload for AlignmentModifier `{tag}`"
    match tag with
    | "Align" => return .Align (← asNat v)
    | "Pack" => return .Pack (← asNat v)
    | _ => throw s!"unknown AlignmentModifier `{tag}`") (← getField j "align_modif")
  let transparent ← asBool (← getField j "transparent")
  let explicitDiscrType ← asOpt (fun it => do
    return (← parseIntegerTy it).toMini ptrSize) (← getField j "explicit_discr_type")
  return { reprAlgo, alignModif, transparent, explicitDiscrType }

private def parseLangItem (j : Json) : Option String :=
  if j.isNull then none
  else match j with
    | .str s => some s
    | .obj m => m.toList.head?.map Prod.fst
    | _ => none

private def parseAttrNoWritable (attrInfo : Json) : Bool :=
  match getField? attrInfo "attributes" with
  | some (.arr attrs) =>
    attrs.any fun a =>
      match a with
      | .str s => s == "RustcNoWritable"
      | .obj m => m.contains "RustcNoWritable"
      | _ => false
  | _ => false

/-! ## Mutually Recursive Dedup-Aware Parsers -/

mutual
  private partial def parseRegion (j : Json) : ParseM Unit := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "Lub", some v => let _ ← parseTy v
    | _, _ => pure ()

  private partial def parseRegionArgs (j : Json) : ParseM Unit := do
    if let some regs := getField? j "regions" then
      for r in (← asArr regs) do
        parseRegion r

  private partial def parseOutlivesPred (j : Json) : ParseM Unit := do
    let pair ← asArr j
    if h : pair.size = 2 then
      parseRegion pair[0]
      parseRegion pair[1]

  private partial def parseRegionBinder {α : Type} (p : Json → ParseM α) (j : Json) : ParseM α := do
    -- Rust RegionBinder<T> field order: regions, outlives, skip_binder
    if let some ols := getField? j "outlives" then
      for ol in (← asArr ols) do
        parseRegionBinder parseOutlivesPred ol
    p (← getField j "skip_binder")

  private partial def parseGenericArgs (j : Json) : ParseM GenericArgs := do
    -- Rust field order: regions, types, const_generics, trait_refs
    if let some regs := getField? j "regions" then
      for r in (← asArr regs) do
        parseRegion r
    let types ← (← asArr (← getField j "types")).toList.mapM parseTy
    let constGenerics ← (← asArr (← getField j "const_generics")).toList.mapM parseConstExpr
    let traitRefs ← (← asArr (← getField j "trait_refs")).toList.mapM parsePolyTraitRef
    return { types, constGenerics, traitRefs }

  private partial def parseTypeDeclRef (j : Json) : ParseM TypeDeclRef := do
    let id ← asNat (← getField j "id")
    let generics ← parseGenericArgs (← getField j "generics")
    let builtin ← match getField? j "builtin" with
      | some b => asOpt parseBuiltinTy b
      | none => pure none
    return { id, generics, builtin }

  private partial def parseTraitDeclRef (j : Json) : ParseM TraitDeclRef := do
    let id ← asNat (← getField j "id")
    let generics ← parseGenericArgs (← getField j "generics")
    return { id, generics }

  private partial def parseTraitImplRef (j : Json) : ParseM TraitImplRef := do
    let id ← asNat (← getField j "id")
    let generics ← parseGenericArgs (← getField j "generics")
    return { id, generics }

  private partial def parseGlobalDeclRef (j : Json) : ParseM (GlobalDeclId × GenericArgs) := do
    let id ← asNat (← getField j "id")
    let generics ← parseGenericArgs (← getField j "generics")
    return (id, generics)

  private partial def parseFunDeclRef (j : Json) : ParseM (FunDeclId × GenericArgs) := do
    let id ← asNat (← getField j "id")
    let generics ← parseGenericArgs (← getField j "generics")
    return (id, generics)

  private partial def parsePolyTraitRef (j : Json) : ParseM TraitRef := do
    let tr ← parseRegionBinder parseTraitRef j
    return unshiftTraitRef tr

  private partial def parseTraitAssocTyImpl (j : Json) : ParseM (Ty × List TraitRef) := do
    -- Rust field order: value, implied_trait_refs
    let aty ← parseTy (← getField j "value")
    let mut clauses : List TraitRef := []
    for itr in (← asArr (← getField j "implied_trait_refs")) do
      clauses := clauses ++ [← parsePolyTraitRef itr]
    return (aty, clauses)

  private partial def parseGenericParams (j : Json) : ParseM GenericParams := do
    -- Rust field order: regions, types, const_generics, trait_clauses, outlives, trait_type_constraints
    let regions ← asArr (← getField j "regions")
    let types ← asArr (← getField j "types")
    let constGenerics ← asArr (← getField j "const_generics")
    for cg in constGenerics do
      if let some tyJ := getField? cg "ty" then
        let _ ← parseTy tyJ
    let traitClauses ← asArr (← getField j "trait_clauses")
    for tc in traitClauses do
      let trBinder ← getField tc "trait_"
      let _ ← parseRegionBinder parseTraitDeclRef trBinder
    if let some outlivesJ := getField? j "outlives" then
      for ol in (← asArr outlivesJ) do
        parseRegionBinder parseOutlivesPred ol
    if let some ttcJ := getField? j "trait_type_constraints" then
      for ttc in (← asArr ttcJ) do
        parseRegionBinder (fun sb => do
          let _ ← parseTraitRef (← getField sb "trait_ref")
          if let some gJ := getField? sb "generics" then
            let _ ← parseGenericArgs gJ
          let _ ← parseTy (← getField sb "ty")) ttc
    return {
      numRegions := regions.size
      numTypes := types.size
      numConsts := constGenerics.size
      numTraitClauses := traitClauses.size
    }

  private partial def parseTypePattern (j : Json) : ParseM TypePattern := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "NotNull", _ => return .NotNull
    | "Range", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let lo ← asOpt parseConstExpr arr[0]
        let hi ← asOpt parseConstExpr arr[1]
        return .Range lo hi
      else throw "malformed TypePattern::Range"
    | "OrPattern", some v =>
      let ps ← (← asArr v).toList.mapM parseTypePattern
      return .OrPattern ps
    | _, _ => return .Other tag

  private partial def parseDynPredicate (j : Json) : ParseM (Option TraitDeclId) := do
    -- Rust: DynPredicate { binder: Binder<Ty> }
    let binder ← getField j "binder"
    let params ← getField binder "params"
    let _ ← parseGenericParams params
    let _ ← parseTy (← getField binder "skip_binder")
    -- First trait clause's trait id (if any) serves as principal vtable trait id.
    let clauses ← asArr (← getField params "trait_clauses")
    if h : 0 < clauses.size then
      let trBinder ← getField clauses[0] "trait_"
      let sb ← getField trBinder "skip_binder"
      return some (← asNat (← getField sb "id"))
    else
      return none

  private partial def parseFunSigRaw (j : Json) : ParseM FunSig := do
    -- Rust field order: is_unsafe, abi, is_variadic, inputs, output
    let isUnsafe ← asBool (← getField j "is_unsafe")
    let abiJ ← getField j "abi"
    let abi := match abiJ with
      | .str s => s
      | .obj m => m.toList.head?.map Prod.fst |>.getD "Rust"
      | _ => "Rust"
    let inputs ← (← asArr (← getField j "inputs")).toList.mapM parseTy
    let output ← parseTy (← getField j "output")
    return { isUnsafe, abi, inputs, output }

  private partial def parseTyRaw (j : Json) : ParseM Ty := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "Scalar", some v => return .Scalar (← parseScalarTy v)
    | "Array", some v =>
      let arr ← asArr v
      if h : arr.size = 3 then
        let elem ← parseTy arr[0]
        let len ← parseConstExpr arr[1]
        let _ ← asOpt parseTraitRef arr[2]
        return .Array elem len
      else throw "malformed TyKind::Array"
    | "Slice", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let elem ← parseTy arr[0]
        let _ ← asOpt parseTraitRef arr[1]
        return .Slice elem
      else throw "malformed TyKind::Slice"
    | "Adt", some v => return .Adt (← parseTypeDeclRef v)
    | "Ref", some v =>
      let arr ← asArr v
      if h : arr.size = 3 then
        parseRegion arr[0]
        let pointee ← parseTy arr[1]
        let kind ← parseRefKind arr[2]
        return .Ref pointee kind
      else throw "malformed TyKind::Ref"
    | "RawPtr", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let pointee ← parseTy arr[0]
        let kind ← parseRefKind arr[1]
        return .RawPtr pointee kind
      else throw "malformed TyKind::RawPtr"
    | "FnDef", some v =>
      let fp ← parseRegionBinder parseFnPtr v
      return .FnDef (unshiftFnPtr fp)
    | "FnPtr", some v =>
      let sig ← parseRegionBinder parseFunSigRaw v
      return .FnPtr sig.abi
    | "DynTrait", some v =>
      return .DynTrait (← parseDynPredicate v)
    | "Pattern", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let base ← parseTy arr[0]
        let pat ← parseTypePattern arr[1]
        return .Pattern base pat
      else throw "malformed TyKind::Pattern"
    | "Never", _ => return .Never
    | "TypeVar", some v => return .TypeVar (← parseDbVar v)
    | "TraitType", some v =>
      let arr ← asArr v
      if h : arr.size = 3 then
        let tr ← parseTraitRef arr[0]
        let assocId ← asNat arr[1]
        let generics ← parseGenericArgs arr[2]
        return .TraitType tr assocId generics
      else throw "malformed TyKind::TraitType"
    | "PtrMetadata", some v => return .PtrMetadata (← parseTy v)
    | "Error", some v => return .Error (v.getStr?.toOption.getD v.compress)
    | _, _ => throw s!"unknown TyKind `{tag}`"

  private partial def parseTy (j : Json) : ParseM Ty :=
    parseDedup (·.tys) (fun st m => { st with tys := m }) "Ty" parseTyRaw j

  private partial def parseTraitRefRaw (j : Json) : ParseM TraitRef := do
    -- Rust field order: kind, trait_decl_ref
    let kindJ ← getField j "kind"
    let (tag, payload) ← parseTaggedVariant kindJ
    let kind : TraitRefKind ← match tag, payload with
      | "TraitImpl", some v => pure (.TraitImpl (← parseTraitImplRef v))
      | "Clause", some v =>
        let arr ← asArr v
        if h : 0 < arr.size then
          let db ← parseDbVar arr[0]
          if h2 : 1 < arr.size then
            parseRegionArgs arr[1]
          pure (.Clause db)
        else throw "malformed TraitRefKind::Clause"
      | "ParentClause", some v =>
        let arr ← asArr v
        if h : arr.size ≥ 2 then
          let base ← parseTraitRef arr[0]
          let cid ← asNat arr[1]
          if h2 : arr.size ≥ 3 then
            parseRegionArgs arr[2]
          pure (.ParentClause base cid)
        else throw "malformed TraitRefKind::ParentClause"
      | "ItemClause", some v =>
        let base ← parseTraitRef (← getField v "trait_ref")
        let assocId ← asNat (← getField v "type_id")
        let _ ← parseGenericArgs (← getField v "generics")
        let cid ← asNat (← getField v "clause_id")
        if let some ca := getField? v "clause_args" then
          parseRegionArgs ca
        pure (.ItemClause base assocId cid)
      | "SelfId", _ => pure .SelfId
      | "BuiltinOrAuto", some v =>
        -- Rust field order: builtin_data, parent_trait_refs, types, vtable
        let isNoop := match getField? v "builtin_data" with
          | some bd =>
            match bd with
            | .str s => s == "NoopDestruct"
            | .obj m => m.contains "NoopDestruct"
            | _ => false
          | none => false
        let mut parentRefs : List TraitRef := []
        if let some parentClauses := getField? v "parent_trait_refs" then
          for pc in (← asArr parentClauses) do
            parentRefs := parentRefs ++ [← parsePolyTraitRef pc]
        let mut assocTypes : List (AssocTypeId × Ty) := []
        if let some typesJ := getField? v "types" then
          let typesArr ← asArr typesJ
          for aid in [0:typesArr.size] do
            let tb := typesArr[aid]!
            if tb.isNull then continue
            let aty ←
              if let some paramsJ := getField? tb "params" then
                let _ ← parseGenericParams paramsJ
                let (ty, _) ← parseTraitAssocTyImpl (← getField tb "skip_binder")
                pure (unshiftTy ty)
              else
                let (ty, _) ← parseTraitAssocTyImpl tb
                pure ty
            assocTypes := assocTypes ++ [(aid, aty)]
        if let some vtJ := getField? v "vtable" then
          let _ ← asOpt parseGlobalDeclRef vtJ
        pure (.BuiltinOrAuto isNoop parentRefs assocTypes)
      | "Dyn", _ => pure .Dyn
      | "Unknown", some v => pure (.Unknown (v.getStr?.toOption.getD v.compress))
      | _, _ => pure (.Unknown tag)
    let tdRef ← parseTraitDeclRef (← getField j "trait_decl_ref")
    return { kind, traitDeclId := tdRef.id, traitGenerics := tdRef.generics }

  private partial def parseTraitRef (j : Json) : ParseM TraitRef :=
    parseDedup (·.traitRefs) (fun st m => { st with traitRefs := m }) "TraitRef" parseTraitRefRaw j

  private partial def parseFnId (j : Json) : ParseM FnId := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "Fun", some v => return .Fun (← asNat v)
    | "Trait", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let tr ← parseTraitRef arr[0]
        let mid ← asNat arr[1]
        return .Trait tr mid
      else throw "malformed FnId::Trait"
    | "Builtin", some v => return .Builtin (← parseBuiltinFunId v)
    | _, _ => throw s!"unknown FnId `{tag}`"

  private partial def parseFnPtr (j : Json) : ParseM FnPtr := do
    let kind ← parseFnId (← getField j "kind")
    let generics ← parseGenericArgs (← getField j "generics")
    return { kind, generics }

  private partial def parseCastKind (j : Json) : ParseM CastKind := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "Scalar", some v => return .Scalar (← parseScalarTy v)
    | "RawPtr", some v => return .RawPtr (← parseTy v)
    | "FnPtr", some v => return .FnPtr (← parseTy v)
    | "PtrExposeProvenance", _ => return .Other tag
    | "PtrWithExposedProvenance", some v =>
      let _ ← parseTy v
      return .Other tag
    | "FnDefToFnPtr", _ | "FnPtrToUnsafe", _ => return .Other tag
    | "Subtype", some v =>
      let _ ← parseTy v
      return .Other tag
    | "Unsize", some v =>
      -- Rust: Unsize(Ty, UnsizingMetadata, MetadataPath) where MetadataPath = ThinVec<FieldId>
      let arr ← asArr v
      if h : arr.size ≥ 1 then
        let target ← parseTy arr[0]
        let metadata ← if h2 : arr.size ≥ 2 then parseUnsizingMetadata arr[1] else pure .Unknown
        let path ← if h3 : arr.size ≥ 3 then (← asArr arr[2]).toList.mapM asNat else pure []
        return .Unsize target metadata path
      else throw "malformed CastKind::Unsize"
    | "Transmute", some v => return .Transmute (← parseTy v)
    | "BoxDerefTransmute", some v =>
      let _ ← parseTy v
      return .Other tag
    | "Concretize", some v =>
      -- Rust: Concretize(Ty, MetadataPath)
      if let .ok arr := v.getArr? then
        if h : 0 < arr.size then
          let target ← parseTy arr[0]
          let path ← if h2 : arr.size ≥ 2 then (← asArr arr[1]).toList.mapM asNat else pure []
          return .Concretize target path
        else throw "malformed CastKind::Concretize"
      else
        return .Concretize (← parseTy v) []
    | "TwoPhaseTexture", _ => return .Other tag
    | _, some v =>
      if isDedupWrapper v then let _ ← parseTy v
      return .Other tag
    | _, none => return .Other tag

  private partial def parseUnsizingMetadata (j : Json) : ParseM UnsizingMetadata := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "Length", some v => return .Length (← parseConstExpr v)
    | "VTable", some v =>
      -- Rust: VTable(Box<PolyTraitRef>, ConstantExpr)
      let arr ← asArr v
      if h : arr.size = 2 then
        let tr ← parsePolyTraitRef arr[0]
        let vt ← parseConstExpr arr[1]
        return .VTable tr vt
      else throw "malformed UnsizingMetadata::VTable"
    | "VTableUpcast", some v =>
      let path ← (← asArr v).toList.mapM asNat
      return .VTableUpcast path
    | "VTableUpcast", none => return .VTableUpcast []
    | "UnsizeClause", some v => return .UnsizeClause (← parseTraitRef v)
    | "CoerceUnsizedClause", some v => return .CoerceUnsizedClause (← parseTraitRef v)
    | _, _ => return .Unknown

  private partial def parseGlobalProvenance (j : Json) : ParseM (Option (GlobalDeclId × GenericArgs)) := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "Global", some v =>
      let (gid, g) ← parseGlobalDeclRef v
      return some (gid, g)
    | "Function", some v =>
      -- Rust: Function(FnPtr, Ty)
      if let .ok arr := v.getArr? then
        if h : arr.size = 2 then
          let _ ← parseFnPtr arr[0]
          let _ ← parseTy arr[1]
        else throw "malformed GlobalProvenance::Function"
      else
        let _ ← parseFnPtr v
      return none
    | "TypeId", some v =>
      let _ ← parseTy v
      return none
    | _, _ => return none

  private partial def parseGlobalPlace (j : Json) : ParseM (Option (GlobalDeclId × GenericArgs)) := do
    let kindJ ← getField j "kind"
    let (tag, payload) ← parseTaggedVariant kindJ
    let mut res : Option (GlobalDeclId × GenericArgs) := none
    match tag, payload with
    | "Global", some v => res ← parseGlobalProvenance v
    | "Value", some v => let _ ← parseConstExpr v
    | "Projection", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let _ ← parseGlobalPlace arr[0]
        let (ptag, ppayload) ← parseTaggedVariant arr[1]
        match ptag, ppayload with
        | "Offset", some ov =>
          -- Rust: Offset { count, ty: Option<Ty>, in_bounds, pointee_is_sized: Option<TraitRef> }
          if let some tyJ := getField? ov "ty" then
            let _ ← asOpt parseTy tyJ
          if let some szJ := getField? ov "pointee_is_sized" then
            let _ ← asOpt parseTraitRef szJ
        | _, _ => pure ()
    | _, _ => pure ()
    let _ ← parseTy (← getField j "ty")
    return res

  private partial def parseRawByte (j : Json) : ParseM (Option UInt8) := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "Uninit", _ => return none
    | "Value", some v => return some (UInt8.ofNat (← asNat v))
    | "Provenance", some v =>
      let _ ← parseGlobalProvenance (← getField v "provenance")
      return none
    | _, _ => return none

  private partial def parseConstExprRaw (j : Json) : ParseM ConstExpr := do
    -- Rust: (ConstantExprKind, Ty) serialized as a 2-element array
    let arr ← asArr j
    if h : arr.size = 2 then
      let (tag, payload) ← parseTaggedVariant arr[0]
      let kind : ConstExprKind ← match tag, payload with
        | "Bool", some v => pure (.Bool (← asBool v))
        | "Integer", some v => pure (.Integer (← parseIntegerValue v))
        | "Char", some v =>
          let s ← asStr v
          pure (.Char (s.toList.headD '\x00'))
        | "Float", some v => pure (.Float v.compress)
        | "Adt", some v =>
          let a ← asArr v
          if h2 : a.size = 2 then
            let vid ← asOpt asNat a[0]
            let fields ← (← asArr a[1]).toList.mapM parseConstExpr
            pure (.Adt vid fields)
          else
            pure (.Opaque "Adt")
        | "Array", some v =>
          for e in (← asArr v) do
            let _ ← parseConstExpr e
          pure (.Opaque "Array")
        | "Ref", some v =>
          let a ← asArr v
          if h2 : a.size = 2 then
            let gp ← parseGlobalPlace a[0]
            let um ← asOpt parseUnsizingMetadata a[1]
            match gp, um with
            | some (gid, g), none => pure (.RefGlobal gid g)
            | _, _ => pure (.Opaque "Ref")
          else
            pure (.Opaque "Ref")
        | "Ptr", some v =>
          let a ← asArr v
          if h2 : a.size = 3 then
            let _ ← parseGlobalPlace a[1]
            let _ ← asOpt parseUnsizingMetadata a[2]
          pure (.Opaque "Ptr")
        | "Str", some v => pure (.Str (← asStr v))
        | "ByteStr", some v =>
          let bs ← (← asArr v).toList.mapM fun x => return UInt8.ofNat (← asNat x)
          pure (.ByteStr bs)
        | "FnDef", some v => pure (.FnDef (← parseFnPtr v))
        | "FnPtr", some v => pure (.FnPtr (← parseFnPtr v))
        | "Cast", some v =>
          let a ← asArr v
          if h2 : a.size = 2 then
            let inner ← parseConstExpr a[0]
            let _ ← parseCastKind a[1]
            pure (.Cast inner)
          else
            pure (.Opaque "Cast")
        | "PtrNoProvenance", some v => pure (.PtrNoProvenance (← asInt v))
        | "ExternSymbol", some v => pure (.Opaque s!"ExternSymbol({v.compress})")
        | "TypeId", some v =>
          let _ ← parseTy v
          pure (.Opaque "TypeId")
        | "RawMemory", some v =>
          let bs ← (← asArr v).toList.mapM parseRawByte
          pure (.RawMemory bs)
        | "Var", some v => pure (.Var (← parseDbVar v))
        | "Global", some v =>
          let (gid, g) ← parseGlobalDeclRef v
          pure (.Global gid g)
        | "Call", some v =>
          let a ← asArr v
          if h2 : a.size = 2 then
            let fp ← parseFnPtr a[0]
            let args ← (← asArr a[1]).toList.mapM parseConstExpr
            pure (.Call fp args)
          else
            pure (.Opaque "Call")
        | "TraitConst", some v =>
          let a ← asArr v
          if h2 : a.size ≥ 2 then
            let tr ← parseTraitRef a[0]
            let cid ← asNat a[1]
            pure (.TraitConst tr cid)
          else throw "malformed ConstantExprKind::TraitConst"
        | "VTableRef", some v =>
          pure (.VTableRef (← parsePolyTraitRef v))
        | "Discriminant", some v =>
          let a ← asArr v
          if h2 : a.size = 2 then
            let tref ← parseTypeDeclRef a[0]
            let vid ← asNat a[1]
            pure (.Discriminant tref vid)
          else throw "malformed ConstantExprKind::Discriminant"
        | "Repeat", some v =>
          let val ← parseConstExpr (← getField v "value")
          let cnt ← parseConstExpr (← getField v "count")
          let _ ← asOpt parseTraitRef (← getField v "value_is_sized")
          pure (.Repeat val cnt)
        | "SizeOf", some v => pure (.SizeOf (← parseTy v))
        | "AlignOf", some v => pure (.AlignOf (← parseTy v))
        | "OffsetOf", some v =>
          let a ← asArr v
          if h2 : a.size = 3 then
            let tref ← parseTypeDeclRef a[0]
            let vid ← asOpt asNat a[1]
            let fid ← asNat a[2]
            pure (.OffsetOf tref vid fid)
          else throw "malformed ConstantExprKind::OffsetOf"
        | "Opaque", some v => pure (.Opaque (v.getStr?.toOption.getD v.compress))
        | _, _ => pure (.Opaque tag)
      let ty ← parseTy arr[1]
      return { kind, ty }
    else
      throw s!"expected 2-element array for ConstantExpr, got {j.compress.take 120}"

  private partial def parseConstExpr (j : Json) : ParseM ConstExpr := do
    if let some pair := getField? j "Value" then
      let arr ← asArr pair
      if h : arr.size = 2 then
        let id ← asNat arr[0]
        modify fun st => { st with constJsons := st.constJsons.insert id arr[1] }
    parseDedup (·.consts) (fun st m => { st with consts := m }) "ConstantExpr" parseConstExprRaw j
end

/-! ## Layout, InhabitedPredicate, and SizeExpr Parsers -/

mutual
  private partial def parseInhabitedRaw (j : Json) : ParseM InhabitedPred := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "True", _ => return .True
    | "False", _ => return .False
    | "ConstIsZero", some v => return .ConstIsZero (← parseConstExpr v)
    | "GenericType", some v => return .GenericType (← parseTy v)
    | "And", some v => return .And (← (← asArr v).toList.mapM parseInhabited)
    | "Or", some v => return .Or (← (← asArr v).toList.mapM parseInhabited)
    | _, _ => throw s!"unknown InhabitedPredicate `{tag}`"

  private partial def parseInhabited (j : Json) : ParseM InhabitedPred :=
    parseDedup (·.inhabited) (fun st m => { st with inhabited := m }) "InhabitedPredicate" parseInhabitedRaw j
end

mutual
  private partial def parseSizeExprRaw (j : Json) : ParseM (Option Nat) := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "Constant", some v =>
      let c ← parseConstExpr v
      match c.kind with
      | .Integer iv =>
        if iv.value ≥ 0 then return some iv.value.toNat else return none
      | _ => return none
    | "FromMetadata", _ => return none
    | "Max", some v =>
      for x in (← asArr v) do
        let _ ← parseSizeExpr x
      return none
    | "Min", some v =>
      for x in (← asArr v) do
        let _ ← parseSizeExpr x
      return none
    | "Plus", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let _ ← parseSizeExpr arr[0]
        let _ ← parseSizeExpr arr[1]
      return none
    | "Scale", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let _ ← parseSizeExpr arr[0]
        let _ ← parseConstExpr arr[1]
      return none
    | "AtLeast", some v =>
      let _ ← parseSizeExpr v
      return none
    | "AlignTo", some v =>
      let _ ← parseSizeExpr (← getField v "base")
      let _ ← parseSizeExpr (← getField v "target_align")
      return none
    | "IfInhabited", some v =>
      let _ ← parseTy (← getField v "ty")
      let _ ← parseSizeExpr (← getField v "then_size")
      let _ ← parseSizeExpr (← getField v "else_size")
      return none
    | _, _ => return none

  private partial def parseSizeExpr (j : Json) : ParseM (Option Nat) :=
    parseDedup (·.sizeExprs) (fun st m => { st with sizeExprs := m }) "SizeExpr" parseSizeExprRaw j
end

private def parseSizeField (j : Json) : ParseM (Option Nat) := do
  -- Rust field order: chosen, guarantee
  let chosen ← asOpt parseSizeExpr (← getField j "chosen")
  let _ ← asOpt parseSizeExpr (← getField j "guarantee")
  return chosen.join

private def parseOffsetExpr (j : Json) : ParseM (Option Nat) := do
  -- Rust field order: guarantee, chosen
  let _ ← asOpt (fun g => do
    let (tag, payload) ← parseTaggedVariant g
    match tag, payload with
    | "AtOffset", some v => let _ ← parseSizeExpr v
    | "GuaranteedAlignment", some v => let _ ← parseSizeExpr v
    | _, _ => pure ()) (← getField j "guarantee")
  asOpt asNat (← getField j "chosen")

private partial def parseDiscriminator (j : Json) : ParseM RawDiscriminator := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "Known", some v => return .Known (← asNat v)
  | "Invalid", _ => return .Invalid
  | "Branch", some v =>
    -- Rust field order: offset, int_ty, children, fallback
    let offset ← parseOffsetExpr (← getField v "offset")
    let intTy ← parseIntegerTy (← getField v "int_ty")
    let children ← (← asArr (← getField v "children")).toList.mapM fun entry => do
      let pair ← asArr entry
      if h : pair.size = 2 then
        let lo ← parseIntegerValue (← getField pair[0] "start")
        let hi ← parseIntegerValue (← getField pair[0] "end")
        let sub ← parseDiscriminator pair[1]
        return (lo, hi, sub)
      else throw "malformed Discriminator::Branch child"
    let fallback ← parseDiscriminator (← getField v "fallback")
    return .Branch offset intTy children fallback
  | _, _ => throw s!"unknown Discriminator `{tag}`"

private def parseVariantLayout (j : Json) : ParseM RawVariantLayout := do
  -- Rust field order: field_offsets, inhabited, tagger
  let fieldOffsets ← (← asArr (← getField j "field_offsets")).toList.mapM parseOffsetExpr
  let inhabited ← parseInhabited (← getField j "inhabited")
  let tagger ← (← asArr (← getField j "tagger")).toList.mapM fun entry => do
    let pair ← asArr entry
    if h : pair.size = 2 then
      return (← asNat pair[0], ← parseIntegerValue pair[1])
    else throw "malformed VariantLayout::tagger entry"
  return { fieldOffsets, inhabited, tagger }

private def parseLayout (ptrSize : Nat) (j : Json) : ParseM RawLayout := do
  -- Rust field order: size, align, discriminator, inhabited, variant_layouts, union_chunks, repr
  let size ← parseSizeField (← getField j "size")
  let align ← parseSizeField (← getField j "align")
  let discriminator ← asOpt parseDiscriminator (← getField j "discriminator")
  let inhabited ← parseInhabited (← getField j "inhabited")
  let variantLayouts ← (← asArr (← getField j "variant_layouts")).toList.mapM (asOpt parseVariantLayout)
  let unionChunks ← asOpt (fun arrJ => do
    (← asArr arrJ).toList.mapM fun pairJ => do
      let p ← asArr pairJ
      if h : p.size = 2 then return (← asNat p[0], ← asNat p[1])
      else throw "malformed union_chunks entry") (← getField j "union_chunks")
  let repr ← parseReprOptions ptrSize (← getField j "repr")
  return { size, align, discriminator, inhabited, variantLayouts, unionChunks, repr }

private def parseTargetLayouts (ptrSize : Nat) (j : Json) : ParseM (List (String × RawLayout)) := do
  (← asArr j).toList.mapM fun entry => do
    let k ← asStr (← getField entry "key")
    let v ← parseLayout ptrSize (← getField entry "value")
    return (k, v)

/-! ## Item Names & Metadata -/

private partial def parseName (j : Json) : ParseM (String × String) := do
  let elems ← asArr j
  let mut parts : List String := []
  for pe in elems do
    let (tag, payload) ← parseTaggedVariant pe
    match tag, payload with
    | "Ident", some v =>
      let arr ← asArr v
      if h : 0 < arr.size then parts := parts ++ [← asStr arr[0]]
    | "Impl", some v =>
      let (itag, ipay) ← parseTaggedVariant v
      match itag, ipay with
      | "Ty", some binder =>
        -- Rust Binder<Ty> field order: params, skip_binder, kind
        let _ ← parseGenericParams (← getField binder "params")
        let _ ← parseTy (← getField binder "skip_binder")
        parts := parts ++ ["<impl>"]
      | "Trait", some tid =>
        parts := parts ++ [s!"<trait_impl#{tid.compress}>"]
      | _, _ => parts := parts ++ ["<impl>"]
    | "Builtin", some v =>
      let arr ← asArr v
      if h : 0 < arr.size then
        match arr[0] with
        | .str s => parts := parts ++ [s]
        | .obj m =>
          match m.toList with
          | [("Tuple", n)] => parts := parts ++ [s!"Tuple{n.compress}"]
          | [(k, _)] => parts := parts ++ [k]
          | _ => parts := parts ++ [arr[0].compress]
        | _ => parts := parts ++ [arr[0].compress]
    | "Instantiated", some binder =>
      -- Rust: Instantiated(Box<Binder<GenericArgs>>)
      let _ ← parseGenericParams (← getField binder "params")
      let _ ← parseGenericArgs (← getField binder "skip_binder")
    | "Monomorphized", some v =>
      let _ ← parseGenericArgs v
    | _, _ => parts := parts ++ [tag]
  let full := String.intercalate "::" parts
  let short := parts.getLast?.getD full
  return (full, short)

private def parseItemMeta (j : Json) : ParseM ItemMeta := do
  -- Rust field order: name, span, source_text, attr_info, is_local, started_from, is_extern, opacity, lang_item, ...
  let (name, shortName) ← parseName (← getField j "name")
  let attrInfo ← getField j "attr_info"
  let isLocal ← asBool (← getField j "is_local")
  let isExtern ← asBool (← getField j "is_extern")
  let langItem := parseLangItem (← getField j "lang_item")
  let noWritable := parseAttrNoWritable attrInfo
  return { name, shortName, langItem, isLocal, isExtern, noWritable }

private def parsePtrMetadata (j : Json) : ParseM RawPtrMetadata := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "None", _ => return .None
  | "Length", _ => return .Length
  | "VTable", some v =>
    let tref ← parseTypeDeclRef v
    return .VTable tref.id
  | "InheritFrom", some v =>
    let ty ← parseTy v
    return .InheritFrom ty
  | _, _ => throw s!"unknown PtrMetadata `{tag}`"

private def parseClosureInfo (j : Json) : ParseM Unit := do
  -- Rust field order: kind, closure_body, fn_once_impl, fn_mut_impl, fn_impl, signature
  let _ ← parseFunDeclRef (← getField j "closure_body")
  let _ ← parseRegionBinder parseTraitImplRef (← getField j "fn_once_impl")
  let _ ← asOpt (parseRegionBinder parseTraitImplRef) (← getField j "fn_mut_impl")
  let _ ← asOpt (parseRegionBinder parseTraitImplRef) (← getField j "fn_impl")
  let _ ← parseRegionBinder parseFunSigRaw (← getField j "signature")

private def parseVTableField (j : Json) : ParseM String := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "Drop", _ => return "Drop"
  | "Size", _ => return "Size"
  | "Align", _ => return "Align"
  | "Method", some v =>
    let arr ← asArr v
    if h : arr.size = 2 then
      let mid ← asNat arr[0]
      let path ← (← asArr arr[1]).toList.mapM asNat
      let pathStr := String.intercalate "," (path.map toString)
      return s!"Method:{mid}:[{pathStr}]"
    else throw "malformed VTableField::Method"
  | "SuperTrait", some v =>
    return s!"SuperTrait:{← asNat v}"
  | _, _ => return tag

private def parseTypeSource (j : Json) : ParseM (List (String × Nat) × Option TraitDeclId) := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "Closure", some v =>
    parseClosureInfo (← getField v "info")
    return ([], none)
  | "VTable", some v =>
    -- Rust field order: dyn_predicate, field_map, supertrait_map
    let vtTid ← parseDynPredicate (← getField v "dyn_predicate")
    let mut fields : List (String × Nat) := []
    if let some fmJ := getField? v "field_map" then
      let arr ← asArr fmJ
      for i in [0:arr.size] do
        let key ← parseVTableField arr[i]!
        fields := fields ++ [(key, i)]
    return (fields, vtTid)
  | _, _ => return ([], none)

private def parseFunSource (j : Json) : ParseM Unit := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "InherentImpl", some v =>
    let _ ← parseTy (← getField v "self_ty")
  | "TraitDefault", some v =>
    let _ ← parseTraitDeclRef (← getField v "trait_ref")
  | "TraitImpl", some v =>
    -- Rust field order: impl_ref, trait_ref, item_id, reuses_default
    let _ ← parseTraitImplRef (← getField v "impl_ref")
    let _ ← parseTraitDeclRef (← getField v "trait_ref")
  | "GlobalInitializer", some v =>
    let _ ← parseGlobalDeclRef v
  | "TargetDependent", some v =>
    let _ ← parseFunDeclRef (← getField v "dispatcher")
  | _, _ => pure ()

private def parseGlobalSource (j : Json) : ParseM (Option (Ty × TraitDeclId)) := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "TraitDefault", some v =>
    let _ ← parseTraitDeclRef (← getField v "trait_ref")
    return none
  | "TraitImpl", some v =>
    -- Rust field order: impl_ref, trait_ref, item_id, reuses_default
    let _ ← parseTraitImplRef (← getField v "impl_ref")
    let _ ← parseTraitDeclRef (← getField v "trait_ref")
    return none
  | "VTableInstance", some v =>
    -- Rust field order: self_ty, trait_ref, impl_ref (Option<TraitImplRef>)
    let selfTy ← parseTy (← getField v "self_ty")
    let tr ← parseTraitDeclRef (← getField v "trait_ref")
    let _ ← asOpt parseTraitImplRef (← getField v "impl_ref")
    return some (selfTy, tr.id)
  | _, _ => return none

/-! ## Bodies: Places, Operands, Rvalues, and Structured Statements -/

mutual
  private partial def parseProjectionElem (j : Json) : ParseM ProjectionElem := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "Deref", _ => return .Deref
    | "Field", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let vid ← asOpt asNat arr[0]
        let fid ← asNat arr[1]
        return .Field vid fid
      else throw "malformed ProjectionElem::Field"
    | "Index", some v =>
      let offset ← parseOperand (← getField v "offset")
      let fromEnd ← asBool (← getField v "from_end")
      return .Index offset fromEnd
    | "Subslice", some v =>
      let fromIdx ← parseOperand (← getField v "from")
      let toIdx ← parseOperand (← getField v "to")
      let fromEnd ← asBool (← getField v "from_end")
      return .Subslice fromIdx toIdx fromEnd
    | "PtrMetadata", _ => return .PtrMetadata
    | "Offset", some v =>
      let bytes ← parseOperand (← getField v "bytes")
      let inBounds ← asBool (← getField v "in_bounds")
      if let some tyJ := getField? v "ty" then let _ ← parseTy tyJ
      if let some szJ := getField? v "ty_is_sized" then let _ ← asOpt parseTraitRef szJ
      return .Offset bytes inBounds
    | _, _ => throw s!"unknown ProjectionElem `{tag}`"

  private partial def parsePlace (j : Json) : ParseM Place := do
    -- Rust field order: kind, ty
    let kindJ ← getField j "kind"
    let (tag, payload) ← parseTaggedVariant kindJ
    let kind : PlaceKind ← match tag, payload with
      | "Local", some v => pure (.Local (← asNat v))
      | "Global", some v =>
        let (gid, g) ← parseGlobalDeclRef v
        pure (.Global gid g)
      | "Projection", some v =>
        let arr ← asArr v
        if h : arr.size = 2 then
          let base ← parsePlace arr[0]
          let elem ← parseProjectionElem arr[1]
          pure (.Projection base elem)
        else throw "malformed PlaceKind::Projection"
      | _, _ => throw s!"unknown PlaceKind `{tag}`"
    let ty ← parseTy (← getField j "ty")
    return { kind, ty }

  private partial def parseOperand (j : Json) : ParseM Operand := do
    let (tag, payload) ← parseTaggedVariant j
    let some v := payload | throw s!"expected payload for Operand `{tag}`"
    match tag with
    | "Copy" =>
      -- Charon encodes Copy as [Place, TraitRef] (or just Place in older formats)
      if let .ok arr := v.getArr? then
        if h : arr.size = 2 then
          let p ← parsePlace arr[0]
          let _ ← parseTraitRef arr[1]
          return .Copy p
        else throw "malformed Operand::Copy"
      else
        return .Copy (← parsePlace v)
    | "Move" => return .Move (← parsePlace v)
    | "Read" => return .Copy (← parsePlace v)
    | "Const" => return .Const (← parseConstExpr v)
    | _ => throw s!"unknown Operand `{tag}`"
end

private def parseUnOp (j : Json) : ParseM UnOp := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "Not", _ => return .Not
  | "Neg", some v => return .Neg (← parseOverflowMode v)
  | "Cast", some v => return .Cast (← parseCastKind v)
  | "PtrMetadata", _ => return .PtrMetadata
  | "VTableLookup", some v =>
    let arr ← asArr v
    if h : arr.size = 2 then
      let tref ← parseTypeDeclRef arr[0]
      let fieldKey ← parseVTableField arr[1]
      return .VTableLookup tref fieldKey
    else throw "malformed UnOp::VTableLookup"
  | _, _ => throw s!"unknown UnOp `{tag}`"

private def parseNullOp (j : Json) : ParseM NullOp := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "SizeOf", _ => return .SizeOf
  | "AlignOf", _ => return .AlignOf
  | "OffsetOf", some v =>
    let pairs ← (← asArr v).toList.mapM fun entry => do
      let a ← asArr entry
      if h : a.size = 2 then return (← asNat a[0], ← asNat a[1])
      else throw "malformed NullOp::OffsetOf"
    return .OffsetOf pairs
  | "UbChecks", _ => return .UbChecks
  | "ContractChecks", _ => return .ContractChecks
  | "OverflowChecks", _ => return .OverflowChecks
  | _, _ => throw s!"unknown NullOp `{tag}`"

private def parseAggregateKind (j : Json) : ParseM AggregateKind := do
  let (tag, payload) ← parseTaggedVariant j
  let some v := payload | throw s!"expected payload for AggregateKind `{tag}`"
  match tag with
  | "Adt" =>
    let arr ← asArr v
    if h : arr.size = 3 then
      let ref ← parseTypeDeclRef arr[0]
      let variant ← asOpt asNat arr[1]
      let field ← asOpt asNat arr[2]
      return .Adt ref variant field
    else throw "malformed AggregateKind::Adt"
  | "Array" =>
    let arr ← asArr v
    if h : arr.size ≥ 2 then
      let elemTy ← parseTy arr[0]
      let len ← parseConstExpr arr[1]
      if h3 : arr.size ≥ 3 then
        let _ ← asOpt parseTraitRef arr[2]
      return .Array elemTy len
    else throw "malformed AggregateKind::Array"
  | "RawPtr" =>
    let arr ← asArr v
    if h : arr.size = 2 then
      let elemTy ← parseTy arr[0]
      let mutbl ← parseRefKind arr[1]
      return .RawPtr elemTy mutbl
    else throw "malformed AggregateKind::RawPtr"
  | _ => throw s!"unknown AggregateKind `{tag}`"

private def parseRvalue (j : Json) : ParseM Rvalue := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "Use", some v =>
    if let .ok arr := v.getArr? then
      if h : 0 < arr.size then return .Use (← parseOperand arr[0])
      else throw "malformed Rvalue::Use"
    else
      return .Use (← parseOperand v)
  | "Ref", some v =>
    if let some placeJ := getField? v "place" then
      -- Struct variant: place, kind, ptr_metadata
      let place ← parsePlace placeJ
      let kind ← parseBorrowKind (← getField v "kind")
      if let some pm := getField? v "ptr_metadata" then
        let _ ← asOpt parseOperand pm
      return .Ref place kind
    else
      let arr ← asArr v
      if h : arr.size ≥ 2 then
        let place ← parsePlace arr[0]
        let kind ← parseBorrowKind arr[1]
        return .Ref place kind
      else throw "malformed Rvalue::Ref"
  | "RawPtr", some v =>
    if let some placeJ := getField? v "place" then
      let place ← parsePlace placeJ
      let kind ← parseRefKind (← getField v "kind")
      if let some pm := getField? v "ptr_metadata" then
        let _ ← asOpt parseOperand pm
      return .RawPtr place kind
    else
      let arr ← asArr v
      if h : arr.size ≥ 2 then
        let place ← parsePlace arr[0]
        let kind ← parseRefKind arr[1]
        return .RawPtr place kind
      else throw "malformed Rvalue::RawPtr"
  | "BinaryOp", some v =>
    let arr ← asArr v
    if h : arr.size = 3 then
      let op ← parseBinOp arr[0]
      let lhs ← parseOperand arr[1]
      let rhs ← parseOperand arr[2]
      return .BinaryOp op lhs rhs
    else throw "malformed Rvalue::BinaryOp"
  | "UnaryOp", some v =>
    let arr ← asArr v
    if h : arr.size = 2 then
      let op ← parseUnOp arr[0]
      let operand ← parseOperand arr[1]
      return .UnaryOp op operand
    else throw "malformed Rvalue::UnaryOp"
  | "NullaryOp", some v =>
    if let .ok arr := v.getArr? then
      if h : arr.size = 2 then
        let op ← parseNullOp arr[0]
        let ty ← parseTy arr[1]
        return .NullaryOp op ty
      else throw "malformed Rvalue::NullaryOp"
    else
      return .NullaryOp (← parseNullOp v) (.Scalar .Bool)
  | "Discriminant", some v => return .Discriminant (← parsePlace v)
  | "Aggregate", some v =>
    let arr ← asArr v
    if h : arr.size = 2 then
      let kind ← parseAggregateKind arr[0]
      let ops ← (← asArr arr[1]).toList.mapM parseOperand
      return .Aggregate kind ops
    else throw "malformed Rvalue::Aggregate"
  | "Len", some v =>
    let arr ← asArr v
    if h : arr.size = 3 then
      let place ← parsePlace arr[0]
      let ty ← parseTy arr[1]
      let size ← asOpt parseConstExpr arr[2]
      return .Len place ty size
    else throw "malformed Rvalue::Len"
  | "Repeat", some v =>
    if let some opJ := getField? v "operand" then
      -- Rust struct variant: operand, count, elem_is_copy, elem_is_sized
      let val ← parseOperand opJ
      let count ← parseConstExpr (← getField v "count")
      let _ ← parseTraitRef (← getField v "elem_is_copy")
      if let some szJ := getField? v "elem_is_sized" then
        let _ ← asOpt parseTraitRef szJ
      let elemTy := match val with
        | .Copy p | .Move p => p.ty
        | .Const c => c.ty
      return .Repeat val elemTy count
    else
      let arr ← asArr v
      if h : arr.size = 3 then
        let val ← parseOperand arr[0]
        let elemTy ← parseTy arr[1]
        let count ← parseConstExpr arr[2]
        return .Repeat val elemTy count
      else throw "malformed Rvalue::Repeat"
  | "ShallowInitBox", some v =>
    let arr ← asArr v
    if h : arr.size = 2 then
      let op ← parseOperand arr[0]
      let ty ← parseTy arr[1]
      return .ShallowInitBox op ty
    else throw "malformed Rvalue::ShallowInitBox"
  | _, _ => return .Unsupported tag

private def parseFnOperand (j : Json) : ParseM FnOperand := do
  let (tag, payload) ← parseTaggedVariant j
  let some v := payload | throw s!"expected payload for FnOperand `{tag}`"
  match tag with
  | "Regular" => return .Regular (← parseFnPtr v)
  | "Move" => return .Move (← parsePlace v)
  | "Dynamic" =>
    let op ←
      if let .ok arr := v.getArr? then
        if h : 0 < arr.size then
          let o ← parseOperand arr[0]
          if h2 : 1 < arr.size then
            parseRegionArgs arr[1]
          pure o
        else throw "malformed FnOperand::Dynamic"
      else parseOperand v
    match op with
    | .Move p | .Copy p => return .Move p
    | .Const _ => return .Move { kind := .Local 0, ty := .Error "DynamicFnOperand" }
  | _ => throw s!"unknown FnOperand `{tag}`"

private def parseCall (j : Json) : ParseM Call := do
  let func ← parseFnOperand (← getField j "func")
  let args ← (← asArr (← getField j "args")).toList.mapM parseOperand
  return { func, args }

private def parseSwitchData (j : Json) : ParseM (Operand × List (ConstExpr × Nat) × Option Nat) := do
  -- Rust field order: scrutinee, branches, fallback (Option<BranchId>)
  let scrutJ ← getField j "scrutinee"
  let (stag, spay) ← parseTaggedVariant scrutJ
  let scrutinee ← match stag, spay with
    | "Value", some v => parseOperand v
    | "Discriminant", some v => pure (.Copy (← parsePlace v))
    | _, _ => throw s!"unknown SwitchData.scrutinee `{stag}`"
  let branches ← (← asArr (← getField j "branches")).toList.mapM fun entry => do
    let arr ← asArr entry
    if h : arr.size = 2 then
      return (← parseConstExpr arr[0], ← asNat arr[1])
    else throw "malformed SwitchData.branches entry"
  let fallback? ← asOpt asNat (← getField j "fallback")
  return (scrutinee, branches, fallback?)

private def parseBorrowckStmt (j : Json) : ParseM Unit := do
  let (btag, bpayload) ← parseTaggedVariant j
  match btag, bpayload with
  | "FakeRead", some pv => let _ ← parsePlace pv
  | "SetType", some sv =>
    let _ ← parsePlace (← getField sv "place")
    let _ ← parseTy (← getField sv "ty")
  | "SetOutlives", some ov =>
    parseOutlivesPred ov
  | _, _ => pure ()

private def parseBuiltinAssertKind (j : Json) : ParseM Unit := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "BoundsCheck", some v =>
    let _ ← parseOperand (← getField v "len")
    let _ ← parseOperand (← getField v "index")
  | "Overflow", some v =>
    let arr ← asArr v
    if h : arr.size = 3 then
      let _ ← parseOperand arr[1]
      let _ ← parseOperand arr[2]
  | "OverflowNeg", some v
  | "DivisionByZero", some v
  | "RemainderByZero", some v
  | "InvalidEnumConstruction", some v =>
    let _ ← parseOperand v
  | "MisalignedPointerDereference", some v =>
    let _ ← parseOperand (← getField v "required")
    let _ ← parseOperand (← getField v "found")
  | _, _ => pure ()

private def parseAssert (j : Json) : ParseM AssertData := do
  -- Rust field order: cond, expected, check_kind, call
  let cond ← parseOperand (← getField j "cond")
  let expected ← asBool (← getField j "expected")
  if let some ckJ := getField? j "check_kind" then
    let _ ← asOpt parseBuiltinAssertKind ckJ
  if let some callJ := getField? j "call" then
    let _ ← parseCall callJ
  return { cond, expected }

private def parseAsmOperand (j : Json) : ParseM Unit := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "In", some v =>
    let _ ← parseOperand (← getField v "value")
  | "Out", some v =>
    let _ ← asOpt parsePlace (← getField v "place")
  | "InOut", some v =>
    let _ ← parseOperand (← getField v "in_value")
    let _ ← asOpt parsePlace (← getField v "out_place")
  | "Const", some v =>
    let _ ← parseConstExpr v
  | "SymFn", some v =>
    let _ ← parseFnPtr v
  | "SymStatic", some v =>
    let _ ← parseGlobalDeclRef v
  | _, _ => pure ()

private def parseInlineAsm (j : Json) : ParseM Unit := do
  -- Rust field order: kind, template, operands, options
  for op in (← asArr (← getField j "operands")) do
    parseAsmOperand op

mutual
  private partial def parseStatement (j : Json) : ParseM Statement := do
    let kindJ ← getField j "kind"
    let (tag, payload) ← parseTaggedVariant kindJ
    match tag, payload with
    | "Assign", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        return .Assign (← parsePlace arr[0]) (← parseRvalue arr[1])
      else throw "malformed StatementKind::Assign"
    | "SetDiscriminant", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        return .SetDiscriminant (← parsePlace arr[0]) (← asNat arr[1])
      else throw "malformed StatementKind::SetDiscriminant"
    | "StorageLive", some v => return .StorageLive (← asNat v)
    | "StorageDead", some v => return .StorageDead (← asNat v)
    | "PlaceMention", some v => return .PlaceMention (← parsePlace v)
    | "Borrowck", some v =>
      parseBorrowckStmt v
      return .Nop
    | "Borrowck", none => return .Nop
    | "Drop", some v =>
      let place ← parsePlace (← getField v "place")
      let fnPtr ← parseFnPtr (← getField v "fn_ptr")
      let kindStr ← asStr (← getField v "kind")
      let kind := if kindStr == "Precise" then DropKind.Precise else DropKind.Conditional
      let onUnwind ← parseBlock (← getField v "on_unwind")
      return .Drop place fnPtr kind onUnwind
    | "DropEmptyBox", some v =>
      let _ ← parsePlace (← getField v "place")
      let _ ← parseBlock (← getField v "on_unwind")
      return .Unsupported "DropEmptyBox"
    | "Assert", some v =>
      let data ← parseAssert (← getField v "assert")
      let onUnwind ← parseBlock (← getField v "on_unwind")
      return .Assert data onUnwind
    | "InlineAsm", some v =>
      -- Rust field order: asm, fallthrough, labels, on_unwind
      parseInlineAsm (← getField v "asm")
      let _ ← asOpt parseBlock (← getField v "fallthrough")
      for lb in (← asArr (← getField v "labels")) do
        let _ ← parseBlock lb
      let _ ← parseBlock (← getField v "on_unwind")
      return .Unsupported "InlineAsm"
    | "Call", some v =>
      let call ← parseCall (← getField v "call")
      let dest ← parsePlace (← getField v "dest")
      let onUnwind ← parseBlock (← getField v "on_unwind")
      return .Call call dest onUnwind
    | "Panic", some v =>
      let call ← parseCall (← getField v "call")
      let onUnwind ← parseBlock (← getField v "on_unwind")
      return .Panic call onUnwind
    | "Switch", some v =>
      let (scrutinee, caseMap, fallback?) ← parseSwitchData (← getField v "data")
      let branches ← (← asArr (← getField v "branches")).toList.mapM parseBlock
      let (fallback, branches') := match fallback? with
        | some fb => (fb, branches)
        | none => (branches.length, branches ++ [{ statements := [.UndefinedBehavior] }])
      return .Switch { scrutinee, branches := caseMap, fallback } branches'
    | "Loop", some v => return .Loop (← parseBlock v)
    | "Break", some v => return .Break (← asNat v)
    | "Continue", some v => return .Continue (← asNat v)
    | "UnwindTerminate", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let (fid, _) ← parseFunDeclRef arr[1]
        return .UnwindTerminate fid
      else throw "malformed StatementKind::UnwindTerminate"
    | "UnwindResume", _ => return .UnwindResume
    | "Return", _ => return .Return
    | "UndefinedBehavior", _ => return .UndefinedBehavior
    | "Nop", _ => return .Nop
    | _, _ => return .Unsupported tag

  private partial def parseBlock (j : Json) : ParseM Block := do
    let stmts ← (← asArr (← getField j "statements")).toList.mapM parseStatement
    return { statements := stmts }
end

/-! ## Top-Level Declaration Parsers -/

private def parseFieldDecl (j : Json) : ParseM FieldDecl := do
  -- Rust field order: span, attr_info, name, is_positional, ty
  let name ← asStr (← getField j "name")
  let ty ← parseTy (← getField j "ty")
  return { name, ty }

private def parseVariantDecl (j : Json) : ParseM VariantDecl := do
  -- Rust field order: id, span, attr_info, name, fields, discriminant
  let name ← asStr (← getField j "name")
  let fields ← (← asArr (← getField j "fields")).toList.mapM parseFieldDecl
  let discriminant ← parseIntegerValue (← getField j "discriminant")
  return { name, fields, discriminant }

private def parseMarkerTraits (j : Json) : ParseM MarkerTraits := do
  return {
    isSized := ← asBool (← getField j "is_sized")
    isSend := ← asBool (← getField j "is_send")
    isSync := ← asBool (← getField j "is_sync")
    isFreeze := ← asBool (← getField j "is_freeze")
    isUnpin := ← asBool (← getField j "is_unpin")
  }

private def parseTypeDecl (ptrSize : Nat) (j : Json) : ParseM TypeDecl := do
  -- Rust field order: def_id, item_meta, generics, src, kind, layout, monomorphic_layouts, ptr_metadata, marker_traits
  let id ← asNat (← getField j "def_id")
  let itemMeta ← parseItemMeta (← getField j "item_meta")
  let generics ← parseGenericParams (← getField j "generics")
  let (vtableFields, vtableTraitId) ← parseTypeSource (← getField j "src")
  let (ktag, kpay) ← parseTaggedVariant (← getField j "kind")
  let kind : TypeDeclKind ← match ktag, kpay with
    | "Struct", some v => pure (.Struct (← (← asArr v).toList.mapM parseFieldDecl))
    | "Enum", some v => pure (.Enum (← (← asArr v).toList.mapM parseVariantDecl))
    | "Union", some v => pure (.Union (← (← asArr v).toList.mapM parseFieldDecl))
    | "Opaque", _ => pure .Opaque
    | "Alias", some v => pure (.Alias (← parseTy v))
    | "Error", some v => pure (.Error (v.getStr?.toOption.getD v.compress))
    | _, _ => throw s!"unknown TypeDeclKind `{ktag}`"
  let layouts ← parseTargetLayouts ptrSize (← getField j "layout")
  let monoLayouts ← (← asArr (← getField j "monomorphic_layouts")).toList.mapM fun entry => do
    let key ← parseGenericArgs (← getField entry "key")
    let val ← parseTargetLayouts ptrSize (← getField entry "value")
    return (key, val)
  let ptrMetadata ← parsePtrMetadata (← getField j "ptr_metadata")
  let markerTraits ← asOpt parseMarkerTraits (← getField j "marker_traits")
  return { id, itemMeta, generics, kind, layouts, monoLayouts, ptrMetadata, vtableTraitId, markerTraits, vtableFields }

private def parseLocalDecl (j : Json) : ParseM LocalDecl := do
  -- Rust field order: index, name, span, ty, mutable, borrowck_constraints, drop_flag_for
  let index ← asNat (← getField j "index")
  let name ← asOpt asStr (← getField j "name")
  let ty ← parseTy (← getField j "ty")
  if let some bcs := getField? j "borrowck_constraints" then
    for bc in (← asArr bcs) do
      let _ ← parsePlace (← getField bc "place")
      let _ ← parseTy (← getField bc "ty")
  if let some df := getField? j "drop_flag_for" then
    let _ ← asOpt parsePlace df
  return { index, name, ty }

private def parseStructuredBody (j : Json) : ParseM StructuredBody := do
  -- Rust field order: span, bound_body_regions, locals, body, comments
  let localsObj ← getField j "locals"
  let argCount ← asNat (← getField localsObj "arg_count")
  let locals ← (← asArr (← getField localsObj "locals")).toList.mapM parseLocalDecl
  let body ← parseBlock (← getField j "body")
  return { argCount, locals, body }

private def parseUnstructuredBody (j : Json) : ParseM Unit := do
  -- Walk ULLBC body solely to register `SerDedup::Value` entries in Rust serialization order.
  let localsObj ← getField j "locals"
  for ld in (← asArr (← getField localsObj "locals")) do
    let _ ← parseLocalDecl ld
  for blk in (← asArr (← getField j "body")) do
    for st in (← asArr (← getField blk "statements")) do
      let (stag, spay) ← parseTaggedVariant (← getField st "kind")
      match stag, spay with
      | "Assign", some v =>
        let arr ← asArr v
        if h : arr.size = 2 then
          let _ ← parsePlace arr[0]
          let _ ← parseRvalue arr[1]
      | "SetDiscriminant", some v =>
        let arr ← asArr v
        if h : arr.size = 2 then
          let _ ← parsePlace arr[0]
      | "PlaceMention", some v =>
        let _ ← parsePlace v
      | "Borrowck", some v =>
        parseBorrowckStmt v
      | "Assert", some v =>
        let _ ← parseAssert (← getField v "assert")
      | _, _ => pure ()
    let term ← getField blk "terminator"
    let (ttag, tpay) ← parseTaggedVariant (← getField term "kind")
    match ttag, tpay with
    | "Switch", some v =>
      let _ ← parseSwitchData (← getField v "data")
    | "Call", some v =>
      let _ ← parseCall (← getField v "call")
      let _ ← parsePlace (← getField v "dest")
    | "Drop", some v =>
      let _ ← parsePlace (← getField v "place")
      let _ ← parseFnPtr (← getField v "fn_ptr")
    | "DropEmptyBox", some v =>
      let _ ← parsePlace (← getField v "place")
    | "InlineAsm", some v =>
      parseInlineAsm (← getField v "asm")
    | "Assert", some v =>
      let _ ← parseAssert (← getField v "assert")
    | "Panic", some v =>
      let _ ← parseCall (← getField v "call")
    | "UnwindTerminate", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let _ ← parseFunDeclRef arr[1]
    | _, _ => pure ()

private def parseLinkedExtern (j : Json) : ParseM Unit := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "StronglyLinked", some v | "AllocatorShim", some v =>
    let _ ← parseFunDeclRef v
  | "WeaklyLinked", some v =>
    for f in (← asArr v) do
      let _ ← parseFunDeclRef f
  | _, _ => pure ()

private def parseFunDecl (j : Json) : ParseM FunDecl := do
  -- Rust field order: def_id, item_meta, generics, signature, src, body
  let id ← asNat (← getField j "def_id")
  let itemMeta ← parseItemMeta (← getField j "item_meta")
  let generics ← parseGenericParams (← getField j "generics")
  let signature ← parseFunSigRaw (← getField j "signature")
  let _ ← parseFunSource (← getField j "src")
  let bodyJ ← getField j "body"
  let (btag, bpay) ← parseTaggedVariant bodyJ
  let (body, intrinsicName) ← match btag, bpay with
    | "Unstructured", some v =>
      parseUnstructuredBody v
      pure (none, none)
    | "Structured", some v => pure (some (← parseStructuredBody v), none)
    | "TargetDispatch", some v =>
      for entry in (← asArr v) do
        let _ ← parseFunDeclRef (← getField entry "value")
      pure (none, none)
    | "Extern", some v =>
      if let some defJ := getField? v "definition" then
        parseLinkedExtern defJ
      pure (none, none)
    | "Intrinsic", some v =>
      let iname := (getField? v "name").bind (fun x => x.getStr?.toOption)
      if let some fb := getField? v "fallback" then
        let _ ← asOpt parseFunDeclRef fb
      pure (none, iname)
    | _, _ => pure (none, none)
  return { id, itemMeta, generics, signature, body, intrinsicName }

private def intToBytes (isLittleEndian : Bool) (nBytes : Nat) (val : Int) : List (Option UInt8) :=
  let modulus : Int := Int.ofNat (2 ^ (8 * nBytes))
  let u : Nat := ((val % modulus + modulus) % modulus).toNat
  let le : List (Option UInt8) := (List.range nBytes).map fun i =>
    some (UInt8.ofNat ((u >>> (8 * i)) &&& 0xff))
  if isLittleEndian then le else le.reverse

private def optNat (j : Json) : Option Nat :=
  match j.getNat? with
  | .ok n => some n
  | .error _ => j.getStr?.toOption.bind String.toNat?

private def optInt (j : Json) : Option Int :=
  match j.getInt? with
  | .ok n => some n
  | .error _ => j.getStr?.toOption.bind String.toInt?

private def optTagged (j : Json) : Option (String × Option Json) :=
  match j with
  | .str s => some (s, none)
  | .obj m =>
    match m.toList with
    | [(k, v)] => some (k, some v)
    | _ => none
  | _ => none

private def optIntegerValue (j : Json) : Option IntegerValue := do
  let (tag, payload) ← optTagged j
  let v ← payload
  let arr ← v.getArr?.toOption
  if h : arr.size = 2 then
    let tyStr ← arr[0].getStr?.toOption
    let val ← optInt arr[1]
    match tag, tyStr with
    | "Signed", "Isize" => some { ty := .Signed .Isize, value := val }
    | "Signed", "I8" => some { ty := .Signed .I8, value := val }
    | "Signed", "I16" => some { ty := .Signed .I16, value := val }
    | "Signed", "I32" => some { ty := .Signed .I32, value := val }
    | "Signed", "I64" => some { ty := .Signed .I64, value := val }
    | "Signed", "I128" => some { ty := .Signed .I128, value := val }
    | "Unsigned", "Usize" => some { ty := .Unsigned .Usize, value := val }
    | "Unsigned", "U8" => some { ty := .Unsigned .U8, value := val }
    | "Unsigned", "U16" => some { ty := .Unsigned .U16, value := val }
    | "Unsigned", "U32" => some { ty := .Unsigned .U32, value := val }
    | "Unsigned", "U64" => some { ty := .Unsigned .U64, value := val }
    | "Unsigned", "U128" => some { ty := .Unsigned .U128, value := val }
    | _, _ => none
  else none

private def unwrapConstJson (constJsons : Std.HashMap Nat Json) (j : Json) : Option Json :=
  if let some u := getField? j "Untagged" then some u
  else if let some p := getField? j "Value" then
    match p.getArr? with | .ok a => a[1]? | .error _ => none
  else if let some idJ := getField? j "Deduplicated" then
    (optNat idJ).bind (fun id => constJsons[id]?)
  else some j

private def constJsonAsInt? (constJsons : Std.HashMap Nat Json) (j : Json) : Option Int := do
  let pair ← unwrapConstJson constJsons j
  let arr ← pair.getArr?.toOption
  if h : arr.size = 2 then
    let (tag, payload) ← optTagged arr[0]
    match tag, payload with
    | "Integer", some v => (optIntegerValue v).map (·.value)
    | _, _ => none
  else none

private def unwrapTyOrJson (tys : Std.HashMap Nat Ty) (j : Json) : Option (Sum Ty Json) :=
  if let some idJ := getField? j "Deduplicated" then
    (optNat idJ).bind (fun id => tys[id]?.map .inl)
  else if let some p := getField? j "Value" then
    match p.getArr? with
    | .ok a =>
      let byId := a[0]?.bind optNat |>.bind (fun id => tys[id]?.map .inl)
      byId <|> (a[1]?.map .inr)
    | .error _ => none
  else if let some u := getField? j "Untagged" then some (.inr u)
  else some (.inr j)

private def findAdtLayout? (td : TypeDecl) (triple : String) : Option RawLayout :=
  match td.layouts.find? (·.1 == triple) with
  | some (_, lay) => some lay
  | none =>
    if td.generics.numTypes == 0 && td.generics.numConsts == 0 then
      match td.monoLayouts with
      | [(_, mls)] => (mls.find? (·.1 == triple)).map (·.2)
      | _ => none
    else none

private def tyJsonAdtId? (tys : Std.HashMap Nat Ty) (j : Json) : Option TypeDeclId := do
  match ← unwrapTyOrJson tys j with
  | .inl (.Adt ref) => some ref.id
  | .inl _ => none
  | .inr raw =>
    let adtJ ← getField? raw "Adt"
    (getField? adtJ "id").bind optNat

private def substTySimple (tArgs : List Ty) (ty : Ty) (fuel : Nat := 16) : Ty :=
  match fuel with
  | 0 => ty
  | fuel' + 1 =>
    match ty with
    | .TypeVar v =>
      if v.depth == 0 then tArgs[v.id]?.getD ty else ty
    | .Slice elem => .Slice (substTySimple tArgs elem fuel')
    | .Pattern base pat => .Pattern (substTySimple tArgs base fuel') pat
    | .Adt ref =>
      .Adt { ref with generics := { ref.generics with
        types := ref.generics.types.map (substTySimple tArgs · fuel') } }
    | other => other

private def tyIsWidePointee (triple : String) (typeDecls : Array (Option TypeDecl))
    (ty : Ty) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Slice _ | .DynTrait _ => true
    | .Pattern base _ => tyIsWidePointee triple typeDecls base fuel'
    | .Adt ref =>
      if ref.builtin == some .Str then true
      else match (typeDecls[ref.id]?).join with
        | some td =>
          match td.ptrMetadata with
          | .None => false
          | .Length | .VTable _ => true
          | .InheritFrom inner =>
            tyIsWidePointee triple typeDecls (substTySimple ref.generics.types inner) fuel'
        | none => false
    | _ => false

private def tyJsonIsWidePointee (triple : String) (typeDecls : Array (Option TypeDecl))
    (tys : Std.HashMap Nat Ty) (j : Json) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match unwrapTyOrJson tys j with
    | some (.inl ty) => tyIsWidePointee triple typeDecls ty fuel'
    | some (.inr raw) =>
      match optTagged raw with
      | some ("Slice", _) | some ("DynTrait", _) => true
      | some ("Pattern", some v) =>
        match v.getArr?.toOption.bind (fun a => a[0]?) with
        | some baseJ => tyJsonIsWidePointee triple typeDecls tys baseJ fuel'
        | none => false
      | some ("Adt", some v) =>
        let isStr := match getField? v "builtin" with
          | some (.str "Str") => true
          | _ => false
        if isStr then true
        else match (getField? v "id").bind optNat |>.bind (fun id => (typeDecls[id]?).join) with
          | some td =>
            match findAdtLayout? td triple with
            | some lay => lay.size.isNone
            | none =>
              match td.kind with
              | .Struct fs =>
                match fs.getLast? with
                | some last => tyIsWidePointee triple typeDecls last.ty fuel'
                | none => false
              | .Alias inner => tyIsWidePointee triple typeDecls inner fuel'
              | _ => false
          | none => false
      | _ => false
    | none => false

private def tyJsonPtrIsWide (triple : String) (typeDecls : Array (Option TypeDecl))
    (tys : Std.HashMap Nat Ty) (j : Json) : Bool :=
  match unwrapTyOrJson tys j with
  | some (.inl (.Ref pt _)) | some (.inl (.RawPtr pt _)) =>
    tyIsWidePointee triple typeDecls pt
  | some (.inr raw) =>
    match optTagged raw with
    | some ("Ref", some v) =>
      match v.getArr?.toOption.bind (fun a => a[1]?) with
      | some ptJ => tyJsonIsWidePointee triple typeDecls tys ptJ
      | none => false
    | some ("RawPtr", some v) =>
      match v.getArr?.toOption.bind (fun a => a[0]?) with
      | some ptJ => tyJsonIsWidePointee triple typeDecls tys ptJ
      | none => false
    | _ => false
  | _ => false

private def scalarJsonByteSize? (ptrSize : Nat) (j : Json) : Option Nat := do
  let (tag, payload) ← optTagged j
  match tag, payload with
  | "Bool", _ => some 1
  | "Char", _ => some 4
  | "Integer", some v =>
    let (itag, ipay) ← optTagged v
    let s ← ipay.bind (·.getStr?.toOption)
    match itag, s with
    | "Signed", "Isize" | "Unsigned", "Usize" => some ptrSize
    | "Signed", "I8" | "Unsigned", "U8" => some 1
    | "Signed", "I16" | "Unsigned", "U16" => some 2
    | "Signed", "I32" | "Unsigned", "U32" => some 4
    | "Signed", "I64" | "Unsigned", "U64" => some 8
    | "Signed", "I128" | "Unsigned", "U128" => some 16
    | _, _ => none
  | _, _ => none

private def tyByteSize? (ptrSize : Nat) (triple : String) (typeDecls : Array (Option TypeDecl))
    (ty : Ty) (fuel : Nat := 16) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match ty with
    | .Scalar (.Integer it) => some (it.byteSize ptrSize)
    | .Scalar .Bool => some 1
    | .Scalar .Char => some 4
    | .Scalar (.Float _) => none
    | .FnDef _ | .Never => some 0
    | .FnPtr _ => some ptrSize
    | .Ref pt _ | .RawPtr pt _ =>
      some (if tyIsWidePointee triple typeDecls pt fuel' then 2 * ptrSize else ptrSize)
    | .Pattern base _ => tyByteSize? ptrSize triple typeDecls base fuel'
    | .Array elem len => do
      let esz ← tyByteSize? ptrSize triple typeDecls elem fuel'
      match len.kind with
      | .Integer iv => if iv.value ≥ 0 then some (esz * iv.value.toNat) else none
      | _ => none
    | .Adt ref =>
      if ref.builtin == some (.Tuple 0) then some 0
      else match (typeDecls[ref.id]?).join with
        | some td =>
          match findAdtLayout? td triple with
          | some lay => lay.size
          | none =>
            match td.kind with
            | .Alias inner => tyByteSize? ptrSize triple typeDecls inner fuel'
            | _ => none
        | none => none
    | _ => none

private def tyJsonByteSize? (ptrSize : Nat) (triple : String) (typeDecls : Array (Option TypeDecl))
    (tys : Std.HashMap Nat Ty) (constJsons : Std.HashMap Nat Json)
    (j : Json) (fuel : Nat := 16) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel' + 1 => do
    match ← unwrapTyOrJson tys j with
    | .inl ty => tyByteSize? ptrSize triple typeDecls ty fuel'
    | .inr raw =>
      let (tag, payload) ← optTagged raw
      match tag, payload with
      | "Scalar", some v => scalarJsonByteSize? ptrSize v
      | "FnDef", _ | "Never", _ => some 0
      | "FnPtr", _ => some ptrSize
      | "Ref", some v =>
        let arr ← v.getArr?.toOption
        let ptJ ← arr[1]?
        some (if tyJsonIsWidePointee triple typeDecls tys ptJ fuel' then 2 * ptrSize else ptrSize)
      | "RawPtr", some v =>
        let arr ← v.getArr?.toOption
        let ptJ ← arr[0]?
        some (if tyJsonIsWidePointee triple typeDecls tys ptJ fuel' then 2 * ptrSize else ptrSize)
      | "Pattern", some v =>
        let arr ← v.getArr?.toOption
        tyJsonByteSize? ptrSize triple typeDecls tys constJsons (← arr[0]?) fuel'
      | "Array", some v =>
        let arr ← v.getArr?.toOption
        let esz ← tyJsonByteSize? ptrSize triple typeDecls tys constJsons (← arr[0]?) fuel'
        let n ← constJsonAsInt? constJsons (← arr[1]?)
        if n ≥ 0 then some (esz * n.toNat) else none
      | "Adt", some v =>
        let id ← (getField? v "id").bind optNat
        let td ← (typeDecls[id]?).join
        match findAdtLayout? td triple with
        | some lay => lay.size
        | none =>
          match td.kind with
          | .Alias inner => tyByteSize? ptrSize triple typeDecls inner fuel'
          | _ => none
      | _, _ => none

private def tyJsonElemSize? (ptrSize : Nat) (triple : String) (typeDecls : Array (Option TypeDecl))
    (tys : Std.HashMap Nat Ty) (constJsons : Std.HashMap Nat Json) (j : Json) : Option Nat := do
  match ← unwrapTyOrJson tys j with
  | .inl (.Array elem _) | .inl (.Slice elem) =>
    tyByteSize? ptrSize triple typeDecls elem
  | .inl (.Adt ref) =>
    if ref.builtin == some .Str then some 1 else none
  | .inl _ => none
  | .inr raw =>
    let (tag, payload) ← optTagged raw
    match tag, payload with
    | "Array", some v | "Slice", some v =>
      let arr ← v.getArr?.toOption
      tyJsonByteSize? ptrSize triple typeDecls tys constJsons (← arr[0]?)
    | "Adt", some v =>
      match getField? v "builtin" with
      | some (.str "Str") => some 1
      | _ => none
    | _, _ => none

private partial def resolveGlobalPlace? (ptrSize : Nat) (triple : String)
    (typeDecls : Array (Option TypeDecl)) (tys : Std.HashMap Nat Ty)
    (constJsons : Std.HashMap Nat Json) (gp : Json) :
    Option (GlobalDeclId × Nat × Option Nat) := do
  let kindJ ← getField? gp "kind"
  let (tag, payload) ← optTagged kindJ
  match tag, payload with
  | "Global", some v =>
    let gref ← getField? v "Global"
    let gid ← (getField? gref "id").bind optNat
    some (gid, 0, none)
  | "Projection", some v =>
    let arr ← v.getArr?.toOption
    if h : arr.size = 2 then
      let subPlace := arr[0]
      let (gid, baseOff, _) ← resolveGlobalPlace? ptrSize triple typeDecls tys constJsons subPlace
      let (ptag, ppay) ← optTagged arr[1]
      match ptag, ppay with
      | "Index", some ivJ =>
        let iv ← optIntegerValue ivJ
        if iv.value < 0 then none
        else
          let subTyJ ← getField? subPlace "ty"
          let gpTyJ ← getField? gp "ty"
          let elemSz ←
            (tyJsonByteSize? ptrSize triple typeDecls tys constJsons gpTyJ) <|>
            (tyJsonElemSize? ptrSize triple typeDecls tys constJsons subTyJ)
          some (gid, baseOff + iv.value.toNat * elemSz, none)
      | "Field", some fv =>
        let farr ← fv.getArr?.toOption
        if h2 : farr.size = 2 then
          if !farr[0].isNull then none
          else
            let fid ← optNat farr[1]
            let subTyJ ← getField? subPlace "ty"
            let adtId ← tyJsonAdtId? tys subTyJ
            let td ← (typeDecls[adtId]?).join
            let lay ← findAdtLayout? td triple
            let vl ← (lay.variantLayouts[0]?).join
            let foff ← (vl.fieldOffsets[fid]?).join
            some (gid, baseOff + foff, none)
        else none
      | "Offset", some ov =>
        let cnt ← (getField? ov "count").bind optIntegerValue
        if cnt.value < 0 then none
        else
          let stride ← match getField? ov "ty" with
            | some tj =>
              if tj.isNull then some 1
              else tyJsonByteSize? ptrSize triple typeDecls tys constJsons tj
            | none => some 1
          some (gid, baseOff + cnt.value.toNat * stride, none)
      | "Subslice", some sv =>
        let fromIv ← (getField? sv "from").bind optIntegerValue
        let toIv ← (getField? sv "to").bind optIntegerValue
        if fromIv.value < 0 || toIv.value < fromIv.value then none
        else
          let subTyJ ← getField? subPlace "ty"
          let elemSz ← tyJsonElemSize? ptrSize triple typeDecls tys constJsons subTyJ
          let len := (toIv.value - fromIv.value).toNat
          some (gid, baseOff + fromIv.value.toNat * elemSz, some len)
      | _, _ => none
    else none
  | _, _ => none

private def serializeRawMemoryJson? (rmJ : Json) : Option (List (Option UInt8) × List GlobalReloc) := do
  let barr ← rmJ.getArr?.toOption
  let mut bs : List (Option UInt8) := []
  let mut relocs : List GlobalReloc := []
  for i in [0:barr.size] do
    let bj := barr[i]!
    let (tag, payload) ← optTagged bj
    match tag, payload with
    | "Uninit", _ => bs := bs ++ [none]
    | "Value", some v =>
      let b ← optNat v
      bs := bs ++ [some (UInt8.ofNat b)]
    | "Provenance", some frag =>
      let idx := (getField? frag "index").bind optNat |>.getD 0
      if idx == 0 then
        let prov ← getField? frag "provenance"
        let gref ← getField? prov "Global"
        let gid ← (getField? gref "id").bind optNat
        let offIv ← (getField? frag "offset").bind optIntegerValue
        if offIv.value < 0 then none
        relocs := relocs ++ [{ offset := i, globalId := gid, targetOffset := offIv.value.toNat }]
      bs := bs ++ [none]
    | _, _ => none
  return (bs, relocs)

private def serializeConstBytes? (ptrSize : Nat) (isLittleEndian : Bool) (triple : String)
    (typeDecls : Array (Option TypeDecl)) (tys : Std.HashMap Nat Ty)
    (constJsons : Std.HashMap Nat Json) (j : Json) (fuel : Nat := 64) :
    Option (List (Option UInt8) × List GlobalReloc) :=
  match fuel with
  | 0 => none
  | fuel' + 1 => do
    let pair ← unwrapConstJson constJsons j
    let arr ← pair.getArr?.toOption
    if h : arr.size = 2 then
      let kindJ := arr[0]
      let tyJ := arr[1]
      let (tag, payload) ← optTagged kindJ
      match tag, payload with
      | "RawMemory", some v => serializeRawMemoryJson? v
      | "Bool", some v =>
        let b ← v.getBool?.toOption
        some ([some (if b then 1 else 0)], [])
      | "Integer", some v =>
        let iv ← optIntegerValue v
        some (intToBytes isLittleEndian (iv.ty.byteSize ptrSize) iv.value, [])
      | "Char", some v =>
        let s ← v.getStr?.toOption
        let ch := s.toList.headD '\x00'
        some (intToBytes isLittleEndian 4 (Int.ofNat ch.val.toNat), [])
      | "PtrNoProvenance", some v =>
        let addr ← optInt v
        some (intToBytes isLittleEndian ptrSize addr, [])
      | "Str", some v =>
        let s ← v.getStr?.toOption
        some (s.toUTF8.toList.map some, [])
      | "ByteStr", some v =>
        let barr ← v.getArr?.toOption
        let bs ← barr.toList.mapM fun x => (optNat x).map (fun n => some (UInt8.ofNat n))
        some (bs, [])
      | "Array", some v =>
        let earr ← v.getArr?.toOption
        let mut outBytes : List (Option UInt8) := []
        let mut outRelocs : List GlobalReloc := []
        for elemJ in earr do
          let (ebs, erels) ← serializeConstBytes? ptrSize isLittleEndian triple typeDecls tys constJsons elemJ fuel'
          let base := outBytes.length
          outBytes := outBytes ++ ebs
          outRelocs := outRelocs ++ erels.map fun r => { r with offset := base + r.offset }
        some (outBytes, outRelocs)
      | "Repeat", some v =>
        let valJ ← getField? v "value"
        let cntJ ← getField? v "count"
        let cnt ← constJsonAsInt? constJsons cntJ
        if cnt < 0 || cnt > 65536 then none
        else
          let (ebs, erels) ← serializeConstBytes? ptrSize isLittleEndian triple typeDecls tys constJsons valJ fuel'
          let mut outBytes : List (Option UInt8) := []
          let mut outRelocs : List GlobalReloc := []
          for i in [0:cnt.toNat] do
            let base := i * ebs.length
            outBytes := outBytes ++ ebs
            outRelocs := outRelocs ++ erels.map fun r => { r with offset := base + r.offset }
          some (outBytes, outRelocs)
      | "Ref", some v =>
        let rarr ← v.getArr?.toOption
        if h2 : rarr.size = 2 then
          let (gid, targetOffset, subLen?) ← resolveGlobalPlace? ptrSize triple typeDecls tys constJsons rarr[0]
          let thinBytes : List (Option UInt8) := List.replicate ptrSize none
          let reloc : GlobalReloc := { offset := 0, globalId := gid, targetOffset }
          if rarr[1].isNull then
            if tyJsonPtrIsWide triple typeDecls tys tyJ then
              match subLen? with
              | some n => some (thinBytes ++ intToBytes isLittleEndian ptrSize (Int.ofNat n), [reloc])
              | none => none
            else
              some (thinBytes, [reloc])
          else if let some lenJ := getField? rarr[1] "Length" then
            let n ← constJsonAsInt? constJsons lenJ
            some (thinBytes ++ intToBytes isLittleEndian ptrSize n, [reloc])
          else none
        else none
      | "Ptr", some v =>
        let parr ← v.getArr?.toOption
        if h2 : parr.size = 3 then
          let (gid, targetOffset, subLen?) ← resolveGlobalPlace? ptrSize triple typeDecls tys constJsons parr[1]
          let thinBytes : List (Option UInt8) := List.replicate ptrSize none
          let reloc : GlobalReloc := { offset := 0, globalId := gid, targetOffset }
          if parr[2].isNull then
            if tyJsonPtrIsWide triple typeDecls tys tyJ then
              match subLen? with
              | some n => some (thinBytes ++ intToBytes isLittleEndian ptrSize (Int.ofNat n), [reloc])
              | none => none
            else
              some (thinBytes, [reloc])
          else if let some lenJ := getField? parr[2] "Length" then
            let n ← constJsonAsInt? constJsons lenJ
            some (thinBytes ++ intToBytes isLittleEndian ptrSize n, [reloc])
          else none
        else none
      | "Cast", some v =>
        let carr ← v.getArr?.toOption
        if h2 : carr.size = 2 then
          let (ctag, cpay) ← optTagged carr[1]
          match ctag, cpay with
          | "RawPtr", some targetTyJ =>
            let (ibs, irels) ← serializeConstBytes? ptrSize isLittleEndian triple typeDecls tys constJsons carr[0] fuel'
            if ibs.length == 2 * ptrSize && !tyJsonPtrIsWide triple typeDecls tys targetTyJ then
              some (ibs.take ptrSize, irels.filter fun r => r.offset + ptrSize ≤ ptrSize)
            else
              some (ibs, irels)
          | "Subtype", _ | "Transmute", _ =>
            serializeConstBytes? ptrSize isLittleEndian triple typeDecls tys constJsons carr[0] fuel'
          | "Unsize", some uv =>
            let uarr ← uv.getArr?.toOption
            if h3 : uarr.size ≥ 2 then
              let pathEmpty := match uarr[2]? with
                | some pj => (pj.getArr?.toOption.map (·.isEmpty)).getD false
                | none => true
              if !pathEmpty then none
              else
                let lenJ ← getField? uarr[1] "Length"
                let n ← constJsonAsInt? constJsons lenJ
                let (ibs, irels) ← serializeConstBytes? ptrSize isLittleEndian triple typeDecls tys constJsons carr[0] fuel'
                if ibs.length == ptrSize then
                  some (ibs ++ intToBytes isLittleEndian ptrSize n, irels)
                else none
            else none
          | _, _ => none
        else none
      | "Adt", some v =>
        let aarr ← v.getArr?.toOption
        if h2 : aarr.size = 2 then
          if !aarr[0].isNull then none
          else
            let farr ← aarr[1].getArr?.toOption
            if farr.size == 0 then some ([], [])
            else
              let fields ← farr.toList.mapM fun fj =>
                serializeConstBytes? ptrSize isLittleEndian triple typeDecls tys constJsons fj fuel'
              let laidOut? : Option (List (Option UInt8) × List GlobalReloc) := do
                let adtId ← tyJsonAdtId? tys tyJ
                let td ← (typeDecls[adtId]?).join
                let lay ← findAdtLayout? td triple
                let sz ← lay.size
                let vl ← (lay.variantLayouts[0]?).join
                if vl.fieldOffsets.length != fields.length then none
                let mut buf : Array (Option UInt8) := Array.replicate sz none
                let mut relocs : List GlobalReloc := []
                for ((fbs, frels), offOpt) in fields.zip vl.fieldOffsets do
                  let off ← offOpt
                  if off + fbs.length > sz then none
                  for (b, bi) in fbs.zipIdx do
                    buf := buf.set! (off + bi) b
                  relocs := relocs ++ frels.map fun r => { r with offset := off + r.offset }
                some (buf.toList, relocs)
              match laidOut? with
              | some res => some res
              | none =>
                match fields with
                | [single] => some single
                | _ => none
        else none
      | _, _ => none
    else none

private def pruneBrokenSynthGlobals (entries : Array (Option (GlobalDecl × Bool))) :
    Array (Option GlobalDecl) := Id.run do
  let mut cur := entries
  for _ in [0:entries.size] do
    let mut lengths : Std.HashMap GlobalDeclId Nat := {}
    for eOpt in cur do
      if let some (g, _) := eOpt then
        if let some bs := g.bytes then
          lengths := lengths.insert g.id bs.length
    let mut changed := false
    let mut next : Array (Option (GlobalDecl × Bool)) := Array.mkEmpty cur.size
    for eOpt in cur do
      match eOpt with
      | some (g, false) =>
        if g.bytes.isSome then
          let ok := g.relocations.all fun r =>
            match lengths[r.globalId]? with
            | some tlen => r.targetOffset ≤ tlen
            | none => false
          if ok then
            next := next.push (some (g, false))
          else
            changed := true
            next := next.push (some ({ g with bytes := none, relocations := [] }, false))
        else
          next := next.push (some (g, false))
      | other => next := next.push other
    cur := next
    if !changed then break
  return cur.map (·.map Prod.fst)

private partial def unwrapConstExprCast : ConstExprKind → ConstExprKind
  | .Cast inner => unwrapConstExprCast inner.kind
  | k => k

private def parseGlobalDecl (ptrSize : Nat) (isLittleEndian : Bool) (triple : String)
    (typeDecls : Array (Option TypeDecl)) (j : Json) : ParseM (GlobalDecl × Bool) := do
  -- Rust field order: def_id, item_meta, generics, ty, size, align, ptr_metadata, src, global_kind, value
  let id ← asNat (← getField j "def_id")
  let itemMeta ← parseItemMeta (← getField j "item_meta")
  let generics ← parseGenericParams (← getField j "generics")
  let ty ← parseTy (← getField j "ty")
  let declSize ← parseSizeField (← getField j "size")
  let align ← parseSizeField (← getField j "align")
  let _ ← parseConstExpr (← getField j "ptr_metadata")
  let vtSrc ← parseGlobalSource (← getField j "src")
  let vtableSelfTy := vtSrc.map Prod.fst
  let vtableTraitDeclId := vtSrc.map Prod.snd
  let isVTable := match getField? j "global_kind" with
    | some (.str "VTable") => true
    | _ => false
  let valJ ← getField j "value"
  let c ← parseConstExpr valJ
  let st ← get
  let isRawMemory := match c.kind with | .RawMemory _ => true | _ => false
  let mut bytes : Option (List (Option UInt8)) := none
  let mut relocations : List GlobalReloc := []
  match c.kind with
  | .RawMemory bs =>
    -- Also extract relocations if raw JSON carries Provenance entries (including Deduplicated).
    let rawPair := unwrapConstJson st.constJsons valJ
    let mut ok := true
    if let some pair := rawPair then
      if let .ok parr := pair.getArr? then
        if let some rm := parr[0]?.bind (fun k => getField? k "RawMemory") then
          if let .ok barr := rm.getArr? then
            for i in [0:barr.size] do
              if let some frag := getField? barr[i]! "Provenance" then
                let idx := (getField? frag "index").bind (fun x => x.getNat?.toOption) |>.getD 0
                if idx == 0 then
                  if let some prov := getField? frag "provenance" then
                    if let some gref := getField? prov "Global" then
                      let gid ← asNat (← getField gref "id")
                      let offIv ← parseIntegerValue (← getField frag "offset")
                      if offIv.value < 0 then
                        ok := false
                      else
                        relocations := relocations ++ [{ offset := i, globalId := gid, targetOffset := offIv.value.toNat }]
                    else
                      ok := false
    if ok then bytes := some bs
  | _ =>
    if !isVTable then
      if let some (bs, rels) :=
          serializeConstBytes? ptrSize isLittleEndian triple typeDecls st.tys st.constJsons valJ then
        bytes := some bs
        relocations := rels
  if let (some sz, some bs) := (declSize, bytes) then
    if bs.length != sz then
      bytes := none
      relocations := []
  let mut vtableMethods : List (Nat × FnPtr) := []
  if isVTable then
    match c.kind, ty with
    | .Adt _ fields, .Adt vtRef =>
      if let some vtTd := typeDecls[vtRef.id]?.join then
        for (fieldKey, idx) in vtTd.vtableFields do
          if fieldKey == "Drop" || fieldKey.startsWith "Method:" then
            if let some fc := fields[idx]? then
              match unwrapConstExprCast fc.kind with
              | .FnPtr fp | .FnDef fp => vtableMethods := vtableMethods ++ [(idx, fp)]
              | _ => pure ()
    | _, _ => pure ()
  let (initFun?, initGenerics?) :=
    if bytes.isNone && !isVTable then
      match unwrapConstExprCast c.kind with
      | .Call { kind := .Fun fid, generics := fg } [] => (some fid, some fg)
      | _ => (none, none)
    else (none, none)
  return ({
    id, itemMeta, generics, ty, bytes, relocations, align,
    isVTable, vtableSelfTy, vtableTraitDeclId, vtableMethods, initFun?, initGenerics?
  }, isRawMemory)

private def parseTraitDecl (typeDecls : Array (Option TypeDecl)) (j : Json) : ParseM TraitDecl := do
  -- Rust field order: def_id, item_meta, src, is_unsafe, is_auto, impl_restriction, generics,
  --   implied_clauses, consts, types, methods, vtable
  let id ← asNat (← getField j "def_id")
  let itemMeta ← parseItemMeta (← getField j "item_meta")
  if let some ir := getField? j "impl_restriction" then
    let (irTag, irPay) ← parseTaggedVariant ir
    if irTag == "Restricted" then
      if let some nm := irPay then
        let _ ← parseName nm
  let traitGen ← parseGenericParams (← getField j "generics")
  for ic in (← asArr (← getField j "implied_clauses")) do
    let _ ← parseRegionBinder parseTraitDeclRef (← getField ic "trait_")
  for c in (← asArr (← getField j "consts")) do
    if !c.isNull then
      -- Rust TraitAssocConst field order: name, attr_info, ty, default
      let _ ← parseTy (← getField c "ty")
      if let some defJ := getField? c "default" then
        let _ ← asOpt parseGlobalDeclRef defJ
  for tb in (← asArr (← getField j "types")) do
    if tb.isNull then continue
    let _ ← parseGenericParams (← getField tb "params")
    let sb ← getField tb "skip_binder"
    -- Rust TraitAssocTy field order: name, attr_info, default, implied_clauses
    if let some defJ := getField? sb "default" then
      let _ ← asOpt parseTraitAssocTyImpl defJ
    if let some clauses := getField? sb "implied_clauses" then
      for cl in (← asArr clauses) do
        let _ ← parseRegionBinder parseTraitDeclRef (← getField cl "trait_")
  let mut methods : List String := []
  let mut methodSigs : List (Option TraitMethodSig) := []
  for mb in (← asArr (← getField j "methods")) do
    if mb.isNull then
      methods := methods ++ ["<skipped>"]
      methodSigs := methodSigs ++ [none]
      continue
    let _ ← parseGenericParams (← getField mb "params")
    let sb ← getField mb "skip_binder"
    -- Rust TraitMethod field order: name, item_meta, signature, default
    let mname ← asStr (← getField sb "name")
    methods := methods ++ [mname]
    if let some im := getField? sb "item_meta" then
      let _ ← parseItemMeta im
    let mut msig? : Option TraitMethodSig := none
    if let some sigJ := getField? sb "signature" then
      let sig ← parseFunSigRaw sigJ
      let flatInputs := sig.inputs.map (flattenBinderTy traitGen.numTypes traitGen.numConsts traitGen.numTraitClauses)
      let flatOutput := flattenBinderTy traitGen.numTypes traitGen.numConsts traitGen.numTraitClauses sig.output
      msig? := some { inputs := flatInputs, output := flatOutput, abi := sig.abi }
    methodSigs := methodSigs ++ [msig?]
    if let some defJ := getField? sb "default" then
      let _ ← asOpt parseFunDeclRef defJ
  let mut vtableMethodSlots : Option (List Nat) := none
  let mut vtableMethodMap : List (Nat × Nat) := []
  if let some vt := getField? j "vtable" then
    if let some vtRef ← asOpt parseTypeDeclRef vt then
      if let some (some vtd) := typeDecls[vtRef.id]? then
        let slots := vtd.vtableFields.filterMap fun (k, idx) =>
          if k == "Drop" || k.startsWith "Method:" then some idx else none
        vtableMethodSlots := some slots
        vtableMethodMap := vtd.vtableFields.filterMap fun (k, idx) =>
          match k.splitOn ":" with
          | ["Method", midStr, "[]"] => (midStr.toNat?).map (·, idx)
          | _ => none
  return { id, itemMeta, methods, vtableMethodSlots, methodSigs, vtableMethodMap }

private def parseTraitImpl (j : Json) : ParseM TraitImpl := do
  -- Rust field order: def_id, item_meta, src, impl_trait, is_negative, is_unsafe, generics,
  --   implied_trait_refs, consts, types, methods, vtable
  let id ← asNat (← getField j "def_id")
  let itemMeta ← parseItemMeta (← getField j "item_meta")
  let implTrait ← parseTraitDeclRef (← getField j "impl_trait")
  let generics ← parseGenericParams (← getField j "generics")
  let mut impliedTraitRefs : List TraitRef := []
  for itr in (← asArr (← getField j "implied_trait_refs")) do
    impliedTraitRefs := impliedTraitRefs ++ [← parsePolyTraitRef itr]
  let mut consts : List (Nat × GlobalDeclId × GenericArgs) := []
  let constsArr ← asArr (← getField j "consts")
  for cid in [0:constsArr.size] do
    let c := constsArr[cid]!
    if c.isNull then continue
    -- Rust: IndexMap<AssocConstId, GlobalDeclRef>
    let (gid, cg) ←
      if let some v := getField? c "value" then
        parseGlobalDeclRef v
      else
        parseGlobalDeclRef c
    consts := consts ++ [(cid, gid, cg)]
  let mut types : List (AssocTypeId × Ty) := []
  let mut typeClauses : List (AssocTypeId × List TraitRef) := []
  let typesArr ← asArr (← getField j "types")
  for aid in [0:typesArr.size] do
    let tb := typesArr[aid]!
    if tb.isNull then continue
    let _ ← parseGenericParams (← getField tb "params")
    let (aty, clauses) ← parseTraitAssocTyImpl (← getField tb "skip_binder")
    types := types ++ [(aid, flattenBinderTy generics.numTypes generics.numConsts generics.numTraitClauses aty)]
    let flatClauses := clauses.map (flattenBinderTraitRef generics.numTypes generics.numConsts generics.numTraitClauses)
    typeClauses := typeClauses ++ [(aid, flatClauses)]
  let mut methods : List (MethodId × FnPtr) := []
  let methodsArr ← asArr (← getField j "methods")
  for mid in [0:methodsArr.size] do
    let mb := methodsArr[mid]!
    if mb.isNull then continue
    let _ ← parseGenericParams (← getField mb "params")
    let sb ← getField mb "skip_binder"
    let (fid, fg) ← parseFunDeclRef sb
    let flatFg := flattenBinderGenericArgs generics.numTypes generics.numConsts generics.numTraitClauses fg
    methods := methods ++ [(mid, { kind := .Fun fid, generics := flatFg })]
  let mut vtableGlobalId : Option GlobalDeclId := none
  if let some vt := getField? j "vtable" then
    if !vt.isNull then
      if let some _ := getField? vt "id" then
        let (gid, _) ← parseGlobalDeclRef vt
        vtableGlobalId := some gid
      else match vt with
        | .obj m =>
          match m.toList with
          | [(k, inner)] =>
            if let some _ := getField? inner "id" then
              let (gid, _) ← parseGlobalDeclRef inner
              if k == "VTable" then
                vtableGlobalId := some gid
          | _ => pure ()
        | _ => pure ()
  return {
    id, itemMeta, traitId := implTrait.id, implTypeArgs := implTrait.generics.types,
    generics, impliedTraitRefs, types, typeClauses, consts, methods, vtableGlobalId
  }

private def parseTargetInfo (j : Json) : ParseM TargetInfo := do
  let triple ← asStr (← getField j "key")
  let val ← getField j "value"
  let ptrSize ← asNat (← getField val "target_pointer_size")
  let isLittleEndian ← asBool (← getField val "is_little_endian")
  let panicStr := (getField? val "panic_strategy").bind (fun x => x.getStr?.toOption) |>.getD "Unwind"
  let cEnumSmallestBytes ← match getField? val "c_enum_smallest_repr_ty" with
    | some cj => pure ((IntegerTy.Signed (← parseIntTy cj)).byteSize ptrSize)
    | none => pure 4
  let mut primitiveAlignments : List (ScalarTy × Nat) := []
  if let some paJ := getField? val "primitive_alignments" then
    for entry in (← asArr paJ) do
      let st ← parseScalarTy (← getField entry "key")
      let al ← asNat (← getField entry "value")
      primitiveAlignments := primitiveAlignments ++ [(st, al)]
  return {
    triple, ptrSize, isLittleEndian, panicUnwind := panicStr == "Unwind",
    cEnumSmallestBytes, primitiveAlignments
  }

/-- Parse a Charon `.llbc` `CrateData` JSON object into a `MiniRust.LLBC.Crate`. -/
def parseLlbcJson (root : Json) : Except String Crate := do
  let action : ParseM Crate := do
    let translated ← getField root "translated"
    let crateName ← asStr (← getField translated "crate_name")
    let targets ← (← asArr (← getField translated "target_information")).toList.mapM parseTargetInfo
    let ptrSize := targets.head?.map (·.ptrSize) |>.getD 8
    let isLittleEndian := targets.head?.map (·.isLittleEndian) |>.getD true
    let triple := targets.head?.map (·.triple) |>.getD ""
    -- Walk `item_names` and `short_names` first so any `PathElem::Impl::Ty` /
    -- `PathElem::Instantiated` `SerDedup::Value` entries are recorded in exact
    -- Rust serialization order before `type_decls`.
    if let some itemNames := getField? translated "item_names" then
      for entry in (← asArr itemNames) do
        let _ ← parseName (← getField entry "value")
    if let some shortNames := getField? translated "short_names" then
      for entry in (← asArr shortNames) do
        let _ ← parseName (← getField entry "value")
    let typeDecls ← (← asArr (← getField translated "type_decls")).mapM (asOpt (parseTypeDecl ptrSize))
    let funDecls ← (← asArr (← getField translated "fun_decls")).mapM (asOpt parseFunDecl)
    let rawGlobalDecls ← (← asArr (← getField translated "global_decls")).mapM
      (asOpt (parseGlobalDecl ptrSize isLittleEndian triple typeDecls))
    let globalDecls := pruneBrokenSynthGlobals rawGlobalDecls
    let traitDecls ← (← asArr (← getField translated "trait_decls")).mapM (asOpt (parseTraitDecl typeDecls))
    let traitImpls ← (← asArr (← getField translated "trait_impls")).mapM (asOpt parseTraitImpl)
    return { crateName, targets, typeDecls, funDecls, globalDecls, traitDecls, traitImpls }
  let (krate, _) ← action.run {}
  return krate

end MiniRust.LLBC
