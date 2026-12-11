import Lean.Data.Json
import LLBC.Syntax

/-!
# Direct Charon `.llbc` JSON Loader

Parses Charon's standard `.llbc` JSON (`CrateData`) directly into `MiniRust.LLBC.Crate`
without any external Rust adapter binary or `MiniRustSpec`/`PolyMiniRust` dependency.

Handles Charon's per-type `SerDedup` interning (`Untagged`, `Value [id, inner]`,
`Deduplicated id`) across all five deduplicated semantic AST types:
`Ty`, `ConstantExpr`, `TraitRef`, `InhabitedPredicate`, and `SizeExpr`.
Because `Lean.Json.obj` stores object keys in sorted order rather than insertion order,
this parser accesses struct fields explicitly in Rust's `SerializeState` field order so
every `Value` entry is registered before any subsequent `Deduplicated` reference.
-/

namespace MiniRust.LLBC

open Lean (Json)

private inductive ParsedSizeExpr where
  | constNat (n : Nat)
  | alignOf
  /-- `Max` whose branches are strictly `constNat`, `alignOf`, or nested `maxWithAlignOf`,
      with at least one concrete `constNat` branch yielding `maxConst`. -/
  | maxWithAlignOf (maxConst : Nat)
  | other (desc : String)

private structure ParseState where
  tys : Std.HashMap Nat Ty := {}
  tyJsons : Std.HashMap Nat Json := {}
  tysShifted : Std.HashMap (Nat × Nat × List Bool) Ty := {}
  tysMaxDepth : Std.HashMap Nat Nat := {}
  tysMaxRegDepth : Std.HashMap Nat Nat := {}
  consts : Std.HashMap Nat ConstExpr := {}
  constJsons : Std.HashMap Nat Json := {}
  constsShifted : Std.HashMap (Nat × Nat × List Bool) ConstExpr := {}
  constsMaxDepth : Std.HashMap Nat Nat := {}
  constsMaxRegDepth : Std.HashMap Nat Nat := {}
  traitRefs : Std.HashMap Nat TraitRef := {}
  traitRefJsons : Std.HashMap Nat Json := {}
  traitRefsShifted : Std.HashMap (Nat × Nat × List Bool) TraitRef := {}
  traitRefsMaxDepth : Std.HashMap Nat Nat := {}
  traitRefsMaxRegDepth : Std.HashMap Nat Nat := {}
  inhabited : Std.HashMap Nat InhabitedPred := {}
  sizeExprs : Std.HashMap Nat ParsedSizeExpr := {}
  traitImplHeaders : Std.HashMap Nat Unit := {}
  canonIntern : Std.HashMap String Nat := {}
  canonTyIds : Std.HashMap Nat Nat := {}
  canonConstIds : Std.HashMap Nat Nat := {}
  canonTraitRefIds : Std.HashMap Nat Nat := {}
  unshiftDepth : Nat := 0
  regBinderStack : List Bool := []
  localTypeDepth : Nat := 0
  maxEscapeTypeDepth : Nat := 0
  localRegDepth : Nat := 0
  maxEscapeRegDepth : Nat := 0
  ptrSize : Nat := 8
  isLittleEndian : Bool := true
  triple : String := ""
  parsedTypeDecls : Array (Option TypeDecl) := #[]
  boxAdtIds : Std.HashSet TypeDeclId := {}
  sysrootFiles : Std.HashMap Nat String := {}
  spanFileIds : Std.HashMap Nat (Option Nat) := {}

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

private def optNat (j : Json) : Option Nat :=
  match j.getNat? with
  | .ok n => some n
  | .error _ => j.getStr?.toOption.bind String.toNat?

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
      modify fun st =>
        let m := getTbl st
        let st' := setTbl st {}
        setTbl st' (m.insert id v)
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

private partial def parseDedupShifted {α : Type}
    (getBase : ParseState → Std.HashMap Nat α)
    (setBase : ParseState → Std.HashMap Nat α → ParseState)
    (getShifted : ParseState → Std.HashMap (Nat × Nat × List Bool) α)
    (setShifted : ParseState → Std.HashMap (Nat × Nat × List Bool) α → ParseState)
    (getJsons : ParseState → Std.HashMap Nat Json)
    (setJsons : ParseState → Std.HashMap Nat Json → ParseState)
    (getMaxD : ParseState → Std.HashMap Nat Nat)
    (setMaxD : ParseState → Std.HashMap Nat Nat → ParseState)
    (getMaxRegD : ParseState → Std.HashMap Nat Nat)
    (setMaxRegD : ParseState → Std.HashMap Nat Nat → ParseState)
    (label : String)
    (p : Json → ParseM α)
    (j : Json) : ParseM α := do
  let st0 ← get
  let dType := st0.unshiftDepth
  let outerStack := st0.regBinderStack
  let prevLocT := st0.localTypeDepth
  let prevLocR := st0.localRegDepth
  let prevEscT := st0.maxEscapeTypeDepth
  let prevEscR := st0.maxEscapeRegDepth
  if let some inner := getField? j "Untagged" then
    p inner
  else if let some pair := getField? j "Value" then
    let arr ← asArr pair
    if h : arr.size = 2 then
      let id ← asNat arr[0]
      modify fun st =>
        let js := getJsons st
        let st' := setJsons st {}
        setJsons st' (js.insert id arr[1])
      modify fun st =>
        { st with
          unshiftDepth := 0
          regBinderStack := []
          localTypeDepth := 0
          localRegDepth := 0
          maxEscapeTypeDepth := 0
          maxEscapeRegDepth := 0 }
      let v0 ← p arr[1]
      let stV0 ← get
      let curEscT := stV0.maxEscapeTypeDepth
      let curEscR := stV0.maxEscapeRegDepth
      modify fun st =>
        let m := getBase st
        let st1 := setBase st {}
        let st2 := setBase st1 (m.insert id v0)
        let md := getMaxD st2
        let st3 := setMaxD st2 {}
        let st4 := setMaxD st3 (md.insert id curEscT)
        let mr := getMaxRegD st4
        let st5 := setMaxRegD st4 {}
        setMaxRegD st5 (mr.insert id curEscR)
      let edType := min dType curEscT
      let effStack := outerStack.take curEscR
      let propEscT := if curEscT > prevLocT then max prevEscT (curEscT - prevLocT) else prevEscT
      let propEscR := if curEscR > prevLocR then max prevEscR (curEscR - prevLocR) else prevEscR
      if edType == 0 && effStack.all (fun b => b) then
        modify fun st =>
          { st with
            unshiftDepth := dType
            regBinderStack := outerStack
            localTypeDepth := prevLocT
            localRegDepth := prevLocR
            maxEscapeTypeDepth := propEscT
            maxEscapeRegDepth := propEscR }
        return v0
      else
        modify fun st =>
          { st with
            unshiftDepth := edType
            regBinderStack := effStack
            localTypeDepth := 0
            localRegDepth := 0
            maxEscapeTypeDepth := 0
            maxEscapeRegDepth := 0 }
        let vd ← p arr[1]
        modify fun st =>
          let sm := getShifted st
          let st1 := setShifted st {}
          let st2 := setShifted st1 (sm.insert (id, edType, effStack) vd)
          { st2 with
            unshiftDepth := dType
            regBinderStack := outerStack
            localTypeDepth := prevLocT
            localRegDepth := prevLocR
            maxEscapeTypeDepth := propEscT
            maxEscapeRegDepth := propEscR }
        return vd
    else
      throw s!"malformed SerDedup::Value for {label}"
  else if let some idJson := getField? j "Deduplicated" then
    let id ← asNat idJson
    let curEscT := (getMaxD st0).getD id 0
    let curEscR := (getMaxRegD st0).getD id 0
    let edType := min dType curEscT
    let effStack := outerStack.take curEscR
    let propEscT := if curEscT > prevLocT then max prevEscT (curEscT - prevLocT) else prevEscT
    let propEscR := if curEscR > prevLocR then max prevEscR (curEscR - prevLocR) else prevEscR
    if edType == 0 && effStack.all (fun b => b) then
      if let some v := (getBase st0)[id]? then
        modify fun st =>
          { st with maxEscapeTypeDepth := propEscT, maxEscapeRegDepth := propEscR }
        return v
    else
      if let some v := (getShifted st0)[(id, edType, effStack)]? then
        modify fun st =>
          { st with maxEscapeTypeDepth := propEscT, maxEscapeRegDepth := propEscR }
        return v
    let raw? := (getJsons st0)[id]?
    match raw? with
    | some raw =>
      modify fun st =>
        { st with
          unshiftDepth := edType
          regBinderStack := effStack
          localTypeDepth := 0
          localRegDepth := 0
          maxEscapeTypeDepth := 0
          maxEscapeRegDepth := 0 }
      let v ← p raw
      modify fun st =>
        if edType == 0 && effStack.all (fun b => b) then
          let m := getBase st
          let st1 := setBase st {}
          let st2 := setBase st1 (m.insert id v)
          { st2 with
            unshiftDepth := dType
            regBinderStack := outerStack
            localTypeDepth := prevLocT
            localRegDepth := prevLocR
            maxEscapeTypeDepth := propEscT
            maxEscapeRegDepth := propEscR }
        else
          let sm := getShifted st
          let st1 := setShifted st {}
          let st2 := setShifted st1 (sm.insert (id, edType, effStack) v)
          { st2 with
            unshiftDepth := dType
            regBinderStack := outerStack
            localTypeDepth := prevLocT
            localRegDepth := prevLocR
            maxEscapeTypeDepth := propEscT
            maxEscapeRegDepth := propEscR }
      return v
    | none => throw s!"missing deduplicated {label} #{id}"
  else
    p j

private def withBinderUnshift {α : Type} (hasBoundRegions : Bool) (act : ParseM α) : ParseM α := do
  let st0 ← get
  let prevU := st0.unshiftDepth
  let prevStack := st0.regBinderStack
  let prevLocT := st0.localTypeDepth
  let prevLocR := st0.localRegDepth
  modify fun st =>
    { st with
      unshiftDepth := prevU + 1
      regBinderStack := hasBoundRegions :: prevStack
      localTypeDepth := prevLocT + 1
      localRegDepth := prevLocR + 1 }
  let res ← act
  modify fun st =>
    { st with
      unshiftDepth := prevU
      regBinderStack := prevStack
      localTypeDepth := prevLocT
      localRegDepth := prevLocR }
  return res

private def withUnshift {α : Type} (act : ParseM α) : ParseM α :=
  withBinderUnshift false act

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
      let rawD ← asNat arr[0]
      let st ← get
      if rawD >= st.localTypeDepth then
        let esc := rawD + 1 - st.localTypeDepth
        if esc > st.maxEscapeTypeDepth then
          modify fun s => { s with maxEscapeTypeDepth := esc }
      return { depth := rawD - st.unshiftDepth, id := ← asNat arr[1] }
    else throw "expected 2-element array for DeBruijnVar::Bound"
  | "Free" => return { depth := 0, id := ← asNat v, isFree := true }
  | _ => throw s!"unknown DeBruijnVar `{tag}`"

private def parseRegionDbVar (j : Json) : ParseM DbVar := do
  let (tag, payload) ← parseTaggedVariant j
  let some v := payload | throw s!"expected payload for DeBruijnVar `{tag}`"
  match tag with
  | "Bound" =>
    let arr ← asArr v
    if h : arr.size = 2 then
      let rawD ← asNat arr[0]
      let st ← get
      if rawD >= st.localRegDepth then
        let esc := rawD + 1 - st.localRegDepth
        if esc > st.maxEscapeRegDepth then
          modify fun s => { s with maxEscapeRegDepth := esc }
      let erasedBelow := (st.regBinderStack.take rawD).foldl (fun c b => if b then c else c + 1) 0
      return { depth := rawD - erasedBelow, id := ← asNat arr[1] }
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

private def parseReprOptions (j : Json) : ParseM RawReprOptions := do
  let algoStr ← asStr (← getField j "repr_algo")
  let reprAlgo : RawReprAlgorithm ← match algoStr with
    | "Rust" => pure .Rust
    | "C" => pure .C
    | "Simd" => pure .Simd
    | other => throw s!"unknown ReprAlgorithm `{other}`"
  let alignModif ← asOpt (fun am => do
    let (tag, payload) ← parseTaggedVariant am
    let some v := payload | throw s!"expected payload for AlignmentModifier `{tag}`"
    match tag with
    | "Align" => return .Align (← asNat v)
    | "Pack" => return .Pack (← asNat v)
    | _ => throw s!"unknown AlignmentModifier `{tag}`") (← getField j "align_modif")
  let transparent ← asBool (← getField j "transparent")
  let explicitDiscrType ← asOpt parseIntegerTy (← getField j "explicit_discr_type")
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
      let check (v : Json) : Bool :=
        match v with
        | .str s => s == "RustcNoWritable"
        | .obj m => m.contains "RustcNoWritable"
        | _ => false
      check a || match getField? a "Builtin" with
        | some inner => check inner
        | none => false
  | _ => false

private def parseAttrRustcAlign (attrInfo : Json) : Option Nat :=
  match getField? attrInfo "attributes" with
  | some (.arr attrs) =>
    attrs.foldl (init := none) fun acc a =>
      let extract (v : Json) : Option Nat :=
        match getField? v "RustcAlign" with
        | some ra =>
          match getField? ra "align" with
          | some aj => aj.getNat?.toOption
          | none => ra.getNat?.toOption
        | none => none
      let found? := extract a <|> (getField? a "Builtin").bind extract
      match acc, found? with
      | some x, some y => some (max x y)
      | x, y => x <|> y
  | _ => none

private def parseAttrRustcAllocator (attrInfo : Json) : Bool :=
  match getField? attrInfo "attributes" with
  | some (.arr attrs) =>
    attrs.any fun a =>
      let isAlloc (v : Json) : Bool :=
        match v with
        | .str s =>
          s == "RustcAllocator" || s == "RustcDeallocator" ||
          s == "RustcReallocator" || s == "RustcAllocatorZeroed"
        | .obj m =>
          m.contains "RustcAllocator" || m.contains "RustcDeallocator" ||
          m.contains "RustcReallocator" || m.contains "RustcAllocatorZeroed"
        | _ => false
      isAlloc a || match getField? a "Builtin" with
        | some inner => isAlloc inner
        | none => false
  | _ => false

private def parseAttrTargetFeatures (attrInfo : Json) : List String :=
  match getField? attrInfo "attributes" with
  | some (.arr attrs) =>
    attrs.foldl (init := []) fun acc a =>
      let extract (v : Json) : List String :=
        match getField? v "TargetFeature" with
        | some tf =>
          match getField? tf "features" with
          | some (.arr fs) =>
            fs.toList.filterMap fun item =>
              match item with
              | .str s => some s
              | .arr pair => pair[0]?.bind fun s => s.getStr?.toOption
              | _ => none
          | _ => []
        | none => []
      let found := extract a ++ match getField? a "Builtin" with
        | some inner => extract inner
        | none => []
      acc ++ found
  | _ => []

mutual
  private partial def genericArgsHasBoundDepthLt (minD : Nat) (g : GenericArgs) : Bool :=
    g.types.any (tyHasBoundDepthLt minD) ||
    g.constGenerics.any (constHasBoundDepthLt minD) ||
    g.traitRefs.any (traitRefHasBoundDepthLt minD)

  private partial def patternHasBoundDepthLt (minD : Nat) : TypePattern → Bool
    | .NotNull | .Other _ => false
    | .Range lo hi =>
      (lo.map (constHasBoundDepthLt minD) |>.getD false) ||
      (hi.map (constHasBoundDepthLt minD) |>.getD false)
    | .OrPattern ps => ps.any (patternHasBoundDepthLt minD)

  private partial def tyHasBoundDepthLt (minD : Nat) : Ty → Bool
    | .TypeVar v => !v.isFree && v.depth < minD
    | .Scalar _ | .Never | .Error _ => false
    | .Array e l => tyHasBoundDepthLt minD e || constHasBoundDepthLt minD l
    | .Slice e | .Ref e _ _ | .RawPtr e _ | .PtrMetadata e => tyHasBoundDepthLt minD e
    | .Adt r => genericArgsHasBoundDepthLt minD r.generics
    | .FnDef fp => fnPtrHasBoundDepthLt minD fp
    | .FnPtr _ r _ ins out? _ _ =>
      (r.map (tyHasBoundDepthLt minD)).getD false ||
      ins.any (tyHasBoundDepthLt minD) ||
      (out?.map (tyHasBoundDepthLt minD)).getD false
    | .DynTrait _ assocs _ aargs =>
        (assocs.any fun (_, _, _, y?) =>
          match y? with | some y => tyHasBoundDepthLt minD y | none => false) ||
        (aargs.any fun p? =>
          match p? with
          | some (ts, ks) => ts.any (tyHasBoundDepthLt minD) || ks.any (constHasBoundDepthLt minD)
          | none => false)
    | .Pattern b p => tyHasBoundDepthLt minD b || patternHasBoundDepthLt minD p
    | .TraitType tr _ g => traitRefHasBoundDepthLt minD tr || genericArgsHasBoundDepthLt minD g

  private partial def traitRefKindHasBoundDepthLt (minD : Nat) : TraitRefKind → Bool
    | .Clause v => !v.isFree && v.depth < minD
    | .TraitImpl r => genericArgsHasBoundDepthLt minD r.generics
    | .ParentClause b _ => traitRefHasBoundDepthLt minD b
    | .ItemClause b _ _ g => traitRefHasBoundDepthLt minD b || genericArgsHasBoundDepthLt minD g
    | .BuiltinOrAuto _ ps ts _ =>
      ps.any (traitRefHasBoundDepthLt minD) || ts.any fun (_, t) => tyHasBoundDepthLt minD t
    | .SelfId | .Dyn | .Unknown _ => false

  private partial def traitRefHasBoundDepthLt (minD : Nat) (tr : TraitRef) : Bool :=
    traitRefKindHasBoundDepthLt minD tr.kind || genericArgsHasBoundDepthLt minD tr.traitGenerics

  private partial def fnPtrHasBoundDepthLt (minD : Nat) (fp : FnPtr) : Bool :=
    let kHit := match fp.kind with
      | .Trait tr _ => traitRefHasBoundDepthLt minD tr
      | _ => false
    kHit || genericArgsHasBoundDepthLt minD fp.generics

  private partial def constHasBoundDepthLt (minD : Nat) (c : ConstExpr) : Bool :=
    let kHit := match c.kind with
      | .Var v => !v.isFree && v.depth < minD
      | .FnDef fp | .FnPtr fp => fnPtrHasBoundDepthLt minD fp
      | .Global _ g | .RefGlobal _ g => genericArgsHasBoundDepthLt minD g
      | .SizeOf t | .AlignOf t | .TypeId t => tyHasBoundDepthLt minD t
      | .OffsetOf r _ _ | .Discriminant r _ => genericArgsHasBoundDepthLt minD r.generics
      | .VTableRef tr | .TraitConst tr _ => traitRefHasBoundDepthLt minD tr
      | .Adt _ fs => fs.any (constHasBoundDepthLt minD)
      | .Repeat v cnt => constHasBoundDepthLt minD v || constHasBoundDepthLt minD cnt
      | .Call fp args => fnPtrHasBoundDepthLt minD fp || args.any (constHasBoundDepthLt minD)
      | .Cast inner => constHasBoundDepthLt minD inner
      | _ => false
    kHit || tyHasBoundDepthLt minD c.ty
end

private def intToBytes (isLittleEndian : Bool) (nBytes : Nat) (val : Int) : List (Option UInt8) :=
  let modulus : Int := Int.ofNat (2 ^ (8 * nBytes))
  let u : Nat := ((val % modulus + modulus) % modulus).toNat
  let le : List (Option UInt8) := (List.range nBytes).map fun i =>
    some (UInt8.ofNat ((u >>> (8 * i)) &&& 0xff))
  if isLittleEndian then le else le.reverse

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

private def unwrapConstKindAndTy (constJsons : Std.HashMap Nat Json) (j : Json) :
    Option (Json × Json) := do
  let raw ← unwrapConstJson constJsons j
  match raw with
  | .arr arr =>
    if h : arr.size = 2 then some (arr[0], arr[1]) else none
  | .obj _ =>
    let kJ ← getField? raw "kind"
    let tJ ← getField? raw "ty"
    some (kJ, tJ)
  | _ => none

private def constJsonAsInt? (constJsons : Std.HashMap Nat Json) (j : Json) : Option Int := do
  let (kindJ, _) ← unwrapConstKindAndTy constJsons j
  let (tag, payload) ← optTagged kindJ
  match tag, payload with
  | "Integer", some v => (optIntegerValue v).map (·.value)
  | _, _ => none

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
    (ty : Ty) (fuel : Nat := 16) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match ty with
    | .Slice _ | .DynTrait _ _ _ _ => some true
    | .Scalar _ | .Array _ _ | .Ref _ _ _ | .RawPtr _ _ | .FnDef _ | .FnPtr ..
    | .Never | .PtrMetadata _ => some false
    | .Pattern base _ => tyIsWidePointee triple typeDecls base fuel'
    | .TypeVar _ | .TraitType _ _ _ | .Error _ => none
    | .Adt ref =>
      if ref.builtin == some .Str then some true
      else if ref.builtin == some .Box || ref.builtin == some (.Tuple 0) then some false
      else match (typeDecls[ref.id]?).join with
        | some td =>
          match td.kind with
          | .Alias inner =>
            tyIsWidePointee triple typeDecls (substTySimple ref.generics.types inner) fuel'
          | _ =>
            match td.ptrMetadata with
            | .None => some false
            | .Length | .VTable _ => some true
            | .InheritFrom inner =>
              tyIsWidePointee triple typeDecls (substTySimple ref.generics.types inner) fuel'
        | none => none

private def tyJsonIsWidePointee (triple : String) (typeDecls : Array (Option TypeDecl))
    (tys : Std.HashMap Nat Ty) (j : Json) (fuel : Nat := 16) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match unwrapTyOrJson tys j with
    | some (.inl ty) => tyIsWidePointee triple typeDecls ty fuel'
    | some (.inr raw) =>
      match optTagged raw with
      | some ("Slice", _) | some ("DynTrait", _) => some true
      | some ("Scalar", _) | some ("Literal", _) | some ("Array", _)
      | some ("Ref", _) | some ("RawPtr", _) | some ("FnDef", _)
      | some ("FnPtr", _) | some ("Never", _) | some ("PtrMetadata", _) => some false
      | some ("Pattern", some v) =>
        match v.getArr?.toOption.bind (fun a => a[0]?) with
        | some baseJ => tyJsonIsWidePointee triple typeDecls tys baseJ fuel'
        | none => none
      | some ("Adt", some v) =>
        let isStr := match getField? v "builtin" with
          | some (.str "Str") => true
          | _ => false
        let isBox := match getField? v "builtin" with
          | some (.str "Box") => true
          | _ => false
        let isUnitTuple := match getField? v "builtin" with
          | some (.obj m) => m.toList == [("Tuple", .num 0)]
          | some (.str "Tuple") =>
            match (getField? v "generics").bind (fun g => getField? g "types") with
            | some (.arr arr) => arr.isEmpty
            | _ => false
          | _ => false
        if isStr then some true
        else if isBox || isUnitTuple then some false
        else match (getField? v "id").bind optNat |>.bind (fun id => (typeDecls[id]?).join) with
          | some td =>
            let zeroGens := td.generics.numTypes == 0 && td.generics.numConsts == 0 &&
              td.generics.numTraitClauses == 0
            match td.kind with
            | .Alias inner =>
              if zeroGens then tyIsWidePointee triple typeDecls inner fuel' else none
            | _ =>
              match td.ptrMetadata with
              | .None => some false
              | .Length | .VTable _ => some true
              | .InheritFrom inner =>
                if zeroGens then tyIsWidePointee triple typeDecls inner fuel' else none
          | none => none
      | _ => none
    | none => none

private def tyJsonPtrIsWide (triple : String) (typeDecls : Array (Option TypeDecl))
    (tys : Std.HashMap Nat Ty) (j : Json) : Option Bool := do
  match ← unwrapTyOrJson tys j with
  | .inl (.Ref pt _ _) | .inl (.RawPtr pt _) =>
    tyIsWidePointee triple typeDecls pt
  | .inl _ => none
  | .inr raw =>
    let (tag, payload) ← optTagged raw
    match tag, payload with
    | "Ref", some v =>
      let arr ← v.getArr?.toOption
      let ptJ ← arr[1]?
      tyJsonIsWidePointee triple typeDecls tys ptJ
    | "RawPtr", some v =>
      let arr ← v.getArr?.toOption
      let ptJ ← arr[0]?
      tyJsonIsWidePointee triple typeDecls tys ptJ
    | _, _ => none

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
    | .FnPtr .. => some ptrSize
    | .Ref pt _ _ | .RawPtr pt _ =>
      (tyIsWidePointee triple typeDecls pt fuel').map fun isWide =>
        if isWide then 2 * ptrSize else ptrSize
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
        let isWide ← tyJsonIsWidePointee triple typeDecls tys ptJ fuel'
        some (if isWide then 2 * ptrSize else ptrSize)
      | "RawPtr", some v =>
        let arr ← v.getArr?.toOption
        let ptJ ← arr[0]?
        let isWide ← tyJsonIsWidePointee triple typeDecls tys ptJ fuel'
        some (if isWide then 2 * ptrSize else ptrSize)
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
    let hasNoGenerics : Bool :=
      match getField? gref "generics" with
      | none => true
      | some gj =>
        let emptyArr (k : String) : Bool :=
          match getField? gj k with
          | none => true
          | some av => match av.getArr? with | .ok a => a.isEmpty | .error _ => false
        emptyArr "types" && emptyArr "const_generics" && emptyArr "trait_refs"
    if !hasNoGenerics then none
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

private def serializeRawMemoryJson? (ptrSize : Nat) (rmJ : Json) :
    Option (List (Option UInt8) × List GlobalReloc) := do
  let barr ← rmJ.getArr?.toOption
  let mut bs : List (Option UInt8) := []
  let mut relocs : List GlobalReloc := []
  let mut expect : Option (GlobalDeclId × Nat × Nat) := none
  for i in [0:barr.size] do
    let bj := barr[i]!
    let (tag, payload) ← optTagged bj
    match tag, payload with
    | "Uninit", _ =>
      if expect.isSome then none
      bs := bs ++ [none]
    | "Value", some v =>
      if expect.isSome then none
      let b ← optNat v
      if b ≥ 256 then none
      bs := bs ++ [some (UInt8.ofNat b)]
    | "Provenance", some frag =>
      let idx ← (getField? frag "index").bind optNat
      let prov ← getField? frag "provenance"
      let gref ← getField? prov "Global"
      let hasNoGenerics : Bool :=
        match getField? gref "generics" with
        | none => true
        | some gj =>
          let emptyArr (k : String) : Bool :=
            match getField? gj k with
            | none => true
            | some av => match av.getArr? with | .ok a => a.isEmpty | .error _ => false
          emptyArr "types" && emptyArr "const_generics" && emptyArr "trait_refs"
      if !hasNoGenerics then none
      let gid ← (getField? gref "id").bind optNat
      let offIv ← (getField? frag "offset").bind optIntegerValue
      if offIv.value < 0 then none
      let toff := offIv.value.toNat
      if idx == 0 then
        if expect.isSome then none
        relocs := relocs ++ [{ offset := i, globalId := gid, targetOffset := toff }]
        expect := if ptrSize > 1 then some (gid, toff, 1) else none
      else
        match expect with
        | some (egid, etoff, eidx) =>
          if egid == gid && etoff == toff && eidx == idx then
            expect := if idx + 1 < ptrSize then some (egid, etoff, idx + 1) else none
          else none
        | none => none
      bs := bs ++ [none]
    | _, _ => none
  if expect.isSome then none
  return (bs, relocs)

private def serializeConstBytes? (ptrSize : Nat) (isLittleEndian : Bool) (triple : String)
    (typeDecls : Array (Option TypeDecl)) (tys : Std.HashMap Nat Ty)
    (constJsons : Std.HashMap Nat Json) (j : Json) (fuel : Nat := 64) :
    Option (List (Option UInt8) × List GlobalReloc) :=
  match fuel with
  | 0 => none
  | fuel' + 1 => do
    let (kindJ, tyJ) ← unwrapConstKindAndTy constJsons j
    let (tag, payload) ← optTagged kindJ
      match tag, payload with
      | "RawMemory", some v => serializeRawMemoryJson? ptrSize v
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
            let isWide ← tyJsonPtrIsWide triple typeDecls tys tyJ
            if isWide then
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
            let isWide ← tyJsonPtrIsWide triple typeDecls tys tyJ
            if isWide then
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
            let targetIsWide ← tyJsonPtrIsWide triple typeDecls tys targetTyJ
            if ibs.length == 2 * ptrSize && !targetIsWide then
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
                let isTransparent : Bool :=
                  (do
                    let adtId ← tyJsonAdtId? tys tyJ
                    let td ← (typeDecls[adtId]?).join
                    let repr : RawReprOptions := match td.layouts.head? with
                      | some (_, lay) => lay.repr
                      | none =>
                        match td.monoLayouts.head? with
                        | some (_, ls) =>
                          match ls.head? with
                          | some (_, lay) => lay.repr
                          | none => {}
                        | none => {}
                    some repr.transparent).getD false
                if isTransparent then
                  match fields with
                  | [single] => some single
                  | _ => none
                else none
        else none
      | _, _ => none

/-! ## Mutually Recursive Dedup-Aware Parsers -/

mutual
  private partial def parseRegion (j : Json) : ParseM Region := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "Static", _ => return .Static
    | "Erased", _ => return .Erased
    | "Var", some v => return .Var (← parseRegionDbVar v)
    | "Body", some v => return .Body (← asNat v)
    | "Lub", some v => return .Lub (← parseTy v)
    | "Llo", some v => return .Llo (← parseTy v)
    | "Intersection", some v =>
      let pair ← asArr v
      if h : pair.size = 2 then
        return .Intersection (← parseRegion pair[0]) (← parseRegion pair[1])
      else
        throw "malformed Region::Intersection"
    | _, _ => return .Erased

  private partial def parseRegionArgs (j : Json) : ParseM Unit := do
    if let some regs := getField? j "regions" then
      for r in (← asArr regs) do
        let _ ← parseRegion r

  private partial def parseOutlivesPred (j : Json) : ParseM (Region × Region) := do
    let pair ← asArr j
    if h : pair.size = 2 then
      return (← parseRegion pair[0], ← parseRegion pair[1])
    else
      throw "malformed OutlivesPred"

  private partial def parseRegionBinder {α : Type} (p : Json → ParseM α) (j : Json) : ParseM α := do
    -- Rust RegionBinder<T> field order: regions, outlives, skip_binder
    if let some ols := getField? j "outlives" then
      for ol in (← asArr ols) do
        let _ ← parseRegionBinder parseOutlivesPred ol
    p (← getField j "skip_binder")

  private partial def parseRegionBinderUnshifted {α : Type} (p : Json → ParseM α) (j : Json) :
      ParseM (RegionBinder α) := do
    -- Rust RegionBinder<T> field order: regions, outlives, skip_binder
    let numRegs ← match getField? j "regions" with
      | some rJ => pure (← asArr rJ).size
      | none => pure 0
    withBinderUnshift (numRegs > 0) do
      let mut ols : List (Region × Region) := []
      if let some olsJ := getField? j "outlives" then
        for ol in (← asArr olsJ) do
          let olRb ← parseRegionBinderUnshifted parseOutlivesPred ol
          let olPred :=
            if olRb.numRegions > 0 then
              (closeErasedRegionBinderRegion olRb.val.1 0, closeErasedRegionBinderRegion olRb.val.2 0)
            else
              olRb.val
          ols := ols ++ [olPred]
      let val ← p (← getField j "skip_binder")
      return { numRegions := numRegs, regionsOutlive := ols, val }

  private partial def parseGenericArgs (j : Json) : ParseM GenericArgs := do
    -- Rust field order: regions, types, const_generics, trait_refs
    let mut regions : List Region := []
    if let some regs := getField? j "regions" then
      for r in (← asArr regs) do
        regions := regions ++ [← parseRegion r]
    let types ← (← asArr (← getField j "types")).toList.mapM parseTy
    let constGenerics ← (← asArr (← getField j "const_generics")).toList.mapM parseConstExpr
    let traitRefs ← (← asArr (← getField j "trait_refs")).toList.mapM parsePolyTraitRef
    return { types, constGenerics, traitRefs, regions }

  private partial def parseTypeDeclRef (j : Json) : ParseM TypeDeclRef := do
    let id ← asNat (← getField j "id")
    let generics ← parseGenericArgs (← getField j "generics")
    let builtin ← match getField? j "builtin" with
      | some b =>
        let bt? ← asOpt parseBuiltinTy b
        pure (bt?.map fun bt =>
          if bt == .Other "Tuple" then .Tuple generics.types.length else bt)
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
    let rb ← parseRegionBinderUnshifted parseTraitRef j
    return if rb.numRegions > 0 then closeErasedRegionBinderTraitRef rb.val 0 else rb.val

  private partial def parseTraitAssocTyImpl (j : Json) : ParseM (Ty × List TraitRef) := do
    -- Rust field order: value, implied_trait_refs
    let aty ← parseTy (← getField j "value")
    let mut clauses : List TraitRef := []
    for itr in (← asArr (← getField j "implied_trait_refs")) do
      clauses := clauses ++ [← parsePolyTraitRef itr]
    return (aty, clauses)

  private partial def parseGenericParamsWithClauses (j : Json) (skipTtc : Bool := false) :
      ParseM (GenericParams × List TraitDeclRef × Bool) := do
    -- Rust field order: regions, types, const_generics, trait_clauses, outlives, trait_type_constraints
    let regions ← asArr (← getField j "regions")
    let types ← asArr (← getField j "types")
    let constGenerics ← asArr (← getField j "const_generics")
    for cg in constGenerics do
      if let some tyJ := getField? cg "ty" then
        let _ ← parseTy tyJ
    let traitClauses ← asArr (← getField j "trait_clauses")
    let mut parsedClauses : List TraitDeclRef := []
    let mut traitClauseRegionBinders : List (Nat × List (Region × Region)) := []
    let mut hasOutlivesOrTtc := false
    for tc in traitClauses do
      let trBinder ← getField tc "trait_"
      let rb ← parseRegionBinderUnshifted parseTraitDeclRef trBinder
      if !rb.regionsOutlive.isEmpty then hasOutlivesOrTtc := true
      parsedClauses := parsedClauses ++ [rb.val]
      traitClauseRegionBinders := traitClauseRegionBinders ++ [(rb.numRegions, rb.regionsOutlive)]
    let mut regionsOutlive : List (Region × Region) := []
    let mut regionsOutliveBinders : List Nat := []
    let mut typesOutlive : List (Ty × Region) := []
    let mut typesOutliveBinders : List Nat := []
    if let some outlivesJ := getField? j "outlives" then
      let olArr ← asArr outlivesJ
      if !olArr.isEmpty then hasOutlivesOrTtc := true
      for ol in olArr do
        let rb ← parseRegionBinderUnshifted parseOutlivesPred ol
        regionsOutlive := regionsOutlive ++ [rb.val]
        regionsOutliveBinders := regionsOutliveBinders ++ [rb.numRegions]
        match rb.val with
        | (.Llo ty, r) =>
          typesOutlive := typesOutlive ++ [(ty, r)]
          typesOutliveBinders := typesOutliveBinders ++ [rb.numRegions]
        | _ => pure ()
    if !skipTtc then
      if let some ttcJ := getField? j "trait_type_constraints" then
        let ttcArr ← asArr ttcJ
        if !ttcArr.isEmpty then hasOutlivesOrTtc := true
        for ttc in ttcArr do
          let _ ← parseRegionBinderUnshifted (fun sb => do
            let _ ← parseTraitRef (← getField sb "trait_ref")
            if let some gJ := getField? sb "generics" then
              let _ ← parseGenericArgs gJ
            let _ ← parseTy (← getField sb "ty")) ttc
    return ({
      numRegions := regions.size
      numTypes := types.size
      numConsts := constGenerics.size
      numTraitClauses := traitClauses.size
      regionsOutlive
      typesOutlive
      traitClauseRegionBinders
      regionsOutliveBinders
      typesOutliveBinders
    }, parsedClauses, hasOutlivesOrTtc)

  private partial def parseGenericParams (j : Json) (skipTtc : Bool := false) : ParseM GenericParams :=
    (·.1) <$> parseGenericParamsWithClauses j skipTtc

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

  private partial def extractDynTraitRefSuperPath (tr : TraitRef) : List TraitClauseId :=
    match tr.kind with
    | .ParentClause base cid => extractDynTraitRefSuperPath base ++ [cid]
    | _ => []

  private partial def parseDynPredicate (j : Json) :
      ParseM (Option TraitDeclId × List TraitDeclId ×
        List (TraitDeclId × AssocTypeId × List TraitClauseId × Option Ty) ×
        List (Option (List Ty × List ConstExpr))) := do
    -- Rust: DynPredicate { binder: Binder<Ty> }
    -- Serialize order: `binder.params` (incl. `trait_type_constraints`), then `binder.skip_binder`.
    let binder ← getField j "binder"
    let params ← getField binder "params"
    let dynGen ← parseGenericParams params (skipTtc := true)
    let mut assocs : List (TraitDeclId × AssocTypeId × List TraitClauseId × Option Ty) := []
    let mut assocTraitArgs : List (Option (List Ty × List ConstExpr)) := []
    if let some ttcJ := getField? params "trait_type_constraints" then
      for ttc in (← asArr ttcJ) do
        let ttcNumRegs ← match getField? ttc "regions" with
          | some rJ => pure (← asArr rJ).size
          | none => pure 0
        let (entry, argEntry) ← parseRegionBinder (fun sb => do
          -- Both `sb.trait_ref` and `sb.ty` sit under 2 local binders (`DynPredicate.binder`
          -- + `ttc` `RegionBinder`, `R11-M1`, `R25-H3`). Parse at raw depth 0 so references to
          -- `_dyn` (raw depth 1) or local region vars (0) are never saturated to outer `Bound(0, _)`,
          -- then unshift across `[ttcHasReg, dynHasReg] ++ prevStack`.
          let st0 ← get
          let prevU := st0.unshiftDepth
          let prevStack := st0.regBinderStack
          let prevLocT := st0.localTypeDepth
          let prevLocR := st0.localRegDepth
          let prevEscT := st0.maxEscapeTypeDepth
          let prevEscR := st0.maxEscapeRegDepth
          modify fun st =>
            { st with
              unshiftDepth := 0
              regBinderStack := []
              localTypeDepth := 0
              localRegDepth := 0
              maxEscapeTypeDepth := 0
              maxEscapeRegDepth := 0 }
          let tr ← parseTraitRef (← getField sb "trait_ref")
          let superPath := extractDynTraitRefSuperPath tr
          let aid ← asNat (← getField sb "type_id")
          if let some gJ := getField? sb "generics" then
            let _ ← parseGenericArgs gJ
          let rawTy ← parseTy (← getField sb "ty")
          let stAfter ← get
          let curEscT := stAfter.maxEscapeTypeDepth
          let curEscR := stAfter.maxEscapeRegDepth
          let escBeyondDynT := curEscT - 2
          let escBeyondDynR := curEscR - 2
          let propEscT := if escBeyondDynT > prevLocT then max prevEscT (escBeyondDynT - prevLocT) else prevEscT
          let propEscR := if escBeyondDynR > prevLocR then max prevEscR (escBeyondDynR - prevLocR) else prevEscR
          modify fun st =>
            { st with
              unshiftDepth := prevU
              regBinderStack := prevStack
              localTypeDepth := prevLocT
              localRegDepth := prevLocR
              maxEscapeTypeDepth := propEscT
              maxEscapeRegDepth := propEscR }
          let fullStack : List Bool := (ttcNumRegs > 0) :: (dynGen.numRegions > 0) :: prevStack
          let shiftTy (t : Ty) : Ty := Id.run do
            let mut cur := t
            let mut regCutoff : Nat := 0
            for b in fullStack do
              if b then
                cur := unshiftTy cur (unshiftReg := false)
                regCutoff := regCutoff + 1
              else
                cur := unshiftTy cur (unshiftReg := true) (regCutoff := regCutoff)
            return cur
          let shiftConst (c : ConstExpr) : ConstExpr := Id.run do
            let mut cur := c
            let mut regCutoff : Nat := 0
            for b in fullStack do
              if b then
                cur := unshiftConst cur (unshiftReg := false)
                regCutoff := regCutoff + 1
              else
                cur := unshiftConst cur (unshiftReg := true) (regCutoff := regCutoff)
            return cur
          let rawNonSelfTys := tr.traitGenerics.types.drop 1
          let rawConsts := tr.traitGenerics.constGenerics
          let argEntry : Option (List Ty × List ConstExpr) :=
            if rawNonSelfTys.any (tyHasBoundDepthLt 2) || rawConsts.any (constHasBoundDepthLt 2) then
              none
            else
              some (rawNonSelfTys.map shiftTy, rawConsts.map shiftConst)
          -- Preserve a `none` tombstone instead of dropping the slot (`R19-H1`) so `lookupDynAssoc?`
          -- never falls back to a sibling generic supertrait instantiation.
          let tyOpt : Option Ty :=
            if tyHasBoundDepthLt 2 rawTy then none else some (shiftTy rawTy)
          return ((tr.traitDeclId, aid, superPath, tyOpt), argEntry)) ttc
        assocs := assocs ++ [entry]
        assocTraitArgs := assocTraitArgs ++ [argEntry]
    let _ ← parseTy (← getField binder "skip_binder")
    -- First trait clause's trait id (if any) serves as principal vtable trait id;
    -- preserve all clause trait ids so `+ Freeze` / `+ Unpin` auto-trait bounds are retained.
    let clauses ← asArr (← getField params "trait_clauses")
    let mut clauseTids : List TraitDeclId := []
    for cl in clauses do
      let trBinder ← getField cl "trait_"
      let sb ← getField trBinder "skip_binder"
      clauseTids := clauseTids ++ [← asNat (← getField sb "id")]
    let tid? := clauseTids.head?
    return (tid?, clauseTids, assocs, assocTraitArgs)

  private partial def parseFunSigRaw (j : Json) : ParseM FunSig := do
    -- Rust field order: is_unsafe, abi, is_variadic, inputs, output
    let isUnsafe ← asBool (← getField j "is_unsafe")
    let abiJ ← getField j "abi"
    let abi := match abiJ with
      | .str s => s
      | .obj m =>
        match m.toList with
        | [("C", payload)] =>
          match getField? payload "unwind" with
          | some (.bool true) => "C-unwind"
          | some (.bool false) => "C"
          | _ => s!"C({payload.compress})"
        | (k, _) :: _ => k
        | [] => "UnknownAbi"
      | _ => "UnknownAbi"
    let isVariadic ← match getField? j "is_variadic" with
      | some v => asBool v
      | none => pure false
    let inputs ← (← asArr (← getField j "inputs")).toList.mapM parseTy
    let output ← parseTy (← getField j "output")
    return { isUnsafe, abi, inputs, output, isVariadic }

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
        let reg ← parseRegion arr[0]
        let pointee ← parseTy arr[1]
        let kind ← parseRefKind arr[2]
        return .Ref pointee kind reg
      else throw "malformed TyKind::Ref"
    | "RawPtr", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let pointee ← parseTy arr[0]
        let kind ← parseRefKind arr[1]
        return .RawPtr pointee kind
      else throw "malformed TyKind::RawPtr"
    | "FnDef", some v =>
      let rb ← parseRegionBinderUnshifted parseFnPtr v
      return .FnDef (if rb.numRegions > 0 then closeErasedRegionBinderFnPtr rb.val 0 else rb.val)
    | "FnPtr", some v =>
      let rb ← parseRegionBinderUnshifted parseFunSigRaw v
      let sig := rb.val
      let rec tyMentionsDynTrait : Ty → Bool
        | .DynTrait _ _ _ _ => true
        | .Ref p _ _ | .RawPtr p _ | .Slice p | .Array p _ | .Pattern p _ | .PtrMetadata p =>
          tyMentionsDynTrait p
        | .Adt ref => ref.generics.types.any tyMentionsDynTrait
        | _ => false
      let recvTy? : Option Ty := sig.inputs.head?.bind fun t =>
        if tyMentionsDynTrait t then some t else none
      return .FnPtr sig.abi recvTy? sig.isVariadic sig.inputs (some sig.output) rb.numRegions rb.regionsOutlive
    | "DynTrait", some v =>
      let (tid?, clauseTids, assocs, assocTraitArgs) ← parseDynPredicate v
      return .DynTrait tid? assocs clauseTids assocTraitArgs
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
    parseDedupShifted (·.tys) (fun st m => { st with tys := m })
      (·.tysShifted) (fun st m => { st with tysShifted := m })
      (·.tyJsons) (fun st m => { st with tyJsons := m })
      (·.tysMaxDepth) (fun st m => { st with tysMaxDepth := m })
      (·.tysMaxRegDepth) (fun st m => { st with tysMaxRegDepth := m })
      "Ty" parseTyRaw j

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
        let gatArgs ← parseGenericArgs (← getField v "generics")
        let cid ← asNat (← getField v "clause_id")
        if let some ca := getField? v "clause_args" then
          parseRegionArgs ca
        pure (.ItemClause base assocId cid gatArgs)
      | "SelfId", _ => pure .SelfId
      | "BuiltinOrAuto", some v =>
        -- Rust field order: builtin_data, parent_trait_refs, types, vtable
        let builtinDataStr := match getField? v "builtin_data" with
          | some (.str s) => s
          | _ => ""
        let isNoop := builtinDataStr == "NoopDestruct"
        let isBuiltinClone := builtinDataStr == "Clone"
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
                let tGen ← parseGenericParams paramsJ
                let aty ← withBinderUnshift (tGen.numRegions > 0)
                  (Prod.fst <$> parseTraitAssocTyImpl (← getField tb "skip_binder"))
                pure (if tGen.numRegions > 0 then closeErasedRegionBinderTy aty 0 else aty)
              else
                let (ty, _) ← parseTraitAssocTyImpl tb
                pure ty
            assocTypes := assocTypes ++ [(aid, aty)]
        if let some vtJ := getField? v "vtable" then
          let _ ← asOpt parseGlobalDeclRef vtJ
        pure (.BuiltinOrAuto isNoop parentRefs assocTypes isBuiltinClone)
      | "Dyn", _ => pure .Dyn
      | "Unknown", some v => pure (.Unknown (v.getStr?.toOption.getD v.compress))
      | _, _ => pure (.Unknown tag)
    let tdRef ← parseTraitDeclRef (← getField j "trait_decl_ref")
    return { kind, traitDeclId := tdRef.id, traitGenerics := tdRef.generics }

  private partial def parseTraitRef (j : Json) : ParseM TraitRef :=
    parseDedupShifted (·.traitRefs) (fun st m => { st with traitRefs := m })
      (·.traitRefsShifted) (fun st m => { st with traitRefsShifted := m })
      (·.traitRefJsons) (fun st m => { st with traitRefJsons := m })
      (·.traitRefsMaxDepth) (fun st m => { st with traitRefsMaxDepth := m })
      (·.traitRefsMaxRegDepth) (fun st m => { st with traitRefsMaxRegDepth := m })
      "TraitRef" parseTraitRefRaw j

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

  private partial def parseRawMemory (v : Json) :
      ParseM (Option (List (Option UInt8) × List GlobalReloc)) := do
    let barr ← asArr v
    let ptrSize := (← get).ptrSize
    let mut bs : List (Option UInt8) := []
    let mut relocs : List GlobalReloc := []
    let mut ok := true
    let mut expect : Option (GlobalDeclId × Nat × Nat) := none
    for i in [0:barr.size] do
      let (tag, payload) ← parseTaggedVariant barr[i]!
      match tag, payload with
      | "Uninit", _ =>
        if expect.isSome then
          ok := false
          expect := none
        bs := bs ++ [none]
      | "Value", some bv =>
        if expect.isSome then
          ok := false
          expect := none
        let n ← asNat bv
        if n ≥ 256 then
          throw s!"RawMemory byte value out of range: {n}"
        bs := bs ++ [some (UInt8.ofNat n)]
      | "Provenance", some frag =>
        -- Rust `PointerFragment` field order: provenance, offset, index
        let prov ← parseGlobalProvenance (← getField frag "provenance")
        let offIv ← parseIntegerValue (← getField frag "offset")
        let idx ← asNat (← getField frag "index")
        bs := bs ++ [none]
        match prov with
        | some (gid, g) =>
          if g.types.isEmpty && g.constGenerics.isEmpty && g.traitRefs.isEmpty && offIv.value ≥ 0 then
            let toff := offIv.value.toNat
            if idx == 0 then
              if expect.isSome then ok := false
              relocs := relocs ++ [{ offset := i, globalId := gid, targetOffset := toff }]
              expect := if ptrSize > 1 then some (gid, toff, 1) else none
            else
              match expect with
              | some (egid, etoff, eidx) =>
                if egid == gid && etoff == toff && eidx == idx then
                  expect := if idx + 1 < ptrSize then some (egid, etoff, idx + 1) else none
                else
                  ok := false
                  expect := none
              | none =>
                ok := false
          else
            ok := false
            expect := none
        | none =>
          ok := false
          expect := none
      | _, _ =>
        throw s!"unknown RawMemory Byte tag `{tag}`"
    if expect.isSome then ok := false
    if ok then return some (bs, relocs) else return none

  private partial def parseConstExprRaw (j : Json) : ParseM ConstExpr := do
    -- Rust: 0.1.333 serialized `(ConstantExprKind, Ty)` as a 2-element array;
    -- 0.1.336 serializes `ConstantExprContents { kind, ty }` as an object.
    let (kindJ, tyJ) ← match j with
      | .arr arr =>
        if h : arr.size = 2 then pure (arr[0], arr[1])
        else throw s!"expected 2-element array for ConstantExpr, got {j.compress.take 120}"
      | .obj _ =>
        let kJ ← getField j "kind"
        let tJ ← getField j "ty"
        pure (kJ, tJ)
      | _ => throw s!"expected array or object for ConstantExpr, got {j.compress.take 120}"
    let (tag, payload) ← parseTaggedVariant kindJ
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
        let elems ← (← asArr v).toList.mapM parseConstExpr
        pure (.Adt none elems)
      | "Ref", some v =>
        let a ← asArr v
        if h2 : a.size = 2 then
          let gp ← parseGlobalPlace a[0]
          let um ← asOpt parseUnsizingMetadata a[1]
          match gp, um with
          | some (gid, g), none => pure (.RefGlobal gid g)
          | _, _ =>
            let st ← get
            if !st.parsedTypeDecls.isEmpty then
              match serializeConstBytes? st.ptrSize st.isLittleEndian st.triple st.parsedTypeDecls st.tys st.constJsons j with
              | some (bs, rels) => pure (.RawMemory bs rels)
              | none => pure (.Opaque "Ref")
            else
              pure (.Opaque "Ref")
        else
          pure (.Opaque "Ref")
      | "Ptr", some v =>
        let a ← asArr v
        if h2 : a.size = 3 then
          let gp ← parseGlobalPlace a[1]
          let um ← asOpt parseUnsizingMetadata a[2]
          match gp, um with
          | some (gid, g), none => pure (.RefGlobal gid g)
          | _, _ =>
            let st ← get
            if !st.parsedTypeDecls.isEmpty then
              match serializeConstBytes? st.ptrSize st.isLittleEndian st.triple st.parsedTypeDecls st.tys st.constJsons j with
              | some (bs, rels) => pure (.RawMemory bs rels)
              | none => pure (.Opaque "Ptr")
            else
              pure (.Opaque "Ptr")
        else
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
          let ck ← parseCastKind a[1]
          match ck, inner.kind with
          | .Other "FnDefToFnPtr", .FnDef fp => pure (.FnPtr fp)
          | _, _ => pure (.Cast inner)
        else
          pure (.Opaque "Cast")
      | "PtrNoProvenance", some v => pure (.PtrNoProvenance (← asInt v))
      | "ExternSymbol", some v => pure (.Opaque s!"ExternSymbol({v.compress})")
      | "TypeId", some v =>
        pure (.TypeId (← parseTy v))
      | "RawMemory", some v =>
        match ← parseRawMemory v with
        | some (bs, rels) => pure (.RawMemory bs rels)
        | none => pure (.Opaque "RawMemory: unsupported provenance")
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
    let ty ← parseTy tyJ
    return { kind, ty }

  private partial def parseConstExpr (j : Json) : ParseM ConstExpr :=
    parseDedupShifted (·.consts) (fun st m => { st with consts := m })
      (·.constsShifted) (fun st m => { st with constsShifted := m })
      (·.constJsons) (fun st m => { st with constJsons := m })
      (·.constsMaxDepth) (fun st m => { st with constsMaxDepth := m })
      (·.constsMaxRegDepth) (fun st m => { st with constsMaxRegDepth := m })
      "ConstantExpr" parseConstExprRaw j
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
  private partial def parseSizeExprRaw (j : Json) : ParseM ParsedSizeExpr := do
    let (tag, payload) ← parseTaggedVariant j
    match tag, payload with
    | "Constant", some v =>
      let c ← parseConstExpr v
      match c.kind with
      | .Integer iv =>
        if iv.value ≥ 0 then
          return .constNat iv.value.toNat
        else
          return .other "Constant(NegativeInteger)"
      | .AlignOf _ => return .alignOf
      | _ => return .other "Constant(NonConst)"
    | "FromMetadata", _ => return .other "FromMetadata"
    | "Max", some v =>
      let arr ← asArr v
      let mut allConst := !arr.isEmpty
      let mut onlyConstOrAlignOf := !arr.isEmpty
      let mut hasConst := false
      let mut maxVal := 0
      let mut firstOther := "Max(Empty)"
      for x in arr do
        match ← parseSizeExpr x with
        | .constNat n =>
          hasConst := true
          maxVal := max maxVal n
        | .alignOf =>
          allConst := false
        | .maxWithAlignOf n =>
          allConst := false
          hasConst := true
          maxVal := max maxVal n
        | .other desc =>
          allConst := false
          if onlyConstOrAlignOf then
            onlyConstOrAlignOf := false
            firstOther := desc
      if allConst then
        return .constNat maxVal
      else if onlyConstOrAlignOf then
        if hasConst then return .maxWithAlignOf maxVal
        else return .alignOf
      else
        return .other s!"Max({firstOther})"
    | "Min", some v =>
      for x in (← asArr v) do
        let _ ← parseSizeExpr x
      return .other "Min"
    | "Plus", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let _ ← parseSizeExpr arr[0]
        let _ ← parseSizeExpr arr[1]
        return .other "Plus"
      else
        throw "malformed SizeExpr::Plus"
    | "Scale", some v =>
      let arr ← asArr v
      if h : arr.size = 2 then
        let _ ← parseSizeExpr arr[0]
        let _ ← parseConstExpr arr[1]
        return .other "Scale"
      else
        throw "malformed SizeExpr::Scale"
    | "AtLeast", some v =>
      let _ ← parseSizeExpr v
      return .other "AtLeast"
    | "AlignTo", some v =>
      let _ ← parseSizeExpr (← getField v "base")
      let _ ← parseSizeExpr (← getField v "target_align")
      return .other "AlignTo"
    | "IfInhabited", some v =>
      let _ ← parseTy (← getField v "ty")
      let _ ← parseSizeExpr (← getField v "then_size")
      let _ ← parseSizeExpr (← getField v "else_size")
      return .other "IfInhabited"
    | _, _ => throw s!"unknown SizeExprKind `{tag}`"

  private partial def parseSizeExpr (j : Json) : ParseM ParsedSizeExpr :=
    parseDedup (·.sizeExprs) (fun st m => { st with sizeExprs := m }) "SizeExpr" parseSizeExprRaw j
end

private def parseSizeField (j : Json) (strictGlobalAlign : Bool := false) : ParseM (Option Nat) := do
  -- Rust field order: chosen, guarantee
  let chosen ← asOpt parseSizeExpr (← getField j "chosen")
  let _ ← asOpt parseSizeExpr (← getField j "guarantee")
  match chosen with
  | none => return none
  | some (.constNat n) => return some n
  | some .alignOf => return none
  | some (.maxWithAlignOf n) =>
    return if strictGlobalAlign then some n else none
  | some (.other desc) =>
    if strictGlobalAlign then
      throw s!"unsupported GlobalDecl.align SizeExpr `{desc}`"
    else
      return none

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

private def parseLayout (j : Json) : ParseM RawLayout := do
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
  let repr ← parseReprOptions (← getField j "repr")
  return { size, align, discriminator, inhabited, variantLayouts, unionChunks, repr }

private def parseTargetLayouts (j : Json) : ParseM (List (String × RawLayout)) := do
  (← asArr j).toList.mapM fun entry => do
    let k ← asStr (← getField entry "key")
    let v ← parseLayout (← getField entry "value")
    return (k, v)

/-! ## Item Names & Metadata -/

private def canonAtom (s : String) : String :=
  s!"[{s.length}:{s}]"

private def canonList (tag : String) (items : List String) : String :=
  canonAtom (canonAtom tag ++ String.join items)

private def internCanon (s : String) : ParseM Nat := do
  let st ← get
  match st.canonIntern[s]? with
  | some id => return id
  | none =>
    let id := st.canonIntern.size
    modify fun st =>
      let m := st.canonIntern
      let st' := { st with canonIntern := {} }
      { st' with canonIntern := m.insert s id }
    return id

private def canonDedupJson
    (getJsons : ParseState → Std.HashMap Nat Json)
    (getCache : ParseState → Std.HashMap Nat Nat)
    (setCache : ParseState → Std.HashMap Nat Nat → ParseState)
    (prefixTag : String)
    (canonRaw : Nat → Json → ParseM String)
    (fuel : Nat) (j : Json) : ParseM String := do
  match fuel with
  | 0 => throw s!"fuel exhausted while canonicalizing {prefixTag} JSON"
  | fuel' + 1 =>
    if let some inner := getField? j "Untagged" then
      let s ← canonRaw fuel' inner
      let cid ← internCanon (prefixTag ++ ":" ++ s)
      return canonList prefixTag [canonAtom (toString cid)]
    else if let some pair := getField? j "Value" then
      let arr ← asArr pair
      if h : arr.size = 2 then
        let id ← asNat arr[0]
        if let some cid := (getCache (← get))[id]? then
          return canonList prefixTag [canonAtom (toString cid)]
        let s ← canonRaw fuel' arr[1]
        let cid ← internCanon (prefixTag ++ ":" ++ s)
        modify fun st =>
          let m := getCache st
          let st' := setCache st {}
          setCache st' (m.insert id cid)
        return canonList prefixTag [canonAtom (toString cid)]
      else
        throw s!"malformed SerDedup::Value while canonicalizing {prefixTag}"
    else if let some idJson := getField? j "Deduplicated" then
      let id ← asNat idJson
      if let some cid := (getCache (← get))[id]? then
        return canonList prefixTag [canonAtom (toString cid)]
      match (getJsons (← get))[id]? with
      | some raw =>
        let s ← canonRaw fuel' raw
        let cid ← internCanon (prefixTag ++ ":" ++ s)
        modify fun st =>
          let m := getCache st
          let st' := setCache st {}
          setCache st' (m.insert id cid)
        return canonList prefixTag [canonAtom (toString cid)]
      | none => throw s!"missing deduplicated {prefixTag} #{id} while canonicalizing ImplElem::Ty"
    else
      let s ← canonRaw fuel' j
      let cid ← internCanon (prefixTag ++ ":" ++ s)
      return canonList prefixTag [canonAtom (toString cid)]

private def canonOptJson (p : Nat → Json → ParseM String) (fuel : Nat) (j : Json) : ParseM String :=
  if j.isNull then return canonList "Null" [] else p fuel j

private def canonObjWith
    (canonFallback : Nat → Json → ParseM String)
    (fuel : Nat) (j : Json)
    (override : Nat → String → Json → ParseM (Option String)) : ParseM String := do
  match fuel with
  | 0 => throw "fuel exhausted while canonicalizing ImplElem::Ty object"
  | fuel' + 1 =>
    match j with
    | .obj m =>
      let mut items : List String := []
      for (k, v) in m.toList do
        if k == "span" then continue
        let vs ← match ← override fuel' k v with
          | some s => pure s
          | none => canonFallback fuel' v
        items := items ++ [canonList "KV" [canonAtom k, vs]]
      return canonList "Obj" items
    | _ => canonFallback fuel' j

mutual
  private partial def canonPlainJson (fuel : Nat) (j : Json) : ParseM String := do
    match fuel with
    | 0 => throw "fuel exhausted while canonicalizing ImplElem::Ty"
    | fuel' + 1 =>
      match j with
      | .null => return canonList "Null" []
      | .bool b => return canonList "Bool" [canonAtom (if b then "1" else "0")]
      | .num n => return canonList "Num" [canonAtom (Json.num n).compress]
      | .str s => return canonList "Str" [canonAtom s]
      | .arr xs =>
        let items ← xs.toList.mapM (canonPlainJson fuel')
        return canonList "Arr" items
      | .obj m =>
        if m.contains "Deduplicated" then
          throw s!"unexpected Deduplicated wrapper in plain ImplElem::Ty JSON: {j.compress.take 120}"
        let mut items : List String := []
        for (k, v) in m.toList do
          if k == "span" then continue
          items := items ++ [canonList "KV" [canonAtom k, ← canonPlainJson fuel' v]]
        return canonList "Obj" items

  private partial def canonRegionJson (fuel : Nat) (j : Json) : ParseM String := do
    match fuel with
    | 0 => throw "fuel exhausted while canonicalizing Region"
    | fuel' + 1 =>
      let (tag, payload) ← parseTaggedVariant j
      match tag, payload with
      | "Lub", some v => return canonList "RegLub" [← canonTyJson fuel' v]
      | "Llo", some v => return canonList "RegLlo" [← canonTyJson fuel' v]
      | "Intersection", some v =>
        let pair ← asArr v
        if h : pair.size = 2 then
          return canonList "RegInter" [← canonRegionJson fuel' pair[0], ← canonRegionJson fuel' pair[1]]
        else
          throw "malformed Region::Intersection while canonicalizing ImplElem::Ty"
      | _, _ => canonPlainJson fuel' j

  private partial def canonRegionArgsJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      if k == "regions" then
        let items ← (← asArr v).toList.mapM (canonRegionJson f)
        return some (canonList "Arr" items)
      else return none

  private partial def canonOutlivesPredJson (fuel : Nat) (j : Json) : ParseM String := do
    match fuel with
    | 0 => throw "fuel exhausted while canonicalizing OutlivesPred"
    | fuel' + 1 =>
      let pair ← asArr j
      if h : pair.size = 2 then
        return canonList "Arr" [← canonRegionJson fuel' pair[0], ← canonRegionJson fuel' pair[1]]
      else
        canonPlainJson fuel' j

  private partial def canonOutlivesBinderJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "outlives" =>
        let items ← (← asArr v).toList.mapM (canonOutlivesBinderJson f)
        return some (canonList "Arr" items)
      | "skip_binder" => return some (← canonOutlivesPredJson f v)
      | _ => return none

  private partial def canonGenericArgsJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "regions" =>
        let items ← (← asArr v).toList.mapM (canonRegionJson f)
        return some (canonList "Arr" items)
      | "types" =>
        let items ← (← asArr v).toList.mapM (canonTyJson f)
        return some (canonList "Arr" items)
      | "const_generics" =>
        let items ← (← asArr v).toList.mapM (canonConstJson f)
        return some (canonList "Arr" items)
      | "trait_refs" =>
        let items ← (← asArr v).toList.mapM (canonPolyTraitRefJson f)
        return some (canonList "Arr" items)
      | _ => return none

  private partial def canonDeclRefJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      if k == "generics" then return some (← canonGenericArgsJson f v)
      else return none

  private partial def canonPolyDeclRefJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "outlives" =>
        let items ← (← asArr v).toList.mapM (canonOutlivesBinderJson f)
        return some (canonList "Arr" items)
      | "skip_binder" => return some (← canonDeclRefJson f v)
      | _ => return none

  private partial def canonPolyTraitRefJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "outlives" =>
        let items ← (← asArr v).toList.mapM (canonOutlivesBinderJson f)
        return some (canonList "Arr" items)
      | "skip_binder" => return some (← canonTraitRefJson f v)
      | _ => return none

  private partial def canonTraitTypeConstraintJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "outlives" =>
        let items ← (← asArr v).toList.mapM (canonOutlivesBinderJson f)
        return some (canonList "Arr" items)
      | "skip_binder" =>
        let sb ← canonObjWith canonPlainJson f v fun f2 ck cv => do
          match ck with
          | "trait_ref" => return some (← canonTraitRefJson f2 cv)
          | "generics" => return some (← canonGenericArgsJson f2 cv)
          | "ty" => return some (← canonTyJson f2 cv)
          | _ => return none
        return some sb
      | _ => return none

  private partial def canonGenericParamsJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "const_generics" =>
        let items ← (← asArr v).toList.mapM fun cg =>
          canonObjWith canonPlainJson f cg fun f2 ck cv => do
            if ck == "ty" then return some (← canonTyJson f2 cv) else return none
        return some (canonList "Arr" items)
      | "trait_clauses" =>
        let items ← (← asArr v).toList.mapM fun tc =>
          canonObjWith canonPlainJson f tc fun f2 ck cv => do
            if ck == "trait_" then return some (← canonPolyDeclRefJson f2 cv) else return none
        return some (canonList "Arr" items)
      | "outlives" =>
        let items ← (← asArr v).toList.mapM (canonOutlivesBinderJson f)
        return some (canonList "Arr" items)
      | "trait_type_constraints" =>
        let items ← (← asArr v).toList.mapM (canonTraitTypeConstraintJson f)
        return some (canonList "Arr" items)
      | _ => return none

  private partial def canonBinderTyJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "params" => return some (← canonGenericParamsJson f v)
      | "skip_binder" => return some (← canonTyJson f v)
      | _ => return none

  private partial def canonFunSigJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "inputs" =>
        let items ← (← asArr v).toList.mapM (canonTyJson f)
        return some (canonList "Arr" items)
      | "output" => return some (← canonTyJson f v)
      | _ => return none

  private partial def canonPolyFunSigJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "outlives" =>
        let items ← (← asArr v).toList.mapM (canonOutlivesBinderJson f)
        return some (canonList "Arr" items)
      | "skip_binder" => return some (← canonFunSigJson f v)
      | _ => return none

  private partial def canonFnIdJson (fuel : Nat) (j : Json) : ParseM String := do
    match fuel with
    | 0 => throw "fuel exhausted while canonicalizing FnId"
    | fuel' + 1 =>
      let (tag, payload) ← parseTaggedVariant j
      match tag, payload with
      | "Trait", some v =>
        let arr ← asArr v
        if h : arr.size = 2 then
          return canonList "FnIdTrait" [← canonTraitRefJson fuel' arr[0], ← canonPlainJson fuel' arr[1]]
        else
          throw "malformed FnId::Trait while canonicalizing ImplElem::Ty"
      | _, _ => canonPlainJson fuel' j

  private partial def canonFnPtrJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "kind" => return some (← canonFnIdJson f v)
      | "generics" => return some (← canonGenericArgsJson f v)
      | _ => return none

  private partial def canonPolyFnPtrJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "outlives" =>
        let items ← (← asArr v).toList.mapM (canonOutlivesBinderJson f)
        return some (canonList "Arr" items)
      | "skip_binder" => return some (← canonFnPtrJson f v)
      | _ => return none

  private partial def canonTypePatternJson (fuel : Nat) (j : Json) : ParseM String := do
    match fuel with
    | 0 => throw "fuel exhausted while canonicalizing TypePattern"
    | fuel' + 1 =>
      let (tag, payload) ← parseTaggedVariant j
      match tag, payload with
      | "Range", some v =>
        let arr ← asArr v
        if h : arr.size = 2 then
          return canonList "PatRange" [
            ← canonOptJson canonConstJson fuel' arr[0],
            ← canonOptJson canonConstJson fuel' arr[1]
          ]
        else
          throw "malformed TypePattern::Range while canonicalizing ImplElem::Ty"
      | "OrPattern", some v =>
        let items ← (← asArr v).toList.mapM (canonTypePatternJson fuel')
        return canonList "PatOr" items
      | _, _ => canonPlainJson fuel' j

  private partial def canonTyRawJson (fuel : Nat) (j : Json) : ParseM String := do
    match fuel with
    | 0 => throw "fuel exhausted while canonicalizing Ty"
    | fuel' + 1 =>
      let (tag, payload) ← parseTaggedVariant j
      match tag, payload with
      | "Array", some v =>
        let arr ← asArr v
        if h : arr.size = 3 then
          return canonList "TyArray" [
            ← canonTyJson fuel' arr[0],
            ← canonConstJson fuel' arr[1],
            ← canonOptJson canonTraitRefJson fuel' arr[2]
          ]
        else throw "malformed TyKind::Array while canonicalizing ImplElem::Ty"
      | "Slice", some v =>
        let arr ← asArr v
        if h : arr.size = 2 then
          return canonList "TySlice" [
            ← canonTyJson fuel' arr[0],
            ← canonOptJson canonTraitRefJson fuel' arr[1]
          ]
        else throw "malformed TyKind::Slice while canonicalizing ImplElem::Ty"
      | "Adt", some v =>
        return canonList "TyAdt" [← canonDeclRefJson fuel' v]
      | "Ref", some v =>
        let arr ← asArr v
        if h : arr.size = 3 then
          return canonList "TyRef" [
            ← canonRegionJson fuel' arr[0],
            ← canonTyJson fuel' arr[1],
            ← canonPlainJson fuel' arr[2]
          ]
        else throw "malformed TyKind::Ref while canonicalizing ImplElem::Ty"
      | "RawPtr", some v =>
        let arr ← asArr v
        if h : arr.size = 2 then
          return canonList "TyRawPtr" [← canonTyJson fuel' arr[0], ← canonPlainJson fuel' arr[1]]
        else throw "malformed TyKind::RawPtr while canonicalizing ImplElem::Ty"
      | "FnDef", some v =>
        return canonList "TyFnDef" [← canonPolyFnPtrJson fuel' v]
      | "FnPtr", some v =>
        return canonList "TyFnPtr" [← canonPolyFunSigJson fuel' v]
      | "DynTrait", some v =>
        let dp ← canonObjWith canonPlainJson fuel' v fun f k fv => do
          if k == "binder" then return some (← canonBinderTyJson f fv) else return none
        return canonList "TyDynTrait" [dp]
      | "Pattern", some v =>
        let arr ← asArr v
        if h : arr.size = 2 then
          return canonList "TyPattern" [← canonTyJson fuel' arr[0], ← canonTypePatternJson fuel' arr[1]]
        else throw "malformed TyKind::Pattern while canonicalizing ImplElem::Ty"
      | "TraitType", some v =>
        let arr ← asArr v
        if h : arr.size = 3 then
          return canonList "TyTraitType" [
            ← canonTraitRefJson fuel' arr[0],
            ← canonPlainJson fuel' arr[1],
            ← canonGenericArgsJson fuel' arr[2]
          ]
        else throw "malformed TyKind::TraitType while canonicalizing ImplElem::Ty"
      | "PtrMetadata", some v =>
        return canonList "TyPtrMetadata" [← canonTyJson fuel' v]
      | _, _ => canonPlainJson fuel' j

  private partial def canonTyJson (fuel : Nat) (j : Json) : ParseM String :=
    canonDedupJson (·.tyJsons) (·.canonTyIds) (fun st m => { st with canonTyIds := m })
      "Ty" canonTyRawJson fuel j

  private partial def canonTraitAssocTyImplJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "value" => return some (← canonTyJson f v)
      | "implied_trait_refs" =>
        let items ← (← asArr v).toList.mapM (canonPolyTraitRefJson f)
        return some (canonList "Arr" items)
      | _ => return none

  private partial def canonTraitRefKindJson (fuel : Nat) (j : Json) : ParseM String := do
    match fuel with
    | 0 => throw "fuel exhausted while canonicalizing TraitRefKind"
    | fuel' + 1 =>
      let (tag, payload) ← parseTaggedVariant j
      match tag, payload with
      | "TraitImpl", some v =>
        return canonList "TRImpl" [← canonDeclRefJson fuel' v]
      | "Clause", some v =>
        let arr ← asArr v
        if h : 0 < arr.size then
          let db ← canonPlainJson fuel' arr[0]
          let ra ← if h2 : 1 < arr.size then canonRegionArgsJson fuel' arr[1] else pure ""
          return canonList "TRClause" [db, ra]
        else throw "malformed TraitRefKind::Clause while canonicalizing ImplElem::Ty"
      | "ParentClause", some v =>
        let arr ← asArr v
        if h : arr.size ≥ 2 then
          let base ← canonTraitRefJson fuel' arr[0]
          let cid ← canonPlainJson fuel' arr[1]
          let ra ← if h2 : arr.size ≥ 3 then canonRegionArgsJson fuel' arr[2] else pure ""
          return canonList "TRParentClause" [base, cid, ra]
        else throw "malformed TraitRefKind::ParentClause while canonicalizing ImplElem::Ty"
      | "ItemClause", some v =>
        let ic ← canonObjWith canonPlainJson fuel' v fun f k fv => do
          match k with
          | "trait_ref" => return some (← canonTraitRefJson f fv)
          | "generics" => return some (← canonGenericArgsJson f fv)
          | "clause_args" => return some (← canonRegionArgsJson f fv)
          | _ => return none
        return canonList "TRItemClause" [ic]
      | "BuiltinOrAuto", some v =>
        let ba ← canonObjWith canonPlainJson fuel' v fun f k fv => do
          match k with
          | "parent_trait_refs" =>
            let items ← (← asArr fv).toList.mapM (canonPolyTraitRefJson f)
            return some (canonList "Arr" items)
          | "types" =>
            let items ← (← asArr fv).toList.mapM (canonOptJson (fun f2 tb => do
              if (getField? tb "params").isSome then
                canonObjWith canonPlainJson f2 tb fun f3 ck cv => do
                  match ck with
                  | "params" => return some (← canonGenericParamsJson f3 cv)
                  | "skip_binder" => return some (← canonTraitAssocTyImplJson f3 cv)
                  | _ => return none
              else
                canonTraitAssocTyImplJson f2 tb) f)
            return some (canonList "Arr" items)
          | "vtable" => return some (← canonOptJson canonDeclRefJson f fv)
          | _ => return none
        return canonList "TRBuiltinOrAuto" [ba]
      | _, _ => canonPlainJson fuel' j

  private partial def canonTraitRefRawJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "kind" => return some (← canonTraitRefKindJson f v)
      | "trait_decl_ref" => return some (← canonDeclRefJson f v)
      | _ => return none

  private partial def canonTraitRefJson (fuel : Nat) (j : Json) : ParseM String :=
    canonDedupJson (·.traitRefJsons) (·.canonTraitRefIds)
      (fun st m => { st with canonTraitRefIds := m })
      "TraitRef" canonTraitRefRawJson fuel j

  private partial def canonUnsizingMetadataJson (fuel : Nat) (j : Json) : ParseM String := do
    match fuel with
    | 0 => throw "fuel exhausted while canonicalizing UnsizingMetadata"
    | fuel' + 1 =>
      let (tag, payload) ← parseTaggedVariant j
      match tag, payload with
      | "Length", some v => return canonList "UMLength" [← canonConstJson fuel' v]
      | "VTable", some v =>
        let arr ← asArr v
        if h : arr.size = 2 then
          return canonList "UMVTable" [← canonPolyTraitRefJson fuel' arr[0], ← canonConstJson fuel' arr[1]]
        else throw "malformed UnsizingMetadata::VTable while canonicalizing ImplElem::Ty"
      | "UnsizeClause", some v => return canonList "UMUnsize" [← canonTraitRefJson fuel' v]
      | "CoerceUnsizedClause", some v => return canonList "UMCoerce" [← canonTraitRefJson fuel' v]
      | _, _ => canonPlainJson fuel' j

  private partial def canonCastKindJson (fuel : Nat) (j : Json) : ParseM String := do
    match fuel with
    | 0 => throw "fuel exhausted while canonicalizing CastKind"
    | fuel' + 1 =>
      let (tag, payload) ← parseTaggedVariant j
      match tag, payload with
      | "RawPtr", some v | "FnPtr", some v | "PtrWithExposedProvenance", some v
      | "Subtype", some v | "Transmute", some v | "BoxDerefTransmute", some v =>
        return canonList ("Cast" ++ tag) [← canonTyJson fuel' v]
      | "Unsize", some v =>
        let arr ← asArr v
        if h : arr.size ≥ 1 then
          let t ← canonTyJson fuel' arr[0]
          let um ← if h2 : arr.size ≥ 2 then canonUnsizingMetadataJson fuel' arr[1] else pure ""
          let p ← if h3 : arr.size ≥ 3 then canonPlainJson fuel' arr[2] else pure ""
          return canonList "CastUnsize" [t, um, p]
        else throw "malformed CastKind::Unsize while canonicalizing ImplElem::Ty"
      | "Concretize", some v =>
        if let .ok arr := v.getArr? then
          if h : 0 < arr.size then
            let t ← canonTyJson fuel' arr[0]
            let p ← if h2 : arr.size ≥ 2 then canonPlainJson fuel' arr[1] else pure ""
            return canonList "CastConcretize" [t, p]
          else throw "malformed CastKind::Concretize while canonicalizing ImplElem::Ty"
        else
          return canonList "CastConcretize" [← canonTyJson fuel' v]
      | _, some v =>
        if isDedupWrapper v then return canonList ("Cast" ++ tag) [← canonTyJson fuel' v]
        else canonPlainJson fuel' j
      | _, none => canonPlainJson fuel' j

  private partial def canonGlobalProvenanceJson (fuel : Nat) (j : Json) : ParseM String := do
    match fuel with
    | 0 => throw "fuel exhausted while canonicalizing GlobalProvenance"
    | fuel' + 1 =>
      let (tag, payload) ← parseTaggedVariant j
      match tag, payload with
      | "Global", some v => return canonList "GPGlobal" [← canonDeclRefJson fuel' v]
      | "Function", some v =>
        if let .ok arr := v.getArr? then
          if h : arr.size = 2 then
            return canonList "GPFn" [← canonFnPtrJson fuel' arr[0], ← canonTyJson fuel' arr[1]]
          else throw "malformed GlobalProvenance::Function while canonicalizing ImplElem::Ty"
        else
          return canonList "GPFn" [← canonFnPtrJson fuel' v]
      | "TypeId", some v => return canonList "GPTypeId" [← canonTyJson fuel' v]
      | _, _ => canonPlainJson fuel' j

  private partial def canonGlobalPlaceJson (fuel : Nat) (j : Json) : ParseM String :=
    canonObjWith canonPlainJson fuel j fun f k v => do
      match k with
      | "ty" => return some (← canonTyJson f v)
      | "kind" =>
        let (tag, payload) ← parseTaggedVariant v
        match tag, payload with
        | "Global", some pv => return some (canonList "GPKGlobal" [← canonGlobalProvenanceJson f pv])
        | "Value", some cv => return some (canonList "GPKValue" [← canonConstJson f cv])
        | "Projection", some pv =>
          let arr ← asArr pv
          if h : arr.size = 2 then
            let base ← canonGlobalPlaceJson f arr[0]
            let (ptag, ppay) ← parseTaggedVariant arr[1]
            let elem ← match ptag, ppay with
              | "Offset", some ov =>
                let o ← canonObjWith canonPlainJson f ov fun f2 ok ov2 => do
                  match ok with
                  | "ty" => return some (← canonOptJson canonTyJson f2 ov2)
                  | "pointee_is_sized" => return some (← canonOptJson canonTraitRefJson f2 ov2)
                  | _ => return none
                pure (canonList "GPOffset" [o])
              | _, _ => canonPlainJson f arr[1]
            return some (canonList "GPKProj" [base, elem])
          else throw "malformed GlobalPlace::Projection while canonicalizing ImplElem::Ty"
        | _, _ => return some (← canonPlainJson f v)
      | _ => return none

  private partial def canonConstRawJson (fuel : Nat) (j : Json) : ParseM String := do
    match fuel with
    | 0 => throw "fuel exhausted while canonicalizing ConstantExpr"
    | fuel' + 1 =>
      let (kindJ, tyJ) ← match j with
        | .arr arr =>
          if h : arr.size = 2 then pure (arr[0], arr[1])
          else throw "malformed array ConstantExpr while canonicalizing ImplElem::Ty"
        | .obj _ => pure (← getField j "kind", ← getField j "ty")
        | _ => throw "malformed ConstantExpr while canonicalizing ImplElem::Ty"
      let (tag, payload) ← parseTaggedVariant kindJ
      let kindCanon ← match tag, payload with
        | "Adt", some v =>
          let a ← asArr v
          if h2 : a.size = 2 then
            let vid ← canonPlainJson fuel' a[0]
            let fs ← (← asArr a[1]).toList.mapM (canonConstJson fuel')
            pure (canonList "CEAdt" [vid, canonList "Arr" fs])
          else canonPlainJson fuel' kindJ
        | "Array", some v =>
          let es ← (← asArr v).toList.mapM (canonConstJson fuel')
          pure (canonList "CEArray" es)
        | "Ref", some v =>
          let a ← asArr v
          if h2 : a.size = 2 then
            pure (canonList "CERef" [← canonGlobalPlaceJson fuel' a[0], ← canonOptJson canonUnsizingMetadataJson fuel' a[1]])
          else canonPlainJson fuel' kindJ
        | "Ptr", some v =>
          let a ← asArr v
          if h2 : a.size = 3 then
            pure (canonList "CEPtr" [
              ← canonPlainJson fuel' a[0],
              ← canonGlobalPlaceJson fuel' a[1],
              ← canonOptJson canonUnsizingMetadataJson fuel' a[2]
            ])
          else canonPlainJson fuel' kindJ
        | "FnDef", some v => pure (canonList "CEFnDef" [← canonFnPtrJson fuel' v])
        | "FnPtr", some v => pure (canonList "CEFnPtr" [← canonFnPtrJson fuel' v])
        | "Cast", some v =>
          let a ← asArr v
          if h2 : a.size = 2 then
            pure (canonList "CECast" [← canonConstJson fuel' a[0], ← canonCastKindJson fuel' a[1]])
          else canonPlainJson fuel' kindJ
        | "TypeId", some v | "SizeOf", some v | "AlignOf", some v =>
          pure (canonList ("CE" ++ tag) [← canonTyJson fuel' v])
        | "RawMemory", some v =>
          let bs ← (← asArr v).toList.mapM fun bj => do
            let (btag, bpay) ← parseTaggedVariant bj
            match btag, bpay with
            | "Provenance", some frag =>
              let fr ← canonObjWith canonPlainJson fuel' frag fun f fk fv => do
                if fk == "provenance" then return some (← canonGlobalProvenanceJson f fv) else return none
              pure (canonList "RMProv" [fr])
            | _, _ => canonPlainJson fuel' bj
          pure (canonList "CERawMem" bs)
        | "Global", some v => pure (canonList "CEGlobal" [← canonDeclRefJson fuel' v])
        | "Call", some v =>
          let a ← asArr v
          if h2 : a.size = 2 then
            let fp ← canonFnPtrJson fuel' a[0]
            let args ← (← asArr a[1]).toList.mapM (canonConstJson fuel')
            pure (canonList "CECall" [fp, canonList "Arr" args])
          else canonPlainJson fuel' kindJ
        | "TraitConst", some v =>
          let a ← asArr v
          if h2 : a.size ≥ 2 then
            pure (canonList "CETraitConst" [← canonTraitRefJson fuel' a[0], ← canonPlainJson fuel' a[1]])
          else canonPlainJson fuel' kindJ
        | "VTableRef", some v => pure (canonList "CEVTableRef" [← canonPolyTraitRefJson fuel' v])
        | "Discriminant", some v =>
          let a ← asArr v
          if h2 : a.size = 2 then
            pure (canonList "CEDiscr" [← canonDeclRefJson fuel' a[0], ← canonPlainJson fuel' a[1]])
          else canonPlainJson fuel' kindJ
        | "Repeat", some v =>
          let r ← canonObjWith canonPlainJson fuel' v fun f fk fv => do
            match fk with
            | "value" => return some (← canonConstJson f fv)
            | "count" => return some (← canonConstJson f fv)
            | "value_is_sized" => return some (← canonOptJson canonTraitRefJson f fv)
            | _ => return none
          pure (canonList "CERepeat" [r])
        | "OffsetOf", some v =>
          let a ← asArr v
          if h2 : a.size = 3 then
            pure (canonList "CEOffsetOf" [
              ← canonDeclRefJson fuel' a[0],
              ← canonPlainJson fuel' a[1],
              ← canonPlainJson fuel' a[2]
            ])
          else canonPlainJson fuel' kindJ
        | _, _ => canonPlainJson fuel' kindJ
      let tyCanon ← canonTyJson fuel' tyJ
      return canonList "ConstExpr" [kindCanon, tyCanon]

  private partial def canonConstJson (fuel : Nat) (j : Json) : ParseM String :=
    canonDedupJson (·.constJsons) (·.canonConstIds)
      (fun st m => { st with canonConstIds := m })
      "Const" canonConstRawJson fuel j
end

private inductive PathElemKind where
  | ident (name : String)
  | implTy
  | implTrait
  | closureOrCoro
  | closureAsFn
  | instantiation
  | other
  deriving BEq, Inhabited

private structure ParsedPathElem where
  kind : PathElemKind
  pretty? : Option String
  canon? : Option String
  deriving Inhabited

private structure ParsedName where
  full : String
  short : String
  canonical : String
  isPromoted : Bool
  isBuiltinTuple : Bool
  isClosureOrCoroutine : Bool
  instantiatedGenerics? : Option GenericArgs := none

private def isClosureOrCoroMethodName : String → Bool
  | "call" | "call_mut" | "call_once"
  | "async_call" | "async_call_mut" | "async_call_once"
  | "poll" | "next" | "poll_next" | "resume" => true
  | _ => false

private partial def parseName (j : Json) (needCanon : Bool := true) : ParseM ParsedName := do
  let elems ← asArr j
  let mut entries : Array ParsedPathElem := #[]
  let mut isPromoted := false
  let mut isBuiltinTuple := false
  let mut lastInstantiated? : Option GenericArgs := none
  for pe in elems do
    let (tag, payload) ← parseTaggedVariant pe
    match tag, payload with
    | "Ident", some v =>
      lastInstantiated? := none
      let arr ← asArr v
      if h : 0 < arr.size then
        let s ← asStr arr[0]
        let disamb ← if h1 : 1 < arr.size then asNat arr[1] else pure 0
        let canon := canonList "Ident" [canonAtom s, canonAtom (toString disamb)]
        entries := entries.push { kind := .ident s, pretty? := some s, canon? := some canon }
    | "Impl", some v =>
      lastInstantiated? := none
      let (itag, ipay) ← parseTaggedVariant v
      match itag, ipay with
      | "Ty", some binder =>
        -- Rust Binder<Ty> field order: params, skip_binder, kind
        let _ ← parseGenericParams (← getField binder "params")
        let _ ← parseTy (← getField binder "skip_binder")
        let canon ←
          if needCanon then
            pure (canonList "ImplTy" [← canonBinderTyJson 256 binder])
          else
            pure ""
        entries := entries.push { kind := .implTy, pretty? := some "<impl>", canon? := some canon }
      | "Trait", some tv =>
        let (seg, canon) ← match tv.getNat? with
          | .ok tid =>
            pure (s!"<trait_impl#{tid}>", canonList "ImplTrait" [canonAtom (toString tid)])
          | .error _ =>
            -- Charon 0.1.336+: {"impl_id": TraitImplId, "impl_trait": HashConsed<Binder<TraitDeclRef>>, "is_negative": bool}
            let implId ← asNat (← getField tv "impl_id")
            let _ ← parseDedup (·.traitImplHeaders) (fun st m => { st with traitImplHeaders := m })
              "TraitImplHeader"
              (fun hb => do
                -- Rust Binder<TraitDeclRef> field order: params, skip_binder, kind
                let _ ← parseGenericParams (← getField hb "params")
                let _ ← parseTraitDeclRef (← getField hb "skip_binder"))
              (← getField tv "impl_trait")
            let isNeg ← asBool (← getField tv "is_negative")
            let c := canonList "ImplTrait" [canonAtom (toString implId), canonAtom (if isNeg then "neg" else "pos")]
            pure (s!"<trait_impl#{implId}>", c)
        entries := entries.push { kind := .implTrait, pretty? := some seg, canon? := some canon }
      | _, _ =>
        let c := canonList "ImplOther" [canonAtom itag, canonAtom (ipay.map Json.compress |>.getD "")]
        entries := entries.push { kind := .other, pretty? := some "<impl>", canon? := some c }
    | "Builtin", some v =>
      lastInstantiated? := none
      let arr ← asArr v
      if h : 0 < arr.size then
        let disamb ← if h1 : 1 < arr.size then asNat arr[1] else pure 0
        let canon := canonList "Builtin" [canonAtom arr[0].compress, canonAtom (toString disamb)]
        match arr[0] with
        | .str s =>
          if s == "PromotedConst" then isPromoted := true
          let kind : PathElemKind :=
            if s == "Closure" then .closureOrCoro
            else if s == "ClosureAsFn" then .closureAsFn
            else .other
          entries := entries.push { kind, pretty? := some s, canon? := some canon }
        | .obj m =>
          match m.toList with
          | [("Tuple", n)] =>
            if entries.all (·.pretty?.isNone) && n.getNat?.isOk then isBuiltinTuple := true
            entries := entries.push { kind := .other, pretty? := some s!"Tuple{n.compress}", canon? := some canon }
          | [(k, _)] =>
            let kind : PathElemKind := if k == "Coroutine" then .closureOrCoro else .other
            entries := entries.push { kind, pretty? := some k, canon? := some canon }
          | _ =>
            entries := entries.push { kind := .other, pretty? := some arr[0].compress, canon? := some canon }
        | _ =>
          entries := entries.push { kind := .other, pretty? := some arr[0].compress, canon? := some canon }
    | "Instantiated", some binder =>
      -- Rust: Instantiated(Box<Binder<GenericArgs>>)
      isBuiltinTuple := false
      let params ← parseGenericParams (← getField binder "params")
      let ga ← parseGenericArgs (← getField binder "skip_binder")
      lastInstantiated? :=
        if params.numTypes == 0 && params.numConsts == 0 && params.numTraitClauses == 0 then
          some ga
        else none
      entries := entries.push { kind := .instantiation, pretty? := none, canon? := none }
    | "Monomorphized", some v =>
      isBuiltinTuple := false
      let ga ← parseGenericArgs v
      lastInstantiated? := some ga
      entries := entries.push { kind := .instantiation, pretty? := none, canon? := none }
    | _, _ =>
      lastInstantiated? := none
      let canon := canonList "Other" [canonAtom tag, canonAtom (payload.map Json.compress |>.getD "")]
      entries := entries.push { kind := .other, pretty? := some tag, canon? := some canon }
  let parts := entries.toList.filterMap (·.pretty?)
  let canonParts := entries.toList.filterMap (·.canon?)
  if parts.length != 1 || elems.size != 1 then isBuiltinTuple := false
  let full := String.intercalate "::" parts
  let short := parts.getLast?.getD full
  let canonical := String.join canonParts
  -- Structurally detect a trailing closure/coroutine run from the end of `entries`
  -- (avoiding sticky flags when nested `fn`, `anon_const`, or `impl Trait` items sit inside an outer closure).
  let mut probe := entries.size
  while probe > 0 do
    match entries[probe - 1]!.kind with
    | .instantiation | .closureAsFn => probe := probe - 1
    | _ => break
  if probe > 0 then
    match entries[probe - 1]!.kind with
    | .ident m =>
      if isClosureOrCoroMethodName m && probe ≥ 2 && entries[probe - 2]!.kind == .implTrait then
        probe := probe - 2
    | .implTrait =>
      probe := probe - 1
    | _ => pure ()
  while probe > 0 do
    match entries[probe - 1]!.kind with
    | .closureAsFn | .instantiation => probe := probe - 1
    | _ => break
  let isClosureOrCoroutine :=
    probe > 0 && entries[probe - 1]!.kind == .closureOrCoro
  return {
    full, short, canonical, isPromoted, isBuiltinTuple, isClosureOrCoroutine,
    instantiatedGenerics? := lastInstantiated?
  }

private def isSysrootLibPath (cname : String) (path : String) : Bool :=
  let p := path.replace "\\" "/"
  p.startsWith s!"/rustc/library/{cname}/src/" ||
  (p.startsWith "/rustc/" && (p.splitOn s!"/library/{cname}/src/").length > 1) ||
  (p.splitOn s!"/rustlib/src/rust/library/{cname}/src/").length > 1

private def extractFilePath? (nameJ : Json) : Option String :=
  match getField? nameJ "Local" with
  | some v => v.getStr?.toOption
  | none =>
    match getField? nameJ "Virtual" with
    | some v => v.getStr?.toOption
    | none => none

private def parseSpanFileIdRaw (j : Json) : ParseM (Option Nat) :=
  match (getField? j "data").bind (fun d => getField? d "file_id") |>.bind optNat with
  | some fid => return some fid
  | none => return (getField? j "file_id").bind optNat

private def parseSpanFileId (j : Json) : ParseM (Option Nat) :=
  parseDedup (·.spanFileIds) (fun st m => { st with spanFileIds := m })
    "Span" parseSpanFileIdRaw j

private def parseItemMetaWithInst (j : Json) : ParseM (ItemMeta × Option GenericArgs) := do
  -- Rust field order: name, span, source_text, attr_info, is_local, started_from, is_extern, opacity, lang_item, diagnostic_item, has_errors
  let parsed ← parseName (← getField j "name")
  let spanFileId? ← match getField? j "span" with
    | some spJ => parseSpanFileId spJ
    | none => pure none
  let attrInfo ← getField j "attr_info"
  let isLocal ← asBool (← getField j "is_local")
  let isExtern ← asBool (← getField j "is_extern")
  let langItem := parseLangItem (← getField j "lang_item")
  let diagnosticItem? := (getField? j "diagnostic_item").bind parseLangItem
  let noWritable := parseAttrNoWritable attrInfo
  let isPublic := (getField? attrInfo "public").bind (·.getBool?.toOption) |>.getD true
  let rustcAlign? := parseAttrRustcAlign attrInfo
  let hasRustcAllocatorAttr := parseAttrRustcAllocator attrInfo
  let targetFeatures := parseAttrTargetFeatures attrInfo
  let st ← get
  let sysrootCrate? : Option String :=
    if isLocal then none
    else spanFileId?.bind fun fid => st.sysrootFiles[fid]?
  return ({
    name := parsed.full
    shortName := parsed.short
    langItem
    isLocal
    isExtern
    noWritable
    isPromotedConst := parsed.isPromoted
    isBuiltinTuple := parsed.isBuiltinTuple
    rustcAlign?
    hasRustcAllocatorAttr
    targetFeatures
    diagnosticItem?
    canonicalName := parsed.canonical
    isClosureOrCoroutine := parsed.isClosureOrCoroutine
    sysrootCrate?
    isPublic
  }, parsed.instantiatedGenerics?)

private def parseItemMeta (j : Json) : ParseM ItemMeta :=
  Prod.fst <$> parseItemMetaWithInst j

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

private def parseCoroutineInfo (j : Json) : ParseM Unit := do
  -- Rust CoroutineInfo field order: kind (stateless), resume, trait_impl
  let _ ← parseFunDeclRef (← getField j "resume")
  let _ ← parseTraitImplRef (← getField j "trait_impl")

private def parseTypeSource (j : Json) : ParseM (List (String × Nat) × Option TraitDeclId × Bool × Bool) := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "Closure", some v =>
    parseClosureInfo (← getField v "info")
    return ([], none, true, false)
  | "Coroutine", some v =>
    parseCoroutineInfo (← getField v "info")
    return ([], none, false, true)
  | "VTable", some v =>
    -- Rust field order: dyn_predicate, field_map, supertrait_map
    let (vtTid, _) ← parseDynPredicate (← getField v "dyn_predicate")
    let mut fields : List (String × Nat) := []
    if let some fmJ := getField? v "field_map" then
      let arr ← asArr fmJ
      for i in [0:arr.size] do
        let key ← parseVTableField arr[i]!
        fields := fields ++ [(key, i)]
    return (fields, vtTid, false, false)
  | _, _ => return ([], none, false, false)

private def parseFunSource (j : Json) : ParseM (Bool × Bool × Option TraitImplId × Option TraitDeclId) := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "InherentImpl", some v =>
    let _ ← parseTy (← getField v "self_ty")
    return (false, false, none, none)
  | "TraitDefault", some v =>
    let tref ← parseTraitDeclRef (← getField v "trait_ref")
    return (false, false, none, some tref.id)
  | "TraitImpl", some v =>
    -- Rust field order: impl_ref, trait_ref, item_id, reuses_default
    let iref ← parseTraitImplRef (← getField v "impl_ref")
    let tref ← parseTraitDeclRef (← getField v "trait_ref")
    return (false, false, some iref.id, some tref.id)
  | "GlobalInitializer", some v =>
    let _ ← parseGlobalDeclRef v
    return (true, false, none, none)
  | "VTableShim", _ =>
    return (false, true, none, none)
  | "TargetDependent", some v =>
    let _ ← parseFunDeclRef (← getField v "dispatcher")
    return (false, false, none, none)
  | _, _ => return (false, false, none, none)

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
    -- Rust field order: self_ty, dyn_ty (Charon >= 0.1.339), trait_ref, impl_ref (Option<TraitImplRef>)
    let selfTy ← parseTy (← getField v "self_ty")
    if let some dtJ := getField? v "dyn_ty" then
      let _ ← parseDynPredicate dtJ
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
      if h : arr.size = 2 then
        let op ← parseOperand arr[0]
        let retagStr ← asStr arr[1]
        let withRetag ← match retagStr with
          | "Yes" => pure true
          | "No" => pure false
          | other => throw s!"unknown WithRetag `{other}`"
        return .Use op withRetag
      else if h1 : arr.size = 1 then
        return .Use (← parseOperand arr[0]) false
      else throw "malformed Rvalue::Use"
    else
      return .Use (← parseOperand v) false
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
    | .Const c => return .Const c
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
    let _ ← parseOutlivesPred ov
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
      let fj ← getField v "on_failure"
      let (ftag, _) ← parseTaggedVariant fj
      let onFailureIsUb ← match ftag with
        | "UndefinedBehavior" => pure true
        | "Panic" | "UnwindTerminate" => pure false
        | other => throw s!"unknown AbortKind `{other}`"
      let onUnwind ← parseBlock (← getField v "on_unwind")
      return .Assert { data with onFailureIsUb } onUnwind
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

private def parseTypeDecl (j : Json) : ParseM TypeDecl := do
  -- Rust field order: def_id, item_meta, generics, src, kind, layout, monomorphic_layouts, ptr_metadata, marker_traits
  let id ← asNat (← getField j "def_id")
  let (itemMeta, instGen?) ← parseItemMetaWithInst (← getField j "item_meta")
  let (generics, traitClauses, _) ← parseGenericParamsWithClauses (← getField j "generics")
  let traitClauseTraitIds := traitClauses.map (·.id)
  let (vtableFields, vtableTraitId, isClosure, isCoroutine) ← parseTypeSource (← getField j "src")
  let (ktag, kpay) ← parseTaggedVariant (← getField j "kind")
  let kind : TypeDeclKind ← match ktag, kpay with
    | "Struct", some v => pure (.Struct (← (← asArr v).toList.mapM parseFieldDecl))
    | "Enum", some v => pure (.Enum (← (← asArr v).toList.mapM parseVariantDecl))
    | "Union", some v => pure (.Union (← (← asArr v).toList.mapM parseFieldDecl))
    | "Opaque", _ => pure .Opaque
    | "Alias", some v => pure (.Alias (← parseTy v))
    | "Error", some v => pure (.Error (v.getStr?.toOption.getD v.compress))
    | _, _ => throw s!"unknown TypeDeclKind `{ktag}`"
  let layouts ← parseTargetLayouts (← getField j "layout")
  let monoLayouts ← (← asArr (← getField j "monomorphic_layouts")).toList.mapM fun entry => do
    let key ← parseGenericArgs (← getField entry "key")
    let val ← parseTargetLayouts (← getField entry "value")
    return (key, val)
  let ptrMetadata ← parsePtrMetadata (← getField j "ptr_metadata")
  let markerTraits ← asOpt parseMarkerTraits (← getField j "marker_traits")
  let instantiatedGenerics? :=
    if generics.numTypes == 0 && generics.numConsts == 0 then instGen? else none
  return {
    id, itemMeta, generics, kind, layouts, monoLayouts, ptrMetadata, vtableTraitId,
    markerTraits, vtableFields, isClosure, isCoroutine, traitClauseTraitIds, instantiatedGenerics?,
    traitClauses
  }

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

private def parseLinkedExtern (j : Json) : ParseM Bool := do
  let (tag, payload) ← parseTaggedVariant j
  match tag, payload with
  | "StronglyLinked", some v =>
    let _ ← parseFunDeclRef v
    return true
  | "AllocatorShim", some v =>
    let _ ← parseFunDeclRef v
    return false
  | "WeaklyLinked", some v =>
    for f in (← asArr v) do
      let _ ← parseFunDeclRef f
    return true
  | _, _ => return false

private def parseFunDecl (j : Json) : ParseM FunDecl := do
  -- Rust field order: def_id, item_meta, generics, signature, src, body
  let id ← asNat (← getField j "def_id")
  let itemMeta ← parseItemMeta (← getField j "item_meta")
  let (generics, traitClauses, _) ← parseGenericParamsWithClauses (← getField j "generics")
  let traitClauseIds := traitClauses.map (·.id)
  let signature ← parseFunSigRaw (← getField j "signature")
  let (isGlobalInitializer, isVTableShim, traitImplId?, traitDeclId?) ← parseFunSource (← getField j "src")
  let bodyJ ← getField j "body"
  let (btag, bpay) ← parseTaggedVariant bodyJ
  let (body, intrinsicName, intrinsicFallback?, intrinsicFallbackIsSpec, isLinkedCustomExtern) ← match btag, bpay with
    | "Unstructured", some v =>
      parseUnstructuredBody v
      pure (none, none, none, false, false)
    | "Structured", some v => pure (some (← parseStructuredBody v), none, none, false, false)
    | "TargetDispatch", some v =>
      for entry in (← asArr v) do
        let _ ← parseFunDeclRef (← getField entry "value")
      pure (none, none, none, false, false)
    | "Extern", some v =>
      let linked ← match getField? v "definition" with
        | some defJ => parseLinkedExtern defJ
        | none => pure false
      pure (none, none, none, false, linked)
    | "Intrinsic", some v =>
      let iname := (getField? v "name").bind (fun x => x.getStr?.toOption)
      let fb? ← match getField? v "fallback" with
        | some fb => asOpt parseFunDeclRef fb
        | none => pure none
      let fbIsSpec ← match getField? v "fallback_is_spec" with
        | some b => asBool b
        | none => pure false
      pure (none, iname, fb?, fbIsSpec, false)
    | _, _ => pure (none, none, none, false, false)
  return { id, itemMeta, generics, traitClauseIds, signature, body, intrinsicName, intrinsicFallback?,
           isGlobalInitializer, isVTableShim, isLinkedCustomExtern,
           traitImplId?, traitDeclId?, intrinsicFallbackIsSpec }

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

private def vtableSuperTraitIdAt? (typeDecls : Array (Option TypeDecl))
    (vtTd : TypeDecl) (idx : Nat) : Option TraitDeclId :=
  match vtTd.kind with
  | .Struct fs =>
    match fs[idx]? with
    | some f => match f.ty with
      | .Ref (.Adt svRef) _ _ => (typeDecls[svRef.id]?.join).bind (·.vtableTraitId)
      | _ => none
    | none => none
  | _ => none

private def parseGlobalDecl (ptrSize : Nat) (isLittleEndian : Bool) (triple : String)
    (typeDecls : Array (Option TypeDecl)) (j : Json) : ParseM (GlobalDecl × Bool) := do
  -- Rust field order: def_id, item_meta, generics, ty, size, align, ptr_metadata, src, global_kind, value
  let id ← asNat (← getField j "def_id")
  let itemMeta ← parseItemMeta (← getField j "item_meta")
  let generics ← parseGenericParams (← getField j "generics")
  let ty ← parseTy (← getField j "ty")
  let declSize ← parseSizeField (← getField j "size")
  let alignRaw ← match getField? j "align" with
    | some aj =>
      match ← asOpt (fun v => parseSizeField v (strictGlobalAlign := true)) aj with
      | some opt => pure opt
      | none => pure none
    | none => pure none
  let align := match alignRaw, itemMeta.rustcAlign? with
    | some a, some b => some (max a b)
    | a, b => a <|> b
  let ptrMetadata ← parseConstExpr (← getField j "ptr_metadata")
  let vtSrc ← parseGlobalSource (← getField j "src")
  let vtableSelfTy := vtSrc.map Prod.fst
  let vtableTraitDeclId := vtSrc.map Prod.snd
  let (isVTable, isStatic, isThreadLocal) ← match getField? j "global_kind" with
    | some gk =>
      let (gkt, gkp) ← parseTaggedVariant gk
      match gkt, gkp with
      | "VTable", _ => pure (true, false, false)
      | "Static", some sv =>
        let tl ← match getField? sv "is_thread_local" with
          | some v => asBool v
          | none => pure false
        pure (false, true, tl)
      | "NamedConst", _ | "AnonConst", _ => pure (false, false, false)
      | other, _ => throw s!"unknown GlobalKind `{other}`"
    | none => pure (false, false, false)
  let valJ ← getField j "value"
  let c ← parseConstExpr valJ
  let st ← get
  let isRawMemory :=
    match (unwrapConstKindAndTy st.constJsons valJ).map Prod.fst with
    | some kindJ => (getField? kindJ "RawMemory").isSome
    | none => match c.kind with | .RawMemory _ _ => true | _ => false
  let mut bytes : Option (List (Option UInt8)) := none
  let mut relocations : List GlobalReloc := []
  match c.kind with
  | .RawMemory bs rels =>
    bytes := some bs
    relocations := rels
  | _ =>
    if !isVTable && !isRawMemory then
      if let some (bs, rels) :=
          serializeConstBytes? ptrSize isLittleEndian triple typeDecls st.tys st.constJsons valJ then
        bytes := some bs
        relocations := rels
  if let (some sz, some bs) := (declSize, bytes) then
    if bs.length != sz then
      bytes := none
      relocations := []
  let mut vtableMethods : List (Nat × FnPtr) := []
  let mut vtableSuperTraits : List (Nat × TraitDeclId × VTableSuperTarget) := []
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
          else if fieldKey.startsWith "SuperTrait:" then
            if let some stId := vtableSuperTraitIdAt? typeDecls vtTd idx then
              if let some fc := fields[idx]? then
                match unwrapConstExprCast fc.kind with
                | .RefGlobal gid g =>
                  vtableSuperTraits := vtableSuperTraits ++ [(idx, stId, .Global gid g)]
                | .VTableRef ptrTr =>
                  vtableSuperTraits := vtableSuperTraits ++ [(idx, stId, .TraitRef ptrTr)]
                | _ => pure ()
    | _, _ => pure ()
  let (initFun?, initGenerics?) :=
    if bytes.isNone && !isVTable && !isThreadLocal then
      match unwrapConstExprCast c.kind with
      | .Call { kind := .Fun fid, generics := fg } [] => (some fid, some fg)
      | _ => (none, none)
    else (none, none)
  return ({
    id, itemMeta, generics, ty, bytes, relocations, align,
    ptrMetadata := some ptrMetadata,
    isVTable, isStatic, isThreadLocal,
    vtableSelfTy, vtableTraitDeclId, vtableMethods, vtableSuperTraits, initFun?, initGenerics?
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
        let _ ← parseName nm (needCanon := false)
  let (traitGen, traitClauses, _) ← parseGenericParamsWithClauses (← getField j "generics")
  let mut impliedSelfClauses : List (Nat × TraitDeclId) := []
  let icArr ← asArr (← getField j "implied_clauses")
  for clauseIdx in [0:icArr.size] do
    let ic := icArr[clauseIdx]!
    let cid ← match getField? ic "clause_id" with
      | some cj => asNat cj
      | none => pure clauseIdx
    let trRef ← parseRegionBinder parseTraitDeclRef (← getField ic "trait_")
    match trRef.generics.types with
    | .TypeVar v :: _ =>
      if !v.isFree && v.depth == 1 && v.id == 0 then
        impliedSelfClauses := impliedSelfClauses ++ [(cid, trRef.id)]
    | _ => pure ()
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
    let mGen ← parseGenericParams (← getField mb "params")
    let sb ← getField mb "skip_binder"
    -- Rust TraitMethod field order: name, item_meta, signature, default
    let mname ← asStr (← getField sb "name")
    methods := methods ++ [mname]
    let mut mRustcAlign? : Option Nat := none
    if let some im := getField? sb "item_meta" then
      let mMeta ← parseItemMeta im
      mRustcAlign? := mMeta.rustcAlign?
    let mut msig? : Option TraitMethodSig := none
    if let some sigJ := getField? sb "signature" then
      let sig ← parseFunSigRaw sigJ
      let mNReg? := if mGen.numRegions == 0 then some 0 else none
      let flatInputs := sig.inputs.map
        (flattenBinderTy traitGen.numTypes traitGen.numConsts traitGen.numTraitClauses · mNReg?)
      let flatOutput :=
        flattenBinderTy traitGen.numTypes traitGen.numConsts traitGen.numTraitClauses sig.output mNReg?
      let flatOls := (mGen.regionsOutlive.zip mGen.regionsOutliveBinders).map fun ((r1, r2), olBr) =>
        let cutoff := if olBr > 0 then 1 else 0
        (flattenBinderRegion traitGen.numTypes traitGen.numConsts traitGen.numTraitClauses r1 mNReg? cutoff,
         flattenBinderRegion traitGen.numTypes traitGen.numConsts traitGen.numTraitClauses r2 mNReg? cutoff)
      msig? := some {
        inputs := flatInputs
        output := flatOutput
        abi := sig.abi
        isVariadic := sig.isVariadic
        rustcAlign? := mRustcAlign?
        boundRegions := mGen.numRegions
        regionsOutlive := flatOls
        regionsOutliveBinders := mGen.regionsOutliveBinders
        numTypes := mGen.numTypes
        numConsts := mGen.numConsts
        numTraitClauses := mGen.numTraitClauses
      }
    methodSigs := methodSigs ++ [msig?]
    if let some defJ := getField? sb "default" then
      let _ ← asOpt parseFunDeclRef defJ
  let mut vtableMethodSlots : Option (List Nat) := none
  let mut vtableMethodMap : List (Nat × Nat) := []
  let mut superTraitSlots : List (Nat × Nat × TraitDeclId) := []
  let mut dropSlot? : Option Nat := none
  if let some vt := getField? j "vtable" then
    if let some vtRef ← asOpt parseTypeDeclRef vt then
      if let some (some vtd) := typeDecls[vtRef.id]? then
        superTraitSlots := vtd.vtableFields.filterMap fun (k, idx) =>
          if k.startsWith "SuperTrait:" then
            match (k.drop 11).toNat?, vtableSuperTraitIdAt? typeDecls vtd idx with
            | some impIdx, some stId => some (idx, impIdx, stId)
            | _, _ => none
          else none
        let superSlotSet := superTraitSlots.map (·.1)
        let slots := vtd.vtableFields.filterMap fun (k, idx) =>
          if k == "Drop" || k.startsWith "Method:" || superSlotSet.contains idx then some idx else none
        vtableMethodSlots := some slots
        vtableMethodMap := vtd.vtableFields.filterMap fun (k, idx) =>
          match k.splitOn ":" with
          | "Method" :: midStr :: _ => (midStr.toNat?).map (·, idx)
          | _ => none
        dropSlot? := vtd.vtableFields.findSome? fun (k, idx) =>
          if k == "Drop" then some idx else none
  return {
    id, itemMeta, methods, vtableMethodSlots, methodSigs, vtableMethodMap,
    superTraitSlots, dropSlot?, impliedSelfClauses, generics := traitGen, traitClauses,
    traitClauseRegionBinders := traitGen.traitClauseRegionBinders
  }

private partial def checkJsonRegionUnconstrained (j : Json) (seen : Std.HashSet Nat) :
    Option (Std.HashSet Nat) := do
  let (tag, payload) ← optTagged j
  match tag, payload with
  | "Var", some v =>
    let (vtag, vpay) ← optTagged v
    match vtag, vpay with
    | "Bound", some bv =>
      let arr ← bv.getArr?.toOption
      if h : arr.size = 2 then
        let depth ← optNat arr[0]
        let rid ← optNat arr[1]
        if depth == 0 && !seen.contains rid then some (seen.insert rid)
        else none
      else none
    | _, _ => none
  | _, _ => none

private partial def checkJsonTyRegionsUnconstrained (tyJsons : Std.HashMap Nat Json)
    (j : Json) (seen : Std.HashSet Nat) (fuel : Nat := 32) : Option (Std.HashSet Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 => do
    let raw ← match getField? j "Value" with
      | some (.arr arr) => if h : arr.size = 2 then some arr[1] else none
      | _ => match getField? j "Deduplicated" with
        | some idJ => (optNat idJ).bind (fun id => tyJsons.get? id)
        | none => match getField? j "Untagged" with
          | some inner => some inner
          | none => some j
    let (tag, payload) ← optTagged raw
    match tag, payload with
    | "Adt", some v =>
      let gens ← getField? v "generics"
      let mut s := seen
      if let some regsJ := getField? gens "regions" then
        let regs ← regsJ.getArr?.toOption
        for r in regs do
          s ← checkJsonRegionUnconstrained r s
      if let some tysJ := getField? gens "types" then
        let tys ← tysJ.getArr?.toOption
        for t in tys do
          s ← checkJsonTyRegionsUnconstrained tyJsons t s fuel'
      some s
    | "Ref", some v =>
      let arr ← v.getArr?.toOption
      if h : arr.size = 3 then
        let s1 ← checkJsonRegionUnconstrained arr[0] seen
        checkJsonTyRegionsUnconstrained tyJsons arr[1] s1 fuel'
      else none
    | "RawPtr", some v | "Array", some v | "Slice", some v | "Pattern", some v =>
      let arr ← v.getArr?.toOption
      if h : 0 < arr.size then
        checkJsonTyRegionsUnconstrained tyJsons arr[0] seen fuel'
      else none
    | "PtrMetadata", some v =>
      checkJsonTyRegionsUnconstrained tyJsons v seen fuel'
    | "Scalar", _ | "Never", _ | "TypeVar", _ => some seen
    | _, _ => none

private def implHeadHasConstrainedRegions (tyJsons : Std.HashMap Nat Json) (implTraitJ : Json) : Bool :=
  let ok? : Option (Std.HashSet Nat) := do
    let gens ← getField? implTraitJ "generics"
    let mut s : Std.HashSet Nat := {}
    if let some regsJ := getField? gens "regions" then
      let regs ← regsJ.getArr?.toOption
      for r in regs do
        s ← checkJsonRegionUnconstrained r s
    if let some tysJ := getField? gens "types" then
      let tys ← tysJ.getArr?.toOption
      for t in tys do
        s ← checkJsonTyRegionsUnconstrained tyJsons t s
    some s
  ok?.isNone

private def parseTraitImpl (j : Json) : ParseM TraitImpl := do
  -- Rust field order: def_id, item_meta, src, impl_trait, is_negative, is_unsafe, generics,
  --   implied_trait_refs, consts, types, methods, vtable
  let id ← asNat (← getField j "def_id")
  let itemMeta ← parseItemMeta (← getField j "item_meta")
  let isBuiltin := match getField? j "src" with
    | some (.str "Builtin") => true
    | _ => false
  let implTraitJ ← getField j "impl_trait"
  let implTrait ← parseTraitDeclRef implTraitJ
  let isNegative ← match getField? j "is_negative" with
    | some v => asBool v
    | none => pure false
  let genericsJ ← getField j "generics"
  let (generics, traitClauses, hasOutlivesOrTtc) ← parseGenericParamsWithClauses genericsJ
  let tyJsons := (← get).tyJsons
  let clauseHasConstrainedRegions : Bool :=
    match (getField? genericsJ "trait_clauses").bind (fun a => a.getArr?.toOption) with
    | some tcs =>
      tcs.any fun tc =>
        match (getField? tc "trait_").bind (fun tb => getField? tb "skip_binder") with
        | some trRefJ => implHeadHasConstrainedRegions tyJsons trRefJ
        | none => false
    | none => false
  let hasRegionOrTypeConstraint :=
    if isBuiltin then false
    else hasOutlivesOrTtc || implHeadHasConstrainedRegions tyJsons implTraitJ || clauseHasConstrainedRegions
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
  let mut typeRegionBinders : List (AssocTypeId × Nat × List (Region × Region)) := []
  let mut typeOutliveBinders : List (AssocTypeId × List Nat) := []
  let typesArr ← asArr (← getField j "types")
  for aid in [0:typesArr.size] do
    let tb := typesArr[aid]!
    if tb.isNull then continue
    let tGen ← parseGenericParams (← getField tb "params")
    let tNReg? := if tGen.numRegions == 0 then some 0 else none
    let (aty, clauses) ← parseTraitAssocTyImpl (← getField tb "skip_binder")
    types := types ++ [(aid, flattenBinderTy generics.numTypes generics.numConsts generics.numTraitClauses aty tNReg?)]
    let flatClauses := clauses.map (flattenBinderTraitRef generics.numTypes generics.numConsts generics.numTraitClauses · tNReg?)
    typeClauses := typeClauses ++ [(aid, flatClauses)]
    let flatTypeOls := (tGen.regionsOutlive.zip tGen.regionsOutliveBinders).map fun ((r1, r2), olBr) =>
      let cutoff := if olBr > 0 then 1 else 0
      (flattenBinderRegion generics.numTypes generics.numConsts generics.numTraitClauses r1 tNReg? cutoff,
       flattenBinderRegion generics.numTypes generics.numConsts generics.numTraitClauses r2 tNReg? cutoff)
    typeRegionBinders := typeRegionBinders ++ [(aid, tGen.numRegions, flatTypeOls)]
    typeOutliveBinders := typeOutliveBinders ++ [(aid, tGen.regionsOutliveBinders)]
  let mut methods : List (MethodId × FnPtr) := []
  let mut methodRegionBinders : List (MethodId × Nat × List (Region × Region)) := []
  let mut methodOutliveBinders : List (MethodId × List Nat) := []
  let methodsArr ← asArr (← getField j "methods")
  for mid in [0:methodsArr.size] do
    let mb := methodsArr[mid]!
    if mb.isNull then continue
    let mGen ← parseGenericParams (← getField mb "params")
    let mNReg? := if mGen.numRegions == 0 then some 0 else none
    let sb ← getField mb "skip_binder"
    let (fid, fg) ← parseFunDeclRef sb
    let flatFg := flattenBinderGenericArgs generics.numTypes generics.numConsts generics.numTraitClauses fg mNReg?
    let flatOls := (mGen.regionsOutlive.zip mGen.regionsOutliveBinders).map fun ((r1, r2), olBr) =>
      let cutoff := if olBr > 0 then 1 else 0
      (flattenBinderRegion generics.numTypes generics.numConsts generics.numTraitClauses r1 mNReg? cutoff,
       flattenBinderRegion generics.numTypes generics.numConsts generics.numTraitClauses r2 mNReg? cutoff)
    methods := methods ++ [(mid, { kind := .Fun fid, generics := flatFg })]
    methodRegionBinders := methodRegionBinders ++ [(mid, mGen.numRegions, flatOls)]
    methodOutliveBinders := methodOutliveBinders ++ [(mid, mGen.regionsOutliveBinders)]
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
    id, itemMeta, traitId := implTrait.id, isBuiltin, isNegative, hasRegionOrTypeConstraint,
    implTypeArgs := implTrait.generics.types,
    generics, traitClauses, impliedTraitRefs, types, typeClauses, consts, methods, vtableGlobalId,
    implRegions := implTrait.generics.regions,
    methodRegionBinders,
    traitClauseRegionBinders := generics.traitClauseRegionBinders,
    typeRegionBinders,
    methodOutliveBinders,
    typeOutliveBinders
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

/-- Supported Charon crate versions matching this LLBC JSON importer. -/
def supportedCharonVersions : List String := ["0.1.340", "0.1.341"]

/-- Expected Charon crate version matching this LLBC JSON importer. -/
def expectedCharonVersion : String := "0.1.341"

/-- Non-fatal import warnings for a parsed Charon `.llbc` `Crate`
    (`has_errors = true`, `has_default_specialization = true`, or missing/mismatched `charon_version`). -/
def Crate.importWarnings (krate : Crate)
    (supportedVersions : List String := supportedCharonVersions) : List String :=
  let expectedDesc := String.intercalate " or " supportedVersions
  let wErrors :=
    if krate.hasErrors then
      [s!"LLBC crate `{krate.crateName}` was extracted by Charon with `has_errors = true`; some items may be incomplete or skipped"]
    else []
  let wSpec :=
    if krate.hasDefaultSpecialization then
      [s!"LLBC crate `{krate.crateName}` relies on polymorphic default fallback for specialized stdlib trait methods (`has_default_specialization = true`)"]
    else []
  let wVersion :=
    if krate.charonVersion.isEmpty then
      [s!"LLBC crate `{krate.crateName}` is missing `charon_version` (expected {expectedDesc})"]
    else if !supportedVersions.contains krate.charonVersion then
      [s!"LLBC crate `{krate.crateName}` has `charon_version = {krate.charonVersion}` (expected {expectedDesc})"]
    else []
  wErrors ++ wSpec ++ wVersion

/-- Parse a Charon `.llbc` `CrateData` JSON object into a `MiniRust.LLBC.Crate`. -/
def parseLlbcJson (root : Json) : Except String Crate := do
  let action : ParseM Crate := do
    let charonVersion ← match getField? root "charon_version" with
      | some v => asStr v
      | none => pure ""
    let hasErrors ← match getField? root "has_errors" with
      | some v => asBool v
      | none => pure false
    let translated ← getField root "translated"
    let crateName ← asStr (← getField translated "crate_name")
    let runtimeChecks : RuntimeChecks ← match getField? translated "runtime_checks" with
      | some rcJ =>
        let ubChecks ← match getField? rcJ "ub_checks" with | some v => asBool v | none => pure true
        let overflowChecks ← match getField? rcJ "overflow_checks" with | some v => asBool v | none => pure true
        let contractChecks ← match getField? rcJ "contract_checks" with | some v => asBool v | none => pure false
        pure { ubChecks, overflowChecks, contractChecks }
      | none => pure {}
    let targets ← (← asArr (← getField translated "target_information")).toList.mapM parseTargetInfo
    let ptrSize := targets.head?.map (·.ptrSize) |>.getD 8
    modify fun st => { st with ptrSize }
    let isLittleEndian := targets.head?.map (·.isLittleEndian) |>.getD true
    let triple := targets.head?.map (·.triple) |>.getD ""
    -- Pre-scan `files` to build `sysrootFiles : file_id -> "core" | "alloc" | "std"`
    -- strictly for genuine rustc sysroot library source paths.
    if let some filesJ := getField? translated "files" then
      let mut sysFiles : Std.HashMap Nat String := {}
      for fJ in (← asArr filesJ) do
        if fJ.isNull then continue
        if let some fid := (getField? fJ "id").bind optNat then
          if let some cname := (getField? fJ "crate_name").bind (·.getStr?.toOption) then
            if cname == "core" || cname == "alloc" || cname == "std" then
              if let some path := (getField? fJ "name").bind extractFilePath? then
                if isSysrootLibPath cname path then
                  sysFiles := sysFiles.insert fid cname
      modify fun st => { st with sysrootFiles := sysFiles }
    -- Pre-scan `type_decls` without mutating dedup caches to identify `alloc::boxed::Box`
    -- (`OwnedBox`) TypeDeclIds so `FnPtr` receiver detection works for Adt-encoded `Box`.
    let rawTypeDeclsArr ← asArr (← getField translated "type_decls")
    let mut boxIds : Std.HashSet TypeDeclId := {}
    for tdJ in rawTypeDeclsArr do
      if tdJ.isNull then continue
      if let some imJ := getField? tdJ "item_meta" then
        let isOwnedBoxLang :=
          (getField? imJ "lang_item").bind parseLangItem == some "OwnedBox"
        if isOwnedBoxLang then
          if let some tid := (getField? tdJ "def_id").bind optNat then
            boxIds := boxIds.insert tid
    modify fun st => { st with boxAdtIds := boxIds }
    -- Walk `item_names` and `short_names` first so any `PathElem::Impl::Ty` /
    -- `PathElem::Instantiated` `SerDedup::Value` entries are recorded in exact
    -- Rust serialization order before `type_decls`.
    if let some itemNames := getField? translated "item_names" then
      for entry in (← asArr itemNames) do
        let _ ← parseName (← getField entry "value") (needCanon := false)
    if let some shortNames := getField? translated "short_names" then
      for entry in (← asArr shortNames) do
        let _ ← parseName (← getField entry "value") (needCanon := false)
    let typeDecls ← (← asArr (← getField translated "type_decls")).mapM (asOpt parseTypeDecl)
    modify fun st => { st with isLittleEndian, triple, parsedTypeDecls := typeDecls }
    let funDecls ← (← asArr (← getField translated "fun_decls")).mapM (asOpt parseFunDecl)
    let rawGlobalDecls ← (← asArr (← getField translated "global_decls")).mapM
      (asOpt (parseGlobalDecl ptrSize isLittleEndian triple typeDecls))
    let globalDecls := pruneBrokenSynthGlobals rawGlobalDecls
    let traitDecls ← (← asArr (← getField translated "trait_decls")).mapM (asOpt (parseTraitDecl typeDecls))
    let traitImpls ← (← asArr (← getField translated "trait_impls")).mapM (asOpt parseTraitImpl)
    let isTraitMarker (tid : TraitDeclId) (langName : String) : Bool :=
      match (traitDecls[tid]?).join with
      | some td => td.itemMeta.langItem == some langName
      | none => false
    let mut customUnpinImpls : List TraitImpl := []
    let mut customUnsafeUnpinImpls : List TraitImpl := []
    let mut customFreezeImpls : List TraitImpl := []
    for tiOpt in traitImpls do
      let some timpl := tiOpt | continue
      if timpl.isBuiltin then continue
      if isTraitMarker timpl.traitId "Unpin" then
        customUnpinImpls := timpl :: customUnpinImpls
      else if isTraitMarker timpl.traitId "UnsafeUnpin" then
        customUnsafeUnpinImpls := timpl :: customUnsafeUnpinImpls
      else if isTraitMarker timpl.traitId "Freeze" then
        customFreezeImpls := timpl :: customFreezeImpls
    let (hasEntryPointField, entryPoint?) ← match getField? translated "entry_point" with
      | some epJ =>
        match ← asOpt parseFunDeclRef epJ with
        | some (fid, g) =>
          if !g.types.isEmpty || !g.constGenerics.isEmpty || !g.traitRefs.isEmpty then
            throw s!"out-of-scope: non-unit-main: entry_point FunDecl #{fid} carries generic arguments"
          pure (true, some fid)
        | none => pure (true, none)
      | none => pure (false, none)
    let hasDefaultSpecialization ← match getField? translated "has_default_specialization" with
      | some v => asBool v
      | none => pure false
    let rawKrate : Crate := {
      crateName, charonVersion, hasErrors, runtimeChecks,
      targets, typeDecls, funDecls, globalDecls, traitDecls, traitImpls,
      customUnpinImpls, customUnsafeUnpinImpls, customFreezeImpls,
      hasEntryPointField, entryPoint?, hasDefaultSpecialization
    }
    return {
      rawKrate with
      hasSysrootTags? := some (computeCrateHasSysrootTags rawKrate)
      verifiedCoreRoots? := some (computeVerifiedCrateRoots rawKrate "core")
      verifiedAllocRoots? := some (computeVerifiedCrateRoots rawKrate "alloc")
      verifiedStdRoots? := some (computeVerifiedCrateRoots rawKrate "std")
    }
  let (krate, _) ← action.run {}
  return krate

end MiniRust.LLBC
