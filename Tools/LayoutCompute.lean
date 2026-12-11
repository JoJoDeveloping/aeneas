import PolyMiniRust.HasRepr
import PolyMiniRust.Monomorphize
import LLBC.Import.Lower

/-!
# Certified 3-Tier ADT Layout Solver (`Tools.LayoutCompute`)

Non-TCB fallback layout solver moved out of `tcb/`: every synthesized `OracleEntry`
is checked by `tcb/PolyMiniRust/HasRepr.lean` (`verifyFixedOracle` / `checkBundleOracle`),
so soundness does not depend on this synthesizer.

Implements the 3-tier layout finding policy:
1. **Fixed by `rustc` (`bundle.oracle`):** keep `rustc`'s recorded layouts.
2. **Deterministic `#[repr(...)]` (`computeDeterministicLayout?`):** compute exact
   Rust Reference layouts for `repr(transparent)`, `repr(C)`, and `repr(prim)` enums.
3. **`repr(Rust)` fallback (`clientOracle` → `synthesizeFallbackLayout?`):** accept
   a `HasRepr`-checked `clientOracle` entry or synthesize a canonical `HasRepr`-valid layout.
-/

namespace MiniRust.Poly

open Specr
open MiniRust (IntType LayoutStrategy UnsafeCellStrategy PointeeInfo Discriminator
  Variant Ty TupleHeadLayout Program TraitName TraitMethodName Offset Target)

/-! ## Helpers for Computing `PointeeInfo` and `Align` -/

private def mkAlign? (n : Nat) : Except String Align :=
  match Align.fromBytes n with
  | some a => return a
  | none => throw s!"invalid alignment {n}"

private def allCellsForLayout : LayoutStrategy → UnsafeCellStrategy
  | .Sized sz _ => if sz.raw == 0 then .Sized [] else .Sized [(Size.ZERO, sz)]
  | .Slice esz _ => if esz.raw == 0 then .Slice [] else .Slice [(Size.ZERO, esz)]
  | .Tuple head tail =>
    let hc := if head.«end».raw == 0 then [] else [(Size.ZERO, head.«end»)]
    .Tuple hc (allCellsForLayout tail)
  | .TraitObject _ => .TraitObject

private def structPointeeInfo? (T : Type) [Target T] (ty : Ty)
    (specSized : List ResolvedTy) (specUnsized : Option ResolvedTy)
    (sizedFields : List (Offset × Ty))
    (isUnsafeCell isPhantomPinned : Bool) : Except String PointeeInfo := do
  let some layout := ty.layout? T | throw s!"cannot compute layout for {repr ty}"
  let allFields := match specUnsized with
    | none => specSized
    | some u => specSized ++ [u]
  let inhabited := allFields.all (·.pointee.inhabited)
  let freeze := if isUnsafeCell then false else allFields.all (·.pointee.freeze)
  let unpin := if isPhantomPinned then false else allFields.all (·.pointee.unpin)
  let unsafe_cells : UnsafeCellStrategy ←
    if isUnsafeCell then
      pure (allCellsForLayout layout)
    else
      let mut headCells : List (Offset × Size) := []
      for ((off, _), sf) in sizedFields.zip specSized do
        if let .Sized fc := sf.pointee.unsafe_cells then
          headCells := headCells ++ shiftCells off fc
      let normHead : List (Offset × Size) := (normalizeCells headCells).map fun (o, s) => (⟨o⟩, ⟨s⟩)
      match specUnsized with
      | none => pure (.Sized normHead)
      | some u => pure (.Tuple normHead u.pointee.unsafe_cells)
  return { layout, inhabited, unsafe_cells, freeze, unpin }

private def buildTransparentTuple? (T : Type) [Target T] (fields : List ResolvedTy)
    (reprOpts : ReprOptions) (isUnsafeCell isPhantomPinned : Bool) :
    Except String ResolvedTy := do
  checkTransparentExclusive reprOpts
  let (specSized, specUnsized) := splitStructFields fields
  let mut sizedFields : List (Offset × Ty) := []
  let mut nonZsts : List (Nat × Nat) := []
  for sf in specSized do
    let some (fsz, fal) := sizedLayoutOf? T sf.ty
      | throw s!"expected sized head field {repr sf.ty}"
    sizedFields := sizedFields ++ [(Size.ZERO, sf.ty)]
    if !(fsz == 0 && fal == 1) then
      nonZsts := nonZsts ++ [(fsz, fal)]
  let (headEnd, headAl, unsizedTy) ← match specUnsized with
    | none =>
      match nonZsts with
      | [] => pure (0, 1, none)
      | [(fsz, fal)] => pure (fsz, fal, none)
      | _ => throw s!"repr(transparent) has {nonZsts.length} non-1-ZST fields"
    | some u =>
      if !nonZsts.isEmpty then
        throw "unsized repr(transparent) has non-1-ZST head field"
      pure (0, 1, some u.ty)
  let head : TupleHeadLayout := {
    «end» := ⟨headEnd⟩
    align := ← mkAlign? headAl
    packed_align := none
  }
  let ty : Ty := .Tuple sizedFields head unsizedTy
  let pi ← structPointeeInfo? T ty specSized specUnsized sizedFields isUnsafeCell isPhantomPinned
  return { ty, pointee := pi }

private def buildSequentialStruct? (T : Type) [Target T] (fields : List ResolvedTy)
    (alignModif : Option AlignmentModifier) (isUnsafeCell isPhantomPinned : Bool)
    (isSimd : Bool := false) :
    Except String ResolvedTy := do
  let (packed, minAlign, packedAlignOpt) ←
    if isSimd then
      -- In `rustc`, `#[repr(simd)]` ignores `#[repr(align(N))]` modifiers and `#[repr(simd, packed)]`
      -- keeps element alignment while omitting power-of-two size padding (`R27-M1`).
      pure (none, 1, none)
    else match alignModif with
      | none => pure (none, 1, none)
      | some (.Pack p) =>
        if !isValidReprAlign p then throw s!"repr(packed({p})) must be a power of two in 1..=2^29"
        pure (some p, 1, some (← mkAlign? p))
      | some (.Align a) =>
        if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
        pure (none, a, none)
  let (specSized, specUnsized) := splitStructFields fields
  if isSimd && specUnsized.isSome then
    throw "repr(simd) struct cannot be unsized"
  let mut fieldSAs : List (Nat × Nat) := []
  for sf in specSized do
    let some sa := sizedLayoutOf? T sf.ty
      | throw s!"expected sized head field {repr sf.ty}"
    fieldSAs := fieldSAs ++ [sa]
  let (offs, cursor, baseAlign) := reprCFields packed 0 minAlign fieldSAs
  let expAlign :=
    if isSimd then
      match alignModif with
      | some (.Pack _) => max baseAlign (maxPow2Dividing cursor)
      | _ => max baseAlign (nextPow2Nat cursor)
    else baseAlign
  let sizedFields : List (Offset × Ty) :=
    (offs.zip specSized).map fun (o, sf) => (⟨o⟩, sf.ty)
  let headEnd := match specUnsized with
    | none => alignUp cursor expAlign
    | some u =>
      match staticTailAlign? u.pointee.layout with
      | some tal => alignUp cursor (effAlign packed tal)
      | none => cursor
  let head : TupleHeadLayout := {
    «end» := ⟨headEnd⟩
    align := ← mkAlign? expAlign
    packed_align := if specUnsized.isSome then packedAlignOpt else none
  }
  let ty : Ty := .Tuple sizedFields head (specUnsized.map (·.ty))
  let pi ← structPointeeInfo? T ty specSized specUnsized sizedFields isUnsafeCell isPhantomPinned
  return { ty, pointee := pi }

private def buildUnion? (T : Type) [Target T] (fields : List ResolvedTy)
    (reprOpts : ReprOptions) (isPhantomPinned : Bool) : Except String ResolvedTy := do
  if reprOpts.explicitDiscrType.isSome then
    throw "primitive representation is only valid on enums"
  let mut uFields : List (Offset × Ty) := []
  let mut maxSize := 0
  let mut maxNatAlign := 1
  let mut nonZsts : List (Nat × Nat) := []
  let mut rawChunks : List (Offset × Size) := []
  for sf in fields do
    let some (fsz, fal) := sizedLayoutOf? T sf.ty
      | throw s!"expected sized union field {repr sf.ty}"
    uFields := uFields ++ [(Size.ZERO, sf.ty)]
    maxSize := max maxSize fsz
    maxNatAlign := max maxNatAlign fal
    if !(fsz == 0 && fal == 1) then
      nonZsts := nonZsts ++ [(fsz, fal)]
    rawChunks := rawChunks ++ tyDataChunks T sf.ty
  let (sz, al) ←
    if reprOpts.transparent then
      checkTransparentExclusive reprOpts
      match nonZsts with
      | [] => pure (0, 1)
      | [(fsz, fal)] => pure (fsz, fal)
      | _ => throw "transparent union has multiple non-1-ZST fields"
    else
      let expAl ← match reprOpts.alignModif with
        | none => pure maxNatAlign
        | some (.Align a) =>
          if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
          pure (max a maxNatAlign)
        | some (.Pack p) =>
          if !isValidReprAlign p then throw s!"repr(packed({p})) must be a power of two in 1..=2^29"
          pure (min p maxNatAlign)
      pure (alignUp maxSize expAl, expAl)
  let chunks : List (Offset × Size) := (normalizeCells rawChunks).map fun (o, s) => (⟨o⟩, ⟨s⟩)
  let align ← mkAlign? al
  let ty : Ty := .Union uFields chunks ⟨sz⟩ align
  let freeze := fields.all (·.pointee.freeze)
  let pi : PointeeInfo := {
    layout := .Sized ⟨sz⟩ align
    inhabited := true
    -- Match Miri & upstream `minimize/src/ty.rs:126-133`: any `!Freeze` union covers `[0..size)` (`R22-H3`).
    unsafe_cells := .Sized (if freeze || sz == 0 then [] else [(Size.ZERO, ⟨sz⟩)])
    freeze
    unpin := if isPhantomPinned then false else fields.all (·.pointee.unpin)
  }
  return { ty, pointee := pi }

/-- Default discriminant integer type for an enum when neither `repr(Int)` nor `enumDiscrTy`
    specifies one: defaults to `isize` (`{ signed := .Signed, size := Target.PTR_SIZE T }`),
    matching `rustc`'s `Ty::discriminant_ty` (including 0-variant enums like `enum Empty {}`,
    `C1-1`, and `LLBC/Import/Oracle.lean`). -/
private def defaultEnumDiscTy (T : Type) [Target T] (reprOpts : ReprOptions)
    (discTyOpt : Option IntType) : IntType :=
  match reprOpts.explicitDiscrType with
  | some dt => dt
  | none =>
    match discTyOpt with
    | some dt => dt
    | none => { signed := .Signed, size := Target.PTR_SIZE T }

private def buildTaggedDiscriminator (tagTy : IntType) (discs : List Int) : Discriminator :=
  let cmap := discs.foldl (fun (m : SpecMap (Int × Int) Discriminator) d =>
    (m.insert (d, d + 1) (.Known d)).2) SpecMap.empty
  .Branch Size.ZERO tagTy .Invalid cmap

private def buildEnumPointee (variants : List (Int × List ResolvedTy))
    (singleLive? : Option (List (Offset × Ty) × List ResolvedTy))
    (sz : Size) (al : Align) (isPhantomPinned : Bool) : PointeeInfo :=
  let inhabited := variants.any fun (_, fs) => fs.all (·.pointee.inhabited)
  let freeze := variants.all fun (_, fs) => fs.all (·.pointee.freeze)
  let unpin := if isPhantomPinned then false else variants.all fun (_, fs) => fs.all (·.pointee.unpin)
  let cells : List (Offset × Size) :=
    match singleLive? with
    | some (sizedFields, specFields) =>
      -- Match rustc `Variants::Single` (tagless single-live-variant enums) per-field (`R26B-H1`).
      let rawCells : List (Offset × Size) := Id.run do
        let mut acc : List (Offset × Size) := []
        for ((off, _), sf) in sizedFields.zip specFields do
          if let .Sized fc := sf.pointee.unsafe_cells then
            acc := acc ++ shiftCells off fc
        return acc
      (normalizeCells rawCells).map fun (o, s) => (⟨o⟩, ⟨s⟩)
    | none =>
      -- Match Miri & upstream `minimize/src/ty.rs:126-133`: any `!Freeze` multi-variant / tagged / uninhabited enum covers `[0..size)` (`R22-H3`).
      if freeze || sz.raw == 0 then [] else [(Size.ZERO, sz)]
  { layout := .Sized sz al, inhabited, unsafe_cells := .Sized cells, freeze, unpin }

private def buildReprPrimEnum? (T : Type) [Target T] (variants : List (Int × List ResolvedTy))
    (minAlign : Nat) (tagTy : IntType) (discTy : IntType) (isPhantomPinned : Bool) :
    Except String ResolvedTy := do
  if variants.isEmpty then
    throw "zero-variant enum cannot have a primitive representation"
  let some tagAl := tagTy.align? T
    | throw s!"invalid tag alignment for {repr tagTy}"
  let tagSz := tagTy.size.bytes.toNat
  let mut accAl := max minAlign tagAl.bytes.toNat
  let mut maxEnd := tagSz
  let mut perVar : List (Int × List ResolvedTy × List (Offset × Ty)) := []
  for (disc, vFields) in variants do
    let mut fsas : List (Nat × Nat) := []
    for sf in vFields do
      let some sa := sizedLayoutOf? T sf.ty
        | throw s!"expected sized enum variant field {repr sf.ty}"
      fsas := fsas ++ [sa]
    let (offs, cursor, varAl) := reprCFields none tagSz tagAl.bytes.toNat fsas
    let vSized := (offs.zip vFields).map fun (o, sf) => (⟨o⟩, sf.ty)
    accAl := max accAl varAl
    maxEnd := max maxEnd cursor
    perVar := perVar ++ [(disc, vFields, vSized)]
  let sz : Size := ⟨alignUp maxEnd accAl⟩
  let al ← mkAlign? accAl
  let mut vmap : SpecMap Int Variant := SpecMap.empty
  let mut inhabDiscs : List Int := []
  for (disc, vFields, vSized) in perVar do
    let vty : Ty := .Tuple vSized { «end» := sz, align := al, packed_align := none } none
    let vLayoutInhab := vFields.all (fun sf => tyLayoutInhabited sf.ty)
    let tagger := if vLayoutInhab then (SpecMap.empty.insert Size.ZERO (tagTy, disc)).2 else SpecMap.empty
    if vLayoutInhab then inhabDiscs := inhabDiscs ++ [disc]
    vmap := (vmap.insert disc { ty := vty, tagger }).2
  let discriminator := buildTaggedDiscriminator tagTy inhabDiscs
  let ty : Ty := .Enum vmap discTy discriminator sz al
  let pi := buildEnumPointee variants none sz al isPhantomPinned
  return { ty, pointee := pi }

private def buildReprCEnum? (T : Type) [Target T] (variants : List (Int × List ResolvedTy))
    (minAlign : Nat) (tagTy : IntType) (discTy : IntType) (isPhantomPinned : Bool) :
    Except String ResolvedTy := do
  if variants.isEmpty then
    throw "zero-variant enum cannot have repr(C)"
  let some tagAl := tagTy.align? T
    | throw s!"invalid repr(C) tag alignment for {repr tagTy}"
  let tagSz := tagTy.size.bytes.toNat
  let allFieldless := variants.all fun (_, vf) => vf.isEmpty
  if allFieldless then
    let expAl := max minAlign tagAl.bytes.toNat
    let sz : Size := ⟨alignUp tagSz expAl⟩
    let al ← mkAlign? expAl
    let mut vmap : SpecMap Int Variant := SpecMap.empty
    for (disc, _) in variants do
      let vty : Ty := .Tuple [] { «end» := sz, align := al, packed_align := none } none
      let tagger := (SpecMap.empty.insert Size.ZERO (tagTy, disc)).2
      vmap := (vmap.insert disc { ty := vty, tagger }).2
    let discriminator := buildTaggedDiscriminator tagTy (variants.map Prod.fst)
    let ty : Ty := .Enum vmap discTy discriminator sz al
    let pi := buildEnumPointee variants none sz al isPhantomPinned
    return { ty, pointee := pi }
  else
    let mut payloadAlign := 1
    let mut maxPayloadSize := 0
    let mut relVars : List (Int × List ResolvedTy × List Nat) := []
    for (disc, vFields) in variants do
      let mut fsas : List (Nat × Nat) := []
      for sf in vFields do
        let some sa := sizedLayoutOf? T sf.ty
          | throw s!"expected sized repr(C) enum variant field {repr sf.ty}"
        fsas := fsas ++ [sa]
      let (relOffs, cursor, varAl) := reprCFields none 0 1 fsas
      payloadAlign := max payloadAlign varAl
      maxPayloadSize := max maxPayloadSize (alignUp cursor varAl)
      relVars := relVars ++ [(disc, vFields, relOffs)]
    let payloadOff := alignUp tagSz payloadAlign
    let expAl := max minAlign (max tagAl.bytes.toNat payloadAlign)
    let sz : Size := ⟨alignUp (payloadOff + maxPayloadSize) expAl⟩
    let al ← mkAlign? expAl
    let mut vmap : SpecMap Int Variant := SpecMap.empty
    let mut inhabDiscs : List Int := []
    for (disc, vFields, relOffs) in relVars do
      let vSized := (relOffs.zip vFields).map fun (ro, sf) => (⟨payloadOff + ro⟩, sf.ty)
      let vty : Ty := .Tuple vSized { «end» := sz, align := al, packed_align := none } none
      let vLayoutInhab := vFields.all (fun sf => tyLayoutInhabited sf.ty)
      let tagger := if vLayoutInhab then (SpecMap.empty.insert Size.ZERO (tagTy, disc)).2 else SpecMap.empty
      if vLayoutInhab then inhabDiscs := inhabDiscs ++ [disc]
      vmap := (vmap.insert disc { ty := vty, tagger }).2
    let discriminator := buildTaggedDiscriminator tagTy inhabDiscs
    let ty : Ty := .Enum vmap discTy discriminator sz al
    let pi := buildEnumPointee variants none sz al isPhantomPinned
    return { ty, pointee := pi }

private def buildNpoEnum? (T : Type) [Target T] (variants : List (Int × List ResolvedTy))
    (uDisc : Int) (uFields : List ResolvedTy) (pDisc : Int) (pFields : List ResolvedTy)
    (nOff : Nat) (nIntTy : IntType) (pSz pAl minAlign : Nat) (discTy : IntType)
    (isPhantomPinned : Bool) (nVal : Int := 0) : Except String ResolvedTy := do
  let expAl := max minAlign pAl
  let expSz := alignUp pSz expAl
  let sz : Size := ⟨expSz⟩
  let al ← mkAlign? expAl
  let uSized := uFields.map fun sf => (Size.ZERO, sf.ty)
  let pSized := pFields.map fun sf => (Size.ZERO, sf.ty)
  let uVty : Ty := .Tuple uSized { «end» := sz, align := al, packed_align := none } none
  let pVty : Ty := .Tuple pSized { «end» := sz, align := al, packed_align := none } none
  let uTagger := (SpecMap.empty.insert ⟨nOff⟩ (nIntTy, nVal)).2
  let mut vmap : SpecMap Int Variant := SpecMap.empty
  for (disc, _) in variants do
    if disc == uDisc then
      vmap := (vmap.insert disc { ty := uVty, tagger := uTagger }).2
    else
      vmap := (vmap.insert disc { ty := pVty, tagger := SpecMap.empty }).2
  let discriminator : Discriminator :=
    .Branch ⟨nOff⟩ nIntTy (.Known pDisc) ((SpecMap.empty.insert (nVal, nVal + 1) (.Known uDisc)).2)
  let ty : Ty := .Enum vmap discTy discriminator sz al
  let pi := buildEnumPointee variants none sz al isPhantomPinned
  return { ty, pointee := pi }

/-! ## Tier 2 (Deterministic `#[repr(...)]`) & Tier 3 (Canonical `repr(Rust)`) -/

/-- Tier 2: deterministically compute the unique Rust Reference layout when `spec` has a
    layout-fixing `#[repr(...)]` (`repr(transparent)`, `repr(C)`, `repr(C, packed/align)`,
    `repr(C, prim)`, or `repr(prim)` enum). Returns `none` for unconstrained `repr(Rust)`. -/
def computeDeterministicLayout? (T : Type) [Target T] (spec : AdtReprSpec)
    (discTyOpt : Option IntType := none) (cEnumMinBytes : Nat := 4) :
    Except String (Option ResolvedTy) := do
  match spec with
  | .struct fields reprOpts isUnsafeCell isPhantomPinned _ =>
    if reprOpts.explicitDiscrType.isSome then
      throw "primitive representation is only valid on enums"
    if reprOpts.transparent then
      return some (← buildTransparentTuple? T fields reprOpts isUnsafeCell isPhantomPinned)
    else match reprOpts.reprAlgo with
    | .C =>
      return some (← buildSequentialStruct? T fields reprOpts.alignModif isUnsafeCell isPhantomPinned)
    | .Simd => return none
    | .Rust => return none
  | .union fields reprOpts isPhantomPinned =>
    if reprOpts.explicitDiscrType.isSome then
      throw "primitive representation is only valid on enums"
    if reprOpts.transparent || reprOpts.reprAlgo == .C then
      return some (← buildUnion? T fields reprOpts isPhantomPinned)
    else if reprOpts.reprAlgo == .Simd then
      throw "out-of-scope: simd: repr(simd) union is not supported in MiniRust"
    else
      return none
  | .enum variants reprOpts isPhantomPinned _ =>
    let discTy := defaultEnumDiscTy T reprOpts discTyOpt
    if reprOpts.transparent then
      checkTransparentExclusive reprOpts
      match variants with
      | [(disc, vFields)] =>
        let inner ← buildTransparentTuple? T vFields reprOpts false isPhantomPinned
        let .Tuple vSized head none := inner.ty
          | throw "repr(transparent) enum must be sized"
        let vmap := (SpecMap.empty.insert disc { ty := inner.ty, tagger := SpecMap.empty }).2
        let discr : Discriminator := if tyLayoutInhabited inner.ty then .Known disc else .Invalid
        let ty : Ty := .Enum vmap discTy discr head.«end» head.align
        let singleLive? := match discr with
          | .Known _ => some (vSized, vFields)
          | _ => none
        let pi := buildEnumPointee variants singleLive? head.«end» head.align isPhantomPinned
        return some { ty, pointee := pi }
      | _ => throw s!"repr(transparent) enum must have 1 variant, got {variants.length}"
    else
      let minAlign ← match reprOpts.alignModif with
        | none => pure 1
        | some (.Align a) =>
          if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
          pure a
        | some (.Pack _) => throw "repr(packed) is invalid on enums"
      match reprOpts.reprAlgo with
      | .Simd => throw "out-of-scope: simd: repr(simd) is not supported on enums"
      | .C =>
        if variants.isEmpty then
          throw "zero-variant enum cannot have repr(C)"
        let tagTy ← match reprOpts.explicitDiscrType with
          | some p => pure p
          | none => cEnumTagTy? cEnumMinBytes (variants.map Prod.fst)
        return some (← buildReprCEnum? T variants minAlign tagTy discTy isPhantomPinned)
      | .Rust =>
        match reprOpts.explicitDiscrType with
        | some tagTy =>
          return some (← buildReprPrimEnum? T variants minAlign tagTy discTy isPhantomPinned)
        | none =>
          -- `#[repr(Rust)]` NPO enums (`Option<&T>`, `Option<Box<T>>`, ...) are checked by
          -- `HasRepr.checkEnumRepr` so a valid `clientOracle` (e.g. `rustc`'s `Signed` niche
          -- branch) is accepted without syntactic `Signed`/`Unsigned` tagger mismatch against
          -- outer `clientOracle` containers; fallback synthesis handles NPO below when absent.
          return none
  | .opaque _ _ => return none

/-- Tier 3: synthesize a canonical `HasRepr`-valid layout for a `repr(Rust)` ADT (respecting
    any `align(N)` / `packed(N)` modifiers, zero-sized enum guarantees, `UnsafeCell`, and
    `PhantomPinned`). -/
def synthesizeFallbackLayout? (T : Type) [Target T] (spec : AdtReprSpec)
    (discTyOpt : Option IntType := none) : Except String ResolvedTy := do
  match spec with
  | .struct fields reprOpts isUnsafeCell isPhantomPinned _ =>
    if reprOpts.explicitDiscrType.isSome then
      throw "primitive representation is only valid on enums"
    buildSequentialStruct? T fields reprOpts.alignModif isUnsafeCell isPhantomPinned
      (isSimd := reprOpts.reprAlgo == .Simd)
  | .union fields reprOpts isPhantomPinned =>
    if reprOpts.reprAlgo == .Simd then
      throw "out-of-scope: simd: repr(simd) union is not supported in MiniRust"
    buildUnion? T fields reprOpts isPhantomPinned
  | .enum variants reprOpts isPhantomPinned _ =>
    if reprOpts.reprAlgo == .Simd then
      throw "out-of-scope: simd: repr(simd) is not supported on enums"
    let discTy := defaultEnumDiscTy T reprOpts discTyOpt
    let minAlign ← match reprOpts.alignModif with
      | none => pure 1
      | some (.Align a) =>
        if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
        pure a
      | some (.Pack _) => throw "repr(packed) is invalid on enums"
    let inhabVariants := variants.filter fun (_, fs) => fs.all (fun sf => tyLayoutInhabited sf.ty)
    match variants with
    | [] =>
      let al0 ← mkAlign? minAlign
      let ty : Ty := .Enum SpecMap.empty discTy .Invalid Size.ZERO al0
      return {
        ty
        pointee := {
          layout := .Sized Size.ZERO al0
          inhabited := false
          unsafe_cells := .Sized []
          freeze := true
          unpin := !isPhantomPinned
        }
      }
    | _ =>
      let uninhabAll1Zst := variants.all fun (_, fs) =>
        fs.all (fun sf => tyLayoutInhabited sf.ty) ||
        fs.all (fun sf => sizedLayoutOf? T sf.ty == some (0, 1))
      if let some (uDisc, uFs, pDisc, pFs, nOff, nIntTy, nVal, pSz, pAl) := findSingleNicheNpoEnumPair? T variants then
        buildNpoEnum? T variants uDisc uFs pDisc pFs nOff nIntTy pSz pAl minAlign discTy isPhantomPinned nVal
      else if inhabVariants.isEmpty || (inhabVariants.length == 1 && uninhabAll1Zst) then
        let mut accAl := minAlign
        let mut maxEnd := 0
        let mut perVar : List (Int × List ResolvedTy × List (Offset × Ty)) := []
        for (disc, vFields) in variants do
          let mut fsas : List (Nat × Nat) := []
          for sf in vFields do
            let some sa := sizedLayoutOf? T sf.ty
              | throw s!"expected sized enum variant field {repr sf.ty}"
            fsas := fsas ++ [sa]
          let (offs, cursor, varAl) := reprCFields none 0 1 fsas
          let vSized := (offs.zip vFields).map fun (o, sf) => (⟨o⟩, sf.ty)
          accAl := max accAl varAl
          maxEnd := max maxEnd cursor
          perVar := perVar ++ [(disc, vFields, vSized)]
        let sz : Size := ⟨alignUp maxEnd accAl⟩
        let al ← mkAlign? accAl
        let mut vmap : SpecMap Int Variant := SpecMap.empty
        for (disc, _, vSized) in perVar do
          let vty : Ty := .Tuple vSized { «end» := sz, align := al, packed_align := none } none
          vmap := (vmap.insert disc { ty := vty, tagger := SpecMap.empty }).2
        let disc := match inhabVariants with
          | [(liveDisc, _)] => Discriminator.Known liveDisc
          | _ => Discriminator.Invalid
        let ty : Ty := .Enum vmap discTy disc sz al
        let singleLive? := match disc with
          | .Known liveDisc => (perVar.find? (·.1 == liveDisc)).map fun (_, vf, vs) => (vs, vf)
          | _ => none
        let pi := buildEnumPointee variants singleLive? sz al isPhantomPinned
        return { ty, pointee := pi }
      else
        buildReprPrimEnum? T variants minAlign discTy discTy isPhantomPinned
  | .opaque _ _ => throw "cannot synthesize layout for opaque ADT without rustc layout"

@[nospecialize] private def layoutFieldsSortedByAlign (T : Type) [Target T]
    (packed? : Option Nat) (startOff startAl : Nat) (vFields : List ResolvedTy) :
    Option (List (Offset × Ty) × Nat × Nat) := do
  let indexed ← vFields.zipIdx.mapM fun (rf, idx) => do
    let (sz, al) ← sizedLayoutOf? T rf.ty
    let effAl := effAlign packed? al
    let hasNiche := (singleNicheOf? T rf.ty).isSome
    return (idx, rf, sz, effAl, hasNiche)
  let sorted := indexed.toArray.qsort fun a b =>
    let (_, _, _, alA, nA) := a
    let (_, _, _, alB, nB) := b
    if alA != alB then alA > alB
    else if nA != nB then nA && !nB
    else a.1 < b.1
  let mut cursor := startOff
  let mut accAl := startAl
  let mut offMap : Array (Nat × Offset × Ty) := #[]
  for (origIdx, rf, sz, effAl, _) in sorted do
    let off := alignUp cursor effAl
    cursor := off + sz
    accAl := max accAl effAl
    offMap := offMap.push (origIdx, ⟨off⟩, rf.ty)
  let ordered := (offMap.qsort (fun a b => a.1 < b.1)).toList.map fun (_, off, ty) => (off, ty)
  return (ordered, cursor, accAl)

@[nospecialize] private def reconstructFromPointeeEntry? (T : Type) [Target T] (prog : Program)
    (spec : AdtReprSpec) (poe : OracleEntry) (targetPi : PointeeInfo)
    (rawU rawUU : Bool) (discTyOpt : Option IntType) (cEnumMinBytes : Nat) :
    Option ResolvedTy :=
  if targetPi.unpin != (rawU && rawUU) then none
  else
    let mkCand (ty : Ty) : Option ResolvedTy :=
      let cand : ResolvedTy := {
        ty, pointee := targetPi, rawUnpin? := some rawU, rawUnsafeUnpin? := some rawUU
      }
      match checkAdtHasRepr T prog spec cand cEnumMinBytes with
      | .ok () => some cand
      | .error _ => none
    match spec with
    | .struct fields reprOpts _ _ _ =>
      if reprOpts.reprAlgo != .Rust || reprOpts.transparent then none
      else
        let (specSized, specUnsized) := splitStructFields fields
        let packed? : Option Align := match reprOpts.alignModif with
          | some (.Pack p) => (mkAlign? p).toOption
          | _ => none
        let packedNat? : Option Nat := match reprOpts.alignModif with
          | some (.Pack p) => some p
          | _ => none
        let minAl : Nat := match reprOpts.alignModif with
          | some (.Align a) => a
          | _ => 1
        let tryOffsets : Option ResolvedTy :=
          match poe.pointeeFieldOffsets?, targetPi.layout, specUnsized with
          | some offs, .Sized tSz tAl, none =>
            if offs.length == specSized.length then
              let sizedFields := (offs.zip specSized).map fun (o, rf) => (⟨o⟩, rf.ty)
              mkCand (.Tuple sizedFields { «end» := tSz, align := tAl, packed_align := packed? } none)
            else none
          | some offs, .Tuple tHead _, some u =>
            if offs.length == specSized.length + 1 then
              let sizedFields := (offs.dropLast.zip specSized).map fun (o, rf) => (⟨o⟩, rf.ty)
              mkCand (.Tuple sizedFields tHead (some u.ty))
            else none
          | _, _, _ => none
        tryOffsets <|> (do
          let (.Sized tSz tAl, none) := (targetPi.layout, specUnsized) | none
          let trySortedWith (cellOrder : Option Bool) := do
            let indexed ← specSized.zipIdx.mapM fun (rf, idx) => do
              let (sz, al) ← sizedLayoutOf? T rf.ty
              let effAl := effAlign packedNat? al
              let hasNiche := (singleNicheOf? T rf.ty).isSome
              let hasCell := match rf.pointee.unsafe_cells with
                | .Sized cs => !cs.isEmpty
                | _ => !rf.pointee.freeze
              return (idx, rf, sz, effAl, hasNiche, hasCell)
            let sorted := indexed.toArray.qsort fun a b =>
              let (_, _, _, alA, nA, cA) := a
              let (_, _, _, alB, nB, cB) := b
              if alA != alB then alA > alB
              else if nA != nB then nA && !nB
              else match cellOrder with
                | some true => if cA != cB then cA && !cB else a.1 < b.1
                | some false => if cA != cB then !cA && cB else a.1 < b.1
                | none => a.1 < b.1
            let mut cursor := 0
            let mut accAl := minAl
            let mut offMap : Array (Nat × Offset × Ty) := #[]
            for (origIdx, rf, sz, effAl, _, _) in sorted do
              let off := alignUp cursor effAl
              cursor := off + sz
              accAl := max accAl effAl
              offMap := offMap.push (origIdx, ⟨off⟩, rf.ty)
            let sizedFields := (offMap.qsort (fun a b => a.1 < b.1)).toList.map fun (_, off, ty) => (off, ty)
            if cursor <= tSz.bytes.toNat && tAl.bytes.toNat >= accAl &&
                tSz.bytes.toNat % tAl.bytes.toNat == 0 then
              mkCand (.Tuple sizedFields { «end» := tSz, align := tAl, packed_align := packed? } none)
            else none
          let trySeq := do
            let fsas ← specSized.mapM fun sf => sizedLayoutOf? T sf.ty
            let (offs, cursor, compAl) := reprCFields packedNat? 0 minAl fsas
            if cursor <= tSz.bytes.toNat && tAl.bytes.toNat >= compAl &&
                tSz.bytes.toNat % tAl.bytes.toNat == 0 then
              let sizedFields := (offs.zip specSized).map fun (o, rf) => (⟨o⟩, rf.ty)
              mkCand (.Tuple sizedFields { «end» := tSz, align := tAl, packed_align := packed? } none)
            else none
          trySortedWith none <|> trySeq <|> trySortedWith (some false) <|> trySortedWith (some true))
    | .enum variants reprOpts _ _ =>
      if reprOpts.reprAlgo != .Rust || reprOpts.transparent || reprOpts.explicitDiscrType.isSome then none
      else match targetPi.layout with
      | .Sized tSz tAl =>
        let discTy := defaultEnumDiscTy T reprOpts discTyOpt
        let minAl : Nat := match reprOpts.alignModif with
          | some (.Align a) => a
          | _ => 1
        let inhabVariants := variants.filter fun (_, fs) => fs.all (fun sf => tyLayoutInhabited sf.ty)
        -- 1. Try 2-variant single-niche NPO (with alignment-sorted multi-field payload support).
        let tryNpo : Option ResolvedTy := match variants with
          | [(d0, fs0), (d1, fs1)] =>
            let tryOrder (uDisc : Int) (uFs : List ResolvedTy) (pDisc : Int) (pFs : List ResolvedTy) :
                Option ResolvedTy := do
              if !(uFs.all (fun sf => tyLayoutInhabited sf.ty) &&
                   pFs.all (fun sf => tyLayoutInhabited sf.ty)) then none
              let uAll1Zst := uFs.all (fun sf => sizedLayoutOf? T sf.ty == some (0, 1))
              let (pSized, cursor, pAl) ← layoutFieldsSortedByAlign T none 0 1 pFs
              if cursor > tSz.bytes.toNat || tAl.bytes.toNat < max minAl pAl ||
                  tSz.bytes.toNat % tAl.bytes.toNat != 0 then none
              let pVty : Ty := .Tuple pSized { «end» := tSz, align := tAl, packed_align := none } none
              (pSized.zip pFs).findSome? fun ((fOff, fTy), sf) => do
                let (nOff, nIntTy, nVal, _, _) ← singleNicheOf? T fTy
                let .Sized cells := sf.pointee.unsafe_cells | none
                let absOff := fOff.bytes.toNat + nOff
                let nSz := nIntTy.size.bytes.toNat
                let overlapsCell := cells.any fun (cOff, cSz) =>
                  let cs := cOff.bytes.toNat
                  let cl := cSz.bytes.toNat
                  cl > 0 && absOff < cs + cl && cs < absOff + nSz
                if overlapsCell then none
                else
                  let tryUSized (uSized : List (Offset × Ty)) : Option ResolvedTy := do
                    let uVty : Ty := .Tuple uSized { «end» := tSz, align := tAl, packed_align := none } none
                    let uTagger : SpecMap Offset (IntType × Int) :=
                      (SpecMap.empty.insert ⟨absOff⟩ (nIntTy, nVal)).2
                    let vmap : SpecMap Int Variant :=
                      (((SpecMap.empty : SpecMap Int Variant).insert uDisc { ty := uVty, tagger := uTagger }).2.insert
                        pDisc { ty := pVty, tagger := SpecMap.empty }).2
                    let discr : Discriminator :=
                      .Branch ⟨absOff⟩ nIntTy (.Known pDisc)
                        ((SpecMap.empty.insert (nVal, nVal + 1) (.Known uDisc)).2)
                    mkCand (.Enum vmap discTy discr tSz tAl)
                  if uAll1Zst then
                    tryUSized (uFs.map fun sf => (Size.ZERO, sf.ty))
                  else
                    let afterHit := do
                      let (uSizedAfter, uEndAfter, uAlAfter) ← layoutFieldsSortedByAlign T none (absOff + nSz) 1 uFs
                      if uEndAfter <= tSz.bytes.toNat && tAl.bytes.toNat >= max minAl uAlAfter then
                        tryUSized uSizedAfter
                      else none
                    let beforeHit := do
                      let (uSizedBefore, uEndBefore, uAlBefore) ← layoutFieldsSortedByAlign T none 0 1 uFs
                      if uEndBefore <= absOff && tAl.bytes.toNat >= max minAl uAlBefore then
                        tryUSized uSizedBefore
                      else none
                    afterHit <|> beforeHit
            tryOrder d0 fs0 d1 fs1 <|> tryOrder d1 fs1 d0 fs0
          | _ => none
        -- 2. Try tagless `Variants::Single` (0 or 1 inhabited variants, using recorded offsets or align-sorted/seq).
        let trySingle : Option ResolvedTy :=
          if inhabVariants.length > 1 then none
          else
            let tryPerVar (layoutVar : Int → List ResolvedTy → Option (List (Offset × Ty) × Nat × Nat)) :
                Option ResolvedTy := do
              let mut accAl := minAl
              let mut maxEnd := 0
              let mut vmap : SpecMap Int Variant := SpecMap.empty
              for (disc, vFs) in variants do
                let (vSized, cursor, vAl) ← layoutVar disc vFs
                accAl := max accAl vAl
                maxEnd := max maxEnd cursor
                let vty : Ty := .Tuple vSized { «end» := tSz, align := tAl, packed_align := none } none
                vmap := (vmap.insert disc { ty := vty, tagger := SpecMap.empty }).2
              if maxEnd > tSz.bytes.toNat || tAl.bytes.toNat < accAl ||
                  tSz.bytes.toNat % tAl.bytes.toNat != 0 then none
              let disc := match inhabVariants with
                | [(liveDisc, _)] => Discriminator.Known liveDisc
                | _ => Discriminator.Invalid
              mkCand (.Enum vmap discTy disc tSz tAl)
            let tryRecorded := match poe.pointeeFieldOffsets?, inhabVariants with
              | some offs, [(liveDisc, _)] =>
                tryPerVar fun disc vFs =>
                  if disc == liveDisc && offs.length == vFs.length then do
                    let mut maxEnd := 0
                    let mut accAl := 1
                    let mut vs : List (Offset × Ty) := []
                    for (o, sf) in offs.zip vFs do
                      let (sz, al) ← sizedLayoutOf? T sf.ty
                      maxEnd := max maxEnd (o + sz)
                      accAl := max accAl al
                      vs := vs ++ [(⟨o⟩, sf.ty)]
                    return (vs, maxEnd, accAl)
                  else layoutFieldsSortedByAlign T none 0 1 vFs
              | _, _ => none
            tryRecorded <|>
              tryPerVar (fun _ vFs => layoutFieldsSortedByAlign T none 0 1 vFs) <|>
              tryPerVar (fun _ vFs => do
                let fsas ← vFs.mapM fun sf => sizedLayoutOf? T sf.ty
                let (offs, cursor, vAl) := reprCFields none 0 1 fsas
                return ((offs.zip vFs).map fun (o, sf) => (⟨o⟩, sf.ty), cursor, vAl))
        -- 3. Try tagged multi-variant enum (tag before fields or tag after align-sorted fields).
        let tryTagged : Option ResolvedTy :=
          let tagCands : List IntType := [
            { signed := .Unsigned, size := ⟨1⟩ },
            { signed := .Unsigned, size := ⟨2⟩ },
            { signed := .Unsigned, size := ⟨4⟩ },
            { signed := .Unsigned, size := ⟨8⟩ },
            discTy,
            { signed := .Signed, size := ⟨1⟩ },
            { signed := .Signed, size := ⟨2⟩ },
            { signed := .Signed, size := ⟨4⟩ },
            { signed := .Signed, size := ⟨8⟩ }
          ]
          tagCands.findSome? fun tagTy => do
            let tagAl ← tagTy.align? T
            let tagSz := tagTy.size.bytes.toNat
            let tagAlN := tagAl.bytes.toNat
            let tryTagHead : Option ResolvedTy := do
              let mut accAl := max minAl tagAlN
              let mut maxEnd := tagSz
              let mut vmap : SpecMap Int Variant := SpecMap.empty
              let mut inhabDiscs : List Int := []
              for (disc, vFs) in variants do
                let (vSized, cursor, vAl) ← layoutFieldsSortedByAlign T none tagSz tagAlN vFs
                accAl := max accAl vAl
                maxEnd := max maxEnd cursor
                let vty : Ty := .Tuple vSized { «end» := tSz, align := tAl, packed_align := none } none
                let vLayoutInhab := vFs.all (fun sf => tyLayoutInhabited sf.ty)
                let tagger := if vLayoutInhab then (SpecMap.empty.insert Size.ZERO (tagTy, disc)).2 else SpecMap.empty
                if vLayoutInhab then inhabDiscs := inhabDiscs ++ [disc]
                vmap := (vmap.insert disc { ty := vty, tagger }).2
              if maxEnd > tSz.bytes.toNat || tAl.bytes.toNat < accAl ||
                  tSz.bytes.toNat % tAl.bytes.toNat != 0 then none
              let discriminator := buildTaggedDiscriminator tagTy inhabDiscs
              mkCand (.Enum vmap discTy discriminator tSz tAl)
            let tryTagTail : Option ResolvedTy := do
              let mut maxCursor := 0
              let mut maxPayloadAl := max minAl tagAlN
              let mut perVar : List (Int × List ResolvedTy × List (Offset × Ty)) := []
              for (disc, vFs) in variants do
                let (vSized, cursor, vAl) ← layoutFieldsSortedByAlign T none 0 1 vFs
                maxCursor := max maxCursor cursor
                maxPayloadAl := max maxPayloadAl vAl
                perVar := perVar ++ [(disc, vFs, vSized)]
              let tagOff := alignUp maxCursor tagAlN
              let maxEnd := tagOff + tagSz
              if maxEnd > tSz.bytes.toNat || tAl.bytes.toNat < maxPayloadAl ||
                  tSz.bytes.toNat % tAl.bytes.toNat != 0 then none
              let mut vmap : SpecMap Int Variant := SpecMap.empty
              let mut inhabDiscs : List Int := []
              for (disc, vFs, vSized) in perVar do
                let vty : Ty := .Tuple vSized { «end» := tSz, align := tAl, packed_align := none } none
                let vLayoutInhab := vFs.all (fun sf => tyLayoutInhabited sf.ty)
                let tagger := if vLayoutInhab then (SpecMap.empty.insert ⟨tagOff⟩ (tagTy, disc)).2 else SpecMap.empty
                if vLayoutInhab then inhabDiscs := inhabDiscs ++ [disc]
                vmap := (vmap.insert disc { ty := vty, tagger }).2
              let cmap := inhabDiscs.foldl (fun (m : SpecMap (Int × Int) Discriminator) d =>
                (m.insert (d, d + 1) (.Known d)).2) SpecMap.empty
              let discriminator : Discriminator := .Branch ⟨tagOff⟩ tagTy .Invalid cmap
              mkCand (.Enum vmap discTy discriminator tSz tAl)
            tryTagHead <|> tryTagTail
        tryNpo <|> trySingle <|> tryTagged
      | _ => none
    | _ => none

/-- Resolve a missing (non-`rustc`-fixed) ADT instantiation via Tier 2 (deterministic repr)
    then Tier 3 (`clientOracle`, or canonical `HasRepr`-valid synthesis), verifying every
    produced layout with `checkAdtHasRepr`. -/
@[nospecialize] def resolveMissingAdt? (T : Type) [Target T] (prog : Program)
    (clientOracle : LayoutOracle) (adt : PolyAdtDecl)
    (rTys : List ResolvedTy) (mConsts : List Int)
    (rTraits : List ResolvedTraitRef := [])
    (resolveField : MonoEnv → PolyTyId → Except String ResolvedTy)
    (cEnumMinBytes : Nat := 4)
    (rTraitParents : List TraitParentWitness := [])
    (targetPoEntry? : Option OracleEntry := none)
    (embeddedTy? : Option Ty := none) :
    Except String ResolvedTy := do
  let isPhantomPinned := adt.isPhantomPinned
  let isUnsafePinned := adt.isUnsafePinned
  let isPinnedLeaf := isPhantomPinned || isUnsafePinned
  let isUnsafeWrapper := adt.isUnsafeCell || isUnsafePinned
  let isUnit := adt.name == "Tuple0" || adt.name == "()"
  if isUnsafeWrapper && matchesKindOpaque adt.kind then
    let some inner := rTys.head?
      | throw s!"UnsafeCell/UnsafePinned (#{adt.id}) missing type argument"
    let r ← buildTransparentTuple? T [inner] { transparent := true } true isPinnedLeaf
    let (rawU, rawUU) :=
      if isUnsafePinned then (false, false)
      else (inner.isRawUnpin, inner.isRawUnsafeUnpin)
    let r' : ResolvedTy := { r with
      pointee := { r.pointee with unpin := rawU && rawUU }
      rawUnpin? := some rawU
      rawUnsafeUnpin? := some rawUU }
    checkAdtHasRepr T prog (.struct [inner] { transparent := true } true isPinnedLeaf false) r' cEnumMinBytes
    return r'
  let env : MonoEnv := {
    tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits,
    traitArgParents := rTraitParents
  }
  let spec : AdtReprSpec ← match adt.kind with
    | .Struct fields =>
      pure (.struct (← fields.mapM (resolveField env)) adt.repr isUnsafeWrapper isPhantomPinned isUnit)
    | .Union fields =>
      pure (.union (← fields.mapM (resolveField env)) adt.repr isPhantomPinned)
    | .Enum variants =>
      let rVars ← variants.mapM fun (_, disc, fs) => do
        return (disc, ← fs.mapM (resolveField env))
      pure (.enum rVars adt.repr isPhantomPinned adt.enumDiscrTy)
    | .Opaque | .Alias _ =>
      throw s!"cannot synthesize layout for opaque/alias Adt `{adt.name}` (#{adt.id})"
  let structuralRawUnpin : Bool := match spec with
    | .struct fields _ _ _ _ => !isPinnedLeaf && fields.all (·.isRawUnpin)
    | .union fields _ _ => !isPinnedLeaf && fields.all (·.isRawUnpin)
    | .enum variants _ _ _ => !isPinnedLeaf && variants.all fun (_, fs) => fs.all (·.isRawUnpin)
    | .opaque _ _ => !isPinnedLeaf
  let structuralRawUnsafeUnpin : Bool := match spec with
    | .struct fields _ _ _ _ => !isPinnedLeaf && fields.all (·.isRawUnsafeUnpin)
    | .union fields _ _ => !isPinnedLeaf && fields.all (·.isRawUnsafeUnpin)
    | .enum variants _ _ _ => !isPinnedLeaf && variants.all fun (_, fs) => fs.all (·.isRawUnsafeUnpin)
    | .opaque _ _ => !isPinnedLeaf
  let evalMarkerRule (rule : PolyUnpinRule) (structural : Bool)
      (getVar : ResolvedTy → Bool) (traitName : String) : Except String Bool :=
    match evalMarkerRule? rule rTys (some structural) getVar with
    | some b => return b
    | none =>
      throw s!"out-of-scope: complex-unpin-impl: cannot determine {traitName} for `{adt.name}` (#{adt.id}) without rustc oracle"
  let expectedRawUnpin? : Except String Bool :=
    evalMarkerRule adt.unpinRule structuralRawUnpin ResolvedTy.isRawUnpin "Unpin"
  let expectedRawUnsafeUnpin? : Except String Bool :=
    evalMarkerRule adt.unsafeUnpinRule structuralRawUnsafeUnpin ResolvedTy.isRawUnsafeUnpin "UnsafeUnpin"
  let applyUnpinRule (r : ResolvedTy) : Except String ResolvedTy := do
    let rawU ← expectedRawUnpin?
    let rawUU ← expectedRawUnsafeUnpin?
    return { r with
      pointee := { r.pointee with unpin := rawU && rawUU }
      rawUnpin? := some rawU
      rawUnsafeUnpin? := some rawUU }
  match ← computeDeterministicLayout? T spec adt.enumDiscrTy cEnumMinBytes with
  | some det =>
    let det' ← applyUnpinRule det
    checkAdtHasRepr T prog spec det' cEnumMinBytes
    return det'
  | none =>
    let mTys := rTys.map (·.ty)
    let mPts := rTys.map (·.pointee)
    let mPo := rTys.map (·.isPointeeOnly)
    let mNt := normNicheTrees (rTys.map (·.nicheTree))
    let mDa := normDynAssocs (rTys.map (·.dynAssocs))
    let mDaArgKeys := normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys))
    let mDaValKeys := rTys.map (·.dynAssocValKeys)
    let mNomKeys := rTys.map (·.nominalKey)
    let mRawMarkers := normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)
    let clientLk := clientOracle.lookup? adt.id mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers
    let clientHit? ← match clientLk with
      | some ce =>
        if ce.pointeeOnly then
          pure none
        else
          match ce.pointeeInfo with
          | none => pure none
          | some pi =>
            let rawU ← expectedRawUnpin?
            let rawUU ← expectedRawUnsafeUnpin?
            let expUnpin := rawU && rawUU
            let targetOk := match targetPoEntry?.bind (·.pointeeInfo) with
              | some tPi => pi == tPi
              | none => true
            if pi.unpin != expUnpin || !targetOk then
              pure none
            else
              let r : ResolvedTy := { ty := ce.monoTy, pointee := pi, rawUnpin? := some rawU, rawUnsafeUnpin? := some rawUU }
              match checkAdtHasRepr T prog spec r cEnumMinBytes with
              | .ok () => pure (some r)
              | .error _ => pure none
      | none => pure none
    match clientHit? with
    | some r => return r
    | none =>
      let embeddedHit? ← match embeddedTy? with
        | none => pure none
        | some eTy =>
          let rawU ← expectedRawUnpin?
          let rawUU ← expectedRawUnsafeUnpin?
          let expUnpin := rawU && rawUU
          let piOpt : Option PointeeInfo := match spec, eTy with
            | .struct fields _ isUC isPP _, .Tuple sizedFields _ _ =>
              let (specSized, specUnsized) := splitStructFields fields
              (structPointeeInfo? T eTy specSized specUnsized sizedFields isUC isPP).toOption
            | .union fields _ isPP, .Union _ _ sz al =>
              let frz := fields.all (·.pointee.freeze)
              some {
                layout := .Sized sz al
                inhabited := true
                unsafe_cells := .Sized (if frz || sz.raw == 0 then [] else [(Size.ZERO, sz)])
                freeze := frz
                unpin := if isPP then false else fields.all (·.pointee.unpin)
              }
            | .enum variants _ isPP _, .Enum vmap _ disc sz al =>
              let singleLive? := match disc with
                | .Known d =>
                  match vmap.get d, variants.find? (·.1 == d) with
                  | some v, some (_, specFs) =>
                    if v.tagger.entries.isEmpty then
                      match v.ty with
                      | .Tuple vSized _ none => some (vSized, specFs)
                      | _ => none
                    else none
                  | _, _ => none
                | _ => none
              some (buildEnumPointee variants singleLive? sz al isPP)
            | _, _ => none
          match piOpt with
          | none => pure none
          | some pi =>
            let targetOk := match targetPoEntry?.bind (·.pointeeInfo) with
              | some tPi => pi == tPi
              | none => true
            if pi.unpin != expUnpin || !targetOk then pure none
            else
              let r : ResolvedTy := { ty := eTy, pointee := pi, rawUnpin? := some rawU, rawUnsafeUnpin? := some rawUU }
              match checkAdtHasRepr T prog spec r cEnumMinBytes with
              | .ok () => pure (some r)
              | .error _ => pure none
      match embeddedHit? with
      | some r => return r
      | none =>
        let effTargetPo? : Option OracleEntry := targetPoEntry?.orElse fun _ =>
          match clientLk with
          | some ce => if ce.pointeeOnly then some ce else none
          | none => none
        let poReconstructed? ← match effTargetPo? with
          | some poe =>
            match poe.pointeeInfo with
            | some tPi =>
              let rawU ← expectedRawUnpin?
              let rawUU ← expectedRawUnsafeUnpin?
              pure (reconstructFromPointeeEntry? T prog spec poe tPi rawU rawUU adt.enumDiscrTy cEnumMinBytes)
            | none => pure none
          | none => pure none
        match poReconstructed? with
        | some r => return r
        | none =>
          let syn ← synthesizeFallbackLayout? T spec adt.enumDiscrTy
          let syn' ← applyUnpinRule syn
          checkAdtHasRepr T prog spec syn' cEnumMinBytes
          return syn'
where
  matchesKindOpaque : PolyAdtKind → Bool
    | .Opaque => true
    | _ => false

/-! ## Demand-Driven Oracle Completion Across Reachable Functions -/

private def findAdtDecl? (bundle : PolyBundle) (id : Nat) : Except String PolyAdtDecl :=
  match bundle.adts.find? (·.id == id) with
  | some a => return a
  | none => throw s!"missing PolyAdtDecl {id}"

private def findPolyFun? (bundle : PolyBundle) (id : Nat) : Except String PolyFunction :=
  match bundle.functions.find? (·.id == id) with
  | some f => return f
  | none => throw (bundle.formatMissingFunError id)

private def findImpl? (bundle : PolyBundle) (id : Nat) : Except String PolyTraitImpl :=
  match bundle.traitImpls.find? (·.id == id) with
  | some ti => return ti
  | none => throw s!"missing PolyTraitImpl {id}"

private def getPolyTyDef? (bundle : PolyBundle) (id : PolyTyId) : Except String PolyTyDef :=
  if h : id < bundle.polyTypes.size then return bundle.polyTypes[id]
  else throw s!"invalid PolyTyId {id}"

private def getTraitRef? (bundle : PolyBundle) (id : TraitRefId) : Except String PolyTraitRefDef :=
  if h : id < bundle.traitRefs.size then return bundle.traitRefs[id]
  else throw s!"invalid TraitRefId {id}"

private abbrev AdtKey := Nat × List ResolvedTy × List Int × List ResolvedTraitRef

private def upsertOracleEntry (b : PolyBundle) (e : OracleEntry) : PolyBundle :=
  let same (cur : OracleEntry) : Bool :=
    cur.matchesKey e.declId e.typeArgs e.constArgs e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers ||
    (!e.pointeeOnly && cur.pointeeOnly && !cur.isCycleStub &&
      cur.matchesKeyDestructCompat e.declId e.typeArgs e.constArgs e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers)
  let entries :=
    if b.oracle.entries.any same then
      (b.oracle.entries.filter (!same ·)) ++ [e]
    else
      b.oracle.entries ++ [e]
  { b with oracle := { entries } }

private def nominalKeyMentionsExact (nk target : NominalTyKey) (fuel : Nat := 24) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if nk == target then true
    else match nk with
      | .ref _ p | .box p none | .nonNull p | .dynMetadata p
      | .ptrMetadata p | .array p _ | .slice p | .pattern p _ =>
        nominalKeyMentionsExact p target fuel'
      | .box p (some a) =>
        nominalKeyMentionsExact p target fuel' || nominalKeyMentionsExact a target fuel'
      | .adt _ args _ =>
        args.any (nominalKeyMentionsExact · target fuel')
      | _ => false
termination_by structural fuel

private def collectEmbeddedPtrPointees (ty : Ty) (nk : NominalTyKey) (fuel : Nat) :
    List (Nat × List NominalTyKey × List Int × PointeeInfo) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    match ty, nk with
    | .Ptr (.Ref _ ipi), .ref _ (.adt dId subNoms subConsts) =>
      [(dId, subNoms, subConsts, ipi)]
    | .Ptr (.Box ipi), .box (.adt dId subNoms subConsts) _ =>
      [(dId, subNoms, subConsts, ipi)]
    | .Ptr (.Box ipi), .adt _ (.adt dId subNoms subConsts :: _) _ =>
      [(dId, subNoms, subConsts, ipi)]
    | .Tuple sfs _ u?, .adt _ subNoms _ =>
      let fTys := sfs.map Prod.snd ++ u?.toList
      (fTys.zip subNoms).flatMap fun (ft, fnk) =>
        collectEmbeddedPtrPointees ft fnk fuel'
    | .Array ety _, .array enk _ =>
      collectEmbeddedPtrPointees ety enk fuel'
    | .Slice ety, .slice enk =>
      collectEmbeddedPtrPointees ety enk fuel'
    | .PatternedPrim bt _, .pattern enk _ =>
      collectEmbeddedPtrPointees bt enk fuel'
    | _, .pattern enk none =>
      collectEmbeddedPtrPointees ty enk fuel'
    | _, _ => []
termination_by structural fuel

private def mkNomKeyStubEnv (noms : List NominalTyKey) (consts : List Int) : MonoEnv :=
  { tyArgs := noms.map fun nk =>
      { ty := .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none
        pointee := { layout := .Sized Size.ZERO Align.ONE, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
        nominalKey := nk }
    constArgs := consts
    traitArgs := [] }

mutual
  private def collectHintsFromTyAndAdt (T : Type) [Target T] (bundle : PolyBundle)
      (adt : PolyAdtDecl) (env : MonoEnv) (ty : Ty) (fuel : Nat) :
      List (Nat × List NominalTyKey × List Int × PointeeInfo) ×
      List (Nat × List NominalTyKey × List Int × Ty) :=
    match fuel with
    | 0 => ([], [])
    | fuel' + 1 =>
      match adt.kind, ty with
      | .Struct fs, .Tuple sfs _ u? =>
        let fTys := sfs.map Prod.snd ++ u?.toList
        (fTys.zip fs).foldl (fun (ps, ts) (ft, fid) =>
          let (p1, t1) := collectHintsFromTyAndPoly T bundle env ft fid fuel'
          (ps ++ p1, ts ++ t1)) ([], [])
      | .Union fs, .Union ufs _ _ _ =>
        ((ufs.map Prod.snd).zip fs).foldl (fun (ps, ts) (ft, fid) =>
          let (p1, t1) := collectHintsFromTyAndPoly T bundle env ft fid fuel'
          (ps ++ p1, ts ++ t1)) ([], [])
      | .Enum vs, .Enum vmap _ _ _ _ =>
        vs.foldl (fun (ps, ts) (_, disc, fs) =>
          match vmap.get disc with
          | some var =>
            match var.ty with
            | .Tuple vSized _ none =>
              ((vSized.map Prod.snd).zip fs).foldl (fun (ps0, ts0) (ft, fid) =>
                let (p1, t1) := collectHintsFromTyAndPoly T bundle env ft fid fuel'
                (ps0 ++ p1, ts0 ++ t1)) (ps, ts)
            | _ => (ps, ts)
          | none => (ps, ts)) ([], [])
      | _, _ => ([], [])
  termination_by structural fuel

  private def collectHintsFromTyAndPoly (T : Type) [Target T] (bundle : PolyBundle)
      (env : MonoEnv) (ty : Ty) (pid : PolyTyId) (fuel : Nat) :
      List (Nat × List NominalTyKey × List Int × PointeeInfo) ×
      List (Nat × List NominalTyKey × List Int × Ty) :=
    match fuel with
    | 0 => ([], [])
    | fuel' + 1 =>
      match bundle.polyTypes[pid]? with
      | none => ([], [])
      | some (.Ref _ ptId) =>
        match ty with
        | .Ptr (.Ref _ ipi) =>
          match evalPolyNominalTyKey T bundle env ptId 24 with
          | .adt dId subNoms subConsts => ([(dId, subNoms, subConsts, ipi)], [])
          | _ => ([], [])
        | _ => ([], [])
      | some (.Box ptId _) =>
        match ty with
        | .Ptr (.Box ipi) =>
          match evalPolyNominalTyKey T bundle env ptId 24 with
          | .adt dId subNoms subConsts => ([(dId, subNoms, subConsts, ipi)], [])
          | _ => ([], [])
        | _ => ([], [])
      | some (.Array elemId _) =>
        match ty with
        | .Array ety _ => collectHintsFromTyAndPoly T bundle env ety elemId fuel'
        | _ => ([], [])
      | some (.Slice elemId) =>
        match ty with
        | .Slice ety => collectHintsFromTyAndPoly T bundle env ety elemId fuel'
        | _ => ([], [])
      | some (.Pattern baseId _) =>
        match ty with
        | .PatternedPrim bt _ => collectHintsFromTyAndPoly T bundle env bt baseId fuel'
        | _ => collectHintsFromTyAndPoly T bundle env ty baseId fuel'
      | some (.Adt dId subTArgs subCArgs _) =>
        match bundle.adts.find? (·.id == dId) with
        | none => ([], [])
        | some subAdt =>
          let subNoms := subTArgs.map (evalPolyNominalTyKey T bundle env · 24)
          match subCArgs.mapM (fun c => (resolveConstInt? T bundle env c).toOption) with
          | none => ([], [])
          | some subConsts =>
            match subAdt.kind with
            | .Alias inner =>
              collectHintsFromTyAndPoly T bundle (mkNomKeyStubEnv subNoms subConsts) ty inner fuel'
            | _ =>
              if subAdt.isBox then
                match ty, subTArgs[0]? with
                | .Ptr (.Box ipi), some ptId =>
                  match evalPolyNominalTyKey T bundle env ptId 24 with
                  | .adt pId pNoms pConsts => ([(pId, pNoms, pConsts, ipi)], [])
                  | _ => ([], [])
                | _, _ => ([], [])
              else if subAdt.isTuple then
                match ty with
                | .Tuple sfs _ u? =>
                  let fTys := sfs.map Prod.snd ++ u?.toList
                  (fTys.zip subTArgs).foldl (fun (ps, ts) (ft, fid) =>
                    let (p1, t1) := collectHintsFromTyAndPoly T bundle env ft fid fuel'
                    (ps ++ p1, ts ++ t1)) ([], [])
                | _ => ([], [])
              else if subAdt.isUnsafeCell || subAdt.isUnsafePinned then
                match ty, subTArgs[0]? with
                | .Tuple [(_, fty)] _ none, some innerId =>
                  collectHintsFromTyAndPoly T bundle env fty innerId fuel'
                | .Tuple _ _ (some uty), some innerId =>
                  collectHintsFromTyAndPoly T bundle env uty innerId fuel'
                | _, _ => ([], [])
              else
                let (ps, ts) := collectHintsFromTyAndAdt T bundle subAdt (mkNomKeyStubEnv subNoms subConsts) ty fuel'
                (ps, (dId, subNoms, subConsts, ty) :: ts)
      | _ => ([], [])
  termination_by structural fuel
end

private def findEmbeddedPtrPointeeInBundle? (T : Type) [Target T] (bundle : PolyBundle)
    (targetDeclId : Nat) (targetNoms : List NominalTyKey) (targetConsts : List Int) :
    Option PointeeInfo :=
  bundle.oracle.entries.findSome? fun oe =>
    if oe.isCycleStub || oe.isCycleScratch then none
    else
      let fromArgs := (oe.typeArgs.zip oe.typeArgNominalKeys).findSome? fun (ot, onk) =>
        (collectEmbeddedPtrPointees ot onk 24).findSome? fun (edId, edNoms, edConsts, epi) =>
          if edId == targetDeclId && edNoms == targetNoms && edConsts == targetConsts then some epi else none
      fromArgs.orElse fun _ =>
        if oe.pointeeOnly then none
        else match bundle.adts.find? (·.id == oe.declId) with
        | none => none
        | some oeAdt =>
          let (ps, _) := collectHintsFromTyAndAdt T bundle oeAdt (mkNomKeyStubEnv oe.typeArgNominalKeys oe.constArgs) oe.monoTy 16
          ps.findSome? fun (edId, edNoms, edConsts, epi) =>
            if edId == targetDeclId && edNoms == targetNoms && edConsts == targetConsts then some epi else none

private def findEmbeddedAdtTyInBundle? (T : Type) [Target T] (bundle : PolyBundle)
    (targetDeclId : Nat) (targetNoms : List NominalTyKey) (targetConsts : List Int) :
    Option Ty :=
  bundle.oracle.entries.findSome? fun oe =>
    if oe.isCycleStub || oe.isCycleScratch || oe.pointeeOnly then none
    else match bundle.adts.find? (·.id == oe.declId) with
    | none => none
    | some oeAdt =>
      let (_, ts) := collectHintsFromTyAndAdt T bundle oeAdt (mkNomKeyStubEnv oe.typeArgNominalKeys oe.constArgs) oe.monoTy 16
      ts.findSome? fun (edId, edNoms, edConsts, ety) =>
        if edId == targetDeclId && edNoms == targetNoms && edConsts == targetConsts then some ety else none

private def purgeStalePointeeWrappers (b : PolyBundle) (upgradedKey : NominalTyKey)
    (realPi? : Option PointeeInfo := none) : PolyBundle :=
  let upgradedDeclId? : Option Nat := match upgradedKey with
    | .adt dId _ _ => some dId
    | _ => none
  let isUpgradedSelf (cur : OracleEntry) : Bool :=
    match upgradedDeclId? with
    | some dId =>
      cur.declId == dId &&
      NominalTyKey.adt cur.declId cur.typeArgNominalKeys cur.constArgs == upgradedKey
    | none => false
  Id.run do
    let mut keptRev : List OracleEntry := []
    let mut purged : List (NominalTyKey × Ty × Bool) := []
    for cur in b.oracle.entries do
      if isUpgradedSelf cur then
        keptRev := cur :: keptRev
      else
        let stalePoArg := (cur.typeArgNominalKeys.zipIdx).any fun (nk, i) =>
          cur.typeArgPointeeOnly.getD i false && nominalKeyMentionsExact nk upgradedKey
        let staleEmb := match upgradedKey, realPi? with
          | .adt uDecl uNoms uConsts, some realPi =>
            (cur.typeArgs.zip cur.typeArgNominalKeys).any fun (ot, onk) =>
              (collectEmbeddedPtrPointees ot onk 24).any fun (edId, edNoms, edConsts, embPi) =>
                edId == uDecl && edNoms == uNoms && edConsts == uConsts && embPi != realPi
          | _, _ => false
        if stalePoArg || staleEmb then
          purged := (NominalTyKey.adt cur.declId cur.typeArgNominalKeys cur.constArgs, cur.monoTy, cur.pointeeOnly) :: purged
        else
          keptRev := cur :: keptRev
    let mut kept := keptRev.reverse
    for _ in [:b.oracle.entries.length + 1] do
      if purged.isEmpty then break
      let mut nextKeptRev : List OracleEntry := []
      let mut newPurged : List (NominalTyKey × Ty × Bool) := []
      for cur in kept do
        if isUpgradedSelf cur then
          nextKeptRev := cur :: nextKeptRev
        else
          let depStale := (cur.typeArgs.zipIdx).any fun (argTy, i) =>
            let argNk := cur.typeArgNominalKeys.getD i .unknown
            let argPo := cur.typeArgPointeeOnly.getD i false
            purged.any fun (pNk, pTy, pPo) =>
              (argNk == pNk && (argTy == pTy || (argPo && pPo))) ||
              (argPo && nominalKeyMentionsExact argNk pNk) ||
              ((collectEmbeddedPtrPointees argTy argNk 24).any fun (ed, en, ec, _) =>
                NominalTyKey.adt ed en ec == pNk)
          if depStale then
            newPurged := (NominalTyKey.adt cur.declId cur.typeArgNominalKeys cur.constArgs, cur.monoTy, cur.pointeeOnly) :: newPurged
          else
            nextKeptRev := cur :: nextKeptRev
      kept := nextKeptRev.reverse
      if newPurged.isEmpty then break
      purged := purged ++ newPurged
    return { b with oracle := { entries := kept } }

private def placeholderPointeeForMeta (mk : PointerMetaKind) : PointeeInfo × Ty :=
  match mk with
  | .None =>
    ({ layout := .Sized Size.ZERO Align.ONE
       inhabited := true
       unsafe_cells := .Sized []
       freeze := true
       unpin := true },
     .Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none)
  | .ElementCount =>
    ({ layout := .Slice Size.ZERO Align.ONE
       inhabited := true
       unsafe_cells := .Slice []
       freeze := true
       unpin := true },
     .Slice (.Tuple [] { «end» := Size.ZERO, align := Align.ONE, packed_align := none } none))
  | .VTablePointer tn =>
    ({ layout := .TraitObject tn
       inhabited := true
       unsafe_cells := .TraitObject
       freeze := false
       unpin := false },
     .TraitObject tn)

private def placeholderTyForLayout : LayoutStrategy → Ty
  | .Sized sz al => .Tuple [] { «end» := sz, align := al, packed_align := none } none
  | .Slice sz al =>
    .Slice (.Tuple [] { «end» := sz, align := al, packed_align := none } none)
  | .TraitObject tn => .TraitObject tn
  | .Tuple head tail =>
    .Tuple [] head (some (placeholderTyForLayout tail))

private def nkHasMissingAdtInBundle (b : PolyBundle) (nk : NominalTyKey) (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match nk with
    | .array elem _ | .slice elem | .pattern elem _ | .ref _ elem | .nonNull elem | .ptrMetadata elem =>
      nkHasMissingAdtInBundle b elem fuel'
    | .box pt alloc? =>
      nkHasMissingAdtInBundle b pt fuel' || (alloc?.map (nkHasMissingAdtInBundle b · fuel') |>.getD false)
    | .adt dId subNoms subConsts =>
      match b.adts.find? (·.id == dId) with
      | none => true
      | some a =>
        if a.isBox then
          subNoms.any (nkHasMissingAdtInBundle b · fuel')
        else if a.isPhantomData || a.isPhantomPinned || a.isGlobalAlloc then
          false
        else if a.isUnsafeCell || a.isUnsafePinned || a.isTuple then
          subNoms.any (nkHasMissingAdtInBundle b · fuel')
        else
          !(b.oracle.entries.any fun ae =>
            !ae.isCycleStub && !ae.isCycleScratch &&
            ae.declId == dId && ae.constArgs == subConsts &&
            (if subNoms.isEmpty then ae.typeArgNominalKeys.isEmpty else ae.typeArgNominalKeys == subNoms))
    | _ => false

private def isDirectMissingAdtNk (b : PolyBundle) (nk : NominalTyKey) : Bool :=
  match nk with
  | .adt dId subNoms subConsts =>
    match b.adts.find? (·.id == dId) with
    | none => true
    | some a =>
      if a.isBox || a.isPhantomData || a.isPhantomPinned || a.isGlobalAlloc ||
          a.isUnsafeCell || a.isUnsafePinned || a.isTuple then
        false
      else
        !(b.oracle.entries.any fun ae =>
          !ae.isCycleStub && !ae.isCycleScratch &&
          ae.declId == dId && ae.constArgs == subConsts &&
          (if subNoms.isEmpty then ae.typeArgNominalKeys.isEmpty else ae.typeArgNominalKeys == subNoms))
  | _ => false

/-- Normalize omitted pointer-only frontier type arguments on a `pointeeOnly` entry to the
    canonical `(opaqueWitnessTy stubPi, cutoffStubPointeeInfo ...)` form accepted by `HasRepr`.
    Only direct missing non-wrapper `.adt` keys are replaced with `opaqueWitnessTy`; compound
    keys (`.ref`, `.box`, `.nonNull`, `.array`, `.slice`, tuples, etc.) keep their structural
    outer `Ty` so `validateEntryNominalKey?` continues to match. -/
private def normalizePoStubTypeArgs (b : PolyBundle) (adt : PolyAdtDecl) (e : OracleEntry) : OracleEntry :=
  if !e.pointeeOnly || e.typeArgNominalKeys.isEmpty ||
      adt.isBox || adt.isUnsafeCell || adt.isUnsafePinned || (adt.kind matches .Opaque) then e
  else Id.run do
    let mut tys := e.typeArgs
    let mut pts := e.typeArgPointees
    let mut pos := e.typeArgPointeeOnly
    let mut changed := false
    for (nk, idx) in e.typeArgNominalKeys.zipIdx do
      let byVal := adtUsesTypeVarByValue b adt idx (includeZeroArray := true)
      if !byVal && isDirectMissingAdtNk b nk then
        if let some pi := pts[idx]? then
          let stubPi := cutoffStubPointeeInfo pi.layout.metaKind pi.inhabited pi.freeze pi.unpin
          let stubTy := opaqueWitnessTy stubPi
          tys := tys.set idx stubTy
          pts := pts.set idx stubPi
          if idx < pos.length then
            pos := pos.set idx true
          changed := true
    if changed then
      return { e with typeArgs := tys, typeArgPointees := pts, typeArgPointeeOnly := pos }
    else return e

private def placeholderTyForPointee (pi : PointeeInfo) : Ty :=
  opaqueWitnessTy pi

mutual
  private def resolvedTraitRefHasCycleStub : ResolvedTraitRef → Bool
    | .Impl _ tyArgs _ traitArgs =>
      tyArgs.any (·.isCycleStub) || resolvedTraitRefListHasCycleStub traitArgs
    | .Builtin _ assocTypes _ =>
      assocTypes.any (fun (_, r) => r.isCycleStub)
    | .Dyn _ typeArgs _ assocTypes _ _ _ _ _ =>
      typeArgs.any (·.isCycleStub) ||
      assocTypes.any (fun (_, _, _, r?) => (r?.map (·.isCycleStub)).getD false)
    | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => false

  private def resolvedTraitRefListHasCycleStub : List ResolvedTraitRef → Bool
    | [] => false
    | tr :: rest => resolvedTraitRefHasCycleStub tr || resolvedTraitRefListHasCycleStub rest
end

mutual
  private def traitParentWitnessHasCycleStub : TraitParentWitness → Bool
    | .empty => false
    | .mk builtinParents implArgs =>
      builtinParentListHasCycleStub builtinParents || traitParentWitnessListHasCycleStub implArgs

  private def builtinParentListHasCycleStub :
      List (ResolvedTraitRef × TraitParentWitness) → Bool
    | [] => false
    | (tr, w) :: rest =>
      resolvedTraitRefHasCycleStub tr ||
      traitParentWitnessHasCycleStub w ||
      builtinParentListHasCycleStub rest

  private def traitParentWitnessListHasCycleStub : List TraitParentWitness → Bool
    | [] => false
    | w :: rest => traitParentWitnessHasCycleStub w || traitParentWitnessListHasCycleStub rest
end

private def poOffsetsFor (adt : PolyAdtDecl) (ty : Ty) : Option (List Nat) :=
  match adt.kind, ty with
  | .Struct _, .Tuple sfs head (some _) => some (sfs.map (·.1.bytes.toNat) ++ [head.«end».bytes.toNat])
  | .Struct _, .Tuple sfs _ none => some (sfs.map (·.1.bytes.toNat))
  | .Enum _, .Enum vmap _ (.Known liveDisc) _ _ =>
    match (vmap.entries.find? (fun (d, _) => d == liveDisc)).map Prod.snd with
    | some v =>
      if v.tagger.entries.isEmpty then
        match v.ty with
        | .Tuple sfs _ none => some (sfs.map (·.1.bytes.toNat))
        | _ => none
      else none
    | none => none
  | _, _ => none

private def stripNewStubs (orig : PolyBundle) (updated : PolyBundle) : PolyBundle :=
  let keepIds := orig.oracle.entries
  let cleaned := updated.oracle.entries.filter fun e =>
    (!e.isCycleStub && !e.isCycleScratch) ||
    keepIds.any (fun k =>
      k.isCycleStub == e.isCycleStub && k.isCycleScratch == e.isCycleScratch &&
      e.matchesKey k.declId k.typeArgs k.constArgs k.typeArgPointees k.resolvedTraitArgs
        k.typeArgPointeeOnly k.typeArgNicheTrees k.typeArgDynAssocs
        k.typeArgDynAssocArgKeys k.typeArgDynAssocValKeys k.typeArgNominalKeys k.typeArgRawMarkers)
  { updated with oracle := { entries := cleaned } }

private def seedStubArgForPoly? (T : Type) [Target T] (cur : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) (forcePo : Bool) (stubInhab : Bool) (fuel : Nat := 24)
    (prog? : Option Program := none) (progDepth : Nat := 3) :
    Except String PolyBundle := do
  match fuel with
  | 0 => return cur
  | fuel' + 1 =>
    if (resolvePoly? T cur env id forcePo (needSelfTrees := false) (needNicheTree := true)).isOk then
      return cur
    match ← getPolyTyDef? cur id with
    | .Array elem _ | .Slice elem | .Pattern elem _
    | .Ref _ elem | .RawPtr elem | .PtrMetadata elem | .DynMetadata elem =>
      seedStubArgForPoly? T cur env elem forcePo stubInhab fuel' prog? progDepth
    | .Box elem alloc? =>
      let cur1 ← match alloc? with
        | some a => seedStubArgForPoly? T cur env a false stubInhab fuel' prog? progDepth
        | none => pure cur
      seedStubArgForPoly? T cur1 env elem true stubInhab fuel' prog? progDepth
    | .Adt aDeclId aTArgs aCArgs aTrArgs =>
      let aAdt ← findAdtDecl? cur aDeclId
      let mut cur1 := cur
      for (t, tIdx) in aTArgs.zipIdx do
        let tPo := !adtUsesTypeVarByValue cur1 aAdt tIdx
        cur1 ← seedStubArgForPoly? T cur1 env t tPo stubInhab fuel' prog? progDepth
      let mConsts ← aCArgs.mapM (resolveConstInt? T cur1 env)
      if aTrArgs.length != aAdt.numTraitClauses then
        return cur1
      match aAdt.kind with
      | .Alias inner =>
        let mut rTys : List ResolvedTy := []
        for (t, tIdx) in aTArgs.zipIdx do
          let po := !adtUsesTypeVarByValue cur1 aAdt tIdx
          match resolvePoly? T cur1 env t po (needSelfTrees := false) (needNicheTree := true) with
          | .ok r => rTys := rTys ++ [r]
          | .error _ =>
            match resolvePoly? T cur1 env t true (needSelfTrees := false) (needNicheTree := true) with
            | .ok r => rTys := rTys ++ [r]
            | .error _ => return cur1
        let (rTraits, rTrParents) ← resolveTraitRefsWithParents? T cur1 env aTrArgs
        let aliasEnv : MonoEnv := {
          tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents
        }
        return ← seedStubArgForPoly? T cur1 aliasEnv inner forcePo stubInhab fuel' prog? progDepth
      | _ => pure ()
      let mNomKeys := aTArgs.map (evalPolyNominalTyKey T cur1 env ·)
      let hasEntry := cur1.oracle.entries.any fun e =>
        (!e.isCycleStub || !e.pointeeOnly || forcePo) &&
        e.declId == aDeclId && e.constArgs == mConsts &&
        (if mNomKeys.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == mNomKeys)
      if hasEntry then
        return cur1
      let mut rTys : List ResolvedTy := []
      let mut okArgs := true
      let mut anyPo := false
      for (t, tIdx) in aTArgs.zipIdx do
        let po := !adtUsesTypeVarByValue cur1 aAdt tIdx
        match resolvePoly? T cur1 env t po (needSelfTrees := false) (needNicheTree := true) with
        | .ok r =>
          if r.isPointeeOnly then anyPo := true
          rTys := rTys ++ [r]
        | .error _ =>
          match resolvePoly? T cur1 env t true (needSelfTrees := false) (needNicheTree := true) with
          | .ok r =>
            anyPo := true
            rTys := rTys ++ [r]
          | .error _ => okArgs := false
      if !okArgs then
        return cur1
      let (rTraits, rTrParents) ← resolveTraitRefsWithParents? T cur1 env aTrArgs
      let mk ← resolveMetaKind? T cur1 env id
      let (basePi, stubTy) := placeholderPointeeForMeta mk
      let stubNk : NominalTyKey := .adt aAdt.id mNomKeys mConsts
      let (frz?, ru?, ruu?) := MiniRust.Poly.nominalKeyStructuralMarkers? cur1 stubNk 40
      let inh := (MiniRust.Poly.nominalKeyInhabited? T cur1 stubNk 40).getD stubInhab
      let frz := frz?.getD true
      let ru := ru?.getD true
      let ruu := ruu?.getD true
      let mut stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
      let mut effStubTy := stubTy
      let mut effRU := ru
      let mut effRUU := ruu
      if let some prog := prog? then
        if aAdt.kind matches .Struct _ | .Union _ | .Enum _ then
          let fieldEnv : MonoEnv := {
            tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents
          }
          let fieldIds : List PolyTyId := match aAdt.kind with
            | .Struct fs | .Union fs => fs
            | .Enum vs => vs.flatMap (·.2.2)
            | _ => []
          let mut fieldB := cur1
          for fid in fieldIds do
            fieldB ← seedStubArgForPoly? T fieldB fieldEnv fid true stubInhab fuel'
              (if progDepth > 1 && fuel' > 1 then some prog else none) (progDepth - 1)
          if let .ok rReal := resolveMissingAdt? T prog { entries := [] } aAdt rTys mConsts rTraits
              (fun e fid => resolvePoly? T fieldB e fid true) fieldB.cEnumMinBytes rTrParents then
            stubPi := rReal.pointee
            effStubTy := rReal.ty
            effRU := rReal.isRawUnpin
            effRUU := rReal.isRawUnsafeUnpin
      let stubEntry : OracleEntry := {
        declId := aAdt.id
        name := aAdt.name
        typeArgs := rTys.map (·.ty)
        typeArgPointees := rTys.map (·.pointee)
        typeArgPointeeOnly := rTys.map (·.isPointeeOnly)
        typeArgNicheTrees := normNicheTrees (rTys.map (·.nicheTree))
        typeArgDynAssocs := normDynAssocs (rTys.map (·.dynAssocs))
        typeArgDynAssocArgKeys := normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys))
        typeArgDynAssocValKeys := rTys.map (·.dynAssocValKeys)
        typeArgNominalKeys := mNomKeys
        typeArgRawMarkers := normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)
        constArgs := mConsts
        traitRefs := []
        resolvedTraitArgs := rTraits
        monoTy := effStubTy
        pointeeInfo := some stubPi
        rawUnpin? := some effRU
        rawUnsafeUnpin? := some effRUU
        markerTraitsExact := false
        pointeeOnly := anyPo
        isCycleStub := true
        isCycleScratch := true
      }
      return upsertOracleEntry cur1 stubEntry
    | _ => return cur
termination_by fuel

private def seedPtrAdtStubs? (T : Type) [Target T] (cur : PolyBundle) (env : MonoEnv)
    (id : PolyTyId) (stubInhab : Bool) (fuel : Nat := 24) (behindPtr : Bool := false) :
    Except String PolyBundle := do
  match fuel with
  | 0 => return cur
  | fuel' + 1 =>
    let d ← getPolyTyDef? cur id
    if behindPtr then
      match d with
      | .Pattern inner _ | .Array inner _ | .Slice inner =>
        seedPtrAdtStubs? T cur env inner stubInhab fuel' true
      | .Ref _ pt | .RawPtr pt | .PtrMetadata pt | .DynMetadata pt =>
        seedPtrAdtStubs? T cur env pt stubInhab fuel' true
      | .Box pt none =>
        seedPtrAdtStubs? T cur env pt stubInhab fuel' true
      | .Box pt (some allocId) =>
        let cur1 ← seedPtrAdtStubs? T cur env allocId stubInhab fuel' false
        seedPtrAdtStubs? T cur1 env pt stubInhab fuel' true
      | .Adt pDeclId ptTArgs ptCArgs ptTrArgs =>
        let ptAdt ← findAdtDecl? cur pDeclId
        if ptAdt.isPhantomData || ptAdt.isPhantomPinned || ptAdt.isGlobalAlloc then
          return cur
        if ptAdt.isBox then
          let mut cur1 := cur
          if let some pt0 := ptTArgs[0]? then
            cur1 ← seedPtrAdtStubs? T cur1 env pt0 stubInhab fuel' true
          if let some alloc1 := ptTArgs[1]? then
            cur1 ← seedPtrAdtStubs? T cur1 env alloc1 stubInhab fuel' false
          return cur1
        if ptAdt.isUnsafeCell || ptAdt.isUnsafePinned || ptAdt.isTuple then
          let mut cur1 ← ptTArgs.foldlM (fun acc t => seedPtrAdtStubs? T acc env t stubInhab fuel' true) cur
          let mNomKeys := ptTArgs.map (evalPolyNominalTyKey T cur1 env ·)
          let mConsts ← ptCArgs.mapM (resolveConstInt? T cur1 env)
          let hasEntry := cur1.oracle.entries.any fun e =>
            e.declId == pDeclId && e.constArgs == mConsts &&
            (if mNomKeys.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == mNomKeys)
          if hasEntry || ptTrArgs.length != ptAdt.numTraitClauses then
            return cur1
          let mut rTys : List ResolvedTy := []
          let mut okArgs := true
          for t in ptTArgs do
            match resolvePoly? T cur1 env t true (needSelfTrees := false) (needNicheTree := true) with
            | .ok r => rTys := rTys ++ [r]
            | .error _ => okArgs := false
          if !okArgs then
            return cur1
          let (rTraits, _) ← resolveTraitRefsWithParents? T cur1 env ptTrArgs
          let selfRes? : Option (ResolvedTy × Bool × Bool) :=
            if ptAdt.isTuple then
              (buildSequentialStruct? T rTys ptAdt.repr.alignModif false false).toOption.map fun r =>
                (r, rTys.all (·.isRawUnpin), rTys.all (·.isRawUnsafeUnpin))
            else
              match rTys[0]? with
              | some rIn =>
                let isPinned := ptAdt.isUnsafePinned
                (buildTransparentTuple? T [rIn] { transparent := true } true isPinned).toOption.map fun r =>
                  let (ru, ruu) := if isPinned then (false, false) else (rIn.isRawUnpin, rIn.isRawUnsafeUnpin)
                  ({ r with pointee := { r.pointee with unpin := ru && ruu } }, ru, ruu)
              | none => none
          let some (rSelf, ru, ruu) := selfRes?
            | return cur1
          let stubEntry : OracleEntry := {
            declId := ptAdt.id
            name := ptAdt.name
            typeArgs := rTys.map (·.ty)
            typeArgPointees := rTys.map (·.pointee)
            typeArgPointeeOnly := rTys.map (·.isPointeeOnly)
            typeArgNicheTrees := normNicheTrees (rTys.map (·.nicheTree))
            typeArgDynAssocs := normDynAssocs (rTys.map (·.dynAssocs))
            typeArgDynAssocArgKeys := normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys))
            typeArgDynAssocValKeys := rTys.map (·.dynAssocValKeys)
            typeArgNominalKeys := mNomKeys
            typeArgRawMarkers := normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)
            constArgs := mConsts
            traitRefs := []
            resolvedTraitArgs := rTraits
            monoTy := rSelf.ty
            pointeeInfo := some rSelf.pointee
            rawUnpin? := some ru
            rawUnsafeUnpin? := some ruu
            markerTraitsExact := false
            pointeeOnly := true
            isCycleStub := true
            isCycleScratch := true
          }
          return upsertOracleEntry cur1 stubEntry
        if let .Alias inner := ptAdt.kind then
          let mConsts ← ptCArgs.mapM (resolveConstInt? T cur env)
          if ptTrArgs.length != ptAdt.numTraitClauses then
            return cur
          let mut cur1 := cur
          for (st, stIdx) in ptTArgs.zipIdx do
            let stPo := !adtUsesTypeVarByValue cur1 ptAdt stIdx
            cur1 ← seedPtrAdtStubs? T cur1 env st stubInhab fuel' false
            if stPo then
              cur1 ← seedStubArgForPoly? T cur1 env st true stubInhab fuel'
          let mut rTys : List ResolvedTy := []
          let mut okAlias := true
          for (st, stIdx) in ptTArgs.zipIdx do
            let po := !adtUsesTypeVarByValue cur1 ptAdt stIdx
            match resolvePoly? T cur1 env st po (needSelfTrees := false) (needNicheTree := true) with
            | .ok r => rTys := rTys ++ [r]
            | .error _ =>
              match resolvePoly? T cur1 env st true (needSelfTrees := false) (needNicheTree := true) with
              | .ok r => rTys := rTys ++ [r]
              | .error _ => okAlias := false
          if !okAlias then
            return cur1
          let (rTraits, rTrParents) ← resolveTraitRefsWithParents? T cur1 env ptTrArgs
          let aliasEnv : MonoEnv := {
            tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents
          }
          return ← seedPtrAdtStubs? T cur1 aliasEnv inner stubInhab fuel' true
        let mut cur1 ← ptTArgs.foldlM (fun acc t => seedPtrAdtStubs? T acc env t stubInhab fuel' false) cur
        for (t, tIdx) in ptTArgs.zipIdx do
          let po := !adtUsesTypeVarByValue cur1 ptAdt tIdx
          cur1 ← seedStubArgForPoly? T cur1 env t po stubInhab fuel'
        let mNomKeys := ptTArgs.map (evalPolyNominalTyKey T cur1 env ·)
        let mConsts ← ptCArgs.mapM (resolveConstInt? T cur1 env)
        let hasEntry := cur1.oracle.entries.any fun e =>
          e.declId == pDeclId && e.constArgs == mConsts &&
          (if mNomKeys.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == mNomKeys)
        if hasEntry then
          return cur1
        let mut rTys : List ResolvedTy := []
        let mut okArgs := true
        for (t, tIdx) in ptTArgs.zipIdx do
          let po := !adtUsesTypeVarByValue cur1 ptAdt tIdx
          match resolvePoly? T cur1 env t po (needSelfTrees := false) (needNicheTree := true) with
          | .ok r => rTys := rTys ++ [r]
          | .error _ =>
            match resolvePoly? T cur1 env t true (needSelfTrees := false) (needNicheTree := true) with
            | .ok r => rTys := rTys ++ [r]
            | .error _ => okArgs := false
        if !okArgs || ptTrArgs.length != ptAdt.numTraitClauses then
          return cur1
        let (rTraits, _) ← resolveTraitRefsWithParents? T cur1 env ptTrArgs
        let mk ← resolveMetaKind? T cur1 env id
        let (basePi, stubTy) := placeholderPointeeForMeta mk
        let stubNk : NominalTyKey := .adt ptAdt.id mNomKeys mConsts
        let (frz?, ru?, ruu?) := MiniRust.Poly.nominalKeyStructuralMarkers? cur1 stubNk 40
        let inh := (MiniRust.Poly.nominalKeyInhabited? T cur1 stubNk 40).getD stubInhab
        let frz := frz?.getD true
        let ru := ru?.getD true
        let ruu := ruu?.getD true
        let stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
        let stubEntry : OracleEntry := {
          declId := ptAdt.id
          name := ptAdt.name
          typeArgs := rTys.map (·.ty)
          typeArgPointees := rTys.map (·.pointee)
          typeArgPointeeOnly := rTys.map (·.isPointeeOnly)
          typeArgNicheTrees := normNicheTrees (rTys.map (·.nicheTree))
          typeArgDynAssocs := normDynAssocs (rTys.map (·.dynAssocs))
          typeArgDynAssocArgKeys := normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys))
          typeArgDynAssocValKeys := rTys.map (·.dynAssocValKeys)
          typeArgNominalKeys := mNomKeys
          typeArgRawMarkers := normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)
          constArgs := mConsts
          traitRefs := []
          resolvedTraitArgs := rTraits
          monoTy := stubTy
          pointeeInfo := some stubPi
          rawUnpin? := some ru
          rawUnsafeUnpin? := some ruu
          markerTraitsExact := false
          pointeeOnly := true
          isCycleStub := true
          isCycleScratch := true
        }
        return upsertOracleEntry cur1 stubEntry
      | _ => return cur
    else
      match d with
      | .Array elem _ | .Slice elem | .Pattern elem _ =>
        seedPtrAdtStubs? T cur env elem stubInhab fuel' false
      | .Ref _ pt | .RawPtr pt | .PtrMetadata pt | .DynMetadata pt =>
        seedPtrAdtStubs? T cur env pt stubInhab fuel' true
      | .Box pt none =>
        seedPtrAdtStubs? T cur env pt stubInhab fuel' true
      | .Box pt (some allocId) =>
        let cur1 ← seedPtrAdtStubs? T cur env allocId stubInhab fuel' false
        seedPtrAdtStubs? T cur1 env pt stubInhab fuel' true
      | .Adt subId subTArgs subCArgs subTrArgs =>
        let subAdt ← findAdtDecl? cur subId
        match subAdt.kind with
        | .Alias inner =>
          let mConsts ← subCArgs.mapM (resolveConstInt? T cur env)
          if subTrArgs.length == subAdt.numTraitClauses then
            let mut cur1 := cur
            for (st, stIdx) in subTArgs.zipIdx do
              let stPo := !adtUsesTypeVarByValue cur1 subAdt stIdx
              cur1 ← seedPtrAdtStubs? T cur1 env st stubInhab fuel' false
              if stPo then
                cur1 ← seedStubArgForPoly? T cur1 env st true stubInhab fuel'
            let mut rTys : List ResolvedTy := []
            let mut okAlias := true
            for (st, stIdx) in subTArgs.zipIdx do
              let po := !adtUsesTypeVarByValue cur1 subAdt stIdx
              match resolvePoly? T cur1 env st po (needSelfTrees := false) (needNicheTree := true) with
              | .ok r => rTys := rTys ++ [r]
              | .error _ =>
                match resolvePoly? T cur1 env st true (needSelfTrees := false) (needNicheTree := true) with
                | .ok r => rTys := rTys ++ [r]
                | .error _ => okAlias := false
            if okAlias then
              let (rTraits, rTrParents) ← resolveTraitRefsWithParents? T cur1 env subTrArgs
              let aliasEnv : MonoEnv := {
                tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents
              }
              return ← seedPtrAdtStubs? T cur1 aliasEnv inner stubInhab fuel' false
            return cur1
          else
            return cur
        | _ =>
          let mut cur1 := cur
          for (st, stIdx) in subTArgs.zipIdx do
            if !adtUsesTypeVarByValue cur1 subAdt stIdx then
              cur1 ← seedStubArgForPoly? T cur1 env st true stubInhab fuel'
            cur1 ← seedPtrAdtStubs? T cur1 env st stubInhab fuel' false
          return cur1
      | _ => return cur
termination_by fuel

private def coneTypeVarIsCycleStub (bundle : PolyBundle) (env : MonoEnv) (id : PolyTyId) : Bool :=
  match bundle.polyTypes[id]? with
  | some (.TypeVar 0 vid) => (env.tyArgs[vid]?.map (·.isCycleStub)).getD false
  | _ => false

private def conePtrMetadataNominalKey (bundle : PolyBundle) (mk : PointerMetaKind)
    (fallbackPointeeKey : NominalTyKey) : NominalTyKey :=
  match mk with
  | .None =>
    match (bundle.adts.find? fun a =>
        a.isTuple && (match a.kind with | .Struct [] => true | _ => false)).map (·.id) with
    | some uid => .adt uid [] []
    | none => .ptrMetadata fallbackPointeeKey
  | .ElementCount => .int { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }
  | .VTablePointer _ => .dynMetadata .unknown

private def scalarConeResolved? (T : Type) [Target T] (ty : Ty)
    (inhabited : Bool := true) (unpin : Bool := true) : Option ResolvedTy :=
  (ty.layout? T).map fun layout =>
    { ty
      pointee := {
        layout
        inhabited
        unsafe_cells := .Sized []
        freeze := true
        unpin
      } }

private def normConeBoxAllocKey? (bundle : PolyBundle) (allocKey : NominalTyKey) : Option NominalTyKey :=
  match allocKey with
  | .adt declId [] [] =>
    match bundle.adts.find? (·.id == declId) with
    | some adt => if adt.isGlobalAlloc then none else some allocKey
    | none => some allocKey
  | _ => some allocKey

private def resolveFromCommittedFieldCone? (T : Type) [Target T] (b : PolyBundle)
    (env : MonoEnv) (tid : PolyTyId) (fuel : Nat := 24) : Option ResolvedTy :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if let .ok r := resolvePoly? T b env tid true (needSelfTrees := false) (needNicheTree := true) then
      some r
    else
      match b.polyTypes[tid]? with
      | some (.Ref mutbl pt) =>
        (resolveFromCommittedFieldCone? T b env pt fuel').bind fun rPt =>
          (scalarConeResolved? T (.Ptr (.Ref mutbl rPt.pointee)) (inhabited := rPt.pointee.inhabited)).map fun r =>
            { r with isCycleStub := rPt.isCycleStub, nominalKey := .ref mutbl rPt.nominalKey }
      | some (.Box pt alloc?) =>
        let allocRes? : Option (Bool × Bool × Option NominalTyKey) := match alloc? with
          | none => some (false, true, none)
          | some allocId =>
            (resolveFromCommittedFieldCone? T b env allocId fuel').bind fun rAlloc =>
              let isGlobal : Bool := match rAlloc.nominalKey with
                | .adt allocDeclId [] [] => (b.adts.find? (·.id == allocDeclId)).map (·.isGlobalAlloc) |>.getD false
                | _ => false
              if !isGlobal then none
              else if !rAlloc.isCycleStub &&
                  (rAlloc.pointee.layout != .Sized Size.ZERO Align.ONE ||
                   !rAlloc.pointee.inhabited || !rAlloc.pointee.freeze || !rAlloc.pointee.unpin ||
                   rAlloc.pointee.unsafe_cells != .Sized []) then none
              else some (rAlloc.isCycleStub, rAlloc.pointee.inhabited, normConeBoxAllocKey? b rAlloc.nominalKey)
        allocRes?.bind fun (allocCyc, allocInhab, allocKey?) =>
          (resolveFromCommittedFieldCone? T b env pt fuel').bind fun rPt =>
            (scalarConeResolved? T (.Ptr (.Box rPt.pointee)) (inhabited := rPt.pointee.inhabited && allocInhab)).map fun r =>
              { r with isCycleStub := allocCyc || rPt.isCycleStub, nominalKey := .box rPt.nominalKey allocKey? }
      | some (.RawPtr pt) =>
        let mk? := (resolveMetaKind? T b env pt).toOption <|>
          (resolveFromCommittedFieldCone? T b env pt fuel').map (·.pointee.layout.metaKind)
        mk?.bind fun mk =>
          (scalarConeResolved? T (.Ptr (.Raw mk))).map fun r =>
            { r with isCycleStub := coneTypeVarIsCycleStub b env pt }
      | some (.PtrMetadata pt) =>
        let mk? := (resolveMetaKind? T b env pt).toOption <|>
          (resolveFromCommittedFieldCone? T b env pt fuel').map (·.pointee.layout.metaKind)
        mk?.bind fun mk =>
          let ty := match mk with
            | .None => unitTy
            | .ElementCount => .Int (IntType.usizeTy T)
            | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
          (scalarConeResolved? T ty).map fun r =>
            { r with
              isCycleStub := coneTypeVarIsCycleStub b env pt
              nominalKey := conePtrMetadataNominalKey b mk (evalPolyNominalTyKey T b env pt) }
      | some (.DynMetadata pt) =>
        (scalarConeResolved? T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)).map fun r =>
          { r with
            isCycleStub := coneTypeVarIsCycleStub b env pt
            nominalKey := .dynMetadata (evalPolyNominalTyKey T b env pt) }
      | some (.Pattern base patOpt) =>
        (resolveFromCommittedFieldCone? T b env base fuel').bind fun r =>
          let nomKey : NominalTyKey := match patOpt with
            | some .PatternedPtrNonNull =>
              match b.polyTypes[base]? with
              | some (.RawPtr pt) => .nonNull (evalPolyNominalTyKey T b env pt)
              | _ => .pattern r.nominalKey (some .PatternedPtrNonNull)
            | _ => .pattern r.nominalKey patOpt
          match patOpt with
          | none => some { r with nominalKey := nomKey }
          | some pat =>
            if r.isPointeeOnly then none
            else
              let pty := Ty.PatternedPrim r.ty pat
              some { r with
                ty := pty
                pointee := { r.pointee with inhabited := r.pointee.inhabited && patternedPrimStepInhabited r.ty pat }
                nominalKey := nomKey }
      | some (.Slice elem) =>
        (resolveFromCommittedFieldCone? T b env elem fuel').bind fun rE =>
          if rE.isPointeeOnly then none
          else
            let ty := Ty.Slice rE.ty
            match ty.layout? T, rE.pointee.unsafe_cells with
            | some layout, .Sized ecells =>
              some {
                ty
                pointee := {
                  layout
                  inhabited := true
                  unsafe_cells := .Slice ecells
                  freeze := rE.pointee.freeze
                  unpin := rE.pointee.unpin
                }
                isPointeeOnly := false
                isCycleStub := rE.isCycleStub
                nominalKey := .slice rE.nominalKey
                rawUnpin? := rE.rawUnpin?
                rawUnsafeUnpin? := rE.rawUnsafeUnpin?
              }
            | _, _ => none
      | some (.Array elem cnt) =>
        match (resolveConstInt? T b env cnt).toOption, resolveFromCommittedFieldCone? T b env elem fuel' with
        | some n, some rE =>
          if n >= 0 then
            match rE.pointee.layout, rE.pointee.unsafe_cells with
            | .Sized esz eal, .Sized ecells =>
              (Size.fromBytes (esz.bytes * n)).bind fun totalSz =>
                if !Target.validSize T totalSz then none
                else
                  let pi : PointeeInfo := {
                    layout := .Sized totalSz eal
                    inhabited := rE.pointee.inhabited || n == 0
                    unsafe_cells := .Sized (arrayUnsafeCells esz n.toNat ecells)
                    freeze := rE.pointee.freeze
                    unpin := rE.pointee.unpin
                  }
                  let poOut := rE.isPointeeOnly && n != 0
                  some {
                    ty := .Array rE.ty n
                    pointee := pi
                    isPointeeOnly := poOut
                    nominalKey := .array rE.nominalKey n
                    rawUnpin? := rE.rawUnpin?
                    rawUnsafeUnpin? := rE.rawUnsafeUnpin?
                  }
            | _, _ => none
          else none
        | _, _ => none
      | some (.Adt dId subTArgs subCArgs subTrArgs) =>
        match b.adts.find? (·.id == dId) with
        | none => none
        | some a =>
          match a.kind with
          | .Alias inner =>
            match subCArgs.mapM (fun c => (resolveConstInt? T b env c).toOption),
                  subTArgs.mapM (resolveFromCommittedFieldCone? T b env · fuel'),
                  (resolveTraitRefsWithParents? T b env subTrArgs).toOption with
            | some mCs, some rSubTys, some (rTrs, rTrPs) =>
              let aliasEnv : MonoEnv := {
                tyArgs := rSubTys, constArgs := mCs, traitArgs := rTrs, traitArgParents := rTrPs
              }
              resolveFromCommittedFieldCone? T b aliasEnv inner fuel'
            | _, _, _ => none
          | _ =>
            if a.isBox then
              match subTArgs[0]? with
              | none => none
              | some pt =>
                let allocRes? : Option (Bool × Bool × Option NominalTyKey) := match subTArgs[1]? with
                  | none => some (false, true, none)
                  | some allocId =>
                    (resolveFromCommittedFieldCone? T b env allocId fuel').bind fun rAlloc =>
                      let isGlobal : Bool := match rAlloc.nominalKey with
                        | .adt allocDeclId [] [] => (b.adts.find? (·.id == allocDeclId)).map (·.isGlobalAlloc) |>.getD false
                        | _ => false
                      if !isGlobal then none
                      else if !rAlloc.isCycleStub &&
                          (rAlloc.pointee.layout != .Sized Size.ZERO Align.ONE ||
                           !rAlloc.pointee.inhabited || !rAlloc.pointee.freeze || !rAlloc.pointee.unpin ||
                           rAlloc.pointee.unsafe_cells != .Sized []) then none
                      else some (rAlloc.isCycleStub, rAlloc.pointee.inhabited, normConeBoxAllocKey? b rAlloc.nominalKey)
                allocRes?.bind fun (allocCyc, allocInhab, allocKey?) =>
                  (resolveFromCommittedFieldCone? T b env pt fuel').bind fun rPt =>
                    (scalarConeResolved? T (.Ptr (.Box rPt.pointee)) (inhabited := rPt.pointee.inhabited && allocInhab)).map fun r =>
                      { r with isCycleStub := allocCyc || rPt.isCycleStub, nominalKey := .box rPt.nominalKey allocKey? }
            else if a.isPhantomData then
              let (aRU, cyc) := match subTArgs[0]? with
                | none => (true, false)
                | some s0 =>
                  match resolveFromCommittedFieldCone? T b env s0 fuel' with
                  | some r0 => (r0.isRawUnpin, r0.isCycleStub)
                  | none =>
                    ((MiniRust.Poly.nominalKeyStructuralMarkers? b (evalPolyNominalTyKey T b env s0) 40).2.1.getD true, false)
              (scalarConeResolved? T unitTy (unpin := aRU)).map fun r =>
                { r with
                  isCycleStub := cyc
                  nominalKey := evalPolyNominalTyKey T b env tid
                  rawUnpin? := some aRU
                  rawUnsafeUnpin? := some true }
            else if a.isPhantomPinned then
              (scalarConeResolved? T unitTy (unpin := false)).map fun r =>
                { r with
                  nominalKey := evalPolyNominalTyKey T b env tid
                  rawUnpin? := some false
                  rawUnsafeUnpin? := some false }
            else if a.isGlobalAlloc then
              (scalarConeResolved? T unitTy).map fun r =>
                { r with
                  nominalKey := evalPolyNominalTyKey T b env tid
                  rawUnpin? := some true
                  rawUnsafeUnpin? := some true }
            else if a.isTuple then
              match subTArgs.mapM (resolveFromCommittedFieldCone? T b env · fuel') with
              | none => none
              | some rSubTys =>
                match (buildSequentialStruct? T rSubTys a.repr.alignModif false false).toOption with
                | none => none
                | some rStruct =>
                  let poOut := rSubTys.any (·.isPointeeOnly)
                  some {
                    ty := rStruct.ty
                    pointee := rStruct.pointee
                    isPointeeOnly := poOut
                    nominalKey := evalPolyNominalTyKey T b env tid
                    rawUnpin? := some (rSubTys.all (·.isRawUnpin))
                    rawUnsafeUnpin? := some (rSubTys.all (·.isRawUnsafeUnpin))
                  }
            else if a.isUnsafeCell || a.isUnsafePinned then
              match subTArgs[0]?.bind (resolveFromCommittedFieldCone? T b env · fuel') with
              | none => none
              | some rInner =>
                let isPinned := a.isUnsafePinned
                match (buildTransparentTuple? T [rInner] { transparent := true } true isPinned).toOption with
                | none => none
                | some rWrap =>
                  let (ru, ruu) := if isPinned then (false, false) else (rInner.isRawUnpin, rInner.isRawUnsafeUnpin)
                  let pi : PointeeInfo := { rWrap.pointee with unpin := ru && ruu }
                  some {
                    ty := rWrap.ty
                    pointee := pi
                    isPointeeOnly := rInner.isPointeeOnly
                    nominalKey := evalPolyNominalTyKey T b env tid
                    rawUnpin? := some ru
                    rawUnsafeUnpin? := some ruu
                  }
            else
              match subCArgs.mapM (fun c => (resolveConstInt? T b env c).toOption) with
              | none => none
              | some mCs =>
                if subTrArgs.length != a.numTraitClauses then none
                else
                  let argNoms := subTArgs.map (evalPolyNominalTyKey T b env ·)
                  let trFilter? : Option (List ResolvedTraitRef) :=
                    if a.numTraitClauses == 0 then some []
                    else (resolveTraitRefsWithParents? T b env subTrArgs).toOption.map Prod.fst
                  let matches_ := b.oracle.entries.filter fun e =>
                    !e.isCycleStub && !e.isCycleScratch &&
                    e.declId == dId && e.constArgs == mCs &&
                    (if argNoms.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == argNoms) &&
                    (match trFilter? with
                     | some rTrs => e.resolvedTraitArgs == rTrs
                     | none => true)
                  let matches_ :=
                    if trFilter?.isNone && a.numTraitClauses > 0 && matches_.length > 1 then [] else matches_
                  let chosen? := matches_.find? (fun e => !e.pointeeOnly) <|> matches_.head?
                  match chosen? with
                | some e =>
                  e.pointeeInfo.map fun epi => {
                    ty := e.monoTy
                    pointee := epi
                    isPointeeOnly := e.pointeeOnly
                    nominalKey := .adt dId argNoms mCs
                    rawUnpin? := e.rawUnpin?
                    rawUnsafeUnpin? := e.rawUnsafeUnpin?
                  }
                | none => none
      | _ => none
termination_by structural fuel

private def inferPointeeWitness? (T : Type) [Target T] (prog : Program)
    (b : PolyBundle) (adt : PolyAdtDecl) (fieldEnv : MonoEnv)
    (targetPi : PointeeInfo) (rawU rawUU : Bool) : Option ResolvedTy := do
  let resolveField (fid : PolyTyId) : Option ResolvedTy :=
    (resolvePoly? T b fieldEnv fid true (needSelfTrees := false) (needNicheTree := true)).toOption <|>
    resolveFromCommittedFieldCone? T b fieldEnv fid 24
  let isUnsafeWrapper := adt.isUnsafeCell || adt.isUnsafePinned
  let isPhantomPinned := adt.isPhantomPinned
  let isUnit := adt.name == "Tuple0" || adt.name == "()"
  let spec : AdtReprSpec ← match adt.kind with
    | .Struct fs => do
      let rfs ← fs.mapM resolveField
      pure (.struct rfs adt.repr isUnsafeWrapper isPhantomPinned isUnit)
    | .Union fs => do
      let rfs ← fs.mapM resolveField
      pure (.union rfs adt.repr isPhantomPinned)
    | .Enum vs => do
      let rvs ← vs.mapM fun (_, disc, fs) => do
        let rfs ← fs.mapM resolveField
        pure (disc, rfs)
      pure (.enum rvs adt.repr isPhantomPinned adt.enumDiscrTy)
    | _ => none
  let dummyPoe : OracleEntry := {
    declId := adt.id, name := adt.name, typeArgs := [], constArgs := [],
    monoTy := opaqueWitnessTy targetPi, pointeeInfo := some targetPi,
    rawUnpin? := some rawU, rawUnsafeUnpin? := some rawUU,
    markerTraitsExact := false, pointeeOnly := true
  }
  reconstructFromPointeeEntry? T prog spec dummyPoe targetPi rawU rawUU adt.enumDiscrTy b.cEnumMinBytes

private def inferPointeeFieldOffsets? (T : Type) [Target T] (prog : Program)
    (b : PolyBundle) (adt : PolyAdtDecl) (fieldEnv : MonoEnv)
    (targetPi : PointeeInfo) (rawU rawUU : Bool) : Option (List Nat) :=
  (inferPointeeWitness? T prog b adt fieldEnv targetPi rawU rawUU).bind fun r =>
    poOffsetsFor adt r.ty

private def localScalarPointee? (T : Type) [Target T] (ty : Ty) (inhabited : Bool := true) :
    Option PointeeInfo :=
  (ty.layout? T).map fun layout =>
    { layout, inhabited, unsafe_cells := .Sized [], freeze := true, unpin := true }

mutual
  private def polyTyMetaKindLocal? (bundle : PolyBundle) (subNoms : List NominalTyKey)
      (fid : PolyTyId) (fuel : Nat := 40) : Option PointerMetaKind :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match bundle.polyTypes[fid]? with
      | none => none
      | some (.TypeVar d idx) =>
        if d == 0 then subNoms[idx]?.bind (nominalKeyMetaKindLocal? bundle · fuel') else none
      | some (.Slice _) => some .ElementCount
      | some (.Int _) | some .Bool | some .Char | some .RawByte | some .Never |
        some (.Ref _ _) | some (.RawPtr _) | some .FnDef | some .FnPtr |
        some (.VTablePtr _) | some (.DynMetadata _) | some (.PtrMetadata _) |
        some (.Box _ _) | some (.Array _ _) => some .None
      | some (.Pattern inner _) => polyTyMetaKindLocal? bundle subNoms inner fuel'
      | some (.DynTrait vtName ..) => some (.VTablePointer ⟨mkName vtName⟩)
      | some (.Adt dId subArgs _ _) =>
        match bundle.adts.find? (·.id == dId) with
        | none => none
        | some a =>
          if let some vt := a.vtableTraitId? then
            if a.kind == .Opaque then some (.VTablePointer ⟨mkName vt⟩) else some .None
          else if a.isBox || a.isPhantomData || a.isPhantomPinned || a.isGlobalAlloc then some .None
          else if a.isUnsafeCell || a.isUnsafePinned then
            subArgs[0]?.bind (polyTyMetaKindLocal? bundle subNoms · fuel')
          else if a.isTuple then
            subArgs.getLast?.map (fun l => (polyTyMetaKindLocal? bundle subNoms l fuel').getD .None) <|> some .None
          else match a.kind with
            | .Union _ | .Enum _ | .Opaque => some .None
            | .Struct fs =>
              match fs.getLast? with
              | none => some .None
              | some lastFid => polyTyMetaKindLocal? bundle (subNoms) lastFid fuel'
            | .Alias _ => none
      | _ => none
  termination_by structural fuel

  private def nominalKeyMetaKindLocal? (bundle : PolyBundle) (nk : NominalTyKey)
      (fuel : Nat := 40) : Option PointerMetaKind :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match nk with
      | .int _ | .bool | .char | .rawByte | .never | .ref _ _ | .box _ _
      | .nonNull _ | .dynMetadata _ | .ptrMetadata _ | .array _ _ => some .None
      | .slice _ => some .ElementCount
      | .pattern baseNk _ => nominalKeyMetaKindLocal? bundle baseNk fuel'
      | .adt dId subNoms _ =>
        match bundle.adts.find? (·.id == dId) with
        | none => none
        | some a =>
          if let some vt := a.vtableTraitId? then
            if a.kind == .Opaque then some (.VTablePointer ⟨mkName vt⟩) else some .None
          else if a.isBox || a.isPhantomData || a.isPhantomPinned || a.isGlobalAlloc then some .None
          else if a.isUnsafeCell || a.isUnsafePinned then
            subNoms[0]?.bind (nominalKeyMetaKindLocal? bundle · fuel')
          else if a.isTuple then
            subNoms.getLast?.map (fun l => (nominalKeyMetaKindLocal? bundle l fuel').getD .None) <|> some .None
          else match a.kind with
            | .Union _ | .Enum _ | .Opaque => some .None
            | .Struct fs =>
              match fs.getLast? with
              | none => some .None
              | some lastFid => polyTyMetaKindLocal? bundle subNoms lastFid fuel'
            | .Alias _ => none
      | .unknown => none
  termination_by structural fuel
end

private def resolveNominalKeyConeTy? (T : Type) [Target T] (b : PolyBundle)
    (nk : NominalTyKey) (stubInhab : Bool) (fuel : Nat := 24)
    (allowAdtStub : Bool := false) : PolyBundle × Option ResolvedTy :=
  match fuel with
  | 0 => (b, none)
  | fuel' + 1 =>
    match nk with
    | .int it =>
      (b, (localScalarPointee? T (.Int it)).map fun pi =>
        { ty := .Int it, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .bool =>
      (b, (localScalarPointee? T .Bool).map fun pi =>
        { ty := .Bool, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .char =>
      (b, (localScalarPointee? T IntType.charType).map fun pi =>
        { ty := IntType.charType, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .rawByte =>
      (b, (localScalarPointee? T rawByteTy).map fun pi =>
        { ty := rawByteTy, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .never =>
      (b, (localScalarPointee? T neverTy false).map fun pi =>
        { ty := neverTy, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .nonNull ptNk =>
      match nominalKeyMetaKindLocal? b ptNk 40 with
      | some mk =>
        let ty := Ty.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull
        (b, (localScalarPointee? T ty).map fun pi =>
          { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
      | none => (b, none)
    | .dynMetadata _ =>
      let ty := Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
      (b, (localScalarPointee? T ty).map fun pi =>
        { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
    | .ptrMetadata ptNk =>
      match nominalKeyMetaKindLocal? b ptNk 40 with
      | some .None =>
        let ty := unitTy
        (b, (localScalarPointee? T ty).map fun pi =>
          { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
      | some .ElementCount =>
        let ty := Ty.Int ⟨.Unsigned, Target.ptrSize T⟩
        (b, (localScalarPointee? T ty).map fun pi =>
          { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
      | some (.VTablePointer _) =>
        let ty := Ty.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
        (b, (localScalarPointee? T ty).map fun pi =>
          { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
      | none => (b, none)
    | .pattern baseNk none =>
      resolveNominalKeyConeTy? T b baseNk stubInhab fuel' allowAdtStub
    | .pattern baseNk (some pat) =>
      let (b1, rBase?) := resolveNominalKeyConeTy? T b baseNk stubInhab fuel' allowAdtStub
      match rBase? with
      | none => (b1, none)
      | some rBase =>
        let inh := (MiniRust.Poly.nominalKeyInhabited? T b1 nk 40).getD rBase.pointee.inhabited
        let pi : PointeeInfo := { rBase.pointee with inhabited := inh }
        let ty := .PatternedPrim rBase.ty pat
        (b1, some { rBase with ty, pointee := pi, nominalKey := nk })
    | .slice elemNk =>
      let (b1, rE?) := resolveNominalKeyConeTy? T b elemNk stubInhab fuel'
      match rE? with
      | none => (b1, none)
      | some rE =>
        match rE.pointee.layout, rE.pointee.unsafe_cells with
        | .Sized esz eal, .Sized ecells =>
          let pi : PointeeInfo := {
            layout := .Slice esz eal
            inhabited := true
            unsafe_cells := .Slice ecells
            freeze := rE.pointee.freeze
            unpin := rE.pointee.unpin
          }
          (b1, some {
            ty := .Slice rE.ty
            pointee := pi
            isPointeeOnly := rE.isPointeeOnly
            nominalKey := nk
            rawUnpin? := rE.rawUnpin?
            rawUnsafeUnpin? := rE.rawUnsafeUnpin?
          })
        | _, _ => (b1, none)
    | .array elemNk len =>
      if len < 0 then (b, none)
      else
        let (b1, rE?) := resolveNominalKeyConeTy? T b elemNk stubInhab fuel'
        match rE? with
        | none => (b1, none)
        | some rE =>
          match rE.pointee.layout, rE.pointee.unsafe_cells with
          | .Sized esz eal, .Sized ecells =>
            match Size.fromBytes (esz.bytes * len) with
            | none => (b1, none)
            | some totalSz =>
              if !Target.validSize T totalSz then (b1, none)
              else
                let pi : PointeeInfo := {
                  layout := .Sized totalSz eal
                  inhabited := rE.pointee.inhabited || len == 0
                  unsafe_cells := .Sized (arrayUnsafeCells esz len.toNat ecells)
                  freeze := rE.pointee.freeze
                  unpin := rE.pointee.unpin
                }
                let poOut := rE.isPointeeOnly && len != 0
                (b1, some {
                  ty := .Array rE.ty len
                  pointee := pi
                  isPointeeOnly := poOut
                  nominalKey := nk
                  rawUnpin? := rE.rawUnpin?
                  rawUnsafeUnpin? := rE.rawUnsafeUnpin?
                })
          | _, _ => (b1, none)
    | .ref mutbl ptNk =>
      let vtName? : Option TraitName :=
        if mutbl == .Immutable then
          match ptNk with
          | .adt dId [] [] => ((b.adts.find? (fun (a : PolyAdtDecl) => a.id == dId)).bind (·.vtableTraitId?)).map (⟨mkName ·⟩)
          | _ => none
        else none
      match vtName? with
      | some vtName =>
        let ty := Ty.Ptr (.VTablePtr vtName)
        (b, (localScalarPointee? T ty).map fun pi =>
          { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
      | none =>
        let (b1, rPt?) := resolveNominalKeyConeTy? T b ptNk stubInhab fuel'
        match rPt? with
        | some rPt =>
          let ty := Ty.Ptr (.Ref mutbl rPt.pointee)
          (b1, (localScalarPointee? T ty).map fun pi =>
            { ty, pointee := pi, isPointeeOnly := rPt.isPointeeOnly, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
        | none =>
          match ptNk with
          | .adt ptDecl ptNoms ptConsts =>
            match b1.adts.find? (fun (a : PolyAdtDecl) => a.id == ptDecl) with
            | none => (b1, none)
            | some ptAdt =>
              let mk := (nominalKeyMetaKindLocal? b1 ptNk 40).getD .None
              let (basePi, stubTy) := placeholderPointeeForMeta mk
              let (frz?, ru?, ruu?) := MiniRust.Poly.nominalKeyStructuralMarkers? b1 ptNk 40
              let inh := (MiniRust.Poly.nominalKeyInhabited? T b1 ptNk 40).getD stubInhab
              let frz := frz?.getD true
              let ru := ru?.getD true
              let ruu := ruu?.getD true
              let stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
              let stubEntry : OracleEntry := {
                declId := ptAdt.id
                name := ptAdt.name
                typeArgs := []
                constArgs := ptConsts
                typeArgNominalKeys := ptNoms
                monoTy := stubTy
                pointeeInfo := some stubPi
                rawUnpin? := some ru
                rawUnsafeUnpin? := some ruu
                markerTraitsExact := false
                pointeeOnly := true
                isCycleStub := true
                isCycleScratch := true
              }
              let b2 := upsertOracleEntry b1 stubEntry
              let ty := Ty.Ptr (.Ref mutbl stubPi)
              (b2, (localScalarPointee? T ty).map fun pi =>
                { ty, pointee := pi, isPointeeOnly := true, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
          | _ => (b1, none)
    | .box ptNk allocNk? =>
      let (b1, allocInh?) := match allocNk? with
        | none => (b, some true)
        | some aNk =>
          match aNk with
          | .adt aid [] [] =>
            if (b.adts.find? (fun (a : PolyAdtDecl) => a.id == aid)).map (fun (a : PolyAdtDecl) => a.isGlobalAlloc) |>.getD false then (b, some true) else (b, none)
          | _ => (b, none)
      match allocInh? with
      | none => (b1, none)
      | some _ =>
        let (b2, rPt?) := resolveNominalKeyConeTy? T b1 ptNk stubInhab fuel'
        match rPt? with
        | some rPt =>
          let ty := Ty.Ptr (.Box rPt.pointee)
          (b2, (localScalarPointee? T ty).map fun pi =>
            { ty, pointee := pi, isPointeeOnly := rPt.isPointeeOnly, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
        | none =>
          match ptNk with
          | .adt ptDecl ptNoms ptConsts =>
            match b2.adts.find? (fun (a : PolyAdtDecl) => a.id == ptDecl) with
            | none => (b2, none)
            | some ptAdt =>
              let mk := (nominalKeyMetaKindLocal? b2 ptNk 40).getD .None
              let (basePi, stubTy) := placeholderPointeeForMeta mk
              let (frz?, ru?, ruu?) := MiniRust.Poly.nominalKeyStructuralMarkers? b2 ptNk 40
              let inh := (MiniRust.Poly.nominalKeyInhabited? T b2 ptNk 40).getD stubInhab
              let frz := frz?.getD true
              let ru := ru?.getD true
              let ruu := ruu?.getD true
              let stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
              let stubEntry : OracleEntry := {
                declId := ptAdt.id
                name := ptAdt.name
                typeArgs := []
                constArgs := ptConsts
                typeArgNominalKeys := ptNoms
                monoTy := stubTy
                pointeeInfo := some stubPi
                rawUnpin? := some ru
                rawUnsafeUnpin? := some ruu
                markerTraitsExact := false
                pointeeOnly := true
                isCycleStub := true
                isCycleScratch := true
              }
              let b3 := upsertOracleEntry b2 stubEntry
              let ty := Ty.Ptr (.Box stubPi)
              (b3, (localScalarPointee? T ty).map fun pi =>
                { ty, pointee := pi, isPointeeOnly := true, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
          | _ => (b2, none)
    | .adt dId subNoms subConsts =>
      match b.adts.find? (·.id == dId) with
      | none => (b, none)
      | some a =>
        if a.isBox then
          match subNoms[0]? with
          | none => (b, none)
          | some ptNk =>
            let (b1, rBox?) := resolveNominalKeyConeTy? T b (.box ptNk subNoms[1]?) stubInhab fuel'
            (b1, rBox?.map fun rb => { rb with nominalKey := nk })
        else if a.isPhantomData then
          let (b1, aRU?) := match subNoms[0]? with
            | none => (b, some true)
            | some s0 =>
              let (b', r0?) := resolveNominalKeyConeTy? T b s0 stubInhab fuel'
              (b', r0?.map (·.isRawUnpin) <|> (MiniRust.Poly.nominalKeyStructuralMarkers? b' s0 40).2.1)
          match aRU? with
          | none => (b1, none)
          | some aRU =>
            let ty := placeholderTyForLayout (.Sized Size.ZERO Align.ONE)
            let pi : PointeeInfo := {
              layout := .Sized Size.ZERO Align.ONE, inhabited := true,
              unsafe_cells := .Sized [], freeze := true, unpin := aRU
            }
            (b1, some { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some aRU, rawUnsafeUnpin? := some true })
        else if a.isPhantomPinned then
          let ty := placeholderTyForLayout (.Sized Size.ZERO Align.ONE)
          let pi : PointeeInfo := {
            layout := .Sized Size.ZERO Align.ONE, inhabited := true,
            unsafe_cells := .Sized [], freeze := true, unpin := false
          }
          (b, some { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some false, rawUnsafeUnpin? := some false })
        else if a.isGlobalAlloc then
          let ty := placeholderTyForLayout (.Sized Size.ZERO Align.ONE)
          let pi : PointeeInfo := {
            layout := .Sized Size.ZERO Align.ONE, inhabited := true,
            unsafe_cells := .Sized [], freeze := true, unpin := true
          }
          (b, some { ty, pointee := pi, isPointeeOnly := false, nominalKey := nk, rawUnpin? := some true, rawUnsafeUnpin? := some true })
        else if a.isTuple then
          Id.run do
            let mut bAcc := b
            let mut rSubs : List ResolvedTy := []
            for snk in subNoms do
              let (bNext, rSub?) := resolveNominalKeyConeTy? T bAcc snk stubInhab fuel'
              bAcc := bNext
              match rSub? with
              | some rs => rSubs := rSubs ++ [rs]
              | none => return (bAcc, none)
            match (buildSequentialStruct? T rSubs a.repr.alignModif false false).toOption with
            | none => return (bAcc, none)
            | some rStruct =>
              let poOut := rSubs.any (·.isPointeeOnly)
              return (bAcc, some {
                ty := rStruct.ty
                pointee := rStruct.pointee
                isPointeeOnly := poOut
                nominalKey := nk
                rawUnpin? := some (rSubs.all (·.isRawUnpin))
                rawUnsafeUnpin? := some (rSubs.all (·.isRawUnsafeUnpin))
              })
        else if a.isUnsafeCell || a.isUnsafePinned then
          match subNoms[0]? with
          | none => (b, none)
          | some innerNk =>
            let (b1, rInner?) := resolveNominalKeyConeTy? T b innerNk stubInhab fuel'
            match rInner? with
            | none => (b1, none)
            | some rInner =>
              let isPinned := a.isUnsafePinned
              match (buildTransparentTuple? T [rInner] { transparent := true } true isPinned).toOption with
              | none => (b1, none)
              | some rWrap =>
                let (ru, ruu) := if isPinned then (false, false) else (rInner.isRawUnpin, rInner.isRawUnsafeUnpin)
                let pi : PointeeInfo := { rWrap.pointee with unpin := ru && ruu }
                (b1, some {
                  ty := rWrap.ty
                  pointee := pi
                  isPointeeOnly := rInner.isPointeeOnly
                  nominalKey := nk
                  rawUnpin? := some ru
                  rawUnsafeUnpin? := some ruu
                })
        else
          let matches_ := b.oracle.entries.filter fun e =>
            !e.isCycleStub && !e.isCycleScratch &&
            e.declId == dId && e.constArgs == subConsts &&
            (if subNoms.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == subNoms)
          let chosen? := matches_.find? (fun e => !e.pointeeOnly) <|> matches_.head?
          match chosen? with
          | some e =>
            (b, e.pointeeInfo.map fun epi => {
              ty := e.monoTy
              pointee := epi
              isPointeeOnly := e.pointeeOnly
              nominalKey := nk
              rawUnpin? := e.rawUnpin?
              rawUnsafeUnpin? := e.rawUnsafeUnpin?
            })
          | none =>
            if !allowAdtStub then (b, none)
            else
              let mk := (nominalKeyMetaKindLocal? b nk 40).getD .None
              let (basePi, stubTy) := placeholderPointeeForMeta mk
              let (frz?, ru?, ruu?) := MiniRust.Poly.nominalKeyStructuralMarkers? b nk 40
              let inh := (MiniRust.Poly.nominalKeyInhabited? T b nk 40).getD stubInhab
              let frz := frz?.getD true
              let ru := ru?.getD true
              let ruu := ruu?.getD true
              let stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
              let stubEntry : OracleEntry := {
                declId := a.id
                name := a.name
                typeArgs := []
                constArgs := subConsts
                typeArgNominalKeys := subNoms
                monoTy := stubTy
                pointeeInfo := some stubPi
                rawUnpin? := some ru
                rawUnsafeUnpin? := some ruu
                markerTraitsExact := false
                pointeeOnly := true
                isCycleStub := true
                isCycleScratch := true
              }
              let b1 := upsertOracleEntry b stubEntry
              (b1, some {
                ty := stubTy
                pointee := stubPi
                isPointeeOnly := true
                nominalKey := nk
                rawUnpin? := some ru
                rawUnsafeUnpin? := some ruu
              })
    | .unknown => (b, none)
termination_by structural fuel

mutual
  private def ensurePointeeFieldConeDeps? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (cur : PolyBundle) (env : MonoEnv)
      (fid : PolyTyId) (fuel : Nat := 32) (seenAdts : List Nat := [])
      (behindPtr : Bool := false) : Except String PolyBundle := do
    match fuel with
    | 0 => return cur
    | fuel' + 1 =>
      let d ← getPolyTyDef? cur fid
      match d with
      | .Array elem _ | .Slice elem | .Pattern elem _ =>
        ensurePointeeFieldConeDeps? T prog clientOracle cur env elem fuel' seenAdts behindPtr
      | .Ref _ pt | .RawPtr pt | .PtrMetadata pt | .DynMetadata pt =>
        ensurePointeeFieldConeDeps? T prog clientOracle cur env pt fuel' seenAdts true
      | .Box pt alloc? =>
        let b1 ← match alloc? with
          | some aId => ensurePointeeFieldConeDeps? T prog clientOracle cur env aId fuel' seenAdts behindPtr
          | none => pure cur
        ensurePointeeFieldConeDeps? T prog clientOracle b1 env pt fuel' seenAdts true
      | .Adt subId tArgs cArgs trArgs =>
        let subAdt ← findAdtDecl? cur subId
        if subAdt.isPhantomData || subAdt.isPhantomPinned || subAdt.isGlobalAlloc then
          return cur
        if subAdt.isBox then
          let mut b := cur
          for (t, tIdx) in tArgs.zipIdx do
            b ← ensurePointeeFieldConeDeps? T prog clientOracle b env t fuel' seenAdts (tIdx == 0 || behindPtr)
          return b
        if subAdt.isUnsafeCell || subAdt.isUnsafePinned || subAdt.isTuple then
          let mut b := cur
          for t in tArgs do
            b ← ensurePointeeFieldConeDeps? T prog clientOracle b env t fuel' seenAdts behindPtr
          return b
        let mConsts ← cArgs.mapM (resolveConstInt? T cur env)
        let subNomKeys := tArgs.map (evalPolyNominalTyKey T cur env ·)
        let hasExisting := cur.oracle.entries.any fun e =>
          !e.isCycleStub && !e.isCycleScratch &&
          e.declId == subId && e.constArgs == mConsts &&
          (if subNomKeys.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == subNomKeys)
        if hasExisting then
          let mut b := cur
          for (t, tIdx) in tArgs.zipIdx do
            if adtUsesTypeVarByValue b subAdt tIdx then
              b ← ensurePointeeFieldConeDeps? T prog clientOracle b env t fuel' seenAdts behindPtr
          return b
        if !(subAdt.kind matches .Alias _) && behindPtr && seenAdts.contains subId then
          return cur
        let mut b := cur
        for (t, tIdx) in tArgs.zipIdx do
          if adtUsesTypeVarByValue b subAdt tIdx then
            b ← ensurePointeeFieldConeDeps? T prog clientOracle b env t fuel' seenAdts behindPtr
        match subAdt.kind with
        | .Alias inner =>
          if trArgs.length != subAdt.numTraitClauses then
            return b
          let mut rTys : List ResolvedTy := []
          for (t, tIdx) in tArgs.zipIdx do
            let po := !adtUsesTypeVarByValue b subAdt tIdx
            match resolvePoly? T b env t po (needSelfTrees := false) (needNicheTree := true) with
            | .ok r => rTys := rTys ++ [r]
            | .error _ =>
              match resolveFromCommittedFieldCone? T b env t 24 with
              | some r => rTys := rTys ++ [r]
              | none => return b
          let (rTraits, rTrParents) ← resolveTraitRefsWithParents? T b env trArgs
          let aliasEnv : MonoEnv := {
            tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents
          }
          return ← ensurePointeeFieldConeDeps? T prog clientOracle b aliasEnv inner fuel' seenAdts behindPtr
        | _ => pure ()
        let preResolved : List (Option ResolvedTy) :=
          tArgs.map (resolveFromCommittedFieldCone? T b env · 24)
        let mut synthSuccess? : Option PolyBundle := none
        for stubInhab in [true, false] do
          if synthSuccess?.isSome then break
          let mut seededB := b
          for (t, tIdx) in tArgs.zipIdx do
            if (preResolved.getD tIdx none).isNone then
              seededB ← seedPtrAdtStubs? T seededB env t stubInhab 24
              if !adtUsesTypeVarByValue seededB subAdt tIdx then
                seededB ← seedStubArgForPoly? T seededB env t true stubInhab 64 (some prog)
          let mut rTysForSynth : List ResolvedTy := []
          let mut rTysForEntry : List ResolvedTy := []
          let mut argsOk := true
          let mut allOkWithoutStub := true
          for (t, tIdx) in tArgs.zipIdx do
            if let some rPre := preResolved.getD tIdx none then
              rTysForSynth := rTysForSynth ++ [rPre]
              rTysForEntry := rTysForEntry ++ [rPre]
            else
              let po := !adtUsesTypeVarByValue seededB subAdt tIdx
              let okWithoutStub := (resolvePoly? T b env t po (needSelfTrees := false) (needNicheTree := true)).isOk
              if !okWithoutStub then allOkWithoutStub := false
              match resolvePoly? T seededB env t po (needSelfTrees := false) (needNicheTree := true) with
              | .ok r =>
                rTysForSynth := rTysForSynth ++ [r]
                let rEnt := if okWithoutStub then r else { r with isPointeeOnly := true }
                rTysForEntry := rTysForEntry ++ [rEnt]
              | .error _ =>
                match resolvePoly? T seededB env t true (needSelfTrees := false) (needNicheTree := true) with
                | .ok r =>
                  rTysForSynth := rTysForSynth ++ [r]
                  let rEnt := if okWithoutStub then r else { r with isPointeeOnly := true }
                  rTysForEntry := rTysForEntry ++ [rEnt]
                | .error _ => argsOk := false
          if !argsOk then
            break
          if argsOk && trArgs.length == subAdt.numTraitClauses then
            let (rTraits, rTrParents) ← resolveTraitRefsWithParents? T seededB env trArgs
            let fieldEnv : MonoEnv := {
              tyArgs := rTysForEntry, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents
            }
            let subFieldIds : List PolyTyId := match subAdt.kind with
              | .Struct fs | .Union fs => fs
              | .Enum vs => vs.flatMap (·.2.2)
              | _ => []
            for sfid in subFieldIds do
              seededB ← seedPtrAdtStubs? T seededB fieldEnv sfid stubInhab 24
            match resolveMissingAdt? T prog clientOracle subAdt rTysForSynth mConsts rTraits
                (fun e f =>
                  match resolvePoly? T seededB e f true with
                  | .ok r => .ok r
                  | .error err =>
                    match resolveFromCommittedFieldCone? T seededB e f 24 with
                    | some r => .ok r
                    | none => .error err)
                seededB.cEnumMinBytes rTrParents with
            | .error _ => pure ()
            | .ok rPass1 =>
              let cleanB := stripNewStubs b seededB
              let (ptEx, fEx?, uEx?, uuEx?) :=
                computeSynthesizedEntryExactness T cleanB subAdt fieldEnv rPass1.isRawUnpin rPass1.isRawUnsafeUnpin
              let poOffsets? := poOffsetsFor subAdt rPass1.ty
              let mTys := rTysForEntry.map (·.ty)
              let mPts := rTysForEntry.map (·.pointee)
              let mPo := rTysForEntry.map (·.isPointeeOnly)
              let mNt := normNicheTrees (rTysForEntry.map (·.nicheTree))
              let mDa := normDynAssocs (rTysForEntry.map (·.dynAssocs))
              let mDaArgKeys := normDynAssocArgKeysList (rTysForEntry.map (·.dynAssocArgKeys))
              let mDaValKeys := rTysForEntry.map (·.dynAssocValKeys)
              let mRawMarkers := normRawMarkers (rTysForEntry.map ResolvedTy.rawMarkersOpt)
              let hasByValPoArg : Bool := (rTysForEntry.zipIdx).any fun (r, idx) =>
                adtUsesTypeVarByValue cleanB subAdt idx && r.isPointeeOnly
              let canFull := allOkWithoutStub && !hasByValPoArg &&
                (match subAdt.kind with | .Struct _ | .Union _ | .Enum _ => true | _ => false)
              let frontierEntry : OracleEntry := {
                declId := subAdt.id
                name := subAdt.name
                typeArgs := mTys
                typeArgPointees := mPts
                typeArgPointeeOnly := mPo
                typeArgNicheTrees := mNt
                typeArgDynAssocs := mDa
                typeArgDynAssocArgKeys := mDaArgKeys
                typeArgDynAssocValKeys := mDaValKeys
                typeArgNominalKeys := subNomKeys
                typeArgRawMarkers := mRawMarkers
                constArgs := mConsts
                traitRefs := []
                resolvedTraitArgs := rTraits
                resolvedTraitArgWitnesses := normTraitArgParents rTrParents
                monoTy := rPass1.ty
                pointeeInfo := some rPass1.pointee
                rawUnpin? := rPass1.rawUnpin?
                rawUnsafeUnpin? := rPass1.rawUnsafeUnpin?
                freezeExact? := fEx?
                unpinExact? := uEx?
                unsafeUnpinExact? := uuEx?
                markerTraitsExact := ptEx
                pointeeOnly := !canFull
                pointeeFieldOffsets? := if canFull then none else poOffsets?
                isCycleStub := false
                isCycleScratch := false
              }
              let candB ← ensureAdtFieldConeDeps? T prog clientOracle cleanB subAdt fieldEnv fuel' (subId :: seenAdts)
              let mut refreshedRTys : List ResolvedTy := []
              let mut refreshChanged := false
              for (t, rOld) in tArgs.zip rTysForEntry do
                let rNew := (resolveFromCommittedFieldCone? T candB env t 24).getD rOld
                if rNew != rOld then refreshChanged := true
                refreshedRTys := refreshedRTys ++ [rNew]
              let effEntry : OracleEntry :=
                if !refreshChanged then frontierEntry
                else
                  let effFieldEnv : MonoEnv := {
                    tyArgs := refreshedRTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents
                  }
                  let (rEff, offsEff?) :=
                    match resolveMissingAdt? T prog clientOracle subAdt refreshedRTys mConsts rTraits
                        (fun e f =>
                          match resolvePoly? T candB e f true with
                          | .ok r => .ok r
                          | .error err =>
                            match resolveFromCommittedFieldCone? T candB e f 24 with
                            | some r => .ok r
                            | none => .error err) candB.cEnumMinBytes rTrParents with
                    | .ok rC => (rC, poOffsetsFor subAdt rC.ty)
                    | .error _ => (rPass1, poOffsets?)
                  let (ePtEx, eFEx?, eUEx?, eUuEx?) :=
                    computeSynthesizedEntryExactness T candB subAdt effFieldEnv rEff.isRawUnpin rEff.isRawUnsafeUnpin
                  let hasByValPoRef := (refreshedRTys.zipIdx).any fun (r, idx) =>
                    adtUsesTypeVarByValue candB subAdt idx && r.isPointeeOnly
                  let canFullRef := canFull && !hasByValPoRef && !refreshedRTys.any (·.isPointeeOnly)
                  {
                    declId := subAdt.id
                    name := subAdt.name
                    typeArgs := refreshedRTys.map (·.ty)
                    typeArgPointees := refreshedRTys.map (·.pointee)
                    typeArgPointeeOnly := refreshedRTys.map (·.isPointeeOnly)
                    typeArgNicheTrees := normNicheTrees (refreshedRTys.map (·.nicheTree))
                    typeArgDynAssocs := normDynAssocs (refreshedRTys.map (·.dynAssocs))
                    typeArgDynAssocArgKeys := normDynAssocArgKeysList (refreshedRTys.map (·.dynAssocArgKeys))
                    typeArgDynAssocValKeys := refreshedRTys.map (·.dynAssocValKeys)
                    typeArgNominalKeys := subNomKeys
                    typeArgRawMarkers := normRawMarkers (refreshedRTys.map ResolvedTy.rawMarkersOpt)
                    constArgs := mConsts
                    traitRefs := []
                    resolvedTraitArgs := rTraits
                    resolvedTraitArgWitnesses := normTraitArgParents rTrParents
                    monoTy := rEff.ty
                    pointeeInfo := some rEff.pointee
                    rawUnpin? := rEff.rawUnpin?
                    rawUnsafeUnpin? := rEff.rawUnsafeUnpin?
                    freezeExact? := eFEx?
                    unpinExact? := eUEx?
                    unsafeUnpinExact? := eUuEx?
                    markerTraitsExact := ePtEx
                    pointeeOnly := !canFullRef
                    pointeeFieldOffsets? := if canFullRef then none else offsEff?
                    isCycleStub := false
                    isCycleScratch := false
                  }
              let effEntry := normalizePoStubTypeArgs candB subAdt effEntry
              let committedB := (upsertOracleEntry candB effEntry).withFreshClosures
              match checkOracleEntryHasRepr T (traitsStubProgram committedB) committedB effEntry with
              | .ok () => synthSuccess? := some committedB
              | .error _ =>
                let poFlags := effEntry.typeArgs.map (fun _ => true)
                if !effEntry.pointeeOnly || poFlags != effEntry.typeArgPointeeOnly then
                  let fallbackPo := normalizePoStubTypeArgs candB subAdt { effEntry with
                    typeArgPointeeOnly := poFlags
                    pointeeOnly := true
                    pointeeFieldOffsets? := poOffsets?
                  }
                  let cbPo := (upsertOracleEntry candB fallbackPo).withFreshClosures
                  match checkOracleEntryHasRepr T (traitsStubProgram cbPo) cbPo fallbackPo with
                  | .ok () => synthSuccess? := some cbPo
                  | .error _ => pure ()
                else pure ()
          if preResolved.all Option.isSome then break
        return synthSuccess?.getD b
      | .TypeVar d vid =>
        if d == 0 then
          if let some rArg := env.tyArgs[vid]? then
            if rArg.isPointeeOnly then
              return ← ensureNominalKeyConeDeps? T prog clientOracle cur rArg.nominalKey (some rArg.pointee) fuel' seenAdts behindPtr
        return cur
      | _ => return cur
  termination_by structural fuel

  private def ensureAdtFieldConeDeps? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (cur : PolyBundle) (adt : PolyAdtDecl)
      (env : MonoEnv) (fuel : Nat := 32) (seenAdts : List Nat := []) : Except String PolyBundle := do
    match fuel with
    | 0 => return cur
    | fuel' + 1 =>
      let mut b := cur
      let seen' := if seenAdts.contains adt.id then seenAdts else adt.id :: seenAdts
      match adt.kind with
      | .Struct fs | .Union fs =>
        for fid in fs do
          b ← ensurePointeeFieldConeDeps? T prog clientOracle b env fid fuel' seen' false
      | .Enum vs =>
        for (_, _, fs) in vs do
          for fid in fs do
            b ← ensurePointeeFieldConeDeps? T prog clientOracle b env fid fuel' seen' false
      | .Opaque | .Alias _ => pure ()
      return b
  termination_by structural fuel

  private def ensureNominalKeyConeDeps? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (cur : PolyBundle) (nk : NominalTyKey)
      (targetPi? : Option PointeeInfo := none) (fuel : Nat := 32)
      (seenAdts : List Nat := []) (behindPtr : Bool := false) : Except String PolyBundle := do
    match fuel with
    | 0 => return cur
    | fuel' + 1 =>
      match nk with
      | .array elemNk _ | .slice elemNk | .pattern elemNk _ =>
        ensureNominalKeyConeDeps? T prog clientOracle cur elemNk none fuel' seenAdts behindPtr
      | .ref _ ptNk | .nonNull ptNk | .dynMetadata ptNk | .ptrMetadata ptNk =>
        ensureNominalKeyConeDeps? T prog clientOracle cur ptNk none fuel' seenAdts true
      | .box ptNk allocNk? =>
        let cur1 ← ensureNominalKeyConeDeps? T prog clientOracle cur ptNk none fuel' seenAdts true
        match allocNk? with
        | some aNk => ensureNominalKeyConeDeps? T prog clientOracle cur1 aNk none fuel' seenAdts behindPtr
        | none => return cur1
      | .adt dId subNoms subConsts =>
        let subAdt ← findAdtDecl? cur dId
        if subAdt.isPhantomData || subAdt.isPhantomPinned || subAdt.isGlobalAlloc then
          return cur
        if subAdt.isBox then
          let mut b := cur
          for (snk, sIdx) in subNoms.zipIdx do
            b ← ensureNominalKeyConeDeps? T prog clientOracle b snk none fuel' seenAdts (sIdx == 0 || behindPtr)
          return b
        if subAdt.isUnsafeCell || subAdt.isUnsafePinned || subAdt.isTuple then
          let mut b := cur
          for snk in subNoms do
            b ← ensureNominalKeyConeDeps? T prog clientOracle b snk none fuel' seenAdts behindPtr
          return b
        let mut b := cur
        for (snk, sIdx) in subNoms.zipIdx do
          if adtUsesTypeVarByValue b subAdt sIdx then
            b ← ensureNominalKeyConeDeps? T prog clientOracle b snk none fuel' seenAdts behindPtr
        let hasExisting := b.oracle.entries.any fun e =>
          !e.isCycleStub && !e.isCycleScratch &&
          e.declId == dId && e.constArgs == subConsts &&
          (if subNoms.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == subNoms)
        if hasExisting || (behindPtr && seenAdts.contains dId) then
          return b
        let rTraits? : Option (List ResolvedTraitRef) :=
          if subAdt.numTraitClauses == 0 then some []
          else
            let sample? := b.oracle.entries.find? fun oe =>
              !oe.isCycleStub && !oe.isCycleScratch && oe.declId == dId &&
              oe.resolvedTraitArgs.length == subAdt.numTraitClauses
            match sample? with
            | some oe =>
              oe.resolvedTraitArgs.zipIdx.mapM fun (rtr, ci) =>
                if (subAdt.destructClauseMask.bind (·[ci]?)).getD false then
                  some .UnknownDestruct
                else match rtr with
                | .Builtin trId [] _ =>
                  match b.traits.find? (·.id == trId) with
                  | some tr =>
                    let isSimpleMarker := match tr.langItem with
                      | some "PointeeSized" | some "MetaSized" | some "Sized"
                      | some "Destruct" | some "Freeze" | some "Unpin" | some "Copy" => true
                      | _ => tr.methods.isEmpty && tr.dropSlot?.isNone
                    if isSimpleMarker then some (.Builtin trId [] false) else none
                  | none => none
                | .NoopDestruct | .UnknownDestruct => some .UnknownDestruct
                | _ => none
            | none =>
              match subAdt.destructClauseMask with
              | some mask =>
                if mask.length == subAdt.numTraitClauses && mask.all id then
                  some (List.replicate subAdt.numTraitClauses .UnknownDestruct)
                else none
              | none => none
        let some rTraits := rTraits?
          | return b
        let mut synthSuccess? : Option PolyBundle := none
        for stubInhab in [true, false] do
          if synthSuccess?.isSome then break
          let mut seededB := b
          let mut rTysForSynth : List ResolvedTy := []
          let mut rTysForEntry : List ResolvedTy := []
          let mut argsOk := true
          for (snk, sIdx) in subNoms.zipIdx do
            let allowSubStub := !adtUsesTypeVarByValue b subAdt sIdx
            let (_, rDirect?) := resolveNominalKeyConeTy? T b snk stubInhab 24 false
            let (nextB, rSub?) := resolveNominalKeyConeTy? T seededB snk stubInhab 24 allowSubStub
            seededB := nextB
            match rSub? with
            | none => argsOk := false
            | some r =>
              rTysForSynth := rTysForSynth ++ [r]
              let rEnt := if rDirect?.isSome then r else { r with isPointeeOnly := true }
              rTysForEntry := rTysForEntry ++ [rEnt]
          if argsOk then
            let fieldEnv : MonoEnv := {
              tyArgs := rTysForEntry, constArgs := subConsts, traitArgs := rTraits, traitArgParents := []
            }
            let rSynth? : Option (ResolvedTy × Option (List Nat)) :=
              match resolveMissingAdt? T prog clientOracle subAdt rTysForSynth subConsts rTraits
                  (fun e f =>
                    match resolvePoly? T seededB e f true with
                    | .ok r => .ok r
                    | .error err =>
                      match resolveFromCommittedFieldCone? T seededB e f 24 with
                      | some r => .ok r
                      | none => .error err)
                  seededB.cEnumMinBytes [] with
              | .ok rPass1 => some (rPass1, poOffsetsFor subAdt rPass1.ty)
              | .error _ =>
                targetPi?.map fun tPi =>
                  let (ru?, ruu?) :=
                    (if tPi.unpin then (some true, some true) else (none, none))
                  ({ ty := placeholderTyForPointee tPi, pointee := tPi, rawUnpin? := ru?, rawUnsafeUnpin? := ruu? }, none)
            if let some (rPass1, poOffsets1?) := rSynth? then
              let cleanB := stripNewStubs b seededB
              let tryWithSeen (seenForCone : List Nat) : Except String (Option PolyBundle) := do
                let candB ← ensureAdtFieldConeDeps? T prog clientOracle cleanB subAdt fieldEnv fuel' seenForCone
                let mut refreshedRTys : List ResolvedTy := []
                for (snk, rOld) in subNoms.zip rTysForEntry do
                  let (_, rRef?) := resolveNominalKeyConeTy? T candB snk stubInhab 24 false
                  refreshedRTys := refreshedRTys ++ [rRef?.getD rOld]
                let refreshedFieldEnv : MonoEnv := {
                  tyArgs := refreshedRTys, constArgs := subConsts, traitArgs := rTraits, traitArgParents := []
                }
                let mkEntry (r : ResolvedTy) (offs? : Option (List Nat)) : OracleEntry :=
                  let (ptEx, fEx?, uEx?, uuEx?) :=
                    computeSynthesizedEntryExactness T candB subAdt refreshedFieldEnv r.isRawUnpin r.isRawUnsafeUnpin
                  {
                    declId := subAdt.id
                    name := subAdt.name
                    typeArgs := refreshedRTys.map (·.ty)
                    typeArgPointees := refreshedRTys.map (·.pointee)
                    typeArgPointeeOnly := refreshedRTys.map (·.isPointeeOnly)
                    typeArgNicheTrees := normNicheTrees (refreshedRTys.map (·.nicheTree))
                    typeArgDynAssocs := normDynAssocs (refreshedRTys.map (·.dynAssocs))
                    typeArgDynAssocArgKeys := normDynAssocArgKeysList (refreshedRTys.map (·.dynAssocArgKeys))
                    typeArgDynAssocValKeys := refreshedRTys.map (·.dynAssocValKeys)
                    typeArgNominalKeys := subNoms
                    typeArgRawMarkers := normRawMarkers (refreshedRTys.map ResolvedTy.rawMarkersOpt)
                    constArgs := subConsts
                    traitRefs := []
                    resolvedTraitArgs := rTraits
                    resolvedTraitArgWitnesses := []
                    monoTy := r.ty
                    pointeeInfo := some r.pointee
                    rawUnpin? := r.rawUnpin?
                    rawUnsafeUnpin? := r.rawUnsafeUnpin?
                    freezeExact? := fEx?
                    unpinExact? := uEx?
                    unsafeUnpinExact? := uuEx?
                    markerTraitsExact := ptEx
                    pointeeOnly := true
                    pointeeFieldOffsets? := offs?
                    isCycleStub := false
                    isCycleScratch := false
                  }
                let tryTargetFirst? : Option PolyBundle := match targetPi? with
                  | some tPi =>
                    if tPi != rPass1.pointee then
                      let cands : List (Bool × Bool) :=
                        if tPi.unpin then [(true, true)]
                        else [(rPass1.isRawUnpin, rPass1.isRawUnsafeUnpin), (false, true), (true, false), (false, false)]
                      cands.findSome? fun (ru, ruu) =>
                        let wit? := inferPointeeWitness? T prog candB subAdt refreshedFieldEnv tPi ru ruu
                        let rt : ResolvedTy := {
                          ty := wit?.map (·.ty) |>.getD (opaqueWitnessTy tPi), pointee := tPi,
                          rawUnpin? := some ru, rawUnsafeUnpin? := some ruu
                        }
                        let te := normalizePoStubTypeArgs candB subAdt (mkEntry rt (wit?.bind fun wr => poOffsetsFor subAdt wr.ty))
                        let cb := (upsertOracleEntry candB te).withFreshClosures
                        match checkOracleEntryHasRepr T (traitsStubProgram cb) cb te with
                        | .ok () => some cb
                        | .error _ => none
                    else none
                  | none => none
                match tryTargetFirst? with
                | some cb => return some cb
                | none =>
                  let (rEff, offsEff?) :=
                    match resolveMissingAdt? T prog clientOracle subAdt refreshedRTys subConsts rTraits
                        (fun e f =>
                          match resolvePoly? T candB e f true with
                          | .ok r => .ok r
                          | .error err =>
                            match resolveFromCommittedFieldCone? T candB e f 24 with
                            | some r => .ok r
                            | none => .error err) candB.cEnumMinBytes [] with
                    | .ok rC => (rC, poOffsetsFor subAdt rC.ty)
                    | .error _ => (rPass1, poOffsets1?)
                  let frontierEntry := normalizePoStubTypeArgs candB subAdt (mkEntry rEff offsEff?)
                  let committedB := (upsertOracleEntry candB frontierEntry).withFreshClosures
                  match checkOracleEntryHasRepr T (traitsStubProgram committedB) committedB frontierEntry with
                  | .ok () => return some committedB
                  | .error _ => return none
              match ← tryWithSeen (dId :: seenAdts) with
              | some cb => synthSuccess? := some cb
              | none =>
                if targetPi?.isSome && seenAdts.isEmpty then
                  if let some cb := ← tryWithSeen [] then
                    synthSuccess? := some cb
        return synthSuccess?.getD b
      | _ => return cur
  termination_by structural fuel
end

private def internNomKey? (T : Type) [Target T] (b : PolyBundle) (nk : NominalTyKey)
    (pts : Array PolyTyDef) (trs : Array PolyTraitRefDef)
    (tArgs : List ResolvedTraitRef) (tParents : List TraitParentWitness)
    (fuelI : Nat := 24) :
    Option (PolyTyId × Array PolyTyDef × Array PolyTraitRefDef × List ResolvedTraitRef × List TraitParentWitness) := do
  match fuelI with
  | 0 => none
  | fuelI' + 1 =>
    let pushPt (d : PolyTyDef) (pts1 : Array PolyTyDef) := (pts1.size, pts1.push d)
    match nk with
    | .int it =>
      let (pid, pts1) := pushPt (.Int it) pts
      some (pid, pts1, trs, tArgs, tParents)
    | .bool =>
      let (pid, pts1) := pushPt .Bool pts
      some (pid, pts1, trs, tArgs, tParents)
    | .char =>
      let (pid, pts1) := pushPt .Char pts
      some (pid, pts1, trs, tArgs, tParents)
    | .rawByte =>
      let (pid, pts1) := pushPt .RawByte pts
      some (pid, pts1, trs, tArgs, tParents)
    | .never =>
      let (pid, pts1) := pushPt .Never pts
      some (pid, pts1, trs, tArgs, tParents)
    | .ref mutbl ptNk =>
      let (ptId, pts1, trs1, tArgs1, tParents1) ← internNomKey? T b ptNk pts trs tArgs tParents fuelI'
      let (pid, pts2) := pushPt (.Ref mutbl ptId) pts1
      some (pid, pts2, trs1, tArgs1, tParents1)
    | .box ptNk allocNk? =>
      let (ptId, pts1, trs1, tArgs1, tParents1) ← internNomKey? T b ptNk pts trs tArgs tParents fuelI'
      match allocNk? with
      | none =>
        let (pid, pts2) := pushPt (.Box ptId none) pts1
        some (pid, pts2, trs1, tArgs1, tParents1)
      | some aNk =>
        let (aId, pts2, trs2, tArgs2, tParents2) ← internNomKey? T b aNk pts1 trs1 tArgs1 tParents1 fuelI'
        let (pid, pts3) := pushPt (.Box ptId (some aId)) pts2
        some (pid, pts3, trs2, tArgs2, tParents2)
    | .nonNull ptNk =>
      let (ptId, pts1, trs1, tArgs1, tParents1) ← internNomKey? T b ptNk pts trs tArgs tParents fuelI'
      let (rawId, pts2) := pushPt (.RawPtr ptId) pts1
      let (pid, pts3) := pushPt (.Pattern rawId (some .PatternedPtrNonNull)) pts2
      some (pid, pts3, trs1, tArgs1, tParents1)
    | .dynMetadata ptNk =>
      let (ptId, pts1, trs1, tArgs1, tParents1) ← internNomKey? T b ptNk pts trs tArgs tParents fuelI'
      let (pid, pts2) := pushPt (.DynMetadata ptId) pts1
      some (pid, pts2, trs1, tArgs1, tParents1)
    | .ptrMetadata ptNk =>
      let (ptId, pts1, trs1, tArgs1, tParents1) ← internNomKey? T b ptNk pts trs tArgs tParents fuelI'
      let (pid, pts2) := pushPt (.PtrMetadata ptId) pts1
      some (pid, pts2, trs1, tArgs1, tParents1)
    | .array elemNk len =>
      let (eId, pts1, trs1, tArgs1, tParents1) ← internNomKey? T b elemNk pts trs tArgs tParents fuelI'
      let (pid, pts2) := pushPt (.Array eId (.Int len ⟨.Signed, Target.ptrSize T⟩)) pts1
      some (pid, pts2, trs1, tArgs1, tParents1)
    | .slice elemNk =>
      let (eId, pts1, trs1, tArgs1, tParents1) ← internNomKey? T b elemNk pts trs tArgs tParents fuelI'
      let (pid, pts2) := pushPt (.Slice eId) pts1
      some (pid, pts2, trs1, tArgs1, tParents1)
    | .pattern baseNk pat =>
      let (bId, pts1, trs1, tArgs1, tParents1) ← internNomKey? T b baseNk pts trs tArgs tParents fuelI'
      let (pid, pts2) := pushPt (.Pattern bId pat) pts1
      some (pid, pts2, trs1, tArgs1, tParents1)
    | .adt dId subNoms subConsts =>
      let subAdt ← b.adts.find? (·.id == dId)
      let mut ptsCur := pts
      let mut trsCur := trs
      let mut tArgsCur := tArgs
      let mut tParentsCur := tParents
      let mut subIds : List PolyTyId := []
      for snk in subNoms do
        let (sid, ptsN, trsN, tArgsN, tParentsN) ← internNomKey? T b snk ptsCur trsCur tArgsCur tParentsCur fuelI'
        ptsCur := ptsN; trsCur := trsN; tArgsCur := tArgsN; tParentsCur := tParentsN
        subIds := subIds ++ [sid]
      let matchEntry? := b.oracle.entries.find? fun e =>
        !e.isCycleStub && !e.isCycleScratch &&
        e.declId == dId && e.constArgs == subConsts &&
        (if subNoms.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == subNoms) &&
        e.resolvedTraitArgs.length == subAdt.numTraitClauses
      let (rTrs, rTrPs) ←
        if subAdt.numTraitClauses == 0 then some ([], [])
        else match matchEntry? with
          | some e => some (e.resolvedTraitArgs, e.resolvedTraitArgWitnesses)
          | none =>
            let sample? := b.oracle.entries.find? fun oe =>
              !oe.isCycleStub && !oe.isCycleScratch && oe.declId == dId &&
              oe.resolvedTraitArgs.length == subAdt.numTraitClauses
            match sample? with
            | some oe =>
              let trs? : Option (List ResolvedTraitRef) := oe.resolvedTraitArgs.zipIdx.mapM fun (rtr, ci) =>
                if (subAdt.destructClauseMask.bind (·[ci]?)).getD false then
                  some .UnknownDestruct
                else match rtr with
                | .Builtin trId [] _ => some (.Builtin trId [] false)
                | .NoopDestruct | .UnknownDestruct => some .UnknownDestruct
                | _ => none
              trs?.map fun trs => (trs, [])
            | none =>
              if subAdt.isTuple || subAdt.isBox || subAdt.isUnsafeCell || subAdt.isUnsafePinned ||
                  subAdt.isPhantomData || subAdt.isPhantomPinned || subAdt.isGlobalAlloc then
                some (List.replicate subAdt.numTraitClauses .UnknownDestruct, [])
              else match subAdt.destructClauseMask with
                | some mask =>
                  if mask.length == subAdt.numTraitClauses && mask.all id then
                    some (List.replicate subAdt.numTraitClauses .UnknownDestruct, [])
                  else none
                | none => none
      let mut trIds : List TraitRefId := []
      for (rtr, j) in rTrs.zipIdx do
        let clauseIdx := tArgsCur.length
        trsCur := trsCur.push (.Clause 0 clauseIdx 0)
        trIds := trIds ++ [trsCur.size - 1]
        tArgsCur := tArgsCur ++ [rtr]
        tParentsCur := tParentsCur ++ [rTrPs.getD j .empty]
      let cArgs := subConsts.map fun c => PolyConst.Int c ⟨.Signed, Target.ptrSize T⟩
      let (pid, ptsFinal) := pushPt (.Adt dId subIds cArgs trIds) ptsCur
      some (pid, ptsFinal, trsCur, tArgsCur, tParentsCur)
    | _ => none
termination_by structural fuelI

mutual
  private def ensureGlobalClosureResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (declId : Nat) (fuel : Nat) (frontierDepth : Nat := 3) : Except String (PolyBundle × Bool) := do
    match fuel with
    | 0 => return (b, false)
    | fuel' + 1 =>
      let mut cur := b
      let mut cyc := false
      let mut seenG : List Nat := [declId]
      let mut queueG : List Nat := [declId]
      for _ in [0:cur.globals.size + 1] do
        match queueG with
        | [] => break
        | gid :: rest =>
          queueG := rest
          if let some g := cur.globals.find? (·.id == gid) then
            if g.bytes.isSome then
              let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur
                { tyArgs := [], constArgs := [], traitArgs := [] } g.ty fuel' frontierDepth
              cur := cur'; cyc := cyc || c1
            for r in g.relocations do
              if !seenG.contains r.globalId then
                seenG := r.globalId :: seenG
                queueG := r.globalId :: queueG
      return (cur, cyc)
  termination_by structural fuel

  private def ensureConstResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (env : MonoEnv) (c : PolyConst) (fuel : Nat) (frontierDepth : Nat := 3) : Except String (PolyBundle × Bool) :=
    match fuel with
    | 0 => return (b, false)
    | fuel' + 1 => do
      match c with
      | .SizeOf pty | .AlignOf pty | .TypeId pty | .OffsetOf pty _ _ =>
        let (b', _, cyc) ← ensureTyResolved? T prog clientOracle activeAll activeDirect b env pty fuel' frontierDepth
        return (b', cyc)
      | .FnPtr _ tArgs cArgs trArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env t fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        return (cur, cyc)
      | .TraitFnPtr tr _ tArgs cArgs trArgs selfTy? =>
        let (cur0, cyc0) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env tr fuel' frontierDepth
        let mut cur := cur0
        let mut cyc := cyc0
        if let some sty := selfTy? then
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env sty fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        for t in tArgs do
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env t fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        for tr2 in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr2 fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        return (cur, cyc)
      | .GlobalRef declId tArgs cArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env t fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        let (cur', c2) ← ensureGlobalClosureResolved? T prog clientOracle activeAll activeDirect cur declId fuel' frontierDepth
        return (cur', cyc || c2)
      | .TraitConst tr cid =>
        let (cur0, cyc0) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env tr fuel' frontierDepth
        let mut cur := cur0
        let mut cyc := cyc0
        match ← resolveTraitRef? T cur env tr with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findImpl? cur implId
          if let some (_, gref) := timpl.consts.find? (fun p => p.1 == cid) then
            let implTrParents := extractDirectImplTrParents T cur env tr implId implTrs 64
            let gEnv : MonoEnv := {
              tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs,
              traitArgParents := implTrParents
            }
            for t in gref.typeArgs do
              let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur gEnv t fuel' frontierDepth
              cur := cur'; cyc := cyc || c1
            for ca in gref.constArgs do
              let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur gEnv ca fuel' frontierDepth
              cur := cur'; cyc := cyc || c1
            for gtr in gref.traitRefs do
              let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur gEnv gtr fuel' frontierDepth
              cur := cur'; cyc := cyc || c1
            if let some g := cur.globals.find? (·.id == gref.declId) then
              let hasInitBody := match g.initFun? with
                | some fid => cur.functions.any (·.id == fid)
                | none => false
              if !(g.bytes.isNone && !hasInitBody && !g.isLocal && g.name.startsWith "core::mem::SizedTypeProperties::") then
                let (cur', c2) ← ensureGlobalClosureResolved? T prog clientOracle activeAll activeDirect cur gref.declId fuel' frontierDepth
                cur := cur'; cyc := cyc || c2
        | _ => pure ()
        return (cur, cyc)
      | .VTablePtr _ _ tArgs cArgs trArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env t fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        return (cur, cyc)
      | .TraitVTablePtr tr _ =>
        ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env tr fuel' frontierDepth
      | _ => return (b, false)
  termination_by structural fuel

  private def ensureTraitRefResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (env : MonoEnv) (id : TraitRefId) (fuel : Nat) (frontierDepth : Nat := 3) : Except String (PolyBundle × Bool) :=
    match fuel with
    | 0 => return (b, false)
    | fuel' + 1 => do
      match ← getTraitRef? b id with
      | .Clause d cid _ =>
        if d == 0 then
          let selfCyc := (env.traitArgs[cid]?.map resolvedTraitRefHasCycleStub).getD false
          let parCyc := traitParentWitnessHasCycleStub (env.traitArgParents.getD cid .empty)
          return (b, selfCyc || parCyc)
        else
          return (b, false)
      | .TraitImpl _ _ tArgs cArgs trArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          let isAlreadyPointeeOnly :=
            match resolvePoly? T cur env t true with
            | .ok r => r.isPointeeOnly
            | .error _ => false
          if isAlreadyPointeeOnly then
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth
            cur := cur'; cyc := cyc || c1
          else
            let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth (!activeAll.isEmpty)
            cur := cur'; cyc := cyc || c1 || r.isCycleStub
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        return (cur, cyc)
      | .ParentClause base cid _ pTypeArgs pConstArgs =>
        let (cur0, c0) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env base fuel' frontierDepth
        match ← resolveTraitRef? T cur0 env base with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findImpl? cur0 implId
          let implTrParents := extractDirectImplTrParents T cur0 env base implId implTrs 64
          match timpl.impliedTraitRefs[cid]? with
          | some parentId =>
            let (cur1, c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur0
              { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs,
                traitArgParents := implTrParents } parentId fuel' frontierDepth
            return (cur1, c0 || c1)
          | none => return (cur0, c0)
        | .Builtin _ _ _ =>
          let fromParents? ← match ← getTraitRef? cur0 base with
            | .BuiltinOrAuto _ _ parents _ _ _ => pure parents[cid]?
            | _ => pure none
          match fromParents? with
          | some parentId =>
            let (cur1, c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur0 env parentId fuel' frontierDepth
            return (cur1, c0 || c1)
          | none =>
            let mut cur := cur0
            let mut cyc := c0
            for t in pTypeArgs do
              match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
            for c in pConstArgs do
              match ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
            return (cur, cyc)
        | .Dyn .. =>
          let mut cur := cur0
          let mut cyc := c0
          for t in pTypeArgs do
            match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
          for c in pConstArgs do
            match ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
          return (cur, cyc)
        | _ => return (cur0, c0)
      | .ItemClause base assocId cid _ extraTys extraConsts extraTrs traitTypeArgs traitConstArgs =>
        let (cur0, c0) ← ensureTraitRefResolved? T prog clientOracle activeAll [] b env base fuel' frontierDepth
        let mut cur := cur0
        let mut cyc := c0
        let mut rExtra : List ResolvedTy := []
        for t in extraTys do
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
          let r ← resolvePoly? T cur env t true
          let r' := { r with isCycleStub := r.isCycleStub || c1 }
          cyc := cyc || r'.isCycleStub
          rExtra := rExtra ++ [r']
        let mut mExtraConsts : List Int := []
        for c in extraConsts do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
          mExtraConsts := mExtraConsts ++ [← resolveConstInt? T cur env c]
        let mut rExtraTrs : List ResolvedTraitRef := []
        let mut rExtraParents : List TraitParentWitness := []
        for tr in extraTrs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
          let (rtr, rps) ← resolveTraitRefWithParents? T cur env tr
          if resolvedTraitRefHasCycleStub rtr || traitParentWitnessHasCycleStub rps then cyc := true
          rExtraTrs := rExtraTrs ++ [rtr]
          rExtraParents := rExtraParents ++ [rps]
        match ← resolveTraitRef? T cur env base with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findImpl? cur implId
          let implTrParents := extractDirectImplTrParents T cur env base implId implTrs 64
          match timpl.typeClauses.find? (fun p => p.1 == assocId) with
          | some (_, clauses) =>
            match clauses[cid]? with
            | some clauseId =>
              let (cur1, c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur
                { tyArgs := implTys ++ rExtra, constArgs := implConsts ++ mExtraConsts,
                  traitArgs := implTrs ++ rExtraTrs,
                  traitArgParents := appendTraitArgParents implTrs.length implTrParents rExtraTrs.length rExtraParents }
                clauseId fuel' frontierDepth
              return (cur1, cyc || c1)
            | none => return (cur, cyc)
          | none => return (cur, cyc)
        | .Dyn .. =>
          for t in traitTypeArgs do
            match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
          for c in traitConstArgs do
            match ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
          return (cur, cyc)
        | _ => return (cur, cyc)
      | .BuiltinOrAuto tid isNoop parentRefs assocTypes pointeeSelfTy? _ =>
        if isNoop then
          return (b, false)
        let mut cur := b
        let mut cyc := false
        for pr in parentRefs do
          match ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env pr fuel' frontierDepth with
          | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
          | .error _ => pure ()
        for (_, pty) in assocTypes do
          match ensureTyResolved? T prog clientOracle activeAll activeDirect cur env pty fuel' frontierDepth with
          | .ok (cur', _, c1) => cur := cur'; cyc := cyc || c1
          | .error _ =>
            match ensurePointeeResolved? T prog clientOracle activeAll [] cur env pty fuel' frontierDepth with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
        if let some sTy := pointeeSelfTy? then
          let isDiscKind :=
            ((cur.traits.find? (·.id == tid)).bind (·.langItem)) == some "DiscriminantKind"
          if isDiscKind && activeAll.isEmpty then
            match ensureTyResolved? T prog clientOracle [] [] cur env sTy fuel' frontierDepth with
            | .ok (cur', _, c1) => cur := cur'; cyc := cyc || c1
            | .error _ =>
              match ensurePointeeResolved? T prog clientOracle activeAll [] cur env sTy fuel' frontierDepth with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
          else
            match ensurePointeeResolved? T prog clientOracle activeAll [] cur env sTy fuel' frontierDepth with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
        return (cur, cyc)
      | .Dyn _ tArgs cArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth with
          | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
          | .error _ => pure ()
        for ca in cArgs do
          match ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth with
          | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
          | .error _ => pure ()
        return (cur, cyc)
      | _ => return (b, false)
  termination_by structural fuel

  private def ensurePointeeResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (env : MonoEnv) (id : PolyTyId) (fuel : Nat) (frontierDepth : Nat := 3)
      (depthBias : List Nat := []) : Except String (PolyBundle × Bool) :=
    match fuel with
    | 0 => throw s!"layout resolution recursion limit hit while resolving pointee PolyTyId #{id}"
    | fuel' + 1 => do
      match ← getPolyTyDef? b id with
      | .TypeVar d vid =>
        if d == 0 then
          return (b, (env.tyArgs[vid]?.map (·.isCycleStub)).getD false)
        else
          return (b, false)
      | .Slice elem | .Pattern elem _ =>
        ensurePointeeResolved? T prog clientOracle activeAll activeDirect b env elem fuel' frontierDepth depthBias
      | .Array elem count =>
        let (b1, c1) ← ensurePointeeResolved? T prog clientOracle activeAll activeDirect b env elem fuel' frontierDepth depthBias
        let (b2, c2) ← ensureConstResolved? T prog clientOracle activeAll activeDirect b1 env count fuel' frontierDepth
        return (b2, c1 || c2)
      | .Adt declId tArgs cArgs trArgs =>
        let adt ← findAdtDecl? b declId
        let mut cur := b
        let mut cyc := false
        let mut rTys : List ResolvedTy := []
        for (t, idx) in tArgs.zipIdx do
          let needByValue := adtUsesTypeVarByValue cur adt idx &&
            match resolvePoly? T cur env t true with
            | .ok r => !r.isPointeeOnly
            | .error _ => true
          if needByValue then
            let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth true depthBias
            let r' := { r with isCycleStub := r.isCycleStub || c1 }
            cur := cur'; cyc := cyc || c1 || r'.isCycleStub
            rTys := rTys ++ [r']
          else
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias
            let r ← resolvePoly? T cur' env t true (needSelfTrees := false) (needNicheTree := true)
            let r' := { r with isCycleStub := r.isCycleStub || c1 }
            cur := cur'; cyc := cyc || c1 || r'.isCycleStub
            rTys := rTys ++ [r']
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel' frontierDepth
          cur := cur'; cyc := cyc || c1
        let mConsts ← cArgs.mapM (resolveConstInt? T cur env)
        if trArgs.length != adt.numTraitClauses then
          throw s!"Adt {adt.name} (#{declId}) expects {adt.numTraitClauses} trait args, got {trArgs.length}"
        let (rTraits, rTrParents) ← resolveTraitRefsWithParents? T cur env trArgs
        if rTraits.any resolvedTraitRefHasCycleStub || rTrParents.any traitParentWitnessHasCycleStub then
          cyc := true
        match adt.kind with
        | .Alias inner =>
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll activeDirect cur
            { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents } inner fuel' frontierDepth depthBias
          return (cur', cyc || c1)
        | _ =>
          let mTys := rTys.map (·.ty)
          let mPts := rTys.map (·.pointee)
          let mPo := rTys.map (·.isPointeeOnly)
          let mNt := normNicheTrees (rTys.map (·.nicheTree))
          let mDa := normDynAssocs (rTys.map (·.dynAssocs))
          let mDaArgKeys := normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys))
          let mDaValKeys := rTys.map (·.dynAssocValKeys)
          let mNomKeys := rTys.map (·.nominalKey)
          let mRawMarkers := normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)
          let key : AdtKey := (declId, rTys, mConsts, rTraits)
          let sameDeclDepth := (activeAll.filter (fun k => k.1 == declId)).length + (depthBias.filter (· == declId)).length
          match cur.oracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers with
          | some entry => return (cur, cyc || entry.isCycleStub || entry.isCycleScratch)
          | none =>
            let clientPoHit? : Option PolyBundle :=
              if !activeAll.any (· == key) &&
                  (sameDeclDepth >= frontierDepth || (match adt.kind with | .Opaque => true | _ => false)) then
                match clientOracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers with
                | some ce =>
                  if ce.pointeeOnly && ce.pointeeInfo.isSome then
                    let fieldEnv : MonoEnv := {
                      tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents
                    }
                    let coneCur := match ensureAdtFieldConeDeps? T prog clientOracle cur adt fieldEnv with
                      | .ok b => b
                      | .error _ => cur
                    let candB := (upsertOracleEntry coneCur ce).withFreshClosures
                    match checkOracleEntryHasRepr T (traitsStubProgram candB) candB ce with
                    | .ok () => some candB
                    | .error _ => none
                  else none
                | none => none
              else none
            if let some candB := clientPoHit? then
              return (candB, cyc)
            else
              let embeddedPi? : Option PointeeInfo :=
                if !activeAll.any (· == key) then
                  findEmbeddedPtrPointeeInBundle? T cur adt.id mNomKeys mConsts
                else none
              let embHit? : Option PolyBundle := match embeddedPi? with
                | none => none
                | some embPi =>
                  let fieldEnv : MonoEnv := {
                    tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents
                  }
                  let coneCur := match ensureAdtFieldConeDeps? T prog clientOracle cur adt fieldEnv with
                    | .ok b => b
                    | .error _ => cur
                  let markerCands : List (Bool × Bool) :=
                    if embPi.unpin then [(true, true)]
                    else [(false, true), (true, false), (false, false)]
                  markerCands.findSome? fun (ru, ruu) =>
                    let (ptEx, fEx?, uEx?, uuEx?) :=
                      computeSynthesizedEntryExactness T coneCur adt fieldEnv ru ruu
                    let wit? := inferPointeeWitness? T prog coneCur adt fieldEnv embPi ru ruu
                    let poOffs? := wit?.bind fun wr => poOffsetsFor adt wr.ty
                    let embEntry : OracleEntry := {
                      declId := adt.id
                      name := adt.name
                      typeArgs := mTys
                      typeArgPointees := mPts
                      typeArgPointeeOnly := mPo
                      typeArgNicheTrees := mNt
                      typeArgDynAssocs := mDa
                      typeArgDynAssocArgKeys := mDaArgKeys
                      typeArgDynAssocValKeys := mDaValKeys
                      typeArgNominalKeys := mNomKeys
                      typeArgRawMarkers := mRawMarkers
                      constArgs := mConsts
                      traitRefs := []
                      resolvedTraitArgs := rTraits
                      resolvedTraitArgWitnesses := normTraitArgParents rTrParents
                      monoTy := wit?.map (·.ty) |>.getD (opaqueWitnessTy embPi)
                      pointeeInfo := some embPi
                      rawUnpin? := some ru
                      rawUnsafeUnpin? := some ruu
                      freezeExact? := fEx?
                      unpinExact? := uEx?
                      unsafeUnpinExact? := uuEx?
                      markerTraitsExact := ptEx
                      pointeeOnly := true
                      pointeeFieldOffsets? := poOffs?
                      isCycleStub := false
                      isCycleScratch := false
                    }
                    let embEntry := normalizePoStubTypeArgs coneCur adt embEntry
                    let candB := (upsertOracleEntry coneCur embEntry).withFreshClosures
                    match checkOracleEntryHasRepr T (traitsStubProgram candB) candB embEntry with
                    | .ok () => some candB
                    | .error _ => none
              if let some candB := embHit? then
                return (candB, cyc)
              -- Cyclic `&`/`Box`/pointer-wrapper back-edge to an active ADT: only `PointerMetaKind`
              -- affects the pointer's size/align, so insert a temporary `pointeeOnly` stub for Pass 1;
              -- the enclosing cycle root discards placeholder-tainted entries in Pass 2 and re-keys
              -- all wrappers against its final `monoTy` in Pass 3.
              let hasPoByValArg : Bool := (rTys.zipIdx).any fun (r, idx) =>
                adtUsesTypeVarByValue cur adt idx && r.isPointeeOnly && !r.isCycleStub
              let hasCycleStubByValArg : Bool := (rTys.zipIdx).any fun (r, idx) =>
                adtUsesTypeVarByValue cur adt idx && r.isCycleStub
              if activeAll.any (· == key) || sameDeclDepth >= frontierDepth + 1 || hasCycleStubByValArg then
                let mk ← resolveMetaKind? T cur env id
                let (basePi, stubTy) := placeholderPointeeForMeta mk
                let stubNk : NominalTyKey := .adt adt.id mNomKeys mConsts
                let (frz?, ru?, ruu?) := MiniRust.Poly.nominalKeyStructuralMarkers? cur stubNk 40
                let inh := (MiniRust.Poly.nominalKeyInhabited? T cur stubNk 40).getD true
                let frz := frz?.getD true
                let ru := ru?.getD true
                let ruu := ruu?.getD true
                let stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
                let stubEntry : OracleEntry := {
                  declId := adt.id
                  name := adt.name
                  typeArgs := mTys
                  typeArgPointees := mPts
                  typeArgPointeeOnly := mPo
                  typeArgNicheTrees := mNt
                  typeArgDynAssocs := mDa
                  typeArgDynAssocArgKeys := mDaArgKeys
                  typeArgDynAssocValKeys := mDaValKeys
                  typeArgNominalKeys := mNomKeys
                  typeArgRawMarkers := mRawMarkers
                  constArgs := mConsts
                  traitRefs := []
                  resolvedTraitArgs := rTraits
                  monoTy := stubTy
                  pointeeInfo := some stubPi
                  rawUnpin? := some ru
                  rawUnsafeUnpin? := some ruu
                  markerTraitsExact := false
                  pointeeOnly := true
                  isCycleStub := true
                  isCycleScratch := true
                }
                return (upsertOracleEntry cur stubEntry, true)
              else if (sameDeclDepth == frontierDepth || (hasPoByValArg && !activeAll.any (· == key))) &&
                  !adt.isBox &&
                  (adt.isUnsafeCell || adt.isUnsafePinned ||
                    (match adt.kind with | .Struct _ | .Union _ | .Enum _ => true | _ => false)) then
                let fieldEnv : MonoEnv := {
                  tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents
                }
                let activeAll' := key :: activeAll
                let (pass1B, fieldCyc) ← ensureAdtFieldsResolved? T prog clientOracle activeAll' [] cur adt fieldEnv fuel' none frontierDepth depthBias
                let passOracle : LayoutOracle := if fieldCyc then { entries := [] } else clientOracle
                let rPass1 ← resolveMissingAdt? T prog passOracle adt rTys mConsts rTraits
                  (fun e fid => resolvePoly? T pass1B e fid true) pass1B.cEnumMinBytes rTrParents
                let cleanB := stripNewStubs cur pass1B
                let mkFrontierEntry (baseB : PolyBundle) (r : ResolvedTy) (withOffsets : Bool) : OracleEntry :=
                  let (ptEx, fEx?, uEx?, uuEx?) :=
                    computeSynthesizedEntryExactness T baseB adt fieldEnv r.isRawUnpin r.isRawUnsafeUnpin
                  let poOffsets? := if withOffsets then poOffsetsFor adt r.ty else none
                  {
                    declId := adt.id
                    name := adt.name
                    typeArgs := mTys
                    typeArgPointees := mPts
                    typeArgPointeeOnly := mPo
                    typeArgNicheTrees := mNt
                    typeArgDynAssocs := mDa
                    typeArgDynAssocArgKeys := mDaArgKeys
                    typeArgDynAssocValKeys := mDaValKeys
                    typeArgNominalKeys := mNomKeys
                    typeArgRawMarkers := mRawMarkers
                    constArgs := mConsts
                    traitRefs := []
                    resolvedTraitArgs := rTraits
                    resolvedTraitArgWitnesses := normTraitArgParents rTrParents
                    monoTy := r.ty
                    pointeeInfo := some r.pointee
                    rawUnpin? := r.rawUnpin?
                    rawUnsafeUnpin? := r.rawUnsafeUnpin?
                    freezeExact? := fEx?
                    unpinExact? := uEx?
                    unsafeUnpinExact? := uuEx?
                    markerTraitsExact := ptEx
                    pointeeOnly := true
                    pointeeFieldOffsets? := poOffsets?
                    isCycleStub := false
                    isCycleScratch := false
                  }
                let buildFrontierCone (candEntry : OracleEntry) : Except String PolyBundle := do
                  let withFrontier := (upsertOracleEntry cleanB candEntry).withFreshClosures
                  let coneB ← ensureAdtFieldConeDeps? T prog clientOracle withFrontier adt fieldEnv
                  return coneB.withFreshClosures
                let tryCommitFrontier (candEntry : OracleEntry) : Except String PolyBundle := do
                  let committedB ← buildFrontierCone candEntry
                  let normEntry := normalizePoStubTypeArgs committedB adt candEntry
                  let committedB :=
                    if normEntry.typeArgs != candEntry.typeArgs || normEntry.typeArgPointees != candEntry.typeArgPointees then
                      (upsertOracleEntry committedB normEntry).withFreshClosures
                    else committedB
                  match checkOracleEntryHasRepr T (traitsStubProgram committedB) committedB normEntry with
                  | .ok () => return committedB
                  | .error firstErr =>
                    match resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                        (fun e fid =>
                          match resolvePoly? T committedB e fid true with
                          | .ok r => .ok r
                          | .error err =>
                            match resolveFromCommittedFieldCone? T committedB e fid 24 with
                            | some r => .ok r
                            | none => .error err) committedB.cEnumMinBytes rTrParents with
                    | .ok rRef =>
                      let refEntry := normalizePoStubTypeArgs committedB adt { normEntry with
                        monoTy := rRef.ty
                        pointeeInfo := some rRef.pointee
                        pointeeFieldOffsets? := poOffsetsFor adt rRef.ty
                      }
                      let refB := (upsertOracleEntry committedB refEntry).withFreshClosures
                      checkOracleEntryHasRepr T (traitsStubProgram refB) refB refEntry
                      return refB
                    | .error _ => throw firstErr
                let clientCandB? : Option PolyBundle :=
                  if fieldCyc then
                    match clientOracle.lookup? adt.id mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers with
                    | some ce =>
                      match ce.pointeeInfo with
                      | some cpi =>
                        let cRes : ResolvedTy := {
                          ty := ce.monoTy, pointee := cpi,
                          rawUnpin? := ce.rawUnpin?.orElse (fun _ => rPass1.rawUnpin?),
                          rawUnsafeUnpin? := ce.rawUnsafeUnpin?.orElse (fun _ => rPass1.rawUnsafeUnpin?)
                        }
                        let cEntry := mkFrontierEntry cleanB cRes true
                        let cEntry := match ce.pointeeFieldOffsets? with
                          | some _ => { cEntry with pointeeFieldOffsets? := ce.pointeeFieldOffsets? }
                          | none => cEntry
                        (tryCommitFrontier cEntry).toOption
                      | none => none
                    | none => none
                  else none
                if let some candB := clientCandB? then
                  return (candB, cyc)
                let frontierEntry := normalizePoStubTypeArgs cleanB adt (mkFrontierEntry cleanB rPass1 true)
                match buildFrontierCone frontierEntry with
                | .error err => throw err
                | .ok coneB =>
                  match checkOracleEntryHasRepr T (traitsStubProgram coneB) coneB frontierEntry with
                  | .ok () => return (coneB, cyc)
                  | .error err =>
                    if !fieldCyc then throw err
                    match resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                        (fun e fid =>
                          match resolvePoly? T coneB e fid true with
                          | .ok r => .ok r
                          | .error err2 =>
                            match resolveFromCommittedFieldCone? T coneB e fid 24 with
                            | some r => .ok r
                            | none => .error err2) coneB.cEnumMinBytes rTrParents with
                    | .error _ => throw err
                    | .ok rCone =>
                      let coneEntry := normalizePoStubTypeArgs coneB adt (mkFrontierEntry coneB rCone true)
                      let committedB := (upsertOracleEntry coneB coneEntry).withFreshClosures
                      checkOracleEntryHasRepr T (traitsStubProgram committedB) committedB coneEntry
                      return (committedB, cyc)
              else
                let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll [] cur env id fuel' frontierDepth false depthBias
                return (cur', cyc || c1 || r.isCycleStub)
      | _ =>
        let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll [] b env id fuel' frontierDepth false depthBias
        return (cur', c1 || r.isCycleStub)
  termination_by structural fuel

  private def ensureAdtFieldsResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (actAll actDirect : List AdtKey) (startB : PolyBundle)
      (adt : PolyAdtDecl) (fieldEnv : MonoEnv) (fuel : Nat)
      (prioTy? : Option Ty := none) (frontierDepth : Nat := 3)
      (depthBias : List Nat := []) :
      Except String (PolyBundle × Bool) :=
    match fuel with
    | 0 => throw s!"layout resolution recursion limit hit while resolving fields of `{adt.name}` (#{adt.id})"
    | fuel' + 1 => do
      let mut sb := startB
      let mut fCyc := false
      match adt.kind with
      | .Struct fields =>
        -- When a provisional/final `.Tuple` layout is available (Pass 2/3 of cyclic ADTs), resolve
        -- by-value enum-bearing fields before pointer-only fields so `nicheTree` sees every sibling
        -- enum before any cyclic pointer wrapper (`MyPtr<Node>`, `RefOpt<Node>`) is keyed (`R22-H1`).
        let orderedFields : List PolyTyId := match prioTy? with
          | some (.Tuple tFields _ uField) =>
            let fieldTys : List Ty := tFields.map Prod.snd ++ (match uField with | some u => [u] | none => [])
            if fieldTys.length == fields.length then
              let paired := fields.zip fieldTys
              (paired.filter fun p => tyHasEnum p.2).map Prod.fst ++
              (paired.filter fun p => !tyHasEnum p.2).map Prod.fst
            else fields
          | _ => fields
        for f in orderedFields do
          let (sb', rField, c1) ← ensureTyResolved? T prog clientOracle actAll actDirect sb fieldEnv f fuel' frontierDepth false depthBias
          sb := sb'; fCyc := fCyc || c1 || rField.isCycleStub
      | .Union fields =>
        for f in fields do
          let (sb', rField, c1) ← ensureTyResolved? T prog clientOracle actAll actDirect sb fieldEnv f fuel' frontierDepth false depthBias
          sb := sb'; fCyc := fCyc || c1 || rField.isCycleStub
      | .Enum variants =>
        for (_, _, fs) in variants do
          for f in fs do
            let (sb', rField, c1) ← ensureTyResolved? T prog clientOracle actAll actDirect sb fieldEnv f fuel' frontierDepth false depthBias
            sb := sb'; fCyc := fCyc || c1 || rField.isCycleStub
      | .Opaque | .Alias _ => pure ()
      return (sb, fCyc)
  termination_by structural fuel

  private def ensureTyResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (env : MonoEnv) (id : PolyTyId) (fuel : Nat := 64) (frontierDepth : Nat := 3)
      (allowFrontierCut : Bool := false) (depthBias : List Nat := []) :
      Except String (PolyBundle × ResolvedTy × Bool) :=
    match fuel with
    | 0 => throw s!"layout resolution recursion limit hit on PolyTyId #{id}"
    | fuel' + 1 => do
      match ← getPolyTyDef? b id with
      | .Ref _ pt =>
        let (cur, cyc) ← ensurePointeeResolved? T prog clientOracle activeAll [] b env pt fuel' frontierDepth depthBias
        let r ← resolvePoly? T cur env id
        return (cur, { r with isCycleStub := r.isCycleStub || cyc }, cyc || r.isCycleStub)
      | .Box pt alloc? =>
        let mut cur := b
        let mut cyc := false
        if let some allocId := alloc? then
          let (cur', rAlloc, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env allocId fuel' frontierDepth false depthBias
          cur := cur'; cyc := cyc || c1 || rAlloc.isCycleStub
        let (cur', c2) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env pt fuel' frontierDepth depthBias
        let allCyc := cyc || c2
        let r ← resolvePoly? T cur' env id (allCyc && !activeAll.isEmpty)
        return (cur', { r with isCycleStub := r.isCycleStub || allCyc }, allCyc || r.isCycleStub)
      | .RawPtr pt | .PtrMetadata pt | .DynMetadata pt =>
        match resolvePoly? T b env id with
        | .ok r => return (b, r, r.isCycleStub)
        | .error _ =>
          let (cur, cyc) ← ensurePointeeResolved? T prog clientOracle activeAll [] b env pt fuel' frontierDepth depthBias
          let r ← resolvePoly? T cur env id
          return (cur, { r with isCycleStub := r.isCycleStub || cyc }, cyc || r.isCycleStub)
      | .Array elem count =>
        let (b1, c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect b env count fuel' frontierDepth
        let mCount ← resolveConstInt? T b1 env count
        if mCount == 0 then
          let (b2, c2) ← ensurePointeeResolved? T prog clientOracle activeAll [] b1 env elem fuel' frontierDepth depthBias
          let r ← resolvePoly? T b2 env id (c2 && !activeAll.isEmpty)
          let allCyc := c1 || c2 || r.isCycleStub
          return (b2, { r with isCycleStub := allCyc }, allCyc)
        else
          let (b2, rElem, c2) ← ensureTyResolved? T prog clientOracle activeAll activeDirect b1 env elem fuel' frontierDepth false depthBias
          let r ← resolvePoly? T b2 env id ((c2 || rElem.isCycleStub) && !activeAll.isEmpty)
          let allCyc := c1 || c2 || rElem.isCycleStub || r.isCycleStub
          return (b2, { r with isCycleStub := allCyc }, allCyc)
      | .Slice elem | .Pattern elem _ =>
        let (b1, rElem, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect b env elem fuel' frontierDepth false depthBias
        let c := c1 || rElem.isCycleStub
        let r ← resolvePoly? T b1 env id (c && !activeAll.isEmpty)
        let allCyc := c || r.isCycleStub
        return (b1, { r with isCycleStub := allCyc }, allCyc)
      | .DynTrait _ assocs _ _ assocTraitArgs =>
        let mut cur := b
        let mut cyc := false
        for (_, _, _, pty?) in assocs do
          if let some pty := pty? then
            match ensureTyResolved? T prog clientOracle activeAll activeDirect cur env pty fuel' frontierDepth with
            | .ok (cur', rAssoc, c1) => cur := cur'; cyc := cyc || c1 || rAssoc.isCycleStub
            | .error _ =>
              match ensurePointeeResolved? T prog clientOracle activeAll [] cur env pty fuel' frontierDepth with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
        for aarg? in assocTraitArgs do
          if let some (ts, cs) := aarg? then
            for t in ts do
              match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
            for c in cs do
              match ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
        let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
        let allCyc := cyc || r.isCycleStub
        return (cur, { r with isCycleStub := allCyc }, allCyc)
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        let (cur0, cyc0) ← ensureTraitRefResolved? T prog clientOracle activeAll [] b env trId fuel' frontierDepth
        let mut cur := cur0
        let mut cyc := cyc0
        let rTr ← resolveTraitRef? T cur env trId
        if resolvedTraitRefHasCycleStub rTr then cyc := true
        match rTr with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findImpl? cur implId
          let some (_, assocPolyTy) := timpl.types.find? (fun p => p.1 == assocId)
            | throw s!"TraitImpl {timpl.name} missing associated type {assocId}"
          let mut rExtra : List ResolvedTy := []
          for (t, idx) in extraTys.zipIdx do
            let byVal := tyUsesTypeVarByValue cur (implTys.length + idx) assocPolyTy
            if byVal then
              let directByVal := tyUsesTypeVarDirectlyByValue cur (implTys.length + idx) assocPolyTy
              let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll (if directByVal then activeDirect else []) cur env t fuel' frontierDepth
              let r' := { r with isCycleStub := r.isCycleStub || c1 }
              cur := cur'; cyc := cyc || c1 || r'.isCycleStub
              rExtra := rExtra ++ [r']
            else
              let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth
              let r ← resolvePoly? T cur' env t true
              let r' := { r with isCycleStub := r.isCycleStub || c1 }
              cur := cur'; cyc := cyc || c1 || r'.isCycleStub
              rExtra := rExtra ++ [r']
          let mut mExtraConsts : List Int := []
          for c in extraConsts do
            let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth
            cur := cur'; cyc := cyc || c1
            mExtraConsts := mExtraConsts ++ [← resolveConstInt? T cur env c]
          let mut rExtraTrs : List ResolvedTraitRef := []
          let mut rExtraParents : List TraitParentWitness := []
          for tr in extraTrs do
            let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel' frontierDepth
            cur := cur'; cyc := cyc || c1
            let (rtr, rps) ← resolveTraitRefWithParents? T cur env tr
            if resolvedTraitRefHasCycleStub rtr || traitParentWitnessHasCycleStub rps then cyc := true
            rExtraTrs := rExtraTrs ++ [rtr]
            rExtraParents := rExtraParents ++ [rps]
          let implTrParents := extractDirectImplTrParents T cur env trId implId implTrs 64
          let subEnv : MonoEnv := {
            tyArgs := implTys ++ rExtra
            constArgs := implConsts ++ mExtraConsts
            traitArgs := implTrs ++ rExtraTrs
            traitArgParents := appendTraitArgParents implTrs.length implTrParents rExtraTrs.length rExtraParents
          }
          let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur subEnv assocPolyTy fuel' frontierDepth
          let allCyc := cyc || c1 || r.isCycleStub
          return (cur', { r with isCycleStub := allCyc }, allCyc)
        | .Builtin _ assocTypes _ =>
          for t in extraTys do
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth
            cur := cur'; cyc := cyc || c1
          for c in extraConsts do
            let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth
            cur := cur'; cyc := cyc || c1
          for tr in extraTrs do
            let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel' frontierDepth
            cur := cur'; cyc := cyc || c1
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) =>
            let allCyc := cyc || r.isCycleStub
            return (cur, { r with isCycleStub := allCyc }, allCyc)
          | none =>
            match ← getTraitRef? cur trId with
            | .BuiltinOrAuto _ false _ polyAssocs _ _ =>
              match polyAssocs.find? (fun p => p.1 == assocId) with
              | some (_, assocPolyTy) =>
                let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env assocPolyTy fuel' frontierDepth
                let allCyc := cyc || c1 || r.isCycleStub
                return (cur', { r with isCycleStub := allCyc }, allCyc)
              | none =>
                let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
                let allCyc := cyc || r.isCycleStub
                return (cur, { r with isCycleStub := allCyc }, allCyc)
            | _ =>
              let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
              let allCyc := cyc || r.isCycleStub
              return (cur, { r with isCycleStub := allCyc }, allCyc)
        | _ =>
          for t in extraTys do
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth
            cur := cur'; cyc := cyc || c1
          for c in extraConsts do
            let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' frontierDepth
            cur := cur'; cyc := cyc || c1
          for tr in extraTrs do
            let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel' frontierDepth
            cur := cur'; cyc := cyc || c1
          let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
          let allCyc := cyc || r.isCycleStub
          return (cur, { r with isCycleStub := allCyc }, allCyc)
      | .Adt declId tArgs cArgs trArgs =>
        let adt ← findAdtDecl? b declId
        let sameDeclDepth := (activeAll.filter (fun k => k.1 == declId)).length + (depthBias.filter (· == declId)).length
        if allowFrontierCut && sameDeclDepth >= frontierDepth && !activeDirect.any (·.1 == declId) &&
            !adt.isBox &&
            (adt.isUnsafeCell || adt.isUnsafePinned ||
              (match adt.kind with | .Struct _ | .Union _ | .Enum _ => true | _ => false)) then
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] b env id fuel' frontierDepth depthBias
          let r ← resolvePoly? T cur' env id true (needSelfTrees := false) (needNicheTree := true)
          let allCyc := c1 || r.isCycleStub
          return (cur', { r with isCycleStub := allCyc }, allCyc)
        let mut cur := b
        let mut argCyc := false
        let mut rTys : List ResolvedTy := []
        for (t, idx) in tArgs.zipIdx do
          if adtUsesTypeVarByValue cur adt idx then
            let directByVal := adtUsesTypeVarDirectlyByValue cur adt idx
            let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll (if directByVal then activeDirect else []) cur env t fuel' frontierDepth allowFrontierCut depthBias
            let r' := { r with isCycleStub := r.isCycleStub || c1 }
            cur := cur'; argCyc := argCyc || c1 || r'.isCycleStub
            rTys := rTys ++ [r']
          else
            -- `adt` only mentions parameter `idx` behind a pointer (e.g. `NonNull<T>`, `MyRef<T>`)
            -- or not at all (`PhantomData<T>`), so `PointeeInfo` suffices and breaks cycles.
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' frontierDepth depthBias
            let r ← resolvePoly? T cur' env t true (needSelfTrees := false) (needNicheTree := true)
            let r' := { r with isCycleStub := r.isCycleStub || c1 }
            cur := cur'; argCyc := argCyc || c1 || r'.isCycleStub
            rTys := rTys ++ [r']
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' frontierDepth
          cur := cur'; argCyc := argCyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel' frontierDepth
          cur := cur'; argCyc := argCyc || c1
        let mConsts ← cArgs.mapM (resolveConstInt? T cur env)
        if trArgs.length != adt.numTraitClauses then
          throw s!"Adt {adt.name} (#{declId}) expects {adt.numTraitClauses} trait args, got {trArgs.length}"
        let (rTraits, rTrParents) ← resolveTraitRefsWithParents? T cur env trArgs
        if rTraits.any resolvedTraitRefHasCycleStub || rTrParents.any traitParentWitnessHasCycleStub then
          argCyc := true
        match adt.kind with
        | .Alias inner =>
          let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur
            { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents } inner fuel' frontierDepth
          let allCyc := argCyc || c1 || r.isCycleStub
          return (cur', { r with isCycleStub := allCyc }, allCyc)
        | _ =>
          let mTys := rTys.map (·.ty)
          let mPts := rTys.map (·.pointee)
          let mPo := rTys.map (·.isPointeeOnly)
          let mNt := normNicheTrees (rTys.map (·.nicheTree))
          let mDa := normDynAssocs (rTys.map (·.dynAssocs))
          let mDaArgKeys := normDynAssocArgKeysList (rTys.map (·.dynAssocArgKeys))
          let mDaValKeys := rTys.map (·.dynAssocValKeys)
          let mNomKeys := rTys.map (·.nominalKey)
          let mRawMarkers := normRawMarkers (rTys.map ResolvedTy.rawMarkersOpt)
          let key : AdtKey := (declId, rTys, mConsts, rTraits)
          if activeDirect.any (· == key) then
            throw s!"by-value cyclic ADT `{adt.name}` (#{declId}) has infinite size"
          let hasPoByValArg : Bool := (rTys.zipIdx).any fun (r, idx) =>
            adtUsesTypeVarByValue cur adt idx && r.isPointeeOnly && !r.isCycleStub
          if allowFrontierCut && hasPoByValArg && !activeAll.isEmpty && !adt.isBox &&
              (adt.isUnsafeCell || adt.isUnsafePinned ||
                (match adt.kind with | .Struct _ | .Union _ | .Enum _ => true | _ => false)) then
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env id fuel' frontierDepth
            let r ← resolvePoly? T cur' env id true (needSelfTrees := false) (needNicheTree := true)
            let allCyc := argCyc || c1 || r.isCycleStub
            return (cur', { r with isCycleStub := allCyc }, allCyc)
          let existingEntry? :=
            cur.oracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers
          let needUpgradePo : Bool := match existingEntry? with
            | some entry =>
              entry.pointeeOnly && !entry.isCycleStub && !activeAll.any (· == key) &&
              (match adt.kind with | .Struct _ | .Union _ | .Enum _ => true | _ => false)
            | none => false
          if let some entry := existingEntry? then
            if !needUpgradePo then
              let isCycleStub := entry.isCycleStub || (entry.pointeeOnly && activeAll.any (· == key))
              let r ← resolvePoly? T cur env id isCycleStub (needSelfTrees := !isCycleStub)
              let cyc := argCyc || isCycleStub || entry.isCycleScratch
              return (cur, { r with isCycleStub := r.isCycleStub || cyc }, cyc)
          let prevFrontierPi? : Option PointeeInfo :=
            if needUpgradePo then existingEntry?.bind (·.pointeeInfo) else none
          let embeddedPiEntry? : Option OracleEntry :=
            if needUpgradePo || activeAll.any (· == key) then none
            else
              (findEmbeddedPtrPointeeInBundle? T cur adt.id mNomKeys mConsts).map fun epi => {
                declId := adt.id, name := adt.name, typeArgs := mTys, constArgs := mConsts,
                monoTy := placeholderTyForPointee epi, pointeeInfo := some epi,
                markerTraitsExact := false, pointeeOnly := true
              }
          let embeddedAdtTy? : Option Ty :=
            if activeAll.any (· == key) then none
            else findEmbeddedAdtTyInBundle? T cur adt.id mNomKeys mConsts
          let targetPoEntry? : Option OracleEntry :=
            if needUpgradePo then existingEntry?
            else match clientOracle.lookup? adt.id mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers with
              | some ce => if ce.pointeeOnly then some ce else embeddedPiEntry?
              | none => embeddedPiEntry?
          if activeAll.any (· == key) then
            -- Pointer-mediated mutual cycle back-edge (e.g. `LeafNode -> NonNull -> InternalNode -> LeafNode`):
            -- `key` crossed a pointer boundary before reaching this by-value occurrence, so insert
            -- a temporary `pointeeOnly` stub for Pass 1 and propagate `cyc = true` to the root.
            let mk ← resolveMetaKind? T cur env id
            let (basePi, stubTy) := placeholderPointeeForMeta mk
            let stubNk : NominalTyKey := .adt adt.id mNomKeys mConsts
            let (frz?, ru?, ruu?) := MiniRust.Poly.nominalKeyStructuralMarkers? cur stubNk 40
            let inh := (MiniRust.Poly.nominalKeyInhabited? T cur stubNk 40).getD true
            let frz := frz?.getD true
            let ru := ru?.getD true
            let ruu := ruu?.getD true
            let stubPi := { basePi with inhabited := inh, freeze := frz, unpin := ru && ruu }
            let stubEntry : OracleEntry := {
              declId := adt.id
              name := adt.name
              typeArgs := mTys
              typeArgPointees := mPts
              typeArgPointeeOnly := mPo
              typeArgNicheTrees := mNt
              typeArgDynAssocs := mDa
              typeArgDynAssocArgKeys := mDaArgKeys
              typeArgDynAssocValKeys := mDaValKeys
              typeArgNominalKeys := mNomKeys
              typeArgRawMarkers := mRawMarkers
              constArgs := mConsts
              traitRefs := []
              resolvedTraitArgs := rTraits
              monoTy := stubTy
              pointeeInfo := some stubPi
              rawUnpin? := some ru
              rawUnsafeUnpin? := some ruu
              markerTraitsExact := false
              pointeeOnly := true
              isCycleStub := true
              isCycleScratch := true
            }
            return (upsertOracleEntry cur stubEntry,
              { ty := stubTy, pointee := stubPi, isPointeeOnly := true, isCycleStub := true,
                nominalKey := .adt adt.id mNomKeys mConsts,
                rawUnpin? := some ru, rawUnsafeUnpin? := some ruu }, true)
          let baseBundle := cur
          let fieldEnv : MonoEnv := {
            tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits, traitArgParents := rTrParents
          }
          let activeAll' := key :: activeAll
          let activeDirect' := key :: activeDirect
          -- Pass 1: resolve fields, allowing `&`/`Box`/pointer-wrapper back-edges to use a stub.
          let (pass1B, fieldCyc) ←
            ensureAdtFieldsResolved? T prog clientOracle activeAll' activeDirect' baseBundle adt fieldEnv fuel' none frontierDepth depthBias
          let (rPass1, usedClientCe) ←
            if fieldCyc then
              -- Allow cycle stubs during Pass 1 provisional layout computation (including when
              -- a field wraps a cyclic `.TraitType` wrapper like `Wrap<A>` whose `byVal` flag
              -- is conservatively `true`, `R26-H5`); Pass 2 & Pass 3 enforce strict
              -- `allowPointeeOnly := false` against the real committed entry.
              let allowPo := true
              match clientOracle.lookup? adt.id mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers with
              | some ce =>
                match ce.pointeeOnly, ce.pointeeInfo with
                | false, some pi =>
                  pure ({ ty := ce.monoTy, pointee := pi, rawUnpin? := ce.rawUnpin?, rawUnsafeUnpin? := ce.rawUnsafeUnpin? }, true)
                | _, _ =>
                  pure (← resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                    (fun e fid => resolvePoly? T pass1B e fid allowPo) pass1B.cEnumMinBytes rTrParents targetPoEntry?, false)
              | none =>
                pure (← resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                  (fun e fid => resolvePoly? T pass1B e fid allowPo) pass1B.cEnumMinBytes rTrParents targetPoEntry?, false)
            else
              pure (← resolveMissingAdt? T prog clientOracle adt rTys mConsts rTraits
                (fun e fid => resolvePoly? T pass1B e fid) pass1B.cEnumMinBytes rTrParents targetPoEntry? embeddedAdtTy?, false)
          if !fieldCyc then
            let (ptEx, fEx?, uEx?, uuEx?) :=
              computeSynthesizedEntryExactness T pass1B adt fieldEnv rPass1.isRawUnpin rPass1.isRawUnsafeUnpin
            let newEntry : OracleEntry := {
              declId := adt.id
              name := adt.name
              typeArgs := mTys
              typeArgPointees := mPts
              typeArgPointeeOnly := mPo
              typeArgNicheTrees := mNt
              typeArgDynAssocs := mDa
              typeArgDynAssocArgKeys := mDaArgKeys
              typeArgDynAssocValKeys := mDaValKeys
              typeArgNominalKeys := mNomKeys
              typeArgRawMarkers := mRawMarkers
              constArgs := mConsts
              traitRefs := []
              resolvedTraitArgs := rTraits
              resolvedTraitArgWitnesses := normTraitArgParents rTrParents
              monoTy := rPass1.ty
              pointeeInfo := some rPass1.pointee
              rawUnpin? := rPass1.rawUnpin?
              rawUnsafeUnpin? := rPass1.rawUnsafeUnpin?
              freezeExact? := fEx?
              unpinExact? := uEx?
              unsafeUnpinExact? := uuEx?
              markerTraitsExact := ptEx
              pointeeOnly := false
              isCycleScratch := argCyc
            }
            if let some oldPi := prevFrontierPi? then
              if newEntry.pointeeInfo != some oldPi then
                throw s!"by-value upgrade of pointeeOnly ADT `{adt.name}` (#{adt.id}) changed PointeeInfo"
            let upgradedNk : NominalTyKey := .adt adt.id mNomKeys mConsts
            let committedB :=
              let b1 := upsertOracleEntry pass1B newEntry
              if prevFrontierPi?.isSome || argCyc then purgeStalePointeeWrappers b1 upgradedNk (some rPass1.pointee) else b1
            let rResolved ← resolvePoly? T committedB env id (argCyc && !activeAll.isEmpty)
            return (committedB, { rResolved with isCycleStub := rResolved.isCycleStub || argCyc }, argCyc)
          else if !activeAll.isEmpty then
            -- Inside an outer active cycle: return Pass 1's exact `PointeeInfo` via scratch so
            -- the outermost cycle root computes its exact `PointeeInfo` before Pass 2 & 3.
            let (ptEx, fEx?, uEx?, uuEx?) :=
              computeSynthesizedEntryExactness T pass1B adt fieldEnv rPass1.isRawUnpin rPass1.isRawUnsafeUnpin
            let tempEntry : OracleEntry := {
              declId := adt.id
              name := adt.name
              typeArgs := mTys
              typeArgPointees := mPts
              typeArgPointeeOnly := mPo
              typeArgNicheTrees := mNt
              typeArgDynAssocs := mDa
              typeArgDynAssocArgKeys := mDaArgKeys
              typeArgDynAssocValKeys := mDaValKeys
              typeArgNominalKeys := mNomKeys
              typeArgRawMarkers := mRawMarkers
              constArgs := mConsts
              traitRefs := []
              resolvedTraitArgs := rTraits
              resolvedTraitArgWitnesses := normTraitArgParents rTrParents
              monoTy := rPass1.ty
              pointeeInfo := some rPass1.pointee
              rawUnpin? := rPass1.rawUnpin?
              rawUnsafeUnpin? := rPass1.rawUnsafeUnpin?
              freezeExact? := fEx?
              unpinExact? := uEx?
              unsafeUnpinExact? := uuEx?
              markerTraitsExact := ptEx
              pointeeOnly := false
              isCycleScratch := true
            }
            return (upsertOracleEntry pass1B tempEntry,
              { rPass1 with isCycleStub := true, nominalKey := .adt adt.id mNomKeys mConsts }, true)
          else
            -- Pass 2 (outermost cycle root): discard Pass-1 cycle-tainted scratch while preserving
            -- genuinely acyclic field dependencies (e.g. `#[repr(C)]` enum fields needed for
            -- cyclic `nicheTree` keys, `R22-H1`), seed `rPass1`'s provisional layout, compute
            -- `rFinal`, and check `rFinal.pointee == rPass1.pointee`.
            let cleanBaseB : PolyBundle := {
              pass1B with oracle := { entries := pass1B.oracle.entries.filter (!·.isCycleScratch) }
            }
            let (seedPtEx, seedFEx?, seedUEx?, seedUuEx?) :=
              computeSynthesizedEntryExactness T cleanBaseB adt fieldEnv rPass1.isRawUnpin rPass1.isRawUnsafeUnpin
            let seededEntry : OracleEntry := {
              declId := adt.id
              name := adt.name
              typeArgs := mTys
              typeArgPointees := mPts
              typeArgPointeeOnly := mPo
              typeArgNicheTrees := mNt
              typeArgDynAssocs := mDa
              typeArgDynAssocArgKeys := mDaArgKeys
              typeArgDynAssocValKeys := mDaValKeys
              typeArgNominalKeys := mNomKeys
              typeArgRawMarkers := mRawMarkers
              constArgs := mConsts
              traitRefs := []
              resolvedTraitArgs := rTraits
              resolvedTraitArgWitnesses := normTraitArgParents rTrParents
              monoTy := rPass1.ty
              pointeeInfo := some rPass1.pointee
              rawUnpin? := rPass1.rawUnpin?
              rawUnsafeUnpin? := rPass1.rawUnsafeUnpin?
              freezeExact? := seedFEx?
              unpinExact? := seedUEx?
              unsafeUnpinExact? := seedUuEx?
              markerTraitsExact := seedPtEx
              pointeeOnly := false
            }
            let seededB := upsertOracleEntry cleanBaseB seededEntry
            let subDepthBias := adt.id :: depthBias
            let (pass2B, _) ←
              ensureAdtFieldsResolved? T prog clientOracle [] [] seededB adt fieldEnv fuel' (some rPass1.ty) frontierDepth subDepthBias
            let rFinal ← resolveMissingAdt? T prog clientOracle adt rTys mConsts rTraits
              (fun e fid => resolvePoly? T pass2B e fid) pass2B.cEnumMinBytes rTrParents targetPoEntry? embeddedAdtTy?
            let (rFinal, pass2B, pass3ClientOracle, pass3EmbeddedTy?) ←
              if rFinal.pointee != rPass1.pointee ||
                  rFinal.isRawUnpin != rPass1.isRawUnpin ||
                  rFinal.isRawUnsafeUnpin != rPass1.isRawUnsafeUnpin then
                if !usedClientCe then
                  let (rePtEx, reFEx?, reUEx?, reUuEx?) :=
                    computeSynthesizedEntryExactness T cleanBaseB adt fieldEnv rFinal.isRawUnpin rFinal.isRawUnsafeUnpin
                  let reSeededEntry : OracleEntry := {
                    seededEntry with
                    monoTy := rFinal.ty
                    pointeeInfo := some rFinal.pointee
                    rawUnpin? := rFinal.rawUnpin?
                    rawUnsafeUnpin? := rFinal.rawUnsafeUnpin?
                    freezeExact? := reFEx?
                    unpinExact? := reUEx?
                    unsafeUnpinExact? := reUuEx?
                    markerTraitsExact := rePtEx
                  }
                  let reSeededB := upsertOracleEntry cleanBaseB reSeededEntry
                  let (rePass2B, _) ←
                    ensureAdtFieldsResolved? T prog clientOracle [] [] reSeededB adt fieldEnv fuel' (some rFinal.ty) frontierDepth subDepthBias
                  let rFinal2 ← resolveMissingAdt? T prog clientOracle adt rTys mConsts rTraits
                    (fun e fid => resolvePoly? T rePass2B e fid) rePass2B.cEnumMinBytes rTrParents targetPoEntry? embeddedAdtTy?
                  if rFinal2.pointee != rFinal.pointee ||
                      rFinal2.isRawUnpin != rFinal.isRawUnpin ||
                      rFinal2.isRawUnsafeUnpin != rFinal.isRawUnsafeUnpin then
                    throw s!"cyclic ADT `{adt.name}` (#{adt.id}) PointeeInfo did not reach a fixed point"
                  pure (rFinal2, rePass2B, clientOracle, embeddedAdtTy?)
                else
                  let rPass1Fb ← resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                    (fun e fid => resolvePoly? T pass1B e fid true) pass1B.cEnumMinBytes rTrParents targetPoEntry?
                  let (fbPtEx, fbFEx?, fbUEx?, fbUuEx?) :=
                    computeSynthesizedEntryExactness T cleanBaseB adt fieldEnv rPass1Fb.isRawUnpin rPass1Fb.isRawUnsafeUnpin
                  let fbSeededEntry : OracleEntry := {
                    seededEntry with
                    monoTy := rPass1Fb.ty
                    pointeeInfo := some rPass1Fb.pointee
                    rawUnpin? := rPass1Fb.rawUnpin?
                    rawUnsafeUnpin? := rPass1Fb.rawUnsafeUnpin?
                    freezeExact? := fbFEx?
                    unpinExact? := fbUEx?
                    unsafeUnpinExact? := fbUuEx?
                    markerTraitsExact := fbPtEx
                  }
                  let fbSeededB := upsertOracleEntry cleanBaseB fbSeededEntry
                  let (fbPass2B, _) ←
                    ensureAdtFieldsResolved? T prog clientOracle [] [] fbSeededB adt fieldEnv fuel' (some rPass1Fb.ty) frontierDepth subDepthBias
                  let rFinalFb ← resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                    (fun e fid => resolvePoly? T fbPass2B e fid) fbPass2B.cEnumMinBytes rTrParents targetPoEntry?
                  if rFinalFb.pointee != rPass1Fb.pointee ||
                      rFinalFb.isRawUnpin != rPass1Fb.isRawUnpin ||
                      rFinalFb.isRawUnsafeUnpin != rPass1Fb.isRawUnsafeUnpin then
                    throw s!"cyclic ADT `{adt.name}` (#{adt.id}) PointeeInfo did not reach a fixed point"
                  pure (rFinalFb, fbPass2B, ({ entries := [] } : LayoutOracle), none)
              else
                pure (rFinal, pass2B, clientOracle, embeddedAdtTy?)
            -- Pass 3: discard Pass 2 scratch, commit `finalEntry` with the real `rFinal.ty`,
            -- and re-resolve all fields cleanly so every wrapper/mutual entry is keyed by `rFinal.ty`.
            let (finalPtEx, finalFEx?, finalUEx?, finalUuEx?) :=
              computeSynthesizedEntryExactness T pass2B adt fieldEnv rFinal.isRawUnpin rFinal.isRawUnsafeUnpin
            let finalEntry : OracleEntry := {
              declId := adt.id
              name := adt.name
              typeArgs := mTys
              typeArgPointees := mPts
              typeArgPointeeOnly := mPo
              typeArgNicheTrees := mNt
              typeArgDynAssocs := mDa
              typeArgDynAssocArgKeys := mDaArgKeys
              typeArgDynAssocValKeys := mDaValKeys
              typeArgNominalKeys := mNomKeys
              typeArgRawMarkers := mRawMarkers
              constArgs := mConsts
              traitRefs := []
              resolvedTraitArgs := rTraits
              resolvedTraitArgWitnesses := normTraitArgParents rTrParents
              monoTy := rFinal.ty
              pointeeInfo := some rFinal.pointee
              rawUnpin? := rFinal.rawUnpin?
              rawUnsafeUnpin? := rFinal.rawUnsafeUnpin?
              freezeExact? := finalFEx?
              unpinExact? := finalUEx?
              unsafeUnpinExact? := finalUuEx?
              markerTraitsExact := finalPtEx
              pointeeOnly := false
            }
            if let some oldPi := prevFrontierPi? then
              if finalEntry.pointeeInfo != some oldPi then
                throw s!"by-value upgrade of pointeeOnly ADT `{adt.name}` (#{adt.id}) changed PointeeInfo"
            let upgradedNk : NominalTyKey := .adt adt.id mNomKeys mConsts
            let committedB :=
              let b1 := upsertOracleEntry cleanBaseB finalEntry
              purgeStalePointeeWrappers b1 upgradedNk (some rFinal.pointee)
            let (pass3B, _) ←
              ensureAdtFieldsResolved? T prog clientOracle [] [] committedB adt fieldEnv fuel' (some rFinal.ty) frontierDepth subDepthBias
            let rCheck ← resolveMissingAdt? T prog pass3ClientOracle adt rTys mConsts rTraits
              (fun e fid => resolvePoly? T pass3B e fid) pass3B.cEnumMinBytes rTrParents targetPoEntry? pass3EmbeddedTy?
            if rCheck != rFinal then
              throw s!"cyclic ADT `{adt.name}` (#{adt.id}) final layout did not match Pass 2"
            let rFinalResolved ← resolvePoly? T pass3B env id
            return (pass3B, { rFinalResolved with isCycleStub := rFinalResolved.isCycleStub || argCyc }, argCyc)
      | .TypeVar 0 vid =>
        if !allowFrontierCut && activeAll.isEmpty then
          if let some rArg := env.tyArgs[vid]? then
            if rArg.isPointeeOnly && !rArg.isCycleStub then
              if let some (rootId, ptsNew, trsNew, tArgsNew, tParentsNew) :=
                  internNomKey? T b rArg.nominalKey b.polyTypes b.traitRefs [] [] 48 then
                let tmpB : PolyBundle := { b with polyTypes := ptsNew, traitRefs := trsNew }
                let tmpEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := tArgsNew, traitArgParents := tParentsNew }
                let (tmpBOut, rUp, cUp) ← ensureTyResolved? T prog clientOracle [] [] tmpB tmpEnv rootId fuel' frontierDepth false
                let outB : PolyBundle := { b with oracle := tmpBOut.oracle }
                return (outB, rUp, cUp)
        let r ← resolvePoly? T b env id (!activeAll.isEmpty)
        return (b, r, r.isCycleStub)
      | _ =>
        let r ← resolvePoly? T b env id (!activeAll.isEmpty)
        return (b, r, r.isCycleStub)
  termination_by structural fuel
end

private def frontierTyFuel (frontierDepth : Nat) : Nat :=
  max 64 (frontierDepth * 8 + 32)

mutual
  private def ensurePlaceResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (b : PolyBundle) (env : MonoEnv)
      (p : PolyPlaceExpr) (frontierDepth : Nat := 3) : Except String PolyBundle :=
    match p with
    | .Local _ => return b
    | .Global declId tArgs cArgs => do
      let mut cur := b
      for t in tArgs do cur := (← ensureTyResolved? T prog clientOracle [] [] cur env t (frontierTyFuel frontierDepth) frontierDepth).1
      for c in cArgs do cur := (← ensureConstResolved? T prog clientOracle [] [] cur env c (frontierTyFuel frontierDepth) frontierDepth).1
      let mut seenG : List Nat := [declId]
      let mut queueG : List Nat := [declId]
      for _ in [0:cur.globals.size + 1] do
        match queueG with
        | [] => break
        | gid :: rest =>
          queueG := rest
          if let some g := cur.globals.find? (·.id == gid) then
            if g.bytes.isSome then
              cur := (← ensureTyResolved? T prog clientOracle [] [] cur
                { tyArgs := [], constArgs := [], traitArgs := [] } g.ty (frontierTyFuel frontierDepth) frontierDepth).1
            for r in g.relocations do
              if !seenG.contains r.globalId then
                seenG := r.globalId :: seenG
                queueG := r.globalId :: queueG
      return cur
    | .Deref op ty => do
      let b1 ← ensureValueResolved? T prog clientOracle b env op frontierDepth
      return (← ensureTyResolved? T prog clientOracle [] [] b1 env ty (frontierTyFuel frontierDepth) frontierDepth).1
    | .Field root _ | .Downcast root _ _ =>
      ensurePlaceResolved? T prog clientOracle b env root frontierDepth
    | .Index root idx => do
      let b1 ← ensurePlaceResolved? T prog clientOracle b env root frontierDepth
      ensureValueResolved? T prog clientOracle b1 env idx frontierDepth
  termination_by structural p

  private def ensureValueListResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (b : PolyBundle) (env : MonoEnv)
      (vs : List PolyValueExpr) (frontierDepth : Nat := 3) : Except String PolyBundle :=
    match vs with
    | [] => return b
    | v :: rest => do
      let b1 ← ensureValueResolved? T prog clientOracle b env v frontierDepth
      ensureValueListResolved? T prog clientOracle b1 env rest frontierDepth
  termination_by structural vs

  private def ensureValueResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (b : PolyBundle) (env : MonoEnv)
      (v : PolyValueExpr) (frontierDepth : Nat := 3) : Except String PolyBundle :=
    match v with
    | .Constant c ty => do
      let b1 := (← ensureConstResolved? T prog clientOracle [] [] b env c (frontierTyFuel frontierDepth) frontierDepth).1
      return (← ensureTyResolved? T prog clientOracle [] [] b1 env ty (frontierTyFuel frontierDepth) frontierDepth).1
    | .Tuple elems ty => do
      let cur ← ensureValueListResolved? T prog clientOracle b env elems frontierDepth
      return (← ensureTyResolved? T prog clientOracle [] [] cur env ty (frontierTyFuel frontierDepth) frontierDepth).1
    | .Repeat val count ty => do
      let b1 ← ensureValueResolved? T prog clientOracle b env val frontierDepth
      let b2 := (← ensureConstResolved? T prog clientOracle [] [] b1 env count (frontierTyFuel frontierDepth) frontierDepth).1
      return (← ensureTyResolved? T prog clientOracle [] [] b2 env ty (frontierTyFuel frontierDepth) frontierDepth).1
    | .Union _ expr ty | .Variant _ _ expr ty => do
      let b1 ← ensureValueResolved? T prog clientOracle b env expr frontierDepth
      return (← ensureTyResolved? T prog clientOracle [] [] b1 env ty (frontierTyFuel frontierDepth) frontierDepth).1
    | .GetDiscriminant p _ | .Load p =>
      ensurePlaceResolved? T prog clientOracle b env p frontierDepth
    | .AddrOf p ptrTy => do
      let b1 ← ensurePlaceResolved? T prog clientOracle b env p frontierDepth
      return (← ensureTyResolved? T prog clientOracle [] [] b1 env ptrTy (frontierTyFuel frontierDepth) frontierDepth).1
    | .UnOp op operand => do
      let b1 ← ensureValueResolved? T prog clientOracle b env operand frontierDepth
      match op with
      | .Cast (.Transmute ty) | .Cast (.RawPtrCast _ ty) | .GetUserMetadata ty | .ComputeSize ty | .ComputeAlign ty =>
        return (← ensureTyResolved? T prog clientOracle [] [] b1 env ty (frontierTyFuel frontierDepth) frontierDepth).1
      | _ => return b1
    | .BinOp op l r => do
      let b1 ← ensureValueResolved? T prog clientOracle b env l frontierDepth
      let b2 ← ensureValueResolved? T prog clientOracle b1 env r frontierDepth
      match op with
      | .ConstructWidePointer ty _ =>
        return (← ensureTyResolved? T prog clientOracle [] [] b2 env ty (frontierTyFuel frontierDepth) frontierDepth).1
      | _ => return b2
    | .SizeOf ty | .AlignOf ty => do
      return (← ensureTyResolved? T prog clientOracle [] [] b env ty (frontierTyFuel frontierDepth) frontierDepth).1
  termination_by structural v
end

private def resolveCalleeKey? (T : Type) [Target T] (b : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) : Except String (Option (Nat × MonoEnv)) := do
  return (← resolveCalleeTarget? T b env callee).map fun k => (k.funId, k.env)

mutual
  private def collectConstCallees (c : PolyConst) : List PolyCallee :=
    match c with
    | .FnPtr funId tArgs cArgs trArgs =>
      .Fun { funId, typeArgs := tArgs, constArgs := cArgs, traitRefs := trArgs } ::
        collectConstListCallees cArgs
    | .TraitFnPtr tr mid tArgs cArgs trArgs selfTy? =>
      .Trait tr mid tArgs cArgs trArgs selfTy? :: collectConstListCallees cArgs
    | .GlobalRef _ _ cArgs | .VTablePtr _ _ _ cArgs _ => collectConstListCallees cArgs
    | _ => []
  termination_by structural c

  private def collectConstListCallees (cs : List PolyConst) : List PolyCallee :=
    match cs with
    | [] => []
    | c :: rest => collectConstCallees c ++ collectConstListCallees rest
  termination_by structural cs
end

mutual
  private def collectConstVTables (c : PolyConst) : List PolyConst :=
    match c with
    | .VTablePtr _ _ _ cArgs _ => c :: collectConstListVTables cArgs
    | .TraitVTablePtr _ _ => [c]
    | .FnPtr _ _ cArgs _ | .TraitFnPtr _ _ _ cArgs _ _ | .GlobalRef _ _ cArgs =>
      collectConstListVTables cArgs
    | _ => []
  termination_by structural c

  private def collectConstListVTables (cs : List PolyConst) : List PolyConst :=
    match cs with
    | [] => []
    | c :: rest => collectConstVTables c ++ collectConstListVTables rest
  termination_by structural cs
end

mutual
  private def collectPlaceVTables (p : PolyPlaceExpr) : List PolyConst :=
    match p with
    | .Local _ => []
    | .Global _ _ cArgs => collectConstListVTables cArgs
    | .Deref op _ => collectValueVTables op
    | .Field root _ | .Downcast root _ _ => collectPlaceVTables root
    | .Index root idx => collectPlaceVTables root ++ collectValueVTables idx
  termination_by structural p

  private def collectValueListVTables (vs : List PolyValueExpr) : List PolyConst :=
    match vs with
    | [] => []
    | v :: rest => collectValueVTables v ++ collectValueListVTables rest
  termination_by structural vs

  private def collectValueVTables (v : PolyValueExpr) : List PolyConst :=
    match v with
    | .Constant c _ => collectConstVTables c
    | .Tuple elems _ => collectValueListVTables elems
    | .Repeat val count _ => collectValueVTables val ++ collectConstVTables count
    | .Union _ expr _ | .Variant _ _ expr _ => collectValueVTables expr
    | .GetDiscriminant p _ | .Load p | .AddrOf p _ => collectPlaceVTables p
    | .UnOp _ operand => collectValueVTables operand
    | .BinOp _ l r => collectValueVTables l ++ collectValueVTables r
    | .SizeOf _ | .AlignOf _ => []
  termination_by structural v
end

private def collectBlockVTables (blk : PolyBasicBlock) : List PolyConst :=
  let fromStmts := blk.statements.foldl (fun acc s =>
    match s with
    | .Assign d src => acc ++ collectPlaceVTables d ++ collectValueVTables src
    | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
      acc ++ collectPlaceVTables p
    | .StorageLive _ | .StorageDead _ => acc) []
  let fromArg (a : PolyArgumentExpr) : List PolyConst :=
    match a with
    | .ByValue v => collectValueVTables v
    | .InPlace p => collectPlaceVTables p
  let fromTerm := match blk.terminator with
    | .Switch val _ _ | .StartUnwind val _ => collectValueVTables val
    | .Intrinsic _ args ret _ =>
      args.foldl (fun acc a => acc ++ collectValueVTables a) [] ++ collectPlaceVTables ret
    | .Call _ _ args ret _ _ | .CallIndirect _ _ args ret _ _ =>
      args.foldl (fun acc a => acc ++ fromArg a) [] ++ collectPlaceVTables ret
    | .Drop p _ _ _ _ _ packedSub? _ =>
      collectPlaceVTables p ++ (match packedSub? with | some (b, _, _) => collectPlaceVTables b | none => [])
    | _ => []
  fromStmts ++ fromTerm

private def ensureCalleeResolved? (T : Type) [Target T] (prog : Program)
    (clientOracle : LayoutOracle) (b : PolyBundle) (env : MonoEnv)
    (callee : PolyCallee) (frontierDepth : Nat := 3) : Except String PolyBundle := do
  let mut cur := b
  match callee with
  | .Fun fr =>
    for t in fr.typeArgs do cur := (← ensureTyResolved? T prog clientOracle [] [] cur env t (frontierTyFuel frontierDepth) frontierDepth).1
    for c in fr.constArgs do cur := (← ensureConstResolved? T prog clientOracle [] [] cur env c (frontierTyFuel frontierDepth) frontierDepth).1
    for tr in fr.traitRefs do cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur env tr (frontierTyFuel frontierDepth) frontierDepth).1
  | .Trait trId methodId tArgs cArgs trArgs selfTy? =>
    cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur env trId (frontierTyFuel frontierDepth) frontierDepth).1
    if let some sp := selfTy? then
      cur := (← ensureTyResolved? T prog clientOracle [] [] cur env sp (frontierTyFuel frontierDepth) frontierDepth).1
    for t in tArgs do cur := (← ensureTyResolved? T prog clientOracle [] [] cur env t (frontierTyFuel frontierDepth) frontierDepth).1
    for c in cArgs do cur := (← ensureConstResolved? T prog clientOracle [] [] cur env c (frontierTyFuel frontierDepth) frontierDepth).1
    for tr in trArgs do cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur env tr (frontierTyFuel frontierDepth) frontierDepth).1
    match ← resolveTraitRef? T cur env trId with
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findImpl? cur implId
      if let some (_, methodFun) := timpl.methods.find? (fun p => p.1 == methodId) then
        let rCallTys ← tArgs.mapM (resolvePoly? T cur env · true)
        let mCallConsts ← cArgs.mapM (resolveConstInt? T cur env)
        let (mCallTrs, mCallTrParents) ← resolveTraitRefsWithParents? T cur env trArgs
        let implTrParents := extractDirectImplTrParents T cur env trId implId implTrs 64
        let combinedEnv : MonoEnv := {
          tyArgs := implTys ++ rCallTys
          constArgs := implConsts ++ mCallConsts
          traitArgs := implTrs ++ mCallTrs
          traitArgParents := appendTraitArgParents implTrs.length implTrParents mCallTrs.length mCallTrParents
        }
        for t in methodFun.typeArgs do
          cur := (← ensureTyResolved? T prog clientOracle [] [] cur combinedEnv t (frontierTyFuel frontierDepth) frontierDepth).1
        for c in methodFun.constArgs do
          cur := (← ensureConstResolved? T prog clientOracle [] [] cur combinedEnv c (frontierTyFuel frontierDepth) frontierDepth).1
        for tr in methodFun.traitRefs do
          cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur combinedEnv tr (frontierTyFuel frontierDepth) frontierDepth).1
    | .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath dynArgKeys dynValKeys dynNonSelfKey? =>
      let td ← findTraitDecl? cur tid
      if let some (some msig) := td.methodSigs[methodId]? then
        let rCallTys ← tArgs.mapM (resolvePoly? T cur env · true)
        let mCallConsts ← cArgs.mapM (resolveConstInt? T cur env)
        let (mCallTrs, mCallTrParents) ← resolveTraitRefsWithParents? T cur env trArgs
        let dynSelfTys :=
          if dynTys.isEmpty then
            let tn : TraitName := ⟨mkName tid⟩
            [{
              ty := .TraitObject tn
              pointee := {
                layout := .TraitObject tn
                inhabited := true
                unsafe_cells := .TraitObject
                freeze := td.impliedFreeze
                unpin := td.impliedUnpin
              }
              dynAssocs := dynAssocs.map fun (trTid, aid, sp, r?) =>
                (trTid, aid, sp, r?.map ResolvedTy.toDynAssocVal)
              dynAssocDestructs := dynAssocDestructs
              dynAssocArgKeys := dynArgKeys
              dynAssocValKeys := dynValKeys
            }]
          else dynTys
        let dynSelfTr := .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath dynArgKeys dynValKeys dynNonSelfKey?
        let dynEnv : MonoEnv := {
          tyArgs := dynSelfTys ++ rCallTys
          constArgs := dynConsts ++ mCallConsts
          traitArgs := mCallTrs
          selfTraitRef? := some dynSelfTr
          traitArgParents := mCallTrParents
        }
        for t in msig.inputs do
          cur := (← ensureTyResolved? T prog clientOracle [] [] cur dynEnv t (frontierTyFuel frontierDepth) frontierDepth).1
        cur := (← ensureTyResolved? T prog clientOracle [] [] cur dynEnv msig.output (frontierTyFuel frontierDepth) frontierDepth).1
    | _ => pure ()
  | .TraitConstInit trId cid =>
    cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur env trId (frontierTyFuel frontierDepth) frontierDepth).1
    match ← resolveTraitRef? T cur env trId with
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findImpl? cur implId
      if let some (_, gref) := timpl.consts.find? (fun p => p.1 == cid) then
        let implTrParents := extractDirectImplTrParents T cur env trId implId implTrs 64
        let implEnv : MonoEnv := {
          tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs,
          traitArgParents := implTrParents
        }
        for t in gref.typeArgs do
          cur := (← ensureTyResolved? T prog clientOracle [] [] cur implEnv t (frontierTyFuel frontierDepth) frontierDepth).1
        for c in gref.constArgs do
          cur := (← ensureConstResolved? T prog clientOracle [] [] cur implEnv c (frontierTyFuel frontierDepth) frontierDepth).1
        for tr in gref.traitRefs do
          cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur implEnv tr (frontierTyFuel frontierDepth) frontierDepth).1
        if let some g := cur.globals.find? (·.id == gref.declId) then
          if g.initFun?.isSome then
            let gTys ← gref.typeArgs.mapM (resolvePoly? T cur implEnv · true)
            let gConsts ← gref.constArgs.mapM (resolveConstInt? T cur implEnv)
            let (gTrs, gTrParents) ← resolveTraitRefsWithParents? T cur implEnv gref.traitRefs
            let gEnv : MonoEnv := {
              tyArgs := gTys, constArgs := gConsts, traitArgs := gTrs, traitArgParents := gTrParents
            }
            for t in g.initTypeArgs do
              cur := (← ensureTyResolved? T prog clientOracle [] [] cur gEnv t (frontierTyFuel frontierDepth) frontierDepth).1
            for c in g.initConstArgs do
              cur := (← ensureConstResolved? T prog clientOracle [] [] cur gEnv c (frontierTyFuel frontierDepth) frontierDepth).1
            for tr in g.initTraitRefs do
              cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur gEnv tr (frontierTyFuel frontierDepth) frontierDepth).1
          else if g.bytes.isSome then
            cur := (← ensureGlobalClosureResolved? T prog clientOracle [] [] cur g.id (frontierTyFuel frontierDepth) frontierDepth).1
    | _ => pure ()
  | .StaticInitAddr gid =>
    if let some g := cur.globals.find? (·.id == gid) then
      let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
      cur := (← ensureTyResolved? T prog clientOracle [] [] cur emptyEnv g.ty (frontierTyFuel frontierDepth) frontierDepth).1
      if g.initFun?.isSome then
        for t in g.initTypeArgs do
          cur := (← ensureTyResolved? T prog clientOracle [] [] cur emptyEnv t (frontierTyFuel frontierDepth) frontierDepth).1
        for c in g.initConstArgs do
          cur := (← ensureConstResolved? T prog clientOracle [] [] cur emptyEnv c (frontierTyFuel frontierDepth) frontierDepth).1
        for tr in g.initTraitRefs do
          cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur emptyEnv tr (frontierTyFuel frontierDepth) frontierDepth).1
  return cur

mutual
  private def collectPlaceCallees (p : PolyPlaceExpr) : List PolyCallee :=
    match p with
    | .Local _ => []
    | .Global _ _ cArgs => collectConstListCallees cArgs
    | .Deref op _ => collectValueCallees op
    | .Field root _ | .Downcast root _ _ => collectPlaceCallees root
    | .Index root idx => collectPlaceCallees root ++ collectValueCallees idx
  termination_by structural p

  private def collectValueListCallees (vs : List PolyValueExpr) : List PolyCallee :=
    match vs with
    | [] => []
    | v :: rest => collectValueCallees v ++ collectValueListCallees rest
  termination_by structural vs

  private def collectValueCallees (v : PolyValueExpr) : List PolyCallee :=
    match v with
    | .Constant c _ => collectConstCallees c
    | .Tuple elems _ => collectValueListCallees elems
    | .Repeat val count _ => collectValueCallees val ++ collectConstCallees count
    | .Union _ expr _ | .Variant _ _ expr _ => collectValueCallees expr
    | .GetDiscriminant p _ | .Load p | .AddrOf p _ => collectPlaceCallees p
    | .UnOp _ operand => collectValueCallees operand
    | .BinOp _ l r => collectValueCallees l ++ collectValueCallees r
    | .SizeOf _ | .AlignOf _ => []
  termination_by structural v
end

private def collectBlockCallees (blk : PolyBasicBlock) : List PolyCallee :=
  let fromStmts := blk.statements.foldl (fun acc s =>
    match s with
    | .Assign d src => acc ++ collectPlaceCallees d ++ collectValueCallees src
    | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
      acc ++ collectPlaceCallees p
    | .StorageLive _ | .StorageDead _ => acc) []
  let fromArg (a : PolyArgumentExpr) : List PolyCallee :=
    match a with
    | .ByValue v => collectValueCallees v
    | .InPlace p => collectPlaceCallees p
  let fromTerm := match blk.terminator with
    | .Switch val _ _ | .StartUnwind val _ => collectValueCallees val
    | .Intrinsic _ args ret _ =>
      args.foldl (fun acc a => acc ++ collectValueCallees a) [] ++ collectPlaceCallees ret
    | .Call callee _ args ret _ _ =>
      callee :: (args.foldl (fun acc a => acc ++ fromArg a) [] ++ collectPlaceCallees ret)
    | .CallIndirect fnVal _ args ret _ _ =>
      collectValueCallees fnVal ++
        args.foldl (fun acc a => acc ++ fromArg a) [] ++ collectPlaceCallees ret
    | .Drop p _ callee _ _ _ packedSub? _ =>
      callee :: (collectPlaceCallees p ++ (match packedSub? with | some (b, _, _) => collectPlaceCallees b | none => []))
    | _ => []
  fromStmts ++ fromTerm

private def ensureNonPoArgNominalConeDeps? (T : Type) [Target T] (prog : Program)
    (clientOracle : LayoutOracle) (cur : PolyBundle) (nk : NominalTyKey) (ty? : Option Ty)
    (fuel : Nat := 32) (frontierDepth : Nat := 12) : Except String PolyBundle := do
  match fuel with
  | 0 => return cur
  | fuel' + 1 =>
    match nk, ty? with
    | .ref _ ptNk, some (.Ptr (.Ref _ ipi)) =>
      ensureNominalKeyConeDeps? T prog clientOracle cur ptNk (some ipi)
    | .ref _ ptNk, _ =>
      ensureNominalKeyConeDeps? T prog clientOracle cur ptNk none
    | .box ptNk allocNk?, some (.Ptr (.Box ipi)) =>
      let cur1 ← ensureNominalKeyConeDeps? T prog clientOracle cur ptNk (some ipi)
      match allocNk? with
      | some aNk => ensureNominalKeyConeDeps? T prog clientOracle cur1 aNk none
      | none => return cur1
    | .box ptNk allocNk?, _ =>
      let cur1 ← ensureNominalKeyConeDeps? T prog clientOracle cur ptNk none
      match allocNk? with
      | some aNk => ensureNominalKeyConeDeps? T prog clientOracle cur1 aNk none
      | none => return cur1
    | .nonNull ptNk, _ | .dynMetadata ptNk, _ | .ptrMetadata ptNk, _ =>
      ensureNominalKeyConeDeps? T prog clientOracle cur ptNk none
    | .pattern baseNk _, some (.PatternedPrim bt _) =>
      ensureNonPoArgNominalConeDeps? T prog clientOracle cur baseNk (some bt) fuel' frontierDepth
    | .pattern baseNk none, _ =>
      ensureNonPoArgNominalConeDeps? T prog clientOracle cur baseNk ty? fuel' frontierDepth
    | .array elemNk _, some (.Array ety _) =>
      ensureNonPoArgNominalConeDeps? T prog clientOracle cur elemNk (some ety) fuel' frontierDepth
    | .array elemNk _, _ =>
      ensureNonPoArgNominalConeDeps? T prog clientOracle cur elemNk none fuel' frontierDepth
    | .slice elemNk, some (.Slice ety) =>
      ensureNonPoArgNominalConeDeps? T prog clientOracle cur elemNk (some ety) fuel' frontierDepth
    | .slice elemNk, _ =>
      ensureNonPoArgNominalConeDeps? T prog clientOracle cur elemNk none fuel' frontierDepth
    | .adt dId subNoms subConsts, tyOpt =>
      match cur.adts.find? (·.id == dId) with
      | some subAdt =>
        if subAdt.isTuple then
          match tyOpt with
          | some (.Tuple sfs _ u?) =>
            let fTys := sfs.map Prod.snd ++ u?.toList
            let mut b := cur
            for (snk, fty) in subNoms.zip fTys do
              b ← ensureNonPoArgNominalConeDeps? T prog clientOracle b snk (some fty) fuel' frontierDepth
            return b
          | _ =>
            let mut b := cur
            for snk in subNoms do
              b ← ensureNonPoArgNominalConeDeps? T prog clientOracle b snk none fuel' frontierDepth
            return b
        else if subAdt.isPhantomData || subAdt.isPhantomPinned || subAdt.isGlobalAlloc then
          return cur
        else if subAdt.isBox || subAdt.isUnsafeCell || subAdt.isUnsafePinned then
          let mut b := cur
          for snk in subNoms do
            b ← ensureNonPoArgNominalConeDeps? T prog clientOracle b snk none fuel' frontierDepth
          return b
        else
          let mut b := cur
          for (snk, sIdx) in subNoms.zipIdx do
            if !adtUsesTypeVarByValue b subAdt sIdx then
              b ← ensureNominalKeyConeDeps? T prog clientOracle b snk none
            else
              b ← ensureNonPoArgNominalConeDeps? T prog clientOracle b snk none fuel' frontierDepth
          let hasNonPo := b.oracle.entries.any fun e =>
            !e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
            e.declId == dId && e.constArgs == subConsts &&
            (if subNoms.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == subNoms)
          if !hasNonPo then
            if let some (rootId, ptsNew, trsNew, tArgsNew, tParentsNew) :=
                internNomKey? T b nk b.polyTypes b.traitRefs [] [] 48 then
              let tmpB : PolyBundle := { b with polyTypes := ptsNew, traitRefs := trsNew }
              let tmpEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := tArgsNew, traitArgParents := tParentsNew }
              let (tmpBOut, _, _) ← ensureTyResolved? T prog clientOracle [] [] tmpB tmpEnv rootId 256 frontierDepth false
              return { b with oracle := tmpBOut.oracle }
          return b
      | none => return cur
    | _, _ => return cur

/-- Synthesize missing ADT dependency entries needed to check `entry`'s fields
    (Tier 2 deterministic repr + Tier 3 canonical `HasRepr`-valid `repr(Rust)`).
    Never overwrites existing `rustc` entries; every synthesized entry is verified by
    `checkAdtHasRepr`. Returns `(updatedBundle, numSynthesized)`. -/
@[nospecialize] def completeMissingDepsForEntry? (T : Type) [Target T] (prog : Program)
    (bundle : PolyBundle) (entry : OracleEntry)
    (clientOracle : LayoutOracle := { entries := [] })
    (frontierDepth : Nat := 12) :
    Except String (PolyBundle × Nat) := do
  let adt ← findAdtDecl? bundle entry.declId
  if adt.isBox then
    return (bundle, 0)
  let env ← buildEntryEnv? T bundle entry
  let beforeLen := bundle.oracle.entries.length
  if entry.pointeeOnly then
    let mut cur' := bundle
    for ((nk, pi), idx) in (entry.typeArgNominalKeys.zip entry.typeArgPointees).zipIdx do
      if adtUsesTypeVarByValue cur' adt idx then
        cur' ← ensureNominalKeyConeDeps? T prog clientOracle cur' nk (some pi)
    cur' ← ensureAdtFieldConeDeps? T prog clientOracle cur' adt env
    return (cur', cur'.oracle.entries.length - beforeLen)
  let mut cur' := bundle
  for (nk, idx) in entry.typeArgNominalKeys.zipIdx do
    let isPo := entry.typeArgPointeeOnly.getD idx false
    if isPo then
      cur' ← ensureNominalKeyConeDeps? T prog clientOracle cur' nk entry.typeArgPointees[idx]?
    else
      cur' ← ensureNonPoArgNominalConeDeps? T prog clientOracle cur' nk entry.typeArgs[idx]? 32 frontierDepth
  let entryKey : AdtKey := (entry.declId, env.tyArgs, env.constArgs, env.traitArgs)
  let (cur'', _) ← ensureAdtFieldsResolved? T prog clientOracle [] [entryKey] cur' adt env 256 none frontierDepth
  return (cur'', cur''.oracle.entries.length - beforeLen)

/-- Complete missing ADT field dependencies across all `bundle.oracle.entries` using
    Tier 2/3 layout synthesis, then verify the entire resulting oracle (`verifyFixedOracle`)
    so every original `rustc` entry and every synthesized entry satisfies `AdtHasRepr`
    without conflicts. -/
@[nospecialize] def completeOracleEntries? (T : Type) [Target T] (bundle : PolyBundle)
    (clientOracle : LayoutOracle := { entries := [] }) :
    Except String PolyBundle := do
  let bundle := bundle.withFreshClosures
  let stubProg := traitsStubProgram bundle
  let mut cur := bundle
  for e in bundle.oracle.entries do
    match checkOracleEntryHasRepr T stubProg cur e with
    | .ok () => pure ()
    | .error msg =>
      if msg.startsWith "LayoutOracle missing entry for Adt " then
        let (cur', _) ← completeMissingDepsForEntry? T stubProg cur e clientOracle
        cur := cur'
      else
        throw msg
  if cur.oracle.entries.any (fun e => e.isCycleStub || e.isCycleScratch) then
    throw "completeOracleEntries? internal error: leaked cycle stub/scratch oracle entry"
  cur := cur.withFreshClosures
  verifyFixedOracle T cur
  return cur

private def tryEnsureBundle (b : PolyBundle) (act : Except String PolyBundle) : PolyBundle :=
  match act with
  | .ok b' => b'
  | .error _ => b

private def tryEnsureBundle1 {α : Type} (b : PolyBundle) (act : Except String (PolyBundle × α × Bool)) : PolyBundle :=
  match act with
  | .ok (b', _, _) => b'
  | .error _ => b

private def tryEnsureBundle2 (b : PolyBundle) (act : Except String (PolyBundle × Bool)) : PolyBundle :=
  match act with
  | .ok (b', _) => b'
  | .error _ => b

private abbrev SynthFrontierKey := Nat × List NominalTyKey × List Int

private def collectNewSynthFrontiers (cur : PolyBundle) (initKeys acc : List SynthFrontierKey) :
    List SynthFrontierKey :=
  cur.oracle.entries.foldl (fun a e =>
    if e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch then
      let k : SynthFrontierKey := (e.declId, e.typeArgNominalKeys, e.constArgs)
      if !initKeys.contains k && !a.contains k then k :: a else a
    else a) acc

private def ensureSingleFunOracleWithFrontiers? (T : Type) [Target T] (traitsProg : Program)
    (clientOracle : LayoutOracle) (bundle : PolyBundle) (pfun : PolyFunction)
    (env : MonoEnv) (initFronts accFronts : List SynthFrontierKey := [])
    (frontierDepth : Nat := 3) : PolyBundle × List SynthFrontierKey := Id.run do
  let mut cur := bundle
  let mut fronts := collectNewSynthFrontiers cur initFronts accFronts
  for (_, pty) in pfun.locals do
    cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur env pty (frontierTyFuel frontierDepth) frontierDepth)
    fronts := collectNewSynthFrontiers cur initFronts fronts
  for (_, blk) in pfun.blocks do
    for s in blk.statements do
      match s with
      | .Assign d src =>
        cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env d frontierDepth)
        cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env src frontierDepth)
      | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
        cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env p frontierDepth)
      | .StorageLive _ | .StorageDead _ => pure ()
      fronts := collectNewSynthFrontiers cur initFronts fronts
    match blk.terminator with
    | .Switch val _ _ | .StartUnwind val _ =>
      cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env val frontierDepth)
    | .Intrinsic _ args ret _ =>
      for a in args do cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env a frontierDepth)
      cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env ret frontierDepth)
    | .Call callee _ args ret _ _ =>
      cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur env callee frontierDepth)
      for a in args do
        match a with
        | .ByValue v => cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env v frontierDepth)
        | .InPlace p => cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env p frontierDepth)
      cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env ret frontierDepth)
    | .CallIndirect fnVal _ args ret _ _ =>
      cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env fnVal frontierDepth)
      for a in args do
        match a with
        | .ByValue v => cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env v frontierDepth)
        | .InPlace p => cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env p frontierDepth)
      cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env ret frontierDepth)
    | .Drop p ty callee _ _ _ packedSub? _ =>
      cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur env ty (frontierTyFuel frontierDepth) frontierDepth)
      cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur env callee frontierDepth)
      cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env p frontierDepth)
      if let some (b, _, _) := packedSub? then
        cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env b frontierDepth)
    | _ => pure ()
    for vtConst in collectBlockVTables blk do
      cur := tryEnsureBundle2 cur (ensureConstResolved? T traitsProg clientOracle [] [] cur env vtConst (frontierTyFuel frontierDepth) frontierDepth)
    fronts := collectNewSynthFrontiers cur initFronts fronts
  return (cur, fronts)

private def ensureSingleFunOracle? (T : Type) [Target T] (traitsProg : Program)
    (clientOracle : LayoutOracle) (bundle : PolyBundle) (pfun : PolyFunction)
    (env : MonoEnv) (frontierDepth : Nat := 3) : PolyBundle :=
  (ensureSingleFunOracleWithFrontiers? T traitsProg clientOracle bundle pfun env [] [] frontierDepth).1

/-- On-demand layout synthesis for a single polymorphic function + concrete `MonoEnv` (`MonoKey`). -/
def completeFunKeyOracle? (T : Type) [Target T] (bundle : PolyBundle) (key : MonoKey)
    (clientOracle : LayoutOracle := { entries := [] }) : PolyBundle :=
  let bundle := bundle.withFreshClosures
  match bundle.functions.find? (·.id == key.funId) with
  | some pfun =>
    let traitsProg := traitsStubProgram bundle
    (ensureSingleFunOracle? T traitsProg clientOracle bundle pfun key.env).withFreshClosures
  | none => bundle

private def runCompleteBundlePass? (T : Type) [Target T] (bundle : PolyBundle)
    (traitsProg : Program) (clientOracle : LayoutOracle) (fuel : Nat)
    (bestEffort : Bool) (frontierDepth : Nat) :
    Except String (PolyBundle × Bool) := do
  let some mainId := bundle.startFn
    | return (bundle, false)
  let funMap : Std.HashMap Nat PolyFunction :=
    bundle.functions.foldl (fun m f => m.insert f.id f) {}
  let vtMap : Std.HashMap Nat PolyVTableDecl :=
    bundle.vtables.foldl (fun m vt => m.insert vt.id vt) {}
  let initFrontierKeys : List SynthFrontierKey := bundle.oracle.entries.filterMap fun e =>
    if e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch then
      some (e.declId, e.typeArgNominalKeys, e.constArgs)
    else none
  let mut seenSynthFrontiers : List SynthFrontierKey := []
  let initEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
  let mut worklist : Array (Nat × MonoEnv) := #[(mainId, initEnv)]
  let mut head : Nat := 0
  let mut visitedByFun : Std.HashMap Nat (List MonoEnv) := ({} : Std.HashMap Nat (List MonoEnv)).insert mainId [initEnv]
  let mut visitedVTables : Std.HashMap Nat (List MonoEnv) := {}
  let mut cur := bundle
  for _ in [0:fuel] do
    if h : head < worklist.size then
      let (fid, env) := worklist[head]
      head := head + 1
      let some pfun := funMap.get? fid
        | continue
      let (curF, frontsF) :=
        ensureSingleFunOracleWithFrontiers? T traitsProg clientOracle cur pfun env initFrontierKeys seenSynthFrontiers frontierDepth
      cur := curF
      seenSynthFrontiers := frontsF
      for (_, blk) in pfun.blocks do
        for callee in collectBlockCallees blk do
          cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur env callee frontierDepth)
          seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
          if let .ok (some nextKey) := resolveCalleeKey? T cur env callee then
            let seen := visitedByFun.getD nextKey.1 []
            if !seen.any (· == nextKey.2) then
              visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
              worklist := worklist.push nextKey
        for vtConst in collectBlockVTables blk do
          cur := tryEnsureBundle2 cur (ensureConstResolved? T traitsProg clientOracle [] [] cur env vtConst (frontierTyFuel frontierDepth) frontierDepth)
          seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
          let mut vtQueue : Array (Nat × MonoEnv) := #[]
          let mut vtHead : Nat := 0
          let vtTarget? : Option (Nat × MonoEnv) := match vtConst with
            | .VTablePtr globalId _ tArgs cArgs trArgs =>
              match tArgs.mapM (resolvePoly? T cur env · true), cArgs.mapM (resolveConstInt? T cur env),
                  resolveTraitRefsWithParents? T cur env trArgs with
              | .ok rTys, .ok mConsts, .ok (rTrs, rTrParents) =>
                some (globalId, {
                  tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs,
                  traitArgParents := rTrParents
                })
              | _, _, _ => none
            | .TraitVTablePtr trId _ =>
              match resolveTraitRef? T cur env trId with
              | .ok (.Impl implId implTys implConsts implTrs) =>
                match findImpl? cur implId with
                | .ok timpl =>
                  let vtEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  match timpl.vtableGlobalId with
                  | some vtGid => some (vtGid, vtEnv)
                  | none => none
                | .error _ => none
              | _ => none
            | _ => none
          if let .TraitVTablePtr trId _ := vtConst then
            if let .ok (.Impl implId implTys implConsts implTrs) := resolveTraitRef? T cur env trId then
              if let .ok timpl := findImpl? cur implId then
                if timpl.vtableGlobalId.isNone then
                  let vtEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                  if let some selfPoly := timpl.implTypeArgs[0]? then
                    cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur vtEnv selfPoly (frontierTyFuel frontierDepth) frontierDepth)
                    seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                  for (_, mFun) in timpl.methods do
                    cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur vtEnv (.Fun mFun) frontierDepth)
                    seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                    if let .ok (some nextKey) := resolveCalleeKey? T cur vtEnv (.Fun mFun) then
                      let seen := visitedByFun.getD nextKey.1 []
                      if !seen.any (· == nextKey.2) then
                        visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
                        worklist := worklist.push nextKey
          if let some vtKey := vtTarget? then
            let seenVt := visitedVTables.getD vtKey.1 []
            if !seenVt.any (· == vtKey.2) then
              visitedVTables := visitedVTables.insert vtKey.1 (vtKey.2 :: seenVt)
              vtQueue := vtQueue.push vtKey
          for _ in [0:64] do
            if hvt : vtHead < vtQueue.size then
              let (vtGid, vtEnv) := vtQueue[vtHead]
              vtHead := vtHead + 1
              if let some vt := vtMap.get? vtGid then
                cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur vtEnv vt.selfTy (frontierTyFuel frontierDepth) frontierDepth)
                seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                for (_, mFun) in vt.methods do
                  cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur vtEnv (.Fun mFun) frontierDepth)
                  seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                  if let .ok (some nextKey) := resolveCalleeKey? T cur vtEnv (.Fun mFun) then
                    let seen := visitedByFun.getD nextKey.1 []
                    if !seen.any (· == nextKey.2) then
                      visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
                      worklist := worklist.push nextKey
                for ss in vt.superSlots do
                  match ss.target with
                  | .Global superGid tArgs cArgs trArgs =>
                    for t in tArgs do cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur vtEnv t (frontierTyFuel frontierDepth) frontierDepth)
                    for c in cArgs do cur := tryEnsureBundle2 cur (ensureConstResolved? T traitsProg clientOracle [] [] cur vtEnv c (frontierTyFuel frontierDepth) frontierDepth)
                    for tr in trArgs do cur := tryEnsureBundle2 cur (ensureTraitRefResolved? T traitsProg clientOracle [] [] cur vtEnv tr (frontierTyFuel frontierDepth) frontierDepth)
                    seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                    match tArgs.mapM (resolvePoly? T cur vtEnv · true), cArgs.mapM (resolveConstInt? T cur vtEnv),
                        resolveTraitRefsWithParents? T cur vtEnv trArgs with
                    | .ok rTys, .ok mConsts, .ok (rTrs, rTrParents) =>
                      let superEnv : MonoEnv := {
                        tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs,
                        traitArgParents := rTrParents
                      }
                      let seenVt := visitedVTables.getD superGid []
                      if !seenVt.any (· == superEnv) then
                        visitedVTables := visitedVTables.insert superGid (superEnv :: seenVt)
                        vtQueue := vtQueue.push (superGid, superEnv)
                    | _, _, _ => pure ()
                  | .TraitRef trId =>
                    cur := tryEnsureBundle2 cur (ensureTraitRefResolved? T traitsProg clientOracle [] [] cur vtEnv trId (frontierTyFuel frontierDepth) frontierDepth)
                    seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
                    if let .ok (.Impl implId implTys implConsts implTrs) := resolveTraitRef? T cur vtEnv trId then
                      if let .ok timpl := findImpl? cur implId then
                        let superEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
                        match timpl.vtableGlobalId with
                        | some superGid =>
                          let seenVt := visitedVTables.getD superGid []
                          if !seenVt.any (· == superEnv) then
                            visitedVTables := visitedVTables.insert superGid (superEnv :: seenVt)
                            vtQueue := vtQueue.push (superGid, superEnv)
                        | none =>
                          if let some selfPoly := timpl.implTypeArgs[0]? then
                            cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur superEnv selfPoly (frontierTyFuel frontierDepth) frontierDepth)
                          for (_, mFun) in timpl.methods do
                            cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur superEnv (.Fun mFun) frontierDepth)
                            if let .ok (some nextKey) := resolveCalleeKey? T cur superEnv (.Fun mFun) then
                              let seen := visitedByFun.getD nextKey.1 []
                              if !seen.any (· == nextKey.2) then
                                visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
                                worklist := worklist.push nextKey
                          seenSynthFrontiers := collectNewSynthFrontiers cur initFrontierKeys seenSynthFrontiers
            else
              break
    else
      break
  if !bestEffort && head < worklist.size then
    throw s!"completeBundleOracle? exceeded fuel {fuel}"
  if !bestEffort then
    let depSnap := cur.oracle.entries
    for e in depSnap do
      if !e.isCycleStub && !e.isCycleScratch then
        match checkOracleEntryHasRepr T traitsProg cur e with
        | .ok () => pure ()
        | .error msg =>
          if msg.startsWith "LayoutOracle missing entry for Adt " then
            if let .ok (cur', _) := completeMissingDepsForEntry? T traitsProg cur e clientOracle frontierDepth then
              cur := cur'
  let anyUpgraded := cur.oracle.entries.any (fun e =>
    !e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
    let k := (e.declId, e.typeArgNominalKeys, e.constArgs)
    seenSynthFrontiers.contains k || initFrontierKeys.contains k)
  let staleAfterPass := !bestEffort &&
    cur.oracle.entries.length != bundle.oracle.entries.length &&
    !(verifyFixedOracle T cur).isOk
  if anyUpgraded || staleAfterPass then
    return (cur, true)
  let entriesSnap := cur.oracle.entries
  for e in entriesSnap do
    if !e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch then
      if let some adt := cur.adts.find? (·.id == e.declId) then
        if !adt.isBox && !adt.isUnsafeCell && !adt.isUnsafePinned &&
            !adt.isPhantomData && !adt.isPhantomPinned && !adt.isGlobalAlloc && !adt.isTuple then
          if let .ok fieldEnv := buildEntryEnv? T cur e then
            if let .ok (cur', _) := ensureAdtFieldsResolved? T traitsProg clientOracle [] [] cur adt fieldEnv 64 none frontierDepth then
              cur := cur'
  for idx in [0:head] do
    if h : idx < worklist.size then
      let (fid, env) := worklist[idx]
      if let some pfun := funMap.get? fid then
        cur := ensureSingleFunOracle? T traitsProg clientOracle cur pfun env frontierDepth
  if cur.oracle.entries.any (fun e => e.isCycleStub || e.isCycleScratch) then
    throw "completeBundleOracle? internal error: leaked cycle stub/scratch oracle entry"
  return (cur, false)

mutual
  private def collectNominalKeyAdtKeys : NominalTyKey → List SynthFrontierKey
    | .ref _ ptNk | .nonNull ptNk | .dynMetadata ptNk | .ptrMetadata ptNk
    | .array ptNk _ | .slice ptNk | .pattern ptNk _ => collectNominalKeyAdtKeys ptNk
    | .box ptNk allocNk? =>
      collectNominalKeyAdtKeys ptNk ++
        (match allocNk? with | some a => collectNominalKeyAdtKeys a | none => [])
    | .adt dId subNoms subConsts =>
      (dId, subNoms, subConsts) :: collectNominalKeyAdtKeysList subNoms
    | _ => []

  private def collectNominalKeyAdtKeysList : List NominalTyKey → List SynthFrontierKey
    | [] => []
    | nk :: rest => collectNominalKeyAdtKeys nk ++ collectNominalKeyAdtKeysList rest
end

/-- Complete `bundle.oracle` across all reachable functions using the 3-tier policy:
    1. Keep every `rustc`-fixed layout in `bundle.oracle` (verified at import time first!).
    2. For missing ADTs with deterministic `#[repr(...)]`, compute the exact layout.
    3. For missing `repr(Rust)` ADTs, use `clientOracle` (checked with `HasRepr`) or synthesize
       a canonical `HasRepr`-valid layout. -/
@[nospecialize] def completeBundleOracle? (T : Type) [Target T] (bundle : PolyBundle)
    (clientOracle : LayoutOracle := { entries := [] }) (fuel : Nat := 1000)
    (skipInitialVerify : Bool := false) (bestEffort : Bool := false) :
    Except String PolyBundle := do
  let bundle := bundle.withFreshClosures
  -- Tier 1 gate: reject any invalid rustc-fixed layout immediately.
  if !skipInitialVerify then
    verifyFixedOracle T bundle
  let traitsProg := traitsStubProgram bundle
  let replayDepths : List Nat := [3, 5, 8, 12]
  let mut replayBase := bundle
  let mut finalCur := bundle
  let mut stillNeedsReplay := false
  for fd in replayDepths do
    let (candCur, needReplay) ←
      runCompleteBundlePass? T replayBase traitsProg clientOracle fuel bestEffort fd
    finalCur := candCur
    stillNeedsReplay := needReplay
    if !needReplay then
      return finalCur.withFreshClosures
    let baseInitFronts : List SynthFrontierKey := replayBase.oracle.entries.filterMap fun e =>
      if e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch then
        some (e.declId, e.typeArgNominalKeys, e.constArgs)
      else none
    let upgradedInit := candCur.oracle.entries.filter fun e =>
      !e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
      baseInitFronts.contains (e.declId, e.typeArgNominalKeys, e.constArgs)
    let upgradedDepKeys : List SynthFrontierKey :=
      upgradedInit.flatMap fun e => collectNominalKeyAdtKeysList e.typeArgNominalKeys
    let upgradedWithDeps := candCur.oracle.entries.filter fun e =>
      !e.pointeeOnly && !e.isCycleStub && !e.isCycleScratch &&
      let k := (e.declId, e.typeArgNominalKeys, e.constArgs)
      baseInitFronts.contains k || upgradedDepKeys.contains k
    replayBase := (upgradedWithDeps.foldl upsertOracleEntry replayBase).withFreshClosures
  if stillNeedsReplay then
    let (candCur, _) ←
      runCompleteBundlePass? T replayBase traitsProg clientOracle fuel bestEffort 12
    finalCur := candCur
  if finalCur.oracle.entries.any (fun e => e.isCycleStub || e.isCycleScratch) then
    throw "completeBundleOracle? internal error: leaked cycle stub/scratch oracle entry"
  return finalCur.withFreshClosures

/-- End-to-end 3-tier monomorphization: verifies `rustc`'s fixed oracle, fills any missing
    instantiations deterministically (`repr(C)`/`repr(transparent)`/`repr(prim)`) or via
    `clientOracle` / canonical `repr(Rust)` synthesis, verifies the completed oracle (`R24-H4`),
    and monomorphizes into `Program`, returning `(effectiveBundle, prog, warnings)`. -/
@[nospecialize] def monomorphize3TierWithWarnings? (T : Type) [Target T] (bundle : PolyBundle)
    (clientOracle : LayoutOracle := { entries := [] }) (fuel : Nat := 8000) :
    Except String (PolyBundle × Program × List String) := do
  let bundle := bundle.withFreshClosures
  let effectiveBundle ← completeBundleOracle? T bundle clientOracle fuel
  verifyFixedOracle T effectiveBundle
  let (prog, warnings) ← monomorphizeWithWarnings? T effectiveBundle fuel
  return (effectiveBundle, prog, warnings)

/-- End-to-end 3-tier monomorphization: verifies `rustc`'s fixed oracle, fills any missing
    instantiations deterministically (`repr(C)`/`repr(transparent)`/`repr(prim)`) or via
    `clientOracle` / canonical `repr(Rust)` synthesis, verifies the completed oracle (`R24-H4`),
    and monomorphizes into `Program`. -/
@[nospecialize] def monomorphize3Tier? (T : Type) [Target T] (bundle : PolyBundle)
    (clientOracle : LayoutOracle := { entries := [] }) (fuel : Nat := 1000) :
    Except String (PolyBundle × Program) := do
  let bundle := bundle.withFreshClosures
  let effectiveBundle ← completeBundleOracle? T bundle clientOracle fuel
  verifyFixedOracle T effectiveBundle
  let prog ← monomorphize? T effectiveBundle fuel
  return (effectiveBundle, prog)

end MiniRust.Poly

namespace MiniRust.LLBC

open MiniRust (Target)
open MiniRust.Poly (PolyBundle LayoutOracle)

/-- Import a Charon `LLBC.Crate` into a `PolyBundle` and immediately verify that every
    `rustc`-fixed layout in its oracle satisfies its `ReprOptions` / `HasRepr` rules. -/
@[nospecialize] def importLlbc? (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) : Except String PolyBundle := do
  let ti ← selectTarget krate targetTriple?
  validateTargetInfo T krate ti
  let bundle ← lowerCrateToPoly krate targetTriple? none allowHarnessIntrinsics
  match MiniRust.Poly.completeOracleEntries? T bundle with
  | .ok completed => return completed
  | .error msg => throw s!"import layout verification failed: {msg}"

/-- Verify every `rustc`-fixed layout in a Charon `LLBC.Crate` without lowering function bodies
    (useful for auditing layouts on library crates or crates containing unsupported statements). -/
@[nospecialize] def verifyCrateLayoutsOnly? (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) : Except String PolyBundle := do
  let bodyless : Crate := { krate with funDecls := #[], entryPoint? := none }
  importLlbc? T bodyless targetTriple? allowHarnessIntrinsics

/-- Lower and monomorphize a Charon `LLBC.Crate` using the 3-tier policy:
    1. Keep `rustc`-fixed layouts (verified at import time; preserved on the returned first bundle).
    2. Compute exact layouts for missing deterministic `#[repr(...)]` types.
    3. Use `clientOracle` (checked with `HasRepr`) or canonical `HasRepr`-valid synthesis for
       missing `repr(Rust)` types. -/
@[nospecialize] def monomorphizeLlbc? (T : Type) [Target T] (krate : Crate)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) :
    Except String (PolyBundle × MiniRust.Program) := do
  let rustcBundle ← importLlbc? T krate targetTriple? allowHarnessIntrinsics
  MiniRust.Poly.monomorphize3Tier? T rustcBundle clientOracle

/-- Lower and monomorphize a Charon `LLBC.Crate` with an explicit oracle replacing `rustc`'s
    recorded layouts (still verified with `verifyFixedOracle` and completed via Tiers 2 & 3),
    returning `(bundle, prog, warnings)`. -/
@[nospecialize] def monomorphizeLlbcWithOracleWarnings? (T : Type) [Target T] (krate : Crate) (oracle : LayoutOracle)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) :
    Except String (PolyBundle × MiniRust.Program × List String) := do
  let ti ← selectTarget krate targetTriple?
  validateTargetInfo T krate ti
  let bundle ← lowerCrateToPoly krate targetTriple? (some oracle) allowHarnessIntrinsics
  MiniRust.Poly.monomorphize3TierWithWarnings? T bundle clientOracle

/-- Lower and monomorphize a Charon `LLBC.Crate` with an explicit oracle replacing `rustc`'s
    recorded layouts (still verified with `verifyFixedOracle` and completed via Tiers 2 & 3). -/
@[nospecialize] def monomorphizeLlbcWithOracle? (T : Type) [Target T] (krate : Crate) (oracle : LayoutOracle)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) :
    Except String (PolyBundle × MiniRust.Program) := do
  let ti ← selectTarget krate targetTriple?
  validateTargetInfo T krate ti
  let bundle ← lowerCrateToPoly krate targetTriple? (some oracle) allowHarnessIntrinsics
  MiniRust.Poly.monomorphize3Tier? T bundle clientOracle


end MiniRust.LLBC
