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
      if let some (uDisc, uFs, pDisc, pFs, nOff, nIntTy, nVal, pSz, pAl) := findSingleNicheNpoEnumPair? T variants then
        buildNpoEnum? T variants uDisc uFs pDisc pFs nOff nIntTy pSz pAl minAlign discTy isPhantomPinned nVal
      else if inhabVariants.length ≤ 1 then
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

/-- Resolve a missing (non-`rustc`-fixed) ADT instantiation via Tier 2 (deterministic repr)
    then Tier 3 (`clientOracle`, or canonical `HasRepr`-valid synthesis), verifying every
    produced layout with `checkAdtHasRepr`. -/
def resolveMissingAdt? (T : Type) [Target T] (prog : Program)
    (clientOracle : LayoutOracle) (adt : PolyAdtDecl)
    (rTys : List ResolvedTy) (mConsts : List Int)
    (rTraits : List ResolvedTraitRef := [])
    (resolveField : MonoEnv → PolyTyId → Except String ResolvedTy)
    (cEnumMinBytes : Nat := 4) :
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
  let env : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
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
    match clientOracle.lookup? adt.id mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers with
    | some ce =>
      if ce.pointeeOnly then
        throw s!"client LayoutOracle entry for `{adt.name}` (#{adt.id}) is pointee-only"
      let some pi := ce.pointeeInfo
        | throw s!"client LayoutOracle entry for `{adt.name}` (#{adt.id}) missing pointee_info"
      let rawU ← expectedRawUnpin?
      let rawUU ← expectedRawUnsafeUnpin?
      let expUnpin := rawU && rawUU
      if pi.unpin != expUnpin then
        throw s!"client LayoutOracle entry for `{adt.name}` (#{adt.id}) has unpin={pi.unpin} != expected {expUnpin}"
      let r : ResolvedTy := { ty := ce.monoTy, pointee := pi, rawUnpin? := some rawU, rawUnsafeUnpin? := some rawUU }
      checkAdtHasRepr T prog spec r cEnumMinBytes
      return r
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
    cur.matchesKey e.declId e.typeArgs e.constArgs e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers
  let replaced := b.oracle.entries.any same
  let entries :=
    if replaced then
      b.oracle.entries.map fun cur => if same cur then e else cur
    else
      b.oracle.entries ++ [e]
  { b with oracle := { entries } }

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

private def placeholderTyForPointee (pi : PointeeInfo) : Ty :=
  placeholderTyForLayout pi.layout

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
  private def ensureGlobalClosureResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (declId : Nat) (fuel : Nat) : Except String (PolyBundle × Bool) := do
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
                { tyArgs := [], constArgs := [], traitArgs := [] } g.ty fuel'
              cur := cur'; cyc := cyc || c1
            for r in g.relocations do
              if !seenG.contains r.globalId then
                seenG := r.globalId :: seenG
                queueG := r.globalId :: queueG
      return (cur, cyc)
  termination_by structural fuel

  private def ensureConstResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (env : MonoEnv) (c : PolyConst) (fuel : Nat) : Except String (PolyBundle × Bool) :=
    match fuel with
    | 0 => return (b, false)
    | fuel' + 1 => do
      match c with
      | .SizeOf pty | .AlignOf pty | .TypeId pty | .OffsetOf pty _ _ =>
        let (b', _, cyc) ← ensureTyResolved? T prog clientOracle activeAll activeDirect b env pty fuel'
        return (b', cyc)
      | .FnPtr _ tArgs cArgs trArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env t fuel'
          cur := cur'; cyc := cyc || c1
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel'
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel'
          cur := cur'; cyc := cyc || c1
        return (cur, cyc)
      | .TraitFnPtr tr _ tArgs cArgs trArgs selfTy? =>
        let (cur0, cyc0) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env tr fuel'
        let mut cur := cur0
        let mut cyc := cyc0
        if let some sty := selfTy? then
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env sty fuel'
          cur := cur'; cyc := cyc || c1
        for t in tArgs do
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env t fuel'
          cur := cur'; cyc := cyc || c1
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel'
          cur := cur'; cyc := cyc || c1
        for tr2 in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr2 fuel'
          cur := cur'; cyc := cyc || c1
        return (cur, cyc)
      | .GlobalRef declId tArgs cArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env t fuel'
          cur := cur'; cyc := cyc || c1
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel'
          cur := cur'; cyc := cyc || c1
        let (cur', c2) ← ensureGlobalClosureResolved? T prog clientOracle activeAll activeDirect cur declId fuel'
        return (cur', cyc || c2)
      | .TraitConst tr cid =>
        let (cur0, cyc0) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env tr fuel'
        let mut cur := cur0
        let mut cyc := cyc0
        match ← resolveTraitRef? T cur env tr with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findImpl? cur implId
          if let some (_, gref) := timpl.consts.find? (fun p => p.1 == cid) then
            let gEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
            for t in gref.typeArgs do
              let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur gEnv t fuel'
              cur := cur'; cyc := cyc || c1
            for ca in gref.constArgs do
              let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur gEnv ca fuel'
              cur := cur'; cyc := cyc || c1
            for gtr in gref.traitRefs do
              let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur gEnv gtr fuel'
              cur := cur'; cyc := cyc || c1
            if let some g := cur.globals.find? (·.id == gref.declId) then
              let hasInitBody := match g.initFun? with
                | some fid => cur.functions.any (·.id == fid)
                | none => false
              if !(g.bytes.isNone && !hasInitBody && !g.isLocal && g.name.startsWith "core::mem::SizedTypeProperties::") then
                let (cur', c2) ← ensureGlobalClosureResolved? T prog clientOracle activeAll activeDirect cur gref.declId fuel'
                cur := cur'; cyc := cyc || c2
        | _ => pure ()
        return (cur, cyc)
      | .VTablePtr _ _ tArgs cArgs trArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          let (cur', _, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env t fuel'
          cur := cur'; cyc := cyc || c1
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel'
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel'
          cur := cur'; cyc := cyc || c1
        return (cur, cyc)
      | .TraitVTablePtr tr _ =>
        ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env tr fuel'
      | _ => return (b, false)
  termination_by structural fuel

  private def ensureTraitRefResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (env : MonoEnv) (id : TraitRefId) (fuel : Nat) : Except String (PolyBundle × Bool) :=
    match fuel with
    | 0 => return (b, false)
    | fuel' + 1 => do
      match ← getTraitRef? b id with
      | .Clause d cid _ =>
        if d == 0 then
          return (b, (env.traitArgs[cid]?.map resolvedTraitRefHasCycleStub).getD false)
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
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel'
            cur := cur'; cyc := cyc || c1
          else
            let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll [] cur env t fuel'
            cur := cur'; cyc := cyc || c1 || r.isCycleStub
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel'
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel'
          cur := cur'; cyc := cyc || c1
        return (cur, cyc)
      | .ParentClause base cid _ pTypeArgs pConstArgs =>
        let (cur0, c0) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect b env base fuel'
        match ← resolveTraitRef? T cur0 env base with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findImpl? cur0 implId
          match timpl.impliedTraitRefs[cid]? with
          | some parentId =>
            let (cur1, c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur0
              { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs } parentId fuel'
            return (cur1, c0 || c1)
          | none => return (cur0, c0)
        | .Builtin _ _ _ =>
          match ← getTraitRef? cur0 base with
          | .BuiltinOrAuto _ _ parents _ _ _ =>
            match parents[cid]? with
            | some parentId =>
              let (cur1, c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur0 env parentId fuel'
              return (cur1, c0 || c1)
            | none => return (cur0, c0)
          | _ => return (cur0, c0)
        | .Dyn .. =>
          let mut cur := cur0
          let mut cyc := c0
          for t in pTypeArgs do
            match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
          for c in pConstArgs do
            match ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
          return (cur, cyc)
        | _ => return (cur0, c0)
      | .ItemClause base assocId cid _ extraTys extraConsts extraTrs traitTypeArgs traitConstArgs =>
        let (cur0, c0) ← ensureTraitRefResolved? T prog clientOracle activeAll [] b env base fuel'
        let mut cur := cur0
        let mut cyc := c0
        let mut rExtra : List ResolvedTy := []
        for t in extraTys do
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel'
          cur := cur'; cyc := cyc || c1
          let r ← resolvePoly? T cur env t true
          let r' := { r with isCycleStub := r.isCycleStub || c1 }
          cyc := cyc || r'.isCycleStub
          rExtra := rExtra ++ [r']
        let mut mExtraConsts : List Int := []
        for c in extraConsts do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel'
          cur := cur'; cyc := cyc || c1
          mExtraConsts := mExtraConsts ++ [← resolveConstInt? T cur env c]
        let mut rExtraTrs : List ResolvedTraitRef := []
        for tr in extraTrs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel'
          cur := cur'; cyc := cyc || c1
          let rtr ← resolveTraitRef? T cur env tr
          if resolvedTraitRefHasCycleStub rtr then cyc := true
          rExtraTrs := rExtraTrs ++ [rtr]
        match ← resolveTraitRef? T cur env base with
        | .Impl implId implTys implConsts implTrs =>
          let timpl ← findImpl? cur implId
          match timpl.typeClauses.find? (fun p => p.1 == assocId) with
          | some (_, clauses) =>
            match clauses[cid]? with
            | some clauseId =>
              let (cur1, c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur
                { tyArgs := implTys ++ rExtra, constArgs := implConsts ++ mExtraConsts, traitArgs := implTrs ++ rExtraTrs } clauseId fuel'
              return (cur1, cyc || c1)
            | none => return (cur, cyc)
          | none => return (cur, cyc)
        | .Dyn .. =>
          for t in traitTypeArgs do
            match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
          for c in traitConstArgs do
            match ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
          return (cur, cyc)
        | _ => return (cur, cyc)
      | .BuiltinOrAuto _ isNoop parentRefs assocTypes pointeeSelfTy? _ =>
        if isNoop then
          return (b, false)
        let mut cur := b
        let mut cyc := false
        for pr in parentRefs do
          match ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env pr fuel' with
          | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
          | .error _ => pure ()
        for (_, pty) in assocTypes do
          match ensureTyResolved? T prog clientOracle activeAll activeDirect cur env pty fuel' with
          | .ok (cur', _, c1) => cur := cur'; cyc := cyc || c1
          | .error _ =>
            match ensurePointeeResolved? T prog clientOracle activeAll [] cur env pty fuel' with
            | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
            | .error _ => pure ()
        if let some sTy := pointeeSelfTy? then
          match ensurePointeeResolved? T prog clientOracle activeAll [] cur env sTy fuel' with
          | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
          | .error _ => pure ()
        return (cur, cyc)
      | .Dyn _ tArgs cArgs =>
        let mut cur := b
        let mut cyc := false
        for t in tArgs do
          match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' with
          | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
          | .error _ => pure ()
        for ca in cArgs do
          match ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel' with
          | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
          | .error _ => pure ()
        return (cur, cyc)
      | _ => return (b, false)
  termination_by structural fuel

  private def ensurePointeeResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (env : MonoEnv) (id : PolyTyId) (fuel : Nat) : Except String (PolyBundle × Bool) :=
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
        ensurePointeeResolved? T prog clientOracle activeAll activeDirect b env elem fuel'
      | .Array elem count =>
        let (b1, c1) ← ensurePointeeResolved? T prog clientOracle activeAll activeDirect b env elem fuel'
        let (b2, c2) ← ensureConstResolved? T prog clientOracle activeAll activeDirect b1 env count fuel'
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
            let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll [] cur env t fuel'
            let r' := { r with isCycleStub := r.isCycleStub || c1 }
            cur := cur'; cyc := cyc || c1 || r'.isCycleStub
            rTys := rTys ++ [r']
          else
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel'
            let r ← resolvePoly? T cur' env t true (needSelfTrees := false) (needNicheTree := true)
            let r' := { r with isCycleStub := r.isCycleStub || c1 }
            cur := cur'; cyc := cyc || c1 || r'.isCycleStub
            rTys := rTys ++ [r']
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel'
          cur := cur'; cyc := cyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll activeDirect cur env tr fuel'
          cur := cur'; cyc := cyc || c1
        let mConsts ← cArgs.mapM (resolveConstInt? T cur env)
        if trArgs.length != adt.numTraitClauses then
          throw s!"Adt {adt.name} (#{declId}) expects {adt.numTraitClauses} trait args, got {trArgs.length}"
        let rTraits ← trArgs.mapM (resolveTraitRef? T cur env)
        if rTraits.any resolvedTraitRefHasCycleStub then
          cyc := true
        match adt.kind with
        | .Alias inner =>
          let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll activeDirect cur
            { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner fuel'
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
          match cur.oracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers with
          | some entry => return (cur, cyc || entry.isCycleStub || entry.isCycleScratch)
          | none =>
            -- Cyclic `&`/`Box`/pointer-wrapper back-edge to an active ADT: only `PointerMetaKind`
            -- affects the pointer's size/align, so insert a temporary `pointeeOnly` stub for Pass 1;
            -- the enclosing cycle root discards placeholder-tainted entries in Pass 2 and re-keys
            -- all wrappers against its final `monoTy` in Pass 3.
            if activeAll.any (· == key) then
              let mk ← resolveMetaKind? T cur env id
              let (stubPi, stubTy) := placeholderPointeeForMeta mk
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
                rawUnpin? := none
                rawUnsafeUnpin? := none
                markerTraitsExact := false
                pointeeOnly := true
                isCycleStub := true
                isCycleScratch := true
              }
              return (upsertOracleEntry cur stubEntry, true)
            else
              let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll [] cur env id fuel'
              return (cur', cyc || c1 || r.isCycleStub)
      | _ =>
        let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll [] b env id fuel'
        return (cur', c1 || r.isCycleStub)
  termination_by structural fuel

  private def ensureAdtFieldsResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (actAll actDirect : List AdtKey) (startB : PolyBundle)
      (adt : PolyAdtDecl) (fieldEnv : MonoEnv) (fuel : Nat)
      (prioTy? : Option Ty := none) :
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
          let (sb', rField, c1) ← ensureTyResolved? T prog clientOracle actAll actDirect sb fieldEnv f fuel'
          sb := sb'; fCyc := fCyc || c1 || rField.isCycleStub
      | .Union fields =>
        for f in fields do
          let (sb', rField, c1) ← ensureTyResolved? T prog clientOracle actAll actDirect sb fieldEnv f fuel'
          sb := sb'; fCyc := fCyc || c1 || rField.isCycleStub
      | .Enum variants =>
        for (_, _, fs) in variants do
          for f in fs do
            let (sb', rField, c1) ← ensureTyResolved? T prog clientOracle actAll actDirect sb fieldEnv f fuel'
            sb := sb'; fCyc := fCyc || c1 || rField.isCycleStub
      | .Opaque | .Alias _ => pure ()
      return (sb, fCyc)
  termination_by structural fuel

  private def ensureTyResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (activeAll activeDirect : List AdtKey) (b : PolyBundle)
      (env : MonoEnv) (id : PolyTyId) (fuel : Nat := 64) :
      Except String (PolyBundle × ResolvedTy × Bool) :=
    match fuel with
    | 0 => throw s!"layout resolution recursion limit hit on PolyTyId #{id}"
    | fuel' + 1 => do
      match ← getPolyTyDef? b id with
      | .Ref _ pt =>
        let (cur, cyc) ← ensurePointeeResolved? T prog clientOracle activeAll [] b env pt fuel'
        let r ← resolvePoly? T cur env id
        return (cur, { r with isCycleStub := r.isCycleStub || cyc }, cyc || r.isCycleStub)
      | .Box pt alloc? =>
        let mut cur := b
        let mut cyc := false
        if let some allocId := alloc? then
          let (cur', rAlloc, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env allocId fuel'
          cur := cur'; cyc := cyc || c1 || rAlloc.isCycleStub
        let (cur', c2) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env pt fuel'
        let allCyc := cyc || c2
        let r ← resolvePoly? T cur' env id (allCyc && !activeAll.isEmpty)
        return (cur', { r with isCycleStub := r.isCycleStub || allCyc }, allCyc || r.isCycleStub)
      | .RawPtr pt | .PtrMetadata pt | .DynMetadata pt =>
        match resolvePoly? T b env id with
        | .ok r => return (b, r, r.isCycleStub)
        | .error _ =>
          let (cur, cyc) ← ensurePointeeResolved? T prog clientOracle activeAll [] b env pt fuel'
          let r ← resolvePoly? T cur env id
          return (cur, { r with isCycleStub := r.isCycleStub || cyc }, cyc || r.isCycleStub)
      | .Array elem count =>
        let (b1, c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect b env count fuel'
        let mCount ← resolveConstInt? T b1 env count
        if mCount == 0 then
          let (b2, c2) ← ensurePointeeResolved? T prog clientOracle activeAll [] b1 env elem fuel'
          let r ← resolvePoly? T b2 env id (c2 && !activeAll.isEmpty)
          let allCyc := c1 || c2 || r.isCycleStub
          return (b2, { r with isCycleStub := allCyc }, allCyc)
        else
          let (b2, rElem, c2) ← ensureTyResolved? T prog clientOracle activeAll activeDirect b1 env elem fuel'
          let r ← resolvePoly? T b2 env id ((c2 || rElem.isCycleStub) && !activeAll.isEmpty)
          let allCyc := c1 || c2 || rElem.isCycleStub || r.isCycleStub
          return (b2, { r with isCycleStub := allCyc }, allCyc)
      | .Slice elem | .Pattern elem _ =>
        let (b1, rElem, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect b env elem fuel'
        let c := c1 || rElem.isCycleStub
        let r ← resolvePoly? T b1 env id (c && !activeAll.isEmpty)
        let allCyc := c || r.isCycleStub
        return (b1, { r with isCycleStub := allCyc }, allCyc)
      | .DynTrait _ assocs _ _ assocTraitArgs =>
        let mut cur := b
        let mut cyc := false
        for (_, _, _, pty?) in assocs do
          if let some pty := pty? then
            match ensureTyResolved? T prog clientOracle activeAll activeDirect cur env pty fuel' with
            | .ok (cur', rAssoc, c1) => cur := cur'; cyc := cyc || c1 || rAssoc.isCycleStub
            | .error _ =>
              match ensurePointeeResolved? T prog clientOracle activeAll [] cur env pty fuel' with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
        for aarg? in assocTraitArgs do
          if let some (ts, cs) := aarg? then
            for t in ts do
              match ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel' with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
            for c in cs do
              match ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel' with
              | .ok (cur', c1) => cur := cur'; cyc := cyc || c1
              | .error _ => pure ()
        let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
        let allCyc := cyc || r.isCycleStub
        return (cur, { r with isCycleStub := allCyc }, allCyc)
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        let (cur0, cyc0) ← ensureTraitRefResolved? T prog clientOracle activeAll [] b env trId fuel'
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
              let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll (if directByVal then activeDirect else []) cur env t fuel'
              let r' := { r with isCycleStub := r.isCycleStub || c1 }
              cur := cur'; cyc := cyc || c1 || r'.isCycleStub
              rExtra := rExtra ++ [r']
            else
              let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel'
              let r ← resolvePoly? T cur' env t true
              let r' := { r with isCycleStub := r.isCycleStub || c1 }
              cur := cur'; cyc := cyc || c1 || r'.isCycleStub
              rExtra := rExtra ++ [r']
          let mut mExtraConsts : List Int := []
          for c in extraConsts do
            let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel'
            cur := cur'; cyc := cyc || c1
            mExtraConsts := mExtraConsts ++ [← resolveConstInt? T cur env c]
          let mut rExtraTrs : List ResolvedTraitRef := []
          for tr in extraTrs do
            let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel'
            cur := cur'; cyc := cyc || c1
            let rtr ← resolveTraitRef? T cur env tr
            if resolvedTraitRefHasCycleStub rtr then cyc := true
            rExtraTrs := rExtraTrs ++ [rtr]
          let subEnv : MonoEnv := {
            tyArgs := implTys ++ rExtra
            constArgs := implConsts ++ mExtraConsts
            traitArgs := implTrs ++ rExtraTrs
          }
          let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur subEnv assocPolyTy fuel'
          let allCyc := cyc || c1 || r.isCycleStub
          return (cur', { r with isCycleStub := allCyc }, allCyc)
        | .Builtin _ assocTypes _ =>
          for t in extraTys do
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel'
            cur := cur'; cyc := cyc || c1
          for c in extraConsts do
            let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel'
            cur := cur'; cyc := cyc || c1
          for tr in extraTrs do
            let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel'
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
                let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur env assocPolyTy fuel'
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
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel'
            cur := cur'; cyc := cyc || c1
          for c in extraConsts do
            let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll [] cur env c fuel'
            cur := cur'; cyc := cyc || c1
          for tr in extraTrs do
            let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel'
            cur := cur'; cyc := cyc || c1
          let r ← resolvePoly? T cur env id (cyc && !activeAll.isEmpty)
          let allCyc := cyc || r.isCycleStub
          return (cur, { r with isCycleStub := allCyc }, allCyc)
      | .Adt declId tArgs cArgs trArgs =>
        let adt ← findAdtDecl? b declId
        let mut cur := b
        let mut argCyc := false
        let mut rTys : List ResolvedTy := []
        for (t, idx) in tArgs.zipIdx do
          if adtUsesTypeVarByValue cur adt idx then
            let directByVal := adtUsesTypeVarDirectlyByValue cur adt idx
            let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll (if directByVal then activeDirect else []) cur env t fuel'
            let r' := { r with isCycleStub := r.isCycleStub || c1 }
            cur := cur'; argCyc := argCyc || c1 || r'.isCycleStub
            rTys := rTys ++ [r']
          else
            -- `adt` only mentions parameter `idx` behind a pointer (e.g. `NonNull<T>`, `MyRef<T>`)
            -- or not at all (`PhantomData<T>`), so `PointeeInfo` suffices and breaks cycles.
            let (cur', c1) ← ensurePointeeResolved? T prog clientOracle activeAll [] cur env t fuel'
            let r ← resolvePoly? T cur' env t true (needSelfTrees := false) (needNicheTree := true)
            let r' := { r with isCycleStub := r.isCycleStub || c1 }
            cur := cur'; argCyc := argCyc || c1 || r'.isCycleStub
            rTys := rTys ++ [r']
        for ca in cArgs do
          let (cur', c1) ← ensureConstResolved? T prog clientOracle activeAll activeDirect cur env ca fuel'
          cur := cur'; argCyc := argCyc || c1
        for tr in trArgs do
          let (cur', c1) ← ensureTraitRefResolved? T prog clientOracle activeAll [] cur env tr fuel'
          cur := cur'; argCyc := argCyc || c1
        let mConsts ← cArgs.mapM (resolveConstInt? T cur env)
        if trArgs.length != adt.numTraitClauses then
          throw s!"Adt {adt.name} (#{declId}) expects {adt.numTraitClauses} trait args, got {trArgs.length}"
        let rTraits ← trArgs.mapM (resolveTraitRef? T cur env)
        if rTraits.any resolvedTraitRefHasCycleStub then
          argCyc := true
        match adt.kind with
        | .Alias inner =>
          let (cur', r, c1) ← ensureTyResolved? T prog clientOracle activeAll activeDirect cur
            { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits } inner fuel'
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
          match cur.oracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers with
          | some entry =>
            let isCycleStub := entry.isCycleStub || (entry.pointeeOnly && activeAll.any (· == key))
            let r ← resolvePoly? T cur env id isCycleStub (needSelfTrees := !isCycleStub)
            let cyc := argCyc || isCycleStub || entry.isCycleScratch
            return (cur, { r with isCycleStub := r.isCycleStub || cyc }, cyc)
          | none =>
            if activeAll.any (· == key) then
              -- Pointer-mediated mutual cycle back-edge (e.g. `LeafNode -> NonNull -> InternalNode -> LeafNode`):
              -- `key` crossed a pointer boundary before reaching this by-value occurrence, so insert
              -- a temporary `pointeeOnly` stub for Pass 1 and propagate `cyc = true` to the root.
              let mk ← resolveMetaKind? T cur env id
              let (stubPi, stubTy) := placeholderPointeeForMeta mk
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
                rawUnpin? := none
                rawUnsafeUnpin? := none
                markerTraitsExact := false
                pointeeOnly := true
                isCycleStub := true
                isCycleScratch := true
              }
              return (upsertOracleEntry cur stubEntry,
                { ty := stubTy, pointee := stubPi, isPointeeOnly := true, isCycleStub := true,
                  nominalKey := .adt adt.id mNomKeys mConsts }, true)
            let baseBundle := cur
            let fieldEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
            let activeAll' := key :: activeAll
            let activeDirect' := key :: activeDirect
            -- Pass 1: resolve fields, allowing `&`/`Box`/pointer-wrapper back-edges to use a stub.
            let (pass1B, fieldCyc) ←
              ensureAdtFieldsResolved? T prog clientOracle activeAll' activeDirect' baseBundle adt fieldEnv fuel'
            let rPass1 ←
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
                    pure { ty := ce.monoTy, pointee := pi, rawUnpin? := ce.rawUnpin?, rawUnsafeUnpin? := ce.rawUnsafeUnpin? }
                  | _, _ =>
                    resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                      (fun e fid => resolvePoly? T pass1B e fid allowPo) pass1B.cEnumMinBytes
                | none =>
                  resolveMissingAdt? T prog { entries := [] } adt rTys mConsts rTraits
                    (fun e fid => resolvePoly? T pass1B e fid allowPo) pass1B.cEnumMinBytes
              else
                resolveMissingAdt? T prog clientOracle adt rTys mConsts rTraits
                  (fun e fid => resolvePoly? T pass1B e fid) pass1B.cEnumMinBytes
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
              let committedB := upsertOracleEntry pass1B newEntry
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
              let (pass2B, _) ←
                ensureAdtFieldsResolved? T prog clientOracle [] [] seededB adt fieldEnv fuel' (some rPass1.ty)
              let rFinal ← resolveMissingAdt? T prog clientOracle adt rTys mConsts rTraits
                (fun e fid => resolvePoly? T pass2B e fid) pass2B.cEnumMinBytes
              if rFinal.pointee != rPass1.pointee ||
                  rFinal.isRawUnpin != rPass1.isRawUnpin ||
                  rFinal.isRawUnsafeUnpin != rPass1.isRawUnsafeUnpin then
                throw s!"cyclic ADT `{adt.name}` (#{adt.id}) PointeeInfo did not reach a fixed point"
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
              let committedB := upsertOracleEntry cleanBaseB finalEntry
              let (pass3B, _) ←
                ensureAdtFieldsResolved? T prog clientOracle [] [] committedB adt fieldEnv fuel' (some rFinal.ty)
              let rCheck ← resolveMissingAdt? T prog clientOracle adt rTys mConsts rTraits
                (fun e fid => resolvePoly? T pass3B e fid) pass3B.cEnumMinBytes
              if rCheck != rFinal then
                throw s!"cyclic ADT `{adt.name}` (#{adt.id}) final layout did not match Pass 2"
              let rFinalResolved ← resolvePoly? T pass3B env id
              return (pass3B, { rFinalResolved with isCycleStub := rFinalResolved.isCycleStub || argCyc }, argCyc)
      | _ =>
        let r ← resolvePoly? T b env id (!activeAll.isEmpty)
        return (b, r, r.isCycleStub)
  termination_by structural fuel
end

mutual
  private def ensurePlaceResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (b : PolyBundle) (env : MonoEnv)
      (p : PolyPlaceExpr) : Except String PolyBundle :=
    match p with
    | .Local _ => return b
    | .Global declId tArgs cArgs => do
      let mut cur := b
      for t in tArgs do cur := (← ensureTyResolved? T prog clientOracle [] [] cur env t).1
      for c in cArgs do cur := (← ensureConstResolved? T prog clientOracle [] [] cur env c 64).1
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
                { tyArgs := [], constArgs := [], traitArgs := [] } g.ty).1
            for r in g.relocations do
              if !seenG.contains r.globalId then
                seenG := r.globalId :: seenG
                queueG := r.globalId :: queueG
      return cur
    | .Deref op ty => do
      let b1 ← ensureValueResolved? T prog clientOracle b env op
      return (← ensureTyResolved? T prog clientOracle [] [] b1 env ty).1
    | .Field root _ | .Downcast root _ _ =>
      ensurePlaceResolved? T prog clientOracle b env root
    | .Index root idx => do
      let b1 ← ensurePlaceResolved? T prog clientOracle b env root
      ensureValueResolved? T prog clientOracle b1 env idx
  termination_by structural p

  private def ensureValueListResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (b : PolyBundle) (env : MonoEnv)
      (vs : List PolyValueExpr) : Except String PolyBundle :=
    match vs with
    | [] => return b
    | v :: rest => do
      let b1 ← ensureValueResolved? T prog clientOracle b env v
      ensureValueListResolved? T prog clientOracle b1 env rest
  termination_by structural vs

  private def ensureValueResolved? (T : Type) [Target T] (prog : Program)
      (clientOracle : LayoutOracle) (b : PolyBundle) (env : MonoEnv)
      (v : PolyValueExpr) : Except String PolyBundle :=
    match v with
    | .Constant c ty => do
      let b1 := (← ensureConstResolved? T prog clientOracle [] [] b env c 64).1
      return (← ensureTyResolved? T prog clientOracle [] [] b1 env ty).1
    | .Tuple elems ty => do
      let cur ← ensureValueListResolved? T prog clientOracle b env elems
      return (← ensureTyResolved? T prog clientOracle [] [] cur env ty).1
    | .Repeat val count ty => do
      let b1 ← ensureValueResolved? T prog clientOracle b env val
      let b2 := (← ensureConstResolved? T prog clientOracle [] [] b1 env count 64).1
      return (← ensureTyResolved? T prog clientOracle [] [] b2 env ty).1
    | .Union _ expr ty | .Variant _ _ expr ty => do
      let b1 ← ensureValueResolved? T prog clientOracle b env expr
      return (← ensureTyResolved? T prog clientOracle [] [] b1 env ty).1
    | .GetDiscriminant p _ | .Load p =>
      ensurePlaceResolved? T prog clientOracle b env p
    | .AddrOf p ptrTy => do
      let b1 ← ensurePlaceResolved? T prog clientOracle b env p
      return (← ensureTyResolved? T prog clientOracle [] [] b1 env ptrTy).1
    | .UnOp op operand => do
      let b1 ← ensureValueResolved? T prog clientOracle b env operand
      match op with
      | .Cast (.Transmute ty) | .Cast (.RawPtrCast _ ty) | .GetUserMetadata ty | .ComputeSize ty | .ComputeAlign ty =>
        return (← ensureTyResolved? T prog clientOracle [] [] b1 env ty).1
      | _ => return b1
    | .BinOp op l r => do
      let b1 ← ensureValueResolved? T prog clientOracle b env l
      let b2 ← ensureValueResolved? T prog clientOracle b1 env r
      match op with
      | .ConstructWidePointer ty _ =>
        return (← ensureTyResolved? T prog clientOracle [] [] b2 env ty).1
      | _ => return b2
    | .SizeOf ty | .AlignOf ty => do
      return (← ensureTyResolved? T prog clientOracle [] [] b env ty).1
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
    (callee : PolyCallee) : Except String PolyBundle := do
  let mut cur := b
  match callee with
  | .Fun fr =>
    for t in fr.typeArgs do cur := (← ensureTyResolved? T prog clientOracle [] [] cur env t).1
    for c in fr.constArgs do cur := (← ensureConstResolved? T prog clientOracle [] [] cur env c 64).1
    for tr in fr.traitRefs do cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur env tr 64).1
  | .Trait trId methodId tArgs cArgs trArgs selfTy? =>
    cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur env trId 64).1
    if let some sp := selfTy? then
      cur := (← ensureTyResolved? T prog clientOracle [] [] cur env sp).1
    for t in tArgs do cur := (← ensureTyResolved? T prog clientOracle [] [] cur env t).1
    for c in cArgs do cur := (← ensureConstResolved? T prog clientOracle [] [] cur env c 64).1
    for tr in trArgs do cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur env tr 64).1
    match ← resolveTraitRef? T cur env trId with
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findImpl? cur implId
      if let some (_, methodFun) := timpl.methods.find? (fun p => p.1 == methodId) then
        let rCallTys ← tArgs.mapM (resolvePoly? T cur env · true)
        let mCallConsts ← cArgs.mapM (resolveConstInt? T cur env)
        let mCallTrs ← trArgs.mapM (resolveTraitRef? T cur env)
        let combinedEnv : MonoEnv := {
          tyArgs := implTys ++ rCallTys
          constArgs := implConsts ++ mCallConsts
          traitArgs := implTrs ++ mCallTrs
        }
        for t in methodFun.typeArgs do
          cur := (← ensureTyResolved? T prog clientOracle [] [] cur combinedEnv t).1
        for c in methodFun.constArgs do
          cur := (← ensureConstResolved? T prog clientOracle [] [] cur combinedEnv c 64).1
        for tr in methodFun.traitRefs do
          cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur combinedEnv tr 64).1
    | .Dyn tid dynTys dynConsts dynAssocs dynAssocDestructs dynSuperPath dynArgKeys dynValKeys dynNonSelfKey? =>
      let td ← findTraitDecl? cur tid
      if let some (some msig) := td.methodSigs[methodId]? then
        let rCallTys ← tArgs.mapM (resolvePoly? T cur env · true)
        let mCallConsts ← cArgs.mapM (resolveConstInt? T cur env)
        let mCallTrs ← trArgs.mapM (resolveTraitRef? T cur env)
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
        }
        for t in msig.inputs do
          cur := (← ensureTyResolved? T prog clientOracle [] [] cur dynEnv t).1
        cur := (← ensureTyResolved? T prog clientOracle [] [] cur dynEnv msig.output).1
    | _ => pure ()
  | .TraitConstInit trId cid =>
    cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur env trId 64).1
    match ← resolveTraitRef? T cur env trId with
    | .Impl implId implTys implConsts implTrs =>
      let timpl ← findImpl? cur implId
      if let some (_, gref) := timpl.consts.find? (fun p => p.1 == cid) then
        let implEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
        for t in gref.typeArgs do
          cur := (← ensureTyResolved? T prog clientOracle [] [] cur implEnv t).1
        for c in gref.constArgs do
          cur := (← ensureConstResolved? T prog clientOracle [] [] cur implEnv c 64).1
        for tr in gref.traitRefs do
          cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur implEnv tr 64).1
        if let some g := cur.globals.find? (·.id == gref.declId) then
          if g.initFun?.isSome then
            let gTys ← gref.typeArgs.mapM (resolvePoly? T cur implEnv · true)
            let gConsts ← gref.constArgs.mapM (resolveConstInt? T cur implEnv)
            let gTrs ← gref.traitRefs.mapM (resolveTraitRef? T cur implEnv)
            let gEnv : MonoEnv := { tyArgs := gTys, constArgs := gConsts, traitArgs := gTrs }
            for t in g.initTypeArgs do
              cur := (← ensureTyResolved? T prog clientOracle [] [] cur gEnv t).1
            for c in g.initConstArgs do
              cur := (← ensureConstResolved? T prog clientOracle [] [] cur gEnv c 64).1
            for tr in g.initTraitRefs do
              cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur gEnv tr 64).1
          else if g.bytes.isSome then
            cur := (← ensureGlobalClosureResolved? T prog clientOracle [] [] cur g.id 64).1
    | _ => pure ()
  | .StaticInitAddr gid =>
    if let some g := cur.globals.find? (·.id == gid) then
      let emptyEnv : MonoEnv := { tyArgs := [], constArgs := [], traitArgs := [] }
      cur := (← ensureTyResolved? T prog clientOracle [] [] cur emptyEnv g.ty).1
      if g.initFun?.isSome then
        for t in g.initTypeArgs do
          cur := (← ensureTyResolved? T prog clientOracle [] [] cur emptyEnv t).1
        for c in g.initConstArgs do
          cur := (← ensureConstResolved? T prog clientOracle [] [] cur emptyEnv c 64).1
        for tr in g.initTraitRefs do
          cur := (← ensureTraitRefResolved? T prog clientOracle [] [] cur emptyEnv tr 64).1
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

/-- Synthesize missing ADT dependency entries needed to check `entry`'s fields
    (Tier 2 deterministic repr + Tier 3 canonical `HasRepr`-valid `repr(Rust)`).
    Never overwrites existing `rustc` entries; every synthesized entry is verified by
    `checkAdtHasRepr`. Returns `(updatedBundle, numSynthesized)`. -/
def completeMissingDepsForEntry? (T : Type) [Target T] (prog : Program)
    (bundle : PolyBundle) (entry : OracleEntry)
    (clientOracle : LayoutOracle := { entries := [] }) :
    Except String (PolyBundle × Nat) := do
  if entry.pointeeOnly then
    return (bundle, 0)
  let adt ← findAdtDecl? bundle entry.declId
  if adt.isBox then
    return (bundle, 0)
  let env ← buildEntryEnv? T bundle entry
  let beforeLen := bundle.oracle.entries.length
  let (cur', _) ← ensureAdtFieldsResolved? T prog clientOracle [] [] bundle adt env 256
  return (cur', cur'.oracle.entries.length - beforeLen)

/-- Complete missing ADT field dependencies across all `bundle.oracle.entries` using
    Tier 2/3 layout synthesis, then verify the entire resulting oracle (`verifyFixedOracle`)
    so every original `rustc` entry and every synthesized entry satisfies `AdtHasRepr`
    without conflicts. -/
def completeOracleEntries? (T : Type) [Target T] (bundle : PolyBundle)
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

private def ensureSingleFunOracle? (T : Type) [Target T] (traitsProg : Program)
    (clientOracle : LayoutOracle) (bundle : PolyBundle) (pfun : PolyFunction)
    (env : MonoEnv) : PolyBundle := Id.run do
  let mut cur := bundle
  for (_, pty) in pfun.locals do
    cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur env pty)
  for (_, blk) in pfun.blocks do
    for s in blk.statements do
      match s with
      | .Assign d src =>
        cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env d)
        cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env src)
      | .PlaceMention p | .SetDiscriminant p _ _ | .Validate p _ | .Deinit p =>
        cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env p)
      | .StorageLive _ | .StorageDead _ => pure ()
    match blk.terminator with
    | .Switch val _ _ | .StartUnwind val _ =>
      cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env val)
    | .Intrinsic _ args ret _ =>
      for a in args do cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env a)
      cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env ret)
    | .Call callee _ args ret _ _ =>
      cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur env callee)
      for a in args do
        match a with
        | .ByValue v => cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env v)
        | .InPlace p => cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env p)
      cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env ret)
    | .CallIndirect fnVal _ args ret _ _ =>
      cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env fnVal)
      for a in args do
        match a with
        | .ByValue v => cur := tryEnsureBundle cur (ensureValueResolved? T traitsProg clientOracle cur env v)
        | .InPlace p => cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env p)
      cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env ret)
    | .Drop p ty callee _ _ _ packedSub? _ =>
      cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur env ty)
      cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur env callee)
      cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env p)
      if let some (b, _, _) := packedSub? then
        cur := tryEnsureBundle cur (ensurePlaceResolved? T traitsProg clientOracle cur env b)
    | _ => pure ()
    for vtConst in collectBlockVTables blk do
      cur := tryEnsureBundle2 cur (ensureConstResolved? T traitsProg clientOracle [] [] cur env vtConst 64)
  return cur

/-- On-demand layout synthesis for a single polymorphic function + concrete `MonoEnv` (`MonoKey`). -/
def completeFunKeyOracle? (T : Type) [Target T] (bundle : PolyBundle) (key : MonoKey)
    (clientOracle : LayoutOracle := { entries := [] }) : PolyBundle :=
  let bundle := bundle.withFreshClosures
  match bundle.functions.find? (·.id == key.funId) with
  | some pfun =>
    let traitsProg := traitsStubProgram bundle
    (ensureSingleFunOracle? T traitsProg clientOracle bundle pfun key.env).withFreshClosures
  | none => bundle

/-- Complete `bundle.oracle` across all reachable functions using the 3-tier policy:
    1. Keep every `rustc`-fixed layout in `bundle.oracle` (verified at import time first!).
    2. For missing ADTs with deterministic `#[repr(...)]`, compute the exact layout.
    3. For missing `repr(Rust)` ADTs, use `clientOracle` (checked with `HasRepr`) or synthesize
       a canonical `HasRepr`-valid layout. -/
def completeBundleOracle? (T : Type) [Target T] (bundle : PolyBundle)
    (clientOracle : LayoutOracle := { entries := [] }) (fuel : Nat := 1000)
    (skipInitialVerify : Bool := false) (bestEffort : Bool := false) :
    Except String PolyBundle := do
  let bundle := bundle.withFreshClosures
  -- Tier 1 gate: reject any invalid rustc-fixed layout immediately.
  if !skipInitialVerify then
    verifyFixedOracle T bundle
  let traitsProg := traitsStubProgram bundle
  let some mainId := bundle.startFn
    | return bundle
  let funMap : Std.HashMap Nat PolyFunction :=
    bundle.functions.foldl (fun m f => m.insert f.id f) {}
  let vtMap : Std.HashMap Nat PolyVTableDecl :=
    bundle.vtables.foldl (fun m vt => m.insert vt.id vt) {}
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
      cur := ensureSingleFunOracle? T traitsProg clientOracle cur pfun env
      for (_, blk) in pfun.blocks do
        for callee in collectBlockCallees blk do
          cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur env callee)
          if let .ok (some nextKey) := resolveCalleeKey? T cur env callee then
            let seen := visitedByFun.getD nextKey.1 []
            if !seen.any (· == nextKey.2) then
              visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
              worklist := worklist.push nextKey
        for vtConst in collectBlockVTables blk do
          cur := tryEnsureBundle2 cur (ensureConstResolved? T traitsProg clientOracle [] [] cur env vtConst 64)
          let mut vtQueue : Array (Nat × MonoEnv) := #[]
          let mut vtHead : Nat := 0
          let vtTarget? : Option (Nat × MonoEnv) := match vtConst with
            | .VTablePtr globalId _ tArgs cArgs trArgs =>
              match tArgs.mapM (resolvePoly? T cur env · true), cArgs.mapM (resolveConstInt? T cur env),
                  trArgs.mapM (resolveTraitRef? T cur env) with
              | .ok rTys, .ok mConsts, .ok rTrs =>
                some (globalId, { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs })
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
                    cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur vtEnv selfPoly)
                  for (_, mFun) in timpl.methods do
                    cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur vtEnv (.Fun mFun))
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
                cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur vtEnv vt.selfTy)
                for (_, mFun) in vt.methods do
                  cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur vtEnv (.Fun mFun))
                  if let .ok (some nextKey) := resolveCalleeKey? T cur vtEnv (.Fun mFun) then
                    let seen := visitedByFun.getD nextKey.1 []
                    if !seen.any (· == nextKey.2) then
                      visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
                      worklist := worklist.push nextKey
                for ss in vt.superSlots do
                  match ss.target with
                  | .Global superGid tArgs cArgs trArgs =>
                    for t in tArgs do cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur vtEnv t)
                    for c in cArgs do cur := tryEnsureBundle2 cur (ensureConstResolved? T traitsProg clientOracle [] [] cur vtEnv c 64)
                    for tr in trArgs do cur := tryEnsureBundle2 cur (ensureTraitRefResolved? T traitsProg clientOracle [] [] cur vtEnv tr 64)
                    match tArgs.mapM (resolvePoly? T cur vtEnv · true), cArgs.mapM (resolveConstInt? T cur vtEnv),
                        trArgs.mapM (resolveTraitRef? T cur vtEnv) with
                    | .ok rTys, .ok mConsts, .ok rTrs =>
                      let superEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTrs }
                      let seenVt := visitedVTables.getD superGid []
                      if !seenVt.any (· == superEnv) then
                        visitedVTables := visitedVTables.insert superGid (superEnv :: seenVt)
                        vtQueue := vtQueue.push (superGid, superEnv)
                    | _, _, _ => pure ()
                  | .TraitRef trId =>
                    cur := tryEnsureBundle2 cur (ensureTraitRefResolved? T traitsProg clientOracle [] [] cur vtEnv trId 64)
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
                            cur := tryEnsureBundle1 cur (ensureTyResolved? T traitsProg clientOracle [] [] cur superEnv selfPoly)
                          for (_, mFun) in timpl.methods do
                            cur := tryEnsureBundle cur (ensureCalleeResolved? T traitsProg clientOracle cur superEnv (.Fun mFun))
                            if let .ok (some nextKey) := resolveCalleeKey? T cur superEnv (.Fun mFun) then
                              let seen := visitedByFun.getD nextKey.1 []
                              if !seen.any (· == nextKey.2) then
                                visitedByFun := visitedByFun.insert nextKey.1 (nextKey.2 :: seen)
                                worklist := worklist.push nextKey
            else
              break
    else
      break
  if !bestEffort && head < worklist.size then
    throw s!"completeBundleOracle? exceeded fuel {fuel}"
  if cur.oracle.entries.any (fun e => e.isCycleStub || e.isCycleScratch) then
    throw "completeBundleOracle? internal error: leaked cycle stub/scratch oracle entry"
  return cur.withFreshClosures

/-- End-to-end 3-tier monomorphization: verifies `rustc`'s fixed oracle, fills any missing
    instantiations deterministically (`repr(C)`/`repr(transparent)`/`repr(prim)`) or via
    `clientOracle` / canonical `repr(Rust)` synthesis, verifies the completed oracle (`R24-H4`),
    and monomorphizes into `Program`. -/
def monomorphize3Tier? (T : Type) [Target T] (bundle : PolyBundle)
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
def importLlbc? (T : Type) [Target T] (krate : Crate)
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
def verifyCrateLayoutsOnly? (T : Type) [Target T] (krate : Crate)
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) : Except String PolyBundle := do
  let bodyless : Crate := { krate with funDecls := #[], entryPoint? := none }
  importLlbc? T bodyless targetTriple? allowHarnessIntrinsics

/-- Lower and monomorphize a Charon `LLBC.Crate` using the 3-tier policy:
    1. Keep `rustc`-fixed layouts (verified at import time; preserved on the returned first bundle).
    2. Compute exact layouts for missing deterministic `#[repr(...)]` types.
    3. Use `clientOracle` (checked with `HasRepr`) or canonical `HasRepr`-valid synthesis for
       missing `repr(Rust)` types. -/
def monomorphizeLlbc? (T : Type) [Target T] (krate : Crate)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) :
    Except String (PolyBundle × MiniRust.Program) := do
  let rustcBundle ← importLlbc? T krate targetTriple? allowHarnessIntrinsics
  MiniRust.Poly.monomorphize3Tier? T rustcBundle clientOracle

/-- Lower and monomorphize a Charon `LLBC.Crate` with an explicit oracle replacing `rustc`'s
    recorded layouts (still verified with `verifyFixedOracle` and completed via Tiers 2 & 3). -/
def monomorphizeLlbcWithOracle? (T : Type) [Target T] (krate : Crate) (oracle : LayoutOracle)
    (clientOracle : LayoutOracle := { entries := [] })
    (targetTriple? : Option String := none)
    (allowHarnessIntrinsics : Bool := false) :
    Except String (PolyBundle × MiniRust.Program) := do
  let ti ← selectTarget krate targetTriple?
  validateTargetInfo T krate ti
  let bundle ← lowerCrateToPoly krate targetTriple? (some oracle) allowHarnessIntrinsics
  MiniRust.Poly.monomorphize3Tier? T bundle clientOracle


end MiniRust.LLBC
