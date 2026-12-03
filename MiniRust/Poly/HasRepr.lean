import MiniRust.Poly.Monomorphize

/-!
# Relational `HasRepr` and Computable `LayoutOracle` Verification

Separates un-laid-out machine types (`MType` / `AdtReprSpec` + Rust `ReprOptions` + marker flags)
from concrete fused `MiniRust.Ty × PointeeInfo` pairs (`ResolvedTy`) via a plain non-dependent
relation `HasRepr`, avoiding dependent `Layout : MType → Type` families and `LayoutInput` wrappers.

`HasRepr` reuses `minirust-tcb`'s `Ty.Wf` (including `EnumWfCheck` and its Galois-connection
theorems) and layers:
1. Structural correspondence between ADT fields / explicit-discriminant variants and `Ty`.
2. Rust `#[repr(...)]` guarantees (`repr(Rust)`, `repr(C)`, `repr(transparent)`, `repr(packed(N))`,
   `repr(align(N))`, `repr(C, prim)`, `repr(prim)`), parameterized by `[Target T]`.
3. `PointeeInfo` consistency (`layout`, `UnsafeCell` byte ranges, `freeze`, `unpin`).
-/

namespace MiniRust.Poly

open Specr
open MiniRust (IntType PointerMetaKind LayoutStrategy UnsafeCellStrategy PointeeInfo
  PtrType PrimPattern Discriminator Variant Ty TupleHeadLayout Program TraitName
  Offset Target)

/-! ## Arithmetic and `UnsafeCell` Interval Normalization -/

def alignUp (x a : Nat) : Nat :=
  if a == 0 then x else ((x + a - 1) / a) * a

def isPow2Nat (n : Nat) : Bool :=
  n > 0 && (n &&& (n - 1)) == 0

/-- Maximum alignment allowed by `#[repr(align(x))]` / `#[repr(packed(x))]` (`r-layout.repr.alignment.constraint-alignment`). -/
def maxReprAlign : Nat := 1 <<< 29

def isValidReprAlign (n : Nat) : Bool :=
  isPow2Nat n && n ≤ maxReprAlign

def checkTransparentExclusive (reprOpts : ReprOptions) : Except String Unit := do
  if reprOpts.reprAlgo != .Rust then
    throw "repr(transparent) cannot be combined with repr(C) or repr(simd)"
  if reprOpts.alignModif.isSome then
    throw "repr(transparent) cannot be combined with align/packed"
  if reprOpts.explicitDiscrType.isSome then
    throw "repr(transparent) cannot be combined with a primitive representation"

/-- Choose the canonical C enum tag integer type for a non-empty plain `#[repr(C)]` enum
    given the target's minimum C enum width (`c_enum_smallest_repr_ty`) and discriminant values. -/
def cEnumTagTy? (cEnumMinBytes : Nat) (discs : List Int) : Except String IntType := do
  let minBytes := max 1 cEnumMinBytes
  let signed : Signedness := if discs.any (· < 0) then .Signed else .Unsigned
  for w in [1, 2, 4, 8, 16] do
    if w ≥ minBytes then
      let it : IntType := { signed, size := ⟨w⟩ }
      if discs.all it.canRepresent then
        return it
  throw s!"repr(C) enum discriminants {discs} do not fit in any standard integer tag type"

def effAlign (packed : Option Nat) (a : Nat) : Nat :=
  match packed with
  | none => a
  | some p => min a p

/-- Sequential `#[repr(C)]` cursor over `(size, align)` pairs:
    returns `(fieldOffsets, endCursor, maxAlign)`. -/
def reprCFields (packed : Option Nat) (initOff : Nat) (minAlign : Nat)
    (fs : List (Nat × Nat)) : List Nat × Nat × Nat :=
  let rec go (cursor accAlign : Nat) (offsRev : List Nat) :
      List (Nat × Nat) → List Nat × Nat × Nat
    | [] => (offsRev.reverse, cursor, accAlign)
    | (sz, al) :: rest =>
      let ea := effAlign packed al
      let off := alignUp cursor ea
      go (off + sz) (max accAlign ea) (off :: offsRev) rest
  go initOff minAlign [] fs

def insertCellSorted (c : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [c]
  | x :: xs =>
    if c.1 < x.1 || (c.1 == x.1 && c.2 ≤ x.2) then c :: x :: xs
    else x :: insertCellSorted c xs

def coalesceCells : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | [c] => [c]
  | (s1, l1) :: (s2, l2) :: rest =>
    if s2 ≤ s1 + l1 then
      let endMax := max (s1 + l1) (s2 + l2)
      coalesceCells ((s1, endMax - s1) :: rest)
    else
      (s1, l1) :: coalesceCells ((s2, l2) :: rest)

/-- Canonical non-empty, sorted, coalesced `(offset, size)` byte intervals. -/
def normalizeCells (cells : List (Offset × Size)) : List (Nat × Nat) :=
  let nonEmpty := cells.filterMap fun (o, s) =>
    let len := s.bytes.toNat
    if len > 0 then some (o.bytes.toNat, len) else none
  let sorted := nonEmpty.foldr insertCellSorted []
  coalesceCells sorted

def shiftCells (base : Offset) (cells : List (Offset × Size)) : List (Offset × Size) :=
  cells.map fun (o, s) => (base + o, s)

def wholeSizedCells (sz : Size) : List (Nat × Nat) :=
  let n := sz.bytes.toNat
  if n == 0 then [] else [(0, n)]

/-- Repeat `cells` for `count` contiguous array elements of stride `elemSize`. -/
def repeatCells (elemSize : Nat) : Nat → List (Offset × Size) → List (Offset × Size)
  | 0, _ => []
  | k + 1, cells =>
    repeatCells elemSize k cells ++ shiftCells ⟨k * elemSize⟩ cells

inductive NormUnsafeCells where
  | sized (cells : List (Nat × Nat))
  | slice (cells : List (Nat × Nat))
  | tuple (head : List (Nat × Nat)) (tail : NormUnsafeCells)
  | traitObject
  deriving Repr, BEq

def normalizeUnsafeCells : UnsafeCellStrategy → NormUnsafeCells
  | .Sized cs => .sized (normalizeCells cs)
  | .Slice cs => .slice (normalizeCells cs)
  | .Tuple hc tc => .tuple (normalizeCells hc) (normalizeUnsafeCells tc)
  | .TraitObject => .traitObject

def allNormCellsForLayout : LayoutStrategy → NormUnsafeCells
  | .Sized sz _ => .sized (wholeSizedCells sz)
  | .Slice esz _ => .slice (wholeSizedCells esz)
  | .Tuple head tail => .tuple (wholeSizedCells head.«end») (allNormCellsForLayout tail)
  | .TraitObject _ => .traitObject

def isEmptyNormCells : NormUnsafeCells → Bool
  | .sized cs | .slice cs => cs.isEmpty
  | .tuple hc tc => hc.isEmpty && isEmptyNormCells tc
  | .traitObject => false

/-! ## Un-Laid-Out Machine Types (`MType` and Shallow `AdtReprSpec`) -/

/-- Full non-dependent un-laid-out machine type covering all MiniRust type constructors. -/
inductive MType where
  | int (it : IntType)
  | bool
  | ptr (pt : PtrType)
  | patternedPrim (base : MType) (pat : PrimPattern)
  | array (elem : MType) (count : Int)
  | slice (elem : MType)
  | traitObject (name : TraitName)
  | struct (fields : List MType) (repr : ReprOptions)
      (isUnsafeCell : Bool := false) (isPhantomPinned : Bool := false) (isUnit : Bool := false)
  | union (fields : List MType) (repr : ReprOptions) (isPhantomPinned : Bool := false)
  | enum (variants : List (Int × List MType)) (repr : ReprOptions)
      (isPhantomPinned : Bool := false)
  deriving Repr

/-- Single-layer ADT specification given already-resolved field `ResolvedTy`s. -/
inductive AdtReprSpec where
  | struct (fields : List ResolvedTy) (repr : ReprOptions)
      (isUnsafeCell : Bool) (isPhantomPinned : Bool) (isUnit : Bool := false)
  | union (fields : List ResolvedTy) (repr : ReprOptions) (isPhantomPinned : Bool)
  | enum (variants : List (Int × List ResolvedTy)) (repr : ReprOptions)
      (isPhantomPinned : Bool) (expectedDiscTy? : Option IntType := none)
  | opaque (isUnsafeCell : Bool) (isPhantomPinned : Bool)
  deriving Repr

/-! ## Structural and `#[repr(...)]` Predicates & Checkers -/

def sizedLayoutOf? (T : Type) [Target T] (ty : Ty) : Option (Nat × Nat) :=
  match ty.layout? T with
  | some (.Sized sz al) => some (sz.bytes.toNat, al.bytes.toNat)
  | _ => none

def isOneZstLayout : Option (Nat × Nat) → Bool
  | some (0, 1) => true
  | _ => false

def splitStructFields (fields : List ResolvedTy) :
    List ResolvedTy × Option ResolvedTy :=
  match fields.reverse with
  | [] => ([], none)
  | last :: revInit =>
    if last.pointee.layout.isSized then (fields, none)
    else (revInit.reverse, some last)

def checkTupleFieldsMatch (specFields : List ResolvedTy)
    (sizedFields : List (Offset × Ty)) (unsizedField : Option Ty) : Except String Unit := do
  let (specSized, specUnsized) := splitStructFields specFields
  if sizedFields.length != specSized.length then
    throw s!"struct sized field count mismatch: layout has {sizedFields.length}, decl has {specSized.length}"
  for ((_, layoutTy), specF) in sizedFields.zip specSized do
    if layoutTy != specF.ty then
      throw s!"struct field type mismatch: layout has {repr layoutTy}, decl has {repr specF.ty}"
  match unsizedField, specUnsized with
  | none, none => pure ()
  | some lTail, some sTail =>
    if lTail != sTail.ty then
      throw s!"struct unsized tail type mismatch: layout has {repr lTail}, decl has {repr sTail.ty}"
  | _, _ => throw "struct unsized tail presence mismatch"

def checkTupleReasonablyAligned (T : Type) [Target T]
    (sizedFields : List (Offset × Ty)) (headAlign : Nat) : Except String Unit := do
  for (off, fty) in sizedFields do
    let some (_, fal) := sizedLayoutOf? T fty
      | throw s!"expected sized head field {repr fty}"
    if fal == 0 || off.bytes.toNat % fal != 0 then
      throw s!"field at offset {off.bytes} is not aligned to {fal}"
    if headAlign < fal then
      throw s!"tuple align {headAlign} < field align {fal}"

/-- Statically known alignment of a `LayoutStrategy` (returns `some 1` for `dyn Trait` tails,
    whose runtime alignment comes from the vtable). -/
private def staticTailAlign? : LayoutStrategy → Option Nat
  | .Sized _ al => some al.bytes.toNat
  | .Slice _ al => some al.bytes.toNat
  | .Tuple head tail =>
    (staticTailAlign? tail).map fun ta =>
      let capped := match head.packed_align with
        | some p => min ta p.bytes.toNat
        | none => ta
      max head.align.bytes.toNat capped
  | .TraitObject _ => some 1

/-- In MiniRust, a DST head's `end` may either stop immediately after the last sized field
    (`cursor`) or already include the padding up to a statically aligned tail (such as `[T]`),
    since `TupleHeadLayout.tailOffset` rounds `end` up to `effAlign packed tailAlign` either way. -/
private def dstHeadEndMatches (T : Type) [Target T] (packed : Option Nat)
    (cursor actualEnd : Nat) (uty : Ty) : Bool :=
  actualEnd == cursor ||
  match (uty.layout? T).bind staticTailAlign? with
  | some tal => actualEnd == alignUp cursor (effAlign packed tal)
  | none => false

/-- Canonical insertion order for checking minimal inter-field padding under `#[repr(packed(p))]`:
    sort `(offset, size, effAlign)` by `(offset ASC, size > 0 ASC, effAlign DESC)` so any ZST
    whose alignment advances the cursor precedes lower-aligned ZSTs and the single non-ZST at the
    same offset. -/
private def insertPackedField (f : Nat × Nat × Nat) :
    List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | [] => [f]
  | x :: xs =>
    let fNonZst := f.2.1 > 0
    let xNonZst := x.2.1 > 0
    let before :=
      f.1 < x.1 ||
      (f.1 == x.1 && (!fNonZst && xNonZst)) ||
      (f.1 == x.1 && fNonZst == xNonZst && f.2.2 ≥ x.2.2)
    if before then f :: x :: xs else x :: insertPackedField f xs

def checkTuplePacked (T : Type) [Target T] (p : Nat)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (unsizedField : Option Ty) : Except String Unit := do
  if !isValidReprAlign p then
    throw s!"repr(packed({p})) must be a power of two in 1..=2^29"
  let hal := head.align.bytes.toNat
  if hal > p then
    throw s!"packed({p}) tuple align {hal} exceeds {p}"
  let mut placed : List (Nat × Nat × Nat) := []
  for (off, fty) in sizedFields do
    let some (fsz, fal) := sizedLayoutOf? T fty
      | throw s!"expected sized head field {repr fty}"
    let ea := min p fal
    if ea == 0 || off.bytes.toNat % ea != 0 then
      throw s!"packed({p}) field at offset {off.bytes} not aligned to {ea}"
    if hal < ea then
      throw s!"packed({p}) tuple align {hal} < effective field align {ea}"
    placed := insertPackedField (off.bytes.toNat, fsz, ea) placed
  let mut cursor := 0
  for (off, fsz, ea) in placed do
    let minOff := alignUp cursor ea
    if off != minOff then
      throw s!"packed({p}) field at offset {off} has excess inter-field padding (expected {minOff})"
    cursor := off + fsz
  match unsizedField with
  | none =>
    let expectedEnd := alignUp cursor hal
    if head.«end».bytes.toNat != expectedEnd then
      throw s!"packed({p}) tuple size {head.«end».bytes} != expected {expectedEnd}"
  | some uty =>
    if !dstHeadEndMatches T (some p) cursor head.«end».bytes.toNat uty then
      throw s!"packed({p}) DST head_end {head.«end».bytes} != expected {cursor}"
    if head.packed_align.map (·.bytes.toNat) != some p then
      throw s!"packed({p}) DST packed_align mismatch: got {repr head.packed_align}"

def checkTupleTransparent (T : Type) [Target T] (reprOpts : ReprOptions)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (unsizedField : Option Ty) : Except String Unit := do
  checkTransparentExclusive reprOpts
  let mut nonZsts : List (Nat × Nat × Nat) := []
  for (off, fty) in sizedFields do
    let some (fsz, fal) := sizedLayoutOf? T fty
      | throw s!"expected sized head field {repr fty}"
    if !(fsz == 0 && fal == 1) then
      nonZsts := nonZsts ++ [(off.bytes.toNat, fsz, fal)]
  match unsizedField with
  | none =>
    match nonZsts with
    | [] =>
      if head.«end».bytes.toNat != 0 || head.align.bytes.toNat != 1 then
        throw s!"all-1-ZST repr(transparent) must have size 0, align 1; got ({head.«end».bytes}, {head.align.bytes})"
    | [(off, fsz, fal)] =>
      if off != 0 || head.«end».bytes.toNat != fsz || head.align.bytes.toNat != fal then
        throw s!"repr(transparent) mismatch: field (off={off}, sz={fsz}, al={fal}) vs outer (sz={head.«end».bytes}, al={head.align.bytes})"
    | _ =>
      throw s!"repr(transparent) has {nonZsts.length} non-1-ZST fields"
  | some _ =>
    if !nonZsts.isEmpty || head.«end».bytes.toNat != 0 || head.align.bytes.toNat != 1 || head.packed_align.isSome then
      throw "unsized repr(transparent) must have only 1-ZST head fields at offset 0"

def checkTupleReprC (T : Type) [Target T] (alignModif : Option AlignmentModifier)
    (initOff : Nat) (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (unsizedField : Option Ty) : Except String Unit := do
  let (packed, minAlign) ← match alignModif with
    | none => pure (none, 1)
    | some (.Pack p) =>
      if !isValidReprAlign p then throw s!"repr(C, packed({p})) must be a power of two in 1..=2^29"
      pure (some p, 1)
    | some (.Align a) =>
      if !isValidReprAlign a then throw s!"repr(C, align({a})) must be a power of two in 1..=2^29"
      pure (none, a)
  let mut fieldSAs : List (Nat × Nat) := []
  for (_, fty) in sizedFields do
    let some sa := sizedLayoutOf? T fty
      | throw s!"expected sized head field {repr fty}"
    fieldSAs := fieldSAs ++ [sa]
  let (expOffs, cursor, expAlign) := reprCFields packed initOff minAlign fieldSAs
  for ((off, _), expOff) in sizedFields.zip expOffs do
    if off.bytes.toNat != expOff then
      throw s!"repr(C) field offset {off.bytes} != expected {expOff}"
  if head.align.bytes.toNat != expAlign then
    throw s!"repr(C) align {head.align.bytes} != expected {expAlign}"
  match unsizedField with
  | none =>
    let expSize := alignUp cursor expAlign
    if head.«end».bytes.toNat != expSize then
      throw s!"repr(C) size {head.«end».bytes} != expected {expSize}"
  | some uty =>
    if !dstHeadEndMatches T packed cursor head.«end».bytes.toNat uty then
      throw s!"repr(C) DST head_end {head.«end».bytes} != expected {cursor}"
    if head.packed_align.map (·.bytes.toNat) != packed then
      throw s!"repr(C) DST packed_align mismatch: got {repr head.packed_align}, expected {repr packed}"

def checkTupleRepr (T : Type) [Target T] (repr : ReprOptions)
    (sizedFields : List (Offset × Ty)) (head : TupleHeadLayout)
    (unsizedField : Option Ty) (isUnit : Bool := false) : Except String Unit := do
  if repr.explicitDiscrType.isSome then
    throw "primitive representation is only valid on enums"
  if repr.transparent then
    checkTupleTransparent T repr sizedFields head unsizedField
  else
    match repr.reprAlgo with
    | .Rust =>
      match repr.alignModif with
      | none =>
        checkTupleReasonablyAligned T sizedFields head.align.bytes.toNat
        if unsizedField.isSome && head.packed_align.isSome then
          throw "unpacked repr(Rust) DST cannot have packed_align"
      | some (.Align a) =>
        if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
        checkTupleReasonablyAligned T sizedFields head.align.bytes.toNat
        if head.align.bytes.toNat < a then
          throw s!"repr(align({a})) tuple align {head.align.bytes} < {a}"
        if unsizedField.isSome && head.packed_align.isSome then
          throw "repr(align) DST cannot have packed_align"
      | some (.Pack p) =>
        checkTuplePacked T p sizedFields head unsizedField
      if unsizedField.isNone then
        let allZst := sizedFields.all fun (_, fty) =>
          (sizedLayoutOf? T fty).map (·.1 == 0) |>.getD false
        if allZst && head.«end».bytes.toNat != 0 then
          throw s!"all-ZST repr(Rust) struct must have size 0, got {head.«end».bytes}"
      if isUnit then
        if unsizedField.isSome || head.«end».bytes.toNat != 0 || head.align.bytes.toNat != 1 then
          throw s!"unit tuple `()` must have size 0, align 1; got ({head.«end».bytes}, {head.align.bytes})"
    | .Simd =>
      if unsizedField.isSome then
        throw "repr(simd) struct cannot be unsized"
      checkTupleReasonablyAligned T sizedFields head.align.bytes.toNat
    | .C => checkTupleReprC T repr.alignModif 0 sizedFields head unsizedField

def checkUnionRepr (T : Type) [Target T] (specFields : List ResolvedTy)
    (reprOpts : ReprOptions) (fields : List (Offset × Ty)) (size : Size) (align : Align) :
    Except String Unit := do
  if reprOpts.explicitDiscrType.isSome then
    throw "primitive representation is only valid on enums"
  if fields.length != specFields.length then
    throw s!"union field count mismatch: layout has {fields.length}, decl has {specFields.length}"
  let mut maxSize := 0
  let mut maxNatAlign := 1
  let mut nonZsts : List (Nat × Nat) := []
  for ((off, fty), sf) in fields.zip specFields do
    if off.bytes.toNat != 0 then
      throw s!"union field offset {off.bytes} != 0"
    if fty != sf.ty then
      throw s!"union field type mismatch: layout has {repr fty}, decl has {repr sf.ty}"
    let some (fsz, fal) := sizedLayoutOf? T fty
      | throw s!"expected sized union field {repr fty}"
    maxSize := max maxSize fsz
    maxNatAlign := max maxNatAlign fal
    if !(fsz == 0 && fal == 1) then
      nonZsts := nonZsts ++ [(fsz, fal)]
  let sz := size.bytes.toNat
  let al := align.bytes.toNat
  if reprOpts.transparent then
    checkTransparentExclusive reprOpts
    match nonZsts with
    | [] =>
      if sz != 0 || al != 1 then throw "all-1-ZST transparent union must have size 0, align 1"
    | [(fsz, fal)] =>
      if sz != fsz || al != fal then throw "transparent union size/align mismatch"
    | _ => throw "transparent union has multiple non-1-ZST fields"
  else
    match reprOpts.reprAlgo with
    | .Simd => throw "repr(simd) union is not supported in MiniRust"
    | .Rust =>
      match reprOpts.alignModif with
      | none =>
        if al < maxNatAlign then throw s!"union align {al} < {maxNatAlign}"
      | some (.Align a) =>
        if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
        if al < max a maxNatAlign then throw s!"union align {al} < {max a maxNatAlign}"
      | some (.Pack p) =>
        if !isValidReprAlign p then throw s!"repr(packed({p})) must be a power of two in 1..=2^29"
        if al > p then throw s!"packed({p}) union align {al} > {p}"
        if al < min p maxNatAlign then throw s!"packed({p}) union align {al} < {min p maxNatAlign}"
      if sz < maxSize then throw s!"union size {sz} < {maxSize}"
    | .C =>
      let expAl ← match reprOpts.alignModif with
        | none => pure maxNatAlign
        | some (.Align a) =>
          if !isValidReprAlign a then throw s!"repr(C, align({a})) must be a power of two in 1..=2^29"
          pure (max a maxNatAlign)
        | some (.Pack p) =>
          if !isValidReprAlign p then throw s!"repr(C, packed({p})) must be a power of two in 1..=2^29"
          pure (min p maxNatAlign)
      let expSz := alignUp maxSize expAl
      if al != expAl || sz != expSz then
        throw s!"repr(C) union (sz={sz}, al={al}) != expected (sz={expSz}, al={expAl})"

def checkEnumRepr (T : Type) [Target T] (specVariants : List (Int × List ResolvedTy))
    (reprOpts : ReprOptions) (variants : SpecMap Int Variant) (discTy : IntType)
    (size : Size) (align : Align) (cEnumMinBytes : Nat := 4)
    (expectedDiscTy? : Option IntType := none) : Except String Unit := do
  if variants.entries.length != specVariants.length then
    throw s!"enum variant count mismatch: layout has {variants.entries.length}, decl has {specVariants.length}"
  let mut matchedVars : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × TupleHeadLayout) := []
  for (disc, vFields) in specVariants do
    let some var := variants.get disc
      | throw s!"enum layout missing variant discriminant {disc}"
    match var.ty with
    | .Tuple vSized vHead none =>
      checkTupleFieldsMatch vFields vSized none
      if vHead.«end» != size || vHead.align != align then
        throw s!"enum variant {disc} outer layout ({vHead.«end».bytes}, {vHead.align.bytes}) != enum ({size.bytes}, {align.bytes})"
      matchedVars := matchedVars ++ [(disc, vFields, var, vSized, vHead)]
    | other => throw s!"enum variant {disc} expected sized Tuple, got {repr other}"
  let sz := size.bytes.toNat
  let al := align.bytes.toNat
  if reprOpts.transparent then
    checkTransparentExclusive reprOpts
    match matchedVars with
    | [(_, _, _, vSized, vHead)] =>
      checkTupleTransparent T reprOpts vSized vHead none
    | _ => throw s!"repr(transparent) enum must have 1 variant, got {matchedVars.length}"
  else
    let minAlign ← match reprOpts.alignModif with
      | none => pure 1
      | some (.Align a) =>
        if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
        pure a
      | some (.Pack _) => throw "repr(packed) is invalid on enums"
    if al < minAlign then
      throw s!"enum align {al} < repr(align({minAlign}))"
    if let some expDisc := expectedDiscTy? then
      if discTy != expDisc then
        throw s!"enum discriminant type {repr discTy} != expected {repr expDisc}"
    if let some expDisc := reprOpts.explicitDiscrType then
      if discTy != expDisc then
        throw s!"enum discriminant type {repr discTy} != explicit {repr expDisc}"
    match reprOpts.reprAlgo with
    | .Simd => throw "repr(simd) is not supported on enums"
    | .Rust =>
      match reprOpts.explicitDiscrType with
      | none =>
        for (_, _, _, vSized, _) in matchedVars do
          checkTupleReasonablyAligned T vSized al
        match matchedVars with
        | [] =>
          if sz != 0 then
            throw s!"zero-variant repr(Rust) enum must have size 0, got {sz}"
        | [(_, _, _, vSized, _)] =>
          let allZst := vSized.all fun (_, fty) =>
            (sizedLayoutOf? T fty).map (·.1 == 0) |>.getD false
          if allZst && sz != 0 then
            throw s!"single-variant all-ZST repr(Rust) enum must have size 0, got {sz}"
        | _ => pure ()
      | some tagTy =>
        if matchedVars.isEmpty then
          throw "zero-variant enum cannot have a primitive representation"
        else
          let some tagAl := tagTy.align? T
            | throw s!"invalid explicit discriminant alignment for {repr tagTy}"
          let tagSz := tagTy.size.bytes.toNat
          let mut accAl := max minAlign tagAl.bytes.toNat
          let mut maxEnd := tagSz
          for (disc, vFields, var, vSized, _) in matchedVars do
            let vInhab := vFields.all (·.pointee.inhabited)
            let tagOk := var.tagger.entries == [(Size.ZERO, (tagTy, disc))] ||
              (!vInhab && var.tagger.entries.isEmpty)
            if !tagOk then
              throw s!"repr(prim) variant {disc} tagger mismatch"
            let mut fsas : List (Nat × Nat) := []
            for (_, fty) in vSized do
              let some sa := sizedLayoutOf? T fty
                | throw s!"expected sized variant field {repr fty}"
              fsas := fsas ++ [sa]
            let (expOffs, cursor, varAl) := reprCFields none tagSz tagAl.bytes.toNat fsas
            for ((off, _), expOff) in vSized.zip expOffs do
              if off.bytes.toNat != expOff then
                throw s!"repr(prim) variant {disc} field offset {off.bytes} != expected {expOff}"
            accAl := max accAl varAl
            maxEnd := max maxEnd cursor
          let expSz := alignUp maxEnd accAl
          if al != accAl || sz != expSz then
            throw s!"repr(prim) enum (sz={sz}, al={al}) != expected (sz={expSz}, al={accAl})"
    | .C =>
      if matchedVars.isEmpty then
        throw "zero-variant enum cannot have repr(C)"
      else
        let discs := matchedVars.map (·.1)
        let tagTy ← match reprOpts.explicitDiscrType with
          | some expTag => pure expTag
          | none =>
            let expC ← cEnumTagTy? cEnumMinBytes discs
            let tagSrc? := matchedVars.find? fun (_, vf, var, _, _) =>
              vf.all (·.pointee.inhabited) || !var.tagger.entries.isEmpty
            match tagSrc? with
            | some (_, _, firstVar, _, _) =>
              match firstVar.tagger.entries with
              | [(off, (actualTag, _))] =>
                if off != Size.ZERO || actualTag.size != expC.size || !discs.all actualTag.canRepresent then
                  throw s!"repr(C) tag type {repr actualTag} incompatible with expected C enum size {expC.size.bytes} for discriminants {discs}"
                pure actualTag
              | _ => throw "repr(C) variant missing single tagger entry at offset 0"
            | none =>
              -- All variants are uninhabited with empty taggers (e.g. `#[repr(C)] enum E { A(!) }`).
              pure expC
        let some tagAl := tagTy.align? T
          | throw s!"invalid repr(C) tag alignment for {repr tagTy}"
        let tagSz := tagTy.size.bytes.toNat
        let allFieldless := matchedVars.all fun (_, vf, _, _, _) => vf.isEmpty
        if allFieldless then
          for (disc, _, var, _, _) in matchedVars do
            if var.tagger.entries != [(Size.ZERO, (tagTy, disc))] then
              throw s!"fieldless repr(C) variant {disc} tagger mismatch"
          let expAl := max minAlign tagAl.bytes.toNat
          let expSz := alignUp tagSz expAl
          if al != expAl || sz != expSz then
            throw s!"fieldless repr(C) enum (sz={sz}, al={al}) != expected (sz={expSz}, al={expAl})"
        else
          let mut varLayouts : List (Int × List ResolvedTy × Variant × List (Offset × Ty) × List Nat × Nat) := []
          let mut payloadAlign := 1
          let mut maxPayloadSize := 0
          for (disc, vFields, var, vSized, _) in matchedVars do
            let mut fsas : List (Nat × Nat) := []
            for (_, fty) in vSized do
              let some sa := sizedLayoutOf? T fty
                | throw s!"expected sized variant field {repr fty}"
              fsas := fsas ++ [sa]
            let (relOffs, cursor, varAl) := reprCFields none 0 1 fsas
            let varSz := alignUp cursor varAl
            payloadAlign := max payloadAlign varAl
            maxPayloadSize := max maxPayloadSize varSz
            varLayouts := varLayouts ++ [(disc, vFields, var, vSized, relOffs, varAl)]
          let payloadOff := alignUp tagSz payloadAlign
          let expAl := max minAlign (max tagAl.bytes.toNat payloadAlign)
          let expSz := alignUp (payloadOff + maxPayloadSize) expAl
          for (disc, vFields, var, vSized, relOffs, _) in varLayouts do
            let vInhab := vFields.all (·.pointee.inhabited)
            let tagOk := var.tagger.entries == [(Size.ZERO, (tagTy, disc))] ||
              (!vInhab && var.tagger.entries.isEmpty)
            if !tagOk then
              throw s!"repr(C) variant {disc} tagger mismatch"
            for ((off, _), relOff) in vSized.zip relOffs do
              if off.bytes.toNat != payloadOff + relOff then
                throw s!"repr(C) variant {disc} field offset {off.bytes} != expected {payloadOff + relOff}"
          if al != expAl || sz != expSz then
            throw s!"repr(C) enum (sz={sz}, al={al}) != expected (sz={expSz}, al={expAl})"

/-- Verify `PointeeInfo` consistency (`layout`, `checkWf`, `inhabited`, `freeze`, `unsafe_cells`,
    and `PhantomPinned`). Note: unlike private `Freeze`, `Unpin` is a safe user-implementable auto
    trait (`impl Unpin for Wrapper {}`), so we require `!pi.unpin` on `PhantomPinned` itself rather
    than rejecting wrappers that manually implement `Unpin`. -/
def checkPointeeRepr (T : Type) [Target T] (prog : Program) (spec : AdtReprSpec)
    (ty : Ty) (pi : PointeeInfo) : Except String Unit := do
  let some lay := ty.layout? T
    | throw s!"cannot compute layout for {repr ty}"
  if pi.layout != lay then
    throw s!"PointeeInfo.layout mismatch: got {repr pi.layout}, expected {repr lay}"
  if !(pi.checkWf T prog).isOk then
    throw "PointeeInfo.checkWf failed"
  match spec with
  | .opaque isUnsafeCell isPhantomPinned =>
    if isUnsafeCell then
      if pi.freeze then throw "UnsafeCell must have freeze = false"
      if normalizeUnsafeCells pi.unsafe_cells != allNormCellsForLayout pi.layout then
        throw "UnsafeCell must cover entire layout"
    else if pi.freeze && !isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
      throw "opaque PointeeInfo cannot have freeze = true with non-empty unsafe_cells"
    if isPhantomPinned && pi.unpin then
      throw "PhantomPinned must have unpin = false"
  | .struct fields _ isUnsafeCell isPhantomPinned _ =>
    let (specSized, specUnsized) := splitStructFields fields
    let expInhabited := fields.all (·.pointee.inhabited)
    if pi.inhabited != expInhabited then
      throw s!"struct PointeeInfo.inhabited={pi.inhabited} != expected {expInhabited}"
    if isUnsafeCell then
      if pi.freeze then throw "UnsafeCell must have freeze = false"
      if normalizeUnsafeCells pi.unsafe_cells != allNormCellsForLayout pi.layout then
        throw "UnsafeCell must cover entire layout"
    else
      let expFreeze := fields.all (·.pointee.freeze)
      if pi.freeze != expFreeze then
        throw s!"struct PointeeInfo.freeze={pi.freeze} != expected {expFreeze}"
      match ty, pi.unsafe_cells, specUnsized with
      | .Tuple sizedFields _ none, .Sized cells, none =>
        let mut expected : List (Offset × Size) := []
        for ((off, _), sf) in sizedFields.zip specSized do
          if let .Sized fcells := sf.pointee.unsafe_cells then
            expected := expected ++ shiftCells off fcells
        if normalizeCells cells != normalizeCells expected then
          throw s!"struct unsafe_cells mismatch: got {repr (normalizeCells cells)}, expected {repr (normalizeCells expected)}"
      | .Tuple sizedFields _ (some _), .Tuple headCells tailCells, some u =>
        let mut expected : List (Offset × Size) := []
        for ((off, _), sf) in sizedFields.zip specSized do
          if let .Sized fcells := sf.pointee.unsafe_cells then
            expected := expected ++ shiftCells off fcells
        if normalizeCells headCells != normalizeCells expected then
          throw s!"DST struct head unsafe_cells mismatch: got {repr (normalizeCells headCells)}, expected {repr (normalizeCells expected)}"
        if normalizeUnsafeCells tailCells != normalizeUnsafeCells u.pointee.unsafe_cells then
          throw s!"DST struct tail unsafe_cells mismatch: got {repr (normalizeUnsafeCells tailCells)}, expected {repr (normalizeUnsafeCells u.pointee.unsafe_cells)}"
      | _, _, _ =>
        throw "struct unsafe_cells strategy mismatch with layout"
    if isPhantomPinned && pi.unpin then
      throw "PhantomPinned struct must have unpin = false"
  | .union fields _ isPhantomPinned =>
    -- Unions are always inhabited in Rust (`rustc`, `minimize`, and TCB `Ty.isInhabited`).
    if !pi.inhabited then
      throw s!"union PointeeInfo.inhabited={pi.inhabited} != expected true"
    let expFreeze := fields.all (·.pointee.freeze)
    if pi.freeze != expFreeze then
      throw s!"union PointeeInfo.freeze={pi.freeze} != expected {expFreeze}"
    match pi.unsafe_cells with
    | .Sized cells =>
      let mut expected : List (Offset × Size) := []
      for sf in fields do
        if let .Sized fcells := sf.pointee.unsafe_cells then
          expected := expected ++ fcells
      if normalizeCells cells != normalizeCells expected then
        throw s!"union unsafe_cells mismatch: got {repr (normalizeCells cells)}, expected {repr (normalizeCells expected)}"
    | _ => throw "union unsafe_cells must be Sized"
    if isPhantomPinned && pi.unpin then
      throw "PhantomPinned union must have unpin = false"
  | .enum variants _ isPhantomPinned _ =>
    let expInhabited := variants.any fun (_, fs) => fs.all (·.pointee.inhabited)
    if pi.inhabited != expInhabited then
      throw s!"enum PointeeInfo.inhabited={pi.inhabited} != expected {expInhabited}"
    let expFreeze := variants.all fun (_, fs) => fs.all (·.pointee.freeze)
    if pi.freeze != expFreeze then
      throw s!"enum PointeeInfo.freeze={pi.freeze} != expected {expFreeze}"
    match ty, pi.unsafe_cells with
    | .Enum vmap _ _ _ _, .Sized cells =>
      let mut expected : List (Offset × Size) := []
      for (disc, vFields) in variants do
        if let some var := vmap.get disc then
          if let .Tuple vSized _ none := var.ty then
            for ((off, _), sf) in vSized.zip vFields do
              if let .Sized fcells := sf.pointee.unsafe_cells then
                expected := expected ++ shiftCells off fcells
      if normalizeCells cells != normalizeCells expected then
        throw s!"enum unsafe_cells mismatch: got {repr (normalizeCells cells)}, expected {repr (normalizeCells expected)}"
    | _, _ => throw "enum unsafe_cells must be Sized"
    if isPhantomPinned && pi.unpin then
      throw "PhantomPinned enum must have unpin = false"

def checkAdtKindHasRepr (T : Type) [Target T] (spec : AdtReprSpec) (ty : Ty)
    (cEnumMinBytes : Nat := 4) : Except String Unit := do
  match spec, ty with
  | .opaque _ _, _ => pure ()
  | .struct fields repr _ _ isUnit, .Tuple sizedFields head unsizedField =>
    checkTupleFieldsMatch fields sizedFields unsizedField
    checkTupleRepr T repr sizedFields head unsizedField isUnit
  | .struct _ _ _ _ _, other =>
    throw s!"struct expected Tuple layout, got {repr other}"
  | .union fields repr _, .Union uFields _ size align =>
    checkUnionRepr T fields repr uFields size align
  | .union _ _ _, other =>
    throw s!"union expected Union layout, got {repr other}"
  | .enum variants repr _ expDisc?, .Enum vmap discTy _ size align =>
    checkEnumRepr T variants repr vmap discTy size align cEnumMinBytes expDisc?
  | .enum _ _ _ _, other =>
    throw s!"enum expected Enum layout, got {repr other}"

/-- Computable representation checker for a single ADT instantiation. -/
def checkAdtHasRepr (T : Type) [Target T] (prog : Program) (spec : AdtReprSpec)
    (r : ResolvedTy) (cEnumMinBytes : Nat := 4) : Except String Unit := do
  match r.ty.checkWf T prog with
  | .error msg => throw s!"Ty.checkWf failed: {msg}"
  | .ok () => pure ()
  checkAdtKindHasRepr T spec r.ty cEnumMinBytes
  checkPointeeRepr T prog spec r.ty r.pointee

/-! ## Relational `AdtHasRepr` and Full Recursive `MType.HasRepr` -/

/-- Relational specification that `r = (ty, pointee)` is a valid MiniRust representation of
    the un-laid-out ADT `spec` under `[Target T]` and program `prog`. -/
structure AdtHasRepr (T : Type) [Target T] (prog : Program)
    (spec : AdtReprSpec) (r : ResolvedTy) (cEnumMinBytes : Nat := 4) : Prop where
  ty_wf : r.ty.Wf T prog
  kind_ok : checkAdtKindHasRepr T spec r.ty cEnumMinBytes = .ok ()
  pointee_ok : checkPointeeRepr T prog spec r.ty r.pointee = .ok ()

theorem checkAdtHasRepr_sound (T : Type) [Target T] (prog : Program)
    (spec : AdtReprSpec) (r : ResolvedTy) (cEnumMinBytes : Nat := 4)
    (h : checkAdtHasRepr T prog spec r cEnumMinBytes = .ok ()) :
    AdtHasRepr T prog spec r cEnumMinBytes := by
  unfold checkAdtHasRepr at h
  cases hwf : r.ty.checkWf T prog with
  | error e =>
    simp [hwf, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  | ok u =>
    simp [hwf, bind, Except.bind] at h
    cases hk : checkAdtKindHasRepr T spec r.ty cEnumMinBytes with
    | error e =>
      simp [hk] at h
    | ok u2 =>
      simp [hk] at h
      exact {
        ty_wf := by simp [Ty.Wf, hwf, Except.isOk, Except.toBool]
        kind_ok := hk
        pointee_ok := h
      }

mutual
/-- Full recursive relational representation judgment over all `MType` constructors. -/
inductive MType.HasRepr (T : Type) [Target T] (prog : Program) (cEnumMinBytes : Nat := 4) :
    MType → ResolvedTy → Prop where
  | int (it : IntType) (r : ResolvedTy) :
      r.ty = .Int it → r.ty.Wf T prog →
      r.ty.layout? T = some r.pointee.layout →
      r.pointee.inhabited = true → r.pointee.unsafe_cells = .Sized [] →
      r.pointee.freeze = true → r.pointee.unpin = true →
      MType.HasRepr T prog cEnumMinBytes (.int it) r
  | bool (r : ResolvedTy) :
      r.ty = .Bool → r.ty.Wf T prog →
      r.ty.layout? T = some r.pointee.layout →
      r.pointee.inhabited = true → r.pointee.unsafe_cells = .Sized [] →
      r.pointee.freeze = true → r.pointee.unpin = true →
      MType.HasRepr T prog cEnumMinBytes .bool r
  | ptr (pt : PtrType) (r : ResolvedTy) :
      r.ty = .Ptr pt → r.ty.Wf T prog →
      r.ty.layout? T = some r.pointee.layout →
      r.pointee.inhabited = true → r.pointee.unsafe_cells = .Sized [] →
      r.pointee.freeze = true → r.pointee.unpin = true →
      MType.HasRepr T prog cEnumMinBytes (.ptr pt) r
  | patternedPrim (base : MType) (pat : PrimPattern) (rb r : ResolvedTy) :
      MType.HasRepr T prog cEnumMinBytes base rb →
      r.ty = .PatternedPrim rb.ty pat → r.ty.Wf T prog →
      r.pointee = rb.pointee →
      MType.HasRepr T prog cEnumMinBytes (.patternedPrim base pat) r
  | array (elem : MType) (count : Int) (re r : ResolvedTy) :
      MType.HasRepr T prog cEnumMinBytes elem re →
      r.ty = .Array re.ty count → r.ty.Wf T prog →
      r.ty.layout? T = some r.pointee.layout →
      r.pointee.inhabited = (re.pointee.inhabited || count == 0) →
      (∀ esz eal ecells, re.pointee.layout = .Sized esz eal →
        re.pointee.unsafe_cells = .Sized ecells →
        ∃ rcells, r.pointee.unsafe_cells = .Sized rcells ∧
          normalizeCells rcells = normalizeCells (repeatCells esz.bytes.toNat count.toNat ecells)) →
      r.pointee.freeze = re.pointee.freeze → r.pointee.unpin = re.pointee.unpin →
      MType.HasRepr T prog cEnumMinBytes (.array elem count) r
  | slice (elem : MType) (re r : ResolvedTy) :
      MType.HasRepr T prog cEnumMinBytes elem re →
      r.ty = .Slice re.ty → r.ty.Wf T prog →
      r.ty.layout? T = some r.pointee.layout →
      r.pointee.inhabited = true →
      (∀ ecells, re.pointee.unsafe_cells = .Sized ecells →
        ∃ rcells, r.pointee.unsafe_cells = .Slice rcells ∧
          normalizeCells rcells = normalizeCells ecells) →
      r.pointee.freeze = re.pointee.freeze → r.pointee.unpin = re.pointee.unpin →
      MType.HasRepr T prog cEnumMinBytes (.slice elem) r
  | traitObject (name : TraitName) (r : ResolvedTy) :
      r.ty = .TraitObject name → r.ty.Wf T prog →
      r.pointee = {
        layout := .TraitObject name
        inhabited := true
        unsafe_cells := .TraitObject
        freeze := false
        unpin := false
      } →
      MType.HasRepr T prog cEnumMinBytes (.traitObject name) r
  | struct (fields : List MType) (rFields : List ResolvedTy) (reprOpts : ReprOptions)
      (isUnsafeCell isPhantomPinned isUnit : Bool) (r : ResolvedTy) :
      MType.HasReprList T prog cEnumMinBytes fields rFields →
      AdtHasRepr T prog (.struct rFields reprOpts isUnsafeCell isPhantomPinned isUnit) r cEnumMinBytes →
      MType.HasRepr T prog cEnumMinBytes (.struct fields reprOpts isUnsafeCell isPhantomPinned isUnit) r
  | union (fields : List MType) (rFields : List ResolvedTy) (reprOpts : ReprOptions)
      (isPhantomPinned : Bool) (r : ResolvedTy) :
      MType.HasReprList T prog cEnumMinBytes fields rFields →
      AdtHasRepr T prog (.union rFields reprOpts isPhantomPinned) r cEnumMinBytes →
      MType.HasRepr T prog cEnumMinBytes (.union fields reprOpts isPhantomPinned) r
  | enum (variants : List (Int × List MType)) (rVariants : List (Int × List ResolvedTy))
      (reprOpts : ReprOptions) (isPhantomPinned : Bool) (r : ResolvedTy) :
      MType.HasReprVariants T prog cEnumMinBytes variants rVariants →
      AdtHasRepr T prog (.enum rVariants reprOpts isPhantomPinned) r cEnumMinBytes →
      MType.HasRepr T prog cEnumMinBytes (.enum variants reprOpts isPhantomPinned) r

inductive MType.HasReprList (T : Type) [Target T] (prog : Program) (cEnumMinBytes : Nat := 4) :
    List MType → List ResolvedTy → Prop where
  | nil : MType.HasReprList T prog cEnumMinBytes [] []
  | cons (m : MType) (r : ResolvedTy) (ms : List MType) (rs : List ResolvedTy) :
      MType.HasRepr T prog cEnumMinBytes m r →
      MType.HasReprList T prog cEnumMinBytes ms rs →
      MType.HasReprList T prog cEnumMinBytes (m :: ms) (r :: rs)

inductive MType.HasReprVariants (T : Type) [Target T] (prog : Program) (cEnumMinBytes : Nat := 4) :
    List (Int × List MType) → List (Int × List ResolvedTy) → Prop where
  | nil : MType.HasReprVariants T prog cEnumMinBytes [] []
  | cons (disc : Int) (ms : List MType) (rs : List ResolvedTy)
      (vs : List (Int × List MType)) (rvs : List (Int × List ResolvedTy)) :
      MType.HasReprList T prog cEnumMinBytes ms rs →
      MType.HasReprVariants T prog cEnumMinBytes vs rvs →
      MType.HasReprVariants T prog cEnumMinBytes ((disc, ms) :: vs) ((disc, rs) :: rvs)
end

/-! ## Checking Every `OracleEntry` in a `PolyBundle` -/

private def fallbackPointeeInfo? (T : Type) [Target T] (bundle : PolyBundle) (ty : Ty) :
    Except String PointeeInfo := do
  let matches_ := bundle.oracle.entries.filterMap fun e =>
    if e.monoTy == ty then e.pointeeInfo else none
  match matches_ with
  | pi :: rest =>
    if rest.all (· == pi) then return pi
    else throw s!"ambiguous fallback PointeeInfo for structural Ty {repr ty}"
  | [] =>
    let some lay := ty.layout? T | throw s!"cannot compute fallback layout for {repr ty}"
    match ty with
    | .TraitObject tn =>
      return { layout := .TraitObject tn, inhabited := true, unsafe_cells := .TraitObject, freeze := false, unpin := false }
    | .Slice _ =>
      return { layout := lay, inhabited := true, unsafe_cells := .Slice [], freeze := true, unpin := true }
    | _ =>
      return { layout := lay, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }

def buildEntryEnv? (T : Type) [Target T] (bundle : PolyBundle) (entry : OracleEntry) :
    Except String MonoEnv := do
  let rTypeArgs : List ResolvedTy ←
    if entry.typeArgPointees.length == entry.typeArgs.length then
      pure (((entry.typeArgs.zip entry.typeArgPointees).zipIdx).map fun ((t, p), idx) =>
        { ty := t, pointee := p, isPointeeOnly := entry.typeArgPointeeOnly.getD idx false })
    else
      (entry.typeArgs.zipIdx).mapM fun (t, idx) => do
        let p ← fallbackPointeeInfo? T bundle t
        pure { ty := t, pointee := p, isPointeeOnly := entry.typeArgPointeeOnly.getD idx false }
  let baseEnv : MonoEnv := { tyArgs := rTypeArgs, constArgs := entry.constArgs, traitArgs := [] }
  let rTraitArgs ←
    if !entry.resolvedTraitArgs.isEmpty then
      if !entry.traitRefs.isEmpty then
        let fromRefs ← entry.traitRefs.mapM (resolveTraitRef? T bundle baseEnv)
        if fromRefs != entry.resolvedTraitArgs then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) traitRefs disagree with resolvedTraitArgs"
      pure entry.resolvedTraitArgs
    else
      entry.traitRefs.mapM (resolveTraitRef? T bundle baseEnv)
  return { baseEnv with traitArgs := rTraitArgs }

def buildEntrySpec? (T : Type) [Target T] (bundle : PolyBundle) (entry : OracleEntry) :
    Except String (AdtReprSpec × ResolvedTy) := do
  let some adt := bundle.adts.find? (·.id == entry.declId)
    | throw s!"oracle entry references missing PolyAdtDecl #{entry.declId} ({entry.name})"
  let some pi := entry.pointeeInfo
    | throw s!"oracle entry for {entry.name} (#{entry.declId}) missing pointee_info"
  let r : ResolvedTy := { ty := entry.monoTy, pointee := pi }
  let isPhantomPinned := adt.isPhantomPinned || adt.name == "core::marker::PhantomPinned"
  let isUnit := adt.name == "Tuple0" || adt.name == "()"
  if adt.isBox then
    match r.ty with
    | .Ptr (.Box _) => return (.opaque false false, r)
    | other => throw s!"Box oracle entry must have Ptr.Box layout, got {repr other}"
  if entry.pointeeOnly then
    -- Frontier `&`/`Box` pointee (e.g. finite polymorphic recursion): verify `PointeeInfo`
    -- well-formedness and marker flags (`freeze`, `UnsafeCell`, `PhantomPinned`) without
    -- demanding full `Ty` entries for deeper `&`-pointees past the recursion cutoff.
    let env ← buildEntryEnv? T bundle entry
    let fieldFreezeStatus (fid : PolyTyId) : Bool × Bool :=
      if h : fid < bundle.polyTypes.size then
        match bundle.polyTypes[fid] with
        | .Ref _ _ | .Box _ _ | .RawPtr _ | .FnDef | .FnPtr | .Int _ | .Bool | .Char | .RawByte | .Never =>
          (false, true)
        | .Adt declId _ _ _ =>
          match resolvePoly? T bundle env fid true with
          | .ok rf =>
            if !rf.pointee.freeze then
              (true, false)
            else
              let isNonUnsafeOpaque :=
                match bundle.adts.find? (·.id == declId) with
                | some fAdt => !fAdt.isUnsafeCell && fAdt.kind == .Opaque
                | none => false
              let inexactMarker :=
                bundle.oracle.entries.any fun e =>
                  e.declId == declId && e.monoTy == rf.ty &&
                  e.pointeeInfo == some rf.pointee && !e.markerTraitsExact
              if isNonUnsafeOpaque || rf.isPointeeOnly || inexactMarker then
                (false, false)
              else
                (false, true)
          | .error _ => (false, false)
        | _ =>
          match resolvePoly? T bundle env fid true with
          | .ok rf => if !rf.pointee.freeze then (true, false) else (false, !rf.isPointeeOnly)
          | .error _ => (false, false)
      else (false, false)
    if !adt.isUnsafeCell then
      let fieldIdsOpt : Option (List PolyTyId) := match adt.kind with
        | .Struct fs | .Union fs => some fs
        | .Enum vs => some (vs.flatMap fun (_, _, fs) => fs)
        | .Opaque | .Alias _ => none
      if let some fieldIds := fieldIdsOpt then
        let statuses := fieldIds.map fieldFreezeStatus
        let mustBeNonFreeze := statuses.any Prod.fst
        let allExactFreeze := statuses.all Prod.snd
        if mustBeNonFreeze && pi.freeze then
          throw "frontier PointeeInfo.freeze=true but field is !Freeze"
        if allExactFreeze && !pi.freeze then
          throw "frontier PointeeInfo.freeze=false != expected true"
    return (.opaque adt.isUnsafeCell isPhantomPinned, r)
  let env ← buildEntryEnv? T bundle entry
  let spec ← match adt.kind with
    | .Struct fields =>
      let rFields ← fields.mapM (resolvePoly? T bundle env)
      pure (.struct rFields adt.repr adt.isUnsafeCell isPhantomPinned isUnit)
    | .Union fields =>
      let rFields ← fields.mapM (resolvePoly? T bundle env)
      pure (.union rFields adt.repr isPhantomPinned)
    | .Enum variants =>
      let rVars ← variants.mapM fun (_, disc, fs) => do
        let rFs ← fs.mapM (resolvePoly? T bundle env)
        pure (disc, rFs)
      pure (.enum rVars adt.repr isPhantomPinned adt.enumDiscrTy)
    | .Opaque =>
      pure (.opaque adt.isUnsafeCell isPhantomPinned)
    | .Alias _ =>
      pure (.opaque adt.isUnsafeCell isPhantomPinned)
  return (spec, r)

def checkOracleEntryHasRepr (T : Type) [Target T] (prog : Program)
    (bundle : PolyBundle) (entry : OracleEntry) : Except String Unit := do
  let (spec, r) ← buildEntrySpec? T bundle entry
  match checkAdtHasRepr T prog spec r bundle.cEnumMinBytes with
  | .ok () => pure ()
  | .error msg => throw s!"oracle entry `{entry.name}` (#{entry.declId}): {msg}"

def checkBundleOracleAux (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) :
    List OracleEntry → Except String Unit
  | [] => .ok ()
  | e :: rest => do
    checkOracleEntryHasRepr T prog bundle e
    checkBundleOracleAux T prog bundle rest

def checkNoConflictingOracleEntries : List OracleEntry → Except String Unit
  | [] => .ok ()
  | e :: rest => do
    for other in rest do
      if e.matchesKey other.declId other.typeArgs other.constArgs other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly then
        if e.monoTy != other.monoTy || e.pointeeInfo != other.pointeeInfo || e.pointeeOnly != other.pointeeOnly then
          throw s!"conflicting duplicate oracle entries for `{e.name}` (#{e.declId})"
    checkNoConflictingOracleEntries rest

def checkBundleOracle (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) :
    Except String Unit := do
  checkNoConflictingOracleEntries bundle.oracle.entries
  checkBundleOracleAux T prog bundle bundle.oracle.entries

/-- Every entry in `bundle.oracle` resolves to a valid `AdtHasRepr` witness under `prog`. -/
def OracleValid (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) : Prop :=
  ∀ entry ∈ bundle.oracle.entries,
    ∃ spec r, buildEntrySpec? T bundle entry = .ok (spec, r) ∧
      AdtHasRepr T prog spec r bundle.cEnumMinBytes

private theorem checkBundleOracleAux_sound (T : Type) [Target T] (prog : Program)
    (bundle : PolyBundle) (es : List OracleEntry)
    (h : checkBundleOracleAux T prog bundle es = .ok ()) :
    ∀ entry ∈ es,
      ∃ spec r, buildEntrySpec? T bundle entry = .ok (spec, r) ∧
        AdtHasRepr T prog spec r bundle.cEnumMinBytes := by
  induction es with
  | nil =>
    intro entry hmem
    cases hmem
  | cons e rest ih =>
    intro entry hmem
    simp only [checkBundleOracleAux, bind, Except.bind] at h
    cases he : checkOracleEntryHasRepr T prog bundle e with
    | error err => simp [he] at h
    | ok _ =>
      simp [he] at h
      cases hmem with
      | head =>
        unfold checkOracleEntryHasRepr at he
        cases hb : buildEntrySpec? T bundle e with
        | error err => simp [hb, bind, Except.bind] at he
        | ok sr =>
          rcases sr with ⟨spec, r⟩
          simp only [hb, bind, Except.bind] at he
          cases hc : checkAdtHasRepr T prog spec r bundle.cEnumMinBytes with
          | error err =>
            simp [hc, throw, throwThe, MonadExceptOf.throw] at he
          | ok _ =>
            exact ⟨spec, r, rfl, checkAdtHasRepr_sound T prog spec r bundle.cEnumMinBytes hc⟩
      | tail _ htail =>
        exact ih h entry htail

theorem checkBundleOracle_sound (T : Type) [Target T] (prog : Program)
    (bundle : PolyBundle) (h : checkBundleOracle T prog bundle = .ok ()) :
    OracleValid T prog bundle := by
  unfold checkBundleOracle at h
  cases hc : checkNoConflictingOracleEntries bundle.oracle.entries with
  | error e => simp [hc, bind, Except.bind] at h
  | ok _ =>
    simp [hc, bind, Except.bind] at h
    exact checkBundleOracleAux_sound T prog bundle bundle.oracle.entries h

/-- Non-vacuity helper: sequential `#[repr(C)]` layout satisfies `checkTupleReprC`
    (and `checkTupleReasonablyAligned` when unpacked) on any sized field list. -/
theorem reprCFields_length (packed : Option Nat) (initOff minAlign : Nat)
    (fs : List (Nat × Nat)) :
    (reprCFields packed initOff minAlign fs).1.length = fs.length := by
  unfold reprCFields
  suffices ∀ (cursor accAlign : Nat) (offsRev : List Nat) (xs : List (Nat × Nat)),
      (reprCFields.go packed cursor accAlign offsRev xs).1.length = offsRev.length + xs.length by
    simpa using this initOff minAlign [] fs
  intro cursor accAlign offsRev xs
  induction xs generalizing cursor accAlign offsRev with
  | nil => simp [reprCFields.go]
  | cons hd tl ih =>
    rcases hd with ⟨sz, al⟩
    simp only [reprCFields.go]
    rw [ih]
    simp; omega

end MiniRust.Poly
