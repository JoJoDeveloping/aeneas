import PolyMiniRust.Monomorphize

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

/-- Smallest power of two `>= n`, clamped to `maxReprAlign` (for `#[repr(simd)]` alignment). -/
def nextPow2Nat (n : Nat) : Nat :=
  let r := (List.range 30).foldl (fun acc i =>
    let p := 1 <<< i
    if acc == 0 && p ≥ n then p else acc) 0
  if r == 0 then maxReprAlign else r

/-- Largest power of two dividing `n` (clamped to `maxReprAlign`, `1` for `n == 0`),
    for `#[repr(simd, packed)]` alignment (`R27-M1`). -/
def maxPow2Dividing (n : Nat) : Nat :=
  if n == 0 then 1
  else (List.range 30).foldl (fun acc i =>
    let p := 1 <<< i
    if n % p == 0 then p else acc) 1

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
  | traitObject (name : TraitName) (isFreeze : Bool := false) (isUnpin : Bool := false)
  | struct (fields : List MType) (repr : ReprOptions)
      (isUnsafeCell : Bool := false) (isPhantomPinned : Bool := false) (isUnit : Bool := false)
  | union (fields : List MType) (repr : ReprOptions) (isPhantomPinned : Bool := false)
  | enum (variants : List (Int × List MType)) (repr : ReprOptions)
      (isPhantomPinned : Bool := false) (expectedDiscTy? : Option IntType := none)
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
def staticTailAlign? : LayoutStrategy → Option Nat
  | .Sized _ al => some al.bytes.toNat
  | .Slice _ al => some al.bytes.toNat
  | .Tuple head tail =>
    (staticTailAlign? tail).map fun ta =>
      let capped := match head.packed_align with
        | some p => min ta p.bytes.toNat
        | none => ta
      max head.align.bytes.toNat capped
  | .TraitObject _ => some 1

/-- In MiniRust, a DST head's `end` MUST already include the padding up to a statically aligned
    tail (such as `[T]` or a nested DST ending in `[T]`), matching `rustc` and avoiding shifted
    `UnsafeCellStrategy.freezeMask` ranges (`R22-H4`). For `dyn Trait` tails (`staticTailAlign? = 1`),
    `alignUp cursor 1 = cursor`. -/
private def dstHeadEndMatches (T : Type) [Target T] (packed : Option Nat)
    (cursor actualEnd : Nat) (uty : Ty) : Bool :=
  match (uty.layout? T).bind staticTailAlign? with
  | some tal => actualEnd == alignUp cursor (effAlign packed tal)
  | none => actualEnd == cursor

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
        if let some uty := unsizedField then
          if head.packed_align.isSome then
            throw "unpacked repr(Rust) DST cannot have packed_align"
          if let some tal := (uty.layout? T).bind staticTailAlign? then
            if tal > 1 && head.«end».bytes.toNat % tal != 0 then
              throw s!"repr(Rust) DST head_end {head.«end».bytes} is not aligned to static tail alignment {tal}"
      | some (.Align a) =>
        if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
        checkTupleReasonablyAligned T sizedFields head.align.bytes.toNat
        if head.align.bytes.toNat < a then
          throw s!"repr(align({a})) tuple align {head.align.bytes} < {a}"
        if let some uty := unsizedField then
          if head.packed_align.isSome then
            throw "repr(align) DST cannot have packed_align"
          if let some tal := (uty.layout? T).bind staticTailAlign? then
            if tal > 1 && head.«end».bytes.toNat % tal != 0 then
              throw s!"repr(align) DST head_end {head.«end».bytes} is not aligned to static tail alignment {tal}"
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
      let rawSize := sizedFields.foldl (fun acc (_, fty) =>
        acc + ((sizedLayoutOf? T fty).map (·.1) |>.getD 0)) 0
      let minSimdAlign := match repr.alignModif with
        | some (.Pack _) => maxPow2Dividing rawSize
        | _ => nextPow2Nat rawSize
      if head.align.bytes.toNat < minSimdAlign then
        throw s!"repr(simd) align {head.align.bytes} < required {minSimdAlign}"
    | .C => checkTupleReprC T repr.alignModif 0 sizedFields head unsizedField

def normalizeOffsetSizeCells (cells : List (Offset × Size)) : List (Offset × Size) :=
  (normalizeCells cells).map fun (o, s) => (⟨o⟩, ⟨s⟩)

mutual
  def discDataChunks : Discriminator → List (Offset × Size)
    | .Invalid | .Known _ => []
    | .Branch off ity fb ⟨entries⟩ =>
      let here := if ity.size.raw > 0 then [(off, ity.size)] else []
      here ++ discDataChunks fb ++ discChildrenDataChunks entries
  termination_by d => sizeOf d
  decreasing_by
    · simp_wf; omega
    · simp_wf; omega

  def discChildrenDataChunks : List ((Int × Int) × Discriminator) → List (Offset × Size)
    | [] => []
    | (_, child) :: rest => discDataChunks child ++ discChildrenDataChunks rest
  termination_by cs => sizeOf cs
  decreasing_by
    · simp_wf; omega
    · simp_wf; omega
end

def variantTaggerChunks (v : Variant) : List (Offset × Size) :=
  v.tagger.entries.filterMap fun (off, (ity, _)) =>
    if ity.size.raw > 0 then some (off, ity.size) else none

mutual
  /-- Exact normalized non-padding data byte ranges of a sized `MiniRust.Ty`, matching Charon
      `translate_types.rs:mark_data_bytes` and Miri (`minimize/src/chunks.rs`) (`R26B-H3`). -/
  def tyDataChunks (T : Type) [Target T] : Ty → List (Offset × Size)
    | .Int it =>
      if it.size.raw > 0 then [(Size.ZERO, it.size)] else []
    | .Bool =>
      [(Size.ZERO, Size.fromBytesConst 1)]
    | .Ptr pt =>
      match (Ty.Ptr pt).layout? T with
      | some (.Sized sz _) => if sz.raw > 0 then [(Size.ZERO, sz)] else []
      | _ => []
    | .PatternedPrim base _ =>
      tyDataChunks T base
    | .Tuple fields _ none =>
      normalizeOffsetSizeCells (tyFieldsDataChunks T fields)
    | .Tuple _ _ (some _) => []
    | .Array elem count =>
      if count ≤ 0 then []
      else
        let ec := tyDataChunks T elem
        let esz := (sizedLayoutOf? T elem).map Prod.fst |>.getD 0
        if esz == 0 || ec.isEmpty then []
        else if ec == [(Size.ZERO, ⟨esz⟩)] then [(Size.ZERO, ⟨esz * count.toNat⟩)]
        else normalizeOffsetSizeCells (repeatCells esz count.toNat ec)
    | .Slice _ => []
    | .Union _ chunks _ _ =>
      normalizeOffsetSizeCells chunks
    | .Enum ⟨vEntries⟩ _ disc _ _ =>
      match disc with
      | .Invalid => normalizeOffsetSizeCells (tyVariantsDataChunks T vEntries)
      | .Known d => tyEnumSingleVariantDataChunks T d vEntries
      | .Branch .. =>
        normalizeOffsetSizeCells (discDataChunks disc ++ tyVariantsDataChunks T vEntries)
    | .TraitObject _ => []
  termination_by ty => sizeOf ty
  decreasing_by
    all_goals simp_wf
    all_goals (try simp [SpecMap.mk.sizeOf_spec])
    all_goals omega

  def tyFieldsDataChunks (T : Type) [Target T] : List (Offset × Ty) → List (Offset × Size)
    | [] => []
    | (off, fty) :: rest => shiftCells off (tyDataChunks T fty) ++ tyFieldsDataChunks T rest
  termination_by fs => sizeOf fs
  decreasing_by
    all_goals simp_wf; omega

  def tyEnumSingleVariantDataChunks (T : Type) [Target T] (targetDisc : Int) :
      List (Int × Variant) → List (Offset × Size)
    | [] => []
    | (d, v@⟨vty, _⟩) :: rest =>
      if d == targetDisc then
        normalizeOffsetSizeCells (tyDataChunks T vty ++ variantTaggerChunks v)
      else
        tyEnumSingleVariantDataChunks T targetDisc rest
  termination_by vs => sizeOf vs
  decreasing_by
    all_goals simp_wf; omega

  def tyVariantsDataChunks (T : Type) [Target T] : List (Int × Variant) → List (Offset × Size)
    | [] => []
    | (_, v@⟨vty, _⟩) :: rest =>
      tyDataChunks T vty ++ variantTaggerChunks v ++ tyVariantsDataChunks T rest
  termination_by vs => sizeOf vs
  decreasing_by
    all_goals simp_wf; omega
end

def checkUnionRepr (T : Type) [Target T] (specFields : List ResolvedTy)
    (reprOpts : ReprOptions) (fields : List (Offset × Ty)) (chunks : List (Offset × Size))
    (size : Size) (align : Align) :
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
  let expectedChunks := normalizeCells (fields.foldl (fun acc (off, fty) =>
    acc ++ shiftCells off (tyDataChunks T fty)) [])
  if normalizeCells chunks != expectedChunks then
    throw s!"union chunks mismatch: got {repr (normalizeCells chunks)}, expected {repr expectedChunks}"

/-- Check whether a sized `Ty` has a single guaranteed zero/null niche at a fixed byte offset,
    covering Rust's Null Pointer Optimization (NPO) base types (`&T`, `&mut T`, `Box<T>`, `fn`,
    `NonNull<T>`, `NonZero<Int>`) and single-non-1-ZST-field transparent/tight wrappers thereof.
    Returns `some (nicheOff, nicheIntTy, tySz, tyAl)` (`R11-H2`). -/
def zeroNicheOf? (T : Type) [Target T] (ty : Ty) (fuel : Nat := 16) :
    Option (Nat × IntType × Nat × Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let ptrIntTy : IntType := { signed := .Unsigned, size := Target.PTR_SIZE T }
    let ptrAl := (Target.PTR_ALIGN T).bytes.toNat
    let ptrSz := (Target.PTR_SIZE T).bytes.toNat
    match ty with
    | .Ptr (.Ref _ pi) | .Ptr (.Box pi) =>
      let sz := if pi.layout.metaKind == .None then ptrSz else 2 * ptrSz
      some (0, ptrIntTy, sz, ptrAl)
    | .Ptr .FnPtr =>
      some (0, ptrIntTy, ptrSz, ptrAl)
    | .PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull =>
      let sz := if mk == .None then ptrSz else 2 * ptrSz
      some (0, ptrIntTy, sz, ptrAl)
    | .PatternedPrim (.Int it) (.PatternedInt niches) =>
      if niches == [(0, 1)] then
        match it.align? T with
        | some al => some (0, it, it.size.bytes.toNat, al.bytes.toNat)
        | none => none
      else none
    | .Tuple fields head none =>
      if head.packed_align.isSome then none
      else
        let nonZsts := fields.filter fun (_, fty) =>
          match sizedLayoutOf? T fty with
          | some (0, 1) => false
          | _ => true
        match nonZsts with
        | [(off, innerTy)] =>
          match zeroNicheOf? T innerTy fuel' with
          | some (innerOff, it, isz, ial) =>
            if head.«end».bytes.toNat == isz && head.align.bytes.toNat == ial then
              some (off.bytes.toNat + innerOff, it, isz, ial)
            else none
          | none => none
        | _ => none
    | .Enum ⟨[(_, var)]⟩ _ _ esz eal =>
      if var.tagger.entries.isEmpty then
        match zeroNicheOf? T var.ty fuel' with
        | some (innerOff, it, isz, ial) =>
          if esz.bytes.toNat == isz && eal.bytes.toNat == ial then
            some (innerOff, it, isz, ial)
          else none
        | none => none
      else none
    | _ => none

/-- Identify whether a 2-variant enum qualifies for Rust's guaranteed Null Pointer Optimization:
    one inhabited all-1-ZST variant and one inhabited variant with a single non-1-ZST field
    carrying a zero niche (plus optional 1-ZST fields). Returns
    `(unitDisc, unitFields, payloadDisc, payloadFields, nicheOff, nicheIntTy, payloadSz, payloadAl)`. -/
def findNpoEnumPair? (T : Type) [Target T] (variants : List (Int × List ResolvedTy)) :
    Option (Int × List ResolvedTy × Int × List ResolvedTy × Nat × IntType × Nat × Nat) :=
  let is1Zst (sf : ResolvedTy) : Bool :=
    sizedLayoutOf? T sf.ty == some (0, 1)
  let checkPair (uDisc : Int) (uFs : List ResolvedTy) (pDisc : Int) (pFs : List ResolvedTy) :=
    if uFs.all (fun sf => tyLayoutInhabited sf.ty && is1Zst sf) && pFs.all (fun sf => tyLayoutInhabited sf.ty) then
      let nonZsts := pFs.filter fun sf => !is1Zst sf
      match nonZsts with
      | [fMain] =>
        match zeroNicheOf? T fMain.ty, fMain.pointee.unsafe_cells with
        | some (nOff, nIntTy, pSz, pAl), .Sized cells =>
          let nSz := nIntTy.size.bytes.toNat
          let overlapsCell := cells.any fun (cOff, cSz) =>
            let cs := cOff.bytes.toNat
            let cl := cSz.bytes.toNat
            cl > 0 && nOff < cs + cl && cs < nOff + nSz
          if overlapsCell then none
          else some (uDisc, uFs, pDisc, pFs, nOff, nIntTy, pSz, pAl)
        | _, _ => none
      | _ => none
    else none
  match variants with
  | [(d0, fs0), (d1, fs1)] =>
    checkPair d0 fs0 d1 fs1 <|> checkPair d1 fs1 d0 fs0
  | _ => none

/-- Check whether a sized `Ty` has a single guaranteed niche value at a fixed byte offset,
    covering Rust's Null Pointer Optimization (NPO) base types (`&T`, `&mut T`, `Box<T>`, `fn`,
    `NonNull<T>`, `NonZero<Int>`) as well as non-zero single-value niches (`OwnedFd`,
    `BorrowedFd`, `NotAllOnes<i32>`, etc., `R34-M1`) and single-non-1-ZST-field
    transparent/tight wrappers thereof.
    Returns `some (nicheOff, nicheIntTy, nicheVal, tySz, tyAl)`. -/
def singleNicheOf? (T : Type) [Target T] (ty : Ty) (fuel : Nat := 16) :
    Option (Nat × IntType × Int × Nat × Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let ptrIntTy : IntType := { signed := .Unsigned, size := Target.PTR_SIZE T }
    let ptrAl := (Target.PTR_ALIGN T).bytes.toNat
    let ptrSz := (Target.PTR_SIZE T).bytes.toNat
    match ty with
    | .Ptr (.Ref _ pi) | .Ptr (.Box pi) =>
      let sz := if pi.layout.metaKind == .None then ptrSz else 2 * ptrSz
      some (0, ptrIntTy, 0, sz, ptrAl)
    | .Ptr .FnPtr =>
      some (0, ptrIntTy, 0, ptrSz, ptrAl)
    | .PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull =>
      let sz := if mk == .None then ptrSz else 2 * ptrSz
      some (0, ptrIntTy, 0, sz, ptrAl)
    | .PatternedPrim (.Int it) (.PatternedInt niches) =>
      match niches with
      | [(lo, hi)] =>
        if hi == lo + 1 && it.canRepresent lo then
          match it.align? T with
          | some al => some (0, it, lo, it.size.bytes.toNat, al.bytes.toNat)
          | none => none
        else none
      | _ => none
    | .Tuple fields head none =>
      if head.packed_align.isSome then none
      else
        let nonZsts := fields.filter fun (_, fty) =>
          match sizedLayoutOf? T fty with
          | some (0, 1) => false
          | _ => true
        match nonZsts with
        | [(off, innerTy)] =>
          match singleNicheOf? T innerTy fuel' with
          | some (innerOff, it, nVal, isz, ial) =>
            if head.«end».bytes.toNat == isz && head.align.bytes.toNat == ial then
              some (off.bytes.toNat + innerOff, it, nVal, isz, ial)
            else none
          | none => none
        | _ => none
    | .Enum ⟨[(_, var)]⟩ _ _ esz eal =>
      if var.tagger.entries.isEmpty then
        match singleNicheOf? T var.ty fuel' with
        | some (innerOff, it, nVal, isz, ial) =>
          if esz.bytes.toNat == isz && eal.bytes.toNat == ial then
            some (innerOff, it, nVal, isz, ial)
          else none
        | none => none
      else none
    | _ => none

/-- Identify whether a 2-variant enum qualifies for Rust's guaranteed single-niche NPO:
    one inhabited all-1-ZST variant and one inhabited variant with a single non-1-ZST field
    carrying a single niche value (zero or non-zero, `R34-M1`, plus optional 1-ZST fields).
    Returns
    `(unitDisc, unitFields, payloadDisc, payloadFields, nicheOff, nicheIntTy, nicheVal, payloadSz, payloadAl)`. -/
def findSingleNicheNpoEnumPair? (T : Type) [Target T] (variants : List (Int × List ResolvedTy)) :
    Option (Int × List ResolvedTy × Int × List ResolvedTy × Nat × IntType × Int × Nat × Nat) :=
  let is1Zst (sf : ResolvedTy) : Bool :=
    sizedLayoutOf? T sf.ty == some (0, 1)
  let checkPair (uDisc : Int) (uFs : List ResolvedTy) (pDisc : Int) (pFs : List ResolvedTy) :=
    if uFs.all (fun sf => tyLayoutInhabited sf.ty && is1Zst sf) && pFs.all (fun sf => tyLayoutInhabited sf.ty) then
      let nonZsts := pFs.filter fun sf => !is1Zst sf
      match nonZsts with
      | [fMain] =>
        match singleNicheOf? T fMain.ty, fMain.pointee.unsafe_cells with
        | some (nOff, nIntTy, nVal, pSz, pAl), .Sized cells =>
          let nSz := nIntTy.size.bytes.toNat
          let overlapsCell := cells.any fun (cOff, cSz) =>
            let cs := cOff.bytes.toNat
            let cl := cSz.bytes.toNat
            cl > 0 && nOff < cs + cl && cs < nOff + nSz
          if overlapsCell then none
          else some (uDisc, uFs, pDisc, pFs, nOff, nIntTy, nVal, pSz, pAl)
        | _, _ => none
      | _ => none
    else none
  match variants with
  | [(d0, fs0), (d1, fs1)] =>
    checkPair d0 fs0 d1 fs1 <|> checkPair d1 fs1 d0 fs0
  | _ => none

def discReachesOnlyInhabited (inhabDiscs : List Int) (disc : Discriminator) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match disc with
    | .Invalid => true
    | .Known d => inhabDiscs.contains d
    | .Branch _ _ fb children =>
      discReachesOnlyInhabited inhabDiscs fb fuel' &&
      children.entries.all fun (_, c) => discReachesOnlyInhabited inhabDiscs c fuel'

def checkEnumRepr (T : Type) [Target T] (specVariants : List (Int × List ResolvedTy))
    (reprOpts : ReprOptions) (variants : SpecMap Int Variant) (discTy : IntType)
    (discriminator : Discriminator)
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
  let inhabDiscs := matchedVars.filterMap fun (disc, vFields, _, _, _) =>
    if vFields.all (fun sf => tyLayoutInhabited sf.ty) then some disc else none
  if !discReachesOnlyInhabited inhabDiscs discriminator then
    throw "enum discriminator can reach an uninhabited variant"
  let sz := size.bytes.toNat
  let al := align.bytes.toNat
  if reprOpts.transparent then
    checkTransparentExclusive reprOpts
    match matchedVars with
    | [(_, _, var, vSized, vHead)] =>
      if !var.tagger.entries.isEmpty then
        throw "repr(transparent) enum variant must have empty tagger"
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
        | [_, _] =>
          if reprOpts.alignModif.isNone then
            if let some (uDisc, _, pDisc, _, nOff, nIntTy, nVal, pSz, pAl) := findSingleNicheNpoEnumPair? T specVariants then
              if sz != pSz || al != pAl then
                throw s!"NPO-guaranteed repr(Rust) enum layout (sz={sz}, al={al}) != payload (sz={pSz}, al={pAl})"
              let some (_, _, uVar, _, _) := matchedVars.find? (·.1 == uDisc)
                | throw s!"NPO enum missing unit variant {uDisc}"
              let some (_, _, pVar, _, _) := matchedVars.find? (·.1 == pDisc)
                | throw s!"NPO enum missing payload variant {pDisc}"
              if !pVar.tagger.entries.isEmpty then
                throw s!"NPO-guaranteed repr(Rust) enum payload variant {pDisc} must have empty tagger"
              let modulus : Int := (2 : Int) ^ (8 * nIntTy.size.bytes.toNat)
              let normV (v : Int) : Int := ((v % modulus) + modulus) % modulus
              match uVar.tagger.entries with
              | [(off, (tagTy, val))] =>
                if off.bytes.toNat != nOff || tagTy.size != nIntTy.size || normV val != normV nVal then
                  throw s!"NPO-guaranteed repr(Rust) enum unit variant {uDisc} tagger must write {nVal} at niche offset {nOff}"
              | _ =>
                throw s!"NPO-guaranteed repr(Rust) enum unit variant {uDisc} must tag niche offset {nOff} with {nVal}"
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
            let vLayoutInhab := vFields.all (fun sf => tyLayoutInhabited sf.ty)
            let tagOk := if vLayoutInhab then var.tagger.entries == [(Size.ZERO, (tagTy, disc))]
              else var.tagger.entries.isEmpty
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
              vf.all (fun sf => tyLayoutInhabited sf.ty) || !var.tagger.entries.isEmpty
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
            let vLayoutInhab := vFields.all (fun sf => tyLayoutInhabited sf.ty)
            let tagOk := if vLayoutInhab then var.tagger.entries == [(Size.ZERO, (tagTy, disc))]
              else var.tagger.entries.isEmpty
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
    else
      if pi.freeze && !isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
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
    match ty, pi.unsafe_cells with
    | .Union _ _ sz _, .Sized cells =>
      -- Match Miri & upstream `minimize/src/ty.rs:126-133`: any `!Freeze` union covers `[0..size)` (`R22-H3`).
      let expected : List (Offset × Size) := if expFreeze || sz.raw == 0 then [] else [(Size.ZERO, sz)]
      if normalizeCells cells != normalizeCells expected then
        throw s!"union unsafe_cells mismatch: got {repr (normalizeCells cells)}, expected {repr (normalizeCells expected)}"
    | _, _ => throw "union unsafe_cells must be Sized"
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
    | .Enum vmap _ disc sz _, .Sized cells =>
      let defaultExpected : List (Offset × Size) :=
        if expFreeze || sz.raw == 0 then [] else [(Size.ZERO, sz)]
      -- Match rustc `Variants::Single` (tagless single-live-variant enums) per-field (`R26B-H1`),
      -- and Miri / `minimize/src/ty.rs:126-133` full `[0..size)` for multi-variant / tagged / uninhabited `!Freeze` enums (`R22-H3`).
      let expected : List (Offset × Size) :=
        match disc with
        | .Known d =>
          match vmap.get d, variants.find? (·.1 == d) with
          | some v, some (_, specFs) =>
            if v.tagger.entries.isEmpty then
              match v.ty with
              | .Tuple sizedFields _ none =>
                Id.run do
                  let mut acc : List (Offset × Size) := []
                  for ((off, _), sf) in sizedFields.zip specFs do
                    if let .Sized fcells := sf.pointee.unsafe_cells then
                      acc := acc ++ shiftCells off fcells
                  return acc
              | _ => defaultExpected
            else defaultExpected
          | _, _ => defaultExpected
        | _ => defaultExpected
      if normalizeCells cells != normalizeCells expected then
        throw s!"enum unsafe_cells mismatch: got {repr (normalizeCells cells)}, expected {repr (normalizeCells expected)}"
    | _, _ => throw "enum unsafe_cells must be Sized"
    if isPhantomPinned && pi.unpin then
      throw "PhantomPinned enum must have unpin = false"
  match spec with
  | .opaque .. => pure ()
  | _ =>
    if ty.metaKind == .None && pi.inhabited != ty.isInhabited then
      throw s!"PointeeInfo.inhabited={pi.inhabited} != Ty.isInhabited={ty.isInhabited}"

def checkAdtKindHasRepr (T : Type) [Target T] (spec : AdtReprSpec) (ty : Ty)
    (cEnumMinBytes : Nat := 4) : Except String Unit := do
  match spec, ty with
  | .opaque _ _, _ => pure ()
  | .struct fields repr _ _ isUnit, .Tuple sizedFields head unsizedField =>
    checkTupleFieldsMatch fields sizedFields unsizedField
    checkTupleRepr T repr sizedFields head unsizedField isUnit
  | .struct _ _ _ _ _, other =>
    throw s!"struct expected Tuple layout, got {repr other}"
  | .union fields repr _, .Union uFields chunks size align =>
    checkUnionRepr T fields repr uFields chunks size align
  | .union _ _ _, other =>
    throw s!"union expected Union layout, got {repr other}"
  | .enum variants repr _ expDisc?, .Enum vmap discTy discriminator size align =>
    checkEnumRepr T variants repr vmap discTy discriminator size align cEnumMinBytes expDisc?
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
      r.pointee.inhabited = (Ty.Ptr pt).isInhabited → r.pointee.unsafe_cells = .Sized [] →
      r.pointee.freeze = true → r.pointee.unpin = true →
      MType.HasRepr T prog cEnumMinBytes (.ptr pt) r
  | patternedPrim (base : MType) (pat : PrimPattern) (rb r : ResolvedTy) :
      MType.HasRepr T prog cEnumMinBytes base rb →
      r.ty = .PatternedPrim rb.ty pat → r.ty.Wf T prog →
      r.pointee = { rb.pointee with inhabited := rb.pointee.inhabited && (Ty.PatternedPrim rb.ty pat).isInhabited } →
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
  | traitObject (name : TraitName) (isFreeze isUnpin : Bool) (r : ResolvedTy) :
      r.ty = .TraitObject name → r.ty.Wf T prog →
      r.pointee = {
        layout := .TraitObject name
        inhabited := true
        unsafe_cells := .TraitObject
        freeze := isFreeze
        unpin := isUnpin
      } →
      MType.HasRepr T prog cEnumMinBytes (.traitObject name isFreeze isUnpin) r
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
      (reprOpts : ReprOptions) (isPhantomPinned : Bool)
      (expectedDiscTy? : Option IntType := none) (r : ResolvedTy) :
      MType.HasReprVariants T prog cEnumMinBytes variants rVariants →
      AdtHasRepr T prog (.enum rVariants reprOpts isPhantomPinned expectedDiscTy?) r cEnumMinBytes →
      MType.HasRepr T prog cEnumMinBytes (.enum variants reprOpts isPhantomPinned expectedDiscTy?) r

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
        let (ru?, ruu?) := match entry.typeArgRawMarkers.getD idx none with
          | some (u, uu) => (some u, some uu)
          | none => (none, none)
        { ty := t, pointee := p, isPointeeOnly := entry.typeArgPointeeOnly.getD idx false,
          nicheTree := entry.typeArgNicheTrees.getD idx .none,
          dynAssocs := entry.typeArgDynAssocs.getD idx [],
          dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
          dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
          nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
          rawUnpin? := ru?, rawUnsafeUnpin? := ruu? })
    else
      (entry.typeArgs.zipIdx).mapM fun (t, idx) => do
        let p ← fallbackPointeeInfo? T bundle t
        let (ru?, ruu?) := match entry.typeArgRawMarkers.getD idx none with
          | some (u, uu) => (some u, some uu)
          | none => (none, none)
        pure { ty := t, pointee := p, isPointeeOnly := entry.typeArgPointeeOnly.getD idx false,
               nicheTree := entry.typeArgNicheTrees.getD idx .none,
               dynAssocs := entry.typeArgDynAssocs.getD idx [],
               dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
               dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
               nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
               rawUnpin? := ru?, rawUnsafeUnpin? := ruu? }
  let baseEnv : MonoEnv := { tyArgs := rTypeArgs, constArgs := entry.constArgs, traitArgs := [] }
  let rTraitArgs ←
    if !entry.resolvedTraitArgs.isEmpty then
      if !entry.traitRefs.isEmpty && !entry.pointeeOnly then
        let fromRefs ← entry.traitRefs.mapM (resolveTraitRef? T bundle baseEnv)
        let compat := fromRefs.length == entry.resolvedTraitArgs.length &&
          (fromRefs.zip entry.resolvedTraitArgs).all fun (a, b) => a.destructCompat b
        if !compat then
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
  let r : ResolvedTy := { ty := entry.monoTy, pointee := pi, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }
  let isPhantomPinned := adt.isPhantomPinned
  let isUnit := adt.name == "Tuple0" || adt.name == "()"
  if adt.isBox then
    match r.ty with
    | .Ptr (.Box _) => return (.opaque false false, r)
    | other => throw s!"Box oracle entry must have Ptr.Box layout, got {repr other}"
  let isTrulyOpaqueOrUnion : Bool := match adt.kind with
    | .Opaque | .Union _ => true
    | _ => false
  let isUnsafePinned := adt.isUnsafePinned
  let isUnsafeWrapper := adt.isUnsafeCell || isUnsafePinned
  if isTrulyOpaqueOrUnion && !isUnsafeWrapper && !pi.freeze &&
      !isEmptyNormCells (allNormCellsForLayout pi.layout) &&
      isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
    throw "non-zero-sized !Freeze opaque/union PointeeInfo cannot have empty unsafe_cells"
  if isUnsafePinned && pi.unpin then
    throw "UnsafePinned must have unpin = false"
  if (adt.unpinRule == .Always false || adt.unsafeUnpinRule == .Always false) && pi.unpin then
    throw "ADT with unconditional !Unpin or !UnsafeUnpin rule must have unpin = false"
  if entry.pointeeOnly then
    -- Frontier `&`/`Box` pointee (e.g. finite polymorphic recursion): verify `PointeeInfo`
    -- well-formedness and marker flags (`freeze`, `UnsafeCell`, `PhantomPinned`) without
    -- demanding full `Ty` entries for deeper `&`-pointees past the recursion cutoff.
    let env ← buildEntryEnv? T bundle entry
    let rec fieldFreezeStatus (fid : PolyTyId) (fuel : Nat := 16) : Bool × Bool :=
      match fuel with
      | 0 => (false, false)
      | fuel' + 1 =>
        if h : fid < bundle.polyTypes.size then
          match bundle.polyTypes[fid] with
          | .Ref _ _ | .Box _ none | .RawPtr _ | .FnDef | .FnPtr | .Int _ | .Bool | .Char
          | .RawByte | .Never | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _ =>
            (false, true)
          | .Box _ (some allocId) => fieldFreezeStatus allocId fuel'
          | .Array elem _ | .Slice elem | .Pattern elem _ => fieldFreezeStatus elem fuel'
          | .DynTrait _ _ isFreeze _ _ => (!isFreeze, isFreeze)
          | .TypeVar depth vid =>
            if depth == 0 then
              match env.tyArgs[vid]? with
              | some r =>
                if r.isPointeeOnly then (false, false)
                else (!r.pointee.freeze, r.pointee.freeze)
              | none => (false, false)
            else (false, false)
          | .Adt declId _ _ _ =>
            match resolvePoly? T bundle env fid true with
            | .ok rf =>
              let isNonUnsafeOpaque :=
                match bundle.adts.find? (·.id == declId) with
                | some fAdt => !fAdt.isUnsafeCell && !fAdt.isUnsafePinned && fAdt.kind == .Opaque
                | none => false
              let inexactMarker :=
                bundle.oracle.entries.any fun e =>
                  e.declId == declId && e.monoTy == rf.ty &&
                  e.pointeeInfo == some rf.pointee && !e.markerTraitsExact
              if !rf.pointee.freeze then
                if isNonUnsafeOpaque || inexactMarker then (false, false)
                else (true, false)
              else
                if isNonUnsafeOpaque || rf.isPointeeOnly || inexactMarker then
                  (false, false)
                else
                  (false, true)
            | .error _ => (false, false)
          | _ =>
            match resolvePoly? T bundle env fid true with
            | .ok rf =>
              if rf.isPointeeOnly then (false, false)
              else (!rf.pointee.freeze, rf.pointee.freeze)
            | .error _ => (false, false)
        else (false, false)
    if !isUnsafeWrapper then
      let fieldIdsOpt : Option (List PolyTyId) := match adt.kind with
        | .Struct fs | .Union fs => some fs
        | .Enum vs => some (vs.flatMap fun (_, _, fs) => fs)
        | .Opaque | .Alias _ => none
      if let some fieldIds := fieldIdsOpt then
        let statuses := fieldIds.map (fieldFreezeStatus · 16)
        let mustBeNonFreeze := statuses.any Prod.fst
        let allExactFreeze := statuses.all Prod.snd
        if mustBeNonFreeze && pi.freeze then
          throw "frontier PointeeInfo.freeze=true but field is !Freeze"
        if allExactFreeze && !pi.freeze then
          throw "frontier PointeeInfo.freeze=false != expected true"
    return (.opaque isUnsafeWrapper isPhantomPinned, r)
  let env ← buildEntryEnv? T bundle entry
  let spec ← match adt.kind with
    | .Struct fields =>
      let rFields ← fields.mapM (resolvePoly? T bundle env)
      if adt.unsafeUnpinRule == .Structural && pi.unpin && rFields.any (fun sf => !sf.isRawUnsafeUnpin) then
        throw "ADT containing !UnsafeUnpin field without custom UnsafeUnpin impl must have unpin = false"
      pure (.struct rFields adt.repr isUnsafeWrapper isPhantomPinned isUnit)
    | .Union fields =>
      let rFields ← fields.mapM (resolvePoly? T bundle env)
      if adt.unsafeUnpinRule == .Structural && pi.unpin && rFields.any (fun sf => !sf.isRawUnsafeUnpin) then
        throw "ADT containing !UnsafeUnpin field without custom UnsafeUnpin impl must have unpin = false"
      pure (.union rFields adt.repr isPhantomPinned)
    | .Enum variants =>
      let rVars ← variants.mapM fun (_, disc, fs) => do
        let rFs ← fs.mapM (resolvePoly? T bundle env)
        pure (disc, rFs)
      if adt.unsafeUnpinRule == .Structural && pi.unpin &&
          rVars.any (fun (_, rFs) => rFs.any (fun sf => !sf.isRawUnsafeUnpin)) then
        throw "ADT containing !UnsafeUnpin field without custom UnsafeUnpin impl must have unpin = false"
      pure (.enum rVars adt.repr isPhantomPinned adt.enumDiscrTy)
    | .Opaque =>
      pure (.opaque isUnsafeWrapper isPhantomPinned)
    | .Alias _ =>
      pure (.opaque isUnsafeWrapper isPhantomPinned)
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

def oracleEntryRawMarkersCompat (a b : OracleEntry) : Bool :=
  match a.pointeeInfo, b.pointeeInfo with
  | some pia, some pib =>
    a.rawUnpin?.getD pia.unpin == b.rawUnpin?.getD pib.unpin &&
    a.rawUnsafeUnpin?.getD pia.unpin == b.rawUnsafeUnpin?.getD pib.unpin
  | none, none =>
    a.rawUnpin? == b.rawUnpin? && a.rawUnsafeUnpin? == b.rawUnsafeUnpin?
  | _, _ => false

def checkNoConflictingOracleEntries : List OracleEntry → Except String Unit
  | [] => .ok ()
  | e :: rest => do
    for other in rest do
      if e.matchesKey other.declId other.typeArgs other.constArgs other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly other.typeArgNicheTrees other.typeArgDynAssocs other.typeArgDynAssocArgKeys other.typeArgDynAssocValKeys other.typeArgNominalKeys other.typeArgRawMarkers then
        if e.monoTy != other.monoTy || e.pointeeInfo != other.pointeeInfo || e.pointeeOnly != other.pointeeOnly || !oracleEntryRawMarkersCompat e other then
          throw s!"conflicting duplicate oracle entries for `{e.name}` (#{e.declId})"
    checkNoConflictingOracleEntries rest

def checkBundleOracle (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) :
    Except String Unit := do
  checkNoConflictingOracleEntries bundle.oracle.entries
  checkBundleOracleAux T prog bundle bundle.oracle.entries

section OracleNoConflictsHelpers

private theorem size_beq_refl (s : Size) : (s == s) = true := by
  cases s; simp [BEq.beq, instBEqSize.beq]

private theorem size_eq_of_beq {a b : Size} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg Size.mk (Nat.eq_of_beq_eq_true h)

private theorem align_beq_refl (a : Align) : (a == a) = true := by
  cases a; simp [BEq.beq, instBEqAlign.beq]

private theorem align_eq_of_beq {a b : Align} (h : (a == b) = true) : a = b := by
  cases a; cases b; exact congrArg Align.mk (Nat.eq_of_beq_eq_true h)

private theorem traitName_beq_refl (t : TraitName) : (t == t) = true := by
  cases t with | mk r => cases r with | mk u =>
  change (u == u) = true
  exact beq_self_eq_true u

private theorem traitName_eq_of_beq {a b : TraitName} (h : (a == b) = true) : a = b := by
  cases a with | mk r1 => cases r1 with | mk u1 =>
  cases b with | mk r2 => cases r2 with | mk u2 =>
  have h' : (u1 == u2) = true := h
  rw [beq_iff_eq] at h'
  subst h'; rfl

private theorem option_align_beq_refl (o : Option Align) : (o == o) = true := by
  cases o with
  | none => rfl
  | some a => exact align_beq_refl a

private theorem option_align_eq_of_beq {a b : Option Align} (h : (a == b) = true) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => change false = true at h; exact Bool.noConfusion h
  | some x =>
    cases b with
    | none => change false = true at h; exact Bool.noConfusion h
    | some y => exact congrArg some (align_eq_of_beq h)

private theorem tupleHeadLayout_beq_refl (l : TupleHeadLayout) : (l == l) = true := by
  cases l with | mk e a p =>
  change instBEqTupleHeadLayout.beq ⟨e, a, p⟩ ⟨e, a, p⟩ = true
  unfold instBEqTupleHeadLayout.beq
  have he := size_beq_refl e
  have ha := align_beq_refl a
  have hp := option_align_beq_refl p
  simp [he, ha, hp]

private theorem tupleHeadLayout_eq_of_beq {a b : TupleHeadLayout} (h : (a == b) = true) : a = b := by
  cases a with | mk e1 a1 p1 =>
  cases b with | mk e2 a2 p2 =>
  change instBEqTupleHeadLayout.beq ⟨e1, a1, p1⟩ ⟨e2, a2, p2⟩ = true at h
  unfold instBEqTupleHeadLayout.beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨he, ha, hp⟩
  rw [size_eq_of_beq he, align_eq_of_beq ha, option_align_eq_of_beq hp]

private theorem layoutStrategy_beq_refl (l : LayoutStrategy) : (l == l) = true := by
  induction l with
  | Sized s a =>
    change (s == s && a == a) = true
    rw [size_beq_refl s, align_beq_refl a]; rfl
  | Slice s a =>
    change (s == s && a == a) = true
    rw [size_beq_refl s, align_beq_refl a]; rfl
  | TraitObject tn => exact traitName_beq_refl tn
  | Tuple h t ih =>
    change (h == h && t == t) = true
    rw [tupleHeadLayout_beq_refl h, ih]; rfl

private theorem layoutStrategy_eq_of_beq {a b : LayoutStrategy} (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | Sized s1 a1 =>
    cases b with
    | Sized s2 a2 =>
      change (s1 == s2 && a1 == a2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [size_eq_of_beq h.1, align_eq_of_beq h.2]
    | _ => simp [BEq.beq, instBEqLayoutStrategy.beq] at h
  | Slice s1 a1 =>
    cases b with
    | Slice s2 a2 =>
      change (s1 == s2 && a1 == a2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [size_eq_of_beq h.1, align_eq_of_beq h.2]
    | _ => simp [BEq.beq, instBEqLayoutStrategy.beq] at h
  | TraitObject t1 =>
    cases b with
    | TraitObject t2 => exact congrArg LayoutStrategy.TraitObject (traitName_eq_of_beq h)
    | _ => simp [BEq.beq, instBEqLayoutStrategy.beq] at h
  | Tuple h1 t1 ih =>
    cases b with
    | Tuple h2 t2 =>
      change (h1 == h2 && t1 == t2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [tupleHeadLayout_eq_of_beq h.1, ih h.2]
    | _ => simp [BEq.beq, instBEqLayoutStrategy.beq] at h

private theorem offsetSizeList_beq_refl (xs : List (Offset × Size)) : (xs == xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨o, s⟩
    change ((o == o && s == s) && xs == xs) = true
    rw [size_beq_refl o, size_beq_refl s, ih]; rfl

private theorem offsetSizeList_eq_of_beq {xs ys : List (Offset × Size)} (h : (xs == ys) = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [BEq.beq] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [BEq.beq] at h
    | cons y ys =>
      rcases x with ⟨o1, s1⟩; rcases y with ⟨o2, s2⟩
      change ((o1 == o2 && s1 == s2) && xs == ys) = true at h
      simp only [Bool.and_eq_true] at h
      rw [size_eq_of_beq h.1.1, size_eq_of_beq h.1.2, ih h.2]

private theorem unsafeCellStrategy_beq_refl (u : UnsafeCellStrategy) : (u == u) = true := by
  induction u with
  | Sized cs => exact offsetSizeList_beq_refl cs
  | Slice cs => exact offsetSizeList_beq_refl cs
  | TraitObject => rfl
  | Tuple h t ih =>
    change (h == h && t == t) = true
    rw [offsetSizeList_beq_refl h, ih]; rfl

private theorem unsafeCellStrategy_eq_of_beq {a b : UnsafeCellStrategy} (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | Sized c1 =>
    cases b with
    | Sized c2 => exact congrArg UnsafeCellStrategy.Sized (offsetSizeList_eq_of_beq h)
    | _ => simp [BEq.beq, instBEqUnsafeCellStrategy.beq] at h
  | Slice c1 =>
    cases b with
    | Slice c2 => exact congrArg UnsafeCellStrategy.Slice (offsetSizeList_eq_of_beq h)
    | _ => simp [BEq.beq, instBEqUnsafeCellStrategy.beq] at h
  | TraitObject =>
    cases b with
    | TraitObject => rfl
    | _ => simp [BEq.beq, instBEqUnsafeCellStrategy.beq] at h
  | Tuple h1 t1 ih =>
    cases b with
    | Tuple h2 t2 =>
      change (h1 == h2 && t1 == t2) = true at h
      simp only [Bool.and_eq_true] at h
      rw [offsetSizeList_eq_of_beq h.1, ih h.2]
    | _ => simp [BEq.beq, instBEqUnsafeCellStrategy.beq] at h

private theorem pointeeInfo_beq_refl (p : PointeeInfo) : (p == p) = true := by
  cases p with | mk lay inh uc fr un =>
  change instBEqPointeeInfo.beq ⟨lay, inh, uc, fr, un⟩ ⟨lay, inh, uc, fr, un⟩ = true
  unfold instBEqPointeeInfo.beq
  simp [layoutStrategy_beq_refl lay, unsafeCellStrategy_beq_refl uc]

private theorem pointeeInfo_eq_of_beq {a b : PointeeInfo} (h : (a == b) = true) : a = b := by
  cases a with | mk lay1 inh1 uc1 fr1 un1 =>
  cases b with | mk lay2 inh2 uc2 fr2 un2 =>
  change instBEqPointeeInfo.beq ⟨lay1, inh1, uc1, fr1, un1⟩ ⟨lay2, inh2, uc2, fr2, un2⟩ = true at h
  unfold instBEqPointeeInfo.beq at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  have h2' : inh1 = inh2 := by
    cases inh1 <;> cases inh2 <;> first | rfl | exact absurd h2 (by decide)
  have h4' : fr1 = fr2 := by
    cases fr1 <;> cases fr2 <;> first | rfl | exact absurd h4 (by decide)
  have h5' : un1 = un2 := by
    cases un1 <;> cases un2 <;> first | rfl | exact absurd h5 (by decide)
  rw [layoutStrategy_eq_of_beq h1, h2', unsafeCellStrategy_eq_of_beq h3, h4', h5']

private theorem option_pointeeInfo_eq_of_beq {a b : Option PointeeInfo} (h : (a == b) = true) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some _ => change false = true at h; exact Bool.noConfusion h
  | some x =>
    cases b with
    | none => change false = true at h; exact Bool.noConfusion h
    | some y => exact congrArg some (pointeeInfo_eq_of_beq h)

private theorem intType_beq_refl (it : IntType) : (it == it) = true := by
  cases it with | mk s sz =>
  change instBEqIntType.beq ⟨s, sz⟩ ⟨s, sz⟩ = true
  unfold instBEqIntType.beq
  have hs : (s == s) = true := by cases s <;> rfl
  simp [hs, size_beq_refl sz]

private theorem intType_eq_of_beq {a b : IntType} (h : (a == b) = true) : a = b := by
  cases a with | mk s1 sz1 =>
  cases b with | mk s2 sz2 =>
  change instBEqIntType.beq ⟨s1, sz1⟩ ⟨s2, sz2⟩ = true at h
  unfold instBEqIntType.beq at h
  simp only [Bool.and_eq_true] at h
  have hs1 := h.1
  have hs : s1 = s2 := by cases s1 <;> cases s2 <;> first | rfl | exact absurd hs1 (by decide)
  rw [hs, size_eq_of_beq h.2]

private theorem primPattern_beq_refl (p : PrimPattern) : (p == p) = true := by
  cases p with
  | PatternedInt ns =>
    change (ns == ns) = true
    induction ns with
    | nil => rfl
    | cons x xs ih =>
      rcases x with ⟨a, b⟩
      change ((a == a && b == b) && xs == xs) = true
      simp
  | PatternedPtrNonNull => rfl

private theorem primPattern_eq_of_beq {a b : PrimPattern} (h : (a == b) = true) : a = b := by
  cases a with
  | PatternedPtrNonNull =>
    cases b with
    | PatternedPtrNonNull => rfl
    | PatternedInt _ => simp [BEq.beq, instBEqPrimPattern.beq] at h
  | PatternedInt n1 =>
    cases b with
    | PatternedPtrNonNull => simp [BEq.beq, instBEqPrimPattern.beq] at h
    | PatternedInt n2 =>
      congr 1
      change (n1 == n2) = true at h
      induction n1 generalizing n2 with
      | nil =>
        cases n2 with
        | nil => rfl
        | cons _ _ => simp [BEq.beq] at h
      | cons x xs ih =>
        cases n2 with
        | nil => simp [BEq.beq] at h
        | cons y ys =>
          rcases x with ⟨a1, b1⟩; rcases y with ⟨a2, b2⟩
          change ((a1 == a2 && b1 == b2) && xs == ys) = true at h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          rw [h.1.1, h.1.2, h.2]

private theorem ptrType_beq_refl (p : PtrType) : (p == p) = true := by
  cases p with
  | Ref m pt =>
    have hm : (m == m) = true := by cases m <;> rfl
    change (m == m && pt == pt) = true
    rw [hm, pointeeInfo_beq_refl pt]; rfl
  | Box pt => exact pointeeInfo_beq_refl pt
  | Raw mk =>
    cases mk with
    | None | ElementCount => rfl
    | VTablePointer tn => exact traitName_beq_refl tn
  | FnPtr => rfl
  | VTablePtr tn => exact traitName_beq_refl tn

private theorem ptrType_eq_of_beq {a b : PtrType} (h : (a == b) = true) : a = b := by
  cases a with
  | Ref m1 p1 =>
    cases b with
    | Ref m2 p2 =>
      change (m1 == m2 && p1 == p2) = true at h
      simp only [Bool.and_eq_true] at h
      have hm1 := h.1
      have hm : m1 = m2 := by cases m1 <;> cases m2 <;> first | rfl | exact absurd hm1 (by decide)
      rw [hm, pointeeInfo_eq_of_beq h.2]
    | _ => simp [BEq.beq, instBEqPtrType.beq] at h
  | Box p1 =>
    cases b with
    | Box p2 => exact congrArg PtrType.Box (pointeeInfo_eq_of_beq h)
    | _ => simp [BEq.beq, instBEqPtrType.beq] at h
  | Raw mk1 =>
    cases b with
    | Raw mk2 =>
      congr 1
      cases mk1 with
      | None =>
        cases mk2 with
        | None => rfl
        | _ => simp [BEq.beq, instBEqPtrType.beq, instBEqPointerMetaKind.beq] at h
      | ElementCount =>
        cases mk2 with
        | ElementCount => rfl
        | _ => simp [BEq.beq, instBEqPtrType.beq, instBEqPointerMetaKind.beq] at h
      | VTablePointer t1 =>
        cases mk2 with
        | VTablePointer t2 => exact congrArg PointerMetaKind.VTablePointer (traitName_eq_of_beq h)
        | _ => simp [BEq.beq, instBEqPtrType.beq, instBEqPointerMetaKind.beq] at h
    | _ => simp [BEq.beq, instBEqPtrType.beq] at h
  | FnPtr =>
    cases b with
    | FnPtr => rfl
    | _ => simp [BEq.beq, instBEqPtrType.beq] at h
  | VTablePtr t1 =>
    cases b with
    | VTablePtr t2 => exact congrArg PtrType.VTablePtr (traitName_eq_of_beq h)
    | _ => simp [BEq.beq, instBEqPtrType.beq] at h

mutual
  private theorem discriminator_beq_refl (d : Discriminator) :
      MiniRust.Discriminator.beq d d = true := by
    match d with
    | .Known i => simp [MiniRust.Discriminator.beq]
    | .Invalid => rfl
    | .Branch o t f ⟨children⟩ =>
      unfold MiniRust.Discriminator.beq
      simp only [Bool.and_eq_true]
      exact ⟨⟨⟨size_beq_refl o, intType_beq_refl t⟩, discriminator_beq_refl f⟩,
        discriminatorChildren_beq_refl children⟩
  termination_by sizeOf d
  decreasing_by
    · simp_wf; omega
    · simp_wf; omega

  private theorem discriminatorChildren_beq_refl
      (cs : List ((Int × Int) × Discriminator)) :
      MiniRust.Discriminator.beqChildren cs cs = true := by
    match cs with
    | [] => rfl
    | (k, d') :: rest =>
      unfold MiniRust.Discriminator.beqChildren
      simp only [Bool.and_eq_true, beq_self_eq_true, true_and]
      exact ⟨discriminator_beq_refl d', discriminatorChildren_beq_refl rest⟩
  termination_by sizeOf cs
  decreasing_by
    · simp_wf; omega
    · simp_wf; omega
end

mutual
  private theorem discriminator_eq_of_beq {a b : Discriminator}
      (h : MiniRust.Discriminator.beq a b = true) : a = b := by
    match a, b with
    | .Known i1, .Known i2 =>
      unfold MiniRust.Discriminator.beq at h
      simp only [beq_iff_eq] at h
      subst h; rfl
    | .Invalid, .Invalid => rfl
    | .Branch o1 t1 f1 ⟨c1⟩, .Branch o2 t2 f2 ⟨c2⟩ =>
      unfold MiniRust.Discriminator.beq at h
      simp only [Bool.and_eq_true] at h
      rcases h with ⟨⟨⟨ho, ht⟩, hf⟩, hc⟩
      rw [size_eq_of_beq ho, intType_eq_of_beq ht,
        discriminator_eq_of_beq hf, discriminatorChildren_eq_of_beq hc]
    | .Known _, .Invalid | .Known _, .Branch _ _ _ _
    | .Invalid, .Known _ | .Invalid, .Branch _ _ _ _
    | .Branch _ _ _ _, .Known _ | .Branch _ _ _ _, .Invalid =>
      unfold MiniRust.Discriminator.beq at h; exact Bool.noConfusion h
  termination_by sizeOf a
  decreasing_by
    · simp_wf; omega
    · simp_wf; omega

  private theorem discriminatorChildren_eq_of_beq
      {c1 c2 : List ((Int × Int) × Discriminator)}
      (h : MiniRust.Discriminator.beqChildren c1 c2 = true) : c1 = c2 := by
    match c1, c2 with
    | [], [] => rfl
    | (k1, d1) :: r1, (k2, d2) :: r2 =>
      unfold MiniRust.Discriminator.beqChildren at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, discriminator_eq_of_beq h.1.2, discriminatorChildren_eq_of_beq h.2]
    | [], _ :: _ | _ :: _, [] =>
      unfold MiniRust.Discriminator.beqChildren at h; exact Bool.noConfusion h
  termination_by sizeOf c1
  decreasing_by
    · simp_wf; omega
    · simp_wf; omega
end

private theorem specMapIntTypeInt_beq_refl (m : SpecMap Offset (IntType × Int)) : (m == m) = true := by
  cases m with | mk es =>
  change (es == es) = true
  induction es with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨o, it, i⟩
    change ((o == o && (it == it && i == i)) && xs == xs) = true
    simp [size_beq_refl o, intType_beq_refl it, ih]

private theorem specMapIntTypeInt_eq_of_beq {a b : SpecMap Offset (IntType × Int)}
    (h : (a == b) = true) : a = b := by
  cases a with | mk e1 => cases b with | mk e2 =>
  congr 1
  change (e1 == e2) = true at h
  induction e1 generalizing e2 with
  | nil =>
    cases e2 with
    | nil => rfl
    | cons _ _ => simp [BEq.beq] at h
  | cons x xs ih =>
    cases e2 with
    | nil => simp [BEq.beq] at h
    | cons y ys =>
      rcases x with ⟨o1, it1, i1⟩; rcases y with ⟨o2, it2, i2⟩
      change ((o1 == o2 && (it1 == it2 && i1 == i2)) && xs == ys) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [size_eq_of_beq h.1.1, intType_eq_of_beq h.1.2.1, h.1.2.2, ih ys h.2]

mutual
  private theorem ty_eq_of_beq {a b : Ty} (h : MiniRust.Ty.beq a b = true) : a = b := by
    match a, b with
    | .Int it1, .Int it2 =>
      unfold MiniRust.Ty.beq at h
      exact congrArg Ty.Int (intType_eq_of_beq h)
    | .Bool, .Bool => rfl
    | .Ptr p1, .Ptr p2 =>
      unfold MiniRust.Ty.beq at h
      exact congrArg Ty.Ptr (ptrType_eq_of_beq h)
    | .PatternedPrim b1 p1, .PatternedPrim b2 p2 =>
      unfold MiniRust.Ty.beq at h
      simp only [Bool.and_eq_true] at h
      rw [ty_eq_of_beq h.1, primPattern_eq_of_beq h.2]
    | .Tuple f1 l1 u1, .Tuple f2 l2 u2 =>
      unfold MiniRust.Ty.beq at h
      simp only [Bool.and_eq_true] at h
      rw [tyFields_eq_of_beq h.1.1, tupleHeadLayout_eq_of_beq h.1.2, tyOpt_eq_of_beq h.2]
    | .Array e1 c1, .Array e2 c2 =>
      unfold MiniRust.Ty.beq at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [ty_eq_of_beq h.1, h.2]
    | .Slice e1, .Slice e2 =>
      unfold MiniRust.Ty.beq at h
      exact congrArg Ty.Slice (ty_eq_of_beq h)
    | .Union f1 c1 s1 a1, .Union f2 c2 s2 a2 =>
      unfold MiniRust.Ty.beq at h
      simp only [Bool.and_eq_true] at h
      rw [tyFields_eq_of_beq h.1.1.1, offsetSizeList_eq_of_beq h.1.1.2,
        size_eq_of_beq h.1.2, align_eq_of_beq h.2]
    | .Enum ⟨v1⟩ dt1 d1 s1 a1, .Enum ⟨v2⟩ dt2 d2 s2 a2 =>
      unfold MiniRust.Ty.beq at h
      simp only [Bool.and_eq_true] at h
      rw [tyVariantEntries_eq_of_beq h.1.1.1.1, intType_eq_of_beq h.1.1.1.2,
        discriminator_eq_of_beq h.1.1.2, size_eq_of_beq h.1.2, align_eq_of_beq h.2]
    | .TraitObject t1, .TraitObject t2 =>
      unfold MiniRust.Ty.beq at h
      exact congrArg Ty.TraitObject (traitName_eq_of_beq h)
    | .Int _, .Bool | .Int _, .Ptr _ | .Int _, .PatternedPrim _ _ | .Int _, .Tuple _ _ _
    | .Int _, .Array _ _ | .Int _, .Slice _ | .Int _, .Union _ _ _ _ | .Int _, .Enum _ _ _ _ _
    | .Int _, .TraitObject _
    | .Bool, .Int _ | .Bool, .Ptr _ | .Bool, .PatternedPrim _ _ | .Bool, .Tuple _ _ _
    | .Bool, .Array _ _ | .Bool, .Slice _ | .Bool, .Union _ _ _ _ | .Bool, .Enum _ _ _ _ _
    | .Bool, .TraitObject _
    | .Ptr _, .Int _ | .Ptr _, .Bool | .Ptr _, .PatternedPrim _ _ | .Ptr _, .Tuple _ _ _
    | .Ptr _, .Array _ _ | .Ptr _, .Slice _ | .Ptr _, .Union _ _ _ _ | .Ptr _, .Enum _ _ _ _ _
    | .Ptr _, .TraitObject _
    | .PatternedPrim _ _, .Int _ | .PatternedPrim _ _, .Bool | .PatternedPrim _ _, .Ptr _
    | .PatternedPrim _ _, .Tuple _ _ _ | .PatternedPrim _ _, .Array _ _ | .PatternedPrim _ _, .Slice _
    | .PatternedPrim _ _, .Union _ _ _ _ | .PatternedPrim _ _, .Enum _ _ _ _ _ | .PatternedPrim _ _, .TraitObject _
    | .Tuple _ _ _, .Int _ | .Tuple _ _ _, .Bool | .Tuple _ _ _, .Ptr _ | .Tuple _ _ _, .PatternedPrim _ _
    | .Tuple _ _ _, .Array _ _ | .Tuple _ _ _, .Slice _ | .Tuple _ _ _, .Union _ _ _ _
    | .Tuple _ _ _, .Enum _ _ _ _ _ | .Tuple _ _ _, .TraitObject _
    | .Array _ _, .Int _ | .Array _ _, .Bool | .Array _ _, .Ptr _ | .Array _ _, .PatternedPrim _ _
    | .Array _ _, .Tuple _ _ _ | .Array _ _, .Slice _ | .Array _ _, .Union _ _ _ _
    | .Array _ _, .Enum _ _ _ _ _ | .Array _ _, .TraitObject _
    | .Slice _, .Int _ | .Slice _, .Bool | .Slice _, .Ptr _ | .Slice _, .PatternedPrim _ _
    | .Slice _, .Tuple _ _ _ | .Slice _, .Array _ _ | .Slice _, .Union _ _ _ _
    | .Slice _, .Enum _ _ _ _ _ | .Slice _, .TraitObject _
    | .Union _ _ _ _, .Int _ | .Union _ _ _ _, .Bool | .Union _ _ _ _, .Ptr _
    | .Union _ _ _ _, .PatternedPrim _ _ | .Union _ _ _ _, .Tuple _ _ _ | .Union _ _ _ _, .Array _ _
    | .Union _ _ _ _, .Slice _ | .Union _ _ _ _, .Enum _ _ _ _ _ | .Union _ _ _ _, .TraitObject _
    | .Enum _ _ _ _ _, .Int _ | .Enum _ _ _ _ _, .Bool | .Enum _ _ _ _ _, .Ptr _
    | .Enum _ _ _ _ _, .PatternedPrim _ _ | .Enum _ _ _ _ _, .Tuple _ _ _ | .Enum _ _ _ _ _, .Array _ _
    | .Enum _ _ _ _ _, .Slice _ | .Enum _ _ _ _ _, .Union _ _ _ _ | .Enum _ _ _ _ _, .TraitObject _
    | .TraitObject _, .Int _ | .TraitObject _, .Bool | .TraitObject _, .Ptr _
    | .TraitObject _, .PatternedPrim _ _ | .TraitObject _, .Tuple _ _ _ | .TraitObject _, .Array _ _
    | .TraitObject _, .Slice _ | .TraitObject _, .Union _ _ _ _ | .TraitObject _, .Enum _ _ _ _ _ =>
      unfold MiniRust.Ty.beq at h; exact Bool.noConfusion h
  termination_by sizeOf a
  decreasing_by
    all_goals simp_wf
    all_goals (try simp [SpecMap.mk.sizeOf_spec])
    all_goals omega

  private theorem variant_eq_of_beq {a b : Variant} (h : MiniRust.Variant.beq a b = true) : a = b := by
    match a, b with
    | ⟨t1, tag1⟩, ⟨t2, tag2⟩ =>
      unfold MiniRust.Variant.beq at h
      simp only [Bool.and_eq_true] at h
      rw [ty_eq_of_beq h.1, specMapIntTypeInt_eq_of_beq h.2]
  termination_by sizeOf a
  decreasing_by
    simp_wf; omega

  private theorem tyFields_eq_of_beq {f1 f2 : List (Offset × Ty)}
      (h : MiniRust.Ty.beqFields f1 f2 = true) : f1 = f2 := by
    match f1, f2 with
    | [], [] => rfl
    | (o1, t1) :: r1, (o2, t2) :: r2 =>
      unfold MiniRust.Ty.beqFields at h
      simp only [Bool.and_eq_true] at h
      rw [size_eq_of_beq h.1.1, ty_eq_of_beq h.1.2, tyFields_eq_of_beq h.2]
    | [], _ :: _ | _ :: _, [] =>
      unfold MiniRust.Ty.beqFields at h; exact Bool.noConfusion h
  termination_by sizeOf f1
  decreasing_by
    all_goals simp_wf; omega

  private theorem tyOpt_eq_of_beq {o1 o2 : Option Ty}
      (h : MiniRust.Ty.beqOpt o1 o2 = true) : o1 = o2 := by
    match o1, o2 with
    | none, none => rfl
    | some t1, some t2 =>
      unfold MiniRust.Ty.beqOpt at h
      exact congrArg some (ty_eq_of_beq h)
    | none, some _ | some _, none =>
      unfold MiniRust.Ty.beqOpt at h; exact Bool.noConfusion h
  termination_by sizeOf o1
  decreasing_by
    simp_wf

  private theorem tyVariantEntries_eq_of_beq {v1 v2 : List (Int × Variant)}
      (h : MiniRust.Ty.beqVariantEntries v1 v2 = true) : v1 = v2 := by
    match v1, v2 with
    | [], [] => rfl
    | (d1, va1) :: r1, (d2, va2) :: r2 =>
      unfold MiniRust.Ty.beqVariantEntries at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, variant_eq_of_beq h.1.2, tyVariantEntries_eq_of_beq h.2]
    | [], _ :: _ | _ :: _, [] =>
      unfold MiniRust.Ty.beqVariantEntries at h; exact Bool.noConfusion h
  termination_by sizeOf v1
  decreasing_by
    all_goals simp_wf; omega
end

end OracleNoConflictsHelpers

private theorem oracleEntryRawMarkersCompat_refl (e : OracleEntry) :
    oracleEntryRawMarkersCompat e e = true := by
  unfold oracleEntryRawMarkersCompat
  cases e.pointeeInfo <;> simp

/-- Pairwise non-conflict invariant on oracle entries: any two entries whose lookup keys match
    agree on `monoTy`, `pointeeInfo`, `pointeeOnly`, and effective raw `Unpin`/`UnsafeUnpin`
    markers. -/
def OracleNoConflicts (entries : List OracleEntry) : Prop :=
  List.Pairwise (fun e other =>
    e.matchesKey other.declId other.typeArgs other.constArgs
      other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly other.typeArgNicheTrees other.typeArgDynAssocs other.typeArgDynAssocArgKeys other.typeArgDynAssocValKeys other.typeArgNominalKeys other.typeArgRawMarkers = true →
    e.monoTy = other.monoTy ∧ e.pointeeInfo = other.pointeeInfo ∧
      e.pointeeOnly = other.pointeeOnly ∧ oracleEntryRawMarkersCompat e other = true)
    entries

private theorem checkNoConflictingOracleEntries_loop_sound (e : OracleEntry)
    (rest : List OracleEntry) (v : Unit)
    (h : (forIn rest () (fun other _ =>
      if e.matchesKey other.declId other.typeArgs other.constArgs
          other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly other.typeArgNicheTrees other.typeArgDynAssocs other.typeArgDynAssocArgKeys other.typeArgDynAssocValKeys other.typeArgNominalKeys other.typeArgRawMarkers then
        if e.monoTy != other.monoTy || e.pointeeInfo != other.pointeeInfo ||
            e.pointeeOnly != other.pointeeOnly || !oracleEntryRawMarkersCompat e other then
          match (throw s!"conflicting duplicate oracle entries for `{e.name}` (#{e.declId})" : Except String Unit) with
          | Except.error err => Except.error err
          | Except.ok _ => pure (ForInStep.yield ())
        else pure (ForInStep.yield ())
      else pure (ForInStep.yield ())) : Except String Unit) = .ok v) :
    ∀ other ∈ rest,
      e.matchesKey other.declId other.typeArgs other.constArgs
        other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly other.typeArgNicheTrees other.typeArgDynAssocs other.typeArgDynAssocArgKeys other.typeArgDynAssocValKeys other.typeArgNominalKeys other.typeArgRawMarkers = true →
      e.monoTy = other.monoTy ∧ e.pointeeInfo = other.pointeeInfo ∧
        e.pointeeOnly = other.pointeeOnly ∧ oracleEntryRawMarkersCompat e other = true := by
  induction rest with
  | nil =>
    intro other hmem
    cases hmem
  | cons hd tl ih =>
    intro other hmem hkey
    simp only [List.forIn_cons, bind, Except.bind] at h
    cases hmatch : e.matchesKey hd.declId hd.typeArgs hd.constArgs
        hd.typeArgPointees hd.resolvedTraitArgs hd.typeArgPointeeOnly hd.typeArgNicheTrees hd.typeArgDynAssocs hd.typeArgDynAssocArgKeys hd.typeArgDynAssocValKeys hd.typeArgNominalKeys hd.typeArgRawMarkers with
    | false =>
      simp only [hmatch, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h
      cases hmem with
      | head => rw [hmatch] at hkey; exact Bool.noConfusion hkey
      | tail _ htail => exact ih h other htail hkey
    | true =>
      simp only [hmatch, ↓reduceIte] at h
      by_cases hdiff : (e.monoTy != hd.monoTy || e.pointeeInfo != hd.pointeeInfo ||
          e.pointeeOnly != hd.pointeeOnly || !oracleEntryRawMarkersCompat e hd) = true
      · simp [hdiff, throw, throwThe, MonadExceptOf.throw] at h
      · simp only [hdiff, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] at h
        cases hmem with
        | head =>
          have hm1 : (e.monoTy == hd.monoTy) = true := by
            cases hb : (e.monoTy == hd.monoTy)
            · exfalso; apply hdiff; simp [bne, hb]
            · rfl
          have hm2 : (e.pointeeInfo == hd.pointeeInfo) = true := by
            cases hb : (e.pointeeInfo == hd.pointeeInfo)
            · exfalso; apply hdiff; simp [bne, hb]
            · rfl
          have hm3 : e.pointeeOnly = hd.pointeeOnly := by
            cases h1 : e.pointeeOnly <;> cases h2 : hd.pointeeOnly <;> try rfl
            all_goals (exfalso; apply hdiff; simp [h1, h2])
          have hm4 : oracleEntryRawMarkersCompat e hd = true := by
            cases hb : oracleEntryRawMarkersCompat e hd
            · exfalso; apply hdiff; simp [hb]
            · rfl
          exact ⟨ty_eq_of_beq hm1, option_pointeeInfo_eq_of_beq hm2, hm3, hm4⟩
        | tail _ htail =>
          exact ih h other htail hkey

theorem checkNoConflictingOracleEntries_sound (es : List OracleEntry)
    (h : checkNoConflictingOracleEntries es = .ok ()) :
    OracleNoConflicts es := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons e rest ih =>
    unfold checkNoConflictingOracleEntries at h
    simp only [bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v hloop
      exact List.Pairwise.cons (checkNoConflictingOracleEntries_loop_sound e rest v hloop) (ih h)

theorem OracleNoConflicts.lookup_eq_of_mem (oracle : LayoutOracle)
    (hNoConf : OracleNoConflicts oracle.entries)
    {e e' : OracleEntry} (hmem : e ∈ oracle.entries)
    (hself : e.matchesKey e.declId e.typeArgs e.constArgs
      e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers = true)
    (hlookup : oracle.lookup? e.declId e.typeArgs e.constArgs
      e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers = some e') :
    e'.monoTy = e.monoTy ∧ e'.pointeeInfo = e.pointeeInfo ∧
      e'.pointeeOnly = e.pointeeOnly ∧ oracleEntryRawMarkersCompat e' e = true := by
  unfold LayoutOracle.lookup? at hlookup
  suffices ∀ entries : List OracleEntry,
      OracleNoConflicts entries →
      e ∈ entries →
      entries.find? (fun o => o.matchesKey e.declId e.typeArgs e.constArgs
        e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers) = some e' →
      e'.monoTy = e.monoTy ∧ e'.pointeeInfo = e.pointeeInfo ∧
        e'.pointeeOnly = e.pointeeOnly ∧ oracleEntryRawMarkersCompat e' e = true by
    cases hfind : oracle.entries.find? (fun o => o.matchesKey e.declId e.typeArgs e.constArgs
        e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers) with
    | some found =>
      simp [hfind] at hlookup
      subst hlookup
      exact this oracle.entries hNoConf hmem hfind
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind e hmem
      simp [hself] at hnone
  intro entries hP hM hF
  induction entries with
  | nil => cases hM
  | cons hd tl ih =>
    simp only [List.find?] at hF
    cases hm : hd.matchesKey e.declId e.typeArgs e.constArgs
        e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers with
    | true =>
      simp [hm] at hF
      subst hF
      cases hM with
      | head => exact ⟨rfl, rfl, rfl, oracleEntryRawMarkersCompat_refl e⟩
      | tail _ htail =>
        exact (List.pairwise_cons.mp hP).1 e htail hm
    | false =>
      simp [hm] at hF
      cases hM with
      | head => rw [hself] at hm; exact Bool.noConfusion hm
      | tail _ htail =>
        exact ih (List.pairwise_cons.mp hP).2 htail hF

/-- Every entry in `bundle.oracle` resolves to a valid `AdtHasRepr` witness under `prog`,
    and no two entries have conflicting layouts for matching keys. -/
def OracleValid (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) : Prop :=
  OracleNoConflicts bundle.oracle.entries ∧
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
    exact ⟨checkNoConflictingOracleEntries_sound bundle.oracle.entries hc,
      checkBundleOracleAux_sound T prog bundle bundle.oracle.entries h⟩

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
