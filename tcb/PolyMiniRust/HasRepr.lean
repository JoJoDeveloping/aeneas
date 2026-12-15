import PolyMiniRust.Resolve

/-!
# Relational `HasRepr` and Computable `LayoutOracle` Verification

Separates un-laid-out machine types (`AdtReprSpec` + Rust `ReprOptions` + marker flags)
from concrete fused `MiniRust.Ty × PointeeInfo` pairs (`ResolvedTy`) via a plain non-dependent
relation `HasRepr`, avoiding dependent layout type families and `LayoutInput` wrappers.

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
termination_by l => l.length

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

def hasNoStaticUnsafeCells : NormUnsafeCells → Bool
  | .sized cs | .slice cs => cs.isEmpty
  | .tuple hc tc => hc.isEmpty && hasNoStaticUnsafeCells tc
  | .traitObject => true

private def insertNatUniqueSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
    if x < y then x :: y :: ys
    else if x == y then y :: ys
    else y :: insertNatUniqueSorted x ys

private def cellsInBound (cells : List (Offset × Size)) (bound : Nat) : Bool :=
  cells.all fun (off, sz) =>
    off.bytes ≥ 0 && sz.bytes ≥ 0 && off.bytes.toNat + sz.bytes.toNat ≤ bound

private def normCellsContain (normActual : List (Nat × Nat)) (lo hi : Nat) : Bool :=
  if hi ≤ lo then true
  else normActual.any fun (cOff, cSz) => cOff ≤ lo && hi ≤ cOff + cSz

private def subtractNormCells (lo hi : Nat) (normSub : List (Nat × Nat)) : List (Nat × Nat) :=
  if hi ≤ lo then []
  else
    let rec go (cur : Nat) : List (Nat × Nat) → List (Nat × Nat)
      | [] => if cur < hi then [(cur, hi)] else []
      | (cOff, cSz) :: rest =>
        if cur ≥ hi then []
        else if cSz == 0 || cOff + cSz ≤ cur then go cur rest
        else if cOff ≥ hi then [(cur, hi)]
        else
          let before := if cur < cOff then [(cur, cOff)] else []
          before ++ go (max cur (cOff + cSz)) rest
    go lo normSub

private def normCellsDisjointFrom (normActual : List (Nat × Nat))
    (ranges : List (Nat × Nat)) : Bool :=
  ranges.all fun (rLo, rHi) =>
    if rHi ≤ rLo then true
    else normActual.all fun (cOff, cSz) =>
      cSz == 0 || cOff + cSz ≤ rLo || rHi ≤ cOff

private def nonOverlappingFieldRanges (ranges : List (Nat × Nat)) : Bool :=
  let nonEmpty := ranges.filter fun (lo, hi) => lo < hi
  let sorted := nonEmpty.foldr insertCellSorted []
  let rec check : List (Nat × Nat) → Bool
    | [] | [_] => true
    | (_, hi1) :: (lo2, hi2) :: rest => hi1 ≤ lo2 && check ((lo2, hi2) :: rest)
  check sorted


/-! ## Shallow `AdtReprSpec` -/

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
        acc + ((sizedLayoutOf? T fty).map Prod.fst |>.getD 0)) 0
      let minSimdAlign := match repr.alignModif with
        | some (.Pack _) => maxPow2Dividing rawSize
        | _ => nextPow2Nat rawSize
      if head.align.bytes.toNat < minSimdAlign then
        throw s!"repr(simd) struct align {head.align.bytes} < {minSimdAlign}"
      let allZst := sizedFields.all fun (_, fty) =>
        (sizedLayoutOf? T fty).map (·.1 == 0) |>.getD false
      if allZst && head.«end».bytes.toNat != 0 then
        throw s!"all-ZST repr(simd) struct must have size 0, got {head.«end».bytes}"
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
    | .Simd => throw "out-of-scope: simd: repr(simd) union is not supported in MiniRust"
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

private def discReachesOnlyInhabited? (inhabDiscs : List Int) (disc : Discriminator)
    (fuel : Nat := 32) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match disc with
    | .Invalid => some true
    | .Known d => some (inhabDiscs.contains d)
    | .Branch _ _ fb children =>
      let init := discReachesOnlyInhabited? inhabDiscs fb fuel'
      children.entries.foldl (fun acc (_, c) =>
        match acc with
        | some false => some false
        | none =>
          match discReachesOnlyInhabited? inhabDiscs c fuel' with
          | some false => some false
          | _ => none
        | some true => discReachesOnlyInhabited? inhabDiscs c fuel') init

/-- True when `ty` is definitely `Abi::Uninhabited` in `rustc`'s layout engine (excluding
    non-zero-sized `#[repr(C)]`/`#[repr(int)]` tag-carrying uninhabited enums like `ReprCAllVoid`
    whose scalar tag still provides niches to outer `Option<ReprCAllVoid>`). -/
def tyDefinitelyRustcAbiUninhabited (ty : Ty) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Enum _ _ .Invalid sz _ => sz == Size.ZERO
    | .Tuple fs _ none => fs.any (fun (_, fty) => tyDefinitelyRustcAbiUninhabited fty fuel')
    | .Array elem cnt => cnt > 0 && tyDefinitelyRustcAbiUninhabited elem fuel'
    | .PatternedPrim inner pat =>
      tyDefinitelyRustcAbiUninhabited inner fuel' || !patternedPrimStepInhabited inner pat
    | _ => false
termination_by structural fuel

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
  let allFieldsFitInhabFuel := matchedVars.all fun (_, vFields, _, _, _) =>
    vFields.all fun sf => (tyLayoutInhabited? sf.ty).isSome
  let inhabDiscs := matchedVars.filterMap fun (disc, vFields, _, _, _) =>
    if vFields.all (fun sf => tyLayoutInhabited sf.ty) then some disc else none
  if !(allFieldsFitInhabFuel && discReachesOnlyInhabited? inhabDiscs discriminator == some true) then
    throw "enum discriminator can reach an uninhabited variant"
  let sz := size.bytes.toNat
  let al := align.bytes.toNat
  if let some expDisc := expectedDiscTy? then
    if discTy != expDisc then
      throw s!"enum discriminant type {repr discTy} != expected {repr expDisc}"
  if reprOpts.transparent then
    checkTransparentExclusive reprOpts
    match matchedVars with
    | [(vDisc, _, var, vSized, vHead)] =>
      if inhabDiscs == [vDisc] && discriminator != .Known vDisc then
        throw s!"repr(transparent) inhabited enum must have Known {vDisc} discriminator"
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
    if matchedVars.isEmpty && minAlign > 1 then
      throw s!"zero-variant enum cannot have repr(align({minAlign}))"
    else if
      !matchedVars.isEmpty &&
      reprOpts.reprAlgo == .Rust && reprOpts.explicitDiscrType.isNone &&
      inhabDiscs.isEmpty &&
      matchedVars.all (fun (_, vFields, _, _, _) =>
        vFields.any (fun sf => tyDefinitelyRustcAbiUninhabited sf.ty) &&
        vFields.all (fun sf => sizedLayoutOf? T sf.ty == some (0, 1)))
    then
      if sz != 0 || al != 1 then
        throw s!"uninhabited all-1-ZST repr(Rust) enum must have size=0, align=1 (got size={sz}, align={al})"
    else if al < minAlign then
      throw s!"enum align {al} < repr(align({minAlign}))"
    if let some expDisc := reprOpts.explicitDiscrType then
      if discTy != expDisc then
        throw s!"enum discriminant type {repr discTy} != explicit {repr expDisc}"
    match reprOpts.reprAlgo with
    | .Simd => throw "out-of-scope: simd: repr(simd) is not supported on enums"
    | .Rust =>
      match reprOpts.explicitDiscrType with
      | none =>
        for (_, _, _, vSized, _) in matchedVars do
          checkTupleReasonablyAligned T vSized al
        if let [liveDisc] := inhabDiscs then
          let allDeadAbiUninhab := matchedVars.all fun (d, vFields, _, _, _) =>
            d == liveDisc ||
            (vFields.any (fun sf => tyDefinitelyRustcAbiUninhabited sf.ty) &&
             vFields.all (fun sf => sizedLayoutOf? T sf.ty == some (0, 1)))
          if allDeadAbiUninhab then
            if discriminator != .Known liveDisc then
              throw s!"single-inhabited-variant repr(Rust) enum must have Known {liveDisc} discriminator"
            if let some (_, _, liveVar, _, _) := matchedVars.find? (·.1 == liveDisc) then
              if !liveVar.tagger.entries.isEmpty then
                throw s!"single-inhabited-variant repr(Rust) enum variant {liveDisc} must have empty tagger"
        match matchedVars with
        | [] =>
          if sz != 0 || al != 1 then
            throw s!"zero-variant repr(Rust) enum must have size=0, align=1 (got size={sz}, align={al})"
          let expZeroDisc : IntType := { signed := .Signed, size := Target.ptrSize T }
          if discTy != expZeroDisc then
            throw s!"zero-variant repr(Rust) enum discriminant type {repr discTy} != expected {repr expZeroDisc}"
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
      if pi.freeze && !hasNoStaticUnsafeCells (normalizeUnsafeCells pi.unsafe_cells) then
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

/-! ## Relational `AdtHasRepr` -/

/-- Relational specification that `r = (ty, pointee)` is a valid MiniRust representation of
    the un-laid-out ADT `spec` under `[Target T]` and program `prog`. -/
structure AdtHasRepr (T : Type) [Target T] (prog : Program)
    (spec : AdtReprSpec) (r : ResolvedTy) (cEnumMinBytes : Nat := 4) : Prop where
  ty_wf : r.ty.Wf T prog
  kind_ok : checkAdtKindHasRepr T spec r.ty cEnumMinBytes = .ok ()
  pointee_ok : checkPointeeRepr T prog spec r.ty r.pointee = .ok ()


/-! ## Checking Every `OracleEntry` in a `PolyBundle` -/

/-- Minimal `Program` stub containing only `bundle.traits`, sufficient for `Ty.checkWf` and
    `PointeeInfo.checkWf` during import-time oracle verification before monomorphizing bodies. -/
def traitsStubProgram (bundle : PolyBundle) : Program :=
  Id.run do
    let mut traitsMap : SpecMap TraitName (SpecSet TraitMethodName) := SpecMap.empty
    for td in bundle.traits do
      let mut mset : SpecSet TraitMethodName := SpecSet.empty
      let slots := (td.vtableMethodSlots.getD (List.range td.methods.length)) ++
        (td.vtableMethodMap.map Prod.snd) ++ (td.superTraitSlots.map (·.1))
      for i in slots do
        mset := mset.insert ⟨mkName i⟩
      traitsMap := (traitsMap.insert ⟨mkName td.id⟩ mset).2
    return {
      functions := SpecMap.empty
      start := ⟨mkName 0⟩
      globals := SpecMap.empty
      traits := traitsMap
      vtables := SpecMap.empty
    }


def oracleEntryRawMarkersCompat (a b : OracleEntry) : Bool :=
  a.isFreezeExact == b.isFreezeExact &&
  a.isUnpinExact == b.isUnpinExact &&
  a.isUnsafeUnpinExact == b.isUnsafeUnpinExact &&
  match a.pointeeInfo, b.pointeeInfo with
  | some pia, some pib =>
    a.rawUnpin?.getD pia.unpin == b.rawUnpin?.getD pib.unpin &&
    a.rawUnsafeUnpin?.getD pia.unpin == b.rawUnsafeUnpin?.getD pib.unpin
  | none, none =>
    a.rawUnpin? == b.rawUnpin? && a.rawUnsafeUnpin? == b.rawUnsafeUnpin?
  | _, _ => false


def buildEntryEnv? (T : Type) [Target T] (bundle : PolyBundle) (entry : OracleEntry) :
    Except String MonoEnv := do
  let rTypeArgs : List ResolvedTy ← entry.typeArgKeys.mapM fun nk => do
    match resolveNominalTyKey? T bundle nk 64 true with
    | some r => pure r
    | none =>
      match metaKindOfNominalKey? T bundle nk 32 with
      | some mk =>
        let pi := cutoffStubPointeeInfo mk true
        pure {
          ty := opaqueWitnessTy pi
          pointee := pi
          isPointeeOnly := true
          nominalKey := nk
        }
      | none =>
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) cannot resolve type arg key {repr nk}"
  let baseEnv : MonoEnv := { tyArgs := rTypeArgs, constArgs := entry.constArgs, traitArgs := [] }
  let rTraitArgs ← entry.traitRefs.mapM (resolveTraitRef? T bundle baseEnv)
  return { baseEnv with traitArgs := rTraitArgs }

def buildEntrySpec? (T : Type) [Target T] (bundle : PolyBundle) (entry : OracleEntry) :
    Except String (AdtReprSpec × ResolvedTy) := do
  if entry.isCycleStub || entry.isCycleScratch then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) cannot be a temporary cycle stub or scratch entry"
  let some adt := bundle.adts.find? (·.id == entry.declId)
    | throw s!"oracle entry references missing PolyAdtDecl #{entry.declId} ({entry.name})"
  if adt.kind matches .Alias _ then
    throw s!"oracle entry not permitted for type alias `{entry.name}` (#{entry.declId})"
  let some pi := entry.pointeeInfo
    | throw s!"oracle entry for {entry.name} (#{entry.declId}) missing pointee_info"
  let r : ResolvedTy := {
    ty := entry.monoTy
    pointee := pi
    isPointeeOnly := entry.pointeeOnly
    nominalKey := .adt entry.declId entry.typeArgKeys entry.constArgs
    rawUnpin? := entry.rawUnpin?
    rawUnsafeUnpin? := entry.rawUnsafeUnpin?
  }
  let isPhantomPinned := adt.isPhantomPinned
  let isUnsafePinned := adt.isUnsafePinned
  let isUnsafeWrapper := adt.isUnsafeCell || isUnsafePinned
  let isUnit := adt.name == "Tuple0" || adt.name == "()" || adt.isPhantomData || adt.isPhantomPinned || adt.isGlobalAlloc
  if adt.isBox then
    match r.ty with
    | .Ptr (.Box _) => return (.opaque false false, r)
    | other => throw s!"Box oracle entry must have Ptr.Box layout, got {repr other}"
  let isTrulyOpaqueOrUnion : Bool := match adt.kind with
    | .Opaque | .Union _ => true
    | _ => false
  if isTrulyOpaqueOrUnion && !isUnsafeWrapper && !pi.freeze &&
      normalizeUnsafeCells pi.unsafe_cells != allNormCellsForLayout pi.layout then
    throw "!Freeze opaque/union PointeeInfo must cover entire layout in unsafe_cells"
  if (isPhantomPinned || isUnsafePinned) && pi.unpin then
    throw "PhantomPinned/UnsafePinned must have unpin = false"
  if (adt.unpinRule == .Always false || adt.unsafeUnpinRule == .Always false) && pi.unpin then
    throw "ADT with unconditional !Unpin or !UnsafeUnpin rule must have unpin = false"
  if entry.pointeeOnly then
    return (.opaque isUnsafeWrapper (isPhantomPinned || isUnsafePinned), r)
  let env ← buildEntryEnv? T bundle entry
  let spec ← match adt.kind with
    | .Struct fields =>
      let rFields ← fields.mapM (resolvePoly? T bundle env)
      pure (.struct rFields adt.repr isUnsafeWrapper (isPhantomPinned || isUnsafePinned) isUnit)
    | .Union fields =>
      let rFields ← fields.mapM (resolvePoly? T bundle env)
      pure (.union rFields adt.repr isPhantomPinned)
    | .Enum variants =>
      let mut rVars : List (Int × List ResolvedTy) := []
      for (_, disc, fs) in variants do
        let rFs ← fs.mapM (resolvePoly? T bundle env)
        rVars := rVars ++ [(disc, rFs)]
      pure (.enum rVars adt.repr isPhantomPinned (adt.enumDiscrTy <|> (if variants.isEmpty then some { signed := .Signed, size := Target.ptrSize T } else none)))
    | .Opaque =>
      if isUnsafeWrapper then
        let some inner := env.tyArgs[0]?
          | throw s!"UnsafeCell/UnsafePinned `{entry.name}` (#{entry.declId}) missing type argument 0"
        pure (.struct [inner] { transparent := true } true (isPhantomPinned || isUnsafePinned) false)
      else if isPhantomPinned then
        pure (.struct [] {} false true true)
      else if adt.isPhantomData || adt.isGlobalAlloc then
        pure (.struct [] {} false false true)
      else
        throw s!"truly opaque ADT `{entry.name}` (#{entry.declId}) requires pointeeOnly=true"
    | .Alias _ =>
      throw s!"oracle entry not permitted for type alias `{entry.name}` (#{entry.declId})"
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
      if e.matchesKey other.declId other.typeArgKeys other.constArgs other.traitArgKeys then
        if e.monoTy != other.monoTy || e.pointeeInfo != other.pointeeInfo || e.pointeeOnly != other.pointeeOnly || e.markerTraitsExact != other.markerTraitsExact || !oracleEntryRawMarkersCompat e other then
          throw s!"conflicting duplicate oracle entries for `{e.name}` (#{e.declId})"
    checkNoConflictingOracleEntries rest

def checkBundleOracle (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) :
    Except String Unit := do
  checkNoConflictingOracleEntries bundle.oracle.entries
  checkBundleOracleAux T prog bundle bundle.oracle.entries

/-- Pairwise non-conflict invariant on oracle entries: any two entries whose 4-field canonical
    keys match agree on `monoTy`, `pointeeInfo`, `pointeeOnly`, `markerTraitsExact`, and effective
    raw `Unpin`/`UnsafeUnpin` markers. -/
def OracleNoConflicts (entries : List OracleEntry) : Prop :=
  List.Pairwise (fun e other =>
    e.matchesKey other.declId other.typeArgKeys other.constArgs other.traitArgKeys = true →
    e.monoTy = other.monoTy ∧ e.pointeeInfo = other.pointeeInfo ∧
      e.pointeeOnly = other.pointeeOnly ∧ e.markerTraitsExact = other.markerTraitsExact ∧
      oracleEntryRawMarkersCompat e other = true)
    entries

/-- Every entry in `bundle.oracle` resolves to a valid `AdtHasRepr` witness under `prog`,
    and no two entries have conflicting layouts for matching keys. -/
def OracleValid (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) : Prop :=
  OracleNoConflicts bundle.oracle.entries ∧
  ∀ entry ∈ bundle.oracle.entries,
    ∃ spec r, buildEntrySpec? T bundle entry = .ok (spec, r) ∧
      AdtHasRepr T prog spec r bundle.cEnumMinBytes

/-- Query `rustc`'s fixed layout for an instantiation (useful when matching `rustc`-folded
    constants such as `const { size_of::<T>() }`). -/
def PolyBundle.rustcLayoutOf? (bundle : PolyBundle) (declId : Nat)
    (typeArgKeys : List NominalTyKey) (constArgs : List Int)
    (traitArgKeys : List (Option TraitArgKey) := []) : Option OracleEntry :=
  bundle.oracle.lookup? declId typeArgKeys constArgs traitArgKeys

/-- Verify at import time that every `rustc`-fixed layout in `bundle.oracle` satisfies its
    `ReprOptions` and `HasRepr` constraints; fails with a descriptive error otherwise. -/
def verifyFixedOracle (T : Type) [Target T] (bundle : PolyBundle) : Except String Unit :=
  checkBundleOracle T (traitsStubProgram bundle) bundle

/-- Relational compatibility between `rustc`'s fixed oracle and an effective layout oracle:
    every entry in `effectiveBundle.oracle` satisfies `AdtHasRepr`, and every `rustc`-fixed
    instantiation keeps its exact `rustc` layout. -/
def LayoutCompatible (T : Type) [Target T] (prog : Program)
    (rustcOracle : LayoutOracle) (effectiveBundle : PolyBundle) : Prop :=
  OracleValid T prog effectiveBundle ∧
  ∀ e ∈ rustcOracle.entries,
    effectiveBundle.oracle.lookup? e.declId e.typeArgKeys e.constArgs e.traitArgKeys = some e

end MiniRust.Poly
