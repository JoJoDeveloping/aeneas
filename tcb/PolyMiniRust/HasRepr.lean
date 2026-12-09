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
    | .Simd => throw "out-of-scope: simd: repr(simd) is not supported on enums"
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

/-! ## Relational `AdtHasRepr` and Full Recursive `MType.HasRepr` -/

/-- Relational specification that `r = (ty, pointee)` is a valid MiniRust representation of
    the un-laid-out ADT `spec` under `[Target T]` and program `prog`. -/
structure AdtHasRepr (T : Type) [Target T] (prog : Program)
    (spec : AdtReprSpec) (r : ResolvedTy) (cEnumMinBytes : Nat := 4) : Prop where
  ty_wf : r.ty.Wf T prog
  kind_ok : checkAdtKindHasRepr T spec r.ty cEnumMinBytes = .ok ()
  pointee_ok : checkPointeeRepr T prog spec r.ty r.pointee = .ok ()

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

private def traitRefUsesClause (bundle : PolyBundle) (clauseIdx : Nat)
    (trId : TraitRefId) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if h : trId < bundle.traitRefs.size then
      match bundle.traitRefs[trId] with
      | .Clause depth cid _ => depth == 0 && cid == clauseIdx
      | .ParentClause base _ _ _ _ => traitRefUsesClause bundle clauseIdx base fuel'
      | .ItemClause base _ _ _ _ _ _ _ _ => traitRefUsesClause bundle clauseIdx base fuel'
      | _ => false
    else false

mutual
  private def polyConstProjectsClause (bundle : PolyBundle) (clauseIdx : Nat)
      (visited : List (Nat × Nat)) (c : PolyConst) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match c with
      | .TraitConst trId _ => traitRefUsesClause bundle clauseIdx trId fuel'
      | .SizeOf pty | .AlignOf pty | .TypeId pty | .OffsetOf pty _ _ =>
        polyTyProjectsClause bundle clauseIdx visited pty fuel'
      | .FnPtr _ tArgs cArgs trArgs =>
        tArgs.any (polyTyProjectsClause bundle clauseIdx visited · fuel') ||
        polyConstListProjectsClause bundle clauseIdx visited cArgs fuel' ||
        trArgs.any (polyTraitRefProjectsClause bundle clauseIdx visited · fuel')
      | .TraitFnPtr tr _ tArgs cArgs trArgs selfTy? =>
        polyTraitRefProjectsClause bundle clauseIdx visited tr fuel' ||
        (selfTy?.map (polyTyProjectsClause bundle clauseIdx visited · fuel') |>.getD false) ||
        tArgs.any (polyTyProjectsClause bundle clauseIdx visited · fuel') ||
        polyConstListProjectsClause bundle clauseIdx visited cArgs fuel' ||
        trArgs.any (polyTraitRefProjectsClause bundle clauseIdx visited · fuel')
      | .GlobalRef _ tArgs cArgs =>
        tArgs.any (polyTyProjectsClause bundle clauseIdx visited · fuel') ||
        polyConstListProjectsClause bundle clauseIdx visited cArgs fuel'
      | .VTablePtr _ _ tArgs cArgs trArgs =>
        tArgs.any (polyTyProjectsClause bundle clauseIdx visited · fuel') ||
        polyConstListProjectsClause bundle clauseIdx visited cArgs fuel' ||
        trArgs.any (polyTraitRefProjectsClause bundle clauseIdx visited · fuel')
      | .TraitVTablePtr tr _ => polyTraitRefProjectsClause bundle clauseIdx visited tr fuel'
      | _ => false
  termination_by structural fuel

  private def polyConstListProjectsClause (bundle : PolyBundle) (clauseIdx : Nat)
      (visited : List (Nat × Nat)) (cs : List PolyConst) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      cs.any (polyConstProjectsClause bundle clauseIdx visited · fuel')
  termination_by structural fuel

  private def polyTraitRefProjectsClause (bundle : PolyBundle) (clauseIdx : Nat)
      (visited : List (Nat × Nat)) (trId : TraitRefId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      if h : trId < bundle.traitRefs.size then
        match bundle.traitRefs[trId] with
        | .TraitImpl _ _ tArgs cArgs trArgs =>
          tArgs.any (polyTyProjectsClause bundle clauseIdx visited · fuel') ||
          polyConstListProjectsClause bundle clauseIdx visited cArgs fuel' ||
          trArgs.any (polyTraitRefProjectsClause bundle clauseIdx visited · fuel')
        | .ParentClause base _ _ tArgs cArgs =>
          polyTraitRefProjectsClause bundle clauseIdx visited base fuel' ||
          tArgs.any (polyTyProjectsClause bundle clauseIdx visited · fuel') ||
          polyConstListProjectsClause bundle clauseIdx visited cArgs fuel'
        | .ItemClause base _ _ _ tArgs cArgs trArgs ttArgs tcArgs =>
          polyTraitRefProjectsClause bundle clauseIdx visited base fuel' ||
          tArgs.any (polyTyProjectsClause bundle clauseIdx visited · fuel') ||
          polyConstListProjectsClause bundle clauseIdx visited cArgs fuel' ||
          trArgs.any (polyTraitRefProjectsClause bundle clauseIdx visited · fuel') ||
          ttArgs.any (polyTyProjectsClause bundle clauseIdx visited · fuel') ||
          polyConstListProjectsClause bundle clauseIdx visited tcArgs fuel'
        | .BuiltinOrAuto _ _ pTrs assocs selfTy? _ =>
          pTrs.any (polyTraitRefProjectsClause bundle clauseIdx visited · fuel') ||
          assocs.any (fun (_, pty) => polyTyProjectsClause bundle clauseIdx visited pty fuel') ||
          (selfTy?.map (polyTyProjectsClause bundle clauseIdx visited · fuel') |>.getD false)
        | .Dyn _ tArgs cArgs =>
          tArgs.any (polyTyProjectsClause bundle clauseIdx visited · fuel') ||
          polyConstListProjectsClause bundle clauseIdx visited cArgs fuel'
        | _ => false
      else false
  termination_by structural fuel

  private def polyTyProjectsClause (bundle : PolyBundle) (clauseIdx : Nat)
      (visited : List (Nat × Nat)) (id : PolyTyId) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      if h : id < bundle.polyTypes.size then
        match bundle.polyTypes[id] with
        | .TraitType trId _ tArgs cArgs trArgs =>
          traitRefUsesClause bundle clauseIdx trId fuel' ||
          polyTraitRefProjectsClause bundle clauseIdx visited trId fuel' ||
          tArgs.any (polyTyProjectsClause bundle clauseIdx visited · fuel') ||
          polyConstListProjectsClause bundle clauseIdx visited cArgs fuel' ||
          trArgs.any (polyTraitRefProjectsClause bundle clauseIdx visited · fuel')
        | .Ref _ pt | .RawPtr pt | .Slice pt | .PtrMetadata pt | .DynMetadata pt | .Pattern pt _ =>
          polyTyProjectsClause bundle clauseIdx visited pt fuel'
        | .Box pt alloc? =>
          polyTyProjectsClause bundle clauseIdx visited pt fuel' ||
          (alloc?.map (polyTyProjectsClause bundle clauseIdx visited · fuel') |>.getD false)
        | .Array elem cnt =>
          polyTyProjectsClause bundle clauseIdx visited elem fuel' ||
          polyConstProjectsClause bundle clauseIdx visited cnt fuel'
        | .DynTrait _ assocs _ _ aargs =>
          assocs.any (fun (_, _, _, p?) => (p?.map (polyTyProjectsClause bundle clauseIdx visited · fuel')).getD false) ||
          aargs.any (fun p? => match p? with
            | some (ts, cs) =>
              ts.any (polyTyProjectsClause bundle clauseIdx visited · fuel') ||
              polyConstListProjectsClause bundle clauseIdx visited cs fuel'
            | none => false)
        | .Adt declId tArgs cArgs trArgs =>
          tArgs.any (polyTyProjectsClause bundle clauseIdx visited · fuel') ||
          polyConstListProjectsClause bundle clauseIdx visited cArgs fuel' ||
          trArgs.any (polyTraitRefProjectsClause bundle clauseIdx visited · fuel') ||
          (match bundle.adts.find? (·.id == declId) with
           | some subAdt =>
             (trArgs.zipIdx).any fun (subTr, subIdx) =>
               traitRefUsesClause bundle clauseIdx subTr fuel' &&
               !visited.contains (subAdt.id, subIdx) &&
               adtClauseProjects bundle subAdt subIdx ((subAdt.id, subIdx) :: visited) fuel'
           | none => false)
        | _ => false
      else false
  termination_by structural fuel

  private def adtClauseProjects (bundle : PolyBundle) (adt : PolyAdtDecl)
      (clauseIdx : Nat) (visited : List (Nat × Nat)) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      let metaUses := match adt.ptrMetadata with
        | some (.InheritFrom inner) => polyTyProjectsClause bundle clauseIdx visited inner fuel'
        | _ => false
      let fieldsUse := match adt.kind with
        | .Struct fs | .Union fs => fs.any (polyTyProjectsClause bundle clauseIdx visited · fuel')
        | .Enum vs => vs.any fun (_, _, fs) => fs.any (polyTyProjectsClause bundle clauseIdx visited · fuel')
        | .Alias inner => polyTyProjectsClause bundle clauseIdx visited inner fuel'
        | .Opaque => false
      metaUses || fieldsUse
  termination_by structural fuel
end

def buildEntryEnv? (T : Type) [Target T] (bundle : PolyBundle) (entry : OracleEntry) :
    Except String MonoEnv := do
  let some adt := bundle.adts.find? (·.id == entry.declId)
    | throw s!"oracle entry references missing PolyAdtDecl #{entry.declId} ({entry.name})"
  let nTy := adt.numTypeVars
  if entry.typeArgs.length != nTy then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) typeArgs length {entry.typeArgs.length} != numTypeVars {nTy}"
  if entry.constArgs.length != adt.numConstVars then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) constArgs length {entry.constArgs.length} != numConstVars {adt.numConstVars}"
  if entry.typeArgNominalKeys.length != nTy then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) typeArgNominalKeys length {entry.typeArgNominalKeys.length} != numTypeVars {nTy}"
  let checkParallelLen (field : String) (len : Nat) : Except String Unit :=
    if len != 0 && len != nTy then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) {field} length {len} != numTypeVars {nTy}"
    else pure ()
  checkParallelLen "typeArgPointees" entry.typeArgPointees.length
  checkParallelLen "typeArgPointeeOnly" entry.typeArgPointeeOnly.length
  checkParallelLen "typeArgNicheTrees" entry.typeArgNicheTrees.length
  checkParallelLen "typeArgDynAssocs" entry.typeArgDynAssocs.length
  checkParallelLen "typeArgDynAssocArgKeys" entry.typeArgDynAssocArgKeys.length
  checkParallelLen "typeArgDynAssocValKeys" entry.typeArgDynAssocValKeys.length
  checkParallelLen "typeArgRawMarkers" entry.typeArgRawMarkers.length
  let mkArg (t : Ty) (p : PointeeInfo) (idx : Nat) : Except String ResolvedTy := do
    let (ru?, ruu?) ← match entry.typeArgRawMarkers.getD idx none with
      | some (u, uu) =>
        if p.unpin != (u && uu) then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} PointeeInfo.unpin={p.unpin} disagrees with typeArgRawMarkers=({u}, {uu})"
        pure (some u, some uu)
      | none => pure (none, none)
    pure { ty := t, pointee := p, isPointeeOnly := entry.typeArgPointeeOnly.getD idx false,
           nicheTree := entry.typeArgNicheTrees.getD idx .none,
           dynAssocs := entry.typeArgDynAssocs.getD idx [],
           dynAssocArgKeys := entry.typeArgDynAssocArgKeys.getD idx [],
           dynAssocValKeys := entry.typeArgDynAssocValKeys.getD idx [],
           nominalKey := entry.typeArgNominalKeys.getD idx .unknown,
           rawUnpin? := ru?, rawUnsafeUnpin? := ruu? }
  let rTypeArgs : List ResolvedTy ←
    if entry.typeArgPointees.length == entry.typeArgs.length then
      ((entry.typeArgs.zip entry.typeArgPointees).zipIdx).mapM fun ((t, p), idx) =>
        mkArg t p idx
    else
      (entry.typeArgs.zipIdx).mapM fun (t, idx) => do
        let p ← fallbackPointeeInfo? T bundle t
        mkArg t p idx
  let baseEnv : MonoEnv := { tyArgs := rTypeArgs, constArgs := entry.constArgs, traitArgs := [] }
  let rTraitArgs ←
    if !entry.resolvedTraitArgs.isEmpty then
      if !entry.traitRefs.isEmpty then
        if entry.traitRefs.length != entry.resolvedTraitArgs.length then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) traitRefs disagree with resolvedTraitArgs"
        for (trId, expTr) in entry.traitRefs.zip entry.resolvedTraitArgs do
          match resolveTraitRef? T bundle baseEnv trId with
          | .ok fromTr =>
            if !fromTr.destructCompat expTr then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) traitRefs disagree with resolvedTraitArgs"
          | .error err =>
            throw err
      pure entry.resolvedTraitArgs
    else
      entry.traitRefs.mapM (resolveTraitRef? T bundle baseEnv)
  if rTraitArgs.length != adt.numTraitClauses then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) traitArgs length {rTraitArgs.length} != numTraitClauses {adt.numTraitClauses}"
  for (tr, i) in rTraitArgs.zipIdx do
    match tr with
    | .NoopDestruct | .UnknownDestruct =>
      let ok := match adt.destructClauseMask with
        | some mask => mask.getD i false
        | none => !adtClauseProjects bundle adt i [(adt.id, i)] 24
      if !ok then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) uses {repr tr} for non-Destruct trait clause #{i}"
    | _ => pure ()
  return { baseEnv with traitArgs := rTraitArgs }

/-- Evaluate a `PolyUnpinRule` (`Unpin` or `UnsafeUnpin`) given resolved type arguments `rTys`,
    an optional known structural marker value `structural?`, and a marker projection `getVar`.
    Returns `none` when the rule is `.Unknown`, depends on an unknown `structural?`, or depends on
    a type parameter `v` with `isVarKnown v = false`. -/
def evalMarkerRule? (rule : PolyUnpinRule) (rTys : List ResolvedTy)
    (structural? : Option Bool) (getVar : ResolvedTy → Bool)
    (isVarKnown : Nat → Bool := fun _ => true) : Option Bool :=
  match rule with
  | .Structural => structural?
  | .Always u => some u
  | .IfTypeVars markerVars sizedVars isNeg =>
    let sizedOk := sizedVars.all fun v =>
      match rTys[v]? with
      | some rt => rt.pointee.layout.metaKind == .None
      | none => false
    if !isNeg then
      if !sizedOk then some false
      else if markerVars.any (fun v => match rTys[v]? with | some rt => !getVar rt | none => true) then
        some false
      else if !markerVars.all isVarKnown then
        none
      else
        some true
    else
      if !sizedOk then structural?
      else if markerVars.all (fun v => isVarKnown v && (match rTys[v]? with | some rt => getVar rt | none => false)) then
        some false
      else if markerVars.any (fun v => isVarKnown v && (match rTys[v]? with | some rt => !getVar rt | none => true)) then
        structural?
      else if structural? == some false then
        some false
      else
        none
  | .Unknown => none

/-- Strict-exact evaluation of a `PolyUnpinRule`: only returns `some false` on a `markerVar`
    when `isVarKnown v = true`, used to reject forged `markerTraitsExact = true` (`R37C-M1`). -/
private def evalMarkerRuleExact? (rule : PolyUnpinRule) (rTys : List ResolvedTy)
    (structural? : Option Bool) (getVar : ResolvedTy → Bool)
    (isVarKnown : Nat → Bool := fun _ => true) : Option Bool :=
  match rule with
  | .Structural => structural?
  | .Always u => some u
  | .IfTypeVars markerVars sizedVars isNeg =>
    let sizedOk := sizedVars.all fun v =>
      match rTys[v]? with
      | some rt => rt.pointee.layout.metaKind == .None
      | none => false
    if !isNeg then
      if !sizedOk then some false
      else if markerVars.any (fun v => isVarKnown v && (match rTys[v]? with | some rt => !getVar rt | none => true)) then
        some false
      else if markerVars.all (fun v => isVarKnown v && (match rTys[v]? with | some rt => getVar rt | none => false)) then
        some true
      else
        none
    else
      if !sizedOk then structural?
      else if markerVars.all (fun v => isVarKnown v && (match rTys[v]? with | some rt => getVar rt | none => false)) then
        some false
      else if markerVars.any (fun v => isVarKnown v && (match rTys[v]? with | some rt => !getVar rt | none => true)) then
        structural?
      else if structural? == some false then
        some false
      else
        none
  | .Unknown => none

private def tyIsConcreteMarkerExact : Ty → Bool
  | .Int _ | .Bool | .Ptr _ | .TraitObject _ => true
  | .Tuple [] head none =>
    head.«end» == Size.ZERO && head.align == Align.ONE && head.packed_align.isNone
  | .Array e _ | .Slice e | .PatternedPrim e _ => tyIsConcreteMarkerExact e
  | _ => false

private inductive MarkerTraitKind where
  | freeze | unpin | unsafeUnpin
  deriving BEq

private structure MarkerExact where
  freeze : Bool
  unpin : Bool
  unsafeUnpin : Bool
  deriving BEq, Repr

private def MarkerExact.allTrue : MarkerExact := ⟨true, true, true⟩
private def MarkerExact.allFalse : MarkerExact := ⟨false, false, false⟩
private def MarkerExact.and (a b : MarkerExact) : MarkerExact :=
  ⟨a.freeze && b.freeze, a.unpin && b.unpin, a.unsafeUnpin && b.unsafeUnpin⟩
private def MarkerExact.or (a b : MarkerExact) : MarkerExact :=
  ⟨a.freeze || b.freeze, a.unpin || b.unpin, a.unsafeUnpin || b.unsafeUnpin⟩
private def MarkerExact.get : MarkerExact → MarkerTraitKind → Bool
  | me, .freeze => me.freeze
  | me, .unpin => me.unpin
  | me, .unsafeUnpin => me.unsafeUnpin

private structure MarkerTri where
  freeze : Option Bool
  unpin : Option Bool
  unsafeUnpin : Option Bool
  deriving BEq, Repr

private def MarkerTri.allTrue : MarkerTri := ⟨some true, some true, some true⟩
private def MarkerTri.allNone : MarkerTri := ⟨none, none, none⟩

private def conjTri : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, x | x, some true => x
  | none, none => none

private def MarkerTri.conj (a b : MarkerTri) : MarkerTri :=
  ⟨conjTri a.freeze b.freeze, conjTri a.unpin b.unpin, conjTri a.unsafeUnpin b.unsafeUnpin⟩

private def MarkerTri.get : MarkerTri → MarkerTraitKind → Option Bool
  | mt, .freeze => mt.freeze
  | mt, .unpin => mt.unpin
  | mt, .unsafeUnpin => mt.unsafeUnpin

private def MarkerTri.toExact (mt : MarkerTri) : MarkerExact :=
  ⟨mt.freeze.isSome, mt.unpin.isSome, mt.unsafeUnpin.isSome⟩

private def disjTri : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, x | x, some false => x
  | none, none => none

mutual
  private def nominalKeySized? (bundle : PolyBundle) (k : NominalTyKey) (fuel : Nat) : Option Bool :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match k with
      | .int _ | .bool | .char | .rawByte | .never
      | .ref _ _ | .box _ _ | .nonNull _ | .dynMetadata _
      | .array _ _ | .ptrMetadata _ => some true
      | .slice _ => some false
      | .pattern b _ => nominalKeySized? bundle b fuel'
      | .unknown => none
      | .adt declId nomArgs _ =>
        match bundle.adts.find? (·.id == declId) with
        | none => none
        | some adt =>
          if adt.isBox || adt.isPhantomData || adt.isPhantomPinned || adt.isGlobalAlloc then
            some true
          else
            match adt.ptrMetadata with
            | some .None => some true
            | some .Length | some (.VTable _) => some false
            | some (.InheritFrom inner) =>
              polyTySized? bundle (nomArgs.map (nominalKeySized? bundle · fuel')) inner fuel'
            | none =>
              match adt.kind with
              | .Union _ | .Enum _ => some true
              | .Struct [] => some true
              | .Struct fs =>
                fs.getLast?.bind (polyTySized? bundle (nomArgs.map (nominalKeySized? bundle · fuel')) · fuel')
              | .Alias inner =>
                polyTySized? bundle (nomArgs.map (nominalKeySized? bundle · fuel')) inner fuel'
              | .Opaque =>
                if adt.isUnsafeCell || adt.isUnsafePinned then
                  nomArgs[0]?.bind (nominalKeySized? bundle · fuel')
                else none
  termination_by structural fuel

  private def polyTySized? (bundle : PolyBundle) (argSized? : List (Option Bool))
      (id : PolyTyId) (fuel : Nat) : Option Bool :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      if h : id < bundle.polyTypes.size then
        match bundle.polyTypes[id] with
        | .Int _ | .Bool | .Char | .RawByte | .Never | .FnDef | .FnPtr
        | .Ref _ _ | .Box _ _ | .RawPtr _ | .Array _ _ | .PtrMetadata _
        | .DynMetadata _ | .VTablePtr _ => some true
        | .Slice _ | .DynTrait .. => some false
        | .Pattern base _ => polyTySized? bundle argSized? base fuel'
        | .TypeVar depth vid =>
          if depth == 0 then argSized?.getD vid none else none
        | .Unsupported msg =>
          if msg.startsWith "out-of-scope: float:" ||
              msg.startsWith "out-of-scope: abi:" ||
              msg.startsWith "out-of-scope: c-variadic:" then
            some true
          else none
        | .Adt declId subTArgs _ _ =>
          match bundle.adts.find? (·.id == declId) with
          | none => none
          | some adt =>
            if adt.isBox || adt.isPhantomData || adt.isPhantomPinned || adt.isGlobalAlloc then
              some true
            else
              let subSized := subTArgs.map (polyTySized? bundle argSized? · fuel')
              match adt.ptrMetadata with
              | some .None => some true
              | some .Length | some (.VTable _) => some false
              | some (.InheritFrom inner) => polyTySized? bundle subSized inner fuel'
              | none =>
                match adt.kind with
                | .Union _ | .Enum _ => some true
                | .Struct [] => some true
                | .Struct fs => fs.getLast?.bind (polyTySized? bundle subSized · fuel')
                | .Alias inner => polyTySized? bundle subSized inner fuel'
                | .Opaque =>
                  if adt.isUnsafeCell || adt.isUnsafePinned then
                    subTArgs[0]?.bind (polyTySized? bundle argSized? · fuel')
                  else none
        | .TraitType .. => none
      else none
  termination_by structural fuel
end

private def evalTriRule (rule : PolyUnpinRule) (argTris : List MarkerTri)
    (argSized? : List (Option Bool)) (kind : MarkerTraitKind)
    (structTri : Option Bool) : Option Bool :=
  match rule with
  | .Always b => some b
  | .Structural => structTri
  | .Unknown => none
  | .IfTypeVars markerVars sizedVars isNeg =>
    let sizedOk? : Option Bool :=
      if sizedVars.any (fun v => argSized?.getD v none == some false) then some false
      else if sizedVars.all (fun v => argSized?.getD v none == some true) then some true
      else none
    match sizedOk? with
    | none => none
    | some false =>
      if !isNeg then some false else structTri
    | some true =>
      if !isNeg then
        if markerVars.any (fun v => (argTris.getD v .allNone).get kind == some false) then
          some false
        else if markerVars.all (fun v => (argTris.getD v .allNone).get kind == some true) then
          some true
        else none
      else
        if markerVars.all (fun v => (argTris.getD v .allNone).get kind == some true) then
          some false
        else if markerVars.any (fun v => (argTris.getD v .allNone).get kind == some false) then
          structTri
        else if structTri == some false then
          some false
        else none

private def PolyUnpinRule.isAlways : PolyUnpinRule → Bool
  | .Always _ => true
  | _ => false

private def evalNominalRuleExact (rule : PolyUnpinRule) (argExacts : List MarkerExact)
    (argSized? : List (Option Bool)) (kind : MarkerTraitKind) (structEx : Bool) : Bool :=
  match rule with
  | .Always _ => true
  | .IfTypeVars mvs sizedVars isNeg =>
    if sizedVars.any (fun v => argSized?.getD v none == some false) then
      if isNeg then structEx else true
    else if sizedVars.all (fun v => argSized?.getD v none == some true) then
      let varsOk := mvs.all fun v => (argExacts.getD v .allFalse).get kind
      if isNeg then varsOk && structEx else varsOk
    else false
  | .Structural => structEx
  | .Unknown => false

private def evalPolyNominalKeyWithNomArgs (bundle : PolyBundle) (nomArgs : List NominalTyKey)
    (id : PolyTyId) (fuel : Nat) (argConsts : List Int := []) : NominalTyKey :=
  match fuel with
  | 0 => .unknown
  | fuel' + 1 =>
    match bundle.polyTypes[id]? with
    | none => .unknown
    | some d =>
      match d with
      | .Int it => .int it
      | .Bool => .bool
      | .Char => .char
      | .RawByte => .rawByte
      | .Never => .never
      | .Ref m p => .ref m (evalPolyNominalKeyWithNomArgs bundle nomArgs p fuel' argConsts)
      | .Box p none => .box (evalPolyNominalKeyWithNomArgs bundle nomArgs p fuel' argConsts) none
      | .Box p (some a) =>
        .box (evalPolyNominalKeyWithNomArgs bundle nomArgs p fuel' argConsts)
          (some (evalPolyNominalKeyWithNomArgs bundle nomArgs a fuel' argConsts))
      | .DynMetadata p => .dynMetadata (evalPolyNominalKeyWithNomArgs bundle nomArgs p fuel' argConsts)
      | .Array elem (.Int n _) =>
        .array (evalPolyNominalKeyWithNomArgs bundle nomArgs elem fuel' argConsts) n
      | .Array elem (.Var 0 vid) =>
        match argConsts[vid]? with
        | some n => .array (evalPolyNominalKeyWithNomArgs bundle nomArgs elem fuel' argConsts) n
        | none => .unknown
      | .Slice elem => .slice (evalPolyNominalKeyWithNomArgs bundle nomArgs elem fuel' argConsts)
      | .Pattern base patOpt =>
        match patOpt with
        | some .PatternedPtrNonNull =>
          match bundle.polyTypes[base]? with
          | some (.RawPtr pt) => .nonNull (evalPolyNominalKeyWithNomArgs bundle nomArgs pt fuel' argConsts)
          | _ => .pattern (evalPolyNominalKeyWithNomArgs bundle nomArgs base fuel' argConsts) patOpt
        | _ => .pattern (evalPolyNominalKeyWithNomArgs bundle nomArgs base fuel' argConsts) patOpt
      | .TypeVar 0 vid => nomArgs.getD vid .unknown
      | .Adt declId tArgs cArgs _ =>
        match cArgs.mapM (fun | .Int v _ => some v | .Var 0 vid => argConsts[vid]? | _ => none) with
        | some cs => .adt declId (tArgs.map (evalPolyNominalKeyWithNomArgs bundle nomArgs · fuel' argConsts)) cs
        | none => .unknown
      | _ => .unknown

private abbrev SemMarkerVisitKey := Nat × List MarkerTri × List (Option Bool) × List Int

/-- Explicit user `impl<T: Marker> [!]Marker for Adt<T>` rules are inductive in `rustc`
    (matching `LLBC/Import/Oracle.lean:1732`), whereas built-in structural auto-trait derivation
    (`PhantomData`, `UnsafeCell`, `Box`, `.Structural`) is coinductive. -/
private def hasCustomMarkerVars (adt : PolyAdtDecl) : Bool :=
  if adt.isPhantomData || adt.isUnsafeCell || adt.isBox || adt.isPhantomPinned || adt.isUnsafePinned then
    false
  else
    let hasMvs : PolyUnpinRule → Bool
      | .IfTypeVars mvs _ _ => !mvs.isEmpty
      | _ => false
    hasMvs adt.freezeRule || hasMvs adt.unpinRule || hasMvs adt.unsafeUnpinRule

private def cycleRuleVal (rule : PolyUnpinRule) (argTris : List MarkerTri)
    (argSized? : List (Option Bool)) (kind : MarkerTraitKind) (isOpaque : Bool) : Option Bool :=
  evalTriRule rule argTris argSized? kind (if isOpaque then none else some true)

mutual
  private def nominalKeyStructuralMarkerTri (bundle : PolyBundle) (k : NominalTyKey)
      (visited : List SemMarkerVisitKey) (fuel : Nat) : MarkerTri :=
    match fuel with
    | 0 => .allNone
    | fuel' + 1 =>
      match k with
      | .int _ | .bool | .char | .rawByte | .never
      | .ref _ _ | .box _ none | .nonNull _ | .dynMetadata _ | .ptrMetadata _ => .allTrue
      | .box _ (some alloc) =>
        nominalKeyStructuralMarkerTri bundle alloc visited fuel'
      | .array elem _ | .slice elem | .pattern elem _ =>
        nominalKeyStructuralMarkerTri bundle elem visited fuel'
      | .adt declId nomArgs cArgs =>
        match bundle.adts.find? (·.id == declId) with
        | none => .allNone
        | some fAdt =>
          let argVis := if hasCustomMarkerVars fAdt then [] else visited
          let argTris := nomArgs.map (nominalKeyStructuralMarkerTri bundle · argVis fuel')
          let argSized? := nomArgs.map (nominalKeySized? bundle · 16)
          adtStructuralMarkerTri bundle fAdt cArgs argTris argSized? visited true fuel'
      | .unknown => .allNone

  private def adtStructuralMarkerTri (bundle : PolyBundle) (fAdt : PolyAdtDecl)
      (cArgs : List Int) (argTris : List MarkerTri) (argSized? : List (Option Bool))
      (visited : List SemMarkerVisitKey) (allowVisit : Bool)
      (fuel : Nat) : MarkerTri :=
    match fuel with
    | 0 => .allNone
    | fuel' + 1 =>
      if fAdt.isPhantomPinned then ⟨some true, some false, some false⟩
      else if fAdt.isUnsafePinned then ⟨some false, some false, some false⟩
      else if fAdt.isBox then
        if argTris.length ≤ 1 then .allTrue
        else argTris.getD 1 .allTrue
      else if fAdt.isPhantomData then
        let t0 := argTris.getD 0 .allTrue
        ⟨some true, t0.unpin, some true⟩
      else if fAdt.isUnsafeCell then
        let t0 := argTris.getD 0 .allNone
        ⟨some false, t0.unpin, t0.unsafeUnpin⟩
      else
        let isOpaque := fAdt.kind == .Opaque
        let visitKey : SemMarkerVisitKey := (fAdt.id, argTris, argSized?, cArgs)
        if allowVisit && visited.contains visitKey then
          ⟨cycleRuleVal fAdt.freezeRule argTris argSized? .freeze isOpaque,
           cycleRuleVal fAdt.unpinRule argTris argSized? .unpin isOpaque,
           cycleRuleVal fAdt.unsafeUnpinRule argTris argSized? .unsafeUnpin isOpaque⟩
        else
          let visited' := if allowVisit then visitKey :: visited else visited
          match fAdt.kind with
          | .Alias inner =>
            polyTyStructuralMarkerTri bundle cArgs argTris argSized? visited' inner fuel'
          | _ =>
            let structTri : MarkerTri := match fAdt.kind with
              | .Struct fs | .Union fs =>
                fs.foldl (fun acc fid =>
                  acc.conj (polyTyStructuralMarkerTri bundle cArgs argTris argSized? visited' fid fuel')) .allTrue
              | .Enum vs =>
                vs.foldl (fun acc (_, _, fs) =>
                  fs.foldl (fun a fid =>
                    a.conj (polyTyStructuralMarkerTri bundle cArgs argTris argSized? visited' fid fuel')) acc) .allTrue
              | .Opaque | .Alias _ => .allNone
            ⟨evalTriRule fAdt.freezeRule argTris argSized? .freeze structTri.freeze,
             evalTriRule fAdt.unpinRule argTris argSized? .unpin structTri.unpin,
             evalTriRule fAdt.unsafeUnpinRule argTris argSized? .unsafeUnpin structTri.unsafeUnpin⟩

  private def polyTyStructuralMarkerTri (bundle : PolyBundle)
      (argConsts : List Int) (argTris : List MarkerTri) (argSized? : List (Option Bool))
      (visited : List SemMarkerVisitKey)
      (id : PolyTyId) (fuel : Nat) : MarkerTri :=
    match fuel with
    | 0 => .allNone
    | fuel' + 1 =>
      if h : id < bundle.polyTypes.size then
        match bundle.polyTypes[id] with
        | .Int _ | .Bool | .Char | .RawByte | .Never | .FnDef | .FnPtr
        | .Ref _ _ | .Box _ none | .RawPtr _ | .PtrMetadata _ | .DynMetadata _
        | .VTablePtr _ => .allTrue
        | .DynTrait _ _ isFreeze isUnpin _ =>
          let (rawU, rawUU) := match bundle.dynExtraMarkers.find? (·.1 == id) with
            | some (_, u, uu) => (u, uu)
            | none => (isUnpin, isUnpin)
          ⟨some isFreeze, some rawU, some rawUU⟩
        | .Box _ (some allocId) =>
          polyTyStructuralMarkerTri bundle argConsts argTris argSized? visited allocId fuel'
        | .Array elem _ | .Slice elem | .Pattern elem _ =>
          polyTyStructuralMarkerTri bundle argConsts argTris argSized? visited elem fuel'
        | .Unsupported msg =>
          if msg.startsWith "out-of-scope: float:" ||
              msg.startsWith "out-of-scope: abi:" ||
              msg.startsWith "out-of-scope: c-variadic:" then
            .allTrue
          else .allNone
        | .TraitType .. => .allNone
        | .TypeVar depth vid =>
          if depth != 0 then .allNone
          else argTris.getD vid .allNone
        | .Adt subId subTArgs subCArgs _ =>
          match bundle.adts.find? (·.id == subId) with
          | none => .allNone
          | some subAdt =>
            let argVis := if hasCustomMarkerVars subAdt then [] else visited
            let subArgTris := subTArgs.map (polyTyStructuralMarkerTri bundle argConsts argTris argSized? argVis · fuel')
            let subArgSized? := subTArgs.map (polyTySized? bundle argSized? · 16)
            match subCArgs.mapM (fun | .Int v _ => some v | .Var 0 vid => argConsts[vid]? | _ => none) with
            | some sc =>
              adtStructuralMarkerTri bundle subAdt sc subArgTris subArgSized? visited true fuel'
            | none =>
              adtStructuralMarkerTri bundle subAdt [] subArgTris subArgSized? visited false fuel'
      else .allNone
end

mutual
  private def nominalKeyMarkerExactAux (bundle : PolyBundle) (k : NominalTyKey)
      (rt? : Option ResolvedTy) (ty? : Option Ty) (allowPointeeOnly : Bool)
      (visited : List (Nat × List NominalTyKey × List Int)) (fuel : Nat) : MarkerExact :=
    match fuel with
    | 0 => .allFalse
    | fuel' + 1 =>
      match k with
      | .int _ | .bool | .char | .rawByte | .never
      | .ref _ _ | .box _ none | .nonNull _ | .dynMetadata _ | .ptrMetadata _ => .allTrue
      | .box _ (some alloc) =>
        nominalKeyMarkerExactAux bundle alloc none none allowPointeeOnly visited fuel'
      | .array elem _ =>
        let elemTy? := match ty? with | some (.Array e _) => some e | _ => none
        nominalKeyMarkerExactAux bundle elem none elemTy? allowPointeeOnly visited fuel'
      | .slice elem =>
        let elemTy? := match ty? with | some (.Slice e) => some e | _ => none
        nominalKeyMarkerExactAux bundle elem none elemTy? allowPointeeOnly visited fuel'
      | .pattern elem _ =>
        let elemTy? := match ty? with
          | some (.PatternedPrim e _) => some e
          | some t => some t
          | none => none
        nominalKeyMarkerExactAux bundle elem none elemTy? allowPointeeOnly visited fuel'
      | .adt declId nomArgs cArgs =>
        match bundle.adts.find? (·.id == declId) with
        | none => .allFalse
        | some fAdt =>
          if fAdt.isPhantomPinned || fAdt.isUnsafePinned then .allTrue
          else if fAdt.isBox then
            if nomArgs.length ≤ 1 then .allTrue
            else match nomArgs[1]? with
              | some alloc => nominalKeyMarkerExactAux bundle alloc none none allowPointeeOnly visited fuel'
              | none => .allTrue
          else if fAdt.isPhantomData then
            let e0 := match nomArgs[0]? with
              | some arg0 => nominalKeyMarkerExactAux bundle arg0 none none allowPointeeOnly visited fuel'
              | none => .allTrue
            ⟨true, e0.unpin, true⟩
          else
            let keyMatches := bundle.oracle.entries.filter fun e =>
              e.declId == declId &&
              e.constArgs == cArgs &&
              (if nomArgs.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == nomArgs)
            if !keyMatches.isEmpty then
              match rt? with
              | some rt =>
                let rtMatches := keyMatches.filter fun e =>
                  e.monoTy == rt.ty &&
                  e.pointeeInfo == some rt.pointee &&
                  e.rawUnpin?.getD rt.pointee.unpin == rt.isRawUnpin &&
                  e.rawUnsafeUnpin?.getD rt.pointee.unpin == rt.isRawUnsafeUnpin
                if rtMatches.isEmpty then .allFalse
                else
                  let oracleEx : MarkerExact := rtMatches.foldl (fun acc e => acc.and ⟨e.isFreezeExact, e.isUnpinExact, e.isUnsafeUnpinExact⟩) .allTrue
                  let structEx := (nominalKeyStructuralMarkerTri bundle k [] (max 32 (fuel * 2))).toExact
                  oracleEx.or structEx
              | none =>
                let oracleEx : MarkerExact := keyMatches.foldl (fun acc e => acc.and ⟨e.isFreezeExact, e.isUnpinExact, e.isUnsafeUnpinExact⟩) .allTrue
                let structEx := (nominalKeyStructuralMarkerTri bundle k [] (max 32 (fuel * 2))).toExact
                oracleEx.or structEx
            else
              let structEx := (nominalKeyStructuralMarkerTri bundle k [] (max 32 (fuel * 2))).toExact
              let recEx : MarkerExact :=
                if fAdt.kind == .Opaque && !fAdt.isUnsafeCell && !fAdt.isUnsafePinned then
                  ⟨fAdt.freezeRule.isAlways, fAdt.unpinRule.isAlways, fAdt.unsafeUnpinRule.isAlways⟩
                else if fAdt.isUnsafeCell && fAdt.kind == .Opaque then
                  let e0 := match nomArgs[0]? with
                    | some a => nominalKeyMarkerExactAux bundle a none none allowPointeeOnly visited fuel'
                    | none => .allFalse
                  ⟨true, e0.unpin, e0.unsafeUnpin⟩
                else if nomArgs.all NominalTyKey.isConcrete &&
                    visited.any (fun p => p.1 == declId && p.2.1 == nomArgs && p.2.2 == cArgs) then
                  ⟨fAdt.freezeRule != .Unknown, fAdt.unpinRule != .Unknown, fAdt.unsafeUnpinRule != .Unknown⟩
                else
                  let visited' :=
                    if nomArgs.all NominalTyKey.isConcrete then (declId, nomArgs, cArgs) :: visited
                    else visited
                  let argExacts := nomArgs.map (nominalKeyMarkerExactAux bundle · none none allowPointeeOnly visited' fuel')
                  let argSized? := nomArgs.map (nominalKeySized? bundle · 16)
                  let fieldEx : MarkerExact := match fAdt.kind with
                    | .Struct fs | .Union fs =>
                      fs.foldl (fun acc fid =>
                        acc.and (polyTyStructuralMarkerExact bundle nomArgs cArgs argExacts argSized? allowPointeeOnly visited' fid fuel')) .allTrue
                    | .Enum vs =>
                      vs.foldl (fun acc (_, _, fs) =>
                        fs.foldl (fun a fid =>
                          a.and (polyTyStructuralMarkerExact bundle nomArgs cArgs argExacts argSized? allowPointeeOnly visited' fid fuel')) acc) .allTrue
                    | .Alias inner =>
                      polyTyStructuralMarkerExact bundle nomArgs cArgs argExacts argSized? allowPointeeOnly visited' inner fuel'
                    | .Opaque => .allFalse
                  ⟨evalNominalRuleExact fAdt.freezeRule argExacts argSized? .freeze fieldEx.freeze,
                   evalNominalRuleExact fAdt.unpinRule argExacts argSized? .unpin fieldEx.unpin,
                   evalNominalRuleExact fAdt.unsafeUnpinRule argExacts argSized? .unsafeUnpin fieldEx.unsafeUnpin⟩
              recEx.or structEx
      | .unknown =>
        if (rt?.map (·.isPointeeOnly)).getD false then .allFalse
        else match ty? with
        | some t => if tyIsConcreteMarkerExact t then .allTrue else .allFalse
        | none => .allFalse

  private def polyTyStructuralMarkerExact (bundle : PolyBundle)
      (argNomKeys : List NominalTyKey) (argConsts : List Int)
      (argExacts : List MarkerExact) (argSized? : List (Option Bool))
      (allowPointeeOnly : Bool) (visitedKeys : List (Nat × List NominalTyKey × List Int))
      (id : PolyTyId) (fuel : Nat) : MarkerExact :=
    match fuel with
    | 0 => .allFalse
    | fuel' + 1 =>
      if h : id < bundle.polyTypes.size then
        match bundle.polyTypes[id] with
        | .Int _ | .Bool | .Char | .RawByte | .Never | .FnDef | .FnPtr
        | .Ref _ _ | .Box _ none | .RawPtr _ | .PtrMetadata _ | .DynMetadata _
        | .VTablePtr _ | .DynTrait .. => .allTrue
        | .Box _ (some allocId) =>
          polyTyStructuralMarkerExact bundle argNomKeys argConsts argExacts argSized? allowPointeeOnly visitedKeys allocId fuel'
        | .Array elem _ | .Slice elem | .Pattern elem _ =>
          polyTyStructuralMarkerExact bundle argNomKeys argConsts argExacts argSized? allowPointeeOnly visitedKeys elem fuel'
        | .Unsupported msg =>
          if msg.startsWith "out-of-scope: float:" ||
              msg.startsWith "out-of-scope: abi:" ||
              msg.startsWith "out-of-scope: c-variadic:" then
            .allTrue
          else .allFalse
        | .TraitType .. => .allFalse
        | .TypeVar depth vid =>
          if depth != 0 then .allFalse
          else argExacts.getD vid .allFalse
        | .Adt subId subTArgs subCArgs _ =>
          match bundle.adts.find? (·.id == subId) with
          | none => .allFalse
          | some subAdt =>
            if subAdt.isPhantomPinned || subAdt.isUnsafePinned then .allTrue
            else if subAdt.isBox then
              if subTArgs.length ≤ 1 then .allTrue
              else match subTArgs[1]? with
                | some a => polyTyStructuralMarkerExact bundle argNomKeys argConsts argExacts argSized? allowPointeeOnly visitedKeys a fuel'
                | none => .allTrue
            else if subAdt.isPhantomData then
              let e0 := match subTArgs[0]? with
                | some a => polyTyStructuralMarkerExact bundle argNomKeys argConsts argExacts argSized? allowPointeeOnly visitedKeys a fuel'
                | none => .allTrue
              ⟨true, e0.unpin, true⟩
            else
              let subNomArgs := subTArgs.map (evalPolyNominalKeyWithNomArgs bundle argNomKeys · fuel' argConsts)
              let subConstVals? : Option (List Int) :=
                subCArgs.mapM (fun | .Int v _ => some v | .Var 0 vid => argConsts[vid]? | _ => none)
              let structEx : MarkerExact := match subConstVals? with
                | some sc => (nominalKeyStructuralMarkerTri bundle (.adt subId subNomArgs sc) [] (max 32 (fuel * 2))).toExact
                | none => .allFalse
              let keyMatches : List OracleEntry := match subConstVals? with
                | some sc =>
                  bundle.oracle.entries.filter fun e =>
                    e.declId == subId &&
                    e.constArgs == sc &&
                    (if subNomArgs.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == subNomArgs)
                | none => []
              if !keyMatches.isEmpty then
                let oracleEx : MarkerExact := keyMatches.foldl (fun acc e => acc.and ⟨e.isFreezeExact, e.isUnpinExact, e.isUnsafeUnpinExact⟩) .allTrue
                oracleEx.or structEx
              else
                let recEx : MarkerExact :=
                  if subAdt.kind == .Opaque && !subAdt.isUnsafeCell && !subAdt.isUnsafePinned then
                    ⟨subAdt.freezeRule.isAlways, subAdt.unpinRule.isAlways, subAdt.unsafeUnpinRule.isAlways⟩
                  else if subAdt.isUnsafeCell && subAdt.kind == .Opaque then
                    let e0 := match subTArgs[0]? with
                      | some a => polyTyStructuralMarkerExact bundle argNomKeys argConsts argExacts argSized? allowPointeeOnly visitedKeys a fuel'
                      | none => .allFalse
                    ⟨true, e0.unpin, e0.unsafeUnpin⟩
                  else if (match subConstVals? with
                      | some sc => subNomArgs.all NominalTyKey.isConcrete &&
                          visitedKeys.any (fun p => p.1 == subId && p.2.1 == subNomArgs && p.2.2 == sc)
                      | none => false) then
                    ⟨subAdt.freezeRule != .Unknown, subAdt.unpinRule != .Unknown, subAdt.unsafeUnpinRule != .Unknown⟩
                  else
                    let subArgExacts := subTArgs.map (polyTyStructuralMarkerExact bundle argNomKeys argConsts argExacts argSized? allowPointeeOnly visitedKeys · fuel')
                    let subArgSized? := subTArgs.map (polyTySized? bundle argSized? · 16)
                    let (subConsts, visitedKeys') := match subConstVals? with
                      | some sc =>
                        (sc, if subNomArgs.all NominalTyKey.isConcrete then (subId, subNomArgs, sc) :: visitedKeys else visitedKeys)
                      | none => ([], visitedKeys)
                    let fieldEx : MarkerExact := match subAdt.kind with
                      | .Struct fs | .Union fs =>
                        fs.foldl (fun acc fid =>
                          acc.and (polyTyStructuralMarkerExact bundle subNomArgs subConsts subArgExacts subArgSized? allowPointeeOnly visitedKeys' fid fuel')) .allTrue
                      | .Enum vs =>
                        vs.foldl (fun acc (_, _, fs) =>
                          fs.foldl (fun a fid =>
                            a.and (polyTyStructuralMarkerExact bundle subNomArgs subConsts subArgExacts subArgSized? allowPointeeOnly visitedKeys' fid fuel')) acc) .allTrue
                      | .Alias inner =>
                        polyTyStructuralMarkerExact bundle subNomArgs subConsts subArgExacts subArgSized? allowPointeeOnly visitedKeys' inner fuel'
                      | .Opaque => .allFalse
                    ⟨evalNominalRuleExact subAdt.freezeRule subArgExacts subArgSized? .freeze fieldEx.freeze,
                     evalNominalRuleExact subAdt.unpinRule subArgExacts subArgSized? .unpin fieldEx.unpin,
                     evalNominalRuleExact subAdt.unsafeUnpinRule subArgExacts subArgSized? .unsafeUnpin fieldEx.unsafeUnpin⟩
                recEx.or structEx
      else .allFalse
end

private def nominalKeyMarkerExact (bundle : PolyBundle) (k : NominalTyKey)
    (rt? : Option ResolvedTy := none) (allowPointeeOnly : Bool := false) (fuel : Nat := 16) : MarkerExact :=
  nominalKeyMarkerExactAux bundle k rt? (rt?.map (·.ty)) allowPointeeOnly [] fuel

private def entryVarMarkerExact (bundle : PolyBundle) (env : MonoEnv) (vid : Nat)
    (allowPointeeOnly : Bool := false) : MarkerExact :=
  match env.tyArgs[vid]? with
  | some rt => nominalKeyMarkerExact bundle rt.nominalKey (some rt) allowPointeeOnly
  | none => .allFalse

private def evalNicheConstIntLocal? (ne : NicheEnv) (c : PolyConst) (fuel : Nat := 16) : Option Int :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match c with
    | .Bool b => some (if b then 1 else 0)
    | .Int v _ => some v
    | .Var 0 vid =>
      match ne with
      | .mk _ cVals _ _ =>
        match cVals[vid]? with
        | some (.resolved n) => some n
        | some (.closure inner pEnv) => evalNicheConstIntLocal? pEnv inner fuel'
        | none => none
    | _ => none

private def polyTyNicheSized? (bundle : PolyBundle) (ne : NicheEnv)
    (id : PolyTyId) (fuel : Nat := 16) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if h : id < bundle.polyTypes.size then
      match bundle.polyTypes[id] with
      | .Int _ | .Bool | .Char | .RawByte | .Never | .FnDef | .FnPtr
      | .Ref _ _ | .Box _ _ | .RawPtr _ | .Array _ _ | .PtrMetadata _
      | .DynMetadata _ | .VTablePtr _ => some true
      | .Slice _ | .DynTrait .. => some false
      | .Pattern base _ => polyTyNicheSized? bundle ne base fuel'
      | .Unsupported msg =>
        if msg.startsWith "out-of-scope: float:" ||
            msg.startsWith "out-of-scope: abi:" ||
            msg.startsWith "out-of-scope: c-variadic:" then
          some true
        else none
      | .TypeVar depth vid =>
        if depth != 0 then none
        else match ne with
        | .mk tys _ _ _ =>
          match tys[vid]? with
          | some (.resolved rt) => some (rt.pointee.layout.metaKind == .None)
          | some (.closure subId subNe) => polyTyNicheSized? bundle subNe subId fuel'
          | none => none
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        match resolveNicheTraitRef bundle ne trId fuel' with
        | some (.polyImpl implId tArgs cArgs trArgs pEnv) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.types.find? (fun p => p.1 == assocId) with
            | some (_, assocPolyTy) =>
              let subEnv : NicheEnv := .mk
                (tArgs.map (.closure · pEnv) ++ extraTys.map (.closure · ne))
                (cArgs.map (.closure · pEnv) ++ extraConsts.map (.closure · ne))
                (trArgs.map (.closure · pEnv) ++ extraTrs.map (.closure · ne))
                none
              polyTyNicheSized? bundle subEnv assocPolyTy fuel'
            | none => none
          | none => none
        | some (.polyBuiltin assocs _ pointeeSelfTy? pEnv) =>
          match assocs.find? (fun p => p.1 == assocId) with
          | some (_, assocPolyTy) => polyTyNicheSized? bundle pEnv assocPolyTy fuel'
          | none => if assocId == 0 && pointeeSelfTy?.isSome then some true else none
        | some (.resolved (.Impl implId implTys implConsts implTrs)) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.types.find? (fun p => p.1 == assocId) with
            | some (_, assocPolyTy) =>
              let subEnv : NicheEnv := .mk
                (implTys.map .resolved ++ extraTys.map (.closure · ne))
                (implConsts.map .resolved ++ extraConsts.map (.closure · ne))
                (implTrs.map .resolved ++ extraTrs.map (.closure · ne))
                none
              polyTyNicheSized? bundle subEnv assocPolyTy fuel'
            | none => none
          | none => none
        | some (.resolved (.Builtin _ assocTypes _)) =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) => some (r.pointee.layout.metaKind == .None)
          | none => none
        | some (.resolved (.Dyn tid _ _ assocTypes _ superPath argKeys valKeys nonSelfArgKey?)) =>
          match lookupDynAssocWithArgs? ResolvedTy.beqExact assocTypes argKeys valKeys tid assocId superPath nonSelfArgKey? with
          | some r => some (r.pointee.layout.metaKind == .None)
          | none => none
        | _ => none
      | .Adt declId tArgs cArgs trArgs =>
        match bundle.adts.find? (·.id == declId) with
        | none => none
        | some adt =>
          if adt.isBox || adt.isPhantomData || adt.isPhantomPinned || adt.isGlobalAlloc then
            some true
          else
            let subNe := nicheEnvFromPoly tArgs cArgs trArgs ne
            match adt.ptrMetadata with
            | some .None => some true
            | some .Length | some (.VTable _) => some false
            | some (.InheritFrom inner) => polyTyNicheSized? bundle subNe inner fuel'
            | none =>
              match adt.kind with
              | .Union _ | .Enum _ => some true
              | .Struct [] => some true
              | .Struct fs => fs.getLast?.bind (polyTyNicheSized? bundle subNe · fuel')
              | .Alias inner => polyTyNicheSized? bundle subNe inner fuel'
              | .Opaque =>
                if adt.isUnsafeCell || adt.isUnsafePinned then
                  tArgs[0]?.bind (polyTyNicheSized? bundle ne · fuel')
                else none
    else none

private def polyTyNicheInhabited? (bundle : PolyBundle) (ne : NicheEnv)
    (visited : List Nat) (id : PolyTyId) (fuel : Nat := 24) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if h : id < bundle.polyTypes.size then
      match bundle.polyTypes[id] with
      | .Int _ | .Bool | .Char | .RawByte | .FnDef | .FnPtr | .RawPtr _
      | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _
      | .Slice _ | .DynTrait .. => some true
      | .Never => some false
      | .Ref _ pt | .Box pt none =>
        polyTyNicheInhabited? bundle ne visited pt fuel'
      | .Box pt (some allocId) =>
        conjTri (polyTyNicheInhabited? bundle ne visited pt fuel')
          (polyTyNicheInhabited? bundle ne visited allocId fuel')
      | .Array elem count =>
        match evalNicheConstIntLocal? ne count 16 with
        | some n =>
          if n == 0 then some true
          else if n > 0 then polyTyNicheInhabited? bundle ne visited elem fuel'
          else none
        | none =>
          if polyTyNicheInhabited? bundle ne visited elem fuel' == some true then some true
          else none
      | .Pattern base pat? =>
        match pat? with
        | none => polyTyNicheInhabited? bundle ne visited base fuel'
        | some .PatternedPtrNonNull => some true
        | some (.PatternedInt niches) =>
          match bundle.polyTypes[base]? with
          | some (.Int it) => some ((Ty.PatternedPrim (.Int it) (.PatternedInt niches)).isInhabited)
          | _ => none
      | .Unsupported msg =>
        if msg.startsWith "out-of-scope: float:" ||
            msg.startsWith "out-of-scope: abi:" ||
            msg.startsWith "out-of-scope: c-variadic:" then
          some true
        else none
      | .TypeVar depth vid =>
        if depth != 0 then none
        else match ne with
        | .mk tys _ _ _ =>
          match tys[vid]? with
          | some (.resolved rt) => some rt.pointee.inhabited
          | some (.closure subId subNe) => polyTyNicheInhabited? bundle subNe visited subId fuel'
          | none => none
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        match resolveNicheTraitRef bundle ne trId fuel' with
        | some (.polyImpl implId tArgs cArgs trArgs pEnv) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.types.find? (fun p => p.1 == assocId) with
            | some (_, assocPolyTy) =>
              let subEnv : NicheEnv := .mk
                (tArgs.map (.closure · pEnv) ++ extraTys.map (.closure · ne))
                (cArgs.map (.closure · pEnv) ++ extraConsts.map (.closure · ne))
                (trArgs.map (.closure · pEnv) ++ extraTrs.map (.closure · ne))
                none
              polyTyNicheInhabited? bundle subEnv visited assocPolyTy fuel'
            | none => none
          | none => none
        | some (.polyBuiltin assocs _ pointeeSelfTy? pEnv) =>
          match assocs.find? (fun p => p.1 == assocId) with
          | some (_, assocPolyTy) => polyTyNicheInhabited? bundle pEnv visited assocPolyTy fuel'
          | none => if assocId == 0 && pointeeSelfTy?.isSome then some true else none
        | some (.resolved (.Impl implId implTys implConsts implTrs)) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.types.find? (fun p => p.1 == assocId) with
            | some (_, assocPolyTy) =>
              let subEnv : NicheEnv := .mk
                (implTys.map .resolved ++ extraTys.map (.closure · ne))
                (implConsts.map .resolved ++ extraConsts.map (.closure · ne))
                (implTrs.map .resolved ++ extraTrs.map (.closure · ne))
                none
              polyTyNicheInhabited? bundle subEnv visited assocPolyTy fuel'
            | none => none
          | none => none
        | some (.resolved (.Builtin _ assocTypes _)) =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) => some r.pointee.inhabited
          | none => none
        | some (.resolved (.Dyn tid _ _ assocTypes _ superPath argKeys valKeys nonSelfArgKey?)) =>
          match lookupDynAssocWithArgs? ResolvedTy.beqExact assocTypes argKeys valKeys tid assocId superPath nonSelfArgKey? with
          | some r => some r.pointee.inhabited
          | none => none
        | _ => none
      | .Adt declId tArgs cArgs trArgs =>
        match bundle.adts.find? (·.id == declId) with
        | none => none
        | some adt =>
          if adt.isPhantomData || adt.isPhantomPinned || adt.isGlobalAlloc then
            some true
          else if adt.isBox then
            let pInh := match tArgs[0]? with
              | some p => polyTyNicheInhabited? bundle ne visited p fuel'
              | none => none
            let aInh :=
              if tArgs.length ≤ 1 then some true
              else match tArgs[1]? with
                | some a => polyTyNicheInhabited? bundle ne visited a fuel'
                | none => some true
            conjTri pInh aInh
          else if adt.isUnsafeCell || adt.isUnsafePinned then
            match tArgs[0]? with
            | some p => polyTyNicheInhabited? bundle ne visited p fuel'
            | none => none
          else if visited.contains declId then
            none
          else
            let visited' := declId :: visited
            let subNe := nicheEnvFromPoly tArgs cArgs trArgs ne
            match adt.kind with
            | .Union _ => some true
            | .Struct fs =>
              fs.foldl (fun acc fid => conjTri acc (polyTyNicheInhabited? bundle subNe visited' fid fuel')) (some true)
            | .Enum vs =>
              vs.foldl (fun acc (_, _, fs) =>
                let vInh := fs.foldl (fun a fid => conjTri a (polyTyNicheInhabited? bundle subNe visited' fid fuel')) (some true)
                disjTri acc vInh) (some false)
            | .Alias inner => polyTyNicheInhabited? bundle subNe visited' inner fuel'
            | .Opaque => none
    else none

private abbrev NicheMarkerVisitKey :=
  Nat × List MarkerTri × List (Option Bool) × List Int × List NominalTyKey

private def resolvedTyKnownMarkerTri (bundle : PolyBundle) (rt : ResolvedTy)
    (allowPointeeOnly : Bool := true) : MarkerTri :=
  let pureTri := nominalKeyStructuralMarkerTri bundle rt.nominalKey [] 32
  let ex := nominalKeyMarkerExact bundle rt.nominalKey (some rt) allowPointeeOnly
  ⟨pureTri.freeze <|> (if ex.freeze then some rt.pointee.freeze else none),
   pureTri.unpin <|> (if ex.unpin then some rt.isRawUnpin else none),
   pureTri.unsafeUnpin <|> (if ex.unsafeUnpin then some rt.isRawUnsafeUnpin else none)⟩

private def polyTyNicheMarkerTri (bundle : PolyBundle) (ne : NicheEnv)
    (visited : List NicheMarkerVisitKey) (id : PolyTyId) (fuel : Nat := 32) : MarkerTri :=
  match fuel with
  | 0 => .allNone
  | fuel' + 1 =>
    if h : id < bundle.polyTypes.size then
      match bundle.polyTypes[id] with
      | .Int _ | .Bool | .Char | .RawByte | .Never | .FnDef | .FnPtr
      | .Ref _ _ | .Box _ none | .RawPtr _ | .PtrMetadata _ | .DynMetadata _
      | .VTablePtr _ => .allTrue
      | .Box _ (some allocId) =>
        polyTyNicheMarkerTri bundle ne visited allocId fuel'
      | .Array elem _ | .Slice elem | .Pattern elem _ =>
        polyTyNicheMarkerTri bundle ne visited elem fuel'
      | .DynTrait _ _ isFreeze isUnpin _ =>
        let (rawU, rawUU) := match bundle.dynExtraMarkers.find? (·.1 == id) with
          | some (_, u, uu) => (u, uu)
          | none => (isUnpin, isUnpin)
        ⟨some isFreeze, some rawU, some rawUU⟩
      | .Unsupported msg =>
        if msg.startsWith "out-of-scope: float:" ||
            msg.startsWith "out-of-scope: abi:" ||
            msg.startsWith "out-of-scope: c-variadic:" then
          .allTrue
        else .allNone
      | .TypeVar depth vid =>
        if depth != 0 then .allNone
        else match ne with
        | .mk tys _ _ _ =>
          match tys[vid]? with
          | some (.resolved rt) => resolvedTyKnownMarkerTri bundle rt true
          | some (.closure subId subNe) =>
            polyTyNicheMarkerTri bundle subNe visited subId fuel'
          | none => .allNone
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        match resolveNicheTraitRef bundle ne trId fuel' with
        | some (.polyImpl implId tArgs cArgs trArgs pEnv) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.types.find? (fun p => p.1 == assocId) with
            | some (_, assocPolyTy) =>
              let subEnv : NicheEnv := .mk
                (tArgs.map (.closure · pEnv) ++ extraTys.map (.closure · ne))
                (cArgs.map (.closure · pEnv) ++ extraConsts.map (.closure · ne))
                (trArgs.map (.closure · pEnv) ++ extraTrs.map (.closure · ne))
                none
              polyTyNicheMarkerTri bundle subEnv visited assocPolyTy fuel'
            | none => .allNone
          | none => .allNone
        | some (.polyBuiltin assocs _ pointeeSelfTy? pEnv) =>
          match assocs.find? (fun p => p.1 == assocId) with
          | some (_, assocPolyTy) => polyTyNicheMarkerTri bundle pEnv visited assocPolyTy fuel'
          | none => if assocId == 0 && pointeeSelfTy?.isSome then .allTrue else .allNone
        | some (.resolved (.Impl implId implTys implConsts implTrs)) =>
          match bundle.traitImpls.find? (·.id == implId) with
          | some timpl =>
            match timpl.types.find? (fun p => p.1 == assocId) with
            | some (_, assocPolyTy) =>
              let subEnv : NicheEnv := .mk
                (implTys.map .resolved ++ extraTys.map (.closure · ne))
                (implConsts.map .resolved ++ extraConsts.map (.closure · ne))
                (implTrs.map .resolved ++ extraTrs.map (.closure · ne))
                none
              polyTyNicheMarkerTri bundle subEnv visited assocPolyTy fuel'
            | none => .allNone
          | none => .allNone
        | some (.resolved (.Builtin _ assocTypes _)) =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) => resolvedTyKnownMarkerTri bundle r true
          | none => .allNone
        | some (.resolved (.Dyn tid _ _ assocTypes _ superPath argKeys valKeys nonSelfArgKey?)) =>
          match lookupDynAssocWithArgs? ResolvedTy.beqExact assocTypes argKeys valKeys tid assocId superPath nonSelfArgKey? with
          | some r => resolvedTyKnownMarkerTri bundle r true
          | none => .allNone
        | _ => .allNone
      | .Adt declId tArgs cArgs trArgs =>
        match bundle.adts.find? (·.id == declId) with
        | none => .allNone
        | some fAdt =>
          if fAdt.isPhantomPinned then ⟨some true, some false, some false⟩
          else if fAdt.isUnsafePinned then ⟨some false, some false, some false⟩
          else if fAdt.isBox then
            if tArgs.length ≤ 1 then .allTrue
            else match tArgs[1]? with
              | some a => polyTyNicheMarkerTri bundle ne visited a fuel'
              | none => .allTrue
          else if fAdt.isPhantomData then
            let t0 := match tArgs[0]? with
              | some a => polyTyNicheMarkerTri bundle ne visited a fuel'
              | none => .allTrue
            ⟨some true, t0.unpin, some true⟩
          else if fAdt.isUnsafeCell then
            let t0 := match tArgs[0]? with
              | some a => polyTyNicheMarkerTri bundle ne visited a fuel'
              | none => .allNone
            ⟨some false, t0.unpin, t0.unsafeUnpin⟩
          else
            let argVis := if hasCustomMarkerVars fAdt then [] else visited
            let argTris := tArgs.map (polyTyNicheMarkerTri bundle ne argVis · fuel')
            let argSized? := tArgs.map (polyTyNicheSized? bundle ne · 16)
            let cArgs? := cArgs.mapM (evalNicheConstIntLocal? ne · 16)
            let projectsClause := (List.range fAdt.numTraitClauses).any fun i =>
              adtClauseProjects bundle fAdt i [(fAdt.id, i)] 16
            let nomArgs := if projectsClause then tArgs.map (evalNicheNominalTyKey bundle ne · 16) else []
            let canVisit := cArgs?.isSome && (!projectsClause || nomArgs.all NominalTyKey.isConcrete)
            let visitKey : NicheMarkerVisitKey := (fAdt.id, argTris, argSized?, cArgs?.getD [], nomArgs)
            let isOpaque := fAdt.kind == .Opaque
            if canVisit && visited.contains visitKey then
              ⟨cycleRuleVal fAdt.freezeRule argTris argSized? .freeze isOpaque,
               cycleRuleVal fAdt.unpinRule argTris argSized? .unpin isOpaque,
               cycleRuleVal fAdt.unsafeUnpinRule argTris argSized? .unsafeUnpin isOpaque⟩
            else
              let visited' := if canVisit then visitKey :: visited else visited
              let subNe := nicheEnvFromPoly tArgs cArgs trArgs ne
              match fAdt.kind with
              | .Alias inner =>
                polyTyNicheMarkerTri bundle subNe visited' inner fuel'
              | _ =>
                let structTri : MarkerTri := match fAdt.kind with
                  | .Struct fs | .Union fs =>
                    fs.foldl (fun acc fid =>
                      acc.conj (polyTyNicheMarkerTri bundle subNe visited' fid fuel')) .allTrue
                  | .Enum vs =>
                    vs.foldl (fun acc (_, _, fs) =>
                      fs.foldl (fun a fid =>
                        a.conj (polyTyNicheMarkerTri bundle subNe visited' fid fuel')) acc) .allTrue
                  | .Opaque | .Alias _ => .allNone
                ⟨evalTriRule fAdt.freezeRule argTris argSized? .freeze structTri.freeze,
                 evalTriRule fAdt.unpinRule argTris argSized? .unpin structTri.unpin,
                 evalTriRule fAdt.unsafeUnpinRule argTris argSized? .unsafeUnpin structTri.unsafeUnpin⟩
    else .allNone

/-- Coinductive (greatest-fixed-point) 3-valued marker evaluation of `adt` under `env`,
    combining 100% oracle-free `adtStructuralMarkerTri` with `NicheEnv` `.TraitType`-aware
    `polyTyNicheMarkerTri` (`R40C-H1`, `R40C-H5`). -/
private def entryCoindMarkerTri (bundle : PolyBundle) (adt : PolyAdtDecl)
    (env : MonoEnv) (pointeeOnly : Bool) : MarkerTri :=
  if adt.isPhantomPinned then ⟨some true, some false, some false⟩
  else if adt.isUnsafePinned then ⟨some false, some false, some false⟩
  else if adt.isBox then
    if env.tyArgs.length ≤ 1 then .allTrue
    else match env.tyArgs[1]? with
      | some ra => resolvedTyKnownMarkerTri bundle ra pointeeOnly
      | none => .allTrue
  else
    let argTris : List MarkerTri := (List.range adt.numTypeVars).map fun vid =>
      match env.tyArgs[vid]? with
      | some rt => resolvedTyKnownMarkerTri bundle rt pointeeOnly
      | none => .allNone
    let argSized? : List (Option Bool) := (List.range adt.numTypeVars).map fun vid =>
      env.tyArgs[vid]?.map fun rt => rt.pointee.layout.metaKind == .None
    let pureAdtTri := adtStructuralMarkerTri bundle adt env.constArgs argTris argSized? [] true 32
    let nicheAdtTri : MarkerTri :=
      if adt.isPhantomData then
        let t0 := argTris.getD 0 .allTrue
        ⟨some true, t0.unpin, some true⟩
      else if adt.isUnsafeCell then
        let t0 := argTris.getD 0 .allNone
        ⟨some false, t0.unpin, t0.unsafeUnpin⟩
      else
        let ne := nicheEnvOfMono env
        let projectsClause := (List.range adt.numTraitClauses).any fun i =>
          adtClauseProjects bundle adt i [(adt.id, i)] 16
        let nomArgs := if projectsClause then env.tyArgs.map (·.nominalKey) else []
        let canVisit := !projectsClause || nomArgs.all NominalTyKey.isConcrete
        let initVis : List NicheMarkerVisitKey :=
          if canVisit then [(adt.id, argTris, argSized?, env.constArgs, nomArgs)] else []
        match adt.kind with
        | .Alias inner => polyTyNicheMarkerTri bundle ne initVis inner 32
        | _ =>
          let structTri : MarkerTri := match adt.kind with
            | .Struct fs | .Union fs =>
              fs.foldl (fun acc fid => acc.conj (polyTyNicheMarkerTri bundle ne initVis fid 32)) .allTrue
            | .Enum vs =>
              vs.foldl (fun acc (_, _, fs) =>
                fs.foldl (fun a fid => a.conj (polyTyNicheMarkerTri bundle ne initVis fid 32)) acc) .allTrue
            | .Opaque | .Alias _ => .allNone
          ⟨evalTriRule adt.freezeRule argTris argSized? .freeze structTri.freeze,
           evalTriRule adt.unpinRule argTris argSized? .unpin structTri.unpin,
           evalTriRule adt.unsafeUnpinRule argTris argSized? .unsafeUnpin structTri.unsafeUnpin⟩
    ⟨pureAdtTri.freeze <|> nicheAdtTri.freeze,
     pureAdtTri.unpin <|> nicheAdtTri.unpin,
     pureAdtTri.unsafeUnpin <|> nicheAdtTri.unsafeUnpin⟩

private def polyTyMarkerExact (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (id : PolyTyId) (rf : ResolvedTy)
    (allowPointeeOnly : Bool := false) (fuel : Nat := 16) : MarkerExact :=
  match fuel with
  | 0 => .allFalse
  | fuel' + 1 =>
    if h : id < bundle.polyTypes.size then
      match bundle.polyTypes[id] with
      | .Int _ | .Bool | .Char | .RawByte | .Never | .FnDef | .FnPtr
      | .Ref _ _ | .RawPtr _ | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _
      | .DynTrait .. | .Box _ none => .allTrue
      | .Box _ (some allocId) =>
        match resolvePoly? T bundle env allocId true with
        | .ok rAlloc => polyTyMarkerExact T bundle env allocId rAlloc true fuel'
        | .error _ =>
          let tri := polyTyNicheMarkerTri bundle (nicheEnvOfMono env) [] allocId 32
          ⟨tri.freeze == some rf.pointee.freeze,
           tri.unpin == some rf.isRawUnpin,
           tri.unsafeUnpin == some rf.isRawUnsafeUnpin⟩
      | .Array elem count =>
        let isZero := resolveConstInt? T bundle env count == .ok 0
        match resolvePoly? T bundle env elem true with
        | .ok rElem => polyTyMarkerExact T bundle env elem rElem (allowPointeeOnly || isZero) fuel'
        | .error _ =>
          let tri := polyTyNicheMarkerTri bundle (nicheEnvOfMono env) [] id 32
          ⟨tri.freeze == some rf.pointee.freeze,
           tri.unpin == some rf.isRawUnpin,
           tri.unsafeUnpin == some rf.isRawUnsafeUnpin⟩
      | .Slice elem | .Pattern elem _ =>
        match resolvePoly? T bundle env elem true with
        | .ok rElem => polyTyMarkerExact T bundle env elem rElem allowPointeeOnly fuel'
        | .error _ =>
          let tri := polyTyNicheMarkerTri bundle (nicheEnvOfMono env) [] id 32
          ⟨tri.freeze == some rf.pointee.freeze,
           tri.unpin == some rf.isRawUnpin,
           tri.unsafeUnpin == some rf.isRawUnsafeUnpin⟩
      | .TypeVar depth vid =>
        if depth == 0 then entryVarMarkerExact bundle env vid allowPointeeOnly
        else .allFalse
      | .Adt declId tArgs cArgs trArgs =>
        match bundle.adts.find? (·.id == declId) with
        | some fAdt =>
          if fAdt.isPhantomPinned || fAdt.isUnsafePinned then .allTrue
          else if fAdt.isBox then
            if tArgs.length ≤ 1 then .allTrue
            else match tArgs[1]? with
              | some a =>
                match resolvePoly? T bundle env a true 64 false true with
                | .ok ra => polyTyMarkerExact T bundle env a ra true fuel'
                | .error _ => .allFalse
              | none => .allTrue
          else if fAdt.isPhantomData then
            let e0 := match tArgs[0]? with
              | some a =>
                match resolvePoly? T bundle env a true 64 false true with
                | .ok ra => polyTyMarkerExact T bundle env a ra true fuel'
                | .error _ =>
                  let tri := polyTyNicheMarkerTri bundle (nicheEnvOfMono env) [] a 32
                  ⟨tri.freeze == some rf.pointee.freeze,
                   tri.unpin == some rf.isRawUnpin,
                   tri.unsafeUnpin == some rf.isRawUnsafeUnpin⟩
              | none => .allTrue
            ⟨true, e0.unpin, true⟩
          else
            let resolveArgs : Except String (List ResolvedTy × List Int × List ResolvedTraitRef) := do
              let mut rTys : List ResolvedTy := []
              for (t, idx) in tArgs.zipIdx do
                let byVal := adtUsesTypeVarByValue bundle fAdt idx
                let argPo := allowPointeeOnly || !byVal
                let rArg ← resolvePoly? T bundle env t argPo 64 false true
                rTys := rTys ++ [rArg]
              let mConsts ← cArgs.mapM (resolveConstInt? T bundle env)
              let rTraits ← trArgs.mapM (resolveTraitRef? T bundle env)
              return (rTys, mConsts, rTraits)
            match resolveArgs with
            | .error _ =>
              let tri := polyTyNicheMarkerTri bundle (nicheEnvOfMono env) [] id 32
              ⟨tri.freeze == some rf.pointee.freeze,
               tri.unpin == some rf.isRawUnpin,
               tri.unsafeUnpin == some rf.isRawUnsafeUnpin⟩
            | .ok (rTys, mConsts, rTraits) =>
              match fAdt.kind with
              | .Alias inner =>
                let subEnv : MonoEnv := { tyArgs := rTys, constArgs := mConsts, traitArgs := rTraits }
                polyTyMarkerExact T bundle subEnv inner rf allowPointeeOnly fuel'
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
                  let nicheTri := polyTyNicheMarkerTri bundle (nicheEnvOfMono env) [] id 32
                  let nicheExact : MarkerExact :=
                    ⟨nicheTri.freeze == some rf.pointee.freeze,
                     nicheTri.unpin == some rf.isRawUnpin,
                     nicheTri.unsafeUnpin == some rf.isRawUnsafeUnpin⟩
                  match bundle.oracle.lookup? declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers with
                  | some e =>
                    let oracleExact : MarkerExact :=
                      if e.matchesKey declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers then
                        ⟨e.isFreezeExact, e.isUnpinExact, e.isUnsafeUnpinExact⟩
                      else
                        bundle.oracle.entries.foldl (fun acc o =>
                          if o.matchesKeyDestructCompat declId mTys mConsts mPts rTraits mPo mNt mDa mDaArgKeys mDaValKeys mNomKeys mRawMarkers then
                            acc.and ⟨o.isFreezeExact, o.isUnpinExact, o.isUnsafeUnpinExact⟩
                          else acc) .allTrue
                    let nomExact := nominalKeyMarkerExact bundle rf.nominalKey (some rf) allowPointeeOnly
                    let structExact : MarkerExact :=
                      if e.monoTy == rf.ty && e.pointeeInfo == some rf.pointee &&
                         e.rawUnpin?.getD rf.pointee.unpin == rf.isRawUnpin &&
                         e.rawUnsafeUnpin?.getD rf.pointee.unpin == rf.isRawUnsafeUnpin then
                        let argTris := (tArgs.zip rTys).zipIdx.map fun ((t, ra), idx) =>
                          let byVal := adtUsesTypeVarByValue bundle fAdt idx
                          let argPo := allowPointeeOnly || !byVal
                          let ex := polyTyMarkerExact T bundle env t ra argPo fuel'
                          ⟨if ex.freeze then some ra.pointee.freeze else none,
                           if ex.unpin then some ra.isRawUnpin else none,
                           if ex.unsafeUnpin then some ra.isRawUnsafeUnpin else none⟩
                        let argSized? := rTys.map fun ra => some (ra.pointee.layout.metaKind == .None)
                        (adtStructuralMarkerTri bundle fAdt mConsts argTris argSized? [] true (max 32 (fuel * 2))).toExact
                      else .allFalse
                    oracleExact.or (nomExact.or (structExact.or nicheExact))
                  | none =>
                    ⟨fAdt.freezeRule.isAlways || nicheExact.freeze,
                     fAdt.unpinRule.isAlways || nicheExact.unpin,
                     fAdt.unsafeUnpinRule.isAlways || nicheExact.unsafeUnpin⟩
        | none => .allFalse
      | .TraitType .. =>
        let tri := polyTyNicheMarkerTri bundle (nicheEnvOfMono env) [] id 32
        let nicheEx : MarkerExact :=
          ⟨tri.freeze == some rf.pointee.freeze,
           tri.unpin == some rf.isRawUnpin,
           tri.unsafeUnpin == some rf.isRawUnsafeUnpin⟩
        (nominalKeyMarkerExact bundle rf.nominalKey (some rf) allowPointeeOnly).or nicheEx
      | .Unsupported msg =>
        if msg.startsWith "out-of-scope: float:" ||
            msg.startsWith "out-of-scope: abi:" ||
            msg.startsWith "out-of-scope: c-variadic:" then
          .allTrue
        else .allFalse
    else .allFalse

private def evalAdtExactness (bundle : PolyBundle) (adt : PolyAdtDecl) (env : MonoEnv)
    (pointeeOnly : Bool) (rawU rawUU : Bool)
    (fExactOpt : Option (List (ResolvedTy × MarkerExact))) (allResolved : MarkerExact) :
    Option Bool × Option Bool × Option Bool × Bool × Bool × Bool :=
  let isUnsafeWrapper := adt.isUnsafeCell || adt.isUnsafePinned
  let isPinnedLeaf := adt.isPhantomPinned || adt.isUnsafePinned
  let effFreezeRule : PolyUnpinRule :=
    if isUnsafeWrapper then .Always false
    else if isPinnedLeaf then .Always true
    else if adt.isPhantomData then .Always true
    else adt.freezeRule
  let effUnpinRule : PolyUnpinRule :=
    if isPinnedLeaf then .Always false
    else if adt.isPhantomData && adt.unpinRule == .Structural then .IfTypeVars [0] [] false
    else adt.unpinRule
  let effUnsafeUnpinRule : PolyUnpinRule :=
    if isPinnedLeaf then .Always false
    else if adt.isPhantomData then .Always true
    else adt.unsafeUnpinRule
  let coindTri := entryCoindMarkerTri bundle adt env pointeeOnly
  let varEx (kind : MarkerTraitKind) (vid : Nat) : Bool :=
    (entryVarMarkerExact bundle env vid pointeeOnly).get kind
  let exactStructuralOf (getM : ResolvedTy → Bool) (getEx : MarkerExact → Bool) (allRes : Bool) : Option Bool :=
    match fExactOpt with
    | none => none
    | some fs =>
      if fs.any (fun (rf, ex) => getEx ex && !getM rf) then some false
      else if allRes && fs.all (fun (_, ex) => getEx ex) then some (fs.all fun (rf, _) => getM rf)
      else none
  let exactFreezeFromFields? : Option Bool :=
    if isUnsafeWrapper then some false
    else if isPinnedLeaf then some true
    else evalMarkerRuleExact? effFreezeRule env.tyArgs
      (exactStructuralOf (·.pointee.freeze) (·.freeze) allResolved.freeze)
      (·.pointee.freeze) (varEx .freeze)
  let exactRawUFromFields? : Option Bool :=
    if isPinnedLeaf then some false
    else evalMarkerRuleExact? effUnpinRule env.tyArgs
      (exactStructuralOf ResolvedTy.isRawUnpin (·.unpin) allResolved.unpin)
      ResolvedTy.isRawUnpin (varEx .unpin)
  let exactRawUUFromFields? : Option Bool :=
    if isPinnedLeaf then some false
    else evalMarkerRuleExact? effUnsafeUnpinRule env.tyArgs
      (exactStructuralOf ResolvedTy.isRawUnsafeUnpin (·.unsafeUnpin) allResolved.unsafeUnpin)
      ResolvedTy.isRawUnsafeUnpin (varEx .unsafeUnpin)
  let exactFreeze? := coindTri.freeze <|> exactFreezeFromFields?
  let exactRawU? := coindTri.unpin <|> exactRawUFromFields?
  let exactRawUU? := coindTri.unsafeUnpin <|> exactRawUUFromFields?
  let ruleAllExact (kind : MarkerTraitKind) (rule : PolyUnpinRule) : Bool :=
    match rule with
    | .Always _ => true
    | .Structural =>
      allResolved.get kind && (fExactOpt.map (·.all fun (_, ex) => ex.get kind) |>.getD false)
    | .IfTypeVars markerVars _ _ => markerVars.all (varEx kind)
    | .Unknown => false
  let freezeAllExact := isUnsafeWrapper || isPinnedLeaf || coindTri.freeze.isSome ||
    (exactFreeze?.isSome && ruleAllExact .freeze effFreezeRule)
  let unpinAllExact := isPinnedLeaf || coindTri.unpin.isSome ||
    (exactRawU?.isSome && ruleAllExact .unpin effUnpinRule)
  let unsafeUnpinAllExact := isPinnedLeaf || coindTri.unsafeUnpin.isSome ||
    (exactRawUU?.isSome && ruleAllExact .unsafeUnpin effUnsafeUnpinRule)
  let _ := (rawU, rawUU)
  (exactFreeze?, exactRawU?, exactRawUU?, freezeAllExact, unpinAllExact, unsafeUnpinAllExact)

/-- Compute exact per-trait marker flags `(markerTraitsExact, freezeExact?, unpinExact?, unsafeUnpinExact?)`
    for a synthesized `OracleEntry` whose ADT fields (if any) have all been resolved under `env`. -/
def computeSynthesizedEntryExactness (T : Type) [Target T] (bundle : PolyBundle)
    (adt : PolyAdtDecl) (env : MonoEnv) (rawU rawUU : Bool) :
    Bool × Option Bool × Option Bool × Option Bool :=
  let (fExactOpt, allRes) : Option (List (ResolvedTy × MarkerExact)) × MarkerExact :=
    if adt.isUnsafePinned || (adt.isPhantomPinned && adt.kind == .Opaque) then
      (some [], .allTrue)
    else if adt.isUnsafeCell && adt.kind == .Opaque then
      (env.tyArgs[0]?.map fun inner => [(inner, entryVarMarkerExact bundle env 0 false)], .allTrue)
    else
      let fieldIdsOpt : Option (List PolyTyId) := match adt.kind with
        | .Struct fs | .Union fs => some fs
        | .Enum vs => some (vs.flatMap fun (_, _, fs) => fs)
        | .Opaque | .Alias _ => none
      match fieldIdsOpt with
      | none => (none, .allTrue)
      | some fids =>
        let resolvedPairs := fids.filterMap fun fid =>
          match resolvePoly? T bundle env fid false with
          | .ok rf => some (rf, polyTyMarkerExact T bundle env fid rf false)
          | .error _ => none
        let okAll := resolvedPairs.length == fids.length
        let resMask : MarkerExact := ⟨okAll, okAll, okAll⟩
        (some resolvedPairs, resMask)
  let (exactFreeze?, exactRawU?, exactRawUU?, _, _, _) :=
    evalAdtExactness bundle adt env false rawU rawUU fExactOpt allRes
  let fEx := exactFreeze?.isSome
  let uEx := exactRawU?.isSome
  let uuEx := exactRawUU?.isSome
  let ptEx := fEx && ((uEx && uuEx) || (uEx && !rawU) || (uuEx && !rawUU))
  (ptEx,
   if fEx == ptEx then none else some fEx,
   if uEx == ptEx then none else some uEx,
   if uuEx == ptEx then none else some uuEx)

private def checkEntryMarkerRules? (bundle : PolyBundle) (adt : PolyAdtDecl)
    (entry : OracleEntry) (env : MonoEnv) (pi : PointeeInfo) (r : ResolvedTy)
    (fExactOpt : Option (List (ResolvedTy × MarkerExact))) (allResolved : MarkerExact) :
    Except String Unit := do
  let isUnsafeWrapper := adt.isUnsafeCell || adt.isUnsafePinned
  let isPinnedLeaf := adt.isPhantomPinned || adt.isUnsafePinned
  let effFreezeRule : PolyUnpinRule :=
    if isUnsafeWrapper then .Always false
    else if isPinnedLeaf then .Always true
    else if adt.isPhantomData then .Always true
    else adt.freezeRule
  let effUnpinRule : PolyUnpinRule :=
    if isPinnedLeaf then .Always false
    else if adt.isPhantomData && adt.unpinRule == .Structural then .IfTypeVars [0] [] false
    else adt.unpinRule
  let effUnsafeUnpinRule : PolyUnpinRule :=
    if isPinnedLeaf then .Always false
    else if adt.isPhantomData then .Always true
    else adt.unsafeUnpinRule
  let coindTri := entryCoindMarkerTri bundle adt env entry.pointeeOnly
  if let some cf := coindTri.freeze then
    if pi.freeze != cf then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) PointeeInfo.freeze={pi.freeze} != expected {cf}"
  if let some cu := coindTri.unpin then
    if entry.rawUnpin?.getD pi.unpin != cu then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) rawUnpin={entry.rawUnpin?.getD pi.unpin} != expected {cu}"
    if !cu && pi.unpin then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) has !Unpin expected but PointeeInfo.unpin=true"
  if let some cuu := coindTri.unsafeUnpin then
    if entry.rawUnsafeUnpin?.getD pi.unpin != cuu then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) rawUnsafeUnpin={entry.rawUnsafeUnpin?.getD pi.unpin} != expected {cuu}"
    if !cuu && pi.unpin then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) has !UnsafeUnpin expected but PointeeInfo.unpin=true"
  if let some fs := fExactOpt then
    if effUnpinRule == .Structural && (pi.unpin || r.isRawUnpin) &&
        fs.any (fun (sf, _) => !sf.isRawUnpin) then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) containing !Unpin field without custom Unpin impl must have unpin = false and rawUnpin = false"
    if effUnsafeUnpinRule == .Structural && (pi.unpin || r.isRawUnsafeUnpin) &&
        fs.any (fun (sf, _) => !sf.isRawUnsafeUnpin) then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) containing !UnsafeUnpin field without custom UnsafeUnpin impl must have unpin = false and rawUnsafeUnpin = false"
  let structuralOf (getM : ResolvedTy → Bool) (getEx : MarkerExact → Bool) (allRes : Bool) : Option Bool :=
    match fExactOpt with
    | none => none
    | some fs =>
      if fs.any (fun (rf, _) => !getM rf) then some false
      else if allRes && fs.all (fun (_, ex) => getEx ex) then some (fs.all fun (rf, _) => getM rf)
      else none
  let varEx (kind : MarkerTraitKind) (vid : Nat) : Bool :=
    (entryVarMarkerExact bundle env vid entry.pointeeOnly).get kind
  let expectedFreeze? : Option Bool :=
    if isUnsafeWrapper then some false
    else if isPinnedLeaf then some true
    else evalMarkerRule? effFreezeRule env.tyArgs
      (structuralOf (·.pointee.freeze) (·.freeze) allResolved.freeze)
      (·.pointee.freeze) (varEx .freeze)
  let expectedRawU? : Option Bool :=
    if isPinnedLeaf then some false
    else evalMarkerRule? effUnpinRule env.tyArgs
      (structuralOf ResolvedTy.isRawUnpin (·.unpin) allResolved.unpin)
      ResolvedTy.isRawUnpin (varEx .unpin)
  let expectedRawUU? : Option Bool :=
    if isPinnedLeaf then some false
    else evalMarkerRule? effUnsafeUnpinRule env.tyArgs
      (structuralOf ResolvedTy.isRawUnsafeUnpin (·.unsafeUnpin) allResolved.unsafeUnpin)
      ResolvedTy.isRawUnsafeUnpin (varEx .unsafeUnpin)
  if let some expF := expectedFreeze? then
    if pi.freeze != expF then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) PointeeInfo.freeze={pi.freeze} != expected {expF}"
  if let some expU := expectedRawU? then
    if entry.rawUnpin?.getD pi.unpin != expU then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) rawUnpin={entry.rawUnpin?.getD pi.unpin} != expected {expU}"
    if !expU && pi.unpin then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) has !Unpin expected but PointeeInfo.unpin=true"
  if let some expUU := expectedRawUU? then
    if entry.rawUnsafeUnpin?.getD pi.unpin != expUU then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) rawUnsafeUnpin={entry.rawUnsafeUnpin?.getD pi.unpin} != expected {expUU}"
    if !expUU && pi.unpin then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) has !UnsafeUnpin expected but PointeeInfo.unpin=true"
  if let (some expU, some expUU) := (coindTri.unpin <|> expectedRawU?, coindTri.unsafeUnpin <|> expectedRawUU?) then
    if pi.unpin != (expU && expUU) then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) PointeeInfo.unpin={pi.unpin} != expected {expU && expUU}"
  let (exactFreeze?, exactRawU?, exactRawUU?, freezeAllExact, unpinAllExact, unsafeUnpinAllExact) :=
    evalAdtExactness bundle adt env entry.pointeeOnly r.isRawUnpin r.isRawUnsafeUnpin fExactOpt allResolved
  if entry.isFreezeExact && exactFreeze?.isNone then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) has forged freezeExact=true without exact Freeze rules/fields"
  if entry.isUnpinExact && exactRawU?.isNone then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) has forged unpinExact=true without exact Unpin rules/fields"
  if entry.isUnsafeUnpinExact && exactRawUU?.isNone then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) has forged unsafeUnpinExact=true without exact UnsafeUnpin rules/fields"
  if !entry.isFreezeExact && exactFreeze?.isSome then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) has freezeExact=false despite exact Freeze rule/fields"
  if !entry.isUnpinExact && exactRawU?.isSome then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) has unpinExact=false despite exact Unpin rule/fields"
  if !entry.isUnsafeUnpinExact && exactRawUU?.isSome then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) has unsafeUnpinExact=false despite exact UnsafeUnpin rule/fields"
  let expPointeeExact : Bool :=
    entry.isFreezeExact &&
    ((entry.isUnpinExact && entry.isUnsafeUnpinExact) ||
     (entry.isUnpinExact && !r.isRawUnpin) ||
     (entry.isUnsafeUnpinExact && !r.isRawUnsafeUnpin))
  if entry.markerTraitsExact != expPointeeExact then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) markerTraitsExact={entry.markerTraitsExact} != expected {expPointeeExact}"
  let effExpU? := coindTri.unpin <|> expectedRawU?
  let effExpUU? := coindTri.unsafeUnpin <|> expectedRawUU?
  let combinedAllExact :=
    freezeAllExact &&
    ((unpinAllExact && unsafeUnpinAllExact) ||
     (unpinAllExact && effExpU? == some false) ||
     (unsafeUnpinAllExact && effExpUU? == some false))
  if !entry.markerTraitsExact && combinedAllExact then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) has markerTraitsExact=false despite exact fields and marker rules"

private def checkPointeeOnlyMetaKind? (T : Type) [Target T] (bundle : PolyBundle)
    (adt : PolyAdtDecl) (env : MonoEnv) (pi : PointeeInfo) (isUnsafeWrapper : Bool) :
    Except String Unit := do
  let actualMk := pi.layout.metaKind
  let checkEq (exp : PointerMetaKind) : Except String Unit :=
    if actualMk != exp then
      throw s!"frontier PointeeInfo layout metaKind {repr actualMk} != expected {repr exp}"
    else pure ()
  match adt.ptrMetadata with
  | some .None => checkEq .None
  | some .Length => checkEq .ElementCount
  | some (.VTable tid) => checkEq (.VTablePointer ⟨mkName tid⟩)
  | some (.InheritFrom inner) =>
    if let .ok mk := resolveMetaKind? T bundle env inner then
      checkEq mk
  | none =>
    match adt.kind with
    | .Union _ | .Enum _ => checkEq .None
    | .Struct fs =>
      match fs.getLast? with
      | none => checkEq .None
      | some last =>
        if let .ok mk := resolveMetaKind? T bundle env last then
          checkEq mk
    | .Opaque =>
      if isUnsafeWrapper then
        if let some inner := env.tyArgs[0]? then
          checkEq inner.pointee.layout.metaKind
    | .Alias _ => pure ()

private def knownUnresolvedSizedLayout? (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (fid : PolyTyId) (fuel : Nat := 8) : Option (Nat × Nat) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    let ptrSz := (Target.PTR_SIZE T).bytes.toNat
    let ptrAl := (Target.PTR_ALIGN T).bytes.toNat
    let ptrLayoutOf (pt : PolyTyId) : Option (Nat × Nat) :=
      match resolveMetaKind? T bundle env pt with
      | .ok .None => some (ptrSz, ptrAl)
      | .ok .ElementCount | .ok (.VTablePointer _) => some (2 * ptrSz, ptrAl)
      | .error _ => none
    match bundle.polyTypes[fid]? with
    | some (.Ref _ pt) | some (.RawPtr pt) | some (.Box pt none) => ptrLayoutOf pt
    | some (.Box pt (some allocId)) =>
      match bundle.polyTypes[allocId]? with
      | some (.Adt aId [] [] _) =>
        if (bundle.adts.find? (·.id == aId)).map (·.isGlobalAlloc) == some true then
          ptrLayoutOf pt
        else none
      | _ => none
    | some .FnPtr | some (.VTablePtr _) | some (.DynMetadata _) => some (ptrSz, ptrAl)
    | some .FnDef | some .Never => some (0, 1)
    | some (.PtrMetadata pt) =>
      match resolveMetaKind? T bundle env pt with
      | .ok .None => some (0, 1)
      | .ok .ElementCount | .ok (.VTablePointer _) => some (ptrSz, ptrAl)
      | .error _ => none
    | some (.Pattern base _) => knownUnresolvedSizedLayout? T bundle env base fuel'
    | some (.Adt declId tArgs cArgs trArgs) =>
      match bundle.adts.find? (·.id == declId) with
      | some subAdt =>
        if subAdt.isPhantomData || subAdt.isPhantomPinned || subAdt.isGlobalAlloc then
          some (0, 1)
        else match subAdt.kind with
        | .Alias inner =>
          if tArgs.isEmpty && cArgs.isEmpty && trArgs.isEmpty then
            knownUnresolvedSizedLayout? T bundle env inner fuel'
          else none
        | _ => none
      | none => none
    | _ => none

private structure PointeeFieldInfo where
  fid : PolyTyId
  rf? : Option ResolvedTy
  knownSa? : Option (Nat × Nat)
  knownCells? : Option (List (Nat × Nat))
  knownFreeze : Bool
  knownInhabited? : Option Bool

private def mkPointeeFieldInfo (T : Type) [Target T] (bundle : PolyBundle)
    (env : MonoEnv) (ne : NicheEnv) (fid : PolyTyId) : PointeeFieldInfo :=
  match resolvePoly? T bundle env fid true with
  | .ok rf =>
    let knownSa? := match rf.pointee.layout with
      | .Sized fsz fal => some (fsz.bytes.toNat, fal.bytes.toNat)
      | _ => none
    let knownCells? := match rf.pointee.unsafe_cells with
      | .Sized fcells => some (normalizeCells fcells)
      | _ => none
    { fid
      rf? := some rf
      knownSa?
      knownCells?
      knownFreeze := rf.pointee.freeze
      knownInhabited? := some rf.pointee.inhabited }
  | .error _ =>
    let tri := polyTyNicheMarkerTri bundle ne [] fid 32
    let kSa? := knownUnresolvedSizedLayout? T bundle env fid
    let kFreeze := tri.freeze == some true || kSa?.isSome
    let knownCells? := if kFreeze then some [] else none
    let kInh? := polyTyNicheInhabited? bundle ne [] fid 24
    { fid
      rf? := none
      knownSa? := kSa?
      knownCells?
      knownFreeze := kFreeze
      knownInhabited? := kInh? }

private def checkPointeeStructHeadCells? (adt : PolyAdtDecl) (packed : Option Nat)
    (pi : PointeeInfo) (isUnsafeWrapper isDst : Bool) (bound : Nat)
    (actualHeadCells : List (Offset × Size)) (fieldInfos : List PointeeFieldInfo)
    (pointeeFieldOffsets? : Option (List Nat)) (requireOffsetsIfCells : Bool) :
    Except String Unit := do
  let isSimd := adt.repr.reprAlgo == .Simd
  let headInfos := if isDst then fieldInfos.dropLast else fieldInfos
  let normActual := normalizeCells actualHeadCells
  for info in headInfos do
    if let some rf := info.rf? then
      if !rf.pointee.layout.isSized then
        throw s!"expected sized head field in pointeeOnly struct/enum, got {repr rf.pointee.layout}"
  match pointeeFieldOffsets? with
  | some offs =>
    if offs.length != fieldInfos.length then
      throw s!"pointeeOnly field offsets length {offs.length} != field count {fieldInfos.length}"
    if isDst then
      if fieldInfos.isEmpty || offs.getLast? != some bound then
        throw s!"pointeeOnly DST struct tail offset {repr offs.getLast?} != head end {bound}"
    let headOffs := if isDst then offs.dropLast else offs
    let mut usedRanges : List (Nat × Nat) := []
    for (off, info) in headOffs.zip headInfos do
      if off > bound then
        throw s!"pointeeOnly field offset {off} exceeds layout bound {bound}"
      if let some (fsz, fal) := info.knownSa? then
        let reqAl := if isSimd then fal else effAlign packed fal
        if reqAl == 0 || off % reqAl != 0 then
          throw s!"pointeeOnly field at offset {off} not aligned to {reqAl}"
        if off + fsz > bound then
          throw s!"pointeeOnly field [{off}, {off + fsz}) exceeds layout bound {bound}"
        usedRanges := usedRanges ++ [(off, off + fsz)]
    if !nonOverlappingFieldRanges usedRanges then
      throw "pointeeOnly resolved/known head fields overlap"
    let sortedOffs := headOffs.foldr insertNatUniqueSorted []
    let intervalPairs := sortedOffs.zip (sortedOffs.drop 1 ++ [bound])
    for (oLo, oHi) in intervalPairs do
      for (off, info) in headOffs.zip headInfos do
        if off == oLo then
          if let some (fsz, _) := info.knownSa? then
            if oLo + fsz > oHi then
              throw s!"pointeeOnly field [{oLo}, {oLo + fsz}) overlaps next field offset {oHi}"
    if !isUnsafeWrapper && !pi.freeze then
      if headInfos.all (·.knownCells?.isSome) then
        let mut expRaw : List (Offset × Size) := []
        for (off, info) in headOffs.zip headInfos do
          if let some cs := info.knownCells? then
            for (co, cl) in cs do
              expRaw := expRaw ++ [(⟨off + co⟩, ⟨cl⟩)]
        let expNorm := normalizeCells expRaw
        if normActual != expNorm then
          throw s!"pointeeOnly head unsafe_cells {repr normActual} != expected {repr expNorm}"
      else
        for (off, info) in headOffs.zip headInfos do
          if let some cNorm := info.knownCells? then
            let fNorm := cNorm.map fun (co, cs) => (off + co, cs)
            for (cOff, cSz) in fNorm do
              if cSz > 0 && !normCellsContain normActual cOff (cOff + cSz) then
                throw s!"pointeeOnly unsafe_cells missing resolved field cell [{cOff}, {cOff + cSz})"
            if let some (fsz, _) := info.knownSa? then
              let nonCellRanges := subtractNormCells off (off + fsz) fNorm
              if !normCellsDisjointFrom normActual nonCellRanges then
                throw s!"pointeeOnly unsafe_cells overlaps non-cell bytes of field at offset {off}"
        let firstOff := sortedOffs.head?.getD bound
        if !normCellsDisjointFrom normActual [(0, firstOff)] then
          throw s!"pointeeOnly unsafe_cells overlaps leading padding [0, {firstOff})"
        for (oLo, oHi) in intervalPairs do
          let atLo := (headOffs.zip headInfos).filter fun (off, _) => off == oLo
          let nonZstAtLo? := atLo.findSome? fun (_, info) =>
            match info.knownSa? with
            | some (fsz, _) => if fsz > 0 then some fsz else none
            | none => none
          match nonZstAtLo? with
          | some fsz =>
            if !normCellsDisjointFrom normActual [(oLo + fsz, oHi)] then
              throw s!"pointeeOnly unsafe_cells overlaps trailing padding [{oLo + fsz}, {oHi})"
          | none =>
            if atLo.all (fun (_, info) => info.knownCells?.isSome) then
              if !normCellsDisjointFrom normActual [(oLo, oHi)] then
                throw s!"pointeeOnly unsafe_cells overlaps Freeze/padding interval [{oLo}, {oHi})"
  | none =>
    if requireOffsetsIfCells && !isUnsafeWrapper && !pi.freeze then
      if !normActual.isEmpty then
        throw "pointeeOnly !Freeze struct/enum with non-empty head unsafe_cells requires pointeeFieldOffsets?"
      if headInfos.any (fun info => match info.knownCells? with | some cs => !cs.isEmpty | none => bound > 0) then
        throw "pointeeOnly !Freeze struct/enum with interior-mutable head field requires pointeeFieldOffsets?"

private def checkPartialReprCOffsets? (packed : Option Nat) (headInfos : List PointeeFieldInfo)
    (expPrefixOffs : List Nat) (headOffs : List Nat) : Except String Unit := do
  if headOffs.take expPrefixOffs.length != expPrefixOffs then
    throw s!"repr(C) pointeeOnly struct field offsets prefix {headOffs.take expPrefixOffs.length} != expected {expPrefixOffs}"
  if let some o0 := headOffs.head? then
    if o0 != 0 then
      throw s!"repr(C) pointeeOnly struct first field offset {o0} != 0"
  for i in List.range (headOffs.length - 1) do
    let offCur := headOffs.getD i 0
    let offNext := headOffs.getD (i + 1) 0
    match (headInfos[i]?).bind (·.knownSa?) with
    | some (szCur, _) =>
      if offCur + szCur > offNext then
        throw s!"repr(C) pointeeOnly struct field #{i} [{offCur}, {offCur + szCur}) exceeds next offset {offNext}"
      if let some (_, alNext) := (headInfos[i + 1]?).bind (·.knownSa?) then
        let expNext := alignUp (offCur + szCur) (effAlign packed alNext)
        if offNext != expNext then
          throw s!"repr(C) pointeeOnly struct field #{i + 1} offset {offNext} != expected {expNext}"
    | none =>
      if offCur > offNext then
        throw s!"repr(C) pointeeOnly struct field offsets not monotonic: {offCur} > {offNext}"

private def checkPointeeOnlyStructLayout? (adt : PolyAdtDecl) (pi : PointeeInfo)
    (isUnsafeWrapper isUnit : Bool) (fieldInfos : List PointeeFieldInfo)
    (pointeeFieldOffsets? : Option (List Nat)) :
    Except String Unit := do
  if adt.repr.explicitDiscrType.isSome then
    throw "primitive representation is only valid on enums"
  if adt.repr.transparent then
    checkTransparentExclusive adt.repr
  let (packed, minAlign) ← match adt.repr.alignModif with
    | none => pure (none, 1)
    | some (.Pack p) =>
      if !isValidReprAlign p then throw s!"repr(packed({p})) must be a power of two in 1..=2^29"
      pure (some p, 1)
    | some (.Align a) =>
      if !isValidReprAlign a then throw s!"repr(align({a})) must be a power of two in 1..=2^29"
      pure (none, a)
  let actualHeadCells ← match pi.layout, pi.unsafe_cells with
    | .Sized sz _, .Sized cells =>
      if !cellsInBound cells sz.bytes.toNat then
        throw s!"pointeeOnly struct unsafe_cells out of layout bounds (size {sz.bytes})"
      pure cells
    | .Tuple head tail, .Tuple headCells _ =>
      if !cellsInBound headCells head.«end».bytes.toNat then
        throw s!"pointeeOnly DST struct head unsafe_cells out of bounds (head end {head.«end».bytes})"
      if let some tal := staticTailAlign? tail then
        let effTal := effAlign packed tal
        if effTal > 0 && head.«end».bytes.toNat % effTal != 0 then
          throw s!"pointeeOnly DST struct head end {head.«end».bytes} not aligned to static tail align {effTal}"
      pure headCells
    | .Sized _ _, _ =>
      throw "sized pointeeOnly struct expected Sized unsafe_cells"
    | .Tuple _ _, _ =>
      throw "DST pointeeOnly struct expected Tuple unsafe_cells"
    | other, _ =>
      throw s!"pointeeOnly struct expected Sized or Tuple layout, got {repr other}"
  let resolvedFs := fieldInfos.map (·.rf?)
  if resolvedFs.all Option.isSome then
    let rFields := resolvedFs.filterMap id
    let (specSized, specUnsized) := splitStructFields rFields
    let mut sizedSAs : List (Nat × Nat) := []
    for sf in specSized do
      match sf.pointee.layout with
      | .Sized fsz fal => sizedSAs := sizedSAs ++ [(fsz.bytes.toNat, fal.bytes.toNat)]
      | other => throw s!"expected sized head field in pointeeOnly struct, got {repr other}"
    if adt.repr.transparent then
      let nonZsts := (specSized.zip sizedSAs).filter fun (_, (fsz, fal)) => !(fsz == 0 && fal == 1)
      match specUnsized with
      | none =>
        match nonZsts with
        | [] =>
          if pi.layout != .Sized Size.ZERO Align.ONE then
            throw s!"all-1-ZST repr(transparent) pointeeOnly struct must have layout (0, 1), got {repr pi.layout}"
          if !isUnsafeWrapper && !isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
            throw "all-1-ZST repr(transparent) pointeeOnly struct must have empty unsafe_cells"
        | [(sf, _)] =>
          if pi.layout != sf.pointee.layout then
            throw s!"repr(transparent) pointeeOnly struct layout {repr pi.layout} != field layout {repr sf.pointee.layout}"
          if !isUnsafeWrapper && !pi.freeze &&
              normalizeUnsafeCells pi.unsafe_cells != normalizeUnsafeCells sf.pointee.unsafe_cells then
            throw "repr(transparent) pointeeOnly struct unsafe_cells mismatch with field"
        | _ =>
          throw s!"repr(transparent) pointeeOnly struct has {nonZsts.length} non-1-ZST fields"
      | some u =>
        if !nonZsts.isEmpty then
          throw "unsized repr(transparent) pointeeOnly struct has non-1-ZST head field"
        let expLay : LayoutStrategy := .Tuple { «end» := Size.ZERO, align := Align.ONE, packed_align := none } u.pointee.layout
        if pi.layout != expLay then
          throw s!"unsized repr(transparent) pointeeOnly struct layout {repr pi.layout} != expected {repr expLay}"
        if !isUnsafeWrapper && !pi.freeze &&
            normalizeUnsafeCells pi.unsafe_cells != .tuple [] (normalizeUnsafeCells u.pointee.unsafe_cells) then
          throw "unsized repr(transparent) pointeeOnly struct unsafe_cells mismatch"
    else match adt.repr.reprAlgo with
    | .Simd =>
      if specUnsized.isSome then
        throw "repr(simd) pointeeOnly struct cannot be unsized"
      let maxEffAl := sizedSAs.foldl (fun acc (_, fal) => max acc fal) 1
      let sumSz := sizedSAs.foldl (fun acc (fsz, _) => acc + fsz) 0
      let minSimdAlign := match adt.repr.alignModif with
        | some (.Pack _) => maxPow2Dividing sumSz
        | _ => nextPow2Nat sumSz
      let reqAlign := max maxEffAl minSimdAlign
      match pi.layout with
      | .Sized sz al =>
        let s := sz.bytes.toNat
        let a := al.bytes.toNat
        if a < reqAlign then
          throw s!"repr(simd) pointeeOnly struct align {a} < {reqAlign}"
        if s < sumSz then
          throw s!"repr(simd) pointeeOnly struct size {s} < field size sum {sumSz}"
        if sizedSAs.all (·.1 == 0) && s != 0 then
          throw s!"all-ZST repr(simd) pointeeOnly struct must have size 0, got {s}"
        checkPointeeStructHeadCells? adt packed pi isUnsafeWrapper false s actualHeadCells fieldInfos pointeeFieldOffsets? true
      | other => throw s!"repr(simd) pointeeOnly struct expected Sized layout, got {repr other}"
    | .C =>
      let (expOffs, cursor, expAlign) := reprCFields packed 0 minAlign sizedSAs
      let expHeadCells : List (Offset × Size) := Id.run do
        let mut acc : List (Offset × Size) := []
        for (off, sf) in expOffs.zip specSized do
          if let .Sized fcells := sf.pointee.unsafe_cells then
            acc := acc ++ shiftCells ⟨off⟩ fcells
        return acc
      match specUnsized with
      | none =>
        let expSize := alignUp cursor expAlign
        match pi.layout with
        | .Sized sz al =>
          if sz.bytes.toNat != expSize || al.bytes.toNat != expAlign then
            throw s!"repr(C) pointeeOnly struct layout (sz={sz.bytes}, al={al.bytes}) != expected (sz={expSize}, al={expAlign})"
        | other => throw s!"sized repr(C) pointeeOnly struct expected Sized layout, got {repr other}"
        if let some offs := pointeeFieldOffsets? then
          if offs != expOffs then
            throw s!"repr(C) pointeeOnly struct field offsets {offs} != expected {expOffs}"
        if !isUnsafeWrapper && !pi.freeze then
          if normalizeUnsafeCells pi.unsafe_cells != .sized (normalizeCells expHeadCells) then
            throw "repr(C) pointeeOnly struct unsafe_cells mismatch"
      | some u =>
        let expEnd := match staticTailAlign? u.pointee.layout with
          | some tal => alignUp cursor (effAlign packed tal)
          | none => cursor
        match pi.layout with
        | .Tuple head tail =>
          if head.«end».bytes.toNat != expEnd || head.align.bytes.toNat != expAlign ||
              head.packed_align.map (·.bytes.toNat) != packed || tail != u.pointee.layout then
            throw s!"repr(C) DST pointeeOnly struct layout mismatch"
        | other => throw s!"unsized repr(C) pointeeOnly struct expected Tuple layout, got {repr other}"
        if let some offs := pointeeFieldOffsets? then
          if offs != expOffs ++ [expEnd] then
            throw s!"repr(C) DST pointeeOnly struct field offsets {offs} != expected {expOffs ++ [expEnd]}"
        if !isUnsafeWrapper && !pi.freeze then
          if normalizeUnsafeCells pi.unsafe_cells !=
              .tuple (normalizeCells expHeadCells) (normalizeUnsafeCells u.pointee.unsafe_cells) then
            throw "repr(C) DST pointeeOnly struct unsafe_cells mismatch"
    | .Rust =>
      let maxEffAl := sizedSAs.foldl (fun acc (_, fal) => max acc (effAlign packed fal)) minAlign
      let sumSz := sizedSAs.foldl (fun acc (fsz, _) => acc + fsz) 0
      match specUnsized with
      | none =>
        match pi.layout with
        | .Sized sz al =>
          let s := sz.bytes.toNat
          let a := al.bytes.toNat
          if a < maxEffAl then
            throw s!"repr(Rust) pointeeOnly struct align {a} < {maxEffAl}"
          if let some p := packed then
            if a > p then throw s!"packed({p}) pointeeOnly struct align {a} > {p}"
          if s < sumSz then
            throw s!"repr(Rust) pointeeOnly struct size {s} < field size sum {sumSz}"
          if sizedSAs.all (·.1 == 0) && s != 0 then
            throw s!"all-ZST repr(Rust) pointeeOnly struct must have size 0, got {s}"
          if isUnit && (s != 0 || a != 1) then
            throw s!"unit tuple pointeeOnly struct must have layout (0, 1), got ({s}, {a})"
          checkPointeeStructHeadCells? adt packed pi isUnsafeWrapper false s actualHeadCells fieldInfos pointeeFieldOffsets? true
        | other => throw s!"sized repr(Rust) pointeeOnly struct expected Sized layout, got {repr other}"
      | some u =>
        match pi.layout with
        | .Tuple head tail =>
          if head.align.bytes.toNat < maxEffAl then
            throw s!"repr(Rust) DST pointeeOnly struct head align {head.align.bytes} < {maxEffAl}"
          if let some p := packed then
            if head.align.bytes.toNat > p then
              throw s!"packed({p}) DST pointeeOnly struct head align {head.align.bytes} > {p}"
          if head.«end».bytes.toNat < sumSz then
            throw s!"repr(Rust) DST pointeeOnly struct head end {head.«end».bytes} < {sumSz}"
          if head.packed_align.map (·.bytes.toNat) != packed then
            throw s!"repr(Rust) DST pointeeOnly struct packed_align mismatch"
          if tail != u.pointee.layout then
            throw s!"repr(Rust) DST pointeeOnly struct tail layout mismatch"
          if !isUnsafeWrapper && !pi.freeze then
            match normalizeUnsafeCells pi.unsafe_cells with
            | .tuple _ tailCells =>
              if tailCells != normalizeUnsafeCells u.pointee.unsafe_cells then
                throw "repr(Rust) DST pointeeOnly struct tail unsafe_cells mismatch"
            | _ =>
              throw "repr(Rust) DST pointeeOnly struct expected Tuple unsafe_cells"
          checkPointeeStructHeadCells? adt packed pi isUnsafeWrapper true head.«end».bytes.toNat actualHeadCells fieldInfos pointeeFieldOffsets? true
        | other => throw s!"unsized repr(Rust) pointeeOnly struct expected Tuple layout, got {repr other}"
  else
    -- Partial resolution (`R40C-H3`): enforce `repr(transparent)`, `repr(C)` prefix & monotonic offsets,
    -- lower bounds, known pointer sizes, and exact/partitioned `unsafe_cells`.
    if adt.repr.transparent then
      let lastUnsized? : Option ResolvedTy :=
        match fieldInfos.getLast? with
        | some info =>
          match info.rf? with
          | some rf => if !rf.pointee.layout.isSized then some rf else none
          | none => none
        | none => none
      match lastUnsized? with
      | some u =>
        for info in fieldInfos.dropLast do
          if let some rf := info.rf? then
            if !rf.pointee.layout.isSized then
              throw "unsized repr(transparent) pointeeOnly struct has unsized head field"
          if let some (fsz, fal) := info.knownSa? then
            if !(fsz == 0 && fal == 1) then
              throw "unsized repr(transparent) pointeeOnly struct has non-1-ZST head field"
        let expLay : LayoutStrategy := .Tuple { «end» := Size.ZERO, align := Align.ONE, packed_align := none } u.pointee.layout
        if pi.layout != expLay then
          throw s!"unsized repr(transparent) pointeeOnly struct layout {repr pi.layout} != expected {repr expLay}"
        if let some offs := pointeeFieldOffsets? then
          if offs.length != fieldInfos.length || !offs.all (· == 0) then
            throw s!"unsized repr(transparent) pointeeOnly struct offsets {offs} must all be 0"
        if !isUnsafeWrapper && !pi.freeze &&
            normalizeUnsafeCells pi.unsafe_cells != .tuple [] (normalizeUnsafeCells u.pointee.unsafe_cells) then
          throw "unsized repr(transparent) pointeeOnly struct unsafe_cells mismatch"
      | none =>
        for info in fieldInfos.dropLast do
          if let some rf := info.rf? then
            if !rf.pointee.layout.isSized then
              throw "repr(transparent) pointeeOnly struct has unsized non-last field"
        let nonZsts : List (Nat × PointeeFieldInfo × Nat × Nat) :=
          (fieldInfos.zipIdx).filterMap fun (info, idx) =>
            match info.knownSa? with
            | some (fsz, fal) => if !(fsz == 0 && fal == 1) then some (idx, info, fsz, fal) else none
            | none => none
        match nonZsts with
        | [] =>
          if pi.layout == .Sized Size.ZERO Align.ONE && !isUnsafeWrapper &&
              !isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
            throw "zero-sized repr(transparent) pointeeOnly struct must have empty unsafe_cells"
          if !isUnsafeWrapper && !pi.freeze && fieldInfos.all (·.knownFreeze) &&
              !hasNoStaticUnsafeCells (normalizeUnsafeCells pi.unsafe_cells) then
            throw "all-Freeze repr(transparent) pointeeOnly struct cannot have static unsafe_cells"
          match pi.layout with
          | .Sized sz _ =>
            checkPointeeStructHeadCells? adt packed pi isUnsafeWrapper false sz.bytes.toNat actualHeadCells fieldInfos pointeeFieldOffsets? false
          | .Tuple head _ =>
            checkPointeeStructHeadCells? adt packed pi isUnsafeWrapper true head.«end».bytes.toNat actualHeadCells fieldInfos pointeeFieldOffsets? false
          | _ => pure ()
        | [(sfIdx, sfInfo, fsz, fal)] =>
          match sfInfo.rf? with
          | some sf =>
            if pi.layout != sf.pointee.layout then
              throw s!"repr(transparent) pointeeOnly struct layout {repr pi.layout} != field layout {repr sf.pointee.layout}"
          | none =>
            match pi.layout with
            | .Sized sz al =>
              if sz.bytes.toNat != fsz || al.bytes.toNat != fal then
                throw s!"repr(transparent) pointeeOnly struct layout ({sz.bytes}, {al.bytes}) != field ({fsz}, {fal})"
            | other =>
              throw s!"sized repr(transparent) pointeeOnly struct expected Sized layout, got {repr other}"
          if let some offs := pointeeFieldOffsets? then
            if offs.length != fieldInfos.length || offs[sfIdx]? != some 0 then
              throw s!"repr(transparent) pointeeOnly struct non-1-ZST field #{sfIdx} must have offset 0, got {repr offs}"
          if !isUnsafeWrapper && !pi.freeze then
            let expNorm : NormUnsafeCells := match sfInfo.rf? with
              | some sf => normalizeUnsafeCells sf.pointee.unsafe_cells
              | none => .sized (sfInfo.knownCells?.getD [])
            if normalizeUnsafeCells pi.unsafe_cells != expNorm then
              throw "repr(transparent) pointeeOnly struct unsafe_cells mismatch with unique non-1-ZST field"
        | _ =>
          throw s!"repr(transparent) pointeeOnly struct has {nonZsts.length} non-1-ZST fields"
    else
      match pi.layout with
      | .Sized sz al =>
        let mut sumSz := 0
        let mut maxAl := if adt.repr.reprAlgo == .Simd then 1 else minAlign
        for info in fieldInfos do
          if let some rf := info.rf? then
            if !rf.pointee.layout.isSized then
              throw s!"sized pointeeOnly struct cannot have unsized field {repr rf.pointee.layout}"
          if let some (fsz, fal) := info.knownSa? then
            sumSz := sumSz + fsz
            let fa := if adt.repr.reprAlgo == .Simd then fal else effAlign packed fal
            maxAl := max maxAl fa
        if al.bytes.toNat < maxAl then
          throw s!"pointeeOnly struct align {al.bytes} < known field align {maxAl}"
        if adt.repr.reprAlgo != .Simd then
          if let some p := packed then
            if al.bytes.toNat > p then
              throw s!"packed({p}) pointeeOnly struct align {al.bytes} > {p}"
        if sz.bytes.toNat < sumSz then
          throw s!"pointeeOnly struct size {sz.bytes} < known field size sum {sumSz}"
        if adt.repr.reprAlgo == .C then
          let prefixSAs := (fieldInfos.takeWhile (·.knownSa?.isSome)).filterMap (·.knownSa?)
          let (expPrefixOffs, prefixCursor, prefixAl) := reprCFields packed 0 minAlign prefixSAs
          if al.bytes.toNat < prefixAl then
            throw s!"repr(C) pointeeOnly struct align {al.bytes} < prefix align {prefixAl}"
          if sz.bytes.toNat < alignUp prefixCursor al.bytes.toNat then
            throw s!"repr(C) pointeeOnly struct size {sz.bytes} < prefix size {alignUp prefixCursor al.bytes.toNat}"
          if fieldInfos.all (·.knownSa?.isSome) then
            let expSize := alignUp prefixCursor prefixAl
            if al.bytes.toNat != prefixAl || sz.bytes.toNat != expSize then
              throw s!"repr(C) pointeeOnly struct layout (sz={sz.bytes}, al={al.bytes}) != expected (sz={expSize}, al={prefixAl})"
            if let some offs := pointeeFieldOffsets? then
              if offs != expPrefixOffs then
                throw s!"repr(C) pointeeOnly struct offsets {offs} != expected {expPrefixOffs}"
            if !isUnsafeWrapper && !pi.freeze && fieldInfos.all (·.knownCells?.isSome) then
              let mut expRaw : List (Offset × Size) := []
              for (off, info) in expPrefixOffs.zip fieldInfos do
                if let some cs := info.knownCells? then
                  for (co, cl) in cs do
                    expRaw := expRaw ++ [(⟨off + co⟩, ⟨cl⟩)]
              if normalizeCells actualHeadCells != normalizeCells expRaw then
                throw "repr(C) pointeeOnly struct unsafe_cells mismatch"
          else if let some offs := pointeeFieldOffsets? then
            if offs.length != fieldInfos.length then
              throw s!"repr(C) pointeeOnly struct offsets length {offs.length} != field count {fieldInfos.length}"
            checkPartialReprCOffsets? packed fieldInfos expPrefixOffs offs
        checkPointeeStructHeadCells? adt packed pi isUnsafeWrapper false sz.bytes.toNat actualHeadCells fieldInfos pointeeFieldOffsets?
          !(adt.repr.reprAlgo == .C && fieldInfos.all (·.knownSa?.isSome) && fieldInfos.all (·.knownCells?.isSome))
      | .Tuple head tail =>
        if adt.repr.reprAlgo == .Simd then
          throw "repr(simd) pointeeOnly struct cannot be unsized"
        if fieldInfos.isEmpty then
          throw "empty pointeeOnly struct cannot have DST Tuple layout"
        let headInfos := fieldInfos.dropLast
        let mut sumSz := 0
        let mut maxAl := minAlign
        for info in headInfos do
          if let some rf := info.rf? then
            if !rf.pointee.layout.isSized then
              throw s!"unsized head field in pointeeOnly DST struct: {repr rf.pointee.layout}"
          if let some (fsz, fal) := info.knownSa? then
            sumSz := sumSz + fsz
            maxAl := max maxAl (effAlign packed fal)
        if head.align.bytes.toNat < maxAl then
          throw s!"pointeeOnly DST struct head align {head.align.bytes} < known field align {maxAl}"
        if let some p := packed then
          if head.align.bytes.toNat > p then
            throw s!"packed({p}) DST pointeeOnly struct head align {head.align.bytes} > {p}"
        if head.«end».bytes.toNat < sumSz then
          throw s!"pointeeOnly DST struct head end {head.«end».bytes} < known field size sum {sumSz}"
        if head.packed_align.map (·.bytes.toNat) != packed then
          throw "pointeeOnly DST struct packed_align mismatch"
        if let some lastInfo := fieldInfos.getLast? then
          if let some lastRf := lastInfo.rf? then
            if !lastRf.pointee.layout.isSized then
              if tail != lastRf.pointee.layout then
                throw "pointeeOnly DST struct tail layout mismatch"
              if !isUnsafeWrapper && !pi.freeze then
                match normalizeUnsafeCells pi.unsafe_cells with
                | .tuple _ tailCells =>
                  if tailCells != normalizeUnsafeCells lastRf.pointee.unsafe_cells then
                    throw "pointeeOnly DST struct tail unsafe_cells mismatch"
                | _ =>
                  throw "pointeeOnly DST struct expected Tuple unsafe_cells"
            else
              throw "pointeeOnly DST struct last field must be unsized"
        if adt.repr.reprAlgo == .C then
          let prefixSAs := (headInfos.takeWhile (·.knownSa?.isSome)).filterMap (·.knownSa?)
          let (expPrefixOffs, prefixCursor, prefixAl) := reprCFields packed 0 minAlign prefixSAs
          if head.align.bytes.toNat < prefixAl then
            throw s!"repr(C) DST pointeeOnly struct head align {head.align.bytes} < prefix align {prefixAl}"
          if head.«end».bytes.toNat < prefixCursor then
            throw s!"repr(C) DST pointeeOnly struct head end {head.«end».bytes} < prefix end {prefixCursor}"
          if headInfos.all (·.knownSa?.isSome) then
            let expEnd := match staticTailAlign? tail with
              | some tal => alignUp prefixCursor (effAlign packed tal)
              | none => prefixCursor
            if head.align.bytes.toNat != prefixAl || head.«end».bytes.toNat != expEnd then
              throw s!"repr(C) DST pointeeOnly struct head (end={head.«end».bytes}, al={head.align.bytes}) != expected (end={expEnd}, al={prefixAl})"
            if let some offs := pointeeFieldOffsets? then
              if offs != expPrefixOffs ++ [expEnd] then
                throw s!"repr(C) DST pointeeOnly struct offsets {offs} != expected {expPrefixOffs ++ [expEnd]}"
            if !isUnsafeWrapper && !pi.freeze && headInfos.all (·.knownCells?.isSome) then
              let mut expRaw : List (Offset × Size) := []
              for (off, info) in expPrefixOffs.zip headInfos do
                if let some cs := info.knownCells? then
                  for (co, cl) in cs do
                    expRaw := expRaw ++ [(⟨off + co⟩, ⟨cl⟩)]
              if normalizeCells actualHeadCells != normalizeCells expRaw then
                throw "repr(C) DST pointeeOnly struct head unsafe_cells mismatch"
          else if let some offs := pointeeFieldOffsets? then
            if offs.length != fieldInfos.length then
              throw s!"repr(C) DST pointeeOnly struct offsets length {offs.length} != field count {fieldInfos.length}"
            checkPartialReprCOffsets? packed headInfos expPrefixOffs offs.dropLast
        checkPointeeStructHeadCells? adt packed pi isUnsafeWrapper true head.«end».bytes.toNat actualHeadCells fieldInfos pointeeFieldOffsets?
          !(adt.repr.reprAlgo == .C && headInfos.all (·.knownSa?.isSome) && headInfos.all (·.knownCells?.isSome))
      | other =>
        throw s!"pointeeOnly struct expected Sized or Tuple layout, got {repr other}"

private def checkPointeeOnlyUnionLayout? (adt : PolyAdtDecl) (pi : PointeeInfo)
    (fieldInfos : List PointeeFieldInfo) : Except String Unit := do
  if adt.repr.explicitDiscrType.isSome then
    throw "primitive representation is only valid on enums"
  let .Sized sz al := pi.layout
    | throw s!"pointeeOnly union expected Sized layout, got {repr pi.layout}"
  let s := sz.bytes.toNat
  let a := al.bytes.toNat
  if adt.repr.transparent then
    checkTransparentExclusive adt.repr
  else if adt.repr.reprAlgo == .Simd then
    throw "out-of-scope: simd: repr(simd) union is not supported in MiniRust"
  let (packed, minAlign) ← match adt.repr.alignModif with
    | none => pure (none, 1)
    | some (.Pack p) =>
      if !isValidReprAlign p then throw s!"repr(packed({p})) must be a power of two in 1..=2^29"
      pure (some p, 1)
    | some (.Align na) =>
      if !isValidReprAlign na then throw s!"repr(align({na})) must be a power of two in 1..=2^29"
      pure (none, na)
  if a < minAlign then
    throw s!"pointeeOnly union align {a} < {minAlign}"
  if let some p := packed then
    if a > p then throw s!"packed({p}) pointeeOnly union align {a} > {p}"
  if fieldInfos.all (·.knownSa?.isSome) then
    let mut maxSz := 0
    let mut maxNatAl := 1
    let mut nonZsts : List (Nat × Nat) := []
    for info in fieldInfos do
      if let some rf := info.rf? then
        if !rf.pointee.layout.isSized then
          throw s!"expected sized union field in pointeeOnly union, got {repr rf.pointee.layout}"
      if let some (fs, fa) := info.knownSa? then
        maxSz := max maxSz fs
        maxNatAl := max maxNatAl fa
        if !(fs == 0 && fa == 1) then
          nonZsts := nonZsts ++ [(fs, fa)]
    if adt.repr.transparent then
      match nonZsts with
      | [] =>
        if s != 0 || a != 1 then throw "all-1-ZST transparent pointeeOnly union must have layout (0, 1)"
      | [(fs, fa)] =>
        if s != fs || a != fa then throw "transparent pointeeOnly union size/align mismatch"
      | _ => throw "transparent pointeeOnly union has multiple non-1-ZST fields"
    else match adt.repr.reprAlgo with
    | .Simd => throw "out-of-scope: simd: repr(simd) union is not supported in MiniRust"
    | .C =>
      let expAl := max minAlign (effAlign packed maxNatAl)
      let expSz := alignUp maxSz expAl
      if a != expAl || s != expSz then
        throw s!"repr(C) pointeeOnly union (sz={s}, al={a}) != expected (sz={expSz}, al={expAl})"
    | .Rust =>
      let expMinAl := max minAlign (effAlign packed maxNatAl)
      if a < expMinAl then throw s!"pointeeOnly union align {a} < {expMinAl}"
      if s < maxSz then throw s!"pointeeOnly union size {s} < {maxSz}"
  else
    let mut nonZsts : List (Nat × Nat) := []
    for info in fieldInfos do
      if let some rf := info.rf? then
        if !rf.pointee.layout.isSized then
          throw s!"expected sized union field in pointeeOnly union, got {repr rf.pointee.layout}"
      if let some (fs, fa) := info.knownSa? then
        let expAl := max minAlign (effAlign packed fa)
        if a < expAl then throw s!"pointeeOnly union align {a} < resolved field align {expAl}"
        if s < fs then throw s!"pointeeOnly union size {s} < resolved field size {fs}"
        if !(fs == 0 && fa == 1) then
          nonZsts := nonZsts ++ [(fs, fa)]
    if adt.repr.transparent then
      match nonZsts with
      | [] => pure ()
      | [(fs, fa)] =>
        if s != fs || a != fa then throw "transparent pointeeOnly union size/align mismatch"
      | _ => throw "transparent pointeeOnly union has multiple non-1-ZST fields"

private def checkPointeeOnlyEnumLayout? (T : Type) [Target T] (bundle : PolyBundle)
    (adt : PolyAdtDecl) (pi : PointeeInfo)
    (enumVars : List (Int × List PointeeFieldInfo))
    (pointeeFieldOffsets? : Option (List Nat)) : Except String Unit := do
  let .Sized sz al := pi.layout
    | throw s!"pointeeOnly enum expected Sized layout, got {repr pi.layout}"
  let s := sz.bytes.toNat
  let a := al.bytes.toNat
  let .Sized cells := pi.unsafe_cells
    | throw "pointeeOnly enum expected Sized unsafe_cells"
  if !cellsInBound cells s then
    throw s!"pointeeOnly enum unsafe_cells out of layout bounds (size {s})"
  for (_, vInfos) in enumVars do
    for info in vInfos do
      if let some rf := info.rf? then
        if !rf.pointee.layout.isSized then
          throw s!"expected sized variant field in pointeeOnly enum, got {repr rf.pointee.layout}"
  if adt.repr.transparent then
    checkTransparentExclusive adt.repr
    match enumVars with
    | [(_, vInfos)] =>
      let nonZsts : List (PointeeFieldInfo × Nat × Nat) :=
        vInfos.filterMap fun info =>
          match info.knownSa? with
          | some (fs, fa) => if !(fs == 0 && fa == 1) then some (info, fs, fa) else none
          | none => none
      match nonZsts with
      | [] =>
        if vInfos.all (·.knownSa?.isSome) then
          if s != 0 || a != 1 then throw "all-1-ZST transparent pointeeOnly enum must have layout (0, 1)"
          if !isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
            throw "all-1-ZST transparent pointeeOnly enum must have empty unsafe_cells"
        else
          if s == 0 then
            if a != 1 then throw "zero-sized transparent pointeeOnly enum must have align 1"
            if !isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
              throw "zero-sized transparent pointeeOnly enum must have empty unsafe_cells"
          if !pi.freeze && vInfos.all (·.knownFreeze) then
            if pi.inhabited && !isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
              throw "all-Freeze transparent pointeeOnly enum must have empty unsafe_cells"
      | [(sfInfo, fs, fa)] =>
        if s != fs || a != fa then
          throw s!"transparent pointeeOnly enum layout (sz={s}, al={a}) != field (sz={fs}, al={fa})"
        if !pi.freeze then
          let actualNorm := normalizeUnsafeCells pi.unsafe_cells
          let fieldNorm : NormUnsafeCells := match sfInfo.rf? with
            | some sf => normalizeUnsafeCells sf.pointee.unsafe_cells
            | none => .sized (sfInfo.knownCells?.getD [])
          if pi.inhabited then
            if actualNorm != fieldNorm then
              throw "transparent pointeeOnly enum unsafe_cells mismatch with field"
          else if actualNorm != fieldNorm && actualNorm != allNormCellsForLayout pi.layout then
            throw "uninhabited transparent pointeeOnly enum unsafe_cells mismatch"
      | _ => throw "transparent pointeeOnly enum has multiple non-1-ZST fields"
    | _ => throw s!"repr(transparent) pointeeOnly enum must have 1 variant, got {enumVars.length}"
  else
    let minAlign ← match adt.repr.alignModif with
      | none => pure 1
      | some (.Align na) =>
        if !isValidReprAlign na then throw s!"repr(align({na})) must be a power of two in 1..=2^29"
        pure na
      | some (.Pack _) => throw "repr(packed) is invalid on enums"
    if a < minAlign then
      throw s!"pointeeOnly enum align {a} < repr(align({minAlign}))"
    let allKnownSa := enumVars.all fun (_, fs) => fs.all (·.knownSa?.isSome)
    match adt.repr.reprAlgo with
    | .Simd => throw "out-of-scope: simd: repr(simd) is not supported on enums"
    | .C =>
      if enumVars.isEmpty then throw "zero-variant enum cannot have repr(C)"
      if allKnownSa then
        let discs := enumVars.map Prod.fst
        let tagTy ← match adt.repr.explicitDiscrType with
          | some t => pure t
          | none => cEnumTagTy? bundle.cEnumMinBytes discs
        let some tagAl := tagTy.align? T
          | throw s!"invalid repr(C) tag alignment for {repr tagTy}"
        let tagSz := tagTy.size.bytes.toNat
        let allFieldless := enumVars.all fun (_, fs) => fs.isEmpty
        if allFieldless then
          let expAl := max minAlign tagAl.bytes.toNat
          let expSz := alignUp tagSz expAl
          if a != expAl || s != expSz then
            throw s!"fieldless repr(C) pointeeOnly enum (sz={s}, al={a}) != expected (sz={expSz}, al={expAl})"
        else
          let mut payloadAlign := 1
          let mut maxPayloadSize := 0
          for (_, vInfos) in enumVars do
            let fsas := vInfos.filterMap (·.knownSa?)
            let (_, cursor, varAl) := reprCFields none 0 1 fsas
            payloadAlign := max payloadAlign varAl
            maxPayloadSize := max maxPayloadSize (alignUp cursor varAl)
          let payloadOff := alignUp tagSz payloadAlign
          let expAl := max minAlign (max tagAl.bytes.toNat payloadAlign)
          let expSz := alignUp (payloadOff + maxPayloadSize) expAl
          if a != expAl || s != expSz then
            throw s!"repr(C) pointeeOnly enum (sz={s}, al={a}) != expected (sz={expSz}, al={expAl})"
    | .Rust =>
      match adt.repr.explicitDiscrType with
      | some tagTy =>
        if enumVars.isEmpty then throw "zero-variant enum cannot have a primitive representation"
        if allKnownSa then
          let some tagAl := tagTy.align? T
            | throw s!"invalid explicit discriminant alignment for {repr tagTy}"
          let tagSz := tagTy.size.bytes.toNat
          let mut accAl := max minAlign tagAl.bytes.toNat
          let mut maxEnd := tagSz
          for (_, vInfos) in enumVars do
            let fsas := vInfos.filterMap (·.knownSa?)
            let (_, cursor, varAl) := reprCFields none tagSz tagAl.bytes.toNat fsas
            accAl := max accAl varAl
            maxEnd := max maxEnd cursor
          let expSz := alignUp maxEnd accAl
          if a != accAl || s != expSz then
            throw s!"repr(prim) pointeeOnly enum (sz={s}, al={a}) != expected (sz={expSz}, al={accAl})"
      | none =>
        if enumVars.isEmpty && s != 0 then
          throw s!"zero-variant repr(Rust) pointeeOnly enum must have size 0, got {s}"
        for (_, vInfos) in enumVars do
          if vInfos.all (fun info => info.knownInhabited? == some true) then
            let mut sumSz := 0
            let mut maxAl := minAlign
            for info in vInfos do
              if let some (fsz, fal) := info.knownSa? then
                sumSz := sumSz + fsz
                maxAl := max maxAl fal
            if a < maxAl then
              throw s!"pointeeOnly enum align {a} < inhabited variant align {maxAl}"
            if s < sumSz then
              throw s!"pointeeOnly enum size {s} < inhabited variant size sum {sumSz}"
    -- Validate `!Freeze` `unsafe_cells` on non-transparent `pointeeOnly` enums (`R40C-H4`):
    if !pi.freeze then
      let actualNorm := normalizeUnsafeCells pi.unsafe_cells
      let fullNorm := allNormCellsForLayout pi.layout
      if adt.repr.reprAlgo == .C || adt.repr.explicitDiscrType.isSome || !pi.inhabited || enumVars.isEmpty then
        if actualNorm != fullNorm then
          throw s!"pointeeOnly !Freeze tagged/uninhabited enum unsafe_cells {repr actualNorm} != expected {repr fullNorm}"
      else
        let isProvablyInhabited (v : Int × List PointeeFieldInfo) : Bool :=
          v.2.all fun info => info.knownInhabited? == some true
        let isPotentiallyInhabited (v : Int × List PointeeFieldInfo) : Bool :=
          !(v.2.any fun info => info.knownInhabited? == some false)
        let provVars := enumVars.filter isProvablyInhabited
        let potVars := enumVars.filter isPotentiallyInhabited
        if provVars.length ≥ 2 then
          if actualNorm != fullNorm then
            throw s!"multi-variant pointeeOnly !Freeze enum unsafe_cells {repr actualNorm} != expected {repr fullNorm}"
        else match potVars with
        | [] =>
          throw "inhabited pointeeOnly enum has no potentially inhabited variants"
        | [(_, vInfos)] =>
          let mut sumSz := 0
          let mut maxAl := minAlign
          for info in vInfos do
            if let some (fsz, fal) := info.knownSa? then
              sumSz := sumSz + fsz
              maxAl := max maxAl fal
          if a < maxAl || s < sumSz then
            throw s!"single-live-variant pointeeOnly enum layout ({s}, {a}) smaller than live variant ({sumSz}, {maxAl})"
          if vInfos.all (fun info => match info.knownSa? with | some (0, _) => true | _ => false) && s != 0 then
            throw s!"all-ZST single-live-variant pointeeOnly enum must have size 0, got {s}"
          checkPointeeStructHeadCells? adt none pi false false s cells vInfos pointeeFieldOffsets? true
        | _ =>
          -- `potVars.length ≥ 2` and `provVars.length ≤ 1`:
          match pointeeFieldOffsets? with
          | some offs =>
            let indexedPot := potVars.zipIdx
            let validSingle := indexedPot.any fun ((_, vInfos), vIdx) =>
              vInfos.length == offs.length &&
              indexedPot.all (fun (w, wIdx) => wIdx == vIdx || !isProvablyInhabited w) &&
              !(vInfos.all (fun info => match info.knownSa? with | some (0, _) => true | _ => false) && s != 0) &&
              (checkPointeeStructHeadCells? adt none pi false false s cells vInfos (some offs) true).isOk
            if !validSingle then
              throw "pointeeOnly !Freeze enum unsafe_cells and offsets do not match any valid single active variant"
          | none =>
            if actualNorm != fullNorm then
              throw s!"multi-variant pointeeOnly !Freeze enum unsafe_cells {repr actualNorm} != expected {repr fullNorm}"

def buildEntrySpecFresh? (T : Type) [Target T] (bundle : PolyBundle) (entry : OracleEntry) :
    Except String (AdtReprSpec × ResolvedTy) := do
  if entry.isCycleStub || entry.isCycleScratch then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) cannot be a temporary cycle stub or scratch entry"
  let some adt := bundle.adts.find? (·.id == entry.declId)
    | throw s!"oracle entry references missing PolyAdtDecl #{entry.declId} ({entry.name})"
  if adt.kind matches .Alias _ then
    throw s!"oracle entry not permitted for type alias `{entry.name}` (#{entry.declId})"
  let some pi := entry.pointeeInfo
    | throw s!"oracle entry for {entry.name} (#{entry.declId}) missing pointee_info"
  let r : ResolvedTy := { ty := entry.monoTy, pointee := pi, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }
  if pi.unpin != (r.isRawUnpin && r.isRawUnsafeUnpin) then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) PointeeInfo.unpin={pi.unpin} disagrees with rawUnpin={r.isRawUnpin} && rawUnsafeUnpin={r.isRawUnsafeUnpin}"
  let isPhantomPinned := adt.isPhantomPinned
  let isUnit := adt.name == "Tuple0" || adt.name == "()"
  if adt.isBox then
    if entry.pointeeOnly then
      throw s!"Box oracle entry `{entry.name}` (#{entry.declId}) cannot be pointeeOnly"
    let env ← buildEntryEnv? T bundle entry
    match r.ty, env.tyArgs[0]? with
    | .Ptr (.Box innerPi), some rInner =>
      if innerPi != rInner.pointee then
        throw s!"Box oracle entry `{entry.name}` (#{entry.declId}) inner PointeeInfo disagrees with type arg 0"
      if let some rAlloc := env.tyArgs[1]? then
        let isGlobal : Bool := match rAlloc.nominalKey with
          | .adt allocDeclId [] [] =>
            match bundle.adts.find? (·.id == allocDeclId) with
            | some aAdt => aAdt.isGlobalAlloc
            | none => false
          | _ => false
        if !isGlobal then
          throw s!"out-of-scope: custom-box-allocator: Box oracle entry `{entry.name}` (#{entry.declId}) allocator must be alloc::alloc::Global"
        if !rAlloc.pointee.inhabited || !rAlloc.pointee.freeze || !rAlloc.pointee.unpin ||
            rAlloc.pointee.layout != .Sized Size.ZERO Align.ONE ||
            !isEmptyNormCells (normalizeUnsafeCells rAlloc.pointee.unsafe_cells) then
          throw s!"Box oracle entry `{entry.name}` (#{entry.declId}) allocator must be an inhabited Freeze+Unpin 1-ZST"
      if pi.inhabited != r.ty.isInhabited then
        throw s!"Box oracle entry `{entry.name}` (#{entry.declId}) PointeeInfo.inhabited={pi.inhabited} != expected {r.ty.isInhabited}"
      if !pi.freeze || !pi.unpin || !r.isRawUnpin || !r.isRawUnsafeUnpin ||
           !entry.markerTraitsExact || !entry.isFreezeExact || !entry.isUnpinExact || !entry.isUnsafeUnpinExact ||
           !isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
        throw s!"Box oracle entry `{entry.name}` (#{entry.declId}) must have freeze=true, unpin=true, rawUnpin=true, rawUnsafeUnpin=true, markerTraitsExact=true, and empty unsafe_cells"
      return (.opaque false false, r)
    | .Ptr (.Box _), none =>
      throw s!"Box oracle entry `{entry.name}` (#{entry.declId}) missing pointee type arg 0"
    | other, _ => throw s!"Box oracle entry must have Ptr.Box layout, got {repr other}"
  let isTrulyOpaqueOrUnion : Bool := match adt.kind with
    | .Opaque | .Union _ => true
    | _ => false
  let isUnsafePinned := adt.isUnsafePinned
  let isUnsafeWrapper := adt.isUnsafeCell || isUnsafePinned
  if isTrulyOpaqueOrUnion && !isUnsafeWrapper && !pi.freeze &&
      normalizeUnsafeCells pi.unsafe_cells != allNormCellsForLayout pi.layout then
    throw "!Freeze opaque/union PointeeInfo must cover entire layout in unsafe_cells"
  let isPinnedLeaf := isPhantomPinned || isUnsafePinned
  if isPinnedLeaf && (pi.unpin || entry.rawUnpin?.getD pi.unpin || entry.rawUnsafeUnpin?.getD pi.unpin) then
    throw "PhantomPinned/UnsafePinned must have unpin = false, rawUnpin = false, rawUnsafeUnpin = false"
  if adt.unpinRule == .Always false && (pi.unpin || entry.rawUnpin?.getD pi.unpin) then
    throw "ADT with unconditional !Unpin rule must have unpin = false and rawUnpin = false"
  if adt.unsafeUnpinRule == .Always false && (pi.unpin || entry.rawUnsafeUnpin?.getD pi.unpin) then
    throw "ADT with unconditional !UnsafeUnpin rule must have unpin = false and rawUnsafeUnpin = false"
  if entry.pointeeOnly then
    -- Frontier `&`/`Box` pointee (e.g. finite polymorphic recursion): verify `PointeeInfo`
    -- well-formedness, metadata, inhabitedness, layout bounds, and marker flags without
    -- demanding full `Ty` entries for deeper `&`-pointees past the recursion cutoff.
    let env ← buildEntryEnv? T bundle entry
    let ne := nicheEnvOfMono env
    checkPointeeOnlyMetaKind? T bundle adt env pi isUnsafeWrapper
    if isUnsafeWrapper && adt.kind == .Opaque then
      let some inner := env.tyArgs[0]?
        | throw s!"UnsafeCell/UnsafePinned `{entry.name}` (#{entry.declId}) missing type argument 0"
      if pi.inhabited != inner.pointee.inhabited then
        throw s!"UnsafeCell/UnsafePinned pointeeOnly inhabited={pi.inhabited} != expected {inner.pointee.inhabited}"
      let expLay :=
        if inner.pointee.layout.isSized then inner.pointee.layout
        else .Tuple { «end» := Size.ZERO, align := Align.ONE, packed_align := none } inner.pointee.layout
      if pi.layout != expLay then
        throw s!"UnsafeCell/UnsafePinned pointeeOnly layout {repr pi.layout} != expected {repr expLay}"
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
                let exF := (entryVarMarkerExact bundle env vid true).freeze
                if !r.pointee.freeze then (exF, false)
                else if exF then (false, true)
                else (false, false)
              | none => (false, false)
            else (false, false)
          | _ =>
            match resolvePoly? T bundle env fid true with
            | .ok rf =>
              let exF := (polyTyMarkerExact T bundle env fid rf true).freeze
              if !rf.pointee.freeze then (exF, false)
              else if exF then (false, true)
              else (false, false)
            | .error _ =>
              match (polyTyNicheMarkerTri bundle ne [] fid 32).freeze with
              | some false => (true, false)
              | some true => (false, true)
              | none => (false, false)
        else (false, false)
    if !isUnsafeWrapper && adt.freezeRule == .Structural then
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
    match adt.kind with
    | .Struct fs =>
      let fInfos := fs.map (mkPointeeFieldInfo T bundle env ne)
      let rResolved := fInfos.filterMap (·.rf?)
      let allRes := fInfos.all (·.rf?.isSome)
      if fInfos.any (fun info => info.knownInhabited? == some false) && pi.inhabited then
        throw "frontier struct has uninhabited field but PointeeInfo.inhabited=true"
      if fInfos.all (fun info => info.knownInhabited? == some true) && !pi.inhabited then
        throw "frontier struct has all-inhabited fields but PointeeInfo.inhabited=false"
      if allRes && pi.inhabited != rResolved.all (·.pointee.inhabited) then
        throw s!"frontier struct PointeeInfo.inhabited={pi.inhabited} != expected {rResolved.all (·.pointee.inhabited)}"
      if !isUnsafeWrapper then
        if allRes && rResolved.all (·.pointee.freeze) && adt.freezeRule == .Structural then
          if !pi.freeze || !hasNoStaticUnsafeCells (normalizeUnsafeCells pi.unsafe_cells) then
            throw "frontier struct with all-Freeze resolved fields must have freeze=true and empty unsafe_cells"
        if !pi.freeze && !isEmptyNormCells (allNormCellsForLayout pi.layout) &&
            rResolved.any (fun rf => !isEmptyNormCells (normalizeUnsafeCells rf.pointee.unsafe_cells)) &&
            isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
          throw "frontier !Freeze struct with non-empty field unsafe_cells cannot have empty unsafe_cells"
      checkPointeeOnlyStructLayout? adt pi isUnsafeWrapper isUnit fInfos entry.pointeeFieldOffsets?
    | .Union fs =>
      let fInfos := fs.map (mkPointeeFieldInfo T bundle env ne)
      let rResolved := fInfos.filterMap (·.rf?)
      let allRes := fInfos.all (·.rf?.isSome)
      if !pi.inhabited then
        throw "frontier union PointeeInfo.inhabited=false != expected true"
      if !isUnsafeWrapper then
        if allRes && rResolved.all (·.pointee.freeze) && adt.freezeRule == .Structural then
          if !pi.freeze || !isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
            throw "frontier union with all-Freeze resolved fields must have freeze=true and empty unsafe_cells"
        if !pi.freeze && !isEmptyNormCells (allNormCellsForLayout pi.layout) &&
            rResolved.any (fun rf => !isEmptyNormCells (normalizeUnsafeCells rf.pointee.unsafe_cells)) &&
            isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
          throw "frontier !Freeze union with non-empty field unsafe_cells cannot have empty unsafe_cells"
      checkPointeeOnlyUnionLayout? adt pi fInfos
    | .Enum vs =>
      let enumVars := vs.map fun (_, disc, fs) => (disc, fs.map (mkPointeeFieldInfo T bundle env ne))
      let allVarsRes := enumVars.all fun (_, vInfos) => vInfos.all (·.rf?.isSome)
      if allVarsRes then
        let expInhab := enumVars.any fun (_, vInfos) => (vInfos.filterMap (·.rf?)).all (·.pointee.inhabited)
        if pi.inhabited != expInhab then
          throw s!"frontier enum PointeeInfo.inhabited={pi.inhabited} != expected {expInhab}"
      else
        if enumVars.any (fun (_, vInfos) => vInfos.all (fun info => info.knownInhabited? == some true)) && !pi.inhabited then
          throw "frontier enum has inhabited variant but PointeeInfo.inhabited=false"
        if enumVars.all (fun (_, vInfos) => vInfos.any (fun info => info.knownInhabited? == some false)) && pi.inhabited then
          throw "frontier enum has no inhabited variants but PointeeInfo.inhabited=true"
      if !isUnsafeWrapper then
        let allResolvedFlat := enumVars.flatMap fun (_, vInfos) => vInfos.filterMap (·.rf?)
        if allVarsRes && allResolvedFlat.all (·.pointee.freeze) && adt.freezeRule == .Structural then
          if !pi.freeze || !isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
            throw "frontier enum with all-Freeze resolved variants must have freeze=true and empty unsafe_cells"
        if !pi.freeze && !isEmptyNormCells (allNormCellsForLayout pi.layout) then
          let hasLiveCellVar := enumVars.any fun (_, vInfos) =>
            !(vInfos.any fun info => info.knownInhabited? == some false) &&
            (vInfos.filterMap (·.rf?)).any (fun rf => !isEmptyNormCells (normalizeUnsafeCells rf.pointee.unsafe_cells))
          if hasLiveCellVar && isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
            throw "frontier !Freeze enum with inhabited variant unsafe_cells cannot have empty unsafe_cells"
      checkPointeeOnlyEnumLayout? T bundle adt pi enumVars entry.pointeeFieldOffsets?
    | .Opaque | .Alias _ => pure ()
    let (poFExactOpt, poAllResolved) : Option (List (ResolvedTy × MarkerExact)) × MarkerExact := Id.run do
      if isUnsafePinned || (isPhantomPinned && adt.kind == .Opaque) then
        return (some [], .allTrue)
      else if adt.isUnsafeCell && adt.kind == .Opaque then
        return (env.tyArgs[0]?.map fun inner => [(inner, entryVarMarkerExact bundle env 0 true)], .allTrue)
      else
        let fieldIdsOpt : Option (List PolyTyId) := match adt.kind with
          | .Struct fs | .Union fs => some fs
          | .Enum vs => some (vs.flatMap fun (_, _, fs) => fs)
          | .Opaque | .Alias _ => none
        match fieldIdsOpt with
        | none => return (none, .allTrue)
        | some fids =>
          let mut acc : List (ResolvedTy × MarkerExact) := []
          for fid in fids do
            match resolvePoly? T bundle env fid true with
            | .ok rf => acc := acc ++ [(rf, polyTyMarkerExact T bundle env fid rf true)]
            | .error _ =>
              let tri := polyTyNicheMarkerTri bundle ne [] fid 32
              let fVal := tri.freeze.getD true
              let uVal := tri.unpin.getD true
              let uuVal := tri.unsafeUnpin.getD true
              let synthPi : PointeeInfo := {
                layout := .Sized Size.ZERO Align.ONE
                inhabited := true
                unsafe_cells := .Sized []
                freeze := fVal
                unpin := uVal && uuVal
              }
              let synthRf : ResolvedTy := {
                ty := .Bool
                pointee := synthPi
                rawUnpin? := some uVal
                rawUnsafeUnpin? := some uuVal
              }
              acc := acc ++ [(synthRf, tri.toExact)]
          return (some acc, .allTrue)
    checkEntryMarkerRules? bundle adt entry env pi r poFExactOpt poAllResolved
    return (.opaque isUnsafeWrapper isPhantomPinned, r)
  let env ← buildEntryEnv? T bundle entry
  let (spec, fExactOpt) ← match adt.kind with
    | .Struct fields =>
      let rFields ← fields.mapM (resolvePoly? T bundle env)
      let fExact := (fields.zip rFields).map fun (fid, rf) => (rf, polyTyMarkerExact T bundle env fid rf false)
      pure (.struct rFields adt.repr isUnsafeWrapper isPhantomPinned isUnit, some fExact)
    | .Union fields =>
      let rFields ← fields.mapM (resolvePoly? T bundle env)
      let fExact := (fields.zip rFields).map fun (fid, rf) => (rf, polyTyMarkerExact T bundle env fid rf false)
      pure (.union rFields adt.repr isPhantomPinned, some fExact)
    | .Enum variants =>
      let mut rVars : List (Int × List ResolvedTy) := []
      let mut fExact : List (ResolvedTy × MarkerExact) := []
      for (_, disc, fs) in variants do
        let rFs ← fs.mapM (resolvePoly? T bundle env)
        rVars := rVars ++ [(disc, rFs)]
        fExact := fExact ++ (fs.zip rFs).map fun (fid, rf) => (rf, polyTyMarkerExact T bundle env fid rf false)
      pure (.enum rVars adt.repr isPhantomPinned adt.enumDiscrTy, some fExact)
    | .Opaque =>
      if isUnsafeWrapper then
        let some inner := env.tyArgs[0]?
          | throw s!"UnsafeCell/UnsafePinned `{entry.name}` (#{entry.declId}) missing type argument 0"
        if inner.isPointeeOnly then
          throw s!"non-pointeeOnly UnsafeCell/UnsafePinned `{entry.name}` (#{entry.declId}) cannot wrap pointeeOnly type argument"
        let fExactOpt :=
          if isUnsafePinned then some []
          else some [(inner, entryVarMarkerExact bundle env 0 false)]
        pure (.struct [inner] { transparent := true } true isPinnedLeaf false, fExactOpt)
      else if isPhantomPinned then
        pure (.struct [] {} false true false, some [])
      else
        throw s!"truly opaque ADT `{entry.name}` (#{entry.declId}) requires pointeeOnly=true"
    | .Alias _ =>
      throw s!"oracle entry not permitted for type alias `{entry.name}` (#{entry.declId})"
  checkEntryMarkerRules? bundle adt entry env pi r fExactOpt .allTrue
  return (spec, r)

def buildEntrySpec? (T : Type) [Target T] (bundle : PolyBundle) (entry : OracleEntry) :
    Except String (AdtReprSpec × ResolvedTy) :=
  buildEntrySpecFresh? T bundle.withFreshClosures entry

def checkOracleEntryHasReprFresh (T : Type) [Target T] (prog : Program)
    (fresh : PolyBundle) (entry : OracleEntry) : Except String Unit := do
  let (spec, r) ← buildEntrySpecFresh? T fresh entry
  match checkAdtHasRepr T prog spec r fresh.cEnumMinBytes with
  | .ok () => pure ()
  | .error msg => throw s!"oracle entry `{entry.name}` (#{entry.declId}): {msg}"

def checkOracleEntryHasRepr (T : Type) [Target T] (prog : Program)
    (bundle : PolyBundle) (entry : OracleEntry) : Except String Unit :=
  checkOracleEntryHasReprFresh T prog bundle.withFreshClosures entry

def checkBundleOracleAuxFresh (T : Type) [Target T] (prog : Program) (fresh : PolyBundle) :
    List OracleEntry → Except String Unit
  | [] => .ok ()
  | e :: rest => do
    checkOracleEntryHasReprFresh T prog fresh e
    checkBundleOracleAuxFresh T prog fresh rest

def checkBundleOracleAux (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) :
    List OracleEntry → Except String Unit :=
  checkBundleOracleAuxFresh T prog bundle.withFreshClosures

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

def checkNoConflictingOracleEntries : List OracleEntry → Except String Unit
  | [] => .ok ()
  | e :: rest => do
    for other in rest do
      if e.matchesKey other.declId other.typeArgs other.constArgs other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly other.typeArgNicheTrees other.typeArgDynAssocs other.typeArgDynAssocArgKeys other.typeArgDynAssocValKeys other.typeArgNominalKeys other.typeArgRawMarkers ||
          e.matchesKeyDestructCompat other.declId other.typeArgs other.constArgs other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly other.typeArgNicheTrees other.typeArgDynAssocs other.typeArgDynAssocArgKeys other.typeArgDynAssocValKeys other.typeArgNominalKeys other.typeArgRawMarkers then
        if e.monoTy != other.monoTy || e.pointeeInfo != other.pointeeInfo || e.pointeeOnly != other.pointeeOnly || e.markerTraitsExact != other.markerTraitsExact || !oracleEntryRawMarkersCompat e other then
          throw s!"conflicting duplicate oracle entries for `{e.name}` (#{e.declId})"
    checkNoConflictingOracleEntries rest

def checkBundleOracle (T : Type) [Target T] (prog : Program) (bundle : PolyBundle) :
    Except String Unit := do
  checkNoConflictingOracleEntries bundle.oracle.entries
  let fresh := bundle.withFreshClosures
  checkBundleOracleAuxFresh T prog fresh fresh.oracle.entries

/-- Pairwise non-conflict invariant on oracle entries: any two entries whose lookup keys match
    (either strictly or up to `destructCompat`) agree on `monoTy`, `pointeeInfo`, `pointeeOnly`,
    `markerTraitsExact`, and effective raw `Unpin`/`UnsafeUnpin` markers. -/
def OracleNoConflicts (entries : List OracleEntry) : Prop :=
  List.Pairwise (fun e other =>
    (e.matchesKey other.declId other.typeArgs other.constArgs
      other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly other.typeArgNicheTrees other.typeArgDynAssocs other.typeArgDynAssocArgKeys other.typeArgDynAssocValKeys other.typeArgNominalKeys other.typeArgRawMarkers ||
     e.matchesKeyDestructCompat other.declId other.typeArgs other.constArgs
      other.typeArgPointees other.resolvedTraitArgs other.typeArgPointeeOnly other.typeArgNicheTrees other.typeArgDynAssocs other.typeArgDynAssocArgKeys other.typeArgDynAssocValKeys other.typeArgNominalKeys other.typeArgRawMarkers) = true →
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

/-- Query `rustc`'s fixed layout for an instantiation (useful when matching `rustc`-folded
    constants such as `const { size_of::<T>() }`). -/
def PolyBundle.rustcLayoutOf? (bundle : PolyBundle) (declId : Nat)
    (typeArgs : List Ty) (constArgs : List Int)
    (typeArgPointees : List PointeeInfo := [])
    (traitArgs : List ResolvedTraitRef := [])
    (typeArgPointeeOnly : List Bool := [])
    (typeArgNicheTrees : List ReprCNicheTree := [])
    (typeArgDynAssocs : List (List (Nat × Nat × List Nat × Option DynAssocVal)) := [])
    (typeArgDynAssocArgKeys : List (List (Option DynTraitArgKey)) := [])
    (typeArgDynAssocValKeys : List (List NominalTyKey) := [])
    (typeArgNominalKeys : List NominalTyKey := [])
    (typeArgRawMarkers : List (Option (Bool × Bool)) := []) : Option OracleEntry :=
  bundle.oracle.lookup? declId typeArgs constArgs typeArgPointees traitArgs typeArgPointeeOnly typeArgNicheTrees typeArgDynAssocs typeArgDynAssocArgKeys typeArgDynAssocValKeys typeArgNominalKeys typeArgRawMarkers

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
    effectiveBundle.oracle.lookup? e.declId e.typeArgs e.constArgs e.typeArgPointees e.resolvedTraitArgs e.typeArgPointeeOnly e.typeArgNicheTrees e.typeArgDynAssocs e.typeArgDynAssocArgKeys e.typeArgDynAssocValKeys e.typeArgNominalKeys e.typeArgRawMarkers = some e

end MiniRust.Poly
