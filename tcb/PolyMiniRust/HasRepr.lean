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
  | 0 => true
  | fuel' + 1 =>
    if h : trId < bundle.traitRefs.size then
      match bundle.traitRefs[trId] with
      | .Clause depth cid _ => depth == 0 && cid == clauseIdx
      | .ParentClause base _ _ _ _ => traitRefUsesClause bundle clauseIdx base fuel'
      | .ItemClause base _ _ _ _ _ trArgs _ _ =>
        traitRefUsesClause bundle clauseIdx base fuel' ||
        trArgs.any (traitRefUsesClause bundle clauseIdx · fuel')
      | .TraitImpl _ _ _ _ trArgs =>
        trArgs.any (traitRefUsesClause bundle clauseIdx · fuel')
      | .BuiltinOrAuto _ _ _ _ _ _ => false
      | _ => false
    else false
termination_by structural fuel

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

private def isVTableRefPointeeFor (bundle : PolyBundle) (mutbl : Mutability)
    (ptNk : NominalTyKey) (vtName : TraitName) : Bool :=
  mutbl == .Immutable &&
  match ptNk with
  | .adt dId [] [] =>
    match (bundle.adts.find? (·.id == dId)).bind (·.vtableTraitId?) with
    | some vtTid => vtName == ⟨mkName vtTid⟩
    | none => false
  | _ => false

private def isValidPatternPtrNonNullBase (bundle : PolyBundle) (nk : NominalTyKey)
    (fuel : Nat := 40) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match nk with
    | .unknown | .nonNull _ | .dynMetadata _ | .ref _ _ | .box _ _ => true
    | .pattern inner _ => isValidPatternPtrNonNullBase bundle inner fuel'
    | .adt dId _ _ =>
      (bundle.adts.find? (·.id == dId)).map (·.isBox) |>.getD false
    | _ => false
termination_by structural fuel

private def unwrapNominalPatternInt? : NominalTyKey → Option IntType
  | .int it => some it
  | .pattern base none => unwrapNominalPatternInt? base
  | _ => none

private def isGlobalAllocNominalKey (bundle : PolyBundle) : NominalTyKey → Bool
  | .adt allocId [] [] =>
    (bundle.adts.find? (·.id == allocId)).map (·.isGlobalAlloc) |>.getD false
  | _ => false

private def validateEntryNominalKey? (bundle : PolyBundle) (nk : NominalTyKey)
    (ty? : Option Ty) (isPo : Bool) (fuel : Nat := 32) : Except String Unit := do
  match fuel with
  | 0 => throw "validateEntryNominalKey? fuel exhausted"
  | fuel' + 1 =>
    match nk with
    | .int it =>
      if let some t := ty? then
        if t != .Int it then
          throw s!"nominalKey .int {repr it} disagrees with ty {repr t}"
    | .bool =>
      if let some t := ty? then
        if t != .Bool then
          throw s!"nominalKey .bool disagrees with ty {repr t}"
    | .char =>
      if let some t := ty? then
        if t != IntType.charType then
          throw s!"nominalKey .char disagrees with ty {repr t}"
    | .rawByte =>
      if let some t := ty? then
        if t != rawByteTy then
          throw s!"nominalKey .rawByte disagrees with ty {repr t}"
    | .never =>
      if let some t := ty? then
        if t != neverTy then
          throw s!"nominalKey .never disagrees with ty {repr t}"
    | .ref m p =>
      if let some t := ty? then
        let ok : Bool := match t with
          | .Ptr (.Ref m' _) => m == m'
          | .Ptr (.VTablePtr vtName) => isVTableRefPointeeFor bundle m p vtName
          | _ => false
        if !ok then
          throw s!"nominalKey .ref disagrees with ty {repr t}"
      validateEntryNominalKey? bundle p none true fuel'
    | .box p alloc? =>
      if let some a := alloc? then
        if !isGlobalAllocNominalKey bundle a then
          throw s!"out-of-scope: custom-box-allocator: nominalKey .box allocator {repr a} must be alloc::alloc::Global"
      if let some t := ty? then
        if !(t matches .Ptr (.Box _)) then
          throw s!"nominalKey .box disagrees with ty {repr t}"
      validateEntryNominalKey? bundle p none true fuel'
      if let some a := alloc? then
        validateEntryNominalKey? bundle a none true fuel'
    | .nonNull p =>
      if let some t := ty? then
        if !(t matches .PatternedPrim (.Ptr (.Raw _)) .PatternedPtrNonNull) then
          throw s!"nominalKey .nonNull disagrees with ty {repr t}"
      validateEntryNominalKey? bundle p none true fuel'
    | .dynMetadata p =>
      if let some t := ty? then
        let ok : Bool := match t with
          | .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull => true
          | _ => false
        if !ok then
          throw s!"nominalKey .dynMetadata disagrees with ty {repr t}"
      validateEntryNominalKey? bundle p none true fuel'
    | .ptrMetadata p =>
      if let some t := ty? then
        let ok : Bool := match t with
          | .Tuple [] head none => head.«end».bytes == 0
          | .Int _ => true
          | .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull => true
          | _ => false
        if !ok then
          throw s!"nominalKey .ptrMetadata disagrees with ty {repr t}"
      validateEntryNominalKey? bundle p none true fuel'
    | .array elem len =>
      match ty? with
      | some (.Array ety elen) =>
        if elen != len then
          throw s!"nominalKey .array length {len} disagrees with ty length {elen}"
        validateEntryNominalKey? bundle elem (some ety) (isPo || len == 0) fuel'
      | some t =>
        throw s!"nominalKey .array disagrees with ty {repr t}"
      | none =>
        validateEntryNominalKey? bundle elem none (isPo || len == 0) fuel'
    | .slice elem =>
      match ty? with
      | some (.Slice ety) =>
        validateEntryNominalKey? bundle elem (some ety) isPo fuel'
      | some t =>
        throw s!"nominalKey .slice disagrees with ty {repr t}"
      | none =>
        validateEntryNominalKey? bundle elem none isPo fuel'
    | .pattern elem patOpt =>
      match patOpt with
      | none =>
        validateEntryNominalKey? bundle elem ty? isPo fuel'
      | some pat =>
        if pat == .PatternedPtrNonNull && !isValidPatternPtrNonNullBase bundle elem then
          throw s!"nominalKey .pattern(.PatternedPtrNonNull) invalid base {repr elem}"
        if (pat matches .PatternedInt _) && (unwrapNominalPatternInt? elem).isNone then
          throw s!"nominalKey .pattern(.PatternedInt) requires integer base {repr elem}"
        match ty? with
        | some (.PatternedPrim bt pat') =>
          if pat' != pat then
            throw s!"nominalKey .pattern {repr pat} disagrees with ty pattern {repr pat'}"
          validateEntryNominalKey? bundle elem (some bt) isPo fuel'
        | some t =>
          throw s!"nominalKey .pattern disagrees with ty {repr t}"
        | none =>
          validateEntryNominalKey? bundle elem none isPo fuel'
    | .adt dId subNoms _ =>
      let some a := bundle.adts.find? (·.id == dId)
        | throw s!"nominalKey references missing PolyAdtDecl #{dId}"
      if a.kind matches .Alias _ then
        throw s!"nominalKey references unexpanded type alias #{dId} ({a.name})"
      if a.isBox then
        if let some aNk := subNoms[1]? then
          if !isGlobalAllocNominalKey bundle aNk then
            throw s!"out-of-scope: custom-box-allocator: nominalKey Box allocator {repr aNk} must be alloc::alloc::Global"
      let lenOk := subNoms.length == a.numTypeVars ||
        (a.isBox && (subNoms.length == 1 || subNoms.length == 2))
      if !lenOk then
        throw s!"nominalKey .adt #{dId} ({a.name}) type arg count {subNoms.length} != numTypeVars {a.numTypeVars}"
      for sn in subNoms do
        validateEntryNominalKey? bundle sn none true fuel'
    | .unknown =>
      if let some t := ty? then
        let u8IntTy : IntType := { signed := .Unsigned, size := Size.fromBytesConst 1 }
        let ok : Bool := match t with
          | .Ptr (.Raw _) | .Ptr .FnPtr | .Ptr (.VTablePtr _) | .TraitObject _
          | .PatternedPrim (.Ptr (.Raw _)) _ => true
          | .Tuple [] head none => head.«end».bytes == 0
          | .Tuple [(off0, .Array elemTy arrLen)] head none =>
            isPo && off0 == Size.ZERO && elemTy == .Int u8IntTy && head.packed_align.isNone &&
            let fSz := head.«end».bytes.toNat
            let alBytes := head.align.bytes.toNat
            arrLen == Int.ofNat fSz &&
            (fSz == 2 || fSz == 4 || fSz == 8 || fSz == 16) &&
            (alBytes == fSz || (fSz == 8 && alBytes == 4) || (fSz == 16 && (alBytes == 8 || alBytes == 4)))
          | _ => false
        if !ok then
          throw s!"nominalKey .unknown disallowed for ty {repr t}"
termination_by structural fuel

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

private def checkDiscrWfFuel (size : Size) (variants : SpecMap Int Variant)
    (d : Discriminator) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match d with
    | .Known disc => (variants.get disc).isSome
    | .Invalid => true
    | .Branch offset vty fallback children =>
      vty.checkWf.isOk &&
      decide (offset + vty.size ≤ size) &&
      checkDiscrWfFuel size variants fallback fuel' &&
      let entries := children.entries
      (entries.zipIdx).all fun (((start, «end»), sub), idx) =>
        vty.canRepresent start &&
        vty.canRepresent («end» - 1) &&
        decide (start < «end») &&
        ((entries.zipIdx).all fun (((os, oe), _), oidx) =>
          decide (oe ≤ start) || decide (os ≥ «end») || idx == oidx) &&
        checkDiscrWfFuel size variants sub fuel'
termination_by structural fuel

@[nospecialize] private def checkTyLayoutWfBool (T : Type) [Target T] (prog : Program) (ty : Ty) : Bool :=
  match ty.layout? T with
  | none => false
  | some lay =>
    (lay.checkWf T prog).isOk &&
    lay.checkAligned.isOk &&
    lay.metaKind == ty.metaKind

@[nospecialize] private def checkTyWfFuel (T : Type) [Target T] (prog : Program)
    (ty : Ty) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if !checkTyLayoutWfBool T prog ty then false
    else match ty with
    | .Int it => it.checkWf.isOk
    | .Bool => true
    | .Ptr pt => (pt.checkWf T prog).isOk
    | .PatternedPrim bt pat =>
      if !checkTyWfFuel T prog bt fuel' then false
      else match bt, pat with
        | .Int it, .PatternedInt niches =>
          niches.all fun (s, e) => decide (s < e) && it.canRepresent s && it.canRepresent (e - 1)
        | .Ptr (.Raw _), .PatternedPtrNonNull => true
        | _, _ => false
    | .Tuple sfs head uf? =>
      let withSz := sfs.map fun (off, fty) =>
        let sz := match fty.layout? T with | some (.Sized sz _) => sz | _ => Size.ZERO
        (off, fty, sz)
      let sorted := SpecList.sortByKey withSz fun (off, _, sz) => (off, sz)
      let headOk : Bool := Id.run do
        let mut lastEnd := Size.ZERO
        for (off, fty, _) in sorted do
          if !checkTyWfFuel T prog fty fuel' then return false
          if off < lastEnd then return false
          match fty.layout? T with
          | some (.Sized sz _) => lastEnd := off + sz
          | _ => return false
        return decide (head.«end» ≥ lastEnd)
      let tailOk := match uf? with
        | none => true
        | some u =>
          checkTyWfFuel T prog u fuel' &&
          match u.layout? T with | some ulay => !ulay.isSized | none => false
      headOk && tailOk && (head.checkWf T).isOk &&
      (head.packed_align.isNone || uf?.isSome)
    | .Array elem cnt =>
      decide (cnt ≥ 0) && checkTyWfFuel T prog elem fuel' &&
      (match elem.layout? T with | some (.Sized _ _) => true | _ => false)
    | .Slice elem =>
      checkTyWfFuel T prog elem fuel' &&
      (match elem.layout? T with | some (.Sized _ _) => true | _ => false)
    | .Union fs chunks sz _ =>
      let fsOk := fs.all fun (off, fty) =>
        checkTyWfFuel T prog fty fuel' &&
        match fty.layout? T with
        | some (.Sized fsz _) => decide (sz ≥ off + fsz)
        | _ => false
      let chunksOk : Bool := Id.run do
        let mut lastEnd := Size.ZERO
        for (off, csz) in chunks do
          if off < lastEnd then return false
          lastEnd := off + csz
        return decide (sz ≥ lastEnd)
      fsOk && chunksOk
    | .Enum ⟨variants⟩ dty discr sz al =>
      dty.checkWf.isOk &&
      variants.all (fun (d, v) =>
        dty.canRepresent d &&
        checkTyWfFuel T prog v.ty fuel' &&
        (match v.ty.layout? T with
         | some (.Sized vsz val) => vsz == sz && decide (val ≤ al)
         | _ => false) &&
        v.tagger.entries.all (fun (off, (vt, val)) =>
          vt.checkWf.isOk && vt.canRepresent val && decide (off + vt.size ≤ sz))) &&
      checkDiscrWfFuel sz ⟨variants⟩ discr fuel'
    | .TraitObject tname => prog.traits.containsKey tname
termination_by structural fuel

private def tyInhabitedFuel (ty : Ty) (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match ty with
    | .Bool | .Int _ | .Union _ _ _ _ => true
    | .Ptr p =>
      match p.safePointee with
      | some pi => pi.inhabited
      | none => true
    | .PatternedPrim inner pat =>
      tyInhabitedFuel inner fuel' && patternedPrimStepInhabited inner pat
    | .Tuple flds _ unsized =>
      unsized.isNone && flds.all (fun (_, fty) => tyInhabitedFuel fty fuel')
    | .Array elem cnt => cnt == 0 || tyInhabitedFuel elem fuel'
    | .Enum ⟨entries⟩ _ _ _ _ =>
      entries.any (fun (_, v) => tyInhabitedFuel v.ty fuel')
    | .Slice _ | .TraitObject _ => false
termination_by structural fuel

private def isSysrootCoreTraitDecl (bundle : PolyBundle) (td : PolyTraitDecl) : Bool :=
  td.isSysrootCore || (!bundle.traits.any (·.isSysrootCore) && td.langItem.isSome)

private def isBuiltinOrAutoTraitDecl (bundle : PolyBundle) (td : PolyTraitDecl) : Bool :=
  isSysrootCoreTraitDecl bundle td &&
  match td.langItem with
  | some "Destruct" | some "Sized" | some "MetaSized" | some "PointeeSized"
  | some "Copy" | some "Clone" | some "Unpin" | some "UnsafeUnpin"
  | some "Freeze" | some "Send" | some "Sync" | some "Tuple"
  | some "Pointee" | some "PointeeTrait" | some "DiscriminantKind"
  | some "FnOnce" | some "FnMut" | some "Fn"
  | some "UnwindSafe" | some "RefUnwindSafe" => true
  | _ =>
    td.name.startsWith "core::marker::" ||
    td.name == "core::ptr::metadata::Pointee" ||
    td.name == "core::clone::Clone" ||
    td.name == "core::ops::function::FnOnce" ||
    td.name == "core::ops::function::FnMut" ||
    td.name == "core::ops::function::Fn" ||
    td.name == "core::panic::unwind_safe::UnwindSafe" ||
    td.name == "core::panic::unwind_safe::RefUnwindSafe"

@[nospecialize] private def validateDirectResolvedTy? (T : Type) [Target T] (stubProg : Program)
    (entryName : String) (entryDeclId : Nat) (label : String) (rt : ResolvedTy) :
    Except String Unit := do
  if !(rt.pointee.checkWf T stubProg).isOk || !(rt.pointee.layout.checkAligned).isOk then
    throw s!"oracle entry `{entryName}` (#{entryDeclId}) {label} pointee failed WF"
  if !(checkTyWfFuel T stubProg rt.ty 64) || rt.ty.layout? T != some rt.pointee.layout then
    throw s!"oracle entry `{entryName}` (#{entryDeclId}) {label} ty failed WF/layout"
  if rt.pointee.layout.isSized && tyInhabitedFuel rt.ty 64 != rt.pointee.inhabited then
    throw s!"oracle entry `{entryName}` (#{entryDeclId}) {label} ty inhabited != pointee inhabited"

@[nospecialize] private def validateDirectResolvedTraitRef? (T : Type) [Target T] (bundle : PolyBundle)
    (stubProg : Program) (baseTyArgs : List ResolvedTy) (entryName : String) (entryDeclId : Nat)
    (isProjecting : Bool) (rtr : ResolvedTraitRef) (fuel : Nat := 24) : Except String Unit := do
  match fuel with
  | 0 => throw s!"oracle entry `{entryName}` (#{entryDeclId}) resolvedTraitArg validation fuel exhausted"
  | fuel' + 1 =>
    match rtr with
    | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => pure ()
    | .Builtin tid assocs isCopyClone =>
      let some td := bundle.traits.find? (·.id == tid)
        | throw s!"oracle entry `{entryName}` (#{entryDeclId}) has empty traitRefs with unknown Builtin trait #{tid}"
      if !isBuiltinOrAutoTraitDecl bundle td then
        throw s!"oracle entry `{entryName}` (#{entryDeclId}) has empty traitRefs with non-builtin trait `{td.name}` (#{tid})"
      if isCopyClone then
        let isCC := td.langItem == some "Copy" || td.langItem == some "Clone" ||
          td.name == "core::marker::Copy" || td.name == "core::clone::Clone"
        if !isCC then
          throw s!"oracle entry `{entryName}` (#{entryDeclId}) has isCopyClone on non-Copy/Clone trait `{td.name}`"
      if !assocs.isEmpty then
        let isPointee := td.langItem == some "Pointee" || td.langItem == some "PointeeTrait" ||
          td.name == "core::ptr::metadata::Pointee"
        let isDisc := td.langItem == some "DiscriminantKind" || td.name == "core::marker::DiscriminantKind"
        let isFn := td.langItem == some "FnOnce" || td.langItem == some "FnMut" || td.langItem == some "Fn" ||
          td.name == "core::ops::function::FnOnce" || td.name == "core::ops::function::FnMut" || td.name == "core::ops::function::Fn"
        if !isPointee && !isDisc && !isFn then
          throw s!"oracle entry `{entryName}` (#{entryDeclId}) has empty traitRefs with assoc types on Builtin trait `{td.name}`"
        for (assocId, rt) in assocs do
          validateDirectResolvedTy? T stubProg entryName entryDeclId s!"Builtin assoc #{assocId}" rt
          if isPointee then
            let okMeta := assocId == 0 && (rt.ty == unitTy ||
              rt.ty == .Int { signed := .Unsigned, size := Target.ptrSize T } ||
              rt.ty == .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)
            if !okMeta then
              throw s!"oracle entry `{entryName}` (#{entryDeclId}) invalid Pointee::Metadata assoc type"
          else if isDisc then
            let okDisc := assocId == 0 && (match rt.ty with | .Int _ => true | _ => false)
            if !okDisc then
              throw s!"oracle entry `{entryName}` (#{entryDeclId}) invalid DiscriminantKind::Discriminant assoc type"
          else if isFn then
            if assocId != 0 then
              throw s!"oracle entry `{entryName}` (#{entryDeclId}) invalid Fn::Output assoc id #{assocId}"
    | .Impl implId implTys implConsts implTrs =>
      let some timpl := bundle.traitImpls.find? (·.id == implId)
        | throw s!"oracle entry `{entryName}` (#{entryDeclId}) has empty traitRefs with unknown TraitImpl #{implId}"
      if implTys.length != timpl.numTypeVars || implConsts.length != timpl.numConstVars ||
          implTrs.length != timpl.numTraitClauses then
        throw s!"oracle entry `{entryName}` (#{entryDeclId}) TraitImpl #{implId} arity mismatch"
      for rt in implTys do
        validateDirectResolvedTy? T stubProg entryName entryDeclId s!"TraitImpl #{implId} type arg" rt
      for subTr in implTrs do
        validateDirectResolvedTraitRef? T bundle stubProg baseTyArgs entryName entryDeclId isProjecting subTr fuel'
      if isProjecting then
        let implEnv : MonoEnv := { tyArgs := implTys, constArgs := implConsts, traitArgs := implTrs }
        for pty in timpl.implTypeArgs do
          let _ ← resolvePoly? T bundle implEnv pty true
    | .Dyn tid dTys _ dAssocs _ _ _ _ _ =>
      let some _ := bundle.traits.find? (·.id == tid)
        | throw s!"oracle entry `{entryName}` (#{entryDeclId}) has empty traitRefs with unknown Dyn trait #{tid}"
      for rt in dTys do
        validateDirectResolvedTy? T stubProg entryName entryDeclId s!"Dyn trait #{tid} type arg" rt
      for (_, _, _, rt?) in dAssocs do
        if let some rt := rt? then
          validateDirectResolvedTy? T stubProg entryName entryDeclId s!"Dyn trait #{tid} assoc" rt
      let dynWitnessOk : Bool := baseTyArgs.any fun rArg =>
        (rArg.ty == .TraitObject ⟨mkName tid⟩ || rArg.pointee.layout == .TraitObject ⟨mkName tid⟩) &&
        dAssocs.all fun (t, a, sp, rt?) =>
          rArg.dynAssocs.any fun (t', a', sp', dav?) =>
            t == t' && a == a' && sp == sp' && rt?.map (·.toDynAssocVal) == dav?
      if !dynWitnessOk then
        throw s!"oracle entry `{entryName}` (#{entryDeclId}) Dyn trait #{tid} not justified by any TraitObject type arg"
termination_by structural fuel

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
  let stubProg := traitsStubProgram bundle
  for (rArg, idx) in rTypeArgs.zipIdx do
    if !(rArg.pointee.checkWf T stubProg).isOk then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} PointeeInfo.checkWf failed"
    if !(rArg.pointee.layout.checkAligned).isOk then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} PointeeInfo.layout.checkAligned failed"
    if !checkTyWfFuel T stubProg rArg.ty 64 then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} Ty.checkWf failed"
    if rArg.ty.layout? T != some rArg.pointee.layout then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} ty layout {repr (rArg.ty.layout? T)} != pointee layout {repr rArg.pointee.layout}"
    if rArg.pointee.layout.isSized && tyInhabitedFuel rArg.ty 64 != rArg.pointee.inhabited then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} ty inhabited {tyInhabitedFuel rArg.ty 64} != pointee inhabited {rArg.pointee.inhabited}"
    validateEntryNominalKey? bundle rArg.nominalKey (some rArg.ty) rArg.isPointeeOnly
    for vk in rArg.dynAssocValKeys do
      validateEntryNominalKey? bundle vk none true
    for dk? in rArg.dynAssocArgKeys do
      if let some (ts, _) := dk? then
        for tk in ts do
          validateEntryNominalKey? bundle tk none true
  let baseEnv : MonoEnv := { tyArgs := rTypeArgs, constArgs := entry.constArgs, traitArgs := [] }
  let isAssocFreeBuiltin (tid : Nat) : Bool := match bundle.traits.find? (·.id == tid) with
    | some td =>
      match td.langItem with
      | some "Destruct" | some "Sized" | some "MetaSized" | some "PointeeSized"
      | some "Copy" | some "Clone" | some "Unpin" | some "UnsafeUnpin"
      | some "Freeze" | some "Send" | some "Sync" => true
      | _ => false
    | none => false
  let (rTraitArgs, rTraitWitnesses) ←
    if !entry.resolvedTraitArgs.isEmpty then
      if !entry.traitRefs.isEmpty then
        if entry.traitRefs.length != entry.resolvedTraitArgs.length then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) traitRefs disagree with resolvedTraitArgs"
        let pairs ← (entry.traitRefs.zip entry.resolvedTraitArgs).mapM fun (trId, expTr) =>
          match resolveTraitRefWithParents? T bundle baseEnv trId with
          | .ok p => pure p
          | .error err =>
            let trDeclId? : Option Nat :=
              match bundle.traitRefs[trId]? with
              | some (.TraitImpl _ tid ..) | some (.Clause _ _ tid) | some (.ParentClause _ _ tid ..)
              | some (.SelfId tid) | some (.BuiltinOrAuto tid ..) | some (.ItemClause _ _ _ tid ..)
              | some (.Dyn tid ..) => some tid
              | _ => none
            match expTr with
            | .UnknownDestruct =>
              let okDestruct := match trDeclId?.bind (fun tid => bundle.traits.find? (·.id == tid)) with
                | some td => td.langItem == some "Destruct"
                | none => false
              if okDestruct then pure (expTr, TraitParentWitness.empty)
              else throw err
            | .Builtin tid [] _ =>
              if isAssocFreeBuiltin tid && trDeclId? == some tid then pure (expTr, TraitParentWitness.empty)
              else throw err
            | _ => throw err
        let rec traitRefEnvCompat (a b : ResolvedTraitRef) (fuel : Nat := 32) : Bool :=
          match fuel with
          | 0 => false
          | fuel' + 1 =>
            if a.destructCompat b then true
            else match a, b with
              | .Impl implId .., .Builtin tid [] _ | .Builtin tid [] _, .Impl implId .. =>
                isAssocFreeBuiltin tid &&
                match bundle.traitImpls.find? (·.id == implId) with
                | some timpl => timpl.traitId == tid
                | none => false
              | .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2 =>
                id1 == id2 && ts1 == ts2 && cs1 == cs2 &&
                trs1.length == trs2.length &&
                (trs1.zip trs2).all (fun (x, y) => traitRefEnvCompat x y fuel')
              | _, _ => false
        for ((fromTr, _), expTr) in pairs.zip entry.resolvedTraitArgs do
          if !traitRefEnvCompat fromTr expTr then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) traitRefs disagree with resolvedTraitArgs"
        let fromWitnesses := normTraitArgParents (pairs.map Prod.snd)
        let rWs := if !fromWitnesses.isEmpty then fromWitnesses else normTraitArgParents entry.resolvedTraitArgWitnesses
        pure (entry.resolvedTraitArgs, rWs)
      else
        for (rtr, i) in entry.resolvedTraitArgs.zipIdx do
          let isProj := adtClauseProjects bundle adt i [(adt.id, i)] 24
          validateDirectResolvedTraitRef? T bundle stubProg baseEnv.tyArgs entry.name entry.declId isProj rtr 24
          if adt.traitClauseSpecs.isEmpty then
            match rtr with
            | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => pure ()
            | .Builtin _ [] _ => pure ()
            | _ =>
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) has empty traitRefs and missing PolyAdtDecl.traitClauseSpecs for clause #{i}"
        pure (entry.resolvedTraitArgs, normTraitArgParents entry.resolvedTraitArgWitnesses)
    else
      let pairs ← entry.traitRefs.mapM (resolveTraitRefWithParents? T bundle baseEnv)
      let fromWitnesses := normTraitArgParents (pairs.map Prod.snd)
      let rWs := if !fromWitnesses.isEmpty then fromWitnesses else normTraitArgParents entry.resolvedTraitArgWitnesses
      pure (pairs.map Prod.fst, rWs)
  if rTraitArgs.length != adt.numTraitClauses then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) traitArgs length {rTraitArgs.length} != numTraitClauses {adt.numTraitClauses}"
  if !adt.traitClauseSpecs.isEmpty && adt.traitClauseSpecs.length != adt.numTraitClauses then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) PolyAdtDecl.traitClauseSpecs length {adt.traitClauseSpecs.length} != numTraitClauses {adt.numTraitClauses}"
  for (tr, i) in rTraitArgs.zipIdx do
    match tr with
    | .NoopDestruct | .UnknownDestruct =>
      let ok := match adt.destructClauseMask with
        | some mask => mask.getD i false
        | none => !adtClauseProjects bundle adt i [(adt.id, i)] 24
      if !ok then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) uses {repr tr} for non-Destruct trait clause #{i}"
    | _ => pure ()
  return { baseEnv with traitArgs := rTraitArgs, traitArgParents := rTraitWitnesses }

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

/-- Auto traits (`Freeze`, `Unpin`, `UnsafeUnpin`) are coinductive in `rustc` across both structural
    fields and positive user `impl<T: Marker> Marker for Adt<T>` rules (`.IfTypeVars _ _ false`,
    `R41C-H1`). Only negative conditional marker impls (`.IfTypeVars mvs _ true` with `!mvs.isEmpty`)
    flip polarity on their type arguments, so outer coinductive hypotheses crossing them are poisoned
    to return `.allNone` on cycle hit in $O(1)$. -/
private def hasNegCustomMarkerVars (adt : PolyAdtDecl) : Bool :=
  if adt.isPhantomData || adt.isUnsafeCell || adt.isBox || adt.isPhantomPinned || adt.isUnsafePinned then
    false
  else
    let hasNegMvs : PolyUnpinRule → Bool
      | .IfTypeVars mvs _ true => !mvs.isEmpty
      | _ => false
    hasNegMvs adt.freezeRule || hasNegMvs adt.unpinRule || hasNegMvs adt.unsafeUnpinRule

private def cycleRuleVal (rule : PolyUnpinRule) (argTris : List MarkerTri)
    (argSized? : List (Option Bool)) (kind : MarkerTraitKind) (isOpaque : Bool) : Option Bool :=
  evalTriRule rule argTris argSized? kind (if isOpaque then none else some true)

mutual
  private def nominalKeyStructuralMarkerTri (bundle : PolyBundle) (k : NominalTyKey)
      (visited : List (SemMarkerVisitKey × Bool)) (fuel : Nat) : MarkerTri :=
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
          let argVis :=
            if hasNegCustomMarkerVars fAdt then visited.map (fun (vk, _) => (vk, true))
            else visited
          let argTris := nomArgs.map (nominalKeyStructuralMarkerTri bundle · argVis fuel')
          let argSized? := nomArgs.map (nominalKeySized? bundle · 16)
          adtStructuralMarkerTri bundle fAdt cArgs argTris argSized? visited true fuel'
      | .unknown => .allNone

  private def adtStructuralMarkerTri (bundle : PolyBundle) (fAdt : PolyAdtDecl)
      (cArgs : List Int) (argTris : List MarkerTri) (argSized? : List (Option Bool))
      (visited : List (SemMarkerVisitKey × Bool)) (allowVisit : Bool)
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
      else if fAdt.isUnsafeCell && fAdt.numTypeVars > 0 then
        let t0 := argTris.getD 0 .allNone
        ⟨some false, t0.unpin, t0.unsafeUnpin⟩
      else
        let effFreezeRule : PolyUnpinRule :=
          if fAdt.isUnsafeCell then .Always false else fAdt.freezeRule
        let isOpaque := fAdt.kind == .Opaque
        let visitKey : SemMarkerVisitKey := (fAdt.id, argTris, argSized?, cArgs)
        if allowVisit && visited.any (fun (vk, neg) => neg && vk == visitKey) then
          .allNone
        else if allowVisit && visited.any (fun (vk, neg) => !neg && vk == visitKey) then
          ⟨cycleRuleVal effFreezeRule argTris argSized? .freeze isOpaque,
           cycleRuleVal fAdt.unpinRule argTris argSized? .unpin isOpaque,
           cycleRuleVal fAdt.unsafeUnpinRule argTris argSized? .unsafeUnpin isOpaque⟩
        else
          let visited' := if allowVisit then (visitKey, false) :: visited else visited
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
            ⟨evalTriRule effFreezeRule argTris argSized? .freeze structTri.freeze,
             evalTriRule fAdt.unpinRule argTris argSized? .unpin structTri.unpin,
             evalTriRule fAdt.unsafeUnpinRule argTris argSized? .unsafeUnpin structTri.unsafeUnpin⟩

  private def polyTyStructuralMarkerTri (bundle : PolyBundle)
      (argConsts : List Int) (argTris : List MarkerTri) (argSized? : List (Option Bool))
      (visited : List (SemMarkerVisitKey × Bool))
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
        | .TraitType trId assocId _ _ _ =>
          let isAlwaysMarkerTrueAssoc : Bool :=
            assocId == 0 &&
            match bundle.traitRefs[trId]? with
            | some (.Clause _ _ tid) | some (.ParentClause _ _ tid ..) | some (.BuiltinOrAuto tid ..)
            | some (.TraitImpl _ tid ..) | some (.SelfId tid) | some (.Dyn tid ..) =>
              match bundle.traits.find? (·.id == tid) with
              | some td =>
                isSysrootCoreTraitDecl bundle td && (
                  td.langItem == some "DiscriminantKind" || td.name == "core::marker::DiscriminantKind" ||
                  td.langItem == some "Pointee" || td.langItem == some "PointeeTrait" ||
                  td.name == "core::ptr::metadata::Pointee")
              | none => false
            | _ => false
          if isAlwaysMarkerTrueAssoc then .allTrue else .allNone
        | .TypeVar depth vid =>
          if depth != 0 then .allNone
          else argTris.getD vid .allNone
        | .Adt subId subTArgs subCArgs _ =>
          match bundle.adts.find? (·.id == subId) with
          | none => .allNone
          | some subAdt =>
            let argVis :=
              if hasNegCustomMarkerVars subAdt then visited.map (fun (vk, _) => (vk, true))
              else visited
            let subArgTris := subTArgs.map (polyTyStructuralMarkerTri bundle argConsts argTris argSized? argVis · fuel')
            let subArgSized? := subTArgs.map (polyTySized? bundle argSized? · 16)
            match subCArgs.mapM (fun | .Int v _ => some v | .Var 0 vid => argConsts[vid]? | _ => none) with
            | some sc =>
              adtStructuralMarkerTri bundle subAdt sc subArgTris subArgSized? visited true fuel'
            | none =>
              adtStructuralMarkerTri bundle subAdt [] subArgTris subArgSized? visited false fuel'
      else .allNone
end

def nominalKeyStructuralMarkers? (bundle : PolyBundle) (k : NominalTyKey)
    (fuel : Nat := 40) : Option Bool × Option Bool × Option Bool :=
  let tri := nominalKeyStructuralMarkerTri bundle k [] fuel
  (tri.freeze, tri.unpin, tri.unsafeUnpin)

private def polyTyContainsTraitType (bundle : PolyBundle) (id : PolyTyId)
    (argFromTraitType : List Bool := []) (fuel : Nat := 16) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if h : id < bundle.polyTypes.size then
      match bundle.polyTypes[id] with
      | .TraitType .. => true
      | .TypeVar depth vid =>
        if depth == 0 then argFromTraitType.getD vid false else false
      | .Ref _ pt | .RawPtr pt | .Box pt none | .Array pt _ | .Slice pt
      | .Pattern pt _ | .PtrMetadata pt | .DynMetadata pt =>
        polyTyContainsTraitType bundle pt argFromTraitType fuel'
      | .Box pt (some allocId) =>
        polyTyContainsTraitType bundle pt argFromTraitType fuel' ||
        polyTyContainsTraitType bundle allocId argFromTraitType fuel'
      | .DynTrait _ assocs _ _ assocTraitArgs =>
        assocs.any (fun (_, _, _, p?) => (p?.map (polyTyContainsTraitType bundle · argFromTraitType fuel')).getD false) ||
        assocTraitArgs.any (fun a? => (a?.map (fun (ts, _) => ts.any (polyTyContainsTraitType bundle · argFromTraitType fuel'))).getD false)
      | .Adt declId tArgs _ _ =>
        tArgs.any (polyTyContainsTraitType bundle · argFromTraitType fuel') ||
        match bundle.adts.find? (·.id == declId) with
        | some adt =>
          match adt.kind with
          | .Alias inner =>
            let aliasArgs := tArgs.map (polyTyContainsTraitType bundle · argFromTraitType fuel')
            polyTyContainsTraitType bundle inner aliasArgs fuel'
          | _ => false
        | none => false
      | _ => false
    else true
termination_by structural fuel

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
            let recEx : MarkerExact := ⟨true, e0.unpin, true⟩
            if recEx.unpin then recEx
            else
              let keyMatches := bundle.oracle.entries.filter fun e =>
                !e.isCycleStub && !e.isCycleScratch &&
                e.declId == declId &&
                e.constArgs == cArgs &&
                (if nomArgs.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == nomArgs)
              match rt? with
              | some rt =>
                let rtMatches := keyMatches.filter fun e =>
                  (rt.isPointeeOnly || e.monoTy == rt.ty) &&
                  e.pointeeInfo == some rt.pointee &&
                  e.rawUnpin?.getD rt.pointee.unpin == rt.isRawUnpin &&
                  e.rawUnsafeUnpin?.getD rt.pointee.unpin == rt.isRawUnsafeUnpin
                if rtMatches.isEmpty then recEx
                else
                  let oracleEx : MarkerExact := rtMatches.foldl (fun acc e =>
                    acc.and ⟨e.isFreezeExact, e.isUnpinExact, e.isUnsafeUnpinExact⟩) .allTrue
                  recEx.or oracleEx
              | none =>
                match keyMatches with
                | [] => recEx
                | eFirst :: rest =>
                  let effRawU (e : OracleEntry) : Option Bool :=
                    e.pointeeInfo.map fun pi => e.rawUnpin?.getD pi.unpin
                  let u0 := effRawU eFirst
                  if u0.isSome && rest.all (fun e => effRawU e == u0) then
                    let oracleEx : MarkerExact := keyMatches.foldl (fun acc e =>
                      acc.and ⟨e.isFreezeExact, e.isUnpinExact, e.isUnsafeUnpinExact⟩) .allTrue
                    recEx.or oracleEx
                  else recEx
          else
            let keyMatches := bundle.oracle.entries.filter fun e =>
              !e.isCycleStub && !e.isCycleScratch &&
              e.declId == declId &&
              e.constArgs == cArgs &&
              (if nomArgs.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == nomArgs)
            if !keyMatches.isEmpty then
              match rt? with
              | some rt =>
                let rtMatches := keyMatches.filter fun e =>
                  (rt.isPointeeOnly || e.monoTy == rt.ty) &&
                  e.pointeeInfo == some rt.pointee &&
                  e.rawUnpin?.getD rt.pointee.unpin == rt.isRawUnpin &&
                  e.rawUnsafeUnpin?.getD rt.pointee.unpin == rt.isRawUnsafeUnpin
                if rtMatches.isEmpty then .allFalse
                else
                  let oracleEx : MarkerExact := rtMatches.foldl (fun acc e => acc.and ⟨e.isFreezeExact, e.isUnpinExact, e.isUnsafeUnpinExact⟩) .allTrue
                  let structEx := (nominalKeyStructuralMarkerTri bundle k [] (max 32 (fuel * 2))).toExact
                  oracleEx.or structEx
              | none =>
                let structEx := (nominalKeyStructuralMarkerTri bundle k [] (max 32 (fuel * 2))).toExact
                match keyMatches with
                | [] => structEx
                | eFirst :: rest =>
                  let markerSig (e : OracleEntry) : Option (Bool × Bool × Bool) :=
                    e.pointeeInfo.map fun pi =>
                      (pi.freeze, e.rawUnpin?.getD pi.unpin, e.rawUnsafeUnpin?.getD pi.unpin)
                  let sig0 := markerSig eFirst
                  if sig0.isSome && rest.all (fun e => markerSig e == sig0) then
                    let oracleEx : MarkerExact := keyMatches.foldl (fun acc e =>
                      acc.and ⟨e.isFreezeExact, e.isUnpinExact, e.isUnsafeUnpinExact⟩) .allTrue
                    oracleEx.or structEx
                  else structEx
            else
              let structEx := (nominalKeyStructuralMarkerTri bundle k [] (max 32 (fuel * 2))).toExact
              let effFreezeRule : PolyUnpinRule :=
                if fAdt.isUnsafeCell then .Always false else fAdt.freezeRule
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
                  ⟨effFreezeRule != .Unknown, fAdt.unpinRule != .Unknown, fAdt.unsafeUnpinRule != .Unknown⟩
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
                  ⟨evalNominalRuleExact effFreezeRule argExacts argSized? .freeze fieldEx.freeze,
                   evalNominalRuleExact fAdt.unpinRule argExacts argSized? .unpin fieldEx.unpin,
                   evalNominalRuleExact fAdt.unsafeUnpinRule argExacts argSized? .unsafeUnpin fieldEx.unsafeUnpin⟩
              recEx.or structEx
      | .unknown =>
        if (rt?.map (·.isPointeeOnly)).getD false then .allFalse
        else match ty? with
        | some t => if tyIsConcreteMarkerExact t then .allTrue else .allFalse
        | none => .allFalse
  termination_by structural fuel

  private def polyTyStructuralMarkerExact (bundle : PolyBundle)
      (argNomKeys : List NominalTyKey) (argConsts : List Int)
      (argExacts : List MarkerExact) (argSized? : List (Option Bool))
      (allowPointeeOnly : Bool) (visitedKeys : List (Nat × List NominalTyKey × List Int))
      (id : PolyTyId) (fuel : Nat) (argFromTraitType : List Bool := []) : MarkerExact :=
    match fuel with
    | 0 => .allFalse
    | fuel' + 1 =>
      if h : id < bundle.polyTypes.size then
        match bundle.polyTypes[id] with
        | .Int _ | .Bool | .Char | .RawByte | .Never | .FnDef | .FnPtr
        | .Ref _ _ | .Box _ none | .RawPtr _ | .PtrMetadata _ | .DynMetadata _
        | .VTablePtr _ | .DynTrait .. => .allTrue
        | .Box _ (some allocId) =>
          polyTyStructuralMarkerExact bundle argNomKeys argConsts argExacts argSized? allowPointeeOnly visitedKeys allocId fuel' argFromTraitType
        | .Array elem _ | .Slice elem | .Pattern elem _ =>
          polyTyStructuralMarkerExact bundle argNomKeys argConsts argExacts argSized? allowPointeeOnly visitedKeys elem fuel' argFromTraitType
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
                | some a => polyTyStructuralMarkerExact bundle argNomKeys argConsts argExacts argSized? allowPointeeOnly visitedKeys a fuel' argFromTraitType
                | none => .allTrue
            else if subAdt.isPhantomData then
              let e0 := match subTArgs[0]? with
                | some a => polyTyStructuralMarkerExact bundle argNomKeys argConsts argExacts argSized? allowPointeeOnly visitedKeys a fuel' argFromTraitType
                | none => .allTrue
              let recEx : MarkerExact := ⟨true, e0.unpin, true⟩
              if recEx.unpin then recEx
              else
                let subNomArgs := subTArgs.map (evalPolyNominalKeyWithNomArgs bundle argNomKeys · fuel' argConsts)
                let hasUnresolvedTraitType := (subTArgs.zip subNomArgs).any fun (tid, nk) =>
                  !nk.isConcrete && polyTyContainsTraitType bundle tid argFromTraitType
                let subConstVals? : Option (List Int) :=
                  subCArgs.mapM (fun | .Int v _ => some v | .Var 0 vid => argConsts[vid]? | _ => none)
                let keyMatches : List OracleEntry :=
                  if hasUnresolvedTraitType then []
                  else match subConstVals? with
                  | some sc =>
                    bundle.oracle.entries.filter fun e =>
                      !e.isCycleStub && !e.isCycleScratch &&
                      e.declId == subId &&
                      e.constArgs == sc &&
                      (if subNomArgs.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == subNomArgs)
                  | none => []
                match keyMatches with
                | [] => recEx
                | eFirst :: rest =>
                  let effRawU (e : OracleEntry) : Option Bool :=
                    e.pointeeInfo.map fun pi => e.rawUnpin?.getD pi.unpin
                  let u0 := effRawU eFirst
                  if u0.isSome && rest.all (fun e => effRawU e == u0) then
                    let oracleEx : MarkerExact := keyMatches.foldl (fun acc e =>
                      acc.and ⟨e.isFreezeExact, e.isUnpinExact, e.isUnsafeUnpinExact⟩) .allTrue
                    recEx.or oracleEx
                  else recEx
            else
              let subNomArgs := subTArgs.map (evalPolyNominalKeyWithNomArgs bundle argNomKeys · fuel' argConsts)
              let hasUnresolvedTraitType := (subTArgs.zip subNomArgs).any fun (tid, nk) =>
                !nk.isConcrete && polyTyContainsTraitType bundle tid argFromTraitType
              let subConstVals? : Option (List Int) :=
                subCArgs.mapM (fun | .Int v _ => some v | .Var 0 vid => argConsts[vid]? | _ => none)
              let structEx : MarkerExact := match subConstVals? with
                | some sc => (nominalKeyStructuralMarkerTri bundle (.adt subId subNomArgs sc) [] (max 32 (fuel * 2))).toExact
                | none => .allFalse
              let keyMatches : List OracleEntry :=
                if hasUnresolvedTraitType then []
                else match subConstVals? with
                | some sc =>
                  bundle.oracle.entries.filter fun e =>
                    !e.isCycleStub && !e.isCycleScratch &&
                    e.declId == subId &&
                    e.constArgs == sc &&
                    (if subNomArgs.isEmpty then e.typeArgNominalKeys.isEmpty else e.typeArgNominalKeys == subNomArgs)
                | none => []
              if !keyMatches.isEmpty then
                let oracleEx : MarkerExact := keyMatches.foldl (fun acc e => acc.and ⟨e.isFreezeExact, e.isUnpinExact, e.isUnsafeUnpinExact⟩) .allTrue
                oracleEx.or structEx
              else
                let effFreezeRule : PolyUnpinRule :=
                  if subAdt.isUnsafeCell then .Always false else subAdt.freezeRule
                let recEx : MarkerExact :=
                  if subAdt.kind == .Opaque && !subAdt.isUnsafeCell && !subAdt.isUnsafePinned then
                    ⟨subAdt.freezeRule.isAlways, subAdt.unpinRule.isAlways, subAdt.unsafeUnpinRule.isAlways⟩
                  else if subAdt.isUnsafeCell && subAdt.kind == .Opaque then
                    let e0 := match subTArgs[0]? with
                      | some a => polyTyStructuralMarkerExact bundle argNomKeys argConsts argExacts argSized? allowPointeeOnly visitedKeys a fuel' argFromTraitType
                      | none => .allFalse
                    ⟨true, e0.unpin, e0.unsafeUnpin⟩
                  else if (match subConstVals? with
                      | some sc => subNomArgs.all NominalTyKey.isConcrete &&
                          visitedKeys.any (fun p => p.1 == subId && p.2.1 == subNomArgs && p.2.2 == sc)
                      | none => false) then
                    ⟨effFreezeRule != .Unknown, subAdt.unpinRule != .Unknown, subAdt.unsafeUnpinRule != .Unknown⟩
                  else
                    let subArgExacts := subTArgs.map (polyTyStructuralMarkerExact bundle argNomKeys argConsts argExacts argSized? allowPointeeOnly visitedKeys · fuel' argFromTraitType)
                    let subArgSized? := subTArgs.map (polyTySized? bundle argSized? · 16)
                    let subFromTraitType := subTArgs.map (polyTyContainsTraitType bundle · argFromTraitType 16)
                    let (subConsts, visitedKeys') := match subConstVals? with
                      | some sc =>
                        (sc, if subNomArgs.all NominalTyKey.isConcrete then (subId, subNomArgs, sc) :: visitedKeys else visitedKeys)
                      | none => ([], visitedKeys)
                    let fieldEx : MarkerExact := match subAdt.kind with
                      | .Struct fs | .Union fs =>
                        fs.foldl (fun acc fid =>
                          acc.and (polyTyStructuralMarkerExact bundle subNomArgs subConsts subArgExacts subArgSized? allowPointeeOnly visitedKeys' fid fuel' subFromTraitType)) .allTrue
                      | .Enum vs =>
                        vs.foldl (fun acc (_, _, fs) =>
                          fs.foldl (fun a fid =>
                            a.and (polyTyStructuralMarkerExact bundle subNomArgs subConsts subArgExacts subArgSized? allowPointeeOnly visitedKeys' fid fuel' subFromTraitType)) acc) .allTrue
                      | .Alias inner =>
                        polyTyStructuralMarkerExact bundle subNomArgs subConsts subArgExacts subArgSized? allowPointeeOnly visitedKeys' inner fuel' subFromTraitType
                      | .Opaque => .allFalse
                    ⟨evalNominalRuleExact effFreezeRule subArgExacts subArgSized? .freeze fieldEx.freeze,
                     evalNominalRuleExact subAdt.unpinRule subArgExacts subArgSized? .unpin fieldEx.unpin,
                     evalNominalRuleExact subAdt.unsafeUnpinRule subArgExacts subArgSized? .unsafeUnpin fieldEx.unsafeUnpin⟩
                recEx.or structEx
      else .allFalse
  termination_by structural fuel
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
    (visited : List (Nat × Nat × List NominalTyKey × List (Option Int))) (id : PolyTyId)
    (fuel : Nat := 24) (refDepth : Nat := 0) : Option Bool :=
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
        polyTyNicheInhabited? bundle ne visited pt fuel' (refDepth + 1)
      | .Box pt (some allocId) =>
        conjTri (polyTyNicheInhabited? bundle ne visited pt fuel' (refDepth + 1))
          (polyTyNicheInhabited? bundle ne visited allocId fuel' refDepth)
      | .Array elem count =>
        match evalNicheConstIntLocal? ne count 16 with
        | some n =>
          if n == 0 then some true
          else if n > 0 then polyTyNicheInhabited? bundle ne visited elem fuel' refDepth
          else none
        | none =>
          if polyTyNicheInhabited? bundle ne visited elem fuel' refDepth == some true then some true
          else none
      | .Pattern base pat? =>
        match pat? with
        | none => polyTyNicheInhabited? bundle ne visited base fuel' refDepth
        | some .PatternedPtrNonNull => some true
        | some (.PatternedInt niches) =>
          match bundle.polyTypes[base]? with
          | some (.Int it) => some (patternedPrimStepInhabited (.Int it) (.PatternedInt niches))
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
          | some (.closure subId subNe) => polyTyNicheInhabited? bundle subNe visited subId fuel' refDepth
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
              polyTyNicheInhabited? bundle subEnv visited assocPolyTy fuel' refDepth
            | none => none
          | none => none
        | some (.polyBuiltin assocs _ pointeeSelfTy? pEnv) =>
          match assocs.find? (fun p => p.1 == assocId) with
          | some (_, assocPolyTy) => polyTyNicheInhabited? bundle pEnv visited assocPolyTy fuel' refDepth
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
              polyTyNicheInhabited? bundle subEnv visited assocPolyTy fuel' refDepth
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
              | some p => polyTyNicheInhabited? bundle ne visited p fuel' (refDepth + 1)
              | none => none
            let aInh :=
              if tArgs.length ≤ 1 then some true
              else match tArgs[1]? with
                | some a => polyTyNicheInhabited? bundle ne visited a fuel' refDepth
                | none => some true
            conjTri pInh aInh
          else if (adt.isUnsafeCell || adt.isUnsafePinned) && adt.numTypeVars > 0 then
            match tArgs[0]? with
            | some p => polyTyNicheInhabited? bundle ne visited p fuel' refDepth
            | none => none
          else
            let curNomArgs := tArgs.map (evalNicheNominalTyKey bundle ne · 24)
            let curConstArgs := cArgs.map (evalNicheConstIntLocal? ne · 16)
            let hasUnknownArg := curNomArgs.any (· == .unknown) || curConstArgs.any (·.isNone)
            match visited.find? (fun (_, d, nArgs, cAs) =>
                d == declId && !hasUnknownArg && nArgs == curNomArgs && cAs == curConstArgs) with
            | some (prevRefDepth, _, _, _) =>
              if refDepth > prevRefDepth then some true else some false
            | none =>
              if (visited.filter (fun (_, d, _, _) => d == declId)).length >= 12 then
                none
              else
                let visited' := (refDepth, declId, curNomArgs, curConstArgs) :: visited
                let subNe := nicheEnvFromPoly tArgs cArgs trArgs ne
                match adt.kind with
                | .Union _ => some true
                | .Struct fs =>
                  fs.foldl (fun acc fid =>
                    if acc == some false then some false
                    else conjTri acc (polyTyNicheInhabited? bundle subNe visited' fid fuel' refDepth)) (some true)
                | .Enum vs =>
                  vs.foldl (fun acc (_, _, fs) =>
                    if acc == some true then some true
                    else
                      let vInh := fs.foldl (fun a fid =>
                        if a == some false then some false
                        else conjTri a (polyTyNicheInhabited? bundle subNe visited' fid fuel' refDepth)) (some true)
                      disjTri acc vInh) (some false)
                | .Alias inner => polyTyNicheInhabited? bundle subNe visited' inner fuel' refDepth
                | .Opaque => none
    else none
termination_by structural fuel

/-- 3-valued ABI/layout inhabitedness under `NicheEnv` (matching `LLBC/Import/Oracle.lean:monoLayoutInhabited`
    and `PolyMiniRust/Syntax.lean:tyLayoutInhabited`, `R41C-H3`): references `&T` and `Box<T>` are
    unconditionally layout-inhabited (`some true`) without recursing into `T`. -/
private def polyTyNicheLayoutInhabited? (bundle : PolyBundle) (ne : NicheEnv)
    (visited : List Nat) (id : PolyTyId) (fuel : Nat := 24) : Option Bool :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if h : id < bundle.polyTypes.size then
      match bundle.polyTypes[id] with
      | .Int _ | .Bool | .Char | .RawByte | .FnDef | .FnPtr | .RawPtr _
      | .PtrMetadata _ | .DynMetadata _ | .VTablePtr _
      | .Ref _ _ | .Box _ none => some true
      | .Box _ (some allocId) =>
        polyTyNicheLayoutInhabited? bundle ne visited allocId fuel'
      | .Never | .Slice _ | .DynTrait .. => some false
      | .Array elem count =>
        match evalNicheConstIntLocal? ne count 16 with
        | some n =>
          if n == 0 then some true
          else if n > 0 then polyTyNicheLayoutInhabited? bundle ne visited elem fuel'
          else none
        | none =>
          if polyTyNicheLayoutInhabited? bundle ne visited elem fuel' == some true then some true
          else none
      | .Pattern base pat? =>
        match pat? with
        | none => polyTyNicheLayoutInhabited? bundle ne visited base fuel'
        | some .PatternedPtrNonNull => some true
        | some (.PatternedInt niches) =>
          if polyTyNicheLayoutInhabited? bundle ne visited base fuel' == some false then some false
          else
            match bundle.polyTypes[base]? with
            | some (.Int it) => some (patternedPrimStepInhabited (.Int it) (.PatternedInt niches))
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
          | some (.resolved rt) =>
            if !rt.isPointeeOnly then some (tyLayoutInhabited rt.ty)
            else if rt.pointee.inhabited then some true
            else none
          | some (.closure subId subNe) =>
            polyTyNicheLayoutInhabited? bundle subNe visited subId fuel'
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
              polyTyNicheLayoutInhabited? bundle subEnv visited assocPolyTy fuel'
            | none => none
          | none => none
        | some (.polyBuiltin assocs _ pointeeSelfTy? pEnv) =>
          match assocs.find? (fun p => p.1 == assocId) with
          | some (_, assocPolyTy) => polyTyNicheLayoutInhabited? bundle pEnv visited assocPolyTy fuel'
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
              polyTyNicheLayoutInhabited? bundle subEnv visited assocPolyTy fuel'
            | none => none
          | none => none
        | some (.resolved (.Builtin _ assocTypes _)) =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) =>
            if !r.isPointeeOnly then some (tyLayoutInhabited r.ty)
            else if r.pointee.inhabited then some true
            else none
          | none => none
        | some (.resolved (.Dyn tid _ _ assocTypes _ superPath argKeys valKeys nonSelfArgKey?)) =>
          match lookupDynAssocWithArgs? ResolvedTy.beqExact assocTypes argKeys valKeys tid assocId superPath nonSelfArgKey? with
          | some r =>
            if !r.isPointeeOnly then some (tyLayoutInhabited r.ty)
            else if r.pointee.inhabited then some true
            else none
          | none => none
        | _ => none
      | .Adt declId tArgs cArgs trArgs =>
        match bundle.adts.find? (·.id == declId) with
        | none => none
        | some adt =>
          if adt.isPhantomData || adt.isPhantomPinned || adt.isGlobalAlloc then
            some true
          else if adt.isBox then
            if tArgs.length ≤ 1 then some true
            else match tArgs[1]? with
              | some a => polyTyNicheLayoutInhabited? bundle ne visited a fuel'
              | none => some true
          else if (adt.isUnsafeCell || adt.isUnsafePinned) && adt.numTypeVars > 0 then
            match tArgs[0]? with
            | some p => polyTyNicheLayoutInhabited? bundle ne visited p fuel'
            | none => none
          else if visited.contains declId then
            none
          else
            let visited' := declId :: visited
            let subNe := nicheEnvFromPoly tArgs cArgs trArgs ne
            match adt.kind with
            | .Union _ => some true
            | .Struct fs =>
              fs.foldl (fun acc fid => conjTri acc (polyTyNicheLayoutInhabited? bundle subNe visited' fid fuel')) (some true)
            | .Enum vs =>
              vs.foldl (fun acc (_, _, fs) =>
                let vInh := fs.foldl (fun a fid => conjTri a (polyTyNicheLayoutInhabited? bundle subNe visited' fid fuel')) (some true)
                disjTri acc vInh) (some false)
            | .Alias inner => polyTyNicheLayoutInhabited? bundle subNe visited' inner fuel'
            | .Opaque => none
    else none

private inductive MarkerVisitTyKey where
  | int (it : IntType)
  | bool
  | char
  | rawByte
  | never
  | rawPtr (mk : PointerMetaKind)
  | fnPtr
  | fnDef
  | vtablePtr (tn : TraitName)
  | dynTrait (tn : TraitName) (isFreeze isRawU isRawUU : Bool)
      (assocs : List (Nat × Nat × List Nat × MarkerVisitTyKey))
  | ref (mutbl : Mutability) (pointee : MarkerVisitTyKey)
  | box (pointee : MarkerVisitTyKey) (alloc : Option MarkerVisitTyKey)
  | nonNull (pointee : MarkerVisitTyKey)
  | dynMetadata (pointee : MarkerVisitTyKey)
  | array (elem : MarkerVisitTyKey) (len : Int)
  | slice (elem : MarkerVisitTyKey)
  | pattern (base : MarkerVisitTyKey) (pat : Option PrimPattern)
  | ptrMetadata (pointee : MarkerVisitTyKey)
  | adt (declId : Nat) (tyArgs : List MarkerVisitTyKey) (constArgs : List Int)
  | resolvedLeaf (ty : Ty) (pi : PointeeInfo) (nk : NominalTyKey) (isRawU isRawUU : Bool)
  | unknown
  deriving Repr, Inhabited

mutual
  private def MarkerVisitTyKey.beq : MarkerVisitTyKey → MarkerVisitTyKey → Bool
    | .int a, .int b => a == b
    | .bool, .bool => true
    | .char, .char => true
    | .rawByte, .rawByte => true
    | .never, .never => true
    | .rawPtr a, .rawPtr b => a == b
    | .fnPtr, .fnPtr => true
    | .fnDef, .fnDef => true
    | .vtablePtr a, .vtablePtr b => a == b
    | .dynTrait t1 f1 u1 uu1 a1, .dynTrait t2 f2 u2 uu2 a2 =>
      t1 == t2 && f1 == f2 && u1 == u2 && uu1 == uu2 && MarkerVisitTyKey.beqDynAssocs a1 a2
    | .ref m1 p1, .ref m2 p2 => m1 == m2 && MarkerVisitTyKey.beq p1 p2
    | .box p1 a1, .box p2 a2 => MarkerVisitTyKey.beq p1 p2 && MarkerVisitTyKey.beqOpt a1 a2
    | .nonNull p1, .nonNull p2 => MarkerVisitTyKey.beq p1 p2
    | .dynMetadata p1, .dynMetadata p2 => MarkerVisitTyKey.beq p1 p2
    | .array e1 l1, .array e2 l2 => l1 == l2 && MarkerVisitTyKey.beq e1 e2
    | .slice e1, .slice e2 => MarkerVisitTyKey.beq e1 e2
    | .pattern b1 p1, .pattern b2 p2 => p1 == p2 && MarkerVisitTyKey.beq b1 b2
    | .ptrMetadata p1, .ptrMetadata p2 => MarkerVisitTyKey.beq p1 p2
    | .adt d1 ts1 cs1, .adt d2 ts2 cs2 =>
      d1 == d2 && cs1 == cs2 && MarkerVisitTyKey.beqList ts1 ts2
    | .resolvedLeaf t1 p1 nk1 u1 uu1, .resolvedLeaf t2 p2 nk2 u2 uu2 =>
      t1 == t2 && p1 == p2 && nk1 == nk2 && u1 == u2 && uu1 == uu2
    | .unknown, .unknown => true
    | _, _ => false

  private def MarkerVisitTyKey.beqOpt : Option MarkerVisitTyKey → Option MarkerVisitTyKey → Bool
    | none, none => true
    | some a, some b => MarkerVisitTyKey.beq a b
    | _, _ => false

  private def MarkerVisitTyKey.beqList : List MarkerVisitTyKey → List MarkerVisitTyKey → Bool
    | [], [] => true
    | a :: as, b :: bs => MarkerVisitTyKey.beq a b && MarkerVisitTyKey.beqList as bs
    | _, _ => false

  private def MarkerVisitTyKey.beqDynAssocs :
      List (Nat × Nat × List Nat × MarkerVisitTyKey) →
      List (Nat × Nat × List Nat × MarkerVisitTyKey) → Bool
    | [], [] => true
    | (t1, a1, sp1, k1) :: r1, (t2, a2, sp2, k2) :: r2 =>
      t1 == t2 && a1 == a2 && sp1 == sp2 &&
      MarkerVisitTyKey.beq k1 k2 && MarkerVisitTyKey.beqDynAssocs r1 r2
    | _, _ => false
end

private instance : BEq MarkerVisitTyKey := ⟨MarkerVisitTyKey.beq⟩

mutual
  private def MarkerVisitTyKey.isConcrete : MarkerVisitTyKey → Bool
    | .unknown => false
    | .int _ | .bool | .char | .rawByte | .never
    | .rawPtr _ | .fnPtr | .fnDef | .vtablePtr _ | .resolvedLeaf .. => true
    | .dynTrait _ _ _ _ assocs => MarkerVisitTyKey.dynAssocsConcrete assocs
    | .ref _ p | .nonNull p | .dynMetadata p | .array p _ | .slice p
    | .pattern p _ | .ptrMetadata p => p.isConcrete
    | .box p a? => p.isConcrete && match a? with | some a => a.isConcrete | none => true
    | .adt _ ts _ => MarkerVisitTyKey.allConcrete ts

  private def MarkerVisitTyKey.allConcrete : List MarkerVisitTyKey → Bool
    | [] => true
    | t :: rest => t.isConcrete && MarkerVisitTyKey.allConcrete rest

  private def MarkerVisitTyKey.dynAssocsConcrete :
      List (Nat × Nat × List Nat × MarkerVisitTyKey) → Bool
    | [] => true
    | (_, _, _, k) :: rest => k.isConcrete && MarkerVisitTyKey.dynAssocsConcrete rest
end

private inductive MarkerClauseWitnessKey where
  | impl (implId : Nat) (tyKeys : List MarkerVisitTyKey) (consts : List Int)
      (subClauses : List MarkerClauseWitnessKey)
  | builtin (assocs : List (Nat × MarkerVisitTyKey))
  | dyn (traitId : Nat) (superPath : List Nat)
      (assocs : List (Nat × Nat × List Nat × MarkerVisitTyKey))
      (nonSelfArgs : Option (List MarkerVisitTyKey × List Int))
  | noop
  | unknown
  deriving Repr, Inhabited

mutual
  private def MarkerClauseWitnessKey.beq : MarkerClauseWitnessKey → MarkerClauseWitnessKey → Bool
    | .impl i1 ts1 cs1 scs1, .impl i2 ts2 cs2 scs2 =>
      i1 == i2 && ts1 == ts2 && cs1 == cs2 && MarkerClauseWitnessKey.beqList scs1 scs2
    | .builtin a1, .builtin a2 => a1 == a2
    | .dyn t1 sp1 a1 ns1, .dyn t2 sp2 a2 ns2 =>
      t1 == t2 && sp1 == sp2 && a1 == a2 && ns1 == ns2
    | .noop, .noop => true
    | .unknown, .unknown => true
    | _, _ => false

  private def MarkerClauseWitnessKey.beqList :
      List MarkerClauseWitnessKey → List MarkerClauseWitnessKey → Bool
    | [], [] => true
    | a :: as, b :: bs => MarkerClauseWitnessKey.beq a b && MarkerClauseWitnessKey.beqList as bs
    | _, _ => false
end

private instance : BEq MarkerClauseWitnessKey := ⟨MarkerClauseWitnessKey.beq⟩

mutual
  private def MarkerClauseWitnessKey.isConcrete : MarkerClauseWitnessKey → Bool
    | .unknown => false
    | .noop => true
    | .impl _ tyKeys _ subClauses =>
      MarkerVisitTyKey.allConcrete tyKeys && MarkerClauseWitnessKey.allConcrete subClauses
    | .builtin assocs =>
      assocs.all (fun (_, k) => k.isConcrete)
    | .dyn _ _ assocs nonSelfArgs =>
      MarkerVisitTyKey.dynAssocsConcrete assocs &&
      match nonSelfArgs with
      | some (ts, _) => MarkerVisitTyKey.allConcrete ts
      | none => false

  private def MarkerClauseWitnessKey.allConcrete : List MarkerClauseWitnessKey → Bool
    | [] => true
    | c :: rest => c.isConcrete && MarkerClauseWitnessKey.allConcrete rest
end

private def isAssocFreeBuiltinTrait (bundle : PolyBundle) (tid : Nat) : Bool :=
  match bundle.traits.find? (·.id == tid) with
  | some td =>
    match td.langItem with
    | some "Destruct" | some "Sized" | some "MetaSized" | some "PointeeSized"
    | some "Copy" | some "Clone" | some "Unpin" | some "UnsafeUnpin"
    | some "Freeze" | some "Send" | some "Sync"
    | some "Tuple" | some "StructuralPeq" => true
    | _ => false
  | none => false

private def isPointeeOrDiscriminantTrait (bundle : PolyBundle) (tid : Nat) : Bool :=
  match bundle.traits.find? (·.id == tid) with
  | some td => td.langItem == some "PointeeTrait" || td.langItem == some "DiscriminantKind"
  | none => false

mutual
  private def polyImpliedTraitRefAssocFree (bundle : PolyBundle) (trId : TraitRefId)
      (fuel : Nat) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      match bundle.traitRefs[trId]? with
      | some (.TraitImpl subImplId _ _ _ _) =>
        match bundle.traitImpls.find? (·.id == subImplId) with
        | some subTimpl => traitImplIsAssocFree bundle subTimpl fuel'
        | none => false
      | some (.BuiltinOrAuto subTid _ parents assocs pointeeSelfTy? _) =>
        (isAssocFreeBuiltinTrait bundle subTid ||
          (assocs.isEmpty && pointeeSelfTy?.isNone && !isPointeeOrDiscriminantTrait bundle subTid)) &&
        parents.all (polyImpliedTraitRefAssocFree bundle · fuel')
      | some (.Clause _ _ subTid) =>
        isAssocFreeBuiltinTrait bundle subTid
      | some (.ParentClause base _ supTid _ _) =>
        isAssocFreeBuiltinTrait bundle supTid && polyImpliedTraitRefAssocFree bundle base fuel'
      | _ => false
  termination_by structural fuel

  private def traitImplIsAssocFree (bundle : PolyBundle) (timpl : PolyTraitImpl)
      (fuel : Nat := 64) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
      isAssocFreeBuiltinTrait bundle timpl.traitId ||
      (timpl.types.isEmpty && timpl.typeClauses.isEmpty && timpl.consts.isEmpty &&
        timpl.impliedTraitRefs.all (polyImpliedTraitRefAssocFree bundle · fuel'))
  termination_by structural fuel
end

private def polyTraitRefTraitId? (bundle : PolyBundle) (trId : TraitRefId) : Option Nat :=
  match bundle.traitRefs[trId]? with
  | some (.TraitImpl _ tid _ _ _)
  | some (.Clause _ _ tid)
  | some (.ParentClause _ _ tid _ _)
  | some (.SelfId tid)
  | some (.BuiltinOrAuto tid _ _ _ _ _)
  | some (.ItemClause _ _ _ tid _ _ _ _ _)
  | some (.Dyn tid _ _) => some tid
  | _ => none

private def isDiscriminantKindTrait (bundle : PolyBundle) (tid : Nat) : Bool :=
  match bundle.traits.find? (·.id == tid) with
  | some td => td.langItem == some "DiscriminantKind"
  | none => false

private def discriminantVisitKey (bundle : PolyBundle) (ne : NicheEnv)
    (selfPolyTy : PolyTyId) (fuel : Nat := 16) : MarkerVisitTyKey :=
  match fuel with
  | 0 => .unknown
  | fuel' + 1 =>
    let u8Key : MarkerVisitTyKey := .int { signed := .Unsigned, size := ⟨1⟩ }
    let isizeKey : MarkerVisitTyKey := .int { signed := .Signed, size := ⟨bundle.targetPtrBytes⟩ }
    match bundle.polyTypes[selfPolyTy]? with
    | some (.Int _) | some .Bool | some .Char | some .RawByte | some .Never
    | some (.Ref _ _) | some (.Box _ _) | some (.RawPtr _) | some .FnDef | some .FnPtr
    | some (.Array _ _) | some (.Slice _) | some (.DynTrait ..)
    | some (.PtrMetadata _) | some (.DynMetadata _) | some (.VTablePtr _)
    | some (.Pattern _ _) => u8Key
    | some (.TypeVar 0 vid) =>
      match ne with
      | .mk tys _ _ _ =>
        match tys[vid]? with
        | some (.resolved rt) =>
          if !rt.isPointeeOnly then
            match rt.ty with
            | .Enum _ discTy _ _ _ => .int discTy
            | _ => u8Key
          else
            match rt.nominalKey with
            | .adt dId _ _ =>
              match bundle.adts.find? (·.id == dId) with
              | some adt =>
                if adt.isCoroutine then .unknown
                else match adt.kind with
                  | .Enum vs =>
                    match adt.repr.explicitDiscrType <|> adt.enumDiscrTy with
                    | some it => .int it
                    | none => if vs.isEmpty then isizeKey else .unknown
                  | .Struct _ | .Union _ => u8Key
                  | _ => .unknown
              | none => .unknown
            | .unknown => .unknown
            | _ => u8Key
        | some (.closure subId subNe) => discriminantVisitKey bundle subNe subId fuel'
        | none => .unknown
    | some (.Adt declId tArgs cArgs trArgs) =>
      match bundle.adts.find? (·.id == declId) with
      | some adt =>
        if adt.isCoroutine then .unknown
        else match adt.kind with
          | .Alias inner =>
            discriminantVisitKey bundle (nicheEnvFromPoly tArgs cArgs trArgs ne) inner fuel'
          | .Enum vs =>
            match adt.repr.explicitDiscrType <|> adt.enumDiscrTy with
            | some it => .int it
            | none => if vs.isEmpty then isizeKey else .unknown
          | .Struct _ | .Union _ => u8Key
          | .Opaque =>
            if adt.isBox || adt.isPhantomData || adt.isPhantomPinned ||
                adt.isUnsafeCell || adt.isUnsafePinned || adt.isGlobalAlloc then u8Key
            else .unknown
      | none => .unknown
    | _ => .unknown

private def polyTyNicheMetaKindLocal? (bundle : PolyBundle) (ne : NicheEnv)
    (id : PolyTyId) (fuel : Nat := 16) : Option PointerMetaKind :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    if h : id < bundle.polyTypes.size then
      match bundle.polyTypes[id] with
      | .Slice _ => some .ElementCount
      | .DynTrait tid _ _ _ _ => some (.VTablePointer ⟨mkName tid⟩)
      | .Pattern base _ => polyTyNicheMetaKindLocal? bundle ne base fuel'
      | .TypeVar 0 vid =>
        match ne with
        | .mk tys _ _ _ =>
          match tys[vid]? with
          | some (.resolved r) => some r.pointee.layout.metaKind
          | some (.closure subId subNe) => polyTyNicheMetaKindLocal? bundle subNe subId fuel'
          | none => none
      | .Adt declId tArgs cArgs trArgs =>
        match bundle.adts.find? (·.id == declId) with
        | none => none
        | some adt =>
          let subNe := nicheEnvFromPoly tArgs cArgs trArgs ne
          match adt.kind with
          | .Alias inner => polyTyNicheMetaKindLocal? bundle subNe inner fuel'
          | _ =>
            match adt.ptrMetadata with
            | some .None => some .None
            | some .Length => some .ElementCount
            | some (.VTable tid) => some (.VTablePointer ⟨mkName tid⟩)
            | some (.InheritFrom inner) => polyTyNicheMetaKindLocal? bundle subNe inner fuel'
            | none =>
              match adt.kind with
              | .Struct fs =>
                match fs.getLast? with
                | some last => polyTyNicheMetaKindLocal? bundle subNe last fuel'
                | none => some .None
              | .Opaque =>
                if adt.isUnsafeCell || adt.isUnsafePinned then
                  tArgs[0]?.bind (polyTyNicheMetaKindLocal? bundle ne · fuel')
                else none
              | _ => some .None
      | .Int _ | .Bool | .Char | .RawByte | .Never | .FnDef | .FnPtr
      | .Ref _ _ | .Box _ _ | .RawPtr _ | .Array _ _ | .PtrMetadata _
      | .DynMetadata _ | .VTablePtr _ => some .None
      | _ => none
    else none

private def normVisitBoxAllocKey? (bundle : PolyBundle)
    (allocKey : MarkerVisitTyKey) : Option MarkerVisitTyKey :=
  match allocKey with
  | .adt declId [] [] =>
    match bundle.adts.find? (·.id == declId) with
    | some adt => if adt.isGlobalAlloc then none else some allocKey
    | none => some allocKey
  | _ => some allocKey

private def ptrMetadataVisitKey (bundle : PolyBundle) (mk : PointerMetaKind)
    (fallbackPointeeKey : MarkerVisitTyKey) : MarkerVisitTyKey :=
  match mk with
  | .None =>
    match bundle.adts.find? (fun a => a.isTuple && (match a.kind with | .Struct [] => true | _ => false)) with
    | some uAdt => .adt uAdt.id [] []
    | none => .ptrMetadata fallbackPointeeKey
  | .ElementCount => .int { signed := .Unsigned, size := ⟨bundle.targetPtrBytes⟩ }
  | .VTablePointer tn => .vtablePtr tn

mutual
  private def markerVisitTyKeyOfNominal : NominalTyKey → MarkerVisitTyKey
    | .int it => .int it
    | .bool => .bool
    | .char => .char
    | .rawByte => .rawByte
    | .never => .never
    | .ref m p => .ref m (markerVisitTyKeyOfNominal p)
    | .box p a? => .box (markerVisitTyKeyOfNominal p) (markerVisitTyKeyOfNominalOpt a?)
    | .nonNull p => .nonNull (markerVisitTyKeyOfNominal p)
    | .dynMetadata p => .dynMetadata (markerVisitTyKeyOfNominal p)
    | .array e l => .array (markerVisitTyKeyOfNominal e) l
    | .slice e => .slice (markerVisitTyKeyOfNominal e)
    | .pattern b p => .pattern (markerVisitTyKeyOfNominal b) p
    | .ptrMetadata p => .ptrMetadata (markerVisitTyKeyOfNominal p)
    | .adt d ts cs => .adt d (markerVisitTyKeyOfNominalList ts) cs
    | .unknown => .unknown

  private def markerVisitTyKeyOfNominalOpt : Option NominalTyKey → Option MarkerVisitTyKey
    | none => none
    | some k => some (markerVisitTyKeyOfNominal k)

  private def markerVisitTyKeyOfNominalList : List NominalTyKey → List MarkerVisitTyKey
    | [] => []
    | k :: rest => markerVisitTyKeyOfNominal k :: markerVisitTyKeyOfNominalList rest
end

private def markerVisitTyKeyOfNominalAndTy (nk : NominalTyKey) (ty? : Option Ty)
    (isPo : Bool) (isF isRawU isRawUU : Bool)
    (dynAssocs : List (Nat × Nat × List Nat × Option DynAssocVal))
    (fuel : Nat := 16) : MarkerVisitTyKey :=
  match fuel with
  | 0 => .unknown
  | fuel' + 1 =>
    match nk with
    | .int it => .int it
    | .bool => .bool
    | .char => .char
    | .rawByte => .rawByte
    | .never => .never
    | .ref m p => .ref m (markerVisitTyKeyOfNominal p)
    | .box p a? => .box (markerVisitTyKeyOfNominal p) (markerVisitTyKeyOfNominalOpt a?)
    | .nonNull p => .nonNull (markerVisitTyKeyOfNominal p)
    | .dynMetadata p => .dynMetadata (markerVisitTyKeyOfNominal p)
    | .array e l =>
      let elemTy? := match ty? with | some (.Array et _) => some et | _ => none
      .array (markerVisitTyKeyOfNominalAndTy e elemTy? isPo true true true [] fuel') l
    | .slice e =>
      let elemTy? := match ty? with | some (.Slice et) => some et | _ => none
      .slice (markerVisitTyKeyOfNominalAndTy e elemTy? isPo true true true [] fuel')
    | .pattern b p =>
      let baseTy? := match ty? with
        | some (.PatternedPrim bt _) => some bt
        | some t => some t
        | none => none
      .pattern (markerVisitTyKeyOfNominalAndTy b baseTy? isPo true true true [] fuel') p
    | .ptrMetadata p => .ptrMetadata (markerVisitTyKeyOfNominal p)
    | .adt d ts cs => .adt d (markerVisitTyKeyOfNominalList ts) cs
    | .unknown =>
      if isPo then .unknown
      else match ty? with
      | some (.Ptr (.Raw mk)) => .rawPtr mk
      | some (.Ptr .FnPtr) => .fnPtr
      | some (.Ptr (.VTablePtr tn)) => .vtablePtr tn
      | some (.Tuple [] head none) =>
        if head.«end» == Size.ZERO && head.align == Align.ONE && head.packed_align.isNone then .fnDef
        else .unknown
      | some (.TraitObject tn) =>
        let convAssoc : (Nat × Nat × List Nat × Option DynAssocVal) → Nat × Nat × List Nat × MarkerVisitTyKey
          | (trTid, aid, sp, some v) =>
            let vr := v.toResolvedTy
            let vk := markerVisitTyKeyOfNominalAndTy vr.nominalKey (some vr.ty) vr.isPointeeOnly
              vr.pointee.freeze vr.isRawUnpin vr.isRawUnsafeUnpin vr.dynAssocs fuel'
            (trTid, aid, sp, vk)
          | (trTid, aid, sp, none) => (trTid, aid, sp, .unknown)
        .dynTrait tn isF isRawU isRawUU (dynAssocs.map convAssoc)
      | _ => .unknown

private def markerVisitTyKeyOfResolved (r : ResolvedTy) (fuel : Nat := 16) : MarkerVisitTyKey :=
  let k := markerVisitTyKeyOfNominalAndTy r.nominalKey (some r.ty) r.isPointeeOnly
    r.pointee.freeze r.isRawUnpin r.isRawUnsafeUnpin r.dynAssocs fuel
  if k.isConcrete then k
  else if !r.isPointeeOnly then
    .resolvedLeaf r.ty r.pointee r.nominalKey r.isRawUnpin r.isRawUnsafeUnpin
  else k

private def evalNicheMarkerVisitTyKey (bundle : PolyBundle) (ne : NicheEnv)
    (ptyId : PolyTyId) (fuel : Nat := 16) : MarkerVisitTyKey :=
  match fuel with
  | 0 => .unknown
  | fuel' + 1 =>
    match bundle.polyTypes[ptyId]? with
    | none => .unknown
    | some d =>
      match d with
      | .Int it => .int it
      | .Bool => .bool
      | .Char => .char
      | .RawByte => .rawByte
      | .Never => .never
      | .FnPtr => .fnPtr
      | .FnDef => .fnDef
      | .VTablePtr tid => .vtablePtr ⟨mkName tid⟩
      | .RawPtr pt =>
        match polyTyNicheMetaKindLocal? bundle ne pt 16 with
        | some mk => .rawPtr mk
        | none => .unknown
      | .DynTrait tid polyAssocs isFreeze isUnpin _ =>
        let (rawU, rawUU) := match bundle.dynExtraMarkers.find? (·.1 == ptyId) with
          | some (_, u, uu) => (u, uu)
          | none => (isUnpin, isUnpin)
        let assocs := polyAssocs.map fun (trTid, aid, sp, pty?) =>
          let vk := match pty? with
            | some pty => evalNicheMarkerVisitTyKey bundle ne pty fuel'
            | none => .unknown
          (trTid, aid, sp, vk)
        .dynTrait ⟨mkName tid⟩ isFreeze rawU rawUU assocs
      | .Ref mutbl pointee =>
        .ref mutbl (evalNicheMarkerVisitTyKey bundle ne pointee fuel')
      | .Box pointee alloc? =>
        let pKey := evalNicheMarkerVisitTyKey bundle ne pointee fuel'
        let aKey? := alloc?.bind fun a =>
          normVisitBoxAllocKey? bundle (evalNicheMarkerVisitTyKey bundle ne a fuel')
        .box pKey aKey?
      | .DynMetadata pointee =>
        .dynMetadata (evalNicheMarkerVisitTyKey bundle ne pointee fuel')
      | .Array elem count =>
        match evalNicheConstIntLocal? ne count 16 with
        | some n => .array (evalNicheMarkerVisitTyKey bundle ne elem fuel') n
        | none => .unknown
      | .Slice elem => .slice (evalNicheMarkerVisitTyKey bundle ne elem fuel')
      | .Pattern base patOpt =>
        match patOpt with
        | some .PatternedPtrNonNull =>
          match bundle.polyTypes[base]? with
          | some (.RawPtr pt) => .nonNull (evalNicheMarkerVisitTyKey bundle ne pt fuel')
          | _ => .pattern (evalNicheMarkerVisitTyKey bundle ne base fuel') patOpt
        | _ => .pattern (evalNicheMarkerVisitTyKey bundle ne base fuel') patOpt
      | .PtrMetadata pointee =>
        let fallback := evalNicheMarkerVisitTyKey bundle ne pointee fuel'
        match polyTyNicheMetaKindLocal? bundle ne pointee 16 with
        | some mk => ptrMetadataVisitKey bundle mk fallback
        | none => .ptrMetadata fallback
      | .TypeVar depth vid =>
        if depth != 0 then .unknown
        else match ne with
        | .mk tys _ _ _ =>
          match tys[vid]? with
          | some (.resolved r) => markerVisitTyKeyOfResolved r fuel'
          | some (.closure pid pEnv) => evalNicheMarkerVisitTyKey bundle pEnv pid fuel'
          | none => .unknown
      | .Adt declId tArgs cArgs trArgs =>
        let aliasInner? : Option PolyTyId :=
          match bundle.adts.find? (·.id == declId) with
          | some adt =>
            match adt.kind with
            | .Alias inner => some inner
            | _ => none
          | none => none
        match aliasInner? with
        | some inner =>
          evalNicheMarkerVisitTyKey bundle (nicheEnvFromPoly tArgs cArgs trArgs ne) inner fuel'
        | none =>
          match cArgs.mapM (evalNicheConstIntLocal? ne · 16) with
          | some cs => .adt declId (tArgs.map (evalNicheMarkerVisitTyKey bundle ne · fuel')) cs
          | none => .unknown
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
              evalNicheMarkerVisitTyKey bundle subEnv assocPolyTy fuel'
            | none => .unknown
          | none => .unknown
        | some (.polyBuiltin assocs _ pointeeSelfTy? pEnv) =>
          match assocs.find? (fun p => p.1 == assocId) with
          | some (_, assocPolyTy) => evalNicheMarkerVisitTyKey bundle pEnv assocPolyTy fuel'
          | none =>
            if assocId == 0 then
              match pointeeSelfTy? with
              | some selfPolyTy =>
                if (polyTraitRefTraitId? bundle trId).map (isDiscriminantKindTrait bundle) == some true then
                  discriminantVisitKey bundle pEnv selfPolyTy fuel'
                else
                  let fb := evalNicheMarkerVisitTyKey bundle pEnv selfPolyTy fuel'
                  match polyTyNicheMetaKindLocal? bundle pEnv selfPolyTy 16 with
                  | some mk => ptrMetadataVisitKey bundle mk fb
                  | none => .ptrMetadata fb
              | none => .unknown
            else .unknown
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
              evalNicheMarkerVisitTyKey bundle subEnv assocPolyTy fuel'
            | none => .unknown
          | none => .unknown
        | some (.resolved (.Builtin _ assocTypes _)) =>
          match assocTypes.find? (fun p => p.1 == assocId) with
          | some (_, r) => markerVisitTyKeyOfResolved r fuel'
          | none => .unknown
        | some (.resolved (.Dyn tid _ _ assocTypes _ superPath argKeys valKeys nonSelfArgKey?)) =>
          match lookupDynAssocWithArgs? ResolvedTy.beqExact assocTypes argKeys valKeys tid assocId superPath nonSelfArgKey? with
          | some r => markerVisitTyKeyOfResolved r fuel'
          | none => .unknown
        | _ => markerVisitTyKeyOfNominal (evalNicheNominalTyKey bundle ne ptyId fuel')
      | _ => .unknown

private def evalResolvedClauseWitnessKey (bundle : PolyBundle)
    (rtr : ResolvedTraitRef) (fuel : Nat := 16) : MarkerClauseWitnessKey :=
  match fuel with
  | 0 => .unknown
  | fuel' + 1 =>
    match rtr with
    | .NoopDestruct | .UnknownDestruct => .noop
    | .UnsupportedDynAssocBound _ => .unknown
    | .Impl implId implTys implConsts implTrs =>
      let isAssocFree := match bundle.traitImpls.find? (·.id == implId) with
        | some timpl => traitImplIsAssocFree bundle timpl 16
        | none => false
      if isAssocFree then .noop
      else
        .impl implId
          (implTys.map (markerVisitTyKeyOfResolved · fuel'))
          implConsts
          (implTrs.map (evalResolvedClauseWitnessKey bundle · fuel'))
    | .Builtin tid assocTypes _ =>
      if assocTypes.isEmpty || isAssocFreeBuiltinTrait bundle tid then .noop
      else .builtin (assocTypes.map fun (aid, r) => (aid, markerVisitTyKeyOfResolved r fuel'))
    | .Dyn tid _ _ assocTypes _ superPath _ _ nonSelfArgKey? =>
      if isAssocFreeBuiltinTrait bundle tid then .noop
      else
        let assocs := assocTypes.map fun (trTid, aid, sp, r?) =>
          let vk := match r? with
            | some r => markerVisitTyKeyOfResolved r fuel'
            | none => .unknown
          (trTid, aid, sp, vk)
        let ns := nonSelfArgKey?.map fun (nks, cs) => (nks.map markerVisitTyKeyOfNominal, cs)
        .dyn tid superPath assocs ns

private def evalNicheClauseWitnessKey (bundle : PolyBundle) (ne : NicheEnv)
    (trId : TraitRefId) (fuel : Nat := 16) : MarkerClauseWitnessKey :=
  match fuel with
  | 0 => .unknown
  | fuel' + 1 =>
    match resolveNicheTraitRef bundle ne trId fuel' with
    | some (.resolved rtr) => evalResolvedClauseWitnessKey bundle rtr fuel'
    | some (.polyImpl implId tArgs cArgs trArgs pEnv) =>
      let isAssocFree := match bundle.traitImpls.find? (·.id == implId) with
        | some timpl => traitImplIsAssocFree bundle timpl 16
        | none => false
      if isAssocFree then .noop
      else
        match cArgs.mapM (evalNicheConstIntLocal? pEnv · 16) with
        | some cs =>
          .impl implId
            (tArgs.map (evalNicheMarkerVisitTyKey bundle pEnv · fuel'))
            cs
            (trArgs.map (evalNicheClauseWitnessKey bundle pEnv · fuel'))
        | none => .unknown
    | some (.polyBuiltin assocs _ pointeeSelfTy? pEnv) =>
      if assocs.isEmpty && pointeeSelfTy?.isNone then .noop
      else
        let baseAssocs := assocs.map fun (aid, pty) =>
          (aid, evalNicheMarkerVisitTyKey bundle pEnv pty fuel')
        let fullAssocs := match pointeeSelfTy? with
          | some selfPolyTy =>
            if baseAssocs.any (·.1 == 0) then baseAssocs
            else if (polyTraitRefTraitId? bundle trId).map (isDiscriminantKindTrait bundle) == some true then
              (0, discriminantVisitKey bundle pEnv selfPolyTy fuel') :: baseAssocs
            else
              let fb := evalNicheMarkerVisitTyKey bundle pEnv selfPolyTy fuel'
              let metaKey := match polyTyNicheMetaKindLocal? bundle pEnv selfPolyTy 16 with
                | some mk => ptrMetadataVisitKey bundle mk fb
                | none => .ptrMetadata fb
              (0, metaKey) :: baseAssocs
          | none => baseAssocs
        if fullAssocs.isEmpty then .noop else .builtin fullAssocs
    | some (.nicheDyn tid assocs superPath _ _ nonSelfArgKey?) =>
      if isAssocFreeBuiltinTrait bundle tid then .noop
      else
        let convVal : NicheTyVal → MarkerVisitTyKey
          | .resolved r => markerVisitTyKeyOfResolved r fuel'
          | .closure pid pEnv => evalNicheMarkerVisitTyKey bundle pEnv pid fuel'
        let convAssocs := assocs.map fun (trTid, aid, sp, v?) =>
          (trTid, aid, sp, match v? with | some v => convVal v | none => .unknown)
        let ns := nonSelfArgKey?.map fun (nks, cs) => (nks.map markerVisitTyKeyOfNominal, cs)
        .dyn tid superPath convAssocs ns
    | none => .unknown

private abbrev NicheMarkerVisitKey :=
  Nat × List MarkerTri × List (Option Bool) × List Int × List MarkerClauseWitnessKey

private def resolvedTyKnownMarkerTri (bundle : PolyBundle) (rt : ResolvedTy)
    (allowPointeeOnly : Bool := true) : MarkerTri :=
  let pureTri := nominalKeyStructuralMarkerTri bundle rt.nominalKey [] 32
  let ex := nominalKeyMarkerExact bundle rt.nominalKey (some rt) allowPointeeOnly
  ⟨pureTri.freeze <|> (if ex.freeze then some rt.pointee.freeze else none),
   pureTri.unpin <|> (if ex.unpin then some rt.isRawUnpin else none),
   pureTri.unsafeUnpin <|> (if ex.unsafeUnpin then some rt.isRawUnsafeUnpin else none)⟩

private def polyTyNicheMarkerTri (bundle : PolyBundle) (ne : NicheEnv)
    (visited : List (NicheMarkerVisitKey × Bool)) (id : PolyTyId) (fuel : Nat := 32) : MarkerTri :=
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
          else if fAdt.isUnsafeCell && fAdt.numTypeVars > 0 then
            let t0 := match tArgs[0]? with
              | some a => polyTyNicheMarkerTri bundle ne visited a fuel'
              | none => .allNone
            ⟨some false, t0.unpin, t0.unsafeUnpin⟩
          else
            let effFreezeRule : PolyUnpinRule :=
              if fAdt.isUnsafeCell then .Always false else fAdt.freezeRule
            let argVis :=
              if hasNegCustomMarkerVars fAdt then visited.map (fun (vk, _) => (vk, true))
              else visited
            let argTris := tArgs.map (polyTyNicheMarkerTri bundle ne argVis · fuel')
            let argSized? := tArgs.map (polyTyNicheSized? bundle ne · 16)
            let cArgs? := cArgs.mapM (evalNicheConstIntLocal? ne · 16)
            let clauseKeys : List MarkerClauseWitnessKey :=
              (List.range fAdt.numTraitClauses).map fun ci =>
                match trArgs[ci]? with
                | some trId => evalNicheClauseWitnessKey bundle ne trId 16
                | none => .unknown
            let canVisit := cArgs?.isSome && clauseKeys.all MarkerClauseWitnessKey.isConcrete
            let visitKey : NicheMarkerVisitKey :=
              (fAdt.id, argTris, argSized?, cArgs?.getD [], clauseKeys)
            let isOpaque := fAdt.kind == .Opaque
            if canVisit && visited.any (fun (vk, neg) => neg && vk == visitKey) then
              .allNone
            else if canVisit && visited.any (fun (vk, neg) => !neg && vk == visitKey) then
              ⟨cycleRuleVal effFreezeRule argTris argSized? .freeze isOpaque,
               cycleRuleVal fAdt.unpinRule argTris argSized? .unpin isOpaque,
               cycleRuleVal fAdt.unsafeUnpinRule argTris argSized? .unsafeUnpin isOpaque⟩
            else
              let visited' := if canVisit then (visitKey, false) :: visited else visited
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
                ⟨evalTriRule effFreezeRule argTris argSized? .freeze structTri.freeze,
                 evalTriRule fAdt.unpinRule argTris argSized? .unpin structTri.unpin,
                 evalTriRule fAdt.unsafeUnpinRule argTris argSized? .unsafeUnpin structTri.unsafeUnpin⟩
    else .allNone

/-- Coinductive (greatest-fixed-point) 3-valued marker evaluation of `adt` under `env`,
    combining 100% oracle-free `adtStructuralMarkerTri` with `NicheEnv` `.TraitType`-aware
    `polyTyNicheMarkerTri` (`R40C-H1`, `R40C-H5`, `R41C-H1`). -/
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
      else if adt.isUnsafeCell && adt.numTypeVars > 0 then
        let t0 := argTris.getD 0 .allNone
        ⟨some false, t0.unpin, t0.unsafeUnpin⟩
      else
        let effFreezeRule : PolyUnpinRule :=
          if adt.isUnsafeCell then .Always false else adt.freezeRule
        let ne := nicheEnvOfMono env
        let clauseKeys : List MarkerClauseWitnessKey :=
          (List.range adt.numTraitClauses).map fun ci =>
            match env.traitArgs[ci]? with
            | some rtr => evalResolvedClauseWitnessKey bundle rtr 16
            | none => .unknown
        let canVisit := clauseKeys.all MarkerClauseWitnessKey.isConcrete
        let initVis : List (NicheMarkerVisitKey × Bool) :=
          if canVisit then [((adt.id, argTris, argSized?, env.constArgs, clauseKeys), false)]
          else []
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
          ⟨evalTriRule effFreezeRule argTris argSized? .freeze structTri.freeze,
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

private def scalarPointeeInfo? (T : Type) [Target T] (ty : Ty) (inhabited : Bool := true) :
    Option PointeeInfo :=
  (ty.layout? T).map fun layout =>
    { layout, inhabited, unsafe_cells := .Sized [], freeze := true, unpin := true }

private def allCellsStrategyForLayout : LayoutStrategy → UnsafeCellStrategy
  | .Sized sz _ =>
    if sz.raw == 0 then .Sized [] else .Sized [(⟨0⟩, sz)]
  | .Slice esz _ =>
    if esz.raw == 0 then .Slice [] else .Slice [(⟨0⟩, esz)]
  | .Tuple head tail =>
    let hc := if head.«end».raw == 0 then [] else [(⟨0⟩, head.«end»)]
    .Tuple hc (allCellsStrategyForLayout tail)
  | .TraitObject _ => .TraitObject

private def pointeeInfoCompat (a b : PointeeInfo) : Bool :=
  a.layout == b.layout &&
  a.inhabited == b.inhabited &&
  normalizeUnsafeCells a.unsafe_cells == normalizeUnsafeCells b.unsafe_cells &&
  a.freeze == b.freeze &&
  a.unpin == b.unpin

private def expectedNominalKeyPointee? (T : Type) [Target T] (bundle : PolyBundle)
    (nk : NominalTyKey) (fuel : Nat := 40) : Option (PointeeInfo × Bool × Bool) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match nk with
    | .int it =>
      if Target.validSize T it.size then
        (scalarPointeeInfo? T (.Int it)).map (·, true, true)
      else none
    | .bool =>
      (scalarPointeeInfo? T .Bool).map (·, true, true)
    | .char =>
      (scalarPointeeInfo? T IntType.charType).map (·, true, true)
    | .rawByte =>
      (scalarPointeeInfo? T rawByteTy).map (·, true, true)
    | .never =>
      (scalarPointeeInfo? T neverTy (inhabited := false)).map (·, true, true)
    | .ref mutbl ptNk =>
      match expectedNominalKeyPointee? T bundle ptNk fuel' with
      | some (ptPi, _, _) =>
        (scalarPointeeInfo? T (.Ptr (.Ref mutbl ptPi)) (inhabited := ptPi.inhabited)).map (·, true, true)
      | none => none
    | .box ptNk allocNk? =>
      let allocInhab? : Option Bool := match allocNk? with
        | none => some true
        | some aNk =>
          if !isGlobalAllocNominalKey bundle aNk then none
          else (expectedNominalKeyPointee? T bundle aNk fuel').map (·.1.inhabited)
      match expectedNominalKeyPointee? T bundle ptNk fuel', allocInhab? with
      | some (ptPi, _, _), some allocInhab =>
        (scalarPointeeInfo? T (.Ptr (.Box ptPi)) (inhabited := ptPi.inhabited && allocInhab)).map (·, true, true)
      | _, _ => none
    | .nonNull ptNk =>
      match expectedNominalKeyPointee? T bundle ptNk fuel' with
      | some (ptPi, _, _) =>
        let mk := ptPi.layout.metaKind
        (scalarPointeeInfo? T (.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull)).map (·, true, true)
      | none => none
    | .dynMetadata _ =>
      (scalarPointeeInfo? T (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)).map (·, true, true)
    | .ptrMetadata ptNk =>
      match expectedNominalKeyPointee? T bundle ptNk fuel' with
      | some (ptPi, _, _) =>
        let ty : Ty := match ptPi.layout.metaKind with
          | .None => unitTy
          | .ElementCount => .Int ⟨.Unsigned, Target.ptrSize T⟩
          | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
        let sizeOk : Bool := match ty with
          | .Int it => Target.validSize T it.size
          | _ => true
        if sizeOk then (scalarPointeeInfo? T ty).map (·, true, true) else none
      | none => none
    | .pattern baseNk patOpt =>
      match expectedNominalKeyPointee? T bundle baseNk fuel' with
      | none => none
      | some (bPi, bRU, bRUU) =>
        match patOpt with
        | none => some (bPi, bRU, bRUU)
        | some .PatternedPtrNonNull =>
          if bPi.layout.isSized && bPi.freeze && bPi.unpin &&
              isEmptyNormCells (normalizeUnsafeCells bPi.unsafe_cells) then
            some (bPi, bRU, bRUU)
          else none
        | some (.PatternedInt niches) =>
          match unwrapNominalPatternInt? baseNk with
          | some it =>
            some ({ bPi with inhabited := bPi.inhabited && patternedPrimStepInhabited (.Int it) (.PatternedInt niches) }, bRU, bRUU)
          | none => none
    | .array elemNk len =>
      if len < 0 then none
      else
        match expectedNominalKeyPointee? T bundle elemNk fuel' with
        | some (ePi, eRU, eRUU) =>
          match ePi.layout, ePi.unsafe_cells with
          | .Sized esz eal, .Sized ecells =>
            match Size.fromBytes (esz.bytes * len) with
            | some totalSz =>
              if !Target.validSize T totalSz then none
              else
                let pi : PointeeInfo := {
                  layout := .Sized totalSz eal
                  inhabited := ePi.inhabited || len == 0
                  unsafe_cells := .Sized (arrayUnsafeCells esz len.toNat ecells)
                  freeze := ePi.freeze
                  unpin := ePi.unpin
                }
                some (pi, eRU, eRUU)
            | none => none
          | _, _ => none
        | none => none
    | .slice elemNk =>
      match expectedNominalKeyPointee? T bundle elemNk fuel' with
      | some (ePi, eRU, eRUU) =>
        match ePi.layout, ePi.unsafe_cells with
        | .Sized esz eal, .Sized ecells =>
          let pi : PointeeInfo := {
            layout := .Slice esz eal
            inhabited := true
            unsafe_cells := .Slice ecells
            freeze := ePi.freeze
            unpin := ePi.unpin
          }
          some (pi, eRU, eRUU)
        | _, _ => none
      | none => none
    | .adt argDeclId argNomArgs argConsts =>
      match bundle.adts.find? (·.id == argDeclId) with
      | none => none
      | some argAdt =>
        if argAdt.isBox then
          match argNomArgs[0]? with
          | none => none
          | some ptNk =>
            let allocInhab? : Option Bool := match argNomArgs[1]? with
              | none => some true
              | some aNk =>
                if !isGlobalAllocNominalKey bundle aNk then none
                else (expectedNominalKeyPointee? T bundle aNk fuel').map (·.1.inhabited)
            match expectedNominalKeyPointee? T bundle ptNk fuel', allocInhab? with
            | some (ptPi, _, _), some allocInhab =>
              (scalarPointeeInfo? T (.Ptr (.Box ptPi)) (inhabited := ptPi.inhabited && allocInhab)).map (·, true, true)
            | _, _ => none
        else if argAdt.isPhantomData then
          let aRU? : Option Bool := match argNomArgs[0]? with
            | none => some true
            | some a0 => (expectedNominalKeyPointee? T bundle a0 fuel').map (·.2.1)
          aRU?.map fun aRU =>
            ({ layout := .Sized Size.ZERO Align.ONE, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := aRU }, aRU, true)
        else if argAdt.isPhantomPinned then
          some ({ layout := .Sized Size.ZERO Align.ONE, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := false }, false, false)
        else if argAdt.isGlobalAlloc || (argAdt.isTuple && argNomArgs.isEmpty) then
          some ({ layout := .Sized Size.ZERO Align.ONE, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }, true, true)
        else
          let argMatches := bundle.oracle.entries.filter fun ae =>
            !ae.isCycleStub && !ae.isCycleScratch &&
            ae.declId == argDeclId &&
            ae.constArgs == argConsts &&
            (if argNomArgs.isEmpty then ae.typeArgNominalKeys.isEmpty else ae.typeArgNominalKeys == argNomArgs)
          match argMatches with
          | entry :: rest =>
            match entry.pointeeInfo with
            | none => none
            | some pi =>
              let agrees := rest.all fun o =>
                (match o.pointeeInfo with | some opi => pointeeInfoCompat opi pi | none => false) &&
                o.rawUnpin?.getD pi.unpin == entry.rawUnpin?.getD pi.unpin &&
                o.rawUnsafeUnpin?.getD pi.unpin == entry.rawUnsafeUnpin?.getD pi.unpin
              if agrees then
                some (pi, entry.rawUnpin?.getD pi.unpin, entry.rawUnsafeUnpin?.getD pi.unpin)
              else none
          | [] =>
            if argAdt.isUnsafeCell || argAdt.isUnsafePinned then
              match argNomArgs[0]? with
              | none => none
              | some innerNk =>
                match expectedNominalKeyPointee? T bundle innerNk fuel' with
                | none => none
                | some (iPi, iRU, iRUU) =>
                  let lay :=
                    if iPi.layout.isSized then iPi.layout
                    else .Tuple { «end» := Size.ZERO, align := Align.ONE, packed_align := none } iPi.layout
                  let rawU := if argAdt.isUnsafePinned then false else iRU
                  let rawUU := if argAdt.isUnsafePinned then false else iRUU
                  let pi : PointeeInfo := {
                    layout := lay
                    inhabited := iPi.inhabited
                    unsafe_cells := allCellsStrategyForLayout lay
                    freeze := false
                    unpin := rawU && rawUU
                  }
                  some (pi, rawU, rawUU)
            else none
    | .unknown => none
termination_by structural fuel

mutual
  private def nominalKeyMetaKind? (bundle : PolyBundle) (nk : NominalTyKey)
      (fuel : Nat := 40) : Option PointerMetaKind :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      match nk with
      | .int _ | .bool | .char | .rawByte | .never
      | .ref _ _ | .box _ _ | .nonNull _ | .dynMetadata _
      | .ptrMetadata _ | .array _ _ => some .None
      | .slice _ => some .ElementCount
      | .pattern baseNk _ => nominalKeyMetaKind? bundle baseNk fuel'
      | .unknown => none
      | .adt dId subNoms _ =>
        match bundle.adts.find? (·.id == dId) with
        | none => none
        | some a =>
          if a.isBox || a.isPhantomData || a.isPhantomPinned || a.isGlobalAlloc then
            some .None
          else if a.isUnsafeCell || a.isUnsafePinned then
            subNoms[0]?.bind (nominalKeyMetaKind? bundle · fuel')
          else if a.isTuple then
            match subNoms.getLast? with
            | none => some .None
            | some lastNk => nominalKeyMetaKind? bundle lastNk fuel'
          else
            let argMks := subNoms.map (nominalKeyMetaKind? bundle · fuel')
            match a.kind with
            | .Alias inner =>
              polyTyMetaKindWithArgs? bundle argMks inner fuel'
            | _ =>
              match a.ptrMetadata with
              | some .None => some .None
              | some .Length => some .ElementCount
              | some (.VTable vtTid) => some (.VTablePointer ⟨mkName vtTid⟩)
              | some (.InheritFrom inner) =>
                polyTyMetaKindWithArgs? bundle argMks inner fuel'
              | none =>
                match a.kind with
                | .Union _ | .Enum _ => some .None
                | .Struct [] => some .None
                | .Struct fs => fs.getLast?.bind (polyTyMetaKindWithArgs? bundle argMks · fuel')
                | .Opaque | .Alias _ => none
  termination_by structural fuel

  private def polyTyMetaKindWithArgs? (bundle : PolyBundle) (argMks : List (Option PointerMetaKind))
      (id : PolyTyId) (fuel : Nat) : Option PointerMetaKind :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      if h : id < bundle.polyTypes.size then
        match bundle.polyTypes[id] with
        | .Int _ | .Bool | .Char | .RawByte | .Never | .FnDef | .FnPtr
        | .Ref _ _ | .Box _ _ | .RawPtr _ | .Array _ _ | .PtrMetadata _
        | .DynMetadata _ | .VTablePtr _ => some .None
        | .Slice _ => some .ElementCount
        | .DynTrait tid _ _ _ _ => some (.VTablePointer ⟨mkName tid⟩)
        | .Pattern base _ => polyTyMetaKindWithArgs? bundle argMks base fuel'
        | .TypeVar depth vid =>
          if depth == 0 then argMks.getD vid none else none
        | .Adt declId subTArgs _ _ =>
          match bundle.adts.find? (·.id == declId) with
          | none => none
          | some a =>
            if a.isBox || a.isPhantomData || a.isPhantomPinned || a.isGlobalAlloc then
              some .None
            else if a.isUnsafeCell || a.isUnsafePinned then
              subTArgs[0]?.bind (polyTyMetaKindWithArgs? bundle argMks · fuel')
            else if a.isTuple then
              match subTArgs.getLast? with
              | none => some .None
              | some lastId => polyTyMetaKindWithArgs? bundle argMks lastId fuel'
            else
              let subMks := subTArgs.map (polyTyMetaKindWithArgs? bundle argMks · fuel')
              match a.kind with
              | .Alias inner => polyTyMetaKindWithArgs? bundle subMks inner fuel'
              | _ =>
                match a.ptrMetadata with
                | some .None => some .None
                | some .Length => some .ElementCount
                | some (.VTable vtTid) => some (.VTablePointer ⟨mkName vtTid⟩)
                | some (.InheritFrom inner) => polyTyMetaKindWithArgs? bundle subMks inner fuel'
                | none =>
                  match a.kind with
                  | .Union _ | .Enum _ => some .None
                  | .Struct [] => some .None
                  | .Struct fs => fs.getLast?.bind (polyTyMetaKindWithArgs? bundle subMks · fuel')
                  | .Opaque | .Alias _ => none
        | .TraitType trId assocId _ _ _ =>
          let isAlwaysSizedAssoc : Bool :=
            assocId == 0 &&
            match bundle.traitRefs[trId]? with
            | some (.Clause _ _ tid) | some (.ParentClause _ _ tid ..) | some (.BuiltinOrAuto tid ..)
            | some (.TraitImpl _ tid ..) | some (.SelfId tid) | some (.Dyn tid ..) =>
              match bundle.traits.find? (·.id == tid) with
              | some td =>
                isSysrootCoreTraitDecl bundle td && (
                  td.langItem == some "DiscriminantKind" || td.name == "core::marker::DiscriminantKind" ||
                  td.langItem == some "Pointee" || td.langItem == some "PointeeTrait" ||
                  td.name == "core::ptr::metadata::Pointee")
              | none => false
            | _ => false
          if isAlwaysSizedAssoc then some .None else none
        | .Unsupported _ => none
      else none
  termination_by structural fuel
end

private def patternPtrNonNullBaseMetaKind? (bundle : PolyBundle) (nk : NominalTyKey)
    (fuel : Nat := 40) : Option PointerMetaKind :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match nk with
    | .pattern inner _ => patternPtrNonNullBaseMetaKind? bundle inner fuel'
    | .nonNull ptNk | .ref _ ptNk | .box ptNk _ => nominalKeyMetaKind? bundle ptNk 40
    | .dynMetadata _ => some .None
    | .adt dId subNoms _ =>
      match bundle.adts.find? (·.id == dId) with
      | some a =>
        if a.isBox then subNoms[0]?.bind (nominalKeyMetaKind? bundle · 40)
        else none
      | none => none
    | _ => none
termination_by structural fuel

private def isAnyVTableRefPointee (bundle : PolyBundle) (ptNk : NominalTyKey) : Bool :=
  match ptNk with
  | .adt dId [] [] =>
    ((bundle.adts.find? (·.id == dId)).bind (·.vtableTraitId?)).isSome
  | _ => false

private def polyTyToNominalKeyWith? (bundle : PolyBundle) (argNoms : List NominalTyKey)
    (id : PolyTyId) (fuel : Nat := 24) : Option NominalTyKey :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match bundle.polyTypes[id]? with
    | none => none
    | some (.TypeVar d vid) => if d == 0 then argNoms[vid]? else none
    | some (.Int it) => some (.int it)
    | some .Bool => some .bool
    | some .Char => some .char
    | some .RawByte => some .rawByte
    | some .Never => some .never
    | some (.Ref mutbl pt) => (polyTyToNominalKeyWith? bundle argNoms pt fuel').map (.ref mutbl)
    | some (.Box pt alloc?) =>
      match polyTyToNominalKeyWith? bundle argNoms pt fuel',
            alloc?.mapM (polyTyToNominalKeyWith? bundle argNoms · fuel') with
      | some pNk, some aNk? => some (.box pNk aNk?)
      | _, _ => none
    | some (.Array elem (.Int n _)) => (polyTyToNominalKeyWith? bundle argNoms elem fuel').map (.array · n)
    | some (.Array _ _) => none
    | some (.Slice elem) => (polyTyToNominalKeyWith? bundle argNoms elem fuel').map .slice
    | some (.Pattern inner patOpt) =>
      match patOpt with
      | some .PatternedPtrNonNull =>
        let unwrapped? : Option NominalTyKey :=
          match bundle.polyTypes[inner]? with
          | some (.RawPtr pt) =>
            (polyTyToNominalKeyWith? bundle argNoms pt fuel').map .nonNull
          | some (.Adt dId subTArgs _ _) =>
            match bundle.adts.find? (·.id == dId) with
            | some adt =>
              match adt.kind with
              | .Alias aInner =>
                match bundle.polyTypes[aInner]? with
                | some (.RawPtr pt) =>
                  match subTArgs.mapM (polyTyToNominalKeyWith? bundle argNoms · fuel') with
                  | some nks => (polyTyToNominalKeyWith? bundle nks pt fuel').map .nonNull
                  | none => none
                | _ => none
              | _ => none
            | none => none
          | _ => none
        match unwrapped? with
        | some nk => some nk
        | none => (polyTyToNominalKeyWith? bundle argNoms inner fuel').map (.pattern · patOpt)
      | _ => (polyTyToNominalKeyWith? bundle argNoms inner fuel').map (.pattern · patOpt)
    | some (.RawPtr _) | some .FnDef | some .FnPtr | some (.VTablePtr _)
    | some (.DynTrait ..) => some .unknown
    | some (.DynMetadata inner) => (polyTyToNominalKeyWith? bundle argNoms inner fuel').map .dynMetadata
    | some (.PtrMetadata inner) => (polyTyToNominalKeyWith? bundle argNoms inner fuel').map .ptrMetadata
    | some (.Adt dId subTArgs subCArgs _) =>
      match bundle.adts.find? (·.id == dId) with
      | some adt =>
        match adt.kind with
        | .Alias inner =>
          match subTArgs.mapM (polyTyToNominalKeyWith? bundle argNoms · fuel') with
          | some nks => polyTyToNominalKeyWith? bundle nks inner fuel'
          | none => none
        | _ =>
          match subCArgs.mapM (fun | .Int v _ => some v | _ => none),
                subTArgs.mapM (polyTyToNominalKeyWith? bundle argNoms · fuel') with
          | some cs, some nks => some (.adt dId nks cs)
          | _, _ => none
      | none => none
    | some (.TraitType ..) | some (.Unsupported _) => none
termination_by structural fuel

mutual
  @[nospecialize] def nominalKeyInhabited? (T : Type) [Target T] (bundle : PolyBundle)
      (nk : NominalTyKey) (fuel : Nat := 40)
      (refDepth : Nat := 0)
      (visited : List (Nat × Nat × List NominalTyKey × List Int) := []) : Option Bool :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      if let some (pi, _, _) := expectedNominalKeyPointee? T bundle nk 40 then
        some pi.inhabited
      else
        match nk with
        | .never => some false
        | .int _ | .bool | .char | .rawByte | .slice _ | .nonNull _
        | .dynMetadata _ | .ptrMetadata _ | .unknown => some true
        | .array elemNk len =>
          if len < 0 then none
          else if len == 0 then some true
          else nominalKeyInhabited? T bundle elemNk fuel' refDepth visited
        | .ref mutbl ptNk =>
          if mutbl == .Immutable && isAnyVTableRefPointee bundle ptNk then some true
          else nominalKeyInhabited? T bundle ptNk fuel' (refDepth + 1) visited
        | .box ptNk allocNk? =>
          let ptInh? := nominalKeyInhabited? T bundle ptNk fuel' (refDepth + 1) visited
          let allocInh? := match allocNk? with
            | none => some true
            | some aNk => nominalKeyInhabited? T bundle aNk fuel' refDepth visited
          match ptInh?, allocInh? with
          | some false, _ | _, some false => some false
          | some true, some true => some true
          | _, _ => none
        | .pattern baseNk none | .pattern baseNk (some .PatternedPtrNonNull) =>
          nominalKeyInhabited? T bundle baseNk fuel' refDepth visited
        | .pattern baseNk (some (.PatternedInt niches)) =>
          match unwrapNominalPatternInt? baseNk, nominalKeyInhabited? T bundle baseNk fuel' refDepth visited with
          | some it, some b => some (b && patternedPrimStepInhabited (.Int it) (.PatternedInt niches))
          | _, _ => none
        | .adt dId subNoms subConsts =>
          match bundle.adts.find? (·.id == dId) with
          | none => none
          | some argAdt =>
            if argAdt.isBox then
              let ptInh? := subNoms[0]?.bind (nominalKeyInhabited? T bundle · fuel' (refDepth + 1) visited)
              let allocInh? := match subNoms[1]? with
                | none => some true
                | some aNk => nominalKeyInhabited? T bundle aNk fuel' refDepth visited
              match ptInh?, allocInh? with
              | some false, _ | _, some false => some false
              | some true, some true => some true
              | _, _ => none
            else if argAdt.isPhantomData || argAdt.isPhantomPinned || argAdt.isGlobalAlloc then
              some true
            else if argAdt.isUnsafeCell || argAdt.isUnsafePinned then
              subNoms[0]?.bind (nominalKeyInhabited? T bundle · fuel' refDepth visited)
            else if argAdt.isTuple then
              let fInhs := subNoms.map (nominalKeyInhabited? T bundle · fuel' refDepth visited)
              if fInhs.any (· == some false) then some false
              else if fInhs.all (· == some true) then some true
              else none
            else
              let hasUnknownArg := subNoms.any (· == .unknown)
              match visited.find? (fun (_, d, nArgs, cAs) =>
                  d == dId && !hasUnknownArg && nArgs == subNoms && cAs == subConsts) with
              | some (prevRefDepth, _, _, _) =>
                if refDepth > prevRefDepth then some true else some false
              | none =>
                if (visited.filter (fun (_, d, _, _) => d == dId)).length >= 12 then
                  none
                else
                  let visited' := (refDepth, dId, subNoms, subConsts) :: visited
                  match argAdt.kind with
                  | .Union _ => some true
                  | .Struct fs =>
                    let subInhs := subNoms.map (nominalKeyInhabited? T bundle · fuel' refDepth visited')
                    let fInhs := fs.map (polyTyKnownInhabitedWithArgs? T bundle subInhs · fuel' subNoms refDepth visited')
                    if fInhs.any (· == some false) then some false
                    else if fInhs.all (· == some true) then some true
                    else none
                  | .Enum vs =>
                    if vs.isEmpty then some false
                    else if vs.any (fun (_, _, fs) => fs.isEmpty) then some true
                    else
                      let subInhs := subNoms.map (nominalKeyInhabited? T bundle · fuel' refDepth visited')
                      let vInhs := vs.map fun (_, _, fs) =>
                        fs.map (polyTyKnownInhabitedWithArgs? T bundle subInhs · fuel' subNoms refDepth visited')
                      if vInhs.any (fun vi => vi.all (· == some true)) then some true
                      else if vInhs.all (fun vi => vi.any (· == some false)) then some false
                      else none
                  | .Opaque | .Alias _ => none
  termination_by structural fuel

  @[nospecialize] private def polyTyKnownInhabitedWithArgs? (T : Type) [Target T] (bundle : PolyBundle)
      (argInhs : List (Option Bool)) (id : PolyTyId) (fuel : Nat)
      (argNoms : List NominalTyKey := [])
      (refDepth : Nat := 0)
      (visited : List (Nat × Nat × List NominalTyKey × List Int) := []) : Option Bool :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      if h : id < bundle.polyTypes.size then
        match bundle.polyTypes[id] with
        | .Never => some false
        | .Int _ | .Bool | .Char | .RawByte | .RawPtr _ | .FnDef | .FnPtr
        | .VTablePtr _ | .DynMetadata _ | .PtrMetadata _ | .Slice _
        | .DynTrait .. => some true
        | .TypeVar depth vid =>
          if depth == 0 then argInhs.getD vid none else none
        | .Ref _ pt =>
          polyTyKnownInhabitedWithArgs? T bundle argInhs pt fuel' argNoms (refDepth + 1) visited
        | .Box pt alloc? =>
          let ptInh? := polyTyKnownInhabitedWithArgs? T bundle argInhs pt fuel' argNoms (refDepth + 1) visited
          let allocInh? := match alloc? with
            | none => some true
            | some aId => polyTyKnownInhabitedWithArgs? T bundle argInhs aId fuel' argNoms refDepth visited
          match ptInh?, allocInh? with
          | some false, _ | _, some false => some false
          | some true, some true => some true
          | _, _ => none
        | .Array elem cnt =>
          match cnt with
          | .Int 0 _ => some true
          | .Int n _ =>
            if n > 0 then polyTyKnownInhabitedWithArgs? T bundle argInhs elem fuel' argNoms refDepth visited
            else none
          | _ =>
            if polyTyKnownInhabitedWithArgs? T bundle argInhs elem fuel' argNoms refDepth visited == some true then some true
            else none
        | .Pattern inner patOpt =>
          match patOpt with
          | none | some .PatternedPtrNonNull =>
            polyTyKnownInhabitedWithArgs? T bundle argInhs inner fuel' argNoms refDepth visited
          | some (.PatternedInt niches) =>
            match bundle.polyTypes[inner]? with
            | some (.Int it) =>
              if patternedPrimStepInhabited (.Int it) (.PatternedInt niches) then
                polyTyKnownInhabitedWithArgs? T bundle argInhs inner fuel' argNoms refDepth visited
              else some false
            | _ => none
        | .Adt subId subTArgs subCArgs _ =>
          match (if subTArgs.isEmpty && subCArgs.isEmpty then
              expectedNominalKeyPointee? T bundle (.adt subId [] []) 40
            else none) with
          | some (pi, _, _) => some pi.inhabited
          | none =>
            match bundle.adts.find? (·.id == subId) with
            | none => none
            | some subAdt =>
              if subAdt.isBox then
                let ptInh? := subTArgs[0]?.bind (polyTyKnownInhabitedWithArgs? T bundle argInhs · fuel' argNoms (refDepth + 1) visited)
                let allocInh? := match subTArgs[1]? with
                  | none => some true
                  | some aId => polyTyKnownInhabitedWithArgs? T bundle argInhs aId fuel' argNoms refDepth visited
                match ptInh?, allocInh? with
                | some false, _ | _, some false => some false
                | some true, some true => some true
                | _, _ => none
              else if subAdt.isPhantomData || subAdt.isPhantomPinned || subAdt.isGlobalAlloc then
                some true
              else if subAdt.isUnsafeCell || subAdt.isUnsafePinned then
                subTArgs[0]?.bind (polyTyKnownInhabitedWithArgs? T bundle argInhs · fuel' argNoms refDepth visited)
              else if subAdt.isTuple then
                let fInhs := subTArgs.map (polyTyKnownInhabitedWithArgs? T bundle argInhs · fuel' argNoms refDepth visited)
                if fInhs.any (· == some false) then some false
                else if fInhs.all (· == some true) then some true
                else none
              else
                let mNoms? := subTArgs.mapM (polyTyToNominalKeyWith? bundle argNoms · fuel')
                let mCs? := subCArgs.mapM (fun | .Int v _ => some v | _ => none)
                let cycleHit? : Option Bool := match mNoms?, mCs? with
                  | some mNoms, some mCs =>
                    if mNoms.any (· == .unknown) then none
                    else match visited.find? (fun (_, d, nArgs, cAs) => d == subId && nArgs == mNoms && cAs == mCs) with
                      | some (prevRefDepth, _, _, _) => some (refDepth > prevRefDepth)
                      | none => none
                  | _, _ => none
                match cycleHit? with
                | some b => some b
                | none =>
                  if (visited.filter (fun (_, d, _, _) => d == subId)).length >= 12 then
                    none
                  else
                    let visited' := match mNoms?, mCs? with
                      | some mNoms, some mCs => (refDepth, subId, mNoms, mCs) :: visited
                      | _, _ => visited
                    let nextNoms := mNoms?.getD []
                    match subAdt.kind with
                    | .Alias inner =>
                      let subInhs := subTArgs.map (polyTyKnownInhabitedWithArgs? T bundle argInhs · fuel' argNoms refDepth visited')
                      polyTyKnownInhabitedWithArgs? T bundle subInhs inner fuel' nextNoms refDepth visited'
                    | .Union _ => some true
                    | .Struct fs =>
                      let subInhs := subTArgs.map (polyTyKnownInhabitedWithArgs? T bundle argInhs · fuel' argNoms refDepth visited')
                      let fInhs := fs.map (polyTyKnownInhabitedWithArgs? T bundle subInhs · fuel' nextNoms refDepth visited')
                      if fInhs.any (· == some false) then some false
                      else if fInhs.all (· == some true) then some true
                      else none
                    | .Enum vs =>
                      if vs.isEmpty then some false
                      else if vs.any (fun (_, _, fs) => fs.isEmpty) then some true
                      else
                        let subInhs := subTArgs.map (polyTyKnownInhabitedWithArgs? T bundle argInhs · fuel' argNoms refDepth visited')
                        let vInhs := vs.map fun (_, _, fs) =>
                          fs.map (polyTyKnownInhabitedWithArgs? T bundle subInhs · fuel' nextNoms refDepth visited')
                        if vInhs.any (fun vi => vi.all (· == some true)) then some true
                        else if vInhs.all (fun vi => vi.any (· == some false)) then some false
                        else none
                    | .Opaque =>
                      match mCs?, mNoms? with
                      | some mCs, some mNoms =>
                        (expectedNominalKeyPointee? T bundle (.adt subId mNoms mCs) 40).map (·.1.inhabited)
                      | _, _ => none
        | .TraitType trId assocId _ _ _ =>
          let isAlwaysInhabAssoc : Bool :=
            assocId == 0 &&
            match bundle.traitRefs[trId]? with
            | some (.Clause _ _ tid) | some (.ParentClause _ _ tid ..) | some (.BuiltinOrAuto tid ..)
            | some (.TraitImpl _ tid ..) | some (.SelfId tid) | some (.Dyn tid ..) =>
              match bundle.traits.find? (·.id == tid) with
              | some td =>
                isSysrootCoreTraitDecl bundle td && (
                  td.langItem == some "DiscriminantKind" || td.name == "core::marker::DiscriminantKind" ||
                  td.langItem == some "Pointee" || td.langItem == some "PointeeTrait" ||
                  td.name == "core::ptr::metadata::Pointee")
              | none => false
            | _ => false
          if isAlwaysInhabAssoc then some true else none
        | .Unsupported _ => none
      else none
  termination_by structural fuel
end

@[nospecialize] private def expectedNominalKeyPointeeWithTy? (T : Type) [Target T]
    (bundle : PolyBundle) (nk : NominalTyKey) (ty? : Option Ty) (fuel : Nat := 40) :
    Option (PointeeInfo × Bool × Bool) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match expectedNominalKeyPointee? T bundle nk fuel' with
    | some res => some res
    | none =>
      match nk, ty? with
      | .unknown, some t@(.Ptr (.Raw _))
      | .unknown, some t@(.PatternedPrim (.Ptr (.Raw _)) .PatternedPtrNonNull)
      | .unknown, some t@(.Ptr .FnPtr)
      | .unknown, some t@(.Ptr (.VTablePtr _)) =>
        (scalarPointeeInfo? T t).map (·, true, true)
      | .unknown, some (.Tuple [] head none) =>
        if head.«end» == Size.ZERO then
          some ({ layout := .Sized Size.ZERO head.align, inhabited := true,
                  unsafe_cells := .Sized [], freeze := true, unpin := true }, true, true)
        else none
      | .pattern baseNk none, _ =>
        expectedNominalKeyPointeeWithTy? T bundle baseNk ty? fuel'
      | .pattern baseNk (some .PatternedPtrNonNull), some (.PatternedPrim bt .PatternedPtrNonNull) =>
        match expectedNominalKeyPointeeWithTy? T bundle baseNk (some bt) fuel' with
        | some (bPi, bRU, bRUU) =>
          if bPi.layout.isSized && bPi.freeze && bPi.unpin &&
              isEmptyNormCells (normalizeUnsafeCells bPi.unsafe_cells) then
            some (bPi, bRU, bRUU)
          else none
        | none => none
      | .pattern baseNk (some (.PatternedInt niches)), some (.PatternedPrim bt _) =>
        match unwrapNominalPatternInt? baseNk, expectedNominalKeyPointeeWithTy? T bundle baseNk (some bt) fuel' with
        | some it, some (bPi, bRU, bRUU) =>
          some ({ bPi with inhabited := bPi.inhabited && patternedPrimStepInhabited (.Int it) (.PatternedInt niches) }, bRU, bRUU)
        | _, _ => none
      | .array elemNk len, some (.Array ety elen) =>
        if len < 0 || elen != len then none
        else
          match expectedNominalKeyPointeeWithTy? T bundle elemNk (some ety) fuel' with
          | some (ePi, eRU, eRUU) =>
            match ePi.layout, ePi.unsafe_cells with
            | .Sized esz eal, .Sized ecells =>
              match Size.fromBytes (esz.bytes * len) with
              | some totalSz =>
                if !Target.validSize T totalSz then none
                else
                  let pi : PointeeInfo := {
                    layout := .Sized totalSz eal
                    inhabited := ePi.inhabited || len == 0
                    unsafe_cells := .Sized (arrayUnsafeCells esz len.toNat ecells)
                    freeze := ePi.freeze
                    unpin := ePi.unpin
                  }
                  some (pi, eRU, eRUU)
              | none => none
            | _, _ => none
          | none => none
      | .slice elemNk, some (.Slice ety) =>
        match expectedNominalKeyPointeeWithTy? T bundle elemNk (some ety) fuel' with
        | some (ePi, eRU, eRUU) =>
          match ePi.layout, ePi.unsafe_cells with
          | .Sized esz eal, .Sized ecells =>
            let pi : PointeeInfo := {
              layout := .Slice esz eal
              inhabited := true
              unsafe_cells := .Slice ecells
              freeze := ePi.freeze
              unpin := ePi.unpin
            }
            some (pi, eRU, eRUU)
          | _, _ => none
        | none => none
      | .ref mutbl _, some t@(.Ptr (.Ref m' ipi)) =>
        if m' == mutbl then
          (scalarPointeeInfo? T t (inhabited := ipi.inhabited)).map (·, true, true)
        else none
      | .ref .Immutable ptNk, some t@(.Ptr (.VTablePtr vtName)) =>
        if isVTableRefPointeeFor bundle .Immutable ptNk vtName then
          (scalarPointeeInfo? T t).map (·, true, true)
        else none
      | .box _ allocNk?, some t@(.Ptr (.Box ipi)) =>
        let allocInhab? : Option Bool := match allocNk? with
          | none => some true
          | some aNk =>
            if !isGlobalAllocNominalKey bundle aNk then none
            else
              (expectedNominalKeyPointee? T bundle aNk fuel').map (·.1.inhabited) <|>
              nominalKeyInhabited? T bundle aNk fuel'
        allocInhab?.bind fun ai =>
          (scalarPointeeInfo? T t (inhabited := ipi.inhabited && ai)).map (·, true, true)
      | .adt argDeclId argNomArgs _, _ =>
        match bundle.adts.find? (·.id == argDeclId) with
        | none => none
        | some argAdt =>
          if argAdt.isBox then
            match ty? with
            | some t@(.Ptr (.Box ipi)) =>
              let allocInhab? : Option Bool := match argNomArgs[1]? with
                | none => some true
                | some aNk =>
                  if !isGlobalAllocNominalKey bundle aNk then none
                  else
                    (expectedNominalKeyPointee? T bundle aNk fuel').map (·.1.inhabited) <|>
                    nominalKeyInhabited? T bundle aNk fuel'
              allocInhab?.bind fun ai =>
                (scalarPointeeInfo? T t (inhabited := ipi.inhabited && ai)).map (·, true, true)
            | _ => none
          else if argAdt.isPhantomData then
            let aRU? : Option Bool := match argNomArgs[0]? with
              | none => some true
              | some a0 => (expectedNominalKeyPointeeWithTy? T bundle a0 none fuel').map (·.2.1)
            aRU?.map fun aRU =>
              ({ layout := .Sized Size.ZERO Align.ONE, inhabited := true,
                 unsafe_cells := .Sized [], freeze := true, unpin := aRU }, aRU, true)
          else if argAdt.isUnsafeCell || argAdt.isUnsafePinned then
            match argNomArgs[0]? with
            | none => none
            | some innerNk =>
              let innerTy? : Option Ty := match ty? with
                | some (.Tuple [(sz0, ft)] _ none) => if sz0 == Size.ZERO then some ft else none
                | some (.Tuple [] _ (some ft)) => some ft
                | _ => none
              match expectedNominalKeyPointeeWithTy? T bundle innerNk innerTy? fuel' with
              | none => none
              | some (iPi, iRU, iRUU) =>
                let lay :=
                  if iPi.layout.isSized then iPi.layout
                  else .Tuple { «end» := Size.ZERO, align := Align.ONE, packed_align := none } iPi.layout
                let rawU := if argAdt.isUnsafePinned then false else iRU
                let rawUU := if argAdt.isUnsafePinned then false else iRUU
                let pi : PointeeInfo := {
                  layout := lay
                  inhabited := iPi.inhabited
                  unsafe_cells := allCellsStrategyForLayout lay
                  freeze := false
                  unpin := rawU && rawUU
                }
                some (pi, rawU, rawUU)
          else if argAdt.isTuple then
            match ty? with
            | some (.Tuple tFields head none) =>
              if tFields.length != argNomArgs.length then none
              else
                match (tFields.zip argNomArgs).mapM (fun ((_, fTy), fNk) =>
                    expectedNominalKeyPointeeWithTy? T bundle fNk (some fTy) fuel') with
                | none => none
                | some infos =>
                  let (hSz, hAl) := head.headSizeAndAlign
                  let expCells? : Option (List (Offset × Size)) :=
                    (tFields.zip infos).foldlM (fun acc ((off, _), (fPi, _, _)) =>
                      match fPi.unsafe_cells with
                      | .Sized fcells => some (acc ++ shiftCells off fcells)
                      | _ => none) []
                  expCells?.map fun expCells =>
                    let expRU := infos.all (·.2.1)
                    let expRUU := infos.all (·.2.2)
                    ({ layout := .Sized hSz hAl
                       inhabited := infos.all (·.1.inhabited)
                       unsafe_cells := .Sized (normalizeCells expCells |>.map fun (o, s) => (⟨o⟩, ⟨s⟩))
                       freeze := infos.all (·.1.freeze)
                       unpin := expRU && expRUU }, expRU, expRUU)
            | some (.Tuple tFields head (some uTy)) =>
              if tFields.length + 1 != argNomArgs.length then none
              else
                match (tFields.zip (argNomArgs.take tFields.length)).mapM (fun ((_, fTy), fNk) =>
                        expectedNominalKeyPointeeWithTy? T bundle fNk (some fTy) fuel'),
                      argNomArgs.getLast?.bind (expectedNominalKeyPointeeWithTy? T bundle · (some uTy) fuel') with
                | some headInfos, some (uPi, uRU, uRUU) =>
                  if uPi.layout.isSized then none
                  else
                    let headCells? : Option (List (Offset × Size)) :=
                      (tFields.zip headInfos).foldlM (fun acc ((off, _), (fPi, _, _)) =>
                        match fPi.unsafe_cells with
                        | .Sized fcells => some (acc ++ shiftCells off fcells)
                        | _ => none) []
                    headCells?.map fun headCells =>
                      let allInfos := headInfos ++ [(uPi, uRU, uRUU)]
                      let expRU := allInfos.all (·.2.1)
                      let expRUU := allInfos.all (·.2.2)
                      ({ layout := .Tuple head uPi.layout
                         inhabited := allInfos.all (·.1.inhabited)
                         unsafe_cells := .Tuple (normalizeCells headCells |>.map fun (o, s) => (⟨o⟩, ⟨s⟩)) uPi.unsafe_cells
                         freeze := allInfos.all (·.1.freeze)
                         unpin := expRU && expRUU }, expRU, expRUU)
                | _, _ => none
            | _ => none
          else none
      | _, _ => none
termination_by structural fuel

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

private def resolvedTraitRefAssocFreeTid? (bundle : PolyBundle) (tr : ResolvedTraitRef)
    (fuel : Nat := 64) : Option Nat :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match tr with
    | .NoopDestruct | .UnknownDestruct =>
      (bundle.traits.find? (fun td => td.langItem == some "Destruct")).map (·.id)
    | .Builtin tid assocs _ =>
      if assocs.isEmpty && !isPointeeOrDiscriminantTrait bundle tid then some tid
      else none
    | .Impl implId _ _ implTrs =>
      match bundle.traitImpls.find? (·.id == implId) with
      | none => none
      | some timpl =>
        if traitImplIsAssocFree bundle timpl (fuel' + 1) then
          some timpl.traitId
        else if timpl.types.isEmpty && timpl.typeClauses.isEmpty && timpl.consts.isEmpty &&
            timpl.impliedTraitRefs.all (fun pId =>
              match bundle.traitRefs[pId]? with
              | some (.Clause 0 cid _) =>
                match implTrs[cid]? with
                | some subTr => (resolvedTraitRefAssocFreeTid? bundle subTr fuel').isSome
                | none => false
              | some (.ParentClause base _ supTid _ _) =>
                isAssocFreeBuiltinTrait bundle supTid &&
                match bundle.traitRefs[base]? with
                | some (.Clause 0 cid _) =>
                  match implTrs[cid]? with
                  | some subTr => (resolvedTraitRefAssocFreeTid? bundle subTr fuel').isSome
                  | none => false
                | _ => polyImpliedTraitRefAssocFree bundle base (fuel' + 1)
              | _ => polyImpliedTraitRefAssocFree bundle pId (fuel' + 1)) then
          some timpl.traitId
        else none
    | .Dyn .. | .UnsupportedDynAssocBound _ => none
termination_by structural fuel

private def builtinMatchesAssocFreeImpl (bundle : PolyBundle) (tid : Nat) (implId : Nat) : Bool :=
  match bundle.traitImpls.find? (·.id == implId) with
  | some timpl =>
    timpl.traitId == tid && (isAssocFreeBuiltinTrait bundle tid || traitImplIsAssocFree bundle timpl 64)
  | none => false

private def zipAllExact {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => f x y && zipAllExact f xs ys
  | _, _ => false

def traitRefAssocCompat (bundle : PolyBundle) (a b : ResolvedTraitRef)
    (fuel : Nat := 64) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if a == b || a.destructCompat b then true
    else
      match resolvedTraitRefAssocFreeTid? bundle a (fuel' + 1), resolvedTraitRefAssocFreeTid? bundle b (fuel' + 1) with
      | some tidA, some tidB => tidA == tidB
      | _, _ =>
        match a, b with
        | .Builtin tid1 [] _, .Impl implId _ _ _
        | .Impl implId _ _ _, .Builtin tid1 [] _ =>
          builtinMatchesAssocFreeImpl bundle tid1 implId
        | .Impl id1 ts1 cs1 trs1, .Impl id2 ts2 cs2 trs2 =>
          id1 == id2 && ts1 == ts2 && cs1 == cs2 &&
          zipAllExact (fun x y => traitRefAssocCompat bundle x y fuel') trs1 trs2
        | _, _ => false
termination_by structural fuel

def traitRefAssocCompatList (bundle : PolyBundle)
    (xs ys : List ResolvedTraitRef) (fuel : Nat := 64) : Bool :=
  zipAllExact (fun x y => traitRefAssocCompat bundle x y fuel) xs ys

private def entryPoFlagsMatch (a b : List Bool) : Bool :=
  if a.isEmpty then b.all (!·)
  else if b.isEmpty then a.all (!·)
  else a == b

private def entryNicheTreesMatch (a b : List ReprCNicheTree) : Bool :=
  if a.isEmpty then b.all (· == .none)
  else if b.isEmpty then a.all (· == .none)
  else a == b

private def entryDynAssocsEq :
    List (List (Nat × Nat × List Nat × Option DynAssocVal)) →
    List (List (Nat × Nat × List Nat × Option DynAssocVal)) → Bool
  | [], [] => true
  | x :: xs, y :: ys => DynAssocVal.beqList x y && entryDynAssocsEq xs ys
  | _, _ => false

private def entryDynAssocsMatch (a b : List (List (Nat × Nat × List Nat × Option DynAssocVal))) : Bool :=
  if a.isEmpty then b.all List.isEmpty
  else if b.isEmpty then a.all List.isEmpty
  else entryDynAssocsEq a b

private def entryDynAssocArgKeysEq :
    List (List (Option DynTraitArgKey)) → List (List (Option DynTraitArgKey)) → Bool
  | [], [] => true
  | x :: xs, y :: ys => (normDynAssocArgKeys x == normDynAssocArgKeys y) && entryDynAssocArgKeysEq xs ys
  | _, _ => false

private def entryDynAssocArgKeysMatch (a b : List (List (Option DynTraitArgKey))) : Bool :=
  if a.isEmpty then b.all (fun ys => ys.all Option.isNone)
  else if b.isEmpty then a.all (fun ys => ys.all Option.isNone)
  else entryDynAssocArgKeysEq a b

private def entryDynAssocValKeysEq :
    List (List NominalTyKey) → List (List NominalTyKey) → Bool
  | [], [] => true
  | x :: xs, y :: ys => (normDynAssocValKeys x == normDynAssocValKeys y) && entryDynAssocValKeysEq xs ys
  | _, _ => false

private def entryDynAssocValKeysMatch (a b : List (List NominalTyKey)) : Bool :=
  if a.isEmpty then b.all (fun ys => ys.all (· == .unknown))
  else if b.isEmpty then a.all (fun ys => ys.all (· == .unknown))
  else entryDynAssocValKeysEq a b

private def oracleEntriesSameArgs (entry other : OracleEntry) : Bool :=
  entry.declId == other.declId &&
  entry.typeArgs == other.typeArgs &&
  entry.constArgs == other.constArgs &&
  entry.typeArgPointees == other.typeArgPointees &&
  entry.typeArgNominalKeys == other.typeArgNominalKeys &&
  entryPoFlagsMatch entry.typeArgPointeeOnly other.typeArgPointeeOnly &&
  entryNicheTreesMatch entry.typeArgNicheTrees other.typeArgNicheTrees &&
  entryDynAssocsMatch entry.typeArgDynAssocs other.typeArgDynAssocs &&
  entryDynAssocArgKeysMatch entry.typeArgDynAssocArgKeys other.typeArgDynAssocArgKeys &&
  entryDynAssocValKeysMatch entry.typeArgDynAssocValKeys other.typeArgDynAssocValKeys &&
  normRawMarkers entry.typeArgRawMarkers == normRawMarkers other.typeArgRawMarkers

private def polyUnpinRuleMentionsVar (vid : Nat) : PolyUnpinRule → Bool
  | .IfTypeVars mvs svs _ => mvs.contains vid || svs.contains vid
  | _ => false

private def polyTyMentionsVarOutsideTraitType (bundle : PolyBundle) (vid : Nat)
    (requireMarkerProp : Bool) (id : PolyTyId) (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if h : id < bundle.polyTypes.size then
      match bundle.polyTypes[id] with
      | .TypeVar 0 v => v == vid
      | .Ref _ pt | .RawPtr pt | .PtrMetadata pt | .DynMetadata pt =>
        !requireMarkerProp && polyTyMentionsVarOutsideTraitType bundle vid false pt fuel'
      | .Box pt none =>
        !requireMarkerProp && polyTyMentionsVarOutsideTraitType bundle vid false pt fuel'
      | .Box pt (some allocId) =>
        (!requireMarkerProp && polyTyMentionsVarOutsideTraitType bundle vid false pt fuel') ||
        polyTyMentionsVarOutsideTraitType bundle vid requireMarkerProp allocId fuel'
      | .Array elem _ | .Slice elem | .Pattern elem _ =>
        polyTyMentionsVarOutsideTraitType bundle vid requireMarkerProp elem fuel'
      | .DynTrait _ assocs _ _ _ =>
        !requireMarkerProp && assocs.any fun (_, _, _, p?) =>
          (p?.map (polyTyMentionsVarOutsideTraitType bundle vid false · fuel')).getD false
      | .Adt subId tArgs _ _ =>
        match bundle.adts.find? (·.id == subId) with
        | some subAdt =>
          if subAdt.isBox && requireMarkerProp then
            match tArgs[1]? with
            | some a => polyTyMentionsVarOutsideTraitType bundle vid true a fuel'
            | none => false
          else
            tArgs.any (polyTyMentionsVarOutsideTraitType bundle vid requireMarkerProp · fuel')
        | none => tArgs.any (polyTyMentionsVarOutsideTraitType bundle vid requireMarkerProp · fuel')
      | _ => false
    else false
termination_by structural fuel

private def adtUsesTypeArgForOracle (bundle : PolyBundle) (adt : PolyAdtDecl)
    (idx : Nat) (isPointeeOnly : Bool) (hasAnyExactMarker : Bool := true) : Bool :=
  let ruleUses :=
    adt.isPhantomData || adt.isUnsafeCell || adt.isUnsafePinned || adt.isBox ||
    polyUnpinRuleMentionsVar idx adt.freezeRule ||
    polyUnpinRuleMentionsVar idx adt.unpinRule ||
    polyUnpinRuleMentionsVar idx adt.unsafeUnpinRule
  let fieldsUse := match adt.kind with
    | .Struct fs | .Union fs =>
      fs.any (polyTyMentionsVarOutsideTraitType bundle idx isPointeeOnly · 32)
    | .Enum vs =>
      vs.any fun (_, _, fs) =>
        fs.any (polyTyMentionsVarOutsideTraitType bundle idx isPointeeOnly · 32)
    | .Alias inner =>
      polyTyMentionsVarOutsideTraitType bundle idx isPointeeOnly inner 32
    | .Opaque => !isPointeeOnly || hasAnyExactMarker
  ruleUses || fieldsUse || adtUsesTypeVarByValue bundle adt idx

private def checkPointeeMatchesExpected? (entry : OracleEntry) (idx : Nat) (label : String)
    (curPi? : Option PointeeInfo) (curRawU? curRawUU? : Option Bool)
    (expPi : PointeeInfo) (expRU expRUU : Bool) : Except String Unit := do
  if let some pi := curPi? then
    if !pointeeInfoCompat pi expPi then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} {label} PointeeInfo {repr pi} != expected {repr expPi}"
    if let some cRU := curRawU? then
      if cRU != expRU then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} {label} rawUnpin ({cRU}) != expected ({expRU})"
    if let some cRUU := curRawUU? then
      if cRUU != expRUU then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} {label} rawUnsafeUnpin ({cRUU}) != expected ({expRUU})"

@[nospecialize] private def checkNominalKeyTypeArg? (T : Type) [Target T] (bundle : PolyBundle)
    (entry : OracleEntry) (idx : Nat) (requireOracleAdt : Bool) (nk : NominalTyKey)
    (curTy? : Option Ty) (curPi? : Option PointeeInfo)
    (curRawU? curRawUU? : Option Bool) (isPo : Bool) (needByValAdt : Bool := false)
    (fuel : Nat := 40) (allowFrontierOmit : Bool := true) :
    Except String Unit := do
  match fuel with
  | 0 => throw s!"checkNominalKeyTypeArg? fuel exhausted on oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx}"
  | fuel' + 1 =>
    let ptrSz := Target.ptrSize T
    let ptrAl := Target.ptrAlign T
    let thinPtrLay : LayoutStrategy := .Sized ptrSz ptrAl
    let widePtrLay : LayoutStrategy := .Sized (ptrSz.mulNat 2) ptrAl
    let isValidOmittedCutoffStub (ptNk : NominalTyKey) (ipi : PointeeInfo) : Bool :=
      if !entry.pointeeOnly then false
      else
        let isOmittedAdt : Bool := match ptNk with
          | .adt dId subNoms subConsts =>
            match bundle.adts.find? (·.id == dId) with
            | none => true
            | some a =>
              !a.isBox && !a.isUnsafeCell && !a.isUnsafePinned &&
              !a.isPhantomData && !a.isPhantomPinned && !a.isGlobalAlloc && !a.isTuple &&
              !(bundle.oracle.entries.any fun ae =>
                !ae.isCycleStub && !ae.isCycleScratch &&
                ae.declId == dId && ae.constArgs == subConsts &&
                (if subNoms.isEmpty then ae.typeArgNominalKeys.isEmpty else ae.typeArgNominalKeys == subNoms))
          | _ => false
        if !isOmittedAdt then false
        else
          let tri := nominalKeyStructuralMarkerTri bundle ptNk [] 40
          match nominalKeyMetaKind? bundle ptNk 40, nominalKeyInhabited? T bundle ptNk 40,
                tri.freeze, tri.unpin, tri.unsafeUnpin with
          | some smk, some expInh, some tf, some tu, some tuu =>
            ipi == cutoffStubPointeeInfo smk expInh tf (tu && tuu)
          | _, _, _, _, _ => false
    let checkBoxKey (ptNk : NominalTyKey) (allocNk? : Option NominalTyKey) : Except String Unit := do
      if let some aNk := allocNk? then
        if !isGlobalAllocNominalKey bundle aNk then
          throw s!"out-of-scope: custom-box-allocator: oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} Box allocator must be alloc::alloc::Global"
      let innerPi? ←
        if !isPo then
          match curTy? with
          | some (.Ptr (.Box ipi)) => pure (some ipi)
          | some t =>
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .box disagrees with ty {repr t}"
          | none => pure none
        else
          match curTy? with
          | some (.Ptr (.Box ipi)) =>
            let stubProg := traitsStubProgram bundle
            if !(ipi.checkWf T stubProg).isOk || !(ipi.layout.checkAligned).isOk then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} pointeeOnly .box inner PointeeInfo failed wf/align"
            if let some smk := nominalKeyMetaKind? bundle ptNk 40 then
              if ipi.layout.metaKind != smk then
                throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} pointeeOnly .box inner metaKind mismatch"
            if let some sinh := nominalKeyInhabited? T bundle ptNk 40 then
              if ipi.inhabited != sinh then
                throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} pointeeOnly .box inner inhabited mismatch"
            if isValidOmittedCutoffStub ptNk ipi then pure none else pure (some ipi)
          | some t =>
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} pointeeOnly .box disagrees with ty {repr t}"
          | none => pure none
      let ptRes? := expectedNominalKeyPointee? T bundle ptNk 40
      let ptMkKnown : Bool := innerPi?.isSome || ptRes?.isSome ||
        (nominalKeyMetaKind? bundle ptNk 40).isSome
      let ptInhab? : Option Bool := match innerPi? with
        | some ipi => some ipi.inhabited
        | none =>
          ptRes?.map (·.1.inhabited) <|>
          nominalKeyInhabited? T bundle ptNk 40
      let allocInhab? : Option Bool := match allocNk? with
        | none => some true
        | some aNk =>
          (expectedNominalKeyPointee? T bundle aNk 40).map (·.1.inhabited) <|>
          nominalKeyInhabited? T bundle aNk 40
      if let some pi := curPi? then
        if normalizeUnsafeCells pi.unsafe_cells != .sized [] || !pi.freeze || !pi.unpin ||
            !curRawU?.getD true || !curRawUU?.getD true then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} Box must have freeze=true, unpin=true, and empty unsafe_cells"
        let expLayOk : Bool := match innerPi? with
          | some ipi =>
            let staticOk := match nominalKeyMetaKind? bundle ptNk 40 with
              | some smk => ipi.layout.metaKind == smk
              | none => true
            staticOk && pi.layout == (if ipi.layout.metaKind == .None then thinPtrLay else widePtrLay)
          | none =>
            match ptRes? with
            | some (epi, _, _) =>
              pi.layout == (if epi.layout.metaKind == .None then thinPtrLay else widePtrLay)
            | none =>
              match nominalKeyMetaKind? bundle ptNk 40 with
              | some smk => pi.layout == (if smk == .None then thinPtrLay else widePtrLay)
              | none => pi.layout == thinPtrLay || pi.layout == widePtrLay
        if !expLayOk then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} Box layout {repr pi.layout} mismatch"
        if let (some ptInhab, some allocInhab) := (ptInhab?, allocInhab?) then
          if pi.inhabited != (ptInhab && allocInhab) then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} Box PointeeInfo.inhabited={pi.inhabited} != expected {ptInhab && allocInhab}"
      let ptNeedByVal : Bool := innerPi?.isSome || ((curPi?.isSome || needByValAdt) && (!ptMkKnown || ptInhab?.isNone))
      checkNominalKeyTypeArg? T bundle entry idx false ptNk none innerPi? none none true ptNeedByVal fuel'
      if let some aNk := allocNk? then
        checkNominalKeyTypeArg? T bundle entry idx requireOracleAdt aNk none none none none isPo needByValAdt fuel' allowFrontierOmit
    match nk with
    | .int it =>
      if !Target.validSize T it.size then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} invalid int size {repr it}"
      let some expPi := scalarPointeeInfo? T (.Int it)
        | throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} cannot compute layout for {repr it}"
      checkPointeeMatchesExpected? entry idx s!".int {repr it}" curPi? curRawU? curRawUU? expPi true true
      if let some t := curTy? then
        if t != .Int it then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .int {repr it} disagrees with ty {repr t}"
    | .bool =>
      let some expPi := scalarPointeeInfo? T .Bool
        | throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} cannot compute layout for Bool"
      checkPointeeMatchesExpected? entry idx ".bool" curPi? curRawU? curRawUU? expPi true true
      if let some t := curTy? then
        if t != .Bool then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .bool disagrees with ty {repr t}"
    | .char =>
      let some expPi := scalarPointeeInfo? T IntType.charType
        | throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} cannot compute layout for char"
      checkPointeeMatchesExpected? entry idx ".char" curPi? curRawU? curRawUU? expPi true true
      if let some t := curTy? then
        if t != IntType.charType then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .char disagrees with ty {repr t}"
    | .rawByte =>
      let some expPi := scalarPointeeInfo? T rawByteTy
        | throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} cannot compute layout for RawByte"
      checkPointeeMatchesExpected? entry idx ".rawByte" curPi? curRawU? curRawUU? expPi true true
      if let some t := curTy? then
        if t != rawByteTy then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .rawByte disagrees with ty {repr t}"
    | .never =>
      let some expPi := scalarPointeeInfo? T neverTy (inhabited := false)
        | throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} cannot compute layout for Never"
      checkPointeeMatchesExpected? entry idx ".never" curPi? curRawU? curRawUU? expPi true true
      if let some t := curTy? then
        if t != neverTy then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .never disagrees with ty {repr t}"
    | .ref mutbl ptNk =>
      let (innerPi?, isVTablePtr) ←
        if !isPo then
          match curTy? with
          | some (.Ptr (.Ref m' ipi)) =>
            if m' != mutbl then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .ref mutability mismatch"
            pure (some ipi, false)
          | some (.Ptr (.VTablePtr vtName)) =>
            if !isVTableRefPointeeFor bundle mutbl ptNk vtName then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .ref disallowed as VTablePtr"
            pure (none, true)
          | some t =>
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .ref disagrees with ty {repr t}"
          | none => pure (none, false)
        else
          match curTy? with
          | some (.Ptr (.Ref m' ipi)) =>
            if m' != mutbl then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} pointeeOnly .ref mutability mismatch"
            let stubProg := traitsStubProgram bundle
            if !(ipi.checkWf T stubProg).isOk || !(ipi.layout.checkAligned).isOk then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} pointeeOnly .ref inner PointeeInfo failed wf/align"
            if let some smk := nominalKeyMetaKind? bundle ptNk 40 then
              if ipi.layout.metaKind != smk then
                throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} pointeeOnly .ref inner metaKind mismatch"
            if let some sinh := nominalKeyInhabited? T bundle ptNk 40 then
              if ipi.inhabited != sinh then
                throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} pointeeOnly .ref inner inhabited mismatch"
            if isValidOmittedCutoffStub ptNk ipi then pure (none, false) else pure (some ipi, false)
          | some (.Ptr (.VTablePtr vtName)) =>
            if !isVTableRefPointeeFor bundle mutbl ptNk vtName then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} pointeeOnly .ref disallowed as VTablePtr"
            pure (none, true)
          | some t =>
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} pointeeOnly .ref disagrees with ty {repr t}"
          | none => pure (none, false)
      let ptRes? := expectedNominalKeyPointee? T bundle ptNk 40
      let ptMkKnown : Bool := innerPi?.isSome || isVTablePtr || ptRes?.isSome ||
        (nominalKeyMetaKind? bundle ptNk 40).isSome
      let expInhab? : Option Bool := match innerPi? with
        | some ipi => some ipi.inhabited
        | none =>
          if isVTablePtr then some true
          else
            ptRes?.map (·.1.inhabited) <|>
            nominalKeyInhabited? T bundle ptNk 40
      if let some pi := curPi? then
        if normalizeUnsafeCells pi.unsafe_cells != .sized [] || !pi.freeze || !pi.unpin ||
            !curRawU?.getD true || !curRawUU?.getD true then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .ref must have freeze=true, unpin=true, and empty unsafe_cells"
        let expLayOk : Bool := match innerPi? with
          | some ipi =>
            let staticOk := match nominalKeyMetaKind? bundle ptNk 40 with
              | some smk => ipi.layout.metaKind == smk
              | none => true
            staticOk && pi.layout == (if ipi.layout.metaKind == .None then thinPtrLay else widePtrLay)
          | none =>
            if isVTablePtr then pi.layout == thinPtrLay
            else match ptRes? with
            | some (epi, _, _) =>
              pi.layout == (if epi.layout.metaKind == .None then thinPtrLay else widePtrLay)
            | none =>
              match nominalKeyMetaKind? bundle ptNk 40 with
              | some smk => pi.layout == (if smk == .None then thinPtrLay else widePtrLay)
              | none => pi.layout == thinPtrLay || pi.layout == widePtrLay
        if !expLayOk then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .ref layout {repr pi.layout} mismatch"
        if let some expInhab := expInhab? then
          if pi.inhabited != expInhab then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .ref PointeeInfo.inhabited={pi.inhabited} != expected {expInhab}"
      let isValidCutoffStub : Bool :=
        match innerPi? with
        | some ipi => isValidOmittedCutoffStub ptNk ipi
        | none => false
      let ptNeedByVal : Bool :=
        if isValidCutoffStub then false
        else innerPi?.isSome || ((curPi?.isSome || needByValAdt) && (!ptMkKnown || expInhab?.isNone))
      checkNominalKeyTypeArg? T bundle entry idx false ptNk none (if isValidCutoffStub then none else innerPi?) none none true ptNeedByVal fuel'
    | .box ptNk allocNk? =>
      checkBoxKey ptNk allocNk?
    | .nonNull ptNk =>
      let curMk? ←
        match curTy? with
        | some (.PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull) => pure (some mk)
        | some t =>
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .nonNull disagrees with ty {repr t}"
        | none => pure none
      let ptRes? := expectedNominalKeyPointee? T bundle ptNk 40
      let statMk? := nominalKeyMetaKind? bundle ptNk 40
      if let (some mk, some (epi, _, _)) := (curMk?, ptRes?) then
        if mk != epi.layout.metaKind then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .nonNull metaKind {repr mk} != expected {repr epi.layout.metaKind}"
      if let (some mk, some smk) := (curMk?, statMk?) then
        if mk != smk then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .nonNull metaKind {repr mk} != static {repr smk}"
      if let some pi := curPi? then
        if !pi.inhabited || normalizeUnsafeCells pi.unsafe_cells != .sized [] || !pi.freeze || !pi.unpin ||
            !curRawU?.getD true || !curRawUU?.getD true then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .nonNull must have inhabited=true, freeze=true, unpin=true, and empty unsafe_cells"
        if let some mk := curMk? then
          let expLay := if mk == .None then thinPtrLay else widePtrLay
          if pi.layout != expLay then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .nonNull layout {repr pi.layout} != {repr expLay}"
        let layOk : Bool := match ptRes?, statMk? with
          | some (epi, _, _), _ =>
            pi.layout == (if epi.layout.metaKind == .None then thinPtrLay else widePtrLay)
          | none, some smk =>
            pi.layout == (if smk == .None then thinPtrLay else widePtrLay)
          | none, none =>
            pi.layout == thinPtrLay || pi.layout == widePtrLay
        if !layOk then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .nonNull layout {repr pi.layout} mismatch"
      let ptNeedByVal : Bool := (curPi?.isSome || needByValAdt) && ptRes?.isNone && statMk?.isNone
      checkNominalKeyTypeArg? T bundle entry idx false ptNk none none none none true ptNeedByVal fuel'
    | .dynMetadata ptNk =>
      let expTy : Ty := .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
      let some expPi := scalarPointeeInfo? T expTy
        | throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} cannot compute layout for DynMetadata"
      checkPointeeMatchesExpected? entry idx ".dynMetadata" curPi? curRawU? curRawUU? expPi true true
      if let some t := curTy? then
        if t != expTy then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .dynMetadata disagrees with ty {repr t}"
      checkNominalKeyTypeArg? T bundle entry idx false ptNk none none none none true false fuel'
    | .ptrMetadata ptNk =>
      let mkOpt? : Option PointerMetaKind :=
        ((expectedNominalKeyPointee? T bundle ptNk 40).map (·.1.layout.metaKind)) <|>
        nominalKeyMetaKind? bundle ptNk 40
      if let some nmk := mkOpt? then
        let expTy : Ty := match nmk with
          | .None => unitTy
          | .ElementCount => .Int ⟨.Unsigned, ptrSz⟩
          | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
        let some expPi := scalarPointeeInfo? T expTy
          | throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} cannot compute layout for PtrMetadata"
        checkPointeeMatchesExpected? entry idx ".ptrMetadata" curPi? curRawU? curRawUU? expPi true true
        if let some t := curTy? then
          if t != expTy then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .ptrMetadata disagrees with ty {repr t}"
      else if let some pi := curPi? then
        if !pi.inhabited || normalizeUnsafeCells pi.unsafe_cells != .sized [] || !pi.freeze || !pi.unpin ||
            !curRawU?.getD true || !curRawUU?.getD true then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .ptrMetadata must have inhabited=true, freeze=true, unpin=true, and empty unsafe_cells"
        if pi.layout != .Sized Size.ZERO Align.ONE && pi.layout != thinPtrLay then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .ptrMetadata layout {repr pi.layout} invalid"
      checkNominalKeyTypeArg? T bundle entry idx false ptNk none none none none true ((curPi?.isSome || needByValAdt) && mkOpt?.isNone) fuel'
    | .pattern baseNk patOpt =>
      match patOpt with
      | none =>
        checkNominalKeyTypeArg? T bundle entry idx requireOracleAdt baseNk curTy? curPi? curRawU? curRawUU? isPo needByValAdt fuel' allowFrontierOmit
      | some pat =>
        let nextTy? ←
          match curTy? with
          | some (.PatternedPrim bt pat') =>
            if pat' != pat then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .pattern mismatch"
            pure (some bt)
          | some t =>
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .pattern disagrees with ty {repr t}"
          | none => pure none
        match pat with
        | .PatternedPtrNonNull =>
          if !isValidPatternPtrNonNullBase bundle baseNk then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .pattern(.PatternedPtrNonNull) invalid base {repr baseNk}"
          let ptrMk? : Option PointerMetaKind ←
            match nextTy? with
            | some (.Ptr pt) => pure (some pt.metaKind)
            | some t =>
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .pattern(.PatternedPtrNonNull) expects Ptr base, got {repr t}"
            | none => pure none
          let staticInnerMk? := patternPtrNonNullBaseMetaKind? bundle baseNk 40
          if let (some smk, some pmk) := (staticInnerMk?, ptrMk?) then
            if pmk != smk then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .pattern(.PatternedPtrNonNull) metaKind {repr pmk} != static {repr smk}"
          if let (some pi, some mk) := (curPi?, ptrMk?) then
            let expLay := if mk == .None then thinPtrLay else widePtrLay
            if pi.layout != expLay then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .pattern(.PatternedPtrNonNull) layout {repr pi.layout} != {repr expLay}"
          if let (some pi, some smk) := (curPi?, staticInnerMk?) then
            let expLay := if smk == .None then thinPtrLay else widePtrLay
            if pi.layout != expLay then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .pattern(.PatternedPtrNonNull) layout {repr pi.layout} != static {repr expLay}"
          if let some (expPi, expRU, expRUU) := expectedNominalKeyPointee? T bundle (.pattern baseNk (some .PatternedPtrNonNull)) 40 then
            checkPointeeMatchesExpected? entry idx ".pattern(.PatternedPtrNonNull)" curPi? curRawU? curRawUU? expPi expRU expRUU
          else if let some pi := curPi? then
            if !pi.inhabited || normalizeUnsafeCells pi.unsafe_cells != .sized [] || !pi.freeze || !pi.unpin ||
                !curRawU?.getD true || !curRawUU?.getD true then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .pattern(.PatternedPtrNonNull) must have inhabited=true, freeze=true, unpin=true, and empty unsafe_cells"
            if pi.layout != thinPtrLay && pi.layout != widePtrLay then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .pattern(.PatternedPtrNonNull) layout {repr pi.layout} invalid"
          let baseNeedByVal : Bool := (curPi?.isSome || needByValAdt) && ptrMk?.isNone && staticInnerMk?.isNone
          checkNominalKeyTypeArg? T bundle entry idx false baseNk nextTy? none none none isPo baseNeedByVal fuel'
        | .PatternedInt niches =>
          let some it := unwrapNominalPatternInt? baseNk
            | throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .pattern(.PatternedInt) requires integer base"
          if !Target.validSize T it.size then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} invalid patterned int size"
          let some basePi := scalarPointeeInfo? T (.Int it)
            | throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} cannot compute layout for patterned int"
          let expPi := { basePi with inhabited := patternedPrimStepInhabited (.Int it) (.PatternedInt niches) }
          checkPointeeMatchesExpected? entry idx ".pattern(.PatternedInt)" curPi? curRawU? curRawUU? expPi true true
          checkNominalKeyTypeArg? T bundle entry idx requireOracleAdt baseNk nextTy? none none none isPo needByValAdt fuel' allowFrontierOmit
    | .array elemNk len =>
      if len < 0 then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} has negative array length {len}"
      let elemTy? ←
        match curTy? with
        | some (.Array ety elen) =>
          if elen != len then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .array length {len} != {elen}"
          pure (some ety)
        | some t =>
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .array disagrees with ty {repr t}"
        | none => pure none
      if let some pi := curPi? then
        if len == 0 then
          let szOk : Bool := match pi.layout with
            | .Sized sz _ => sz == Size.ZERO
            | _ => false
          if !szOk || !pi.inhabited || normalizeUnsafeCells pi.unsafe_cells != .sized [] then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} zero-length array must have size=0, inhabited=true, and empty unsafe_cells"
        else
          if !pi.layout.isSized || !(match pi.unsafe_cells with | .Sized _ => true | _ => false) then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} array must have Sized layout and unsafe_cells"
        match expectedNominalKeyPointeeWithTy? T bundle (.array elemNk len) (elemTy?.map (Ty.Array · len)) 40 with
        | some (expPi, expRU, expRUU) =>
          checkPointeeMatchesExpected? entry idx s!".array {len}" curPi? curRawU? curRawUU? expPi expRU expRUU
        | none =>
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .array {len} missing expected PointeeInfo"
      checkNominalKeyTypeArg? T bundle entry idx requireOracleAdt elemNk elemTy? none none none (isPo || len == 0) needByValAdt fuel' allowFrontierOmit
    | .slice elemNk =>
      let elemTy? ←
        match curTy? with
        | some (.Slice ety) => pure (some ety)
        | some t =>
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .slice disagrees with ty {repr t}"
        | none => pure none
      if let some pi := curPi? then
        let shapeOk : Bool := match pi.layout, pi.unsafe_cells with
          | .Slice _ _, .Slice _ => true
          | _, _ => false
        if !shapeOk || !pi.inhabited then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} slice must have Slice layout/cells and inhabited=true"
        match expectedNominalKeyPointeeWithTy? T bundle (.slice elemNk) (elemTy?.map Ty.Slice) 40 with
        | some (expPi, expRU, expRUU) =>
          checkPointeeMatchesExpected? entry idx ".slice" curPi? curRawU? curRawUU? expPi expRU expRUU
        | none =>
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .slice missing expected PointeeInfo"
      checkNominalKeyTypeArg? T bundle entry idx requireOracleAdt elemNk elemTy? none none none isPo needByValAdt fuel' allowFrontierOmit
    | .adt argDeclId argNomArgs argConsts =>
      let some argAdt := bundle.adts.find? (·.id == argDeclId)
        | throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} references missing PolyAdtDecl #{argDeclId}"
      let lenOk := argNomArgs.length == argAdt.numTypeVars ||
        (argAdt.isBox && (argNomArgs.length == 1 || argNomArgs.length == 2))
      if !lenOk then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .adt #{argDeclId} arg count {argNomArgs.length} != numTypeVars {argAdt.numTypeVars}"
      if argAdt.isBox then
        let some ptNk := argNomArgs[0]?
          | throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} Box missing pointee arg"
        checkBoxKey ptNk argNomArgs[1]?
      else if argAdt.kind matches .Alias _ then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} nominalKey references unexpanded type alias `{argAdt.name}` (#{argDeclId})"
      else if argAdt.isPhantomData then
        let expRU? : Option Bool := match argNomArgs[0]? with
          | none => some true
          | some a0 =>
            (expectedNominalKeyPointee? T bundle a0 40).map (·.2.1) <|>
            (nominalKeyStructuralMarkerTri bundle a0 [] 40).unpin
        if let some pi := curPi? then
          if pi.layout != .Sized Size.ZERO Align.ONE || !pi.inhabited ||
              normalizeUnsafeCells pi.unsafe_cells != .sized [] || !pi.freeze ||
              !curRawUU?.getD true then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} PhantomData PointeeInfo mismatch"
          if let some expRU := expRU? then
            if (curRawU?.map (· != expRU)).getD false || pi.unpin != expRU then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} PhantomData rawUnpin mismatch"
        let subNeedByVal := (curPi?.isSome || needByValAdt) && expRU?.isNone
        for (subNk, subIdx) in argNomArgs.zipIdx do
          let subReq := requireOracleAdt && adtUsesTypeArgForOracle bundle argAdt subIdx true
          checkNominalKeyTypeArg? T bundle entry idx subReq subNk none none none none true subNeedByVal fuel'
      else if argAdt.isPhantomPinned then
        let expPi : PointeeInfo :=
          { layout := .Sized Size.ZERO Align.ONE, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := false }
        checkPointeeMatchesExpected? entry idx s!".adt {argAdt.name}" curPi? curRawU? curRawUU? expPi false false
      else
        let argMatches : List OracleEntry := bundle.oracle.entries.filter fun ae =>
          !ae.isCycleStub && !ae.isCycleScratch &&
          ae.declId == argDeclId &&
          ae.constArgs == argConsts &&
          (if argNomArgs.isEmpty then ae.typeArgNominalKeys.isEmpty else ae.typeArgNominalKeys == argNomArgs)
        if argMatches.isEmpty then
          if argAdt.isGlobalAlloc || (argAdt.isTuple && argNomArgs.isEmpty) then
            let expPi : PointeeInfo :=
              { layout := .Sized Size.ZERO Align.ONE, inhabited := true, unsafe_cells := .Sized [], freeze := true, unpin := true }
            checkPointeeMatchesExpected? entry idx s!".adt {argAdt.name}" curPi? curRawU? curRawUU? expPi true true
            if argAdt.isTuple then
              if let some t := curTy? then
                if t != unitTy then
                  throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} unit tuple disagrees with ty {repr t}"
          else if argAdt.isUnsafeCell || argAdt.isUnsafePinned then
            let some innerNk := argNomArgs[0]?
              | throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} UnsafeCell/UnsafePinned missing type arg 0"
            let innerTy? : Option Ty ←
              match curTy? with
              | some t@(.Tuple [(sz0, ft)] head none) =>
                if sz0 != Size.ZERO then
                  throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} UnsafeCell/UnsafePinned tuple field offset {repr sz0} != 0"
                checkTupleTransparent T { transparent := true } [(sz0, ft)] head none
                if let (some pi, some lay) := (curPi?, t.layout? T) then
                  if pi.layout != lay then
                    throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} UnsafeCell/UnsafePinned layout {repr pi.layout} != {repr lay}"
                pure (some ft)
              | some t@(.Tuple [] head (some ft)) =>
                checkTupleTransparent T { transparent := true } [] head (some ft)
                if let (some pi, some lay) := (curPi?, t.layout? T) then
                  if pi.layout != lay then
                    throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} UnsafeCell/UnsafePinned layout {repr pi.layout} != {repr lay}"
                pure (some ft)
              | some t =>
                throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} UnsafeCell/UnsafePinned disagrees with non-tuple ty {repr t}"
              | none => pure none
            if let some pi := curPi? then
              if pi.freeze then
                throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} UnsafeCell/UnsafePinned must have freeze=false"
              if argAdt.isUnsafePinned && (pi.unpin || curRawU?.getD false || curRawUU?.getD false) then
                throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} UnsafePinned must have unpin=false"
              if normalizeUnsafeCells pi.unsafe_cells != allNormCellsForLayout pi.layout then
                throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} UnsafeCell/UnsafePinned must cover entire layout"
              match expectedNominalKeyPointeeWithTy? T bundle innerNk innerTy? 40 with
              | some (iPi, iRU, iRUU) =>
                let expLay :=
                  if iPi.layout.isSized then iPi.layout
                  else .Tuple { «end» := Size.ZERO, align := Align.ONE, packed_align := none } iPi.layout
                let expRU := if argAdt.isUnsafePinned then false else iRU
                let expRUU := if argAdt.isUnsafePinned then false else iRUU
                let expPi : PointeeInfo := {
                  layout := expLay
                  inhabited := iPi.inhabited
                  unsafe_cells := allCellsStrategyForLayout expLay
                  freeze := false
                  unpin := expRU && expRUU
                }
                checkPointeeMatchesExpected? entry idx s!".adt {argAdt.name}" curPi? curRawU? curRawUU? expPi expRU expRUU
              | none =>
                throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} {argAdt.name} missing expected inner PointeeInfo"
            checkNominalKeyTypeArg? T bundle entry idx requireOracleAdt innerNk innerTy? none none none isPo needByValAdt fuel' allowFrontierOmit
          else if argAdt.isTuple then
            match curTy? with
            | some (.Tuple tFields head uField?) =>
              let expectedCount := tFields.length + (if uField?.isSome then 1 else 0)
              if expectedCount != argNomArgs.length then
                throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} tuple field count {expectedCount} != {argNomArgs.length}"
              checkTupleRepr T argAdt.repr tFields head uField? false
              let fieldTys := tFields.map Prod.snd ++ (match uField? with | some u => [u] | none => [])
              match expectedNominalKeyPointeeWithTy? T bundle nk curTy? 40 with
              | some (expPi, expRU, expRUU) =>
                checkPointeeMatchesExpected? entry idx s!".adt {argAdt.name}" curPi? curRawU? curRawUU? expPi expRU expRUU
              | none =>
                throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} tuple missing expected PointeeInfo"
              for ((fTy, fNk), subIdx) in (fieldTys.zip argNomArgs).zipIdx do
                let fInfo? := expectedNominalKeyPointeeWithTy? T bundle fNk (some fTy) 40
                let subReq := requireOracleAdt && adtUsesTypeArgForOracle bundle argAdt subIdx isPo
                checkNominalKeyTypeArg? T bundle entry idx subReq fNk (some fTy) (fInfo?.map (·.1)) (fInfo?.map (·.2.1)) (fInfo?.map (·.2.2)) isPo needByValAdt fuel' allowFrontierOmit
            | some other =>
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} tuple disagrees with non-tuple ty {repr other}"
            | none =>
              if curPi?.isSome then
                match expectedNominalKeyPointee? T bundle nk 40 with
                | some (expPi, expRU, expRUU) =>
                  checkPointeeMatchesExpected? entry idx s!".adt {argAdt.name}" curPi? curRawU? curRawUU? expPi expRU expRUU
                | none =>
                  throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} tuple without ty missing expected PointeeInfo"
              for (subNk, subIdx) in argNomArgs.zipIdx do
                let subReq := requireOracleAdt && adtUsesTypeArgForOracle bundle argAdt subIdx isPo
                checkNominalKeyTypeArg? T bundle entry idx subReq subNk none none none none isPo needByValAdt fuel' allowFrontierOmit
          else if requireOracleAdt || curPi?.isSome || needByValAdt then
            throw s!"LayoutOracle missing entry for Adt {argAdt.name} (#{argDeclId})"
          else
            let parentNeedsByVal := requireOracleAdt || curPi?.isSome || needByValAdt
            for (subNk, subIdx) in argNomArgs.zipIdx do
              let subByVal := adtUsesTypeVarByValue bundle argAdt subIdx (includeZeroArray := true)
              let subPo := isPo || !subByVal
              checkNominalKeyTypeArg? T bundle entry idx false subNk none none none none subPo (parentNeedsByVal && subByVal) fuel' allowFrontierOmit
        else
          let matchingEntries : List OracleEntry := match curPi? with
            | some pi =>
              argMatches.filter fun ae =>
                (if isPo then true else !ae.pointeeOnly) &&
                (curTy?.map (ae.monoTy == ·) |>.getD true) &&
                (!ae.pointeeOnly || isPo) &&
                (match ae.pointeeInfo with | some api => pointeeInfoCompat pi api | none => false) &&
                (match curRawU? with | some cRU => ae.rawUnpin?.getD pi.unpin == cRU | none => true) &&
                (match curRawUU? with | some cRUU => ae.rawUnsafeUnpin?.getD pi.unpin == cRUU | none => true)
            | none =>
              argMatches.filter fun ae =>
                match curTy? with
                | some cTy => (if !isPo then !ae.pointeeOnly else true) && ae.monoTy == cTy
                | none => true
          if matchingEntries.isEmpty then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} disagrees with oracle entry for `{argAdt.name}` (#{argDeclId})"
          for (subNk, subIdx) in argNomArgs.zipIdx do
            if matchingEntries.any (fun ae => adtUsesTypeArgForOracle bundle argAdt subIdx ae.pointeeOnly (ae.isFreezeExact || ae.isUnpinExact || ae.isUnsafeUnpinExact)) then
              let subReq := requireOracleAdt
              checkNominalKeyTypeArg? T bundle entry idx subReq subNk none none none none true false fuel'
            else
              let subPo := isPo || !adtUsesTypeVarByValue bundle argAdt subIdx
              checkNominalKeyTypeArg? T bundle entry idx false subNk none none none none subPo false fuel'
    | .unknown =>
      if let some t := curTy? then
        let u8IntTy : IntType := { signed := .Unsigned, size := Size.fromBytesConst 1 }
        match t with
        | .Ptr (.Raw mk) | .PatternedPrim (.Ptr (.Raw mk)) .PatternedPtrNonNull =>
          let expLay := if mk == .None then thinPtrLay else widePtrLay
          if let some pi := curPi? then
            if pi.layout != expLay || !pi.inhabited || pi.unsafe_cells != .Sized [] ||
                !pi.freeze || !pi.unpin || !curRawU?.getD true || !curRawUU?.getD true then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .unknown pointer PointeeInfo mismatch"
        | .Ptr .FnPtr | .Ptr (.VTablePtr _) =>
          if let some pi := curPi? then
            if pi.layout != thinPtrLay || !pi.inhabited || pi.unsafe_cells != .Sized [] ||
                !pi.freeze || !pi.unpin || !curRawU?.getD true || !curRawUU?.getD true then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .unknown fn/vtable pointer PointeeInfo mismatch"
        | .Tuple [] head none =>
          if head.«end» != Size.ZERO then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .unknown non-zero tuple {repr t}"
          if let some pi := curPi? then
            if pi.layout != .Sized Size.ZERO head.align || !pi.inhabited || pi.unsafe_cells != .Sized [] ||
                !pi.freeze || !pi.unpin || !curRawU?.getD true || !curRawUU?.getD true then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .unknown ZST tuple PointeeInfo mismatch"
        | .Tuple [(off0, .Array elemTy arrLen)] head none =>
          let fSz := head.«end».bytes.toNat
          let alBytes := head.align.bytes.toNat
          let alignOk : Bool :=
            alBytes == fSz || (fSz == 8 && ptrSz.bytes == 4 && alBytes == 4) ||
            (fSz == 16 && (alBytes == 8 || alBytes == 4))
          if !isPo || off0 != Size.ZERO || elemTy != .Int u8IntTy || arrLen != Int.ofNat fSz ||
              head.packed_align.isSome || !(fSz == 2 || fSz == 4 || fSz == 8 || fSz == 16) || !alignOk then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .unknown disallowed for ty {repr t}"
          if let some pi := curPi? then
            if pi.layout != .Sized head.«end» head.align || !pi.inhabited || pi.unsafe_cells != .Sized [] ||
                !pi.freeze || !pi.unpin || !curRawU?.getD true || !curRawUU?.getD true then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .unknown float witness PointeeInfo mismatch"
        | .TraitObject tn =>
          if let some pi := curPi? then
            if pi.layout != .TraitObject tn || !pi.inhabited || pi.unsafe_cells != .TraitObject then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .unknown TraitObject PointeeInfo mismatch"
        | _ =>
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .unknown disallowed for ty {repr t}"
      else if let some pi := curPi? then
        if !pi.inhabited then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .unknown pointeeOnly must have inhabited=true"
        let shapeOk : Bool :=
          (pi.layout matches .TraitObject _ && pi.unsafe_cells == .TraitObject) ||
          ((pi.layout == thinPtrLay || pi.layout == widePtrLay || pi.layout == .Sized Size.ZERO Align.ONE) &&
            pi.unsafe_cells == .Sized [] && pi.freeze && pi.unpin &&
            curRawU?.getD true && curRawUU?.getD true)
        if !shapeOk then
          throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} .unknown pointeeOnly invalid PointeeInfo {repr pi}"
termination_by structural fuel

@[nospecialize] private def checkResolvedTyInTraitArg? (T : Type) [Target T] (bundle : PolyBundle)
    (entry : OracleEntry) (clauseIdx : Nat) (rt : ResolvedTy) : Except String Unit := do
  let statMk? := nominalKeyMetaKind? bundle rt.nominalKey 40
  if let some smk := statMk? then
    if rt.pointee.layout.metaKind != smk then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) trait clause #{clauseIdx} arg pointee metaKind mismatch"
  let statInh? := nominalKeyInhabited? T bundle rt.nominalKey 40
  if let some expInh := statInh? then
    if rt.pointee.inhabited != expInh then
      throw s!"oracle entry `{entry.name}` (#{entry.declId}) trait clause #{clauseIdx} arg pointee inhabited mismatch"
  if entry.pointeeOnly && rt.isPointeeOnly then
    let tri := nominalKeyStructuralMarkerTri bundle rt.nominalKey [] 40
    match statMk?, statInh?, tri.freeze, tri.unpin, tri.unsafeUnpin with
    | some smk, some expInh, some tf, some tu, some tuu =>
      let stubPi := cutoffStubPointeeInfo smk expInh tf (tu && tuu)
      if rt.pointee == stubPi && rt.isRawUnpin == tu && rt.isRawUnsafeUnpin == tuu &&
          rt.ty == opaqueWitnessTy stubPi then
        return ()
    | _, _, _, _, _ => pure ()
  if rt.nominalKey != .unknown then
    checkNominalKeyTypeArg? T bundle entry clauseIdx false rt.nominalKey
      (some rt.ty) (some rt.pointee) (some rt.isRawUnpin) (some rt.isRawUnsafeUnpin)
      rt.isPointeeOnly false

@[nospecialize] private def checkResolvedTraitArgTree? (T : Type) [Target T] (bundle : PolyBundle)
    (entry : OracleEntry) (clauseIdx : Nat) (rtr : ResolvedTraitRef) (fuel : Nat := 24) :
    Except String Unit := do
  match fuel with
  | 0 => throw s!"oracle entry `{entry.name}` (#{entry.declId}) trait clause #{clauseIdx} validation fuel exhausted"
  | fuel' + 1 =>
    match rtr with
    | .NoopDestruct | .UnknownDestruct | .UnsupportedDynAssocBound _ => pure ()
    | .Builtin _ assocs _ =>
      for (_, rt) in assocs do
        checkResolvedTyInTraitArg? T bundle entry clauseIdx rt
    | .Impl _ implTys _ implTrs =>
      for rt in implTys do
        checkResolvedTyInTraitArg? T bundle entry clauseIdx rt
      for subTr in implTrs do
        checkResolvedTraitArgTree? T bundle entry clauseIdx subTr fuel'
    | .Dyn _ dTys _ dAssocs _ _ _ _ _ =>
      for rt in dTys do
        checkResolvedTyInTraitArg? T bundle entry clauseIdx rt
      for (_, _, _, rt?) in dAssocs do
        if let some rt := rt? then
          checkResolvedTyInTraitArg? T bundle entry clauseIdx rt
termination_by structural fuel

@[nospecialize] private def checkTraitClauseSpecs? (T : Type) [Target T] (bundle : PolyBundle)
    (adt : PolyAdtDecl) (entry : OracleEntry) (env : MonoEnv) : Except String Unit := do
  if adt.traitClauseSpecs.isEmpty then return ()
  let ptrSz := Target.ptrSize T
  for ((rtr, (expTid, expTys, _)), i) in (env.traitArgs.zip adt.traitClauseSpecs).zipIdx do
    match rtr with
    | .NoopDestruct | .UnknownDestruct => pure ()
    | .UnsupportedDynAssocBound tid =>
      if tid != expTid then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} UnsupportedDynAssocBound trait #{tid} != expected #{expTid}"
    | .Impl implId iTyArgs iCArgs iTrs =>
      let some timpl := bundle.traitImpls.find? (·.id == implId)
        | throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} unknown TraitImpl #{implId}"
      if timpl.traitId != expTid then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} TraitImpl #{implId} is for trait #{timpl.traitId} != expected #{expTid}"
      if timpl.implTypeArgs.length != expTys.length then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} TraitImpl #{implId} implTypeArgs length {timpl.implTypeArgs.length} != expected {expTys.length}"
      let implEnv : MonoEnv := { tyArgs := iTyArgs, constArgs := iCArgs, traitArgs := iTrs }
      for ((implP, expP), argIdx) in (timpl.implTypeArgs.zip expTys).zipIdx do
        match resolvePoly? T bundle implEnv implP true, resolvePoly? T bundle env expP true with
        | .ok rImpl, .ok rExp =>
          if !rImpl.isPointeeOnly && !rExp.isPointeeOnly then
            if rImpl.ty != rExp.ty then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} TraitImpl #{implId} arg #{argIdx} ty {repr rImpl.ty} != expected {repr rExp.ty}"
            if rImpl.nominalKey != .unknown && rExp.nominalKey != .unknown && rImpl.nominalKey != rExp.nominalKey then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} TraitImpl #{implId} arg #{argIdx} nominalKey mismatch"
          else
            if rImpl.pointee.layout.metaKind != rExp.pointee.layout.metaKind then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} TraitImpl #{implId} arg #{argIdx} metaKind mismatch"
            let kImpl := evalNicheNominalTyKey bundle (nicheEnvOfMono implEnv) implP 32
            let kExp := evalNicheNominalTyKey bundle (nicheEnvOfMono env) expP 32
            let nomOk := kImpl == kExp || (kImpl == .unknown && kExp == .unknown && rImpl.ty == rExp.ty)
            if !nomOk then
              throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} TraitImpl #{implId} arg #{argIdx} pointeeOnly nominalKey mismatch"
        | _, _ =>
          let kImpl := evalNicheNominalTyKey bundle (nicheEnvOfMono implEnv) implP 32
          let kExp := evalNicheNominalTyKey bundle (nicheEnvOfMono env) expP 32
          if kImpl == .unknown || kImpl != kExp then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} TraitImpl #{implId} arg #{argIdx} unresolved nominalKey mismatch"
    | .Builtin tid assocs _ =>
      if tid != expTid then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} Builtin trait #{tid} != expected #{expTid}"
      if !assocs.isEmpty then
        if let (some td, some selfP) := (bundle.traits.find? (·.id == tid), expTys[0]?) then
          if isSysrootCoreTraitDecl bundle td then
            let isPointee := td.langItem == some "Pointee" || td.langItem == some "PointeeTrait" ||
              td.name == "core::ptr::metadata::Pointee"
            let isDisc := td.langItem == some "DiscriminantKind" || td.name == "core::marker::DiscriminantKind"
            if isPointee then
              let expMk? : Option PointerMetaKind :=
                ((resolvePoly? T bundle env selfP true).toOption.map (·.pointee.layout.metaKind)) <|>
                polyTyNicheMetaKindLocal? bundle (nicheEnvOfMono env) selfP 32
              if let some expMk := expMk? then
                let expMetaTy : Ty := match expMk with
                  | .None => unitTy
                  | .ElementCount => .Int ⟨.Unsigned, ptrSz⟩
                  | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
                for (aid, rt) in assocs do
                  if aid != 0 || rt.ty != expMetaTy then
                    throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} Pointee::Metadata {repr rt.ty} != expected {repr expMetaTy}"
            else if isDisc then
              let expDiscTy? : Option IntType :=
                match evalNicheNominalTyKey bundle (nicheEnvOfMono env) selfP 32 with
                | .adt dId _ _ =>
                  match bundle.adts.find? (·.id == dId) with
                  | some aAdt =>
                    match aAdt.kind with
                    | .Enum _ => aAdt.enumDiscrTy
                    | .Struct _ | .Union _ => some { signed := .Unsigned, size := Size.fromBytesConst 1 }
                    | _ => none
                  | none => none
                | .int _ | .bool | .char | .rawByte | .never | .ref _ _ | .box _ _
                | .nonNull _ | .dynMetadata _ | .ptrMetadata _ | .array _ _ | .slice _ =>
                  some { signed := .Unsigned, size := Size.fromBytesConst 1 }
                | _ => none
              for (aid, rt) in assocs do
                if aid != 0 then
                  throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} invalid DiscriminantKind assoc #{aid}"
                if let some expDisc := expDiscTy? then
                  if rt.ty != .Int expDisc then
                    throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} DiscriminantKind::Discriminant {repr rt.ty} != expected {repr expDisc}"
    | .Dyn tid _ _ dAssocs _ _ _ _ _ =>
      if tid != expTid then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} Dyn trait #{tid} != expected #{expTid}"
      if let some selfP := expTys[0]? then
        if let .ok rSelf := resolvePoly? T bundle env selfP true then
          let isDynSelf := rSelf.ty == .TraitObject ⟨mkName tid⟩ || rSelf.pointee.layout == .TraitObject ⟨mkName tid⟩
          let assocsOk := dAssocs.all fun (t, a, sp, rt?) =>
            rSelf.dynAssocs.any fun (t', a', sp', dav?) =>
              t == t' && a == a' && sp == sp' && rt?.map (·.toDynAssocVal) == dav?
          if !isDynSelf || !assocsOk then
            throw s!"oracle entry `{entry.name}` (#{entry.declId}) clause #{i} Dyn trait #{tid} disagrees with Self type"

@[nospecialize] private def checkEntryTypeArgsInOracle? (T : Type) [Target T] (bundle : PolyBundle)
    (adt : PolyAdtDecl) (entry : OracleEntry) (env : MonoEnv) : Except String Unit := do
  for (rArg, idx) in env.tyArgs.zipIdx do
    let requireOracleAdt := adtUsesTypeArgForOracle bundle adt idx entry.pointeeOnly
      (entry.isFreezeExact || entry.isUnpinExact || entry.isUnsafeUnpinExact)
    let statMk? := nominalKeyMetaKind? bundle rArg.nominalKey 40
    if let some smk := statMk? then
      if rArg.pointee.layout.metaKind != smk then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} pointee metaKind mismatch"
    let statInh? := nominalKeyInhabited? T bundle rArg.nominalKey 40
    if let some expInh := statInh? then
      if rArg.pointee.inhabited != expInh then
        throw s!"oracle entry `{entry.name}` (#{entry.declId}) type arg #{idx} pointee inhabited mismatch"
    let usedByVal := adtUsesTypeVarByValue bundle adt idx (includeZeroArray := true)
    if entry.pointeeOnly && rArg.isPointeeOnly && !usedByVal &&
        !adt.isUnsafeCell && !adt.isUnsafePinned && !adt.isBox &&
        !(adt.kind matches .Opaque) then
      let tri := nominalKeyStructuralMarkerTri bundle rArg.nominalKey [] 40
      match statMk?, statInh?, tri.freeze, tri.unpin, tri.unsafeUnpin with
      | some smk, some expInh, some tf, some tu, some tuu =>
        let stubPi := cutoffStubPointeeInfo smk expInh tf (tu && tuu)
        if rArg.pointee == stubPi && rArg.isRawUnpin == tu && rArg.isRawUnsafeUnpin == tuu &&
            rArg.ty == opaqueWitnessTy stubPi then
          continue
      | _, _, _, _, _ => pure ()
    checkNominalKeyTypeArg? T bundle entry idx requireOracleAdt rArg.nominalKey
      (some rArg.ty) (some rArg.pointee) (some rArg.isRawUnpin) (some rArg.isRawUnsafeUnpin)
      rArg.isPointeeOnly true
  for (rtr, i) in env.traitArgs.zipIdx do
    checkResolvedTraitArgTree? T bundle entry i rtr 24
  checkTraitClauseSpecs? T bundle adt entry env

private def nominalKeyHasUnknown (nk : NominalTyKey) (fuel : Nat := 32) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    match nk with
    | .unknown => true
    | .int _ | .bool | .char | .rawByte | .never => false
    | .ref _ p | .nonNull p | .dynMetadata p | .array p _ | .slice p
    | .pattern p _ | .ptrMetadata p => nominalKeyHasUnknown p fuel'
    | .box p a? =>
      nominalKeyHasUnknown p fuel' ||
      match a? with | some a => nominalKeyHasUnknown a fuel' | none => false
    | .adt _ subNoms _ => subNoms.any (nominalKeyHasUnknown · fuel')
termination_by structural fuel

/-- Verify a concrete witness field type `candTy` against polymorphic field `fid` under `(env?, ne)`,
    breaking recursion cleanly at pointer boundaries (`&T`, `Box<T>`) via `(metaKind, inhabited)`. -/
@[nospecialize] private def resolveWitnessField? (T : Type) [Target T] (bundle : PolyBundle)
    (stubProg : Program) (env? : Option MonoEnv) (ne : NicheEnv)
    (fid : PolyTyId) (candTy : Ty) (fuel : Nat := 48) :
    Except String (ResolvedTy × MarkerExact) := do
  match fuel with
  | 0 => throw "resolveWitnessField? fuel exhausted"
  | fuel' + 1 =>
    if h : fid < bundle.polyTypes.size then
      let ptrSz := Target.ptrSize T
      let ptrAl := Target.ptrAlign T
      let thinPtrLay : LayoutStrategy := .Sized ptrSz ptrAl
      let widePtrLay : LayoutStrategy := .Sized (ptrSz.mulNat 2) ptrAl
      let resolvePtrMeta? (innerId : PolyTyId) : Except String PointerMetaKind := do
        if let some env := env? then
          if let .ok rPt := resolvePoly? T bundle env innerId true then
            return rPt.pointee.layout.metaKind
        let innerNk := evalNicheNominalTyKey bundle ne innerId 32
        match polyTyNicheMetaKindLocal? bundle ne innerId 32 <|> nominalKeyMetaKind? bundle innerNk 40 with
        | some mk => return mk
        | none => throw s!"cannot determine PointerMetaKind for witness pointer target #{innerId}"
      let resolvePtrTargetMetaInhab? (innerId : PolyTyId) : Except String (PointerMetaKind × Bool) := do
        if let some env := env? then
          if let .ok rPt := resolvePoly? T bundle env innerId true then
            return (rPt.pointee.layout.metaKind, rPt.pointee.inhabited)
        let innerNk := evalNicheNominalTyKey bundle ne innerId 32
        let some mk := polyTyNicheMetaKindLocal? bundle ne innerId 32 <|> nominalKeyMetaKind? bundle innerNk 40
          | throw s!"cannot determine PointerMetaKind for witness pointer target #{innerId}"
        let some inh := polyTyNicheInhabited? bundle ne [] innerId 32 <|> nominalKeyInhabited? T bundle innerNk 40
          | throw s!"cannot determine inhabitedness for witness pointer target #{innerId}"
        return (mk, inh)
      let checkScalar (expTy : Ty) (inhabited : Bool := true) : Except String (ResolvedTy × MarkerExact) := do
        if candTy != expTy then
          throw s!"witness field mismatch: got {repr candTy}, expected {repr expTy}"
        let some pi := scalarPointeeInfo? T expTy inhabited
          | throw s!"cannot compute scalar layout for witness {repr expTy}"
        return ({ ty := expTy, pointee := pi, nominalKey := evalNicheNominalTyKey bundle ne fid 32,
                  rawUnpin? := some true, rawUnsafeUnpin? := some true }, MarkerExact.allTrue)
      let checkBoxWitness (innerId : PolyTyId) (alloc? : Option PolyTyId) :
          Except String (ResolvedTy × MarkerExact) := do
        if let some aId := alloc? then
          let aNk := evalNicheNominalTyKey bundle ne aId 32
          if !isGlobalAllocNominalKey bundle aNk then
            throw "out-of-scope: custom-box-allocator: witness Box allocator must be alloc::alloc::Global"
        match candTy with
        | .Ptr (.Box candInnerPi) =>
          if !(candInnerPi.checkWf T stubProg).isOk || !(candInnerPi.layout.checkAligned).isOk then
            throw "witness Box inner PointeeInfo failed well-formedness/alignment"
          if !(checkTyWfFuel T stubProg candTy 64) then
            throw "witness Box Ty failed well-formedness"
          let (expMk, expInh) ← resolvePtrTargetMetaInhab? innerId
          if candInnerPi.layout.metaKind != expMk || candInnerPi.inhabited != expInh then
            throw s!"witness Box inner (metaKind, inhabited) = ({repr candInnerPi.layout.metaKind}, {candInnerPi.inhabited}) != expected ({repr expMk}, {expInh})"
          let ptrLay := if expMk == .None then thinPtrLay else widePtrLay
          let pi : PointeeInfo := {
            layout := ptrLay, inhabited := expInh, unsafe_cells := .Sized [], freeze := true, unpin := true
          }
          return ({ ty := candTy, pointee := pi, isPointeeOnly := true,
                    nominalKey := evalNicheNominalTyKey bundle ne fid 32,
                    rawUnpin? := some true, rawUnsafeUnpin? := some true }, MarkerExact.allTrue)
        | other => throw s!"witness Box expected Ptr.Box, got {repr other}"
      match bundle.polyTypes[fid] with
      | .Int it =>
        if !Target.validSize T it.size then throw s!"invalid witness int size {repr it}"
        checkScalar (.Int it)
      | .Bool => checkScalar .Bool
      | .Char => checkScalar IntType.charType
      | .RawByte => checkScalar rawByteTy
      | .Never => checkScalar neverTy (inhabited := false)
      | .FnDef => checkScalar unitTy
      | .FnPtr => checkScalar (.Ptr .FnPtr)
      | .VTablePtr tid => checkScalar (.Ptr (.VTablePtr ⟨mkName tid⟩))
      | .DynTrait tid _ isFreeze isUnpin _ =>
        let tn : TraitName := ⟨mkName tid⟩
        let expTy : Ty := .TraitObject tn
        if candTy != expTy then
          throw s!"witness DynTrait mismatch: got {repr candTy}, expected {repr expTy}"
        let pi : PointeeInfo := {
          layout := .TraitObject tn, inhabited := true, unsafe_cells := .TraitObject,
          freeze := isFreeze, unpin := isUnpin
        }
        return ({ ty := expTy, pointee := pi, nominalKey := .unknown,
                  rawUnpin? := some isUnpin, rawUnsafeUnpin? := some isUnpin }, MarkerExact.allTrue)
      | .TypeVar depth vid =>
        if depth != 0 then throw s!"witness TypeVar has non-zero depth {depth}"
        match ne with
        | .mk tys _ _ _ =>
          match tys[vid]? with
          | some (.resolved rArg) =>
            if candTy != rArg.ty then
              throw s!"witness TypeVar #{vid} mismatch: got {repr candTy}, expected {repr rArg.ty}"
            let mex := match env? with
              | some env => entryVarMarkerExact bundle env vid true
              | none => nominalKeyMarkerExact bundle rArg.nominalKey
            return (rArg, mex)
          | some (.closure subId subNe) =>
            resolveWitnessField? T bundle stubProg none subNe subId candTy fuel'
          | none => throw s!"witness TypeVar #{vid} out of bounds"
      | .Ref mutbl innerId =>
        match candTy with
        | .Ptr (.VTablePtr vtName) =>
          let innerNk := evalNicheNominalTyKey bundle ne innerId 32
          if !(mutbl == .Immutable && isVTableRefPointeeFor bundle mutbl innerNk vtName) then
            throw s!"witness Ref disallowed as VTablePtr {repr vtName}"
          checkScalar candTy
        | .Ptr (.Ref m2 candInnerPi) =>
          if m2 != mutbl then
            throw s!"witness Ref mutability mismatch: got {repr m2}, expected {repr mutbl}"
          if !(candInnerPi.checkWf T stubProg).isOk || !(candInnerPi.layout.checkAligned).isOk then
            throw "witness Ref inner PointeeInfo failed well-formedness/alignment"
          if !(checkTyWfFuel T stubProg candTy 64) then
            throw "witness Ref Ty failed well-formedness"
          let (expMk, expInh) ← resolvePtrTargetMetaInhab? innerId
          if candInnerPi.layout.metaKind != expMk || candInnerPi.inhabited != expInh then
            throw s!"witness Ref inner (metaKind, inhabited) = ({repr candInnerPi.layout.metaKind}, {candInnerPi.inhabited}) != expected ({repr expMk}, {expInh})"
          let ptrLay := if expMk == .None then thinPtrLay else widePtrLay
          let pi : PointeeInfo := {
            layout := ptrLay, inhabited := expInh, unsafe_cells := .Sized [], freeze := true, unpin := true
          }
          return ({ ty := candTy, pointee := pi, isPointeeOnly := true,
                    nominalKey := evalNicheNominalTyKey bundle ne fid 32,
                    rawUnpin? := some true, rawUnsafeUnpin? := some true }, MarkerExact.allTrue)
        | other => throw s!"witness Ref expected Ptr.Ref, got {repr other}"
      | .Box innerId alloc? => checkBoxWitness innerId alloc?
      | .RawPtr innerId =>
        match candTy with
        | .Ptr (.VTablePtr vtName) =>
          let innerNk := evalNicheNominalTyKey bundle ne innerId 32
          if !isVTableRefPointeeFor bundle .Immutable innerNk vtName then
            throw s!"witness RawPtr disallowed as VTablePtr {repr vtName}"
          checkScalar candTy
        | _ =>
          let expMk ← resolvePtrMeta? innerId
          checkScalar (.Ptr (.Raw expMk))
      | .PtrMetadata innerId =>
        let expMk ← resolvePtrMeta? innerId
        let expTy : Ty := match expMk with
          | .None => unitTy
          | .ElementCount => .Int ⟨.Unsigned, ptrSz⟩
          | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
        checkScalar expTy
      | .DynMetadata _ =>
        checkScalar (.PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull)
      | .Array elemId cntConst =>
        let some n := evalNicheConstIntLocal? ne cntConst
          | throw "witness Array has non-constant length"
        if n < 0 then throw s!"witness Array has negative length {n}"
        match candTy with
        | .Array candElem m =>
          if m != n then
            throw s!"witness Array length mismatch: got {m}, expected {n}"
          let (rElem, eMex) ← resolveWitnessField? T bundle stubProg env? ne elemId candElem fuel'
          match rElem.pointee.layout, rElem.pointee.unsafe_cells with
          | .Sized eSz eAl, .Sized eCells =>
            let some totalSz := Size.fromBytes (eSz.bytes * n)
              | throw s!"witness Array total size overflow"
            if !Target.validSize T totalSz then
              throw s!"witness Array total size invalid"
            let pi : PointeeInfo := {
              layout := .Sized totalSz eAl
              inhabited := rElem.pointee.inhabited || n == 0
              unsafe_cells := .Sized (arrayUnsafeCells eSz n.toNat eCells)
              freeze := rElem.pointee.freeze
              unpin := rElem.pointee.unpin
            }
            return ({ ty := candTy, pointee := pi, isPointeeOnly := rElem.isPointeeOnly && n != 0,
                      nominalKey := evalNicheNominalTyKey bundle ne fid 32,
                      rawUnpin? := rElem.rawUnpin?, rawUnsafeUnpin? := rElem.rawUnsafeUnpin? }, eMex)
          | _, _ => throw "witness Array element must be Sized"
        | other => throw s!"witness Array expected Array, got {repr other}"
      | .Slice elemId =>
        match candTy with
        | .Slice candElem =>
          let (rElem, eMex) ← resolveWitnessField? T bundle stubProg env? ne elemId candElem fuel'
          match rElem.pointee.layout, rElem.pointee.unsafe_cells with
          | .Sized eSz eAl, .Sized eCells =>
            let pi : PointeeInfo := {
              layout := .Slice eSz eAl
              inhabited := true
              unsafe_cells := .Slice eCells
              freeze := rElem.pointee.freeze
              unpin := rElem.pointee.unpin
            }
            return ({ ty := candTy, pointee := pi, isPointeeOnly := rElem.isPointeeOnly,
                      nominalKey := evalNicheNominalTyKey bundle ne fid 32,
                      rawUnpin? := rElem.rawUnpin?, rawUnsafeUnpin? := rElem.rawUnsafeUnpin? }, eMex)
          | _, _ => throw "witness Slice element must be Sized"
        | other => throw s!"witness Slice expected Slice, got {repr other}"
      | .Pattern baseId patOpt =>
        match patOpt with
        | none => resolveWitnessField? T bundle stubProg env? ne baseId candTy fuel'
        | some pp =>
          match candTy with
          | .PatternedPrim candBase pp' =>
            if pp' != pp then
              throw s!"witness Pattern mismatch: got {repr pp'}, expected {repr pp}"
            let (rBase, bMex) ← resolveWitnessField? T bundle stubProg env? ne baseId candBase fuel'
            if !(checkTyWfFuel T stubProg candTy 64) then
              throw "witness PatternedPrim failed Ty.checkWf"
            let inh := rBase.pointee.inhabited && patternedPrimStepInhabited candBase pp
            return ({ rBase with
                      ty := candTy,
                      pointee := { rBase.pointee with inhabited := inh },
                      nominalKey := evalNicheNominalTyKey bundle ne fid 32 }, bMex)
          | other => throw s!"witness Pattern expected PatternedPrim, got {repr other}"
      | .TraitType trId assocId extraTys extraConsts extraTrs =>
        if let some env := env? then
          if let .ok rf := resolvePoly? T bundle env fid true then
            if candTy != rf.ty then
              throw s!"witness TraitType mismatch: got {repr candTy}, expected {repr rf.ty}"
            return (rf, polyTyMarkerExact T bundle env fid rf true)
        match resolveNicheTraitRef bundle ne trId fuel' with
        | some (.polyImpl implId tArgs cArgs trArgs pEnv) =>
          let some timpl := bundle.traitImpls.find? (·.id == implId)
            | throw s!"witness TraitType missing TraitImpl #{implId}"
          let some (_, assocPolyTy) := timpl.types.find? (fun p => p.1 == assocId)
            | throw s!"witness TraitType missing assoc #{assocId} on impl #{implId}"
          let subNe : NicheEnv := .mk
            (tArgs.map (.closure · pEnv) ++ extraTys.map (.closure · ne))
            (cArgs.map (.closure · pEnv) ++ extraConsts.map (.closure · ne))
            (trArgs.map (.closure · pEnv) ++ extraTrs.map (.closure · ne))
            none
          resolveWitnessField? T bundle stubProg none subNe assocPolyTy candTy fuel'
        | some (.resolved (.Impl implId implTys implConsts implTrs)) =>
          let some timpl := bundle.traitImpls.find? (·.id == implId)
            | throw s!"witness TraitType missing TraitImpl #{implId}"
          let some (_, assocPolyTy) := timpl.types.find? (fun p => p.1 == assocId)
            | throw s!"witness TraitType missing assoc #{assocId} on impl #{implId}"
          let subNe : NicheEnv := .mk
            (implTys.map .resolved ++ extraTys.map (.closure · ne))
            (implConsts.map .resolved ++ extraConsts.map (.closure · ne))
            (implTrs.map .resolved ++ extraTrs.map (.closure · ne))
            none
          resolveWitnessField? T bundle stubProg none subNe assocPolyTy candTy fuel'
        | some (.polyBuiltin assocs _ pointeeSelfTy? pEnv) =>
          match assocs.find? (fun p => p.1 == assocId) with
          | some (_, assocPolyTy) =>
            resolveWitnessField? T bundle stubProg none pEnv assocPolyTy candTy fuel'
          | none =>
            let isPointeeBuiltin : Bool := match bundle.traitRefs[trId]? with
              | some (.BuiltinOrAuto tid _ _ _ _ _) =>
                match bundle.traits.find? (·.id == tid) with
                | some td =>
                  isSysrootCoreTraitDecl bundle td && (
                    td.langItem == some "Pointee" || td.langItem == some "PointeeTrait" ||
                    td.name == "core::ptr::metadata::Pointee")
                | none => false
              | _ => false
            match assocId, pointeeSelfTy?, isPointeeBuiltin with
            | 0, some ptId, true =>
              let innerNk := evalNicheNominalTyKey bundle pEnv ptId 32
              let some expMk := polyTyNicheMetaKindLocal? bundle pEnv ptId 32 <|> nominalKeyMetaKind? bundle innerNk 40
                | throw s!"cannot determine Pointee::Metadata for witness target #{ptId}"
              let expTy : Ty := match expMk with
                | .None => unitTy
                | .ElementCount => .Int ⟨.Unsigned, ptrSz⟩
                | .VTablePointer _ => .PatternedPrim (.Ptr (.Raw .None)) .PatternedPtrNonNull
              checkScalar expTy
            | _, _, _ => throw s!"witness TraitType missing builtin assoc #{assocId}"
        | some (.resolved (.Builtin _ assocTypes _)) =>
          let some (_, r) := assocTypes.find? (fun p => p.1 == assocId)
            | throw s!"witness TraitType missing resolved builtin assoc #{assocId}"
          if candTy != r.ty then
            throw s!"witness TraitType mismatch: got {repr candTy}, expected {repr r.ty}"
          return (r, MarkerExact.allTrue)
        | _ => throw s!"cannot resolve witness TraitType #{fid}"
      | .Adt aId aTys aConsts aTrs =>
        let some aAdt := bundle.adts.find? (·.id == aId)
          | throw s!"witness Adt references missing PolyAdtDecl #{aId}"
        if let .Alias inner := aAdt.kind then
          let subEnv? : Option MonoEnv := env?.bind fun env =>
            match aTys.mapM (fun atId => (resolvePoly? T bundle env atId true).toOption),
                  aConsts.mapM (fun c => evalNicheConstIntLocal? ne c),
                  aTrs.mapM (fun tr => (resolveTraitRef? T bundle env tr).toOption) with
            | some rTys, some rConsts, some rTrs =>
              some { tyArgs := rTys, constArgs := rConsts, traitArgs := rTrs }
            | _, _, _ => none
          let subNe : NicheEnv := .mk
            (aTys.map (.closure · ne))
            (aConsts.map (.closure · ne))
            (aTrs.map (.closure · ne))
            none
          resolveWitnessField? T bundle stubProg subEnv? subNe inner candTy fuel'
        else if aAdt.isBox then
          let some innerId := aTys[0]?
            | throw "witness Box missing type argument 0"
          checkBoxWitness innerId aTys[1]?
        else if aAdt.isPhantomPinned then
          if candTy != unitTy then
            throw s!"witness PhantomPinned expected unitTy, got {repr candTy}"
          let pi : PointeeInfo := {
            layout := .Sized Size.ZERO Align.ONE, inhabited := true,
            unsafe_cells := .Sized [], freeze := true, unpin := false
          }
          return ({ ty := unitTy, pointee := pi, nominalKey := evalNicheNominalTyKey bundle ne fid 32,
                    rawUnpin? := some false, rawUnsafeUnpin? := some false }, MarkerExact.allTrue)
        else if aAdt.isGlobalAlloc then
          checkScalar unitTy
        else if aAdt.isPhantomData then
          if candTy != unitTy then
            throw s!"witness PhantomData expected unitTy, got {repr candTy}"
          let (ru, uExact) : Bool × Bool := match aTys[0]? with
            | none => (true, true)
            | some a0 =>
              match env?.bind (fun env => (resolvePoly? T bundle env a0 true).toOption) with
              | some r0 =>
                let ex := match env? with
                  | some env => (polyTyMarkerExact T bundle env a0 r0 true).unpin
                  | none => true
                (r0.isRawUnpin, ex)
              | none =>
                let tri := polyTyNicheMarkerTri bundle ne [] a0 32
                match tri.unpin with
                | some b => (b, true)
                | none =>
                  let a0Nk := evalNicheNominalTyKey bundle ne a0 32
                  match (nominalKeyStructuralMarkerTri bundle a0Nk [] 40).unpin with
                  | some b => (b, true)
                  | none =>
                    match expectedNominalKeyPointee? T bundle a0Nk 40 with
                    | some (_, (b, _)) =>
                      let ex := (nominalKeyMarkerExactAux bundle a0Nk none none true [] 32).unpin
                      (b, ex)
                    | none => (false, false)
          let pi : PointeeInfo := {
            layout := .Sized Size.ZERO Align.ONE, inhabited := true,
            unsafe_cells := .Sized [], freeze := true, unpin := ru
          }
          return ({ ty := unitTy, pointee := pi, nominalKey := evalNicheNominalTyKey bundle ne fid 32,
                    rawUnpin? := some ru, rawUnsafeUnpin? := some true }, ⟨true, uExact, true⟩)
        else if aAdt.isUnsafeCell || aAdt.isUnsafePinned then
          let some innerId := aTys[0]?
            | throw s!"witness {aAdt.name} missing type argument 0"
          let (rInner, iMex) ← match candTy with
            | .Tuple [(off0, candInner)] head none =>
              if off0 != Size.ZERO then
                throw s!"witness {aAdt.name} field offset {repr off0} != 0"
              checkTupleTransparent T { transparent := true } [(off0, candInner)] head none
              resolveWitnessField? T bundle stubProg env? ne innerId candInner fuel'
            | .Tuple [] head (some candInner) =>
              checkTupleTransparent T { transparent := true } [] head (some candInner)
              resolveWitnessField? T bundle stubProg env? ne innerId candInner fuel'
            | other => throw s!"witness {aAdt.name} expected transparent Tuple, got {repr other}"
          if !(checkTyWfFuel T stubProg candTy 64) then
            throw s!"witness {aAdt.name} failed Ty.checkWf"
          let some lay := candTy.layout? T
            | throw s!"witness {aAdt.name} cannot compute layout"
          let ru := if aAdt.isUnsafePinned then false else rInner.isRawUnpin
          let ruu := if aAdt.isUnsafePinned then false else rInner.isRawUnsafeUnpin
          let mex : MarkerExact :=
            if aAdt.isUnsafePinned then MarkerExact.allTrue else ⟨true, iMex.unpin, iMex.unsafeUnpin⟩
          let pi : PointeeInfo := {
            layout := lay, inhabited := rInner.pointee.inhabited,
            unsafe_cells := allCellsStrategyForLayout lay, freeze := false, unpin := ru && ruu
          }
          return ({ ty := candTy, pointee := pi, isPointeeOnly := rInner.isPointeeOnly,
                    nominalKey := evalNicheNominalTyKey bundle ne fid 32,
                    rawUnpin? := some ru, rawUnsafeUnpin? := some ruu }, mex)
        else if aAdt.isTuple then
          match candTy with
          | .Tuple tSized tHead tUnsized =>
            let candElems := tSized.map Prod.snd ++ tUnsized.toList
            if candElems.length != aTys.length then
              throw s!"witness Tuple field count {candElems.length} != {aTys.length}"
            let pairs ← (aTys.zip candElems).mapM fun (subFid, cTy) =>
              resolveWitnessField? T bundle stubProg env? ne subFid cTy fuel'
            let rElems : List ResolvedTy := pairs.map Prod.fst
            let mex : MarkerExact := pairs.foldl (fun (acc : MarkerExact) p => acc.and p.2) MarkerExact.allTrue
            if !(checkTyWfFuel T stubProg candTy 64) then
              throw "witness Tuple failed Ty.checkWf"
            checkTupleFieldsMatch rElems tSized tUnsized
            checkTupleRepr T aAdt.repr tSized tHead tUnsized (isUnit := aTys.isEmpty)
            let some lay := candTy.layout? T
              | throw "witness Tuple cannot compute layout"
            let expCells : UnsafeCellStrategy :=
              match tUnsized, rElems.getLast? with
              | none, _ =>
                let acc : List (Offset × Size) := (tSized.zip rElems).foldl (fun cs ((off, _), (rf : ResolvedTy)) =>
                  match rf.pointee.unsafe_cells with
                  | UnsafeCellStrategy.Sized fcs => cs ++ shiftCells off fcs
                  | _ => cs) []
                .Sized (normalizeCells acc |>.map fun (o, s) => (⟨o⟩, ⟨s⟩))
              | some _, some rLast =>
                let headElems := rElems.take tSized.length
                let acc : List (Offset × Size) := (tSized.zip headElems).foldl (fun cs ((off, _), (rf : ResolvedTy)) =>
                  match rf.pointee.unsafe_cells with
                  | UnsafeCellStrategy.Sized fcs => cs ++ shiftCells off fcs
                  | _ => cs) []
                .Tuple (normalizeCells acc |>.map fun (o, s) => (⟨o⟩, ⟨s⟩)) rLast.pointee.unsafe_cells
              | some _, none => .Sized []
            let ru := rElems.all (·.isRawUnpin)
            let ruu := rElems.all (·.isRawUnsafeUnpin)
            let tuplePi : PointeeInfo := {
              layout := lay
              inhabited := rElems.all (·.pointee.inhabited)
              unsafe_cells := expCells
              freeze := rElems.all (·.pointee.freeze)
              unpin := ru && ruu
            }
            if !(tuplePi.checkWf T stubProg).isOk then
              throw "witness Tuple PointeeInfo.checkWf failed"
            return ({ ty := candTy, pointee := tuplePi, isPointeeOnly := rElems.any (·.isPointeeOnly),
                      nominalKey := evalNicheNominalTyKey bundle ne fid 32,
                      rawUnpin? := some ru, rawUnsafeUnpin? := some ruu }, mex)
          | other => throw s!"witness Tuple expected Tuple, got {repr other}"
        else
          if let some env := env? then
            if let .ok rf := resolvePoly? T bundle env fid true then
              if candTy != rf.ty then
                throw s!"witness Adt `{aAdt.name}` (#{aId}) mismatch: got {repr candTy}, expected {repr rf.ty}"
              return (rf, polyTyMarkerExact T bundle env fid rf true)
          let subNoms := aTys.map (evalNicheNominalTyKey bundle ne · 32)
          let some mConsts := aConsts.mapM (evalNicheConstIntLocal? ne)
            | throw s!"witness Adt `{aAdt.name}` (#{aId}) has non-constant const args"
          let rTrsOpt : Option (List ResolvedTraitRef) :=
            env?.bind fun env => (aTrs.mapM (resolveTraitRef? T bundle env ·)).toOption
          let anyClauseProjects : Bool :=
            (List.range aAdt.numTraitClauses).any fun i =>
              adtClauseProjects bundle aAdt i [(aAdt.id, i)] 24
          let rSubTysOpt : List (Option ResolvedTy) :=
            aTys.map fun atId => env?.bind fun env => (resolvePoly? T bundle env atId true).toOption
          let hit? : Option OracleEntry :=
            if anyClauseProjects && rTrsOpt.isNone then none
            else
              bundle.oracle.entries.find? fun (ae : OracleEntry) =>
                !ae.isCycleStub && !ae.isCycleScratch &&
                ae.declId == aId &&
                ae.constArgs == mConsts &&
                (if subNoms.isEmpty then ae.typeArgNominalKeys.isEmpty else ae.typeArgNominalKeys == subNoms) &&
                ((subNoms.zip rSubTysOpt).zipIdx).all (fun ((sn, rSub?), k) =>
                  if nominalKeyHasUnknown sn then
                    match rSub? with
                    | some rSub =>
                      ae.typeArgs[k]? == some rSub.ty &&
                      ae.typeArgPointees[k]? == some rSub.pointee &&
                      ae.typeArgDynAssocs.getD k [] == rSub.dynAssocs &&
                      ae.typeArgDynAssocArgKeys.getD k [] == rSub.dynAssocArgKeys &&
                      ae.typeArgDynAssocValKeys.getD k [] == rSub.dynAssocValKeys
                    | none => false
                  else true) &&
                (match rTrsOpt with
                 | some rTrs => traitRefAssocCompatList bundle ae.resolvedTraitArgs rTrs
                 | none => !anyClauseProjects) &&
                ae.monoTy == candTy
          match hit? with
          | some ae =>
            let some fPi := ae.pointeeInfo
              | throw s!"oracle entry `{ae.name}` (#{ae.declId}) missing pointee_info"
            let rf : ResolvedTy := {
              ty := ae.monoTy, pointee := fPi, isPointeeOnly := ae.pointeeOnly,
              nominalKey := .adt aId subNoms mConsts,
              rawUnpin? := ae.rawUnpin?, rawUnsafeUnpin? := ae.rawUnsafeUnpin?
            }
            return (rf, ⟨ae.isFreezeExact, ae.isUnpinExact, ae.isUnsafeUnpinExact⟩)
          | none =>
            -- Fallback for transparent structural structs omitted from `LayoutOracle` behind a
            -- `pointeeOnly` frontier (e.g. `HoldPtr<Rec<Wrap<...>>>` with `T: Map`): verify
            -- `candTy` directly against `aAdt`'s fields under `subNe` via `checkTupleRepr`.
            match aAdt.kind, candTy with
            | .Struct fs, .Tuple tSized head uField? =>
              if aAdt.freezeRule != .Structural || aAdt.unpinRule != .Structural || aAdt.unsafeUnpinRule != .Structural then
                throw s!"LayoutOracle missing matching witness entry for Adt `{aAdt.name}` (#{aId})"
              let candFields := tSized.map Prod.snd ++ (match uField? with | some u => [u] | none => [])
              if candFields.length != fs.length then
                throw s!"witness Struct `{aAdt.name}` (#{aId}) field count {candFields.length} != {fs.length}"
              checkTupleRepr T aAdt.repr tSized head uField? false
              let subNe := nicheEnvFromPoly aTys aConsts aTrs ne
              let mut rFields : List ResolvedTy := []
              let mut mex : MarkerExact := MarkerExact.allTrue
              for (fId, cfTy) in fs.zip candFields do
                let (rf, fMex) ← resolveWitnessField? T bundle stubProg none subNe fId cfTy fuel'
                rFields := rFields ++ [rf]
                mex := MarkerExact.and mex fMex
              let some lay := candTy.layout? T
                | throw s!"witness Struct `{aAdt.name}` (#{aId}) layout? failed"
              let expCells : UnsafeCellStrategy := match uField?, rFields.getLast? with
                | none, _ =>
                  let acc : List (Offset × Size) := (tSized.zip rFields).foldl (fun cs ((off, _), (rf : ResolvedTy)) =>
                    match rf.pointee.unsafe_cells with
                    | UnsafeCellStrategy.Sized fcs => cs ++ shiftCells off fcs
                    | _ => cs) []
                  .Sized (normalizeCells acc |>.map fun (o, s) => (⟨o⟩, ⟨s⟩))
                | some _, some rLast =>
                  let headElems := rFields.take tSized.length
                  let acc : List (Offset × Size) := (tSized.zip headElems).foldl (fun cs ((off, _), (rf : ResolvedTy)) =>
                    match rf.pointee.unsafe_cells with
                    | UnsafeCellStrategy.Sized fcs => cs ++ shiftCells off fcs
                    | _ => cs) []
                  .Tuple (normalizeCells acc |>.map fun (o, s) => (⟨o⟩, ⟨s⟩)) rLast.pointee.unsafe_cells
                | some _, none => .Sized []
              let ru := rFields.all (·.isRawUnpin)
              let ruu := rFields.all (·.isRawUnsafeUnpin)
              let structPi : PointeeInfo := {
                layout := lay
                inhabited := rFields.all (·.pointee.inhabited)
                unsafe_cells := expCells
                freeze := rFields.all (·.pointee.freeze)
                unpin := ru && ruu
              }
              if !(structPi.checkWf T stubProg).isOk then
                throw s!"witness Struct `{aAdt.name}` (#{aId}) PointeeInfo.checkWf failed"
              return ({ ty := candTy, pointee := structPi, isPointeeOnly := true,
                        nominalKey := .adt aId subNoms mConsts,
                        rawUnpin? := some ru, rawUnsafeUnpin? := some ruu }, mex)
            | _, _ =>
              if anyClauseProjects && rTrsOpt.isNone then
                throw s!"witness Adt `{aAdt.name}` (#{aId}) cannot resolve projecting trait args"
              else
                throw s!"LayoutOracle missing matching witness entry for Adt `{aAdt.name}` (#{aId})"
      | .Unsupported msg =>
        if msg.startsWith "out-of-scope: float: " then
          let fName := (msg.drop 21).toString
          let fSz? : Option Nat := match fName with
            | "F16" => some 2
            | "F32" => some 4
            | "F64" => some 8
            | "F128" => some 16
            | _ => none
          let u8IntTy : IntType := { signed := .Unsigned, size := Size.fromBytesConst 1 }
          match fSz?, candTy with
          | some fSz, .Tuple [(off0, .Array elemTy arrLen)] head none =>
            let alBytes := head.align.bytes.toNat
            let alignOk : Bool :=
              alBytes == fSz || (fSz == 8 && ptrSz.bytes == 4 && alBytes == 4) ||
              (fSz == 16 && (alBytes == 8 || alBytes == 4))
            if off0 != Size.ZERO || elemTy != .Int u8IntTy || arrLen != Int.ofNat fSz ||
                head.«end».bytes != fSz || head.packed_align.isSome || !alignOk then
              throw s!"witness float {fName} layout {repr head} mismatch"
            let pi : PointeeInfo := {
              layout := .Sized head.«end» head.align
              inhabited := true
              unsafe_cells := .Sized []
              freeze := true
              unpin := true
            }
            return ({ ty := candTy, pointee := pi, isPointeeOnly := true,
                      nominalKey := .unknown, rawUnpin? := some true, rawUnsafeUnpin? := some true },
                    MarkerExact.allTrue)
          | _, _ => throw s!"witness float {fName} expected byte-array Tuple witness, got {repr candTy}"
        else
          throw s!"witness field has unsupported type: {msg}"
    else throw s!"witness PolyTyId #{fid} out of bounds"
termination_by structural fuel

def buildEntrySpecFresh? (T : Type) [Target T] (bundle : PolyBundle) (entry : OracleEntry) :
    Except String (AdtReprSpec × ResolvedTy) := do
  if entry.isCycleStub || entry.isCycleScratch then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) cannot be a temporary cycle stub or scratch entry"
  for other in bundle.oracle.entries do
    if !other.isCycleStub && !other.isCycleScratch &&
        oracleEntriesSameArgs entry other &&
        entry.resolvedTraitArgs.length == other.resolvedTraitArgs.length &&
        (entry.resolvedTraitArgs.zip other.resolvedTraitArgs).all (fun (a, b) => traitRefAssocCompat bundle a b) then
      if entry.monoTy != other.monoTy || entry.pointeeInfo != other.pointeeInfo ||
          entry.pointeeOnly != other.pointeeOnly ||
          (entry.pointeeOnly && entry.pointeeFieldOffsets? != other.pointeeFieldOffsets?) ||
          entry.markerTraitsExact != other.markerTraitsExact ||
          entry.isFreezeExact != other.isFreezeExact ||
          entry.isUnpinExact != other.isUnpinExact ||
          entry.isUnsafeUnpinExact != other.isUnsafeUnpinExact ||
          !oracleEntryRawMarkersCompat entry other then
        throw s!"conflicting split-layout oracle entries for `{entry.name}` (#{entry.declId})"
  let some adt := bundle.adts.find? (·.id == entry.declId)
    | throw s!"oracle entry references missing PolyAdtDecl #{entry.declId} ({entry.name})"
  if adt.kind matches .Alias _ then
    throw s!"oracle entry not permitted for type alias `{entry.name}` (#{entry.declId})"
  let some pi := entry.pointeeInfo
    | throw s!"oracle entry for {entry.name} (#{entry.declId}) missing pointee_info"
  if !(pi.layout.checkAligned).isOk then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) PointeeInfo.layout.checkAligned failed"
  let r : ResolvedTy := { ty := entry.monoTy, pointee := pi, rawUnpin? := entry.rawUnpin?, rawUnsafeUnpin? := entry.rawUnsafeUnpin? }
  if pi.unpin != (r.isRawUnpin && r.isRawUnsafeUnpin) then
    throw s!"oracle entry `{entry.name}` (#{entry.declId}) PointeeInfo.unpin={pi.unpin} disagrees with rawUnpin={r.isRawUnpin} && rawUnsafeUnpin={r.isRawUnsafeUnpin}"
  let isPhantomPinned := adt.isPhantomPinned
  let isUnit := adt.name == "Tuple0" || adt.name == "()"
  if adt.isBox then
    if entry.pointeeOnly then
      throw s!"Box oracle entry `{entry.name}` (#{entry.declId}) cannot be pointeeOnly"
    let env ← buildEntryEnv? T bundle entry
    checkEntryTypeArgsInOracle? T bundle adt entry env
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
      if pi.inhabited != innerPi.inhabited then
        throw s!"Box oracle entry `{entry.name}` (#{entry.declId}) PointeeInfo.inhabited={pi.inhabited} != expected {innerPi.inhabited}"
      if !pi.freeze || !pi.unpin || !r.isRawUnpin || !r.isRawUnsafeUnpin ||
           !entry.markerTraitsExact || !entry.isFreezeExact || !entry.isUnpinExact || !entry.isUnsafeUnpinExact ||
           !isEmptyNormCells (normalizeUnsafeCells pi.unsafe_cells) then
        throw s!"Box oracle entry `{entry.name}` (#{entry.declId}) must have freeze=true, unpin=true, rawUnpin=true, rawUnsafeUnpin=true, markerTraitsExact=true, and empty unsafe_cells"
      return (.opaque false false, r)
    | .Ptr (.Box _), none =>
      throw s!"Box oracle entry `{entry.name}` (#{entry.declId}) missing pointee type arg 0"
    | other, _ => throw s!"Box oracle entry must have Ptr.Box layout, got {repr other}"
  if !adt.isPhantomPinned && !adt.isUnsafePinned &&
      (adt.unpinRule == .Unknown || adt.unsafeUnpinRule == .Unknown ||
       (adt.kind != .Opaque && adt.freezeRule == .Unknown)) then
    throw s!"out-of-scope: complex-unpin-impl: Adt `{entry.name}` (#{entry.declId}) has unsupported manual Unpin/UnsafeUnpin/Freeze impl"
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
    -- Frontier `&`/`Box` pointee (or truly `.Opaque` external type): verify `r.ty` as a concrete
    -- witness `Ty` (cutting off recursion at `&`/`Box` via `(metaKind, inhabited)`) and return
    -- the real `AdtReprSpec` so `checkAdtHasRepr` enforces 100% of Rust's `#[repr]` & `PointeeInfo` rules.
    let env ← buildEntryEnv? T bundle entry
    checkEntryTypeArgsInOracle? T bundle adt entry env
    let ne := nicheEnvOfMono env
    let stubProg := traitsStubProgram bundle
    let (spec, fExactOpt) ← match adt.kind with
      | .Opaque =>
        if isUnsafeWrapper then
          let some inner := env.tyArgs[0]?
            | throw s!"UnsafeCell/UnsafePinned `{entry.name}` (#{entry.declId}) missing type argument 0"
          let fExactOpt :=
            if isUnsafePinned then some []
            else some [(inner, entryVarMarkerExact bundle env 0 true)]
          pure (.struct [inner] { transparent := true } true isPinnedLeaf false, fExactOpt)
        else if isPhantomPinned then
          pure (.struct [] {} false true false, some [])
        else
          pure (.opaque false false, none)
      | .Struct fields =>
        match r.ty with
        | .Tuple tSized _ tUnsized =>
          let candFields := tSized.map Prod.snd ++ tUnsized.toList
          if candFields.length != fields.length then
            throw s!"pointeeOnly struct `{entry.name}` (#{entry.declId}) witness field count {candFields.length} != {fields.length}"
          let pairs ← (fields.zip candFields).mapM fun (fid, cTy) =>
            resolveWitnessField? T bundle stubProg (some env) ne fid cTy
          pure (.struct (pairs.map Prod.fst) adt.repr isUnsafeWrapper isPhantomPinned isUnit, some pairs)
        | other =>
          throw s!"pointeeOnly struct `{entry.name}` (#{entry.declId}) expected Tuple witnessTy, got {repr other}"
      | .Union fields =>
        match r.ty with
        | .Union uFields _ _ _ =>
          if uFields.length != fields.length then
            throw s!"pointeeOnly union `{entry.name}` (#{entry.declId}) witness field count {uFields.length} != {fields.length}"
          let pairs ← (fields.zip (uFields.map Prod.snd)).mapM fun (fid, cTy) =>
            resolveWitnessField? T bundle stubProg (some env) ne fid cTy
          pure (.union (pairs.map Prod.fst) adt.repr isPhantomPinned, some pairs)
        | other =>
          throw s!"pointeeOnly union `{entry.name}` (#{entry.declId}) expected Union witnessTy, got {repr other}"
      | .Enum variants =>
        match r.ty with
        | .Enum vmap _ _ _ _ =>
          let mut rVars : List (Int × List ResolvedTy) := []
          let mut fExact : List (ResolvedTy × MarkerExact) := []
          for (_, disc, fs) in variants do
            let some v := vmap.get disc
              | throw s!"pointeeOnly enum `{entry.name}` (#{entry.declId}) witness missing variant {disc}"
            match v.ty with
            | .Tuple vSized _ vUnsized =>
              let candFields := vSized.map Prod.snd ++ vUnsized.toList
              if candFields.length != fs.length then
                throw s!"pointeeOnly enum `{entry.name}` (#{entry.declId}) variant {disc} witness field count {candFields.length} != {fs.length}"
              let pairs ← (fs.zip candFields).mapM fun (fid, cTy) =>
                resolveWitnessField? T bundle stubProg (some env) ne fid cTy
              rVars := rVars ++ [(disc, pairs.map Prod.fst)]
              fExact := fExact ++ pairs
            | other =>
              throw s!"pointeeOnly enum `{entry.name}` (#{entry.declId}) variant {disc} expected Tuple witnessTy, got {repr other}"
          pure (.enum rVars adt.repr isPhantomPinned adt.enumDiscrTy, some fExact)
        | other =>
          throw s!"pointeeOnly enum `{entry.name}` (#{entry.declId}) expected Enum witnessTy, got {repr other}"
      | .Alias _ =>
        throw s!"oracle entry not permitted for type alias `{entry.name}` (#{entry.declId})"
    checkEntryMarkerRules? bundle adt entry env pi r fExactOpt .allTrue
    return (spec, r)
  let env ← buildEntryEnv? T bundle entry
  checkEntryTypeArgsInOracle? T bundle adt entry env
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
