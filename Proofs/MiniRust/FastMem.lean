import Std.Data.HashMap
import MiniRustSpec.Mem.Basic

namespace MiniRust

open Specr

/-- Single live memory allocation in `FastBasicMem`, storing bytes in a flat `Array`. -/
structure FastAllocation where
  data : Array (AbstractByte (BasicProvenance Unit))
  addr : Address
  align : Align
  kind : AllocationKind
  deriving Repr, BEq, Inhabited

namespace FastAllocation

@[inline] def size (self : FastAllocation) : Size :=
  ⟨self.data.size⟩

def overlaps (self : FastAllocation) (other_addr : Address) (other_size : Size) : Bool :=
  let end_addr := self.addr + self.size.bytes
  let other_end_addr := other_addr + other_size.bytes
  if end_addr ≤ other_addr || other_end_addr ≤ self.addr then
    self.addr == other_addr
  else
    true

end FastAllocation

private def kindDebugName : AllocationKind → String
  | .Stack => "Stack"
  | .Heap => "Heap"
  | .Global => "Global"
  | .Function => "Function"
  | .VTable => "VTable"

/-- Fast `Std.HashMap` + `Array`-backed implementation of `MiniRust.Memory` matching
    `BasicMem` (`MiniRustSpec.Mem.Basic`) semantically byte-for-byte. -/
structure FastBasicMem (T : Type) where
  liveAllocs : Std.HashMap AllocId FastAllocation
  nextAllocId : Nat
  deriving Inhabited

namespace FastBasicMem

def new {T : Type} : FastBasicMem T :=
  { liveAllocs := {}, nextAllocId := 0 }

def allocate {T : Type} [Target T] (self : FastBasicMem T)
    (kind : AllocationKind) (size : Size) (align : Align) :
    NdResultM (BasicProvenance Unit) (ThinPointer (BasicProvenance Unit) × FastBasicMem T) := do
  if !(Target.validSize T size) then
    throwUb "asking for a too large allocation"
  let distr : IntDistribution := {
    start := 1
    «end» := (2 : Int) ^ (Target.ptrSize T).bits.toNat
    divisor := align.bytes
  }
  let addr ← liftM <| pickInt (Prov := BasicProvenance Unit) distr fun addr =>
    if addr ≤ 0 then false
    else if !(align.isAligned addr) then false
    else if !(SpecInt.inBounds (addr + size.bytes) .Unsigned (Target.ptrSize T)) then false
    else if self.liveAllocs.fold (fun hit _ a => hit || a.overlaps addr size) false then false
    else true
  let allocation : FastAllocation := {
    data := Array.replicate size.bytesNat .Uninit
    addr
    align
    kind
  }
  let id : AllocId := ⟨Int.ofNat self.nextAllocId⟩
  let liveAllocs := self.liveAllocs.insert id allocation
  return ({ addr, provenance := some (id, ()) }, { liveAllocs, nextAllocId := self.nextAllocId + 1 })

def deallocate {T : Type} (self : FastBasicMem T)
    (ptr : ThinPointer (BasicProvenance Unit))
    (kind : AllocationKind) (size : Size) (align : Align) :
    ResultPanicM (FastBasicMem T) := do
  let some (id, _) := ptr.provenance
    | throwUb "deallocating invalid pointer"
  let allocation ← match self.liveAllocs[id]? with
    | some a => pure a
    | none =>
      if 0 ≤ id.id && id.id < Int.ofNat self.nextAllocId then
        throwUb "double-free"
      else
        liftM (specPanic s!"FastBasicMem.deallocate: invalid alloc id {id.id}")
  if ptr.addr != allocation.addr then
    throwUb "deallocating with pointer not to the beginning of its allocation"
  if kind != allocation.kind then
    throwUb s!"deallocating {kindDebugName allocation.kind} memory with {kindDebugName kind} deallocation operation"
  if size != allocation.size then
    throwUb "deallocating with incorrect size information"
  if align != allocation.align then
    throwUb "deallocating with incorrect alignment information"
  return { self with liveAllocs := self.liveAllocs.erase id }

def checkPtr {T : Type} (self : FastBasicMem T)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) :
    ResultPanicM (Option (AllocId × Unit × Offset)) := do
  if len.isZero then
    return none
  let some (id, _) := ptr.provenance
    | throwUb "dereferencing pointer without provenance"
  let allocation ← match self.liveAllocs[id]? with
    | some a => pure a
    | none =>
      if 0 ≤ id.id && id.id < Int.ofNat self.nextAllocId then
        throwUb "dereferencing pointer to dead allocation"
      else
        liftM (specPanic s!"FastBasicMem.checkPtr: invalid alloc id {id.id}")
  let offset_in_alloc := ptr.addr - allocation.addr
  if offset_in_alloc < 0 || offset_in_alloc + len.bytes > allocation.size.bytes then
    throwUb "dereferencing pointer outside the bounds of its allocation"
  let off ← liftM ((Size.fromBytes offset_in_alloc).unwrapM "BasicMemory.checkPtr: negative offset")
  return some (id, (), off)

def isDereferenceable {T : Type} (self : FastBasicMem T)
    (ptr : ThinPointer (BasicProvenance Unit)) (len : Size) :
    PanicM Bool := do
  if len.isZero then
    return true
  let some (id, _) := ptr.provenance
    | return false
  let allocation ← match self.liveAllocs[id]? with
    | some a => pure a
    | none =>
      if 0 ≤ id.id && id.id < Int.ofNat self.nextAllocId then
        return false
      else
        specPanic s!"FastBasicMem.isDereferenceable: invalid alloc id {id.id}"
  let offset_in_alloc := ptr.addr - allocation.addr
  if offset_in_alloc < 0 || offset_in_alloc + len.bytes > allocation.size.bytes then
    return false
  let _ ← (Size.fromBytes offset_in_alloc).unwrapM "BasicMemory.checkPtr: negative offset"
  return true

def store {T : Type} (self : FastBasicMem T)
    (ptr : ThinPointer (BasicProvenance Unit))
    (bytes : SpecList (AbstractByte (BasicProvenance Unit)))
    (align : Align) : ResultPanicM (FastBasicMem T) := do
  if !(align.isAligned ptr.addr) then
    throwUb "store to a misaligned pointer"
  let size ← liftM ((Size.fromBytes bytes.len).unwrapM "BasicMemory.store: negative bytes length")
  let some (id, _, offset) ← self.checkPtr ptr size
    | return self
  let some allocation := self.liveAllocs[id]?
    | liftM (specPanic s!"FastBasicMem.store: missing alloc id {id.id}")
  let { data := initData, addr, align := aAlign, kind } := allocation
  -- Erase `id` before mutating `data` so RC = 1 allows in-place Array updates.
  let mapWithout := self.liveAllocs.erase id
  let offNat := offset.bytesNat
  if offNat + bytes.length > initData.size then
    liftM (specPanic "FastBasicMem.store: subslice out of bounds")
  let mut data := initData
  let mut i : Nat := 0
  for b in bytes do
    data := data.set! (offNat + i) b
    i := i + 1
  let allocation' : FastAllocation := { data, addr, align := aAlign, kind }
  return { self with liveAllocs := mapWithout.insert id allocation' }

def load {T : Type} (self : FastBasicMem T)
    (ptr : ThinPointer (BasicProvenance Unit))
    (len : Size) (align : Align) :
    ResultPanicM (SpecList (AbstractByte (BasicProvenance Unit)) × FastBasicMem T) := do
  if !(align.isAligned ptr.addr) then
    throwUb "load from a misaligned pointer"
  let some (id, _, offset) ← self.checkPtr ptr len
    | return ([], self)
  let some allocation := self.liveAllocs[id]?
    | liftM (specPanic s!"FastBasicMem.load: missing alloc id {id.id}")
  let offNat := offset.bytesNat
  let lenNat := len.bytesNat
  if offNat + lenNat > allocation.data.size then
    liftM (specPanic "FastBasicMem.load: subslice out of bounds")
  let mut slice : List (AbstractByte (BasicProvenance Unit)) := []
  let mut i : Nat := lenNat
  while i > 0 do
    i := i - 1
    slice := (allocation.data[offNat + i]?.getD .Uninit) :: slice
  return (slice, self)

def leakCheck {T : Type} (self : FastBasicMem T) : ResultPanicM Unit := do
  for (_, allocation) in self.liveAllocs.toList do
    match allocation.kind with
    | .Heap => throwMemoryLeak
    | .Global | .Function | .Stack | .VTable => pure ()

end FastBasicMem

instance {T : Type} [Target T] : Memory (FastBasicMem T) where
  T := T
  Provenance := BasicProvenance Unit
  FrameExtra := Unit
  Params := Unit
  allocId := Prod.fst
  new _ := FastBasicMem.new
  allocate m kind size align := m.allocate kind size align
  deallocate m ptr kind size align := m.deallocate ptr kind size align
  store m ptr bytes align := m.store ptr bytes align
  load m ptr len align := m.load ptr len align
  is_dereferenceable m ptr len := m.isDereferenceable ptr len
  dereferenceable m ptr len := do
    let _ ← m.checkPtr ptr len
    pure ()
  new_call := ()
  leak_check m := m.leakCheck

end MiniRust
