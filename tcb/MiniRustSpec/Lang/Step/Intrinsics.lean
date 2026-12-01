import MiniRustSpec.Lang.Step.Statements
import MiniRustSpec.Lang.Step.Locks

namespace MiniRust

open Specr

mutual
  /-- Check whether two types have compatible ABIs in function calls (`spec/lang/step/terminators.md`). -/
  def checkAbiCompatibility (caller callee : Ty) : PanicM Bool := do
    match caller, callee with
    | .PatternedPrim caller_ty _, callee' => checkAbiCompatibility caller_ty callee'
    | caller', .PatternedPrim callee_ty _ => checkAbiCompatibility caller' callee_ty
    | .Int caller_int, .Int callee_int => return caller_int == callee_int
    | .Bool, .Bool => return true
    | .Ptr caller_ptr, .Ptr callee_ptr => return caller_ptr.metaKind == callee_ptr.metaKind
    | .Tuple cFields cHead cUnsized, .Tuple kFields kHead kUnsized =>
      let (caller_size, caller_align) := cHead.headSizeAndAlign
      let (callee_size, callee_align) := kHead.headSizeAndAlign
      assertM cUnsized.isNone "wf ensures all arugments are sized"
      assertM kUnsized.isNone "wf ensures all arugments are sized"
      if cFields.length != kFields.length then
        return false
      let fieldsOk ← checkFieldsAbi cFields kFields
      return fieldsOk && caller_size == callee_size && caller_align == callee_align
    | .Array cElem cCount, .Array kElem kCount =>
      let elemOk ← checkAbiCompatibility cElem kElem
      return elemOk && cCount == kCount
    | .Union cFields cChunks cSize cAlign, .Union kFields kChunks kSize kAlign =>
      if cFields.length != kFields.length then
        return false
      let fieldsOk ← checkFieldsAbi cFields kFields
      return fieldsOk && cChunks == kChunks && cSize == kSize && cAlign == kAlign
    | .Enum ⟨cEntries⟩ cDiscTy cDisc cSize cAlign, .Enum ⟨kEntries⟩ kDiscTy kDisc kSize kAlign =>
      if cEntries.length != kEntries.length then
        return false
      let varsOk ← checkVariantsAbi cEntries kEntries
      return varsOk && cDisc == kDisc && cDiscTy == kDiscTy && cSize == kSize && cAlign == kAlign
    | _, _ => return false
  termination_by sizeOf caller + sizeOf callee
  decreasing_by all_goals (simp_wf; omega)

  /-- Field-by-field helper for `checkAbiCompatibility`. -/
  def checkFieldsAbi (cFields kFields : List (Offset × Ty)) : PanicM Bool :=
    match cFields, kFields with
    | [], [] => return true
    | (cOff, cTy) :: cRest, (kOff, kTy) :: kRest => do
      if cOff != kOff then
        return false
      let ok ← checkAbiCompatibility cTy kTy
      if !ok then
        return false
      checkFieldsAbi cRest kRest
    | _, _ => return false
  termination_by sizeOf cFields + sizeOf kFields
  decreasing_by all_goals (simp_wf; omega)

  /-- Enum-variant helper for `checkAbiCompatibility`. -/
  def checkVariantsAbi (cEntries kEntries : List (_root_.Int × Variant)) : PanicM Bool :=
    match cEntries with
    | [] => return true
    | (disc, ⟨cVarTy, cVarTagger⟩) :: rest =>
      match h : kEntries.find? (fun (ek, _) => compare ek disc == .eq) with
      | none => return false
      | some (_ek, ⟨kVarTy, kVarTagger⟩) => do
        have _hlt := list_find?_sizeOf_lt (fun (ek, _) => compare ek disc == .eq) kEntries h
        let ok ← checkAbiCompatibility cVarTy kVarTy
        if !(ok && cVarTagger == kVarTagger) then
          return false
        checkVariantsAbi rest kEntries
  termination_by sizeOf cEntries + sizeOf kEntries
  decreasing_by all_goals (try simp only [Prod.mk.sizeOf_spec, Variant.mk.sizeOf_spec] at *; simp_wf; omega)
end

namespace GlobalEnv

/-- Create a new stack frame and verify calling-convention and ABI compatibility (`spec/lang/step/terminators.md`). -/
def createFrame {M : Type} [inst : Memory M] (self : GlobalEnv M) (mem0 : ConcurrentMemory M)
    (func : Function) (stack_pop_action : StackPopAction inst.Provenance)
    (caller_conv : CallingConvention) (caller_ret_ty : Ty)
    (caller_args : SpecList (Value inst.Provenance × Ty)) :
    NdResultM inst.Provenance (StackFrame M × ConcurrentMemory M) := do
  let frame0 : StackFrame M := {
    func := func
    locals := SpecMap.empty
    stack_pop_action := stack_pop_action
    next_block := func.start
    next_stmt := 0
    extra := inst.new_call
  }
  let (frame1, mem1) ← frame0.storageLive mem0 func.ret
  let mut frame := frame1
  let mut mem := mem1
  for arg_local in func.args do
    (frame, mem) ← frame.storageLive mem arg_local
  if caller_conv != func.calling_convention then
    throwUb "call ABI violation: calling conventions are not the same"
  let callee_ret_ty ← liftM (func.locals.indexAtM func.ret)
  let retCompat ← liftM (checkAbiCompatibility caller_ret_ty callee_ret_ty)
  if !retCompat then
    throwUb "call ABI violation: return types are not compatible"
  if SpecList.len func.args != SpecList.len caller_args then
    throwUb "call ABI violation: number of arguments does not agree"
  for (callee_local, (caller_val, caller_ty)) in func.args.zip caller_args do
    let callee_arg_ty ← liftM (func.locals.indexAtM callee_local)
    let argCompat ← liftM (checkAbiCompatibility caller_ty callee_arg_ty)
    if !argCompat then
      throwUb "call ABI violation: argument types are not compatible"
    let caller_lay ← liftM (caller_ty.layout inst.T)
    let align ← liftM (caller_lay.expectAlign "WF ensures function arguments are sized")
    let local_ptr ← liftM (frame.locals.indexAtM callee_local)
    mem ← liftM (ResultPanicM.unwrapM (self.typedStore mem local_ptr caller_val caller_ty align .None))
  return (frame, mem)

/-- Exit the machine after checking for memory leaks (`spec/lang/step/intrinsics.md`). -/
def exit {M : Type} [inst : Memory M] {α : Type} (mem : ConcurrentMemory M) :
    NdResultM inst.Provenance α := do
  liftM mem.leakCheck
  throwMachineStop

/-- Print integer and boolean arguments to `stream` (`spec/lang/step/intrinsics.md`). -/
def evalPrint {Prov : Type} (stream : DynWrite) (arguments : SpecList (Value Prov × Ty)) :
    NdResultM Prov Unit := do
  for (arg, _) in arguments do
    match arg with
    | .Int i => liftM (DynWrite.writeStr (Prov := Prov) stream s!"{i}\n")
    | .Bool b => liftM (DynWrite.writeStr (Prov := Prov) stream (if b then "true\n" else "false\n"))
    | _ => throwUb "unsupported value for printing"

/-- Load raw initialized bytes behind a sized reference for `RawEq` (`spec/lang/step/intrinsics.md`). -/
def loadRawData {M : Type} [inst : Memory M] (mem : ConcurrentMemory M)
    (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) :
    ResultPanicM (SpecList UInt8 × ConcurrentMemory M) := do
  let .Ref _ pointee := ptr_ty
    | throwUb "invalid argument to `RawEq` intrinsic: not a reference"
  let .Sized size align := pointee.layout
    | throwUb "invalid argument to `RawEq` intrinsic: unsized pointee"
  let (bytes, mem') ← mem.load ptr.thin_pointer size align .None
  let some data := bytes.mapM AbstractByte.data
    | throwUb "invalid argument to `RawEq` intrinsic: byte is uninitialized"
  return (data, mem')

/-- Evaluate a thread-independent shared-memory/IO intrinsic (`spec/lang/step/intrinsics.md`). -/
def evalSharedIntrinsic {M : Type} [inst : Memory M]
    (self : GlobalEnv M) (mem : ConcurrentMemory M) (intptrcast : IntPtrCast inst.Provenance)
    (intrinsic : IntrinsicOp) (arguments : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty) :
    NdResultM inst.Provenance (Value inst.Provenance × ConcurrentMemory M × IntPtrCast inst.Provenance) := do
  match intrinsic with
  | .PointerExposeProvenance =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `PointerExposeProvenance` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Ptr { thin_pointer := ptr, metadata := none } := arg0
      | throwUb "invalid argument for `PointerExposeProvenance` intrinsic: not a thin pointer"
    if ret_ty != .Int { signed := .Unsigned, size := Target.ptrSize inst.T } then
      throwUb "invalid return type for `PointerExposeProvenance` intrinsic"
    return (.Int ptr.addr, mem, intptrcast.expose ptr)
  | .PointerWithExposedProvenance =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `PointerWithExposedProvenance` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int addr := arg0
      | throwUb "invalid argument for `PointerWithExposedProvenance` intrinsic: not an integer"
    let .Ptr ret_ptr_ty := ret_ty
      | throwUb "invalid return type for `PointerWithExposedProvenance` intrinsic"
    if ret_ptr_ty.metaKind != .None then
      throwUb "unsized pointee requested for `PointerWithExposedProvenance` intrinsic"
    let ptr ← intptrcast.int2ptr addr
    return (.Ptr (ptr.widen none), mem, intptrcast)
  | .Exit =>
    exit mem
  | .Abort =>
    throwAbort
  | .Assume =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `Assume` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Bool b := arg0
      | throwUb "invalid argument for `Assume` intrinsic: not a Boolean"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Assume` intrinsic"
    if !b then
      throwUb "`Assume` intrinsic called on condition that is violated"
    return (unitValue, mem, intptrcast)
  | .PrintStdout =>
    if ret_ty != unitTy then
      throwUb "invalid return type for `PrintStdout` intrinsic"
    evalPrint self.stdout arguments
    return (unitValue, mem, intptrcast)
  | .PrintStderr =>
    if ret_ty != unitTy then
      throwUb "invalid return type for `PrintStderr` intrinsic"
    evalPrint self.stderr arguments
    return (unitValue, mem, intptrcast)
  | .Allocate =>
    if SpecList.len arguments != 2 then
      throwUb "invalid number of arguments for `Allocate` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int sizeBytes := arg0
      | throwUb "invalid first argument to `Allocate` intrinsic: not an integer"
    let some size := Size.fromBytes sizeBytes
      | throwUb "invalid size for `Allocate` intrinsic: negative size"
    let (arg1, _) ← liftM (SpecList.indexAtM arguments 1)
    let .Int alignBytes := arg1
      | throwUb "invalid second argument to `Allocate` intrinsic: not an integer"
    let some align := Align.fromBytes alignBytes
      | throwUb "invalid alignment for `Allocate` intrinsic: not a power of 2"
    let .Ptr ret_ptr_ty := ret_ty
      | throwUb "invalid return type for `Allocate` intrinsic"
    if ret_ptr_ty.metaKind != .None then
      throwUb "unsized pointee requested for `Allocate` intrinsic"
    let (alloc, mem') ← mem.allocate .Heap size align
    return (.Ptr (alloc.widen none), mem', intptrcast)
  | .Deallocate =>
    if SpecList.len arguments != 3 then
      throwUb "invalid number of arguments for `Deallocate` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Ptr { thin_pointer := ptr, metadata := none } := arg0
      | throwUb "invalid first argument to `Deallocate` intrinsic: not a thin pointer"
    let (arg1, _) ← liftM (SpecList.indexAtM arguments 1)
    let .Int sizeBytes := arg1
      | throwUb "invalid second argument to `Deallocate` intrinsic: not an integer"
    let some size := Size.fromBytes sizeBytes
      | throwUb "invalid size for `Deallocate` intrinsic: negative size"
    let (arg2, _) ← liftM (SpecList.indexAtM arguments 2)
    let .Int alignBytes := arg2
      | throwUb "invalid third argument to `Deallocate` intrinsic: not an integer"
    let some align := Align.fromBytes alignBytes
      | throwUb "invalid alignment for `Deallocate` intrinsic: not a power of 2"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Deallocate` intrinsic"
    let mem' ← liftM (mem.deallocate ptr .Heap size align)
    return (unitValue, mem', intptrcast)
  | .RawEq =>
    if SpecList.len arguments != 2 then
      throwUb "invalid number of arguments for `RawEq` intrinsic"
    if ret_ty != .Bool then
      throwUb "invalid return type for `RawEq` intrinsic"
    let (leftVal, l_ty) ← liftM (SpecList.indexAtM arguments 0)
    let (rightVal, r_ty) ← liftM (SpecList.indexAtM arguments 1)
    if l_ty != r_ty then
      throwUb "invalid arguments to `RawEq` intrinsic: types of arguments are not identical"
    let .Ptr leftPtr := leftVal
      | throwUb "invalid first argument to `RawEq` intrinsic: not a pointer"
    let .Ptr rightPtr := rightVal
      | throwUb "invalid second argument to `RawEq` intrinsic: not a pointer"
    let .Ptr l_ptr_ty := l_ty
      | throwUb "invalid argument type to `RawEq` intrinsic: not a pointer"
    let (left_data, mem1) ← liftM (loadRawData mem leftPtr l_ptr_ty)
    let (right_data, mem2) ← liftM (loadRawData mem1 rightPtr l_ptr_ty)
    return (.Bool (left_data == right_data), mem2, intptrcast)
  | .AtomicStore =>
    if SpecList.len arguments != 2 then
      throwUb "invalid number of arguments for `AtomicStore` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Ptr { thin_pointer := ptr, metadata := none } := arg0
      | throwUb "invalid first argument to `AtomicStore` intrinsic: not a thin pointer"
    let (val, ty) ← liftM (SpecList.indexAtM arguments 1)
    let lay ← liftM (ty.layout inst.T)
    let .Sized size _ := lay
      | throwUb "invalid second argument to `AtomicStore` intrinsic: unsized type"
    let some align := Align.fromBytes size.bytes
      | throwUb "invalid second argument to `AtomicStore` intrinsic: size not power of two"
    if size > Target.maxAtomicSize inst.T then
      throwUb "invalid second argument to `AtomicStore` intrinsic: size too big"
    if ret_ty != unitTy then
      throwUb "invalid return type for `AtomicStore` intrinsic"
    let mem1 ← liftM (self.typedStore mem ptr val ty align .Atomic)
    return (unitValue, mem1, intptrcast)
  | .AtomicLoad =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `AtomicLoad` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Ptr { thin_pointer := ptr, metadata := none } := arg0
      | throwUb "invalid first argument to `AtomicLoad` intrinsic: not a thin pointer"
    let lay ← liftM (ret_ty.layout inst.T)
    let size ← liftM (lay.expectSize "WF ensures intrinsic return types are sized")
    let some align := Align.fromBytes size.bytes
      | throwUb "invalid return type for `AtomicLoad` intrinsic: size not power of two"
    if size > Target.maxAtomicSize inst.T then
      throwUb "invalid return type for `AtomicLoad` intrinsic: size too big"
    let (val, mem1) ← liftM (self.typedLoad mem ptr ret_ty align .Atomic)
    return (val, mem1, intptrcast)
  | .AtomicCompareExchange =>
    if SpecList.len arguments != 3 then
      throwUb "invalid number of arguments for `AtomicCompareExchange` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Ptr { thin_pointer := ptr, metadata := none } := arg0
      | throwUb "invalid first argument to `AtomicCompareExchange` intrinsic: not a thin pointer"
    let (current, curr_ty) ← liftM (SpecList.indexAtM arguments 1)
    if curr_ty != ret_ty then
      throwUb "invalid second argument to `AtomicCompareExchange` intrinsic: not same type as return value"
    let (next, next_ty) ← liftM (SpecList.indexAtM arguments 2)
    if next_ty != ret_ty then
      throwUb "invalid third argument to `AtomicCompareExchange` intrinsic: not same type as return value"
    let .Int _ := ret_ty
      | throwUb "invalid return type for `Intrinis::AtomicCompareExchange`: only works with integers"
    let lay ← liftM (ret_ty.layout inst.T)
    let size ← liftM (lay.expectSize "`ret_ty` is an integer")
    let align ← liftM ((Align.fromBytes size.bytes).unwrapM "AtomicCompareExchange: non-power-of-two integer")
    if size > Target.maxAtomicSize inst.T then
      throwUb "invalid return type for `AtomicCompareExchange` intrinsic: size too big"
    let (before, mem1) ← liftM (self.typedLoad mem ptr ret_ty align .Atomic)
    let mem2 ← if current == before then
      liftM (self.typedStore mem1 ptr next ret_ty align .Atomic)
    else
      pure mem1
    return (before, mem2, intptrcast)
  | .AtomicFetchAndOp op =>
    if SpecList.len arguments != 2 then
      throwUb "invalid number of arguments for `AtomicFetchAndOp` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Ptr { thin_pointer := ptr, metadata := none } := arg0
      | throwUb "invalid first argument to `AtomicFetchAndOp` intrinsic: not a thin pointer"
    let (other, other_ty) ← liftM (SpecList.indexAtM arguments 1)
    if other_ty != ret_ty then
      throwUb "invalid second argument to `AtomicFetchAndOp` intrinsic: not same type as return value"
    let .Int int_ty := ret_ty
      | throwUb "invalid return type for `AtomicFetchAndOp` intrinsic: only works with integers"
    let lay ← liftM (ret_ty.layout inst.T)
    let size ← liftM (lay.expectSize "`ret_ty` is an integer")
    let align ← liftM ((Align.fromBytes size.bytes).unwrapM "AtomicFetchAndOp: non-power-of-two integer")
    if size > Target.maxAtomicSize inst.T then
      throwUb "invalid return type for `AtomicFetchAndOp` intrinsic: size too big"
    let (previous, mem1) ← liftM (self.typedLoad mem ptr ret_ty align .Atomic)
    let .Int other_int := other | liftM (specPanic "AtomicFetchAndOp: non-integer other")
    let .Int previous_int := previous | liftM (specPanic "AtomicFetchAndOp: non-integer previous")
    let next_int ← liftM (evalIntBinOp op previous_int other_int int_ty)
    let next : Value inst.Provenance := .Int next_int
    let mem2 ← liftM (self.typedStore mem1 ptr next ret_ty align .Atomic)
    return (previous, mem2, intptrcast)
  | .Lock _ | .Spawn | .Join | .GetUnwindPayload =>
    liftM (specPanic "evalSharedIntrinsic called on thread/concurrency intrinsic")

end GlobalEnv

namespace ThreadExec

/-- Evaluate an intrinsic on a single `ThreadExec M`, emitting algebraic `ConcSig` events
for locks, thread spawn, and join (`spec/lang/step/intrinsics.md`, `spec/lang/step/locks.md`). -/
def evalIntrinsic {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M)
    (intrinsic : IntrinsicOp) (arguments : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty) :
    ThreadStepM M (Value inst.Provenance × ThreadExec M) := do
  match intrinsic with
  | .Lock .Create =>
    if !arguments.isEmpty then
      throwUb "invalid number of arguments for `Create` lock intrinsic"
    let .Int _ := ret_ty
      | throwUb "invalid return type for `Create` lock intrinsic"
    let lock_id ← triggerConc .lockCreate
    return (.Int lock_id, self)
  | .Lock .Acquire =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `Acquire` lock intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int lock_id := arg0
      | throwUb "invalid first argument to `Acquire` lock intrinsic"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Acquire` lock intrinsic"
    let acquired ← triggerConc (.lockAcquire lock_id)
    let self1 :=
      if acquired then self
      else { self with thread := { self.thread with state := .BlockedOnLock lock_id } }
    return (unitValue, self1)
  | .Lock .Release =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `Release` lock intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int lock_id := arg0
      | throwUb "invalid first argument to `Release` lock intrinsic"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Release` lock intrinsic"
    triggerConc (.lockRelease lock_id)
    return (unitValue, self)
  | .Spawn =>
    if SpecList.len arguments != 2 then
      throwUb "invalid number of arguments for `Spawn` intrinsic"
    let (fn_ptr, _) ← liftM (SpecList.indexAtM arguments 0)
    let func ← liftM (env.fnFromPtr fn_ptr)
    let (data_ptr, data_ptr_ty) ← liftM (SpecList.indexAtM arguments 1)
    let .Ptr _ := data_ptr_ty
      | throwUb "invalid second argument to `Spawn` intrinsic: not a pointer"
    let .Int _ := ret_ty
      | throwUb "invalid return type for `Spawn` intrinsic"
    let (init_frame, mem1) ←
      liftSpec (env.createFrame self.mem func .BottomOfStack .C unitTy [(data_ptr, data_ptr_ty)])
    let thread_id ← triggerConc (.spawn init_frame)
    return (.Int thread_id, { self with mem := mem1 })
  | .Join =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `Join` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int thread_id := arg0
      | throwUb "invalid first argument to `Join` intrinsic: not an integer"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Join` intrinsic"
    let done ← triggerConc (.join thread_id)
    let self1 :=
      if done then self
      else { self with thread := { self.thread with state := .BlockedOnJoin thread_id } }
    return (unitValue, self1)
  | .GetUnwindPayload =>
    if !arguments.isEmpty then
      throwUb "invalid number of arguments for `GetUnwindPayload` intrinsic"
    let .Ptr ret_ptr_ty := ret_ty
      | throwUb "invalid return type for `GetUnwindPayload` intrinsic"
    if ret_ptr_ty.metaKind != .None then
      throwUb "invalid return type for `GetUnwindPayload` intrinsic"
    let some thin_pointer := SpecList.last self.thread.unwind_payloads
      | throwUb "GetUnwindPayload: the payload stack is empty"
    return (.Ptr (thin_pointer.widen none), self)
  | other =>
    let (val, mem', cast') ← liftSpec (env.evalSharedIntrinsic self.mem self.intptrcast other arguments ret_ty)
    return (val, { self with mem := mem', intptrcast := cast' })

end ThreadExec

namespace Machine

/-- Create a new stack frame and verify calling-convention and ABI compatibility (`spec/lang/step/terminators.md`). -/
def createFrame {M : Type} [inst : Memory M] (self : Machine M)
    (func : Function) (stack_pop_action : StackPopAction inst.Provenance)
    (caller_conv : CallingConvention) (caller_ret_ty : Ty)
    (caller_args : SpecList (Value inst.Provenance × Ty)) :
    NdResultM inst.Provenance (StackFrame M × Machine M) := do
  let (frame, mem') ←
    self.toGlobalEnv.createFrame self.mem func stack_pop_action caller_conv caller_ret_ty caller_args
  return (frame, { self with mem := mem' })

/-- Create a new thread executing `func` with `args` at the bottom of its stack (`spec/lang/machine.md`). -/
def newThread {M : Type} [inst : Memory M] (self : Machine M)
    (func : Function) (args : SpecList (Value inst.Provenance × Ty)) :
    NdResultM inst.Provenance (ThreadId × Machine M) := do
  let (init_frame, self1) ← self.createFrame func .BottomOfStack .C unitTy args
  let thread : Thread M := {
    stack := [init_frame]
    state := .Enabled
    unwind_payloads := []
  }
  let thread_id : ThreadId := SpecList.len self1.threads
  return (thread_id, {
    self1 with
      threads := SpecList.push self1.threads thread
      pending := SpecList.push self1.pending none
  })

/-- Exit the machine after checking for memory leaks (`spec/lang/step/intrinsics.md`). -/
def exit {M : Type} [inst : Memory M] {α : Type} (self : Machine M) :
    NdResultM inst.Provenance α :=
  GlobalEnv.exit self.mem

/-- Print integer and boolean arguments to `stream` (`spec/lang/step/intrinsics.md`). -/
def evalPrint {M : Type} [inst : Memory M] (self : Machine M)
    (stream : DynWrite) (arguments : SpecList (Value inst.Provenance × Ty)) :
    NdResultM inst.Provenance (Machine M) := do
  GlobalEnv.evalPrint stream arguments
  return self

/-- Spawn a new thread (`spec/lang/step/intrinsics.md`). -/
def spawn {M : Type} [inst : Memory M] (self : Machine M)
    (func : Function) (data_pointer : Value inst.Provenance) (data_ptr_ty : Ty) :
    NdResultM inst.Provenance (ThreadId × Machine M) :=
  self.newThread func [(data_pointer, data_ptr_ty)]

/-- Join `thread_id`, blocking the active thread unless already terminated (`spec/lang/step/intrinsics.md`). -/
def join {M : Type} [inst : Memory M] (self : Machine M) (thread_id : ThreadId) :
    NdResultM inst.Provenance (Machine M) := do
  let some thread := SpecList.get? self.threads thread_id
    | throwUb "`Join` intrinsic: join non existing thread"
  match thread.state with
  | .Terminated => return self
  | _ =>
    let ((), self1) ← self.mutateActiveThread (m := NdResultM inst.Provenance) fun t =>
      pure ((), { t with state := .BlockedOnJoin thread_id })
    return self1

/-- Load raw initialized bytes behind a sized reference for `RawEq` (`spec/lang/step/intrinsics.md`). -/
def loadRawData {M : Type} [inst : Memory M] (self : Machine M)
    (ptr : Pointer inst.Provenance) (ptr_ty : PtrType) :
    ResultPanicM (SpecList UInt8 × Machine M) := do
  let (data, mem') ← GlobalEnv.loadRawData self.mem ptr ptr_ty
  return (data, { self with mem := mem' })

/-- Evaluate a machine intrinsic (`spec/lang/step/intrinsics.md`, `spec/lang/step/locks.md`). -/
def evalIntrinsic {M : Type} [inst : Memory M] (self : Machine M)
    (intrinsic : IntrinsicOp) (arguments : SpecList (Value inst.Provenance × Ty)) (ret_ty : Ty) :
    NdResultM inst.Provenance (Value inst.Provenance × Machine M) := do
  match intrinsic with
  | .Lock .Create =>
    if !arguments.isEmpty then
      throwUb "invalid number of arguments for `Create` lock intrinsic"
    let .Int _ := ret_ty
      | throwUb "invalid return type for `Create` lock intrinsic"
    let (lock_id, self1) := self.lockCreate
    return (.Int lock_id, self1)
  | .Lock .Acquire =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `Acquire` lock intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int lock_id := arg0
      | throwUb "invalid first argument to `Acquire` lock intrinsic"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Acquire` lock intrinsic"
    let self1 ← liftM (self.lockAcquire lock_id)
    return (unitValue, self1)
  | .Lock .Release =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `Release` lock intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int lock_id := arg0
      | throwUb "invalid first argument to `Release` lock intrinsic"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Release` lock intrinsic"
    let self1 ← self.lockRelease lock_id
    return (unitValue, self1)
  | .Spawn =>
    if SpecList.len arguments != 2 then
      throwUb "invalid number of arguments for `Spawn` intrinsic"
    let (fn_ptr, _) ← liftM (SpecList.indexAtM arguments 0)
    let func ← liftM (self.fnFromPtr fn_ptr)
    let (data_ptr, data_ptr_ty) ← liftM (SpecList.indexAtM arguments 1)
    let .Ptr _ := data_ptr_ty
      | throwUb "invalid second argument to `Spawn` intrinsic: not a pointer"
    let .Int _ := ret_ty
      | throwUb "invalid return type for `Spawn` intrinsic"
    let (thread_id, self1) ← self.spawn func data_ptr data_ptr_ty
    return (.Int thread_id, self1)
  | .Join =>
    if SpecList.len arguments != 1 then
      throwUb "invalid number of arguments for `Join` intrinsic"
    let (arg0, _) ← liftM (SpecList.indexAtM arguments 0)
    let .Int thread_id := arg0
      | throwUb "invalid first argument to `Join` intrinsic: not an integer"
    if ret_ty != unitTy then
      throwUb "invalid return type for `Join` intrinsic"
    let self1 ← self.join thread_id
    return (unitValue, self1)
  | .GetUnwindPayload =>
    if !arguments.isEmpty then
      throwUb "invalid number of arguments for `GetUnwindPayload` intrinsic"
    let .Ptr ret_ptr_ty := ret_ty
      | throwUb "invalid return type for `GetUnwindPayload` intrinsic"
    if ret_ptr_ty.metaKind != .None then
      throwUb "invalid return type for `GetUnwindPayload` intrinsic"
    let curT ← liftM self.activeThread
    let some thin_pointer := SpecList.last curT.unwind_payloads
      | throwUb "GetUnwindPayload: the payload stack is empty"
    return (.Ptr (thin_pointer.widen none), self)
  | other =>
    let (val, mem', cast') ←
      self.toGlobalEnv.evalSharedIntrinsic self.mem self.intptrcast other arguments ret_ty
    return (val, { self with mem := mem', intptrcast := cast' })

end Machine

end MiniRust
