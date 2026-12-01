import MiniRustSpec.Lang.Step.Intrinsics

namespace MiniRust

open Specr

namespace GlobalEnv

/-- De-initialize a place being passed in-place as call return destination or argument (`spec/lang/step/terminators.md`). -/
def prepareForInplacePassing {M : Type} [inst : Memory M] (_self : GlobalEnv M)
    (mem : ConcurrentMemory M) (place : Place inst.Provenance) (ty : Ty) :
    ResultPanicM (ConcurrentMemory M) := do
  let lay ← liftM (ty.layout inst.T)
  let sz ← liftM (lay.expectSize "WF ensures arguments and return types are sized")
  let al ← liftM (lay.expectAlign "WF ensures arguments and return types are sized")
  mem.deinit place.ptr.thin_pointer sz al

end GlobalEnv

/-- Deallocate all live locals of `frame` and notify `Memory.end_call` (`spec/lang/step/terminators.md`). -/
def StackFrame.teardownLocals {M : Type} [inst : Memory M]
    (frame : StackFrame M) (mem0 : ConcurrentMemory M) : ResultPanicM (ConcurrentMemory M) := do
  let mut fr := frame
  let mut mem := mem0
  for loc in frame.locals.keys do
    (fr, mem) ← fr.storageDead mem loc
  mem.endCall fr.extra

/-- Wake all threads blocked on joining `finished`. -/
def wakeJoinersAux {M : Type} [Memory M] (finished : ThreadId) :
    List (Thread M) → List (Thread M)
  | [] => []
  | t :: ts =>
    if t.state == .BlockedOnJoin finished then
      { t with state := .Enabled } :: wakeJoinersAux finished ts
    else
      t :: wakeJoinersAux finished ts

namespace ThreadExec

def prepareForInplacePassing {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M)
    (place : Place inst.Provenance) (ty : Ty) : ResultPanicM (ThreadExec M) := do
  let mem' ← env.prepareForInplacePassing self.mem place ty
  return { self with mem := mem' }

def evalArgument {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M)
    (val : ArgumentExpr) : ResultPanicM ((Value inst.Provenance × Ty) × ThreadExec M) := do
  match val with
  | .ByValue value => self.evalValue env value
  | .InPlace placeExpr =>
    let ((place, ty), self1) ← self.evalPlace env placeExpr
    let (value, self2) ← self1.placeLoad env place ty
    let self3 ← self2.prepareForInplacePassing env place ty
    return ((value, ty), self3)

def evalCall {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M)
    (callee : Function) (caller_conv : CallingConvention)
    (arguments : SpecList (Value inst.Provenance × Ty))
    (caller_ret : Place inst.Provenance × Ty)
    (next_block unwind_block : Option BbName) :
    NdResultM inst.Provenance (ThreadExec M) := do
  let (caller_ret_place, caller_ret_ty) := caller_ret
  let stack_pop_action : StackPopAction inst.Provenance :=
    .BackToCaller next_block unwind_block caller_ret_place.ptr.thin_pointer
  let (frame, mem1) ← env.createFrame self.mem callee stack_pop_action caller_conv caller_ret_ty arguments
  let self1 : ThreadExec M := { self with mem := mem1 }
  let ((), self2) ← self1.mutateCurStack (m := NdResultM inst.Provenance) fun stack =>
    pure ((), SpecList.push stack frame)
  return self2

/-- Evaluate a basic-block `Terminator` on a single `ThreadExec M` (`spec/lang/step/terminators.md`). -/
def evalTerminator {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M)
    (terminator : Terminator) : ThreadStepM M (ThreadExec M) := do
  match terminator with
  | .Goto block_name =>
    liftM (self.jumpToBlock block_name)
  | .Switch value cases fallback =>
    let ((val, _), self1) ← liftM (self.evalValue env value)
    let .Int v := val
      | liftM (specPanic "switch on a non-integer")
    let next := (cases.get v).getD fallback
    liftM (self1.jumpToBlock next)
  | .Unreachable =>
    throwUb "reached unreachable code"
  | .Call callee caller_conv arguments ret_expr next_block unwind_block =>
    let ((ret_place, ret_ty), self1) ← liftM (self.evalPlace env ret_expr)
    let self2 ← liftM (self1.prepareForInplacePassing env ret_place ret_ty)
    let ((callee_val, _), self3) ← liftM (self2.evalValue env callee)
    let callee_fn ← liftM (env.fnFromPtr callee_val)
    let (evalArgs, self4) ← liftM (SpecList.mapStateM arguments self3 fun arg ex => ex.evalArgument env arg)
    liftSpec (self4.evalCall env callee_fn caller_conv evalArgs (ret_place, ret_ty) next_block unwind_block)
  | .Return =>
    let (frame, self1) ← self.mutateCurStack (m := ThreadStepM M) fun stack => do
      let (popped, rest) := SpecList.pop stack
      let fr ← liftM (popped.unwrapM "evalTerminator Return: empty stack")
      pure (fr, rest)
    let callee_ty ← liftM (frame.func.locals.indexAtM frame.func.ret)
    let callee_lay ← liftM (callee_ty.layout inst.T)
    let align ← liftM (callee_lay.expectAlign "the return value is a local and thus sized")
    let ret_local_ptr ← liftM (frame.locals.indexAtM frame.func.ret)
    let (ret_val, self2) ← liftM (self1.typedLoad env ret_local_ptr callee_ty align .None)
    let mem3 ← liftM (frame.teardownLocals self2.mem)
    let self3 : ThreadExec M := { self2 with mem := mem3 }
    match frame.stack_pop_action with
    | .BottomOfStack =>
      triggerConc .finishBottomFrame
      liftM (assertM (SpecList.len self3.thread.stack == 0) "terminateActiveThread: non-empty stack")
      return { self3 with thread := { self3.thread with state := .Terminated } }
    | .BackToCaller next_block _ caller_ret_ptr =>
      liftM (assertM (!self3.thread.stack.isEmpty) "evalTerminator Return: empty caller stack")
      let self4 ← liftM (self3.typedStore env caller_ret_ptr ret_val callee_ty align .None)
      match next_block with
      | some nb => liftM (self4.jumpToBlock nb)
      | none => throwUb "return from a function where caller did not specify next block"
  | .StartUnwind unwind_payload unwind_block =>
    let ((payloadVal, payloadTy), self1) ← liftM (self.evalValue env unwind_payload)
    let (.Ptr payloadPtr, .Ptr (.Raw .None)) := (payloadVal, payloadTy)
      | liftM (specPanic "StartUnwind: the unwind payload is not a raw pointer")
    let self2 : ThreadExec M := {
      self1 with
        thread := { self1.thread with unwind_payloads := SpecList.push self1.thread.unwind_payloads payloadPtr.thin_pointer }
    }
    liftM (self2.jumpToBlock unwind_block)
  | .StopUnwind block_name =>
    let (popped, rest) := SpecList.pop self.thread.unwind_payloads
    match popped with
    | none => throwUb "StopUnwind: the payload stack is empty"
    | some _ =>
      let self1 : ThreadExec M := { self with thread := { self.thread with unwind_payloads := rest } }
      liftM (self1.jumpToBlock block_name)
  | .ResumeUnwind =>
    let (frame, self1) ← self.mutateCurStack (m := ThreadStepM M) fun stack => do
      let (popped, rest) := SpecList.pop stack
      let fr ← liftM (popped.unwrapM "evalTerminator ResumeUnwind: empty stack")
      pure (fr, rest)
    let mem2 ← liftM (frame.teardownLocals self1.mem)
    let self2 : ThreadExec M := { self1 with mem := mem2 }
    match frame.stack_pop_action with
    | .BottomOfStack =>
      throwUb "the function at the bottom of the stack must not unwind"
    | .BackToCaller _ unwind_block _ =>
      match unwind_block with
      | some ub => liftM (self2.jumpToBlock ub)
      | none => throwUb "unwinding from a function where the caller did not specify an unwind_block"
  | .Intrinsic intrinsic arguments ret_expr next_block =>
    let ((ret_place, ret_ty), self1) ← liftM (self.evalPlace env ret_expr)
    let (evalArgs, self2) ← liftM (SpecList.mapStateM arguments self1 fun arg ex => ex.evalValue env arg)
    let (value, self3) ← self2.evalIntrinsic env intrinsic evalArgs ret_ty
    let self4 ← liftM (self3.placeStore env ret_place value ret_ty)
    match next_block with
    | some nb => liftM (self4.jumpToBlock nb)
    | none => throwUb "return from an intrinsic where caller did not specify next block"

/-- Execute one single-threaded small step (either the next statement or the terminator)
on `ThreadExec M`, emitting algebraic `ConcSig M` events for any concurrency interactions. -/
def step {M : Type} [inst : Memory M] (self : ThreadExec M) (env : GlobalEnv M) :
    ThreadStepM M (ThreadExec M) := do
  let frame ← liftM self.curFrame
  let block ← liftM (frame.func.blocks.indexAtM frame.next_block)
  if frame.next_stmt == SpecList.len block.statements then
    self.evalTerminator env block.terminator
  else do
    let stmt ← liftM (SpecList.indexAtM block.statements frame.next_stmt)
    let self1 ← liftSpec (self.evalStatement env stmt)
    let ((), self2) ← liftM <| self1.mutateCurFrame (m := PanicM) fun fr mem =>
      pure ((), { fr with next_stmt := fr.next_stmt + 1 }, mem)
    return self2

end ThreadExec

namespace Machine

/-- Jump the active frame's program counter to the start of `block` (`spec/lang/step/terminators.md`). -/
def jumpToBlock {M : Type} [inst : Memory M] (self : Machine M) (block : BbName) :
    NdResultM inst.Provenance (Machine M) := do
  let ((), self1) ← self.mutateCurFrame (m := NdResultM inst.Provenance) fun frame mem =>
    pure ((), frame.jumpToBlock block, mem)
  return self1

/-- De-initialize a place being passed in-place as call return destination or argument (`spec/lang/step/terminators.md`). -/
def prepareForInplacePassing {M : Type} [inst : Memory M] (self : Machine M)
    (place : Place inst.Provenance) (ty : Ty) : ResultPanicM (Machine M) := do
  let mem' ← self.toGlobalEnv.prepareForInplacePassing self.mem place ty
  return { self with mem := mem' }

/-- Evaluate a single `ArgumentExpr` (`spec/lang/step/terminators.md`). -/
def evalArgument {M : Type} [inst : Memory M] (self : Machine M)
    (val : ArgumentExpr) : ResultPanicM ((Value inst.Provenance × Ty) × Machine M) := do
  match val with
  | .ByValue value => self.evalValue value
  | .InPlace placeExpr =>
    let ((place, ty), self1) ← self.evalPlace placeExpr
    let (value, self2) ← self1.placeLoad place ty
    let self3 ← self2.prepareForInplacePassing place ty
    return ((value, ty), self3)

/-- Push a new frame for `callee` and record its caller return/unwind targets (`spec/lang/step/terminators.md`). -/
def evalCall {M : Type} [inst : Memory M] (self : Machine M)
    (callee : Function) (caller_conv : CallingConvention)
    (arguments : SpecList (Value inst.Provenance × Ty))
    (caller_ret : Place inst.Provenance × Ty)
    (next_block unwind_block : Option BbName) :
    NdResultM inst.Provenance (Machine M) := do
  let (caller_ret_place, caller_ret_ty) := caller_ret
  let stack_pop_action : StackPopAction inst.Provenance :=
    .BackToCaller next_block unwind_block caller_ret_place.ptr.thin_pointer
  let (frame, self1) ← self.createFrame callee stack_pop_action caller_conv caller_ret_ty arguments
  let ((), self2) ← self1.mutateCurStack (m := NdResultM inst.Provenance) fun stack =>
    pure ((), SpecList.push stack frame)
  return self2

/-- Terminate the active thread on return from its bottom stack frame (`spec/lang/step/terminators.md`). -/
def terminateActiveThread {M : Type} [inst : Memory M] (self : Machine M) :
    NdResultM inst.Provenance (Machine M) := do
  let active := self.active_thread
  if active == 0 then
    throwUb "the start function must not return"
  let ((), threads1) ← SpecList.mutateAtM (m := NdResultM inst.Provenance) self.threads active fun thread => do
    liftM (assertM (SpecList.len thread.stack == 0) "terminateActiveThread: non-empty stack")
    pure ((), { thread with state := .Terminated })
  let threads2 := wakeJoinersAux active threads1
  return { self with threads := threads2 }

/-- Evaluate a basic-block `Terminator` (`spec/lang/step/terminators.md`). -/
def evalTerminator {M : Type} [inst : Memory M] (self : Machine M) (terminator : Terminator) :
    NdResultM inst.Provenance (Machine M) := do
  match terminator with
  | .Goto block_name =>
    self.jumpToBlock block_name
  | .Switch value cases fallback =>
    let ((val, _), self1) ← liftM (self.evalValue value)
    let .Int v := val
      | liftM (specPanic "switch on a non-integer")
    let next := (cases.get v).getD fallback
    self1.jumpToBlock next
  | .Unreachable =>
    throwUb "reached unreachable code"
  | .Call callee caller_conv arguments ret_expr next_block unwind_block =>
    let ((ret_place, ret_ty), self1) ← liftM (self.evalPlace ret_expr)
    let self2 ← liftM (self1.prepareForInplacePassing ret_place ret_ty)
    let ((callee_val, _), self3) ← liftM (self2.evalValue callee)
    let callee_fn ← liftM (self3.fnFromPtr callee_val)
    let (evalArgs, self4) ← liftM (SpecList.mapStateM arguments self3 fun arg m => m.evalArgument arg)
    self4.evalCall callee_fn caller_conv evalArgs (ret_place, ret_ty) next_block unwind_block
  | .Return =>
    let (frame, self1) ← self.mutateCurStack (m := NdResultM inst.Provenance) fun stack => do
      let (popped, rest) := SpecList.pop stack
      let fr ← liftM (popped.unwrapM "evalTerminator Return: empty stack")
      pure (fr, rest)
    let callee_ty ← liftM (frame.func.locals.indexAtM frame.func.ret)
    let callee_lay ← liftM (callee_ty.layout inst.T)
    let align ← liftM (callee_lay.expectAlign "the return value is a local and thus sized")
    let ret_local_ptr ← liftM (frame.locals.indexAtM frame.func.ret)
    let (ret_val, self2) ← liftM (self1.typedLoad ret_local_ptr callee_ty align .None)
    let mem ← liftM (frame.teardownLocals self2.mem)
    let self3 : Machine M := { self2 with mem := mem }
    match frame.stack_pop_action with
    | .BottomOfStack =>
      self3.terminateActiveThread
    | .BackToCaller next_block _ caller_ret_ptr =>
      let curT ← liftM self3.activeThread
      liftM (assertM (!curT.stack.isEmpty) "evalTerminator Return: empty caller stack")
      let self4 ← liftM (self3.typedStore caller_ret_ptr ret_val callee_ty align .None)
      match next_block with
      | some nb => self4.jumpToBlock nb
      | none => throwUb "return from a function where caller did not specify next block"
  | .StartUnwind unwind_payload unwind_block =>
    let ((payloadVal, payloadTy), self1) ← liftM (self.evalValue unwind_payload)
    let (.Ptr payloadPtr, .Ptr (.Raw .None)) := (payloadVal, payloadTy)
      | liftM (specPanic "StartUnwind: the unwind payload is not a raw pointer")
    let ((), self2) ← self1.mutateActiveThread (m := NdResultM inst.Provenance) fun thread =>
      pure ((), { thread with unwind_payloads := SpecList.push thread.unwind_payloads payloadPtr.thin_pointer })
    self2.jumpToBlock unwind_block
  | .StopUnwind block_name =>
    let ((), self1) ← self.mutateActiveThread (m := NdResultM inst.Provenance) fun thread => do
      let (popped, rest) := SpecList.pop thread.unwind_payloads
      match popped with
      | none => throwUb "StopUnwind: the payload stack is empty"
      | some _ => pure ((), { thread with unwind_payloads := rest })
    self1.jumpToBlock block_name
  | .ResumeUnwind =>
    let (frame, self1) ← self.mutateCurStack (m := NdResultM inst.Provenance) fun stack => do
      let (popped, rest) := SpecList.pop stack
      let fr ← liftM (popped.unwrapM "evalTerminator ResumeUnwind: empty stack")
      pure (fr, rest)
    let mem ← liftM (frame.teardownLocals self1.mem)
    let self2 : Machine M := { self1 with mem := mem }
    match frame.stack_pop_action with
    | .BottomOfStack =>
      throwUb "the function at the bottom of the stack must not unwind"
    | .BackToCaller _ unwind_block _ =>
      match unwind_block with
      | some ub => self2.jumpToBlock ub
      | none => throwUb "unwinding from a function where the caller did not specify an unwind_block"
  | .Intrinsic intrinsic arguments ret_expr next_block =>
    let ((ret_place, ret_ty), self1) ← liftM (self.evalPlace ret_expr)
    let (evalArgs, self2) ← liftM (SpecList.mapStateM arguments self1 fun arg m => m.evalValue arg)
    let (value, self3) ← self2.evalIntrinsic intrinsic evalArgs ret_ty
    let self4 ← liftM (self3.placeStore ret_place value ret_ty)
    match next_block with
    | some nb => self4.jumpToBlock nb
    | none => throwUb "return from an intrinsic where caller did not specify next block"

end Machine

end MiniRust
