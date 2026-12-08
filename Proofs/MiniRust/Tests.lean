import Proofs.MiniRust.Run

namespace MiniRust

open Specr

private def roundTripVal (ty : Ty) (v : Value (BasicProvenance Unit)) : Bool :=
  let res := runPanic do
    let bs ← ty.encode X86_64 v
    OptionT.run (ty.decode X86_64 bs)
  res == .ok (some v)

#guard roundTripVal .Bool (.Bool true)
#guard roundTripVal .Bool (.Bool false)
#guard roundTripVal (.Int IntType.I32) (.Int (-42))
#guard
  let ptr : Pointer (BasicProvenance Unit) := (ThinPointer.mk 0x1234 (some (⟨3⟩, ()))).widen none
  roundTripVal (.Ptr (.Raw .None)) (.Ptr ptr)
#guard
  let align4 : Align := ⟨2⟩ -- 4 bytes
  let tupTy : Ty :=
    .Tuple
      [(Size.ZERO, .Int IntType.I32), (Size.fromBytesConst 4, .Bool)]
      { «end» := Size.fromBytesConst 8, align := align4, packed_align := none }
      none
  roundTripVal tupTy (.Tuple [.Int 7, .Bool true])

private def unitLocal : LocalName := ⟨⟨0⟩⟩
private def bb0 : BbName := ⟨⟨0⟩⟩
private def fn0 : FnName := ⟨⟨0⟩⟩

private def minimalExitBlock : BasicBlock := {
  statements := []
  terminator := .Intrinsic .Exit [] (.Local unitLocal) none
  kind := .Regular
}

/-- Minimal `Function` whose start block immediately exits. -/
def minimalExitMainFn : Function := {
  locals := ⟨[(unitLocal, unitTy)]⟩
  args := []
  ret := unitLocal
  calling_convention := .C
  blocks := ⟨[(bb0, minimalExitBlock)]⟩
  start := bb0
  implicit_writes := false
}

/-- Minimal well-formed MiniRust program whose `start` function immediately invokes `Exit`. -/
def minimalExitProg : Program := {
  functions := ⟨[(fn0, minimalExitMainFn)]⟩
  start := fn0
  globals := SpecMap.empty
  traits := SpecMap.empty
  vtables := SpecMap.empty
}

#guard (runBasicProgramPure X86_64 minimalExitProg 42 100).outcome == .Terminated .MachineStop

private theorem checkAbiCompatibility_unitTy :
    checkAbiCompatibility unitTy unitTy = pure true := by
  dsimp only [unitTy]
  rw [checkAbiCompatibility, checkFieldsAbi]
  rfl

private theorem checkWf_minimalExitProg :
    Program.checkWf (Memory.T (BasicMem X86_64)) minimalExitProg = .ok () := rfl

/-- Kernel-checked static well-formedness proof for `minimalExitProg` on `X86_64`. -/
theorem minimalExitProg_wf : minimalExitProg.Wf X86_64 := by
  decide

private theorem liftPanic_pure {Prov α : Type} (x : α) :
    (liftM (pure x : PanicM α) : NdResultM Prov α) = pure x := rfl

private theorem createFrame_minimalExitMainFn
    (m : Machine (BasicMem X86_64)) :
    Machine.createFrame m minimalExitMainFn .BottomOfStack .C unitTy [] = (do
      let (frame1, mem1) ← StackFrame.storageLive
        { func := minimalExitMainFn
          locals := SpecMap.empty
          stack_pop_action := .BottomOfStack
          next_block := bb0
          next_stmt := 0
          extra := () }
        m.mem unitLocal
      pure (frame1, { m with mem := mem1 })) := by
  unfold Machine.createFrame GlobalEnv.createFrame
  rw [show minimalExitMainFn.locals.indexAtM minimalExitMainFn.ret = pure unitTy by rfl]
  simp only [minimalExitMainFn, bb0, List.forIn_nil, List.zip, List.zipWith,
    checkAbiCompatibility_unitTy, liftPanic_pure, pure_bind, bind_assoc]
  rfl

private theorem machineNew_minimalExitProg :
    Machine.new (BasicMem X86_64) minimalExitProg () .Stdout .Stderr = (do
      let (allocFn, mem1) ← ConcurrentMemory.allocate
        (ConcurrentMemory.new (M := BasicMem X86_64) ()) .Function Size.ZERO Align.ONE
      let (frame1, mem2) ← StackFrame.storageLive
        { func := minimalExitMainFn
          locals := SpecMap.empty
          stack_pop_action := .BottomOfStack
          next_block := bb0
          next_stmt := 0
          extra := () }
        mem1 unitLocal
      let thread : Thread (BasicMem X86_64) := {
        stack := [frame1]
        state := .Enabled
        unwind_payloads := []
      }
      pure {
        prog := minimalExitProg
        mem := mem2
        intptrcast := IntPtrCast.new
        global_ptrs := SpecMap.empty
        fn_ptrs := SpecMap.empty.insertOnly fn0 allocFn
        vtable_ptrs := SpecMap.empty
        threads := [thread]
        pending := [none]
        locks := []
        active_thread := 0
        stdout := .Stdout
        stderr := .Stderr
      }) := by
  unfold Machine.new
  rw [checkWf_minimalExitProg]
  rw [show minimalExitProg.functions.indexAtM minimalExitProg.start = pure minimalExitMainFn by rfl]
  rw [show minimalExitProg.functions.entries = [(fn0, minimalExitMainFn)] by rfl]
  rw [show minimalExitProg.globals.entries = [] by rfl]
  rw [show minimalExitProg.vtables.entries = [] by rfl]
  simp only [List.forIn_nil, List.forIn_cons, Machine.newThread,
    liftPanic_pure, pure_bind, bind_assoc, createFrame_minimalExitMainFn]
  rfl

private theorem pick_unique_tid_zero {M : Type} [Memory M]
    (threads : SpecList (Thread M)) (t : Thread M) (hthreads : threads = [t])
    (tid : Int)
    (htid : (match SpecList.get? threads tid with | some th => th.state == ThreadState.Enabled | none => false) = true) :
    tid = 0 := by
  subst hthreads
  by_cases hneg : tid < 0
  · simp [SpecList.get?, hneg] at htid
  · by_cases hzero : tid = 0
    · exact hzero
    · have hpos : tid.toNat ≥ 1 := by omega
      cases hnat : tid.toNat with
      | zero => omega
      | succ k => simp [SpecList.get?, hneg, hnat] at htid

private theorem safeSteps_step_single_thread_none {M : Type} [inst : Memory M]
    (m : Machine M) (t : Thread M)
    (hthreads : m.threads = [t])
    (hpending : m.pending = [none])
    (hactive : m.active_thread = 0)
    (henabled : t.state = .Enabled)
    (hrest : SafeSteps (fun s => (Machine.step s).run) Machine.TermOk
      (ExceptT.run (do
        let (outcome, shared1, pool1) ←
          ExceptT.mk (stepUntilYield (expandNonAtomic (t.stepLang m.toGlobalEnv).run)
            ⟨m.mem, m.intptrcast⟩ m.toSchedulerPool)
        let (threads', pending') := match outcome with
          | .inl thread1 =>
            (pool1.threads.set pool1.active_thread.toNat thread1,
             pool1.pending.set pool1.active_thread.toNat none)
          | .inr k' =>
            (pool1.threads,
             pool1.pending.set pool1.active_thread.toNat (some k'))
        return {
          prog := m.toGlobalEnv.prog
          mem := shared1.mem
          intptrcast := shared1.intptrcast
          threads := threads'
          pending := pending'
          active_thread := pool1.active_thread
          locks := pool1.locks
          global_ptrs := m.toGlobalEnv.global_ptrs
          fn_ptrs := m.toGlobalEnv.fn_ptrs
          vtable_ptrs := m.toGlobalEnv.vtable_ptrs
          stdout := m.toGlobalEnv.stdout
          stderr := m.toGlobalEnv.stderr
        }))) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOk (Machine.step m).run := by
  have heny : m.threads.any (fun thread => thread.state == .Enabled) = true := by
    simp [hthreads, henabled]; rfl
  unfold Machine.step
  simp only [heny, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  dsimp only [pickInt, ExceptT.bind, ExceptT.bindCont, ExceptT.lift, ExceptT.run, ExceptT.mk,
    Bind.bind, Monad.toBind, liftM, MonadLiftT.monadLift, MonadLift.monadLift, Functor.map,
    ITree.liftPanic, ITree.bind, ITree.pure, Function.comp, Pure.pure, ExceptT.pure]
  apply SafeSteps.pick
  intro ⟨tid, htid⟩
  have htid0 : tid = 0 := pick_unique_tid_zero m.threads t hthreads tid htid
  subst htid0
  have hmeq : ({ m with active_thread := 0 } : Machine M) = m := by
    cases m; dsimp at hactive; subst hactive; rfl
  have hidx_p : (liftM (SpecList.indexAtM m.pending 0) : NdResultM inst.Provenance (Option (PendingStep M))) = pure none := by
    rw [hpending]; rfl
  have hidx_t : (liftM (SpecList.indexAtM m.threads 0) : NdResultM inst.Provenance (Thread M)) = pure t := by
    rw [hthreads]; rfl
  change SafeSteps (fun s => (Machine.step s).run) Machine.TermOk (ExceptT.run (do
    let self1 : Machine M := { m with active_thread := 0 }
    let env := self1.toGlobalEnv
    let shared0 : SharedMem M := { mem := self1.mem, intptrcast := self1.intptrcast }
    let pool0 := self1.toSchedulerPool
    let pendOpt ← liftM (SpecList.indexAtM self1.pending 0)
    let tr : PendingStep M ← match pendOpt with
      | some k => pure k
      | none => do
        let thread0 ← liftM (SpecList.indexAtM self1.threads 0)
        pure (expandNonAtomic (thread0.stepLang env).run)
    let (outcome, shared1, pool1) ← ExceptT.mk (stepUntilYield tr shared0 pool0)
    let (threads', pending') := match outcome with
      | .inl thread1 =>
        (pool1.threads.set pool1.active_thread.toNat thread1,
         pool1.pending.set pool1.active_thread.toNat none)
      | .inr k' =>
        (pool1.threads,
         pool1.pending.set pool1.active_thread.toNat (some k'))
    return {
      prog := env.prog
      mem := shared1.mem
      intptrcast := shared1.intptrcast
      threads := threads'
      pending := pending'
      active_thread := pool1.active_thread
      locks := pool1.locks
      global_ptrs := env.global_ptrs
      fn_ptrs := env.fn_ptrs
      vtable_ptrs := env.vtable_ptrs
      stdout := env.stdout
      stderr := env.stderr
    }))
  rw [hmeq]
  dsimp only
  rw [hidx_p, pure_bind]
  dsimp only
  rw [hidx_t, pure_bind]
  simp only [pure_bind]
  exact hrest

private theorem minimalExitStep_safe {M : Type} [inst : Memory M]
    (m : Machine M) (t : Thread M) (ptrRet : ThinPointer inst.Provenance) (fe : inst.FrameExtra)
    (fn : Function) (blk : BbName)
    (hblk : fn.blocks.indexAtM blk = pure minimalExitBlock)
    (hloc : fn.locals.indexAtM unitLocal = pure unitTy)
    (ht : t = {
      stack := [{
        func := fn
        locals := SpecMap.empty.insertOnly unitLocal ptrRet
        stack_pop_action := .BottomOfStack
        next_block := blk
        next_stmt := 0
        extra := fe
      }]
      state := .Enabled
      unwind_payloads := []
    })
    (hthreads : m.threads = [t]) (hpending : m.pending = [none]) (hactive : m.active_thread = 0)
    (hleak : m.mem.leakCheck = pure ()) :
    SafeSteps (fun s => (Machine.step s).run) Machine.TermOk (Machine.step m).run := by
  subst ht
  let fr : StackFrame M := {
    func := fn
    locals := SpecMap.empty.insertOnly unitLocal ptrRet
    stack_pop_action := .BottomOfStack
    next_block := blk
    next_stmt := 0
    extra := fe
  }
  let th : Thread M := {
    stack := [fr]
    state := .Enabled
    unwind_payloads := []
  }
  refine safeSteps_step_single_thread_none m th hthreads hpending hactive rfl ?_
  let env := m.toGlobalEnv
  have hstep : (th.stepLang env).run =
      .vis (.inr (.inl .leakCheck)) fun () => .ret (.error .MachineStop) := by
    unfold Thread.stepLang
    have hcur : (liftM th.curFrame : LangStepM M (StackFrame M)) = pure fr := rfl
    have hblk' : (liftM (fn.blocks.indexAtM blk) : LangStepM M BasicBlock) = pure minimalExitBlock := by
      rw [hblk]; rfl
    rw [hcur, pure_bind]
    dsimp only [fr]
    rw [hblk', pure_bind]
    dsimp only [minimalExitBlock]
    have hstmt : ((0 : Int) == SpecList.len ([] : List Statement)) = true := rfl
    simp only [hstmt, ↓reduceIte]
    unfold Thread.evalTerminatorLang
    dsimp only
    have hevalPlace : th.evalPlaceLang env (.Local unitLocal) =
        pure ((⟨ptrRet.widen none, true⟩, unitTy), th) := by
      unfold Thread.evalPlaceLang
      have hloc' : (liftM (fn.locals.indexAtM unitLocal) : LangStepM M Ty) = pure unitTy := by
        rw [hloc]; rfl
      rw [hcur, pure_bind]
      dsimp only [fr]
      rw [hloc', pure_bind]
      rfl
    rw [hevalPlace, pure_bind]
    rfl
  change SafeSteps _ _ (ExceptT.run (ExceptT.mk (stepUntilYield (expandNonAtomic (th.stepLang env).run) _ _) >>= _))
  rw [hstep]
  have hsu : stepUntilYield
      (expandNonAtomic (.vis (.inr (.inl .leakCheck)) fun () => .ret (.error .MachineStop)))
      ⟨m.mem, m.intptrcast⟩ m.toSchedulerPool = .ret (.error .MachineStop) := by
    rw [expandNonAtomic.eq_def]
    dsimp only
    rw [stepUntilYield.eq_def]
    dsimp only [SharedMem.handleRaceMemCastReq, SharedMem.handleRaceMemReq, SharedMem.handleMemReq]
    rw [hleak]
    rfl
  change SafeSteps _ _ (ITree.bind (stepUntilYield _ _ _) _)
  rw [hsu]
  apply SafeSteps.term
  trivial

/-- Kernel-checked coinductive safety proof for `minimalExitProg` on `BasicMem X86_64`. -/
theorem minimalExitProg_safe : Machine.SafeProgram (BasicMem X86_64) minimalExitProg () := by
  unfold Machine.SafeProgram
  rw [machineNew_minimalExitProg]
  apply SafeSteps.pick
  intro addrFn
  apply SafeSteps.pick
  intro addrRet
  apply SafeSteps.next
  exact minimalExitStep_safe _ _ _ () minimalExitMainFn bb0 rfl rfl rfl rfl rfl rfl rfl

/-! ### Tree Borrows unit tests and state-machine invariants -/

#guard (runTreeBorrowsProgramPure X86_64 minimalExitProg {} 42 100).outcome == .Terminated .MachineStop

#guard
  let res := runPanic (ExceptT.run (PermissionUnprot.ReservedIm.foreignWrite))
  res == .ok (.ok .ReservedIm)

#guard
  let res := runPanic (ExceptT.run (PermissionUnprot.Unique.foreignRead))
  res == .ok (.ok .Frozen)

#guard
  let res := runPanic (ExceptT.run (PermissionUnprot.Frozen.localWrite))
  res == .ok (.error (.Ub "Tree Borrows: local write of Frozen reference"))

#guard
  let res := runPanic (ExceptT.run ((PermissionProt.Frozen true).foreignWrite))
  res == .ok (.error (.Ub "Tree Borrows: foreign write of protected Frozen reference which had a local read"))

#guard
  let res := runPanic (ExceptT.run (PermissionProt.Unique.foreignWrite))
  res == .ok (.error (.Ub "Tree Borrows: foreign read of protected Unique reference"))

#guard
  let maskRes := runPanic (cellsToFreezeMask [(Size.fromBytesConst 4, Size.fromBytesConst 4)] (Size.fromBytesConst 12))
  maskRes == .ok [true, true, true, true, false, false, false, false, true, true, true, true]

#guard
  let res := runPanic <| ExceptT.run do
    let root0 := Node.mk [] [.Unprot .Unique, .Unprot .Unique] .No
    let child0 := Node.mk [] [.Prot (.Reserved false false), .Prot (.Reserved false false)] .Strong
    let (childPath, root1) ← liftM (root0.addNode [] child0)
    let root2 ← root1.access (some childPath) .Read Size.ZERO (Size.fromBytesConst 1)
    let blocksDealloc := root2.containsStrongProtectorPreventingDeallocation
    let (accesses, root3) ← liftM <| Node.accessNode childPath root2 fun node => do
      let pairs ← node.permissions.mapM Permission.unprotect
      return (pairs.map Prod.snd, Node.mk node.children (pairs.map Prod.fst) node.«protected»)
    let root4 ← root3.releaseProtector (some childPath) accesses
    let blocksAfter := root4.containsStrongProtectorPreventingDeallocation
    return (childPath, blocksDealloc, blocksAfter)
  res == .ok (.ok ([0], true, false))

theorem PermissionProt.preventsDeallocation_iff_foreignWrite_ub (p : PermissionProt) :
    p.preventsDeallocation = true ↔ ∃ err, p.foreignWrite = throwUb err := by
  cases p with
  | Cell =>
    constructor
    · intro h; simp [preventsDeallocation] at h
    · rintro ⟨err, h⟩; cases h
  | Reserved r f =>
    cases r
    · constructor
      · intro h; simp [preventsDeallocation] at h
      · rintro ⟨err, h⟩; cases h
    · constructor
      · intro _; exact ⟨_, rfl⟩
      · intro _; rfl
  | Unique =>
    constructor
    · intro _; exact ⟨_, rfl⟩
    · intro _; rfl
  | Frozen r =>
    cases r
    · constructor
      · intro h; simp [preventsDeallocation] at h
      · rintro ⟨err, h⟩; cases h
    · constructor
      · intro _; exact ⟨_, rfl⟩
      · intro _; rfl
  | Disabled =>
    constructor
    · intro h; simp [preventsDeallocation] at h
    · rintro ⟨err, h⟩; cases h

theorem PermissionUnprot.preventsDeallocation_iff_foreignWrite_ub (p : PermissionUnprot) :
    p.preventsDeallocation = true ↔ ∃ err, p.foreignWrite = throwUb err := by
  cases p <;> constructor <;> intro h
  all_goals first
    | simp [preventsDeallocation] at h
    | (rcases h with ⟨err, herr⟩; cases herr)

theorem PermissionProt.unprotect_matches_no (p : PermissionProt) :
    Permission.matchesProtector (.Unprot (p.unprotect).1) .No = true := by
  cases p <;> rfl

theorem PermissionProt.unprotect_access_some_iff (p : PermissionProt) :
    (p.unprotect).2.isSome = p.preventsDeallocation := by
  cases p with
  | Reserved r f => cases r <;> rfl
  | Frozen r => cases r <;> rfl
  | _ => rfl

/-! ### Coinductive Tree Borrows safety proofs -/

private theorem createFrame_minimalExitMainFn_tb
    (m : Machine (TreeBorrowsMemory X86_64)) :
    Machine.createFrame m minimalExitMainFn .BottomOfStack .C unitTy [] = (do
      let (frame1, mem1) ← StackFrame.storageLive
        { func := minimalExitMainFn
          locals := SpecMap.empty
          stack_pop_action := .BottomOfStack
          next_block := bb0
          next_stmt := 0
          extra := TreeBorrowsFrameExtra.new }
        m.mem unitLocal
      pure (frame1, { m with mem := mem1 })) := by
  unfold Machine.createFrame GlobalEnv.createFrame
  rw [show minimalExitMainFn.locals.indexAtM minimalExitMainFn.ret = pure unitTy by rfl]
  simp only [minimalExitMainFn, bb0, List.forIn_nil, List.zip, List.zipWith,
    checkAbiCompatibility_unitTy, liftPanic_pure, pure_bind, bind_assoc]
  rfl

private theorem machineNew_minimalExitProg_tb (params : TreeBorrowsParams) :
    Machine.new (TreeBorrowsMemory X86_64) minimalExitProg params .Stdout .Stderr = (do
      let (allocFn, mem1) ← ConcurrentMemory.allocate
        (ConcurrentMemory.new (M := TreeBorrowsMemory X86_64) params) .Function Size.ZERO Align.ONE
      let (frame1, mem2) ← StackFrame.storageLive
        { func := minimalExitMainFn
          locals := SpecMap.empty
          stack_pop_action := .BottomOfStack
          next_block := bb0
          next_stmt := 0
          extra := TreeBorrowsFrameExtra.new }
        mem1 unitLocal
      let thread : Thread (TreeBorrowsMemory X86_64) := {
        stack := [frame1]
        state := .Enabled
        unwind_payloads := []
      }
      pure {
        prog := minimalExitProg
        mem := mem2
        intptrcast := IntPtrCast.new
        global_ptrs := SpecMap.empty
        fn_ptrs := SpecMap.empty.insertOnly fn0 allocFn
        vtable_ptrs := SpecMap.empty
        threads := [thread]
        pending := [none]
        locks := []
        active_thread := 0
        stdout := .Stdout
        stderr := .Stderr
      }) := by
  unfold Machine.new
  have hwf : Program.checkWf (Memory.T (TreeBorrowsMemory X86_64)) minimalExitProg = .ok () :=
    checkWf_minimalExitProg
  rw [hwf]
  rw [show minimalExitProg.functions.indexAtM minimalExitProg.start = pure minimalExitMainFn by rfl]
  rw [show minimalExitProg.functions.entries = [(fn0, minimalExitMainFn)] by rfl]
  rw [show minimalExitProg.globals.entries = [] by rfl]
  rw [show minimalExitProg.vtables.entries = [] by rfl]
  simp only [List.forIn_nil, List.forIn_cons, Machine.newThread,
    liftPanic_pure, pure_bind, bind_assoc, createFrame_minimalExitMainFn_tb]
  rfl

/-- Kernel-checked coinductive safety proof for `minimalExitProg` on `TreeBorrowsMemory X86_64`. -/
theorem minimalExitProg_safe_treeBorrows (params : TreeBorrowsParams) :
    Machine.SafeProgram (TreeBorrowsMemory X86_64) minimalExitProg params := by
  unfold Machine.SafeProgram
  rw [machineNew_minimalExitProg_tb]
  apply SafeSteps.pick
  intro addrFn
  apply SafeSteps.pick
  intro addrRet
  apply SafeSteps.next
  exact minimalExitStep_safe _ _ _ TreeBorrowsFrameExtra.new minimalExitMainFn bb0 rfl rfl rfl rfl rfl rfl rfl

private def bb1 : BbName := ⟨⟨1⟩⟩

private def printBlock : BasicBlock := {
  statements := []
  terminator := .Intrinsic .PrintStdout [.Constant (.Int 42) (.Int IntType.I32)] (.Local unitLocal) (some bb1)
  kind := .Regular
}

/-- Minimal `Function` printing `42\n` to stdout before exiting. -/
def printAndExitMainFn : Function := {
  locals := ⟨[(unitLocal, unitTy)]⟩
  args := []
  ret := unitLocal
  calling_convention := .C
  blocks := ⟨[(bb0, printBlock), (bb1, minimalExitBlock)]⟩
  start := bb0
  implicit_writes := false
}

/-- Well-formed MiniRust program executing `PrintStdout` followed by `Exit`. -/
def printAndExitProg : Program := {
  functions := ⟨[(fn0, printAndExitMainFn)]⟩
  start := fn0
  globals := SpecMap.empty
  traits := SpecMap.empty
  vtables := SpecMap.empty
}

#guard
  let res := runTreeBorrowsProgramPure X86_64 printAndExitProg {} 42 100
  res.outcome == .Terminated .MachineStop && res.stdout == "42\n" && res.stderr == ""

private theorem checkWf_printAndExitProg :
    Program.checkWf (Memory.T (TreeBorrowsMemory X86_64)) printAndExitProg = .ok () := rfl

/-- Kernel-checked static well-formedness proof for `printAndExitProg` on `X86_64`. -/
theorem printAndExitProg_wf : printAndExitProg.Wf X86_64 := by
  decide

private theorem createFrame_printAndExitMainFn_tb
    (m : Machine (TreeBorrowsMemory X86_64)) :
    Machine.createFrame m printAndExitMainFn .BottomOfStack .C unitTy [] = (do
      let (frame1, mem1) ← StackFrame.storageLive
        { func := printAndExitMainFn
          locals := SpecMap.empty
          stack_pop_action := .BottomOfStack
          next_block := bb0
          next_stmt := 0
          extra := TreeBorrowsFrameExtra.new }
        m.mem unitLocal
      pure (frame1, { m with mem := mem1 })) := by
  unfold Machine.createFrame GlobalEnv.createFrame
  rw [show printAndExitMainFn.locals.indexAtM printAndExitMainFn.ret = pure unitTy by rfl]
  simp only [printAndExitMainFn, bb0, List.forIn_nil, List.zip, List.zipWith,
    checkAbiCompatibility_unitTy, liftPanic_pure, pure_bind, bind_assoc]
  rfl

private theorem machineNew_printAndExitProg_tb (params : TreeBorrowsParams) :
    Machine.new (TreeBorrowsMemory X86_64) printAndExitProg params .Stdout .Stderr = (do
      let (allocFn, mem1) ← ConcurrentMemory.allocate
        (ConcurrentMemory.new (M := TreeBorrowsMemory X86_64) params) .Function Size.ZERO Align.ONE
      let (frame1, mem2) ← StackFrame.storageLive
        { func := printAndExitMainFn
          locals := SpecMap.empty
          stack_pop_action := .BottomOfStack
          next_block := bb0
          next_stmt := 0
          extra := TreeBorrowsFrameExtra.new }
        mem1 unitLocal
      let thread : Thread (TreeBorrowsMemory X86_64) := {
        stack := [frame1]
        state := .Enabled
        unwind_payloads := []
      }
      pure {
        prog := printAndExitProg
        mem := mem2
        intptrcast := IntPtrCast.new
        global_ptrs := SpecMap.empty
        fn_ptrs := SpecMap.empty.insertOnly fn0 allocFn
        vtable_ptrs := SpecMap.empty
        threads := [thread]
        pending := [none]
        locks := []
        active_thread := 0
        stdout := .Stdout
        stderr := .Stderr
      }) := by
  unfold Machine.new
  rw [checkWf_printAndExitProg]
  rw [show printAndExitProg.functions.indexAtM printAndExitProg.start = pure printAndExitMainFn by rfl]
  rw [show printAndExitProg.functions.entries = [(fn0, printAndExitMainFn)] by rfl]
  rw [show printAndExitProg.globals.entries = [] by rfl]
  rw [show printAndExitProg.vtables.entries = [] by rfl]
  simp only [List.forIn_nil, List.forIn_cons, Machine.newThread,
    liftPanic_pure, pure_bind, bind_assoc, createFrame_printAndExitMainFn_tb]
  rfl

private theorem checkValue_unit_tb (env : GlobalEnv (TreeBorrowsMemory X86_64)) :
    GlobalEnv.checkValue env unitValue unitTy = pure () := by
  unfold unitValue unitTy
  rw [GlobalEnv.checkValue, GlobalEnv.checkTupleFields.eq_def]
  rfl

private theorem encode_unit_tb :
    Ty.encode X86_64 unitTy unitValue = pure ([] : SpecList (AbstractByte TreeBorrowsProvenance)) := by
  unfold unitValue unitTy
  rw [Ty.encode]
  rw [show ({ «end» := Size.ZERO, align := Align.ONE, packed_align := none } : TupleHeadLayout).headSizeAndAlign =
    (Size.ZERO, Align.ONE) by rfl]
  dsimp only
  rw [show (assertM none.isNone "encode of Type::Tuple with unsized field") = pure () by rfl]
  rw [show (assertM (SpecList.len ([] : List (Value TreeBorrowsProvenance)) == SpecList.len ([] : List (Offset × Ty)))
      "encode of Type::Tuple: values/fields length mismatch") = pure () by rfl]
  simp only [pure_bind, Size.ZERO, Size.bytesNat, List.replicate]
  rw [Ty.encodeTupleFields.eq_def]

private theorem beginNaStore_unit_tb (cmem : ConcurrentMemory (TreeBorrowsMemory X86_64))
    (ptr : ThinPointer TreeBorrowsProvenance) :
    cmem.beginNaStore ptr [] Align.ONE = pure (none, cmem) := by
  have hmem : TreeBorrowsMemory.store cmem.memory ptr ([] : SpecList (AbstractByte TreeBorrowsProvenance)) Align.ONE =
      pure cmem.memory := by
    unfold TreeBorrowsMemory.store BasicMemory.store BasicMemory.checkPtr
    have hal : Align.ONE.isAligned ptr.addr = true := by
      unfold Align.isAligned Align.ONE Align.bytes Align.bytesNat
      change (ptr.addr % 1 == 0) = true
      rw [Int.emod_one]
      rfl
    rw [hal]
    rfl
  unfold ConcurrentMemory.beginNaStore
  dsimp only [Memory.store, SpecList.len, List.length_nil]
  have hsz : (liftM ((Size.fromBytes (Int.ofNat 0)).unwrapM "ConcurrentMemory.beginNaStore: negative bytes length") :
      ResultPanicM Size) = pure Size.ZERO := rfl
  rw [hsz, pure_bind, hmem, pure_bind]
  rfl

private theorem bne_unitTy_self : (unitTy != unitTy) = false := by
  unfold unitTy
  simp only [bne, BEq.beq, Ty.beq, Ty.beqFields, Ty.beqOpt]
  rfl

private theorem mkPrintMachine_step_bb0_safe
    (mem : ConcurrentMemory (TreeBorrowsMemory X86_64))
    (fnPtrs : SpecMap FnName (ThinPointer TreeBorrowsProvenance))
    (ptrRet : ThinPointer TreeBorrowsProvenance)
    (hleak : mem.leakCheck = pure ()) :
    let mkTh := fun (blk : BbName) => ({
      stack := [{
        func := printAndExitMainFn
        locals := SpecMap.empty.insertOnly unitLocal ptrRet
        stack_pop_action := .BottomOfStack
        next_block := blk
        next_stmt := 0
        extra := TreeBorrowsFrameExtra.new
      }]
      state := .Enabled
      unwind_payloads := []
    } : Thread (TreeBorrowsMemory X86_64))
    let mkM := fun (cmem : ConcurrentMemory (TreeBorrowsMemory X86_64)) (blk : BbName) => ({
      prog := printAndExitProg
      mem := cmem
      intptrcast := IntPtrCast.new
      global_ptrs := SpecMap.empty
      fn_ptrs := fnPtrs
      vtable_ptrs := SpecMap.empty
      threads := [mkTh blk]
      pending := [none]
      locks := []
      active_thread := 0
      stdout := .Stdout
      stderr := .Stderr
    } : Machine (TreeBorrowsMemory X86_64))
    SafeSteps (fun m => (Machine.step m).run) Machine.TermOk
      (Machine.step (mkM mem bb0)).run := by
  intro mkTh mkM
  let env : GlobalEnv (TreeBorrowsMemory X86_64) := (mkM mem bb0).toGlobalEnv
  have hstep0 : ((mkTh bb0).stepLang env).run =
      .vis (.inl (.inl (.write .Stdout s!"{(42 : Int)}\n"))) fun () =>
        .vis (.inr (.inl (.store ptrRet [] Align.ONE .None))) fun () =>
          .ret (.ok (mkTh bb1)) := by
    have hevalPlace : (mkTh bb0).evalPlaceLang env (.Local unitLocal) =
        pure ((⟨ptrRet.widen none, true⟩, unitTy), mkTh bb0) := by
      unfold Thread.evalPlaceLang
      have h1 : (liftM (mkTh bb0).curFrame : LangStepM (TreeBorrowsMemory X86_64) _) =
          pure { func := printAndExitMainFn, locals := SpecMap.empty.insertOnly unitLocal ptrRet,
                 stack_pop_action := .BottomOfStack, next_block := bb0, next_stmt := 0,
                 extra := TreeBorrowsFrameExtra.new } := rfl
      have h2 : (liftM (printAndExitMainFn.locals.indexAtM unitLocal) : LangStepM (TreeBorrowsMemory X86_64) Ty) =
          pure unitTy := rfl
      rw [h1, pure_bind, h2, pure_bind]
      rfl
    have hevalPrint :
        GlobalEnv.evalPrint .Stdout ([(.Int 42, .Int IntType.I32)] : SpecList (Value TreeBorrowsProvenance × Ty)) =
          ExceptT.mk (.vis (.write .Stdout s!"{(42 : Int)}\n") fun _ => .ret (.ok ())) := by
      unfold GlobalEnv.evalPrint DynWrite.writeStr
      simp only [List.forIn_cons, List.forIn_nil]
      rfl
    have hplaceStore : env.placeStoreLang ⟨ptrRet.widen none, true⟩ unitValue unitTy =
        triggerMem (.store ptrRet [] Align.ONE .None) := by
      unfold GlobalEnv.placeStoreLang GlobalEnv.typedStoreLang
      have hal : (!(⟨ptrRet.widen none, true⟩ : Place TreeBorrowsProvenance).aligned) = false := rfl
      rw [hal]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [checkValue_unit_tb]
      have hok : (liftM (ResultPanicM.isOk (pure () : ResultPanicM Unit)) : LangStepM (TreeBorrowsMemory X86_64) Bool) =
          pure true := rfl
      have hass : (liftM (assertM true "trying to store ill-formed value for type") : LangStepM (TreeBorrowsMemory X86_64) Unit) =
          pure () := rfl
      rw [hok, pure_bind, hass, pure_bind]
      have henc : (liftM (unitTy.encode (Memory.T (TreeBorrowsMemory X86_64)) unitValue) :
          LangStepM (TreeBorrowsMemory X86_64) (SpecList (AbstractByte TreeBorrowsProvenance))) = pure [] := by
        change (liftM (unitTy.encode X86_64 unitValue) :
          LangStepM (TreeBorrowsMemory X86_64) (SpecList (AbstractByte TreeBorrowsProvenance))) = pure []
        rw [encode_unit_tb]; rfl
      rw [henc, pure_bind]
      rfl
    unfold Thread.stepLang
    have hcur : (liftM (mkTh bb0).curFrame : LangStepM (TreeBorrowsMemory X86_64) _) =
        pure { func := printAndExitMainFn, locals := SpecMap.empty.insertOnly unitLocal ptrRet,
               stack_pop_action := .BottomOfStack, next_block := bb0, next_stmt := 0,
               extra := TreeBorrowsFrameExtra.new } := rfl
    have hblk : (liftM (printAndExitMainFn.blocks.indexAtM bb0) : LangStepM (TreeBorrowsMemory X86_64) BasicBlock) =
        pure printBlock := rfl
    rw [hcur, pure_bind, hblk, pure_bind]
    dsimp only [printBlock]
    have hstmt : ((0 : Int) == SpecList.len ([] : List Statement)) = true := rfl
    simp only [hstmt, ↓reduceIte]
    unfold Thread.evalTerminatorLang
    dsimp only
    rw [hevalPlace, pure_bind]
    have hargs : SpecList.mapStateM [.Constant (.Int 42) (.Int IntType.I32)] (mkTh bb0)
        (fun arg th => th.evalValueLang env arg) = pure ([(.Int 42, .Int IntType.I32)], mkTh bb0) := rfl
    rw [hargs, pure_bind]
    unfold Thread.evalIntrinsicLang GlobalEnv.evalSharedIntrinsicLang
    dsimp only
    rw [bne_unitTy_self]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (ExceptT.run (do
      let val ← (liftSpecLang (GlobalEnv.evalPrint .Stdout [(.Int 42, .Int IntType.I32)]) >>= fun _ => pure (unitValue, mkTh bb0))
      env.placeStoreLang ⟨ptrRet.widen none, true⟩ val.1 unitTy
      liftM (val.2.jumpToBlock bb1))) = _
    rw [hevalPrint]
    simp only [Bind.bind, ExceptT.bind, ExceptT.run, ExceptT.mk,
      liftSpecLang, Pure.pure, ExceptT.pure, ITree.pure]
    refine congrArg (ITree.vis _) (funext fun () => ?_)
    change (env.placeStoreLang ⟨ptrRet.widen none, true⟩ unitValue unitTy >>= fun _ =>
      liftM ((mkTh bb0).jumpToBlock bb1)).run = _
    rw [hplaceStore]
    rfl
  refine safeSteps_step_single_thread_none (mkM mem bb0) (mkTh bb0) rfl rfl rfl rfl ?_
  change SafeSteps _ _ (ExceptT.run (ExceptT.mk (stepUntilYield (expandNonAtomic ((mkTh bb0).stepLang env).run) _ _) >>= _))
  rw [hstep0]
  change SafeSteps _ _ (.vis (.write .Stdout s!"{(42 : Int)}\n") fun () => _)
  apply SafeSteps.write
  have hsu0 : stepUntilYield
      (expandNonAtomic (.vis (.inr (.inl (.store ptrRet [] Align.ONE .None))) fun () => .ret (.ok (mkTh bb1))))
      ⟨mem, IntPtrCast.new⟩ (mkM mem bb0).toSchedulerPool =
      .ret (.ok (.inl (mkTh bb1), ⟨mem, IntPtrCast.new⟩, (mkM mem bb0).toSchedulerPool)) := by
    rw [expandNonAtomic.eq_def]
    dsimp only
    rw [stepUntilYield.eq_def]
    dsimp only [SharedMem.handleRaceMemCastReq, SharedMem.handleRaceMemReq]
    rw [beginNaStore_unit_tb mem ptrRet]
    rfl
  change SafeSteps _ _ (ITree.bind (stepUntilYield
      (expandNonAtomic (.vis (.inr (.inl (.store ptrRet [] Align.ONE .None))) fun () => .ret (.ok (mkTh bb1))))
      ⟨mem, IntPtrCast.new⟩ (mkM mem bb0).toSchedulerPool) _)
  rw [hsu0]
  apply SafeSteps.next
  exact minimalExitStep_safe (mkM mem bb1) (mkTh bb1) ptrRet TreeBorrowsFrameExtra.new
    printAndExitMainFn bb1 rfl rfl rfl rfl rfl rfl hleak

/-- Kernel-checked coinductive safety proof for `printAndExitProg` on `TreeBorrowsMemory X86_64`,
exercising stdout emission (`SafeSteps.write`), `evalValue`, `evalPlace`, `checkValue`, `Ty.encode`, and `TreeBorrowsMemory.store`. -/
theorem printAndExitProg_safe_treeBorrows (params : TreeBorrowsParams) :
    Machine.SafeProgram (TreeBorrowsMemory X86_64) printAndExitProg params := by
  unfold Machine.SafeProgram
  rw [machineNew_printAndExitProg_tb]
  apply SafeSteps.pick
  intro addrFn
  apply SafeSteps.pick
  intro addrRet
  apply SafeSteps.next
  exact mkPrintMachine_step_bb0_safe _ _ _ rfl

/-! ### Pure well-formedness regression tests (malformed programs) -/

private def badInt3 : IntType := ⟨.Signed, Size.fromBytesConst 3⟩
private def badLoc1 : LocalName := ⟨⟨1⟩⟩
private def unknownTrait : TraitName := ⟨⟨99⟩⟩

private def progWithPrintArg (argExpr : ValueExpr) : Program :=
  let blk : BasicBlock := {
    statements := []
    terminator := .Intrinsic .PrintStdout [argExpr] (.Local unitLocal) none
    kind := .Regular
  }
  let fn : Function := { minimalExitMainFn with blocks := ⟨[(bb0, blk)]⟩ }
  { minimalExitProg with functions := ⟨[(fn0, fn)]⟩ }

-- (a) Malformed local of `IntType` with non-power-of-two size `3`
private def malformedLocalInt3Prog : Program :=
  let fn : Function := {
    minimalExitMainFn with
      locals := ⟨[(unitLocal, unitTy), (badLoc1, .Int badInt3)]⟩
  }
  { minimalExitProg with functions := ⟨[(fn0, fn)]⟩ }

#guard
  malformedLocalInt3Prog.checkWf X86_64 == .error "IntType: size is not power of two" &&
  !(decide (malformedLocalInt3Prog.Wf X86_64)) &&
  (runBasicProgramPure X86_64 malformedLocalInt3Prog 0 10).outcome ==
    .Terminated (.IllFormed "IntType: size is not power of two")

-- (b) `CastOp.IntToInt` with non-power-of-two size `3`
private def malformedCastIntToIntProg : Program :=
  progWithPrintArg (.UnOp (.Cast (.IntToInt badInt3)) (.Constant (.Int 0) (.Int IntType.I32)))

#guard
  malformedCastIntToIntProg.checkWf X86_64 == .error "IntType: size is not power of two" &&
  !(decide (malformedCastIntToIntProg.Wf X86_64)) &&
  (runBasicProgramPure X86_64 malformedCastIntToIntProg 0 10).outcome ==
    .Terminated (.IllFormed "IntType: size is not power of two")

-- (c) `CastOp.Transmute` to an ill-formed `IntType` of size `3`
private def malformedTransmuteInt3Prog : Program :=
  progWithPrintArg (.UnOp (.Cast (.Transmute (.Int badInt3))) (.Constant (.Int 0) (.Int IntType.I32)))

#guard
  malformedTransmuteInt3Prog.checkWf X86_64 == .error "IntType: size is not power of two" &&
  !(decide (malformedTransmuteInt3Prog.Wf X86_64)) &&
  (runBasicProgramPure X86_64 malformedTransmuteInt3Prog 0 10).outcome ==
    .Terminated (.IllFormed "IntType: size is not power of two")

-- (d) `BinOp.ConstructWidePointer` with an unknown `TraitName`
private def malformedWidePtrProg : Program :=
  let badDynRef : PtrType := .Ref .Immutable {
    layout := .TraitObject unknownTrait
    inhabited := true
    unsafe_cells := .TraitObject
    freeze := true
    unpin := true
  }
  let thinNull : ValueExpr := .Constant (.PointerWithoutProvenance 0) (.Ptr (.Raw .None))
  progWithPrintArg (.BinOp (.ConstructWidePointer badDynRef) thinNull thinNull)

#guard
  malformedWidePtrProg.checkWf X86_64 == .error "LayoutStrategy: trait name doesn't exist" &&
  !(decide (malformedWidePtrProg.Wf X86_64)) &&
  (runBasicProgramPure X86_64 malformedWidePtrProg 0 10).outcome ==
    .Terminated (.IllFormed "LayoutStrategy: trait name doesn't exist")

-- (e) `ValueExpr.Union` with `field = -1`
private def malformedUnionNegFieldProg : Program :=
  let unionTy : Ty :=
    .Union [(Size.ZERO, .Int IntType.I32)] [(Size.ZERO, Size.fromBytesConst 4)] (Size.fromBytesConst 4) ⟨2⟩
  progWithPrintArg (.Union (-1) (.Constant (.Int 0) (.Int IntType.I32)) unionTy)

#guard
  malformedUnionNegFieldProg.checkWf X86_64 == .error "ValueExpr::Union: invalid field length" &&
  !(decide (malformedUnionNegFieldProg.Wf X86_64)) &&
  (runBasicProgramPure X86_64 malformedUnionNegFieldProg 0 10).outcome ==
    .Terminated (.IllFormed "ValueExpr::Union: invalid field length")

/-- `minimalExitProg` is also safe under leak-ignoring adequacy (`TermOkModLeak`). -/
theorem minimalExitProg_safe_modLeak :
    Machine.SafeProgramModLeak (BasicMem X86_64) minimalExitProg () := by
  refine SafeSteps.coinduct _ Machine.TermOkModLeak
    (SafeSteps (fun m => (Machine.step m).run) Machine.TermOk) ?_ _ minimalExitProg_safe
  intro a ha
  cases ha with
  | term e he => exact Or.inl ⟨e, by cases e <;> simp [Machine.TermOk, Machine.TermOkModLeak] at he ⊢, rfl⟩
  | next s' hs => exact Or.inr (Or.inl ⟨s', hs, rfl⟩)
  | write st text k hk => exact Or.inr (Or.inr (Or.inl ⟨st, text, k, hk, rfl⟩))
  | pick dom distr pred k hk => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨dom, distr, pred, k, hk, rfl⟩)))
  | predict dom pred k hk => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨dom, pred, k, hk, rfl⟩)))

/-! ### PR #300 (`null-fn-ptr`) regression tests -/

private def emptyProg : Program := {
  functions := SpecMap.empty
  start := fn0
  globals := SpecMap.empty
  traits := SpecMap.empty
  vtables := SpecMap.empty
}

private def optionFnPtrTy : Ty :=
  let usize : IntType := { signed := .Unsigned, size := Size.fromBytesConst 8 }
  let align8 : Align := (Align.fromBytesConst 8).get!
  let layout8 : TupleHeadLayout := {
    «end» := Size.fromBytesConst 8
    align := align8
    packed_align := none
  }
  let noneVariant : Variant := {
    ty := Ty.Tuple [] layout8 none
    tagger := ⟨[(Size.ZERO, (usize, 0))]⟩
  }
  let someVariant : Variant := {
    ty := Ty.Tuple [(Size.ZERO, Ty.Ptr .FnPtr)] layout8 none
    tagger := SpecMap.empty
  }
  let disc : Discriminator :=
    .Branch Size.ZERO usize (.Known 1) ⟨[((0, 1), .Known 0)]⟩
  .Enum ⟨[(0, noneVariant), (1, someVariant)]⟩ usize disc (Size.fromBytesConst 8) align8

#guard (optionFnPtrTy.checkWf X86_64 emptyProg).isOk == true

private def minimalTestEnv : GlobalEnv (BasicMem X86_64) := {
  prog := emptyProg
  global_ptrs := SpecMap.empty
  fn_ptrs := SpecMap.empty
  vtable_ptrs := SpecMap.empty
  stdout := .Stdout
  stderr := .Stderr
}

#guard
  runPanic (minimalTestEnv.checkPtr ((ThinPointer.mk 0 none).widen none) .FnPtr).run ==
    .ok (.error (.Ub "Value::Ptr: null function pointer")) &&
  runPanic (minimalTestEnv.checkPtr ((ThinPointer.mk 8 none).widen none) .FnPtr).run ==
    .ok (.ok ())

end MiniRust

