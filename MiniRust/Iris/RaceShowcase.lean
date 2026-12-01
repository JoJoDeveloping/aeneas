import MiniRust.Iris.ParAdequacy
import MiniRust.Iris.AtomicWP
import MiniRust.RunSoundness

/-!
# Data-Race Runtime Tests & Verified CAS Message-Passing Showcase

Using the generic Iris atomic intrinsic WP rules imported from `MiniRust.Iris.AtomicWP`
(`iwp_evalIntrinsic_atomicStore`, `iwp_evalIntrinsic_atomicLoad`,
`iwp_evalIntrinsic_atomicCompareExchange`) — which allow atomic operations including
combined `MemReq.atomicRmw` CAS to open an Iris invariant `|={⊤, E}=> ... ={E, ⊤}=∗`
around the single atomic step, while non-atomic accesses cannot — this module provides:

1. **Runtime Data-Race & Benign Concurrency `#guard` Tests** verifying that split-step
   `Machine.step` catches `UB: Data race` on NA-Write vs NA-Write, NA-Write vs NA-Read,
   NA-Write vs Atomic-Read, NA-Read vs Atomic-Write, and NA-Read vs Deallocate, while benign
   ZST writes, concurrent NA+NA reads, concurrent NA+Atomic reads, and failing CAS vs NA-Read
   terminate cleanly with `.MachineStop`.
2. **End-to-End Verified CAS Message-Passing Showcase (`casMpProg`)**:
   `worker` writes a non-atomic `i32` payload (`42`) and releases an atomic flag via
   `AtomicStore(p, 1)`; `main` spins via Löb induction on `AtomicCompareExchange(p, 1, 2)`
   (opening an impredicative Iris invariant ONCE across `MemReq.atomicRmw`), extracts ownership
   of the non-atomic payload `place_pts`, reads `42` non-atomically, prints `"42\n"`, joins
   `worker`, and exits — proved end-to-end via `minirust_iris_par_verify_io_step` and
   `RunSoundness` for all `seed` and `maxSteps`.
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Auth _root_.Iris.ORA _root_.Iris.COFE _root_.Iris.Std
open Specr MiniRust

namespace MiniRust.Iris

/-! ## Section 1: Runtime Data-Race & Benign Concurrency `#guard` Tests -/

section RuntimeDataRaceTests

private def dtMainName : FnName := ⟨⟨0⟩⟩
private def dtWorkerName : FnName := ⟨⟨1⟩⟩
private def dtU32Ty : Ty := .Int { signed := .Unsigned, size := Size.fromBytesConst 4 }
private def dtI32Ty : Ty := .Int { signed := .Signed, size := Size.fromBytesConst 4 }
private def dtRawPtrTy : Ty := .Ptr (.Raw .None)
private def dtFnPtrTy : Ty := .Ptr .FnPtr
private def dtBb (n : UInt32) : BbName := ⟨⟨n⟩⟩

private def dtMRet : LocalName := ⟨⟨0⟩⟩
private def dtMPtr : LocalName := ⟨⟨1⟩⟩
private def dtMTid : LocalName := ⟨⟨2⟩⟩
private def dtMTmp : LocalName := ⟨⟨3⟩⟩

private def dtWRet : LocalName := ⟨⟨0⟩⟩
private def dtWArg : LocalName := ⟨⟨1⟩⟩

/-- Helper building a 2-thread test program sharing a single 4-byte heap `i32` initialized to `7`. -/
private def mkTwoThreadProg
    (mainStmts : List Statement) (mainTerm : Terminator)
    (workerStmts : List Statement) (workerTerm : Terminator)
    (deallocAfterJoin : Bool := true) : Program :=
  let mainFn : Function := {
    locals := { entries := [
      (dtMRet, unitTy), (dtMPtr, dtRawPtrTy), (dtMTid, dtU32Ty), (dtMTmp, dtI32Ty)
    ] }
    args := []
    ret := dtMRet
    calling_convention := .C
    blocks := { entries := [
      (dtBb 0, {
        statements := [.StorageLive dtMPtr, .StorageLive dtMTid, .StorageLive dtMTmp]
        terminator := .Intrinsic .Allocate
          [.Constant (.Int 4) dtU32Ty, .Constant (.Int 4) dtU32Ty] (.Local dtMPtr) (some (dtBb 1))
        kind := .Regular
      }),
      (dtBb 1, {
        statements := [.Assign (.Deref (.Load (.Local dtMPtr)) dtI32Ty) (.Constant (.Int 7) dtI32Ty)]
        terminator := .Intrinsic .Spawn
          [.Constant (.FnPointer dtWorkerName) dtFnPtrTy, .Load (.Local dtMPtr)] (.Local dtMTid) (some (dtBb 2))
        kind := .Regular
      }),
      (dtBb 2, {
        statements := mainStmts
        terminator := mainTerm
        kind := .Regular
      }),
      (dtBb 3, {
        statements := []
        terminator := .Intrinsic .Join [.Load (.Local dtMTid)] (.Local dtMRet)
          (some (if deallocAfterJoin then dtBb 4 else dtBb 5))
        kind := .Regular
      }),
      (dtBb 4, {
        statements := []
        terminator := .Intrinsic .Deallocate
          [.Load (.Local dtMPtr), .Constant (.Int 4) dtU32Ty, .Constant (.Int 4) dtU32Ty]
          (.Local dtMRet) (some (dtBb 5))
        kind := .Regular
      }),
      (dtBb 5, {
        statements := []
        terminator := .Intrinsic .Exit [] (.Local dtMRet) (some (dtBb 5))
        kind := .Regular
      })
    ] }
    start := dtBb 0
    implicit_writes := false
  }
  let workerFn : Function := {
    locals := { entries := [(dtWRet, unitTy), (dtWArg, dtRawPtrTy)] }
    args := [dtWArg]
    ret := dtWRet
    calling_convention := .C
    blocks := { entries := [
      (dtBb 0, {
        statements := workerStmts
        terminator := workerTerm
        kind := .Regular
      }),
      (dtBb 1, {
        statements := []
        terminator := .Return
        kind := .Regular
      })
    ] }
    start := dtBb 0
    implicit_writes := false
  }
  { functions := { entries := [(dtMainName, mainFn), (dtWorkerName, workerFn)] }
    start := dtMainName
    globals := { entries := [] }
    traits := { entries := [] }
    vtables := { entries := [] } }

private def hasDataRaceUb (prog : Program) (numSeeds : Nat := 60) : Bool :=
  (prog.checkWf X86_64 == .ok ()) &&
  (List.range numSeeds).any fun seed =>
    (runBasicProgramPure X86_64 prog seed 5000).outcome == .Terminated (.Ub "Data race")

private def allSeedsMachineStop (prog : Program) (numSeeds : Nat := 20) : Bool :=
  (prog.checkWf X86_64 == .ok ()) &&
  (List.range numSeeds).all fun seed =>
    (runBasicProgramPure X86_64 prog seed 5000).outcome == .Terminated .MachineStop

-- 1. NA-Write vs NA-Write → UB: Data race
private def raceNaWriteNaWriteProg : Program :=
  mkTwoThreadProg
    [.Assign (.Deref (.Load (.Local dtMPtr)) dtI32Ty) (.Constant (.Int 2) dtI32Ty)]
    (.Goto (dtBb 3))
    [.Assign (.Deref (.Load (.Local dtWArg)) dtI32Ty) (.Constant (.Int 1) dtI32Ty)]
    .Return

#guard hasDataRaceUb raceNaWriteNaWriteProg

-- 2. NA-Write vs NA-Read → UB: Data race
private def raceNaWriteNaReadProg : Program :=
  mkTwoThreadProg
    [.Assign (.Local dtMTmp) (.Load (.Deref (.Load (.Local dtMPtr)) dtI32Ty))]
    (.Goto (dtBb 3))
    [.Assign (.Deref (.Load (.Local dtWArg)) dtI32Ty) (.Constant (.Int 1) dtI32Ty)]
    .Return

#guard hasDataRaceUb raceNaWriteNaReadProg

-- 3. NA-Write vs Atomic-Read → UB: Data race
private def raceNaWriteAtomicReadProg : Program :=
  mkTwoThreadProg
    []
    (.Intrinsic .AtomicLoad [.Load (.Local dtMPtr)] (.Local dtMTmp) (some (dtBb 3)))
    [.Assign (.Deref (.Load (.Local dtWArg)) dtI32Ty) (.Constant (.Int 1) dtI32Ty)]
    .Return

#guard hasDataRaceUb raceNaWriteAtomicReadProg

-- 4. NA-Read vs Atomic-Write → UB: Data race
private def raceNaReadAtomicWriteProg : Program :=
  mkTwoThreadProg
    []
    (.Intrinsic .AtomicStore [.Load (.Local dtMPtr), .Constant (.Int 1) dtI32Ty] (.Local dtMRet) (some (dtBb 3)))
    []
    (.Switch (.Load (.Deref (.Load (.Local dtWArg)) dtI32Ty)) ⟨[]⟩ (dtBb 1))

#guard hasDataRaceUb raceNaReadAtomicWriteProg

-- 5. NA-Read vs Deallocate → UB: Data race
private def raceNaReadDeallocProg : Program :=
  mkTwoThreadProg
    []
    (.Intrinsic .Deallocate
      [.Load (.Local dtMPtr), .Constant (.Int 4) dtU32Ty, .Constant (.Int 4) dtU32Ty]
      (.Local dtMRet) (some (dtBb 3)))
    []
    (.Switch (.Load (.Deref (.Load (.Local dtWArg)) dtI32Ty)) ⟨[]⟩ (dtBb 1))
    (deallocAfterJoin := false)

#guard hasDataRaceUb raceNaReadDeallocProg 100

-- 6. Benign: ZST write vs non-atomic write (matching `zst_race.rs`) → MachineStop
private def benignZstRaceProg : Program :=
  mkTwoThreadProg
    [.Assign (.Deref (.Load (.Local dtMPtr)) dtI32Ty) (.Constant (.Int 42) dtI32Ty)]
    (.Goto (dtBb 3))
    [.Assign (.Deref (.Load (.Local dtWArg)) unitTy) (.Tuple [] unitTy)]
    .Return

#guard allSeedsMachineStop benignZstRaceProg

-- 7. Benign: Concurrent NA-Read vs NA-Read → MachineStop
private def benignNaReadNaReadProg : Program :=
  mkTwoThreadProg
    [.Assign (.Local dtMTmp) (.Load (.Deref (.Load (.Local dtMPtr)) dtI32Ty))]
    (.Goto (dtBb 3))
    []
    (.Switch (.Load (.Deref (.Load (.Local dtWArg)) dtI32Ty)) ⟨[]⟩ (dtBb 1))

#guard allSeedsMachineStop benignNaReadNaReadProg

-- 8. Benign: Concurrent NA-Read vs Atomic-Read → MachineStop
private def benignNaReadAtomicReadProg : Program :=
  mkTwoThreadProg
    []
    (.Intrinsic .AtomicLoad [.Load (.Local dtMPtr)] (.Local dtMTmp) (some (dtBb 3)))
    []
    (.Switch (.Load (.Deref (.Load (.Local dtWArg)) dtI32Ty)) ⟨[]⟩ (dtBb 1))

#guard allSeedsMachineStop benignNaReadAtomicReadProg

-- 9. Benign: Failing CAS (`999 ≠ 7`) vs concurrent NA-Read → MachineStop
private def benignNaReadFailingCasProg : Program :=
  mkTwoThreadProg
    []
    (.Intrinsic .AtomicCompareExchange
      [.Load (.Local dtMPtr), .Constant (.Int 999) dtI32Ty, .Constant (.Int 1) dtI32Ty]
      (.Local dtMTmp) (some (dtBb 3)))
    []
    (.Switch (.Load (.Deref (.Load (.Local dtWArg)) dtI32Ty)) ⟨[]⟩ (dtBb 1))

#guard allSeedsMachineStop benignNaReadFailingCasProg

end RuntimeDataRaceTests

/-! ## Section 2: Verified Iris CAS Message-Passing Showcase (`casMpProg`) -/

section CasMpProgram

def rcMainName : FnName := ⟨⟨0⟩⟩
def rcWorkerName : FnName := ⟨⟨1⟩⟩

def rcU32Ty : Ty := .Int { signed := .Unsigned, size := Size.fromBytesConst 4 }
def rcI32Ty : Ty := .Int { signed := .Signed, size := Size.fromBytesConst 4 }
def rcPairTy : Ty := .Tuple [(⟨0⟩, rcI32Ty), (⟨4⟩, rcI32Ty)] ⟨⟨8⟩, ⟨2⟩, none⟩ none
def rcRawPtrTy : Ty := .Ptr (.Raw .None)
def rcFnPtrTy : Ty := .Ptr .FnPtr

private abbrev rcSz4 : Size := Size.fromBytesConst 4
private abbrev rcSz8 : Size := Size.fromBytesConst 8
private abbrev rcAl4 : Align := ⟨2⟩
private abbrev rcAl8 : Align := ⟨3⟩

def rcMRet : LocalName := ⟨⟨0⟩⟩
def rcMPtr : LocalName := ⟨⟨1⟩⟩
def rcMTid : LocalName := ⟨⟨2⟩⟩
def rcMOld : LocalName := ⟨⟨3⟩⟩

def rcWRet : LocalName := ⟨⟨0⟩⟩
def rcWArg : LocalName := ⟨⟨1⟩⟩

def rcBb (n : UInt32) : BbName := ⟨⟨n⟩⟩

private def rcDerefPair (loc : LocalName) : PlaceExpr :=
  .Deref (.Load (.Local loc)) rcPairTy

def rcMainFn : Function := {
  locals := { entries := [
    (rcMRet, unitTy), (rcMPtr, rcRawPtrTy), (rcMTid, rcU32Ty), (rcMOld, rcI32Ty)
  ] }
  args := []
  ret := rcMRet
  calling_convention := .C
  blocks := { entries := [
    (rcBb 0, {
      statements := [.StorageLive rcMPtr, .StorageLive rcMTid, .StorageLive rcMOld]
      terminator := .Intrinsic .Allocate
        [.Constant (.Int 8) rcU32Ty, .Constant (.Int 4) rcU32Ty] (.Local rcMPtr) (some (rcBb 1))
      kind := .Regular
    }),
    (rcBb 1, {
      statements := [.Assign (.Deref (.Load (.Local rcMPtr)) rcI32Ty) (.Constant (.Int 0) rcI32Ty)]
      terminator := .Intrinsic .Spawn
        [.Constant (.FnPointer rcWorkerName) rcFnPtrTy, .Load (.Local rcMPtr)] (.Local rcMTid) (some (rcBb 2))
      kind := .Regular
    }),
    (rcBb 2, {
      statements := []
      terminator := .Intrinsic .AtomicCompareExchange
        [.Load (.Local rcMPtr), .Constant (.Int 1) rcI32Ty, .Constant (.Int 2) rcI32Ty]
        (.Local rcMOld) (some (rcBb 3))
      kind := .Regular
    }),
    (rcBb 3, {
      statements := []
      terminator := .Switch (.Load (.Local rcMOld)) ⟨[(1, rcBb 4)]⟩ (rcBb 2)
      kind := .Regular
    }),
    (rcBb 4, {
      statements := [.Assign (.Local rcMOld) (.Load (.Field (rcDerefPair rcMPtr) 1))]
      terminator := .Intrinsic .PrintStdout [.Load (.Local rcMOld)] (.Local rcMRet) (some (rcBb 5))
      kind := .Regular
    }),
    (rcBb 5, {
      statements := []
      terminator := .Intrinsic .Join [.Load (.Local rcMTid)] (.Local rcMRet) (some (rcBb 6))
      kind := .Regular
    }),
    (rcBb 6, {
      statements := []
      terminator := .Intrinsic .Exit [] (.Local rcMRet) (some (rcBb 6))
      kind := .Regular
    })
  ] }
  start := rcBb 0
  implicit_writes := false
}

def rcWorkerFn : Function := {
  locals := { entries := [(rcWRet, unitTy), (rcWArg, rcRawPtrTy)] }
  args := [rcWArg]
  ret := rcWRet
  calling_convention := .C
  blocks := { entries := [
    (rcBb 0, {
      statements := [.Assign (.Field (rcDerefPair rcWArg) 1) (.Constant (.Int 42) rcI32Ty)]
      terminator := .Intrinsic .AtomicStore
        [.Load (.Local rcWArg), .Constant (.Int 1) rcI32Ty] (.Local rcWRet) (some (rcBb 1))
      kind := .Regular
    }),
    (rcBb 1, {
      statements := []
      terminator := .Return
      kind := .Regular
    })
  ] }
  start := rcBb 0
  implicit_writes := false
}

/-- Multi-threaded CAS message-passing showcase: `worker` stores non-atomic payload `42`
and releases atomic flag `1`; `main` spins on `AtomicCompareExchange(flag, 1, 2)`, extracts
ownership of the non-atomic payload, reads `42`, prints `"42\n"`, joins `worker`, and exits. -/
def casMpProg : Program := {
  functions := { entries := [(rcMainName, rcMainFn), (rcWorkerName, rcWorkerFn)] }
  start := rcMainName
  globals := { entries := [] }
  traits := { entries := [] }
  vtables := { entries := [] }
}

def casMpExpectedStdout : String := "42\n"

def casMpTermOk (info : TerminationInfo) (out err : String) : Prop :=
  match info with
  | .MachineStop | .MemoryLeak => out = casMpExpectedStdout ∧ err = ""
  | .Deadlock => True
  | _ => False

def casMpTermPost {GF : BundledGFunctors} [OutputGS GF] (info : TerminationInfo) : IProp GF :=
  match info with
  | .MachineStop | .MemoryLeak =>
    iprop(output_is .Stdout casMpExpectedStdout ∗ output_is .Stderr "")
  | .Deadlock => iprop(True)
  | _ => iprop(False)

theorem casMpTermPost_sound {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (info : TerminationInfo) (out err : String) :
    iprop(output_interp out err ∗ casMpTermPost info) ⊢@{IProp GF} |={⊤}=>
      ⌜casMpTermOk info out err⌝ := by
  cases info with
  | MachineStop | MemoryLeak =>
    unfold casMpTermPost casMpTermOk
    iintro ⟨Hauth, Hout, Herr⟩
    ihave %hout := output_agree .Stdout out err casMpExpectedStdout $$ Hauth Hout
    ihave %herr := output_agree .Stderr out err "" $$ Hauth Herr
    imodintro; ipureintro; exact ⟨hout.symm, herr.symm⟩
  | Deadlock =>
    unfold casMpTermPost casMpTermOk
    iintro _; imodintro; ipureintro; trivial
  | Ub _ | Abort | IllFormed _ =>
    unfold casMpTermPost
    iintro ⟨_, %Hf⟩; exfalso; exact Hf

theorem casMpProg_wf : casMpProg.Wf X86_64 := by
  unfold Program.Wf; decide +kernel

theorem casMpProg_initOk : casMpProg.InitOk X86_64 = true := by
  decide +kernel

theorem casMpProg_noInt2Ptr : casMpProg.noInt2Ptr = true := by
  decide

#guard (List.range 15).all fun seed =>
  let r := runBasicProgramPure X86_64 casMpProg seed 2000
  ((r.outcome == .Terminated .MachineStop) || (r.outcome == .Terminated .MemoryLeak)) &&
    r.stdout == casMpExpectedStdout && r.stderr == ""

end CasMpProgram

section CasMpProof

private abbrev rcPtr := ThinPointer (BasicProvenance Unit)
private abbrev rcPlace (p : rcPtr) : Place (BasicProvenance Unit) :=
  { ptr := p.widen none, aligned := true }

private def rcField1Ptr (p : rcPtr) : rcPtr :=
  { addr := p.addr + 4, provenance := p.provenance }

private def rcMpN : Namespace := nroot .@ "rcMp"
private def rcJoinN : Namespace := nroot .@ "rcJoin"

private def rcI32Bytes (n : UInt8) : List ByteVal :=
  [.Init n none, .Init 0 none, .Init 0 none, .Init 0 none]

private theorem rc_encode_i32_0 : Ty.encode X86_64 rcI32Ty (.Int 0) = .ret (rcI32Bytes 0) := by
  unfold Ty.encode; rfl
private theorem rc_encode_i32_1 : Ty.encode X86_64 rcI32Ty (.Int 1) = .ret (rcI32Bytes 1) := by
  unfold Ty.encode; rfl
private theorem rc_encode_i32_2 : Ty.encode X86_64 rcI32Ty (.Int 2) = .ret (rcI32Bytes 2) := by
  unfold Ty.encode; rfl

private theorem rc_decode_i32_0 :
    OptionT.run (Ty.decode X86_64 rcI32Ty (rcI32Bytes 0)) = .ret (some (.Int 0)) := by
  unfold Ty.decode; rfl
private theorem rc_decode_i32_1 :
    OptionT.run (Ty.decode X86_64 rcI32Ty (rcI32Bytes 1)) = .ret (some (.Int 1)) := by
  unfold Ty.decode; rfl
private theorem rc_decode_i32_2 :
    OptionT.run (Ty.decode X86_64 rcI32Ty (rcI32Bytes 2)) = .ret (some (.Int 2)) := by
  unfold Ty.decode; rfl

private def rcMpInv {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (p : rcPtr) : IProp GF :=
  iprop(
    alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (rcI32Bytes 0) ∨
    (alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (rcI32Bytes 1) ∗
      place_pts X86_64 env (rcPlace (rcField1Ptr p)) (.own 1) (.Int 42) rcI32Ty) ∨
    alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (rcI32Bytes 2))

private instance rc_place_pts_timeless {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (v : Value (BasicProvenance Unit)) (ty : Ty) :
    Timeless (PROP := IProp GF) (place_pts X86_64 env p dq v ty) := by
  unfold place_pts place_pts_raw; infer_instance

private instance rc_ptr_inbounds_persistent {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (p : ThinPointer (BasicProvenance Unit)) (off : Int) :
    Persistent (PROP := IProp GF) (ptr_inbounds_alive X86_64 p off .discard) := by
  unfold ptr_inbounds_alive; split <;> infer_instance

private instance rc_mpInv_timeless {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (p : rcPtr) :
    Timeless (PROP := IProp GF) (rcMpInv env id p) := by
  unfold rcMpInv; infer_instance

private theorem rc_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl

private theorem rc_step_fupd_intro {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : IProp GF) : P ⊢ |={⊤,∅}=> ▷ |={∅,⊤}=> P := by
  iintro HP; iapply fupd_mask_intro; · simp
  iintro Hclose; imodintro; imod Hclose; imodintro; iexact HP

private theorem rc_coPset_sub_top (N : Namespace) : ↑N ⊆ (⊤ : CoPset) := by
  intro _ _; exact CoPset.mem_full

private theorem rc_i32_noSafe : rcI32Ty.hasNoSafePtrs = true := by
  unfold rcI32Ty Ty.hasNoSafePtrs; rfl

private theorem rc_u32_noSafe : rcU32Ty.hasNoSafePtrs = true := by
  unfold rcU32Ty Ty.hasNoSafePtrs; rfl

private theorem rc_rawPtr_noSafe : rcRawPtrTy.hasNoSafePtrs = true := by
  unfold rcRawPtrTy Ty.hasNoSafePtrs; rfl

private theorem rc_unit_wf (prog : Program) : unitTy.Wf X86_64 prog := by
  unfold Ty.Wf unitTy Ty.checkWf; rfl

private theorem rc_i32_wf (prog : Program) : rcI32Ty.Wf X86_64 prog := by
  unfold Ty.Wf rcI32Ty Ty.checkWf; rfl

private theorem rc_u32_wf (prog : Program) : rcU32Ty.Wf X86_64 prog := by
  unfold Ty.Wf rcU32Ty Ty.checkWf; rfl

private theorem rc_rawPtr_wf (prog : Program) : rcRawPtrTy.Wf X86_64 prog := by
  unfold Ty.Wf rcRawPtrTy Ty.checkWf PtrType.checkWf; rfl

private theorem rc_iwp_wand_of {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {H : iHandler E GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree E (Except TerminationInfo α)} {P : IProp GF} {Φ Ψ : α → IProp GF}
    (ht : P ⊢ iwp_itree H TermPost t Φ) :
    ⊢ P -∗ (∀ x, Φ x -∗ Ψ x) -∗ iwp_itree H TermPost t Ψ := by
  iintro HP Hk
  ihave Hw := ht $$ HP
  ihave Hf := iwp_itree_frame_r H TermPost t Φ (iprop(∀ x, Φ x -∗ Ψ x)) $$ Hk Hw
  iapply iwp_itree_mono $$ Hf
  intro x; iintro ⟨Hφ, Hk⟩
  iapply Hk $$ Hφ

private theorem rc_iwp_wand_emp {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {H : iHandler E GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree E (Except TerminationInfo α)} {Φ Ψ : α → IProp GF}
    (ht : (emp : IProp GF) ⊢ iwp_itree H TermPost t Φ) :
    (∀ x, Φ x -∗ Ψ x) ⊢ iwp_itree H TermPost t Ψ := by
  iintro Hk
  iapply (rc_iwp_wand_of ht) $$ [] Hk
  itrivial

private theorem rc_place_pts_to_uninit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts X86_64 env p dq v ty ⊢@{IProp GF} place_pts_uninit X86_64 env p dq ty := by
  unfold place_pts place_pts_uninit
  iintro ⟨%bs, _, Hraw, _⟩; iexists bs; iexact Hraw

private theorem rc_valValid_unit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢ val_valid X86_64 env unitValue unitTy := by
  iintro _; unfold val_valid unitValue unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩

private theorem rc_valValid_i32 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int)
    (hi : IntType.canRepresent { signed := .Signed, size := Size.fromBytesConst 4 } i = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int i) rcI32Ty := by
  iintro _; unfold val_valid rcI32Ty; ipureintro; exact hi

private theorem rc_valValid_u32 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int)
    (hi : IntType.canRepresent { signed := .Unsigned, size := Size.fromBytesConst 4 } i = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int i) rcU32Ty := by
  iintro _; unfold val_valid rcU32Ty; ipureintro; exact hi

private theorem rc_valValid_rawPtr {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : rcPtr)
    (hpos : p.addr > 0)
    (hinb8 : SpecInt.inBounds (p.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Ptr (p.widen none)) rcRawPtrTy := by
  iintro _
  unfold val_valid rcRawPtrTy ptr_valid
  isplitr
  · ipureintro
    have hps : Target.ptrSize X86_64 = ⟨8⟩ := rfl
    simp [ThinPointer.widen, hps, SpecInt.inBounds, SpecInt.bringInBounds, Size.isZero] at hinb8 ⊢
    change p.addr + 8 = Int.emod (p.addr + 8) 18446744073709551616 at hinb8
    change p.addr = Int.emod p.addr 18446744073709551616
    have hm : (0 : Int) < 18446744073709551616 := by decide
    have hlt8 : Int.emod (p.addr + 8) 18446744073709551616 < 18446744073709551616 :=
      Int.emod_lt_of_pos _ hm
    rw [← hinb8] at hlt8
    have hp0 : (0 : Int) ≤ p.addr := Int.le_of_lt hpos
    have hlt : p.addr < 18446744073709551616 :=
      Int.lt_trans (Int.lt_add_of_pos_right p.addr (by decide)) hlt8
    exact (Int.emod_eq_of_lt hp0 hlt).symm
  isplitr; · ipureintro; exact trivial
  dsimp only [PtrType.safePointee]; itrivial

private theorem rc_inbounds4_of_add8 (addr : Int) (hpos : addr > 0)
    (hinb8 : SpecInt.inBounds (addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds (addr + 4) .Unsigned (Target.ptrSize X86_64) = true := by
  have hps : Target.ptrSize X86_64 = ⟨8⟩ := rfl
  simp [hps, SpecInt.inBounds, SpecInt.bringInBounds, Size.isZero] at hinb8 ⊢
  change addr + 8 = Int.emod (addr + 8) 18446744073709551616 at hinb8
  change addr + 4 = Int.emod (addr + 4) 18446744073709551616
  have hm : (0 : Int) < 18446744073709551616 := by decide
  have hlt8 : Int.emod (addr + 8) 18446744073709551616 < 18446744073709551616 :=
    Int.emod_lt_of_pos _ hm
  rw [← hinb8] at hlt8
  exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

private theorem rc_unit_uninit_to_pts {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : Place (BasicProvenance Unit)) :
    place_pts_uninit X86_64 env p (.own 1) unitTy ⊢@{IProp GF}
      place_pts X86_64 env p (.own 1) unitValue unitTy := by
  unfold place_pts_uninit place_pts place_pts_raw
  iintro ⟨%bs, Hraw⟩
  icases Hraw with ⟨%id, %kind, %baddr, %asz, %aal, %off, %sz, %al, ⟨%h1, %h2, %h3, %hl, %h5, %h6, %hlen⟩, #Hinfo, Hsl⟩
  have hsz : sz = Size.ZERO :=
    (LayoutStrategy.Sized.inj (Option.some.inj (hl.symm.trans (rfl : unitTy.layout? X86_64 = _)))).1
  subst hsz
  have hnil : bs = [] := by cases bs with | nil => rfl | cons _ _ => cases hlen
  subst hnil
  iexists []
  isplitr
  · ipureintro
    unfold Ty.encode unitTy unitValue
    simp [assertM, SpecList.len, Size.bytesNat, Ty.encodeTupleFields]; rfl
  isplitl [Hsl]
  · iexists id, kind, baddr, asz, aal, off, Size.ZERO, al
    isplitr; · ipureintro; exact ⟨h1, h2, h3, hl, h5, h6, hlen⟩
    isplitr; · iexact Hinfo
    iexact Hsl
  · iapply (rc_valValid_unit env); itrivial

private theorem rc_splitPairPts {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (addr : Address)
    (hal : rcAl4.isAligned addr = true) :
    let p : rcPtr := { addr := addr, provenance := some (id, ()) }
    alloc_info (T := X86_64) (GF := GF) id .Heap addr rcSz8 rcAl4 ∗
      alloc_alive (T := X86_64) id .Heap rcSz8 (.own 1) ∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (List.replicate rcSz8.bytesNat .Uninit) ⊢@{IProp GF}
      |={⊤}=>
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts_uninit X86_64 env (rcPlace p) (.own 1) rcI32Ty ∗
      place_pts_uninit X86_64 env (rcPlace (rcField1Ptr p)) (.own 1) rcI32Ty := by
  intro p
  iintro ⟨#Hinfo, Halive, Hslice⟩
  ihave Hpers := alloc_alive_persist (T := X86_64) id .Heap rcSz8 (.own 1) $$ Halive
  imod Hpers with #HaliveD
  imodintro
  have hrep : List.replicate rcSz8.bytesNat (AbstractByte.Uninit : ByteVal) =
      List.replicate rcSz4.bytesNat .Uninit ++ List.replicate rcSz4.bytesNat .Uninit := by decide
  rw [hrep]
  icases (alloc_slice_pts_append id ⟨0⟩ (.own 1) (List.replicate rcSz4.bytesNat .Uninit)
    (List.replicate rcSz4.bytesNat .Uninit)).mp $$ Hslice with ⟨Hsl0, Hsl1⟩
  have h4b : ({ log2 := 2 } : Align).bytes = 4 := rfl
  have hmod : addr % 4 = 0 := by
    change Int.emod addr 4 = 0; rw [← h4b]
    exact beq_iff_eq.mp (by simpa only [Align.isAligned, rcAl4] using hal)
  have hal1 : rcAl4.isAligned (addr + 4) = true := by
    have h4m : Int.emod (addr + 4) 4 = 0 := by
      change (addr + 4) % 4 = 0; rw [Int.add_emod, hmod]; decide
    simpa only [Align.isAligned, rcAl4, h4b, beq_iff_eq] using h4m
  isplitr
  · unfold ptr_inbounds_alive
    simp only [show (4 : Int) ≠ 0 by decide, ↓reduceIte, show (4 : Int) > 0 by decide]
    iexists id, .Heap, addr, rcSz8, rcAl4
    isplitr; · ipureintro; refine ⟨rfl, by simp [p], by simp [p, Size.bytes]; decide⟩
    isplitr; · iexact Hinfo
    iexact HaliveD
  isplitl [Hsl0]
  · unfold place_pts_uninit place_pts_raw rcPlace
    iexists (List.replicate rcSz4.bytesNat .Uninit)
    iexists id, .Heap, addr, rcSz8, rcAl4, ⟨0⟩, rcSz4, rcAl4
    isplitr
    · ipureintro; refine ⟨rfl, rfl, ?_, rfl, rfl, hal, List.length_replicate⟩
      simp [p, Size.bytes, ThinPointer.widen]
    isplitr; · iexact Hinfo
    iexact Hsl0
  · unfold place_pts_uninit place_pts_raw rcPlace rcField1Ptr
    iexists (List.replicate rcSz4.bytesNat .Uninit)
    iexists id, .Heap, addr, rcSz8, rcAl4, ⟨4⟩, rcSz4, rcAl4
    isplitr
    · ipureintro; refine ⟨rfl, rfl, ?_, rfl, rfl, hal1, List.length_replicate⟩
      simp only [p, Size.bytes, ThinPointer.widen]
      rw [Int.add_comm addr 4, Int.add_sub_cancel]; rfl
    isplitr; · iexact Hinfo
    rw [show (⟨4⟩ : Offset) = ⟨({ raw := 0 } : Offset).bytesNat +
        (List.replicate rcSz4.bytesNat (AbstractByte.Uninit : ByteVal)).length⟩ by decide]
    iexact Hsl1

private theorem rc_place_pts_i32_0_to_slice {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (addr : Address) :
    let p : rcPtr := { addr := addr, provenance := some (id, ()) }
    alloc_info (T := X86_64) (GF := GF) id .Heap addr rcSz8 rcAl4 ∗
      place_pts X86_64 env (rcPlace p) (.own 1) (.Int 0) rcI32Ty ⊢@{IProp GF}
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (rcI32Bytes 0) := by
  intro p
  iintro ⟨#Hinfo, Hpts⟩
  unfold place_pts place_pts_raw
  icases Hpts with ⟨%bs, %henc, ⟨%id', %kind', %ba', %asz', %aal', %off', %sz', %al', ⟨_, %hprov', %hoff', _, _, _, _⟩, #Hinfo', Hsl⟩, _⟩
  have hbs : bs = rcI32Bytes 0 := by
    have h0 := henc.symm.trans rc_encode_i32_0
    cases h0; rfl
  subst hbs
  have hid : id' = id := by
    simpa [rcPlace, p, ThinPointer.widen] using hprov'.symm
  subst id'
  ihave ⟨_, %hba, _, _⟩ := alloc_info_agree id .Heap kind' addr ba' rcSz8 asz' rcAl4 aal' $$ Hinfo Hinfo'
  subst ba'
  have hoff0 : off' = ⟨0⟩ := by
    cases off' with | mk ob =>
    congr 1; simpa [Size.bytes, rcPlace, p, ThinPointer.widen] using hoff'
  subst hoff0
  iexact Hsl

private theorem rc_evalValue_constant_fnPointer
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (th : Thread (BasicMem X86_64)) (env : GlobalEnv (BasicMem X86_64))
    (fnName : FnName) (ptr : rcPtr) (ty : Ty)
    (hget : env.fn_ptrs.get fnName = some ptr) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (th.evalValueLang env (.Constant (.FnPointer fnName) ty)).run
        (fun res => iprop(⌜res = ((.Ptr (ptr.widen none), ty), th)⌝)) := by
  have heval : env.evalConstant (.FnPointer fnName) = Pure.pure (.Ptr (ptr.widen none)) := by
    unfold GlobalEnv.evalConstant; dsimp only
    have hidx : (liftM (env.fn_ptrs.indexAtM fnName) : ResultPanicM rcPtr) = Pure.pure ptr := by
      simp [SpecMap.indexAtM, hget, Option.unwrapM]
    rw [hidx]; rfl
  have heq : th.evalValueLang env (.Constant (.FnPointer fnName) ty) =
      pure ((.Ptr (ptr.widen none), ty), th) := by
    unfold Thread.evalValueLang; rw [heval]; rfl
  rw [heq]; dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  iintro _; imodintro; ipureintro; rfl

private theorem rc_evalPlace_deref_field1
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (env : GlobalEnv (BasicMem X86_64))
    (fr : StackFrame (BasicMem X86_64)) (loc : LocalName) (locPtr p : rcPtr) (dq : DFrac)
    (hloc : fr.locals.get loc = some locPtr)
    (hlty : fr.func.locals.get loc = some rcRawPtrTy)
    (hal : rcAl4.isAligned p.addr = true)
    (hinb4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true) :
    let th : Thread (BasicMem X86_64) := { stack := [fr], state := .Enabled, unwind_payloads := [] }
    iprop(ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env (rcPlace locPtr) dq (.Ptr (p.widen none)) rcRawPtrTy) ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (th.evalPlaceLang env (.Field (rcDerefPair loc) 1)).run
        (fun res => iprop(⌜res = ((rcPlace (rcField1Ptr p), rcI32Ty), th)⌝ ∗
          ptr_inbounds_alive X86_64 p 4 .discard ∗
          place_pts X86_64 env (rcPlace locPtr) dq (.Ptr (p.widen none)) rcRawPtrTy)) := by
  intro th
  have hwf : rcRawPtrTy.Wf X86_64 env.prog := by unfold Ty.Wf rcRawPtrTy Ty.checkWf PtrType.checkWf; rfl
  refine iwp_evalPlace_field H_conc TermPost th env (rcDerefPair loc) 1 _ _ ?_
  refine iwp_evalPlace_deref_raw H_conc NoErrPost th env (.Load (.Local loc)) rcPairTy _ _ ?_
  iintro ⟨Hpib, Hlp⟩
  ihave Hld := (iwp_evalValue_load_local_noSafePtrs H_conc NoErrPost th env fr loc rcRawPtrTy locPtr dq
    (.Ptr (p.widen none)) rfl hlty hloc hwf (by unfold rcRawPtrTy Ty.hasNoSafePtrs; rfl) :
    place_pts X86_64 env (rcPlace locPtr) dq (.Ptr (p.widen none)) rcRawPtrTy ⊢ _) $$ Hlp
  ihave HldF := iwp_itree_frame_r (lang_iHandler X86_64 H_conc LeakPost) NoErrPost _ _
    (ptr_inbounds_alive X86_64 p 4 .discard) $$ Hpib Hld
  iapply iwp_itree_mono $$ HldF
  intro ((v, ty), th1); iintro ⟨⟨%heq, Hlp'⟩, Hpib'⟩
  injection heq with hvt hth1; injection hvt with hv hty; subst hv hty hth1
  iexists p.widen none, (.Raw .None), (.Sized rcSz8 rcAl4), rcAl4
  isplitr; · ipureintro; refine ⟨rfl, rfl, rfl, rfl, rfl⟩
  iexists [(⟨0⟩, rcI32Ty), (⟨4⟩, rcI32Ty)], ⟨⟨8⟩, ⟨2⟩, none⟩, none, ⟨4⟩, rcI32Ty,
    (.Sized rcSz8 rcAl4), rcSz8, (.Sized rcSz4 rcAl4), DFrac.discard
  isplitr
  · ipureintro
    exact ⟨rfl, by decide, by decide, rfl, rfl, rfl, by decide, rfl, by decide, hinb4⟩
  · isplitl [Hpib']; · dsimp only [ThinPointer.widen, Size.bytes]; iexact Hpib'
    iintro Hpib''
    isplitr
    · ipureintro
      simp [rcPlace, rcField1Ptr, rcAl4, hal, ThinPointer.widen, LayoutStrategy.isSized, Size.bytes]
    · isplitl [Hpib'']; · dsimp only [ThinPointer.widen, Size.bytes]; iexact Hpib''
      iexact Hlp'

private theorem rc_mapStateM_nil {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (env : GlobalEnv (BasicMem T)) (th : Thread (BasicMem T))
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    Φ ([], th) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (SpecList.mapStateM [] th fun arg t => t.evalValueLang env arg).run Φ := by
  dsimp only [SpecList.mapStateM, ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  exact fupd_intro

private theorem rc_mapStateM_cons {T : Type} [Target T]
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS T GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem T)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (env : GlobalEnv (BasicMem T)) (th : Thread (BasicMem T))
    (e : ValueExpr) (es : List ValueExpr)
    (Φ : SpecList (Value (BasicProvenance Unit) × Ty) × Thread (BasicMem T) → IProp GF) :
    iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost (th.evalValueLang env e).run
      (fun (v, th1) =>
        iwp_itree (lang_iHandler T H_conc LeakPost) NoErrPost
          (SpecList.mapStateM es th1 fun arg t => t.evalValueLang env arg).run
          (fun (vs, th2) => Φ (v :: vs, th2))) ⊢
      iwp_itree (lang_iHandler T H_conc LeakPost) TermPost
        (SpecList.mapStateM (e :: es) th fun arg t => t.evalValueLang env arg).run Φ := by
  have hcons : SpecList.mapStateM (e :: es) th (fun arg t => t.evalValueLang env arg) = (do
      let (b, s1) ← th.evalValueLang env e
      let (bs, s2) ← SpecList.mapStateM es s1 fun arg t => t.evalValueLang env arg
      Pure.pure (b :: bs, s2)) := rfl
  rw [hcons]
  iintro H1
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply iwp_itree_mono $$ H1
  intro (v, th1); iintro H2
  iapply (iwp_itree_noErr_bind (lang_iHandler T H_conc LeakPost) TermPost)
  iapply iwp_itree_mono $$ H2
  intro (vs, th2); iintro Hφ
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  imodintro; iexact Hφ

private theorem rc_fnFromPtr_worker {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (m₀ : Machine (BasicMem X86_64)) (start_fn : Function) (ret_ty : Ty)
    (t₀ : Thread (BasicMem X86_64)) (retPtr : rcPtr) (retId : AllocId)
    (hpost : MachineNewPost X86_64 casMpProg .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId) :
    listSep (fn_init_res X86_64 m₀.toGlobalEnv) m₀.toGlobalEnv.prog.functions.entries ⊢@{IProp GF}
      ∃ workerPtr,
        ⌜m₀.toGlobalEnv.fn_ptrs.get rcWorkerName = some workerPtr ∧
          0 < workerPtr.addr ∧
          m₀.toGlobalEnv.fnFromPtr (.Ptr (workerPtr.widen none)) = .ret (.ok rcWorkerFn)⌝ := by
  have hentries : m₀.toGlobalEnv.prog.functions.entries = [(rcMainName, rcMainFn), (rcWorkerName, rcWorkerFn)] := by
    change m₀.prog.functions.entries = _; rw [hpost.prog_eq]; rfl
  rw [hentries]
  dsimp only [listSep, fn_init_res]
  iintro ⟨⟨%ptr0, %id0, ⟨%hget0, %hprov0, _⟩, _, Hal0⟩, ⟨%ptr1, %id1, ⟨%hget1, %hprov1, %hpos1⟩, _, Hal1⟩, _⟩
  by_cases hne_ptr : ptr0 = ptr1
  · subst hne_ptr
    have hid : id0 = id1 := by
      have : (some (id0, ()) : Option (AllocId × Unit)) = some (id1, ()) := hprov0.symm.trans hprov1
      exact (Prod.mk.inj (Option.some.inj this)).1
    subst hid
    icombine Hal0 Hal1 gives %hv
    exfalso
    have h1 : (1 : Qp) + 1 ≤ 1 := hv
    have h2 : ((1 : Qp) : Rat) + ((1 : Qp) : Rat) ≤ ((1 : Qp) : Rat) := h1
    have hone : ((1 : Qp) : Rat) = 1 := by simp
    rw [hone] at h2
    exact absurd h2 (by decide +kernel)
  iexists ptr1
  ipureintro
  refine ⟨hget1, hpos1, fnFromPtr_of_fn_ptrs_dom m₀.toGlobalEnv rcWorkerName rcWorkerFn ptr1 ?_ hget1 ?_ ?_⟩
  · change m₀.prog.functions.get rcWorkerName = some rcWorkerFn; rw [hpost.prog_eq]; rfl
  · intro ⟨a', pr'⟩
    rcases ptr1 with ⟨a1, pr1⟩
    change (a' == a1 && pr' == pr1) = true ↔ _
    simp only [Bool.and_eq_true, beq_iff_eq]
    cases pr' with
    | none => cases pr1 <;> simp
    | some p' =>
      rcases p' with ⟨⟨id'⟩, ⟨⟩⟩
      cases pr1 with
      | none => simp
      | some p1 => rcases p1 with ⟨⟨id1'⟩, ⟨⟩⟩; simp
  · intro name ptr' hmem hpeq
    subst hpeq
    rcases hpost.fn_ptrs_dom name ptr' hmem with ⟨hg', f0, hf0⟩
    have hcases : name = rcMainName ∨ name = rcWorkerName := by
      change casMpProg.functions.get name = some f0 at hf0
      unfold casMpProg at hf0
      rcases name with ⟨⟨s⟩⟩
      by_cases h0 : s = 0
      · left; simp [h0]; rfl
      · by_cases h1 : s = 1
        · right; simp [h1]; rfl
        · exfalso
          have hgetn : (SpecMap.mk [(rcMainName, rcMainFn), (rcWorkerName, rcWorkerFn)]).get ⟨⟨s⟩⟩ = none := by
            unfold SpecMap.get List.find?
            have hc0 : (compare rcMainName ⟨⟨s⟩⟩ == .eq) = false := by
              simp only [beq_eq_false_iff_ne]; intro hc
              exact h0 (by cases (Std.LawfulEqOrd.eq_of_compare hc : rcMainName = ⟨⟨s⟩⟩); rfl)
            have hc1 : (compare rcWorkerName ⟨⟨s⟩⟩ == .eq) = false := by
              simp only [beq_eq_false_iff_ne]; intro hc
              exact h1 (by cases (Std.LawfulEqOrd.eq_of_compare hc : rcWorkerName = ⟨⟨s⟩⟩); rfl)
            simp [hc0, hc1]
          change (SpecMap.mk [(rcMainName, rcMainFn), (rcWorkerName, rcWorkerFn)]).get ⟨⟨s⟩⟩ = some f0 at hf0
          rw [hgetn] at hf0; cases hf0
    rcases hcases with rfl | rfl
    · exact absurd (Option.some.inj (hget0.symm.trans hg')) hne_ptr
    · rfl

private def rcMainLocs1 (retPtr : rcPtr) : SpecMap LocalName rcPtr :=
  SpecMap.empty.insertOnly rcMRet retPtr

private def rcMainLocs4 (retPtr pPtr tidPtr oldPtr : rcPtr) : SpecMap LocalName rcPtr :=
  ⟨[(rcMRet, retPtr), (rcMPtr, pPtr), (rcMTid, tidPtr), (rcMOld, oldPtr)]⟩

private abbrev rcMainFrame (locs : SpecMap LocalName rcPtr) (bb : BbName) (stmt : Int) :
    StackFrame (BasicMem X86_64) := {
  func := rcMainFn
  locals := locs
  stack_pop_action := .BottomOfStack
  next_block := bb
  next_stmt := stmt
  extra := ()
}

private abbrev rcWorkerFrame (retPtr argPtr : rcPtr) (bb : BbName) (stmt : Int) :
    StackFrame (BasicMem X86_64) := {
  func := rcWorkerFn
  locals := (SpecMap.empty.insertOnly rcWRet retPtr).insertOnly rcWArg argPtr
  stack_pop_action := .BottomOfStack
  next_block := bb
  next_stmt := stmt
  extra := ()
}

private abbrev rcTh (fr : StackFrame (BasicMem X86_64)) : Thread (BasicMem X86_64) :=
  { stack := [fr], state := .Enabled, unwind_payloads := [] }

private noncomputable abbrev rcParH
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (tid : ThreadId) :
    iHandler (ConcSig (BasicMem X86_64)) MiniRustParGF :=
  parConc_iHandler (BasicMem X86_64)
    (par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost) tid

private theorem rc_par_step_fold
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (tid : ThreadId) (t : Thread (BasicMem X86_64)) :
    iwp_itree (lang_iHandler X86_64 (rcParH env tid) (casMpTermPost .MemoryLeak))
      casMpTermPost (t.stepLang env).run
      (fun t' => iprop(|={⊤}[∅]▷=>
        match t'.state with
        | .Enabled => par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost tid t'
        | .Terminated => thread_terminated tid.toNat
        | .BlockedOnJoin target =>
          thread_terminated target.toNat -∗
            par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost tid
              { t' with state := .Enabled }
        | .BlockedOnLock lid =>
          par_lock_woken lid.toNat tid -∗
            ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
              par_lock_interp physLocks ∗
              par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost tid
                { t' with state := .Enabled })) ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost tid t :=
  par_thread_steps_fold env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost tid t

/-- Worker verification: writes non-atomic payload `42` to `(*p).1`, performs atomic release
`AtomicStore(p, 1)` transferring `payload ↦ 42` into `inv rcMpN (rcMpInv env id p)`, and returns. -/
private theorem rc_worker_verify
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (γ : GName × GName)
    (id retId argId : AllocId) (addr : Address) (retPtr argPtr : rcPtr)
    (hal_p : rcAl4.isAligned addr = true)
    (hinb4 : SpecInt.inBounds (addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hr_prov : retPtr.provenance = some (retId, ()))
    (ha_prov : argPtr.provenance = some (argId, ())) :
    let p : rcPtr := { addr := addr, provenance := some (id, ()) }
    alloc_info (T := X86_64) (GF := MiniRustParGF) id .Heap addr rcSz8 rcAl4 ∗
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      inv rcMpN (rcMpInv env id p) ∗
      finish_oblig rcJoinN γ 1 emp ∗
      alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
      place_pts_uninit X86_64 env (rcPlace retPtr) (.own 1) unitTy ∗
      alloc_info (T := X86_64) argId .Stack argPtr.addr rcSz8 rcAl8 ∗
      alloc_alive (T := X86_64) argId .Stack rcSz8 (.own 1) ∗
      place_pts X86_64 env (rcPlace argPtr) (.own 1) (.Ptr (p.widen none)) rcRawPtrTy ∗
      place_pts_uninit X86_64 env (rcPlace (rcField1Ptr p)) (.own 1) rcI32Ty ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 1
        { stack := [rcWorkerFrame retPtr argPtr (rcBb 0) 0], state := .Enabled, unwind_payloads := [] } := by
  intro p
  iintro ⟨#Hinfo, #Hpib4, #Hinv, Hfin, #Hri, Hra, Hru, #Hai, Haa, Hap, Hf1u⟩
  -- Step 1 (`bb0`, stmt 0): `(*arg).1 = 42` (non-atomic write!)
  iapply (rc_par_step_fold env 1)
  iapply (iwp_stepLang_stmt_singleton (rcParH env 1) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
    (rcWorkerFrame retPtr argPtr (rcBb 0) 0) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (rcParH env 1) NoErrPost (LeakPost := casMpTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (rc_iwp_wand_of (rc_evalPlace_deref_field1 (rcParH env 1) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) env (rcWorkerFrame retPtr argPtr (rcBb 0) 0)
    rcWArg argPtr p (.own 1) rfl rfl hal_p hinb4)) $$ [Hap]
  · isplitr; · iexact Hpib4
    iexact Hap
  iintro %res ⟨%heq, _, Hap⟩
  rcases res with ⟨⟨pl, ty_dst⟩, th1⟩
  injection heq with hpt hth1; injection hpt with hpl hty; subst hpl hty hth1; dsimp only
  iapply (rc_iwp_wand_emp (iwp_evalValue_constant_int (rcParH env 1) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcWorkerFrame retPtr argPtr (rcBb 0) 0)) env 42 rcI32Ty))
  iintro %res %hc
  rcases res with ⟨⟨v, ty_src⟩, th2⟩
  injection hc with hvt hth2; injection hvt with hv hty; subst hv hty hth2; dsimp only
  isplitr; · ipureintro; exact ⟨rfl, rc_widePtrWf, rc_i32_wf env.prog⟩
  isplitl [Hf1u]; · iexact Hf1u
  isplitr; · iapply (rc_valValid_i32 env 42 (by decide)); itrivial
  iintro Hf1
  iexists [], (rcWorkerFrame retPtr argPtr (rcBb 0) 0)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (0 : Int) + 1 = 1 from rfl]
  iapply rc_step_fupd_intro
  -- Step 2 (`bb0`, terminator): `AtomicStore(p, 1)` transferring `Hf1` into `Hinv`!
  iapply (rc_par_step_fold env 1)
  iapply (iwp_stepLang_terminator_singleton (rcParH env 1) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
    (rcWorkerFrame retPtr argPtr (rcBb 0) 1) .Enabled [] env _ rfl rfl _ _ .rfl)
  iapply (iwp_evalTerminator_intrinsic rc_widePtrWf (rcParH env 1) casMpTermPost
    (LeakPost := casMpTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (rc_iwp_wand_emp (iwp_evalPlace_local (rcParH env 1) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcWorkerFrame retPtr argPtr (rcBb 0) 1))
    env rcWRet (rcWorkerFrame retPtr argPtr (rcBb 0) 1) unitTy retPtr rfl rfl rfl))
  iintro %res %hrpl
  rcases res with ⟨⟨rpl, rty⟩, th1⟩
  injection hrpl with hpt hth1; injection hpt with hrpl hty; subst hrpl hty hth1; dsimp only
  -- Evaluate 2 arguments: `[Load (Local arg), Constant 1]`
  iapply (rc_mapStateM_cons (rcParH env 1) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  iapply (rc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (rcParH env 1) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcWorkerFrame retPtr argPtr (rcBb 0) 1))
    env (rcWorkerFrame retPtr argPtr (rcBb 0) 1) rcWArg rcRawPtrTy argPtr (.own 1)
    (.Ptr (p.widen none)) rfl rfl rfl (rc_rawPtr_wf env.prog) rc_rawPtr_noSafe)) $$ Hap
  iintro %res ⟨%ha0, Hap⟩
  rcases res with ⟨a0, th2⟩
  injection ha0 with ha0 hth2; subst ha0 hth2; dsimp only
  iapply (rc_mapStateM_cons (rcParH env 1) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  iapply (rc_iwp_wand_emp (iwp_evalValue_constant_int (rcParH env 1) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcWorkerFrame retPtr argPtr (rcBb 0) 1)) env 1 rcI32Ty))
  iintro %res %ha1
  rcases res with ⟨a1, th3⟩
  injection ha1 with ha1 hth3; subst ha1 hth3; dsimp only
  iapply (rc_mapStateM_nil (rcParH env 1) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  dsimp only
  -- Now apply `iwp_evalIntrinsic_atomicStore` opening `inv rcMpN (rcMpInv env id p)`!
  iapply (iwp_evalIntrinsic_atomicStore (rcParH env 1) NoErrPost (LeakPost := casMpTermPost .MemoryLeak)
    _ env p rcRawPtrTy (.Int 1) rcI32Ty rcSz4 rcAl4 rcAl4 (rcI32Bytes 1)
    rfl rfl (by decide) (by unfold rcI32Ty GlobalEnv.checkValue ensureElseUb; simp [show ({ signed := .Signed, size := Size.fromBytesConst 4 } : IntType).canRepresent 1 = true by decide]; rfl)
    rc_encode_i32_1 hal_p (by decide))
  iexists (⊤ \ ↑rcMpN)
  imod (inv_acc (E := ⊤) (N := rcMpN) (rc_coPset_sub_top rcMpN)) $$ Hinv with ⟨>Hbody, Hclose⟩
  have hbody_slice : rcMpInv env id p ⊢@{IProp MiniRustParGF}
      ∃ old_bs, ⌜old_bs.length = (rcI32Bytes 1).length⌝ ∗
        alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) old_bs := by
    unfold rcMpInv
    iintro (H0 | (⟨H1, _⟩ | H2))
    · iexists (rcI32Bytes 0); isplitr; · ipureintro; rfl
      iexact H0
    · iexists (rcI32Bytes 1); isplitr; · ipureintro; rfl
      iexact H1
    · iexists (rcI32Bytes 2); isplitr; · ipureintro; rfl
      iexact H2
  icases hbody_slice $$ Hbody with ⟨%obs, %hlen_obs, Hflag⟩
  imodintro
  iexists id, .Heap, addr, rcSz8, rcAl4, ⟨0⟩, obs
  isplitr; · ipureintro; refine ⟨rfl, by simp [p, Size.bytes], hlen_obs⟩
  isplitr; · iexact Hinfo
  isplitl [Hflag]; · iexact Hflag
  iintro Hflag1
  imod Hclose $$ [Hflag1 Hf1]
  · imodintro; unfold rcMpInv; iright; ileft
    isplitl [Hflag1]; · iexact Hflag1
    iexact Hf1
  imodintro; dsimp only
  iexists { stack := [rcWorkerFrame retPtr argPtr (rcBb 1) 0], state := .Enabled, unwind_payloads := [] }
  isplitr; · ipureintro; exact ⟨rc_unit_wf env.prog, rfl⟩
  isplitr; · iapply (rc_valValid_unit env); itrivial
  isplitl [Hru]; · iexact Hru
  iintro Hrp
  dsimp only
  iapply rc_step_fupd_intro
  -- Step 3 (`bb1`, terminator): `Return` (`.BottomOfStack`)
  iapply (rc_par_step_fold env 1)
  iapply (iwp_stepLang_terminator_singleton (rcParH env 1) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
    (rcWorkerFrame retPtr argPtr (rcBb 1) 0) .Enabled [] env _ rfl rfl _ _ .rfl)
  ihave Hau := rc_place_pts_to_uninit env (rcPlace argPtr) (.own 1) (.Ptr (p.widen none)) rcRawPtrTy $$ Hap
  iapply (rc_iwp_wand_of (iwp_evalTerminator_return_bottom_unit (rcParH env 1) casMpTermPost
    (LeakPost := casMpTermPost .MemoryLeak) env (rcWorkerFrame retPtr argPtr (rcBb 1) 0) []
    rcWArg rcRawPtrTy retPtr argPtr retId argId rcSz8 rcAl8 (thread_terminated (1 : Int).toNat)
    (by dsimp only [rcWorkerFrame, rcWorkerFn]; decide) rfl rfl rfl rfl hr_prov ha_prov rfl (rc_unit_wf env.prog))) $$ [Hra Hrp Haa Hau Hfin]
  · isplitr; · iexact Hri
    isplitl [Hra]; · iexact Hra
    isplitl [Hrp]; · iexact Hrp
    isplitr; · iexact Hai
    isplitl [Haa]; · iexact Haa
    isplitl [Hau]; · iexact Hau
    have hfb : ⊢@{IProp MiniRustParGF}
        finish_oblig rcJoinN γ (1 : Int) emp -∗
        ▷ emp -∗
        (thread_terminated (1 : Int).toNat -∗ thread_terminated (1 : Int).toNat) -∗
        (rcParH env 1).handle .finishBottomFrame (fun _ => thread_terminated (1 : Int).toNat) := by
      dsimp only [rcParH]
      exact parConc_handle_finishBottomFrame env
        (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost rcJoinN γ (1 : Int) emp
        (fun _ => thread_terminated (1 : Int).toNat)
    iapply hfb $$ Hfin
    · imodintro; itrivial
    · iintro Ht; iexact Ht
  iintro %th' ⟨%hth', #Hterm⟩
  subst hth'; dsimp only
  iapply rc_step_fupd_intro
  iexact Hterm

/-- Main post-CAS verification (`bb4 → bb5 → bb6`): loads `(*p).1 = 42` non-atomically,
prints `"42\n"`, joins `worker`, and exits. -/
private theorem rc_main_bb4_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (γ : GName × GName)
    (retPtr pPtr tidPtr oldPtr p : rcPtr)
    (hal_p : rcAl4.isAligned p.addr = true)
    (hinb4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hstdout : env.stdout = .Stdout) :
    let locs := rcMainLocs4 retPtr pPtr tidPtr oldPtr
    ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env (rcPlace (rcField1Ptr p)) (.own 1) (.Int 42) rcI32Ty ∗
      place_pts X86_64 env (rcPlace retPtr) (.own 1) unitValue unitTy ∗
      place_pts X86_64 env (rcPlace pPtr) (.own 1) (.Ptr (p.widen none)) rcRawPtrTy ∗
      place_pts X86_64 env (rcPlace tidPtr) (.own 1) (.Int 1) rcU32Ty ∗
      place_pts_uninit X86_64 env (rcPlace oldPtr) (.own 1) rcI32Ty ∗
      join_handle rcJoinN γ 1 emp ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0
        { stack := [rcMainFrame locs (rcBb 4) 0], state := .Enabled, unwind_payloads := [] } := by
  intro locs
  iintro ⟨#Hpib4, Hf1, Hrp, Hp, Htid, Holdu, Hjh, Hout, Herr⟩
  -- `bb4`, stmt 0: `old = (*p).1` (non-atomic read of payload = 42!)
  iapply (rc_par_step_fold env 0)
  iapply (iwp_stepLang_stmt_singleton (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
    (rcMainFrame locs (rcBb 4) 0) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (rc_iwp_wand_emp (iwp_evalPlace_local (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 4) 0))
    env rcMOld (rcMainFrame locs (rcBb 4) 0) rcI32Ty oldPtr rfl rfl rfl))
  iintro %res %hd
  rcases res with ⟨⟨dpl, dty⟩, th1⟩
  injection hd with hpt hth1; injection hpt with hdpl hdty; subst hdpl hdty hth1; dsimp only
  iapply (iwp_evalValue_load_noSafePtrs (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak)
    _ env _ _ _ .rfl)
  iapply (rc_iwp_wand_of (rc_evalPlace_deref_field1 (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) env (rcMainFrame locs (rcBb 4) 0)
    rcMPtr pPtr p (.own 1) rfl rfl hal_p hinb4)) $$ [Hp]
  · isplitr; · iexact Hpib4
    iexact Hp
  iintro %res ⟨%hs, _, _⟩
  rcases res with ⟨⟨spl, sty⟩, th2⟩
  injection hs with hpt hth2; injection hpt with hspl hsty; subst hspl hsty hth2; dsimp only
  iexists (.own 1), (.Int 42)
  isplitr; · ipureintro; exact ⟨rc_i32_wf env.prog, rc_i32_noSafe⟩
  isplitl [Hf1]; · iexact Hf1
  iintro _
  isplitr; · ipureintro; exact ⟨rfl, rc_widePtrWf, rc_i32_wf env.prog⟩
  isplitl [Holdu]; · iexact Holdu
  isplitr; · iapply (rc_valValid_i32 env 42 (by decide)); itrivial
  iintro Hold
  iexists [], (rcMainFrame locs (rcBb 4) 0)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (0 : Int) + 1 = 1 from rfl]
  iapply rc_step_fupd_intro
  -- `bb4`, terminator: `PrintStdout [Load old]` → `"42\n"`!
  iapply (rc_par_step_fold env 0)
  iapply (iwp_stepLang_terminator_singleton (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
    (rcMainFrame locs (rcBb 4) 1) .Enabled [] env _ rfl rfl _ _ .rfl)
  iapply (iwp_evalTerminator_intrinsic rc_widePtrWf (rcParH env 0) casMpTermPost
    (LeakPost := casMpTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (rc_iwp_wand_emp (iwp_evalPlace_local (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 4) 1))
    env rcMRet (rcMainFrame locs (rcBb 4) 1) unitTy retPtr rfl rfl rfl))
  iintro %res %hr
  rcases res with ⟨⟨rpl, rty⟩, th3⟩
  injection hr with hpt hth3; injection hpt with hrpl hrty; subst hrpl hrty hth3; dsimp only
  iapply (rc_mapStateM_cons (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  iapply (rc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 4) 1))
    env (rcMainFrame locs (rcBb 4) 1) rcMOld rcI32Ty oldPtr (.own 1) (.Int 42)
    rfl rfl rfl (rc_i32_wf env.prog) rc_i32_noSafe)) $$ Hold
  iintro %res ⟨%ha0, _⟩
  rcases res with ⟨a0, th4⟩
  injection ha0 with ha0 hth4; subst ha0 hth4; dsimp only
  iapply (rc_mapStateM_nil (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  dsimp only
  iapply (rc_iwp_wand_of (iwp_evalIntrinsic_printStdout (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 4) 1))
    env [(.Int 42, rcI32Ty)]
    (fun p hp => by simp at hp; subst hp; exact Or.inl ⟨42, rfl⟩) "")) $$ [Hout]
  · rw [hstdout]; iexact Hout
  iintro %res ⟨%hres, Hout'⟩
  rcases res with ⟨val, th5⟩
  injection hres with hval hth5; subst hval hth5; dsimp only
  rw [hstdout, show "" ++ evalPrintOutput [(.Int 42, rcI32Ty)] = casMpExpectedStdout from rfl]
  iexists { stack := [rcMainFrame locs (rcBb 5) 0], state := .Enabled, unwind_payloads := [] }
  isplitr; · ipureintro; exact ⟨rc_unit_wf env.prog, rfl⟩
  isplitr; · iapply (rc_valValid_unit env); itrivial
  isplitl [Hrp]; · iapply (rc_place_pts_to_uninit env) $$ Hrp
  iintro Hrp
  dsimp only
  iapply rc_step_fupd_intro
  -- `bb5`: `Join (Load tid)` → `bb6`
  iapply (rc_par_step_fold env 0)
  iapply (iwp_stepLang_terminator_singleton (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
    (rcMainFrame locs (rcBb 5) 0) .Enabled [] env _ rfl rfl _ _ .rfl)
  iapply (iwp_evalTerminator_intrinsic rc_widePtrWf (rcParH env 0) casMpTermPost
    (LeakPost := casMpTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (rc_iwp_wand_emp (iwp_evalPlace_local (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 5) 0))
    env rcMRet (rcMainFrame locs (rcBb 5) 0) unitTy retPtr rfl rfl rfl))
  iintro %res %hr
  rcases res with ⟨⟨rpl, rty⟩, th6⟩
  injection hr with hpt hth6; injection hpt with hrpl hrty; subst hrpl hrty hth6; dsimp only
  iapply (rc_mapStateM_cons (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  iapply (rc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 5) 0))
    env (rcMainFrame locs (rcBb 5) 0) rcMTid rcU32Ty tidPtr (.own 1) (.Int 1)
    rfl rfl rfl (rc_u32_wf env.prog) rc_u32_noSafe)) $$ Htid
  iintro %res ⟨%ha0, _⟩
  rcases res with ⟨a0, th7⟩
  injection ha0 with ha0 hth7; subst ha0 hth7; dsimp only
  iapply (rc_mapStateM_nil (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  dsimp only
  iapply (iwp_evalIntrinsic_join (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) _ env 1 rcU32Ty)
  -- Exit proof (`bb6`): shared by both `done = true` and `done = false`
  have hbb6 : iprop(output_is .Stdout casMpExpectedStdout ∗ output_is .Stderr "") ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0
        { stack := [rcMainFrame locs (rcBb 6) 0], state := .Enabled, unwind_payloads := [] } := by
    iintro ⟨Hout6, Herr6⟩
    iapply (rc_par_step_fold env 0)
    iapply (iwp_stepLang_terminator_singleton (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
      (rcMainFrame locs (rcBb 6) 0) .Enabled [] env _ rfl rfl _ _ .rfl)
    rw [evalTerminatorLang_intrinsic]
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (rcParH env 0) (casMpTermPost .MemoryLeak)) casMpTermPost)
    iapply (rc_iwp_wand_emp (iwp_evalPlace_local (rcParH env 0) NoErrPost
      (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 6) 0))
      env rcMRet (rcMainFrame locs (rcBb 6) 0) unitTy retPtr rfl rfl rfl))
    iintro %res %hr6
    rcases res with ⟨⟨rpl6, rty6⟩, th8⟩
    injection hr6 with hpt hth8; injection hpt with hrpl6 hrty6; subst hrpl6 hrty6 hth8; dsimp only
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (rcParH env 0) (casMpTermPost .MemoryLeak)) casMpTermPost)
    iapply (rc_mapStateM_nil (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
    dsimp only
    iapply (iwp_itree_bind (lang_iHandler X86_64 (rcParH env 0) (casMpTermPost .MemoryLeak)) casMpTermPost)
    iapply (iwp_evalIntrinsic_exit (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak) _ env [] unitTy)
    unfold casMpTermPost
    isplit
    · isplitl [Hout6]; · iexact Hout6
      iexact Herr6
    · isplitl [Hout6]; · iexact Hout6
      iexact Herr6
  dsimp only [rcParH]
  iapply (parConc_handle_join env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak))
    casMpTermPost rcJoinN γ (0 : Int) (1 : Int) emp) $$ Hjh [Hrp Hout' Herr]
  iintro %done _
  cases done with
  | true =>
    simp only [↓reduceIte]
    iexists { stack := [rcMainFrame locs (rcBb 6) 0], state := .Enabled, unwind_payloads := [] }
    isplitr; · ipureintro; exact ⟨rc_unit_wf env.prog, rfl⟩
    isplitr; · iapply (rc_valValid_unit env); itrivial
    isplitl [Hrp]; · iapply (rc_place_pts_to_uninit env) $$ Hrp
    iintro _; dsimp only
    iapply rc_step_fupd_intro
    iapply hbb6; isplitl [Hout']; · iexact Hout'
    iexact Herr
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists { stack := [rcMainFrame locs (rcBb 6) 0], state := .BlockedOnJoin 1, unwind_payloads := [] }
    isplitr; · ipureintro; exact ⟨rc_unit_wf env.prog, rfl⟩
    isplitr; · iapply (rc_valValid_unit env); itrivial
    isplitl [Hrp]; · iapply (rc_place_pts_to_uninit env) $$ Hrp
    iintro _; dsimp only
    iapply rc_step_fupd_intro
    iintro _
    iapply hbb6; isplitl [Hout']; · iexact Hout'
    iexact Herr

/-- Main CAS spin-loop (`bb2 ↔ bb3`) verified via Löb induction (`loeb_wand`), opening
`inv rcMpN (rcMpInv env id p)` ONCE across `MemReq.atomicRmw`! -/
private theorem rc_main_cas_loop
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (γ : GName × GName)
    (id : AllocId) (addr : Address) (retPtr pPtr tidPtr oldPtr : rcPtr)
    (hal_p : rcAl4.isAligned addr = true)
    (hinb4 : SpecInt.inBounds (addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hstdout : env.stdout = .Stdout) :
    let p : rcPtr := { addr := addr, provenance := some (id, ()) }
    let locs := rcMainLocs4 retPtr pPtr tidPtr oldPtr
    alloc_info (T := X86_64) (GF := MiniRustParGF) id .Heap addr rcSz8 rcAl4 ∗
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      inv rcMpN (rcMpInv env id p) ∗
      place_pts X86_64 env (rcPlace retPtr) (.own 1) unitValue unitTy ∗
      place_pts X86_64 env (rcPlace pPtr) (.own 1) (.Ptr (p.widen none)) rcRawPtrTy ∗
      place_pts X86_64 env (rcPlace tidPtr) (.own 1) (.Int 1) rcU32Ty ∗
      place_pts_uninit X86_64 env (rcPlace oldPtr) (.own 1) rcI32Ty ∗
      join_handle rcJoinN γ 1 emp ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0
        { stack := [rcMainFrame locs (rcBb 2) 0], state := .Enabled, unwind_payloads := [] } := by
  intro p locs
  let LoopSpec : IProp MiniRustParGF := iprop(
    place_pts X86_64 env (rcPlace retPtr) (.own 1) unitValue unitTy -∗
    place_pts X86_64 env (rcPlace pPtr) (.own 1) (.Ptr (p.widen none)) rcRawPtrTy -∗
    place_pts X86_64 env (rcPlace tidPtr) (.own 1) (.Int 1) rcU32Ty -∗
    place_pts_uninit X86_64 env (rcPlace oldPtr) (.own 1) rcI32Ty -∗
    join_handle rcJoinN γ 1 emp -∗
    output_is .Stdout "" -∗
    output_is .Stderr "" -∗
    par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0
      { stack := [rcMainFrame locs (rcBb 2) 0], state := .Enabled, unwind_payloads := [] })
  iintro ⟨#Hinfo, #Hpib4, #Hinv, Hrp, Hp, Htid, Holdu, Hjh, Hout, Herr⟩
  ihave Hloop : LoopSpec $$ []
  · iapply (loeb_wand LoopSpec)
    imodintro
    iintro Hih Hrp Hp Htid Holdu Hjh Hout Herr
    -- `bb2`: `old = AtomicCompareExchange(p, 1, 2)`
    iapply (rc_par_step_fold env 0)
    iapply (iwp_stepLang_terminator_singleton (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
      (rcMainFrame locs (rcBb 2) 0) .Enabled [] env _ rfl rfl _ _ .rfl)
    iapply (iwp_evalTerminator_intrinsic rc_widePtrWf (rcParH env 0) casMpTermPost
      (LeakPost := casMpTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
    iapply (rc_iwp_wand_emp (iwp_evalPlace_local (rcParH env 0) NoErrPost
      (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 2) 0))
      env rcMOld (rcMainFrame locs (rcBb 2) 0) rcI32Ty oldPtr rfl rfl rfl))
    iintro %res %hr
    rcases res with ⟨⟨rpl, rty⟩, th1⟩
    injection hr with hpt hth1; injection hpt with hrpl hrty; subst hrpl hrty hth1; dsimp only
    -- Evaluate 3 arguments: `[Load (Local p), 1, 2]`
    iapply (rc_mapStateM_cons (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
    iapply (rc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (rcParH env 0) NoErrPost
      (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 2) 0))
      env (rcMainFrame locs (rcBb 2) 0) rcMPtr rcRawPtrTy pPtr (.own 1)
      (.Ptr (p.widen none)) rfl rfl rfl (rc_rawPtr_wf env.prog) rc_rawPtr_noSafe)) $$ Hp
    iintro %res ⟨%ha0, Hp⟩
    rcases res with ⟨a0, th2⟩
    injection ha0 with ha0 hth2; subst ha0 hth2; dsimp only
    iapply (rc_mapStateM_cons (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
    iapply (rc_iwp_wand_emp (iwp_evalValue_constant_int (rcParH env 0) NoErrPost
      (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 2) 0)) env 1 rcI32Ty))
    iintro %res %ha1
    rcases res with ⟨a1, th3⟩
    injection ha1 with ha1 hth3; subst ha1 hth3; dsimp only
    iapply (rc_mapStateM_cons (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
    iapply (rc_iwp_wand_emp (iwp_evalValue_constant_int (rcParH env 0) NoErrPost
      (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 2) 0)) env 2 rcI32Ty))
    iintro %res %ha2
    rcases res with ⟨a2, th4⟩
    injection ha2 with ha2 hth4; subst ha2 hth4; dsimp only
    iapply (rc_mapStateM_nil (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
    dsimp only
    -- Helper for `bb3` (`Switch old [(1, bb4)] bb2`) when CAS failed (`oldVal ≠ 1`)!
    have hfail_cont : ∀ (ov : Int), ov ≠ 1 →
        IntType.canRepresent { signed := .Signed, size := Size.fromBytesConst 4 } ov = true →
        iprop(▷ LoopSpec ∗
          place_pts X86_64 env (rcPlace retPtr) (.own 1) unitValue unitTy ∗
          place_pts X86_64 env (rcPlace pPtr) (.own 1) (.Ptr (p.widen none)) rcRawPtrTy ∗
          place_pts X86_64 env (rcPlace tidPtr) (.own 1) (.Int 1) rcU32Ty ∗
          place_pts_uninit X86_64 env (rcPlace oldPtr) (.own 1) rcI32Ty ∗
          join_handle rcJoinN γ 1 emp ∗ output_is .Stdout "" ∗ output_is .Stderr "") ⊢
        iprop(∃ th4,
          ⌜rcI32Ty.Wf X86_64 env.prog ∧
            ({ stack := [rcMainFrame locs (rcBb 2) 0], state := .Enabled, unwind_payloads := [] } :
              Thread (BasicMem X86_64)).jumpToBlock (rcBb 3) = .ret th4⌝ ∗
          val_valid X86_64 env (.Int ov) rcI32Ty ∗
          place_pts_uninit X86_64 env (rcPlace oldPtr) (.own 1) rcI32Ty ∗
          (place_pts X86_64 env (rcPlace oldPtr) (.own 1) (.Int ov) rcI32Ty -∗
            |={⊤}[∅]▷=>
              match th4.state with
              | .Enabled => par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0 th4
              | .Terminated => thread_terminated (Int.toNat 0)
              | .BlockedOnJoin target => thread_terminated target.toNat -∗
                  par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0 { th4 with state := .Enabled }
              | .BlockedOnLock lid => par_lock_woken lid.toNat 0 -∗ ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
                  par_lock_interp physLocks ∗
                  par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0 { th4 with state := .Enabled })) := by
      intro ov hne1 hrep_ov
      iintro ⟨Hih, Hrp, Hp, Htid, Holdu, Hjh, Hout, Herr⟩
      iexists { stack := [rcMainFrame locs (rcBb 3) 0], state := .Enabled, unwind_payloads := [] }
      isplitr; · ipureintro; exact ⟨rc_i32_wf env.prog, rfl⟩
      isplitr; · iapply (rc_valValid_i32 env ov hrep_ov); itrivial
      isplitl [Holdu]; · iexact Holdu
      iintro Hold
      dsimp only
      iapply fupd_mask_intro; · simp
      iintro Hcl; imodintro; imod Hcl; imodintro
      -- `bb3`: `Switch old` falls back to `bb2`, then applies `Hih : LoopSpec`!
      iapply (rc_par_step_fold env 0)
      iapply (iwp_stepLang_terminator_singleton (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
        (rcMainFrame locs (rcBb 3) 0) .Enabled [] env _ rfl rfl _ _ .rfl)
      iapply (iwp_evalTerminator_switch (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
        _ env _ _ _ _ _ .rfl)
      iapply (rc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (rcParH env 0) NoErrPost
        (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 3) 0))
        env (rcMainFrame locs (rcBb 3) 0) rcMOld rcI32Ty oldPtr (.own 1) (.Int ov)
        rfl rfl rfl (rc_i32_wf env.prog) rc_i32_noSafe)) $$ Hold
      iintro %res ⟨%hsv, Hold⟩
      rcases res with ⟨⟨sv, sty⟩, ths⟩
      injection hsv with hvt hths; injection hvt with hv hty; subst hv hty hths; dsimp only
      have hget_none : (SpecMap.mk [(1, rcBb 4)]).get ov = none := by
        unfold SpecMap.get List.find?
        have hc : (compare (1 : Int) ov == .eq) = false := by
          simp only [beq_eq_false_iff_ne]; intro h
          exact hne1 (Std.LawfulEqOrd.eq_of_compare h).symm
        simp [hc]
      iexists ov, { stack := [rcMainFrame locs (rcBb 2) 0], state := .Enabled, unwind_payloads := [] }
      isplitr; · ipureintro; refine ⟨rfl, ?_⟩; rw [hget_none]; rfl
      dsimp only
      iapply rc_step_fupd_intro
      iapply Hih $$ Hrp Hp Htid [Hold] Hjh Hout Herr
      iapply (rc_place_pts_to_uninit env) $$ Hold
    -- Now apply `iwp_evalIntrinsic_atomicCompareExchange` opening `inv rcMpN` ONCE!
    iapply (show _ ⊢ iwp_itree (lang_iHandler X86_64 (rcParH env 0) (casMpTermPost .MemoryLeak)) NoErrPost
      ((rcTh (rcMainFrame locs (rcBb 2) 0)).evalIntrinsicLang env .AtomicCompareExchange
        [(.Ptr (p.widen none), rcRawPtrTy), (.Int 1, rcI32Ty), (.Int 2, rcI32Ty)] rcI32Ty).run _ from
      iwp_evalIntrinsic_atomicCompareExchange (rcParH env 0) NoErrPost
        (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 2) 0)) env p rcRawPtrTy
        { signed := .Signed, size := Size.fromBytesConst 4 } 1 2
        rcSz4 rcAl4 rcAl4 (rcI32Bytes 2) rfl rfl (by decide) rfl hal_p
        (by decide) rc_encode_i32_2 rfl _)
    iexists (⊤ \ ↑rcMpN)
    imod (inv_acc (E := ⊤) (N := rcMpN) (rc_coPset_sub_top rcMpN)) $$ Hinv with ⟨>Hbody, Hclose⟩
    icases (show rcMpInv env id p ⊢@{IProp MiniRustParGF}
      iprop(alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (rcI32Bytes 0) ∨
        (alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (rcI32Bytes 1) ∗
          place_pts X86_64 env (rcPlace (rcField1Ptr p)) (.own 1) (.Int 42) rcI32Ty) ∨
        alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (rcI32Bytes 2)) from by
      unfold rcMpInv; exact .rfl) $$ Hbody with (H0 | (⟨H1, Hf1⟩ | H2))
    · -- State 0 (`flag = 0`): CAS fails, loop!
      imodintro
      iexists id, .Heap, addr, rcSz8, rcAl4, ⟨0⟩, (.own 1), (rcI32Bytes 0), 0
      isplitr; · ipureintro; exact ⟨rfl, by simp [p, Size.bytes], rfl, rc_decode_i32_0, by decide, fun _ => rfl⟩
      isplitr; · iexact Hinfo
      isplitl [H0]; · iexact H0
      iintro H0'
      rw [show (if (1 : Int) = 0 then rcI32Bytes 2 else rcI32Bytes 0) = rcI32Bytes 0 by decide]
      imod Hclose $$ [H0']
      · imodintro; unfold rcMpInv; ileft; iexact H0'
      imodintro; dsimp only
      iapply (hfail_cont 0 (by decide) (by decide))
      isplitl [Hih]; · iexact Hih
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hp]; · iexact Hp
      isplitl [Htid]; · iexact Htid
      isplitl [Holdu]; · iexact Holdu
      isplitl [Hjh]; · iexact Hjh
      isplitl [Hout]; · iexact Hout
      iexact Herr
    · -- State 1 (`flag = 1`): CAS succeeds (`1 → 2`), extract non-atomic payload `Hf1`!
      iclear Hih
      imodintro
      iexists id, .Heap, addr, rcSz8, rcAl4, ⟨0⟩, (.own 1), (rcI32Bytes 1), 1
      isplitr; · ipureintro; exact ⟨rfl, by simp [p, Size.bytes], rfl, rc_decode_i32_1, by decide, fun _ => rfl⟩
      isplitr; · iexact Hinfo
      isplitl [H1]; · iexact H1
      iintro H2'
      rw [show (if (1 : Int) = 1 then rcI32Bytes 2 else rcI32Bytes 1) = rcI32Bytes 2 by decide]
      imod Hclose $$ [H2']
      · imodintro; unfold rcMpInv; iright; iright; iexact H2'
      imodintro; dsimp only
      iexists { stack := [rcMainFrame locs (rcBb 3) 0], state := .Enabled, unwind_payloads := [] }
      isplitr; · ipureintro; exact ⟨rc_i32_wf env.prog, rfl⟩
      isplitr; · iapply (rc_valValid_i32 env 1 (by decide)); itrivial
      isplitl [Holdu]; · iexact Holdu
      iintro Hold
      dsimp only
      iapply rc_step_fupd_intro
      -- `bb3`: `Switch old` sees `1`, jumps to `bb4` with `Hf1`!
      iapply (rc_par_step_fold env 0)
      iapply (iwp_stepLang_terminator_singleton (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
        (rcMainFrame locs (rcBb 3) 0) .Enabled [] env _ rfl rfl _ _ .rfl)
      iapply (iwp_evalTerminator_switch (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
        _ env _ _ _ _ _ .rfl)
      iapply (rc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (rcParH env 0) NoErrPost
        (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 3) 0))
        env (rcMainFrame locs (rcBb 3) 0) rcMOld rcI32Ty oldPtr (.own 1) (.Int 1)
        rfl rfl rfl (rc_i32_wf env.prog) rc_i32_noSafe)) $$ Hold
      iintro %res ⟨%hsv, Hold⟩
      rcases res with ⟨⟨sv, sty⟩, ths⟩
      injection hsv with hvt hths; injection hvt with hv hty; subst hv hty hths; dsimp only
      iexists 1, { stack := [rcMainFrame locs (rcBb 4) 0], state := .Enabled, unwind_payloads := [] }
      isplitr; · ipureintro; exact ⟨rfl, rfl⟩
      dsimp only
      iapply rc_step_fupd_intro
      iapply (rc_main_bb4_to_exit env γ retPtr pPtr tidPtr oldPtr p hal_p hinb4 hstdout)
      isplitr; · iexact Hpib4
      isplitl [Hf1]; · iexact Hf1
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hp]; · iexact Hp
      isplitl [Htid]; · iexact Htid
      isplitl [Hold]; · iapply (rc_place_pts_to_uninit env) $$ Hold
      isplitl [Hjh]; · iexact Hjh
      isplitl [Hout]; · iexact Hout
      iexact Herr
    · -- State 2 (`flag = 2`): CAS fails, loop!
      imodintro
      iexists id, .Heap, addr, rcSz8, rcAl4, ⟨0⟩, (.own 1), (rcI32Bytes 2), 2
      isplitr; · ipureintro; exact ⟨rfl, by simp [p, Size.bytes], rfl, rc_decode_i32_2, by decide, fun _ => rfl⟩
      isplitr; · iexact Hinfo
      isplitl [H2]; · iexact H2
      iintro H2'
      rw [show (if (1 : Int) = 2 then rcI32Bytes 2 else rcI32Bytes 2) = rcI32Bytes 2 by decide]
      imod Hclose $$ [H2']
      · imodintro; unfold rcMpInv; iright; iright; iexact H2'
      imodintro; dsimp only
      iapply (hfail_cont 2 (by decide) (by decide))
      isplitl [Hih]; · iexact Hih
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hp]; · iexact Hp
      isplitl [Htid]; · iexact Htid
      isplitl [Holdu]; · iexact Holdu
      isplitl [Hjh]; · iexact Hjh
      isplitl [Hout]; · iexact Hout
      iexact Herr
  iapply Hloop $$ Hrp Hp Htid Holdu Hjh Hout Herr

/-- Main entry verification (`bb0 → bb1 → bb2`): allocates locals and shared pair `(flag, payload)`,
initializes `flag = 0`, allocates `inv rcMpN (rcMpInv env id p)`, spawns `worker`, and enters
`rc_main_cas_loop`. -/
private theorem rc_main_bb0_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (retPtr workerPtr : rcPtr)
    (hfn_w : env.fnFromPtr (.Ptr (workerPtr.widen none)) = .ret (.ok rcWorkerFn))
    (hget_w : env.fn_ptrs.get rcWorkerName = some workerPtr)
    (hstdout : env.stdout = .Stdout) :
    thread_count 1 ∗
      place_pts X86_64 env (rcPlace retPtr) (.own 1) unitValue unitTy ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0
        { stack := [rcMainFrame (rcMainLocs1 retPtr) (rcBb 0) 0], state := .Enabled, unwind_payloads := [] } := by
  -- Helper for stepping a `StorageLive` statement in `bb0`.
  have hstepSL : ∀ (locs : SpecMap LocalName rcPtr) (stmtIdx : Int) (loc : LocalName)
      (ty : Ty) (sz : Size) (al : Align) (R : IProp MiniRustParGF)
      (hne : (stmtIdx == (SpecList.len [Statement.StorageLive rcMPtr, .StorageLive rcMTid, .StorageLive rcMOld])) = false)
      (hstmt : SpecList.indexAtM [Statement.StorageLive rcMPtr, .StorageLive rcMTid, .StorageLive rcMOld] stmtIdx = .ret (.StorageLive loc))
      (hfty : rcMainFn.locals.indexAtM loc = .ret ty)
      (hlay : ty.layout? X86_64 = some (.Sized sz al))
      (hrem : locs.remove loc = (none, locs))
      (hsz : Target.validSize X86_64 sz = true),
      (∀ ptr : rcPtr,
        (place_pts_uninit X86_64 env (rcPlace ptr) (.own 1) ty ∗ R) ⊢
          par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0
            { stack := [rcMainFrame (locs.insertOnly loc ptr) (rcBb 0) (stmtIdx + 1)],
              state := .Enabled, unwind_payloads := [] }) →
      R ⊢ par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0
        { stack := [rcMainFrame locs (rcBb 0) stmtIdx], state := .Enabled, unwind_payloads := [] } := by
    intro locs stmtIdx loc ty sz al R hne hstmt hfty hlay hrem hsz hnext
    iintro HR
    iapply (rc_par_step_fold env 0)
    iapply (iwp_stepLang_stmt_singleton (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
      (rcMainFrame locs (rcBb 0) stmtIdx) .Enabled [] env _ (.StorageLive loc) rfl hne hstmt _ _ .rfl)
    iapply (rc_iwp_wand_emp (iwp_evalStatement_storageLive_place_pts_uninit (rcParH env 0) NoErrPost
      (LeakPost := casMpTermPost .MemoryLeak)
      (rcTh (rcMainFrame locs (rcBb 0) stmtIdx))
      env [] (rcMainFrame locs (rcBb 0) stmtIdx) loc ty sz al locs rfl hfty hlay hrem hsz))
    iintro %th1 ⟨%id, %addr, ⟨_, _, _, %hth1⟩, _, Hu⟩
    subst hth1
    iexists [], { rcMainFrame locs (rcBb 0) stmtIdx with locals := locs.insertOnly loc { addr := addr, provenance := some (id, ()) } }
    isplitr; · ipureintro; rfl
    dsimp only [List.nil_append]
    iapply rc_step_fupd_intro
    iapply (hnext { addr := addr, provenance := some (id, ()) })
    isplitl [Hu]; · iexact Hu
    iexact HR
  -- Step `StorageLive rcMPtr`, `StorageLive rcMTid`, `StorageLive rcMOld`
  refine hstepSL (rcMainLocs1 retPtr) 0 rcMPtr rcRawPtrTy rcSz8 rcAl8 _ rfl rfl rfl rfl rfl (by decide) fun pPtr => ?_
  refine hstepSL ((rcMainLocs1 retPtr).insertOnly rcMPtr pPtr) 1 rcMTid rcU32Ty rcSz4 rcAl4 _ rfl rfl rfl rfl rfl (by decide) fun tidPtr => ?_
  refine hstepSL (((rcMainLocs1 retPtr).insertOnly rcMPtr pPtr).insertOnly rcMTid tidPtr) 2 rcMOld rcI32Ty rcSz4 rcAl4 _ rfl rfl rfl rfl rfl (by decide) fun oldPtr => ?_
  have hlocs_eq : ((((rcMainLocs1 retPtr).insertOnly rcMPtr pPtr).insertOnly rcMTid tidPtr).insertOnly rcMOld oldPtr) =
      rcMainLocs4 retPtr pPtr tidPtr oldPtr := rfl
  rw [hlocs_eq, show (2 : Int) + 1 = 3 from rfl]
  let locs := rcMainLocs4 retPtr pPtr tidPtr oldPtr
  iintro ⟨Holdu, Htidu, Hpu, Hcnt, Hrp, Hout, Herr⟩
  -- `bb0` terminator: `Allocate(8, 4) -> pPtr, bb1`
  iapply (rc_par_step_fold env 0)
  iapply (iwp_stepLang_terminator_singleton (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
    (rcMainFrame locs (rcBb 0) 3) .Enabled [] env _ rfl rfl _ _ .rfl)
  iapply (iwp_evalTerminator_intrinsic rc_widePtrWf (rcParH env 0) casMpTermPost
    (LeakPost := casMpTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (rc_iwp_wand_emp (iwp_evalPlace_local (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 0) 3))
    env rcMPtr (rcMainFrame locs (rcBb 0) 3) rcRawPtrTy pPtr rfl rfl rfl))
  iintro %res %hr
  rcases res with ⟨⟨rpl, rty⟩, th1⟩
  injection hr with hpt hth1; injection hpt with hrpl hrty; subst hrpl hrty hth1; dsimp only
  iapply (rc_mapStateM_cons (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  iapply (rc_iwp_wand_emp (iwp_evalValue_constant_int (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 0) 3)) env 8 rcU32Ty))
  iintro %res %ha0
  rcases res with ⟨a0, th2⟩
  injection ha0 with ha0 hth2; subst ha0 hth2; dsimp only
  iapply (rc_mapStateM_cons (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  iapply (rc_iwp_wand_emp (iwp_evalValue_constant_int (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 0) 3)) env 4 rcU32Ty))
  iintro %res %ha1
  rcases res with ⟨a1, th3⟩
  injection ha1 with ha1 hth3; subst ha1 hth3; dsimp only
  iapply (rc_mapStateM_nil (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  dsimp only
  have halloc := iwp_evalIntrinsic_allocate (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 0) 3)) env 8 4
    rcU32Ty rcU32Ty (.Raw .None) rcSz8 rcAl4 rfl rfl rfl (by decide)
  change _ ⊢ iwp_itree _ _ ((rcTh (rcMainFrame locs (rcBb 0) 3)).evalIntrinsicLang env .Allocate
    [(.Int 8, rcU32Ty), (.Int 4, rcU32Ty)] rcRawPtrTy).run _ at halloc
  iapply (rc_iwp_wand_emp halloc)
  iintro %res ⟨%id, %addr, ⟨%hpos, %hal_p, %hinb8, %hres⟩, #Hinfo, Halive, Hslice⟩
  rcases res with ⟨val, th4⟩
  injection hres with hres_eq hth4; subst hres_eq hth4; dsimp only
  let p : rcPtr := { addr := addr, provenance := some (id, ()) }
  have hinb4 := rc_inbounds4_of_add8 addr hpos hinb8
  iexists { stack := [rcMainFrame locs (rcBb 1) 0], state := .Enabled, unwind_payloads := [] }
  isplitr; · ipureintro; exact ⟨rc_rawPtr_wf env.prog, rfl⟩
  isplitr; · iapply (rc_valValid_rawPtr env p hpos hinb8); itrivial
  isplitl [Hpu]; · iexact Hpu
  iintro Hp
  dsimp only
  ihave Hsplit := rc_splitPairPts env id addr hal_p $$ [Halive Hslice]
  · isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hslice
  imod Hsplit with ⟨#Hpib4, Hf0u, Hf1u⟩
  iapply rc_step_fupd_intro
  -- `bb1`, stmt 0: `*p = 0` (initialize atomic flag to 0 before spawning)
  iapply (rc_par_step_fold env 0)
  iapply (iwp_stepLang_stmt_singleton (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
    (rcMainFrame locs (rcBb 1) 0) .Enabled [] env _ _ rfl rfl rfl _ _ .rfl)
  iapply (iwp_evalStatement_assign (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak)
    _ env _ _ _ _ .rfl)
  iapply (iwp_evalPlace_deref_raw (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak)
    _ env _ rcI32Ty _ _ .rfl)
  iapply (rc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 1) 0))
    env (rcMainFrame locs (rcBb 1) 0) rcMPtr rcRawPtrTy pPtr (.own 1)
    (.Ptr (p.widen none)) rfl rfl rfl (rc_rawPtr_wf env.prog) rc_rawPtr_noSafe)) $$ Hp
  iintro %res ⟨%hv, Hp⟩
  rcases res with ⟨⟨v, ty⟩, th5⟩
  injection hv with hvt hth5; injection hvt with hv hty; subst hv hty hth5; dsimp only
  iexists p.widen none, (.Raw .None), (.Sized rcSz4 rcAl4), rcAl4
  isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hal_w : rcAl4.isAligned (p.widen none).thin_pointer.addr = true := hal_p
  rw [hal_w]
  iapply (rc_iwp_wand_emp (iwp_evalValue_constant_int (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 1) 0)) env 0 rcI32Ty))
  iintro %res %hv0
  rcases res with ⟨⟨v0, ty0⟩, th6⟩
  injection hv0 with hvt hth6; injection hvt with hv0 hty0; subst hv0 hty0 hth6; dsimp only
  isplitr; · ipureintro; exact ⟨rfl, rc_widePtrWf, rc_i32_wf env.prog⟩
  isplitl [Hf0u]; · iexact Hf0u
  isplitr; · iapply (rc_valValid_i32 env 0 (by decide)); itrivial
  iintro Hf0
  iexists [], (rcMainFrame locs (rcBb 1) 0)
  isplitr; · ipureintro; rfl
  dsimp only [List.nil_append]
  rw [show (0 : Int) + 1 = 1 from rfl]
  -- Allocate `inv rcMpN (rcMpInv env id p)` from `Hf0 : flag ↦ 0`!
  ihave Hsl0 := rc_place_pts_i32_0_to_slice env id addr $$ [Hf0]
  · isplitr; · iexact Hinfo
    iexact Hf0
  imod (inv_alloc rcMpN ⊤ (rcMpInv env id p)) $$ [Hsl0] with #Hinv
  · imodintro; unfold rcMpInv; ileft; iexact Hsl0
  iapply rc_step_fupd_intro
  -- `bb1` terminator: `Spawn(worker, p) -> tidPtr, bb2`
  iapply (rc_par_step_fold env 0)
  iapply (iwp_stepLang_terminator_singleton (rcParH env 0) casMpTermPost (LeakPost := casMpTermPost .MemoryLeak)
    (rcMainFrame locs (rcBb 1) 1) .Enabled [] env _ rfl rfl _ _ .rfl)
  iapply (iwp_evalTerminator_intrinsic rc_widePtrWf (rcParH env 0) casMpTermPost
    (LeakPost := casMpTermPost .MemoryLeak) _ env _ _ _ _ _ _ .rfl)
  iapply (rc_iwp_wand_emp (iwp_evalPlace_local (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 1) 1))
    env rcMTid (rcMainFrame locs (rcBb 1) 1) rcU32Ty tidPtr rfl rfl rfl))
  iintro %res %hr
  rcases res with ⟨⟨rpl, rty⟩, th7⟩
  injection hr with hpt hth7; injection hpt with hrpl hrty; subst hrpl hrty hth7; dsimp only
  iapply (rc_mapStateM_cons (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  iapply (rc_iwp_wand_emp (rc_evalValue_constant_fnPointer (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 1) 1))
    env rcWorkerName workerPtr rcFnPtrTy hget_w))
  iintro %res %ha0
  rcases res with ⟨a0, th8⟩
  injection ha0 with ha0 hth8; subst ha0 hth8; dsimp only
  iapply (rc_mapStateM_cons (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  iapply (rc_iwp_wand_of (iwp_evalValue_load_local_noSafePtrs (rcParH env 0) NoErrPost
    (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 1) 1))
    env (rcMainFrame locs (rcBb 1) 1) rcMPtr rcRawPtrTy pPtr (.own 1)
    (.Ptr (p.widen none)) rfl rfl rfl (rc_rawPtr_wf env.prog) rc_rawPtr_noSafe)) $$ Hp
  iintro %res ⟨%ha1, Hp⟩
  rcases res with ⟨a1, th9⟩
  injection ha1 with ha1 hth9; subst ha1 hth9; dsimp only
  iapply (rc_mapStateM_nil (rcParH env 0) NoErrPost (LeakPost := casMpTermPost .MemoryLeak) env)
  dsimp only
  iapply (show _ ⊢ iwp_itree (lang_iHandler X86_64 (rcParH env 0) (casMpTermPost .MemoryLeak)) NoErrPost
    ((rcTh (rcMainFrame locs (rcBb 1) 1)).evalIntrinsicLang env .Spawn
      [(.Ptr (workerPtr.widen none), rcFnPtrTy), (.Ptr (p.widen none), rcRawPtrTy)] rcU32Ty).run _ from
    iwp_evalIntrinsic_spawn rc_widePtrWf (rcParH env 0) NoErrPost
      (LeakPost := casMpTermPost .MemoryLeak) (rcTh (rcMainFrame locs (rcBb 1) 1)) env
      (.Ptr (workerPtr.widen none)) rcFnPtrTy rcWorkerFn rcWArg rcRawPtrTy
      (.Ptr (p.widen none)) (.Raw .None)
      { signed := .Unsigned, size := Size.fromBytesConst 4 } rcSz8 rcAl8
      hfn_w rfl rfl (by decide) rfl rfl (by unfold checkAbiCompatibility rcRawPtrTy; rfl) rfl (rc_rawPtr_wf env.prog)
      (by decide) (by decide) _)
  isplitr
  · iapply (show (emp : IProp MiniRustParGF) ⊢ val_valid X86_64 env (.Ptr (p.widen none)) (.Ptr (.Raw .None)) from
      rc_valValid_rawPtr env p hpos hinb8)
    itrivial
  iintro %init_frame ⟨%wRetId, %wRetPtr, %wArgId, %wArgPtr,
    ⟨%hwrp, %hwap, %_, %_, %_, %_, %hinit_eq⟩, #Hwri, Hwra, Hwru, #Hwai, Hwaa, Hwap⟩
  subst hinit_eq
  dsimp only
  let Ψ : ThreadId → IProp MiniRustParGF := fun tid =>
    iprop(∃ th4,
      ⌜rcU32Ty.Wf X86_64 env.prog ∧ (rcTh (rcMainFrame locs (rcBb 1) 1)).jumpToBlock (rcBb 2) = .ret th4⌝ ∗
      val_valid X86_64 env (.Int tid) rcU32Ty ∗
      place_pts_uninit X86_64 env (rcPlace tidPtr) (.own 1) rcU32Ty ∗
      (place_pts X86_64 env (rcPlace tidPtr) (.own 1) (.Int tid) rcU32Ty ={⊤}[∅]▷=∗
        match th4.state with
        | .Enabled =>
          par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0 th4
        | .Terminated => thread_terminated (Int.toNat 0)
        | .BlockedOnJoin target =>
          thread_terminated target.toNat -∗
            par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0
              { th4 with state := .Enabled }
        | .BlockedOnLock lid =>
          par_lock_woken lid.toNat 0 -∗
            ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
              par_lock_interp physLocks ∗
              par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost 0
                { th4 with state := .Enabled }))
  have hsp : ⊢@{IProp MiniRustParGF}
      thread_count 1 -∗
      (∀ γ, ⌜0 < 1⌝ -∗ finish_oblig rcJoinN γ (1 : Int) emp -∗
        par_thread_steps env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak)) casMpTermPost (1 : Int)
          { stack := [rcWorkerFrame wRetPtr wArgPtr (rcBb 0) 0], state := .Enabled, unwind_payloads := [] }) -∗
      (∀ γ, ⌜0 < 1⌝ -∗ thread_count (1 + 1) -∗ join_handle rcJoinN γ (1 : Int) emp -∗ Ψ (1 : Int)) -∗
      (rcParH env 0).handle (.spawn {
        func := rcWorkerFn
        locals := (SpecMap.empty.insertOnly rcWorkerFn.ret wRetPtr).insertOnly rcWArg wArgPtr
        stack_pop_action := .BottomOfStack
        next_block := rcWorkerFn.start
        next_stmt := 0
        extra := ()
      }) Ψ := by
    dsimp only [rcParH]
    exact parConc_handle_spawn env (basicMem_iHandler X86_64 (casMpTermPost .MemoryLeak))
      casMpTermPost rcJoinN (0 : Int) _ 1 (fun _ => iprop(emp)) Ψ
  ihave Hsp := hsp $$ Hcnt [Hf1u Hwra Hwru Hwaa Hwap] [Hp Holdu Htidu Hrp Hout Herr]
  · iintro %γ _ Hfin
    iapply (rc_worker_verify env γ id wRetId wArgId addr wRetPtr wArgPtr hal_p hinb4 hwrp hwap)
    isplitr; · iexact Hinfo
    isplitr; · iexact Hpib4
    isplitr; · iexact Hinv
    isplitl [Hfin]; · iexact Hfin
    isplitr; · iexact Hwri
    isplitl [Hwra]; · iexact Hwra
    isplitl [Hwru]; · iexact Hwru
    isplitr; · iexact Hwai
    isplitl [Hwaa]; · iexact Hwaa
    isplitl [Hwap]
    · iapply (show place_pts X86_64 env { ptr := wArgPtr.widen none, aligned := true } (.own 1)
          (.Ptr (p.widen none)) (.Ptr (.Raw .None)) ⊢@{IProp MiniRustParGF}
          place_pts X86_64 env (rcPlace wArgPtr) (.own 1)
          (.Ptr (({ addr := addr, provenance := some (id, ()) } : rcPtr).widen none)) rcRawPtrTy from .rfl) $$ Hwap
    iexact Hf1u
  · iintro %γ _ _ Hjh; dsimp only [Ψ]
    iexists { stack := [rcMainFrame locs (rcBb 2) 0], state := .Enabled, unwind_payloads := [] }
    isplitr; · ipureintro; exact ⟨rc_u32_wf env.prog, rfl⟩
    isplitr; · iapply (rc_valValid_u32 env 1 (by decide)); itrivial
    isplitl [Htidu]; · iexact Htidu
    iintro Htid
    dsimp only
    iapply rc_step_fupd_intro
    iapply (rc_main_cas_loop env γ id addr retPtr pPtr tidPtr oldPtr hal_p hinb4 hstdout)
    isplitr; · iexact Hinfo
    isplitr; · iexact Hpib4
    isplitr; · iexact Hinv
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hp]; · iexact Hp
    isplitl [Htid]; · iexact Htid
    isplitl [Holdu]; · iexact Holdu
    isplitl [Hjh]; · iexact Hjh
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iclear Hinfo Hpib4 Hinv Hwri Hwai
  istop
  exact entails_refl

end CasMpProof

section ClosedCasAdequacy

/-- Closed Iris-Lean multi-threaded I/O adequacy for `casMpProg` under split-step
data-race-checking `Machine.step`. -/
theorem casMpProg_itree_safe_io :
    SafeStepsIO (fun s => (Machine.step s).run) casMpTermOk "" ""
      (Machine.new (BasicMem X86_64) casMpProg () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step casMpProg casMpProg_initOk
    (fun [InvGS_gen .hasNoLC MiniRustParGF] [OutputGS MiniRustParGF]
         [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF] => casMpTermPost)
    casMpTermOk
    (fun info out err => casMpTermPost_sound info out err)
    (by intro _ _ _ _; unfold casMpTermPost; ipureintro; trivial)
    (fun m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro %hpost Hres Hcnt _ Hout Herr
      have hsf : start_fn = rcMainFn := by
        have h0 := hpost.start_fn_eq
        have h1 : casMpProg.functions.get casMpProg.start = some rcMainFn := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have hrty : ret_ty = unitTy := by
        have h0 := hpost.ret_ty_eq; rw [hsf] at h0
        have h1 : rcMainFn.locals.get rcMainFn.ret = some unitTy := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have ht0 : t₀ = ({ stack := [rcMainFrame (rcMainLocs1 retPtr) (rcBb 0) 0],
                         state := .Enabled, unwind_payloads := [] } : Thread (BasicMem X86_64)) := by
        cases t₀
        have hst := hpost.t0_state_eq; have hsk := hpost.t0_stack_eq; have huw := hpost.t0_unwind_eq
        dsimp at hst hsk huw; rw [hst, hsk, huw, hsf]; rfl
      rw [ht0]
      have hunfold : prog_init_resources (GF := MiniRustParGF) X86_64 m₀.toGlobalEnv ret_ty retPtr retId ⊢
          place_pts_uninit X86_64 m₀.toGlobalEnv (rcPlace retPtr) (.own 1) ret_ty ∗
          listSep (fn_init_res X86_64 m₀.toGlobalEnv) m₀.toGlobalEnv.prog.functions.entries := by
        unfold prog_init_resources
        iintro ⟨_, _, HretU, _, Hfns, _⟩
        isplitl [HretU]; · iexact HretU
        iexact Hfns
      ihave ⟨HretU, Hfns⟩ := hunfold $$ Hres
      have hunit : place_pts_uninit X86_64 m₀.toGlobalEnv (rcPlace retPtr) (.own 1) ret_ty ⊢@{IProp MiniRustParGF}
          place_pts X86_64 m₀.toGlobalEnv (rcPlace retPtr) (.own 1) unitValue unitTy := by
        rw [hrty]; exact rc_unit_uninit_to_pts m₀.toGlobalEnv (rcPlace retPtr)
      ihave Hrp := hunit $$ HretU
      ihave ⟨%workerPtr, %hget_w, %_, %hfn_w⟩ :=
        rc_fnFromPtr_worker m₀ start_fn ret_ty t₀ retPtr retId hpost $$ Hfns
      iapply (rc_main_bb0_to_exit m₀.toGlobalEnv retPtr workerPtr hfn_w hget_w hpost.stdout_eq)
      isplitl [Hcnt]; · iexact Hcnt
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hout]; · iexact Hout
      iexact Herr)

/-- End-to-end partial-correctness execution soundness for `casMpProg`: for ALL `seed` and
ALL `maxSteps`, execution never hits spec panic or data-race UB, and on termination prints
exact stdout `"42\n"` and empty stderr. -/
theorem casMpProg_exec_prints_42 (seed maxSteps : Nat) :
    let r := runBasicProgramPure X86_64 casMpProg seed maxSteps
    (∀ msg, r.outcome ≠ .SpecPanic msg) ∧
      (∀ info, r.outcome = .Terminated info → casMpTermOk info r.stdout r.stderr) ∧
      ((r.outcome = .Terminated .MachineStop ∨ r.outcome = .Terminated .MemoryLeak) →
        r.stdout = casMpExpectedStdout ∧ r.stderr = "") := by
  have h := runBasicProgramPure_no_ub_or_panic_io_of_safeStepsIO X86_64 casMpProg
    casMpProg_noInt2Ptr casMpProg_itree_safe_io seed maxSteps
  refine ⟨h.1, h.2, fun hterm => ?_⟩
  rcases hterm with hms | hml
  · exact h.2 .MachineStop hms
  · exact h.2 .MemoryLeak hml

end ClosedCasAdequacy

end MiniRust.Iris
