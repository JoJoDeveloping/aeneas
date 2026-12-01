import MiniRust.Iris.ParAdequacy
import MiniRust.RunSoundness

/-! # End-to-End Verified Multi-Threaded Showcase (`ParShowcase`)

Defines `parShowcaseProg`, a well-formed multi-threaded MiniRust program on `X86_64` where `main`
allocates a shared `(u32, i32)` pair on the heap, creates a lock `lid`, initializes `(*p).0 = lid`
and `(*p).1 = 10`, spawns `worker(p)`, exercises contended `Lock.Acquire`/`Lock.Release`
concurrently with `worker` (`worker` acquires `lid`, writes `(*p).1 = 42`, releases `lid`, and
returns via `Terminator.Return` on `.BottomOfStack`), joins `worker`, reads `(*p).1 = 42` under
the lock, prints `"42\n"` via `PrintStdout`, and exits via `Exit`.
-/

open _root_.Iris _root_.Iris.BI _root_.Iris.ProofMode _root_.Iris.Algebra
open _root_.Auth _root_.Iris.ORA _root_.Iris.COFE _root_.Iris.Std
open Specr MiniRust

namespace MiniRust.Iris

section ParShowcaseProgram

def psMainName : FnName := ⟨⟨0⟩⟩
def psWorkerName : FnName := ⟨⟨1⟩⟩

def psU32Ty : Ty := .Int { signed := .Unsigned, size := Size.fromBytesConst 4 }
def psI32Ty : Ty := .Int { signed := .Signed, size := Size.fromBytesConst 4 }
def psPairTy : Ty := .Tuple [(⟨0⟩, psU32Ty), (⟨4⟩, psI32Ty)] ⟨⟨8⟩, ⟨2⟩, none⟩ none
def psRawPtrTy : Ty := .Ptr (.Raw .None)
def psFnPtrTy : Ty := .Ptr .FnPtr

private abbrev psSz4 : Size := Size.fromBytesConst 4
private abbrev psSz8 : Size := Size.fromBytesConst 8
private abbrev psAl4 : Align := ⟨2⟩

def psMRet : LocalName := ⟨⟨0⟩⟩
def psMPtr : LocalName := ⟨⟨1⟩⟩
def psMLid : LocalName := ⟨⟨2⟩⟩
def psMTid : LocalName := ⟨⟨3⟩⟩
def psMVal : LocalName := ⟨⟨4⟩⟩

def psWRet : LocalName := ⟨⟨0⟩⟩
def psWArg : LocalName := ⟨⟨1⟩⟩
def psWLid : LocalName := ⟨⟨2⟩⟩

def psBb (n : UInt32) : BbName := ⟨⟨n⟩⟩

private def psDerefPair (loc : LocalName) : PlaceExpr :=
  .Deref (.Load (.Local loc)) psPairTy

def psMainFn : Function := {
  locals := { entries := [
    (psMRet, unitTy), (psMPtr, psRawPtrTy), (psMLid, psU32Ty), (psMTid, psU32Ty), (psMVal, psI32Ty)
  ] }
  args := []
  ret := psMRet
  calling_convention := .C
  blocks := { entries := [
    (psBb 0, {
      statements := [.StorageLive psMPtr, .StorageLive psMLid, .StorageLive psMTid, .StorageLive psMVal]
      terminator := .Intrinsic .Allocate
        [.Constant (.Int 8) psU32Ty, .Constant (.Int 4) psU32Ty] (.Local psMPtr) (some (psBb 1))
      kind := .Regular
    }),
    (psBb 1, {
      statements := [.Assign (.Field (psDerefPair psMPtr) 1) (.Constant (.Int 10) psI32Ty)]
      terminator := .Intrinsic (.Lock .Create) [] (.Local psMLid) (some (psBb 2))
      kind := .Regular
    }),
    (psBb 2, {
      statements := [.Assign (.Field (psDerefPair psMPtr) 0) (.Load (.Local psMLid))]
      terminator := .Intrinsic .Spawn
        [.Constant (.FnPointer psWorkerName) psFnPtrTy, .Load (.Local psMPtr)] (.Local psMTid) (some (psBb 3))
      kind := .Regular
    }),
    (psBb 3, {
      statements := []
      terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 4))
      kind := .Regular
    }),
    (psBb 4, {
      statements := []
      terminator := .Intrinsic (.Lock .Release) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 5))
      kind := .Regular
    }),
    (psBb 5, {
      statements := []
      terminator := .Intrinsic .Join [.Load (.Local psMTid)] (.Local psMRet) (some (psBb 6))
      kind := .Regular
    }),
    (psBb 6, {
      statements := []
      terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 7))
      kind := .Regular
    }),
    (psBb 7, {
      statements := [.Assign (.Local psMVal) (.Load (.Field (psDerefPair psMPtr) 1))]
      terminator := .Intrinsic (.Lock .Release) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 8))
      kind := .Regular
    }),
    (psBb 8, {
      statements := []
      terminator := .Intrinsic .PrintStdout [.Load (.Local psMVal)] (.Local psMRet) (some (psBb 9))
      kind := .Regular
    }),
    (psBb 9, {
      statements := []
      terminator := .Intrinsic .Exit [] (.Local psMRet) (some (psBb 9))
      kind := .Regular
    })
  ] }
  start := psBb 0
  implicit_writes := false
}

def psWorkerFn : Function := {
  locals := { entries := [(psWRet, unitTy), (psWArg, psRawPtrTy), (psWLid, psU32Ty)] }
  args := [psWArg]
  ret := psWRet
  calling_convention := .C
  blocks := { entries := [
    (psBb 0, {
      statements := [
        .StorageLive psWLid,
        .Assign (.Local psWLid) (.Load (.Field (psDerefPair psWArg) 0))
      ]
      terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psWLid)] (.Local psWRet) (some (psBb 1))
      kind := .Regular
    }),
    (psBb 1, {
      statements := [.Assign (.Field (psDerefPair psWArg) 1) (.Constant (.Int 42) psI32Ty)]
      terminator := .Intrinsic (.Lock .Release) [.Load (.Local psWLid)] (.Local psWRet) (some (psBb 2))
      kind := .Regular
    }),
    (psBb 2, {
      statements := [.StorageDead psWLid]
      terminator := .Return
      kind := .Regular
    })
  ] }
  start := psBb 0
  implicit_writes := false
}

/-- Multi-threaded showcase MiniRust program: `main` allocates a shared `(u32, i32)` pair,
creates lock `0`, spawns `worker`, exercises lock contention (`Acquire`/`Release`), joins `worker`,
reads `42` under the lock, prints `"42\n"`, and exits. -/
def parShowcaseProg : Program := {
  functions := { entries := [(psMainName, psMainFn), (psWorkerName, psWorkerFn)] }
  start := psMainName
  globals := { entries := [] }
  traits := { entries := [] }
  vtables := { entries := [] }
}

def parShowcaseExpectedStdout : String := "42\n"

def parShowcaseTermOk (info : TerminationInfo) (out err : String) : Prop :=
  match info with
  | .MachineStop | .MemoryLeak => out = parShowcaseExpectedStdout ∧ err = ""
  | .Deadlock => True
  | _ => False

def parShowcaseTermPost {GF : BundledGFunctors} [OutputGS GF] (info : TerminationInfo) : IProp GF :=
  match info with
  | .MachineStop | .MemoryLeak =>
    iprop(output_is .Stdout parShowcaseExpectedStdout ∗ output_is .Stderr "")
  | .Deadlock => iprop(True)
  | _ => iprop(False)

theorem parShowcaseTermPost_sound {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [OutputGS GF]
    (info : TerminationInfo) (out err : String) :
    iprop(output_interp out err ∗ parShowcaseTermPost info) ⊢@{IProp GF} |={⊤}=>
      ⌜parShowcaseTermOk info out err⌝ := by
  cases info with
  | MachineStop | MemoryLeak =>
    unfold parShowcaseTermPost parShowcaseTermOk
    iintro ⟨Hauth, Hout, Herr⟩
    ihave %hout := output_agree .Stdout out err parShowcaseExpectedStdout $$ Hauth Hout
    ihave %herr := output_agree .Stderr out err "" $$ Hauth Herr
    imodintro; ipureintro; exact ⟨hout.symm, herr.symm⟩
  | Deadlock =>
    unfold parShowcaseTermPost parShowcaseTermOk
    iintro _; imodintro; ipureintro; trivial
  | Ub _ | Abort | IllFormed _ =>
    unfold parShowcaseTermPost
    iintro ⟨_, %Hf⟩; exfalso; exact Hf

theorem parShowcaseProg_wf : parShowcaseProg.Wf X86_64 := by
  unfold Program.Wf; decide +kernel

theorem parShowcaseProg_initOk : parShowcaseProg.InitOk X86_64 = true := by
  decide +kernel

theorem parShowcaseProg_noInt2Ptr : parShowcaseProg.noInt2Ptr = true := by
  decide

section SmokeTests

#guard (let r := runBasicProgramPure X86_64 parShowcaseProg 0 500
  ((r.outcome == .Terminated .MachineStop) || (r.outcome == .Terminated .MemoryLeak)) &&
    r.stdout == parShowcaseExpectedStdout && r.stderr == "")

#guard (let r := runBasicProgramPure X86_64 parShowcaseProg 7 500
  ((r.outcome == .Terminated .MachineStop) || (r.outcome == .Terminated .MemoryLeak)) &&
    r.stdout == parShowcaseExpectedStdout && r.stderr == "")

#guard (let r := runBasicProgramPure X86_64 parShowcaseProg 42 500
  ((r.outcome == .Terminated .MachineStop) || (r.outcome == .Terminated .MemoryLeak)) &&
    r.stdout == parShowcaseExpectedStdout && r.stderr == "")

end SmokeTests

end ParShowcaseProgram

section ParShowcaseHelpers

private abbrev psPtr := ThinPointer (BasicProvenance Unit)

private def psLockN : Namespace := nroot .@ "psLock"
private def psJoinN : Namespace := nroot .@ "psJoin"

private abbrev psPlace (p : psPtr) : Place (BasicProvenance Unit) :=
  { ptr := p.widen none, aligned := true }

private def psField1Ptr (p : psPtr) : psPtr :=
  { addr := p.addr + 4, provenance := p.provenance }

private def psLockInv {GF : BundledGFunctors} [BasicMemGS X86_64 GF] [TokenG GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : psPtr) (γInit γDone : GName) : IProp GF :=
  iprop((token γInit ∗ place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 10) psI32Ty) ∨
        (token γDone ∗ place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 42) psI32Ty))

private theorem ps_step_fupd_intro {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF]
    (P : IProp GF) :
    P ⊢ |={⊤,∅}=> ▷ |={∅,⊤}=> P := by
  iintro HP; iapply fupd_mask_intro; · simp
  iintro Hclose; imodintro; imod Hclose; imodintro; iexact HP

private theorem ps_iwp_frame_emp {E : EffectSig} {α : Type} {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] {H : iHandler E GF} {TermPost : TerminationInfo → IProp GF}
    {t : ITree E (Except TerminationInfo α)} {Φ : α → IProp GF}
    (ht : (emp : IProp GF) ⊢ iwp_itree H TermPost t Φ) (R : IProp GF) :
    R ⊢ iwp_itree H TermPost t (fun x => iprop(Φ x ∗ R)) := by
  iintro HR; iapply (iwp_itree_frame_r H TermPost t Φ R) $$ HR; iapply ht; itrivial

private theorem ps_widePtrWf : Target.WidePtrWf X86_64 := by
  unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl

private theorem ps_par_step_fold_lang
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (tid : ThreadId) (t : Thread (BasicMem X86_64)) :
    iwp_itree (lang_iHandler X86_64 (parConc_iHandler (BasicMem X86_64)
        (par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost) tid)
        (TermPost .MemoryLeak))
      TermPost (t.stepLang env).run
      (fun t' => iprop(|={⊤}[∅]▷=>
        match t'.state with
        | .Enabled => par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid t'
        | .Terminated => thread_terminated tid.toNat
        | .BlockedOnJoin target =>
          thread_terminated target.toNat -∗
            par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid
              { t' with state := .Enabled }
        | .BlockedOnLock lid =>
          par_lock_woken lid.toNat tid -∗
            ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
              par_lock_interp physLocks ∗
              par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid
                { t' with state := .Enabled })) ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid t :=
  par_thread_steps_fold env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid t

private theorem ps_splitPairPts {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (addr : Address)
    (hal : psAl4.isAligned addr = true) :
    let p : psPtr := { addr := addr, provenance := some (id, ()) }
    alloc_info (T := X86_64) (GF := GF) id .Heap addr psSz8 psAl4 ∗
      alloc_alive (T := X86_64) id .Heap psSz8 (.own 1) ∗
      alloc_slice_pts (T := X86_64) id ⟨0⟩ (.own 1) (List.replicate psSz8.bytesNat .Uninit) ⊢@{IProp GF}
      |={⊤}=>
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts_uninit X86_64 env (psPlace p) (.own 1) psU32Ty ∗
      place_pts_uninit X86_64 env (psPlace (psField1Ptr p)) (.own 1) psI32Ty := by
  intro p
  iintro ⟨#Hinfo, Halive, Hslice⟩
  ihave Hpers := alloc_alive_persist (T := X86_64) id .Heap psSz8 (.own 1) $$ Halive
  imod Hpers with #HaliveD
  imodintro
  have hrep : List.replicate psSz8.bytesNat (AbstractByte.Uninit : ByteVal) =
      List.replicate psSz4.bytesNat .Uninit ++ List.replicate psSz4.bytesNat .Uninit := by
    decide
  rw [hrep]
  icases (alloc_slice_pts_append id ⟨0⟩ (.own 1) (List.replicate psSz4.bytesNat .Uninit)
    (List.replicate psSz4.bytesNat .Uninit)).mp $$ Hslice with ⟨Hsl0, Hsl1⟩
  have h4b : ({ log2 := 2 } : Align).bytes = 4 := rfl
  have hmod : addr % 4 = 0 := by
    change Int.emod addr 4 = 0
    rw [← h4b]
    exact beq_iff_eq.mp (by simpa only [Align.isAligned, psAl4] using hal)
  have hal1 : psAl4.isAligned (addr + 4) = true := by
    have h4m : (addr + 4) % 4 = 0 := by rw [Int.add_emod, hmod]; decide
    have h4e : Int.emod (addr + 4) 4 = 0 := h4m
    simpa only [Align.isAligned, psAl4, h4b, beq_iff_eq] using h4e
  isplitr
  · unfold ptr_inbounds_alive
    simp only [show (4 : Int) ≠ 0 by decide, ↓reduceIte, show (4 : Int) > 0 by decide]
    iexists id; iexists .Heap; iexists addr; iexists psSz8; iexists psAl4
    isplitr; · ipureintro; refine ⟨rfl, by simp [p], by simp [p, Size.bytes]; decide⟩
    isplitr; · iexact Hinfo
    iexact HaliveD
  isplitl [Hsl0]
  · unfold place_pts_uninit place_pts_raw psPlace
    iexists (List.replicate psSz4.bytesNat .Uninit)
    iexists id; iexists .Heap; iexists addr; iexists psSz8; iexists psAl4; iexists ⟨0⟩; iexists psSz4; iexists psAl4
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, ?_, rfl, rfl, hal, List.length_replicate⟩
      simp [p, Size.bytes, ThinPointer.widen]
    isplitr; · iexact Hinfo
    iexact Hsl0
  · unfold place_pts_uninit place_pts_raw psPlace psField1Ptr
    iexists (List.replicate psSz4.bytesNat .Uninit)
    iexists id; iexists .Heap; iexists addr; iexists psSz8; iexists psAl4; iexists ⟨4⟩; iexists psSz4; iexists psAl4
    isplitr
    · ipureintro
      refine ⟨rfl, rfl, ?_, rfl, rfl, hal1, List.length_replicate⟩
      simp only [p, Size.bytes, ThinPointer.widen]
      rw [Int.add_comm addr 4, Int.add_sub_cancel]; rfl
    isplitr; · iexact Hinfo
    rw [show (⟨4⟩ : Offset) = ⟨({ raw := 0 } : Offset).bytesNat +
        (List.replicate psSz4.bytesNat (AbstractByte.Uninit : ByteVal)).length⟩ by decide]
    iexact Hsl1

private theorem ps_evalPlace_deref_field
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (th : Thread (BasicMem X86_64)) (env : GlobalEnv (BasicMem X86_64))
    (fr : StackFrame (BasicMem X86_64)) (loc : LocalName) (locPtr p : psPtr) (dq : DFrac)
    (field : Int) (off : Offset) (field_ty : Ty)
    (hth : th = { stack := [fr], state := .Enabled, unwind_payloads := [] })
    (hcur : th.curFrame = .ret fr) (hloc : fr.locals.get loc = some locPtr)
    (hlty : fr.func.locals.get loc = some psRawPtrTy)
    (hwf : psRawPtrTy.Wf X86_64 env.prog)
    (hal : psAl4.isAligned p.addr = true)
    (hf0 : field ≥ 0) (hf2 : field < 2)
    (hidx : SpecList.indexAtM ([(⟨0⟩, psU32Ty), (⟨4⟩, psI32Ty)] : SpecList (Offset × Ty)) field =
      ITree.ret (off, field_ty))
    (hlay_f : Ty.layout X86_64 field_ty = ITree.ret (.Sized psSz4 psAl4))
    (hle : off ≤ psSz8)
    (hinb_off : SpecInt.inBounds (Size.bytes off) .Signed (Target.ptrSize X86_64) = true)
    (hinb_addr : SpecInt.inBounds (p.addr + Size.bytes off) .Unsigned (Target.ptrSize X86_64) = true) :
    let outPtr : psPtr := { addr := p.addr + Size.bytes off, provenance := p.provenance }
    iprop(ptr_inbounds_alive X86_64 p (Size.bytes off) .discard ∗
      place_pts X86_64 env (psPlace locPtr) dq (.Ptr (p.widen none)) psRawPtrTy) ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (th.evalPlaceLang env (.Field (psDerefPair loc) field)).run
        (fun res => iprop(⌜res = ((psPlace outPtr, field_ty), th)⌝ ∗
          ptr_inbounds_alive X86_64 p (Size.bytes off) .discard ∗
          place_pts X86_64 env (psPlace locPtr) dq (.Ptr (p.widen none)) psRawPtrTy)) := by
  subst hth
  intro outPtr
  refine iwp_evalPlace_field H_conc TermPost _ env (psDerefPair loc) field _ _ ?_
  refine iwp_evalPlace_deref_raw H_conc NoErrPost _ env (.Load (.Local loc)) psPairTy _ _ ?_
  iintro ⟨Hpib, Hlp⟩
  ihave Hld := (iwp_evalValue_load_local_noSafePtrs H_conc NoErrPost
    { stack := [fr], state := .Enabled, unwind_payloads := [] } env fr loc psRawPtrTy locPtr dq
    (.Ptr (p.widen none)) hcur hlty hloc hwf (by unfold psRawPtrTy Ty.hasNoSafePtrs; rfl) :
    place_pts X86_64 env (psPlace locPtr) dq (.Ptr (p.widen none)) psRawPtrTy ⊢ _) $$ Hlp
  ihave HldF := iwp_itree_frame_r (lang_iHandler X86_64 H_conc LeakPost) NoErrPost _ _
    (ptr_inbounds_alive X86_64 p (Size.bytes off) .discard) $$ Hpib Hld
  iapply iwp_itree_mono $$ HldF
  intro ((v, ty), th1); iintro ⟨⟨%heq, Hlp'⟩, Hpib'⟩
  injection heq with hvt hth1; injection hvt with hv hty; subst hv hty hth1
  iexists p.widen none, (.Raw .None), (.Sized psSz8 psAl4), psAl4
  isplitr; · ipureintro; refine ⟨rfl, rfl, rfl, rfl, rfl⟩
  iexists [(⟨0⟩, psU32Ty), (⟨4⟩, psI32Ty)], ⟨⟨8⟩, ⟨2⟩, none⟩, none, off, field_ty,
    (.Sized psSz8 psAl4), psSz8, (.Sized psSz4 psAl4), DFrac.discard
  isplitr
  · ipureintro
    exact ⟨rfl, hf0, hf2, hidx, rfl, rfl, hle, hlay_f, hinb_off, hinb_addr⟩
  · isplitl [Hpib']
    · dsimp only [ThinPointer.widen]; iexact Hpib'
    iintro Hpib''
    isplitr
    · ipureintro
      simp [psPlace, outPtr, psAl4, hal, ThinPointer.widen, LayoutStrategy.isSized]
    · isplitl [Hpib'']
      · dsimp only [ThinPointer.widen]; iexact Hpib''
      iexact Hlp'

private theorem ps_valValid_unit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) :
    (emp : IProp GF) ⊢ val_valid X86_64 env unitValue unitTy := by
  iintro _; unfold val_valid unitValue unitTy tuple_fields_valid; ipureintro; exact ⟨rfl, trivial⟩

private theorem ps_valValid_u32 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int)
    (hi : IntType.canRepresent { signed := .Unsigned, size := Size.fromBytesConst 4 } i = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int i) psU32Ty := by
  iintro _; unfold val_valid psU32Ty; ipureintro; exact hi

private theorem ps_valValid_i32 {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (i : Int)
    (hi : IntType.canRepresent { signed := .Signed, size := Size.fromBytesConst 4 } i = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Int i) psI32Ty := by
  iintro _; unfold val_valid psI32Ty; ipureintro; exact hi

private theorem ps_unit_uninit_to_pts {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : Place (BasicProvenance Unit)) :
    place_pts_uninit X86_64 env p (.own 1) unitTy ⊢@{IProp GF} place_pts X86_64 env p (.own 1) unitValue unitTy := by
  unfold place_pts_uninit place_pts place_pts_raw
  iintro ⟨%bs, Hraw⟩
  icases Hraw with ⟨%id, %kind, %baddr, %asz, %aal, %off, %sz, %al, ⟨%h1, %h2, %h3, %hl, %h5, %h6, %hlen⟩, #Hinfo, Hsl⟩
  have hsz : sz = Size.ZERO :=
    (LayoutStrategy.Sized.inj (Option.some.inj (hl.symm.trans (rfl : unitTy.layout? X86_64 = _)))).1
  subst hsz
  have hnil : bs = [] := by
    cases bs with
    | nil => rfl
    | cons _ _ => cases hlen
  subst hnil
  iexists []
  isplitr
  · ipureintro
    unfold Ty.encode unitTy unitValue
    simp [assertM, SpecList.len, Size.bytesNat, Ty.encodeTupleFields]
    rfl
  isplitl [Hsl]
  · iexists id, kind, baddr, asz, aal, off, Size.ZERO, al
    isplitr; · ipureintro; exact ⟨h1, h2, h3, hl, h5, h6, hlen⟩
    isplitr; · iexact Hinfo
    iexact Hsl
  · iapply (ps_valValid_unit env); itrivial

private theorem ps_evalValue_constant_fnPointer
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (th : Thread (BasicMem X86_64)) (env : GlobalEnv (BasicMem X86_64))
    (fnName : FnName) (ptr : ThinPointer (BasicProvenance Unit)) (ty : Ty)
    (hget : env.fn_ptrs.get fnName = some ptr) :
    (emp : IProp GF) ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (th.evalValueLang env (.Constant (.FnPointer fnName) ty)).run
        (fun res => iprop(⌜res = ((.Ptr (ptr.widen none), ty), th)⌝)) := by
  have heval : env.evalConstant (.FnPointer fnName) = Pure.pure (.Ptr (ptr.widen none)) := by
    unfold GlobalEnv.evalConstant
    dsimp only
    have hidx : (liftM (env.fn_ptrs.indexAtM fnName) :
        ResultPanicM (ThinPointer (BasicProvenance Unit))) = Pure.pure ptr := by
      simp [SpecMap.indexAtM, hget, Option.unwrapM]
    rw [hidx]; rfl
  have heq : th.evalValueLang env (.Constant (.FnPointer fnName) ty) =
      pure ((.Ptr (ptr.widen none), ty), th) := by
    unfold Thread.evalValueLang
    rw [heval]; rfl
  rw [heq]
  dsimp only [ExceptT.run, ExceptT.mk, ITree.pure, Pure.pure, ExceptT.pure, iwp_itree]
  iintro _; imodintro; ipureintro; rfl

private instance ps_ptr_inbounds_timeless {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (p : ThinPointer (BasicProvenance Unit)) (off : Int) (dq : DFrac) :
    Timeless (PROP := IProp GF) (ptr_inbounds_alive X86_64 p off dq) := by
  unfold ptr_inbounds_alive
  split <;> infer_instance

private instance ps_ptr_inbounds_persistent {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (p : ThinPointer (BasicProvenance Unit)) (off : Int) :
    Persistent (PROP := IProp GF) (ptr_inbounds_alive X86_64 p off .discard) := by
  unfold ptr_inbounds_alive
  split <;> infer_instance

private instance ps_place_pts_timeless {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (v : Value (BasicProvenance Unit)) (ty : Ty) :
    Timeless (PROP := IProp GF) (place_pts X86_64 env p dq v ty) := by
  unfold place_pts place_pts_raw
  infer_instance

private theorem ps_fnFromPtr_worker {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (m₀ : Machine (BasicMem X86_64)) (start_fn : Function) (ret_ty : Ty)
    (t₀ : Thread (BasicMem X86_64)) (retPtr : ThinPointer (BasicProvenance Unit)) (retId : AllocId)
    (hpost : MachineNewPost X86_64 parShowcaseProg .Stdout .Stderr m₀ start_fn ret_ty t₀ retPtr retId) :
    listSep (fn_init_res X86_64 m₀.toGlobalEnv) m₀.toGlobalEnv.prog.functions.entries ⊢@{IProp GF}
      ∃ workerPtr,
        ⌜m₀.toGlobalEnv.fn_ptrs.get psWorkerName = some workerPtr ∧
          0 < workerPtr.addr ∧
          m₀.toGlobalEnv.fnFromPtr (.Ptr (workerPtr.widen none)) = .ret (.ok psWorkerFn)⌝ := by
  have hentries : m₀.toGlobalEnv.prog.functions.entries = [(psMainName, psMainFn), (psWorkerName, psWorkerFn)] := by
    change m₀.prog.functions.entries = _
    rw [hpost.prog_eq]
    rfl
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
  refine ⟨hget1, hpos1, fnFromPtr_of_fn_ptrs_dom m₀.toGlobalEnv psWorkerName psWorkerFn ptr1 ?_ hget1 ?_ ?_⟩
  · change m₀.prog.functions.get psWorkerName = some psWorkerFn
    rw [hpost.prog_eq]; rfl
  · intro ⟨a', pr'⟩
    rcases ptr1 with ⟨a1, pr1⟩
    change (a' == a1 && pr' == pr1) = true ↔ _
    simp only [Bool.and_eq_true, beq_iff_eq]
    cases pr' with
    | none =>
      cases pr1 with
      | none => simp
      | some _ => simp
    | some p' =>
      rcases p' with ⟨⟨id'⟩, ⟨⟩⟩
      cases pr1 with
      | none => simp
      | some p1 =>
        rcases p1 with ⟨⟨id1'⟩, ⟨⟩⟩
        simp
  · intro name ptr' hmem hpeq
    subst hpeq
    rcases hpost.fn_ptrs_dom name ptr' hmem with ⟨hg', f0, hf0⟩
    have hcases : name = psMainName ∨ name = psWorkerName := by
      change parShowcaseProg.functions.get name = some f0 at hf0
      unfold parShowcaseProg at hf0
      rcases name with ⟨⟨s⟩⟩
      by_cases h0 : s = 0
      · left; simp [h0]; rfl
      · by_cases h1 : s = 1
        · right; simp [h1]; rfl
        · exfalso
          have hgetn : (SpecMap.mk [(psMainName, psMainFn), (psWorkerName, psWorkerFn)]).get ⟨⟨s⟩⟩ = none := by
            unfold SpecMap.get List.find?
            have hc0 : (compare psMainName ⟨⟨s⟩⟩ == .eq) = false := by
              simp only [beq_eq_false_iff_ne]; intro hc
              exact h0 (by cases (Std.LawfulEqOrd.eq_of_compare hc : psMainName = ⟨⟨s⟩⟩); rfl)
            have hc1 : (compare psWorkerName ⟨⟨s⟩⟩ == .eq) = false := by
              simp only [beq_eq_false_iff_ne]; intro hc
              exact h1 (by cases (Std.LawfulEqOrd.eq_of_compare hc : psWorkerName = ⟨⟨s⟩⟩); rfl)
            simp [hc0, hc1]
          change (SpecMap.mk [(psMainName, psMainFn), (psWorkerName, psWorkerFn)]).get ⟨⟨s⟩⟩ = some f0 at hf0
          rw [hgetn] at hf0; cases hf0
    rcases hcases with rfl | rfl
    · have : some ptr0 = some ptr' := hget0.symm.trans hg'
      exact absurd (Option.some.inj this) hne_ptr
    · rfl

private theorem ps_par_lockAcquire_next
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (lid : LockId)
    (thSelf thNext : Thread (BasicMem X86_64)) (nb : BbName) (retPlace : Place (BasicProvenance Unit))
    (R Rem : IProp GF) [Timeless R]
    (hnext_en : thNext.state = .Enabled) (hlid : 0 ≤ lid)
    (hjmp_t : thSelf.jumpToBlock nb = .ret thNext)
    (hjmp_f : ({ thSelf with state := .BlockedOnLock lid } : Thread (BasicMem X86_64)).jumpToBlock nb =
      .ret { thNext with state := .BlockedOnLock lid })
    (hnext : (par_lock_owner lid.toNat tid ∗ R ∗
        place_pts X86_64 env retPlace (.own 1) unitValue unitTy ∗ Rem) ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid thNext) :
    (is_par_lock N lid.toNat R ∗ place_pts_uninit X86_64 env retPlace (.own 1) unitTy ∗ Rem) ⊢
      (parConc_iHandler (BasicMem X86_64)
        (par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost) tid).handle
        (.lockAcquire lid)
        (fun (acq : Bool) =>
          let th3 := ((unitValue : Value (BasicProvenance Unit)), if acq = true then thSelf else { thSelf with state := .BlockedOnLock lid }).snd
          iprop(∃ th4, ⌜unitTy.Wf X86_64 env.prog ∧ th3.jumpToBlock nb = .ret th4⌝ ∗
            val_valid X86_64 env ((unitValue : Value (BasicProvenance Unit)), if acq = true then thSelf else { thSelf with state := .BlockedOnLock lid }).fst unitTy ∗
            place_pts_uninit X86_64 env retPlace (.own 1) unitTy ∗
            (place_pts X86_64 env retPlace (.own 1) ((unitValue : Value (BasicProvenance Unit)), if acq = true then thSelf else { thSelf with state := .BlockedOnLock lid }).fst unitTy -∗
              |={⊤}[∅]▷=>
                match th4.state with
                | .Enabled => par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid th4
                | .Terminated => thread_terminated tid.toNat
                | .BlockedOnJoin target => thread_terminated target.toNat -∗
                    par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid { th4 with state := .Enabled }
                | .BlockedOnLock l => par_lock_woken l.toNat tid -∗ ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
                    par_lock_interp physLocks ∗
                    par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid { th4 with state := .Enabled }))) := by
  let Ψ : (ConcSig (BasicMem X86_64)).Resp (.lockAcquire lid) → IProp GF := fun (acq : Bool) =>
    let th3 := ((unitValue : Value (BasicProvenance Unit)), if acq = true then thSelf else { thSelf with state := .BlockedOnLock lid }).snd
    iprop(∃ th4, ⌜unitTy.Wf X86_64 env.prog ∧ th3.jumpToBlock nb = .ret th4⌝ ∗
      val_valid X86_64 env ((unitValue : Value (BasicProvenance Unit)), if acq = true then thSelf else { thSelf with state := .BlockedOnLock lid }).fst unitTy ∗
      place_pts_uninit X86_64 env retPlace (.own 1) unitTy ∗
      (place_pts X86_64 env retPlace (.own 1) ((unitValue : Value (BasicProvenance Unit)), if acq = true then thSelf else { thSelf with state := .BlockedOnLock lid }).fst unitTy -∗
        |={⊤}[∅]▷=>
          match th4.state with
          | .Enabled => par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid th4
          | .Terminated => thread_terminated tid.toNat
          | .BlockedOnJoin target => thread_terminated target.toNat -∗
              par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid { th4 with state := .Enabled }
          | .BlockedOnLock l => par_lock_woken l.toNat tid -∗ ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
              par_lock_interp physLocks ∗
              par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid { th4 with state := .Enabled }))
  have hacq : ⊢@{IProp GF} ⌜0 ≤ lid⌝ -∗ is_par_lock N lid.toNat R -∗
      (∀ acq : Bool, (match acq with | true => par_lock_owner lid.toNat tid ∗ ▷ R | false => emp) -∗ Ψ acq) -∗
      (parConc_iHandler (BasicMem X86_64)
        (par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost) tid).handle
        (.lockAcquire lid) Ψ :=
    parConc_handle_lockAcquire env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost N tid lid R Ψ
  iintro ⟨#Hlock, HretU, Hrem⟩
  iapply hacq $$ %hlid Hlock [HretU Hrem]
  iintro %acq Hacq
  dsimp only [Ψ]
  cases acq with
  | true =>
    simp only [↓reduceIte]
    iexists thNext
    isplitr; · ipureintro; exact ⟨by unfold Ty.Wf unitTy Ty.checkWf; rfl, hjmp_t⟩
    isplitr; · iapply (ps_valValid_unit env); itrivial
    isplitl [HretU]; · iexact HretU
    iintro HretP
    rw [hnext_en]
    dsimp only
    icases Hacq with ⟨Hown, HR⟩
    iapply fupd_mask_intro; · simp
    iintro Hclose
    imodintro
    imod Hclose
    iapply hnext
    isplitl [Hown]; · iexact Hown
    isplitl [HR]; · iexact HR
    isplitl [HretP]; · iexact HretP
    iexact Hrem
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists { thNext with state := .BlockedOnLock lid }
    isplitr; · ipureintro; exact ⟨by unfold Ty.Wf unitTy Ty.checkWf; rfl, hjmp_f⟩
    isplitr; · iapply (ps_valValid_unit env); itrivial
    isplitl [HretU]; · iexact HretU
    iintro HretP
    dsimp only
    iapply ps_step_fupd_intro
    iintro Hwok %physLocks Hinterp
    ihave Hcl := par_lock_claim_woken N lid tid R $$ Hlock Hwok Hinterp
    imod Hcl with ⟨Hinterp', Hown, >HR⟩
    imodintro
    isplitl [Hinterp']; · iexact Hinterp'
    rw [show ({ thNext with state := .Enabled } : Thread (BasicMem X86_64)) = thNext by
      cases thNext; simpa using hnext_en.symm]
    iapply hnext
    isplitl [Hown]; · iexact Hown
    isplitl [HR]; · iexact HR
    isplitl [HretP]; · iexact HretP
    iexact Hrem

private theorem ps_par_lockRelease_next
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (tid : ThreadId) (lid : LockId)
    (thSelf thNext : Thread (BasicMem X86_64)) (nb : BbName) (retPlace : Place (BasicProvenance Unit))
    (R Rem : IProp GF) (hnext_en : thNext.state = .Enabled) (hlid : 0 ≤ lid)
    (hjmp : thSelf.jumpToBlock nb = .ret thNext)
    (hnext : (place_pts X86_64 env retPlace (.own 1) unitValue unitTy ∗ Rem) ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid thNext) :
    (is_par_lock N lid.toNat R ∗ par_lock_owner lid.toNat tid ∗ ▷ R ∗
        place_pts_uninit X86_64 env retPlace (.own 1) unitTy ∗ Rem) ⊢
      (parConc_iHandler (BasicMem X86_64)
        (par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost) tid).handle
        (.lockRelease lid)
        (fun _ => iprop(∃ th4, ⌜unitTy.Wf X86_64 env.prog ∧ thSelf.jumpToBlock nb = .ret th4⌝ ∗
          val_valid X86_64 env unitValue unitTy ∗
          place_pts_uninit X86_64 env retPlace (.own 1) unitTy ∗
          (place_pts X86_64 env retPlace (.own 1) unitValue unitTy -∗
            |={⊤}[∅]▷=>
              match th4.state with
              | .Enabled => par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid th4
              | .Terminated => thread_terminated tid.toNat
              | .BlockedOnJoin target => thread_terminated target.toNat -∗
                  par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid { th4 with state := .Enabled }
              | .BlockedOnLock l => par_lock_woken l.toNat tid -∗ ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
                  par_lock_interp physLocks ∗
                  par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid { th4 with state := .Enabled }))) := by
  let Ψ : (ConcSig (BasicMem X86_64)).Resp (.lockRelease lid) → IProp GF := fun _ =>
    iprop(∃ th4, ⌜unitTy.Wf X86_64 env.prog ∧ thSelf.jumpToBlock nb = .ret th4⌝ ∗
      val_valid X86_64 env unitValue unitTy ∗
      place_pts_uninit X86_64 env retPlace (.own 1) unitTy ∗
      (place_pts X86_64 env retPlace (.own 1) unitValue unitTy -∗
        |={⊤}[∅]▷=>
          match th4.state with
          | .Enabled => par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid th4
          | .Terminated => thread_terminated tid.toNat
          | .BlockedOnJoin target => thread_terminated target.toNat -∗
              par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid { th4 with state := .Enabled }
          | .BlockedOnLock l => par_lock_woken l.toNat tid -∗ ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
              par_lock_interp physLocks ∗
              par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid { th4 with state := .Enabled }))
  have hrel : ⊢@{IProp GF} ⌜0 ≤ lid⌝ -∗ is_par_lock N lid.toNat R -∗
      par_lock_owner lid.toNat tid -∗ ▷ R -∗ Ψ () -∗
      (parConc_iHandler (BasicMem X86_64)
        (par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost) tid).handle
        (.lockRelease lid) Ψ :=
    parConc_handle_lockRelease env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost N tid lid R Ψ
  iintro ⟨#Hlock, Hown, HR, HretU, Hrem⟩
  iapply hrel $$ %hlid Hlock Hown HR [HretU Hrem]
  dsimp only [Ψ]
  iexists thNext
  isplitr; · ipureintro; exact ⟨by unfold Ty.Wf unitTy Ty.checkWf; rfl, hjmp⟩
  isplitr; · iapply (ps_valValid_unit env); itrivial
  isplitl [HretU]; · iexact HretU
  iintro HretP
  rw [hnext_en]
  dsimp only
  iapply ps_step_fupd_intro
  iapply hnext
  isplitl [HretP]; · iexact HretP
  iexact Hrem

private theorem ps_par_join_next
    {hlc : HasLC} {GF : BundledGFunctors}
    [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF] [ThreadStatusGS GF] [ParLockGS GF] [TokenG GF]
    (env : GlobalEnv (BasicMem X86_64)) (TermPost : TerminationInfo → IProp GF)
    (N : Namespace) (γ : GName × GName) (tid target : ThreadId)
    (thSelf thNext : Thread (BasicMem X86_64)) (nb : BbName) (retPlace : Place (BasicProvenance Unit))
    (Q Rem : IProp GF) (hnext_en : thNext.state = .Enabled)
    (hjmp_t : thSelf.jumpToBlock nb = .ret thNext)
    (hjmp_f : ({ thSelf with state := .BlockedOnJoin target } : Thread (BasicMem X86_64)).jumpToBlock nb =
      .ret { thNext with state := .BlockedOnJoin target })
    (hnext : ((|={⊤}=> ▷ Q) ∗ place_pts X86_64 env retPlace (.own 1) unitValue unitTy ∗ Rem) ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid thNext) :
    (join_handle N γ target Q ∗ place_pts_uninit X86_64 env retPlace (.own 1) unitTy ∗ Rem) ⊢
      (parConc_iHandler (BasicMem X86_64)
        (par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost) tid).handle
        (.join target)
        (fun (done : Bool) =>
          let th3 := ((unitValue : Value (BasicProvenance Unit)), if done = true then thSelf else { thSelf with state := .BlockedOnJoin target }).snd
          iprop(∃ th4, ⌜unitTy.Wf X86_64 env.prog ∧ th3.jumpToBlock nb = .ret th4⌝ ∗
            val_valid X86_64 env ((unitValue : Value (BasicProvenance Unit)), if done = true then thSelf else { thSelf with state := .BlockedOnJoin target }).fst unitTy ∗
            place_pts_uninit X86_64 env retPlace (.own 1) unitTy ∗
            (place_pts X86_64 env retPlace (.own 1) ((unitValue : Value (BasicProvenance Unit)), if done = true then thSelf else { thSelf with state := .BlockedOnJoin target }).fst unitTy -∗
              |={⊤}[∅]▷=>
                match th4.state with
                | .Enabled => par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid th4
                | .Terminated => thread_terminated tid.toNat
                | .BlockedOnJoin tg => thread_terminated tg.toNat -∗
                    par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid { th4 with state := .Enabled }
                | .BlockedOnLock l => par_lock_woken l.toNat tid -∗ ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
                    par_lock_interp physLocks ∗
                    par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid { th4 with state := .Enabled }))) := by
  let Ψ : (ConcSig (BasicMem X86_64)).Resp (.join target) → IProp GF := fun (done : Bool) =>
    let th3 := ((unitValue : Value (BasicProvenance Unit)), if done = true then thSelf else { thSelf with state := .BlockedOnJoin target }).snd
    iprop(∃ th4, ⌜unitTy.Wf X86_64 env.prog ∧ th3.jumpToBlock nb = .ret th4⌝ ∗
      val_valid X86_64 env ((unitValue : Value (BasicProvenance Unit)), if done = true then thSelf else { thSelf with state := .BlockedOnJoin target }).fst unitTy ∗
      place_pts_uninit X86_64 env retPlace (.own 1) unitTy ∗
      (place_pts X86_64 env retPlace (.own 1) ((unitValue : Value (BasicProvenance Unit)), if done = true then thSelf else { thSelf with state := .BlockedOnJoin target }).fst unitTy -∗
        |={⊤}[∅]▷=>
          match th4.state with
          | .Enabled => par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid th4
          | .Terminated => thread_terminated tid.toNat
          | .BlockedOnJoin tg => thread_terminated tg.toNat -∗
              par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid { th4 with state := .Enabled }
          | .BlockedOnLock l => par_lock_woken l.toNat tid -∗ ∀ physLocks, par_lock_interp physLocks ={⊤}=∗
              par_lock_interp physLocks ∗
              par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost tid { th4 with state := .Enabled }))
  have hj : ⊢@{IProp GF} join_handle N γ target Q -∗
      (∀ done : Bool, (match done with | true => ▷ Q | false => join_handle N γ target Q) -∗ Ψ done) -∗
      (parConc_iHandler (BasicMem X86_64)
        (par_thread_steps env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost) tid).handle
        (.join target) Ψ :=
    parConc_handle_join env (basicMem_iHandler X86_64 (TermPost .MemoryLeak)) TermPost N γ tid target Q Ψ
  iintro ⟨Hjh, HretU, Hrem⟩
  iapply hj $$ Hjh [HretU Hrem]
  iintro %done Hdone
  dsimp only [Ψ]
  cases done with
  | true =>
    simp only [↓reduceIte]
    iexists thNext
    isplitr; · ipureintro; exact ⟨by unfold Ty.Wf unitTy Ty.checkWf; rfl, hjmp_t⟩
    isplitr; · iapply (ps_valValid_unit env); itrivial
    isplitl [HretU]; · iexact HretU
    iintro HretP
    rw [hnext_en]; dsimp only
    iapply ps_step_fupd_intro
    iapply hnext
    isplitl [Hdone]; · imodintro; iexact Hdone
    isplitl [HretP]; · iexact HretP
    iexact Hrem
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexists { thNext with state := .BlockedOnJoin target }
    isplitr; · ipureintro; exact ⟨by unfold Ty.Wf unitTy Ty.checkWf; rfl, hjmp_f⟩
    isplitr; · iapply (ps_valValid_unit env); itrivial
    isplitl [HretU]; · iexact HretU
    iintro HretP
    dsimp only
    iapply ps_step_fupd_intro
    iintro Hterm
    rw [show ({ thNext with state := .Enabled } : Thread (BasicMem X86_64)) = thNext by
      cases thNext; simpa using hnext_en.symm]
    iapply hnext
    isplitl [Hdone Hterm]
    · iapply (join_claim N γ target Q) $$ Hdone Hterm
    isplitl [HretP]; · iexact HretP
    iexact Hrem

private theorem ps_place_pts_to_uninit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : Place (BasicProvenance Unit))
    (dq : DFrac) (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts X86_64 env p dq v ty ⊢@{IProp GF} place_pts_uninit X86_64 env p dq ty := by
  unfold place_pts place_pts_uninit
  iintro ⟨%bs, _, Hraw, _⟩
  iexists bs
  iexact Hraw

private theorem ps_place_pts_split_half {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : Place (BasicProvenance Unit))
    (v : Value (BasicProvenance Unit)) (ty : Ty) :
    place_pts X86_64 env p (.own 1) v ty ⊢@{IProp GF}
      place_pts X86_64 env p (.own (Qp.half 1)) v ty ∗
      place_pts X86_64 env p (.own (Qp.half 1)) v ty := by
  unfold place_pts place_pts_raw
  iintro ⟨%bs, %henc, ⟨%id, %kind, %baddr, %asz, %aal, %off, %sz, %al, %hpure, #Hinfo, Hsl⟩, #Hv⟩
  have hsp := (alloc_slice_pts_fractional (T := X86_64) (GF := GF) id off bs).fractional (Qp.half 1) (Qp.half 1)
  rw [Qp.half_add_half] at hsp
  icases hsp.mp $$ Hsl with ⟨Hsl1, Hsl2⟩
  isplitl [Hsl1]
  · iexists bs; isplitr; · ipureintro; exact henc
    isplitl [Hsl1]
    · iexists id, kind, baddr, asz, aal, off, sz, al
      isplitr; · ipureintro; exact hpure
      isplitr; · iexact Hinfo
      iexact Hsl1
    · iexact Hv
  · iexists bs; isplitr; · ipureintro; exact henc
    isplitl [Hsl2]
    · iexists id, kind, baddr, asz, aal, off, sz, al
      isplitr; · ipureintro; exact hpure
      isplitr; · iexact Hinfo
      iexact Hsl2
    · iexact Hv

private theorem ps_valValid_rawPtr {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : psPtr)
    (hpos : p.addr > 0)
    (hinb8 : SpecInt.inBounds (p.addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    (emp : IProp GF) ⊢ val_valid X86_64 env (.Ptr (p.widen none)) psRawPtrTy := by
  iintro _
  unfold val_valid psRawPtrTy ptr_valid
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
  isplitr
  · ipureintro; exact trivial
  dsimp only [PtrType.safePointee]
  itrivial

private theorem ps_evalStatement_storageDead_pts
    {hlc : HasLC} {GF : BundledGFunctors} [InvGS_gen hlc GF] [BasicMemGS X86_64 GF] [OutputGS GF]
    (H_conc : iHandler (ConcSig (BasicMem X86_64)) GF) (TermPost : TerminationInfo → IProp GF)
    {LeakPost : IProp GF} (env : GlobalEnv (BasicMem X86_64))
    (fr : StackFrame (BasicMem X86_64)) (up : SpecList (ThinPointer (BasicProvenance Unit)))
    (loc : LocalName) (ty : Ty) (sz : Size) (al : Align)
    (ptr : psPtr) (locals' : SpecMap LocalName psPtr) (id : AllocId)
    (hfty : fr.func.locals.indexAtM loc = .ret ty)
    (hlay : ty.layout? X86_64 = some (.Sized sz al))
    (hrem : fr.locals.remove loc = (some ptr, locals'))
    (hprov : ptr.provenance = some (id, ())) :
    alloc_info (T := X86_64) id .Stack ptr.addr sz al ∗
      alloc_alive (T := X86_64) id .Stack sz (.own 1) ∗
      place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢
      iwp_itree (lang_iHandler X86_64 H_conc LeakPost) TermPost
        (({ stack := [fr], state := .Enabled, unwind_payloads := up } : Thread (BasicMem X86_64)).evalStatementLang env (.StorageDead loc)).run
        (fun th' => iprop(⌜th' = { stack := [{ fr with locals := locals' }], state := .Enabled, unwind_payloads := up }⌝)) := by
  iintro ⟨#Hinfo, Halive, Hu⟩
  icases (show place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) ty ⊢@{IProp GF}
      iprop(∃ bs, place_pts_raw X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) bs ty) from by
      unfold place_pts_uninit; exact .rfl) $$ Hu with ⟨%bs, Hraw⟩
  icases (show place_pts_raw X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) bs ty ⊢@{IProp GF}
      iprop(∃ id', ∃ kind', ∃ ba', ∃ asz', ∃ aal', ∃ off', ∃ sz', ∃ al',
        ⌜({ ptr := ptr.widen none, aligned := true } : Place (BasicProvenance Unit)).aligned = true ∧
          ({ ptr := ptr.widen none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer.provenance = some (id', ()) ∧
          off'.bytes = ({ ptr := ptr.widen none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer.addr - ba' ∧
          ty.layout? X86_64 = some (.Sized sz' al') ∧
          ty.layout X86_64 = .ret (.Sized sz' al') ∧
          al'.isAligned ({ ptr := ptr.widen none, aligned := true } : Place (BasicProvenance Unit)).ptr.thin_pointer.addr = true ∧
          bs.length = sz'.bytesNat⌝ ∗
        alloc_info (T := X86_64) id' kind' ba' asz' aal' ∗
        alloc_slice_pts (T := X86_64) id' off' (.own 1) bs) from by
      unfold place_pts_raw; exact .rfl) $$ Hraw with
    ⟨%id', %kind', %ba', %asz', %aal', %off', %sz', %al', ⟨_, %hp', %hoff', %hl', _, _, %hlen'⟩, #Hinfo', Hsl⟩
  have hid : id' = id := by
    have : (some (id', ()) : Option (AllocId × Unit)) = some (id, ()) := by
      simpa [ThinPointer.widen] using hp'.symm.trans hprov
    exact (Prod.mk.inj (Option.some.inj this)).1
  subst id'
  have hsz' : sz' = sz :=
    (LayoutStrategy.Sized.inj (Option.some.inj (hl'.symm.trans hlay))).1
  subst sz'
  icases (alloc_info_agree id .Stack kind' ptr.addr ba' sz asz' al aal') $$ Hinfo Hinfo' with
    ⟨%hk, %hb, %hasz, %haal⟩
  subst hk hb hasz haal
  have hoff0 : off' = ⟨0⟩ := by
    cases off' with | mk ob =>
      have : ob = 0 := by simpa [Size.bytes, ThinPointer.widen] using hoff'
      subst this; rfl
  subst hoff0
  have hlay_ret : ty.layout X86_64 = .ret (.Sized sz al) :=
    Ty.layout_eq_ret_of_layout? X86_64 ty (.Sized sz al) hlay
  ihave Hsd := iwp_evalStatement_storageDead H_conc TermPost (LeakPost := LeakPost)
    { stack := [fr], state := .Enabled, unwind_payloads := up }
    env [] fr loc ty sz al ptr locals' id bs rfl hfty hlay_ret hrem hprov hlen' $$ [Hinfo Halive Hsl]
  · isplitr; · iexact Hinfo
    isplitl [Halive]; · iexact Halive
    iexact Hsl
  iapply iwp_itree_mono $$ Hsd
  intro th'; iintro %hth; ipureintro; simpa using hth

end ParShowcaseHelpers

section ParShowcaseProof

private abbrev psAl8 : Align := ⟨3⟩

private theorem ps_iwp_except_ret_ok {E : EffectSig} {GF : BundledGFunctors} [InvGS_gen .hasNoLC GF]
    (H : iHandler E GF) (TermPost : TerminationInfo → IProp GF) {A : Type} (x : A)
    (Φ : A → IProp GF) :
    Φ x ⊢ iwp_itree H TermPost (ExceptT.mk (ITree.ret (Except.ok x))).run Φ := by
  dsimp only [ExceptT.run, ExceptT.mk, iwp_itree]; exact fupd_intro

private instance ps_token_timeless {GF : BundledGFunctors} [TokenG GF] (γ : GName) :
    Timeless (PROP := IProp GF) (token γ) := by
  unfold token; infer_instance

private instance ps_lockInv_timeless {GF : BundledGFunctors} [InvGS_gen .hasNoLC GF]
    [BasicMemGS X86_64 GF] [TokenG GF]
    (env : GlobalEnv (BasicMem X86_64)) (p : psPtr) (γInit γDone : GName) :
    Timeless (PROP := IProp GF) (psLockInv env p γInit γDone) := by
  unfold psLockInv; infer_instance

private noncomputable abbrev psParH
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (tid : ThreadId) :
    iHandler (ConcSig (BasicMem X86_64)) MiniRustParGF :=
  parConc_iHandler (BasicMem X86_64)
    (par_thread_steps (GF := MiniRustParGF) env
      (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak)) parShowcaseTermPost)
    tid

private def psWorkerLocals2 (retPtr argPtr lidPtr : psPtr) : SpecMap LocalName psPtr :=
  ((SpecMap.empty.insertOnly psWRet retPtr).insertOnly psWArg argPtr).insertOnly psWLid lidPtr

private abbrev psWorkerFrame (locals : SpecMap LocalName psPtr) (bb : BbName) (stmt : Int) :
    StackFrame (BasicMem X86_64) :=
  { func := psWorkerFn, locals := locals, stack_pop_action := .BottomOfStack,
    next_block := bb, next_stmt := stmt, extra := () }

private theorem ps_worker_bb2
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (γ : GName × GName) (γInit : GName)
    (retPtr argPtr lidPtr : psPtr) (retId argId lidId : AllocId)
    (p : psPtr)
    (hret_prov : retPtr.provenance = some (retId, ()))
    (harg_prov : argPtr.provenance = some (argId, ()))
    (hlid_prov : lidPtr.provenance = some (lidId, ()))
    (_hal_lid : psAl4.isAligned lidPtr.addr = true) :
    let th : Thread (BasicMem X86_64) :=
      { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 2) 0],
        state := .Enabled, unwind_payloads := [] }
    alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
      alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
      place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
      alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
      place_pts X86_64 env (psPlace lidPtr) (.own 1) (.Int 0) psU32Ty ∗
      finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
      token (GF := MiniRustParGF) γInit ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (1 : Int) th := by
  intro th
  iintro ⟨Hri, Hra, Hrp, Hai, Haa, Hap, Hli, Hla, Hlp, Hfin, Htok⟩
  iapply ps_par_step_fold_lang
  have hblk2 : psWorkerFn.blocks.get (psBb 2) = some
      { statements := [.StorageDead psWLid], terminator := .Return, kind := .Regular } := rfl
  iapply (iwp_stepLang_stmt_singleton _ parShowcaseTermPost
    (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 2) 0) .Enabled [] env
    { statements := [.StorageDead psWLid], terminator := .Return, kind := .Regular }
    (.StorageDead psWLid) hblk2 rfl rfl _
    (iprop(alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
      alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
      place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
      alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
      place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
      token (GF := MiniRustParGF) γInit)) ?_)
  · iintro ⟨Hli', Hla', Hlu', Hri', Hra', Hrp', Hai', Haa', Hap', Hfin', Htok'⟩
    ihave Hsd := ps_evalStatement_storageDead_pts _ NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak) env
      (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 2) 0) []
      psWLid psU32Ty psSz4 psAl4 lidPtr ((SpecMap.empty.insertOnly psWRet retPtr).insertOnly psWArg argPtr)
      lidId rfl rfl rfl hlid_prov $$ [Hli' Hla' Hlu']
    · isplitl [Hli']; · iexact Hli'
      isplitl [Hla']; · iexact Hla'
      iexact Hlu'
    ihave Hw := iwp_itree_frame_r _ NoErrPost _ _
      iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hri' Hra' Hrp' Hai' Haa' Hap' Hfin' Htok'] Hsd
    · isplitl [Hri']; · iexact Hri'
      isplitl [Hra']; · iexact Hra'
      isplitl [Hrp']; · iexact Hrp'
      isplitl [Hai']; · iexact Hai'
      isplitl [Haa']; · iexact Haa'
      isplitl [Hap']; · iexact Hap'
      isplitl [Hfin']; · iexact Hfin'
      iexact Htok'
    iapply iwp_itree_mono $$ Hw
    intro th1; iintro ⟨%hth1, Hri'', Hra'', Hrp'', Hai'', Haa'', Hap'', Hfin'', Htok''⟩
    subst hth1
    iexists []; iexists (psWorkerFrame ((SpecMap.empty.insertOnly psWRet retPtr).insertOnly psWArg argPtr) (psBb 2) 0)
    isplitr; · ipureintro; rfl
    iapply ps_step_fupd_intro
    iapply ps_par_step_fold_lang
    dsimp only [List.nil_append]
    rw [show (0 : Int) + 1 = 1 from rfl]
    have hblk2' : (psWorkerFrame ((SpecMap.empty.insertOnly psWRet retPtr).insertOnly psWArg argPtr) (psBb 2) 1).func.blocks.get (psBb 2) =
        some { statements := [.StorageDead psWLid], terminator := .Return, kind := .Regular } := rfl
    iapply (iwp_stepLang_terminator_singleton (psParH env 1) parShowcaseTermPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      (psWorkerFrame ((SpecMap.empty.insertOnly psWRet retPtr).insertOnly psWArg argPtr) (psBb 2) 1) .Enabled [] env
      { statements := [.StorageDead psWLid], terminator := .Return, kind := .Regular } hblk2' rfl _
      (iprop(alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
        alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
        alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
        place_pts_uninit X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) psRawPtrTy ∗
        finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
        token (GF := MiniRustParGF) γInit)) ?_)
    · iintro ⟨Hri3, Hra3, Hrp3, Hai3, Haa3, Hau3, Hfin3, Htok3⟩
      ihave Hret := iwp_evalTerminator_return_bottom_unit (psParH env 1) parShowcaseTermPost
        (LeakPost := parShowcaseTermPost .MemoryLeak) env
        (psWorkerFrame ((SpecMap.empty.insertOnly psWRet retPtr).insertOnly psWArg argPtr) (psBb 2) 1) []
        psWArg psRawPtrTy retPtr argPtr retId argId psSz8 psAl8 (thread_terminated (1 : Int).toNat)
        (by dsimp only [psWorkerFrame, psWorkerFn]; decide) rfl rfl rfl rfl hret_prov harg_prov rfl (by unfold Ty.Wf unitTy Ty.checkWf; rfl)
        $$ [Hri3 Hra3 Hrp3 Hai3 Haa3 Hau3 Hfin3 Htok3]
      · isplitl [Hri3]; · iexact Hri3
        isplitl [Hra3]; · iexact Hra3
        isplitl [Hrp3]; · iexact Hrp3
        isplitl [Hai3]; · iexact Hai3
        isplitl [Haa3]; · iexact Haa3
        isplitl [Hau3]; · iexact Hau3
        have hfb : ⊢@{IProp MiniRustParGF}
            finish_oblig psJoinN γ (1 : Int) (token γInit) -∗
            ▷ token γInit -∗
            (thread_terminated (1 : Int).toNat -∗ (fun () => thread_terminated (1 : Int).toNat) ()) -∗
            (psParH env 1).handle .finishBottomFrame (fun () => thread_terminated (1 : Int).toNat) := by
          dsimp only [psParH]
          exact parConc_handle_finishBottomFrame env
            (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
            parShowcaseTermPost psJoinN γ (1 : Int) (token γInit)
            (fun () => thread_terminated (1 : Int).toNat)
        iapply hfb $$ Hfin3 [Htok3]
        · imodintro; iexact Htok3
        · iintro Ht; iexact Ht
      iapply iwp_itree_mono $$ Hret
      intro th2; iintro ⟨%hth2, Hterm⟩; subst hth2
      iapply ps_step_fupd_intro; iexact Hterm
    · isplitl [Hri'']; · iexact Hri''
      isplitl [Hra'']; · iexact Hra''
      isplitl [Hrp'']; · iexact Hrp''
      isplitl [Hai'']; · iexact Hai''
      isplitl [Haa'']; · iexact Haa''
      isplitl [Hap'']; · iapply (ps_place_pts_to_uninit env) $$ Hap''
      isplitl [Hfin'']; · iexact Hfin''
      iexact Htok''
  · isplitl [Hli]; · iexact Hli
    isplitl [Hla]; · iexact Hla
    isplitl [Hlp]
    · have hpl : psPlace lidPtr = { ptr := lidPtr.widen none, aligned := true } := by
        simp [psPlace]
      rw [← hpl]
      iapply (ps_place_pts_to_uninit env) $$ Hlp
    isplitl [Hri]; · iexact Hri
    isplitl [Hra]; · iexact Hra
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hai]; · iexact Hai
    isplitl [Haa]; · iexact Haa
    isplitl [Hap]; · iexact Hap
    isplitl [Hfin]; · iexact Hfin
    iexact Htok

private theorem ps_worker_bb1
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (γ : GName × GName) (γInit γDone : GName)
    (retPtr argPtr lidPtr : psPtr) (retId argId lidId : AllocId)
    (p : psPtr)
    (hret_prov : retPtr.provenance = some (retId, ()))
    (harg_prov : argPtr.provenance = some (argId, ()))
    (hlid_prov : lidPtr.provenance = some (lidId, ()))
    (hal_p : psAl4.isAligned p.addr = true)
    (hal_lid : psAl4.isAligned lidPtr.addr = true)
    (hinb_p4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true) :
    let th : Thread (BasicMem X86_64) :=
      { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 0],
        state := .Enabled, unwind_payloads := [] }
    par_lock_owner 0 (1 : Int) ∗
      psLockInv env p γInit γDone ∗
      is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      token (GF := MiniRustParGF) γDone ∗
      alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
      alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
      place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
      alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
      place_pts X86_64 env (psPlace lidPtr) (.own 1) (.Int 0) psU32Ty ∗
      finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (1 : Int) th := by
  intro th
  unfold psLockInv
  iintro ⟨Hown, Hdisj, #Hlock, #Hpib4, HtokD,
    Hri, Hra, Hrp, Hai, Haa, Hap, Hli, Hla, Hlp, Hfin⟩
  icases Hdisj with (⟨HtokI, Hf1⟩ | ⟨HtokD2, _⟩)
  · iapply ps_par_step_fold_lang
    have hblk1 : psWorkerFn.blocks.get (psBb 1) = some
        { statements := [.Assign (.Field (psDerefPair psWArg) 1) (.Constant (.Int 42) psI32Ty)],
          terminator := .Intrinsic (.Lock .Release) [.Load (.Local psWLid)] (.Local psWRet) (some (psBb 2)),
          kind := .Regular } := rfl
    iapply (iwp_stepLang_stmt_singleton _ parShowcaseTermPost
      (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 0) .Enabled [] env
      { statements := [.Assign (.Field (psDerefPair psWArg) 1) (.Constant (.Int 42) psI32Ty)],
        terminator := .Intrinsic (.Lock .Release) [.Load (.Local psWLid)] (.Local psWRet) (some (psBb 2)),
        kind := .Regular }
      (.Assign (.Field (psDerefPair psWArg) 1) (.Constant (.Int 42) psI32Ty)) hblk1 rfl rfl _
      (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
        ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts_uninit X86_64 env (psPlace (psField1Ptr p)) (.own 1) psI32Ty ∗
        par_lock_owner 0 (1 : Int) ∗ token (GF := MiniRustParGF) γDone ∗ token (GF := MiniRustParGF) γInit ∗
        alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
        alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
        alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
        alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
        alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
        place_pts X86_64 env (psPlace lidPtr) (.own 1) (.Int 0) psU32Ty ∗
        finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit))) ?_)
    · iintro ⟨Hlock', Hpib4', Hap', Hf1u, Hown', HtokD', HtokI', Hri', Hra', Hrp', Hai', Haa', Hli', Hla', Hlp', Hfin'⟩
      iapply (iwp_evalStatement_assign _ NoErrPost
        (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 0], state := .Enabled, unwind_payloads := [] }
        env (.Field (psDerefPair psWArg) 1) (.Constant (.Int 42) psI32Ty) _
        (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
          ptr_inbounds_alive X86_64 p 4 .discard ∗
          place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
          place_pts_uninit X86_64 env (psPlace (psField1Ptr p)) (.own 1) psI32Ty ∗
          par_lock_owner 0 (1 : Int) ∗ token (GF := MiniRustParGF) γDone ∗ token (GF := MiniRustParGF) γInit ∗
          alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
          alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
          place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
          alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
          alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
          alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
          alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
          place_pts X86_64 env (psPlace lidPtr) (.own 1) (.Int 0) psU32Ty ∗
          finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit))) ?_)
      {
      iintro ⟨Hlock'', Hpib4'', Hap'', Hf1u', Hown'', HtokD'', HtokI'', Hri'', Hra'', Hrp'', Hai'', Haa'', Hli'', Hla'', Hlp'', Hfin''⟩
      ihave Hpl := (ps_evalPlace_deref_field (psParH env 1) NoErrPost
        (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 0], state := .Enabled, unwind_payloads := [] }
        env (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 0)
        psWArg argPtr p (.own 1) 1 ⟨4⟩ psI32Ty rfl rfl rfl rfl
        (by unfold Ty.Wf psRawPtrTy Ty.checkWf PtrType.checkWf; rfl) hal_p
        (by decide) (by decide) rfl rfl (by decide) (by decide) hinb_p4) $$ [Hpib4'' Hap'']
      · isplitl [Hpib4'']; · rw [show Size.bytes ⟨4⟩ = (4 : Int) from rfl]; iexact Hpib4''
        simp only [psPlace]
        iexact Hap''
      ihave HplF := iwp_itree_frame_r _ NoErrPost _ _
        iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
        [Hlock'' Hf1u' Hown'' HtokD'' HtokI'' Hri'' Hra'' Hrp'' Hai'' Haa'' Hli'' Hla'' Hlp'' Hfin''] Hpl
      · isplitl [Hlock'']; · iexact Hlock''
        isplitl [Hf1u']; · iexact Hf1u'
        isplitl [Hown'']; · iexact Hown''
        isplitl [HtokD'']; · iexact HtokD''
        isplitl [HtokI'']; · iexact HtokI''
        isplitl [Hri'']; · iexact Hri''
        isplitl [Hra'']; · iexact Hra''
        isplitl [Hrp'']; · iexact Hrp''
        isplitl [Hai'']; · iexact Hai''
        isplitl [Haa'']; · iexact Haa''
        isplitl [Hli'']; · iexact Hli''
        isplitl [Hla'']; · iexact Hla''
        isplitl [Hlp'']; · iexact Hlp''
        iexact Hfin''
      iapply iwp_itree_mono $$ HplF
      intro ((pl, ty_d), th1); iintro ⟨⟨%hpl, _, Hap3⟩,
        Hlock3, Hf1u3, Hown3, HtokD3, HtokI3, Hri3, Hra3, Hrp3, Hai3, Haa3, Hli3, Hla3, Hlp3, Hfin3⟩
      injection hpl with hplt hth1; injection hplt with hpl_eq htyd_eq; subst hpl_eq htyd_eq hth1
      ihave HvalF := ps_iwp_frame_emp (iwp_evalValue_constant_int (psParH env 1) NoErrPost
        (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 0], state := .Enabled, unwind_payloads := [] }
        env 42 psI32Ty)
        iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
        [Hlock3 Hap3 Hf1u3 Hown3 HtokD3 HtokI3 Hri3 Hra3 Hrp3 Hai3 Haa3 Hli3 Hla3 Hlp3 Hfin3]
      · isplitl [Hlock3]; · iexact Hlock3
        isplitl [Hap3]; · iexact Hap3
        isplitl [Hf1u3]; · iexact Hf1u3
        isplitl [Hown3]; · iexact Hown3
        isplitl [HtokD3]; · iexact HtokD3
        isplitl [HtokI3]; · iexact HtokI3
        isplitl [Hri3]; · iexact Hri3
        isplitl [Hra3]; · iexact Hra3
        isplitl [Hrp3]; · iexact Hrp3
        isplitl [Hai3]; · iexact Hai3
        isplitl [Haa3]; · iexact Haa3
        isplitl [Hli3]; · iexact Hli3
        isplitl [Hla3]; · iexact Hla3
        isplitl [Hlp3]; · iexact Hlp3
        iexact Hfin3
      iapply iwp_itree_mono $$ HvalF
      intro ((v, ty_s), th2); iintro ⟨%hv, Hlock4, Hap4, Hf1u4, Hown4, HtokD4, HtokI4, Hri4, Hra4, Hrp4, Hai4, Haa4, Hli4, Hla4, Hlp4, Hfin4⟩
      injection hv with hvt hth2; injection hvt with hv_eq htys_eq; subst hv_eq htys_eq hth2
      isplitr; · ipureintro; refine ⟨rfl, by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl, by unfold Ty.Wf psI32Ty Ty.checkWf IntType.checkWf; rfl⟩
      isplitl [Hf1u4]
      · rw [show ({ addr := p.addr + Size.bytes ⟨4⟩, provenance := p.provenance } : psPtr) = psField1Ptr p by
          simp [psField1Ptr, Size.bytes]]
        iexact Hf1u4
      isplitr; · iapply (ps_valValid_i32 env 42 (by decide)); itrivial
      iintro Hf42
      iexists []; iexists (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 0)
      isplitr; · ipureintro; rfl
      iapply ps_step_fupd_intro
      iapply ps_par_step_fold_lang
      dsimp only [List.nil_append, psWorkerFrame]
      rw [show (0 : Int) + 1 = 1 from rfl]
      have hblk1' : (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 1).func.blocks.get (psBb 1) = some
          { statements := [.Assign (.Field (psDerefPair psWArg) 1) (.Constant (.Int 42) psI32Ty)],
            terminator := .Intrinsic (.Lock .Release) [.Load (.Local psWLid)] (.Local psWRet) (some (psBb 2)),
            kind := .Regular } := rfl
      iapply (iwp_stepLang_terminator_singleton _ parShowcaseTermPost
        (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 1) .Enabled [] env
        { statements := [.Assign (.Field (psDerefPair psWArg) 1) (.Constant (.Int 42) psI32Ty)],
          terminator := .Intrinsic (.Lock .Release) [.Load (.Local psWLid)] (.Local psWRet) (some (psBb 2)),
          kind := .Regular } hblk1' rfl _
        (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
          place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
          place_pts X86_64 env (psPlace lidPtr) (.own 1) (.Int 0) psU32Ty ∗
          par_lock_owner 0 (1 : Int) ∗
          place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 42) psI32Ty ∗
          token (GF := MiniRustParGF) γDone ∗ token (GF := MiniRustParGF) γInit ∗
          alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
          alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
          alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
          alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
          place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
          alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
          alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
          finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit))) ?_)
      · iintro ⟨Hlock5, Hrp5, Hlp5, Hown5, Hf42', HtokD5, HtokI5, Hri5, Hra5, Hai5, Haa5, Hap5, Hli5, Hla5, Hfin5⟩
        iapply (iwp_evalTerminator_intrinsic (by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl) (psParH env 1) parShowcaseTermPost
          (LeakPost := parShowcaseTermPost .MemoryLeak)
          { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 1], state := .Enabled, unwind_payloads := [] }
          env (.Lock .Release) [.Load (.Local psWLid)] (.Local psWRet) (psBb 2) _
          (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
            place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
            place_pts X86_64 env (psPlace lidPtr) (.own 1) (.Int 0) psU32Ty ∗
            par_lock_owner 0 (1 : Int) ∗
            place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 42) psI32Ty ∗
            token (GF := MiniRustParGF) γDone ∗ token (GF := MiniRustParGF) γInit ∗
            alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
            alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
            alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
            alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
            place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
            alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
            alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
            finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit))) ?_)
        {
        iintro ⟨Hlock6, Hrp6, Hlp6, Hown6, Hf42'', HtokD6, HtokI6, Hri6, Hra6, Hai6, Haa6, Hap6, Hli6, Hla6, Hfin6⟩
        ihave HlocR := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 1) NoErrPost
          (LeakPost := parShowcaseTermPost .MemoryLeak)
          { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 1], state := .Enabled, unwind_payloads := [] }
          env psWRet (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 1) unitTy retPtr rfl rfl rfl)
          iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
          [Hlock6 Hrp6 Hlp6 Hown6 Hf42'' HtokD6 HtokI6 Hri6 Hra6 Hai6 Haa6 Hap6 Hli6 Hla6 Hfin6]
        · isplitl [Hlock6]; · iexact Hlock6
          isplitl [Hrp6]; · iexact Hrp6
          isplitl [Hlp6]; · iexact Hlp6
          isplitl [Hown6]; · iexact Hown6
          isplitl [Hf42'']; · iexact Hf42''
          isplitl [HtokD6]; · iexact HtokD6
          isplitl [HtokI6]; · iexact HtokI6
          isplitl [Hri6]; · iexact Hri6
          isplitl [Hra6]; · iexact Hra6
          isplitl [Hai6]; · iexact Hai6
          isplitl [Haa6]; · iexact Haa6
          isplitl [Hap6]; · iexact Hap6
          isplitl [Hli6]; · iexact Hli6
          isplitl [Hla6]; · iexact Hla6
          iexact Hfin6
        iapply iwp_itree_mono $$ HlocR
        intro ((rp, rty), th1); iintro ⟨%hrp, Hlock7, Hrp7, Hlp7, Hown7, Hf42_7, HtokD7, HtokI7, Hri7, Hra7, Hai7, Haa7, Hap7, Hli7, Hla7, Hfin7⟩
        injection hrp with hrpt hth1; injection hrpt with hrp_eq hrty_eq; subst hrp_eq hrty_eq hth1
        have hmap1 : SpecList.mapStateM ([.Load (.Local psWLid)] : SpecList ValueExpr)
            ({ stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 1], state := .Enabled, unwind_payloads := [] } :
              Thread (BasicMem X86_64))
            (fun arg (th : Thread (BasicMem X86_64)) => th.evalValueLang env arg) =
            (({ stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 1], state := .Enabled, unwind_payloads := [] } :
                Thread (BasicMem X86_64)).evalValueLang env (.Load (.Local psWLid)) >>= fun (a, th') => pure ([a], th')) := rfl
        dsimp only
        rw [hmap1]
        iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (psParH env 1) (parShowcaseTermPost .MemoryLeak)) NoErrPost)
        ihave HldL := (iwp_evalValue_load_local_noSafePtrs (psParH env 1) NoErrPost
          (LeakPost := parShowcaseTermPost .MemoryLeak)
          { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 1], state := .Enabled, unwind_payloads := [] }
          env (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 1) psWLid psU32Ty lidPtr (.own 1) (.Int 0)
          rfl rfl rfl (by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl) (by unfold psU32Ty Ty.hasNoSafePtrs; rfl) :
          place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ⊢ _) $$
          [Hlp7]
        · rw [← show psPlace lidPtr = { ptr := lidPtr.widen none, aligned := true } by simp [psPlace]]
          iexact Hlp7
        ihave HldLF := iwp_itree_frame_r _ NoErrPost _ _
          iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
          [Hlock7 Hrp7 Hown7 Hf42_7 HtokD7 HtokI7 Hri7 Hra7 Hai7 Haa7 Hap7 Hli7 Hla7 Hfin7] HldL
        · isplitl [Hlock7]; · iexact Hlock7
          isplitl [Hrp7]; · iexact Hrp7
          isplitl [Hown7]; · iexact Hown7
          isplitl [Hf42_7]; · iexact Hf42_7
          isplitl [HtokD7]; · iexact HtokD7
          isplitl [HtokI7]; · iexact HtokI7
          isplitl [Hri7]; · iexact Hri7
          isplitl [Hra7]; · iexact Hra7
          isplitl [Hai7]; · iexact Hai7
          isplitl [Haa7]; · iexact Haa7
          isplitl [Hap7]; · iexact Hap7
          isplitl [Hli7]; · iexact Hli7
          isplitl [Hla7]; · iexact Hla7
          iexact Hfin7
        iapply iwp_itree_mono $$ HldLF
        intro ((lv, lty), th2); iintro ⟨⟨%hlv, Hlp8⟩, Hlock8, Hrp8, Hown8, Hf42_8, HtokD8, HtokI8, Hri8, Hra8, Hai8, Haa8, Hap8, Hli8, Hla8, Hfin8⟩
        injection hlv with hlvt hth2; injection hlvt with hlv_eq hlty_eq; subst hlv_eq hlty_eq hth2
        dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.pure, Pure.pure, ExceptT.pure, ITree.bind]
        iapply ps_iwp_except_ret_ok
        iapply (iwp_evalIntrinsic_lockRelease (psParH env 1) NoErrPost
          (LeakPost := parShowcaseTermPost .MemoryLeak) _ env 0 psU32Ty _)
        iapply (ps_par_lockRelease_next env parShowcaseTermPost psLockN (1 : Int) 0
          { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 1], state := .Enabled, unwind_payloads := [] }
          { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 2) 0], state := .Enabled, unwind_payloads := [] }
          (psBb 2) { ptr := retPtr.widen none, aligned := true }
          (psLockInv env p γInit γDone)
          (iprop(alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
            alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
            alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
            alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
            place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
            alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
            alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
            place_pts X86_64 env (psPlace lidPtr) (.own 1) (.Int 0) psU32Ty ∗
            finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
            token (GF := MiniRustParGF) γInit)) rfl (Int.le_refl 0) rfl
          (by
            iintro ⟨Hrp9, Hri9, Hra9, Hai9, Haa9, Hap9, Hli9, Hla9, Hlp9, Hfin9, HtokI9⟩
            iapply (ps_worker_bb2 env γ γInit retPtr argPtr lidPtr retId argId lidId p
              hret_prov harg_prov hlid_prov hal_lid)
            isplitl [Hri9]; · iexact Hri9
            isplitl [Hra9]; · iexact Hra9
            isplitl [Hrp9]; · iexact Hrp9
            isplitl [Hai9]; · iexact Hai9
            isplitl [Haa9]; · iexact Haa9
            isplitl [Hap9]; · iexact Hap9
            isplitl [Hli9]; · iexact Hli9
            isplitl [Hla9]; · iexact Hla9
            isplitl [Hlp9]; · iexact Hlp9
            isplitl [Hfin9]; · iexact Hfin9
            iexact HtokI9))
        isplitl [Hlock8]; · rw [show (0 : Int).toNat = 0 from rfl]; iexact Hlock8
        isplitl [Hown8]; · rw [show (0 : Int).toNat = 0 from rfl]; iexact Hown8
        isplitl [Hf42_8 HtokD8]
        · imodintro; unfold psLockInv
          iright
          isplitl [HtokD8]; · iexact HtokD8
          iexact Hf42_8
        isplitl [Hrp8]
        · iapply (ps_place_pts_to_uninit env) $$ Hrp8
        isplitl [Hri8]; · iexact Hri8
        isplitl [Hra8]; · iexact Hra8
        isplitl [Hai8]; · iexact Hai8
        isplitl [Haa8]; · iexact Haa8
        isplitl [Hap8]; · iexact Hap8
        isplitl [Hli8]; · iexact Hli8
        isplitl [Hla8]; · iexact Hla8
        isplitl [Hlp8]
        · rw [show psPlace lidPtr = { ptr := lidPtr.widen none, aligned := true } by simp [psPlace]]
          iexact Hlp8
        isplitl [Hfin8]; · iexact Hfin8
        iexact HtokI8
        }
        · isplitl [Hlock5]; · iexact Hlock5
          isplitl [Hrp5]; · iexact Hrp5
          isplitl [Hlp5]; · iexact Hlp5
          isplitl [Hown5]; · iexact Hown5
          isplitl [Hf42']; · iexact Hf42'
          isplitl [HtokD5]; · iexact HtokD5
          isplitl [HtokI5]; · iexact HtokI5
          isplitl [Hri5]; · iexact Hri5
          isplitl [Hra5]; · iexact Hra5
          isplitl [Hai5]; · iexact Hai5
          isplitl [Haa5]; · iexact Haa5
          isplitl [Hap5]; · iexact Hap5
          isplitl [Hli5]; · iexact Hli5
          isplitl [Hla5]; · iexact Hla5
          iexact Hfin5
      · isplitl [Hlock4]; · iexact Hlock4
        isplitl [Hrp4]; · iexact Hrp4
        isplitl [Hlp4]; · iexact Hlp4
        isplitl [Hown4]; · iexact Hown4
        isplitl [Hf42]
        · rw [show psField1Ptr p = { addr := p.addr + Size.bytes ⟨4⟩, provenance := p.provenance } by
            simp [psField1Ptr, Size.bytes]]
          iexact Hf42
        isplitl [HtokD4]; · iexact HtokD4
        isplitl [HtokI4]; · iexact HtokI4
        isplitl [Hri4]; · iexact Hri4
        isplitl [Hra4]; · iexact Hra4
        isplitl [Hai4]; · iexact Hai4
        isplitl [Haa4]; · iexact Haa4
        isplitl [Hap4]; · iexact Hap4
        isplitl [Hli4]; · iexact Hli4
        isplitl [Hla4]; · iexact Hla4
        iexact Hfin4
      }
      · isplitl [Hlock']; · iexact Hlock'
        isplitl [Hpib4']; · iexact Hpib4'
        isplitl [Hap']; · iexact Hap'
        isplitl [Hf1u]; · iexact Hf1u
        isplitl [Hown']; · iexact Hown'
        isplitl [HtokD']; · iexact HtokD'
        isplitl [HtokI']; · iexact HtokI'
        isplitl [Hri']; · iexact Hri'
        isplitl [Hra']; · iexact Hra'
        isplitl [Hrp']; · iexact Hrp'
        isplitl [Hai']; · iexact Hai'
        isplitl [Haa']; · iexact Haa'
        isplitl [Hli']; · iexact Hli'
        isplitl [Hla']; · iexact Hla'
        isplitl [Hlp']; · iexact Hlp'
        iexact Hfin'
    · isplitr; · unfold psLockInv; iexact Hlock
      isplitr; · iexact Hpib4
      isplitl [Hap]; · iexact Hap
      isplitl [Hf1]; · iapply (ps_place_pts_to_uninit env) $$ Hf1
      isplitl [Hown]; · iexact Hown
      isplitl [HtokD]; · iexact HtokD
      isplitl [HtokI]; · iexact HtokI
      isplitl [Hri]; · iexact Hri
      isplitl [Hra]; · iexact Hra
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hai]; · iexact Hai
      isplitl [Haa]; · iexact Haa
      isplitl [Hli]; · iexact Hli
      isplitl [Hla]; · iexact Hla
      isplitl [Hlp]; · iexact Hlp
      iexact Hfin
  · iexfalso
    ihave %hc := token_exclusive γDone $$ [HtokD HtokD2]
    · isplitl [HtokD] <;> iassumption
    ipureintro; exact hc

private theorem ps_worker_bb0_stmt1
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (γ : GName × GName) (γInit γDone : GName)
    (retPtr argPtr lidPtr : psPtr) (retId argId lidId : AllocId) (p : psPtr)
    (hret_prov : retPtr.provenance = some (retId, ()))
    (harg_prov : argPtr.provenance = some (argId, ()))
    (hlid_prov : lidPtr.provenance = some (lidId, ()))
    (hal_p : psAl4.isAligned p.addr = true) (hal_lid : psAl4.isAligned lidPtr.addr = true)
    (hinb_p0 : SpecInt.inBounds p.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hinb_p4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true) :
    let th : Thread (BasicMem X86_64) :=
      { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 1],
        state := .Enabled, unwind_payloads := [] }
    is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env (psPlace p) (.own (Qp.half 1)) (.Int 0) psU32Ty ∗
      token (GF := MiniRustParGF) γDone ∗
      alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
      place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
      alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
      alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
      place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
      alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
      place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (1 : Int) th := by
  intro th
  iintro ⟨#Hlock, #Hpib4, Hp0, HtokD, Hri, Hra, Hru, Hai, Haa, Hap, Hli, Hla, Hlu, Hfin⟩
  iapply ps_par_step_fold_lang
  have hblk0 : psWorkerFn.blocks.get (psBb 0) = some
      { statements := [.StorageLive psWLid, .Assign (.Local psWLid) (.Load (.Field (psDerefPair psWArg) 0))],
        terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psWLid)] (.Local psWRet) (some (psBb 1)),
        kind := .Regular } := rfl
  iapply (iwp_stepLang_stmt_singleton _ parShowcaseTermPost
    (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 1) .Enabled [] env
    { statements := [.StorageLive psWLid, .Assign (.Local psWLid) (.Load (.Field (psDerefPair psWArg) 0))],
      terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psWLid)] (.Local psWRet) (some (psBb 1)),
      kind := .Regular }
    (.Assign (.Local psWLid) (.Load (.Field (psDerefPair psWArg) 0))) hblk0 rfl rfl _
    (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts X86_64 env (psPlace p) (.own (Qp.half 1)) (.Int 0) psU32Ty ∗
      token (GF := MiniRustParGF) γDone ∗
      alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
      place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
      alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
      alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
      alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
      alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
      finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit))) ?_)
  · iintro ⟨Hlock', Hpib4', Hlu', Hap', Hp0', HtokD', Hri', Hra', Hru', Hai', Haa', Hli', Hla', Hfin'⟩
    iapply (iwp_evalStatement_assign _ NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 1], state := .Enabled, unwind_payloads := [] }
      env (.Local psWLid) (.Load (.Field (psDerefPair psWArg) 0)) _
      (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
        ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
        place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts X86_64 env (psPlace p) (.own (Qp.half 1)) (.Int 0) psU32Ty ∗
        token (GF := MiniRustParGF) γDone ∗
        alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
        alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
        place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
        alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
        alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
        alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
        alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
        finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit))) ?_)
    {
    iintro ⟨Hlock'', Hpib4'', Hlu'', Hap'', Hp0'', HtokD'', Hri'', Hra'', Hru'', Hai'', Haa'', Hli'', Hla'', Hfin''⟩
    ihave HdstF := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 1) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 1], state := .Enabled, unwind_payloads := [] }
      env psWLid (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 1) psU32Ty lidPtr rfl rfl rfl)
      iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hlock'' Hpib4'' Hlu'' Hap'' Hp0'' HtokD'' Hri'' Hra'' Hru'' Hai'' Haa'' Hli'' Hla'' Hfin'']
    · isplitl [Hlock'']; · iexact Hlock''
      isplitl [Hpib4'']; · iexact Hpib4''
      isplitl [Hlu'']; · iexact Hlu''
      isplitl [Hap'']; · iexact Hap''
      isplitl [Hp0'']; · iexact Hp0''
      isplitl [HtokD'']; · iexact HtokD''
      isplitl [Hri'']; · iexact Hri''
      isplitl [Hra'']; · iexact Hra''
      isplitl [Hru'']; · iexact Hru''
      isplitl [Hai'']; · iexact Hai''
      isplitl [Haa'']; · iexact Haa''
      isplitl [Hli'']; · iexact Hli''
      isplitl [Hla'']; · iexact Hla''
      iexact Hfin''
    iapply iwp_itree_mono $$ HdstF
    intro ((pl, ty_d), th1); iintro ⟨%hpl, Hlock3, Hpib4_3, Hlu3, Hap3, Hp0_3, HtokD3, Hri3, Hra3, Hru3, Hai3, Haa3, Hli3, Hla3, Hfin3⟩
    injection hpl with hplt hth1; injection hplt with hpl_eq htyd_eq; subst hpl_eq htyd_eq hth1
    have hpib0 : (emp : IProp MiniRustParGF) ⊢ ptr_inbounds_alive X86_64 p (Size.bytes ⟨0⟩) .discard := by
      iintro _; unfold ptr_inbounds_alive; simp [Size.bytes]; itrivial
    ihave Hpib0' := hpib0 $$ []
    · itrivial
    ihave Hsrc : iwp_itree (lang_iHandler X86_64 (psParH env 1) (parShowcaseTermPost .MemoryLeak)) NoErrPost
        (({ stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 1], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).evalValueLang env (.Load (.Field (psDerefPair psWArg) 0))).run
        (fun res => iprop(⌜res = ((.Int 0, psU32Ty),
            { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 1], state := .Enabled, unwind_payloads := [] })⌝ ∗
          place_pts X86_64 env (psPlace p) (.own (Qp.half 1)) (.Int 0) psU32Ty ∗
          place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy)) $$ [Hpib0' Hap3 Hp0_3]
    · iapply (iwp_evalValue_load_noSafePtrs
        (parConc_iHandler (BasicMem X86_64)
          (par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak)) parShowcaseTermPost) (1 : Int))
        NoErrPost (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 1], state := .Enabled, unwind_payloads := [] }
        env (.Field (psDerefPair psWArg) 0) _
        (iprop(ptr_inbounds_alive X86_64 p (Size.bytes ⟨0⟩) .discard ∗
          place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
          place_pts X86_64 env (psPlace p) (.own (Qp.half 1)) (.Int 0) psU32Ty)) ?_)
      · iintro ⟨Hpib0'', Hap3_, Hp0_3_⟩
        ihave Hfld := (ps_evalPlace_deref_field
          (parConc_iHandler (BasicMem X86_64)
            (par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak)) parShowcaseTermPost) (1 : Int))
          NoErrPost (LeakPost := parShowcaseTermPost .MemoryLeak)
          { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 1], state := .Enabled, unwind_payloads := [] }
          env (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 1) psWArg argPtr p (.own 1)
          0 ⟨0⟩ psU32Ty rfl rfl rfl rfl (by unfold Ty.Wf psRawPtrTy Ty.checkWf PtrType.checkWf; rfl) hal_p
          (by decide) (by decide) rfl rfl (by decide) (by decide) (by simpa [Size.bytes] using hinb_p0))
          $$ [Hpib0'' Hap3_]
        · isplitl [Hpib0'']; · iexact Hpib0''
          rw [show psPlace argPtr = { ptr := argPtr.widen none, aligned := true } by simp [psPlace]]
          iexact Hap3_
        ihave HfldF := iwp_itree_frame_r _ NoErrPost _ _ _ $$ Hp0_3_ Hfld
        iapply iwp_itree_mono $$ HfldF
        intro ((fp, fty), th2); iintro ⟨⟨%hfp, _, Hap3'⟩, Hp0_3'⟩
        injection hfp with hfpt hth2; injection hfpt with hfp_eq hfty_eq; subst hfp_eq hfty_eq hth2
        iexists (.own (Qp.half 1)), (.Int 0)
        isplitr; · ipureintro; exact ⟨by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl, by unfold psU32Ty Ty.hasNoSafePtrs; rfl⟩
        isplitl [Hp0_3']
        · rw [show ({ addr := p.addr + Size.bytes ⟨0⟩, provenance := p.provenance } : psPtr) = p by
            cases p; simp [Size.bytes]] at *
          iexact Hp0_3'
        iintro Hp0_4
        isplitr; · ipureintro; rfl
        isplitl [Hp0_4]
        · rw [show ({ addr := p.addr + Size.bytes ⟨0⟩, provenance := p.provenance } : psPtr) = p by
            cases p; simp [Size.bytes]]
          iexact Hp0_4
        iexact Hap3'
      · isplitl [Hpib0']; · iexact Hpib0'
        isplitl [Hap3]; · iexact Hap3
        iexact Hp0_3
    ihave HsrcF := iwp_itree_frame_r _ NoErrPost _ _
      iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hlock3 Hpib4_3 Hlu3 HtokD3 Hri3 Hra3 Hru3 Hai3 Haa3 Hli3 Hla3 Hfin3] Hsrc
    · isplitl [Hlock3]; · iexact Hlock3
      isplitl [Hpib4_3]; · iexact Hpib4_3
      isplitl [Hlu3]; · iexact Hlu3
      isplitl [HtokD3]; · iexact HtokD3
      isplitl [Hri3]; · iexact Hri3
      isplitl [Hra3]; · iexact Hra3
      isplitl [Hru3]; · iexact Hru3
      isplitl [Hai3]; · iexact Hai3
      isplitl [Haa3]; · iexact Haa3
      isplitl [Hli3]; · iexact Hli3
      isplitl [Hla3]; · iexact Hla3
      iexact Hfin3
    iapply iwp_itree_mono $$ HsrcF
    intro ((v, ty_s), th2); iintro ⟨⟨%hv, _, Hap4⟩, Hlock4, Hpib4_4, Hlu4, HtokD4, Hri4, Hra4, Hru4, Hai4, Haa4, Hli4, Hla4, Hfin4⟩
    injection hv with hvt hth2; injection hvt with hv_eq htys_eq; subst hv_eq htys_eq hth2
    isplitr; · ipureintro; refine ⟨rfl, by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl, by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl⟩
    isplitl [Hlu4]; · iexact Hlu4
    isplitr; · iapply (ps_valValid_u32 env 0 (by decide)); itrivial
    iintro Hlp4
    iexists []; iexists (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 1)
    isplitr; · ipureintro; rfl
    iapply ps_step_fupd_intro
    iapply ps_par_step_fold_lang
    dsimp only [List.nil_append, psWorkerFrame]
    rw [show (1 : Int) + 1 = 2 from rfl]
    have hblk0' : (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 2).func.blocks.get (psBb 0) = some
        { statements := [.StorageLive psWLid, .Assign (.Local psWLid) (.Load (.Field (psDerefPair psWArg) 0))],
          terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psWLid)] (.Local psWRet) (some (psBb 1)),
          kind := .Regular } := rfl
    iapply (iwp_stepLang_terminator_singleton _ parShowcaseTermPost
      (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 2) .Enabled [] env
      { statements := [.StorageLive psWLid, .Assign (.Local psWLid) (.Load (.Field (psDerefPair psWArg) 0))],
        terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psWLid)] (.Local psWRet) (some (psBb 1)),
        kind := .Regular } hblk0' rfl _
      (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
        ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        token (GF := MiniRustParGF) γDone ∗
        alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
        alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
        alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
        alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
        place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
        alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
        finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit))) ?_)
    · iintro ⟨Hlock5, Hpib4_5, Hru5, Hlp5, HtokD5, Hri5, Hra5, Hai5, Haa5, Hap5, Hli5, Hla5, Hfin5⟩
      iapply (iwp_evalTerminator_intrinsic (by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl) (psParH env 1) parShowcaseTermPost
        (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 2], state := .Enabled, unwind_payloads := [] }
        env (.Lock .Acquire) [.Load (.Local psWLid)] (.Local psWRet) (psBb 1) _
        (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
          ptr_inbounds_alive X86_64 p 4 .discard ∗
          place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
          place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
          token (GF := MiniRustParGF) γDone ∗
          alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
          alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
          alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
          alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
          place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
          alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
          alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
          finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit))) ?_)
      {
      iintro ⟨Hlock6, Hpib4_6, Hru6, Hlp6, HtokD6, Hri6, Hra6, Hai6, Haa6, Hap6, Hli6, Hla6, Hfin6⟩
      ihave HlocR := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 1) NoErrPost
        (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 2], state := .Enabled, unwind_payloads := [] }
        env psWRet (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 2) unitTy retPtr rfl rfl rfl)
        iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
        [Hlock6 Hpib4_6 Hru6 Hlp6 HtokD6 Hri6 Hra6 Hai6 Haa6 Hap6 Hli6 Hla6 Hfin6]
      · isplitl [Hlock6]; · iexact Hlock6
        isplitl [Hpib4_6]; · iexact Hpib4_6
        isplitl [Hru6]; · iexact Hru6
        isplitl [Hlp6]; · iexact Hlp6
        isplitl [HtokD6]; · iexact HtokD6
        isplitl [Hri6]; · iexact Hri6
        isplitl [Hra6]; · iexact Hra6
        isplitl [Hai6]; · iexact Hai6
        isplitl [Haa6]; · iexact Haa6
        isplitl [Hap6]; · iexact Hap6
        isplitl [Hli6]; · iexact Hli6
        isplitl [Hla6]; · iexact Hla6
        iexact Hfin6
      iapply iwp_itree_mono $$ HlocR
      intro ((rp, rty), th1); iintro ⟨%hrp, Hlock7, Hpib4_7, Hru7, Hlp7, HtokD7, Hri7, Hra7, Hai7, Haa7, Hap7, Hli7, Hla7, Hfin7⟩
      injection hrp with hrpt hth1; injection hrpt with hrp_eq hrty_eq; subst hrp_eq hrty_eq hth1
      have hmap1 : SpecList.mapStateM ([.Load (.Local psWLid)] : SpecList ValueExpr)
          ({ stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 2], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64))
          (fun arg (th : Thread (BasicMem X86_64)) => th.evalValueLang env arg) =
          (({ stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 2], state := .Enabled, unwind_payloads := [] } :
              Thread (BasicMem X86_64)).evalValueLang env (.Load (.Local psWLid)) >>= fun (a, th') => pure ([a], th')) := rfl
      dsimp only
      rw [hmap1]
      iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (psParH env 1) (parShowcaseTermPost .MemoryLeak)) NoErrPost)
      ihave HldL := (iwp_evalValue_load_local_noSafePtrs (psParH env 1) NoErrPost
        (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 2], state := .Enabled, unwind_payloads := [] }
        env (psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 2) psWLid psU32Ty lidPtr (.own 1) (.Int 0)
        rfl rfl rfl (by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl) (by unfold psU32Ty Ty.hasNoSafePtrs; rfl) :
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ⊢ _) $$ Hlp7
      ihave HldLF := iwp_itree_frame_r _ NoErrPost _ _
        iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
        [Hlock7 Hpib4_7 Hru7 HtokD7 Hri7 Hra7 Hai7 Haa7 Hap7 Hli7 Hla7 Hfin7] HldL
      · isplitl [Hlock7]; · iexact Hlock7
        isplitl [Hpib4_7]; · iexact Hpib4_7
        isplitl [Hru7]; · iexact Hru7
        isplitl [HtokD7]; · iexact HtokD7
        isplitl [Hri7]; · iexact Hri7
        isplitl [Hra7]; · iexact Hra7
        isplitl [Hai7]; · iexact Hai7
        isplitl [Haa7]; · iexact Haa7
        isplitl [Hap7]; · iexact Hap7
        isplitl [Hli7]; · iexact Hli7
        isplitl [Hla7]; · iexact Hla7
        iexact Hfin7
      iapply iwp_itree_mono $$ HldLF
      intro ((lv, lty), th2); iintro ⟨⟨%hlv, Hlp8⟩, #Hlock8, Hpib4_8, Hru8, HtokD8, Hri8, Hra8, Hai8, Haa8, Hap8, Hli8, Hla8, Hfin8⟩
      injection hlv with hlvt hth2; injection hlvt with hlv_eq hlty_eq; subst hlv_eq hlty_eq hth2
      dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.pure, Pure.pure, ExceptT.pure, ITree.bind, Prod.fst, Prod.snd]
      iapply ps_iwp_except_ret_ok
      iapply (iwp_evalIntrinsic_lockAcquire (psParH env 1) NoErrPost
        (LeakPost := parShowcaseTermPost .MemoryLeak) _ env 0 psU32Ty _)
      dsimp only [psParH]
      iapply (ps_par_lockAcquire_next env parShowcaseTermPost psLockN (1 : Int) 0
        { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 2], state := .Enabled, unwind_payloads := [] }
        { stack := [psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 1) 0], state := .Enabled, unwind_payloads := [] }
        (psBb 1) { ptr := retPtr.widen none, aligned := true }
        (psLockInv env p γInit γDone)
        (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
          ptr_inbounds_alive X86_64 p 4 .discard ∗
          token (GF := MiniRustParGF) γDone ∗
          alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
          alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
          alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
          alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
          place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
          alloc_info (T := X86_64) lidId .Stack lidPtr.addr psSz4 psAl4 ∗
          alloc_alive (T := X86_64) lidId .Stack psSz4 (.own 1) ∗
          place_pts X86_64 env (psPlace lidPtr) (.own 1) (.Int 0) psU32Ty ∗
          finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit)))
        rfl (Int.le_refl 0) rfl rfl
        (by
          iintro ⟨Hown9, HR9, Hrp9, Hlock9, Hpib4_9, HtokD9, Hri9, Hra9, Hai9, Haa9, Hap9, Hli9, Hla9, Hlp9, Hfin9⟩
          iapply (ps_worker_bb1 env γ γInit γDone retPtr argPtr lidPtr retId argId lidId p
            hret_prov harg_prov hlid_prov hal_p hal_lid hinb_p4)
          isplitl [Hown9]; · rw [show (0 : Int).toNat = 0 from rfl]; iexact Hown9
          isplitl [HR9]; · iexact HR9
          isplitl [Hlock9]; · iexact Hlock9
          isplitl [Hpib4_9]; · iexact Hpib4_9
          isplitl [HtokD9]; · iexact HtokD9
          isplitl [Hri9]; · iexact Hri9
          isplitl [Hra9]; · iexact Hra9
          isplitl [Hrp9]; · iexact Hrp9
          isplitl [Hai9]; · iexact Hai9
          isplitl [Haa9]; · iexact Haa9
          isplitl [Hap9]; · iexact Hap9
          isplitl [Hli9]; · iexact Hli9
          isplitl [Hla9]; · iexact Hla9
          isplitl [Hlp9]; · iexact Hlp9
          iexact Hfin9))
      isplitr; · rw [show (0 : Int).toNat = 0 from rfl]; iexact Hlock8
      isplitl [Hru8]; · iexact Hru8
      isplitr; · iexact Hlock8
      isplitl [Hpib4_8]; · iexact Hpib4_8
      isplitl [HtokD8]; · iexact HtokD8
      isplitl [Hri8]; · iexact Hri8
      isplitl [Hra8]; · iexact Hra8
      isplitl [Hai8]; · iexact Hai8
      isplitl [Haa8]; · iexact Haa8
      isplitl [Hap8]; · iexact Hap8
      isplitl [Hli8]; · iexact Hli8
      isplitl [Hla8]; · iexact Hla8
      isplitl [Hlp8]
      · rw [show psPlace lidPtr = { ptr := lidPtr.widen none, aligned := true } by simp [psPlace]]
        iexact Hlp8
      iexact Hfin8
      }
      · isplitl [Hlock5]; · iexact Hlock5
        isplitl [Hpib4_5]; · iexact Hpib4_5
        isplitl [Hru5]; · iexact Hru5
        isplitl [Hlp5]; · iexact Hlp5
        isplitl [HtokD5]; · iexact HtokD5
        isplitl [Hri5]; · iexact Hri5
        isplitl [Hra5]; · iexact Hra5
        isplitl [Hai5]; · iexact Hai5
        isplitl [Haa5]; · iexact Haa5
        isplitl [Hap5]; · iexact Hap5
        isplitl [Hli5]; · iexact Hli5
        isplitl [Hla5]; · iexact Hla5
        iexact Hfin5
    · isplitl [Hlock4]; · iexact Hlock4
      isplitl [Hpib4_4]; · iexact Hpib4_4
      isplitl [Hru4]; · iexact Hru4
      isplitl [Hlp4]; · iexact Hlp4
      isplitl [HtokD4]; · iexact HtokD4
      isplitl [Hri4]; · iexact Hri4
      isplitl [Hra4]; · iexact Hra4
      isplitl [Hai4]; · iexact Hai4
      isplitl [Haa4]; · iexact Haa4
      isplitl [Hap4]; · iexact Hap4
      isplitl [Hli4]; · iexact Hli4
      isplitl [Hla4]; · iexact Hla4
      iexact Hfin4
    }
    · isplitl [Hlock']; · iexact Hlock'
      isplitl [Hpib4']; · iexact Hpib4'
      isplitl [Hlu']; · iexact Hlu'
      isplitl [Hap']; · iexact Hap'
      isplitl [Hp0']; · iexact Hp0'
      isplitl [HtokD']; · iexact HtokD'
      isplitl [Hri']; · iexact Hri'
      isplitl [Hra']; · iexact Hra'
      isplitl [Hru']; · iexact Hru'
      isplitl [Hai']; · iexact Hai'
      isplitl [Haa']; · iexact Haa'
      isplitl [Hli']; · iexact Hli'
      isplitl [Hla']; · iexact Hla'
      iexact Hfin'
  · isplitr; · iexact Hlock
    isplitr; · iexact Hpib4
    isplitl [Hlu]; · iexact Hlu
    isplitl [Hap]; · iexact Hap
    isplitl [Hp0]; · iexact Hp0
    isplitl [HtokD]; · iexact HtokD
    isplitl [Hri]; · iexact Hri
    isplitl [Hra]; · iexact Hra
    isplitl [Hru]; · iexact Hru
    isplitl [Hai]; · iexact Hai
    isplitl [Haa]; · iexact Haa
    isplitl [Hli]; · iexact Hli
    isplitl [Hla]; · iexact Hla
    iexact Hfin

private theorem ps_worker_steps
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (γ : GName × GName) (γInit γDone : GName)
    (retPtr argPtr : psPtr) (retId argId : AllocId) (p : psPtr)
    (hret_prov : retPtr.provenance = some (retId, ()))
    (harg_prov : argPtr.provenance = some (argId, ()))
    (hal_p : psAl4.isAligned p.addr = true)
    (hinb_p0 : SpecInt.inBounds p.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hinb_p4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true) :
    let initFrame : StackFrame (BasicMem X86_64) :=
      { func := psWorkerFn, locals := (SpecMap.empty.insertOnly psWRet retPtr).insertOnly psWArg argPtr,
        stack_pop_action := .BottomOfStack, next_block := psBb 0, next_stmt := 0, extra := () }
    is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env (psPlace p) (.own (Qp.half 1)) (.Int 0) psU32Ty ∗
      token (GF := MiniRustParGF) γDone ∗
      alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
      place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
      alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
      alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
      place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (1 : Int) { stack := [initFrame], state := .Enabled, unwind_payloads := [] } := by
  intro initFrame
  iintro ⟨#Hlock, #Hpib4, Hp0, HtokD, Hri, Hra, Hru, Hai, Haa, Hap, Hfin⟩
  iapply ps_par_step_fold_lang
  have hblk0 : psWorkerFn.blocks.get (psBb 0) = some
      { statements := [.StorageLive psWLid, .Assign (.Local psWLid) (.Load (.Field (psDerefPair psWArg) 0))],
        terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psWLid)] (.Local psWRet) (some (psBb 1)),
        kind := .Regular } := rfl
  iapply (iwp_stepLang_stmt_singleton _ parShowcaseTermPost initFrame .Enabled [] env
    { statements := [.StorageLive psWLid, .Assign (.Local psWLid) (.Load (.Field (psDerefPair psWArg) 0))],
      terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psWLid)] (.Local psWRet) (some (psBb 1)),
      kind := .Regular }
    (.StorageLive psWLid) hblk0 rfl rfl _
    (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env (psPlace p) (.own (Qp.half 1)) (.Int 0) psU32Ty ∗
      token (GF := MiniRustParGF) γDone ∗
      alloc_info (T := X86_64) retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
      alloc_alive (T := X86_64) retId .Stack Size.ZERO (.own 1) ∗
      place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
      alloc_info (T := X86_64) argId .Stack argPtr.addr psSz8 psAl8 ∗
      alloc_alive (T := X86_64) argId .Stack psSz8 (.own 1) ∗
      place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      finish_oblig psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit))) ?_)
  · iintro ⟨Hlock', Hpib4', Hp0', HtokD', Hri', Hra', Hru', Hai', Haa', Hap', Hfin'⟩
    ihave Hsl := ps_iwp_frame_emp (iwp_evalStatement_storageLive (psParH env 1) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [initFrame], state := .Enabled, unwind_payloads := [] } env [] initFrame
      psWLid psU32Ty psSz4 psAl4 ((SpecMap.empty.insertOnly psWRet retPtr).insertOnly psWArg argPtr)
      rfl rfl rfl rfl (by decide))
      iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hlock' Hpib4' Hp0' HtokD' Hri' Hra' Hru' Hai' Haa' Hap' Hfin']
    · isplitl [Hlock']; · iexact Hlock'
      isplitl [Hpib4']; · iexact Hpib4'
      isplitl [Hp0']; · iexact Hp0'
      isplitl [HtokD']; · iexact HtokD'
      isplitl [Hri']; · iexact Hri'
      isplitl [Hra']; · iexact Hra'
      isplitl [Hru']; · iexact Hru'
      isplitl [Hai']; · iexact Hai'
      isplitl [Haa']; · iexact Haa'
      isplitl [Hap']; · iexact Hap'
      iexact Hfin'
    iapply iwp_itree_mono $$ Hsl
    intro th1; iintro ⟨⟨%lidId, %lidAddr, ⟨%_, %hal_lid, %_, %hth1⟩, #Hli, Hla, Hls⟩,
      Hlock'', Hpib4'', Hp0'', HtokD'', Hri'', Hra'', Hru'', Hai'', Haa'', Hap'', Hfin''⟩
    subst hth1
    let lidPtr : psPtr := { addr := lidAddr, provenance := some (lidId, ()) }
    iexists []; iexists { initFrame with locals := psWorkerLocals2 retPtr argPtr lidPtr }
    isplitr; · ipureintro; rfl
    iapply ps_step_fupd_intro
    dsimp only [List.nil_append]
    rw [show ({ func := initFrame.func, locals := psWorkerLocals2 retPtr argPtr lidPtr, stack_pop_action := initFrame.stack_pop_action, next_block := initFrame.next_block, next_stmt := initFrame.next_stmt + 1, extra := initFrame.extra } : StackFrame (BasicMem X86_64)) = psWorkerFrame (psWorkerLocals2 retPtr argPtr lidPtr) (psBb 0) 1 from by rfl]
    iapply (ps_worker_bb0_stmt1 env γ γInit γDone retPtr argPtr lidPtr retId argId lidId p
      hret_prov harg_prov rfl hal_p hal_lid hinb_p0 hinb_p4)
    isplitl [Hlock'']; · iexact Hlock''
    isplitl [Hpib4'']; · iexact Hpib4''
    isplitl [Hp0'']; · iexact Hp0''
    isplitl [HtokD'']; · iexact HtokD''
    isplitl [Hri'']; · iexact Hri''
    isplitl [Hra'']; · iexact Hra''
    isplitl [Hru'']; · iexact Hru''
    isplitl [Hai'']; · iexact Hai''
    isplitl [Haa'']; · iexact Haa''
    isplitl [Hap'']; · iexact Hap''
    isplitr; · iexact Hli
    isplitl [Hla]; · iexact Hla
    isplitl [Hls]
    · unfold place_pts_uninit place_pts_raw
      iexists (List.replicate psSz4.bytesNat .Uninit)
      iexists lidId, .Stack, lidAddr, psSz4, psAl4, ⟨0⟩, psSz4, psAl4
      isplitr; · ipureintro; exact ⟨rfl, rfl, by simp [lidPtr, Size.bytes, ThinPointer.widen], rfl, rfl, hal_lid, List.length_replicate⟩
      isplitr; · iexact Hli
      iexact Hls
    iexact Hfin''
  · isplitr; · iexact Hlock
    isplitr; · iexact Hpib4
    isplitl [Hp0]; · iexact Hp0
    isplitl [HtokD]; · iexact HtokD
    isplitl [Hri]; · iexact Hri
    isplitl [Hra]; · iexact Hra
    isplitl [Hru]; · iexact Hru
    isplitl [Hai]; · iexact Hai
    isplitl [Haa]; · iexact Haa
    isplitl [Hap]; · iexact Hap
    iexact Hfin

private def psMainLocals1 (retPtr : psPtr) : SpecMap LocalName psPtr :=
  SpecMap.empty.insertOnly psMRet retPtr

private def psMainLocals2 (retPtr pPtr : psPtr) : SpecMap LocalName psPtr :=
  (psMainLocals1 retPtr).insertOnly psMPtr pPtr

private def psMainLocals3 (retPtr pPtr lidPtr : psPtr) : SpecMap LocalName psPtr :=
  (psMainLocals2 retPtr pPtr).insertOnly psMLid lidPtr

private def psMainLocals4 (retPtr pPtr lidPtr tidPtr : psPtr) : SpecMap LocalName psPtr :=
  (psMainLocals3 retPtr pPtr lidPtr).insertOnly psMTid tidPtr

private def psMainLocals5 (retPtr pPtr lidPtr tidPtr valPtr : psPtr) : SpecMap LocalName psPtr :=
  (psMainLocals4 retPtr pPtr lidPtr tidPtr).insertOnly psMVal valPtr

private abbrev psMainFrame (locals : SpecMap LocalName psPtr) (bb : BbName) (stmt : Int) :
    StackFrame (BasicMem X86_64) :=
  { func := psMainFn, locals := locals, stack_pop_action := .BottomOfStack,
    next_block := bb, next_stmt := stmt, extra := () }

private theorem ps_main_bb9_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr pPtr lidPtr tidPtr valPtr : psPtr) :
    let locs := psMainLocals5 retPtr pPtr lidPtr tidPtr valPtr
    let th : Thread (BasicMem X86_64) :=
      { stack := [psMainFrame locs (psBb 9) 0], state := .Enabled, unwind_payloads := [] }
    place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
      output_is .Stdout parShowcaseExpectedStdout ∗
      output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int) th := by
  intro locs th
  iintro ⟨Hru, Hout, Herr⟩
  iapply ps_par_step_fold_lang
  have hblk9 : psMainFn.blocks.get (psBb 9) = some
      { statements := [], terminator := .Intrinsic .Exit [] (.Local psMRet) (some (psBb 9)), kind := .Regular } := rfl
  iapply (iwp_stepLang_terminator_singleton (psParH env 0) parShowcaseTermPost
    (LeakPost := parShowcaseTermPost .MemoryLeak)
    (psMainFrame locs (psBb 9) 0) .Enabled [] env
    { statements := [], terminator := .Intrinsic .Exit [] (.Local psMRet) (some (psBb 9)), kind := .Regular }
    hblk9 rfl _
    (iprop(place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
      output_is .Stdout parShowcaseExpectedStdout ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hru1, Hout1, Herr1⟩
    unfold Thread.evalTerminatorLang
    dsimp only
    iapply (iwp_itree_bind (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) parShowcaseTermPost)
    ihave HlocR := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 0) parShowcaseTermPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 9) 0], state := .Enabled, unwind_payloads := [] }
      env psMRet (psMainFrame locs (psBb 9) 0) unitTy retPtr rfl rfl rfl)
      iprop(_ ∗ _ ∗ _) $$ [Hru1 Hout1 Herr1]
    · isplitl [Hru1]; · iexact Hru1
      isplitl [Hout1]; · iexact Hout1
      iexact Herr1
    iapply iwp_itree_mono $$ HlocR
    intro ((rp, rty), th1); iintro ⟨%hrp, Hru2, Hout2, Herr2⟩
    injection hrp with hrpt hth1; injection hrpt with hrp_eq hrty_eq; subst hrp_eq hrty_eq hth1
    have hmap0 : SpecList.mapStateM ([] : SpecList ValueExpr)
        ({ stack := [psMainFrame locs (psBb 9) 0], state := .Enabled, unwind_payloads := [] } :
          Thread (BasicMem X86_64))
        (fun arg (th : Thread (BasicMem X86_64)) => th.evalValueLang env arg) =
        pure ([], { stack := [psMainFrame locs (psBb 9) 0], state := .Enabled, unwind_payloads := [] }) := rfl
    dsimp only
    rw [hmap0, pure_bind]
    dsimp only [Prod.fst, Prod.snd]
    iapply (iwp_itree_bind (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) parShowcaseTermPost)
    iapply (iwp_evalIntrinsic_exit (psParH env 0) parShowcaseTermPost
      (LeakPost := parShowcaseTermPost .MemoryLeak))
    unfold parShowcaseTermPost
    isplit
    · isplitl [Hout2]; · iexact Hout2
      iexact Herr2
    · isplitl [Hout2]; · iexact Hout2
      iexact Herr2
  · isplitl [Hru]; · iexact Hru
    isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem ps_main_bb8_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr pPtr lidPtr tidPtr valPtr : psPtr)
    (hstdout : env.stdout = .Stdout) :
    let locs := psMainLocals5 retPtr pPtr lidPtr tidPtr valPtr
    let th : Thread (BasicMem X86_64) :=
      { stack := [psMainFrame locs (psBb 8) 0], state := .Enabled, unwind_payloads := [] }
    place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
      place_pts X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) (.Int 42) psI32Ty ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int) th := by
  intro locs th
  iintro ⟨Hru, Hval, Hout, Herr⟩
  iapply ps_par_step_fold_lang
  have hblk8 : psMainFn.blocks.get (psBb 8) = some
      { statements := [], terminator := .Intrinsic .PrintStdout [.Load (.Local psMVal)] (.Local psMRet) (some (psBb 9)),
        kind := .Regular } := rfl
  iapply (iwp_stepLang_terminator_singleton (psParH env 0) parShowcaseTermPost
    (LeakPost := parShowcaseTermPost .MemoryLeak)
    (psMainFrame locs (psBb 8) 0) .Enabled [] env
    { statements := [], terminator := .Intrinsic .PrintStdout [.Load (.Local psMVal)] (.Local psMRet) (some (psBb 9)),
      kind := .Regular }
    hblk8 rfl _
    (iprop(place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
      place_pts X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) (.Int 42) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hru1, Hval1, Hout1, Herr1⟩
    iapply (iwp_evalTerminator_intrinsic (by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl)
      (psParH env 0) parShowcaseTermPost (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 8) 0], state := .Enabled, unwind_payloads := [] }
      env .PrintStdout [.Load (.Local psMVal)] (.Local psMRet) (psBb 9) _
      (iprop(place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
        place_pts X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) (.Int 42) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    {
    iintro ⟨Hru2, Hval2, Hout2, Herr2⟩
    ihave HlocR := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 8) 0], state := .Enabled, unwind_payloads := [] }
      env psMRet (psMainFrame locs (psBb 8) 0) unitTy retPtr rfl rfl rfl)
      iprop(_ ∗ _ ∗ _ ∗ _) $$ [Hru2 Hval2 Hout2 Herr2]
    · isplitl [Hru2]; · iexact Hru2
      isplitl [Hval2]; · iexact Hval2
      isplitl [Hout2]; · iexact Hout2
      iexact Herr2
    iapply iwp_itree_mono $$ HlocR
    intro ((rp, rty), th1); iintro ⟨%hrp, Hru3, Hval3, Hout3, Herr3⟩
    injection hrp with hrpt hth1; injection hrpt with hrp_eq hrty_eq; subst hrp_eq hrty_eq hth1
    have hmap1 : SpecList.mapStateM ([.Load (.Local psMVal)] : SpecList ValueExpr)
        ({ stack := [psMainFrame locs (psBb 8) 0], state := .Enabled, unwind_payloads := [] } :
          Thread (BasicMem X86_64))
        (fun arg (th : Thread (BasicMem X86_64)) => th.evalValueLang env arg) =
        (({ stack := [psMainFrame locs (psBb 8) 0], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).evalValueLang env (.Load (.Local psMVal)) >>= fun (a, th') => pure ([a], th')) := rfl
    dsimp only
    rw [hmap1]
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) NoErrPost)
    ihave Hld := (iwp_evalValue_load_local_noSafePtrs (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 8) 0], state := .Enabled, unwind_payloads := [] }
      env (psMainFrame locs (psBb 8) 0) psMVal psI32Ty valPtr (.own 1) (.Int 42)
      rfl rfl rfl (by unfold Ty.Wf psI32Ty Ty.checkWf IntType.checkWf; rfl)
      (by unfold psI32Ty Ty.hasNoSafePtrs; rfl) :
      place_pts X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) (.Int 42) psI32Ty ⊢ _) $$ Hval3
    ihave HldF := iwp_itree_frame_r _ NoErrPost _ _ iprop(_ ∗ _ ∗ _) $$ [Hru3 Hout3 Herr3] Hld
    · isplitl [Hru3]; · iexact Hru3
      isplitl [Hout3]; · iexact Hout3
      iexact Herr3
    iapply iwp_itree_mono $$ HldF
    intro ((v, ty), th2); iintro ⟨⟨%hv, _⟩, Hru4, Hout4, Herr4⟩
    injection hv with hvt hth2; injection hvt with hv_eq hty_eq; subst hv_eq hty_eq hth2
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.pure, Pure.pure, ExceptT.pure, ITree.bind, Prod.fst, Prod.snd]
    iapply ps_iwp_except_ret_ok
    ihave Hpr := iwp_evalIntrinsic_printStdout (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 8) 0], state := .Enabled, unwind_payloads := [] }
      env [(.Int 42, psI32Ty)] (fun p hp => by
        simp only [List.mem_singleton] at hp; subst hp; left; exact ⟨42, rfl⟩) "" $$ [Hout4]
    · rw [hstdout]; iexact Hout4
    ihave HprF := iwp_itree_frame_r _ NoErrPost _ _ iprop(_ ∗ _) $$ [Hru4 Herr4] Hpr
    · isplitl [Hru4]; · iexact Hru4
      iexact Herr4
    iapply iwp_itree_mono $$ HprF
    intro (pv, th3); iintro ⟨⟨%hpr, Hout5⟩, Hru5, Herr5⟩
    injection hpr with hpv hth3; subst hpv hth3
    iexists { stack := [psMainFrame locs (psBb 9) 0], state := .Enabled, unwind_payloads := [] }
    isplitr; · ipureintro; exact ⟨by unfold Ty.Wf unitTy Ty.checkWf; rfl, rfl⟩
    isplitr; · iapply (ps_valValid_unit env); itrivial
    isplitl [Hru5]; · iexact Hru5
    iintro Hrp5
    dsimp only
    iapply ps_step_fupd_intro
    iapply (ps_main_bb9_exit env retPtr pPtr lidPtr tidPtr valPtr)
    isplitl [Hrp5]; · iapply (ps_place_pts_to_uninit env) $$ Hrp5
    isplitl [Hout5]
    · have hout_eq : ("" ++ evalPrintOutput [((.Int 42 : Value (BasicProvenance Unit)), psI32Ty)]) =
          parShowcaseExpectedStdout := rfl
      rw [← hstdout, ← hout_eq]
      iexact Hout5
    iexact Herr5
    }
    · isplitl [Hru1]; · iexact Hru1
      isplitl [Hval1]; · iexact Hval1
      isplitl [Hout1]; · iexact Hout1
      iexact Herr1
  · isplitl [Hru]; · iexact Hru
    isplitl [Hval]; · iexact Hval
    isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem ps_main_bb7_term
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (γInit γDone : GName) (retPtr pPtr lidPtr tidPtr valPtr p : psPtr)
    (hstdout : env.stdout = .Stdout) :
    let locs := psMainLocals5 retPtr pPtr lidPtr tidPtr valPtr
    let th : Thread (BasicMem X86_64) :=
      { stack := [psMainFrame locs (psBb 7) 1], state := .Enabled, unwind_payloads := [] }
    is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
      par_lock_owner 0 (0 : Int) ∗
      token (GF := MiniRustParGF) γDone ∗
      place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 42) psI32Ty ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) (.Int 42) psI32Ty ∗
      output_is .Stdout "" ∗
      output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int) th := by
  intro locs th
  iintro ⟨Hlock, Hown, HtokD, Hf1, Hrp, Hlp, Hval, Hout, Herr⟩
  iapply ps_par_step_fold_lang
  have hblk7 : psMainFn.blocks.get (psBb 7) = some
      { statements := [.Assign (.Local psMVal) (.Load (.Field (psDerefPair psMPtr) 1))],
        terminator := .Intrinsic (.Lock .Release) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 8)),
        kind := .Regular } := rfl
  iapply (iwp_stepLang_terminator_singleton (psParH env 0) parShowcaseTermPost
    (LeakPost := parShowcaseTermPost .MemoryLeak)
    (psMainFrame locs (psBb 7) 1) .Enabled [] env
    { statements := [.Assign (.Local psMVal) (.Load (.Field (psDerefPair psMPtr) 1))],
      terminator := .Intrinsic (.Lock .Release) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 8)),
      kind := .Regular } hblk7 rfl _
    (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
      par_lock_owner 0 (0 : Int) ∗ token (GF := MiniRustParGF) γDone ∗
      place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 42) psI32Ty ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) (.Int 42) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hlock1, Hown1, HtokD1, Hf1_1, Hrp1, Hlp1, Hval1, Hout1, Herr1⟩
    iapply (iwp_evalTerminator_intrinsic (by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl)
      (psParH env 0) parShowcaseTermPost (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 7) 1], state := .Enabled, unwind_payloads := [] }
      env (.Lock .Release) [.Load (.Local psMLid)] (.Local psMRet) (psBb 8) _
      (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
        par_lock_owner 0 (0 : Int) ∗ token (GF := MiniRustParGF) γDone ∗
        place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 42) psI32Ty ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        place_pts X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) (.Int 42) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    {
    iintro ⟨Hlock2, Hown2, HtokD2, Hf1_2, Hrp2, Hlp2, Hval2, Hout2, Herr2⟩
    ihave HlocR := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 7) 1], state := .Enabled, unwind_payloads := [] }
      env psMRet (psMainFrame locs (psBb 7) 1) unitTy retPtr rfl rfl rfl)
      iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hlock2 Hown2 HtokD2 Hf1_2 Hrp2 Hlp2 Hval2 Hout2 Herr2]
    · isplitl [Hlock2]; · iexact Hlock2
      isplitl [Hown2]; · iexact Hown2
      isplitl [HtokD2]; · iexact HtokD2
      isplitl [Hf1_2]; · iexact Hf1_2
      isplitl [Hrp2]; · iexact Hrp2
      isplitl [Hlp2]; · iexact Hlp2
      isplitl [Hval2]; · iexact Hval2
      isplitl [Hout2]; · iexact Hout2
      iexact Herr2
    iapply iwp_itree_mono $$ HlocR
    intro ((rp, rty), th1); iintro ⟨%hrp, Hlock3, Hown3, HtokD3, Hf1_3, Hrp3, Hlp3, Hval3, Hout3, Herr3⟩
    injection hrp with hrpt hth1; injection hrpt with hrp_eq hrty_eq; subst hrp_eq hrty_eq hth1
    have hmap1 : SpecList.mapStateM ([.Load (.Local psMLid)] : SpecList ValueExpr)
        ({ stack := [psMainFrame locs (psBb 7) 1], state := .Enabled, unwind_payloads := [] } :
          Thread (BasicMem X86_64))
        (fun arg (th : Thread (BasicMem X86_64)) => th.evalValueLang env arg) =
        (({ stack := [psMainFrame locs (psBb 7) 1], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).evalValueLang env (.Load (.Local psMLid)) >>= fun (a, th') => pure ([a], th')) := rfl
    dsimp only
    rw [hmap1]
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) NoErrPost)
    ihave Hld := (iwp_evalValue_load_local_noSafePtrs (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 7) 1], state := .Enabled, unwind_payloads := [] }
      env (psMainFrame locs (psBb 7) 1) psMLid psU32Ty lidPtr (.own 1) (.Int 0)
      rfl rfl rfl (by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl)
      (by unfold psU32Ty Ty.hasNoSafePtrs; rfl) :
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ⊢ _) $$ Hlp3
    ihave HldF := iwp_itree_frame_r _ NoErrPost _ _ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hlock3 Hown3 HtokD3 Hf1_3 Hrp3 Hval3 Hout3 Herr3] Hld
    · isplitl [Hlock3]; · iexact Hlock3
      isplitl [Hown3]; · iexact Hown3
      isplitl [HtokD3]; · iexact HtokD3
      isplitl [Hf1_3]; · iexact Hf1_3
      isplitl [Hrp3]; · iexact Hrp3
      isplitl [Hval3]; · iexact Hval3
      isplitl [Hout3]; · iexact Hout3
      iexact Herr3
    iapply iwp_itree_mono $$ HldF
    intro ((lv, lty), th2); iintro ⟨⟨%hlv, _⟩, Hlock4, Hown4, HtokD4, Hf1_4, Hrp4, Hval4, Hout4, Herr4⟩
    injection hlv with hlvt hth2; injection hlvt with hlv_eq hlty_eq; subst hlv_eq hlty_eq hth2
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.pure, Pure.pure, ExceptT.pure, ITree.bind, Prod.fst, Prod.snd]
    iapply ps_iwp_except_ret_ok
    iapply (iwp_evalIntrinsic_lockRelease (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak) _ env 0 psU32Ty _)
    dsimp only [psParH]
    iapply (ps_par_lockRelease_next env parShowcaseTermPost psLockN (0 : Int) 0
      { stack := [psMainFrame locs (psBb 7) 1], state := .Enabled, unwind_payloads := [] }
      { stack := [psMainFrame locs (psBb 8) 0], state := .Enabled, unwind_payloads := [] }
      (psBb 8) { ptr := retPtr.widen none, aligned := true }
      (psLockInv env p γInit γDone)
      (iprop(place_pts X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) (.Int 42) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr ""))
      rfl (Int.le_refl 0) rfl
      (by
        iintro ⟨Hrp5, Hval5, Hout5, Herr5⟩
        iapply (ps_main_bb8_to_exit env retPtr pPtr lidPtr tidPtr valPtr hstdout)
        isplitl [Hrp5]; · iapply (ps_place_pts_to_uninit env) $$ Hrp5
        isplitl [Hval5]; · iexact Hval5
        isplitl [Hout5]; · iexact Hout5
        iexact Herr5))
    isplitl [Hlock4]; · rw [show (0 : Int).toNat = 0 from rfl]; iexact Hlock4
    isplitl [Hown4]; · rw [show (0 : Int).toNat = 0 from rfl]; iexact Hown4
    isplitl [HtokD4 Hf1_4]
    · imodintro; unfold psLockInv; iright
      isplitl [HtokD4]; · iexact HtokD4
      iexact Hf1_4
    isplitl [Hrp4]; · iapply (ps_place_pts_to_uninit env) $$ Hrp4
    isplitl [Hval4]; · iexact Hval4
    isplitl [Hout4]; · iexact Hout4
    iexact Herr4
    }
    · isplitl [Hlock1]; · iexact Hlock1
      isplitl [Hown1]; · iexact Hown1
      isplitl [HtokD1]; · iexact HtokD1
      isplitl [Hf1_1]; · iexact Hf1_1
      isplitl [Hrp1]; · iexact Hrp1
      isplitl [Hlp1]; · iexact Hlp1
      isplitl [Hval1]; · iexact Hval1
      isplitl [Hout1]; · iexact Hout1
      iexact Herr1
  · isplitl [Hlock]; · iexact Hlock
    isplitl [Hown]; · iexact Hown
    isplitl [HtokD]; · iexact HtokD
    isplitl [Hf1]; · iexact Hf1
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hlp]; · iexact Hlp
    isplitl [Hval]; · iexact Hval
    isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem ps_main_bb7_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (γInit γDone : GName)
    (retPtr pPtr lidPtr tidPtr valPtr p : psPtr)
    (hal_p : psAl4.isAligned p.addr = true)
    (hinb_p4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hstdout : env.stdout = .Stdout) :
    let locs := psMainLocals5 retPtr pPtr lidPtr tidPtr valPtr
    let th : Thread (BasicMem X86_64) :=
      { stack := [psMainFrame locs (psBb 7) 0], state := .Enabled, unwind_payloads := [] }
    par_lock_owner 0 (0 : Int) ∗ psLockInv env p γInit γDone ∗ ▷ token (GF := MiniRustParGF) γInit ∗
      is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int) th := by
  intro locs th
  iintro ⟨Hown, Hdisj, HtokI0, Hlock, Hpib4, Hrp, Hp, Hlp, Hvu, Hout, Herr⟩
  have hinv_eq : psLockInv env p γInit γDone ⊢@{IProp MiniRustParGF}
      iprop((token γInit ∗ place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 10) psI32Ty) ∨
        (token γDone ∗ place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 42) psI32Ty)) := by
    unfold psLockInv; exact .rfl
  ihave Hdisj' := hinv_eq $$ Hdisj
  icases Hdisj' with (⟨HtokI1, _⟩ | ⟨HtokD, Hf1⟩)
  · iapply ps_par_step_fold_lang
    iapply fupd_iwp_itree
    have hf : (▷ token (GF := MiniRustParGF) γInit) ⊢@{IProp MiniRustParGF} |={⊤}=> token γInit := by
      iintro >H; imodintro; iexact H
    ihave HtokI0' := hf $$ HtokI0
    imod HtokI0' with HtokI0'
    iexfalso
    ihave %hc := token_exclusive γInit $$ [HtokI0' HtokI1]
    · isplitl [HtokI0'] <;> iassumption
    ipureintro; exact hc
  · iapply ps_par_step_fold_lang
    have hblk7 : psMainFn.blocks.get (psBb 7) = some
        { statements := [.Assign (.Local psMVal) (.Load (.Field (psDerefPair psMPtr) 1))],
          terminator := .Intrinsic (.Lock .Release) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 8)),
          kind := .Regular } := rfl
    iapply (iwp_stepLang_stmt_singleton (psParH env 0) parShowcaseTermPost
      (psMainFrame locs (psBb 7) 0) .Enabled [] env _
      (.Assign (.Local psMVal) (.Load (.Field (psDerefPair psMPtr) 1))) hblk7 rfl rfl _
      (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
        par_lock_owner 0 (0 : Int) ∗ token (GF := MiniRustParGF) γDone ∗
        place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 42) psI32Ty ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    · iintro ⟨Hlock', Hpib4', Hown', HtokD', Hf1', Hrp', Hp', Hlp', Hvu', Hout', Herr'⟩
      iapply (iwp_evalStatement_assign (psParH env 0) NoErrPost (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psMainFrame locs (psBb 7) 0], state := .Enabled, unwind_payloads := [] }
        env (.Local psMVal) (.Load (.Field (psDerefPair psMPtr) 1)) _
        (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
          par_lock_owner 0 (0 : Int) ∗ token (GF := MiniRustParGF) γDone ∗
          place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 42) psI32Ty ∗
          place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
          place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
          place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
          place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
          output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
      {
      iintro ⟨Hlock2, Hpib4_2, Hown2, HtokD2, Hf1_2, Hrp2, Hp2, Hlp2, Hvu2, Hout2, Herr2⟩
      ihave HdstF := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 0) NoErrPost
        (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psMainFrame locs (psBb 7) 0], state := .Enabled, unwind_payloads := [] }
        env psMVal (psMainFrame locs (psBb 7) 0) psI32Ty valPtr rfl rfl rfl)
        iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
        [Hlock2 Hpib4_2 Hown2 HtokD2 Hf1_2 Hrp2 Hp2 Hlp2 Hvu2 Hout2 Herr2]
      · isplitl [Hlock2]; · iexact Hlock2
        isplitl [Hpib4_2]; · iexact Hpib4_2
        isplitl [Hown2]; · iexact Hown2
        isplitl [HtokD2]; · iexact HtokD2
        isplitl [Hf1_2]; · iexact Hf1_2
        isplitl [Hrp2]; · iexact Hrp2
        isplitl [Hp2]; · iexact Hp2
        isplitl [Hlp2]; · iexact Hlp2
        isplitl [Hvu2]; · iexact Hvu2
        isplitl [Hout2]; · iexact Hout2
        iexact Herr2
      iapply iwp_itree_mono $$ HdstF
      intro ((pl, ty_d), th1); iintro ⟨%hpl, Hlock3, Hpib4_3, Hown3, HtokD3, Hf1_3, Hrp3, Hp3, Hlp3, Hvu3, Hout3, Herr3⟩
      injection hpl with hplt hth1; injection hplt with hpl_eq htyd_eq; subst hpl_eq htyd_eq hth1
      ihave Hsrc : iwp_itree (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) NoErrPost
          (({ stack := [psMainFrame locs (psBb 7) 0], state := .Enabled, unwind_payloads := [] } :
              Thread (BasicMem X86_64)).evalValueLang env (.Load (.Field (psDerefPair psMPtr) 1))).run
          (fun res => iprop(⌜res = ((.Int 42, psI32Ty),
              { stack := [psMainFrame locs (psBb 7) 0], state := .Enabled, unwind_payloads := [] })⌝ ∗
            place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 42) psI32Ty ∗
            place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy)) $$
          [Hpib4_3 Hp3 Hf1_3]
      · iapply (iwp_evalValue_load_noSafePtrs (psParH env 0) NoErrPost (LeakPost := parShowcaseTermPost .MemoryLeak)
          { stack := [psMainFrame locs (psBb 7) 0], state := .Enabled, unwind_payloads := [] }
          env (.Field (psDerefPair psMPtr) 1) _
          (iprop(ptr_inbounds_alive X86_64 p 4 .discard ∗
            place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
            place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 42) psI32Ty)) ?_)
        · iintro ⟨Hpib4_4, Hp4, Hf1_4⟩
          ihave Hfld := (ps_evalPlace_deref_field (psParH env 0) NoErrPost
            (LeakPost := parShowcaseTermPost .MemoryLeak)
            { stack := [psMainFrame locs (psBb 7) 0], state := .Enabled, unwind_payloads := [] }
            env (psMainFrame locs (psBb 7) 0) psMPtr pPtr p (.own 1) 1 ⟨4⟩ psI32Ty
            rfl rfl rfl rfl (by unfold Ty.Wf psRawPtrTy Ty.checkWf PtrType.checkWf; rfl) hal_p
            (by decide) (by decide) rfl rfl (by decide) (by decide) hinb_p4) $$ [Hpib4_4 Hp4]
          · isplitl [Hpib4_4]; · rw [show Size.bytes ⟨4⟩ = (4 : Int) from rfl]; iexact Hpib4_4
            rw [show psPlace pPtr = { ptr := pPtr.widen none, aligned := true } by simp [psPlace]]
            iexact Hp4
          ihave HfldF := iwp_itree_frame_r _ NoErrPost _ _ _ $$ Hf1_4 Hfld
          iapply iwp_itree_mono $$ HfldF
          intro ((fp, fty), th2); iintro ⟨⟨%hfp, _, Hp4'⟩, Hf1_4'⟩
          injection hfp with hfpt hth2; injection hfpt with hfp_eq hfty_eq; subst hfp_eq hfty_eq hth2
          iexists (.own 1), (.Int 42)
          isplitr; · ipureintro; exact ⟨by unfold Ty.Wf psI32Ty Ty.checkWf IntType.checkWf; rfl, by unfold psI32Ty Ty.hasNoSafePtrs; rfl⟩
          isplitl [Hf1_4']
          · rw [show ({ addr := p.addr + Size.bytes ⟨4⟩, provenance := p.provenance } : psPtr) = psField1Ptr p by
              simp [psField1Ptr, Size.bytes]] at *
            iexact Hf1_4'
          iintro Hf1_5
          isplitr; · ipureintro; rfl
          isplitl [Hf1_5]
          · rw [show ({ addr := p.addr + Size.bytes ⟨4⟩, provenance := p.provenance } : psPtr) = psField1Ptr p by
              simp [psField1Ptr, Size.bytes]]
            iexact Hf1_5
          iexact Hp4'
        · isplitl [Hpib4_3]; · iexact Hpib4_3
          isplitl [Hp3]; · iexact Hp3
          iexact Hf1_3
      ihave HsrcF := iwp_itree_frame_r _ NoErrPost _ _
        iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
        [Hlock3 Hown3 HtokD3 Hrp3 Hlp3 Hvu3 Hout3 Herr3] Hsrc
      · isplitl [Hlock3]; · iexact Hlock3
        isplitl [Hown3]; · iexact Hown3
        isplitl [HtokD3]; · iexact HtokD3
        isplitl [Hrp3]; · iexact Hrp3
        isplitl [Hlp3]; · iexact Hlp3
        isplitl [Hvu3]; · iexact Hvu3
        isplitl [Hout3]; · iexact Hout3
        iexact Herr3
      iapply iwp_itree_mono $$ HsrcF
      intro ((v, ty_s), th2); iintro ⟨⟨%hv, Hf1_4, _⟩, Hlock4, Hown4, HtokD4, Hrp4, Hlp4, Hvu4, Hout4, Herr4⟩
      injection hv with hvt hth2; injection hvt with hv_eq htys_eq; subst hv_eq htys_eq hth2
      isplitr; · ipureintro; refine ⟨rfl, by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl, by unfold Ty.Wf psI32Ty Ty.checkWf IntType.checkWf; rfl⟩
      isplitl [Hvu4]; · iexact Hvu4
      isplitr; · iapply (ps_valValid_i32 env 42 (by decide)); itrivial
      iintro Hval42
      iexists []; iexists (psMainFrame locs (psBb 7) 0)
      isplitr; · ipureintro; rfl
      iapply ps_step_fupd_intro
      dsimp only [List.nil_append]
      rw [show (0 : Int) + 1 = 1 from rfl]
      iapply (ps_main_bb7_term env γInit γDone retPtr pPtr lidPtr tidPtr valPtr p hstdout)
      isplitl [Hlock4]; · iexact Hlock4
      isplitl [Hown4]; · iexact Hown4
      isplitl [HtokD4]; · iexact HtokD4
      isplitl [Hf1_4]; · iexact Hf1_4
      isplitl [Hrp4]; · iexact Hrp4
      isplitl [Hlp4]; · iexact Hlp4
      isplitl [Hval42]; · iexact Hval42
      isplitl [Hout4]; · iexact Hout4
      iexact Herr4
      }
      · isplitl [Hlock']; · iexact Hlock'
        isplitl [Hpib4']; · iexact Hpib4'
        isplitl [Hown']; · iexact Hown'
        isplitl [HtokD']; · iexact HtokD'
        isplitl [Hf1']; · iexact Hf1'
        isplitl [Hrp']; · iexact Hrp'
        isplitl [Hp']; · iexact Hp'
        isplitl [Hlp']; · iexact Hlp'
        isplitl [Hvu']; · iexact Hvu'
        isplitl [Hout']; · iexact Hout'
        iexact Herr'
    · isplitl [Hlock]; · iexact Hlock
      isplitl [Hpib4]; · iexact Hpib4
      isplitl [Hown]; · iexact Hown
      isplitl [HtokD]; · iexact HtokD
      isplitl [Hf1]; · iexact Hf1
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hp]; · iexact Hp
      isplitl [Hlp]; · iexact Hlp
      isplitl [Hvu]; · iexact Hvu
      isplitl [Hout]; · iexact Hout
      iexact Herr

private theorem ps_main_bb6_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (γInit γDone : GName)
    (retPtr pPtr lidPtr tidPtr valPtr p : psPtr)
    (hal_p : psAl4.isAligned p.addr = true)
    (hinb_p4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hstdout : env.stdout = .Stdout) :
    let locs := psMainLocals5 retPtr pPtr lidPtr tidPtr valPtr
    let th : Thread (BasicMem X86_64) :=
      { stack := [psMainFrame locs (psBb 6) 0], state := .Enabled, unwind_payloads := [] }
    (|={⊤}=> ▷ token (GF := MiniRustParGF) γInit) ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int) th := by
  intro locs th
  iintro ⟨HtokI, Hrp, Hlock, Hpib4, Hp, Hlp, Hvu, Hout, Herr⟩
  iapply ps_par_step_fold_lang
  iapply fupd_iwp_itree
  imod HtokI with HtokI
  imodintro
  have hblk6 : psMainFn.blocks.get (psBb 6) = some
      { statements := [],
        terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 7)),
        kind := .Regular } := rfl
  iapply (iwp_stepLang_terminator_singleton (psParH env 0) parShowcaseTermPost
    (LeakPost := parShowcaseTermPost .MemoryLeak)
    (psMainFrame locs (psBb 6) 0) .Enabled [] env
    { statements := [],
      terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 7)),
      kind := .Regular } hblk6 rfl _
    (iprop(▷ token (GF := MiniRustParGF) γInit ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨HtokI1, Hrp1, Hlock1, Hpib4_1, Hp1, Hlp1, Hvu1, Hout1, Herr1⟩
    iapply (iwp_evalTerminator_intrinsic (by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl)
      (psParH env 0) parShowcaseTermPost (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 6) 0], state := .Enabled, unwind_payloads := [] }
      env (.Lock .Acquire) [.Load (.Local psMLid)] (.Local psMRet) (psBb 7) _
      (iprop(▷ token (GF := MiniRustParGF) γInit ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    {
    iintro ⟨HtokI2, Hrp2, Hlock2, Hpib4_2, Hp2, Hlp2, Hvu2, Hout2, Herr2⟩
    ihave HlocR := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 6) 0], state := .Enabled, unwind_payloads := [] }
      env psMRet (psMainFrame locs (psBb 6) 0) unitTy retPtr rfl rfl rfl)
      iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [HtokI2 Hrp2 Hlock2 Hpib4_2 Hp2 Hlp2 Hvu2 Hout2 Herr2]
    · isplitl [HtokI2]; · iexact HtokI2
      isplitl [Hrp2]; · iexact Hrp2
      isplitl [Hlock2]; · iexact Hlock2
      isplitl [Hpib4_2]; · iexact Hpib4_2
      isplitl [Hp2]; · iexact Hp2
      isplitl [Hlp2]; · iexact Hlp2
      isplitl [Hvu2]; · iexact Hvu2
      isplitl [Hout2]; · iexact Hout2
      iexact Herr2
    iapply iwp_itree_mono $$ HlocR
    intro ((rp, rty), th1); iintro ⟨%hrp, HtokI3, Hrp3, Hlock3, Hpib4_3, Hp3, Hlp3, Hvu3, Hout3, Herr3⟩
    injection hrp with hrpt hth1; injection hrpt with hrp_eq hrty_eq; subst hrp_eq hrty_eq hth1
    have hmap1 : SpecList.mapStateM ([.Load (.Local psMLid)] : SpecList ValueExpr)
        ({ stack := [psMainFrame locs (psBb 6) 0], state := .Enabled, unwind_payloads := [] } :
          Thread (BasicMem X86_64))
        (fun arg (th : Thread (BasicMem X86_64)) => th.evalValueLang env arg) =
        (({ stack := [psMainFrame locs (psBb 6) 0], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).evalValueLang env (.Load (.Local psMLid)) >>= fun (a, th') => pure ([a], th')) := rfl
    dsimp only
    rw [hmap1]
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) NoErrPost)
    ihave Hld := (iwp_evalValue_load_local_noSafePtrs (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 6) 0], state := .Enabled, unwind_payloads := [] }
      env (psMainFrame locs (psBb 6) 0) psMLid psU32Ty lidPtr (.own 1) (.Int 0)
      rfl rfl rfl (by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl)
      (by unfold psU32Ty Ty.hasNoSafePtrs; rfl) :
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ⊢ _) $$ Hlp3
    ihave HldF := iwp_itree_frame_r _ NoErrPost _ _ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [HtokI3 Hrp3 Hlock3 Hpib4_3 Hp3 Hvu3 Hout3 Herr3] Hld
    · isplitl [HtokI3]; · iexact HtokI3
      isplitl [Hrp3]; · iexact Hrp3
      isplitl [Hlock3]; · iexact Hlock3
      isplitl [Hpib4_3]; · iexact Hpib4_3
      isplitl [Hp3]; · iexact Hp3
      isplitl [Hvu3]; · iexact Hvu3
      isplitl [Hout3]; · iexact Hout3
      iexact Herr3
    iapply iwp_itree_mono $$ HldF
    intro ((lv, lty), th2); iintro ⟨⟨%hlv, Hlp4⟩, HtokI4, Hrp4, #Hlock4, Hpib4_4, Hp4, Hvu4, Hout4, Herr4⟩
    injection hlv with hlvt hth2; injection hlvt with hlv_eq hlty_eq; subst hlv_eq hlty_eq hth2
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.pure, Pure.pure, ExceptT.pure, ITree.bind, Prod.fst, Prod.snd]
    iapply ps_iwp_except_ret_ok
    iapply (iwp_evalIntrinsic_lockAcquire (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak) _ env 0 psU32Ty _)
    dsimp only [psParH]
    iapply (ps_par_lockAcquire_next env parShowcaseTermPost psLockN (0 : Int) 0
      { stack := [psMainFrame locs (psBb 6) 0], state := .Enabled, unwind_payloads := [] }
      { stack := [psMainFrame locs (psBb 7) 0], state := .Enabled, unwind_payloads := [] }
      (psBb 7) { ptr := retPtr.widen none, aligned := true }
      (psLockInv env p γInit γDone)
      (iprop(▷ token (GF := MiniRustParGF) γInit ∗
        is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr ""))
      rfl (Int.le_refl 0) rfl rfl
      (by
        iintro ⟨Hown5, HR5, Hrp5, HtokI5, Hlock5, Hpib4_5, Hp5, Hlp5, Hvu5, Hout5, Herr5⟩
        iapply (ps_main_bb7_to_exit env γInit γDone retPtr pPtr lidPtr tidPtr valPtr p hal_p hinb_p4 hstdout)
        isplitl [Hown5]; · rw [show (0 : Int).toNat = 0 from rfl]; iexact Hown5
        isplitl [HR5]; · iexact HR5
        isplitl [HtokI5]; · iexact HtokI5
        isplitl [Hlock5]; · iexact Hlock5
        isplitl [Hpib4_5]; · iexact Hpib4_5
        isplitl [Hrp5]; · iexact Hrp5
        isplitl [Hp5]; · iexact Hp5
        isplitl [Hlp5]; · iexact Hlp5
        isplitl [Hvu5]; · iexact Hvu5
        isplitl [Hout5]; · iexact Hout5
        iexact Herr5))
    isplitr; · rw [show (0 : Int).toNat = 0 from rfl]; iexact Hlock4
    isplitl [Hrp4]; · iapply (ps_place_pts_to_uninit env) $$ Hrp4
    isplitl [HtokI4]; · iexact HtokI4
    isplitr; · iexact Hlock4
    isplitl [Hpib4_4]; · iexact Hpib4_4
    isplitl [Hp4]; · iexact Hp4
    isplitl [Hlp4]; · iexact Hlp4
    isplitl [Hvu4]; · iexact Hvu4
    isplitl [Hout4]; · iexact Hout4
    iexact Herr4
    }
    · isplitl [HtokI1]; · iexact HtokI1
      isplitl [Hrp1]; · iexact Hrp1
      isplitl [Hlock1]; · iexact Hlock1
      isplitl [Hpib4_1]; · iexact Hpib4_1
      isplitl [Hp1]; · iexact Hp1
      isplitl [Hlp1]; · iexact Hlp1
      isplitl [Hvu1]; · iexact Hvu1
      isplitl [Hout1]; · iexact Hout1
      iexact Herr1
  · isplitl [HtokI]; · iexact HtokI
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hlock]; · iexact Hlock
    isplitl [Hpib4]; · iexact Hpib4
    isplitl [Hp]; · iexact Hp
    isplitl [Hlp]; · iexact Hlp
    isplitl [Hvu]; · iexact Hvu
    isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem ps_main_bb5_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (γ : GName × GName) (γInit γDone : GName)
    (retPtr pPtr lidPtr tidPtr valPtr p : psPtr)
    (hal_p : psAl4.isAligned p.addr = true)
    (hinb_p4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hstdout : env.stdout = .Stdout) :
    let locs := psMainLocals5 retPtr pPtr lidPtr tidPtr valPtr
    let th : Thread (BasicMem X86_64) :=
      { stack := [psMainFrame locs (psBb 5) 0], state := .Enabled, unwind_payloads := [] }
    join_handle psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) (.Int 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int) th := by
  intro locs th
  iintro ⟨Hjh, Hrp, Hlock, Hpib4, Hp, Hlp, Htp, Hvu, Hout, Herr⟩
  iapply ps_par_step_fold_lang
  have hblk5 : psMainFn.blocks.get (psBb 5) = some
      { statements := [], terminator := .Intrinsic .Join [.Load (.Local psMTid)] (.Local psMRet) (some (psBb 6)),
        kind := .Regular } := rfl
  iapply (iwp_stepLang_terminator_singleton (psParH env 0) parShowcaseTermPost
    (LeakPost := parShowcaseTermPost .MemoryLeak)
    (psMainFrame locs (psBb 5) 0) .Enabled [] env
    { statements := [], terminator := .Intrinsic .Join [.Load (.Local psMTid)] (.Local psMRet) (some (psBb 6)),
      kind := .Regular } hblk5 rfl _
    (iprop(join_handle psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) (.Int 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hjh1, Hrp1, Hlock1, Hpib4_1, Hp1, Hlp1, Htp1, Hvu1, Hout1, Herr1⟩
    iapply (iwp_evalTerminator_intrinsic (by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl)
      (psParH env 0) parShowcaseTermPost (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 5) 0], state := .Enabled, unwind_payloads := [] }
      env .Join [.Load (.Local psMTid)] (.Local psMRet) (psBb 6) _
      (iprop(join_handle psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        place_pts X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) (.Int 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    {
    iintro ⟨Hjh2, Hrp2, Hlock2, Hpib4_2, Hp2, Hlp2, Htp2, Hvu2, Hout2, Herr2⟩
    ihave HlocR := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 5) 0], state := .Enabled, unwind_payloads := [] }
      env psMRet (psMainFrame locs (psBb 5) 0) unitTy retPtr rfl rfl rfl)
      iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hjh2 Hrp2 Hlock2 Hpib4_2 Hp2 Hlp2 Htp2 Hvu2 Hout2 Herr2]
    · isplitl [Hjh2]; · iexact Hjh2
      isplitl [Hrp2]; · iexact Hrp2
      isplitl [Hlock2]; · iexact Hlock2
      isplitl [Hpib4_2]; · iexact Hpib4_2
      isplitl [Hp2]; · iexact Hp2
      isplitl [Hlp2]; · iexact Hlp2
      isplitl [Htp2]; · iexact Htp2
      isplitl [Hvu2]; · iexact Hvu2
      isplitl [Hout2]; · iexact Hout2
      iexact Herr2
    iapply iwp_itree_mono $$ HlocR
    intro ((rp, rty), th1); iintro ⟨%hrp, Hjh3, Hrp3, Hlock3, Hpib4_3, Hp3, Hlp3, Htp3, Hvu3, Hout3, Herr3⟩
    injection hrp with hrpt hth1; injection hrpt with hrp_eq hrty_eq; subst hrp_eq hrty_eq hth1
    have hmap1 : SpecList.mapStateM ([.Load (.Local psMTid)] : SpecList ValueExpr)
        ({ stack := [psMainFrame locs (psBb 5) 0], state := .Enabled, unwind_payloads := [] } :
          Thread (BasicMem X86_64))
        (fun arg (th : Thread (BasicMem X86_64)) => th.evalValueLang env arg) =
        (({ stack := [psMainFrame locs (psBb 5) 0], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).evalValueLang env (.Load (.Local psMTid)) >>= fun (a, th') => pure ([a], th')) := rfl
    dsimp only
    rw [hmap1]
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) NoErrPost)
    ihave Hld := (iwp_evalValue_load_local_noSafePtrs (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 5) 0], state := .Enabled, unwind_payloads := [] }
      env (psMainFrame locs (psBb 5) 0) psMTid psU32Ty tidPtr (.own 1) (.Int 1)
      rfl rfl rfl (by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl)
      (by unfold psU32Ty Ty.hasNoSafePtrs; rfl) :
      place_pts X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) (.Int 1) psU32Ty ⊢ _) $$ Htp3
    ihave HldF := iwp_itree_frame_r _ NoErrPost _ _ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hjh3 Hrp3 Hlock3 Hpib4_3 Hp3 Hlp3 Hvu3 Hout3 Herr3] Hld
    · isplitl [Hjh3]; · iexact Hjh3
      isplitl [Hrp3]; · iexact Hrp3
      isplitl [Hlock3]; · iexact Hlock3
      isplitl [Hpib4_3]; · iexact Hpib4_3
      isplitl [Hp3]; · iexact Hp3
      isplitl [Hlp3]; · iexact Hlp3
      isplitl [Hvu3]; · iexact Hvu3
      isplitl [Hout3]; · iexact Hout3
      iexact Herr3
    iapply iwp_itree_mono $$ HldF
    intro ((tv, tty), th2); iintro ⟨⟨%htv, _⟩, Hjh4, Hrp4, Hlock4, Hpib4_4, Hp4, Hlp4, Hvu4, Hout4, Herr4⟩
    injection htv with htvt hth2; injection htvt with htv_eq htty_eq; subst htv_eq htty_eq hth2
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.pure, Pure.pure, ExceptT.pure, ITree.bind, Prod.fst, Prod.snd]
    iapply ps_iwp_except_ret_ok
    iapply (iwp_evalIntrinsic_join (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak) _ env 1 psU32Ty _)
    dsimp only [psParH]
    iapply (ps_par_join_next env parShowcaseTermPost psJoinN γ (0 : Int) 1
      { stack := [psMainFrame locs (psBb 5) 0], state := .Enabled, unwind_payloads := [] }
      { stack := [psMainFrame locs (psBb 6) 0], state := .Enabled, unwind_payloads := [] }
      (psBb 6) { ptr := retPtr.widen none, aligned := true } (token (GF := MiniRustParGF) γInit)
      (iprop(is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr ""))
      rfl rfl rfl
      (by
        iintro ⟨HtokI5, Hrp5, Hlock5, Hpib4_5, Hp5, Hlp5, Hvu5, Hout5, Herr5⟩
        iapply (ps_main_bb6_to_exit env γInit γDone retPtr pPtr lidPtr tidPtr valPtr p hal_p hinb_p4 hstdout)
        isplitl [HtokI5]; · iexact HtokI5
        isplitl [Hrp5]; · iexact Hrp5
        isplitl [Hlock5]; · iexact Hlock5
        isplitl [Hpib4_5]; · iexact Hpib4_5
        isplitl [Hp5]; · iexact Hp5
        isplitl [Hlp5]; · iexact Hlp5
        isplitl [Hvu5]; · iexact Hvu5
        isplitl [Hout5]; · iexact Hout5
        iexact Herr5))
    isplitl [Hjh4]; · iexact Hjh4
    isplitl [Hrp4]; · iapply (ps_place_pts_to_uninit env) $$ Hrp4
    isplitl [Hlock4]; · iexact Hlock4
    isplitl [Hpib4_4]; · iexact Hpib4_4
    isplitl [Hp4]; · iexact Hp4
    isplitl [Hlp4]; · iexact Hlp4
    isplitl [Hvu4]; · iexact Hvu4
    isplitl [Hout4]; · iexact Hout4
    iexact Herr4
    }
    · isplitl [Hjh1]; · iexact Hjh1
      isplitl [Hrp1]; · iexact Hrp1
      isplitl [Hlock1]; · iexact Hlock1
      isplitl [Hpib4_1]; · iexact Hpib4_1
      isplitl [Hp1]; · iexact Hp1
      isplitl [Hlp1]; · iexact Hlp1
      isplitl [Htp1]; · iexact Htp1
      isplitl [Hvu1]; · iexact Hvu1
      isplitl [Hout1]; · iexact Hout1
      iexact Herr1
  · isplitl [Hjh]; · iexact Hjh
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hlock]; · iexact Hlock
    isplitl [Hpib4]; · iexact Hpib4
    isplitl [Hp]; · iexact Hp
    isplitl [Hlp]; · iexact Hlp
    isplitl [Htp]; · iexact Htp
    isplitl [Hvu]; · iexact Hvu
    isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem ps_main_bb4_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (γ : GName × GName) (γInit γDone : GName)
    (retPtr pPtr lidPtr tidPtr valPtr p : psPtr)
    (hal_p : psAl4.isAligned p.addr = true)
    (hinb_p4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hstdout : env.stdout = .Stdout) :
    let locs := psMainLocals5 retPtr pPtr lidPtr tidPtr valPtr
    let th : Thread (BasicMem X86_64) :=
      { stack := [psMainFrame locs (psBb 4) 0], state := .Enabled, unwind_payloads := [] }
    par_lock_owner 0 (0 : Int) ∗ psLockInv env p γInit γDone ∗
      join_handle psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) (.Int 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int) th := by
  intro locs th
  iintro ⟨Hown, HR, Hjh, Hrp, Hlock, Hpib4, Hp, Hlp, Htp, Hvu, Hout, Herr⟩
  iapply ps_par_step_fold_lang
  have hblk4 : psMainFn.blocks.get (psBb 4) = some
      { statements := [], terminator := .Intrinsic (.Lock .Release) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 5)),
        kind := .Regular } := rfl
  iapply (iwp_stepLang_terminator_singleton (psParH env 0) parShowcaseTermPost
    (LeakPost := parShowcaseTermPost .MemoryLeak)
    (psMainFrame locs (psBb 4) 0) .Enabled [] env
    { statements := [], terminator := .Intrinsic (.Lock .Release) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 5)),
      kind := .Regular } hblk4 rfl _
    (iprop(par_lock_owner 0 (0 : Int) ∗ psLockInv env p γInit γDone ∗
      join_handle psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) (.Int 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hown1, HR1, Hjh1, Hrp1, Hlock1, Hpib4_1, Hp1, Hlp1, Htp1, Hvu1, Hout1, Herr1⟩
    iapply (iwp_evalTerminator_intrinsic (by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl)
      (psParH env 0) parShowcaseTermPost (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 4) 0], state := .Enabled, unwind_payloads := [] }
      env (.Lock .Release) [.Load (.Local psMLid)] (.Local psMRet) (psBb 5) _
      (iprop(par_lock_owner 0 (0 : Int) ∗ psLockInv env p γInit γDone ∗
        join_handle psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        place_pts X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) (.Int 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    {
    iintro ⟨Hown2, HR2, Hjh2, Hrp2, Hlock2, Hpib4_2, Hp2, Hlp2, Htp2, Hvu2, Hout2, Herr2⟩
    ihave HlocR := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 4) 0], state := .Enabled, unwind_payloads := [] }
      env psMRet (psMainFrame locs (psBb 4) 0) unitTy retPtr rfl rfl rfl)
      iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hown2 HR2 Hjh2 Hrp2 Hlock2 Hpib4_2 Hp2 Hlp2 Htp2 Hvu2 Hout2 Herr2]
    · isplitl [Hown2]; · iexact Hown2
      isplitl [HR2]; · iexact HR2
      isplitl [Hjh2]; · iexact Hjh2
      isplitl [Hrp2]; · iexact Hrp2
      isplitl [Hlock2]; · iexact Hlock2
      isplitl [Hpib4_2]; · iexact Hpib4_2
      isplitl [Hp2]; · iexact Hp2
      isplitl [Hlp2]; · iexact Hlp2
      isplitl [Htp2]; · iexact Htp2
      isplitl [Hvu2]; · iexact Hvu2
      isplitl [Hout2]; · iexact Hout2
      iexact Herr2
    iapply iwp_itree_mono $$ HlocR
    intro ((rp, rty), th1); iintro ⟨%hrp, Hown3, HR3, Hjh3, Hrp3, Hlock3, Hpib4_3, Hp3, Hlp3, Htp3, Hvu3, Hout3, Herr3⟩
    injection hrp with hrpt hth1; injection hrpt with hrp_eq hrty_eq; subst hrp_eq hrty_eq hth1
    have hmap1 : SpecList.mapStateM ([.Load (.Local psMLid)] : SpecList ValueExpr)
        ({ stack := [psMainFrame locs (psBb 4) 0], state := .Enabled, unwind_payloads := [] } :
          Thread (BasicMem X86_64))
        (fun arg (th : Thread (BasicMem X86_64)) => th.evalValueLang env arg) =
        (({ stack := [psMainFrame locs (psBb 4) 0], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).evalValueLang env (.Load (.Local psMLid)) >>= fun (a, th') => pure ([a], th')) := rfl
    dsimp only
    rw [hmap1]
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) NoErrPost)
    ihave Hld := (iwp_evalValue_load_local_noSafePtrs (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 4) 0], state := .Enabled, unwind_payloads := [] }
      env (psMainFrame locs (psBb 4) 0) psMLid psU32Ty lidPtr (.own 1) (.Int 0)
      rfl rfl rfl (by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl)
      (by unfold psU32Ty Ty.hasNoSafePtrs; rfl) :
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ⊢ _) $$ Hlp3
    ihave HldF := iwp_itree_frame_r _ NoErrPost _ _ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hown3 HR3 Hjh3 Hrp3 Hlock3 Hpib4_3 Hp3 Htp3 Hvu3 Hout3 Herr3] Hld
    · isplitl [Hown3]; · iexact Hown3
      isplitl [HR3]; · iexact HR3
      isplitl [Hjh3]; · iexact Hjh3
      isplitl [Hrp3]; · iexact Hrp3
      isplitl [Hlock3]; · iexact Hlock3
      isplitl [Hpib4_3]; · iexact Hpib4_3
      isplitl [Hp3]; · iexact Hp3
      isplitl [Htp3]; · iexact Htp3
      isplitl [Hvu3]; · iexact Hvu3
      isplitl [Hout3]; · iexact Hout3
      iexact Herr3
    iapply iwp_itree_mono $$ HldF
    intro ((lv, lty), th2); iintro ⟨⟨%hlv, Hlp4⟩, Hown4, HR4, Hjh4, Hrp4, #Hlock4, Hpib4_4, Hp4, Htp4, Hvu4, Hout4, Herr4⟩
    injection hlv with hlvt hth2; injection hlvt with hlv_eq hlty_eq; subst hlv_eq hlty_eq hth2
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.pure, Pure.pure, ExceptT.pure, ITree.bind, Prod.fst, Prod.snd]
    iapply ps_iwp_except_ret_ok
    iapply (iwp_evalIntrinsic_lockRelease (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak) _ env 0 psU32Ty _)
    dsimp only [psParH]
    iapply (ps_par_lockRelease_next env parShowcaseTermPost psLockN (0 : Int) 0
      { stack := [psMainFrame locs (psBb 4) 0], state := .Enabled, unwind_payloads := [] }
      { stack := [psMainFrame locs (psBb 5) 0], state := .Enabled, unwind_payloads := [] }
      (psBb 5) { ptr := retPtr.widen none, aligned := true }
      (psLockInv env p γInit γDone)
      (iprop(join_handle psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
        is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        place_pts X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) (.Int 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr ""))
      rfl (Int.le_refl 0) rfl
      (by
        iintro ⟨Hrp5, Hjh5, Hlock5, Hpib4_5, Hp5, Hlp5, Htp5, Hvu5, Hout5, Herr5⟩
        iapply (ps_main_bb5_to_exit env γ γInit γDone retPtr pPtr lidPtr tidPtr valPtr p hal_p hinb_p4 hstdout)
        isplitl [Hjh5]; · iexact Hjh5
        isplitl [Hrp5]; · iexact Hrp5
        isplitl [Hlock5]; · iexact Hlock5
        isplitl [Hpib4_5]; · iexact Hpib4_5
        isplitl [Hp5]; · iexact Hp5
        isplitl [Hlp5]; · iexact Hlp5
        isplitl [Htp5]; · iexact Htp5
        isplitl [Hvu5]; · iexact Hvu5
        isplitl [Hout5]; · iexact Hout5
        iexact Herr5))
    isplitr; · rw [show (0 : Int).toNat = 0 from rfl]; iexact Hlock4
    isplitl [Hown4]; · rw [show (0 : Int).toNat = 0 from rfl]; iexact Hown4
    isplitl [HR4]; · imodintro; iexact HR4
    isplitl [Hrp4]; · iapply (ps_place_pts_to_uninit env) $$ Hrp4
    isplitl [Hjh4]; · iexact Hjh4
    isplitr; · iexact Hlock4
    isplitl [Hpib4_4]; · iexact Hpib4_4
    isplitl [Hp4]; · iexact Hp4
    isplitl [Hlp4]; · iexact Hlp4
    isplitl [Htp4]; · iexact Htp4
    isplitl [Hvu4]; · iexact Hvu4
    isplitl [Hout4]; · iexact Hout4
    iexact Herr4
    }
    · isplitl [Hown1]; · iexact Hown1
      isplitl [HR1]; · iexact HR1
      isplitl [Hjh1]; · iexact Hjh1
      isplitl [Hrp1]; · iexact Hrp1
      isplitl [Hlock1]; · iexact Hlock1
      isplitl [Hpib4_1]; · iexact Hpib4_1
      isplitl [Hp1]; · iexact Hp1
      isplitl [Hlp1]; · iexact Hlp1
      isplitl [Htp1]; · iexact Htp1
      isplitl [Hvu1]; · iexact Hvu1
      isplitl [Hout1]; · iexact Hout1
      iexact Herr1
  · isplitl [Hown]; · iexact Hown
    isplitl [HR]; · iexact HR
    isplitl [Hjh]; · iexact Hjh
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hlock]; · iexact Hlock
    isplitl [Hpib4]; · iexact Hpib4
    isplitl [Hp]; · iexact Hp
    isplitl [Hlp]; · iexact Hlp
    isplitl [Htp]; · iexact Htp
    isplitl [Hvu]; · iexact Hvu
    isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem ps_main_bb3_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (γ : GName × GName) (γInit γDone : GName)
    (retPtr pPtr lidPtr tidPtr valPtr p : psPtr)
    (hal_p : psAl4.isAligned p.addr = true)
    (hinb_p4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hstdout : env.stdout = .Stdout) :
    let locs := psMainLocals5 retPtr pPtr lidPtr tidPtr valPtr
    let th : Thread (BasicMem X86_64) :=
      { stack := [psMainFrame locs (psBb 3) 0], state := .Enabled, unwind_payloads := [] }
    join_handle psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) (.Int 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int) th := by
  intro locs th
  iintro ⟨Hjh, Hrp, Hlock, Hpib4, Hp, Hlp, Htp, Hvu, Hout, Herr⟩
  iapply ps_par_step_fold_lang
  have hblk3 : psMainFn.blocks.get (psBb 3) = some
      { statements := [], terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 4)),
        kind := .Regular } := rfl
  iapply (iwp_stepLang_terminator_singleton (psParH env 0) parShowcaseTermPost
    (LeakPost := parShowcaseTermPost .MemoryLeak)
    (psMainFrame locs (psBb 3) 0) .Enabled [] env
    { statements := [], terminator := .Intrinsic (.Lock .Acquire) [.Load (.Local psMLid)] (.Local psMRet) (some (psBb 4)),
      kind := .Regular } hblk3 rfl _
    (iprop(join_handle psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) (.Int 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hjh1, Hrp1, Hlock1, Hpib4_1, Hp1, Hlp1, Htp1, Hvu1, Hout1, Herr1⟩
    iapply (iwp_evalTerminator_intrinsic (by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl)
      (psParH env 0) parShowcaseTermPost (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 3) 0], state := .Enabled, unwind_payloads := [] }
      env (.Lock .Acquire) [.Load (.Local psMLid)] (.Local psMRet) (psBb 4) _
      (iprop(join_handle psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        place_pts X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) (.Int 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    {
    iintro ⟨Hjh2, Hrp2, Hlock2, Hpib4_2, Hp2, Hlp2, Htp2, Hvu2, Hout2, Herr2⟩
    ihave HlocR := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 3) 0], state := .Enabled, unwind_payloads := [] }
      env psMRet (psMainFrame locs (psBb 3) 0) unitTy retPtr rfl rfl rfl)
      iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hjh2 Hrp2 Hlock2 Hpib4_2 Hp2 Hlp2 Htp2 Hvu2 Hout2 Herr2]
    · isplitl [Hjh2]; · iexact Hjh2
      isplitl [Hrp2]; · iexact Hrp2
      isplitl [Hlock2]; · iexact Hlock2
      isplitl [Hpib4_2]; · iexact Hpib4_2
      isplitl [Hp2]; · iexact Hp2
      isplitl [Hlp2]; · iexact Hlp2
      isplitl [Htp2]; · iexact Htp2
      isplitl [Hvu2]; · iexact Hvu2
      isplitl [Hout2]; · iexact Hout2
      iexact Herr2
    iapply iwp_itree_mono $$ HlocR
    intro ((rp, rty), th1); iintro ⟨%hrp, Hjh3, Hrp3, Hlock3, Hpib4_3, Hp3, Hlp3, Htp3, Hvu3, Hout3, Herr3⟩
    injection hrp with hrpt hth1; injection hrpt with hrp_eq hrty_eq; subst hrp_eq hrty_eq hth1
    have hmap1 : SpecList.mapStateM ([.Load (.Local psMLid)] : SpecList ValueExpr)
        ({ stack := [psMainFrame locs (psBb 3) 0], state := .Enabled, unwind_payloads := [] } :
          Thread (BasicMem X86_64))
        (fun arg (th : Thread (BasicMem X86_64)) => th.evalValueLang env arg) =
        (({ stack := [psMainFrame locs (psBb 3) 0], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).evalValueLang env (.Load (.Local psMLid)) >>= fun (a, th') => pure ([a], th')) := rfl
    dsimp only
    rw [hmap1]
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) NoErrPost)
    ihave Hld := (iwp_evalValue_load_local_noSafePtrs (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 3) 0], state := .Enabled, unwind_payloads := [] }
      env (psMainFrame locs (psBb 3) 0) psMLid psU32Ty lidPtr (.own 1) (.Int 0)
      rfl rfl rfl (by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl)
      (by unfold psU32Ty Ty.hasNoSafePtrs; rfl) :
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ⊢ _) $$ Hlp3
    ihave HldF := iwp_itree_frame_r _ NoErrPost _ _ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hjh3 Hrp3 Hlock3 Hpib4_3 Hp3 Htp3 Hvu3 Hout3 Herr3] Hld
    · isplitl [Hjh3]; · iexact Hjh3
      isplitl [Hrp3]; · iexact Hrp3
      isplitl [Hlock3]; · iexact Hlock3
      isplitl [Hpib4_3]; · iexact Hpib4_3
      isplitl [Hp3]; · iexact Hp3
      isplitl [Htp3]; · iexact Htp3
      isplitl [Hvu3]; · iexact Hvu3
      isplitl [Hout3]; · iexact Hout3
      iexact Herr3
    iapply iwp_itree_mono $$ HldF
    intro ((lv, lty), th2); iintro ⟨⟨%hlv, Hlp4⟩, Hjh4, Hrp4, #Hlock4, Hpib4_4, Hp4, Htp4, Hvu4, Hout4, Herr4⟩
    injection hlv with hlvt hth2; injection hlvt with hlv_eq hlty_eq; subst hlv_eq hlty_eq hth2
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.pure, Pure.pure, ExceptT.pure, ITree.bind, Prod.fst, Prod.snd]
    iapply ps_iwp_except_ret_ok
    iapply (iwp_evalIntrinsic_lockAcquire (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak) _ env 0 psU32Ty _)
    dsimp only [psParH]
    iapply (ps_par_lockAcquire_next env parShowcaseTermPost psLockN (0 : Int) 0
      { stack := [psMainFrame locs (psBb 3) 0], state := .Enabled, unwind_payloads := [] }
      { stack := [psMainFrame locs (psBb 4) 0], state := .Enabled, unwind_payloads := [] }
      (psBb 4) { ptr := retPtr.widen none, aligned := true }
      (psLockInv env p γInit γDone)
      (iprop(join_handle psJoinN γ (1 : Int) (token (GF := MiniRustParGF) γInit) ∗
        is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        place_pts X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) (.Int 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr ""))
      rfl (Int.le_refl 0) rfl rfl
      (by
        iintro ⟨Hown5, HR5, Hrp5, Hjh5, Hlock5, Hpib4_5, Hp5, Hlp5, Htp5, Hvu5, Hout5, Herr5⟩
        iapply (ps_main_bb4_to_exit env γ γInit γDone retPtr pPtr lidPtr tidPtr valPtr p hal_p hinb_p4 hstdout)
        isplitl [Hown5]; · rw [show (0 : Int).toNat = 0 from rfl]; iexact Hown5
        isplitl [HR5]; · iexact HR5
        isplitl [Hjh5]; · iexact Hjh5
        isplitl [Hrp5]; · iexact Hrp5
        isplitl [Hlock5]; · iexact Hlock5
        isplitl [Hpib4_5]; · iexact Hpib4_5
        isplitl [Hp5]; · iexact Hp5
        isplitl [Hlp5]; · iexact Hlp5
        isplitl [Htp5]; · iexact Htp5
        isplitl [Hvu5]; · iexact Hvu5
        isplitl [Hout5]; · iexact Hout5
        iexact Herr5))
    isplitr; · rw [show (0 : Int).toNat = 0 from rfl]; iexact Hlock4
    isplitl [Hrp4]; · iapply (ps_place_pts_to_uninit env) $$ Hrp4
    isplitl [Hjh4]; · iexact Hjh4
    isplitr; · iexact Hlock4
    isplitl [Hpib4_4]; · iexact Hpib4_4
    isplitl [Hp4]; · iexact Hp4
    isplitl [Hlp4]; · iexact Hlp4
    isplitl [Htp4]; · iexact Htp4
    isplitl [Hvu4]; · iexact Hvu4
    isplitl [Hout4]; · iexact Hout4
    iexact Herr4
    }
    · isplitl [Hjh1]; · iexact Hjh1
      isplitl [Hrp1]; · iexact Hrp1
      isplitl [Hlock1]; · iexact Hlock1
      isplitl [Hpib4_1]; · iexact Hpib4_1
      isplitl [Hp1]; · iexact Hp1
      isplitl [Hlp1]; · iexact Hlp1
      isplitl [Htp1]; · iexact Htp1
      isplitl [Hvu1]; · iexact Hvu1
      isplitl [Hout1]; · iexact Hout1
      iexact Herr1
  · isplitl [Hjh]; · iexact Hjh
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hlock]; · iexact Hlock
    isplitl [Hpib4]; · iexact Hpib4
    isplitl [Hp]; · iexact Hp
    isplitl [Hlp]; · iexact Hlp
    isplitl [Htp]; · iexact Htp
    isplitl [Hvu]; · iexact Hvu
    isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem ps_inbounds_of_add8 (addr : Int) (hpos : 0 < addr)
    (hinb8 : SpecInt.inBounds (addr + 8) .Unsigned (Target.ptrSize X86_64) = true) :
    SpecInt.inBounds addr .Unsigned (Target.ptrSize X86_64) = true ∧
      SpecInt.inBounds (addr + 4) .Unsigned (Target.ptrSize X86_64) = true := by
  have hps : Target.ptrSize X86_64 = ⟨8⟩ := rfl
  simp [hps, SpecInt.inBounds, SpecInt.bringInBounds, Size.isZero] at hinb8 ⊢
  change addr + 8 = Int.emod (addr + 8) 18446744073709551616 at hinb8
  have hlt8 : Int.emod (addr + 8) 18446744073709551616 < 18446744073709551616 :=
    Int.emod_lt_of_pos _ (by decide)
  rw [← hinb8] at hlt8
  constructor
  · change addr = Int.emod addr 18446744073709551616
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm
  · change addr + 4 = Int.emod (addr + 4) 18446744073709551616
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

private theorem ps_par_lockCreate_next
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (N : Namespace) (tid : ThreadId) (n : Nat) (R : IProp MiniRustParGF)
    (self : Thread (BasicMem X86_64)) (int_ty : IntType)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem X86_64) → IProp MiniRustParGF) :
    par_lock_count n ∗ ▷ R ∗
      (par_lock_count (n + 1) -∗ is_par_lock N n R -∗ Φ (.Int (n : Int), self)) ⊢
      iwp_itree (lang_iHandler X86_64 (psParH env tid) (parShowcaseTermPost .MemoryLeak)) NoErrPost
        (self.evalIntrinsicLang env (.Lock .Create) [] (.Int int_ty)).run Φ := by
  iintro ⟨Hcnt, HR, Hk⟩
  iapply (iwp_evalIntrinsic_lockCreate (psParH env tid) NoErrPost
    (LeakPost := parShowcaseTermPost .MemoryLeak) self env int_ty Φ)
  dsimp only [psParH]
  ihave Hlc := (parConc_handle_lockCreate env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
    parShowcaseTermPost N tid n R (fun lid => Φ (.Int lid, self))) $$ Hcnt HR Hk
  istop
  exact entails_refl

private theorem ps_par_spawn_next
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (hwptr : Target.WidePtrWf X86_64)
    (env : GlobalEnv (BasicMem X86_64))
    (N : Namespace) (tid : ThreadId) (n : Nat) (Q : ThreadId → IProp MiniRustParGF)
    (self : Thread (BasicMem X86_64))
    (fn_ptr : Value (BasicProvenance Unit)) (fn_ty : Ty) (func : Function)
    (argLoc : LocalName) (arg_ty : Ty) (data_ptr : Value (BasicProvenance Unit))
    (data_ptr_ty : PtrType) (int_ty : IntType) (ptr_sz : Size) (ptr_al : Align)
    (hfn : env.fnFromPtr fn_ptr = ITree.ret (.ok func))
    (hcc : func.calling_convention = .C)
    (hargs : func.args = [argLoc])
    (hret_ne : func.ret ≠ argLoc)
    (hret_loc : func.locals.get func.ret = some unitTy)
    (harg_loc : func.locals.get argLoc = some arg_ty)
    (hcompat : checkAbiCompatibility (.Ptr data_ptr_ty) arg_ty = ITree.ret true)
    (hlay : Ty.layout? X86_64 (.Ptr data_ptr_ty) = some (.Sized ptr_sz ptr_al))
    (hwf : Ty.Wf X86_64 env.prog (.Ptr data_ptr_ty))
    (hsz0 : Target.validSize X86_64 Size.ZERO = true)
    (hsz : Target.validSize X86_64 ptr_sz = true)
    (Φ : Value (BasicProvenance Unit) × Thread (BasicMem X86_64) → IProp MiniRustParGF) :
    val_valid X86_64 env data_ptr (.Ptr data_ptr_ty) ∗
      thread_count n ∗
      (∀ init_frame,
        (∃ retId retPtr argId argPtr,
          ⌜retPtr.provenance = some (retId, ()) ∧
            argPtr.provenance = some (argId, ()) ∧
            0 < retPtr.addr ∧ Align.ONE.isAligned retPtr.addr = true ∧
            0 < argPtr.addr ∧ ptr_al.isAligned argPtr.addr = true ∧
            init_frame =
              { func := func,
                locals := (SpecMap.empty.insertOnly func.ret retPtr).insertOnly argLoc argPtr,
                stack_pop_action := .BottomOfStack,
                next_block := func.start, next_stmt := 0, extra := () }⌝ ∗
          alloc_info retId .Stack retPtr.addr Size.ZERO Align.ONE ∗
          alloc_alive retId .Stack Size.ZERO ∗
          place_pts_uninit X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitTy ∗
          alloc_info argId .Stack argPtr.addr ptr_sz ptr_al ∗
          alloc_alive argId .Stack ptr_sz ∗
          place_pts X86_64 env { ptr := argPtr.widen none, aligned := true } (.own 1) data_ptr (.Ptr data_ptr_ty)) -∗
        ∀ γ, ⌜0 < n⌝ -∗ finish_oblig N γ (n : Int) (Q (n : Int)) -∗
          par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
            parShowcaseTermPost (n : Int) { stack := [init_frame], state := .Enabled, unwind_payloads := [] }) ∗
      (∀ γ, ⌜0 < n⌝ -∗ thread_count (n + 1) -∗ join_handle N γ (n : Int) (Q (n : Int)) -∗
        Φ (.Int (n : Int), self)) ⊢
      iwp_itree (lang_iHandler X86_64 (psParH env tid) (parShowcaseTermPost .MemoryLeak)) NoErrPost
        (self.evalIntrinsicLang env .Spawn [(fn_ptr, fn_ty), (data_ptr, .Ptr data_ptr_ty)] (.Int int_ty)).run Φ := by
  iintro ⟨Hval, Hcnt, Hspawn, Hk⟩
  iapply (iwp_evalIntrinsic_spawn hwptr (psParH env tid) NoErrPost
    (LeakPost := parShowcaseTermPost .MemoryLeak)
    self env fn_ptr fn_ty func argLoc arg_ty data_ptr data_ptr_ty int_ty ptr_sz ptr_al
    hfn hcc hargs hret_ne hret_loc harg_loc hcompat hlay hwf hsz0 hsz Φ)
  isplitl [Hval]; · iexact Hval
  iintro %init_frame HchildPre
  dsimp only [psParH]
  ihave Hchild := Hspawn $$ %init_frame HchildPre
  ihave Hsp := (parConc_handle_spawn env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
    parShowcaseTermPost N tid init_frame n Q (fun ctid => Φ (.Int ctid, self))) $$ Hcnt Hchild Hk
  istop
  exact entails_refl

private theorem ps_main_bb2_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64)) (γInit γDone : GName)
    (retPtr pPtr lidPtr tidPtr valPtr p workerPtr : psPtr)
    (hal_p : psAl4.isAligned p.addr = true)
    (hinb_p0 : SpecInt.inBounds p.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hinb_p4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hinb_p8 : SpecInt.inBounds (p.addr + 8) .Unsigned (Target.ptrSize X86_64) = true)
    (hp_pos : 0 < p.addr)
    (hfn_w : env.fnFromPtr (.Ptr (workerPtr.widen none)) = .ret (.ok psWorkerFn))
    (hget_w : env.fn_ptrs.get psWorkerName = some workerPtr)
    (hstdout : env.stdout = .Stdout) :
    let locs := psMainLocals5 retPtr pPtr lidPtr tidPtr valPtr
    let th : Thread (BasicMem X86_64) :=
      { stack := [psMainFrame locs (psBb 2) 0], state := .Enabled, unwind_payloads := [] }
    thread_count 1 ∗ is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts_uninit X86_64 env (psPlace p) (.own 1) psU32Ty ∗ token (GF := MiniRustParGF) γDone ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int) th := by
  intro locs th
  iintro ⟨Hcnt, #Hlock, #Hpib4, Hp0u, HtokD, Hrp, Hp, Hlp, Htu, Hvu, Hout, Herr⟩
  iapply ps_par_step_fold_lang
  have hblk2 : psMainFn.blocks.get (psBb 2) = some
      { statements := [.Assign (.Field (psDerefPair psMPtr) 0) (.Load (.Local psMLid))],
        terminator := .Intrinsic .Spawn
          [.Constant (.FnPointer psWorkerName) psFnPtrTy, .Load (.Local psMPtr)] (.Local psMTid) (some (psBb 3)),
        kind := .Regular } := rfl
  iapply (iwp_stepLang_stmt_singleton (psParH env 0) parShowcaseTermPost
    (psMainFrame locs (psBb 2) 0) .Enabled [] env _
    (.Assign (.Field (psDerefPair psMPtr) 0) (.Load (.Local psMLid))) hblk2 rfl rfl _
    (iprop(thread_count 1 ∗ is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
      ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts_uninit X86_64 env (psPlace p) (.own 1) psU32Ty ∗ token (GF := MiniRustParGF) γDone ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hcnt', Hlock', Hpib4', Hp0u', HtokD', Hrp', Hp', Hlp', Htu', Hvu', Hout', Herr'⟩
    iapply (iwp_evalStatement_assign (psParH env 0) NoErrPost (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 2) 0], state := .Enabled, unwind_payloads := [] }
      env (.Field (psDerefPair psMPtr) 0) (.Load (.Local psMLid)) _
      (iprop(thread_count 1 ∗ is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
        ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts_uninit X86_64 env (psPlace p) (.own 1) psU32Ty ∗ token (GF := MiniRustParGF) γDone ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    {
    iintro ⟨Hcnt2, Hlock2, Hpib4_2, Hp0u2, HtokD2, Hrp2, Hp2, Hlp2, Htu2, Hvu2, Hout2, Herr2⟩
    have hpib0 : (emp : IProp MiniRustParGF) ⊢ ptr_inbounds_alive X86_64 p (Size.bytes ⟨0⟩) .discard := by
      iintro _; unfold ptr_inbounds_alive; simp [Size.bytes]; itrivial
    ihave Hpib0' := hpib0 $$ []
    · itrivial
    ihave Hpl := (ps_evalPlace_deref_field (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 2) 0], state := .Enabled, unwind_payloads := [] }
      env (psMainFrame locs (psBb 2) 0) psMPtr pPtr p (.own 1) 0 ⟨0⟩ psU32Ty
      rfl rfl rfl rfl (by unfold Ty.Wf psRawPtrTy Ty.checkWf PtrType.checkWf; rfl) hal_p
      (by decide) (by decide) rfl rfl (by decide) (by decide) (by simpa [Size.bytes] using hinb_p0))
      $$ [Hpib0' Hp2]
    · isplitl [Hpib0']; · iexact Hpib0'
      rw [show psPlace pPtr = { ptr := pPtr.widen none, aligned := true } by simp [psPlace]]
      iexact Hp2
    ihave HplF := iwp_itree_frame_r _ NoErrPost _ _ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hcnt2 Hlock2 Hpib4_2 Hp0u2 HtokD2 Hrp2 Hlp2 Htu2 Hvu2 Hout2 Herr2] Hpl
    · isplitl [Hcnt2]; · iexact Hcnt2
      isplitl [Hlock2]; · iexact Hlock2
      isplitl [Hpib4_2]; · iexact Hpib4_2
      isplitl [Hp0u2]; · iexact Hp0u2
      isplitl [HtokD2]; · iexact HtokD2
      isplitl [Hrp2]; · iexact Hrp2
      isplitl [Hlp2]; · iexact Hlp2
      isplitl [Htu2]; · iexact Htu2
      isplitl [Hvu2]; · iexact Hvu2
      isplitl [Hout2]; · iexact Hout2
      iexact Herr2
    iapply iwp_itree_mono $$ HplF
    intro ((pl, ty_d), th1); iintro ⟨⟨%hpl, _, Hp3⟩,
      Hcnt3, Hlock3, Hpib4_3, Hp0u3, HtokD3, Hrp3, Hlp3, Htu3, Hvu3, Hout3, Herr3⟩
    injection hpl with hplt hth1; injection hplt with hpl_eq htyd_eq; subst hpl_eq htyd_eq hth1
    ihave Hval := (iwp_evalValue_load_local_noSafePtrs (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 2) 0], state := .Enabled, unwind_payloads := [] }
      env (psMainFrame locs (psBb 2) 0) psMLid psU32Ty lidPtr (.own 1) (.Int 0)
      rfl rfl rfl (by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl)
      (by unfold psU32Ty Ty.hasNoSafePtrs; rfl) :
      place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ⊢ _) $$ Hlp3
    ihave HvalF := iwp_itree_frame_r _ NoErrPost _ _ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hcnt3 Hlock3 Hpib4_3 Hp0u3 HtokD3 Hrp3 Hp3 Htu3 Hvu3 Hout3 Herr3] Hval
    · isplitl [Hcnt3]; · iexact Hcnt3
      isplitl [Hlock3]; · iexact Hlock3
      isplitl [Hpib4_3]; · iexact Hpib4_3
      isplitl [Hp0u3]; · iexact Hp0u3
      isplitl [HtokD3]; · iexact HtokD3
      isplitl [Hrp3]; · iexact Hrp3
      isplitl [Hp3]; · iexact Hp3
      isplitl [Htu3]; · iexact Htu3
      isplitl [Hvu3]; · iexact Hvu3
      isplitl [Hout3]; · iexact Hout3
      iexact Herr3
    iapply iwp_itree_mono $$ HvalF
    intro ((v, ty_s), th2); iintro ⟨⟨%hv, Hlp4⟩, Hcnt4, Hlock4, Hpib4_4, Hp0u4, HtokD4, Hrp4, Hp4, Htu4, Hvu4, Hout4, Herr4⟩
    injection hv with hvt hth2; injection hvt with hv_eq htys_eq; subst hv_eq htys_eq hth2
    isplitr; · ipureintro; refine ⟨rfl, by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl, by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl⟩
    isplitl [Hp0u4]
    · rw [show ({ addr := p.addr + Size.bytes ⟨0⟩, provenance := p.provenance } : psPtr) = p by cases p; simp [Size.bytes]]
      iexact Hp0u4
    isplitr; · iapply (ps_valValid_u32 env 0 (by decide)); itrivial
    iintro Hp0_4
    iexists []; iexists (psMainFrame locs (psBb 2) 0)
    isplitr; · ipureintro; rfl
    iapply ps_step_fupd_intro
    iapply ps_par_step_fold_lang
    dsimp only [List.nil_append]
    rw [show (0 : Int) + 1 = 1 from rfl]
    have hblk2' : (psMainFrame locs (psBb 2) 1).func.blocks.get (psBb 2) = some
        { statements := [.Assign (.Field (psDerefPair psMPtr) 0) (.Load (.Local psMLid))],
          terminator := .Intrinsic .Spawn
            [.Constant (.FnPointer psWorkerName) psFnPtrTy, .Load (.Local psMPtr)] (.Local psMTid) (some (psBb 3)),
          kind := .Regular } := rfl
    iapply (iwp_stepLang_terminator_singleton (psParH env 0) parShowcaseTermPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      (psMainFrame locs (psBb 2) 1) .Enabled [] env _ hblk2' rfl _
      (iprop(place_pts X86_64 env (psPlace p) (.own 1) (.Int 0) psU32Ty ∗
        thread_count 1 ∗ is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
        ptr_inbounds_alive X86_64 p 4 .discard ∗ token (GF := MiniRustParGF) γDone ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    · iintro ⟨Hp0_5, Hcnt5, Hlock5, Hpib4_5, HtokD5, Hrp5, Hp5, Hlp5, Htu5, Hvu5, Hout5, Herr5⟩
      iapply (iwp_evalTerminator_intrinsic (by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl)
        (psParH env 0) parShowcaseTermPost (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psMainFrame locs (psBb 2) 1], state := .Enabled, unwind_payloads := [] }
        env .Spawn [.Constant (.FnPointer psWorkerName) psFnPtrTy, .Load (.Local psMPtr)] (.Local psMTid) (psBb 3) _
        (iprop(place_pts X86_64 env (psPlace p) (.own 1) (.Int 0) psU32Ty ∗
          thread_count 1 ∗ is_par_lock psLockN 0 (psLockInv env p γInit γDone) ∗
          ptr_inbounds_alive X86_64 p 4 .discard ∗ token (GF := MiniRustParGF) γDone ∗
          place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
          place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
          place_pts X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) (.Int 0) psU32Ty ∗
          place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
          place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
          output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
      {
      iintro ⟨Hp0_6, Hcnt6, Hlock6, Hpib4_6, HtokD6, Hrp6, Hp6, Hlp6, Htu6, Hvu6, Hout6, Herr6⟩
      ihave HlocR := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 0) NoErrPost
        (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psMainFrame locs (psBb 2) 1], state := .Enabled, unwind_payloads := [] }
        env psMTid (psMainFrame locs (psBb 2) 1) psU32Ty tidPtr rfl rfl rfl)
        iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
        [Hp0_6 Hcnt6 Hlock6 Hpib4_6 HtokD6 Hrp6 Hp6 Hlp6 Htu6 Hvu6 Hout6 Herr6]
      · isplitl [Hp0_6]; · iexact Hp0_6
        isplitl [Hcnt6]; · iexact Hcnt6
        isplitl [Hlock6]; · iexact Hlock6
        isplitl [Hpib4_6]; · iexact Hpib4_6
        isplitl [HtokD6]; · iexact HtokD6
        isplitl [Hrp6]; · iexact Hrp6
        isplitl [Hp6]; · iexact Hp6
        isplitl [Hlp6]; · iexact Hlp6
        isplitl [Htu6]; · iexact Htu6
        isplitl [Hvu6]; · iexact Hvu6
        isplitl [Hout6]; · iexact Hout6
        iexact Herr6
      iapply iwp_itree_mono $$ HlocR
      intro ((tp, tty), th1); iintro ⟨%htp, Hp0_7, Hcnt7, Hlock7, Hpib4_7, HtokD7, Hrp7, Hp7, Hlp7, Htu7, Hvu7, Hout7, Herr7⟩
      injection htp with htpt hth1; injection htpt with htp_eq htty_eq; subst htp_eq htty_eq hth1
      have hmap2 : SpecList.mapStateM
          ([.Constant (.FnPointer psWorkerName) psFnPtrTy, .Load (.Local psMPtr)] : SpecList ValueExpr)
          ({ stack := [psMainFrame locs (psBb 2) 1], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64))
          (fun arg (th : Thread (BasicMem X86_64)) => th.evalValueLang env arg) =
          (do
            let a1 ← ({ stack := [psMainFrame locs (psBb 2) 1], state := .Enabled, unwind_payloads := [] } :
              Thread (BasicMem X86_64)).evalValueLang env (.Constant (.FnPointer psWorkerName) psFnPtrTy)
            let a2 ← a1.2.evalValueLang env (.Load (.Local psMPtr))
            pure ([a1.1, a2.1], a2.2)) := by
        simp only [SpecList.mapStateM, bind_assoc, pure_bind]
      dsimp only
      rw [hmap2]
      iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) NoErrPost)
      ihave HfnV := ps_iwp_frame_emp (ps_evalValue_constant_fnPointer (psParH env 0) NoErrPost
        (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psMainFrame locs (psBb 2) 1], state := .Enabled, unwind_payloads := [] }
        env psWorkerName workerPtr psFnPtrTy hget_w)
        iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
        [Hp0_7 Hcnt7 Hlock7 Hpib4_7 HtokD7 Hrp7 Hp7 Hlp7 Htu7 Hvu7 Hout7 Herr7]
      · isplitl [Hp0_7]; · iexact Hp0_7
        isplitl [Hcnt7]; · iexact Hcnt7
        isplitl [Hlock7]; · iexact Hlock7
        isplitl [Hpib4_7]; · iexact Hpib4_7
        isplitl [HtokD7]; · iexact HtokD7
        isplitl [Hrp7]; · iexact Hrp7
        isplitl [Hp7]; · iexact Hp7
        isplitl [Hlp7]; · iexact Hlp7
        isplitl [Htu7]; · iexact Htu7
        isplitl [Hvu7]; · iexact Hvu7
        isplitl [Hout7]; · iexact Hout7
        iexact Herr7
      iapply iwp_itree_mono $$ HfnV
      intro (a1, th1'); iintro ⟨%ha1, Hp0_8, Hcnt8, Hlock8, Hpib4_8, HtokD8, Hrp8, Hp8, Hlp8, Htu8, Hvu8, Hout8, Herr8⟩
      injection ha1 with ha1t hth1'; subst ha1t hth1'
      dsimp only [Prod.fst, Prod.snd]
      iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) NoErrPost)
      ihave HldP := (iwp_evalValue_load_local_noSafePtrs (psParH env 0) NoErrPost
        (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psMainFrame locs (psBb 2) 1], state := .Enabled, unwind_payloads := [] }
        env (psMainFrame locs (psBb 2) 1) psMPtr psRawPtrTy pPtr (.own 1) (.Ptr (p.widen none))
        rfl rfl rfl (by unfold Ty.Wf psRawPtrTy Ty.checkWf PtrType.checkWf; rfl)
        (by unfold psRawPtrTy Ty.hasNoSafePtrs; rfl) :
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ⊢ _) $$ Hp8
      ihave HldPF := iwp_itree_frame_r _ NoErrPost _ _ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
        [Hp0_8 Hcnt8 Hlock8 Hpib4_8 HtokD8 Hrp8 Hlp8 Htu8 Hvu8 Hout8 Herr8] HldP
      · isplitl [Hp0_8]; · iexact Hp0_8
        isplitl [Hcnt8]; · iexact Hcnt8
        isplitl [Hlock8]; · iexact Hlock8
        isplitl [Hpib4_8]; · iexact Hpib4_8
        isplitl [HtokD8]; · iexact HtokD8
        isplitl [Hrp8]; · iexact Hrp8
        isplitl [Hlp8]; · iexact Hlp8
        isplitl [Htu8]; · iexact Htu8
        isplitl [Hvu8]; · iexact Hvu8
        isplitl [Hout8]; · iexact Hout8
        iexact Herr8
      iapply iwp_itree_mono $$ HldPF
      intro ((pv, pty), th2); iintro ⟨⟨%hpv, Hp9⟩, Hp0_9, Hcnt9, #Hlock9, #Hpib4_9, HtokD9, Hrp9, Hlp9, Htu9, Hvu9, Hout9, Herr9⟩
      injection hpv with hpvt hth2; injection hpvt with hpv_eq hpty_eq; subst hpv_eq hpty_eq hth2
      dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.pure, Pure.pure, ExceptT.pure, ITree.bind, Prod.fst, Prod.snd]
      iapply ps_iwp_except_ret_ok
      icases (ps_place_pts_split_half env (psPlace p) (.Int 0) psU32Ty) $$ Hp0_9 with ⟨Hp0_w, _⟩
      have hsp_eq : Thread.evalIntrinsicLang
          { stack := [psMainFrame locs (psBb 2) 1], state := .Enabled, unwind_payloads := [] }
          env .Spawn [(.Ptr (workerPtr.widen none), psFnPtrTy), (.Ptr (p.widen none), psRawPtrTy)] psU32Ty =
        Thread.evalIntrinsicLang
          { stack := [psMainFrame locs (psBb 2) 1], state := .Enabled, unwind_payloads := [] }
          env .Spawn [(.Ptr (workerPtr.widen none), psFnPtrTy), (.Ptr (p.widen none), Ty.Ptr (.Raw .None))]
          (.Int { signed := .Unsigned, size := Size.fromBytesConst 4 }) := rfl
      rw [hsp_eq]
      iapply (ps_par_spawn_next (by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl)
        env psJoinN (0 : Int) 1 (fun _ => token (GF := MiniRustParGF) γInit)
        { stack := [psMainFrame locs (psBb 2) 1], state := .Enabled, unwind_payloads := [] }
        (.Ptr (workerPtr.widen none)) psFnPtrTy psWorkerFn psWArg psRawPtrTy
        (.Ptr (p.widen none)) (.Raw .None) { signed := .Unsigned, size := Size.fromBytesConst 4 } psSz8 psAl8
        hfn_w rfl rfl (by decide) rfl rfl
        (by unfold checkAbiCompatibility; rfl)
        rfl (by unfold Ty.Wf Ty.checkWf PtrType.checkWf; rfl) (by decide) (by decide) _)
      isplitr
      · rw [show Ty.Ptr (.Raw .None) = psRawPtrTy from rfl]
        iapply (ps_valValid_rawPtr env p hp_pos hinb_p8); itrivial
      isplitl [Hcnt9]; · iexact Hcnt9
      isplitl [Hp0_w HtokD9]
      · iintro %initFrame HchildPre %γ %_ Hfin
        icases HchildPre with ⟨%retId_w, %retPtr_w, %argId_w, %argPtr_w, ⟨%hret_prov, %harg_prov, %_, %_, %_, %_, %hinit⟩, Hri_w, Hra_w, Hru_w, Hai_w, Haa_w, Hap_w⟩
        subst hinit
        rw [show psWorkerFn.ret = psWRet from rfl, show psWorkerFn.start = psBb 0 from rfl,
          show ((1 : Nat) : Int) = (1 : Int) from rfl]
        iapply (ps_worker_steps env γ γInit γDone retPtr_w argPtr_w retId_w argId_w p
          hret_prov harg_prov hal_p hinb_p0 hinb_p4)
        isplitr; · iexact Hlock9
        isplitr; · iexact Hpib4_9
        isplitl [Hp0_w]; · iexact Hp0_w
        isplitl [HtokD9]; · iexact HtokD9
        isplitl [Hri_w]; · iexact Hri_w
        isplitl [Hra_w]; · iexact Hra_w
        isplitl [Hru_w]; · iexact Hru_w
        isplitl [Hai_w]; · iexact Hai_w
        isplitl [Haa_w]; · iexact Haa_w
        isplitl [Hap_w]
        · rw [show Ty.Ptr (.Raw .None) = psRawPtrTy from rfl]
          iexact Hap_w
        iexact Hfin
      iintro %γ %_ _ Hjh
      iexists { stack := [psMainFrame locs (psBb 3) 0], state := .Enabled, unwind_payloads := [] }
      isplitr; · ipureintro; exact ⟨by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl, rfl⟩
      isplitr; · iapply (ps_valValid_u32 env 1 (by decide)); itrivial
      isplitl [Htu9]; · iexact Htu9
      iintro Htp9
      dsimp only
      iapply ps_step_fupd_intro
      iapply (ps_main_bb3_to_exit env γ γInit γDone retPtr pPtr lidPtr tidPtr valPtr p hal_p hinb_p4 hstdout)
      isplitl [Hjh]; · iexact Hjh
      isplitl [Hrp9]; · iexact Hrp9
      isplitr; · iexact Hlock9
      isplitr; · iexact Hpib4_9
      isplitl [Hp9]; · iexact Hp9
      isplitl [Hlp9]; · iexact Hlp9
      isplitl [Htp9]; · iexact Htp9
      isplitl [Hvu9]; · iexact Hvu9
      isplitl [Hout9]; · iexact Hout9
      iexact Herr9
      }
      · isplitl [Hp0_5]; · iexact Hp0_5
        isplitl [Hcnt5]; · iexact Hcnt5
        isplitl [Hlock5]; · iexact Hlock5
        isplitl [Hpib4_5]; · iexact Hpib4_5
        isplitl [HtokD5]; · iexact HtokD5
        isplitl [Hrp5]; · iexact Hrp5
        isplitl [Hp5]; · iexact Hp5
        isplitl [Hlp5]; · iexact Hlp5
        isplitl [Htu5]; · iexact Htu5
        isplitl [Hvu5]; · iexact Hvu5
        isplitl [Hout5]; · iexact Hout5
        iexact Herr5
    · isplitl [Hp0_4]; · rw [show psPlace p = psPlace { addr := p.addr + Size.bytes ⟨0⟩, provenance := p.provenance } by cases p; simp [psPlace, Size.bytes]]; iexact Hp0_4
      isplitl [Hcnt4]; · iexact Hcnt4
      isplitl [Hlock4]; · iexact Hlock4
      isplitl [Hpib4_4]; · iexact Hpib4_4
      isplitl [HtokD4]; · iexact HtokD4
      isplitl [Hrp4]; · iexact Hrp4
      isplitl [Hp4]; · iexact Hp4
      isplitl [Hlp4]; · iexact Hlp4
      isplitl [Htu4]; · iexact Htu4
      isplitl [Hvu4]; · iexact Hvu4
      isplitl [Hout4]; · iexact Hout4
      iexact Herr4
    }
    · isplitl [Hcnt']; · iexact Hcnt'
      isplitl [Hlock']; · iexact Hlock'
      isplitl [Hpib4']; · iexact Hpib4'
      isplitl [Hp0u']; · iexact Hp0u'
      isplitl [HtokD']; · iexact HtokD'
      isplitl [Hrp']; · iexact Hrp'
      isplitl [Hp']; · iexact Hp'
      isplitl [Hlp']; · iexact Hlp'
      isplitl [Htu']; · iexact Htu'
      isplitl [Hvu']; · iexact Hvu'
      isplitl [Hout']; · iexact Hout'
      iexact Herr'
  · isplitl [Hcnt]; · iexact Hcnt
    isplitr; · iexact Hlock
    isplitr; · iexact Hpib4
    isplitl [Hp0u]; · iexact Hp0u
    isplitl [HtokD]; · iexact HtokD
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hp]; · iexact Hp
    isplitl [Hlp]; · iexact Hlp
    isplitl [Htu]; · iexact Htu
    isplitl [Hvu]; · iexact Hvu
    isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem ps_main_bb1_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr pPtr lidPtr tidPtr valPtr p workerPtr : psPtr)
    (hal_p : psAl4.isAligned p.addr = true)
    (hinb_p0 : SpecInt.inBounds p.addr .Unsigned (Target.ptrSize X86_64) = true)
    (hinb_p4 : SpecInt.inBounds (p.addr + 4) .Unsigned (Target.ptrSize X86_64) = true)
    (hinb_p8 : SpecInt.inBounds (p.addr + 8) .Unsigned (Target.ptrSize X86_64) = true)
    (hp_pos : 0 < p.addr)
    (hfn_w : env.fnFromPtr (.Ptr (workerPtr.widen none)) = .ret (.ok psWorkerFn))
    (hget_w : env.fn_ptrs.get psWorkerName = some workerPtr)
    (hstdout : env.stdout = .Stdout) :
    let locs := psMainLocals5 retPtr pPtr lidPtr tidPtr valPtr
    let th : Thread (BasicMem X86_64) :=
      { stack := [psMainFrame locs (psBb 1) 0], state := .Enabled, unwind_payloads := [] }
    thread_count 1 ∗ par_lock_count 0 ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts_uninit X86_64 env (psPlace p) (.own 1) psU32Ty ∗
      place_pts_uninit X86_64 env (psPlace (psField1Ptr p)) (.own 1) psI32Ty ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int) th := by
  intro locs th
  iintro ⟨Hcnt, Hlcnt, #Hpib4, Hp0u, Hf1u, Hrp, Hp, Hlu, Htu, Hvu, Hout, Herr⟩
  iapply ps_par_step_fold_lang
  have hblk1 : psMainFn.blocks.get (psBb 1) = some
      { statements := [.Assign (.Field (psDerefPair psMPtr) 1) (.Constant (.Int 10) psI32Ty)],
        terminator := .Intrinsic (.Lock .Create) [] (.Local psMLid) (some (psBb 2)),
        kind := .Regular } := rfl
  iapply (iwp_stepLang_stmt_singleton (psParH env 0) parShowcaseTermPost
    (psMainFrame locs (psBb 1) 0) .Enabled [] env _
    (.Assign (.Field (psDerefPair psMPtr) 1) (.Constant (.Int 10) psI32Ty)) hblk1 rfl rfl _
    (iprop(thread_count 1 ∗ par_lock_count 0 ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
      place_pts_uninit X86_64 env (psPlace p) (.own 1) psU32Ty ∗
      place_pts_uninit X86_64 env (psPlace (psField1Ptr p)) (.own 1) psI32Ty ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
      place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hcnt', Hlcnt', Hpib4', Hp0u', Hf1u', Hrp', Hp', Hlu', Htu', Hvu', Hout', Herr'⟩
    iapply (iwp_evalStatement_assign (psParH env 0) NoErrPost (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 1) 0], state := .Enabled, unwind_payloads := [] }
      env (.Field (psDerefPair psMPtr) 1) (.Constant (.Int 10) psI32Ty) _
      (iprop(thread_count 1 ∗ par_lock_count 0 ∗ ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts_uninit X86_64 env (psPlace p) (.own 1) psU32Ty ∗
        place_pts_uninit X86_64 env (psPlace (psField1Ptr p)) (.own 1) psI32Ty ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    {
    iintro ⟨Hcnt2, Hlcnt2, Hpib4_2, Hp0u2, Hf1u2, Hrp2, Hp2, Hlu2, Htu2, Hvu2, Hout2, Herr2⟩
    ihave Hpl := (ps_evalPlace_deref_field (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 1) 0], state := .Enabled, unwind_payloads := [] }
      env (psMainFrame locs (psBb 1) 0) psMPtr pPtr p (.own 1) 1 ⟨4⟩ psI32Ty
      rfl rfl rfl rfl (by unfold Ty.Wf psRawPtrTy Ty.checkWf PtrType.checkWf; rfl) hal_p
      (by decide) (by decide) rfl rfl (by decide) (by decide) hinb_p4) $$ [Hpib4_2 Hp2]
    · isplitl [Hpib4_2]; · rw [show Size.bytes ⟨4⟩ = (4 : Int) from rfl]; iexact Hpib4_2
      rw [show psPlace pPtr = { ptr := pPtr.widen none, aligned := true } by simp [psPlace]]
      iexact Hp2
    ihave HplF := iwp_itree_frame_r _ NoErrPost _ _ iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hcnt2 Hlcnt2 Hp0u2 Hf1u2 Hrp2 Hlu2 Htu2 Hvu2 Hout2 Herr2] Hpl
    · isplitl [Hcnt2]; · iexact Hcnt2
      isplitl [Hlcnt2]; · iexact Hlcnt2
      isplitl [Hp0u2]; · iexact Hp0u2
      isplitl [Hf1u2]; · iexact Hf1u2
      isplitl [Hrp2]; · iexact Hrp2
      isplitl [Hlu2]; · iexact Hlu2
      isplitl [Htu2]; · iexact Htu2
      isplitl [Hvu2]; · iexact Hvu2
      isplitl [Hout2]; · iexact Hout2
      iexact Herr2
    iapply iwp_itree_mono $$ HplF
    intro ((pl, ty_d), th1); iintro ⟨⟨%hpl, Hpib4_3, Hp3⟩,
      Hcnt3, Hlcnt3, Hp0u3, Hf1u3, Hrp3, Hlu3, Htu3, Hvu3, Hout3, Herr3⟩
    injection hpl with hplt hth1; injection hplt with hpl_eq htyd_eq; subst hpl_eq htyd_eq hth1
    ihave HvalF := ps_iwp_frame_emp (iwp_evalValue_constant_int (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 1) 0], state := .Enabled, unwind_payloads := [] }
      env 10 psI32Ty) iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hpib4_3 Hp3 Hcnt3 Hlcnt3 Hp0u3 Hf1u3 Hrp3 Hlu3 Htu3 Hvu3 Hout3 Herr3]
    · isplitl [Hpib4_3]; · rw [show Size.bytes ⟨4⟩ = (4 : Int) from rfl]; iexact Hpib4_3
      isplitl [Hp3]; · iexact Hp3
      isplitl [Hcnt3]; · iexact Hcnt3
      isplitl [Hlcnt3]; · iexact Hlcnt3
      isplitl [Hp0u3]; · iexact Hp0u3
      isplitl [Hf1u3]; · iexact Hf1u3
      isplitl [Hrp3]; · iexact Hrp3
      isplitl [Hlu3]; · iexact Hlu3
      isplitl [Htu3]; · iexact Htu3
      isplitl [Hvu3]; · iexact Hvu3
      isplitl [Hout3]; · iexact Hout3
      iexact Herr3
    iapply iwp_itree_mono $$ HvalF
    intro ((v, ty_s), th2); iintro ⟨%hv, Hpib4_4, Hp4, Hcnt4, Hlcnt4, Hp0u4, Hf1u4, Hrp4, Hlu4, Htu4, Hvu4, Hout4, Herr4⟩
    injection hv with hvt hth2; injection hvt with hv_eq htys_eq; subst hv_eq htys_eq hth2
    isplitr; · ipureintro; refine ⟨rfl, by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl, by unfold Ty.Wf psI32Ty Ty.checkWf IntType.checkWf; rfl⟩
    isplitl [Hf1u4]
    · rw [show ({ addr := p.addr + Size.bytes ⟨4⟩, provenance := p.provenance } : psPtr) = psField1Ptr p by
        simp [psField1Ptr, Size.bytes]]
      iexact Hf1u4
    isplitr; · iapply (ps_valValid_i32 env 10 (by decide)); itrivial
    iintro Hf1_10
    iexists []; iexists (psMainFrame locs (psBb 1) 0)
    isplitr; · ipureintro; rfl
    iapply ps_step_fupd_intro
    iapply ps_par_step_fold_lang
    dsimp only [List.nil_append]
    rw [show (0 : Int) + 1 = 1 from rfl]
    have hblk1' : (psMainFrame locs (psBb 1) 1).func.blocks.get (psBb 1) = some
        { statements := [.Assign (.Field (psDerefPair psMPtr) 1) (.Constant (.Int 10) psI32Ty)],
          terminator := .Intrinsic (.Lock .Create) [] (.Local psMLid) (some (psBb 2)),
          kind := .Regular } := rfl
    iapply (iwp_stepLang_terminator_singleton (psParH env 0) parShowcaseTermPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      (psMainFrame locs (psBb 1) 1) .Enabled [] env _ hblk1' rfl _
      (iprop(place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 10) psI32Ty ∗
        ptr_inbounds_alive X86_64 p 4 .discard ∗
        place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
        thread_count 1 ∗ par_lock_count 0 ∗
        place_pts_uninit X86_64 env (psPlace p) (.own 1) psU32Ty ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    · iintro ⟨Hf1_5, Hpib4_5, Hp5, Hcnt5, Hlcnt5, Hp0u5, Hrp5, Hlu5, Htu5, Hvu5, Hout5, Herr5⟩
      iapply (iwp_evalTerminator_intrinsic (by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl)
        (psParH env 0) parShowcaseTermPost (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psMainFrame locs (psBb 1) 1], state := .Enabled, unwind_payloads := [] }
        env (.Lock .Create) [] (.Local psMLid) (psBb 2) _
        (iprop(place_pts X86_64 env (psPlace (psField1Ptr p)) (.own 1) (.Int 10) psI32Ty ∗
          ptr_inbounds_alive X86_64 p 4 .discard ∗
          place_pts X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) (.Ptr (p.widen none)) psRawPtrTy ∗
          thread_count 1 ∗ par_lock_count 0 ∗
          place_pts_uninit X86_64 env (psPlace p) (.own 1) psU32Ty ∗
          place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
          place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
          place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
          place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
          output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
      {
      iintro ⟨Hf1_6, Hpib4_6, Hp6, Hcnt6, Hlcnt6, Hp0u6, Hrp6, Hlu6, Htu6, Hvu6, Hout6, Herr6⟩
      ihave HlocR := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 0) NoErrPost
        (LeakPost := parShowcaseTermPost .MemoryLeak)
        { stack := [psMainFrame locs (psBb 1) 1], state := .Enabled, unwind_payloads := [] }
        env psMLid (psMainFrame locs (psBb 1) 1) psU32Ty lidPtr rfl rfl rfl)
        iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
        [Hf1_6 Hpib4_6 Hp6 Hcnt6 Hlcnt6 Hp0u6 Hrp6 Hlu6 Htu6 Hvu6 Hout6 Herr6]
      · isplitl [Hf1_6]; · iexact Hf1_6
        isplitl [Hpib4_6]; · iexact Hpib4_6
        isplitl [Hp6]; · iexact Hp6
        isplitl [Hcnt6]; · iexact Hcnt6
        isplitl [Hlcnt6]; · iexact Hlcnt6
        isplitl [Hp0u6]; · iexact Hp0u6
        isplitl [Hrp6]; · iexact Hrp6
        isplitl [Hlu6]; · iexact Hlu6
        isplitl [Htu6]; · iexact Htu6
        isplitl [Hvu6]; · iexact Hvu6
        isplitl [Hout6]; · iexact Hout6
        iexact Herr6
      iapply iwp_itree_mono $$ HlocR
      intro ((pl, ty_d), th1); iintro ⟨%hpl, Hf1_7, Hpib4_7, Hp7, Hcnt7, Hlcnt7, Hp0u7, Hrp7, Hlu7, Htu7, Hvu7, Hout7, Herr7⟩
      injection hpl with hplt hth1; injection hplt with hpl_eq htyd_eq; subst hpl_eq htyd_eq hth1
      dsimp only [SpecList.mapStateM, Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.pure, Pure.pure, ExceptT.pure, ITree.bind, Prod.fst, Prod.snd]
      iapply ps_iwp_except_ret_ok
      iapply fupd_iwp_itree
      imod (token_alloc (GF := MiniRustParGF)) with ⟨%γInit, HtokI⟩
      imod (token_alloc (GF := MiniRustParGF)) with ⟨%γDone, HtokD⟩
      imodintro
      have hlc_eq : Thread.evalIntrinsicLang
          { stack := [psMainFrame locs (psBb 1) 1], state := .Enabled, unwind_payloads := [] }
          env (.Lock .Create) [] psU32Ty =
        Thread.evalIntrinsicLang
          { stack := [psMainFrame locs (psBb 1) 1], state := .Enabled, unwind_payloads := [] }
          env (.Lock .Create) [] (.Int { signed := .Unsigned, size := Size.fromBytesConst 4 }) := rfl
      rw [hlc_eq]
      iapply (ps_par_lockCreate_next env psLockN (0 : Int) 0 (psLockInv env p γInit γDone)
        { stack := [psMainFrame locs (psBb 1) 1], state := .Enabled, unwind_payloads := [] }
        { signed := .Unsigned, size := Size.fromBytesConst 4 } _)
      isplitl [Hlcnt7]; · iexact Hlcnt7
      isplitl [HtokI Hf1_7]
      · imodintro
        unfold psLockInv
        ileft
        isplitl [HtokI]; · iexact HtokI
        iexact Hf1_7
      iintro Hlcnt8 Hlock8
      dsimp only
      iexists { stack := [psMainFrame locs (psBb 2) 0], state := .Enabled, unwind_payloads := [] }
      isplitr
      · ipureintro; exact ⟨by unfold Ty.Wf psU32Ty Ty.checkWf IntType.checkWf; rfl, rfl⟩
      isplitr
      · iapply (ps_valValid_u32 env (0 : Nat) (by decide)); itrivial
      isplitl [Hlu7]; · iexact Hlu7
      iintro Hlp8
      dsimp only
      iapply ps_step_fupd_intro
      iapply (ps_main_bb2_to_exit env γInit γDone retPtr pPtr lidPtr tidPtr valPtr p workerPtr
        hal_p hinb_p0 hinb_p4 hinb_p8 hp_pos hfn_w hget_w hstdout)
      isplitl [Hcnt7]; · iexact Hcnt7
      isplitl [Hlock8]; · iexact Hlock8
      isplitl [Hpib4_7]; · iexact Hpib4_7
      isplitl [Hp0u7]; · iexact Hp0u7
      isplitl [HtokD]; · iexact HtokD
      isplitl [Hrp7]; · iexact Hrp7
      isplitl [Hp7]; · iexact Hp7
      isplitl [Hlp8]; · iexact Hlp8
      isplitl [Htu7]; · iexact Htu7
      isplitl [Hvu7]; · iexact Hvu7
      isplitl [Hout7]; · iexact Hout7
      iexact Herr7
      }
      · isplitl [Hf1_5]; · iexact Hf1_5
        isplitl [Hpib4_5]; · iexact Hpib4_5
        isplitl [Hp5]; · iexact Hp5
        isplitl [Hcnt5]; · iexact Hcnt5
        isplitl [Hlcnt5]; · iexact Hlcnt5
        isplitl [Hp0u5]; · iexact Hp0u5
        isplitl [Hrp5]; · iexact Hrp5
        isplitl [Hlu5]; · iexact Hlu5
        isplitl [Htu5]; · iexact Htu5
        isplitl [Hvu5]; · iexact Hvu5
        isplitl [Hout5]; · iexact Hout5
        iexact Herr5
    · isplitl [Hf1_10]
      · rw [show ({ addr := p.addr + Size.bytes ⟨4⟩, provenance := p.provenance } : psPtr) = psField1Ptr p by
          simp [psField1Ptr, Size.bytes]]
        iexact Hf1_10
      isplitl [Hpib4_4]; · iexact Hpib4_4
      isplitl [Hp4]; · iexact Hp4
      isplitl [Hcnt4]; · iexact Hcnt4
      isplitl [Hlcnt4]; · iexact Hlcnt4
      isplitl [Hp0u4]; · iexact Hp0u4
      isplitl [Hrp4]; · iexact Hrp4
      isplitl [Hlu4]; · iexact Hlu4
      isplitl [Htu4]; · iexact Htu4
      isplitl [Hvu4]; · iexact Hvu4
      isplitl [Hout4]; · iexact Hout4
      iexact Herr4
    }
    · isplitl [Hcnt']; · iexact Hcnt'
      isplitl [Hlcnt']; · iexact Hlcnt'
      isplitl [Hpib4']; · iexact Hpib4'
      isplitl [Hp0u']; · iexact Hp0u'
      isplitl [Hf1u']; · iexact Hf1u'
      isplitl [Hrp']; · iexact Hrp'
      isplitl [Hp']; · iexact Hp'
      isplitl [Hlu']; · iexact Hlu'
      isplitl [Htu']; · iexact Htu'
      isplitl [Hvu']; · iexact Hvu'
      isplitl [Hout']; · iexact Hout'
      iexact Herr'
  · isplitl [Hcnt]; · iexact Hcnt
    isplitl [Hlcnt]; · iexact Hlcnt
    isplitr; · iexact Hpib4
    isplitl [Hp0u]; · iexact Hp0u
    isplitl [Hf1u]; · iexact Hf1u
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hp]; · iexact Hp
    isplitl [Hlu]; · iexact Hlu
    isplitl [Htu]; · iexact Htu
    isplitl [Hvu]; · iexact Hvu
    isplitl [Hout]; · iexact Hout
    iexact Herr

private theorem ps_stack_alloc_to_uninit {GF : BundledGFunctors} [BasicMemGS X86_64 GF]
    (env : GlobalEnv (BasicMem X86_64)) (id : AllocId) (ptr : psPtr)
    (size : Size) (align : Align) (ty : Ty)
    (hprov : ptr.provenance = some (id, ()))
    (hal : align.isAligned ptr.addr = true)
    (hlay : Ty.layout X86_64 ty = ITree.ret (.Sized size align))
    (hlay? : Ty.layout? X86_64 ty = some (.Sized size align)) :
    alloc_info id .Stack ptr.addr size align ∗
      alloc_slice_pts id ⟨0⟩ (.own 1) (List.replicate size.bytesNat .Uninit) ⊢@{IProp GF}
      place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) ty := by
  iintro ⟨#Hinfo, Hslice⟩
  unfold place_pts_uninit place_pts_raw
  iexists (List.replicate size.bytesNat .Uninit)
  iexists id; iexists .Stack; iexists ptr.addr; iexists size; iexists align
  iexists ⟨0⟩; iexists size; iexists align
  isplitr
  · ipureintro
    exact ⟨rfl, by simp [ThinPointer.widen, hprov], by simp [ThinPointer.widen, Size.bytes],
      hlay?, hlay, hal, List.length_replicate⟩
  · isplitr; · iexact Hinfo
    iexact Hslice

private theorem ps_main_storageLive_step
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (fr : StackFrame (BasicMem X86_64)) (blk : BasicBlock)
    (loc : LocalName) (ty : Ty) (size : Size) (align : Align)
    (hblk : fr.func.blocks.get fr.next_block = some blk)
    (hne : (fr.next_stmt == blk.statements.len) = false)
    (hstmt : blk.statements.indexAtM fr.next_stmt = ITree.ret (.StorageLive loc))
    (hloc_ty : fr.func.locals.indexAtM loc = ITree.ret ty)
    (hlay : Ty.layout X86_64 ty = ITree.ret (.Sized size align))
    (hlay? : Ty.layout? X86_64 ty = some (.Sized size align))
    (hrem : fr.locals.remove loc = (none, fr.locals))
    (hvsz : Target.validSize X86_64 size = true)
    (P : IProp MiniRustParGF) :
    let cont : IProp MiniRustParGF := iprop(∀ ptr : psPtr,
      place_pts_uninit X86_64 env { ptr := ptr.widen none, aligned := true } (.own 1) ty -∗
      P -∗
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int)
        { stack := [{ fr with locals := fr.locals.insertOnly loc ptr, next_stmt := fr.next_stmt + 1 }],
          state := .Enabled, unwind_payloads := [] })
    P ∗ cont ⊢
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int)
        { stack := [fr], state := .Enabled, unwind_payloads := [] } := by
  intro cont
  iintro ⟨HP, Hcont⟩
  iapply ps_par_step_fold_lang
  iapply (iwp_stepLang_stmt_singleton (psParH env 0) parShowcaseTermPost
    fr .Enabled [] env blk (.StorageLive loc) hblk hne hstmt _ iprop(P ∗ cont) ?_)
  · iintro ⟨HP', Hcont'⟩
    ihave Hsl := ps_iwp_frame_emp (iwp_evalStatement_storageLive (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [fr], state := .Enabled, unwind_payloads := [] }
      env [] fr loc ty size align fr.locals rfl hloc_ty hlay hrem hvsz)
      iprop(P ∗ cont) $$ [HP' Hcont']
    · isplitl [HP']; · iexact HP'
      iexact Hcont'
    iapply iwp_itree_mono $$ Hsl
    intro th1
    iintro ⟨⟨%id, %addr, ⟨%hpos, %hal, %hinb, %hth1⟩, #Hinfo, Halive, Hslice⟩, HP2, Hcont2⟩
    subst hth1
    let ptr : psPtr := { addr := addr, provenance := some (id, ()) }
    iexists []; iexists { fr with locals := fr.locals.insertOnly loc ptr, next_stmt := fr.next_stmt }
    isplitr
    · ipureintro; rfl
    · dsimp only [List.nil_append]
      iapply ps_step_fupd_intro
      ihave Hpu := (ps_stack_alloc_to_uninit env id ptr size align ty rfl hal hlay hlay?) $$ [Hslice]
      · isplitr; · iexact Hinfo
        iexact Hslice
      ihave Hnext := Hcont2 $$ %ptr Hpu HP2
      iexact Hnext
  · isplitl [HP]; · iexact HP
    iexact Hcont

private theorem ps_main_bb0_to_exit
    [InvGS_gen .hasNoLC MiniRustParGF] [BasicMemGS X86_64 MiniRustParGF] [OutputGS MiniRustParGF]
    [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF]
    (env : GlobalEnv (BasicMem X86_64))
    (retPtr workerPtr : psPtr)
    (hfn_w : env.fnFromPtr (.Ptr (workerPtr.widen none)) = .ret (.ok psWorkerFn))
    (hget_w : env.fn_ptrs.get psWorkerName = some workerPtr)
    (hstdout : env.stdout = .Stdout) :
    thread_count 1 ∗ par_lock_count 0 ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      output_is .Stdout "" ∗ output_is .Stderr "" ⊢@{IProp MiniRustParGF}
      par_thread_steps env (basicMem_iHandler X86_64 (parShowcaseTermPost .MemoryLeak))
        parShowcaseTermPost (0 : Int)
        { stack := [psMainFrame (psMainLocals1 retPtr) (psBb 0) 0],
          state := .Enabled, unwind_payloads := [] } := by
  iintro ⟨Hcnt, Hlcnt, Hrp, Hout, Herr⟩
  have hblk0 : psMainFn.blocks.get (psBb 0) = some
      { statements := [.StorageLive psMPtr, .StorageLive psMLid, .StorageLive psMTid, .StorageLive psMVal],
        terminator := .Intrinsic .Allocate [.Constant (.Int 8) psU32Ty, .Constant (.Int 4) psU32Ty]
          (.Local psMPtr) (some (psBb 1)),
        kind := .Regular } := rfl
  iapply (ps_main_storageLive_step env (psMainFrame (psMainLocals1 retPtr) (psBb 0) 0) _
    psMPtr psRawPtrTy psSz8 psAl8 hblk0 rfl rfl rfl
    (by unfold Ty.layout psRawPtrTy Target.ptrSize Target.ptrAlign psSz8 psAl8; rfl)
    rfl rfl (by decide)
    iprop(thread_count 1 ∗ par_lock_count 0 ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      output_is .Stdout "" ∗ output_is .Stderr ""))
  isplitl [Hcnt Hlcnt Hrp Hout Herr]
  · isplitl [Hcnt]; · iexact Hcnt
    isplitl [Hlcnt]; · iexact Hlcnt
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iintro %pPtr Hp_u ⟨Hcnt, Hlcnt, Hrp, Hout, Herr⟩
  dsimp only [psMainFrame]
  iapply (ps_main_storageLive_step env _ _ psMLid psU32Ty psSz4 psAl4 hblk0 rfl rfl rfl
    (by unfold Ty.layout psU32Ty IntType.align Target.intMaxAlign psSz4 psAl4; simp [Size.fromBytesConst, Size.bytes, Align.fromBytes, Option.unwrapM, min, Pure.pure, show SpecInt.isPowerOfTwo 4 = true from by decide]; rfl)
    rfl rfl (by decide)
    iprop(thread_count 1 ∗ par_lock_count 0 ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      place_pts_uninit X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) psRawPtrTy ∗
      output_is .Stdout "" ∗ output_is .Stderr ""))
  isplitl [Hcnt Hlcnt Hrp Hp_u Hout Herr]
  · isplitl [Hcnt]; · iexact Hcnt
    isplitl [Hlcnt]; · iexact Hlcnt
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hp_u]; · iexact Hp_u
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iintro %lidPtr Hlu ⟨Hcnt, Hlcnt, Hrp, Hp_u, Hout, Herr⟩
  dsimp only
  iapply (ps_main_storageLive_step env _ _ psMTid psU32Ty psSz4 psAl4 hblk0 rfl rfl rfl
    (by unfold Ty.layout psU32Ty IntType.align Target.intMaxAlign psSz4 psAl4; simp [Size.fromBytesConst, Size.bytes, Align.fromBytes, Option.unwrapM, min, Pure.pure, show SpecInt.isPowerOfTwo 4 = true from by decide]; rfl)
    rfl rfl (by decide)
    iprop(thread_count 1 ∗ par_lock_count 0 ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      place_pts_uninit X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) psRawPtrTy ∗
      place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr ""))
  isplitl [Hcnt Hlcnt Hrp Hp_u Hlu Hout Herr]
  · isplitl [Hcnt]; · iexact Hcnt
    isplitl [Hlcnt]; · iexact Hlcnt
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hp_u]; · iexact Hp_u
    isplitl [Hlu]; · iexact Hlu
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iintro %tidPtr Htu ⟨Hcnt, Hlcnt, Hrp, Hp_u, Hlu, Hout, Herr⟩
  dsimp only
  iapply (ps_main_storageLive_step env _ _ psMVal psI32Ty psSz4 psAl4 hblk0 rfl rfl rfl
    (by unfold Ty.layout psI32Ty IntType.align Target.intMaxAlign psSz4 psAl4; simp [Size.fromBytesConst, Size.bytes, Align.fromBytes, Option.unwrapM, min, Pure.pure, show SpecInt.isPowerOfTwo 4 = true from by decide]; rfl)
    rfl rfl (by decide)
    iprop(thread_count 1 ∗ par_lock_count 0 ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      place_pts_uninit X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) psRawPtrTy ∗
      place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr ""))
  isplitl [Hcnt Hlcnt Hrp Hp_u Hlu Htu Hout Herr]
  · isplitl [Hcnt]; · iexact Hcnt
    isplitl [Hlcnt]; · iexact Hlcnt
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hp_u]; · iexact Hp_u
    isplitl [Hlu]; · iexact Hlu
    isplitl [Htu]; · iexact Htu
    isplitl [Hout]; · iexact Hout
    iexact Herr
  iintro %valPtr Hvu ⟨Hcnt, Hlcnt, Hrp, Hp_u, Hlu, Htu, Hout, Herr⟩
  dsimp only
  let locs := psMainLocals5 retPtr pPtr lidPtr tidPtr valPtr
  have hfr0 : psMainFrame locs (psBb 0) 4 =
      { func := psMainFn,
        locals := ((((psMainLocals1 retPtr).insertOnly psMPtr pPtr).insertOnly psMLid lidPtr).insertOnly psMTid tidPtr).insertOnly psMVal valPtr,
        stack_pop_action := StackPopAction.BottomOfStack, next_block := psBb 0,
        next_stmt := 0 + 1 + 1 + 1 + 1, extra := () } := rfl
  rw [← hfr0]
  iapply ps_par_step_fold_lang
  have hblk0' : (psMainFrame locs (psBb 0) 4).func.blocks.get (psBb 0) = some
      { statements := [.StorageLive psMPtr, .StorageLive psMLid, .StorageLive psMTid, .StorageLive psMVal],
        terminator := .Intrinsic .Allocate [.Constant (.Int 8) psU32Ty, .Constant (.Int 4) psU32Ty]
          (.Local psMPtr) (some (psBb 1)),
        kind := .Regular } := rfl
  iapply (iwp_stepLang_terminator_singleton (psParH env 0) parShowcaseTermPost
    (LeakPost := parShowcaseTermPost .MemoryLeak)
    (psMainFrame locs (psBb 0) 4) .Enabled [] env _ hblk0' rfl _
    (iprop(thread_count 1 ∗ par_lock_count 0 ∗
      place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
      place_pts_uninit X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) psRawPtrTy ∗
      place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
      place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
      output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
  · iintro ⟨Hcnt', Hlcnt', Hrp', Hp_u', Hlu', Htu', Hvu', Hout', Herr'⟩
    iapply (iwp_evalTerminator_intrinsic (by unfold Target.WidePtrWf IntType.align IntType.usizeTy; rfl)
      (psParH env 0) parShowcaseTermPost (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 0) 4], state := .Enabled, unwind_payloads := [] }
      env .Allocate [.Constant (.Int 8) psU32Ty, .Constant (.Int 4) psU32Ty] (.Local psMPtr) (psBb 1) _
      (iprop(thread_count 1 ∗ par_lock_count 0 ∗
        place_pts X86_64 env { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy ∗
        place_pts_uninit X86_64 env { ptr := pPtr.widen none, aligned := true } (.own 1) psRawPtrTy ∗
        place_pts_uninit X86_64 env { ptr := lidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := tidPtr.widen none, aligned := true } (.own 1) psU32Ty ∗
        place_pts_uninit X86_64 env { ptr := valPtr.widen none, aligned := true } (.own 1) psI32Ty ∗
        output_is .Stdout "" ∗ output_is .Stderr "")) ?_)
    {
    iintro ⟨Hcnt2, Hlcnt2, Hrp2, Hp_u2, Hlu2, Htu2, Hvu2, Hout2, Herr2⟩
    ihave HlocR := ps_iwp_frame_emp (iwp_evalPlace_local (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 0) 4], state := .Enabled, unwind_payloads := [] }
      env psMPtr (psMainFrame locs (psBb 0) 4) psRawPtrTy pPtr rfl rfl rfl)
      iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hcnt2 Hlcnt2 Hrp2 Hp_u2 Hlu2 Htu2 Hvu2 Hout2 Herr2]
    · isplitl [Hcnt2]; · iexact Hcnt2
      isplitl [Hlcnt2]; · iexact Hlcnt2
      isplitl [Hrp2]; · iexact Hrp2
      isplitl [Hp_u2]; · iexact Hp_u2
      isplitl [Hlu2]; · iexact Hlu2
      isplitl [Htu2]; · iexact Htu2
      isplitl [Hvu2]; · iexact Hvu2
      isplitl [Hout2]; · iexact Hout2
      iexact Herr2
    iapply iwp_itree_mono $$ HlocR
    intro ((pl, ty_d), th1); iintro ⟨%hpl, Hcnt3, Hlcnt3, Hrp3, Hp_u3, Hlu3, Htu3, Hvu3, Hout3, Herr3⟩
    injection hpl with hplt hth1; injection hplt with hpl_eq htyd_eq; subst hpl_eq htyd_eq hth1
    have hmap2 : SpecList.mapStateM
        ([.Constant (.Int 8) psU32Ty, .Constant (.Int 4) psU32Ty] : SpecList ValueExpr)
        ({ stack := [psMainFrame locs (psBb 0) 4], state := .Enabled, unwind_payloads := [] } :
          Thread (BasicMem X86_64))
        (fun arg (th : Thread (BasicMem X86_64)) => th.evalValueLang env arg) =
        (do
          let a1 ← ({ stack := [psMainFrame locs (psBb 0) 4], state := .Enabled, unwind_payloads := [] } :
            Thread (BasicMem X86_64)).evalValueLang env (.Constant (.Int 8) psU32Ty)
          let a2 ← a1.2.evalValueLang env (.Constant (.Int 4) psU32Ty)
          pure ([a1.1, a2.1], a2.2)) := by
      simp only [SpecList.mapStateM, bind_assoc, pure_bind]
    dsimp only
    rw [hmap2]
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) NoErrPost)
    ihave Hv8 := ps_iwp_frame_emp (iwp_evalValue_constant_int (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 0) 4], state := .Enabled, unwind_payloads := [] }
      env 8 psU32Ty) iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hcnt3 Hlcnt3 Hrp3 Hp_u3 Hlu3 Htu3 Hvu3 Hout3 Herr3]
    · isplitl [Hcnt3]; · iexact Hcnt3
      isplitl [Hlcnt3]; · iexact Hlcnt3
      isplitl [Hrp3]; · iexact Hrp3
      isplitl [Hp_u3]; · iexact Hp_u3
      isplitl [Hlu3]; · iexact Hlu3
      isplitl [Htu3]; · iexact Htu3
      isplitl [Hvu3]; · iexact Hvu3
      isplitl [Hout3]; · iexact Hout3
      iexact Herr3
    iapply iwp_itree_mono $$ Hv8
    intro (a1, th1'); iintro ⟨%ha1, Hcnt4, Hlcnt4, Hrp4, Hp_u4, Hlu4, Htu4, Hvu4, Hout4, Herr4⟩
    injection ha1 with ha1t hth1'; subst ha1t hth1'
    dsimp only [Prod.fst, Prod.snd]
    iapply (iwp_itree_noErr_bind (lang_iHandler X86_64 (psParH env 0) (parShowcaseTermPost .MemoryLeak)) NoErrPost)
    ihave Hv4 := ps_iwp_frame_emp (iwp_evalValue_constant_int (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 0) 4], state := .Enabled, unwind_payloads := [] }
      env 4 psU32Ty) iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hcnt4 Hlcnt4 Hrp4 Hp_u4 Hlu4 Htu4 Hvu4 Hout4 Herr4]
    · isplitl [Hcnt4]; · iexact Hcnt4
      isplitl [Hlcnt4]; · iexact Hlcnt4
      isplitl [Hrp4]; · iexact Hrp4
      isplitl [Hp_u4]; · iexact Hp_u4
      isplitl [Hlu4]; · iexact Hlu4
      isplitl [Htu4]; · iexact Htu4
      isplitl [Hvu4]; · iexact Hvu4
      isplitl [Hout4]; · iexact Hout4
      iexact Herr4
    iapply iwp_itree_mono $$ Hv4
    intro (a2, th2); iintro ⟨%ha2, Hcnt5, Hlcnt5, Hrp5, Hp_u5, Hlu5, Htu5, Hvu5, Hout5, Herr5⟩
    injection ha2 with ha2t hth2; subst ha2t hth2
    dsimp only [Bind.bind, ExceptT.bind, ExceptT.bindCont, ITree.pure, Pure.pure, ExceptT.pure, ITree.bind, Prod.fst, Prod.snd]
    iapply ps_iwp_except_ret_ok
    have halc_eq : Thread.evalIntrinsicLang
        { stack := [psMainFrame locs (psBb 0) 4], state := .Enabled, unwind_payloads := [] }
        env .Allocate [(.Int 8, psU32Ty), (.Int 4, psU32Ty)] psRawPtrTy =
      Thread.evalIntrinsicLang
        { stack := [psMainFrame locs (psBb 0) 4], state := .Enabled, unwind_payloads := [] }
        env .Allocate [(.Int 8, psU32Ty), (.Int 4, psU32Ty)] (.Ptr (.Raw .None)) := rfl
    rw [halc_eq]
    ihave HallocF := ps_iwp_frame_emp (iwp_evalIntrinsic_allocate (psParH env 0) NoErrPost
      (LeakPost := parShowcaseTermPost .MemoryLeak)
      { stack := [psMainFrame locs (psBb 0) 4], state := .Enabled, unwind_payloads := [] }
      env 8 4 psU32Ty psU32Ty (.Raw .None) psSz8 psAl4 rfl rfl rfl (by decide))
      iprop(_ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _ ∗ _) $$
      [Hcnt5 Hlcnt5 Hrp5 Hp_u5 Hlu5 Htu5 Hvu5 Hout5 Herr5]
    · isplitl [Hcnt5]; · iexact Hcnt5
      isplitl [Hlcnt5]; · iexact Hlcnt5
      isplitl [Hrp5]; · iexact Hrp5
      isplitl [Hp_u5]; · iexact Hp_u5
      isplitl [Hlu5]; · iexact Hlu5
      isplitl [Htu5]; · iexact Htu5
      isplitl [Hvu5]; · iexact Hvu5
      isplitl [Hout5]; · iexact Hout5
      iexact Herr5
    iapply iwp_itree_mono $$ HallocF
    intro (res, th3)
    iintro ⟨⟨%id, %addr, ⟨%hpos, %hal_p, %hinb_p8, %hres⟩, #Hinfo, Halive, Hslice⟩,
      Hcnt6, Hlcnt6, Hrp6, Hp_u6, Hlu6, Htu6, Hvu6, Hout6, Herr6⟩
    injection hres with hres_eq hth3; subst hres_eq hth3
    dsimp only [Prod.fst, Prod.snd]
    let p : psPtr := { addr := addr, provenance := some (id, ()) }
    have ⟨hinb_p0, hinb_p4⟩ := ps_inbounds_of_add8 addr hpos hinb_p8
    iexists { stack := [psMainFrame locs (psBb 1) 0], state := .Enabled, unwind_payloads := [] }
    isplitr; · ipureintro; exact ⟨by unfold Ty.Wf psRawPtrTy Ty.checkWf PtrType.checkWf; rfl, rfl⟩
    isplitr
    · iapply (ps_valValid_rawPtr env p hpos hinb_p8); itrivial
    isplitl [Hp_u6]; · iexact Hp_u6
    iintro Hp6
    dsimp only
    ihave Hsplit := ps_splitPairPts env id addr hal_p $$ [Halive Hslice]
    · isplitr; · iexact Hinfo
      isplitl [Halive]; · iexact Halive
      iexact Hslice
    imod Hsplit with ⟨#Hpib4, Hp0u, Hf1u⟩
    iapply ps_step_fupd_intro
    iapply (ps_main_bb1_to_exit env retPtr pPtr lidPtr tidPtr valPtr p workerPtr
      hal_p hinb_p0 hinb_p4 hinb_p8 hpos hfn_w hget_w hstdout)
    isplitl [Hcnt6]; · iexact Hcnt6
    isplitl [Hlcnt6]; · iexact Hlcnt6
    isplitr; · iexact Hpib4
    isplitl [Hp0u]; · iexact Hp0u
    isplitl [Hf1u]; · iexact Hf1u
    isplitl [Hrp6]; · iexact Hrp6
    isplitl [Hp6]; · iexact Hp6
    isplitl [Hlu6]; · iexact Hlu6
    isplitl [Htu6]; · iexact Htu6
    isplitl [Hvu6]; · iexact Hvu6
    isplitl [Hout6]; · iexact Hout6
    iexact Herr6
    }
    · isplitl [Hcnt']; · iexact Hcnt'
      isplitl [Hlcnt']; · iexact Hlcnt'
      isplitl [Hrp']; · iexact Hrp'
      isplitl [Hp_u']; · iexact Hp_u'
      isplitl [Hlu']; · iexact Hlu'
      isplitl [Htu']; · iexact Htu'
      isplitl [Hvu']; · iexact Hvu'
      isplitl [Hout']; · iexact Hout'
      iexact Herr'
  · isplitl [Hcnt]; · iexact Hcnt
    isplitl [Hlcnt]; · iexact Hlcnt
    isplitl [Hrp]; · iexact Hrp
    isplitl [Hp_u]; · iexact Hp_u
    isplitl [Hlu]; · iexact Hlu
    isplitl [Htu]; · iexact Htu
    isplitl [Hvu]; · iexact Hvu
    isplitl [Hout]; · iexact Hout
    iexact Herr

end ParShowcaseProof

section ClosedProgramAdequacy

theorem parShowcaseProg_itree_safe_io :
    SafeStepsIO (fun s => (Machine.step s).run) parShowcaseTermOk "" ""
      (Machine.new (BasicMem X86_64) parShowcaseProg () .Stdout .Stderr).run :=
  minirust_iris_par_verify_io_step parShowcaseProg parShowcaseProg_initOk
    (fun [InvGS_gen .hasNoLC MiniRustParGF] [OutputGS MiniRustParGF]
         [ThreadStatusGS MiniRustParGF] [ParLockGS MiniRustParGF] => parShowcaseTermPost)
    parShowcaseTermOk
    (fun info out err => parShowcaseTermPost_sound info out err)
    (by
      intro _ _ _ _
      unfold parShowcaseTermPost
      ipureintro; trivial)
    (fun m₀ start_fn ret_ty t₀ retPtr retId => by
      iintro %hpost Hres Hcnt Hlcnt Hout Herr
      have hprog : m₀.toGlobalEnv.prog = parShowcaseProg := hpost.prog_eq
      have hsf : start_fn = psMainFn := by
        have h0 := hpost.start_fn_eq
        have h1 : parShowcaseProg.functions.get parShowcaseProg.start = some psMainFn := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have hrty : ret_ty = unitTy := by
        have h0 := hpost.ret_ty_eq
        rw [hsf] at h0
        have h1 : psMainFn.locals.get psMainFn.ret = some unitTy := rfl
        rw [h1] at h0; exact Option.some.inj h0.symm
      have ht0 : t₀ = ({ stack := [psMainFrame (psMainLocals1 retPtr) (psBb 0) 0],
                         state := .Enabled, unwind_payloads := [] } : Thread (BasicMem X86_64)) := by
        cases t₀
        have hst := hpost.t0_state_eq
        have hsk := hpost.t0_stack_eq
        have huw := hpost.t0_unwind_eq
        dsimp at hst hsk huw
        rw [hst, hsk, huw, hsf]
        rfl
      rw [ht0]
      have hunfold : prog_init_resources (GF := MiniRustParGF) X86_64 m₀.toGlobalEnv ret_ty retPtr retId ⊢
          place_pts_uninit X86_64 m₀.toGlobalEnv { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ∗
          listSep (fn_init_res X86_64 m₀.toGlobalEnv) m₀.toGlobalEnv.prog.functions.entries := by
        unfold prog_init_resources
        iintro ⟨_, _, HretU, _, Hfns, _⟩
        isplitl [HretU]; · iexact HretU
        iexact Hfns
      ihave ⟨HretU, Hfns⟩ := hunfold $$ Hres
      have hunit : place_pts_uninit X86_64 m₀.toGlobalEnv { ptr := retPtr.widen none, aligned := true } (.own 1) ret_ty ⊢@{IProp MiniRustParGF}
          place_pts X86_64 m₀.toGlobalEnv { ptr := retPtr.widen none, aligned := true } (.own 1) unitValue unitTy := by
        rw [hrty]
        exact ps_unit_uninit_to_pts m₀.toGlobalEnv { ptr := retPtr.widen none, aligned := true }
      ihave Hrp := hunit $$ HretU
      ihave ⟨%workerPtr, %hget_w, %_, %hfn_w⟩ :=
        ps_fnFromPtr_worker m₀ start_fn ret_ty t₀ retPtr retId hpost $$ Hfns
      iapply (ps_main_bb0_to_exit m₀.toGlobalEnv retPtr workerPtr hfn_w hget_w hpost.stdout_eq)
      isplitl [Hcnt]; · iexact Hcnt
      isplitl [Hlcnt]; · iexact Hlcnt
      isplitl [Hrp]; · iexact Hrp
      isplitl [Hout]; · iexact Hout
      iexact Herr)

theorem parShowcaseProg_exec_safe_io (seed maxSteps : Nat) :
    (runBasicProgramPure X86_64 parShowcaseProg seed maxSteps).SafeIO parShowcaseTermOk :=
  runBasicProgramPure_safeIO_of_safeStepsIO X86_64 parShowcaseProg parShowcaseProg_noInt2Ptr
    parShowcaseProg_itree_safe_io seed maxSteps

theorem parShowcaseProg_exec_prints_42 (seed maxSteps : Nat) :
    let r := runBasicProgramPure X86_64 parShowcaseProg seed maxSteps
    (∀ msg, r.outcome ≠ .SpecPanic msg) ∧
      (∀ info, r.outcome = .Terminated info → parShowcaseTermOk info r.stdout r.stderr) ∧
      ((r.outcome = .Terminated .MachineStop ∨ r.outcome = .Terminated .MemoryLeak) →
        r.stdout = parShowcaseExpectedStdout ∧ r.stderr = "") := by
  have h := runBasicProgramPure_no_ub_or_panic_io_of_safeStepsIO X86_64 parShowcaseProg
    parShowcaseProg_noInt2Ptr parShowcaseProg_itree_safe_io seed maxSteps
  refine ⟨h.1, h.2, fun hterm => ?_⟩
  rcases hterm with hms | hml
  · exact h.2 .MachineStop hms
  · exact h.2 .MemoryLeak hml

end ClosedProgramAdequacy

end MiniRust.Iris
